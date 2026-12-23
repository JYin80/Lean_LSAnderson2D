module

public import Anderson2D.Warm.Inverse
public import Anderson2D.Spatial.CellGrid

/-!
# Weights, ratios and tests of the probe argument

The schedule of orders and weights of §7.1, the outputs `z`, `ẑ` and the ratios (7.3), the weight
`U`, the bounds (7.1)–(7.2), the local tests (7.17), the incoming cell bounds and the window
comparisons (7.18); the cell packing (7.9) and the split (7.12).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Probe

section Common

variable {l : ℕ} [NeZero l]

/-- Restriction `P_I x` of a counting vector to a finite set `I`. -/
def restrictTo (I : Finset (Site l)) (x : Site l → ℂ) : Site l → ℂ :=
  fun a => if a ∈ I then x a else 0

/-- `ρ_{xB} = min_{b ∈ B} ρ_{xb}` (`0` for empty `B`). -/
def rhoSet (d : RespData l) (B : Finset (Site l)) (x : Site l) : ℝ :=
  if h : B.Nonempty then B.inf' h (d.rho x) else 0

/-- The cell `I` of a product grid as a set of sites. -/
def cellSet (G : Spatial.CellGrid l) (I : Fin G.k₁ × Fin G.k₂) : Finset (Site l) :=
  Finset.univ.filter fun a => G.cell a = I

/-- The rectangle `[x₀, x₀ + w) × [y₀, y₀ + h)` of the cut torus (no wrap-around). -/
def rectSet (x₀ y₀ w h : ℕ) : Finset (Site l) :=
  Finset.univ.filter fun a => x₀ ≤ a.1.val ∧ a.1.val < x₀ + w ∧ y₀ ≤ a.2.val ∧ a.2.val < y₀ + h

/-- A nonempty rectangle in the fixed cut of the torus (§7.2.1). -/
def IsRect (B : Finset (Site l)) : Prop :=
  ∃ x₀ y₀ w h : ℕ, 1 ≤ w ∧ 1 ≤ h ∧ x₀ + w ≤ l ∧ y₀ + h ≤ l ∧ B = rectSet x₀ y₀ w h

end Common

/-- The exponent `d = 1/20` of §7.1.1. -/
def dExp : ℝ := 1 / 20

/-- `b_* = 4/(3 + d)` of §7.1.1. -/
def bStar : ℝ := 4 / (3 + dExp)

/-- The deterministic schedule of §7.1.1: base order `k`, orders `𝓜`, weights
`d_m(s)`, amplitude `A(s)` and the factor `λ_op`. -/
structure Schedule where
  /-- The base order `k`. -/
  k : ℕ
  /-- The orders `𝓜`. -/
  orders : Finset ℕ
  /-- The weights `d_m(s)`. -/
  dw : ℕ → ℝ → ℝ
  /-- The amplitude `A(s)`. -/
  A : ℝ → ℝ
  /-- The factor `λ_op`. -/
  lamOp : ℝ

namespace Schedule

variable (sc : Schedule)

/-- The hypotheses of §7.1.1 with fixed weight `δ` and floor `A_min`: `k ≥ 600`,
`𝓜 = {k}` or `{k, 4k}`, `d_k ≡ δ > 0`; for the moving order `0 < d_m ≤ 1` and
`0 ≤ log d_m(t) − log d_m(s) ≤ (t − s)/100` for `s ≤ t`; `A` continuous, nonincreasing,
bounded, `A ≥ A_min ≥ 1`; `0 < λ_op ≤ 1`. -/
def Valid (δ Amin : ℝ) : Prop :=
  600 ≤ sc.k ∧ (sc.orders = {sc.k} ∨ sc.orders = {sc.k, 4 * sc.k}) ∧ 0 < δ ∧
    (∀ s, sc.dw sc.k s = δ) ∧
    (∀ m ∈ sc.orders, m ≠ sc.k → ∀ s, 0 < sc.dw m s ∧ sc.dw m s ≤ 1) ∧
    (∀ m ∈ sc.orders, m ≠ sc.k → ∀ s t, s ≤ t →
      sc.dw m s ≤ sc.dw m t ∧ sc.dw m t ≤ sc.dw m s * Real.exp ((t - s) / 100)) ∧
    Continuous sc.A ∧ Antitone sc.A ∧ BddAbove (Set.range sc.A) ∧ 1 ≤ Amin ∧
    (∀ s, Amin ≤ sc.A s) ∧ 0 < sc.lamOp ∧ sc.lamOp ≤ 1

/-- `L(s) = λ_op A(s)^{2+d}`. -/
def Lfun (s : ℝ) : ℝ := sc.lamOp * sc.A s ^ (2 + dExp)

/-- `Λ_s(x) = ‖x‖_{b_*} + A(s)^{−d}‖x‖_{4/3}` with masses `c`. -/
def Lam {l : ℕ} [NeZero l] (c : Site l → ℝ) (s : ℝ) (x : Site l → ℂ) : ℝ :=
  wNorm bStar c x + sc.A s ^ (-dExp) * wNorm (4 / 3) c x

end Schedule

variable {l : ℕ} [NeZero l]

/-- The output `z = R₀G'ξ` with `G' = G/γ`, `R₀ = diag(√(hy))`, `𝔪 = 1/γ`. -/
def probeZ (d : RespData l) (ξ : Site l → ℂ) : Site l → ℂ :=
  fun x => ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (d.G *ᵥ ξ) x

/-- The reverse output `ẑ = R₀G'*ξ`. -/
def probeZhat (d : RespData l) (ξ : Site l → ℂ) : Site l → ℂ :=
  fun x => ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (d.Gᴴ *ᵥ ξ) x

/-- `‖z‖₂²`. -/
def sqSum (z : Site l → ℂ) : ℝ := ∑ x, ‖z x‖ ^ 2

/-- `F_v = ‖vz‖₄⁴ = ∑_x v_x⁴|z_x|⁴/c_x` (§7.1.5). -/
def probeF (d : RespData l) (v : Site l → ℝ) (z : Site l → ℂ) : ℝ :=
  ∑ x, v x ^ 4 * ‖z x‖ ^ 4 / d.mass x

/-- `Y₀ = (‖z‖₄⁴ + ‖W³⁰z‖₄⁴)/(HR²)` of (7.3), `W = αρ_{·B}`. -/
def ratioY0 (d : RespData l) (H α : ℝ) (B : Finset (Site l)) (z : Site l → ℂ) : ℝ :=
  (probeF d (fun _ => 1) z + probeF d (fun x => (α * rhoSet d B x) ^ 30) z) / (H * sqSum z ^ 2)

/-- `Y_m = ‖(d_mW)^m z‖₄⁴/R²` of (7.3). -/
def ratioYm (d : RespData l) (α dm : ℝ) (m : ℕ) (B : Finset (Site l)) (z : Site l → ℂ) : ℝ :=
  probeF d (fun x => (dm * α * rhoSet d B x) ^ m) z / sqSum z ^ 2

/-- All ratios of (7.3) for one orientation are at most `t`, at time `s`,
window end `f` (`α = e^{(s−f)/4}`). -/
def RatiosLe (sc : Schedule) (d : RespData l) (H s f : ℝ) (B : Finset (Site l))
    (z : Site l → ℂ) (t : ℝ) : Prop :=
  ratioY0 d H (Real.exp ((s - f) / 4)) B z ≤ t ∧
    ∀ m ∈ sc.orders, ratioYm d (Real.exp ((s - f) / 4)) (sc.dw m s) m B z ≤ t

/-- A good start: all ratios at most `1/8` in both orientations (§7.1.1). -/
def GoodStart (sc : Schedule) (d : RespData l) (H s f : ℝ) (B : Finset (Site l))
    (ξ : Site l → ℂ) : Prop :=
  RatiosLe sc d H s f B (probeZ d ξ) (1 / 8) ∧ RatiosLe sc d H s f B (probeZhat d ξ) (1 / 8)

/-- A hit: some ratio of (7.3) is at least one in some orientation. -/
def Hit (sc : Schedule) (d : RespData l) (H s f : ℝ) (B : Finset (Site l))
    (ξ : Site l → ℂ) : Prop :=
  ∃ z ∈ ({probeZ d ξ, probeZhat d ξ} : Set (Site l → ℂ)),
    1 ≤ ratioY0 d H (Real.exp ((s - f) / 4)) B z ∨
      ∃ m ∈ sc.orders, 1 ≤ ratioYm d (Real.exp ((s - f) / 4)) (sc.dw m s) m B z

/-- `U = 1 + W³⁰ + ∑_{m ∈ 𝓜}(d_mW)^m` of §7.1.3. -/
def Uw (sc : Schedule) (d : RespData l) (s f : ℝ) (B : Finset (Site l)) (x : Site l) : ℝ :=
  1 + (Real.exp ((s - f) / 4) * rhoSet d B x) ^ 30 +
    ∑ m ∈ sc.orders, (sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B x) ^ m

/-- The bounds of (7.1) (first part) and (7.2) at time `s`, on the
cells of the grid `G`, for `S = C, C*`. -/
def MatrixBounds (sc : Schedule) (d : RespData l) (s : ℝ) (G : Spatial.CellGrid l) : Prop :=
  (∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) ∧
  ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
    (∀ x, wNorm 4 d.mass (S *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) d.mass x) ∧
    ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ), ∀ m ∈ sc.orders,
      wNorm 4 d.mass (fun y => ((sc.dw m s * rhoSet d (cellSet G I) y) ^ m : ℝ) *
        (S *ᵥ restrictTo (cellSet G I) x) y) ≤
      sc.Lfun s * sc.Lam d.mass s (restrictTo (cellSet G I) x)

/-- The second bound of (7.1): `‖((d_mρ_ab)^m P_ab)‖_{L²(c)} ≤ η_m`. -/
def EtaBound (sc : Schedule) (d : RespData l) (s : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ m ∈ sc.orders, L2cLe d.mass
    (of fun a b => (((sc.dw m s * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) (η m)

/-- The local tests (7.17) at fraction `θ` of their bound (`θ = 1`: the
bound; `θ = 1/2`: the improvement), on every rectangle admissible at `s`. -/
def LocalTests (sc : Schedule) (d : RespData l) (s C₀ θ : ℝ) : Prop :=
  ∀ B : Finset (Site l), IsRect B → (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀) →
    ∀ x : Site l → ℂ, (∀ a ∉ B, x a = 0) →
    ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      wNorm 4 d.mass (S *ᵥ x) ≤ θ * sc.Lfun s * sc.Lam d.mass s x ∧
      ∀ m ∈ sc.orders, wNorm 4 d.mass (fun y => ((sc.dw m s * rhoSet d B y) ^ m : ℝ) *
        (S *ᵥ x) y) ≤ θ * sc.Lfun s * sc.Lam d.mass s x

/-- The incoming cell bounds of §7.2.1 at the start `i`: on the cells of `G`, the
unweighted and both scaled outputs of (7.17) have `4/3 → 4` norm at most `C_in`. -/
def InitCells (sc : Schedule) (d : RespData l) (s : ℝ) (G : Spatial.CellGrid l) (Cin : ℝ) :
    Prop :=
  ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
    ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
      wNorm 4 d.mass (S *ᵥ restrictTo (cellSet G I) x) ≤
        Cin * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) ∧
      ∀ m ∈ sc.orders, wNorm 4 d.mass (fun y => ((sc.dw m s * rhoSet d (cellSet G I) y) ^ m : ℝ) *
        (S *ᵥ restrictTo (cellSet G I) x) y) ≤
          Cin * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x)

/-- The window comparisons (7.18) between times `a ≤ s`: `A(a) ≤ 2A(s)` and
`1/2 ≤ y_x(s)/y_x(a) ≤ 2`. -/
def WindowComp (sc : Schedule) (da ds : RespData l) (a s : ℝ) : Prop :=
  sc.A a ≤ 2 * sc.A s ∧ ∀ x, 1 / 2 ≤ ds.y x / da.y x ∧ ds.y x / da.y x ≤ 2

/-! ### Counting the cells of a comparable grid -/

/-- The triangle inequality for the cyclic distance. -/
private theorem weights_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for the scaled distance of a state. -/
private theorem weights_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((weights_cyclicDist_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((weights_cyclicDist_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- A cyclic ball of radius `R` has at most `2R + 1` points. -/
private theorem weights_card_ball (c : ZMod l) (R : ℕ) :
    (Finset.univ.filter fun s => cyclicDist s c ≤ R).card ≤ 2 * R + 1 := by
  have hsub : (Finset.univ.filter fun s => cyclicDist s c ≤ R) ⊆
      (Finset.range (R + 1)).image (fun n : ℕ => c + (n : ZMod l)) ∪
        (Finset.Icc 1 R).image (fun n : ℕ => c - (n : ZMod l)) := by
    intro s hs
    have h := (Finset.mem_filter.1 hs).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h1 : (s - c).val ≤ R
    · exact Or.inl ⟨(s - c).val, Finset.mem_range.2 (Nat.lt_succ_of_le h1), by
        rw [ZMod.natCast_zmod_val]; ring⟩
    · have h2 : (c - s).val ≤ R := by
        unfold cyclicDist at h
        omega
      have h3 : (c - s).val ≠ 0 := fun h0 => by
        have h4 : c - s = 0 := (ZMod.val_eq_zero _).1 h0
        have e : s - c = 0 := by rw [← neg_sub, h4, neg_zero]
        simp [e] at h1
      refine Or.inr ⟨(c - s).val, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h3, h2⟩, ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.range (R + 1))
    (f := fun n : ℕ => c + (n : ZMod l))
  have h2 := Finset.card_image_le (s := Finset.Icc 1 R) (f := fun n : ℕ => c - (n : ZMod l))
  rw [Finset.card_range] at h1
  rw [Nat.card_Icc] at h2
  omega

/-- Two points of a cyclic arc of length `len` are at cyclic distance at most `len`. -/
private theorem weights_cyclicDist_arc {a s t : ZMod l} {len : ℕ} (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t ≤ len := by
  rcases le_total (t - a).val (s - a).val with h | h
  · have e : s - t = (s - a) - (t - a) := by ring
    exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  · have e : t - s = (t - a) - (s - a) := by ring
    exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)

/-- In a partition of the circle into arcs comparable to `ℓ`, at most `K(1 + n/ℓ)` arcs come
within distance `n` of a point, `K = 1 + 2κ₊/κ₋ + 2/κ₋`. -/
private theorem weights_card_arcs {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ} (hκm : 0 < κm)
    (hκp : 0 ≤ κp) (hℓ : 0 < ℓ) (h : Spatial.ArcComparable cz κm κp ℓ) (c : ZMod l) (n : ℕ) :
    ((Finset.univ.filter fun i => ∃ t, cz t = i ∧ cyclicDist t c ≤ n).card : ℝ) ≤
      (1 + 2 * κp / κm + 2 / κm) * (1 + n / ℓ) := by
  choose a len hlen0 hlenl hmem hlow hup using h
  set T := Finset.univ.filter fun i => ∃ t, cz t = i ∧ cyclicDist t c ≤ n with hT
  have hx : 0 ≤ (n : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) hℓ.le
  have hA : 0 ≤ 2 * κp / κm := div_nonneg (mul_nonneg zero_le_two hκp) hκm.le
  have hB : 0 ≤ 2 / κm := div_nonneg zero_le_two hκm.le
  by_cases hfull : ∃ i₀, len i₀ = l
  · -- one arc is the whole circle
    obtain ⟨i₀, hi₀⟩ := hfull
    have hall : ∀ t, cz t = i₀ := fun t => (hmem i₀ t).2 (by rw [hi₀]; exact ZMod.val_lt _)
    have hsub : T ⊆ {i₀} := fun i hi => by
      obtain ⟨t, ht, -⟩ := (Finset.mem_filter.1 hi).2
      rw [Finset.mem_singleton, ← ht, hall t]
    have h1 : (T.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    exact h1.trans (by nlinarith [mul_nonneg (add_nonneg (add_nonneg zero_le_one hA) hB) hx])
  -- all arcs have length at least `max 1 (κ₋ℓ)`, and they are disjoint
  have hlow' : ∀ i, κm * ℓ ≤ len i := fun i => (hlow i).resolve_right fun e => hfull ⟨i, e⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Fin k → Finset (ZMod l),
      ∀ i, A i = Finset.univ.filter fun s => cz s = i := ⟨_, fun _ => rfl⟩
  have hAcard : ∀ i, len i ≤ (A i).card := by
    intro i
    have h1 : (Finset.range (len i)).card ≤ (A i).card := by
      refine Finset.card_le_card_of_injOn (fun j : ℕ => a i + (j : ZMod l)) (fun j hj => ?_)
        (fun j hj j' hj' e => ?_)
      · have hj' : j < len i := Finset.mem_range.1 hj
        rw [hAdef]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem i _).2 ?_⟩
        rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hj'.trans_le (hlenl i))]
      · have h1 : j < l := (Finset.mem_range.1 (Finset.mem_coe.1 hj)).trans_le (hlenl i)
        have h2 : j' < l := (Finset.mem_range.1 (Finset.mem_coe.1 hj')).trans_le (hlenl i)
        have e' := congrArg ZMod.val (add_left_cancel e)
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at e'
    simpa using h1
  have hdisj : (T : Set (Fin k)).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun s hsi hsj => hij ?_
    rw [hAdef] at hsi hsj
    exact (Finset.mem_filter.1 hsi).2.symm.trans (Finset.mem_filter.1 hsj).2
  have hunion : T.biUnion A ⊆ Finset.univ.filter fun s => cyclicDist s c ≤ n + ⌊κp * ℓ⌋₊ := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.1 hs
    rw [hAdef] at hsi
    obtain ⟨t, hti, htc⟩ := (Finset.mem_filter.1 hi).2
    have hsa : (s - a i).val < len i := (hmem i s).1 (Finset.mem_filter.1 hsi).2
    have h1 : cyclicDist s t ≤ len i := weights_cyclicDist_arc hsa ((hmem i t).1 hti)
    have h2 : len i ≤ ⌊κp * ℓ⌋₊ := Nat.le_floor (hup i)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h3 := weights_cyclicDist_triangle s t c
    omega
  have hsum : ∑ i ∈ T, len i ≤ 2 * (n + ⌊κp * ℓ⌋₊) + 1 :=
    calc ∑ i ∈ T, len i ≤ ∑ i ∈ T, (A i).card := Finset.sum_le_sum fun i _ => hAcard i
      _ = (T.biUnion A).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := (Finset.card_le_card hunion).trans (weights_card_ball c _)
  have hmax : (T.card : ℝ) * max 1 (κm * ℓ) ≤ 2 * n + 2 * (κp * ℓ) + 1 := by
    have h1 : (T.card : ℝ) * max 1 (κm * ℓ) ≤ ∑ i ∈ T, (len i : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => max_le (by exact_mod_cast hlen0 i) (hlow' i)
    have h2 : ∑ i ∈ T, (len i : ℝ) ≤ 2 * ((n : ℝ) + ⌊κp * ℓ⌋₊) + 1 := by exact_mod_cast hsum
    have h3 : (⌊κp * ℓ⌋₊ : ℝ) ≤ κp * ℓ := Nat.floor_le (mul_nonneg hκp hℓ.le)
    linarith
  have hκℓ : 0 < κm * ℓ := mul_pos hκm hℓ
  have hmain : (T.card : ℝ) ≤ 1 + 2 * κp / κm + 2 / κm * (n / ℓ) := by
    have e : 1 + 2 * κp / κm + 2 / κm * (n / ℓ) =
        (κm * ℓ + 2 * (κp * ℓ) + 2 * n) / (κm * ℓ) := by
      field_simp
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    rcases le_total 1 (κm * ℓ) with h1 | h1
    · rw [e, le_div_iff₀ hκℓ]
      rw [max_eq_right h1] at hmax
      linarith
    · rw [max_eq_left h1, mul_one] at hmax
      have h2 : 2 * (κp * ℓ) ≤ 2 * κp / κm := by
        rw [le_div_iff₀ hκm]
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hκp)]
      have h3 : 2 * (n : ℝ) ≤ 2 / κm * (n / ℓ) := by
        rw [div_mul_div_comm, le_div_iff₀ hκℓ]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hn0)]
      linarith
  refine hmain.trans ?_
  nlinarith [mul_nonneg hA hx, mul_nonneg hB hx]

/-- On a product grid comparable to `ℓ`, at most `(K(1 + r))²` cells hold a site at scaled
distance `r` of a given site. -/
private theorem weights_card_cells (G : Spatial.CellGrid l) {κm κp ℓ : ℝ} (hκm : 0 < κm)
    (hκp : 0 ≤ κp) (hℓ : 0 < ℓ) (h : G.Comparable κm κp ℓ) (b : Site l) {r : ℝ} (hr : 0 ≤ r)
    (S : Finset (Fin G.k₁ × Fin G.k₂))
    (hS : ∀ I ∈ S, ∃ x, G.cell x = I ∧ (torusDist x b : ℝ) ≤ r * ℓ) :
    (S.card : ℝ) ≤ ((1 + 2 * κp / κm + 2 / κm) * (1 + r)) ^ 2 := by
  set n := ⌊r * ℓ⌋₊ with hn
  have hsub : S ⊆
      (Finset.univ.filter fun i => ∃ t, G.cx t = i ∧ cyclicDist t b.1 ≤ n) ×ˢ
        (Finset.univ.filter fun j => ∃ t, G.cy t = j ∧ cyclicDist t b.2 ≤ n) := by
    intro I hI
    obtain ⟨x, hx, hd⟩ := hS I hI
    have hd' : torusDist x b ≤ n := Nat.le_floor hd
    rw [← hx]
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1, rfl, (le_max_left _ _).trans hd'⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2, rfl, (le_max_right _ _).trans hd'⟩⟩
  have hK : 0 ≤ 1 + 2 * κp / κm + 2 / κm :=
    add_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hκp) hκm.le))
      (div_nonneg zero_le_two hκm.le)
  have hnr : (n : ℝ) / ℓ ≤ r :=
    (div_le_iff₀ hℓ).2 (Nat.floor_le (mul_nonneg hr hℓ.le))
  have h1 := (weights_card_arcs hκm hκp hℓ h.1 b.1 n).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hnr 1) hK)
  have h2 := (weights_card_arcs hκm hκp hℓ h.2 b.2 n).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hnr 1) hK)
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_product] at h3
  rw [sq]
  have h4 := Nat.cast_le (α := ℝ) |>.2 h3
  rw [Nat.cast_mul] at h4
  exact h4.trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg hK (add_nonneg zero_le_one hr)))

/-- (7.9): on a comparable grid at `ℓ_s`, with `B` of scaled diameter at most
`C₀α^{−2}`, `∑_I (1 + αρ_{I B})^{−b'} ≤ C_{b'}α^{−4}` for `b' > 2`. -/
theorem probe_cellPacking (κm κp C₀ b' : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hb : 2 < b') :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (B : Finset (Site l)) (α : ℝ), 0 < d.h → B.Nonempty → 0 < α → α ≤ 1 →
      G.Comparable κm κp (1 / Real.sqrt d.h) →
      (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ)) →
      ∑ I, (⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x)) ^ (-b') ≤ C * α ^ (-4 : ℤ) := by
  obtain ⟨hκm, hκmp⟩ := hκ
  have hκp : 0 ≤ κp := hκm.le.trans hκmp
  set K : ℝ := 1 + 2 * κp / κm + 2 / κm with hK
  set q : ℝ := (2 : ℝ) ^ (2 - b') with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  have hK0 : 0 < K := by
    have h1 : 0 ≤ 2 * κp / κm := div_nonneg (mul_nonneg zero_le_two hκp) hκm.le
    have h2 : 0 ≤ 2 / κm := div_nonneg zero_le_two hκm.le
    linarith
  refine ⟨K ^ 2 * (3 + |C₀|) ^ 2 / (1 - q),
    div_pos (mul_pos (pow_pos hK0 2) (by positivity)) hq1', ?_⟩
  intro l _ d G B α hh hB hα hα1 hcomp hdiam
  obtain ⟨b₀, hb₀⟩ := hB
  have hB : B.Nonempty := ⟨b₀, hb₀⟩
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hℓ : 0 < 1 / Real.sqrt d.h := one_div_pos.2 hs
  have hC0 : 0 ≤ C₀ := by
    have h0 := hdiam b₀ hb₀ b₀ hb₀
    have e : d.rho b₀ b₀ = 0 := by simp [RespData.rho, torusDist, cyclicDist]
    rw [e] at h0
    exact nonneg_of_mul_nonneg_left h0 (zpow_pos hα _)
  have hrho0 : ∀ x, 0 ≤ rhoSet d B x := fun x => by
    rw [rhoSet, dite_eq_left hB]
    exact Finset.le_inf' _ _ fun b _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  -- a site of each cell that is nearest to `B`
  have hrep : ∀ I : Fin G.k₁ × Fin G.k₂, ∃ x, G.cell x = I ∧
      ∀ y, G.cell y = I → rhoSet d B x ≤ rhoSet d B y := by
    intro I
    obtain ⟨a₁, n₁, hn₁, -, hm₁, -, -⟩ := hcomp.1 I.1
    obtain ⟨a₂, n₂, hn₂, -, hm₂, -, -⟩ := hcomp.2 I.2
    have hne : (Finset.univ.filter fun x => G.cell x = I).Nonempty :=
      ⟨(a₁, a₂), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Prod.ext ((hm₁ a₁).2 (by simpa using hn₁)) ((hm₂ a₂).2 (by simpa using hn₂))⟩⟩
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (rhoSet d B) hne
    exact ⟨x, (Finset.mem_filter.1 hx).2, fun y hy =>
      hmin y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)⟩
  choose x hx hmin using hrep
  have hpos : ∀ I, 1 ≤ 1 + α * rhoSet d B (x I) := fun I =>
    le_add_of_nonneg_right (mul_nonneg hα.le (hrho0 _))
  have hsummand : ∀ I, (⨅ z : {z // G.cell z = I}, (1 + α * rhoSet d B z)) ^ (-b') ≤
      (1 + α * rhoSet d B (x I)) ^ (-b') := by
    intro I
    have : Nonempty {z // G.cell z = I} := ⟨⟨x I, hx I⟩⟩
    refine Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hpos I))
      (le_ciInf fun z => ?_) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (hmin I z z.prop) hα.le
    linarith
  -- the dyadic shell of each cell
  set J : Fin G.k₁ × Fin G.k₂ → ℕ := fun I => Nat.log 2 ⌊1 + α * rhoSet d B (x I)⌋₊ with hJ
  have hJlow : ∀ I, (2 : ℝ) ^ J I ≤ 1 + α * rhoSet d B (x I) := by
    intro I
    have h0 : ⌊1 + α * rhoSet d B (x I)⌋₊ ≠ 0 :=
      (Nat.floor_pos.2 (hpos I)).ne'
    have h1 := Nat.pow_log_le_self 2 h0
    have h2 : ((2 ^ J I : ℕ) : ℝ) ≤ ⌊1 + α * rhoSet d B (x I)⌋₊ := by exact_mod_cast h1
    rw [Nat.cast_pow, Nat.cast_ofNat] at h2
    exact h2.trans (Nat.floor_le (zero_le_one.trans (hpos I)))
  have hJup : ∀ I, α * rhoSet d B (x I) < 2 ^ (J I + 1) := by
    intro I
    have h1 : ⌊1 + α * rhoSet d B (x I)⌋₊ < 2 ^ (J I + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : ((⌊1 + α * rhoSet d B (x I)⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (J I + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h2
    have h3 := Nat.lt_floor_add_one (1 + α * rhoSet d B (x I))
    linarith
  have hfiber : ∀ j, ∑ I ∈ Finset.univ.filter (fun I => J I = j),
      (1 + α * rhoSet d B (x I)) ^ (-b') ≤
        K ^ 2 * (3 + C₀) ^ 2 * α ^ (-4 : ℤ) * q ^ j := by
    intro j
    set r : ℝ := 2 ^ (j + 1) / α + C₀ * α ^ (-2 : ℤ) with hr
    have hr0 : 0 ≤ r :=
      add_nonneg (div_nonneg (by positivity) hα.le) (mul_nonneg hC0 (zpow_pos hα _).le)
    have hcard := weights_card_cells G hκm hκp hℓ hcomp b₀ hr0
      (Finset.univ.filter fun I => J I = j) fun I hI => by
        refine ⟨x I, hx I, ?_⟩
        have hIj : J I = j := (Finset.mem_filter.1 hI).2
        obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (d.rho (x I))
        have e' : rhoSet d B (x I) = d.rho (x I) b := by rw [rhoSet, dite_eq_left hB, e]
        have h1 : rhoSet d B (x I) ≤ 2 ^ (j + 1) / α := by
          rw [le_div_iff₀ hα, mul_comm, ← hIj]
          exact (hJup I).le
        have h2 : d.rho (x I) b₀ ≤ r := by
          refine (weights_rho_triangle d (x I) b b₀).trans ?_
          rw [← e', hr]
          exact add_le_add h1 (hdiam b hb b₀ hb₀)
        rw [mul_one_div, le_div_iff₀ hs]
        exact h2
    have hterm : ∀ I ∈ Finset.univ.filter (fun I => J I = j),
        (1 + α * rhoSet d B (x I)) ^ (-b') ≤ ((2 : ℝ) ^ j) ^ (-b') := by
      intro I hI
      have hIj : J I = j := (Finset.mem_filter.1 hI).2
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (hIj ▸ hJlow I) (by linarith)
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at hsum
    have hu : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 hα1
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have hrad : 1 + r ≤ (3 + C₀) * 2 ^ j * α⁻¹ ^ 2 := by
      have e : r = 2 * 2 ^ j * α⁻¹ + C₀ * α⁻¹ ^ 2 := by
        rw [hr, _root_.zpow_neg, zpow_ofNat, inv_pow, pow_succ']
        ring
      have h1 : α⁻¹ ≤ α⁻¹ ^ 2 := le_self_pow₀ hu two_ne_zero
      have h2 : 1 ≤ α⁻¹ ^ 2 := one_le_pow₀ hu
      have h3 : 2 * 2 ^ j * α⁻¹ ≤ 2 * 2 ^ j * α⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : C₀ * α⁻¹ ^ 2 ≤ C₀ * 2 ^ j * α⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 h2j) (by positivity)
      have h5 : 1 ≤ 2 ^ j * α⁻¹ ^ 2 := one_le_mul_of_one_le_of_one_le h2j h2
      rw [e]
      nlinarith
    have hpow : ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ j) ^ (-b') = q ^ j := by
      have e1 : ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ ((j : ℝ) * 2) := by
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_two]
      have e2 : ((2 : ℝ) ^ j) ^ (-b') = (2 : ℝ) ^ ((j : ℝ) * -b') := by
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
      have e3 : q ^ j = (2 : ℝ) ^ ((2 - b') * (j : ℝ)) := by
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
      rw [e1, e2, e3, ← Real.rpow_add two_pos]
      congr 1
      ring
    have h4 : α ^ (-4 : ℤ) = (α⁻¹ ^ 2) ^ 2 := by
      rw [_root_.zpow_neg, zpow_ofNat, ← pow_mul, inv_pow]
    have hr1 : (K * (1 + r)) ^ 2 ≤ (K * ((3 + C₀) * 2 ^ j * α⁻¹ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hK0.le (add_nonneg zero_le_one hr0))
        (mul_le_mul_of_nonneg_left hrad hK0.le) 2
    have hb0 : 0 ≤ ((2 : ℝ) ^ j) ^ (-b') := Real.rpow_nonneg (by positivity) _
    refine hsum.trans ((mul_le_mul_of_nonneg_right (hcard.trans hr1) hb0).trans_eq ?_)
    rw [h4, ← hpow]
    ring
  have hfib : ∑ I, (1 + α * rhoSet d B (x I)) ^ (-b') =
      ∑ j ∈ Finset.univ.image J, ∑ I ∈ Finset.univ.filter (fun I => J I = j),
        (1 + α * rhoSet d B (x I)) ^ (-b') :=
    (Finset.sum_fiberwise_of_maps_to
      (fun I _ => Finset.mem_image_of_mem J (Finset.mem_univ I)) _).symm
  have hgeom : ∑ j ∈ Finset.univ.image J, q ^ j ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1]
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun _ _ => pow_nonneg hq0.le _
  have hM : 0 ≤ K ^ 2 * (3 + C₀) ^ 2 * α ^ (-4 : ℤ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (zpow_pos hα _).le
  calc ∑ I, (⨅ z : {z // G.cell z = I}, (1 + α * rhoSet d B z)) ^ (-b')
      ≤ ∑ I, (1 + α * rhoSet d B (x I)) ^ (-b') := Finset.sum_le_sum fun I _ => hsummand I
    _ ≤ ∑ j ∈ Finset.univ.image J, K ^ 2 * (3 + C₀) ^ 2 * α ^ (-4 : ℤ) * q ^ j := by
      rw [hfib]
      exact Finset.sum_le_sum fun j _ => hfiber j
    _ ≤ K ^ 2 * (3 + C₀) ^ 2 * α ^ (-4 : ℤ) * (1 - q)⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hgeom hM
    _ = K ^ 2 * (3 + |C₀|) ^ 2 / (1 - q) * α ^ (-4 : ℤ) := by
      rw [abs_of_nonneg hC0]
      ring

/-- (7.12): `t ≤ a + t_I + C₀` gives `t^m ≤ (3/2)a^m + C_m(1 + t_I)^m`. -/
theorem probe_split (m : ℕ) (hm : 1 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ a t tI : ℝ, 0 ≤ a → 0 ≤ tI → 0 ≤ t → t ≤ a + tI + C₀ →
      t ^ m ≤ 3 / 2 * a ^ m + Cm * (1 + tI) ^ m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.1 hm
  set ε : ℝ := (3 / 2 : ℝ) ^ (m⁻¹ : ℝ) - 1 with hε
  have hε0 : 0 < ε :=
    sub_pos.2 (Real.one_lt_rpow (by norm_num) (inv_pos.2 (Nat.cast_pos.2 hm)))
  have hεm : (1 + ε) ^ m = 3 / 2 := by
    rw [hε, add_sub_cancel]
    exact Real.rpow_inv_natCast_pow (by norm_num) hm0
  have hA : 0 < (1 + 1 / ε) * (1 + C₀) :=
    mul_pos (add_pos zero_lt_one (one_div_pos.2 hε0)) (by linarith)
  refine ⟨((1 + 1 / ε) * (1 + C₀)) ^ m, pow_pos hA m, fun a t tI ha htI ht hle => ?_⟩
  have h1 : 0 ≤ 3 / 2 * a ^ m := mul_nonneg (by norm_num) (pow_nonneg ha m)
  have h2 : 0 ≤ ((1 + 1 / ε) * (1 + C₀)) ^ m * (1 + tI) ^ m :=
    mul_nonneg (pow_nonneg hA.le m) (pow_nonneg (by linarith) m)
  have hu : tI + C₀ ≤ (1 + C₀) * (1 + tI) := by nlinarith [mul_nonneg hC₀ htI]
  rcases le_or_gt (tI + C₀) (ε * a) with h | h
  · have h3 : t ^ m ≤ ((1 + ε) * a) ^ m := pow_le_pow_left₀ ht (by linarith) m
    rw [mul_pow, hεm] at h3
    linarith
  · have h3 : a ≤ (tI + C₀) / ε := (le_div_iff₀ hε0).2 (by linarith)
    have h4 : t ≤ (1 + 1 / ε) * (tI + C₀) := by
      have e : (1 + 1 / ε) * (tI + C₀) = (tI + C₀) / ε + (tI + C₀) := by ring
      linarith
    have h5 : t ≤ (1 + 1 / ε) * (1 + C₀) * (1 + tI) := by
      rw [mul_assoc]
      exact h4.trans (mul_le_mul_of_nonneg_left hu (add_pos zero_lt_one (one_div_pos.2 hε0)).le)
    have h6 := pow_le_pow_left₀ ht h5 m
    rw [mul_pow] at h6
    linarith

end Anderson2D.Probe
