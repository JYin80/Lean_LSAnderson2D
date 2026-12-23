module

public import Anderson2D.Comparison.ScreenBand
public import Anderson2D.Comparison.CondInverse
public import Anderson2D.Comparison.BondMass

/-!
# The response at the cut bonds, (46.7)

The mean square root of the resolvent mass from the inputs `J` to the ends of the bonds crossing
the cut, `J = X` at `l = 2.75h` and `J = {j}` at `l = 3.25h`, is at most `N^{-2·10⁴B}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Distances, tiles and balls on the torus -/

section TorusGeom

variable {L : ℕ} [NeZero L]

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem cutResponse_neg_val (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem cutResponse_add_val (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private theorem cutResponse_cyc_comm (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

/-- The triangle inequality of the cyclic distance. -/
private theorem cutResponse_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := cutResponse_neg_val (x - y)
  have h2 := cutResponse_neg_val (y - z)
  have h3 := cutResponse_neg_val ((x - y) + (y - z))
  have h4 := cutResponse_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

omit [NeZero L] in
/-- Translation invariance of the cyclic distance. -/
private theorem cutResponse_cyc_add (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

omit [NeZero L] in
/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem cutResponse_cyc_int_le (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

omit [NeZero L] in
/-- The cyclic distance of two integers is at most their distance. -/
private theorem cutResponse_cyc_intCast_le (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := cutResponse_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

omit [NeZero L] in
/-- A displacement by `d` moves a residue by at most `|d|`. -/
private theorem cutResponse_cyc_shift (u : ZMod L) (d : ℤ) :
    cyclicDist u (u + (d : ZMod L)) ≤ d.natAbs := by
  have h := cutResponse_cyc_add u ((0 : ℤ) : ZMod L) (d : ZMod L)
  rw [Int.cast_zero, add_zero] at h
  rw [h]
  have := cutResponse_cyc_intCast_le (L := L) 0 d
  simpa using this

omit [NeZero L] in
/-- Residues at cyclic distance `0` are equal. -/
private theorem cutResponse_cyc_eq_zero {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

omit [NeZero L] in
/-- The max distance is symmetric. -/
private theorem cutResponse_dist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, cutResponse_cyc_comm x.1, cutResponse_cyc_comm x.2]

/-- The triangle inequality of the max distance. -/
private theorem cutResponse_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((cutResponse_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((cutResponse_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero L] in
/-- A site displaced by `(a, b)` lies within `max |a| |b|`. -/
private theorem cutResponse_dist_add (x : Site L) (a b : ℤ) :
    torusDist (x + ((a : ZMod L), (b : ZMod L))) x ≤ max a.natAbs b.natAbs := by
  rw [cutResponse_dist_comm]
  simp only [torusDist, Prod.fst_add, Prod.snd_add]
  exact max_le_max (cutResponse_cyc_shift _ _) (cutResponse_cyc_shift _ _)

/-- Distinct candidates `c₀ + (P ℤ)²` lie at distance at least `P` when `P ∣ L`. -/
private theorem cutResponse_cand_sep {P : ℕ} (hPL : P ∣ L) {c₀ o o' : Site L}
    (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) (hne : o ≠ o') :
    P ≤ torusDist o o' := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ho'
  have hcast : ∀ x : ZMod L, ZMod.castHom hPL (ZMod P) x = (x.val : ZMod P) := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hdv : ∀ a b c : ZMod L, P ∣ (a - c).val → P ∣ (b - c).val → P ∣ (a - b).val := by
    intro a b c ha hb
    rw [← ZMod.natCast_eq_zero_iff, ← hcast,
      show a - b = (a - c) - (b - c) by ring, map_sub, hcast, hcast,
      (ZMod.natCast_eq_zero_iff _ _).2 ha, (ZMod.natCast_eq_zero_iff _ _).2 hb, sub_zero]
  have key : ∀ u u' c : ZMod L, P ∣ (u - c).val → P ∣ (u' - c).val → cyclicDist u u' < P →
      u = u' := by
    intro u u' c hu hu' hlt
    have h1 := hdv u u' c hu hu'
    have h2 := hdv u' u c hu' hu
    have hmin : P ∣ cyclicDist u u' := by
      unfold cyclicDist
      rcases min_choice (u - u').val (u' - u).val with h | h <;> rw [h]
      · exact h1
      · exact h2
    exact cutResponse_cyc_eq_zero (Nat.eq_zero_of_dvd_of_lt hmin hlt)
  by_contra hlt
  rw [not_le] at hlt
  simp only [torusDist, max_lt_iff] at hlt
  exact hne (Prod.ext (key _ _ _ ho.1 ho'.1 hlt.1) (key _ _ _ ho.2 ho'.2 hlt.2))

omit [NeZero L] in
/-- The step `x ↦ x + e`, `e = (1, 0), (0, 1)`, moves by at most `1`. -/
private theorem cutResponse_dist_step (x : Site L) (e : Site L)
    (he : e = (1, 0) ∨ e = (0, 1)) : torusDist (x + e) x ≤ 1 := by
  rcases he with rfl | rfl
  · have := cutResponse_dist_add x 1 0
    simpa using this
  · have := cutResponse_dist_add x 0 1
    simpa using this

/-- The sites of `bondNbhd` lie within `2` of `x` and within `3` of `y`. -/
private theorem cutResponse_bnd_near {x y z : Site L} (hy : y = x + (1, 0) ∨ y = x + (0, 1))
    (hz : z ∈ bondNbhd L x y) : torusDist z x ≤ 2 ∧ torusDist z y ≤ 3 := by
  have hxy : torusDist y x ≤ 1 := by
    rcases hy with rfl | rfl
    · exact cutResponse_dist_step x _ (Or.inl rfl)
    · exact cutResponse_dist_step x _ (Or.inr rfl)
  have hzx : torusDist z x ≤ 2 := by
    have key : ∀ a b : ℤ, max a.natAbs b.natAbs ≤ 2 →
        z = x + ((a : ZMod L), (b : ZMod L)) → torusDist z x ≤ 2 :=
      fun a b hab h => by rw [h]; exact (cutResponse_dist_add x a b).trans hab
    simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hy with hy | hy <;> subst hy
    · rcases hz with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key (-1) 0 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 0 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 2 0 (by decide) (by ext <;> simp; ring)
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 1 1 (by decide) (by ext <;> simp)
      · exact key 1 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
    · rcases hz with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key (-1) 0 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 0 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 1 1 (by decide) (by ext <;> simp)
      · exact key (-1) 1 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 2 (by decide) (by ext <;> simp; ring)
      · exact key 0 0 (by decide) (by ext <;> simp)
  refine ⟨hzx, ?_⟩
  have := cutResponse_dist_triangle z x y
  rw [cutResponse_dist_comm x y] at this
  omega

/-- The tile centre `o(y)` of §46.1.2 is a candidate. -/
private theorem cutResponse_tc_mem (Lc P : ℕ) (c₀ y : Site L) :
    tileCentre Lc P c₀ y ∈ candSet L P c₀ := by
  have key : ∀ u c : ZMod L, P ∣ (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % P : ℕ) : ZMod L) - c).val := by
    intro u c
    set w := u - c + ((50 * Lc : ℕ) : ZMod L) with hw
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((w.val % P : ℕ) : ZMod L) - c =
        ((w.val - w.val % P : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val, hw]
      ring
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))]
    exact Nat.dvd_sub_mod _
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, tileCentre]
  exact ⟨key _ _, key _ _⟩

omit [NeZero L] in
/-- Every site lies within `50 L_c` of its tile centre, `P_* = 100 L_c`. -/
private theorem cutResponse_tc_dist {Lc : ℕ} (hLc : 1 ≤ Lc) (c₀ y : Site L) :
    torusDist y (tileCentre Lc (100 * Lc) c₀ y) ≤ 50 * Lc := by
  have key : ∀ u c : ZMod L, cyclicDist u (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) : ℕ) : ZMod L)) ≤ 50 * Lc := by
    intro u c
    set r := (u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) with hr
    have hr1 : r < 100 * Lc := Nat.mod_lt _ (by omega)
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((r : ℕ) : ZMod L) =
        u + (((50 * Lc : ℕ) : ℤ) - (r : ℤ) : ℤ) := by
      push_cast; ring
    rw [e]
    refine (cutResponse_cyc_shift _ _).trans ?_
    omega
  simp only [torusDist, tileCentre]
  exact max_le (key _ _) (key _ _)

/-- A candidate is its own tile centre when `P_* = 100 L_c` divides the side. -/
private theorem cutResponse_tc_self {Lc : ℕ} (hLc : 1 ≤ Lc) (hPL : 100 * Lc ∣ L) {c₀ o : Site L}
    (ho : o ∈ candSet L (100 * Lc) c₀) : tileCentre Lc (100 * Lc) c₀ o = o := by
  by_contra hne
  have h1 := cutResponse_cand_sep hPL (cutResponse_tc_mem Lc (100 * Lc) c₀ o) ho hne
  have h2 := cutResponse_tc_dist hLc c₀ o
  rw [cutResponse_dist_comm] at h2
  omega

/-- The eight sites of a bond whose endpoints lie in different tiles are farther than
`10 L_c + 1` from every candidate, `P_* = 100 L_c` (§46.1.2). -/
private theorem cutResponse_bnd_far {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) (hPL : P ∣ L)
    (c₀ x e : Site L) (he : e = (1, 0) ∨ e = (0, 1))
    (hne : tileCentre Lc P c₀ x ≠ tileCentre Lc P c₀ (x + e)) :
    ∀ z ∈ bondNbhd L x (x + e), ∀ o' ∈ candSet L P c₀, 10 * Lc + 1 < torusDist z o' := by
  subst hP
  intro z hz o' ho'
  have hxe : x + e = x + (1, 0) ∨ x + e = x + (0, 1) := by
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb := cutResponse_bnd_near hxe hz
  by_cases h : o' = tileCentre Lc (100 * Lc) c₀ x
  · have hne' : tileCentre Lc (100 * Lc) c₀ (x + e) ≠ o' := fun h' => hne (h ▸ h'.symm)
    have h1 := cutResponse_cand_sep hPL (cutResponse_tc_mem Lc (100 * Lc) c₀ (x + e)) ho' hne'
    have h2 := cutResponse_tc_dist hLc c₀ (x + e)
    have h3 := cutResponse_dist_triangle (tileCentre Lc (100 * Lc) c₀ (x + e)) (x + e) o'
    have h4 := cutResponse_dist_triangle (x + e) z o'
    rw [cutResponse_dist_comm (tileCentre Lc (100 * Lc) c₀ (x + e)) (x + e)] at h3
    rw [cutResponse_dist_comm (x + e) z] at h4
    omega
  · have hne' : tileCentre Lc (100 * Lc) c₀ x ≠ o' := fun h' => h h'.symm
    have h1 := cutResponse_cand_sep hPL (cutResponse_tc_mem Lc (100 * Lc) c₀ x) ho' hne'
    have h2 := cutResponse_tc_dist hLc c₀ x
    have h3 := cutResponse_dist_triangle (tileCentre Lc (100 * Lc) c₀ x) x o'
    have h4 := cutResponse_dist_triangle x z o'
    rw [cutResponse_dist_comm (tileCentre Lc (100 * Lc) c₀ x) x] at h3
    rw [cutResponse_dist_comm x z] at h4
    omega

/-- A centre `o` of the annulus `2h ≤ d(i, o) ≤ 4h`, with `d(i, j) ≥ 10h` and `10⁶ L_c ≤ h`, is
farther than `80 L_c + 1` from `i`, from `j`, and from an input `k` with `d(i, k) ≤ h` or
`k = j`. -/
private theorem cutResponse_far_src {Lc : ℕ} {h : ℝ} (hh : (10 : ℝ) ^ 6 * Lc ≤ h)
    (hLc : 1 ≤ Lc) {i j k o : Site L} (hij : 10 * h ≤ torusDist i j)
    (hio1 : 2 * h ≤ torusDist i o) (hio2 : (torusDist i o : ℝ) ≤ 4 * h)
    (hk : (torusDist i k : ℝ) ≤ h ∨ k = j) :
    80 * Lc + 1 < torusDist k o ∧ 80 * Lc + 1 < torusDist i o ∧ 80 * Lc + 1 < torusDist j o := by
  have hL1 : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
  have hjo : (6 : ℝ) * h ≤ torusDist j o := by
    have t1 := cutResponse_dist_triangle i o j
    rw [cutResponse_dist_comm o j] at t1
    have : (torusDist i j : ℝ) ≤ torusDist i o + torusDist j o := by exact_mod_cast t1
    linarith
  have key : ∀ m : ℕ, (80 * (Lc : ℝ) + 1 < m) → 80 * Lc + 1 < m := fun m hm => by
    exact_mod_cast hm
  refine ⟨?_, key _ (by linarith), key _ (by linarith)⟩
  rcases hk with hk | rfl
  · have t1 := cutResponse_dist_triangle i k o
    have : (torusDist i o : ℝ) ≤ torusDist i k + torusDist k o := by exact_mod_cast t1
    exact key _ (by linarith)
  · exact key _ (by linarith)

end TorusGeom

/-! ### Measurability and the exposed law -/

section Meas

/-- `(M v_j)_x = M_{xj} c` for `v = c e_j`. -/
private theorem cutResponse_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (Mt : Matrix n n ℂ) (j x : n) (c : ℂ) : (Mt *ᵥ Pi.single j c) x = Mt x j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem cutResponse_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem cutResponse_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (cutResponse_meas_det hA).inv.mul (cutResponse_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem cutResponse_meas_arg {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ)
    (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ √a_j e_j` are measurable in (potential, strength), the damping
`w.2 + γ'` and the source strength `w.2 + γ` being independent of each other. -/
private theorem cutResponse_meas_vec {L : ℕ} [NeZero L] (γ' γ : Site L → ℝ) (E ξ : ℝ)
    (j x : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (scatResolvent (torusHam L w.1) (w.2 + γ') E ξ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x := by
  simp only [cutResponse_mulVec_single]
  refine (cutResponse_meas_inv (cutResponse_meas_arg γ' E ξ) x j).mul ?_
  fun_prop

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate and `σ ≥ 0`, all
strengths are nonnegative almost surely. -/
private theorem cutResponse_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)]
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c), 0 ≤ cs.2.1 := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae (p := fun q : ℝ × ℝ => 0 ≤ q.1) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i, 0 ≤ (c i).2.1 :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact mul_nonneg hσ0 (hx _)
  · exact le_rfl
  · exact le_rfl

end Meas

/-! ### Constants -/

section Constants

/-- `10⁶ L_c ≤ M` for `M ≥ 40⁵`, `L_c = ⌈M^{1/5}⌉`. -/
private theorem cutResponse_big : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → (10 : ℝ) ^ 6 * cellSide M ≤ M := by
  refine ⟨40 ^ 5, fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  set a := M ^ (1 / 5 : ℝ) with ha
  have ha5 : a ^ 5 = M := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have ha40 : 40 ≤ a := by
    have h1 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hM (by norm_num)
    have h2 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 40 := by
      rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    linarith
  have hLc : (cellSide M : ℝ) < a + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have h4 : (2560000 : ℝ) ≤ a ^ 4 := by
    have : (40 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha40 4
    norm_num at this ⊢; linarith
  have h5 : a * 2560000 ≤ a * a ^ 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : a ^ 5 = a * a ^ 4 := by ring
  have h7 : (10 : ℝ) ^ 6 * cellSide M ≤ a ^ 5 := by nlinarith
  linarith

/-- The setting of §46 at `M ≥ 2` with `9 log M ≤ K`: `T ≥ 0`, `0 ≤ τ < 1`, `P_* ∣ N`,
`L_c ≥ 1` and `n ≥ 1`. -/
private theorem cutResponse_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 2 ≤ M) (hCT : 1 ≤ CT)
    (hS : CompSetting κ C₀ C c M Y CT CN τ T cc n N)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y) :
    0 ≤ T ∧ 0 ≤ τ ∧ τ < 1 ∧ candPeriod M ∣ N ∧ 1 ≤ cellSide M ∧ 1 ≤ n := by
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hS
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hKpos : 0 < trialMass M / Y := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  refine ⟨by rw [hT]; exact mul_nonneg (by linarith) hKpos.le,
    by rw [hτ]; exact (Real.exp_pos _).le,
    ?_, by rw [hN]; unfold refSide; exact dvd_mul_right _ _,
    Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _), hn⟩
  rw [hτ, Real.exp_lt_one_iff, neg_lt_zero]
  unfold passTime
  rw [← hN]
  have h1 : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have h2 : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) hKpos
  positivity

/-- `M ≤ h` when `M ≥ 1`, `M⁴ ≤ N` and `N^{1/3} ≤ h`. -/
private theorem cutResponse_h_ge {M h : ℝ} {N : ℕ} (hM : 1 ≤ M) (hM4N : M ^ 4 ≤ (N : ℝ))
    (hh : (N : ℝ) ^ (1 / 3 : ℝ) ≤ h) : M ≤ h := by
  have hM0 : 0 ≤ M := by linarith
  have h3 : M ^ 3 ≤ (N : ℝ) := le_trans (pow_le_pow_right₀ hM (by norm_num)) hM4N
  have h1 : (M ^ 3) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h2 : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hM0 (by norm_num)
  linarith

end Constants
/-! ### The bond at a cut end -/

section BondGeom

variable {L : ℕ} [NeZero L]

/-- A cut end `y` lies in the eight sites of a bond `a, a + e` whose endpoints are on different
sides of the cut. -/
private theorem cutResponse_cut_bond {y : Site L} {lv : Site L → ℝ} {t : ℝ}
    (hy : y ∈ cutEnds lv t) :
    ∃ a e : Site L, (e = (1, 0) ∨ e = (0, 1)) ∧ y ∈ bondNbhd L a (a + e) ∧
      (lv a < t ↔ ¬ lv (a + e) < t) := by
  simp only [cutEnds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hy
  obtain ⟨x₁, hx₁, hiff⟩ := hy
  have hmem : ∀ a e : Site L, y = a ∨ y = a + e → y ∈ bondNbhd L a (a + e) := by
    intro a e h
    rcases h with h | h
    · rw [h]; simp [bondNbhd]
    · rw [h]; simp [bondNbhd]
  rcases hx₁ with rfl | rfl | rfl | rfl
  · exact ⟨y, (1, 0), Or.inl rfl, hmem _ _ (Or.inl rfl), by tauto⟩
  · refine ⟨y - (1, 0), (1, 0), Or.inl rfl, hmem _ _ (Or.inr (by rw [sub_add_cancel])), ?_⟩
    rw [sub_add_cancel]
    exact hiff
  · exact ⟨y, (0, 1), Or.inr rfl, hmem _ _ (Or.inl rfl), by tauto⟩
  · refine ⟨y - (0, 1), (0, 1), Or.inr rfl, hmem _ _ (Or.inr (by rw [sub_add_cancel])), ?_⟩
    rw [sub_add_cancel]
    exact hiff

/-- The tile centre `o` of the far endpoint `s` of a cut bond lies in the annulus and far from the
input `k` and from `i`, `j`; its level is on the far side of the cut (§46.1.2). -/
private theorem cutResponse_centre {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) {h t : ℝ}
    (hhL : (10 : ℝ) ^ 6 * Lc ≤ h) (c₀ i j k s s' : Site L) (hij : 10 * h ≤ torusDist i j)
    (hss : torusDist s s' ≤ 1)
    (hcase : (t = 2.75 * h ∧ (torusDist i k : ℝ) ≤ h ∧
        t ≤ (tileLevel Lc P c₀ i s : ℝ) ∧ (tileLevel Lc P c₀ i s' : ℝ) < t) ∨
      (t = 3.25 * h ∧ k = j ∧ (tileLevel Lc P c₀ i s : ℝ) < t ∧
        t ≤ (tileLevel Lc P c₀ i s' : ℝ))) :
    tileCentre Lc P c₀ s ∈ annulus P c₀ i h ∧
      80 * Lc + 1 < torusDist k (tileCentre Lc P c₀ s) ∧
      80 * Lc + 1 < torusDist i (tileCentre Lc P c₀ s) ∧
      80 * Lc + 1 < torusDist j (tileCentre Lc P c₀ s) ∧
      ((t = 2.75 * h ∧ 2.75 * h ≤ (torusDist i (tileCentre Lc P c₀ s) : ℝ)) ∨
        (t = 3.25 * h ∧ (torusDist i (tileCentre Lc P c₀ s) : ℝ) ≤ 3.25 * h)) := by
  subst hP
  have hL1 : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
  have hh0 : 0 < h := by nlinarith
  have hs1 := cutResponse_tc_dist hLc c₀ s
  have hs2 := cutResponse_tc_dist hLc c₀ s'
  have hoo : torusDist (tileCentre Lc (100 * Lc) c₀ s) (tileCentre Lc (100 * Lc) c₀ s') ≤
      100 * Lc + 1 := by
    have h1 := cutResponse_dist_triangle (tileCentre Lc (100 * Lc) c₀ s) s
      (tileCentre Lc (100 * Lc) c₀ s')
    have h2 := cutResponse_dist_triangle s s' (tileCentre Lc (100 * Lc) c₀ s')
    rw [cutResponse_dist_comm (tileCentre Lc (100 * Lc) c₀ s) s] at h1
    omega
  have t1 := cutResponse_dist_triangle i (tileCentre Lc (100 * Lc) c₀ s)
    (tileCentre Lc (100 * Lc) c₀ s')
  have t2 := cutResponse_dist_triangle i (tileCentre Lc (100 * Lc) c₀ s')
    (tileCentre Lc (100 * Lc) c₀ s)
  rw [cutResponse_dist_comm (tileCentre Lc (100 * Lc) c₀ s') (tileCentre Lc (100 * Lc) c₀ s)]
    at t2
  have r1 : (torusDist i (tileCentre Lc (100 * Lc) c₀ s) : ℝ) ≤
      torusDist i (tileCentre Lc (100 * Lc) c₀ s') + (100 * Lc + 1) := by
    have : torusDist i (tileCentre Lc (100 * Lc) c₀ s) ≤
        torusDist i (tileCentre Lc (100 * Lc) c₀ s') + (100 * Lc + 1) := by omega
    exact_mod_cast this
  have r2 : (torusDist i (tileCentre Lc (100 * Lc) c₀ s') : ℝ) ≤
      torusDist i (tileCentre Lc (100 * Lc) c₀ s) + (100 * Lc + 1) := by
    have : torusDist i (tileCentre Lc (100 * Lc) c₀ s') ≤
        torusDist i (tileCentre Lc (100 * Lc) c₀ s) + (100 * Lc + 1) := by omega
    exact_mod_cast this
  have hlvs : (tileLevel Lc (100 * Lc) c₀ i s : ℝ) =
      torusDist i (tileCentre Lc (100 * Lc) c₀ s) := rfl
  have hlvs' : (tileLevel Lc (100 * Lc) c₀ i s' : ℝ) =
      torusDist i (tileCentre Lc (100 * Lc) c₀ s') := rfl
  have hD : 2 * h ≤ (torusDist i (tileCentre Lc (100 * Lc) c₀ s) : ℝ) ∧
      (torusDist i (tileCentre Lc (100 * Lc) c₀ s) : ℝ) ≤ 4 * h := by
    rcases hcase with ⟨rfl, -, h1, h2⟩ | ⟨rfl, -, h1, h2⟩
    · rw [hlvs] at h1
      rw [hlvs'] at h2
      constructor <;> nlinarith
    · rw [hlvs] at h1
      rw [hlvs'] at h2
      constructor <;> nlinarith
  refine ⟨Finset.mem_filter.2 ⟨cutResponse_tc_mem Lc (100 * Lc) c₀ s, hD.1, hD.2⟩, ?_⟩
  have hk : (torusDist i k : ℝ) ≤ h ∨ k = j := by
    rcases hcase with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨f1, f2, f3⟩ := cutResponse_far_src hhL hLc hij hD.1 hD.2 hk
  refine ⟨f1, f2, f3, ?_⟩
  rcases hcase with ⟨rfl, -, h1, h2⟩ | ⟨rfl, -, h1, h2⟩
  · rw [hlvs] at h1
    exact Or.inl ⟨rfl, h1⟩
  · rw [hlvs] at h1
    exact Or.inr ⟨rfl, h1.le⟩

/-- The geometry of a cut end `y` (§46.1.2): the bond of `y`, a tile centre `o` in the annulus
within `50 L_c + 2` of it, the bond far from all candidates, and `o` far from the input and the
probes, on the far side of the cut. -/
private theorem cutResponse_geom {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) (hPL : P ∣ L)
    {h t : ℝ} (hhL : (10 : ℝ) ^ 6 * Lc ≤ h) (c₀ i j k : Site L) (hij : 10 * h ≤ torusDist i j)
    (hcase : (t = 2.75 * h ∧ (torusDist i k : ℝ) ≤ h) ∨ (t = 3.25 * h ∧ k = j))
    {y : Site L} (hy : y ∈ cutEnds (fun z => (tileLevel Lc P c₀ i z : ℝ)) t) :
    ∃ a e o : Site L, (e = (1, 0) ∨ e = (0, 1)) ∧ y ∈ bondNbhd L a (a + e) ∧
      o ∈ annulus P c₀ i h ∧ torusDist o a ≤ 50 * Lc + 2 ∧
      (∀ z ∈ bondNbhd L a (a + e), ∀ o' ∈ candSet L P c₀, 10 * Lc + 1 < torusDist z o') ∧
      80 * Lc + 1 < torusDist k o ∧ 80 * Lc + 1 < torusDist i o ∧ 80 * Lc + 1 < torusDist j o ∧
      ((t = 2.75 * h ∧ 2.75 * h ≤ (torusDist i o : ℝ)) ∨
        (t = 3.25 * h ∧ (torusDist i o : ℝ) ≤ 3.25 * h)) := by
  obtain ⟨a, e, he, hya, hiff⟩ := cutResponse_cut_bond hy
  have hxe : a + e = a + (1, 0) ∨ a + e = a + (0, 1) := by
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hstep : torusDist (a + e) a ≤ 1 := cutResponse_dist_step a e he
  have hne : tileCentre Lc P c₀ a ≠ tileCentre Lc P c₀ (a + e) := by
    intro hc
    have : (tileLevel Lc P c₀ i a : ℝ) = tileLevel Lc P c₀ i (a + e) := by
      simp only [tileLevel, hc]
    rw [this] at hiff
    by_cases hb : (tileLevel Lc P c₀ i (a + e) : ℝ) < t <;> simp [hb] at hiff
  have hfar := cutResponse_bnd_far hP hLc hPL c₀ a e he hne
  -- the far endpoint `s` and the near endpoint `s'`
  obtain ⟨s, s', hs, hs', hss, hc⟩ : ∃ s s' : Site L, (s = a ∨ s = a + e) ∧ (s' = a ∨ s' = a + e) ∧
      torusDist s s' ≤ 1 ∧
      ((t = 2.75 * h ∧ (torusDist i k : ℝ) ≤ h ∧
        t ≤ (tileLevel Lc P c₀ i s : ℝ) ∧ (tileLevel Lc P c₀ i s' : ℝ) < t) ∨
      (t = 3.25 * h ∧ k = j ∧ (tileLevel Lc P c₀ i s : ℝ) < t ∧
        t ≤ (tileLevel Lc P c₀ i s' : ℝ))) := by
    by_cases hA : (tileLevel Lc P c₀ i a : ℝ) < t
    · have hB : ¬ (tileLevel Lc P c₀ i (a + e) : ℝ) < t := hiff.1 hA
      rw [not_lt] at hB
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a + e, a, Or.inr rfl, Or.inl rfl, hstep, Or.inl ⟨h1, h2, hB, hA⟩⟩
      · exact ⟨a, a + e, Or.inl rfl, Or.inr rfl, by rwa [cutResponse_dist_comm],
          Or.inr ⟨h1, h2, hA, hB⟩⟩
    · have hB : (tileLevel Lc P c₀ i (a + e) : ℝ) < t := by
        by_contra hB
        exact hA (hiff.2 hB)
      rw [not_lt] at hA
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, a + e, Or.inl rfl, Or.inr rfl, by rwa [cutResponse_dist_comm],
          Or.inl ⟨h1, h2, hA, hB⟩⟩
      · exact ⟨a + e, a, Or.inr rfl, Or.inl rfl, hstep, Or.inr ⟨h1, h2, hB, hA⟩⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := cutResponse_centre hP hLc hhL c₀ i j k s s' hij hss hc
  have hsa : torusDist s a ≤ 1 := by
    rcases hs with rfl | rfl
    · have : torusDist s s = 0 := by simp [torusDist, cyclicDist]
      omega
    · exact hstep
  have hoa : torusDist (tileCentre Lc P c₀ s) a ≤ 50 * Lc + 2 := by
    have h1 := cutResponse_tc_dist hLc c₀ s
    have h2 := cutResponse_dist_triangle (tileCentre Lc P c₀ s) s a
    rw [cutResponse_dist_comm (tileCentre Lc P c₀ s) s] at h2
    subst hP
    omega
  exact ⟨a, e, tileCentre Lc P c₀ s, he, hya, c1, hoa, hfar, c2, c3, c4, c5⟩

end BondGeom

/-! ### The mean and the differences of eight Gaussians -/

section GaussSplit

variable {ι : Type*} [Fintype ι]

/-- The characteristic function of a linear form of independent `N(0, s)` variables. -/
private theorem cutResponse_cf (s : ℝ≥0) (c : ι → ℝ) :
    ∫ x, Complex.exp (((∑ z, c z * x z : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 s) =
      Complex.exp (-(((s : ℝ) / 2 * ∑ z, c z ^ 2 : ℝ) : ℂ)) := by
  have h1 : ∀ x : ι → ℝ, Complex.exp (((∑ z, c z * x z : ℝ) : ℂ) * Complex.I) =
      ∏ z, Complex.exp ((c z : ℂ) * (x z : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (f := fun z (y : ℝ) =>
    Complex.exp ((c z : ℂ) * (y : ℂ) * Complex.I))]
  have h2 : ∀ z, ∫ y, Complex.exp ((c z : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal 0 s =
      Complex.exp (-((((s : ℝ) / 2 * c z ^ 2 : ℝ)) : ℂ)) := by
    intro z
    have := charFun_gaussianReal (μ := 0) (v := s) (c z)
    rw [charFun_apply_real] at this
    rw [show (fun y : ℝ => Complex.exp ((c z : ℂ) * (y : ℂ) * Complex.I)) =
      fun y : ℝ => Complex.exp (((c z : ℝ) : ℂ) * (y : ℂ) * Complex.I) from rfl, this]
    congr 1
    push_cast
    ring
  simp_rw [h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

end GaussSplit

section GaussSplit2

variable {ι : Type*} [Fintype ι]

private theorem cutResponse_split (hι : Fintype.card ι = 8) (s : ℝ≥0) :
    (Measure.pi fun _ : ι => gaussianReal 0 s).map
        (fun x => ((∑ z, x z) / 8,
          (WithLp.toLp 2 (fun z => x z - (∑ l, x l) / 8) : EuclideanSpace ℝ ι))) =
      (gaussianReal 0 (s / 8)).prod ((Measure.pi fun _ : ι => gaussianReal 0 s).map
          (fun x => (WithLp.toLp 2 (fun z => x z - (∑ l, x l) / 8) : EuclideanSpace ℝ ι))) := by
  set P := Measure.pi fun _ : ι => gaussianReal 0 s with hP
  set m : (ι → ℝ) → ℝ := fun x => (∑ z, x z) / 8 with hm
  set d : (ι → ℝ) → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 (fun z => x z - m x) with hd
  have hmm : Measurable m := by
    simp only [hm]
    exact (Finset.measurable_sum _ fun z _ => measurable_pi_apply z).div_const _
  have hdm : Measurable d := by
    simp only [hd]
    refine (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp ?_
    exact measurable_pi_iff.2 fun z => (measurable_pi_apply z).sub hmm
  have hT : Measurable (fun x => (m x, d x)) := hmm.prodMk hdm
  refine (charFun_eq_prod_iff (μ := gaussianReal 0 (s / 8)) (ν := P.map d)
    (ξ := P.map fun x => (m x, d x))).1 (fun t => ?_)
  have hL : Measurable
      (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ ι → WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :=
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ ι)).measurable
  rw [Measure.map_map hL hT]
  have hLT : Measurable (WithLp.toLp 2 ∘ fun x => (m x, d x)) := hL.comp hT
  rw [charFun_apply, charFun_apply_real, charFun_apply, integral_map hLT.aemeasurable
    (by fun_prop), integral_map hdm.aemeasurable (by fun_prop)]
  set t₁ : ℝ := t.ofLp.1 with ht₁
  set u : ι → ℝ := fun z => t.ofLp.2 z with hu
  set ū : ℝ := (∑ z, u z) / 8 with hū
  have hcard : ∑ _z : ι, (1 : ℝ) = 8 := by simp [hι]
  have hinner : ∀ x : ι → ℝ, inner ℝ (d x) t.ofLp.2 = ∑ z, (u z - ū) * x z := by
    intro x
    simp only [hd, PiLp.inner_apply, hu, hū, hm]
    simp only [RCLike.inner_apply, conj_trivial]
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hinner2 : ∀ x : ι → ℝ, inner ℝ ((WithLp.toLp 2 ∘ fun x => (m x, d x)) x) t =
      ∑ z, (t₁ / 8 + (u z - ū)) * x z := by
    intro x
    simp only [Function.comp_apply, WithLp.prod_inner_apply, hinner, RCLike.inner_apply,
      conj_trivial]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hm, ht₁]
    ring
  simp_rw [hinner, hinner2]
  rw [cutResponse_cf, cutResponse_cf]
  have h3 : ∫ x : ℝ, Complex.exp ((t₁ : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 (s / 8) =
      Complex.exp (-((((s / 8 : ℝ≥0) : ℝ) / 2 * t₁ ^ 2 : ℝ) : ℂ)) := by
    have := charFun_gaussianReal (μ := 0) (v := s / 8) t₁
    rw [charFun_apply_real] at this
    rw [this]
    congr 1
    push_cast
    ring
  rw [h3, ← Complex.exp_add]
  congr 1
  have hsum1 : ∑ z, (u z - ū) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, hι, hū, nsmul_eq_mul]
    push_cast
    ring
  have hsum2 : ∑ z, (t₁ / 8 + (u z - ū)) ^ 2 = t₁ ^ 2 / 8 + ∑ z, (u z - ū) ^ 2 := by
    have : ∀ z, (t₁ / 8 + (u z - ū)) ^ 2 =
        (t₁ / 8) ^ 2 + 2 * (t₁ / 8) * (u z - ū) + (u z - ū) ^ 2 :=
      fun z => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const,
      Finset.card_univ, hι, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum2]
  generalize ∑ z, (u z - ū) ^ 2 = S
  have hs8 : (((s / 8 : ℝ≥0)) : ℝ) = (s : ℝ) / 8 := by push_cast; ring
  rw [hs8]
  push_cast
  ring

end GaussSplit2

/-! ### The resolvent on the eight sites of a bond -/

section Current

variable {N : ℕ} [NeZero N]

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem cutResponse_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem cutResponse_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, cutResponse_hop_transpose, Matrix.diagonal_transpose]

/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem cutResponse_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (a : Site N → ℝ) (E ξ : ℝ) (u : Site N → ℂ) :
    (star u ⬝ᵥ (scatArg H a E ξ *ᵥ u)).im = -∑ k, (a k + ξ) * ‖u k‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hH j) i
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star u ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ u).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm u u)
  have hs : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star u ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, ht]
  simp only [Complex.sub_im, him', smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The response `v = G_δ f` solves `(Ĥ − E − iD − iδ) v = f` when `D ≥ 0` and `δ > 0`. -/
private theorem cutResponse_arg_resolvent (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (f : Site N → ℂ) :
    scatArg (torusHam N v) a E δ *ᵥ (scatResolvent (torusHam N v) a E δ *ᵥ f) = f := by
  have hU := scatArg_isUnit (cutResponse_ham_transpose v) ha E hδ
  rw [scatResolvent_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]

/-- The matrix `Ĥ − E − iD − iξ` is symmetric. -/
private theorem cutResponse_arg_transpose (v a : Site N → ℝ) (E ξ : ℝ) :
    (scatArg (torusHam N v) a E ξ)ᵀ = scatArg (torusHam N v) a E ξ := by
  simp only [scatArg, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.diagonal_transpose, ← Matrix.transpose_map, cutResponse_ham_transpose]

end Current

section Schur

variable {N : ℕ} [NeZero N] (Q : Finset (Site N))

/-- The quadratic form of `A` in the labels `e` is the one of `A.submatrix e e`. -/
private theorem cutResponse_quad_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι)
    (A : Matrix ι ι ℂ) (u : κ → ℂ) :
    star u ⬝ᵥ (A.submatrix e e *ᵥ u) = star (u ∘ e.symm) ⬝ᵥ (A *ᵥ (u ∘ e.symm)) := by
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e (fun z => star (u (e.symm z)) * (A *ᵥ (u ∘ e.symm)) z)]
  simp

/-- The Euclidean norm is the same in the labels `e`. -/
private theorem cutResponse_vecSq_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι)
    (w : ι → ℂ) : vecSq (w ∘ e) = vecSq w := by
  unfold vecSq
  exact Equiv.sum_comp e (fun z => ‖w z‖ ^ 2)

/-- The matrix `Ĥ − E − iD − iξ` read in the blocks `Q ⊕ Qᶜ`. -/
noncomputable def cutResponse_mat (V a : Site N → ℝ) (E ξ : ℝ) :
    Matrix ({z // z ∈ Q} ⊕ {z // z ∉ Q}) ({z // z ∈ Q} ⊕ {z // z ∉ Q}) ℂ :=
  (scatArg (torusHam N V) a E ξ).submatrix (Equiv.sumCompl (· ∈ Q)) (Equiv.sumCompl (· ∈ Q))

private theorem cutResponse_mat_transpose (V a : Site N → ℝ) (E ξ : ℝ) :
    (cutResponse_mat Q V a E ξ)ᵀ = cutResponse_mat Q V a E ξ := by
  unfold cutResponse_mat
  rw [Matrix.transpose_submatrix, cutResponse_arg_transpose]

private theorem cutResponse_mat_absorbs (V a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z) (E : ℝ) (ξ : ℝ) :
    AbsorbsOn (cutResponse_mat Q V a E ξ) 1 ξ := by
  intro u
  unfold cutResponse_mat
  rw [cutResponse_quad_equiv, cutResponse_im_quad (cutResponse_ham_transpose V) a E ξ]
  rw [Matrix.one_mulVec, neg_neg]
  have h1 : vecSq u = vecSq (u ∘ (Equiv.sumCompl (· ∈ Q)).symm) := by
    have := cutResponse_vecSq_equiv (Equiv.sumCompl (· ∈ Q)) (u ∘ (Equiv.sumCompl (· ∈ Q)).symm)
    rw [← this]
    congr 1
    funext r
    simp
  rw [h1]
  generalize u ∘ (Equiv.sumCompl (· ∈ Q)).symm = w
  unfold vecSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by nlinarith [ha k, sq_nonneg ‖w k‖]

private theorem cutResponse_mat_unit (V a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z) (E : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) : IsUnit (cutResponse_mat Q V a E ξ).det := by
  unfold cutResponse_mat
  rw [Matrix.det_submatrix_equiv_self]
  exact scatArg_isUnit (cutResponse_ham_transpose V) ha E hξ

private theorem cutResponse_mat_unit22 (V a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z) (E : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) : IsUnit (cutResponse_mat Q V a E ξ).toBlocks₂₂.det := by
  set M := cutResponse_mat Q V a E ξ with hM
  have habs := cutResponse_mat_absorbs Q V a ha E ξ
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hu
  have hMv : M *ᵥ Sum.elim (0 : {z // z ∈ Q} → ℂ) u =
      Sum.elim (M.toBlocks₁₂ *ᵥ u) (M.toBlocks₂₂ *ᵥ u) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [Matrix.fromBlocks_mulVec]
    simp
  have h1 := habs (Sum.elim 0 u)
  rw [hMv] at h1
  have hstar : star (Sum.elim (0 : {z // z ∈ Q} → ℂ) u) =
      Sum.elim (0 : {z // z ∈ Q} → ℂ) (star u) := by
    ext (i | b) <;> simp
  rw [hstar, sumElim_dotProduct_sumElim, hMu, dotProduct_zero, zero_dotProduct, zero_add,
    Complex.zero_im, neg_zero, Matrix.one_mulVec] at h1
  have hvs : vecSq (Sum.elim (0 : {z // z ∈ Q} → ℂ) u) = vecSq u := by
    simp [vecSq, Fintype.sum_sum_type]
  rw [hvs] at h1
  have h0 : vecSq u = 0 := le_antisymm (by nlinarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext b
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖u i‖)).1 h0 b
    (Finset.mem_univ b)
  simpa using this

end Schur

section Schur2

variable {N : ℕ} [NeZero N] (Q : Finset (Site N))

/-- A constant shift `m` of the potential on `Q` shifts the Schur complement by `m`. -/
private theorem cutResponse_schur_shift (V a : Site N → ℝ) (E ξ m : ℝ) :
    schurC (cutResponse_mat Q (V + fun z => if z ∈ Q then m else 0) a E ξ) =
      schurC (cutResponse_mat Q V a E ξ) + (m : ℂ) • 1 := by
  have h : cutResponse_mat Q (V + fun z => if z ∈ Q then m else 0) a E ξ =
      cutResponse_mat Q V a E ξ - (-(m : ℂ)) •
        Matrix.fromBlocks (1 : Matrix {z // z ∈ Q} {z // z ∈ Q} ℂ) 0 0
          (0 : Matrix {z // z ∉ Q} {z // z ∉ Q} ℂ) := by
    ext (r | b) (r' | b')
    · by_cases hr : (r : Site N) = r'
      · have hr' : r = r' := Subtype.ext hr
        subst hr'
        simp [cutResponse_mat, scatArg, torusHam]
        ring
      · have hr' : r ≠ r' := fun h => hr (congrArg Subtype.val h)
        simp [cutResponse_mat, scatArg, torusHam, hr, Matrix.one_apply_ne hr']
    · have hrb : (r : Site N) ≠ b' := fun h => b'.property (h ▸ r.property)
      simp [cutResponse_mat, scatArg, torusHam, hrb]
    · have hbr : (b : Site N) ≠ r' := fun h => b.property (h ▸ r'.property)
      simp [cutResponse_mat, scatArg, torusHam, hbr]
    · have hb : (b : Site N) ∉ Q := b.property
      simp [cutResponse_mat, scatArg, torusHam, Matrix.diagonal_apply, hb]
  rw [h, (schurC_sub_proj _ (-(m : ℂ))).1, neg_smul, sub_neg_eq_add]

end Schur2

section Inner

variable {N : ℕ} [NeZero N]

/-- The conditional bound on the eight sites: for a frozen exterior and frozen differences
of the eight potentials, the `2/3`-moment of `1 + ‖G_{QQ}‖_HS` over the Gaussian mean is at most
the constant of `cond_inverse_tail` (§46.1.2). -/
private theorem cutResponse_inner (Q : Finset (Site N)) (e : Fin 8 ≃ {z // z ∈ Q}) {C : ℝ}
    (hC : ∀ M δ : ℝ, 0 < M → 0 < δ → ∀ A : Matrix (Fin 8) (Fin 8) ℂ,
      (∀ v : Fin 8 → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) →
      ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ u, ∑ v,
            ‖(A + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))⁻¹ u v‖ ^ 2)) ^ (2 / 3 : ℝ))
            ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
          ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))))
    {M : ℝ} (hM : 0 < M) {ξ : ℝ} (hξ : 0 < ξ) (E : ℝ) (a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z)
    (v₀ : Site N → ℝ) (d : {z // z ∈ Q} → ℝ) :
    ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ z ∈ Q, ∑ z' ∈ Q,
        ‖scatResolvent (torusHam N (Function.updateFinset v₀ Q (d + fun _ => m))) a E ξ z z'‖ ^ 2))
          ^ (2 / 3 : ℝ)) ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
      ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))) := by
  classical
  set V₀ := Function.updateFinset v₀ Q d with hV₀
  set S := schurC (cutResponse_mat Q V₀ a E ξ) with hS
  obtain ⟨-, habsS⟩ := schur_passive hξ.le (cutResponse_mat_transpose Q V₀ a E ξ)
    (cutResponse_mat_absorbs Q V₀ a ha E ξ) (cutResponse_mat_unit22 Q V₀ a ha E hξ)
  have habs : ∀ v : Fin 8 → ℂ, ξ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (S.submatrix e e *ᵥ v)).im := by
    intro v
    have h := habsS (v ∘ e.symm)
    rw [Matrix.one_mulVec] at h
    rw [cutResponse_quad_equiv e S v]
    have hv : vecSq (v ∘ e.symm) = ∑ k, ‖v k‖ ^ 2 := by
      have := cutResponse_vecSq_equiv e (v ∘ e.symm)
      rw [show (v ∘ e.symm) ∘ e = v by funext k; simp] at this
      rw [← this]
      rfl
    rw [hv] at h
    exact h
  refine le_trans (le_of_eq ?_) (hC M ξ hM hξ (S.submatrix e e) habs)
  refine lintegral_congr fun m => ?_
  congr 3
  have hV : Function.updateFinset v₀ Q (d + fun _ => m) =
      V₀ + fun z => if z ∈ Q then m else 0 := by
    funext z
    by_cases hz : z ∈ Q
    · simp [hV₀, Function.updateFinset, hz]
    · simp [hV₀, Function.updateFinset, hz]
  rw [hV]
  set V' := V₀ + fun z => if z ∈ Q then m else 0 with hV'
  obtain ⟨-, hinv⟩ := schur_inv (cutResponse_mat_unit Q V' a ha E hξ)
    (cutResponse_mat_unit22 Q V' a ha E hξ)
  have hsh := cutResponse_schur_shift Q V₀ a E ξ m
  rw [← hV', ← hS] at hsh
  rw [hsh] at hinv
  have hsub : S.submatrix e e + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) =
      (S + (m : ℂ) • 1).submatrix e e := by
    ext u v
    simp [Matrix.one_apply]
  have hent : ∀ r r' : {z // z ∈ Q}, (S + (m : ℂ) • 1)⁻¹ r r' =
      scatResolvent (torusHam N V') a E ξ r r' := by
    intro r r'
    rw [hinv]
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    unfold cutResponse_mat
    rw [Matrix.inv_submatrix_equiv]
    simp [scatResolvent_eq]
  rw [hsub, Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply, hent]
  set G := scatResolvent (torusHam N V') a E ξ with hG
  have h1 : ∀ u, ∑ v, ‖G (e u) (e v)‖ ^ 2 = ∑ r' : {z // z ∈ Q}, ‖G (e u) r'‖ ^ 2 :=
    fun u => Equiv.sum_comp e (fun r' : {z // z ∈ Q} => ‖G (e u) r'‖ ^ 2)
  simp_rw [h1]
  rw [Equiv.sum_comp e (fun r : {z // z ∈ Q} => ∑ r' : {z // z ∈ Q}, ‖G r r'‖ ^ 2)]
  have h2 : ∑ z ∈ Q, ∑ z' ∈ Q, ‖G z z'‖ ^ 2 =
      ∑ r : {z // z ∈ Q}, ∑ r' : {z // z ∈ Q}, ‖G r r'‖ ^ 2 := by
    rw [← Finset.sum_coe_sort Q (fun z : Site N => ∑ z' ∈ Q, ‖G z z'‖ ^ 2)]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (Finset.sum_coe_sort Q (fun z' : Site N => ‖G r z'‖ ^ 2)).symm
  rw [h2]

end Inner

/-! ### Slots, product laws and the frozen exterior -/

section Frozen

private theorem cutResponse_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    x.1.natAbs ≤ 10 * L ∧ x.2.natAbs ≤ 10 * L ∧ ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The layer of `cellSet L` lies at max distance `10L` or `10L + 1` from the origin. -/
private theorem cutResponse_layer_bd {L : ℕ} (hL : 1 ≤ L) (q : LayerIdx (80 * L - 12)) :
    layerSite L q ∉ cellSet L ∧ 10 * L ≤ planeDist (layerSite L q) 0 ∧
      planeDist (layerSite L q) 0 ≤ 10 * L + 1 := by
  have hL' := layerSite_spec L hL
  have : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
  rw [hL'.2] at this
  obtain ⟨hy, x, hxc, hadj⟩ := this
  rw [cutResponse_mem_cell] at hy hxc
  unfold planeAdj at hadj
  refine ⟨by rw [cutResponse_mem_cell]; exact hy, ?_, ?_⟩ <;>
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] <;> omega


/-- The cell slots lie within max distance `10 L_c + 1` of the candidate. -/
private theorem cutResponse_slot_dist (Lc : ℕ) (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    planeDist (slotPlane Lc s) 0 ≤ 10 * Lc + 1 := by
  rcases s with _ | (x | q)
  · simp [slotPlane, planeDist]
  · have hc := (Finset.mem_erase.1 x.property).2
    rw [cutResponse_mem_cell] at hc
    simp only [slotPlane, planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · exact (cutResponse_layer_bd hLc q).2.2

private theorem cutResponse_upd_pos {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (y : S → ℝ) {i : ι} (h : i ∈ S) : Function.updateFinset x S y i = y ⟨i, h⟩ := by
  rw [Function.updateFinset, dite_eq_left_of_eq_true (eq_true h)]

private theorem cutResponse_upd_neg {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (y : S → ℝ) {i : ι} (h : i ∉ S) : Function.updateFinset x S y i = x i := by
  rw [Function.updateFinset, dite_eq_right_of_eq_false (eq_false h)]


/-- Resampling the coordinates in `B` of a fixed vector `w₀` from `ν`: the law is the product of
`ν` on `B` and Dirac masses off `B`. -/
private theorem cutResponse_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (B : Finset ι) (w₀ : ι → ℝ) :
    Measure.map (fun y => Function.updateFinset w₀ B y) (Measure.pi fun _ : B => ν) =
      Measure.pi fun z => if z ∈ B then ν else Measure.dirac (w₀ z) := by
  classical
  have : ∀ z, SigmaFinite (if z ∈ B then ν else Measure.dirac (w₀ z)) := fun z => by
    split_ifs <;> infer_instance
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_updateFinset (MeasurableSet.univ_pi hs)]
  have hprod : ∏ z, (if z ∈ B then ν else Measure.dirac (w₀ z)) (s z) =
      (∏ i : B, ν (s i)) * if ∀ z ∉ B, w₀ z ∈ s z then 1 else 0 := by
    have e : ∀ z, (if z ∈ B then ν else Measure.dirac (w₀ z)) (s z) =
        if z ∈ B then ν (s z) else Measure.dirac (w₀ z) (s z) := fun z => by
      split_ifs <;> rfl
    rw [Finset.prod_congr rfl fun z _ => e z, Finset.prod_ite]
    congr 1
    · rw [Finset.filter_univ_mem, Finset.prod_coe_sort B (fun z => ν (s z))]
    · split_ifs with h
      · exact Finset.prod_eq_one fun z hz => by
          rw [Measure.dirac_apply' _ (hs z), Set.indicator_of_mem
            (h z (Finset.mem_filter.1 hz).2)]
          rfl
      · obtain ⟨z, hzB, hz⟩ : ∃ z, z ∉ B ∧ w₀ z ∉ s z := by
          by_contra h'
          exact h fun z hz => by_contra fun h'' => h' ⟨z, hz, h''⟩
        exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ z, hzB⟩) (by
          rw [Measure.dirac_apply' _ (hs z), Set.indicator_of_notMem hz])
  rw [hprod]
  split_ifs with h
  · have hpre : (fun y => Function.updateFinset w₀ B y) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : B => s i := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hy i
        have := hy i
        rwa [cutResponse_upd_pos w₀ B y i.property] at this
      · intro hy z
        by_cases hz : z ∈ B
        · rw [cutResponse_upd_pos w₀ B y hz]; exact hy ⟨z, hz⟩
        · rw [cutResponse_upd_neg w₀ B y hz]; exact h z hz
    rw [hpre, Measure.pi_pi, mul_one]
  · obtain ⟨z, hzB, hz⟩ : ∃ z, z ∉ B ∧ w₀ z ∉ s z := by
      by_contra h'
      exact h fun z hz => by_contra fun h'' => h' ⟨z, hz, h''⟩
    have hpre : (fun y => Function.updateFinset w₀ B y) ⁻¹' Set.univ.pi s = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
      intro hy
      have := hy z
      rw [cutResponse_upd_neg w₀ B y hzB] at this
      exact hz this
    rw [hpre, measure_empty, mul_zero]


variable {N : ℕ} [NeZero N]

/-- The Hilbert–Schmidt norm of the `Q × Q` block of a matrix. -/
noncomputable def cutResponse_hs (Q : Finset (Site N)) (G : Matrix (Site N) (Site N) ℂ) :
    ℝ :=
  Real.sqrt (∑ z ∈ Q, ∑ z' ∈ Q, ‖G z z'‖ ^ 2)

/-- The entries of the resolvent are measurable in the potential. -/
private theorem cutResponse_meas_entry (a : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun v : Site N → ℝ => scatResolvent (torusHam N v) a E ξ i j := by
  have harg : ∀ i j, Measurable fun v : Site N → ℝ => scatArg (torusHam N v) a E ξ i j := by
    intro i j
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> fun_prop
  exact cutResponse_meas_inv harg i j

/-- The Hilbert–Schmidt norm of the block is measurable in the potential. -/
private theorem cutResponse_meas_hs (Q : Finset (Site N)) (a : Site N → ℝ) (E ξ : ℝ) :
    Measurable fun v : Site N → ℝ => cutResponse_hs Q (scatResolvent (torusHam N v) a E ξ) := by
  unfold cutResponse_hs
  refine Measurable.sqrt (Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun z' _ => ?_)
  exact (cutResponse_meas_entry a E ξ z z').norm.pow_const 2

/-- The conditional bound with the exterior frozen (§46.1.2): for the eight potentials of `Q`
i.i.d. `N(0, 1/M)` and every other potential fixed,
`E (1 + ‖G_{QQ}‖_HS)^{2/3} ≤ C (1 + M^{1/3})`. -/
private theorem cutResponse_frozen (Q : Finset (Site N)) (hQ : Q.card = 8) {C : ℝ}
    (hC : ∀ M δ : ℝ, 0 < M → 0 < δ → ∀ A : Matrix (Fin 8) (Fin 8) ℂ,
      (∀ v : Fin 8 → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) →
      ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ u, ∑ v,
            ‖(A + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))⁻¹ u v‖ ^ 2)) ^ (2 / 3 : ℝ))
            ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
          ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))))
    {M : ℝ} (hM : 0 < M) {ξ : ℝ} (hξ : 0 < ξ) (E : ℝ) (a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z)
    (v₀ : Site N → ℝ) :
    ∫⁻ v, ENNReal.ofReal ((1 + cutResponse_hs Q (scatResolvent (torusHam N v) a E ξ)) ^
        (2 / 3 : ℝ)) ∂(Measure.pi fun z => if z ∈ Q then gaussianReal 0 (Real.toNNReal M⁻¹)
          else Measure.dirac (v₀ z)) ≤
      ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))) := by
  classical
  have hcard : Fintype.card {z // z ∈ Q} = 8 := by simpa using hQ
  let e : Fin 8 ≃ {z // z ∈ Q} := (Fintype.equivFinOfCardEq hcard).symm
  set s0 : ℝ≥0 := Real.toNNReal M⁻¹ with hs0
  set Φ : (Site N → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal ((1 + cutResponse_hs Q
    (scatResolvent (torusHam N v) a E ξ)) ^ (2 / 3 : ℝ)) with hΦdef
  have hΦ : Measurable Φ :=
    ENNReal.measurable_ofReal.comp (((cutResponse_meas_hs Q a E ξ).const_add 1).pow_const _)
  rw [← cutResponse_pi_update (gaussianReal 0 s0) Q v₀, lintegral_map hΦ measurable_updateFinset]
  set P := Measure.pi fun _ : {z // z ∈ Q} => gaussianReal 0 s0 with hP
  set m : ({z // z ∈ Q} → ℝ) → ℝ := fun x => (∑ z, x z) / 8 with hm
  set T : ({z // z ∈ Q} → ℝ) → ℝ × EuclideanSpace ℝ {z // z ∈ Q} := fun x =>
    (m x, WithLp.toLp 2 (fun z => x z - m x)) with hT
  have hmm : Measurable m :=
    (Finset.measurable_sum _ fun z _ => measurable_pi_apply z).div_const _
  have hTm : Measurable T := by
    refine hmm.prodMk ?_
    refine (MeasurableEquiv.toLp 2 ({z // z ∈ Q} → ℝ)).measurable.comp ?_
    exact measurable_pi_iff.2 fun z => (measurable_pi_apply z).sub hmm
  set G' : ℝ × EuclideanSpace ℝ {z // z ∈ Q} → ℝ≥0∞ := fun p =>
    Φ (Function.updateFinset v₀ Q (p.2.ofLp + fun _ => p.1)) with hG'
  have hG'm : Measurable G' := by
    refine hΦ.comp (measurable_updateFinset.comp ?_)
    refine measurable_pi_iff.2 fun z => ?_
    exact (((EuclideanSpace.proj z).continuous.measurable.comp measurable_snd).add measurable_fst)
  have hFG : ∀ y : {z // z ∈ Q} → ℝ, Φ (Function.updateFinset v₀ Q y) = G' (T y) := by
    intro y
    simp only [hG', hT, hm]
    congr 2
    funext z
    simp
  simp_rw [hFG]
  rw [← lintegral_map hG'm hTm]
  have hsplit : P.map T = (gaussianReal 0 (Real.toNNReal (8 * M)⁻¹)).prod
      (P.map fun x => (WithLp.toLp 2 (fun z => x z - m x) : EuclideanSpace ℝ {z // z ∈ Q})) := by
    have h := cutResponse_split hcard s0
    have hs8 : s0 / 8 = Real.toNNReal (8 * M)⁻¹ := by
      rw [hs0]
      apply NNReal.eq
      rw [NNReal.coe_div, Real.coe_toNNReal _ (inv_nonneg.2 hM.le),
        Real.coe_toNNReal _ (inv_nonneg.2 (by positivity))]
      simp only [NNReal.coe_ofNat]
      field_simp
    rw [hs8] at h
    exact h
  rw [hsplit]
  have hρ : Measurable fun x : {z // z ∈ Q} → ℝ =>
      (WithLp.toLp 2 (fun z => x z - m x) : EuclideanSpace ℝ {z // z ∈ Q}) :=
    (MeasurableEquiv.toLp 2 ({z // z ∈ Q} → ℝ)).measurable.comp
      (measurable_pi_iff.2 fun z => (measurable_pi_apply z).sub hmm)
  have : IsProbabilityMeasure (P.map fun x : {z // z ∈ Q} → ℝ =>
      (WithLp.toLp 2 (fun z => x z - m x) : EuclideanSpace ℝ {z // z ∈ Q})) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  rw [lintegral_prod_symm _ hG'm.aemeasurable]
  calc ∫⁻ d', ∫⁻ x, G' (x, d') ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ∂(P.map fun x =>
        (WithLp.toLp 2 (fun z => x z - m x) : EuclideanSpace ℝ {z // z ∈ Q}))
      ≤ ∫⁻ d', ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))) ∂(P.map fun x =>
        (WithLp.toLp 2 (fun z => x z - m x) : EuclideanSpace ℝ {z // z ∈ Q})) := by
        refine lintegral_mono fun d' => ?_
        exact cutResponse_inner Q e hC hM hξ E a ha v₀ d'.ofLp
    _ = _ := by simp

end Frozen

/-! ### Hölder and the sum over the cut ends -/

section Holder

/-- Hölder with exponents `4/3` and `4` (§46.1.2): `E (1 + c)^{1/2} U^{1/4} ≤
(E (1 + c)^{2/3})^{3/4} (E U)^{1/4}`, with no independence of `c` and `U`. -/
private theorem cutResponse_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {c U : α → ℝ} (hc : Measurable c) (hU : Measurable U) (hc0 : ∀ w, 0 ≤ c w)
    (hU0 : ∀ w, 0 ≤ U w) :
    ∫⁻ w, ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ) * U w ^ (1 / 4 : ℝ)) ∂μ ≤
      (∫⁻ w, ENNReal.ofReal ((1 + c w) ^ (2 / 3 : ℝ)) ∂μ) ^ (3 / 4 : ℝ) *
        (∫⁻ w, ENNReal.ofReal (U w)  ∂μ) ^ (1 / 4 : ℝ) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hf : Measurable fun w => ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp ((hc.const_add 1).pow_const _)
  have hg : Measurable fun w => ENNReal.ofReal (U w ^ (1 / 4 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (hU.pow_const _)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aemeasurable hg.aemeasurable
  have e1 : ∀ w, ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ) * U w ^ (1 / 4 : ℝ)) =
      (ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (U w ^ (1 / 4 : ℝ))) := fun w =>
    ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hc0 w]) _)
  have e2 : ∀ w, ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) =
      ENNReal.ofReal ((1 + c w) ^ (2 / 3 : ℝ)) := fun w => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by linarith [hc0 w]) _) (by norm_num),
      ← Real.rpow_mul (by linarith [hc0 w])]
    norm_num
  have e3 : ∀ w, ENNReal.ofReal (U w ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = ENNReal.ofReal (U w) := fun w => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hU0 w) _) (by norm_num),
      ← Real.rpow_mul (hU0 w)]
    norm_num
  simp_rw [e1]
  simp only [Pi.mul_apply, e2, e3] at h ⊢
  convert h using 3
  norm_num

end Holder

section Identity

variable {N : ℕ} [NeZero N]

/-- Adding unit damping on `Q` subtracts `i 1_Q` from `Ĥ − E − iD − iξ`. -/
private theorem cutResponse_arg_damp (Q : Finset (Site N)) (V a : Site N → ℝ) (E ξ : ℝ) :
    scatArg (torusHam N V) (a + fun z => if z ∈ Q then 1 else 0) E ξ =
      scatArg (torusHam N V) a E ξ -
        Matrix.diagonal (fun z => if z ∈ Q then Complex.I else 0) := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ Q
    · simp [scatArg, hx]
      ring
    · simp [scatArg, hx]
  · simp [scatArg, hxy]

/-- (46.7), step 1: with `v` the response with damping `a`, `ũ` the one with damping `a + 1_Q`
and the same source, `v_Q = (1 − i G_{QQ}) ũ_Q`, hence
`Σ_{z∈Q} |v_z|² ≤ 2 (1 + ‖G_{QQ}‖_HS)² Σ_{z∈Q} |ũ_z|²`. -/
private theorem cutResponse_resolvent_bound (Q : Finset (Site N)) (V a : Site N → ℝ)
    (ha : ∀ z, 0 ≤ a z) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (k : Site N) (s : ℝ) :
    ∑ z ∈ Q, ‖(scatResolvent (torusHam N V) a E ξ *ᵥ Pi.single k (s : ℂ)) z‖ ^ 2 ≤
      2 * (1 + cutResponse_hs Q (scatResolvent (torusHam N V) a E ξ)) ^ 2 *
        ∑ z ∈ Q, ‖(scatResolvent (torusHam N V) (a + fun z => if z ∈ Q then 1 else 0) E ξ *ᵥ
          Pi.single k (s : ℂ)) z‖ ^ 2 := by
  classical
  have ha' : ∀ z, 0 ≤ (a + fun z => if z ∈ Q then (1 : ℝ) else 0) z := fun z => by
    simp only [Pi.add_apply]; split_ifs <;> linarith [ha z]
  set G := scatResolvent (torusHam N V) a E ξ with hG
  set f : Site N → ℂ := Pi.single k (s : ℂ) with hf
  set u := scatResolvent (torusHam N V) (a + fun z => if z ∈ Q then 1 else 0) E ξ *ᵥ f with hu
  set v := G *ᵥ f with hv
  set dg : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (fun z => if z ∈ Q then Complex.I else 0)
    with hdg
  have hD' : scatArg (torusHam N V) (a + fun z => if z ∈ Q then 1 else 0) E ξ *ᵥ u = f :=
    cutResponse_arg_resolvent V _ ha' E hξ f
  have hunit := scatArg_isUnit (cutResponse_ham_transpose V) ha E hξ
  have h1 : scatArg (torusHam N V) a E ξ *ᵥ u = f + dg *ᵥ u := by
    have : scatArg (torusHam N V) a E ξ =
        scatArg (torusHam N V) (a + fun z => if z ∈ Q then 1 else 0) E ξ + dg := by
      rw [cutResponse_arg_damp]; abel
    rw [this, Matrix.add_mulVec, hD']
  have h2 : u = v + G *ᵥ (dg *ᵥ u) := by
    have h3 : u = G *ᵥ (scatArg (torusHam N V) a E ξ *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hG, scatResolvent_eq, Matrix.nonsing_inv_mul _ hunit,
        Matrix.one_mulVec]
    calc u = G *ᵥ (scatArg (torusHam N V) a E ξ *ᵥ u) := h3
      _ = G *ᵥ (f + dg *ᵥ u) := by rw [h1]
      _ = v + G *ᵥ (dg *ᵥ u) := Matrix.mulVec_add _ _ _
  have h4 : ∀ z, v z = u z - Complex.I * ∑ z' ∈ Q, G z z' * u z' := by
    intro z
    have := congrFun h2 z
    have e0 : ∀ z', (dg *ᵥ u) z' = (if z' ∈ Q then Complex.I else 0) * u z' := fun z' =>
      Matrix.mulVec_diagonal _ _ _
    have e : (G *ᵥ (dg *ᵥ u)) z = Complex.I * ∑ z' ∈ Q, G z z' * u z' := by
      have e1 : (G *ᵥ (dg *ᵥ u)) z = ∑ z', G z z' * (dg *ᵥ u) z' := rfl
      rw [e1, Finset.mul_sum]
      have : ∀ z', G z z' * (dg *ᵥ u) z' =
          if z' ∈ Q then Complex.I * (G z z' * u z') else 0 := by
        intro z'; rw [e0]; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Pi.add_apply] at this
    rw [e] at this
    linear_combination -this
  set U := ∑ z ∈ Q, ‖u z‖ ^ 2 with hU
  set S := ∑ z ∈ Q, ∑ z' ∈ Q, ‖G z z'‖ ^ 2 with hS
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => sq_nonneg _
  have hc : cutResponse_hs Q G = Real.sqrt S := rfl
  have hcs : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  have hcn : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hCS : ∀ z, ‖∑ z' ∈ Q, G z z' * u z'‖ ^ 2 ≤ (∑ z' ∈ Q, ‖G z z'‖ ^ 2) * U := by
    intro z
    calc ‖∑ z' ∈ Q, G z z' * u z'‖ ^ 2 ≤ (∑ z' ∈ Q, ‖G z z'‖ * ‖u z'‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun z' _ => norm_mul _ _
      _ ≤ (∑ z' ∈ Q, ‖G z z'‖ ^ 2) * U := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hpt : ∀ z, ‖v z‖ ^ 2 ≤ 2 * ‖u z‖ ^ 2 + 2 * ((∑ z' ∈ Q, ‖G z z'‖ ^ 2) * U) := by
    intro z
    rw [h4 z]
    have h5 : ‖u z - Complex.I * ∑ z' ∈ Q, G z z' * u z'‖ ≤
        ‖u z‖ + ‖∑ z' ∈ Q, G z z' * u z'‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
    have h6 := hCS z
    have h7 := norm_nonneg (u z - Complex.I * ∑ z' ∈ Q, G z z' * u z')
    nlinarith [sq_nonneg (‖u z‖ - ‖∑ z' ∈ Q, G z z' * u z'‖), norm_nonneg (u z),
      norm_nonneg (∑ z' ∈ Q, G z z' * u z')]
  calc ∑ z ∈ Q, ‖v z‖ ^ 2 ≤ ∑ z ∈ Q, (2 * ‖u z‖ ^ 2 + 2 * ((∑ z' ∈ Q, ‖G z z'‖ ^ 2) * U)) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = 2 * U + 2 * S * U := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← hU,
          ← hS]
        ring
    _ ≤ 2 * (1 + cutResponse_hs Q G) ^ 2 * U := by
        rw [hc]
        nlinarith [mul_nonneg hcn hU0]

end Identity

section Transfer

variable {N : ℕ} [NeZero N]

/-- The Hilbert–Schmidt norm of the block of the resolvent is measurable in
(potential, strength). -/
private theorem cutResponse_meas_hs_joint (Q : Finset (Site N)) (γ : Site N → ℝ) (E ξ : ℝ) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      cutResponse_hs Q (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ) := by
  unfold cutResponse_hs
  refine Measurable.sqrt (Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun z' _ => ?_)
  exact (cutResponse_meas_inv (cutResponse_meas_arg γ E ξ) z z').norm.pow_const 2

/-- The set of nonnegative strengths is measurable. -/
private theorem cutResponse_meas_pos :
    MeasurableSet {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun z =>
    measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)

/-- (46.7), step 2: the conditional bound transfers to the exposed law.  For the eight sites
`Q` of a bond away from all slots, `E (1 + ‖G_{QQ}‖_HS)^{2/3} ≤ C (1 + M^{1/3}) · (total mass)`,
on the set of nonnegative strengths. -/
private theorem cutResponse_global {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ} (cc : CellChoice (cellSide M))
    (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)) (Q : Finset (Site N)) (hQ : Q.card = 8)
    (hB : ∀ z ∈ Q, ¬ ∃ p : candSet N (candPeriod M) c₀ × CellSlot (cellSide M),
      cellEmb N (p.1 : Site N) (slotPlane (cellSide M) p.2) = z) {C : ℝ}
    (hC : ∀ M δ : ℝ, 0 < M → 0 < δ → ∀ A : Matrix (Fin 8) (Fin 8) ℂ,
      (∀ v : Fin 8 → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) →
      ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ u, ∑ v,
            ‖(A + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))⁻¹ u v‖ ^ 2)) ^ (2 / 3 : ℝ))
            ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
          ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))))
    (hstp : ∀ z, IsProbabilityMeasure (st z)) (hM : 0 < M) {ξ : ℝ} (hξ : 0 < ξ) (E : ℝ)
    (γ : Site N → ℝ) (hγ : ∀ z, 0 ≤ γ z) :
    ∫⁻ w, Set.indicator {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z}
        (fun w => ENNReal.ofReal ((1 + cutResponse_hs Q
          (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ))) w
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
      ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))) *
        stdExposed χ M D₁ D₂ Db cc N c₀ st Set.univ := by
  classical
  have := hstp
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have hsf : ∀ c : candSet N (candPeriod M) c₀,
      SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hH : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => Set.indicator
      {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z}
      (fun w => ENNReal.ofReal ((1 + cutResponse_hs Q
        (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ))) w :=
    Measurable.indicator (ENNReal.measurable_ofReal.comp
      (((cutResponse_meas_hs_joint Q γ E ξ).const_add 1).pow_const _)) cutResponse_meas_pos
  have key := exposed_transfer (L := N) (Lc := cellSide M) (P := candPeriod M) (c₀ := c₀)
    (markProb M) (fun c => cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))
    (gaussianReal 0 (Real.toNNReal M⁻¹)) Q hB hH (H' := fun _ => 1) measurable_const
    (ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ)))) (fun w => ?_)
  · have e : stdExposed χ M D₁ D₂ Db cc N c₀ st =
        ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
        cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)).prod
        (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) := rfl
    rw [e]
    simpa only [lintegral_one] using key
  · have hprob : IsProbabilityMeasure (Measure.pi fun z : Site N =>
        if z ∈ Q then gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) := by
      have : ∀ z : Site N, IsProbabilityMeasure (if z ∈ Q then
          gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) := fun z => by
        split_ifs <;> infer_instance
      infer_instance
    simp only [lintegral_const, measure_univ, mul_one]
    by_cases hw : ∀ z, 0 ≤ w.2 z
    · have hmem : ∀ v : Site N → ℝ,
          (v, w.2) ∈ {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z} := fun v => hw
      have hind : ∀ v : Site N → ℝ, Set.indicator
          {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z}
          (fun w => ENNReal.ofReal ((1 + cutResponse_hs Q
            (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ))) (v, w.2) =
          ENNReal.ofReal ((1 + cutResponse_hs Q
            (scatResolvent (torusHam N v) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ)) := fun v =>
        Set.indicator_of_mem (hmem v) _
      simp_rw [hind]
      exact cutResponse_frozen Q hQ hC hM hξ E (w.2 + γ)
        (fun z => add_nonneg (hw z) (hγ z)) w.1
    · have hmem : ∀ v : Site N → ℝ,
          (v, w.2) ∉ {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z} := fun v => hw
      have hind : ∀ v : Site N → ℝ, Set.indicator
          {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z}
          (fun w => ENNReal.ofReal ((1 + cutResponse_hs Q
            (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ))) (v, w.2) = 0 :=
        fun v => Set.indicator_of_notMem (hmem v) _
      simp_rw [hind]
      simp

end Transfer

section Chain

/-- (46.7), steps 5: from `s ≤ 2 (1 + c)² U` almost everywhere, Hölder gives
`E s^{1/4} ≤ 2^{1/4} (E (1 + c)^{2/3})^{3/4} (E U)^{1/4}`. -/
private theorem cutResponse_chain {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {c U s : α → ℝ} (hc : Measurable c) (hU : Measurable U) (hc0 : ∀ w, 0 ≤ c w)
    (hU0 : ∀ w, 0 ≤ U w) (hs0 : ∀ᵐ w ∂μ, 0 ≤ s w)
    (hsV : ∀ᵐ w ∂μ, s w ≤ 2 * (1 + c w) ^ 2 * U w) {G B : ℝ≥0∞}
    (hG : ∫⁻ w, ENNReal.ofReal ((1 + c w) ^ (2 / 3 : ℝ)) ∂μ ≤ G)
    (hB : ∫⁻ w, ENNReal.ofReal (U w) ∂μ ≤ B) :
    ∫⁻ w, ENNReal.ofReal (s w ^ (1 / 4 : ℝ)) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) * (G ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by
  have hpt : ∀ᵐ w ∂μ, ENNReal.ofReal (s w ^ (1 / 4 : ℝ)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) *
      ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ) * U w ^ (1 / 4 : ℝ)) := by
    filter_upwards [hs0, hsV] with w h0 h1
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1c : 0 ≤ 1 + c w := by linarith [hc0 w]
    calc s w ^ (1 / 4 : ℝ) ≤ (2 * (1 + c w) ^ 2 * U w) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow h0 h1 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((1 + c w) ^ (1 / 2 : ℝ) * U w ^ (1 / 4 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (hU0 w), Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (1 + c w) 2, ← Real.rpow_mul h1c]
          norm_num
          ring
  calc ∫⁻ w, ENNReal.ofReal (s w ^ (1 / 4 : ℝ)) ∂μ
      ≤ ∫⁻ w, ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ) * U w ^ (1 / 4 : ℝ)) ∂μ :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) * ∫⁻ w,
          ENNReal.ofReal ((1 + c w) ^ (1 / 2 : ℝ) * U w ^ (1 / 4 : ℝ)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) * (G ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by
        gcongr
        refine (cutResponse_holder μ hc hU hc0 hU0).trans ?_
        gcongr

end Chain

section Numerics

/-- The exponent rows of (46.7): with `N^{-10⁷}` for the absorption at `o`, a prefactor
`A ≤ N` and a moment constant `G₀ ≤ N`, the fourth root is at most `N^{-2400000}`. -/
private theorem cutResponse_numeric {X A G₀ : ℝ} (hX : 2 ≤ X) (hA0 : 0 ≤ A) (hA : A ≤ X)
    (hG0 : 0 ≤ G₀) (hG : G₀ ≤ X) :
    ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) * (ENNReal.ofReal G₀ ^ (3 / 4 : ℝ) *
      ENNReal.ofReal (A * X ^ (-(10000000 : ℝ)) + X ^ (-(10000000 : ℝ))) ^ (1 / 4 : ℝ)) ≤
    ENNReal.ofReal (X ^ (-(2400000 : ℝ))) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hp0 : 0 ≤ X ^ (-(10000000 : ℝ)) := Real.rpow_nonneg hX0.le _
  have e1 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ X := calc
    (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2
    _ ≤ X := hX
  have e2 : G₀ ^ (3 / 4 : ℝ) ≤ X := calc
    G₀ ^ (3 / 4 : ℝ) ≤ X ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hG0 hG (by norm_num)
    _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    _ = X := Real.rpow_one X
  have e3 : A * X ^ (-(10000000 : ℝ)) + X ^ (-(10000000 : ℝ)) ≤ X ^ (2 - 10000000 : ℝ) := by
    have h1 : A + 1 ≤ X ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hp0
    rw [← Real.rpow_add hX0] at h2
    calc A * X ^ (-(10000000 : ℝ)) + X ^ (-(10000000 : ℝ)) =
        (A + 1) * X ^ (-(10000000 : ℝ)) := by ring
      _ ≤ X ^ (2 + -(10000000 : ℝ)) := h2
      _ = X ^ (2 - 10000000 : ℝ) := by norm_num
  have e4 : (A * X ^ (-(10000000 : ℝ)) + X ^ (-(10000000 : ℝ))) ^ (1 / 4 : ℝ) ≤
      X ^ ((2 - 10000000) / 4 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) e3 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hX0.le]; norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg hG0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hG0 _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ) ^ (1 / 4 : ℝ) * (G₀ ^ (3 / 4 : ℝ) *
        (A * X ^ (-(10000000 : ℝ)) + X ^ (-(10000000 : ℝ))) ^ (1 / 4 : ℝ)) ≤
      X * (X * X ^ ((2 - 10000000) / 4 : ℝ)) := by
        gcongr
    _ = X ^ ((10 - 10000000) / 4 : ℝ) := by
        have h1 : X ^ (1 + (2 - 10000000) / 4 : ℝ) = X * X ^ ((2 - 10000000) / 4 : ℝ) := by
          rw [Real.rpow_add hX0, Real.rpow_one]
        have h2 : X ^ (1 + (1 + (2 - 10000000) / 4) : ℝ) =
            X * X ^ (1 + (2 - 10000000) / 4 : ℝ) := by
          rw [Real.rpow_add hX0 1 (1 + (2 - 10000000) / 4), Real.rpow_one]
        rw [← h1, ← h2]
        norm_num
    _ ≤ X ^ (-(2400000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)

end Numerics

section Term

variable {N : ℕ} [NeZero N]

/-- The modulus of one entry of the response: `|(G √a_k e_k)_y|² = a_k |G_{yk}|²`. -/
private theorem cutResponse_entry_sq (G : Matrix (Site N) (Site N) ℂ) (k y : Site N) {a : ℝ}
    (ha : 0 ≤ a) :
    ‖(G *ᵥ Pi.single k ((Real.sqrt a : ℝ) : ℂ)) y‖ ^ 2 = a * ‖G y k‖ ^ 2 := by
  rw [cutResponse_mulVec_single, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt ha]
  ring

/-- (46.7), steps 1–6 for one pair `(y, k)` of a cut end and an input: for the eight sites `Q`
of a bond containing `y`, if the unit-damped mass on `Q` has mean at most `A N^{-10⁷} + N^{-10⁷}`
and `E (1 + ‖G_{QQ}‖_HS)^{2/3}` is at most `2 C (1 + M^{1/3})`, then
`E (a_k |G_{yk}|²)^{1/4} ≤ N^{-2400000}`. -/
private theorem cutResponse_term {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ} (cc : CellChoice (cellSide M))
    (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)) (Q : Finset (Site N)) (hQ : Q.card = 8)
    (hB : ∀ z ∈ Q, ¬ ∃ p : candSet N (candPeriod M) c₀ × CellSlot (cellSide M),
      cellEmb N (p.1 : Site N) (slotPlane (cellSide M) p.2) = z) {C : ℝ}
    (hC : ∀ M δ : ℝ, 0 < M → 0 < δ → ∀ A : Matrix (Fin 8) (Fin 8) ℂ,
      (∀ v : Fin 8 → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) →
      ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ u, ∑ v,
            ‖(A + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))⁻¹ u v‖ ^ 2)) ^ (2 / 3 : ℝ))
            ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
          ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))))
    (hstp : ∀ z, IsProbabilityMeasure (st z)) (hM : 0 < M) {ξ : ℝ} (hξ : 0 < ξ) (E : ℝ)
    (γ : Site N → ℝ) (hγ : ∀ z, 0 ≤ γ z)
    (hae : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, ∀ z, 0 ≤ w.2 z)
    (hμ2 : stdExposed χ M D₁ D₂ Db cc N c₀ st Set.univ ≤ 2) (k y : Site N) (hy : y ∈ Q)
    {X A : ℝ} (hX : 2 ≤ X) (hA0 : 0 ≤ A) (hA : A ≤ X) (hCg0 : 0 ≤ C * (1 + M ^ (1 / 3 : ℝ)))
    (hCg : 2 * (C * (1 + M ^ (1 / 3 : ℝ))) ≤ X)
    (hU : ∫⁻ w, ENNReal.ofReal (∑ z ∈ Q, ‖(scatResolvent (torusHam N w.1)
        (w.2 + γ + fun z => if z ∈ Q then 1 else 0) E ξ *ᵥ
          Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) z‖ ^ 2)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
      ENNReal.ofReal (A * X ^ (-(10000000 : ℝ)) + X ^ (-(10000000 : ℝ)))) :
    ∫⁻ w, ENNReal.ofReal (((w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E ξ y k‖ ^ 2) ^
        (1 / 4 : ℝ)) ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
      ENNReal.ofReal (X ^ (-(2400000 : ℝ))) := by
  classical
  set μ := stdExposed χ M D₁ D₂ Db cc N c₀ st with hμ
  set Cg := C * (1 + M ^ (1 / 3 : ℝ)) with hCgdef
  have hmU : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ∑ z ∈ Q,
      ‖(scatResolvent (torusHam N w.1) (w.2 + γ + fun z => if z ∈ Q then 1 else 0) E ξ *ᵥ
        Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) z‖ ^ 2 := by
    simp only [add_assoc]
    refine Finset.measurable_sum _ fun z _ => ?_
    refine Measurable.pow_const (Measurable.norm ?_) 2
    exact cutResponse_meas_vec (γ + fun z => if z ∈ Q then 1 else 0) γ E ξ k z
  have hglob := cutResponse_global (χ := χ) (D₁ := D₁) (D₂ := D₂) (Db := Db) cc c₀ st Q hQ hB hC
    hstp hM hξ E γ hγ
  have hG : ∫⁻ w, ENNReal.ofReal ((1 + cutResponse_hs Q
      (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (2 * Cg) := by
    have e : ∫⁻ w, ENNReal.ofReal ((1 + cutResponse_hs Q
        (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ)) ∂μ =
        ∫⁻ w, Set.indicator {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z}
          (fun w => ENNReal.ofReal ((1 + cutResponse_hs Q
            (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ)) ^ (2 / 3 : ℝ))) w ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with w hw
      rw [Set.indicator_of_mem
        (show w ∈ {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z} from hw)]
    rw [e]
    refine hglob.trans ?_
    calc ENNReal.ofReal Cg * μ Set.univ ≤ ENNReal.ofReal Cg * 2 := by gcongr
      _ = ENNReal.ofReal (2 * Cg) := by
          rw [ENNReal.ofReal_mul (p := 2) (q := Cg) (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
  have hchain := cutResponse_chain μ (c := fun w => cutResponse_hs Q
      (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ))
    (U := fun w => ∑ z ∈ Q, ‖(scatResolvent (torusHam N w.1)
        (w.2 + γ + fun z => if z ∈ Q then 1 else 0) E ξ *ᵥ
          Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) z‖ ^ 2)
    (s := fun w => (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E ξ y k‖ ^ 2)
    (cutResponse_meas_hs_joint Q γ E ξ) hmU (fun w => Real.sqrt_nonneg _)
    (fun w => Finset.sum_nonneg fun z _ => sq_nonneg _) ?_ ?_ hG hU
  · refine hchain.trans ?_
    exact cutResponse_numeric hX hA0 hA (by positivity) hCg
  · filter_upwards [hae] with w hw
    exact mul_nonneg (add_nonneg (hw k) (hγ k)) (sq_nonneg _)
  · filter_upwards [hae] with w hw
    have ha : ∀ z, 0 ≤ (w.2 + γ) z := fun z => add_nonneg (hw z) (hγ z)
    have h1 := cutResponse_resolvent_bound Q w.1 (w.2 + γ) ha E hξ k (Real.sqrt ((w.2 + γ) k))
    have h2 := cutResponse_entry_sq (scatResolvent (torusHam N w.1) (w.2 + γ) E ξ) k y (ha k)
    rw [← h2]
    refine le_trans ?_ h1
    exact Finset.single_le_sum (f := fun z => ‖(scatResolvent (torusHam N w.1) (w.2 + γ) E ξ *ᵥ
      Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) z‖ ^ 2) (fun z _ => sq_nonneg _) hy

end Term

section Eight

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem cutResponse_zmod_eq (hN : 4 ≤ N) {m n : ℤ} (hm : -1 ≤ m ∧ m ≤ 2)
    (hn : -1 ≤ n ∧ n ≤ 2) (h : (m : ZMod N) = n) : m = n := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h0 := Int.eq_zero_of_abs_lt_dvd h (by
    rw [abs_lt]; constructor <;> omega)
  omega

omit [NeZero N] in
private theorem cutResponse_cast_inj (hN : 4 ≤ N) (x : Site N) {σ : ℤ × ℤ → ℤ × ℤ}
    (hσ : Function.Injective (σ ∘ eightSite_off))
    (hb : ∀ j, -1 ≤ (σ (eightSite_off j)).1 ∧ (σ (eightSite_off j)).1 ≤ 2 ∧
      -1 ≤ (σ (eightSite_off j)).2 ∧ (σ (eightSite_off j)).2 ≤ 2) :
    Function.Injective fun j => x + eightSite_cast N (σ (eightSite_off j)) := by
  intro i j h
  simp only [add_right_inj, eightSite_cast, Prod.mk.injEq] at h
  apply hσ
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hb i
  obtain ⟨hj1, hj2, hj3, hj4⟩ := hb j
  exact Prod.ext (cutResponse_zmod_eq hN ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ h.1)
    (cutResponse_zmod_eq hN ⟨hi3, hi4⟩ ⟨hj3, hj4⟩ h.2)

/-- For `N ≥ 4` the bond `x, y` has eight distinct sites in its neighbourhood (§39.3.1). -/
private theorem cutResponse_card (hN : 4 ≤ N) (x y : Site N)
    (hy : y = x + (1, 0) ∨ y = x + (0, 1)) : (bondNbhd N x y).card = 8 := by
  rcases hy with rfl | rfl
  · have hinj := cutResponse_cast_inj hN x (σ := id) (by decide) (by decide)
    have himg : bondNbhd N x (x + (1, 0)) = Finset.univ.image fun j =>
        x + eightSite_cast N (id (eightSite_off j)) := by
      ext z
      simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Sum.exists, Fin.exists_fin_succ, eightSite_off, eightSite_cast,
        Sum.elim_inl, Sum.elim_inr, IsEmpty.exists_iff, or_false, id]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Fin.succ_zero_eq_one, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        Prod.mk_zero_zero, add_zero, sub_eq_add_neg, Prod.neg_mk, neg_zero, add_assoc,
        Prod.mk_add_mk, one_add_one_eq_two, zero_add, add_neg_cancel, Prod.fst_zero,
        Prod.snd_zero, @eq_comm _ z]
      tauto
    rw [himg, Finset.card_image_of_injective _ hinj]
    simp
  · have hinj := cutResponse_cast_inj hN x (σ := Prod.swap) (by decide) (by decide)
    have himg : bondNbhd N x (x + (0, 1)) = Finset.univ.image fun j =>
        x + eightSite_cast N (Prod.swap (eightSite_off j)) := by
      ext z
      simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Sum.exists, Fin.exists_fin_succ, eightSite_off, eightSite_cast,
        Sum.elim_inl, Sum.elim_inr, IsEmpty.exists_iff, or_false, Prod.swap]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Fin.succ_zero_eq_one, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        Prod.mk_zero_zero, add_zero, sub_eq_add_neg, Prod.neg_mk, neg_zero, add_assoc,
        Prod.mk_add_mk, one_add_one_eq_two, zero_add, add_neg_cancel, Prod.fst_zero,
        Prod.snd_zero, @eq_comm _ z]
      tauto
    rw [himg, Finset.card_image_of_injective _ hinj]
    simp

end Eight

section Slots

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- The embedding of the plane about `o` does not increase distances. -/
private theorem cutResponse_emb_dist (o : Site L) (p p' : Plane) :
    torusDist (cellEmb L o p) (cellEmb L o p') ≤ planeDist p p' := by
  simp only [torusDist, cellEmb, planeDist, Prod.fst_add, Prod.snd_add, cutResponse_cyc_add]
  exact max_le_max (cutResponse_cyc_intCast_le _ _) (cutResponse_cyc_intCast_le _ _)

/-- A slot point is within `10 L_c + 1` of its candidate on the torus. -/
private theorem cutResponse_slot_near (hLc : 1 ≤ Lc) (c : Site L) (s : CellSlot Lc) :
    torusDist (cellEmb L c (slotPlane Lc s)) c ≤ 10 * Lc + 1 := by
  have h := cutResponse_emb_dist c (slotPlane Lc s) 0
  have e0 : cellEmb L c 0 = c := by simp [cellEmb]
  rw [e0] at h
  exact h.trans (cutResponse_slot_dist Lc hLc s)

/-- Sites farther than `10 L_c + 1` from every candidate are not slot points. -/
private theorem cutResponse_slot_far (hLc : 1 ≤ Lc) {Q : Finset (Site L)}
    (hQ : ∀ z ∈ Q, ∀ o' ∈ candSet L P c₀, 10 * Lc + 1 < torusDist z o') :
    ∀ z ∈ Q, ¬ ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z := by
  rintro z hz ⟨⟨⟨c, hc⟩, s⟩, hp⟩
  have h := cutResponse_slot_near hLc c s
  dsimp only at hp h
  rw [hp] at h
  have := hQ z hz c hc
  omega

end Slots

section Sum

/-- The fourth root of a double sum is at most the double sum of the fourth roots, so the mean
of the former is at most `|S₁| |S₂|` times a common bound for the means of the latter (§46.1.2,
step 6). -/
private theorem cutResponse_sum {α ι κ : Type*} [MeasurableSpace α] (μ : Measure α)
    (S₁ : Finset ι) (S₂ : Finset κ) (s : ι → κ → α → ℝ) (hsm : ∀ y k, Measurable (s y k))
    (hs0 : ∀ᵐ w ∂μ, ∀ y k, 0 ≤ s y k w) {ε : ℝ≥0∞}
    (hterm : ∀ y ∈ S₁, ∀ k ∈ S₂, ∫⁻ w, ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)) ∂μ ≤ ε) :
    ∫⁻ w, ENNReal.ofReal ((∑ y ∈ S₁, ∑ k ∈ S₂, s y k w) ^ (1 / 4 : ℝ)) ∂μ ≤
      (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞) * ε := by
  have hpt : ∀ᵐ w ∂μ, ENNReal.ofReal ((∑ y ∈ S₁, ∑ k ∈ S₂, s y k w) ^ (1 / 4 : ℝ)) ≤
      ∑ y ∈ S₁, ∑ k ∈ S₂, ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)) := by
    filter_upwards [hs0] with w hw
    have h1 : 0 ≤ ∑ y ∈ S₁, ∑ k ∈ S₂, s y k w :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ => hw y k
    rw [← ENNReal.ofReal_rpow_of_nonneg h1 (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun k _ => hw y k]
    refine (ENNReal.rpow_sum_le_sum_rpow _ _ (by norm_num) (by norm_num)).trans
      (Finset.sum_le_sum fun y _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hw y k]
    refine (ENNReal.rpow_sum_le_sum_rpow _ _ (by norm_num) (by norm_num)).trans
      (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    exact ENNReal.ofReal_rpow_of_nonneg (hw y k) (by norm_num)
  calc ∫⁻ w, ENNReal.ofReal ((∑ y ∈ S₁, ∑ k ∈ S₂, s y k w) ^ (1 / 4 : ℝ)) ∂μ
      ≤ ∫⁻ w, ∑ y ∈ S₁, ∑ k ∈ S₂, ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)) ∂μ :=
        lintegral_mono_ae hpt
    _ = ∑ y ∈ S₁, ∑ k ∈ S₂, ∫⁻ w, ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)) ∂μ := by
        have hm : ∀ y k, Measurable fun w => ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)) :=
          fun y k => ENNReal.measurable_ofReal.comp ((hsm y k).pow_const _)
        rw [lintegral_finsetSum S₁
          (f := fun y w => ∑ k ∈ S₂, ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)))
          (fun y _ => Finset.measurable_sum _ fun k _ => hm y k)]
        refine Finset.sum_congr rfl fun y _ => ?_
        exact lintegral_finsetSum S₂ (f := fun k w => ENNReal.ofReal (s y k w ^ (1 / 4 : ℝ)))
          (fun k _ => hm y k)
    _ ≤ ∑ y ∈ S₁, ∑ k ∈ S₂, ε :=
        Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun k hk => hterm y hy k hk
    _ = (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞) * ε := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

end Sum

section Count

variable {N : ℕ} [NeZero N]

/-- The entries `a_k |G_{yk}|²` of the response are measurable in (potential, strength). -/
private theorem cutResponse_meas_s (γ : Site N → ℝ) (E ξ : ℝ) (y k : Site N) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E ξ y k‖ ^ 2 := by
  refine Measurable.mul ?_
    ((cutResponse_meas_inv (cutResponse_meas_arg γ E ξ) y k).norm.pow_const 2)
  simp only [Pi.add_apply]
  exact ((measurable_pi_apply k).comp measurable_snd).add_const _

/-- At most `N²` sites. -/
private theorem cutResponse_card_le (S : Finset (Site N)) : S.card ≤ N ^ 2 := by
  refine (Finset.card_le_univ S).trans (le_of_eq ?_)
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The count of (46.7): `N² · N² · N^{-2400000} ≤ N^{-2000000}`. -/
private theorem cutResponse_count (S₁ S₂ : Finset (Site N)) {X : ℝ} (hX : 2 ≤ X)
    (hN : (N : ℝ) = X) :
    (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞) * ENNReal.ofReal (X ^ (-(2400000 : ℝ))) ≤
      ENNReal.ofReal (X ^ (-(2000000 : ℝ))) := by
  have hX0 : 0 < X := by linarith
  have h1 : (S₁.card : ℝ) ≤ X ^ 2 := by
    have := cutResponse_card_le S₁
    rw [← hN]; exact_mod_cast this
  have h2 : (S₂.card : ℝ) ≤ X ^ 2 := by
    have := cutResponse_card_le S₂
    rw [← hN]; exact_mod_cast this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : 0 ≤ X ^ (-(2400000 : ℝ)) := Real.rpow_nonneg hX0.le _
  calc (S₁.card : ℝ) * S₂.card * X ^ (-(2400000 : ℝ)) ≤ X ^ 2 * X ^ 2 * X ^ (-(2400000 : ℝ)) := by
        gcongr
    _ = X ^ (4 + -(2400000 : ℝ)) := by
        rw [Real.rpow_add hX0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
    _ ≤ X ^ (-(2000000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end Count

section Prefactor

/-- The prefactor `e^{P}/q` of (39.5), `q = σ²(τ + (1 − τ) e^{−T})`, `σ = e^{−P}`, is at most
`e^{3P + T}`. -/
private theorem cutResponse_prefactor {P τ T X : ℝ} (hX : 0 < X) (hT0 : 0 ≤ T) (hτ0 : 0 ≤ τ)
    (hlog : 3 * P + T ≤ Real.log X) :
    0 ≤ Real.exp (1 * P) / (Real.exp (-P) ^ 2 * (τ + (1 - τ) * Real.exp (-T))) ∧
      Real.exp (1 * P) / (Real.exp (-P) ^ 2 * (τ + (1 - τ) * Real.exp (-T))) ≤ X := by
  set q : ℝ := Real.exp (-P) ^ 2 * (τ + (1 - τ) * Real.exp (-T)) with hq
  have hqlo : Real.exp (-(2 * P) - T) ≤ q := by
    have h1 : Real.exp (-T) ≤ τ + (1 - τ) * Real.exp (-T) := by
      have : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    have h2 : Real.exp (-P) ^ 2 = Real.exp (-(2 * P)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hq, h2, Real.exp_sub]
    rw [Real.exp_neg T, ← div_eq_mul_inv] at h1 ⊢
    have h3 : 0 < Real.exp (-(2 * P)) := Real.exp_pos _
    calc Real.exp (-(2 * P)) / Real.exp T =
        Real.exp (-(2 * P)) * (1 / Real.exp T) := by ring
      _ ≤ Real.exp (-(2 * P)) * (τ + (1 - τ) * (1 / Real.exp T)) := by
          gcongr; simpa [div_eq_mul_inv] using h1
      _ = _ := by ring
  have hq0 : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hqlo
  refine ⟨div_nonneg (Real.exp_pos _).le hq0.le, ?_⟩
  rw [div_le_iff₀ hq0]
  calc Real.exp (1 * P) = Real.exp (3 * P + T) * Real.exp (-(2 * P) - T) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ X * q := by
        gcongr
        calc Real.exp (3 * P + T) ≤ Real.exp (Real.log X) := Real.exp_le_exp.2 hlog
          _ = X := Real.exp_log hX

end Prefactor

section FarLe

variable {N : ℕ} [NeZero N]

/-- The absorption at a single site `o` in the far region is at most the far absorption:
`E a_o |v_o|² ≤ E Σ_{ν ≥ t} (δ + a_y) |v_y|²` when `t ≤ ν o` and the strengths are
nonnegative. -/
private theorem cutResponse_far_le (μ : Measure ((Site N → ℝ) × (Site N → ℝ))) (E δ : ℝ)
    (hδ : 0 < δ) (γ ν : Site N → ℝ) (hγ : ∀ z, 0 ≤ γ z) (k o : Site N) (t₀ : ℝ)
    (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z) (ho : t₀ ≤ ν o) :
    ∫⁻ w, ENNReal.ofReal (w.2 o * ‖(scatResolvent (torusHam N w.1) (w.2 + γ) E δ *ᵥ
        Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) o‖ ^ 2) ∂μ ≤
      farAbsorb μ E δ γ ν k t₀ := by
  unfold farAbsorb
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with w hw
  refine ENNReal.ofReal_le_ofReal ?_
  have hmem : o ∈ Finset.univ.filter (fun y => t₀ ≤ ν y) := by simp [ho]
  refine le_trans ?_ (Finset.single_le_sum (f := fun y => (δ + (w.2 + γ) y) *
    ‖(scatResolvent (torusHam N w.1) (w.2 + γ) E δ *ᵥ
      Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) y‖ ^ 2)
    (fun y _ => mul_nonneg (by simp only [Pi.add_apply]; linarith [hw y, hγ y]) (sq_nonneg _))
    hmem)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [Pi.add_apply]
  linarith [hγ o]

end FarLe

/-- (46.7): `E ‖1_{W_c} G_δ U_J‖_HS^{1/2} ≤ N^{-2·10⁴B}` for `J = X` at the cut
`l = 2.75h` and for `J = {j}` at the cut `l = 3.25h`, `δ = N^{-10⁴B}`. -/
theorem cut_response {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN →
      0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
      ∀ (J : Finset (Site N)) (t : ℝ), (J = insert i P' ∧ t = 2.75 * h) ∨
          (J = {j} ∧ t = 3.25 * h) →
        ∫⁻ w, ENNReal.ofReal ((∑ y ∈ cutEnds
            (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) t, ∑ k ∈ J,
            (w.2 + probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) k *
              ‖scatResolvent (torusHam N w.1) (w.2 + probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
                cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) y k‖ ^ 2) ^ (1 / 4 : ℝ))
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h) ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(2000000 : ℝ))) := by
  obtain ⟨D₂a, hsb⟩ := screen_band hK
  obtain ⟨D₂b, hbm⟩ := bond_mass hK
  obtain ⟨Cc, hCc, hCall⟩ := cond_inverse_tail
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨max (max D₂a D₂b) (2 * C₀ + 5), fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  have hD2a : D₂a ≤ D₂ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD₂)
  have hD2b : D₂b ≤ D₂ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD₂)
  have hD2c : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  obtain ⟨M₁, hM₁⟩ := hsb D₂ hD2a CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := hbm D₂ hD2b 1 1000000 10000000 one_pos (by norm_num) (by norm_num) CT CN
    cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₃, hdom⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD2c hDb
  obtain ⟨M₄, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₅, hbig⟩ := cutResponse_big
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ (max (4 * Cc) 2)), fun M hM Y hY1 hY2 cc τ T n
    N _ hS c₀ i j hfree h hh1 hh2 hij P' hP' J t hJ => ?_⟩
  obtain ⟨⟨⟨hM1, hM2⟩, hM3, hM4⟩, hM5, hM6, hM7⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, hrow3, -, hM4N, h26, -, hK9, -⟩ := hcs M hM4 Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, hPL, hLc, hn⟩ := cutResponse_setting hM7 hCT hS hK9
  have hS' := hS
  obtain ⟨hadm, -, -, hN, hT, -⟩ := hS'
  rw [← hN] at hM4N h26 hrow3
  rw [← hT] at hrow3
  have hM0 : 0 < M := by linarith
  have hM1' : 1 ≤ M := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN2 : (2 : ℝ) ≤ N := le_trans (by norm_num) h26
  have hN4 : 4 ≤ N := by exact_mod_cast (show (4 : ℝ) ≤ N by linarith)
  have hhL : (10 : ℝ) ^ 6 * cellSide M ≤ h :=
    (hbig M hM5).trans (cutResponse_h_ge hM1' hM4N hh1)
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
  have hPs : candPeriod M = 100 * cellSide M := rfl
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hh0 : 0 < h := by linarith
  -- the statuses of the mask
  have hstp : ∀ z, IsProbabilityMeasure
      (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z) := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).1
  have hst0 : ∀ z, ∀ᵐ p ∂maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z,
      0 ≤ p.1 := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).2
  have hmask : ∀ o ∈ candSet N (candPeriod M) c₀, 2 * h ≤ torusDist i o →
      (torusDist i o : ℝ) ≤ 4 * h →
      maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) o =
        clockStatus χ (shiftCut M) (markProb M) τ n T := by
    intro o ho h1 h2
    have hmem : o ∈ P' ∪ annulus (candPeriod M) c₀ i h :=
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ho, h1, h2⟩)
    simp [maskStatus, stageStatus, hmem]
  set st := maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) with hst
  have hμ : maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h) =
      stdExposed χ M D₁ D₂ Db cc N c₀ st := rfl
  rw [hμ]
  -- the exposed law
  have := hstp
  obtain ⟨-, hdomx⟩ := hdom M hM3 cc hadm N hPL c₀ st hstp
  have hμ2 : stdExposed χ M D₁ D₂ Db cc N c₀ st Set.univ ≤ 2 := by
    obtain ⟨ν, hνf, hν, hle⟩ := hdomx i
    refine (hle Set.univ).trans ?_
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := gaussianReal (0 : ℝ) (Real.toNNReal M⁻¹)), mul_one]
    exact hν.trans (by norm_num)
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have hae : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, ∀ z, 0 ≤ w.2 z :=
    cutResponse_ae_str (P := candPeriod M) c₀ M (markProb M) hσ0.le _ st hst0
  -- notation
  set δ : ℝ := (N : ℝ) ^ (-(1000000 : ℝ)) with hδdef
  set γ : Site N → ℝ := probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) with hγdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN0 _
  have hγ0 : ∀ z, 0 ≤ γ z := fun z => by
    simp only [hγdef, probeVec]
    split_ifs
    · exact (Real.rpow_pos_of_pos hN0 _).le
    · exact le_rfl
  have hγz : ∀ z, γ z ≠ 0 → z = i ∨ z = j := fun z h => by
    by_contra hcon
    simp [hγdef, probeVec, hcon] at h
  -- the far absorption (screen_band)
  obtain ⟨hband1, hband2, -⟩ := hM₁ M hM1 Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP'
  -- the constants
  have hP0 : 0 ≤ transP M := by rw [transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hpre : 0 ≤ Real.exp (1 * transP M) /
        (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T))) ∧
      Real.exp (1 * transP M) / (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T))) ≤ (N : ℝ) :=
    cutResponse_prefactor (X := (N : ℝ)) hN0 hT0 hτ0 (by linarith)
  have hCg0 : 0 ≤ Cc * (1 + M ^ (1 / 3 : ℝ)) :=
    mul_nonneg hCc.le (by have := Real.rpow_nonneg hM0.le (1 / 3 : ℝ); linarith)
  have hCg : 2 * (Cc * (1 + M ^ (1 / 3 : ℝ))) ≤ (N : ℝ) := by
    have h1 : M ^ (1 / 3 : ℝ) ≤ M := Real.rpow_le_self_of_one_le hM1' (by norm_num)
    have h2 : 4 * Cc ≤ M ^ 3 := le_trans hM6 (le_self_pow₀ hM1' (by norm_num))
    have h3 : M ^ 4 = M * M ^ 3 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hM0.le, hCc]
  have hX70 : 0 ≤ (N : ℝ) ^ (-(10000000 : ℝ)) := Real.rpow_nonneg hN0.le _
  -- the inputs
  have hcasek : ∀ k ∈ J, (t = 2.75 * h ∧ (torusDist i k : ℝ) ≤ h) ∨ (t = 3.25 * h ∧ k = j) := by
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro k hk
      left
      refine ⟨rfl, ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · have : torusDist k k = 0 := by simp [torusDist, cyclicDist]
        rw [this]; exact_mod_cast hh0.le
      · exact (Finset.mem_filter.1 (Finset.mem_inter.1 (hP' hk)).2).2
    · intro k hk
      exact Or.inr ⟨rfl, Finset.mem_singleton.1 hk⟩
  have hlev : ∀ o ∈ candSet N (candPeriod M) c₀,
      (tileLevel (cellSide M) (candPeriod M) c₀ i o : ℝ) = torusDist i o := by
    intro o ho
    have e : tileCentre (cellSide M) (candPeriod M) c₀ o = o :=
      cutResponse_tc_self (L := N) hLc hPL ho
    simp only [tileLevel, e]
  have hfarE : ∀ k ∈ J, ∀ o ∈ candSet N (candPeriod M) c₀,
      ((t = 2.75 * h ∧ 2.75 * h ≤ (torusDist i o : ℝ)) ∨
        (t = 3.25 * h ∧ (torusDist i o : ℝ) ≤ 3.25 * h)) →
      ∫⁻ w, ENNReal.ofReal (w.2 o * ‖(scatResolvent (torusHam N w.1) (w.2 + γ) cc.E δ *ᵥ
        Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) o‖ ^ 2)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤ ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ))) := by
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro k hk o ho hlv'
      have h275 : 2.75 * h ≤ (torusDist i o : ℝ) := by
        rcases hlv' with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact h1
        · exfalso; norm_num at h1; linarith
      refine (cutResponse_far_le _ cc.E δ hδ γ
        (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) hγ0 k o (2.75 * h) hae
        (by simp only [hlev o ho]; exact h275)).trans ?_
      exact hband1 k hk
    · intro k hk o ho hlv'
      have hkj : k = j := Finset.mem_singleton.1 hk
      subst hkj
      have h325 : (torusDist i o : ℝ) ≤ 3.25 * h := by
        rcases hlv' with ⟨h1, -⟩ | ⟨-, h1⟩
        · exfalso; norm_num at h1; linarith
        · exact h1
      refine (cutResponse_far_le _ cc.E δ hδ γ
        (fun y => -(tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) hγ0 k o (-(3.25 * h)) hae
        (by simp only [hlev o ho]; linarith)).trans ?_
      exact hband2
  -- one term of the sum
  have hpair : ∀ y ∈ cutEnds (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) t,
      ∀ k ∈ J, ∫⁻ w, ENNReal.ofReal (((w.2 + γ) k *
        ‖scatResolvent (torusHam N w.1) (w.2 + γ) cc.E δ y k‖ ^ 2) ^ (1 / 4 : ℝ))
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤ ENNReal.ofReal ((N : ℝ) ^ (-(2400000 : ℝ))) := by
    intro y hy k hk
    obtain ⟨a, e, o, he, hya, hoann, hoa, hQ, hk80, hi80, hj80, hlv'⟩ :=
      cutResponse_geom hPs hLc hPL hhL c₀ i j k hij (hcasek k hk) hy
    have hbond : a + e = a + (1, 0) ∨ a + e = a + (0, 1) := by
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hQ8 := cutResponse_card hN4 a (a + e) hbond
    have hB := cutResponse_slot_far (P := candPeriod M) (c₀ := c₀) hLc hQ
    have ho : o ∈ candSet N (candPeriod M) c₀ := (Finset.mem_filter.1 hoann).1
    have ho1 : 2 * h ≤ (torusDist i o : ℝ) := ((Finset.mem_filter.1 hoann).2).1
    have ho2 : (torusDist i o : ℝ) ≤ 4 * h := ((Finset.mem_filter.1 hoann).2).2
    have hsto := hmask o ho ho1 ho2
    have hkγ : ∀ z, k = z ∨ γ z ≠ 0 → 80 * cellSide M + 1 < torusDist z o := by
      intro z hz
      rcases hz with rfl | hz
      · exact hk80
      · rcases hγz z hz with rfl | rfl
        · exact hi80
        · exact hj80
    have hbm' := hM₂ M hM2 Y hY1 hY2 cc τ T n N hS c₀ st hstp hst0 o ho hsto a (a + e) hbond hoa
      hQ k γ hγ0 hkγ
    have hF := hfarE k hk o ho hlv'
    have hU : ∫⁻ w, ENNReal.ofReal (∑ z ∈ bondNbhd N a (a + e), ‖(scatResolvent (torusHam N w.1)
        (w.2 + γ + fun z => if z ∈ bondNbhd N a (a + e) then 1 else 0) cc.E δ *ᵥ
          Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) z‖ ^ 2)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
        ENNReal.ofReal (Real.exp (1 * transP M) / (markProb M ^ 2 *
          (τ + (1 - τ) * Real.exp (-T))) * (N : ℝ) ^ (-(10000000 : ℝ)) +
          (N : ℝ) ^ (-(10000000 : ℝ))) := by
      refine hbm'.trans ?_
      rw [ENNReal.ofReal_add (mul_nonneg hpre.1 hX70) hX70, ENNReal.ofReal_mul hpre.1]
      gcongr
    exact cutResponse_term cc c₀ st (bondNbhd N a (a + e)) hQ8 hB (C := Cc)
      (fun M δ hM hδ A h => (hCall M δ hM hδ A h).2) hstp hM0 hδ cc.E γ hγ0 hae hμ2 k y hya hN2
      hpre.1 hpre.2 hCg0 hCg hU
  have hsum := cutResponse_sum (stdExposed χ M D₁ D₂ Db cc N c₀ st)
    (cutEnds (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) t) J
    (fun y k w => (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) cc.E δ y k‖ ^ 2)
    (fun y k => cutResponse_meas_s γ cc.E δ y k)
    (by
      filter_upwards [hae] with w hw y k
      exact mul_nonneg (add_nonneg (hw k) (hγ0 k)) (sq_nonneg _)) hpair
  exact hsum.trans (cutResponse_count _ _ hN2 rfl)


end Anderson2D.Comparison
