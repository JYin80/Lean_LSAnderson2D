module

public import AndersonEdge.Across.MarkSet
public import AndersonEdge.Across.Translate

/-!
# States of small radius are covered by marked squares

§68.4 [ss:lower:4]: a state whose half-mass ball has scaled radius at most `e^{.29T}` has a third of
the number of sites of the unit square as the sum of the marked masses over the translates.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- A state of a torus, read periodically about any site, solves the equation of the plane, and its
mass on every set of distinct sites is at most one, §68.4 [ss:lower:4]. -/
theorem torus_state_local {l : ℕ} [NeZero l] {M e : ℝ} {W : Site l → ℝ} {ψ : Site l → ℂ}
    (h : TorusState M W e ψ) (z : Site l) :
    (∀ y, planeApply M (torusPull z W) (pullOn fun x => ψ (z + x)) y =
        (e : ℂ) * pullOn (fun x => ψ (z + x)) y) ∧
      ∀ F : Finset Plane, (∀ y ∈ F, 2 * planeDist y 0 < l) →
        ∑ y ∈ F, ‖pullOn (fun x => ψ (z + x)) y‖ ^ 2 ≤ 1 := by
  constructor
  · intro y
    set x : Site l := z + ((y.1 : ZMod l), (y.2 : ZMod l)) with hx
    have hrow : ∑ w, hopping l x w * ψ w =
        ψ (x + (1, 0)) + ψ (x - (1, 0)) + ψ (x + (0, 1)) + ψ (x - (0, 1)) := by
      simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have heq := congrFun h.1 x
    simp only [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at heq
    rw [show (hopping l *ᵥ ψ) x = ∑ w, hopping l x w * ψ w by
      simp only [Matrix.mulVec, dotProduct], hrow] at heq
    have hc : ∀ a b : Plane,
        z + (((a + b).1 : ZMod l), ((a + b).2 : ZMod l)) =
            z + ((a.1 : ZMod l), (a.2 : ZMod l)) + ((b.1 : ZMod l), (b.2 : ZMod l)) ∧
          z + (((a - b).1 : ZMod l), ((a - b).2 : ZMod l)) =
            z + ((a.1 : ZMod l), (a.2 : ZMod l)) - ((b.1 : ZMod l), (b.2 : ZMod l)) := by
      intro a b
      constructor <;> ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Int.cast_add,
          Int.cast_sub] <;> ring
    have hW : torusPull z W y = W x := by
      simp only [torusPull, hx, Prod.add_def]
    have h10 : ((((1, 0) : Plane).1 : ZMod l), (((1, 0) : Plane).2 : ZMod l)) = (1, 0) := by
      simp only [Int.cast_one, Int.cast_zero]
    have h01 : ((((0, 1) : Plane).1 : ZMod l), (((0, 1) : Plane).2 : ZMod l)) = (0, 1) := by
      simp only [Int.cast_one, Int.cast_zero]
    simp only [planeApply, pullOn, hW, (hc _ _).1, (hc _ _).2, h10, h01, ← hx]
    exact heq
  · intro F hF
    have hinj : Set.InjOn (fun y : Plane => z + ((y.1 : ZMod l), (y.2 : ZMod l))) F := by
      intro a ha b hb hab
      have key : ∀ m n : ℤ, 2 * m.natAbs < l → 2 * n.natAbs < l → (m : ZMod l) = n → m = n := by
        intro m n hm hn hmn
        have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub m n l).1 hmn
        have h2 : |n - m| < (l : ℤ) := by
          rw [abs_lt]
          omega
        have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
        omega
      have ha' := hF a ha
      have hb' := hF b hb
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at ha' hb'
      have hab' := add_left_cancel hab
      rw [Prod.mk.injEq] at hab'
      exact Prod.ext (key _ _ (by omega) (by omega) hab'.1)
        (key _ _ (by omega) (by omega) hab'.2)
    have hsum : ∑ y ∈ F, ‖pullOn (fun x => ψ (z + x)) y‖ ^ 2 =
        ∑ w ∈ F.image (fun y : Plane => z + ((y.1 : ZMod l), (y.2 : ZMod l))), ‖ψ w‖ ^ 2 := by
      rw [Finset.sum_image hinj]
      simp only [pullOn]
    rw [hsum, ← h.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- The number of sites of the unit square and the count of the squares met by a half-mass ball,
§68.4 [ss:lower:4]: the inequality `e^{.58T'}` against `e^{.8T}`. -/
theorem cover_scales : ∃ T₀ : ℝ, ∀ T T' lam : ℝ, T₀ ≤ T → |T' - T| ≤ 1 / 10 → 0 < lam →
    lam ≤ 1 / 20 →
      6 * (2 * ((⌊Real.exp (0.29 * T') / lam⌋₊ : ℝ) + unitRadius lam) + 1) ^ 2 *
        Real.exp (-(0.8 * T)) ≤ (2 * (unitRadius lam : ℝ) + 1) ^ 2 := by
  refine ⟨19, fun T T' lam hT hTT hlam hlam' => ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.1 hTT
  set a := unitRadius lam with ha
  set E := Real.exp (0.29 * T') with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have ha10 : (10 : ℝ) ≤ a := by
    have h1 : 10 ≤ a := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith
    exact_mod_cast h1
  have hinv : 1 / lam ≤ 22 / 21 * (2 * a + 1) := by
    have h1 : 1 / (2 * lam) < a + 1 := Nat.lt_floor_add_one _
    have h2 : 1 / lam = 2 * (1 / (2 * lam)) := by field_simp
    linarith
  have hN : (⌊E / lam⌋₊ : ℝ) ≤ E * (22 / 21 * (2 * a + 1)) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [div_eq_mul_one_div]
    gcongr
  have hmain : 2 * ((⌊E / lam⌋₊ : ℝ) + a) + 1 ≤ 65 / 21 * (2 * a + 1) * E := by
    have h1 : (2 * a + 1 : ℝ) ≤ (2 * a + 1) * E := le_mul_of_one_le_right (by positivity) hE1
    linarith
  have hexp : 58 * (E ^ 2 * Real.exp (-(0.8 * T))) ≤ 1 := by
    have h1 : E ^ 2 * Real.exp (-(0.8 * T)) ≤ Real.exp (-4.122) := by
      rw [hE, sq, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : (58 : ℝ) ≤ Real.exp 4.122 := by
      have h3 : Real.exp 4.122 = Real.exp 1 ^ 4 * Real.exp 0.122 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        norm_num
      have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      have h5 : (1.122 : ℝ) ≤ Real.exp 0.122 := by
        linarith [Real.add_one_le_exp (0.122 : ℝ)]
      rw [h3]
      refine le_trans ?_ (mul_le_mul h4 h5 (by norm_num) (by positivity))
      norm_num
    calc 58 * (E ^ 2 * Real.exp (-(0.8 * T))) ≤ Real.exp 4.122 * Real.exp (-4.122) := by
          gcongr
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 6 * (2 * ((⌊E / lam⌋₊ : ℝ) + a) + 1) ^ 2 * Real.exp (-(0.8 * T))
      ≤ 6 * (65 / 21 * (2 * a + 1) * E) ^ 2 * Real.exp (-(0.8 * T)) := by gcongr
    _ = (2 * a + 1) ^ 2 * (6 * (65 / 21) ^ 2 * (E ^ 2 * Real.exp (-(0.8 * T)))) := by ring
    _ ≤ (2 * a + 1) ^ 2 * 1 := by
        gcongr
        have h0 : 0 ≤ E ^ 2 * Real.exp (-(0.8 * T)) := by positivity
        linarith
    _ = (2 * (a : ℝ) + 1) ^ 2 := mul_one _

/-- **The cover of the states of small radius by marked squares, §68.4 [ss:lower:4]**, on every
space of side at least that of the host, for energies in a window of half-width `e^{-1.1T}` about
the test. -/
theorem small_cover : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ sg lam v T T' : ℝ, IsEdgeSign sg → 0 < lam →
    lam ≤ 1 / 20 → T₀ ≤ T → |T' - T| ≤ 1 / 10 → ∀ (n : ℕ) [NeZero n],
    Real.exp (4 * T) ≤ lam * n → ∀ X : Space, X.SideGE n → ∀ I : Set ℝ,
    (∀ u ∈ I, |u - v| ≤ Real.exp (-(1.1 * T))) →
      X.CoverGE (invDisorder lam) (branchSet sg lam I)
        (fun ω ψ => markMass lam v T n (fun x => sg * ω x) ψ)
        (fun _ r => lam * r ≤ Real.exp (0.29 * T'))
        (ENNReal.ofReal ((2 * (unitRadius lam : ℝ) + 1) ^ 2 / 3)) := by
  classical
  obtain ⟨T1, hT1, h1⟩ := small_square
  obtain ⟨T2, h2⟩ := cover_scales
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro sg lam v T T' hsg hlam hlam' hT hTT n _ hn X hX I hI
  have hT1' : T1 ≤ T := (le_max_left _ _).trans hT
  have hs := h2 T T' lam ((le_max_right _ _).trans hT) hTT hlam hlam'
  have hT0 : 0 ≤ T := by linarith
  have hrad : ∀ r : ℕ, lam * r ≤ Real.exp (0.29 * T') → r ≤ ⌊Real.exp (0.29 * T') / lam⌋₊ := by
    intro r hr
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlam]
    linarith
  -- the bound on one square outside the marked set
  have key : ∀ (ω : Plane → ℝ) (ψ : Plane → ℂ) (u : ℝ), u ∈ I →
      (∀ y, 2 * planeDist y 0 < n → planeApply (invDisorder lam) ω ψ y =
        ((branchEnergy sg lam u : ℝ) : ℂ) * ψ y) →
      (∀ F : Finset Plane, (∀ y ∈ F, 2 * planeDist y 0 < n) → ∑ y ∈ F, ‖ψ y‖ ^ 2 ≤ 1) →
      ¬MarkBad lam v T (hostField n fun x => sg * ω x) →
        ∑ y ∈ cbox (unitRadius lam), ‖ψ y‖ ^ 2 ≤ Real.exp (-(0.8 * T)) := by
    intro ω ψ u hu heq hmass hb
    obtain ⟨s, hs1, hs2⟩ := exists_good_of_not_markBad hT0 hb
    refine h1 T lam v u sg s hT1' hlam hlam' hsg (hI u hu) hs1 n hn (fun x => sg * ω x) ψ ?_
      hmass hs2
    have e : (fun x => sg * (sg * ω x)) = ω := by
      funext x
      rcases hsg with rfl | rfl <;> ring
    rw [e]
    exact heq
  cases X with
  | plane =>
    intro ω e he ψ hψ hr
    obtain ⟨u, hu, rfl⟩ := he
    refine (plane_cover hψ.2 (hrad _ hr) (Real.exp_pos _).le hs
      (S := {z | MarkBad lam v T (hostField n fun x => sg * ω (x + z))}) fun z hz => ?_).trans
        (tsum_le_tsum fun z => le_of_eq ?_)
    · refine key (fun x => ω (x + z)) (fun x => ψ (x + z)) u hu (fun y _ => ?_) (fun F _ => ?_) hz
      · have := hψ.1.2.2 (y + z)
        rw [← this]
        have e1 : ∀ w : Plane, y + w + z = y + z + w := fun w => by abel
        have e2 : ∀ w : Plane, y - w + z = y + z - w := fun w => by abel
        simp only [planeApply, e1, e2]
      · have h3 := hψ.2.2
        have h4 : Summable fun y => ‖ψ (y + z)‖ ^ 2 := by
          have := hψ.2.1.summable (by norm_num)
          simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at this
          exact (Equiv.addRight z).summable_iff.2 this
        refine (h4.sum_le_tsum F fun _ _ => by positivity).trans ?_
        rw [← h3]
        exact ((Equiv.addRight z).tsum_eq fun y => ‖ψ y‖ ^ 2).le
    · simp only [Set.indicator, Set.mem_ofPred_eq, markMass]
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    intro V e he ψ hψ hr
    obtain ⟨u, hu, rfl⟩ := he
    have hnl : n ≤ l := Nat.cast_le.1 (show (n : ℝ) ≤ l from hX)
    have ha : 2 * unitRadius lam + 1 ≤ l := by
      refine le_trans ?_ hnl
      have h3 : (unitRadius lam : ℝ) ≤ 1 / (2 * lam) := Nat.floor_le (by positivity)
      have h4 : lam * unitRadius lam ≤ 1 / 2 := by
        calc lam * unitRadius lam ≤ lam * (1 / (2 * lam)) := by gcongr
          _ = 1 / 2 := by field_simp
      have h5 : (4 : ℝ) ≤ lam * n := by
        refine le_trans ?_ hn
        have := Real.add_one_le_exp (4 * T)
        have : 1 ≤ T := hT1.trans hT1'
        linarith
      have h6 : lam * (2 * unitRadius lam + 1) ≤ lam * n := by nlinarith
      exact_mod_cast le_of_mul_le_mul_left h6 hlam
    refine (torus_cover hψ.2 ha (hrad _ hr) (Real.exp_pos _).le hs
      (S := {z | MarkBad lam v T (hostField n fun x => sg * torusPull z V x)}) fun z hz => ?_).trans
        (Finset.sum_le_sum fun z _ => le_of_eq ?_)
    · obtain ⟨h3, h4⟩ := torus_state_local hψ z
      exact key (torusPull z V) _ u hu (fun y _ => h3 y)
        (fun F hF => h4 F fun y hy => (hF y hy).trans_le hnl) hz
    · simp only [Set.indicator, Set.mem_ofPred_eq, markMass]

end AndersonEdge
