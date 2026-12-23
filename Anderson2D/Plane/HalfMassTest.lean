module

public import Anderson2D.Plane.CountMeasurable
public import Anderson2D.Statement.PlaneMono

/-!
# Admissibility of the half-mass tests

The half-mass test of (2.2) and its negation, at a radius continuous in the energy, are given by
F_σ sets after normalization at the origin; with the continuity of the scale `K_e`, this gives
the measurability conjuncts of the plane counts of (2.5).
-/

@[expose] public section

open MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### F_σ bookkeeping -/

/-- The preimage of an F_σ set under a continuous map is F_σ. -/
private theorem halfMassTest_isFsigma_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : IsFsigma s) :
    IsFsigma (f ⁻¹' s) := by
  obtain ⟨F, hF, rfl⟩ := hs
  exact ⟨fun n => f ⁻¹' F n, fun n => (hF n).preimage hf, Set.preimage_iUnion⟩

/-- A countable union of F_σ sets is F_σ. -/
private theorem halfMassTest_isFsigma_iUnion {X ι : Type*} [TopologicalSpace X] [Countable ι]
    [Nonempty ι] {s : ι → Set X} (hs : ∀ i, IsFsigma (s i)) : IsFsigma (⋃ i, s i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iUnion_comp s]
  exact IsFsigma.iUnion fun n => hs (f n)

/-- An open set of reals is F_σ. -/
private theorem halfMassTest_isFsigma_isOpen {U : Set ℝ} (hU : IsOpen U) : IsFsigma U := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  exact ⟨F, hF, hFU.symm⟩

/-! ### The half-mass test on finite balls -/

/-- The balls of the max distance on the plane are finite. -/
private theorem halfMassTest_exists_ball (z : Plane) (n : ℕ) :
    ∃ B : Finset Plane, ∀ y, y ∈ B ↔ planeDist y z ≤ n := by
  refine ⟨Finset.Icc (z - ((n : ℤ), (n : ℤ))) (z + ((n : ℤ), (n : ℤ))), fun y => ?_⟩
  simp only [Finset.mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    planeDist, max_le_iff]
  omega

/-- For `r ≥ 0` the half-mass test of (2.2) [eq:radius] is a condition on the sums over the
balls of radius `⌊r⌋`; for `r < 0` it fails. -/
private theorem halfMassTest_iff_sum {B : Plane → ℕ → Finset Plane}
    (hB : ∀ z n y, y ∈ B z n ↔ planeDist y z ≤ n) (ψ : Plane → ℂ) (r : ℝ) :
    planeHalfMassWithin ψ r ↔
      0 ≤ r ∧ ∃ z, (1 : ℝ) / 2 ≤ ∑ y ∈ B z ⌊r⌋₊, ‖ψ y‖ ^ 2 := by
  unfold planeHalfMassWithin
  rcases lt_or_ge r 0 with hr | hr
  · have h0 : ∀ z : Plane, (∑' y, if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0) = 0 := by
      intro z
      have h : ∀ y : Plane, (if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0) = 0 := fun y =>
        ite_eq_right (not_le.2 (hr.trans_le (Nat.cast_nonneg _)))
      simp only [h, tsum_zero]
    simp [h0, not_le.2 hr]
  · have h1 : ∀ z : Plane, (∑' y, if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0) =
        ∑ y ∈ B z ⌊r⌋₊, ‖ψ y‖ ^ 2 := by
      intro z
      have hmem : ∀ y, y ∈ B z ⌊r⌋₊ ↔ (planeDist y z : ℝ) ≤ r := fun y => by
        rw [hB, Nat.le_floor_iff hr]
      rw [tsum_eq_sum (s := B z ⌊r⌋₊) fun y hy => ite_eq_right fun h => hy ((hmem y).2 h)]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left ((hmem y).1 hy)
    simp only [h1, hr, true_and]

/-- For a unit anchored `ψ`, the vector `ψ / ψ(0)` is square-summable, and a finite set `s`
carries at least half of the mass of `ψ` exactly when the total square sum of `ψ / ψ(0)` is at
most twice its square sum over `s`. -/
private theorem halfMassTest_normalize {ψ : Plane → ℂ} (hu : IsUnitVec ψ)
    (ha : AnchoredAtOrigin ψ) :
    Summable (fun y => ‖ψ y / ψ 0‖ ^ 2) ∧
      ∀ s : Finset Plane, ((1 : ℝ) / 2 ≤ ∑ y ∈ s, ‖ψ y‖ ^ 2 ↔
        ∑' y, ‖ψ y / ψ 0‖ ^ 2 ≤ 2 * ∑ y ∈ s, ‖ψ y / ψ 0‖ ^ 2) := by
  have h0 : ψ 0 ≠ 0 := by
    intro h0
    have hz : ∀ y, ‖ψ y‖ ^ 2 = 0 := fun y => by
      have h := ha.1 y
      rw [h0, norm_zero] at h
      rw [le_antisymm h (norm_nonneg _), zero_pow two_ne_zero]
    have := hu.2
    simp only [hz, tsum_zero] at this
    exact zero_ne_one this
  have hpos : 0 < ‖ψ 0‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have hsum : Summable fun y => ‖ψ y‖ ^ 2 := by
    by_contra hns
    have := hu.2
    rw [tsum_eq_zero_of_not_summable hns] at this
    exact zero_ne_one this
  have hsq : ∀ y, ‖ψ y / ψ 0‖ ^ 2 = ‖ψ y‖ ^ 2 / ‖ψ 0‖ ^ 2 := fun y => by
    rw [norm_div, div_pow]
  simp only [hsq]
  refine ⟨hsum.div_const _, fun s => ?_⟩
  rw [tsum_div_const, hu.2, ← Finset.sum_div, mul_div_assoc', div_le_div_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- If every ball of radius `n` carries less than half of the total of a summable `f ≥ 0`, then
the margin is uniform in the centre and is already attained on one ball about the origin. -/
private theorem halfMassTest_margin {B : Plane → ℕ → Finset Plane}
    (hB : ∀ z n y, y ∈ B z n ↔ planeDist y z ≤ n) {f : Plane → ℝ} (hf : Summable f)
    (hf0 : ∀ y, 0 ≤ f y) {n : ℕ} (hlt : ∀ z, 2 * ∑ y ∈ B z n, f y < ∑' y, f y) :
    ∃ N k : ℕ, ∀ z, 2 * (∑ y ∈ B z n, f y) + 1 / ((k : ℝ) + 1) ≤ ∑ y ∈ B 0 N, f y := by
  set T := ∑' y, f y with hT
  have hT0 : 0 < T :=
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun y _ => hf0 y)).trans_lt (hlt 0)
  obtain ⟨F, hF⟩ : ∃ F : Finset Plane, T - T / 4 < ∑ y ∈ F, f y :=
    (hf.hasSum.eventually (lt_mem_nhds (show T - T / 4 < T by linarith))).exists
  have hfar : ∀ z, z ∉ F.biUnion (fun y => B y n) → ∑ y ∈ B z n, f y ≤ T / 4 := by
    intro z hz
    have hdis : Disjoint (B z n) F := by
      refine Finset.disjoint_left.2 fun y hy hyF => hz (Finset.mem_biUnion.2 ⟨y, hyF, ?_⟩)
      rw [hB] at hy ⊢
      unfold planeDist at hy ⊢
      omega
    have := hf.sum_le_tsum (B z n ∪ F) fun y _ => hf0 y
    rw [Finset.sum_union hdis, ← hT] at this
    linarith
  set S : Finset ℝ :=
    insert (T / 4) ((F.biUnion fun y => B y n).image fun z => ∑ y ∈ B z n, f y) with hS
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hmax : S.max' hSne < T / 2 := by
    refine (Finset.max'_lt_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · linarith
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
      linarith [hlt z]
  have hle : ∀ z, ∑ y ∈ B z n, f y ≤ S.max' hSne := by
    intro z
    by_cases hz : z ∈ F.biUnion fun y => B y n
    · exact S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
    · exact (hfar z hz).trans (S.le_max' _ (Finset.mem_insert_self _ _))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt
    (show 0 < (T - 2 * S.max' hSne) / 2 by linarith)
  have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨G, hG⟩ : ∃ G : Finset Plane, T - 1 / ((k : ℝ) + 1) < ∑ y ∈ G, f y :=
    (hf.hasSum.eventually (lt_mem_nhds (show T - 1 / ((k : ℝ) + 1) < T by linarith))).exists
  have hGN : ∑ y ∈ G, f y ≤ ∑ y ∈ B 0 (G.sup fun y => planeDist y 0), f y :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy => (hB _ _ _).2 (Finset.le_sup (f := fun y => planeDist y 0) hy))
      fun y _ _ => hf0 y
  exact ⟨G.sup fun y => planeDist y 0, k, fun z => by linarith [hle z]⟩

/-! ### Admissibility -/

/-- The half-mass test of (2.2) [eq:radius] at a radius continuous in the energy is
admissible. -/
theorem admissibleTest_halfMass {r : ℝ → ℝ} (hr : Continuous r) :
    AdmissibleTest fun e ψ => planeHalfMassWithin ψ (r e) := by
  choose B hB using halfMassTest_exists_ball
  refine ⟨⋃ p : ℕ × Plane, {q : ℝ × (Plane → ℂ) | (p.1 : ℝ) ≤ r q.1} ∩
      {q | ∀ F : Finset Plane, ∑ y ∈ F, ‖q.2 y‖ ^ 2 ≤ 2 * ∑ y ∈ B p.2 p.1, ‖q.2 y‖ ^ 2},
    ?_, fun e ψ hu ha => ?_⟩
  · have hφ : ∀ s : Finset Plane,
        Continuous fun q : ℝ × (Plane → ℂ) => ∑ y ∈ s, ‖q.2 y‖ ^ 2 := fun s =>
      continuous_finsetSum _ fun y _ => ((continuous_apply y).comp continuous_snd).norm.pow 2
    refine halfMassTest_isFsigma_iUnion fun p => isFsigma_of_isClosed ?_
    refine (isClosed_le continuous_const (hr.comp continuous_fst)).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun F => isClosed_le (hφ F) (continuous_const.mul (hφ _))
  · obtain ⟨hsum, hmass⟩ := halfMassTest_normalize hu ha
    dsimp only
    rw [halfMassTest_iff_sum hB]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, z, hz⟩
      exact ⟨(⌊r e⌋₊, z), Nat.floor_le h0, fun F =>
        (hsum.sum_le_tsum F fun _ _ => sq_nonneg _).trans ((hmass _).1 hz)⟩
    · rintro ⟨⟨n, z⟩, hn, hF⟩
      have h0 : 0 ≤ r e := (Nat.cast_nonneg n).trans hn
      refine ⟨h0, z, (hmass _).2 ?_⟩
      refine (hsum.tsum_le_of_sum_le hF).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      rw [hB] at hy ⊢
      exact hy.trans (Nat.le_floor hn)

/-- The negated half-mass test of (2.2) [eq:radius] at a radius continuous in the energy is
admissible. -/
theorem admissibleTest_not_halfMass {r : ℝ → ℝ} (hr : Continuous r) :
    AdmissibleTest fun e ψ => ¬planeHalfMassWithin ψ (r e) := by
  choose B hB using halfMassTest_exists_ball
  refine ⟨{q : ℝ × (Plane → ℂ) | r q.1 < 0} ∪
      ⋃ p : ℕ × ℕ × ℕ, {q : ℝ × (Plane → ℂ) | (p.1 : ℝ) ≤ r q.1 ∧ r q.1 < (p.1 : ℝ) + 1} ∩
        {q | ∀ z, 2 * (∑ y ∈ B z p.1, ‖q.2 y‖ ^ 2) + 1 / ((p.2.2 : ℝ) + 1) ≤
          ∑ y ∈ B 0 p.2.1, ‖q.2 y‖ ^ 2},
    ?_, fun e ψ hu ha => ?_⟩
  · have hre : Continuous fun q : ℝ × (Plane → ℂ) => r q.1 := hr.comp continuous_fst
    have hφ : ∀ s : Finset Plane,
        Continuous fun q : ℝ × (Plane → ℂ) => ∑ y ∈ s, ‖q.2 y‖ ^ 2 := fun s =>
      continuous_finsetSum _ fun y _ => ((continuous_apply y).comp continuous_snd).norm.pow 2
    refine (halfMassTest_isFsigma_preimage hre
      (halfMassTest_isFsigma_isOpen (isOpen_Iio (a := 0)))).union
      (halfMassTest_isFsigma_iUnion fun p => ?_)
    refine (halfMassTest_isFsigma_preimage hre
      ((isFsigma_of_isClosed (isClosed_Ici (a := (p.1 : ℝ)))).inter
        (halfMassTest_isFsigma_isOpen (isOpen_Iio (a := (p.1 : ℝ) + 1))))).inter
      (isFsigma_of_isClosed ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_le
      ((continuous_const.mul (hφ _)).add continuous_const) (hφ _)
  · obtain ⟨hsum, hmass⟩ := halfMassTest_normalize hu ha
    dsimp only
    rw [halfMassTest_iff_sum hB]
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_or_ge (r e) 0 with h0 | h0
      · exact Or.inl h0
      obtain ⟨N, k, hNk⟩ := halfMassTest_margin hB hsum (fun _ => sq_nonneg _) (n := ⌊r e⌋₊)
        fun z => not_le.1 fun hle => h ⟨h0, z, (hmass _).2 hle⟩
      exact Or.inr ⟨(⌊r e⌋₊, N, k), ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩, hNk⟩
    · rintro (h0 | ⟨⟨n, N, k⟩, ⟨hn, hn1⟩, hz⟩) ⟨h0', z, hmz⟩
      · exact absurd h0 (not_lt.2 h0')
      · have hfl : ⌊r e⌋₊ = n := (Nat.floor_eq_iff h0').2 ⟨hn, hn1⟩
        rw [hfl] at hmz
        have h1 := (hmass _).1 hmz
        have h2 := hsum.sum_le_tsum (B 0 N) fun _ _ => sq_nonneg _
        have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [hz z]

/-! ### The plane counts -/

/-- The scale `K_e = M / h(e)` of (2.3) [bulk:scale] is continuous in `e` for `M > 0`. -/
theorem continuous_scale {M : ℝ} (hM : 0 < M) : Continuous fun e => scale M e := by
  have hpos : ∀ e : ℝ, 0 < |e| + M⁻¹ := fun e =>
    add_pos_of_nonneg_of_pos (abs_nonneg e) (inv_pos.2 hM)
  have hlog : Continuous fun e : ℝ => Real.log (1 / (|e| + M⁻¹)) :=
    (continuous_const.div (continuous_abs.add continuous_const) fun e => (hpos e).ne').log
      fun e => (one_div_pos.2 (hpos e)).ne'
  unfold scale height
  exact continuous_const.div (continuous_const.add (hlog.max continuous_const)) fun e =>
    (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)).ne'

/-- The three AEMeasurable conjuncts of `planeCountBound` of (2.5) [bulk:counts] hold at
every `M > 0`, window centre, half-width and pair of thresholds. -/
theorem aemeasurable_planeCounts {M : ℝ} (hM : 0 < M) (a E cLow cHigh : ℝ) :
    AEMeasurable (anchoredCount M (energyWindow M a E) fun _ _ => True) planeLaw ∧
    AEMeasurable (anchoredCount M (energyWindow M a E)
      fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e))) planeLaw ∧
    AEMeasurable (anchoredCount M (energyWindow M a E)
      fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e))) planeLaw := by
  have hW : IsClosed (energyWindow M a E) := isClosed_Icc
  have hr : ∀ c : ℝ, Continuous fun e => Real.exp (c * scale M e) := fun c =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_scale hM))
  exact ⟨(measurable_anchoredCount M hW admissibleTest_true).aemeasurable,
    (measurable_anchoredCount M hW (admissibleTest_halfMass (hr cLow))).aemeasurable,
    (measurable_anchoredCount M hW (admissibleTest_not_halfMass (hr cHigh))).aemeasurable⟩

end Anderson2D
