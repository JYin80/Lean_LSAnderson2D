module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Plane.Total
public import AndersonEdge.Tube.Root
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The lower bound of the density

The lower half of (73.1) [tube:dos] on tori and on the plane, §73.3 [tube:level].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open ProbabilityTheory

variable {sg lam : ℝ}

/-! ### The numbers of §73.3 [tube:level] -/

/-- Below the shift (2.1) [eq:shift], at a scaled energy above one, the disorder is at most one. -/
private theorem lower_lam_le_one (h0 : 0 < lam) {u : ℝ} (hu : 1 < u) (h : u ≤ edgeShift lam) :
    lam ≤ 1 := by
  by_contra hc
  push Not at hc
  have h1 : Real.log (invDisorder lam) ≤ 0 := by
    apply Real.log_nonpos (by unfold invDisorder; positivity)
    unfold invDisorder
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hc.le)
  have h2 : edgeShift lam ≤ 0 := by
    unfold edgeShift
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  linarith

/-- The Gaussian cost of the shift and the prefactor, at one side `n` with `b = λ n ≍ u^{3/10}` and
`‖a‖₂ = N`, are at least `exp(-C' u^{3/5})`, §73.3 [tube:level]. -/
private theorem lower_num {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hC : 0 < C) :
    ∃ C' u₀ : ℝ, 0 < C' ∧ ∀ u b N n : ℝ, u₀ ≤ u → 1 ≤ u → u ^ (3 / 10 : ℝ) / 2 ≤ b →
      b ≤ u ^ (3 / 10 : ℝ) → 1 ≤ b → 0 < n → 0 < N → c * (n ^ 2 * b ^ (-(4 / 3) : ℝ)) ≤ N ^ 2 →
      N ^ 2 ≤ C * (n ^ 2 * b ^ (-(4 / 3) : ℝ)) →
      Real.exp (-C' * u ^ (3 / 5 : ℝ)) ≤
        N / (b * n) *
          (gaussianPDFReal 0 1 (L * (b * Real.sqrt u) * N / (n * b)) * (1 / 2)) := by
  have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  -- the prefactor `a₀`
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Real.sqrt c * (Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2) := ⟨_, rfl⟩
  have ha : 0 < a₀ := by rw [ha₀]; positivity
  have e1 : ∀ᶠ u : ℝ in Filter.atTop, -Real.log a₀ ≤ u ^ (3 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).eventually_ge_atTop _
  have e2 : ∀ᶠ u : ℝ in Filter.atTop, u ^ (1 / 2 : ℝ) ≤ Real.exp (u ^ (3 / 5 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with u hu
    refine (Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)).trans ?_
    linarith [Real.add_one_le_exp (u ^ (3 / 5 : ℝ))]
  obtain ⟨u₀, h0⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨L ^ 2 * C * 2 + 2, u₀, by positivity, ?_⟩
  intro u b N n hu hu1 hb1 hb2 hb hn hN hN1 hN2
  obtain ⟨h1, h2⟩ := h0 u hu
  have hu0 : 0 < u := by linarith
  have hb0 : 0 < b := by linarith
  -- the size of the shift
  have hr : (L * (b * Real.sqrt u) * N / (n * b)) ^ 2 / 2 ≤
      L ^ 2 * C * 2 * u ^ (3 / 5 : ℝ) := by
    have e : (L * (b * Real.sqrt u) * N / (n * b)) ^ 2 = L ^ 2 * u * (N ^ 2 / n ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu0.le]; field_simp
    have e3 : N ^ 2 / n ^ 2 ≤ C * b ^ (-(4 / 3) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e4 : b ^ (-(4 / 3) : ℝ) ≤ 4 * u ^ (-(2 / 5) : ℝ) := by
      calc b ^ (-(4 / 3) : ℝ) ≤ (u ^ (3 / 10 : ℝ) / 2) ^ (-(4 / 3) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hb1 (by norm_num)
        _ = u ^ (-(2 / 5) : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hu0.le,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
            norm_num
        _ ≤ u ^ (-(2 / 5) : ℝ) * (2 : ℝ) ^ (2 : ℝ) := by
            gcongr
            · norm_num
            · norm_num
        _ = _ := by norm_num; ring
    have e5 : u * u ^ (-(2 / 5) : ℝ) = u ^ (3 / 5 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu0]; norm_num
    rw [e]
    calc L ^ 2 * u * (N ^ 2 / n ^ 2) / 2 ≤ L ^ 2 * u * (C * (4 * u ^ (-(2 / 5) : ℝ))) / 2 := by
          gcongr; exact e3.trans (by gcongr)
      _ = L ^ 2 * C * 2 * (u * u ^ (-(2 / 5) : ℝ)) := by ring
      _ = _ := by rw [e5]
  -- the prefactor
  have hpre : Real.sqrt c * u ^ (-(1 / 2) : ℝ) ≤ N / (b * n) := by
    rw [le_div_iff₀ (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ hN.le |>.2
    have g : (Real.sqrt c * u ^ (-(1 / 2) : ℝ) * (b * n)) ^ 2 =
        c * (n ^ 2 * (u ^ (-1 : ℝ) * b ^ 2)) := by
      have g1 : (u ^ (-(1 / 2) : ℝ)) ^ 2 = u ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, g1]; ring
    refine le_trans (g.le.trans ?_) hN1
    · gcongr
      have k1 : b ^ 2 = b ^ (10 / 3 : ℝ) * b ^ (-(4 / 3) : ℝ) := by
        rw [← Real.rpow_add hb0, ← Real.rpow_natCast]; norm_num
      have k2 : b ^ (10 / 3 : ℝ) ≤ u := by
        calc b ^ (10 / 3 : ℝ) ≤ (u ^ (3 / 10 : ℝ)) ^ (10 / 3 : ℝ) := by gcongr
          _ = u := by rw [← Real.rpow_mul hu0.le]; norm_num
      rw [k1, ← mul_assoc]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [Real.rpow_neg_one, inv_mul_le_iff₀ hu0, mul_one]; exact k2
  have hpdf : gaussianPDFReal 0 1 (L * (b * Real.sqrt u) * N / (n * b)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((L * (b * Real.sqrt u) * N / (n * b)) ^ 2 / 2)) := by
    rw [gaussianPDFReal]; simp [neg_div]
  rw [hpdf]
  have f1 : Real.exp (-u ^ (3 / 5 : ℝ)) ≤ a₀ := by
    rw [← Real.le_log_iff_exp_le ha]; linarith
  have f2 : Real.exp (-u ^ (3 / 5 : ℝ)) ≤ u ^ (-(1 / 2) : ℝ) := by
    rw [Real.exp_neg, Real.rpow_neg hu0.le]; gcongr
  calc Real.exp (-(L ^ 2 * C * 2 + 2) * u ^ (3 / 5 : ℝ))
      = Real.exp (-u ^ (3 / 5 : ℝ)) * Real.exp (-u ^ (3 / 5 : ℝ)) *
          Real.exp (-(L ^ 2 * C * 2 * u ^ (3 / 5 : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ a₀ * u ^ (-(1 / 2) : ℝ) *
          Real.exp (-((L * (b * Real.sqrt u) * N / (n * b)) ^ 2 / 2)) := by gcongr
    _ = Real.sqrt c * u ^ (-(1 / 2) : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((L * (b * Real.sqrt u) * N / (n * b)) ^ 2 / 2)) * (1 / 2)) := by
        rw [ha₀]; ring
    _ ≤ _ := by gcongr

/-! ### The mean mass on the square, §73.3 [tube:level] -/

/-- A sum over the square in a torus is a sum over the sites of the small torus, §73.3
[tube:level]. -/
private theorem lower_square_sum {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (F : ℕ → ℕ → ℝ) :
    ∑ y ∈ tubeSquare l n, F y.1.val y.2.val = ∑ y : Site n, F y.1.val y.2.val := by
  symm
  refine Finset.sum_bij (fun (y : Site n) _ => ((y.1.val : ZMod l), (y.2.val : ZMod l)))
    ?_ ?_ ?_ ?_
  · intro y _
    have h1 := ZMod.val_lt y.1
    have h2 := ZMod.val_lt y.2
    simp only [tubeSquare, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (h1.trans_le hnl), ZMod.val_natCast_of_lt (h2.trans_le hnl)]
    exact ⟨h1, h2⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    have h1 := congrArg ZMod.val h.1
    have h2 := congrArg ZMod.val h.2
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt a.1).trans_le hnl),
      ZMod.val_natCast_of_lt ((ZMod.val_lt b.1).trans_le hnl)] at h1
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt a.2).trans_le hnl),
      ZMod.val_natCast_of_lt ((ZMod.val_lt b.2).trans_le hnl)] at h2
    exact Prod.ext (ZMod.val_injective n h1) (ZMod.val_injective n h2)
  · intro y hy
    simp only [tubeSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨((y.1.val : ZMod n), (y.2.val : ZMod n)), Finset.mem_univ _, ?_⟩
    ext
    · simp only [ZMod.val_natCast_of_lt hy.1, ZMod.natCast_zmod_val]
    · simp only [ZMod.val_natCast_of_lt hy.2, ZMod.natCast_zmod_val]
  · intro y _
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt y.1).trans_le hnl),
      ZMod.val_natCast_of_lt ((ZMod.val_lt y.2).trans_le hnl)]

/-- The mean mass at the sites of a set is at most the number of sites times the total per site,
§73.3 [tube:level]. -/
private theorem lower_mass_total {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] (hl : 0 < l) (D : Finset (Site l)) :
    ∫⁻ ω, torusSum M J (fun _ ψ => ∑ x ∈ D, ‖ψ x‖ₑ ^ 2) ω ∂noiseLaw l ≤
      D.card * (Space.torus l hl).total M J (fun _ => 1) := by
  have h1 : ∀ x : Site l, ∫⁻ ω, torusSum M J (fun _ ψ => ‖ψ x‖ₑ ^ 2) ω ∂noiseLaw l =
      (Space.torus l hl).total M J (fun _ => 1) := by
    intro x
    have h := lintegral_torusSum_site hM hJ (g := fun _ _ => 1) measurable_const
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) x
    simp only [mul_one] at h
    exact h
  have h2 : ∀ x, AEMeasurable (torusSum (l := l) M J fun _ ψ => ‖ψ x‖ₑ ^ 2) (noiseLaw l) :=
    fun x => torusSum_mark_aemeasurable hM hJ (m := fun _ _ ψ => ‖ψ x‖ₑ ^ 2) (by fun_prop)
      fun _ _ ψ c hc => by
        have h : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
        simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, h, one_mul]
  calc _ ≤ ∫⁻ ω, ∑ x ∈ D, torusSum M J (fun _ ψ => ‖ψ x‖ₑ ^ 2) ω ∂noiseLaw l := by
        refine lintegral_mono fun ω => ?_
        unfold torusSum
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        exact tsum_le_tsum fun e => iSup₂_le fun ψ hψ =>
          Finset.sum_le_sum fun x _ => le_iSup₂_of_le ψ hψ le_rfl
    _ = D.card * _ := by
        rw [lintegral_finsetSum' _ fun x _ => h2 x, Finset.sum_congr rfl fun x _ => h1 x,
          Finset.sum_const, nsmul_eq_mul]

/-! ### The branch and the plane, §6.1 [ext:5.1] -/

/-- `invDisorder lam * (shiftedEdge lam - sg * E)` inverts the energy of the branch,
§2.1 [sec:intro]. -/
private theorem lower_sc_branch (hs : IsEdgeSign sg) (h0 : 0 < lam) (u : ℝ) :
    invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam u) = u := by
  have h2 : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : lam ^ 2 ≠ 0 := by positivity
  unfold branchEnergy invDisorder
  rw [← mul_assoc, h2]; field_simp; ring

/-- The energies of an open scaled window form an open set, §2.1 [sec:intro]. -/
private theorem lower_branch_open (hs : IsEdgeSign sg) (h0 : 0 < lam) {S : Set ℝ} (hS : IsOpen S) :
    IsOpen (branchSet sg lam S) := by
  have : branchSet sg lam S = (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) ⁻¹' S := by
    ext E; exact mem_branchSet_iff hs h0 S E
  rw [this]; exact hS.preimage (by fun_prop)

/-- The total mean spectral measure increases with the set of energies, §6.1 [ext:5.1]. -/
private theorem lower_total_mono (X : Space) {M : ℝ} (hM : 0 < M) {J J' : Set ℝ} (h : J ⊆ J')
    (hJ : MeasurableSet J) (hJ' : MeasurableSet J') :
    X.total M J (fun _ => 1) ≤ X.total M J' (fun _ => 1) := by
  obtain ⟨ρ, hρm, -, hρ⟩ := X.exists_density hM
  rw [hρ _ _ hJ measurable_const, hρ _ _ hJ' measurable_const]
  exact lintegral_mono_set h

/-- The side condition of Theorem 31 [tube:thm] holds on all large tori, uniformly on a window
bounded above. -/
private theorem lower_side_ok (h0 : 0 < lam) {l : ℕ} (hl : 0 < l) {b : ℝ}
    (hlb : ⌈4 * Real.sqrt b / lam⌉₊ ≤ l) {u : ℝ} (hu : u ≤ b) :
    (Space.torus l hl).SideGE (4 * Real.sqrt u / lam) := by
  have h1 := (Nat.le_ceil (4 * Real.sqrt b / lam)).trans (Nat.cast_le.2 hlb)
  refine le_trans ?_ h1
  have := Real.sqrt_le_sqrt hu
  gcongr

/-- The two end points of a window are a null set of scaled energies, §6.1 [ext:5.1]. -/
private theorem lower_cut_ae {a b : ℝ} {I : Set ℝ} (hI : I ⊆ Set.Icc a b) :
    (I ∩ Set.Ioo a b : Set ℝ) =ᵐ[volume] I := by
  refine ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, measure_empty], ?_⟩
  refine measure_mono_null (t := {a, b}) (fun u hu => ?_) ((Set.toFinite _).measure_zero _)
  have h := hI hu.1
  by_contra hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hu.2 ⟨hu.1, lt_of_le_of_ne h.1 (Ne.symm hc.1), lt_of_le_of_ne h.2 hc.2⟩

/-! ### The lower half of (73.1) [tube:dos] -/

/-- The lower half of (73.1) [tube:dos] on tori. -/
theorem tube_lower_torus : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg,
    IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam), MeasurableSet I → ∀ (l : ℕ) (hl : 0 < l),
      (∀ u ∈ I, (Space.torus l hl).SideGE (4 * Real.sqrt u / lam)) →
        ENNReal.ofReal (lam ^ 2) *
            ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) ≤
          (Space.torus l hl).total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) := by
  -- `L` of the root event and `c, C` of the weights, then the exponent and `u₀`
  obtain ⟨L, u₁, hL, hu₁, hroot⟩ := tube_root_prob
  obtain ⟨c, C, u₂, hc, hC, hu₂, hw⟩ := tubeWeight_facts
  obtain ⟨C', u₃, hC', hnum⟩ := lower_num hL hc hC
  obtain ⟨u₀, hu₀, hv₀, hside⟩ := tubeSide_range one_pos (max 4 (max u₁ (max u₂ u₃)))
  refine ⟨C', u₀, hC', hu₀, ?_⟩
  intro lam h0 sg hs I hI hIm l hl hX
  have : NeZero l := ⟨hl.ne'⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : ∀ {I : Set ℝ}, MeasurableSet I → MeasurableSet (branchSet sg lam I) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  let X := Space.torus l hl
  -- the side `n = tubeSide lam u` is fixed on each of countably many parts of the window
  let P : ℕ → Set ℝ := fun n => I ∩ tubeSide lam ⁻¹' {n}
  have hN : Measurable (tubeSide lam) := by unfold tubeSide; fun_prop
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hIm.inter (hN (measurableSet_singleton n))
  have hPu : ⋃ n, P n = I := by ext u; simp [P]
  have hPd : Pairwise (Function.onFun Disjoint P) := fun a b hab =>
    Set.disjoint_left.2 fun u hu hu' => hab (hu.2.symm.trans hu'.2)
  -- one side
  have piece : ∀ n, ENNReal.ofReal (lam ^ 2) *
      ∫⁻ u in P n, ENNReal.ofReal (Real.exp (-C' * u ^ (3 / 5 : ℝ))) ≤
        X.total (invDisorder lam) (branchSet sg lam (P n)) (fun _ => 1) := by
    intro n
    rcases (P n).eq_empty_or_nonempty with he | ⟨v, hvI, hvn⟩
    · rw [he]; simp
    have hvn : tubeSide lam v = n := hvn
    have rng : ∀ u ∈ P n, TubeRange 1 (max 4 (max u₁ (max u₂ u₃))) lam u n ∧
        u ^ (3 / 10 : ℝ) / 2 ≤ lam * n ∧ lam * n ≤ u ^ (3 / 10 : ℝ) := by
      rintro u ⟨hu, hun⟩
      have hun : tubeSide lam u = n := hun
      have h := hside lam u h0 (hI hu).1 (hI hu).2
      rwa [hun] at h
    have range_le : ∀ {u w : ℝ}, TubeRange 1 (max 4 (max u₁ (max u₂ u₃))) lam u n →
        w ≤ max 4 (max u₁ (max u₂ u₃)) → TubeRange 1 w lam u n := fun h hw =>
      ⟨h.lam_pos, hw.trans h.u_ge, h.u_le, h.b_ge, h.b_le⟩
    obtain ⟨r1, -, -⟩ := rng v ⟨hvI, hvn⟩
    have h4 : 4 ≤ v := (le_max_left _ _).trans r1.u_ge
    have hnR : (0 : ℝ) < n := by
      have := r1.b_ge
      by_contra hc
      have h : (n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
      rw [h] at this; norm_num at this
    have hn0 : 0 < n := by exact_mod_cast hnR
    have : NeZero n := ⟨hn0.ne'⟩
    have hnl : n + 1 ≤ l := by
      have h1 : 4 * Real.sqrt v / lam ≤ l := hX v hvI
      rw [div_le_iff₀ h0] at h1
      have h2 : v ^ (3 / 10 : ℝ) ≤ Real.sqrt v := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : 2 ≤ Real.sqrt v := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have h5 := lower_lam_le_one h0 (by linarith) (hI hvI).2
      have h7 : lam * n ≤ v ^ (3 / 10 : ℝ) := (rng v ⟨hvI, hvn⟩).2.2
      have h6 : lam * ((n + 1 : ℕ) : ℝ) ≤ lam * l := by push_cast; nlinarith
      exact_mod_cast le_of_mul_le_mul_left h6 h0
    have hnl' : n ≤ l := by omega
    set D := tubeSquare l n with hDdef
    set a : Site l → ℝ := tubeShift lam n with hadef
    have wv := hw lam v n (range_le r1 ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))) hvn.symm
    have hpos : ∀ x ∈ D, 0 < a x ∧ a x ≤ 1 := by
      intro x hx
      simp only [hDdef, tubeSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h := (wv.1 ((x.1.val : ZMod n), (x.2.val : ZMod n)))
      simp only [tubeWeight, ZMod.val_natCast_of_lt hx.1, ZMod.val_natCast_of_lt hx.2] at h
      exact ⟨h.1, h.2.1⟩
    have hDne : D.Nonempty := ⟨0, by simp [hDdef, tubeSquare, hn0]⟩
    have hcard : (D.card : ℝ) = (n : ℝ) ^ 2 := by
      have h := lower_square_sum hnl' fun _ _ => 1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
        ZMod.card] at h
      rw [hDdef, h]; push_cast; ring
    set N := profNorm D a with hNdef
    have hN2 : N ^ 2 = ∑ y : Site n, tubeWeight lam n y ^ 2 := by
      rw [hNdef, profNorm, Real.sq_sqrt (by positivity)]
      exact lower_square_sum hnl' fun i j => tubeProf lam n i j ^ 2
    have hN0 : 0 < N := Real.sqrt_pos.2 (Finset.sum_pos (fun x hx => by
      have := (hpos x hx).1; positivity) hDne)
    -- the root event
    let r : ℝ → ℝ := fun E =>
      L * tubeFreq lam n (invDisorder lam * (shiftedEdge lam - sg * E))
    have hrm : Measurable r := by unfold r tubeFreq; fun_prop
    obtain ⟨m1, m2⟩ := tubeRoot_measurable sg lam n l hrm
    let G : ℝ → (Site l → ℝ) → ℝ≥0∞ := fun E V =>
      {q : ℝ × (Site l → ℝ) | TubeRoot sg lam n (r q.1) q.1 q.2}.indicator (fun _ => 1) (E, V)
    have hGm : Measurable fun p : ℝ × (Site l → ℝ) => G p.1 p.2 := measurable_const.indicator m1
    have key := window_root_ge (J := branchSet sg lam (P n)) hs h0 (κ := (n : ℝ) ^ 2)
      (by positivity) hDne (fun x hx => (hpos x hx).1) (hJ (hPm n)) hGm (fun E z V => by
        have := m2 E z V
        by_cases h : TubeRoot sg lam n (r E) E V
        · have h' := this.2 h
          rw [show G E V = 1 from Set.indicator_of_mem h _]
          exact Set.indicator_of_mem h' _
        · have h' := mt this.1 h
          rw [show G E V = 0 from Set.indicator_of_notMem h _]
          exact Set.indicator_of_notMem h' _)
      (r := fun E => r E * N / (n ^ 2 * lam)) (by fun_prop) (fun E _ => by
        refine Filter.Eventually.of_forall fun V hV => ?_
        have h : TubeRoot sg lam n (r E) E V := by
          by_contra hc; exact hV (Set.indicator_of_notMem hc _)
        obtain ⟨i, hi⟩ := h
        refine ⟨i, hi.trans (le_of_eq ?_)⟩
        rw [← hNdef]
        field_simp)
    -- the right side
    have hright : ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam (P n))
        (fun e ψ => G e V * ENNReal.ofReal (profMass a D ψ)) (fun x => sg * V x) ∂noiseLaw l ≤
          (n : ℝ≥0∞) ^ 2 * X.total (invDisorder lam) (branchSet sg lam (P n)) (fun _ => 1) := by
      have h1 : ∀ V : Site l → ℝ, torusSum (invDisorder lam) (branchSet sg lam (P n))
          (fun e ψ => G e V * ENNReal.ofReal (profMass a D ψ)) (fun x => sg * V x) ≤
          torusSum (invDisorder lam) (branchSet sg lam (P n))
            (fun _ ψ => ∑ x ∈ D, ‖ψ x‖ₑ ^ 2) (fun x => sg * V x) := fun V => by
        refine tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_
        have g1 : G e V ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
        have g2 : ∀ x, ‖ψ x‖ₑ ^ 2 = ENNReal.ofReal (‖ψ x‖ ^ 2) := fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        refine (mul_le_of_le_one_left zero_le g1).trans ?_
        simp only [g2]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun x hx =>
          mul_le_of_le_one_left (by positivity) (hpos x hx).2)
      refine (lintegral_mono h1).trans ?_
      have hae : AEMeasurable (torusSum (l := l) (invDisorder lam) (branchSet sg lam (P n))
          (fun _ ψ => ∑ x ∈ D, ‖ψ x‖ₑ ^ 2)) (noiseLaw l) :=
        torusSum_mark_aemeasurable hM (hJ (hPm n)) (m := fun _ _ ψ => ∑ x ∈ D, ‖ψ x‖ₑ ^ 2)
          (by fun_prop) fun _ _ ψ c hc => by
            have h : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
            simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, h, one_mul]
      have hs' := noiseLaw_sign (l := l) hs
      have h2 := hae
      rw [← hs'.map_eq] at h2
      have h3 := lintegral_map' h2 hs'.measurable.aemeasurable
      rw [hs'.map_eq] at h3
      rw [← h3]
      refine (lower_mass_total hM (hJ (hPm n)) hl D).trans (le_of_eq ?_)
      have hc2 : (D.card : ℝ≥0∞) = (n : ℝ≥0∞) ^ 2 := by
        have : D.card = n ^ 2 := by exact_mod_cast hcard
        rw [this, Nat.cast_pow]
      rw [hc2]
    -- the left side
    have hleft : ENNReal.ofReal (lam ^ 2) *
        ∫⁻ u in P n, ENNReal.ofReal (Real.exp (-C' * u ^ (3 / 5 : ℝ))) * (n : ℝ≥0∞) ^ 2 ≤
        ENNReal.ofReal (N / lam) * ∫⁻ E in branchSet sg lam (P n),
          gaussianPDF 0 1 (r E * N / (n ^ 2 * lam)) * ∫⁻ V, G E V ∂noiseLaw l := by
      rw [lintegral_branchSet hs h0, ← mul_assoc, mul_comm (ENNReal.ofReal (N / lam)), mul_assoc,
        ← lintegral_const_mul' (ENNReal.ofReal (N / lam)) _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right (setLIntegral_mono' (hPm n) fun u hu => ?_) _
      obtain ⟨q1, q2, q3⟩ := rng u hu
      have hu4 : 4 ≤ u := (le_max_left _ _).trans q1.u_ge
      have hrb : r (branchEnergy sg lam u) = L * tubeFreq lam n u := by
        simp only [r, lower_sc_branch hs h0]
      have hP : ENNReal.ofReal (1 / 2) ≤ ∫⁻ V, G (branchEnergy sg lam u) V ∂noiseLaw l := by
        have h := hroot lam u n (range_le q1 ((le_max_left _ _).trans (le_max_right _ _)))
          hu.2.symm sg hs l hnl
        have hms : MeasurableSet {V : Site l → ℝ |
            TubeRoot sg lam n (r (branchEnergy sg lam u)) (branchEnergy sg lam u) V} :=
          (measurable_const.prodMk measurable_id : Measurable fun V : Site l → ℝ =>
            (branchEnergy sg lam u, V)) m1
        have e2 : ∫⁻ V, G (branchEnergy sg lam u) V ∂noiseLaw l = noiseLaw l {V : Site l → ℝ |
            TubeRoot sg lam n (r (branchEnergy sg lam u)) (branchEnergy sg lam u) V} := by
          rw [← lintegral_indicator_one hms]
          refine lintegral_congr fun V => ?_
          by_cases h : TubeRoot sg lam n (r (branchEnergy sg lam u)) (branchEnergy sg lam u) V
          · exact (Set.indicator_of_mem (a := (branchEnergy sg lam u, V)) h _).trans
              (Set.indicator_of_mem (a := V) (f := (1 : (Site l → ℝ) → ℝ≥0∞)) h).symm
          · exact (Set.indicator_of_notMem (a := (branchEnergy sg lam u, V)) h _).trans
              (Set.indicator_of_notMem (a := V) h (1 : (Site l → ℝ) → ℝ≥0∞)).symm
        rw [e2, hrb]
        refine le_trans (le_of_eq ?_) h
        rw [ENNReal.ofReal_div_of_pos two_pos]; simp
      have hq := hnum u (lam * n) N n (((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))).trans q1.u_ge) (by linarith) q2 q3 q1.b_ge hnR hN0
        (hN2 ▸ wv.2.1) (hN2 ▸ wv.2.2)
      have hr : r (branchEnergy sg lam u) * N / (n ^ 2 * lam) =
          L * (lam * n * Real.sqrt u) * N / (n * (lam * n)) := by
        rw [hrb]; unfold tubeFreq; ring
      calc ENNReal.ofReal (Real.exp (-C' * u ^ (3 / 5 : ℝ))) * (n : ℝ≥0∞) ^ 2
          = ENNReal.ofReal (Real.exp (-C' * u ^ (3 / 5 : ℝ)) * (n : ℝ) ^ 2) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (N / lam * (gaussianPDFReal 0 1
              (r (branchEnergy sg lam u) * N / (n ^ 2 * lam)) * (1 / 2))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hr]
            calc _ ≤ _ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hq (by positivity)
              _ = _ := by field_simp
        _ = ENNReal.ofReal (N / lam) * (gaussianPDF 0 1
              (r (branchEnergy sg lam u) * N / (n ^ 2 * lam)) * ENNReal.ofReal (1 / 2)) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDF]
        _ ≤ _ := by gcongr
    have hfin := hleft.trans (key.trans hright)
    rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc, mul_comm _ ((n : ℝ≥0∞) ^ 2)] at hfin
    exact (ENNReal.mul_le_mul_iff_right (by simp [hn0.ne']) (by simp)).1 hfin
  -- the parts together
  obtain ⟨ρ, -, -, hρ⟩ := X.exists_density hM
  have hdis : Pairwise (Function.onFun Disjoint fun n => branchSet sg lam (P n)) := by
    intro a b hab
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
    have : u' = u := by rw [← lower_sc_branch hs h0 u', he, lower_sc_branch hs h0 u]
    subst this
    exact Set.disjoint_left.1 (hPd hab) hu hu'
  have hun : ⋃ n, branchSet sg lam (P n) = branchSet sg lam I := by
    unfold branchSet; rw [← Set.image_iUnion, hPu]
  calc _ = ∑' n, ENNReal.ofReal (lam ^ 2) *
        ∫⁻ u in P n, ENNReal.ofReal (Real.exp (-C' * u ^ (3 / 5 : ℝ))) := by
        rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hPm hPd, hPu]
    _ ≤ ∑' n, X.total (invDisorder lam) (branchSet sg lam (P n)) (fun _ => 1) :=
        tsum_le_tsum piece
    _ = X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) := by
        rw [hρ _ _ (hJ hIm) measurable_const, ← hun,
          lintegral_iUnion (fun n => hJ (hPm n)) hdis]
        exact tsum_congr fun n => hρ _ _ (hJ (hPm n)) measurable_const

/-- The lower half of (73.1) [tube:dos] on the plane. -/
theorem tube_lower_plane : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg,
    IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam), MeasurableSet I →
      ENNReal.ofReal (lam ^ 2) *
          ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) ≤
        Space.plane.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) := by
  obtain ⟨C, u₀, hC, hu₀, h⟩ := tube_lower_torus
  refine ⟨C, u₀, hC, hu₀, fun lam h0 sg hs I hI hIm => ?_⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hm : ∀ {S : Set ℝ}, MeasurableSet S → MeasurableSet (branchSet sg lam S) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  set b := edgeShift lam
  let w : ℝ → ℝ≥0∞ := fun e =>
    ENNReal.ofReal
      (Real.exp (-C * (invDisorder lam * (shiftedEdge lam - sg * e)) ^ (3 / 5 : ℝ)))
  have hw : Measurable w := by fun_prop
  -- all tori of side at least `⌈4 √b / λ⌉`, on the open window
  have key := total_ge_of_tori hM (lower_branch_open hs h0 (isOpen_Ioo (a := u₀) (b := b))) hw
    ⌈4 * Real.sqrt b / lam⌉₊ (fun l hl hlb J hJ hJm => by
      have e : branchSet sg lam (branchEnergy sg lam ⁻¹' J) = J := branchSet_preimage hs h0 J
      have hp : branchEnergy sg lam ⁻¹' J ⊆ Set.Ioo u₀ b := by
        intro u hu
        have := (mem_branchSet_iff hs h0 _ _).1 (hJ hu)
        exact (lower_sc_branch hs h0 u) ▸ this
      have hpm : MeasurableSet (branchEnergy sg lam ⁻¹' J) :=
        (by unfold branchEnergy; fun_prop : Measurable (branchEnergy sg lam)) hJm
      have t := h lam h0 sg hs _ (hp.trans Set.Ioo_subset_Icc_self) hpm l hl
        fun u hu => lower_side_ok h0 hl hlb (hp hu).2.le
      rw [e] at t
      refine le_trans (le_of_eq ?_) t
      nth_rewrite 1 [← e]
      rw [lintegral_branchSet hs h0]
      simp only [w, lower_sc_branch hs h0])
    (J := branchSet sg lam (I ∩ Set.Ioo u₀ b)) (Set.image_mono Set.inter_subset_right)
    (hm (hIm.inter measurableSet_Ioo))
  refine le_trans (le_of_eq ?_) (key.trans (lower_total_mono _ hM
    (Set.image_mono Set.inter_subset_left) (hm (hIm.inter measurableSet_Ioo)) (hm hIm)))
  rw [lintegral_branchSet hs h0]
  simp only [w, lower_sc_branch hs h0]
  rw [setLIntegral_congr (lower_cut_ae hI)]

/-- The lower half of (73.1) [tube:dos] on tori and on the plane, with one set of constants. -/
theorem tube_lower : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg,
    IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam), MeasurableSet I → ∀ X : Space,
      (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
        ENNReal.ofReal (lam ^ 2) *
            ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) ≤
          X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) := by
  obtain ⟨C₁, u₁, hC₁, hu₁, h⟩ := tube_lower_torus
  obtain ⟨C₂, u₂, hC₂, hu₂, h'⟩ := tube_lower_plane
  refine ⟨max C₁ C₂, max u₁ u₂, lt_max_of_lt_left hC₁, lt_max_of_lt_left hu₁, ?_⟩
  intro lam h0 sg hs I hI hIm X hX
  have pos : ∀ u ∈ I, 0 ≤ u ^ (3 / 5 : ℝ) := fun u hu =>
    Real.rpow_nonneg (by linarith [(le_max_left u₁ u₂).trans (hI hu).1]) _
  have key : ∀ C ≤ max C₁ C₂, ENNReal.ofReal (lam ^ 2) *
      ∫⁻ u in I, ENNReal.ofReal (Real.exp (-(max C₁ C₂) * u ^ (3 / 5 : ℝ))) ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) := by
    intro C hC
    gcongr ENNReal.ofReal (lam ^ 2) * ?_
    refine setLIntegral_mono' hIm fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right hC (pos u hu)
    linarith
  cases X with
  | plane => exact (key _ (le_max_right _ _)).trans (h' lam h0 sg hs I
      (fun u hu => ⟨(le_max_right _ _).trans (hI hu).1, (hI hu).2⟩) hIm)
  | torus l hl => exact (key _ (le_max_left _ _)).trans (h lam h0 sg hs I
      (fun u hu => ⟨(le_max_left _ _).trans (hI hu).1, (hI hu).2⟩) hIm l hl hX)

end AndersonEdge
