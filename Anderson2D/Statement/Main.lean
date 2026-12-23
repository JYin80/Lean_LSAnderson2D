module

public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.Output
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.LastFloor
public import Anderson2D.Legs.Loss
public import Anderson2D.ListTests.OfFail
public import Anderson2D.Resp.Sources
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Statement.Corollaries
public import Anderson2D.Statement.Final
public import Anderson2D.Trans.HostAdapter
public import Anderson2D.Trans.Join
public import Anderson2D.Trans.Output

/-!
# Theorem 1

Proposition 19 [prop:sharp], Theorem 1 [thm:bulk] and the two covering corollaries of §2
[sec:intro].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Inner Anderson2D.Trans

noncomputable section

namespace Anderson2D

/-- The statements of §§25–32 that §33 uses hold. -/
theorem inner_inputs : Inner.Inputs' := by
  exact
    { keep := RLists.leg_keep RLists.path_est
      floor := RLists.last_floor RLists.path_est
      fail := RLists.list_of_fail
      failLast := RLists.list_of_fail_last
      singular := Resp.resp_singular_chain
      sources := Resp.resp_sources_chain'
      transfer := Resp.transfer_root_unif }

/-- The statements of §§25–32 that §34 uses hold. -/
theorem trn_inputs : Trans.TrnInputs' := by
  exact
    { keep := RLists.leg_keep RLists.path_est
      loss := RLists.leg_loss RLists.path_est
      singular := Resp.resp_singular_chain
      sources := Resp.resp_sources_chain'
      transfer := Resp.transfer_root_unif }

/-- Proposition 19 [prop:sharp], transmission row. -/
theorem sharp_entry (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) : SharpEntryHyp κ := by
  exact sharp_of_ranges (inner_output_entry' κ 1 (host_stmt_holds 1) inner_inputs)
    (trn_output_entry' κ 1 (trn_host_stmt_holds κ 1 ⟨hκ, hκ4⟩) trn_inputs)

/-- Proposition 19 [prop:sharp], spectral row. -/
theorem sharp_spectral (κ a : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) (ha : 0 < a) :
    SharpSpectralHyp κ a := by
  have _ := ha
  exact sharp_of_ranges_spectral (inner_output_spectral' κ a (host_stmt_holds a) inner_inputs)
    (trn_output_spectral' κ a (trn_host_stmt_holds κ a ⟨hκ, hκ4⟩) trn_inputs)

/-- Theorem 1 [thm:bulk]. -/
theorem bulkTheorem_holds : BulkTheorem := by
  exact bulkTheorem_of_sharp sharp_entry sharp_spectral

/-- Fixed intervals crossing zero, §2 [sec:intro]. -/
theorem fixedInterval_holds : FixedIntervalTarget := by
  exact fixedInterval_of_bulk bulkTheorem_holds

/-- The regular scale (2.8) [eq:joint]. -/
theorem regularScale_holds : RegularScaleTarget := by
  exact regularScale_of_bulk bulkTheorem_holds

/-! ### Checks -/

/-- The host side of Proposition 19 [prop:sharp] is at least `100`. -/
private theorem main_side (o : Obs) {M : ℝ} (hM : 0 < M) : 100 ≤ hostSide o M := by
  have h1 : 0 < ⌈M ^ (1 / 5 : ℝ)⌉₊ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)
  have h2 : 100 ≤ Transmission.candPeriod M := by
    unfold Transmission.candPeriod Transmission.cellSide
    omega
  have h3 : 0 < ⌈M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)⌉₊ := by
    refine Nat.ceil_pos.2 (div_pos (mul_pos (pow_pos hM 4) (Real.exp_pos _)) ?_)
    exact_mod_cast (show 0 < Transmission.candPeriod M by omega)
  unfold hostSide
  exact h2.trans (Nat.le_mul_of_pos_right _ h3)

/-- A set of potentials whose complement has mass at most `V^{-60}`, `V > 1`, is not empty. -/
private theorem main_nonempty {L : ℕ} [NeZero L] (hL : 2 ≤ L) (v : NNReal)
    {S : Set (Site L → ℝ)}
    (hS : (Measure.pi fun _ : Site L => gaussianReal 0 v) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))) : S.Nonempty := by
  refine Set.ne_empty_iff_nonempty.1 fun h => ?_
  subst h
  rw [Set.compl_empty, measure_univ] at hS
  have h1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  exact hS.not_gt (ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_pow₀ (by linarith) two_ne_zero) (by norm_num)))

/-- The transmission row at `κ = 1`, at each of the energies `0` and `1`: one size and a set of
potentials that is not empty and on which the data hold. -/
example : ∀ E ∈ ({0, 1} : Set ℝ), ∃ (qg Cent Cm ρ₀ b B κm κp : ℝ) (m' : ℕ) (Cm' M Y j : ℝ) (L : ℕ)
    (_ : NeZero L) (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), 0 < b ∧ b ≤ B ∧
      Real.exp 1 ≤ M ∧ 0 < Y ∧ Real.log M ≤ j ∧ 100 ≤ L ∧ S.Nonempty ∧ ∀ v ∈ S,
        SharpData (ctNative Y E v) (Y / Transmission.trialMass M) j qg Cent Cm ρ₀ 1 b B κm κp m G m'
          Cm' := by
  intro E hE
  have hE' : |E| ≤ 4 - 1 / 2 := by
    rcases hE with rfl | rfl
    · rw [abs_zero]; norm_num
    · rw [abs_one]; norm_num
  obtain ⟨cκ, Cκ, hc, -, qg, Cent, Cm, ρ₀, b, B, κm, κp, -, -, -, -, -, hb, hbB, -, -, m₀, H⟩ :=
    sharp_entry 1 one_pos (by norm_num)
  obtain ⟨Cm', H⟩ := H m₀ le_rfl
  obtain ⟨M₀, H⟩ := H 1 1 one_pos one_pos
  have hM : Real.exp 1 ≤ max M₀ (Real.exp 1) := le_max_right _ _
  obtain ⟨Y, y1, -, -, -, j, j1, -, H⟩ := H (max M₀ (Real.exp 1)) (le_max_left _ _) E hE'
  have hL := main_side .transmission ((Real.exp_pos 1).trans_le hM)
  have : NeZero (hostSide .transmission (max M₀ (Real.exp 1))) := ⟨by omega⟩
  obtain ⟨m, G, S, -, s2, s3⟩ := H (hostSide .transmission (max M₀ (Real.exp 1))) rfl
  rw [one_mul] at j1
  exact ⟨qg, Cent, Cm, ρ₀, b, B, κm, κp, m₀, Cm', _, Y, j, _, this, m, G, S, hb, hbB, hM,
    hc.trans_le y1, j1, hL, main_nonempty (by omega) _ s3, s2⟩

/-- The spectral row at `κ = a = 1`, `E = 0` and the test energy `u = 1 / K₀ ≠ E`: one `b`, one size
and a set of potentials that is not empty and on which the data hold. -/
example : ∃ (qg Cent Cm ρ₀ bm B κm κp : ℝ) (m' : ℕ) (Cm' b M u Y j : ℝ) (L : ℕ) (_ : NeZero L)
    (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), 0 < bm ∧ bm ≤ B ∧ 0 < b ∧
      Real.exp 1 ≤ M ∧ u = 1 / scale M 0 ∧ 0 < u ∧ 0 < Y ∧ Real.log M ≤ j ∧ 100 ≤ L ∧ S.Nonempty ∧
      ∀ v ∈ S,
        SharpData (ctNative Y u v) (Y / trialMassOf (.spectral b 0) M) j qg Cent Cm ρ₀ 1 bm B κm κp
          m G m' Cm' := by
  obtain ⟨cκ, Cκ, hc, -, qg, Cent, Cm, ρ₀, bm, B, κm, κp, -, -, -, -, -, hb, hbB, -, -, m₀, H⟩ :=
    sharp_spectral 1 1 one_pos (by norm_num) one_pos
  obtain ⟨Cm', H⟩ := H m₀ le_rfl
  obtain ⟨b₁, hb₁, H⟩ := H 1 one_pos
  obtain ⟨M₀, H⟩ := H b₁ hb₁ le_rfl 1 one_pos
  obtain ⟨M, hMd⟩ : ∃ M, M = max M₀ (Real.exp 1) := ⟨_, rfl⟩
  have hM0 : M₀ ≤ M := hMd ▸ le_max_left _ _
  have hM : Real.exp 1 ≤ M := hMd ▸ le_max_right _ _
  have hMp : 0 < M := (Real.exp_pos 1).trans_le hM
  have hM1 : 1 ≤ M := (Real.one_lt_exp_iff.2 one_pos).le.trans hM
  have hh : 0 < height M 0 := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  have hK : 1 ≤ scale M 0 := by
    unfold scale
    rw [le_div_iff₀ hh, one_mul]
    linarith [height_le_one_add_log hM1 0, Real.log_le_sub_one_of_pos hMp]
  have hK0 : 0 < scale M 0 := by linarith
  have hu : 0 < 1 / scale M 0 := one_div_pos.2 hK0
  have hu1 : 1 / scale M 0 ≤ 1 := by rwa [div_le_one hK0]
  obtain ⟨Y, y1, -, -, j, j1, -, H⟩ :=
    H M hM0 0 (by constructor <;> norm_num) (1 / scale M 0)
      (by rw [abs_of_pos hu]; linarith)
      (by
        rw [sub_zero, abs_of_pos hu]
        exact div_le_div_of_nonneg_right (by norm_num) hK0.le)
  have hL := main_side (.spectral b₁ 0) hMp
  have : NeZero (hostSide (.spectral b₁ 0) M) := ⟨by omega⟩
  obtain ⟨m, G, S, -, s2, s3⟩ := H (hostSide (.spectral b₁ 0) M) rfl
  rw [one_mul] at j1
  exact ⟨qg, Cent, Cm, ρ₀, bm, B, κm, κp, m₀, Cm', b₁, M, _, Y, j, _, this, m, G, S, hb, hbB, hb₁,
    hM, rfl, hu, hc.trans_le y1, j1, hL, main_nonempty (by omega) _ s3, s2⟩

/- Every clause of Theorem 1 [thm:bulk] at one point: `κ = a = B = 1`, disorder
`max M₀ (exp 12)`, energy `0`; the counts on a torus of side `n > 1` with
`exp (scale M 0) ≤ n`; decay and variation on the side-7 torus at the sites `(0, 0)` and
`(3, 2)`, with `J = [-1, 1]`; and the plane clauses. -/
example : ∃ cLow cHigh c C C₀ M : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      Real.exp 12 ≤ M ∧
      (∃ (n : ℕ) (_ : NeZero n), 1 < n ∧ countBound n M 1 0 cLow cHigh c C) ∧
      greenBound M 0 c C C₀ ((0, 0) : Site 7) (3, 2) ∧
      variationBound M c C C₀ (Set.Icc (-1) 1) ((0, 0) : Site 7) (3, 2) ∧
      planeClauses 1 1 cLow cHigh c C C₀ M := by
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, -, hM⟩ :=
    bulkTheorem_holds 1 1 1 one_pos (by norm_num) one_pos one_pos
  obtain ⟨hcount, hgreen, hvar, hplane⟩ := hM (max M₀ (Real.exp 12)) (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ bulk 1 := by constructor <;> norm_num
  have hJ : Set.Icc (-1 : ℝ) 1 ⊆ bulk 1 := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hscale : 0 < scale (max M₀ (Real.exp 12)) 0 :=
    div_pos (lt_of_lt_of_le (Real.exp_pos 12) (le_max_right _ _))
      (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _))
  have hn : 1 < ⌈Real.exp (1 * scale (max M₀ (Real.exp 12)) 0)⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, one_mul]
    exact Real.one_lt_exp_iff.2 hscale
  have : NeZero ⌈Real.exp (1 * scale (max M₀ (Real.exp 12)) 0)⌉₊ :=
    ⟨(zero_lt_one.trans hn).ne'⟩
  exact ⟨cLow, cHigh, c, C, C₀, _, hl, hlh, hc, hC, hC₀, le_max_right _ _,
    ⟨_, this, hn, hcount 0 h0 _ (Nat.le_ceil _)⟩, hgreen 0 h0 _ _ _,
    hvar _ _ _ _ measurableSet_Icc hJ, hplane⟩

/- The fixed interval `[-1/2, 1/2]` at `κ = B = 1` and one `M ≥ e⁴`: the two bounds on the plane
and on a torus of side `n > 1`. -/
example : ∃ (cLow cHigh c cJ CJ M : ℝ) (n : ℕ) (_ : NeZero n),
    0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < cJ ∧ 0 < CJ ∧ Real.exp 4 ≤ M ∧ 1 < n ∧
      planeSetBound M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e)))
        cJ (CJ * Real.exp (-c * scale M 0)) ∧
      planeSetBound M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e)))
        cJ (CJ * Real.exp (-Real.exp (c * scale M 0))) ∧
      torusSetBound n M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e)))
        cJ (CJ * Real.exp (-c * scale M 0)) ∧
      torusSetBound n M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
        cJ (CJ * Real.exp (-Real.exp (c * scale M 0))) := by
  obtain ⟨cLow, cHigh, c, hl, hlh, hc, hJ⟩ :=
    fixedInterval_holds 1 1 one_pos (by norm_num) one_pos
  obtain ⟨cJ, CJ, MJ, hcJ, hCJ, -, hM⟩ :=
    hJ (-1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  set M := max MJ (Real.exp 4) with hMdef
  have hMc : Real.exp 4 ≤ M := le_max_right _ _
  have hM0 : 0 < M := (Real.exp_pos 4).trans_le hMc
  have hn : 1 < ⌈Real.exp (1 * M)⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, one_mul]
    exact Real.one_lt_exp_iff.2 hM0
  have : NeZero ⌈Real.exp (1 * M)⌉₊ := ⟨(zero_lt_one.trans hn).ne'⟩
  obtain ⟨⟨h1, h2⟩, htorus⟩ := hM M (le_max_left _ _)
  obtain ⟨h3, h4⟩ := htorus ⌈Real.exp (1 * M)⌉₊ (Nat.le_ceil _)
  exact ⟨cLow, cHigh, c, cJ, CJ, M, _, this, hl, hlh, hc, hcJ, hCJ, hMc, hn, h1, h2, h3, h4⟩

/- The regular scale on `I = [1, 2]`: the bound on the plane, and on a torus of side `n > 1` at
`B = 1`, each at one `M ≥ 4`. -/
example :
    (∃ aI bI CI cI M : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 4 ≤ M ∧
      planeSetBound M (Set.Icc 1 2)
        (fun _ ψ => planeHalfMassWithin ψ (Real.exp (bI * M)) ∨
          ¬planeHalfMassWithin ψ (Real.exp (CI * M)))
        cI (CI * Real.exp (-aI * M))) ∧
    ∃ (aI bI CI cI M : ℝ) (n : ℕ) (_ : NeZero n),
      0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 4 ≤ M ∧ 1 < n ∧
        torusSetBound n M (Set.Icc 1 2)
          (fun _ ψ => halfMassWithin ψ (Real.exp (bI * M)) ∨
            ¬halfMassWithin ψ (Real.exp (CI * M)))
          cI (CI * Real.exp (-aI * M)) := by
  obtain ⟨hp, ht⟩ :=
    regularScale_holds 1 2 (by norm_num) (Or.inl ⟨one_pos, by norm_num⟩)
  constructor
  · obtain ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, -, hM⟩ := hp
    exact ⟨aI, bI, CI, cI, max MI 4, h1, h2, h3, h4, le_max_right _ _, hM _ (le_max_left _ _)⟩
  · obtain ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, -, hM⟩ := ht 1 one_pos
    set M := max MI 4 with hMdef
    have hM4 : 4 ≤ M := le_max_right _ _
    have hn : 1 < ⌈Real.exp (1 * M)⌉₊ := by
      rw [Nat.lt_ceil, Nat.cast_one, one_mul]
      exact Real.one_lt_exp_iff.2 (by linarith)
    have : NeZero ⌈Real.exp (1 * M)⌉₊ := ⟨(zero_lt_one.trans hn).ne'⟩
    exact ⟨aI, bI, CI, cI, M, _, this, h1, h2, h3, h4, hM4, hn,
      hM M (le_max_left _ _) _ (Nat.le_ceil _)⟩

end Anderson2D
