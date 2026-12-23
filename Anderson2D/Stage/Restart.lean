module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.RestartStep
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.RowNode

/-!
# The restart of the spatial tests

The step unit of §14.7 of Proposition 8 [wa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-- L3-d, the restart of §14.7 over a frame: `∃ a_end, ζ₋, a_*, L₀^*` after the row and conjugation
rates, with `ζ₋^b < τ/2` and `ζ₋^b max(δ^b, a_ac, a_p) < a_endκ_w/(6400A_b)`; for every common rate
`t6.aS ≤ a_*`, at every incoming join state the first line of (14.3) [wa:spatial] at `a_end`, and at
every later stage start the restarted row tests at `ζ₋` with ratios below `1/4`. -/
def L3dStmtF'' (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ aac ap : ℝ, 0 < τ → 0 < b → b < 1 → 0 < δ → 0 < aac → 0 < ap →
  ∃ aEnd ζm aS L₀s : ℝ, 0 < aEnd ∧ 0 < ζm ∧ ζm ≤ 1 ∧
    ζm ^ b < τ / 2 ∧ ζm ^ b * max (δ ^ b) (max aac ap) <
      aEnd * kwExp / (6400 * Ab) ∧
    0 < aS ∧ aS < aEnd ∧ 16 * Real.log (1 / ζm) ≤ L₀s ∧ 2000 * Real.log 16 ≤ L₀s ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.ap = ap →
    t6.aEnd = aEnd → t6.ζm = ζm → t6.aS ≤ aS → t6.L₀s = L₀s →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => sF = s → c.s₀ < s →
      RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ
        c.j30 s (1 / 4))
    (fun _ _ _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C)

open Filter

/-! ### Elementary estimates -/

/-- A start value `ζ₋ ≤ 1/2` of the ramp below the row rate and the join rate. -/
private theorem re_zeta {b τ δ M q : ℝ} (hb : 0 < b) (hτ : 0 < τ) (hδ : 0 < δ) (hM : δ ^ b ≤ M)
    (hq : 0 < q) : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 2 ∧ ζ ^ b < τ / 2 ∧ ζ ^ b * M < q / 4 ∧
      (δ * ζ) ^ b ≤ q / 4 ∧ τ * (δ * ζ) ^ b ≤ q / 4 := by
  have hδb : 0 < δ ^ b := Real.rpow_pos_of_pos hδ _
  have hM0 : 0 < M := hδb.trans_le hM
  set t : ℝ := min (τ / 4) (min (q / (8 * (M + 1))) (q / (8 * (τ * M + 1)))) with ht
  have ht0 : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set ζ : ℝ := min (1 / 2) (t ^ (1 / b)) with hζ
  have hζ0 : 0 < ζ := lt_min (by norm_num) (Real.rpow_pos_of_pos ht0 _)
  have hζb : ζ ^ b ≤ t := by
    refine (Real.rpow_le_rpow hζ0.le (min_le_right _ _) hb.le).trans_eq ?_
    rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hb.ne', Real.rpow_one]
  have h1 : t ≤ τ / 4 := min_le_left _ _
  have h2 : t * (8 * (M + 1)) ≤ q :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : t * (8 * (τ * M + 1)) ≤ q :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hζb0 : 0 ≤ ζ ^ b := Real.rpow_nonneg hζ0.le _
  have h4 : ζ ^ b * M ≤ t * M := mul_le_mul_of_nonneg_right hζb hM0.le
  have h5 : (δ * ζ) ^ b ≤ t * M := by
    rw [Real.mul_rpow hδ.le hζ0.le, mul_comm t]
    exact mul_le_mul hM hζb hζb0 hM0.le
  have h6 : τ * (δ * ζ) ^ b ≤ τ * (t * M) := mul_le_mul_of_nonneg_left h5 hτ.le
  have htM : 0 ≤ t * M := mul_nonneg ht0.le hM0.le
  have h7 : t * M ≤ q / 8 := by nlinarith
  have h8 : τ * (t * M) ≤ q / 8 := by nlinarith
  exact ⟨ζ, hζ0, min_le_left _ _, by linarith, by linarith, by linarith, by linarith⟩

/-- The two quantities of the change of `C⁻¹` through one grid step are at most `𝔪⁻¹`: the ratio
`β_s Im ν/(β_{s'} Im ν')` minus one, and the real diagonal entry. -/
private theorem re_small {c₀ 𝔪 Y a a' r r' s s' dz ρ : ℝ} (hc₀ : 0 < c₀) (h𝔪 : 64 ≤ 𝔪)
    (hK : 2 + 6 / c₀ ≤ 𝔪) (hY : c₀ ≤ Y) (hy : |a / Y - 1| ≤ 1 / 4) (hy' : 1 / 2 ≤ a' / Y)
    (hρ : ρ ≤ 𝔪 ^ (-(1000 : ℝ))) (haa : |a' - a| ≤ ρ) (hrr : |r' - r| ≤ ρ)
    (hr : |r| ≤ 𝔪) (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' ≤ 60 * Real.log 𝔪)
    (hΔ : s' - s ≤ 𝔪 ^ (-(1000 : ℝ))) (hdz : |dz| ≤ 𝔪 ^ (-(400 : ℝ))) :
    |remVar (1 / 𝔪) s * a / (remVar (1 / 𝔪) s' * a') - 1| ≤ 𝔪⁻¹ ∧
      |(dz - (remVar (1 / 𝔪) s' * r' - remVar (1 / 𝔪) s * r)) /
        (remVar (1 / 𝔪) s' * a')| ≤ 𝔪⁻¹ := by
  have h1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have h0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  have hc6 : 0 ≤ 6 / c₀ := by positivity
  set μ : ℝ := 𝔪 ^ (-(1000 : ℝ)) with hμ
  set μ' : ℝ := 𝔪 ^ (-(400 : ℝ)) with hμ'
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos h0 _
  have hμμ' : μ ≤ μ' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hμ'1 : μ' ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hμ1 : μ ≤ 1 := hμμ'.trans hμ'1
  have hinv : 𝔪 ^ (-(1 : ℝ)) = 𝔪⁻¹ := Real.rpow_neg_one 𝔪
  have hμ𝔪 : μ * 𝔪 = 𝔪 ^ (-(999 : ℝ)) := by
    rw [hμ, show (-(999 : ℝ)) = -(1000 : ℝ) + 1 by norm_num, Real.rpow_add h0, Real.rpow_one]
  have hμ𝔪' : μ * 𝔪 ≤ μ' := by
    rw [hμ𝔪]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hμ𝔪1 : μ * 𝔪 ≤ 𝔪⁻¹ := by
    rw [hμ𝔪, ← hinv]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have ha : 3 / 4 * Y ≤ a ∧ a ≤ 5 / 4 * Y := by
    obtain ⟨e1, e2⟩ := abs_le.1 hy
    have e3 : a = a / Y * Y := (div_mul_cancel₀ a hY0.ne').symm
    have e4 := mul_le_mul_of_nonneg_right (show 3 / 4 ≤ a / Y by linarith) hY0.le
    have e5 := mul_le_mul_of_nonneg_right (show a / Y ≤ 5 / 4 by linarith) hY0.le
    rw [← e3] at e4 e5
    exact ⟨e4, e5⟩
  have ha' : c₀ / 2 ≤ a' := by
    have := (le_div_iff₀ hY0).1 hy'
    linarith
  have ha'0 : 0 < a' := lt_of_lt_of_le (by positivity) ha'
  have hΔ0 : 0 ≤ s' - s := by linarith
  set β : ℝ := remVar (1 / 𝔪) s with hβ
  set β' : ℝ := remVar (1 / 𝔪) s' with hβ'
  have hβ'0 : 0 < β' := mul_pos (one_div_pos.2 h0) (Real.exp_pos _)
  have hββ' : β = β' * Real.exp (s' - s) := by
    rw [hβ, hβ', remVar, remVar, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hγ1 : 1 / 𝔪 ≤ 1 := by
    rw [div_le_one h0]
    exact h1
  have hβ'β : β' ≤ β := by
    rw [hββ']
    exact le_mul_of_one_le_right hβ'0.le (Real.one_le_exp hΔ0)
  have hβ1 : β ≤ 1 := by
    rw [hβ, remVar]
    calc 1 / 𝔪 * Real.exp (-s) ≤ 1 * 1 :=
          mul_le_mul hγ1 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hdiff : β - β' ≤ μ := by
    have e : β' = β * Real.exp (-(s' - s)) := by
      rw [hββ', mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have e1 := Real.add_one_le_exp (-(s' - s))
    have e2 : β - β' = β * (1 - Real.exp (-(s' - s))) := by
      rw [e]
      ring
    have e3 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e4 : β * (1 - Real.exp (-(s' - s))) ≤ 1 * μ :=
      mul_le_mul hβ1 (by linarith) (by linarith) zero_le_one
    linarith
  constructor
  · have e : β * a / (β' * a') = Real.exp (s' - s) * (a / a') := by
      rw [hββ']
      field_simp
    have h2 : |a / a' - 1| ≤ 2 * μ / c₀ := by
      rw [div_sub_one ha'0.ne', abs_div, abs_of_pos ha'0, div_le_div_iff₀ ha'0 hc₀]
      have h3 : |a - a'| ≤ μ := by
        rw [abs_sub_comm]
        exact haa.trans hρ
      have h4 := mul_le_mul_of_nonneg_right h3 hc₀.le
      have h5 := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2 * μ by positivity)
      linarith
    have h6 : |Real.exp (s' - s) - 1| ≤ 2 * μ := by
      have h7 := Real.abs_exp_sub_one_le (x := s' - s)
        (by
          rw [abs_of_nonneg hΔ0]
          exact hΔ.trans hμ1)
      rw [abs_of_nonneg hΔ0] at h7
      exact h7.trans (mul_le_mul_of_nonneg_left hΔ zero_le_two)
    have h8 : |a / a'| ≤ 1 + 2 / c₀ := by
      have h9 : 2 * μ / c₀ ≤ 2 / c₀ := by
        exact div_le_div_of_nonneg_right (by linarith) hc₀.le
      have h10 := abs_add_le (a / a' - 1) 1
      rw [sub_add_cancel, abs_one] at h10
      linarith
    have h11 : Real.exp (s' - s) * (a / a') - 1 =
        (Real.exp (s' - s) - 1) * (a / a') + (a / a' - 1) := by ring
    rw [e, h11]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul h6 h8 (abs_nonneg _) (by positivity)) h2).trans ?_
    have h12 : 2 * μ * (1 + 2 / c₀) + 2 * μ / c₀ = μ * (2 + 6 / c₀) := by ring
    rw [h12]
    exact (mul_le_mul_of_nonneg_left hK hμ0.le).trans hμ𝔪1
  · have hnum : |dz - (β' * r' - β * r)| ≤ 3 * μ' := by
      have e : β' * r' - β * r = β' * (r' - r) - (β - β') * r := by ring
      have e1 : |β' * (r' - r)| ≤ μ := by
        rw [abs_mul, abs_of_pos hβ'0]
        refine (mul_le_mul (hβ'β.trans hβ1) (hrr.trans hρ) (abs_nonneg _) zero_le_one).trans_eq ?_
        rw [one_mul]
      have e2 : |(β - β') * r| ≤ μ * 𝔪 := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hβ'β)]
        exact mul_le_mul hdiff hr (abs_nonneg _) hμ0.le
      have e3 := abs_sub dz (β' * r' - β * r)
      have e4 := abs_sub (β' * (r' - r)) ((β - β') * r)
      rw [← e] at e4
      linarith
    have hden : c₀ / 2 * 𝔪 ^ (-(61 : ℝ)) ≤ β' * a' := by
      have e : 𝔪 ^ (-(60 : ℝ)) ≤ Real.exp (-s') := by
        rw [Real.rpow_def_of_pos h0]
        exact Real.exp_le_exp.2 (by linarith)
      have e1 : 𝔪 ^ (-(61 : ℝ)) = 𝔪⁻¹ * 𝔪 ^ (-(60 : ℝ)) := by
        rw [← hinv, ← Real.rpow_add h0]
        norm_num
      have e2 : 𝔪 ^ (-(61 : ℝ)) ≤ β' := by
        rw [e1, hβ', remVar, one_div]
        exact mul_le_mul_of_nonneg_left e (inv_nonneg.2 h0.le)
      rw [mul_comm β']
      exact mul_le_mul ha' e2 (Real.rpow_nonneg h0.le _) ha'0.le
    have hden0 : 0 < β' * a' := mul_pos hβ'0 ha'0
    rw [abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
    refine hnum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (inv_nonneg.2 h0.le)))
    have e1 : μ' = 𝔪 ^ (-(62 : ℝ)) * 𝔪 ^ (-(338 : ℝ)) := by
      rw [hμ', ← Real.rpow_add h0]
      norm_num
    have e2 : 𝔪⁻¹ * (c₀ / 2 * 𝔪 ^ (-(61 : ℝ))) = c₀ / 2 * 𝔪 ^ (-(62 : ℝ)) := by
      rw [← hinv, mul_left_comm, ← Real.rpow_add h0]
      norm_num
    have e3 : 𝔪 ^ (-(338 : ℝ)) ≤ c₀ / 6 := by
      have e4 : 𝔪 ^ (-(338 : ℝ)) ≤ 𝔪⁻¹ := by
        rw [← hinv]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have e5 : 6 / c₀ ≤ 𝔪 := by linarith
      have e6 := inv_anti₀ (by positivity) e5
      rw [inv_div] at e6
      exact e4.trans e6
    rw [e1, e2]
    have e7 := mul_le_mul_of_nonneg_left e3 (Real.rpow_nonneg h0.le (-(62 : ℝ)))
    have e8 := Real.rpow_nonneg h0.le (-(62 : ℝ))
    nlinarith

/-- Over a step the length factor `ℓ_s/ℓ` shrinks at most by `e^{−(s'−s)/4}`. -/
private theorem re_capLen {𝔟 s₀ s s' : ℝ} (h : s ≤ s') :
    capLen 𝔟 s₀ s ≤ capLen 𝔟 s₀ s' * Real.exp ((s' - s) / 4) := by
  have h1 : (1 : ℝ) ≤ Real.exp ((s' - s) / 4) := Real.one_le_exp (by linarith)
  unfold capLen
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1) ?_
  have e : 𝔟 ^ dExp * Real.exp (-(s - s₀) / 4) =
      𝔟 ^ dExp * Real.exp (-(s' - s₀) / 4) * Real.exp ((s' - s) / 4) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-! ### The path -/

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join at or before `i`. -/
private theorem re_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (h1 : k J ≤ i)
    (h2 : i < k (J + 1)) : lastJoin k i = J := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk.le_apply.trans h1, fun _ => h1, fun p hJp _ hp => ?_⟩
  have : k (J + 1) ≤ k p := hk.monotone hJp
  omega

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests: a failed root
search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of (14.2) [wa:ordinary]. -/
private theorem re_stop (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (DS j30 j31 : ℝ) (A B : ℝ → ℝ)
    (Δ Cp : ℝ) (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
    (dF : RespData l) (sF : ℝ)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C Δ Cp m g ℰ k ω i := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  have hm : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := by
    unfold stageDataE
    split_ifs <;> rfl
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  cases hr : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-! ### The restart -/

/-- Proposition 8 [wa:prop], §14.7: over every frame with the record `UnitFrame.OK`, the spatial
tests restart at every join. -/
theorem restart_holds : FrameGen L3dStmtF'' := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 _ Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 τ b δ aac ap hτ hb _ hδ _ hap
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  have hAb0 : 0 < Ab := one_pos.trans_le hAb
  set aEnd : ℝ := min (ap / 20) (τ * δ ^ b) with haEdef
  have haE : 0 < aEnd := lt_min (by positivity) (mul_pos hτ (Real.rpow_pos_of_pos hδ _))
  set q : ℝ := aEnd * kwExp / (1600 * Ab) with hqdef
  have hq : 0 < q := by
    have : 0 < kwExp := by norm_num [kwExp]
    positivity
  obtain ⟨ζm, hζ0, hζ2, hζτ, hζM, hζq, hζτq⟩ :=
    re_zeta (M := max (δ ^ b) (max aac ap)) hb hτ hδ (le_max_left _ _) hq
  set L : ℝ := 16 * Real.log (1 / ζm) + 2000 * Real.log 16 + 1 with hLdef
  have hlog1 : 0 ≤ Real.log (1 / ζm) :=
    Real.log_nonneg (by
      rw [le_div_iff₀ hζ0]
      linarith)
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨aEnd, ζm, aEnd / 2, L, haE, hζ0, by linarith, hζτ, ?_, half_pos haE,
    half_lt_self haE, by linarith, by linarith, ?_⟩
  · have e : aEnd * kwExp / (6400 * Ab) = q / 4 := by
      rw [hqdef]
      ring
    rw [e]
    exact hζM
  intro t6 ht6 htτ htb htδ _ htap htaE htζ _ htL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hL₂, -⟩ := ht6
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨max (8 * (Real.exp (2 * τ) + 1)) (2 * t6.L₂ + 1), 1,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC₀' : max (8 * (Real.exp (2 * τ) + 1)) (2 * t6.L₂ + 1) ≤ t8.C := h8.2.2.1
  have hC1 : 2 * t6.L₂ ≤ t8.C := by
    have := (le_max_right _ _).trans hC₀'
    linarith
  have hC2 : 8 * (Real.exp (2 * τ) + 1) ≤ t8.C := (le_max_left _ _).trans hC₀'
  have hCpos : 0 < t8.C := lt_of_lt_of_le (by positivity) hC2
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  set η : ℝ := min (1 / 16) (1 / (4 * (t6.L₂ + 1))) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη16 : η ≤ 1 / 16 := min_le_left _ _
  have hLη : t6.L₂ * η ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL₂.le).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hCpos (1 / 4) (by norm_num) Ab
  obtain ⟨C₁, A₁, Cst, Ag₀, -, -, -, -, hstepE⟩ := passDiagPath_step c₀ C₀ Ab B₀
    (max 1 t2.Cpass) aρ hc₀ hC₀ hAb (by linarith) (le_max_left _ _) haρ
  have hnodeE := passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb (by linarith)
  obtain ⟨𝔟₀, h𝔟₀⟩ := eventually_atTop.1 (restart_join hb)
  have hnumE : ∀ᶠ 𝔪 : ℝ in atTop,
      128 * (𝔪 ^ (2 * B₀ + 2 + DS) * Real.exp (-(1 / 2) * 𝔪)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * B₀ + 2 + DS) (1 / 2)
      (by norm_num)).const_mul 128
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds one_pos)
  set 𝔟₁ : ℝ := max 𝔟₀ 2 with h𝔟₁
  have h𝔟₁0 : 0 < 𝔟₁ := lt_of_lt_of_le two_pos (le_max_right _ _)
  set K : ℝ := 64 + 2 / η + (2 + 6 / c₀) + 4 * C₀ ^ 2 + 𝔟₁ ^ Ab with hKdef
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hstepE.and (hnodeE.and (hnumE.and
    ((eventually_ge_atTop 𝔪B).and ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and
      (eventually_ge_atTop K)))))))
  refine ⟨max Ag₀ 100, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hstep𝔪, hnode𝔪, hnum𝔪, h1, h2, h3, hK⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max Ag₀ 100) 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ (max Ag₀ 100) 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ (max Ag₀ 100) 𝔪 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  have hs0 : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hdiv.2.2.2.1
  have hlen := hdiv.2.2.2.2
  have hK2 : 0 ≤ 2 / η := by positivity
  have hK6 : 0 ≤ 6 / c₀ := by positivity
  have hKC : 0 ≤ 4 * C₀ ^ 2 := by positivity
  have hKb : 0 ≤ 𝔟₁ ^ Ab := Real.rpow_nonneg h𝔟₁0.le _
  have h64 : (64 : ℝ) ≤ 𝔪 := by linarith
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪η : 𝔪⁻¹ ≤ η / 2 := by
    have h : 2 / η ≤ 𝔪 := by linarith
    have h' := inv_anti₀ (by positivity) h
    rwa [inv_div] at h'
  have h𝔪c : 2 + 6 / c₀ ≤ 𝔪 := by linarith
  have h𝔟l : 𝔟₁ ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff h𝔟₁0.le h𝔟0.le hAb0).1 (le_trans (by linarith) h𝔪𝔟)
  have h𝔟join : 𝔟₀ ≤ 𝔟 := (le_max_left _ _).trans h𝔟l
  have h𝔟1 : 1 < 𝔟 := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans h𝔟l)
  -- the side and the mesh
  have hl64 : 𝔪 ^ (64 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) hl32 2
    rw [← pow_mul] at h
    rwa [show (64 : ℝ) = ((32 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    (Real.one_le_rpow h𝔪1 (by norm_num)).trans hl64
  have hpow : ∀ e : ℝ, 19 ≤ e → ((l : ℝ) ^ 2) ^ (-e) ≤ 𝔪 ^ (-(1000 : ℝ)) := fun e he => by
    refine (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg he)).trans ?_
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hl64 (by norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have hρ : ρ ≤ 𝔪 ^ (-(1000 : ℝ)) := hpow aρ haρ
  have hmeshμ : g.mesh ≤ 𝔪 ^ (-(1000 : ℝ)) :=
    le_trans hmesh (hpow _ (le_trans (by norm_num) (le_max_right _ _)))
  have hμ1 : 𝔪 ^ (-(1000 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
  have hvar : ∀ i, i < n → 0 < g.stepVarN (1 / 𝔪) i ∧
      g.stepVarN (1 / 𝔪) i ≤ 𝔪 ^ (-(1000 : ℝ)) := fun i hi => by
    refine ⟨stb_stepVar_pos g (one_div_pos.2 h𝔪0) hi, ?_⟩
    refine (stb_stepVar g (one_div_nonneg.2 h𝔪0.le) i).2.trans ?_
    have h1 : remVar (1 / 𝔪) (gridTime g i) ≤ 1 := by
      have e1 : 1 / 𝔪 ≤ 1 := by
        rw [div_le_one h𝔪0]
        exact h𝔪1
      have e2 : Real.exp (-gridTime g i) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
      exact (mul_le_mul e1 e2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
    obtain ⟨e1, e2⟩ := passDiagPath_time_step g i
    exact (mul_le_mul h1 (e2.trans hmeshμ) e1 zero_le_one).trans_eq (one_mul _)
  have hidx : ∀ J < N, k J ≤ k (J + 1) - 1 ∧ k (J + 1) - 1 < k (J + 1) ∧
      k (J + 1) - 1 + 1 = k (J + 1) ∧ k (J + 1) - 1 < n := by
    intro J hJ
    have h1 : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    have h2 : k (J + 1) ≤ k N := hk.monotone (Nat.succ_le_of_lt hJ)
    omega
  -- the draw of the last step of each stage
  refine ⟨fun _ j => {ω | ∀ y, |drawAt ω (k (j + 1) - 1) y| ≤
      g.stepVarN (1 / 𝔪) (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))},
    restart_draw_test P g (one_div_pos.2 h𝔪0) k hk N hkN 𝔪 DS _ fun j hj => ?_, ?_⟩
  · obtain ⟨hv0, hv⟩ := hvar _ (hidx j hj).2.2.2
    set v := g.stepVarN (1 / 𝔪) (k (j + 1) - 1)
    have hv6 : 𝔪 ≤ v ^ (-(1 / 6 : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos hv0 hv (show -(1 / 6 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul h𝔪0.le] at h
      refine le_trans ?_ h
      conv_lhs => rw [← Real.rpow_one 𝔪]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
    have hexp : Real.exp (-(v ^ (-(1 / 6 : ℝ))) / 2) ≤ Real.exp (-(1 / 2) * 𝔪) :=
      Real.exp_le_exp.2 (by linarith)
    have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2
      rwa [← Real.rpow_natCast (𝔪 ^ (B₀ + 1)) 2, ← Real.rpow_mul h𝔪0.le,
        show (B₀ + 1) * ((2 : ℕ) : ℝ) = 2 * B₀ + 2 by push_cast; ring] at h
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hl2 zero_le_two) hexp (Real.exp_nonneg _)
      (mul_nonneg zero_le_two (Real.rpow_nonneg h𝔪0.le _))).trans ?_
    have hDS0 : 0 < 𝔪 ^ DS := Real.rpow_pos_of_pos h𝔪0 _
    rw [Real.rpow_neg h𝔪0.le, le_div_iff₀ (by norm_num : (0 : ℝ) < 64), ← one_div,
      le_div_iff₀ hDS0]
    have e : 2 * 𝔪 ^ (2 * B₀ + 2) * Real.exp (-(1 / 2) * 𝔪) * 64 * 𝔪 ^ DS =
        128 * (𝔪 ^ (2 * B₀ + 2 + DS) * Real.exp (-(1 / 2) * 𝔪)) := by
      rw [Real.rpow_add h𝔪0 (2 * B₀ + 2) DS]
      ring
    rw [e]
    exact hnum𝔪
  intro ℰ hℰ A B hAB c d₀ c₀' ω j hj _ hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hramp1 : ∀ s₁ s : ℝ, 16 * Real.log (1 / ζm) ≤ s - s₁ → zetaRamp t6.ζm s₁ s = 1 := by
    intro s₁ s h
    unfold zetaRamp
    rw [htζ]
    refine min_eq_left ?_
    have e : ζm * Real.exp (Real.log (1 / ζm)) = 1 := by
      rw [Real.exp_log (one_div_pos.2 hζ0)]
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hζ0.le
  have hstage : ∀ J < N, L ≤ gridTime g (k (J + 1)) - gridTime g (k J) := fun J hJ =>
    le_trans (htL ▸ hL₀) (hlen J hJ).1
  have hfz : ∀ J, lastJoin k (k (J + 1) - 1) = J ∨ N < J + 1 := by
    intro J
    rcases Nat.lt_or_ge J N with h | h
    · left
      obtain ⟨e1, e2, -, -⟩ := hidx J h
      exact re_lastJoin hk e1 e2
    · exact Or.inr (by omega)
  refine ⟨fun i hi0 hij _ hprovJ => ?_, fun j' hj'1 hj'j hprov _ => ?_⟩
  -- the restart at a stage start
  · intro hsF hlt
    dsimp only at hsF hlt hprovJ ⊢
    have hin : i ≤ n := hij.trans ((hk.monotone (Nat.succ_le_of_lt hj)).trans hkN)
    set J := lastJoin k i with hJdef
    have hJi : k J ≤ i := Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi0
    have hJ : k J = i := by
      have h := g.strictMono.injective hsF
      simp only [Fin.mk.injEq] at h
      omega
    have hJ1 : 1 ≤ J := by
      by_contra h
      have h0 : J = 0 := by omega
      rw [← hJ, h0, hs0] at hlt
      exact lt_irrefl _ hlt
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJ.le.trans hij)
    obtain ⟨p, hp⟩ : ∃ p, J = p + 1 := ⟨J - 1, by omega⟩
    have hpN : p < N := by omega
    have hfzp : lastJoin k (k J - 1) = p := by
      rcases hfz p with h | h
      · rw [hp]
        exact h
      · omega
    rw [← hJ]
    have hzr : zetaRamp t6.ζm (gridTime g (k J)) (gridTime g (k J)) = ζm := by
      unfold zetaRamp
      rw [sub_self, zero_div, Real.exp_zero, mul_one, htζ]
      exact min_eq_right (hζ2.trans (by norm_num))
    rw [hzr, htδ, htb, htτ]
    have hbundle := hprovJ J (le_of_eq hJ)
    rw [hfzp] at hbundle
    obtain ⟨hord, -, -, -, -, -, hrowL, -⟩ := hbundle
    have hramp : zetaRamp t6.ζm (gridTime g (k p)) (gridTime g (k J)) = 1 := by
      refine hramp1 _ _ ?_
      have h := hstage p hpN
      rw [← hp] at h
      linarith
    change RowLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J) 𝔪 (l : ℝ) DS
      (capLen 𝔟 s₀ (gridTime g (k J))) t6.δR
      (zetaRamp t6.ζm (gridTime g (k p)) (gridTime g (k J))) t6.bS t6.τ
      (firstStart g k N (30 * Real.log 𝔪)) (gridTime g (k J)) 1 at hrowL
    rw [hramp, htδ, htb, htτ] at hrowL
    set Pre := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J with hPre
    set D := stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J) with hD'
    have hypre : ∀ x, |Pre.y x - 1| ≤ 1 / 4 := fun x =>
      rowNode_y hY (fun x => (((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 hord).1.1 x).trans hΔ) x
    have hsome : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω J).isSome := by
      cases h : stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω J with
      | some ν => rfl
      | none =>
        exfalso
        have h0 : Pre.y 0 = 0 := by
          rw [hPre, stagePreE, h]
          change ((0 : ℂ) / (m.im : ℂ)).im = 0
          rw [zero_div, Complex.zero_im]
        have := hypre 0
        rw [h0] at this
        norm_num at this
    obtain ⟨hjump, -, -, hweight⟩ := hJn J hJj
    have hroot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k J) =
        some fun x => (m.im : ℂ) * (jumpState Pre (ℰ J ω) (tStar 𝔟)).ν x := by
      obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
      have e : Pre = stagePreOfE E 𝔪 m g ℰ k ω J (some ν) := by rw [hPre, stagePreE, hν]
      unfold stageRootE
      rw [ite_eq_right (not_lt.2 (hk.monotone (Nat.zero_le J))),
        re_lastJoin hk le_rfl (hk (Nat.lt_succ_self J)), Nat.sub_self, hν]
      change stagePostE E 𝔪 𝔟 m g ℰ k ω J (some ν) = _
      unfold stagePostE
      rw [Option.bind_some, ← e]
      exact ite_eq_left hjump
    have hDdef : D = baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k J) ω, gridTime g (k J))
        ((stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k J)).getD 0) := by
      rw [hD']
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 (hk.monotone (Nat.zero_le J))),
        re_lastJoin hk le_rfl (hk (Nat.lt_succ_self J))]
    have hDν : ∀ x, D.ν x = (jumpState Pre (ℰ J ω) (tStar 𝔟)).ν x := fun x => by
      rw [hDdef, hroot]
      change (m.im : ℂ) * (jumpState Pre (ℰ J ω) (tStar 𝔟)).ν x / (m.im : ℂ) = _
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hY.ne')
    have hE1 : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
    have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪0 hY h𝔟1 ω
    have hPreRS : RootState Pre := by
      rw [hPre, stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs]
      exact hrs.1 J (by rwa [stagePreRoot_eq_E, hE1])
    have hDRS : RootState D := by
      rw [hD', stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs]
      refine hrs.2 (k J) (hk.monotone (Nat.zero_le J)) ?_
      rw [stageRoot_eq_E, hE1, hroot]
      rfl
    have hDm : D.m = Pre.m := by
      rw [hDdef]
      exact Eq.trans (b := 1 / (1 / 𝔪 * m.im)) rfl rfl
    have hDβ : D.β = Pre.β := by
      rw [hDdef]
      exact Eq.trans (b := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k J))) rfl rfl
    have hmove : ∀ x, ‖D.ν x - Pre.ν x‖ ≤ |Pre.y x| * tStar 𝔟 := fun x => by
      rw [hDν]
      exact rowNode_jump_nu Pre (ℰ J ω) hjump x
    have h30 : 30 * Real.log 𝔪 ≤ firstStart g k N (30 * Real.log 𝔪) := by
      unfold firstStart
      refine le_csInf ⟨_, N, ⟨le_rfl, ?_⟩, rfl⟩ ?_
      · rw [hsw]
        have := Real.log_nonneg h𝔪1
        linarith
      · rintro _ ⟨i, ⟨-, hi⟩, rfl⟩
        exact hi
    have hcap : firstStart g k N (30 * Real.log 𝔪) ≤ gridTime g (k J) →
        A (gridTime g (k J)) ≤ 2 * 𝔟 ^ aExp := fun h => (hAB.2.2 _ (h30.trans h)).2
    have h64DS : (64 : ℝ) ≤ 𝔪 ^ (DS + 4) := by
      refine h64.trans ?_
      conv_lhs => rw [← Real.rpow_one 𝔪]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    have hζτ2 : ζm ^ b ≤ τ / 2 := hζτ.le
    have hzq : (δ * ζm) ^ b ≤ t6.aEnd * kwExp / (1600 * Ab) / 4 := by
      rw [htaE]
      exact hζq
    have hzτq : τ * (δ * ζm) ^ b ≤ t6.aEnd * kwExp / (1600 * Ab) / 4 := by
      rw [htaE]
      exact hζτq
    rw [htb] at hweight
    exact (h𝔟₀ 𝔟 h𝔟join l Pre D hPreRS hDRS hDm hDβ hypre hmove A Ab t6.aEnd s₀
      (gridTime g (k J)) δ ζm τ 𝔪 DS (firstStart g k N (30 * Real.log 𝔪)) hweight hcap hδ hζ0
      hζ2 hζτ2 hzq hzτq hrowL.2.1 (fun h x => (hrowL.2.2 h x).trans_eq (one_mul _)) h𝔪0.le
      h64DS).2.2
  -- the first line of (14.3) at the incoming state of a join
  · dsimp only at hprov ⊢
    obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hJj : J ≤ j := by omega
    have hJN : J < N := by omega
    obtain ⟨hn1, hn2, hn3, hn4⟩ := hidx J hJN
    set p := k (J + 1) - 1 with hp
    have hp0 : k 0 ≤ p := (hk.monotone (Nat.zero_le J)).trans hn1
    have hfzp : lastJoin k p = J := re_lastJoin hk hn1 hn2
    have hbundle := hprov p hp0 hn2
    rw [hfzp] at hbundle
    have hstop := re_stop E 𝔪 𝔟 ρ m g ℰ k ω hp0 hY t2 t4 t6 t8 DS _ _ A B _ (max 1 t2.Cpass) hΔ
      (le_max_right _ _) _ Mo _ _ hbundle
    obtain ⟨hord, -, -, -, -, -, hrowL, -, hpass, -⟩ := hbundle
    have htp : gridTime g p ≤ gridTime g (k (J + 1)) := stb_time_mono g hn2.le
    have htk : gridTime g (k (J + 1)) ≤ 60 * Real.log 𝔪 := by
      rw [← hsw]
      exact stb_time_mono g (hk.monotone (Nat.succ_le_of_lt hJN))
    have htp0 : 0 ≤ gridTime g p := stb_time_nonneg g p
    have hstep := passDiagPath_time_step g p
    rw [hn3] at hstep
    have hramp : zetaRamp t6.ζm (gridTime g (k J)) (gridTime g p) = 1 := by
      refine hramp1 _ _ ?_
      have h := hstage J hJN
      have h' := hstep.2.trans (hmeshμ.trans hμ1)
      linarith
    change RowLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω p) 𝔪 (l : ℝ) DS
      (capLen 𝔟 s₀ (gridTime g p)) t6.δR
      (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g p)) t6.bS t6.τ
      (firstStart g k N (30 * Real.log 𝔪)) (gridTime g p) 1 at hrowL
    change PassConjLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω p) (↑Fam) 𝔪 𝔟 t6.ap
      (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g p)) t6.bS
      (capLen 𝔟 s₀ (gridTime g p)) t8.C t6.L₂ at hpass
    rw [hramp, htδ, htb, htτ] at hrowL
    rw [hramp, htap, htb] at hpass
    have hdraw : ∀ y, |drawAt ω p y| ≤ g.stepVarN (1 / 𝔪) p ^ (-(1 / 12 : ℝ)) := hT J hJj
    obtain ⟨ν, ν', hν, hbs, hRS', hy', -⟩ := hstep𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre
      n Ωs g E t2.CP t8.C (U.delta t8 𝔟 m.im) (max Ag₀ 100) ℰ k hk hs hΔ (le_max_left _ _) hmesh
      ω J p hn1 hn2 hn4 htp0 (htp.trans htk) (by rw [hn3]; exact htk) hstop hdraw
    obtain ⟨ν₀, hν₀, hpt, hDn⟩ := hnode𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ
      t2.CP t8.C (U.delta t8 𝔟 m.im) (max 1 t2.Cpass) ℰ k hk hs haρ hΔ (le_max_left _ _) ω J p hn1
      hn2 htp0 (htp.trans htk) hstop
    obtain rfl : ν = ν₀ := Option.some.inj (hν.symm.trans hν₀)
    have hPre := (passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hn1 hn2 hν hbs).2 hn3
    have hroot' : IsPositiveRoot
          (respHam' (stageBaseE m.im ℰ ω (J + 1)) (gridX g (1 / 𝔪) (p + 1) ω)) E
          (remVar (1 / 𝔪) (gridTime g (p + 1))) ν' ∧ ∀ x, ‖ν' x - ν x‖ ≤ ρ := by
      unfold baseStep at hbs
      split_ifs at hbs with h
      obtain rfl := Option.some.inj hbs
      exact h.exists.choose_spec
    obtain ⟨hroot', hclose⟩ := hroot'
    set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
    set Z := gridX g (1 / 𝔪) p ω with hZ
    set Z' := gridX g (1 / 𝔪) (p + 1) ω with hZ'
    set s := gridTime g p with hsdef
    set s' := gridTime g (p + 1) with hsdef'
    have hs'k : gridTime g (k (J + 1)) = s' := by rw [hsdef', hn3]
    have hss : s ≤ s' := by
      rw [← hs'k]
      exact htp
    set d := baseData H0 E (1 / 𝔪) m.im (Z, s) ν with hd
    set d' := baseData H0 E (1 / 𝔪) m.im (Z', s') ν' with hd'
    have hdRS : RootState d := passDiagNode_baseRoot hpt.realSym hpt.γ_pos hY (Z, s) ν hpt.root
    rw [hDn] at hord hrowL hpass
    change SpatialFirst (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)) (↑Fam) t6.aEnd t6.bS
      (capLen 𝔟 s₀ (gridTime g (k (J + 1)))) t8.C
    rw [hPre, hs'k, htb, htaE]
    -- the two states
    have hdy : ∀ x, |(ν x).im / m.im - 1| ≤ 1 / 4 ∧ |(ν x).re| ≤ 𝔪 := by
      intro x
      have h := (((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 hord).1.1 x).trans hΔ
      have e : d.ν x - m / (m.im : ℂ) = (ν x - m) / (m.im : ℂ) := by
        change ν x / (m.im : ℂ) - m / (m.im : ℂ) = _
        rw [sub_div]
      rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h
      constructor
      · have h1 := (Complex.abs_im_le_norm _).trans h
        rw [Complex.sub_im] at h1
        rw [div_sub_one hY.ne', abs_div, abs_of_pos hY, div_le_iff₀ hY]
        exact h1
      · have h1 := (Complex.abs_re_le_norm _).trans h
        rw [Complex.sub_re] at h1
        have h2 := abs_add_le ((ν x).re - m.re) m.re
        rw [sub_add_cancel] at h2
        have h3 : m.im ≤ C₀ * (2 + 2 * (Real.sqrt 𝔪 - 1)) := by
          refine hYhi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC₀.le)
          have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h𝔪0)
          rw [Real.log_sqrt h𝔪0.le] at h4
          linarith
        have h5 : 1 ≤ Real.sqrt 𝔪 := Real.one_le_sqrt.2 h𝔪1
        have h6 : 2 * C₀ ≤ Real.sqrt 𝔪 := by
          rw [Real.le_sqrt (by positivity) h𝔪0.le]
          have : 4 * C₀ ^ 2 ≤ 𝔪 := by linarith
          linarith [show (2 * C₀) ^ 2 = 4 * C₀ ^ 2 by ring]
        have h7 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg 𝔪)
        rw [Real.mul_self_sqrt h𝔪0.le] at h7
        have h8 : C₀ ≤ C₀ * Real.sqrt 𝔪 := le_mul_of_one_le_right hC₀.le h5
        linarith
    have hdy' : ∀ x, 1 / 2 ≤ (ν' x).im / m.im := fun x => by
      have h := hy' x
      have e : d'.y x = (ν' x).im / m.im := by
        change (ν' x / (m.im : ℂ)).im = _
        rw [Complex.div_ofReal_im]
      rwa [e] at h
    have hdz : ∀ x, |Z' x - Z x| ≤ 𝔪 ^ (-(400 : ℝ)) := fun x => by
      obtain ⟨hv0, hv⟩ := hvar p hn4
      have h := congrFun (gridX_succ_sub g (1 / 𝔪) p hn4 ω) x
      rw [Pi.sub_apply] at h
      rw [hZ', hZ, h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hdraw x) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
      refine (Real.rpow_le_rpow hv0.le hv (by norm_num)).trans ?_
      rw [← Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
    set S : Site l → ℝ := fun x => Real.sqrt (remVar (1 / 𝔪) s * (ν x).im) /
      Real.sqrt (remVar (1 / 𝔪) s' * (ν' x).im) with hSdef
    set D1 : Site l → ℝ := fun x => (Z' x - Z x -
      (remVar (1 / 𝔪) s' * (ν' x).re - remVar (1 / 𝔪) s * (ν x).re)) /
        (remVar (1 / 𝔪) s' * (ν' x).im) with hD1def
    have hrel : d'.C⁻¹ = diagonal (fun x => (S x : ℂ)) * d.C⁻¹ * diagonal (fun x => (S x : ℂ)) +
        diagonal (fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1)) :=
      restart_C_inv_step (one_div_pos.2 h𝔪0) hY (Z, s) (Z', s') ν ν' hpt.root hroot' S D1
        (fun _ => rfl) (fun _ => rfl)
    have hsmall : ∀ x, |S x ^ 2 - 1| ≤ 𝔪⁻¹ ∧ |D1 x| ≤ 𝔪⁻¹ := by
      intro x
      have haa : |(ν' x).im - (ν x).im| ≤ ρ := by
        have h := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hclose x)
        rwa [Complex.sub_im] at h
      have hrr : |(ν' x).re - (ν x).re| ≤ ρ := by
        have h := (Complex.abs_re_le_norm (ν' x - ν x)).trans (hclose x)
        rwa [Complex.sub_re] at h
      obtain ⟨h1, h2⟩ := re_small hc₀ h64 h𝔪c hYlo (hdy x).1 (hdy' x) hρ haa hrr (hdy x).2
        htp0 hss (hs'k ▸ htk) (hs'k ▸ hstep.2.trans hmeshμ) (hdz x)
      refine ⟨?_, h2⟩
      have e : S x ^ 2 = remVar (1 / 𝔪) s * (ν x).im / (remVar (1 / 𝔪) s' * (ν' x).im) := by
        have e1 : 0 ≤ remVar (1 / 𝔪) s * (ν x).im :=
          mul_nonneg (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)).le (hpt.root.2.2 x).le
        have e2 : 0 ≤ remVar (1 / 𝔪) s' * (ν' x).im :=
          mul_nonneg (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)).le (hroot'.2.2 x).le
        simp only [hSdef]
        rw [div_pow, Real.sq_sqrt e1, Real.sq_sqrt e2]
      rw [e]
      exact h1
    have hS0 : ∀ x, 0 ≤ S x := fun x => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hη2 : 𝔪⁻¹ ≤ η / 2 := h𝔪η
    have hS8 : ∀ x, |S x - 1| ≤ 1 / 8 := fun x => by
      have h1 : |S x - 1| ≤ |S x ^ 2 - 1| := by
        have e : S x ^ 2 - 1 = (S x - 1) * (S x + 1) := by ring
        rw [e, abs_mul, abs_of_nonneg (show 0 ≤ S x + 1 by linarith [hS0 x])]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [hS0 x])
      have := (h1.trans (hsmall x).1).trans hη2
      linarith
    have hηS : ∀ x, |D1 x| + |S x ^ 2 - 1| ≤ η := fun x => by
      have h1 := (hsmall x).1
      have h2 := (hsmall x).2
      linarith
    have hhh : d'.h = d.h * Real.exp (-(s' - s)) := by
      change m.im ^ 2 * remVar (1 / 𝔪) s' / (1 / (1 / 𝔪 * m.im)) =
        m.im ^ 2 * remVar (1 / 𝔪) s / (1 / (1 / 𝔪 * m.im)) * Real.exp (-(s' - s))
      have e : remVar (1 / 𝔪) s' = remVar (1 / 𝔪) s * Real.exp (-(s' - s)) := by
        rw [remVar, remVar, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [e]
      ring
    have hh0 : 0 < d.h := div_pos hdRS.1 hdRS.2.1
    have hmass : ∀ x, d.mass x ≤ 2 * d'.mass x := by
      intro x
      have hy1 : d.y x = (ν x).im / m.im := by
        change (ν x / (m.im : ℂ)).im = _
        rw [Complex.div_ofReal_im]
      have hy2 : d'.y x = (ν' x).im / m.im := by
        change (ν' x / (m.im : ℂ)).im = _
        rw [Complex.div_ofReal_im]
      have hy10 : 0 < d.y x := by
        rw [hy1]
        exact div_pos (hpt.root.2.2 x) hY
      have hy20 : 0 < d'.y x := by
        rw [hy2]
        exact div_pos (hroot'.2.2 x) hY
      have hS2 : S x ^ 2 = Real.exp (s' - s) * (d.y x / d'.y x) := by
        have e1 : 0 ≤ remVar (1 / 𝔪) s * (ν x).im :=
          mul_nonneg (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)).le (hpt.root.2.2 x).le
        have e2 : 0 ≤ remVar (1 / 𝔪) s' * (ν' x).im :=
          mul_nonneg (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)).le (hroot'.2.2 x).le
        have e3 : remVar (1 / 𝔪) s = remVar (1 / 𝔪) s' * Real.exp (s' - s) := by
          rw [remVar, remVar, mul_assoc, ← Real.exp_add]
          congr 2
          ring
        have e4 : remVar (1 / 𝔪) s' ≠ 0 :=
          (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)).ne'
        have e5 := (hroot'.2.2 x).ne'
        simp only [hSdef]
        rw [div_pow, Real.sq_sqrt e1, Real.sq_sqrt e2, hy1, hy2, e3]
        field_simp
      have hS3 : S x ^ 2 ≤ 17 / 16 := by
        have h1 := (le_abs_self _).trans (hsmall x).1
        linarith
      have e : d.mass x = (S x ^ 2) ^ 2 * Real.exp (-(s' - s)) * d'.mass x := by
        have e1 : Real.exp (s' - s) * Real.exp (-(s' - s)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have e2 : d'.y x ≠ 0 := hy20.ne'
        have e3 : (Real.exp (s' - s) * (d.y x / d'.y x)) ^ 2 * Real.exp (-(s' - s)) *
              (d.h * Real.exp (-(s' - s)) * d'.y x ^ 2) =
            d.h * (d.y x / d'.y x * d'.y x) ^ 2 *
              (Real.exp (s' - s) * Real.exp (-(s' - s))) ^ 2 := by ring
        rw [RespData.mass, RespData.mass, hhh, hS2, e3, e1, div_mul_cancel₀ _ e2, one_pow,
          mul_one]
      have hm' : 0 ≤ d'.mass x := mul_nonneg (by
        rw [hhh]
        exact (mul_pos hh0 (Real.exp_pos _)).le) (sq_nonneg _)
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hm'
      have h1 := pow_le_pow_left₀ (sq_nonneg (S x)) hS3 2
      have h2 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact (mul_le_mul h1 h2 (Real.exp_nonneg _) (sq_nonneg _)).trans (by norm_num)
    set R := capLen 𝔟 s₀ s with hRdef
    set R' := capLen 𝔟 s₀ s' with hR'def
    have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_left _ _)
    set lam := Real.sqrt d'.h / R' / (Real.sqrt d.h / R) with hlam
    have hden : 0 < Real.sqrt d.h / R := div_pos (Real.sqrt_pos.2 hh0) hR0
    have hlam0 : 0 ≤ lam :=
      div_nonneg (div_nonneg (Real.sqrt_nonneg _) hR'0.le) hden.le
    have hlam1 : lam ≤ 1 := by
      rw [hlam, div_le_one hden, div_le_div_iff₀ hR'0 hR0]
      have e : Real.sqrt d'.h = Real.sqrt d.h * Real.exp (-(s' - s) / 2) := by
        rw [hhh, Real.sqrt_mul hh0.le, Real.exp_half]
      have hcl : R ≤ R' * Real.exp ((s' - s) / 4) := re_capLen hss
      have e1 : Real.exp (-(s' - s) / 2) * Real.exp ((s' - s) / 4) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by linarith)
      rw [e]
      calc Real.sqrt d.h * Real.exp (-(s' - s) / 2) * R
          ≤ Real.sqrt d.h * Real.exp (-(s' - s) / 2) * (R' * Real.exp ((s' - s) / 4)) :=
            mul_le_mul_of_nonneg_left hcl (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
        _ = Real.sqrt d.h * R' *
              (Real.exp (-(s' - s) / 2) * Real.exp ((s' - s) / 4)) := by ring
        _ ≤ Real.sqrt d.h * R' * 1 :=
            mul_le_mul_of_nonneg_left e1 (mul_nonneg (Real.sqrt_nonneg _) hR'0.le)
        _ = Real.sqrt d.h * R' := mul_one _
    refine restart_spatial_step (d := d) (d' := d') (δ := δ) (τ := τ) (a := ap) (L₂ := t6.L₂)
      (η := η) (R := R) (lam := lam) hdRS hRS' rfl S D1 hrel hmass hR0 hlam0 hlam1
      (div_mul_cancel₀ _ hden.ne').symm (fun F hF x => (hFam.1 F hF).1 x) hFam.2.1 hb hδ haE
      (min_le_right _ _) ((min_le_left _ _).trans (by linarith)) hS8 hηS hL₂.le hLη ?_ hrowL.2.1
      hC1 hC2
    intro w hw a' ha0 ha1 F hF σ hσ
    have hpr : a' ≤ passRate 𝔪 ap w := by
      refine ha1.trans ?_
      unfold passRate
      split_ifs <;> linarith
    have h := (hpass w hw a' ha0 hpr F hF σ hσ).1
    simpa only [conjW, Real.one_rpow, mul_one] using h

end Anderson2D.Stage
