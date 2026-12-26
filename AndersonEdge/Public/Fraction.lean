module

public import AndersonEdge.Cond.Tail
public import AndersonEdge.Public.Sample
public import AndersonEdge.Scaling.Intensity

/-!
# The second ratio of Theorem 1

The tails of the conditional sample mean in Theorem 1 [th:scales] (i) and (ii), from the tails in
intensity and the power of the intensity fraction in §70.5 [ss:conditional:5].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- On a torus of scaled side at most `2 D` no state has a scaled radius above `D`, so the upper
tail of the conditional sample mean in Theorem 1 [th:scales] (i) needs no lower bound on the
side. -/
theorem condTail_short {l : ℕ} (hl : 0 < l) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) {lam D : ℝ} (hlam : 0 < lam) (hD : l * lam ≤ 2 * D)
    (q : ℝ) : (Space.torus l hl).CondTail M J (fun _ r => D < lam * r) q := by
  have : NeZero l := ⟨hl.ne'⟩
  refine (Space.condTail_iff hM hJ hv _ q).2 (le_trans (le_of_eq ?_) zero_le)
  -- no state on the torus belongs to the event
  have h0 : ∀ ω, torusSum (l := l) M J
      (fun e ψ => Space.ind (fun _ r => D < lam * r) e (torusRadius ψ)) ω = 0 := fun ω => by
    refine tsum_eq_zero_iff.2 fun e => nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => ?_)
    have h1 : (2 * torusRadius ψ : ℝ) ≤ l := by exact_mod_cast two_mul_torusRadius_le hψ.2.2
    have h2 : ¬ D < lam * torusRadius ψ := by
      have := mul_le_mul_of_nonneg_left h1 hlam.le
      exact not_lt.2 (by linarith)
    simp [Space.ind, h2]
  simp [h0]

/-- **Theorem 1 [th:scales] (ii), the second ratio** of (2.5) [eq:counts], from the first one: a
window in `[-U, U]` is divided into windows of length at most two, §70.5 [ss:conditional:5]. -/
theorem cond_second (hL : LastTest) (hG : GrowTest) : ∀ U ε : ℝ, 0 < U → 0 < ε →
    ∃ b b' : ℝ, 0 < b ∧ b < b' ∧ ∃ lam₀ > (0 : ℝ), ∃ S : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc (-U) U, ∀ X : Space, X.SideGE (S / lam) →
        (branchSet sg lam I).OrdConnected → 0 < volume (branchSet sg lam I) →
          X.CondTail (invDisorder lam) (branchSet sg lam I)
            (fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')) ε := by
  intro U ε hU hε
  obtain ⟨b, hb, HS⟩ := sample_strip hL hG
  obtain ⟨D₀, H1⟩ := sample_bounds
  obtain ⟨s₀, C, hs₀, hC, H1⟩ := H1 (1 / 160) D₀ (by norm_num) (by norm_num) le_rfl
  obtain ⟨l₁, S₁, hl₁, HW⟩ := window_bounded hb HS (β := 1 / 160) (D := D₀) (by norm_num)
    (by norm_num) U
  -- `n` parts, and the intensity tail `q` with `n C q^α = ε`
  set n := ⌈U⌉₊ with hn
  have hUn : U ≤ n := Nat.le_ceil U
  have n0 : (0 : ℝ) < n := hU.trans_le hUn
  set α : ℝ := 1 / 160 / 100 / 6 with hα
  have hα0 : 0 < α := by norm_num [hα]
  set q : ℝ := (ε / (n * C)) ^ α⁻¹ with hq
  have hC0 : 0 < C := by linarith
  have q0 : 0 < q := by positivity
  have hqe : n * (C * q ^ α) = ε := by
    rw [hq, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    field_simp
  obtain ⟨b₁, b₂, h1, h2, l₂, hl₂, S₂, HI⟩ := scales_intensity hL hG U q0
  refine ⟨b₁, b₂, h1, h2, min l₁ l₂, lt_min hl₁ hl₂, max (max S₁ S₂) s₀, ?_⟩
  intro lam hlam hle sg hsg I hI X hX hJ hv
  cases X with
  | plane => trivial
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hX' : max (max S₁ S₂) s₀ / lam ≤ l := hX
    have side : ∀ S, S ≤ max (max S₁ S₂) s₀ → S / lam ≤ l := fun S h =>
      (by gcongr : S / lam ≤ max (max S₁ S₂) s₀ / lam).trans hX'
    have hIo := (ordConnected_branchSet_iff hsg hlam I).1 hJ
    rw [volume_branchSet hsg hlam] at hv
    have hIv : 0 < volume I := pos_of_ne_zero fun h => by simp [h] at hv
    have hIn : volume I ≤ ENNReal.ofReal (2 * n) := by
      refine (measure_mono hI).trans ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨J, hJe, hJ'⟩ := window_split hIo hIv hIn
    have hJs : ∀ i, J i ⊆ Set.Icc (-U) U := fun i x hx =>
      hI (by rw [hJe]; exact Set.mem_iUnion.2 ⟨i, hx⟩)
    -- the intensity tail and the conditional tail of each part
    have tails : ∀ i, (Space.torus l hl).IntensityTail (invDisorder lam) (branchSet sg lam (J i))
        (fun _ r => ¬(b₁ ≤ lam * r ∧ lam * r ≤ b₂)) q := fun i =>
      HI lam hlam (hle.trans (min_le_right _ _)) sg hsg (J i) (hJs i) (Space.torus l hl)
        (side _ ((le_max_right _ _).trans (le_max_left _ _)))
        ((measurableSet_branchSet_iff hsg hlam _).2 (hJ' i).1.measurableSet) (by
          rw [volume_branchSet hsg hlam]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (hJ' i).2.1.ne')
    have conds : ∀ i, (Space.torus l hl).CondTail (invDisorder lam) (branchSet sg lam (J i))
        (fun _ r => ¬(b₁ ≤ lam * r ∧ lam * r ≤ b₂)) (C * q ^ α) := fun i => by
      obtain ⟨u, w, W⟩ := HW lam hlam (hle.trans (min_le_left _ _)) sg hsg l
        (side _ ((le_max_left _ _).trans (le_max_left _ _))) (J i) (hJs i) (hJ' i).1 (hJ' i).2.1
        (hJ' i).2.2
      exact condTail_power (H1 sg lam u w (J i) l W
        ((div_le_iff₀ hlam).1 (side _ (le_max_right _ _)))) q0.le (tails i)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by exact_mod_cast n0⟩, Finset.mem_univ _⟩
    have res := condTail_union (M := invDisorder lam) (s := Finset.univ)
      (F := fun _ r => ¬(b₁ ≤ lam * r ∧ lam * r ≤ b₂)) hne (J := branchSet sg lam I)
      (J' := fun i => branchSet sg lam (J i))
      (by simp only [Finset.mem_univ, Set.iUnion_true]; rw [hJe]; exact Set.image_iUnion)
      (q := fun _ => C * q ^ α) (fun _ _ => by positivity) (fun i _ => (tails i).1)
      (fun i _ => conds i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hqe] at res
    exact res

/-- Theorem 1 [th:scales] (i), the second ratio of (2.5) [eq:counts], §70.5 [ss:conditional:5]: on
every torus of scaled side at least `e^{B (1 + u)}` an intensity tail `e^{-c u}` gives the tail
`e^{-c' u}` of the conditional sample mean, and a double exponential stays a double exponential, for
every event of the energy and the radius. -/
theorem cond_edge {h₀ d₀ : ℝ} (hd₀ : 0 < d₀)
    (HS : SampleStmt (SampleRange h₀ d₀)) {c : ℝ} (hc : 0 < c) : ∃ B u₀ c' : ℝ, 0 < B ∧ 2 ≤ u₀ ∧
      0 < c' ∧ ∀ lam : ℝ, 0 < lam → lam ≤ h₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
      ∀ I ⊆ Set.Icc (u - 1) (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * d₀),
      I.OrdConnected → 0 < volume I → ∀ (l : ℕ) [NeZero l], Real.exp (B * (1 + u)) / lam ≤ l →
      ∀ F : ℝ → ℕ → Prop,
        ((Space.torus l (NeZero.pos l)).IntensityTail (invDisorder lam) (branchSet sg lam I) F
          (Real.exp (-c * u)) → (Space.torus l (NeZero.pos l)).CondTail (invDisorder lam)
            (branchSet sg lam I) F (Real.exp (-c' * u))) ∧
        ((Space.torus l (NeZero.pos l)).IntensityTail (invDisorder lam) (branchSet sg lam I) F
          (Real.exp (-Real.exp (c * u))) → (Space.torus l (NeZero.pos l)).CondTail
            (invDisorder lam) (branchSet sg lam I) F (Real.exp (-Real.exp (c' * u)))) := by
  obtain ⟨D₀, H1⟩ := sample_bounds
  obtain ⟨s₀, C, hs₀, hC, H1⟩ := H1 (1 / 160) D₀ (by norm_num) (by norm_num) le_rfl
  obtain ⟨B, hB, HW⟩ := window_edge hd₀ HS (β := 1 / 160) (D := D₀) (by norm_num)
    (by norm_num)
  set α : ℝ := 1 / 160 / 100 / 6 with hα
  have hα0 : 0 < α := by norm_num [hα]
  have hα1 : α ≤ 1 := by norm_num [hα]
  have hC0 : 0 < C := by linarith
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  set c' := α * c / 2 with hc'
  have c0 : 0 < c' := by positivity
  -- `u₀` makes both exponents smaller than the constants
  set u₀ := max 2 (max (Real.log C / c') (max (s₀ / B) ((2 * (1 + Real.log C) / α) / c'))) with hu₀
  refine ⟨B, u₀, c', hB, le_max_left _ _, c0, ?_⟩
  intro lam hlam hle sg hsg u hu I hI hIo hIv l _ hl F
  simp only [hu₀, max_le_iff] at hu
  obtain ⟨g1, g2, g3, g4⟩ := hu
  rw [div_le_iff₀' c0] at g2 g4
  rw [div_le_iff₀' hB] at g3
  obtain ⟨v, w, W⟩ := HW lam hlam hle sg hsg u g1 I hI hIo hIv l hl
  have hside : s₀ ≤ l * lam := by
    rw [div_le_iff₀ hlam] at hl
    have := Real.add_one_le_exp (B * (1 + u))
    linarith
  have P := H1 sg lam v w I l W hside
  -- a power of an exponential, in one exponent
  have pw : ∀ x : ℝ, C * Real.exp (-x) ^ α = Real.exp (Real.log C - x * α) := fun x => by
    rw [← Real.exp_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log hC0, neg_mul]
  constructor
  · intro ht
    have k : (Space.torus l (NeZero.pos l)).CondTail (invDisorder lam) (branchSet sg lam I) F
        (C * Real.exp (-c * u) ^ α) := condTail_power P (Real.exp_pos _).le ht
    refine k.mono (fun _ _ _ h => h) ?_
    rw [neg_mul, pw]
    refine Real.exp_le_exp.2 ?_
    have : c * u * α = 2 * (c' * u) := by rw [hc']; ring
    linarith
  · intro ht
    have k : (Space.torus l (NeZero.pos l)).CondTail (invDisorder lam) (branchSet sg lam I) F
        (C * Real.exp (-Real.exp (c * u)) ^ α) := condTail_power P (Real.exp_pos _).le ht
    refine k.mono (fun _ _ _ h => h) ?_
    rw [pw]
    refine Real.exp_le_exp.2 ?_
    set y := Real.exp (c' * u) with hy
    have y1 : 1 + c' * u ≤ y := by rw [hy]; linarith [Real.add_one_le_exp (c' * u)]
    have y2 : y ^ 2 ≤ Real.exp (c * u) := by
      rw [hy, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have hu0 : 0 < c * u := by
        have : 0 < u := by linarith
        positivity
      have : (2 : ℕ) * (c' * u) = α * (c * u) := by rw [hc']; push_cast; ring
      rw [this]
      nlinarith
    have g5 : 2 * (1 + Real.log C) / α ≤ y := g4.trans (by linarith)
    rw [div_le_iff₀ hα0] at g5
    have cu0 : 0 < c' * u := by
      have : 0 < u := by linarith
      positivity
    nlinarith

end AndersonEdge
