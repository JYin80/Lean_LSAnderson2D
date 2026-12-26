module

public import AndersonEdge.Count.Support
public import AndersonEdge.Global.Strip

/-!
# Corollary 9: localization at every energy

The total variation of the spectral kernel on the whole axis, from the bulk, the inward strip, the
bounded strip and the exterior, with the spectral statement on the plane.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- `Σ_y e^{-β d(x, y)} < ∞` on the plane, for the eigenfunctions in Corollary 9 [cor:global]. -/
private theorem main_summable_planeDist {β : ℝ} (hβ : 0 < β) (x : Plane) :
    Summable fun y : Plane => Real.exp (-β * (planeDist x y : ℝ)) := by
  rw [bridge_planeDist]
  exact Anderson2D.purePoint_summable_exp_planeDist hβ x

/-- **The decay on the whole axis**, Corollary 9 [cor:global], on tori and on the plane: the sum
over the regions of energies, interpolated with the trivial bound one. -/
theorem var_univ (hs : CommonUpperStmt) (hb : BoundedUpperStmt) : ∃ C lam₀ : ℝ, 0 < C ∧ 0 < lam₀ ∧
    lam₀ ≤ 1 / 4 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ X : Space,
      X.VarLe (invDisorder lam) Set.univ fun d =>
        ENNReal.ofReal (C * Real.exp (-1 * Real.exp (-C * invDisorder lam) * d)) := by
  obtain ⟨d₀, u₀, K₂, hd, hd', hu₀, hK₂, H₂⟩ := var_strip hs
  obtain ⟨K₁, l₁, hK₁, hl₁, H₁⟩ := var_bulk (κ := d₀ / 2) (by linarith) (by linarith)
  obtain ⟨s, K₄, l₄, hs0, hK₄, hl₄, hl₄', H₄⟩ := var_outer
  obtain ⟨K₃, l₃, hK₃, hl₃, hl₃', H₃⟩ := var_bounded hb (u₀ + s) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = K₁ + K₂ + K₃ + K₄ := ⟨_, rfl⟩
  refine ⟨Real.exp (K + 2), min (min l₁ l₃) l₄, Real.exp_pos _, by positivity,
    (min_le_left _ _).trans ((min_le_right _ _).trans hl₃'), fun lam h0 h1 X => ?_⟩
  have g1 : lam ≤ l₁ := h1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g3 : lam ≤ l₃ := h1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g4 : lam ≤ l₄ := h1.trans (min_le_right _ _)
  have g5 : lam ≤ 1 / 4 := g3.trans hl₃'
  obtain ⟨M, hMd⟩ : ∃ M, M = invDisorder lam := ⟨_, rfl⟩
  have hM16 : 16 ≤ M := by
    rw [hMd, invDisorder, le_inv_comm₀ (by norm_num) (by positivity)]
    calc lam ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hM0 : 0 < M := by linarith
  have hMl : M * lam ^ 2 = 1 := by rw [hMd, invDisorder]; field_simp
  have up : ∀ (J : Set ℝ) (K' : ℝ), K' ≤ K →
      X.VarLe (invDisorder lam) J (fun d => ENNReal.ofReal (wideRate K' (invDisorder lam) d)) →
      X.VarLe M J fun d => ENNReal.ofReal (wideRate K M d) := fun J K' hK' h => by
    rw [← hMd] at h
    refine h.mono subset_rfl fun d => ENNReal.ofReal_le_ofReal ?_
    unfold wideRate
    gcongr
  have b1 := up _ K₁ (by linarith) (H₁ lam h0 g1 X)
  have b2 := fun sg hsg => up _ K₂ (by linarith) (H₂ lam h0 g5 sg hsg X)
  have b3 := fun sg hsg => up _ K₃ (by linarith) (H₃ lam h0 g3 sg hsg X)
  have b4 := up _ K₄ (by linarith) (H₄ lam h0 g4 X)
  have hp : IsEdgeSign 1 := by simp [IsEdgeSign]
  have hm : IsEdgeSign (-1) := by simp [IsEdgeSign]
  have m1 : MeasurableSet {E : ℝ | |E| ≤ 4 - d₀ / 2} :=
    measurableSet_le measurable_norm measurable_const
  have m2 : ∀ sg : ℝ, MeasurableSet
      {E | 4 - d₀ ≤ sg * E ∧ sg * E ≤ shiftedEdge lam - lam ^ 2 * u₀} := fun sg =>
    (measurableSet_le measurable_const (measurable_id.const_mul sg)).inter
      (measurableSet_le (measurable_id.const_mul sg) measurable_const)
  have m3 : ∀ sg, IsEdgeSign sg → MeasurableSet (branchSet sg lam (Set.Icc (-(u₀ + s)) (u₀ + s))) :=
    fun sg hsg => (measurableSet_branchSet_iff hsg h0 _).2 measurableSet_Icc
  have tot := b1.union hM0 m1 ((b2 1 hp).union hM0 (m2 1) ((b2 (-1) hm).union hM0 (m2 (-1))
    ((b3 1 hp).union hM0 (m3 1 hp) ((b3 (-1) hm).union hM0 (m3 (-1) hm) b4))))
  have half : ∀ sg, IsEdgeSign sg → ∀ E : ℝ, |E| = sg * E → ¬ |E| ≤ 4 - d₀ / 2 →
      (4 - d₀ ≤ sg * E ∧ sg * E ≤ shiftedEdge lam - lam ^ 2 * u₀) ∨
      E ∈ branchSet sg lam (Set.Icc (-(u₀ + s)) (u₀ + s)) ∨
      s * lam ^ 2 ≤ |E| - shiftedEdge lam := fun sg hsg E hE hn => by
    rw [hE] at hn ⊢
    by_cases q1 : sg * E ≤ shiftedEdge lam - lam ^ 2 * u₀
    · exact .inl ⟨by linarith [not_le.1 hn], q1⟩
    by_cases q2 : s * lam ^ 2 ≤ sg * E - shiftedEdge lam
    · exact .inr (.inr q2)
    refine .inr (.inl ((mem_branchSet_iff hsg h0 _ _).2 ?_))
    rw [← hMd]
    have q3 : M * (shiftedEdge lam - sg * E) ≤ M * (lam ^ 2 * u₀) := by
      gcongr; linarith [not_le.1 q1]
    have q4 : M * (-(s * lam ^ 2)) ≤ M * (shiftedEdge lam - sg * E) := by
      gcongr; linarith [not_le.1 q2]
    rw [← mul_assoc, hMl, one_mul] at q3
    have q5 : M * (-(s * lam ^ 2)) = -s := by linear_combination (-s) * hMl
    rw [q5] at q4
    exact ⟨by linarith, by linarith⟩
  have tot' := tot.mono (J' := Set.univ) (fun E _ => by
    by_cases q : |E| ≤ 4 - d₀ / 2
    · exact .inl q
    rcases le_total 0 E with h | h
    · rcases half 1 hp E (by rw [abs_of_nonneg h, one_mul]) q with k | k | k
      · exact .inr (.inl k)
      · exact .inr (.inr (.inr (.inl k)))
      · exact .inr (.inr (.inr (.inr (.inr k))))
    · rcases half (-1) hm E (by rw [abs_of_nonpos h, neg_one_mul]) q with k | k | k
      · exact .inr (.inr (.inl k))
      · exact .inr (.inr (.inr (.inr (.inl k))))
      · exact .inr (.inr (.inr (.inr (.inr k)))))
    (f' := fun d => ENNReal.ofReal (wideRate (K + 2) M d)) fun d => by
      have w := (wideRate_pos K M d).le
      rw [← ENNReal.ofReal_add w w, ← ENNReal.ofReal_add w (by positivity),
        ← ENNReal.ofReal_add w (by positivity), ← ENNReal.ofReal_add w (by positivity),
        ← ENNReal.ofReal_add w (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
        (mul_wideRate_le (K := K) (n := 6) le_rfl (by linarith) (by nlinarith) d))
      ring
  have h1' := X.varLe_one M hM0 Set.univ
  have fin : ∀ d : ℕ, min 1 (ENNReal.ofReal (wideRate (K + 2) M d)) ≤ ENNReal.ofReal
      (Real.exp (K + 2) * Real.exp (-1 * Real.exp (-Real.exp (K + 2) * M) * d)) := fun d => by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    exact ENNReal.ofReal_le_ofReal (min_wideRate_le (by linarith) hM0.le d)
  rw [← hMd]
  cases X with
  | plane => exact fun x y => (le_min (h1' x y) (tot' x y)).trans (fin _)
  | torus l hl => exact fun x y => (le_min (h1' x y) (tot' x y)).trans (fin _)

/-- **Corollary 9 [cor:global]** from the inward bounds (67.1) [eq:commonblock] and their version at
bounded scaled energies. -/
theorem global_of (hs : CommonUpperStmt) (hb : BoundedUpperStmt) : GlobalTarget := by
  obtain ⟨C, lam₀, hC, hl, hl', H⟩ := var_univ hs hb
  refine ⟨1, C, lam₀, one_pos, hC, hl, fun lam h0 h1 => ?_⟩
  have hM : 0 < invDisorder lam := by
    have := (invDisorder_facts h0 (h1.trans (hl'.trans (by norm_num)))).1
    linarith
  refine ⟨fun l _ x y => H lam h0 h1 (.torus l (NeZero.pos l)) x y, H lam h0 h1 .plane, ?_,
    ae_support_univ hM⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (-C * invDisorder lam) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  rw [← Set.iUnion_const (ι := ℕ) (Set.univ : Set ℝ)]
  refine planeLocalized_of_variation hM (fun _ => .univ) fun _ =>
    ⟨b / 2, by positivity, fun x => ?_⟩
  have hsum := (main_summable_planeDist (β := b / 2) (by positivity) x).mul_left C
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun y => ?_)
  refine (mul_le_mul_right (H lam h0 h1 .plane x y) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← hb]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]
  exact congrArg (fun t => C * Real.exp t) (by ring)

end AndersonEdge
