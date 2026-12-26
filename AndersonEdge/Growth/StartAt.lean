module

public import AndersonEdge.Growth.Jumps
public import AndersonEdge.Growth.Project

/-!
# The start of the trace estimate at an observation

(37.3) [eq:L24] at `s⁺`, §38.3 [sub:growth-3]: the projection of the preceding interval, the change
at the observation and the fourth powers give `N₀ + S₀ ≤ e^{−γB_s}` for the updated point columns.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The discarded map `V = X(I − P)` of §38.3 [sub:growth-3], in the padded columns. -/
def discCols {l : ℕ} [NeZero l] {N m : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l) (pt : Fin N → Fin m)
    (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) : Matrix (Site l) (Fin N × Fin m) ℝ :=
  padCols (pointCols w x) pt * (1 - P)

/-- The first norms of the discarded map are at most `u⁴`, §38.3 [sub:growth-3], for `m ≤ u` parts
of rank at most `u` each. -/
theorem discCols_first : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l : ℕ) [NeZero l] (N m : ℕ) (u : ℝ) (w : Fin N → ℝ)
    (x : Fin N → Site l) (pt : Fin N → Fin m) (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ),
    u₀ ≤ u → (∀ j, 0 ≤ w j) → ∑ j, w j ≤ u ^ (1.1 : ℝ) → (m : ℝ) ≤ u → Pᵀ = P ∧ P * P = P →
    (P.rank : ℝ) ≤ m * u → firstSq (discCols w x pt P) ≤ u ^ 4 := by
  obtain ⟨u₀, hu₀, h⟩ := first_power
  refine ⟨u₀, hu₀, fun l _ N m u w x pt P hu hw hws hmu hP hrk => ?_⟩
  have hF : firstSq (padCols (pointCols w x) pt) = ∑ j, w j :=
    (padCols_gram ⟨1, 1, 1, 0⟩ ⟨1, 1, 1, 0⟩ (pointCols w x) (pointCols w x) pt).2.1.trans
      (pointCols_gram ⟨1, 1, 1, 0⟩ hw x).2
  have hu0 : 0 ≤ u := by linarith
  have hW : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  refine (split_first (padCols (pointCols w x) pt) P hP.1 hP.2).trans ?_
  rw [hF]
  refine le_trans ?_ (h u m u _ hu (Nat.cast_nonneg m) hmu hu0 le_rfl hW hws)
  gcongr

/-! ### The columns of the discarded map -/

/-- The columns of the discarded map vanish off the label sites. -/
private theorem startAt_support {l : ℕ} [NeZero l] {N m : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l)
    (pt : Fin N → Fin m) (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) (i : Fin N × Fin m) :
    ∀ a ∉ Set.range x, colC (discCols w x pt P) i a = 0 := by
  intro a ha
  have h0 : ∀ j, padCols (pointCols w x) pt a j = 0 := fun j => by
    have : a ≠ x j.1 := fun h => ha ⟨j.1, h.symm⟩
    simp [padCols, pointCols, this]
  simp [colC, discCols, Matrix.mul_apply, h0]

/-- `∑_i‖x_i‖₂² ≤ ∑_i‖x_i‖₁²`. -/
private theorem startAt_l2_first {l : ℕ} [NeZero l] {N m : ℕ}
    (X : Matrix (Site l) (Fin N × Fin m) ℝ) : ∑ i, l2sq (colC X i) ≤ firstSq X := by
  unfold firstSq
  refine Finset.sum_le_sum fun i _ => ?_
  unfold l2sq colC
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- `1 + (rank P)^{1/2} ≤ u⁴` for a rank at most `mu` with `m ≤ u`. -/
private theorem startAt_rank {k m u : ℝ} (hu : 2 ≤ u) (hmu : m ≤ u) (hk : k ≤ m * u) :
    1 + √k ≤ u ^ 4 := by
  have h1 : √k ≤ u := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h2 : 1 + u ≤ u ^ 4 := by
    nlinarith [sq_nonneg (u ^ 2), sq_nonneg u, pow_pos (show 0 < u by linarith) 3]
  linarith

/-! ### The start at a return and at the insertion -/

/-- (37.3) [eq:L24] at `s⁺` with `B_s = s`, §38.3 [sub:growth-3]: at a return and at an observation
without a jump. The numbers `R` and `C₀` are chosen after `c₁a` and the constants of the entries. -/
theorem start_late (c₁ a Ce Cb : ℝ) (hc : 0 < c₁ * a) (ha : 0 ≤ a ∧ a ≤ 1) (hCe : 0 ≤ Ce)
    (hCb : 0 ≤ Cb) : ∃ R₀ C₂ : ℝ, 2 ≤ R₀ ∧ ∀ R C₀ : ℝ, R₀ ≤ R → C₂ ≤ C₀ → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (N m : ℕ) (u r s : ℝ) (H H' : Matrix (Site l) (Site l) ℂ) (E E' : ℝ)
      (d d' : RespData l) (w : Fin N → ℝ) (x : Fin N → Site l) (pt : Fin N → Fin m)
      (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ), u₀ ≤ u → d.m = u →
    StatePt H E d → StatePt H' E' d' → 0 ≤ r → R * r ≤ s → C₀ * Real.log u ≤ s → s ≤ u →
    (∀ j, 0 ≤ w j) → ∑ j, w j ≤ u ^ (1.1 : ℝ) → (m : ℝ) ≤ u →
    ProjGood d (pointCols w x) pt P (m * (a * u)) (m * Real.exp (-(c₁ * (a * s) / 2))) →
    (∀ y z, Real.log (2 + (‖d.G y z‖ + 1 / d.y y)) ≤
      Ce * (1 + Cb * (1 + r) + √(1 + s) + (1 + s) / √u)) →
    RetStep d d' w x (Real.exp (-(Real.exp s / 24))) →
      zeroOut d' (discCols w x pt P) ≤ Real.exp (-(growGam c₁ a * s)) := by
  obtain ⟨R₀, C₃, hR₀, H1⟩ := entry_late Ce Cb (c₁ * a / 48) hCe hCb (by positivity)
  obtain ⟨C₄, u₂, -, H2⟩ := saving_late c₁ a hc
  obtain ⟨u₃, -, H3⟩ := discCols_first
  refine ⟨R₀, max C₃ C₄, hR₀, fun R C₀ hR hC => ?_⟩
  obtain ⟨u₁, -, H1⟩ := H1 R C₀ hR ((le_max_left _ _).trans hC)
  refine ⟨max 2 (max u₁ (max u₂ u₃)), (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), ?_⟩
  intro l _ N m u r s H H' E E' d d' w x pt P hu hm hd hd' hr hRr hCs hsu hw hws hmu hP hb hJ
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2, hu3⟩ := hu
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hrk : (P.rank : ℝ) ≤ m * u := hP.rank.trans (by
    have : (0 : ℝ) ≤ m * u := by positivity
    nlinarith [ha.2])
  have hF := H3 l N m u w x pt P hu3 hw hws hmu hP.proj hrk
  obtain ⟨n0, n1, -, -⟩ := sumSe_bounds d (fun _ => 0) 0 le_rfl (discCols w x pt P)
  have hF0 : 0 ≤ firstSq (discCols w x pt P) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hη := Real.exp_pos (-(Real.exp s / 24))
  have hch : errSize (gramMat d' (pointCols w x) - gramMat d (pointCols w x)) ≤
      Real.exp (-(Real.exp s / 24)) := by
    rw [(pointCols_gram d' hw x).1, (pointCols_gram d hw x).1]; exact hJ.change
  have he0 := (errSize_rules (gramMat d' (pointCols w x) - gramMat d (pointCols w x)) 0
    (Function.Embedding.refl _)).1
  refine H2 u s m _ _ _ _ _ _ hu2 (((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC)
    hlog)).trans hCs) (Nat.cast_nonneg _) hmu hF0 hF n0 hP.trace
    ((H1 u r s hu1 hr hRr hCs hsu).trans (le_of_eq (by ring))) (hm ▸ fourth_start hd hb _ _) ?_ ?_
  · refine (discard_jump hd hd' (pointCols w x) (pointCols w x) pt P hP.proj).trans
      (add_le_add le_rfl ?_)
    exact mul_le_mul (startAt_rank hu0 hmu hrk) hch he0 (by positivity)
  · have h1 : ∀ i, √(outF d' (fun _ => 0) 0 false (colC (discCols w x pt P) i)) ≤
        2 * √(outF d (fun _ => 0) 0 false (colC (discCols w x pt P) i)) +
          Real.exp (-(Real.exp s / 24)) * l2sq (colC (discCols w x pt P) i) := fun i =>
      hJ.fourth _ (startAt_support w x pt P i)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((startAt_l2_first _).trans hF) hη.le

/-- (37.3) [eq:L24] at `i⁺` with `B_i = L`, §38.3 [sub:growth-3]: the projection of the preceding
interval and the updated sites of the labels. -/
theorem start_insert (c₁ a : ℝ) (hc : 0 < c₁ * a) (ha : 0 ≤ a ∧ a ≤ 1) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (N m : ℕ) (u s : ℝ) (H H' : Matrix (Site l) (Site l) ℂ) (E E' : ℝ)
      (d d' : RespData l) (w : Fin N → ℝ) (x x' : Fin N → Site l) (pt : Fin N → Fin m)
      (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ), u₀ ≤ u → d'.m = u →
    StatePt H E d → StatePt H' E' d' → Lower.insertTime u ≤ s →
    (∀ j, 0 ≤ w j) → ∑ j, w j ≤ u ^ (1.1 : ℝ) → (m : ℝ) ≤ u →
    ProjGood d (pointCols w x) pt P (m * (a * u)) (m * Real.exp (-(c₁ * (a * s) / 2))) →
    InsStep d d' w x x' (Lower.listCost u / 1000) (Real.exp (-(Lower.listCost u / 40))) →
      zeroOut d' (discCols w x' pt P) ≤ Real.exp (-(growGam c₁ a * Lower.listCost u)) := by
  obtain ⟨u₂, -, H2⟩ := saving_insert c₁ a hc
  obtain ⟨u₃, -, H3⟩ := discCols_first
  refine ⟨max 2 (max u₂ u₃), (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), ?_⟩
  intro l _ N m u s H H' E E' d d' w x x' pt P hu hm hd hd' hs hw hws hmu hP hJ
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu2, hu3⟩ := hu
  have hrk : (P.rank : ℝ) ≤ m * u := hP.rank.trans (by
    have : (0 : ℝ) ≤ m * u := by positivity
    nlinarith [ha.2])
  have hF := H3 l N m u w x' pt P hu3 hw hws hmu hP.proj hrk
  obtain ⟨n0, -, -, -⟩ := sumSe_bounds d' (fun _ => 0) 0 le_rfl (discCols w x' pt P)
  have hF0 : 0 ≤ firstSq (discCols w x' pt P) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hch : errSize (gramMat d' (pointCols w x') - gramMat d (pointCols w x)) ≤
      Real.exp (-(Lower.listCost u / 40)) := by
    rw [(pointCols_gram d' hw x').1, (pointCols_gram d hw x).1]; exact hJ.change
  have he0 := (errSize_rules (gramMat d' (pointCols w x') - gramMat d (pointCols w x)) 0
    (Function.Embedding.refl _)).1
  refine H2 u s m _ _ _ _ hu2 hs (Nat.cast_nonneg _) hmu hF0 hF n0 ?_ le_rfl
    (by have h4 := fourth_start hd' hJ.entry (fun _ => 0) (discCols w x' pt P); rwa [hm] at h4)
  refine (discard_jump hd hd' (pointCols w x) (pointCols w x') pt P hP.proj).trans
    (add_le_add hP.trace ?_)
  exact mul_le_mul (startAt_rank hu0 hmu hrk) hch he0 (by positivity)

end AndersonEdge
