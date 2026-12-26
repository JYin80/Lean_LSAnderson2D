module

public import AndersonEdge.Cond.Match
public import AndersonEdge.Cond.Mean
public import AndersonEdge.Volume.Outer

/-!
# The unmatched states

A state without a partner has an energy near an end of the window, a center in a strip or a collar
of the squares, or no center. The expected number of each kind, §70.2 [ss:conditional:2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

open Classical in
/-- A mark that is at least one at a state without a center outside a set `S` of sites: the products
of the block norms at pairs of patches at distance at least `b / 20`, with the factor `τ⁻²`, and
twice the mass in `S`, §70.2 [ss:conditional:2]. -/
def lostMark (h b τ : ℝ) (S : Finset (Site l)) (ψ : Site l → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (τ⁻¹ ^ 2) * (∑ p ∈ (hatNodes l (scaleLen h 1) ×ˢ hatNodes l (scaleLen h 1)).filter
      (fun p => b / 20 ≤ h * torusDist p.1 p.2),
    ENNReal.ofReal (torusBlock ψ p.1 (10 * scaleLen h 1) * torusBlock ψ p.2 (10 * scaleLen h 1))) +
  2 * ∑ x ∈ S, ‖ψ x‖ₑ ^ 2

/-- The parts of a window of center `u` and length `w` within `κ` of its ends: "drop states at
either end of `I`", §70.2 [ss:conditional:2]. -/
def endCollar (u w κ : ℝ) : Set ℝ :=
  Set.Icc (u - w / 2) (u - w / 2 + κ) ∪ Set.Icc (u + w / 2 - κ) (u + w / 2)

/-! ### Distances, balls and patches -/

omit [NeZero l] in
/-- The torus distance is symmetric, §70.2 [ss:conditional:2]. -/
private theorem lost_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance, §70.2 [ss:conditional:2]. -/
private theorem lost_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have t : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := fun a b d => by
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := t x.1 y.1 z.1
  have h2 := t x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Membership in the closed ball, §70.2 [ss:conditional:2]. -/
private theorem lost_mem_tball {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- A patch has at least one site and scaled side at most `1 + h`, §70.2 [ss:conditional:2]. -/
private theorem lost_scale {h : ℝ} (hh : 0 < h) :
    1 ≤ scaleLen h 1 ∧ h * scaleLen h 1 ≤ 1 + h := by
  have e : scaleLen h 1 = ⌈1 / h⌉₊ := by simp [scaleLen, formLen]
  rw [e]
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), ?_⟩
  have := Nat.ceil_lt_add_one (show 0 ≤ 1 / h by positivity)
  calc h * ⌈1 / h⌉₊ ≤ h * (1 / h + 1) := by gcongr
    _ = 1 + h := by field_simp

/-- "Partition each torus into unit patches": the balls of radius `a` about the nodes of spacing `a`
cover the torus, §70.2 [ss:conditional:2]. -/
private theorem lost_cover {a : ℕ} (ha : 1 ≤ a) (hl : 2 * a ≤ l) (z : Site l) :
    ∃ c ∈ hatNodes l a, z ∈ tball c a := by
  obtain ⟨θ, -, h2, h3, -⟩ := torusHats ha hl
  by_contra hc
  push Not at hc
  have := h3 z
  rw [Finset.sum_eq_zero fun c hc' => ?_] at this
  · exact zero_ne_one this
  · by_contra h0
    exact hc c hc' (lost_mem_tball.2 (h2 c z fun h => h0 (by rw [h]; norm_num)).le)

/-- The mass of a union of sets is at most the sum of the masses, §70.2 [ss:conditional:2]. -/
private theorem lost_biUnion {ι κ : Type*} [DecidableEq ι] (M : Finset κ) (T : κ → Finset ι)
    (ψ : ι → ℂ) : ∑ z ∈ M.biUnion T, ‖ψ z‖ ^ 2 ≤ ∑ c ∈ M, ∑ z ∈ T c, ‖ψ z‖ ^ 2 := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a M ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := T a) (s₂ := M.biUnion T) (f := fun z => ‖ψ z‖ ^ 2)
    have h2 : 0 ≤ ∑ z ∈ T a ∩ M.biUnion T, ‖ψ z‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    linarith

/-- The square of the block norm is the mass of the ball, as in (4.2) [fmm:corr]. -/
private theorem lost_block_sq (ψ : Site l → ℂ) (x : Site l) (R : ℕ) :
    torusBlock ψ x R ^ 2 = ∑ z ∈ tball x R, ‖ψ z‖ ^ 2 := by
  unfold torusBlock tball
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity), Finset.sum_filter]

/-! ### One unit vector -/

/-- A unit vector with norm at most `τ ≤ 1/2` outside a ball inside `S` has at least half of its
mass in `S`, §70.2 [ss:conditional:2]. -/
private theorem lost_strip {τ : ℝ} (hτ' : τ ≤ 1 / 2) {ψ : Site l → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) {x : Site l} {r : ℕ} {S : Finset (Site l)} (hS : tball x r ⊆ S)
    (hx : vecOn ψ (tball x r)ᶜ ≤ τ) : 1 ≤ 2 * ∑ y ∈ S, ‖ψ y‖ₑ ^ 2 := by
  have h0 : 0 ≤ vecOn ψ (tball x r)ᶜ := Real.sqrt_nonneg _
  have h1 : ∑ y ∈ tball x r, ‖ψ y‖ ^ 2 = 1 - vecOn ψ (tball x r)ᶜ ^ 2 := by
    unfold vecOn
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), ← hψ,
      ← Finset.sum_add_sum_compl (tball x r) fun y => ‖ψ y‖ ^ 2]
    ring
  have h2 : 1 / 2 ≤ ∑ y ∈ S, ‖ψ y‖ ^ 2 := by
    calc (1 / 2 : ℝ) ≤ ∑ y ∈ tball x r, ‖ψ y‖ ^ 2 := by rw [h1]; nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
  have h3 : ∑ y ∈ S, ‖ψ y‖ₑ ^ 2 = ENNReal.ofReal (∑ y ∈ S, ‖ψ y‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun y _ => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h3, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- "If no such center exists then" the pair sum of the patch masses at distance at least
`b / 20` is at least `τ²`, "by summing first against the mass of each possible center", and
`m_X m_Y ≤ ‖P_X f‖ ‖P_Y f‖`, §70.2 [ss:conditional:2]. -/
private theorem lost_pairs {h b τ : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 20) (hb : 21 ≤ b)
    (hl : 2 * scaleLen h 1 ≤ l) (hτ : 0 < τ) {ψ : Site l → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (h1 : ∀ x, τ < vecOn ψ (tball x (nearRadius h b))ᶜ) :
    1 ≤ ENNReal.ofReal (τ⁻¹ ^ 2) *
      ∑ p ∈ (hatNodes l (scaleLen h 1) ×ˢ hatNodes l (scaleLen h 1)).filter
          (fun p => b / 20 ≤ h * torusDist p.1 p.2),
        ENNReal.ofReal
          (torusBlock ψ p.1 (10 * scaleLen h 1) * torusBlock ψ p.2 (10 * scaleLen h 1)) := by
  classical
  obtain ⟨a1, a2⟩ := lost_scale hh
  set a := scaleLen h 1 with ha
  set r := nearRadius h b with hr
  set N := hatNodes l a with hN
  set B : Site l → ℝ := fun x => torusBlock ψ x (10 * a) with hB
  have B0 : ∀ x, 0 ≤ B x := fun _ => Real.sqrt_nonneg _
  have Bs : ∀ x, B x ^ 2 = ∑ z ∈ tball x (10 * a), ‖ψ z‖ ^ 2 := fun x => lost_block_sq ψ x _
  have B1 : ∀ x, B x ≤ 1 := fun x => by
    have : B x ^ 2 ≤ 1 := by
      rw [Bs, ← hψ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    nlinarith [B0 x]
  have cov : ∀ (R M : Finset (Site l)), (∀ z ∈ R, ∃ c ∈ M, z ∈ tball c a) →
      ∑ z ∈ R, ‖ψ z‖ ^ 2 ≤ ∑ c ∈ M, B c := by
    intro R M hM
    calc ∑ z ∈ R, ‖ψ z‖ ^ 2 ≤ ∑ z ∈ M.biUnion fun c => tball c (10 * a), ‖ψ z‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity
          obtain ⟨c, h2, h3⟩ := hM z hz
          exact Finset.mem_biUnion.2
            ⟨c, h2, lost_mem_tball.2 ((lost_mem_tball.1 h3).trans (by omega))⟩
      _ ≤ ∑ c ∈ M, ∑ z ∈ tball c (10 * a), ‖ψ z‖ ^ 2 := lost_biUnion _ _ _
      _ ≤ _ := Finset.sum_le_sum fun c _ => by rw [← Bs]; nlinarith [B0 c, B1 c]
  have far : ∀ x, τ ^ 2 ≤ ∑ y ∈ N.filter (fun y => b / 20 ≤ h * torusDist x y), B y := by
    intro x
    have h2 := h1 x
    have h3 : τ ^ 2 ≤ ∑ z ∈ (tball x r)ᶜ, ‖ψ z‖ ^ 2 := by
      have : vecOn ψ (tball x r)ᶜ ^ 2 = ∑ z ∈ (tball x r)ᶜ, ‖ψ z‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
      rw [← this]; gcongr
    refine h3.trans (cov _ _ fun z hz => ?_)
    obtain ⟨c, h4, h5⟩ := lost_cover a1 hl z
    refine ⟨c, Finset.mem_filter.2 ⟨h4, ?_⟩, h5⟩
    have h6 : r + 1 ≤ torusDist z x := by
      have : ¬torusDist z x ≤ r := fun h => (Finset.mem_compl.1 hz) (lost_mem_tball.2 h)
      omega
    have h7 : torusDist z x ≤ a + torusDist x c := by
      rw [lost_symm x c]
      exact (lost_tri z c x).trans (by have := lost_mem_tball.1 h5; omega)
    have h8 : b / 10 / h < r + 1 := Nat.lt_floor_add_one _
    have h9 : (r : ℝ) + 1 ≤ a + torusDist x c := by exact_mod_cast h6.trans h7
    have h10 : b / 10 ≤ h * (a + torusDist x c) := by
      calc b / 10 = h * (b / 10 / h) := by field_simp
        _ ≤ _ := by gcongr; linarith
    rw [mul_add] at h10
    linarith
  have all : 1 ≤ ∑ x ∈ N, B x := by
    rw [← hψ]
    exact cov _ _ fun z _ => lost_cover a1 hl z
  have key : τ ^ 2 ≤ ∑ p ∈ (N ×ˢ N).filter (fun p => b / 20 ≤ h * torusDist p.1 p.2),
      B p.1 * B p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    calc τ ^ 2 ≤ (∑ x ∈ N, B x) * τ ^ 2 := le_mul_of_one_le_left (by positivity) all
      _ = ∑ x ∈ N, B x * τ ^ 2 := Finset.sum_mul _ _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_filter]
          simp only
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (far x) (B0 x)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (B0 _) (B0 _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = τ⁻¹ ^ 2 * τ ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-! ### Sums over the states -/

/-- A mark bounded by the sum of two marks on the states has its sum bounded by the two sums,
as in (2.4) [eq:intensity]. -/
private theorem lost_sum_add {M : ℝ} {J : Set ℝ} {g g₁ g₂ : ℝ → (Site l → ℂ) → ℝ≥0∞}
    {ω : Site l → ℝ} (h : ∀ e ∈ J, ∀ ψ, TorusState M ω e ψ → g e ψ ≤ g₁ e ψ + g₂ e ψ) :
    torusSum M J g ω ≤ torusSum M J g₁ ω + torusSum M J g₂ ω := by
  unfold torusSum
  rw [← tsum_add]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => (h e hψ.1 ψ hψ.2).trans ?_
  exact add_le_add
    (le_iSup₂_of_le (f := fun ψ (_ : e ∈ J ∧ TorusState M ω e ψ) => g₁ e ψ) ψ hψ le_rfl)
    (le_iSup₂_of_le (f := fun ψ (_ : e ∈ J ∧ TorusState M ω e ψ) => g₂ e ψ) ψ hψ le_rfl)

/-- The sum over the states of a finite combination of marks is at most the combination of the
sums, as in (2.4) [eq:intensity]. -/
private theorem lost_sum_comb {M : ℝ} {J : Set ℝ} {ι : Type*} (F : Finset ι) (a : ℝ≥0∞)
    (g : ι → ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : Site l → ℝ) :
    torusSum M J (fun e ψ => a * ∑ i ∈ F, g i e ψ) ω ≤ a * ∑ i ∈ F, torusSum M J (g i) ω := by
  unfold torusSum
  rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  dsimp only
  gcongr with i hi
  exact le_iSup₂_of_le (f := fun ψ (_ : e ∈ J ∧ TorusState M ω e ψ) => g i e ψ) ψ hψ le_rfl

/-- The block norm does not depend on the phase of the state, as in (4.2) [fmm:corr]. -/
private theorem lost_block_turn (x : Site l) (R : ℕ) (ψ : Site l → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    torusBlock (c • ψ) x R = torusBlock ψ x R := by
  unfold torusBlock; simp [hc]

/-- The block norm is continuous in the state, as in (4.2) [fmm:corr]. -/
private theorem lost_block_cont (x : Site l) (R : ℕ) :
    Continuous fun ψ : Site l → ℂ => torusBlock ψ x R := by
  unfold torusBlock
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun z _ => ?_)
  split_ifs
  · fun_prop
  · fun_prop

/-- The mark of the lost states is Borel in the state, §70.2 [ss:conditional:2]. -/
private theorem lost_meas (h b τ : ℝ) (S : Finset (Site l)) :
    Measurable fun ψ : Site l → ℂ => lostMark h b τ S ψ := by
  unfold lostMark
  refine (Measurable.const_mul (Finset.measurable_fun_sum _ fun p _ => ?_) _).add
    (Measurable.const_mul (Finset.measurable_fun_sum _ fun x _ => ?_) _)
  · exact ENNReal.measurable_ofReal.comp
      ((lost_block_cont _ _).mul (lost_block_cont _ _)).measurable
  · exact ((measurable_pi_apply x).eNorm).pow_const 2

/-- The mark of the lost states does not depend on the phase, §70.2 [ss:conditional:2]. -/
private theorem lost_phase (h b τ : ℝ) (S : Finset (Site l)) (ψ : Site l → ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) : lostMark h b τ S (c • ψ) = lostMark h b τ S ψ := by
  unfold lostMark
  simp only [lost_block_turn _ _ _ hc]
  simp [← ofReal_norm, hc]

/-- "Translation invariance": each site carries the mean count divided by the number of sites,
end of §69.3 [ss:limit:3]. -/
private theorem lost_share {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) (x : Site l) :
    ∫⁻ ω, torusSum M J (fun _ ψ => ‖ψ x‖ₑ ^ 2) ω ∂noiseLaw l =
      (∫⁻ ω, torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
  have := (lintegral_torusSum_field_site hM hJ (g := fun _ _ _ => 1) measurable_const
    (fun _ _ _ _ _ => Eq.refl (1 : ℝ≥0∞)) (fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞)) x).1
  simpa only [mul_one] using this

/-- "The correlator at distances `≥ b_* / 100` beats every power of `s⁻¹`": the bound for one pair
of patches at distance at least `b_* / 20`, §70.2 [ss:conditional:2]. -/
private theorem lost_far {β D d sg h u s : ℝ} (H : SideInputs β D d sg h u s l) {I : Set ℝ}
    (hI : I ⊆ Set.Icc (u - 2) (u + 2)) (hIm : MeasurableSet I) (hs : 0 ≤ s) (x y : Site l)
    (hxy : s ^ (β / 2) / 20 ≤ h * torusDist x y) :
    ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h I) (fun _ ψ => ENNReal.ofReal
        (torusBlock ψ x (10 * scaleLen h 1) * torusBlock ψ y (10 * scaleLen h 1))) ω ∂noiseLaw l ≤
      ENNReal.ofReal (s ^ (-D)) * volume I := by
  have h1 := H.far I hI hIm x y
  have h2 : 0 ≤ s ^ (β / 2) := by positivity
  have h3 : s ^ (β / 2) / 100 ≤ h * torusDist x y := by linarith
  simpa only [h3, ite_true] using h1

/-! ### The unmatched states -/

/-- The central ball about a site that is not linked lies in the strips and collars of depth
`3 b + b / 10`, on the large torus and on the squares, §70.2 [ss:conditional:2]. -/
theorem unlinked_ball {m : ℕ} [NeZero m] {ρ r : ℕ} (hρ : 1 ≤ ρ) :
    (∀ x : Site l, (¬∃ (c : CellIndex l m) (i : Site m), DeepSite ρ i ∧ x = cellSite c i) →
        tball x r ⊆ straySites l m (ρ + r)) ∧
      ∀ i : Site m, ¬DeepSite ρ i → tball i r ⊆ shallowSites m (ρ + r) := by
  constructor
  · intro x hx z hz
    simp only [straySites, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨c, i, hi, rfl⟩
    exact hx ⟨c, (deep_ball c hρ hi).1 x (by rw [lost_symm]; exact lost_mem_tball.1 hz)⟩
  · intro i hi z hz
    simp only [shallowSites, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hz'
    have h0 : 0 < m / m := Nat.div_pos le_rfl (Nat.pos_of_ne_zero (NeZero.ne m))
    exact hi ((deep_ball (l := m) (⟨⟨0, h0⟩, ⟨0, h0⟩⟩ : CellIndex m m) hρ hz').2 i
      (by rw [lost_symm]; exact lost_mem_tball.1 hz))

/-- **A state has a center at a site of `T`, or its lost mark is at least one,**
§70.2 [ss:conditional:2]: a state without a center has mass in two patches at distance at least
`b / 20`; a state with a center outside `T` has half of its mass in `S`. Here `b ≥ 21`. -/
theorem near_or_lost {h b τ : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 20) (hb : 21 ≤ b)
    (hl : 2 * scaleLen h 1 ≤ l) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) {T : Site l → Prop}
    {S : Finset (Site l)} (hS : ∀ x, ¬T x → tball x (nearRadius h b) ⊆ S) {ψ : Site l → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    (∃ x, T x ∧ vecOn ψ (tball x (nearRadius h b))ᶜ ≤ τ) ∨ 1 ≤ lostMark h b τ S ψ := by
  by_cases h0 : ∃ x, T x ∧ vecOn ψ (tball x (nearRadius h b))ᶜ ≤ τ
  · exact Or.inl h0
  refine Or.inr ?_
  unfold lostMark
  by_cases h1 : ∃ x, vecOn ψ (tball x (nearRadius h b))ᶜ ≤ τ
  · obtain ⟨x, hx⟩ := h1
    have hxT : ¬T x := fun h => h0 ⟨x, h, hx⟩
    exact le_trans (lost_strip hτ' hψ (hS x hxT) hx) le_add_self
  · push Not at h1
    exact le_trans (lost_pairs hh hh' hb hl hτ hψ h1) le_self_add

/-- The number of unmatched states of one sample is at most the number of energies in the end
collars plus the sum of the lost marks, §70.2 [ss:conditional:2]. -/
theorem unmatched_le {sg h b κ τ : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (hh' : h ≤ 1 / 20)
    (hb : 21 ≤ b) (hl : 2 * scaleLen h 1 ≤ l) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) {u w : ℝ} {I : Set ℝ}
    (hI : Set.Ioo (u - w / 2) (u + w / 2) ⊆ I) (hI' : I ⊆ Set.Icc (u - w / 2) (u + w / 2))
    {l₂ : ℕ} {A B : Type*} {Q : A → Site l → B → Site l₂ → Prop} (a : A) {S : Finset (Site l)}
    (hS : ∀ x, (¬∃ c y, Q a x c y) → tball x (nearRadius h b) ⊆ S) (ω : Site l → ℝ) :
    torusSum (invDisorder h) (branchSet sg h I) (unmatchedMark sg h b κ τ I Q a) ω ≤
      torusSum (invDisorder h) (branchSet sg h (endCollar u w κ)) (fun _ _ => 1) ω +
        torusSum (invDisorder h) (branchSet sg h I) (fun _ => lostMark h b τ S) ω := by
  classical
  set J := branchSet sg h (endCollar u w κ) with hJ
  have h1 : torusSum (invDisorder h) (branchSet sg h I) (unmatchedMark sg h b κ τ I Q a) ω ≤
      torusSum (invDisorder h) (branchSet sg h I) (fun e _ => if e ∈ J then 1 else 0) ω +
        torusSum (invDisorder h) (branchSet sg h I) (fun _ => lostMark h b τ S) ω := by
    refine lost_sum_add fun e he ψ hψ => ?_
    have hv := hI' ((mem_branchSet_iff hsg hh I e).1 he)
    set v := branchCoord sg h e with hvd
    unfold unmatchedMark
    split_ifs with hc hj hj
    · exact zero_le
    · exact zero_le
    · exact le_self_add
    · rcases near_or_lost hh hh' hb hl hτ hτ' (T := fun x => ∃ c y, Q a x c y) hS hψ.2 with
        ⟨x, ⟨c, y, h2⟩, h3⟩ | h2
      · refine absurd ⟨⟨x, c, y, h2, h3⟩, fun t ht => ?_⟩ hc
        have h4 : v ∉ endCollar u w κ := fun h => hj ((mem_branchSet_iff hsg hh _ e).2 h)
        have h5 := abs_le.1 ht
        simp only [endCollar, Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at h4
        have h6 := h4.1 hv.1
        have h7 : v < u + w / 2 - κ := by
          by_contra h8
          exact absurd (h4.2 (not_lt.1 h8)) (not_lt.2 hv.2)
        exact hI ⟨by linarith, by linarith⟩
      · exact h2.trans le_add_self
  refine h1.trans (add_le_add_left ?_ _)
  unfold torusSum
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  dsimp only
  split_ifs with hj
  · exact le_iSup₂_of_le (f := fun ψ (_ : e ∈ J ∧ TorusState (invDisorder h) ω e ψ) => (1 : ℝ≥0∞))
      ψ ⟨hj, hψ.2⟩ le_rfl
  · exact zero_le

/-! ### The expected numbers -/

/-- The expected number of energies in the end collars, §70.2 [ss:conditional:2]: the local upper
density gives at most `2 a² s^d κ` for the scaled side `a = l h`. -/
theorem endCollar_mean {β D d sg h u s κ w : ℝ} (hsg : IsEdgeSign sg)
    (H : SideInputs β D d sg h u s l) (hw : 0 ≤ w) (hw' : w ≤ 2) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) :
    stateMean l sg h (endCollar u w κ) ≤
      ENNReal.ofReal ((l * h) ^ 2 * s ^ d) * ENNReal.ofReal (2 * κ) := by
  have hm : MeasurableSet (endCollar u w κ) := measurableSet_Icc.union measurableSet_Icc
  have hsub : endCollar u w κ ⊆ Set.Icc (u - 2) (u + 2) :=
    Set.union_subset (Set.Icc_subset_Icc (by linarith) (by linarith))
      (Set.Icc_subset_Icc (by linarith) (by linarith))
  refine (boxMean_le hsg H hsub hm).trans (mul_le_mul_right ?_ _)
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The expected number of lost states, §70.2 [ss:conditional:2]**: at most `625 a⁴` pairs of
patches, `a = l h`, each with the correlator bound `s^{-D} |I|`, and for the centers in `S` twice
the area fraction of `S` times the mean count, by translation invariance. -/
theorem lost_mean {β D d sg h u s τ : ℝ} (hsg : IsEdgeSign sg) (H : SideInputs β D d sg h u s l)
    (hs : 0 ≤ s) {I : Set ℝ} (hI : I ⊆ Set.Icc (u - 2) (u + 2)) (hIm : MeasurableSet I)
    (S : Finset (Site l)) :
    AEMeasurable (torusSum (invDisorder h) (branchSet sg h I)
        fun _ => lostMark h (s ^ (β / 2)) τ S) (noiseLaw l) ∧
      ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h I)
          (fun _ => lostMark h (s ^ (β / 2)) τ S) ω ∂noiseLaw l ≤
        ENNReal.ofReal (τ⁻¹ ^ 2 * (625 * (l * h) ^ 4) * s ^ (-D)) * volume I +
          ENNReal.ofReal (2 * S.card / (l : ℝ) ^ 2) * stateMean l sg h I := by
  classical
  have hh := H.range.h_pos
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJ := (measurableSet_branchSet_iff hsg hh I).2 hIm
  set b := s ^ (β / 2) with hb
  set N := hatNodes l (scaleLen h 1) with hN
  set E := (N ×ˢ N).filter (fun p => b / 20 ≤ h * torusDist p.1 p.2) with hE
  refine ⟨aemeasurable_torusSum hM hJ (g := fun _ ψ => lostMark h b τ S ψ)
    ((lost_meas h b τ S).comp measurable_snd) fun e ψ c hc => lost_phase h b τ S ψ hc, ?_⟩
  have hcard : (N.card : ℝ) ≤ 25 * (l * h) ^ 2 := by
    have hR := H.range.R_ge
    exact patch_count (R := l * h)
      ⟨hh, H.range.h_le, hR, le_rfl, by linarith, by linarith⟩
  have hEc : (E.card : ℝ) ≤ 625 * (l * h) ^ 4 := by
    calc (E.card : ℝ) ≤ N.card * N.card := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le
      _ ≤ 25 * (l * h) ^ 2 * (25 * (l * h) ^ 2) := by gcongr
      _ = _ := by ring
  set g₁ : Site l × Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun p _ ψ =>
    ENNReal.ofReal (torusBlock ψ p.1 (10 * scaleLen h 1) * torusBlock ψ p.2 (10 * scaleLen h 1))
  set g₂ : Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun x _ ψ => ‖ψ x‖ₑ ^ 2
  have m₁ : ∀ p, AEMeasurable (torusSum (invDisorder h) (branchSet sg h I) (g₁ p)) (noiseLaw l) :=
    fun p => aemeasurable_torusSum hM hJ (g := g₁ p)
      ((ENNReal.measurable_ofReal.comp
        ((lost_block_cont _ _).mul (lost_block_cont _ _)).measurable).comp measurable_snd)
      fun e ψ c hc => by simp only [g₁, lost_block_turn _ _ _ hc]
  have m₂ : ∀ x, AEMeasurable (torusSum (invDisorder h) (branchSet sg h I) (g₂ x)) (noiseLaw l) :=
    fun x => aemeasurable_torusSum hM hJ (g := g₂ x)
      ((((measurable_pi_apply x).eNorm).pow_const 2).comp measurable_snd)
      fun e ψ c hc => by simp [g₂, ← ofReal_norm, hc]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (τ⁻¹ ^ 2) * (∑ p ∈ E, torusSum (invDisorder h) (branchSet sg h I)
          (g₁ p) ω) + 2 * ∑ x ∈ S, torusSum (invDisorder h) (branchSet sg h I) (g₂ x) ω)
          ∂noiseLaw l := by
        refine lintegral_mono fun ω => ?_
        refine (lost_sum_add (g₁ := fun e ψ => ENNReal.ofReal (τ⁻¹ ^ 2) * ∑ p ∈ E, g₁ p e ψ)
          (g₂ := fun e ψ => 2 * ∑ x ∈ S, g₂ x e ψ) fun e _ ψ _ => le_rfl).trans ?_
        exact add_le_add (lost_sum_comb _ _ _ _) (lost_sum_comb _ _ _ _)
    _ = ENNReal.ofReal (τ⁻¹ ^ 2) * ∑ p ∈ E, ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h I)
          (g₁ p) ω ∂noiseLaw l + 2 * ∑ x ∈ S, ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h I)
          (g₂ x) ω ∂noiseLaw l := by
        have k2 : AEMeasurable (fun ω => 2 * ∑ x ∈ S, torusSum (invDisorder h) (branchSet sg h I)
          (g₂ x) ω) (noiseLaw l) := (Finset.aemeasurable_fun_sum _ fun x _ => m₂ x).const_mul _
        rw [lintegral_add_right' _ k2,
          lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun p _ => m₁ p),
          lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun x _ => m₂ x),
          lintegral_finsetSum' _ fun p _ => m₁ p, lintegral_finsetSum' _ fun x _ => m₂ x]
    _ ≤ ENNReal.ofReal (τ⁻¹ ^ 2) * (∑ p ∈ E, ENNReal.ofReal (s ^ (-D)) * volume I) +
          2 * ∑ x ∈ S, stateMean l sg h I / (l : ℝ≥0∞) ^ 2 := by
        gcongr with p hp x hx
        · exact lost_far H hI hIm hs _ _ (Finset.mem_filter.1 hp).2
        · exact (lost_share hM hJ x).le
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        apply add_le_add
        · rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          gcongr
        · refine le_of_eq ?_
          have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hl.le,
            ENNReal.ofReal_natCast]
          simp only [ENNReal.div_eq_inv_mul]
          ring

end AndersonEdge
