module

public import AndersonEdge.Cuts.Apriori
public import AndersonEdge.Cuts.Commutator

/-!
# The recursion of the two cuts

(4.12) [fmm:recursion] for a general inner operator and general cutoffs, so that it gives also
(10.8) [disp:two-cuts:8] with a periodic inner square, and the radial cutoffs.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The cutoff that is `1` up to distance `R` from `x`, `0` from distance `R + w` on, and linear in
the max distance between, §4.4 [ext:3.4]. -/
def radCut (x : Site l) (R w : ℕ) (z : Site l) : ℝ :=
  max 0 (min 1 (((R : ℝ) + w - torusDist z x) / w))

open Classical in
/-- The active centres of a cutoff: the nodes within distance `L` of an edge along which it changes,
§4.4 [ext:3.4]. -/
def cutNodes (L : ℕ) (φ : Site l → ℝ) : Finset (Site l) :=
  (hatNodes l L).filter fun i => ∃ x y, hopping l x y ≠ 0 ∧ φ x ≠ φ y ∧ torusDist x i < L

/-! ### Distances and balls -/

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem recursion_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem recursion_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A step of the hopping has length at most one. -/
private theorem recursion_step {x y : Site l} (h : hopping l x y ≠ 0) : torusDist x y ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hu : ∀ a b : ZMod l, (b - a = 1 ∨ a - b = 1 ∨ b = a) → cyclicDist a b ≤ 1 := by
    intro a b h
    unfold cyclicDist
    rcases h with h | h | h
    · exact min_le_of_right_le (h ▸ h1)
    · exact min_le_of_left_le (h ▸ h1)
    · simp [h]
  have h2 : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  rcases h2 with rfl | rfl | rfl | rfl <;>
    exact max_le (hu _ _ (by simp)) (hu _ _ (by simp))

/-- Membership in a ball. -/
private theorem recursion_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- A ball grows with its radius. -/
private theorem recursion_ball_mono (x : Site l) {r r' : ℕ} (h : r ≤ r') :
    tball x r ⊆ tball x r' :=
  fun _ hz => recursion_mem.2 ((recursion_mem.1 hz).trans h)

/-- A neighbour of a site near `i` is near `i`. -/
private theorem recursion_near {x y i : Site l} {L : ℕ} (h : hopping l x y ≠ 0)
    (hi : torusDist x i < L) : torusDist y i ≤ L := by
  have h1 := recursion_step h
  have h2 := recursion_tri y x i
  rw [recursion_symm y x] at h2
  omega

/-! ### The cutoffs -/

omit [NeZero l] in
/-- The radial cutoff is one up to distance `R`. -/
private theorem recursion_one {x z : Site l} {R w : ℕ} (hw : 1 ≤ w) (h : torusDist z x ≤ R) :
    radCut x R w z = 1 := by
  have h1 : (torusDist z x : ℝ) ≤ R := by exact_mod_cast h
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  have : 1 ≤ ((R : ℝ) + w - torusDist z x) / w := by
    rw [le_div_iff₀ h2]
    linarith
  rw [radCut, min_eq_left this, max_eq_right zero_le_one]

omit [NeZero l] in
/-- The radial cutoff vanishes from distance `R + w` on. -/
private theorem recursion_zero {x z : Site l} {R w : ℕ} (h : R + w ≤ torusDist z x) :
    radCut x R w z = 0 := by
  have h1 : (R : ℝ) + w ≤ torusDist z x := by exact_mod_cast h
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))

/-- The complement of a cutoff is a cutoff. -/
private theorem recursion_compl {L : ℕ} {Λ : ℝ} {φ : Site l → ℝ} (h : IsCut L Λ φ) :
    IsCut L Λ fun z => 1 - φ z := by
  refine ⟨fun z => ⟨by linarith [(h.1 z).2], by linarith [(h.1 z).1]⟩, fun x y hxy => ?_⟩
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.2 x y hxy

/-- The radial cutoffs are admissible, and so are their complements, §4.4 [ext:3.4]. -/
theorem radCut_isCut {L w : ℕ} (hL : 1 ≤ L) {Λ : ℝ} (hw : (L : ℝ) ≤ Λ * w) (x : Site l)
    (R : ℕ) : IsCut L Λ (radCut x R w) ∧ IsCut L Λ fun z => 1 - radCut x R w z := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hw0 : (0 : ℝ) < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · rw [Nat.cast_zero, mul_zero] at hw
      linarith
    · exact_mod_cast h
  have hs : 1 / (w : ℝ) ≤ Λ / L := by
    rw [div_le_div_iff₀ hw0 hL0, one_mul]
    exact hw
  have key : IsCut L Λ (radCut x R w) := by
    refine ⟨fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun y z h => ?_⟩
    have h1 := recursion_step h
    have a1 := recursion_tri y z x
    have a2 := recursion_tri z y x
    rw [recursion_symm z y] at a2
    have b1 : (torusDist y x : ℝ) ≤ 1 + torusDist z x := by exact_mod_cast a1.trans (by omega)
    have b2 : (torusDist z x : ℝ) ≤ 1 + torusDist y x := by exact_mod_cast a2.trans (by omega)
    have hd : |((R : ℝ) + w - torusDist y x) / w - ((R : ℝ) + w - torusDist z x) / w| ≤
        1 / w := by
      rw [← sub_div, abs_div, abs_of_pos hw0]
      refine div_le_div_of_nonneg_right ?_ hw0.le
      rw [abs_le]
      constructor <;> linarith
    refine (abs_max_sub_max_le_max _ _ _ _).trans (le_trans (max_le ?_ ?_) hs)
    · rw [sub_self, abs_zero]
      positivity
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ hd)
      rw [sub_self, abs_zero]
      positivity
  exact ⟨key, recursion_compl key⟩

/-- The active centres of a radial cutoff lie within `L` of the ramp. -/
private theorem recursion_nodes {L R w : ℕ} (hw : 1 ≤ w) {x i : Site l}
    (hi : i ∈ cutNodes L (radCut x R w)) :
    R + 1 ≤ torusDist i x + L ∧ torusDist i x + 1 ≤ R + w + L := by
  classical
  obtain ⟨-, a, b, hab, hne, hd⟩ := Finset.mem_filter.1 hi
  have h1 := recursion_step hab
  have a1 := recursion_tri a b x
  have a2 := recursion_tri b a x
  rw [recursion_symm b a] at a2
  have a3 := recursion_tri i a x
  rw [recursion_symm i a] at a3
  have a4 := recursion_tri a i x
  constructor
  · by_contra hc
    refine hne ?_
    rw [recursion_one hw (by omega), recursion_one hw (by omega)]
  · by_contra hc
    refine hne ?_
    rw [recursion_zero (by omega), recursion_zero (by omega)]

/-- The number of active centres of a radial cut, §4.4 [ext:3.4]: of order `r²` for the cuts there
and of order `N` for the cuts of §10.3 [ss:two-cuts:3]; and their distance to the centre. -/
theorem cutNodes_radCut : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (L R w : ℕ) (x : Site l), 1 ≤ L →
    2 * L ≤ l → 1 ≤ w →
      ((cutNodes L (radCut x R w)).card : ℝ) ≤ C * (1 + ((R : ℝ) + w) / L) * (1 + (w : ℝ) / L) ∧
        ∀ i ∈ cutNodes L (radCut x R w), R < torusDist i x + L + 1 ∧
          torusDist i x < R + w + L + 1 := by
  refine ⟨196, by norm_num, ?_⟩
  intro l _ L R w x hL hl hw
  refine ⟨?_, fun i hi => ?_⟩
  · have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsub : cutNodes L (radCut x R w) ⊆ (hatNodes l L).filter fun c =>
        R + 1 - L ≤ torusDist c x ∧ torusDist c x ≤ R + w + L := by
      classical
      intro i hi
      have h := recursion_nodes hw hi
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, by omega, by omega⟩
    have h1 : ((cutNodes L (radCut x R w)).card : ℝ) ≤ _ :=
      (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
        (hatNodes_annulus hL hl x (R := R + 1 - L) (R' := R + w + L) (by omega))
    have h2 : (R : ℝ) + 1 - L ≤ ((R + 1 - L : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : R + 1 ≤ R + 1 - L + L)
    have h3 : 4 * ((R + w + L : ℕ) : ℝ) / L + 3 ≤ 7 * (1 + ((R : ℝ) + w) / L) := by
      have e : 4 * ((R + w + L : ℕ) : ℝ) / L = 4 * (((R : ℝ) + w) / L) + 4 := by
        push_cast
        field_simp
      have : 0 ≤ ((R : ℝ) + w) / L := by positivity
      rw [e]
      linarith
    have h4 : 2 * (((R + w + L : ℕ) : ℝ) - ((R + 1 - L : ℕ) : ℝ)) / L + 3 ≤
        7 * (1 + (w : ℝ) / L) := by
      have e : 2 * ((w : ℝ) + 2 * L) / L = 2 * ((w : ℝ) / L) + 4 := by field_simp; ring
      have h5 : 2 * (((R + w + L : ℕ) : ℝ) - ((R + 1 - L : ℕ) : ℝ)) / L ≤
          2 * ((w : ℝ) + 2 * L) / L := by
        refine div_le_div_of_nonneg_right ?_ hL0.le
        push_cast
        linarith
      have : 0 ≤ (w : ℝ) / L := by positivity
      linarith
    have h6 : (0 : ℝ) ≤ 4 * ((R + w + L : ℕ) : ℝ) / L + 3 := by positivity
    have h7 : (0 : ℝ) ≤ 7 * (1 + (w : ℝ) / L) := by positivity
    have h8 : (0 : ℝ) ≤ 2 * (((R + w + L : ℕ) : ℝ) - ((R + 1 - L : ℕ) : ℝ)) / L + 3 := by
      have : ((R + 1 - L : ℕ) : ℝ) ≤ ((R + w + L : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have := sub_nonneg.2 this
      positivity
    calc _ ≤ _ := h1
      _ ≤ 4 * (7 * (1 + ((R : ℝ) + w) / L)) * (7 * (1 + (w : ℝ) / L)) := by gcongr
      _ = _ := by ring
  · have h := recursion_nodes hw hi
    omega

/-! ### Norms of blocks -/

/-- The Hilbert–Schmidt norm is nonnegative. -/
private theorem recursion_hs_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : 0 ≤ hsOn G X Y := Real.sqrt_nonneg _

/-- The operator norm is nonnegative. -/
private theorem recursion_op_nonneg {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) : 0 ≤ opOn G X Y := norm_nonneg _

/-- The Hilbert–Schmidt norm of a block is monotone in the two sets. -/
private theorem recursion_hs_mono {n k : Type*} (G : Matrix n k ℂ) {X X' : Finset n}
    {Y Y' : Finset k} (hX : X ⊆ X') (hY : Y ⊆ Y') : hsOn G X Y ≤ hsOn G X' Y' := by
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hY
    fun _ _ _ => sq_nonneg _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hX
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Hilbert–Schmidt norm of a block as a Euclidean norm. -/
private theorem recursion_hs_eq {n k : Type*} (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) :
    hsOn G X Y = ‖WithLp.toLp 2 fun p : X × Y => G p.1 p.2‖ := by
  rw [EuclideanSpace.norm_eq, hsOn]
  congr 1
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort X]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort Y fun y => ‖G x y‖ ^ 2).symm

/-- The triangle inequality for the Hilbert–Schmidt norm of a block. -/
private theorem recursion_hs_sum {n k ι : Type*} (s : Finset ι) (G : ι → Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) : hsOn (∑ c ∈ s, G c) X Y ≤ ∑ c ∈ s, hsOn (G c) X Y := by
  refine Finset.le_sum_of_subadditive (fun A : Matrix n k ℂ => hsOn A X Y) ?_ ?_ s G
  · simp [hsOn]
  · intro A B
    simp only [recursion_hs_eq]
    exact norm_add_le (WithLp.toLp 2 fun p : X × Y => A p.1 p.2)
      (WithLp.toLp 2 fun p : X × Y => B p.1 p.2)

/-- The operator norm of a block is at most its Hilbert–Schmidt norm. -/
private theorem recursion_op_le {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : opOn G X Y ≤ hsOn G X Y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (recursion_hs_nonneg G X Y) fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsOn,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_coe_sort X, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖∑ y : Y, G x y * v.ofLp y‖ ≤ ∑ y : Y, ‖G x y‖ * ‖v.ofLp y‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_mul_le _ _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : Y => ‖G x y‖)
    fun y : Y => ‖v.ofLp y‖
  rw [Finset.sum_coe_sort Y fun y => ‖G x y‖ ^ 2] at h3
  exact h2.trans h3

/-! ### The double cut, sample by sample -/

/-- The torus matrix depends on the potential through the diagonal. -/
private theorem recursion_entry_congr (sg lam κ E : ℝ) {V V' : Site l → ℝ} {x y : Site l}
    (h : x = y → V x = V' x) : torusK sg lam κ E V x y = torusK sg lam κ E V' x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [torusK, torusH, h rfl]
  · simp [torusK, torusH, hxy]

/-- An entry of `K` that joins two sites belongs to a step of the hopping. -/
private theorem recursion_hop {sg lam κ E : ℝ} {V : Site l → ℝ} {x y : Site l}
    (h : torusK sg lam κ E V x y ≠ 0) (hxy : x ≠ y) : hopping l x y ≠ 0 := by
  intro h0
  exact h (by simp [torusK, torusH, h0, hxy])

/-- The squares of the hats over the active centres reproduce the commutator, §4.4 [ext:3.4]. -/
private theorem recursion_hats {L : ℕ} {θ : Site l → Site l → ℝ}
    (hθ : ∀ c x, θ c x ≠ 0 → torusDist x c < L) (h1 : ∀ x, ∑ c ∈ hatNodes l L, θ c x ^ 2 = 1)
    (sg lam κ E : ℝ) (V φ : Site l → ℝ) :
    ∑ c ∈ cutNodes L φ, (Matrix.diagonal fun x => ((θ c x ^ 2 : ℝ) : ℂ)) *
      cutComm (torusK sg lam κ E V) φ = cutComm (torusK sg lam κ E V) φ := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_mul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases h : cutComm (torusK sg lam κ E V) φ x y = 0
  · rw [h, mul_zero]
  · have hφ : φ x ≠ φ y := fun e => h (by simp [cutComm, e])
    have hK : torusK sg lam κ E V x y ≠ 0 := fun e => h (by simp [cutComm, e])
    have hh := recursion_hop hK fun e => hφ (by rw [e])
    have h2 : ∑ c ∈ cutNodes L φ, θ c x ^ 2 = 1 := by
      rw [← h1 x]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hc' => ?_
      by_contra h0
      exact hc' (Finset.mem_filter.2 ⟨hc, x, y, hh, hφ, hθ c x fun e => h0 (by rw [e]; ring)⟩)
    rw [h2, Complex.ofReal_one, one_mul]

/-- The bound (4.11) [fmm:pieces] summed over the active centres, for the double cut
(4.9) [fmm:cuts]. The potential `V'` agrees with `V` off `D`. -/
private theorem recursion_pointwise {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (L : ℕ),
      L = scaleLen lam s → 1 ≤ L → 20 * L + 2 ≤ l → ∀ (V V' : Site l → ℝ) (x y : Site l)
      (D : Finset (Site l)) (M : Matrix D D ℂ) (φ ψ : Site l → ℝ),
      IsUnit (torusK sg lam κ E V).det → IsUnit (torusK sg lam κ E V').det → IsUnit M.det →
      M.IsHermitian → (∀ z ∉ D, V' z = V z) →
      (∀ a b : D, (φ b ≠ 0 ∨ ∃ i ∈ cutNodes L φ, torusDist (a : Site l) i ≤ 5 * L) →
        M a b = torusK sg lam κ E V a b) →
      IsCut L Λ φ → IsCut L Λ ψ → (∀ z ∉ D, φ z = 0) → (∀ z ∈ D, ψ z = 0) →
      (∀ z ∈ tball x (10 * L), φ z = 1) → (∀ z ∈ tball y (10 * L), ψ z = 1) →
      (∀ i ∈ cutNodes L φ, tball i (10 * L) ⊆ D ∧
        Disjoint (tball i (10 * L)) (tball x (10 * L))) →
      (∀ j ∈ cutNodes L ψ, Disjoint (tball j (10 * L)) D ∧
        Disjoint (tball j (10 * L)) (tball y (10 * L))) →
        hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ≤
          ∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ,
            C * boxWeight sg lam κ E (tball i (10 * L)) V *
              boxWeight sg lam κ E (tball j (10 * L)) V *
              opOn (extendOn M⁻¹) (tball i (5 * L)) (tball x (10 * L)) *
              hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * L - 4 * L)) (tball j (10 * L - 4 * L)) *
              hsOn (torusK sg lam κ E V')⁻¹ (tball j (10 * L - 4 * L)) (tball y (10 * L)) := by
  obtain ⟨C, hC, hp⟩ := cut_piece (hΛ.trans (le_max_left Λ Real.pi))
  refine ⟨C, hC, ?_⟩
  intro sg lam s κ E hsg hS l _ L hL hL1 hl V V' x y D M φ ψ hu hu' hM hMh hV hMK hφ hψ hφD hψD hx
    hy hi hj
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  obtain ⟨θ, hθ01, hθs, hθ1, hθL⟩ := torusHats (l := l) hL1 (by omega)
  have hcut : ∀ χ : Site l → ℝ, IsCut L Λ χ → IsCut L (max Λ Real.pi) χ := fun χ h =>
    ⟨h.1, fun a b hab => (h.2 a b hab).trans (by gcongr; exact le_max_left _ _)⟩
  have hsq : ∀ c, IsCut L (max Λ Real.pi) fun z => θ c z ^ 2 := fun c =>
    ⟨fun z => ⟨sq_nonneg _, pow_le_one₀ (hθ01 c z).1 (hθ01 c z).2⟩,
      fun a b hab => ((hθL a b hab).2 c).trans (by gcongr; exact le_max_right _ _)⟩
  have hsupp : ∀ c z, θ c z ^ 2 ≠ 0 → torusDist z c < L := fun c z h =>
    hθs c z fun e => h (by rw [e]; ring)
  set K := torusK sg lam κ E V with hK
  set K' := torusK sg lam κ E V' with hK'
  have hedge : ∀ a b, K a b ≠ 0 → φ a ≠ φ b → ψ b = 0 := by
    intro a b hab hne
    have hh := recursion_hop hab fun e => hne (by rw [e])
    obtain ⟨c, hc, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ c ∈ hatNodes l L, θ c a ^ 2 ≠ 0 by rw [hθ1 a]; exact one_ne_zero)
    have hca := hsupp c a hc0
    have hc' : c ∈ cutNodes L φ := by
      classical exact Finset.mem_filter.2 ⟨hc, a, b, hh, hne, hca⟩
    refine hψD b ((hi c hc').1 (recursion_mem.2 ?_))
    have := recursion_near hh hca
    omega
  have hKK' : ∀ a b, ψ a ≠ 0 ∨ ψ b ≠ 0 → K' a b = K a b := by
    intro a b hab
    refine recursion_entry_congr sg lam κ E fun e => hV a fun ha => ?_
    subst e
    exact (or_self_iff.1 hab) (hψD a ha)
  set N := extendOn M⁻¹ with hN
  set T : Site l → Site l → Matrix (Site l) (Site l) ℂ := fun i j =>
    N * (Matrix.diagonal fun z => ((θ i z ^ 2 : ℝ) : ℂ)) * cutComm K φ * K⁻¹ *
      (Matrix.diagonal fun z => ((θ j z ^ 2 : ℝ) : ℂ)) * cutComm K ψ * K'⁻¹ with hT
  have hsum : ∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ, T i j =
      N * cutComm K φ * K⁻¹ * cutComm K ψ * K'⁻¹ := by
    have e1 := recursion_hats hθs hθ1 sg lam κ E V φ
    have e2 := recursion_hats hθs hθ1 sg lam κ E V ψ
    rw [← hK] at e1 e2
    have e3 : ∀ i j, T i j = N * ((Matrix.diagonal fun z => ((θ i z ^ 2 : ℝ) : ℂ)) *
        cutComm K φ) * (K⁻¹ * ((Matrix.diagonal fun z => ((θ j z ^ 2 : ℝ) : ℂ)) *
          cutComm K ψ) * K'⁻¹) := fun i j => by
      simp only [hT, Matrix.mul_assoc]
    simp only [e3, ← Finset.mul_sum, ← Finset.sum_mul, e1, e2]
    simp only [Matrix.mul_assoc]
  have hmain : hsOn K⁻¹ (tball x (10 * L)) (tball y (10 * L)) =
      hsOn (∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ, T i j) (tball x (10 * L))
        (tball y (10 * L)) := by
    rw [hsum]
    unfold hsOn
    congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hbD : b ∉ D := fun h => by
      have := hψD b h
      rw [hy b hb] at this
      exact one_ne_zero this
    rw [cut_two hu hu' hM hφD (fun a b h => hMK a b (Or.inl h)) hKK' hedge (hx a ha) (hφD b hbD)
      (hy b hb), norm_neg]
  rw [hmain]
  refine (recursion_hs_sum _ _ _ _).trans (Finset.sum_le_sum fun i hi' => ?_)
  refine (recursion_hs_sum _ _ _ _).trans (Finset.sum_le_sum fun j hj' => ?_)
  obtain ⟨hiD, hix⟩ := hi i hi'
  obtain ⟨hjD, hjy⟩ := hj j hj'
  have m5 : ∀ z : Site l, tball z (5 * L) ⊆ tball z (10 * L) := fun z =>
    recursion_ball_mono z (by omega)
  have m6 : ∀ z : Site l, tball z (5 * L) ⊆ tball z (10 * L - 4 * L) := fun z =>
    recursion_ball_mono z (by omega)
  have h := hp sg lam s κ E hsg hS l (by rw [← hL]; exact hl) V V' D M i j φ ψ (fun z => θ i z ^ 2)
    (fun z => θ j z ^ 2) (tball x (10 * L)) (tball y (10 * L)) hu hu' hM hMh
  rw [← hL] at h
  refine (h hiD (fun a b ha => hMK a b (Or.inr ⟨i, hi', recursion_mem.1 ha⟩))
    (fun z hz => hV z (Finset.disjoint_left.1 hjD (m5 j hz)))
    ((hjD.mono_right hiD).symm.mono (m5 i) (m5 j)) (hix.symm.mono_right (m5 i))
    (hjy.symm.mono_right (m5 j)) (hcut φ hφ) (hcut ψ hψ) (hsq i) (hsq j) (hsupp i)
    (hsupp j)).trans ?_
  have hWi : 0 ≤ boxWeight sg lam κ E (tball i (10 * L)) V :=
    zero_le_one.trans (opWeight_spec _).1
  have hWj : 0 ≤ boxWeight sg lam κ E (tball j (10 * L)) V :=
    zero_le_one.trans (opWeight_spec _).1
  have hF := recursion_op_nonneg N (tball i (5 * L)) (tball x (10 * L))
  have h1 := (recursion_op_le K⁻¹ (tball i (5 * L)) (tball j (5 * L))).trans
    (recursion_hs_mono K⁻¹ (m6 i) (m6 j))
  have h2 := recursion_hs_mono K'⁻¹ (m6 j) (subset_refl (tball y (10 * L)))
  have h3 := recursion_op_nonneg K⁻¹ (tball i (5 * L)) (tball j (5 * L))
  have h4 := recursion_hs_nonneg K'⁻¹ (tball j (5 * L)) (tball y (10 * L))
  have h5 := recursion_hs_nonneg K⁻¹ (tball i (10 * L - 4 * L)) (tball j (10 * L - 4 * L))
  gcongr

/-! ### Weights and their measurability -/

open ProbabilityTheory
open scoped NNReal

/-- The noise law is a probability measure. -/
private theorem recursion_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- A centred Gaussian variable is a multiple of a standard one. -/
private theorem recursion_gaussian (c : ℝ) {σ : ℝ≥0} (hc : c ^ 2 = (σ : ℝ) ^ 2) :
    MeasurePreserving (fun g : ℝ => c * g) (gaussianReal 0 1) (gaussianReal 0 (σ ^ 2)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq hc

/-- The entries of `K` are measurable in the potential. -/
private theorem recursion_entry (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- A compression of `K` depends only on the potential on the set. -/
private theorem recursion_compress_congr (sg lam κ E : ℝ) {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) :
    compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D := by
  ext x y
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply]
  by_cases hxy : (x : Site l) = y
  · rw [hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h _ y.property]
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]

/-- The signs of the parameters of §4 [ext:3]. -/
private theorem recursion_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < κ ∧ 1 ≤ scaleLen lam s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  refine ⟨?_, Nat.one_le_ceil_iff.2 (by positivity)⟩
  by_contra hc
  linarith [hS.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
    (sq_nonneg (lam * Real.sqrt s))]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem recursion_card_ge (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- A ball of radius `r` on a torus of any side has at most `(2 r + 1)²` sites. -/
private theorem recursion_card_le (x : Site l) (r : ℕ) : (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l) := by
    intro a b h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨r + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  have h2 : tball x r ⊆
      ((Finset.range (2 * r + 1)).image fun k : ℕ => x.1 - (r : ZMod l) + (k : ZMod l)) ×ˢ
        ((Finset.range (2 * r + 1)).image fun k : ℕ => x.2 - (r : ZMod l) + (k : ZMod l)) := by
    intro z hz
    have h := (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans h),
      h1 _ _ ((le_max_right _ _).trans h)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  gcongr <;> exact Finset.card_image_le.trans (Finset.card_range _).le

/-- The size of the shift by the mean over a set of `N` sites with `L² ≤ N ≤ (m L)²`: at most two,
and at least a multiple of `1 / √s`, §4.2 [ext:3.2]. -/
private theorem recursion_sigma {lam s κ : ℝ} (hS : IsScale lam s κ) {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hN : scaleLen lam s ^ 2 ≤ N) (hN' : (N : ℝ) ≤ (m * scaleLen lam s) ^ 2) :
    ∃ σ : ℝ≥0, (σ : ℝ) = κ * lam / Real.sqrt N ∧ 0 < σ ∧ (σ : ℝ) ≤ 2 ∧
      (σ : ℝ)⁻¹ ≤ 2 * m * Real.sqrt s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hS.one_le
  have hl := hS.lam_pos
  have hh : 0 < lam * Real.sqrt s := by positivity
  have hh1 := hS.h_le
  have hκ := hS.le_kappa
  have hκL := hS.kappa_le
  have hL : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hL1' : (1 : ℝ) ≤ scaleLen lam s := by exact_mod_cast hL1
  have hN0 : (scaleLen lam s : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
  change κ ≤ (scaleLen lam s : ℝ) ^ 2 at hκL
  set L : ℝ := (scaleLen lam s : ℝ)
  have hLh : L * (lam * Real.sqrt s) ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hL.le hh.le
    rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
    linarith
  have hκ0 : 0 < κ := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sq_nonneg (lam * Real.sqrt s))]
  have hNL : L ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hN0
  have hNm : Real.sqrt N ≤ m * L := Real.sqrt_le_left (by positivity) |>.2 hN'
  have hNpos : 0 < Real.sqrt N := by linarith
  have hσ : 0 < κ * lam / Real.sqrt N := by positivity
  refine ⟨⟨_, hσ.le⟩, rfl, hσ, ?_, ?_⟩
  · change κ * lam / Real.sqrt N ≤ 2
    rw [div_le_iff₀ hNpos]
    have h1 : lam * L ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ lam * L)]
    calc κ * lam ≤ L ^ 2 * lam := by gcongr
      _ = lam * L * L := by ring
      _ ≤ 2 * Real.sqrt N := by gcongr
  · change (κ * lam / Real.sqrt N)⁻¹ ≤ _
    rw [inv_div, div_le_iff₀ (by positivity)]
    calc Real.sqrt N ≤ m * L := hNm
      _ ≤ m * L * (κ * (lam * Real.sqrt s) ^ 2) := le_mul_of_one_le_right (by positivity) hκ
      _ = m * (L * (lam * Real.sqrt s)) * (Real.sqrt s * (κ * lam)) := by ring
      _ ≤ m * 2 * (Real.sqrt s * (κ * lam)) := by gcongr
      _ = _ := by ring
/-- Two balls of the same radius on a torus with room have the same number of sites. -/
private theorem recursion_card (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (tball x r).card = (2 * r + 1) ^ 2 :=
  le_antisymm (recursion_card_le x r) (recursion_card_ge x hr)

/-- The weight depends on the potential on the set only. -/
private theorem recursion_box_congr (sg lam κ E : ℝ) {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) : boxWeight sg lam κ E D V = boxWeight sg lam κ E D V' := by
  simp only [boxWeight, recursion_compress_congr sg lam κ E h]

omit [NeZero l] in
/-- The field with the mean removed depends on the potential on the set only. -/
private theorem recursion_centre_congr {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) : ∀ x ∈ D, centreOn D V x = centreOn D V' x := by
  intro x hx
  rw [centreOn, centreOn, h x hx, Finset.sum_congr rfl h]

/-- The weight with the mean removed depends on the potential on the set only. -/
private theorem recursion_bar_congr (sg lam κ E : ℝ) {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) : barWeight sg lam κ E D V = barWeight sg lam κ E D V' :=
  recursion_box_congr sg lam κ E (recursion_centre_congr h)

/-- The weight with the mean removed is at least one. -/
private theorem recursion_bar_one (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    1 ≤ barWeight sg lam κ E D V := (opWeight_spec _).1

/-- The weight with the mean removed is measurable in the potential. -/
private theorem recursion_bar_measurable (sg lam κ E : ℝ) (D : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => barWeight sg lam κ E D V := by
  refine (opWeight_continuous (fun V : Site l → ℝ => compress_isHermitian
    (torusK_isHermitian sg lam κ E (centreOn D V)) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq, centreOn]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The Hilbert–Schmidt norm of a block of a measurable matrix is measurable. -/
private theorem recursion_hs_measurable {Ω n k : Type*} [MeasurableSpace Ω] {A : Ω → Matrix n k ℂ}
    (hA : ∀ x y, Measurable fun ω => A ω x y) (X : Finset n) (Y : Finset k) :
    Measurable fun ω => hsOn (A ω) X Y :=
  (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (hA x y).norm.pow_const 2).sqrt

/-- The operator norm of a block of a measurable matrix is measurable. -/
private theorem recursion_op_measurable {Ω n k : Type*} [MeasurableSpace Ω] [DecidableEq k]
    {A : Ω → Matrix n k ℂ} (hA : ∀ x y, Measurable fun ω => A ω x y) (X : Finset n)
    (Y : Finset k) : Measurable fun ω => opOn (A ω) X Y := by
  let e : (X → Y → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (Matrix.toEuclideanLin (𝕜 := ℂ) (m := X) (n := Y)).toLinearMap
  have he : Continuous e := e.continuous_of_finiteDimensional
  have hm : Measurable fun ω => fun (x : X) (y : Y) => A ω x y :=
    Measurable.of_eval fun x => Measurable.of_eval fun y => hA x y
  exact he.norm.measurable.comp hm

/-! ### The mean over a ball -/

/-- Off the set the field with a new mean is unchanged. -/
private theorem recursion_mean_off {B : Finset (Site l)} {z : Site l} (hz : z ∉ B)
    (g : ℝ) (V : Site l → ℝ) : withMean B g V z = V z := ite_eq_right hz

/-- The field with a new mean on `B` depends on the field on any set that contains `B`. -/
private theorem recursion_mean_congr {B D : Finset (Site l)} (hB : B ⊆ D) (g : ℝ)
    {V V' : Site l → ℝ} (h : ∀ z ∈ D, V z = V' z) :
    ∀ z ∈ D, withMean B g V z = withMean B g V' z := by
  intro z hz
  by_cases hzB : z ∈ B
  · simp only [withMean, hzB, ite_true]
    rw [recursion_centre_congr (fun x hx => h x (hB hx)) z hzB]
  · rw [recursion_mean_off hzB, recursion_mean_off hzB, h z hz]

/-- The new field is measurable in the pair of field and mean. -/
private theorem recursion_mean_measurable (B : Finset (Site l)) :
    Measurable fun p : (Site l → ℝ) × ℝ => withMean B p.2 p.1 := by
  refine Measurable.of_eval fun z => ?_
  simp only [withMean, centreOn]
  split_ifs <;> fun_prop

/-- The sum of the new field. -/
private theorem recursion_mean_sum {B : Finset (Site l)} (hB : 0 < B.card) (g : ℝ)
    (V : Site l → ℝ) : (∑ z ∈ B, withMean B g V z) / B.card = g / Real.sqrt B.card := by
  have hB0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have h1 : ∑ z ∈ B, withMean B g V z =
      ∑ z ∈ B, ((V z - (∑ y ∈ B, V y) / B.card) + g / Real.sqrt B.card) :=
    Finset.sum_congr rfl fun z hz => ite_eq_left hz
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hB0, sub_self, zero_add,
    mul_div_cancel_left₀ _ hB0]

/-- The weight with the mean removed does not see the new mean. -/
private theorem recursion_bar_mean (sg lam κ E : ℝ) {B : Finset (Site l)} (hB : 0 < B.card)
    (g : ℝ) (V : Site l → ℝ) :
    barWeight sg lam κ E B (withMean B g V) = barWeight sg lam κ E B V := by
  refine recursion_box_congr sg lam κ E fun z hz => ?_
  rw [centreOn, recursion_mean_sum hB]
  simp only [withMean, hz, ite_true]
  ring

/-- The weight of the field of mean zero. -/
private theorem recursion_box_mean (sg lam κ E : ℝ) (B : Finset (Site l)) (V : Site l → ℝ) :
    boxWeight sg lam κ E B (withMean B 0 V) = barWeight sg lam κ E B V :=
  recursion_box_congr sg lam κ E fun z hz => by simp [withMean, hz]

/-- The shift of the new field is `-σ g`, §4.2 [ext:3.2]. -/
private theorem recursion_mean_shift {lam κ σ : ℝ} {B : Finset (Site l)} (hB : 0 < B.card)
    (hσ : σ = κ * lam / Real.sqrt B.card) (g : ℝ) (V : Site l → ℝ) :
    meanShift lam κ B (withMean B g V) = -σ * g := by
  rw [meanShift, recursion_mean_sum hB, hσ]
  ring

/-- The new mean enters `K` as the shift `-σ g` on the set, §4.2 [ext:3.2]. -/
private theorem recursion_mean_addOn (sg E : ℝ) {lam κ σ : ℝ} {B : Finset (Site l)}
    (hσ : σ = κ * lam / Real.sqrt B.card) (g : ℝ) (V : Site l → ℝ) :
    torusK sg lam κ E (withMean B g V) =
      addOn (torusK sg lam κ E (withMean B 0 V)) B (-σ * g) := by
  rw [torusK_withMean, addOn, hσ, neg_mul]

/-- New means on two disjoint sets commute. -/
private theorem recursion_mean_comm {B B' : Finset (Site l)} (h : Disjoint B B') (g g' : ℝ)
    (V : Site l → ℝ) :
    withMean B' g' (withMean B g V) = withMean B g (withMean B' g' V) := by
  have h1 : ∀ z ∈ B', withMean B g V z = V z := fun z hz =>
    recursion_mean_off (Finset.disjoint_right.1 h hz) g V
  have h2 : ∀ z ∈ B, withMean B' g' V z = V z := fun z hz =>
    recursion_mean_off (Finset.disjoint_left.1 h hz) g' V
  funext z
  by_cases hz : z ∈ B
  · have hz' : z ∉ B' := Finset.disjoint_left.1 h hz
    rw [recursion_mean_off hz']
    exact (recursion_mean_congr subset_rfl g h2 z hz).symm
  · rw [recursion_mean_off hz]
    by_cases hz' : z ∈ B'
    · exact recursion_mean_congr subset_rfl g' h1 z hz'
    · rw [recursion_mean_off hz', recursion_mean_off hz', recursion_mean_off hz]

/-! ### Resampling and averages -/

omit [NeZero l] in
/-- The field with fresh values on `D` is measurable in the pair. -/
private theorem recursion_mix_measurable (D : Finset (Site l)) :
    Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      (fun x => if x ∈ D then p.2 x else p.1 x : Site l → ℝ) := by
  refine Measurable.of_eval fun z => ?_
  split_ifs <;> fun_prop

/-- An almost sure property of the noise holds almost surely after resampling on `D`,
§4.4 [ext:3.4]. -/
private theorem recursion_ae (D : Finset (Site l)) {P : (Site l → ℝ) → Prop}
    (hP : ∀ᵐ V ∂noiseLaw l, P V) :
    (∀ᵐ V ∂noiseLaw l, ∀ᵐ V' ∂noiseLaw l, P fun x => if x ∈ D then V' x else V x) ∧
      ∀ᵐ V' ∂noiseLaw l, ∀ᵐ V ∂noiseLaw l, P fun x => if x ∈ D then V' x else V x := by
  have := recursion_prob l
  set N := toMeasurable (noiseLaw l) {V | ¬P V} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : noiseLaw l N = 0 := by
    rw [hN, measure_toMeasurable]
    exact hP
  have hNP : ∀ V, V ∉ N → P V := fun V hV => by
    by_contra h
    exact hV (subset_toMeasurable _ _ h)
  have hG : Measurable (N.indicator (1 : (Site l → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hNm
  have h1 := noise_resample D (F := fun _ => 1) measurable_const hG fun _ _ _ => rfl
  rw [lintegral_indicator_one hNm, hN0, mul_zero] at h1
  have hm : Measurable fun p : (Site l → ℝ) × (Site l → ℝ) =>
      1 * N.indicator (1 : (Site l → ℝ) → ℝ≥0∞) (fun x => if x ∈ D then p.2 x else p.1 x) :=
    (hG.comp (recursion_mix_measurable D)).const_mul 1
  rw [lintegral_eq_zero_iff hm.lintegral_prod_right'] at h1
  have h2 : ∀ᵐ V ∂noiseLaw l, ∀ᵐ V' ∂noiseLaw l,
      (fun x => if x ∈ D then V' x else V x : Site l → ℝ) ∉ N := by
    refine h1.mono fun V hV => ?_
    have hmV := hm.comp (measurable_const.prodMk measurable_id : Measurable fun V' => (V, V'))
    refine ((lintegral_eq_zero_iff hmV).1 hV).mono fun V' hV' hc => ?_
    simp [hc] at hV'
  have h3 := (Measure.ae_ae_comm
    (p := fun V V' : Site l → ℝ => (fun x => if x ∈ D then V' x else V x : Site l → ℝ) ∉ N)
    ((recursion_mix_measurable D) hNm.compl)).1 h2
  exact ⟨h2.mono fun V h => h.mono fun V' h => hNP _ h,
    h3.mono fun V h => h.mono fun V' h => hNP _ h⟩

/-- The Cauchy–Schwarz inequality for square roots. -/
private theorem recursion_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, f ω ^ (1 / 2 : ℝ) * g ω ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ ω, f ω ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable (by norm_num) (by norm_num)
    (by norm_num)

/-- The Cauchy–Schwarz inequality in the two means, §4.4 [ext:3.4]: the middle factor separates
from the product of the outer ones. -/
private theorem recursion_separate {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ≥0∞} {m : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hm : Measurable m) :
    ∫⁻ a, ∫⁻ b, f a ^ (1 / 2 : ℝ) * m (a, b) ^ (1 / 2 : ℝ) * g b ^ (1 / 2 : ℝ) ∂μ ∂μ ≤
      (∫⁻ a, f a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, ∫⁻ b, m (a, b) ∂μ ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ b, g b ∂μ) ^ (1 / 2 : ℝ) := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hF : Measurable fun q : ℝ × ℝ => f q.1 * g q.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hH : Measurable fun q : ℝ × ℝ =>
      f q.1 ^ (1 / 2 : ℝ) * m q ^ (1 / 2 : ℝ) * g q.2 ^ (1 / 2 : ℝ) :=
    (((hf.comp measurable_fst).pow_const _).mul (hm.pow_const _)).mul
      ((hg.comp measurable_snd).pow_const _)
  have h := recursion_cauchy (μ := μ.prod μ) hF hm
  rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable, ENNReal.mul_rpow_of_nonneg _ _ h2,
    lintegral_prod _ hm.aemeasurable] at h
  have e : ∀ q : ℝ × ℝ, f q.1 ^ (1 / 2 : ℝ) * m q ^ (1 / 2 : ℝ) * g q.2 ^ (1 / 2 : ℝ) =
      (f q.1 * g q.2) ^ (1 / 2 : ℝ) * m q ^ (1 / 2 : ℝ) := fun q => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2]
    ring
  calc _ = ∫⁻ q, f q.1 ^ (1 / 2 : ℝ) * m q ^ (1 / 2 : ℝ) * g q.2 ^ (1 / 2 : ℝ) ∂μ.prod μ :=
        (lintegral_prod _ hH.aemeasurable).symm
    _ ≤ _ := by
        simp only [e]
        exact h
    _ = _ := by ring

/-- (4.8) [fmm:middle] in the two means over the balls. -/
private theorem recursion_middle {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (L : ℕ),
      L = scaleLen lam s → 20 * L + 2 ≤ l → ∀ (V : Site l → ℝ) (i j : Site l),
      Disjoint (tball i (10 * L)) (tball j (10 * L)) →
      IsUnit (compress (torusK sg lam κ E V) (tball i (10 * L) ∪ tball j (10 * L))ᶜ).det →
      ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2 →
      (σ : ℝ) = κ * lam / Real.sqrt (tball i (10 * L)).card →
      (σ : ℝ) = κ * lam / Real.sqrt (tball j (10 * L)).card →
        ∫⁻ g, ∫⁻ g', ENNReal.ofReal (hsOn (torusK sg lam κ E (withMean (tball j (10 * L)) g'
            (withMean (tball i (10 * L)) g V)))⁻¹ (tball i (10 * L - 4 * L))
            (tball j (10 * L - 4 * L)) ^ (2 * p)) ∂gaussianReal 0 1 ∂gaussianReal 0 1 ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹) *
            (ENNReal.ofReal (barWeight sg lam κ E (tball i (10 * L)) V) *
              ENNReal.ofReal (barWeight sg lam κ E (tball j (10 * L)) V)) ^ (2 * p) := by
  obtain ⟨C, hC, h⟩ := middle_moment (q := 2 * p) (σ₀ := 2) (by linarith) (by linarith) two_pos
  refine ⟨C, hC, ?_⟩
  intro sg lam s κ E hsg hS l _ L hL hl V i j hij hF σ hσ hσ2 hσi hσj
  set Qi := tball i (10 * L) with hQi
  set Qj := tball j (10 * L) with hQj
  set V₀ := withMean Qj 0 (withMean Qi 0 V) with hV₀
  have hK : ∀ g g', torusK sg lam κ E (withMean Qj g' (withMean Qi g V)) =
      addOn (addOn (torusK sg lam κ E V₀) Qi (-σ * g)) Qj (-σ * g') := by
    intro g g'
    rw [recursion_mean_addOn sg E hσj, recursion_mean_comm hij, recursion_mean_addOn sg E hσi,
      ← recursion_mean_comm hij]
  have hF' : IsUnit (compress (torusK sg lam κ E V₀) (Qi ∪ Qj)ᶜ).det := by
    rwa [recursion_compress_congr sg lam κ E (V := V₀) (V' := V) fun z hz => ?_]
    have hz' := Finset.mem_compl.1 hz
    rw [Finset.mem_union, not_or] at hz'
    rw [hV₀, recursion_mean_off hz'.2, recursion_mean_off hz'.1]
  have h1 := h sg lam s κ E hsg hS l V₀ i j (10 * L) (by omega) (by omega) hij hF' σ hσ hσ2
  rw [← hL, ← hQi, ← hQj] at h1
  set r := 10 * L - 4 * L with hr
  have hgau := recursion_gaussian (-(σ : ℝ)) (σ := σ) (neg_sq _)
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (hsOn
      (addOn (addOn (torusK sg lam κ E V₀) Qi q.1) Qj q.2)⁻¹ (tball i r) (tball j r) ^
        (2 * p)) := by
    refine ((recursion_hs_measurable (matrix_inv_measurable fun x y => ?_) _ _).pow_const
      _).ennreal_ofReal
    simp only [addOn, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have h2 := hgau.lintegral_comp
    (hm.lintegral_prod_right' (ν := gaussianReal 0 (σ ^ 2)))
  have h3 : ∀ a : ℝ, ∫⁻ t', ENNReal.ofReal (hsOn
      (addOn (addOn (torusK sg lam κ E V₀) Qi a) Qj t')⁻¹ (tball i r) (tball j r) ^ (2 * p))
        ∂gaussianReal 0 (σ ^ 2) = ∫⁻ g', ENNReal.ofReal (hsOn
      (addOn (addOn (torusK sg lam κ E V₀) Qi a) Qj (-σ * g'))⁻¹ (tball i r) (tball j r) ^ (2 * p))
        ∂gaussianReal 0 1 := fun a =>
    (hgau.lintegral_comp (hm.comp (measurable_const.prodMk measurable_id))).symm
  simp only [hK, ← h3]
  refine (h2.trans_le h1).trans (le_of_eq ?_)
  have hwi : boxWeight sg lam κ E Qi V₀ = barWeight sg lam κ E Qi V := by
    rw [hV₀, ← recursion_box_mean]
    exact recursion_box_congr sg lam κ E fun z hz =>
      recursion_mean_off (Finset.disjoint_left.1 hij hz) _ _
  have hwj : boxWeight sg lam κ E Qj V₀ = barWeight sg lam κ E Qj V := by
    rw [hV₀, recursion_box_mean]
    exact recursion_bar_congr sg lam κ E fun z hz =>
      recursion_mean_off (Finset.disjoint_right.1 hij hz) _ _
  have b1 := zero_le_one.trans (recursion_bar_one sg lam κ E Qi V)
  have b2 := zero_le_one.trans (recursion_bar_one sg lam κ E Qj V)
  rw [hwi, hwj, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul b1,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg b1 b2) (by linarith)]

/-- (10.5) [disp:two-cuts:5] in the mean over the ball, with the weight `(1 + |t|)^(2p)`. -/
private theorem recursion_outer {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (L : ℕ),
      L = scaleLen lam s → 20 * L + 2 ≤ l → ∀ (V : Site l → ℝ) (j : Site l) (Y : Finset (Site l)),
      Disjoint Y (tball j (10 * L)) →
      IsUnit (compress (torusK sg lam κ E V) (tball j (10 * L))ᶜ).det →
      ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2 →
      (σ : ℝ) = κ * lam / Real.sqrt (tball j (10 * L)).card → 0 < (tball j (10 * L)).card →
        ∫⁻ g, ENNReal.ofReal ((1 + |meanShift lam κ (tball j (10 * L))
            (withMean (tball j (10 * L)) g V)|) ^ (2 * p) *
            hsOn (torusK sg lam κ E (withMean (tball j (10 * L)) g V))⁻¹
              (tball j (10 * L - 4 * L)) Y ^ (2 * p)) ∂gaussianReal 0 1 ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹) *
            ENNReal.ofReal (barWeight sg lam κ E (tball j (10 * L)) V) ^ p *
            (∫⁻ g, ENNReal.ofReal (hsOn (torusK sg lam κ E (withMean (tball j (10 * L)) g V))⁻¹
              (tball j (10 * L)) Y ^ p) ∂gaussianReal 0 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ := outer_comparison (p := p) (k := 2 * p) (σ₀ := 2) hp (by linarith)
    (by linarith) two_pos
  refine ⟨C, hC, ?_⟩
  intro sg lam s κ E hsg hS l _ L hL hl V j Y hY hF σ hσ hσ2 hσj hc
  set Qj := tball j (10 * L) with hQj
  have hF' : IsUnit (compress (torusK sg lam κ E (withMean Qj 0 V)) Qjᶜ).det := by
    rwa [recursion_compress_congr sg lam κ E (V := withMean Qj 0 V) (V' := V) fun z hz =>
      recursion_mean_off (Finset.mem_compl.1 hz) _ _]
  have h1 := h sg lam s κ E hsg hS l (withMean Qj 0 V) j (10 * L) (by omega) (by omega) Y hY hF' σ
    hσ hσ2
  rw [← hL, ← hQj, recursion_box_mean] at h1
  have hgau := recursion_gaussian (-(σ : ℝ)) (σ := σ) (neg_sq _)
  have hm : ∀ X : Finset (Site l), Measurable fun t : ℝ =>
      hsOn (addOn (torusK sg lam κ E (withMean Qj 0 V)) Qj t)⁻¹ X Y := by
    refine fun X => recursion_hs_measurable (matrix_inv_measurable fun x y => ?_) _ _
    simp only [addOn, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ (2 * p) *
      hsOn (addOn (torusK sg lam κ E (withMean Qj 0 V)) Qj t)⁻¹ (tball j (10 * L - 4 * L)) Y ^
        (2 * p)) :=
    (Measurable.mul (by fun_prop) ((hm _).pow_const _)).ennreal_ofReal
  have hm2 : Measurable fun t : ℝ => ENNReal.ofReal
      (hsOn (addOn (torusK sg lam κ E (withMean Qj 0 V)) Qj t)⁻¹ Qj Y ^ p) :=
    ((hm _).pow_const _).ennreal_ofReal
  rw [← hgau.lintegral_comp hm1, ← hgau.lintegral_comp hm2] at h1
  have e1 : ∀ g X, hsOn (torusK sg lam κ E (withMean Qj g V))⁻¹ X Y =
      hsOn (addOn (torusK sg lam κ E (withMean Qj 0 V)) Qj (-σ * g))⁻¹ X Y := fun g X => by
    rw [recursion_mean_addOn sg E hσj g V]
  have e2 := lintegral_congr (μ := gaussianReal 0 1) fun g => congrArg ENNReal.ofReal
    (congrArg₂ (fun a b => (1 + |a|) ^ (2 * p) * b ^ (2 * p))
      (recursion_mean_shift hc hσj g V) (e1 g (tball j (10 * L - 4 * L))))
  have e3 := lintegral_congr (μ := gaussianReal 0 1) fun g => congrArg ENNReal.ofReal
    (congrArg (fun b => b ^ p) (e1 g Qj))
  rw [e2, e3]
  refine h1.trans (le_of_eq ?_)
  have b2 := zero_le_one.trans (recursion_bar_one sg lam κ E Qj V)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg b2 hp.le]

set_option maxHeartbeats 400000 in
-- the averages over both fields and both means are in one proof
/-- One pair of centres in (4.12) [fmm:recursion], after the pointwise bound. The factors `u` and
`f` depend on the potential on `D` only, and `u` does not see the mean over the first ball. -/
private theorem recursion_summand {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (L : ℕ),
      L = scaleLen lam s → 1 ≤ L → 20 * L + 2 ≤ l → ∀ (y i j : Site l) (D : Finset (Site l)),
      tball i (10 * L) ⊆ D → Disjoint (tball j (10 * L)) D →
      Disjoint (tball j (10 * L)) (tball y (10 * L)) → ∀ u f : (Site l → ℝ) → ℝ≥0∞, Measurable u →
      Measurable f → (∀ V V', (∀ z ∈ D, V z = V' z) → u V = u V') →
      (∀ V V', (∀ z ∈ D, V z = V' z) → f V = f V') →
      (∀ g V, u (withMean (tball i (10 * L)) g V) = u V) →
        ∫⁻ V, ∫⁻ V', u V * ENNReal.ofReal (barWeight sg lam κ E (tball i (10 * L)) V) ^ p *
          f V ^ (1 / 2 : ℝ) * ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹
            (tball i (10 * L - 4 * L)) (tball j (10 * L - 4 * L)) ^ (2 * p)) ^ (1 / 2 : ℝ) *
          (fun V'' => ENNReal.ofReal (barWeight sg lam κ E (tball j (10 * L)) V'') ^ p *
            ENNReal.ofReal ((1 + |meanShift lam κ (tball j (10 * L)) V''|) ^ (2 * p) *
              hsOn (torusK sg lam κ E V'')⁻¹ (tball j (10 * L - 4 * L)) (tball y (10 * L)) ^
                (2 * p)) ^ (1 / 2 : ℝ)) (fun z => if z ∈ D then V' z else V z)
          ∂noiseLaw l ∂noiseLaw l ≤
        ENNReal.ofReal (C * Real.sqrt s) *
          (∫⁻ V, u V ^ 2 * ENNReal.ofReal (barWeight sg lam κ E (tball i (10 * L)) V) ^ (4 * p)
            ∂noiseLaw l) ^ (1 / 2 : ℝ) * (∫⁻ V, f V ∂noiseLaw l) ^ (1 / 2 : ℝ) *
          cutB sg lam κ E L p j y := by
  obtain ⟨Cm, hCm, hmid⟩ := recursion_middle hp hp'
  obtain ⟨Co, hCo, hout⟩ := recursion_outer hp hp'
  refine ⟨Real.sqrt Cm * Real.sqrt Co * 42, by positivity, ?_⟩
  intro sg lam s κ E hsg hS l _ L hL hL1 hl y i j D hiD hjD hjy u f hu hf huD hfD hui
  have := recursion_prob l
  have hci : (tball i (10 * L)).card = (2 * (10 * L) + 1) ^ 2 := recursion_card i (by omega)
  have hcj : (tball j (10 * L)).card = (2 * (10 * L) + 1) ^ 2 := recursion_card j (by omega)
  have hci0 : 0 < (tball i (10 * L)).card := by rw [hci]; positivity
  have hcj0 : 0 < (tball j (10 * L)).card := by rw [hcj]; positivity
  obtain ⟨σ, hσ, hσ0, hσ2, hσi⟩ := recursion_sigma hS (N := (2 * (10 * L) + 1) ^ 2) (m := 21)
    (by norm_num) (by rw [← hL]; exact Nat.pow_le_pow_left (by omega) 2) (by
      rw [← hL]
      have : 2 * (10 * L) + 1 ≤ 21 * L := by omega
      exact_mod_cast Nat.pow_le_pow_left this 2)
  have hσQi : (σ : ℝ) = κ * lam / Real.sqrt (tball i (10 * L)).card := by rw [hci]; exact hσ
  have hσQj : (σ : ℝ) = κ * lam / Real.sqrt (tball j (10 * L)).card := by rw [hcj]; exact hσ
  obtain ⟨hκ0, -⟩ := recursion_scale hS
  have hunit := torusK_ae_isUnit (l := l) sg E hS.lam_pos.ne' hκ0.ne'
  have hij : Disjoint (tball i (10 * L)) (tball j (10 * L)) := (hjD.mono_right hiD).symm
  set Qi := tball i (10 * L) with hQi
  set Qj := tball j (10 * L) with hQj
  set Qy := tball y (10 * L) with hQy
  set r := 10 * L - 4 * L with hr
  set bi : (Site l → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal (barWeight sg lam κ E Qi V) with hbi
  set bj : (Site l → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal (barWeight sg lam κ E Qj V) with hbj
  set m : (Site l → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹
    (tball i r) (tball j r) ^ (2 * p)) with hm
  set g₂ : (Site l → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal
    ((1 + |meanShift lam κ Qj V|) ^ (2 * p) * hsOn (torusK sg lam κ E V)⁻¹ (tball j r) Qy ^ (2 * p))
    with hg₂
  set n : (Site l → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ Qj Qy ^ p)
    with hn
  have hh2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  -- measurability
  have hbim : Measurable bi := (recursion_bar_measurable sg lam κ E Qi).ennreal_ofReal
  have hbjm : Measurable bj := (recursion_bar_measurable sg lam κ E Qj).ennreal_ofReal
  have hKm := matrix_inv_measurable (recursion_entry (l := l) sg lam κ E)
  have hmm : Measurable m := ((recursion_hs_measurable hKm _ _).pow_const _).ennreal_ofReal
  have hsm : Measurable fun V : Site l → ℝ => meanShift lam κ Qj V := by
    unfold meanShift
    fun_prop
  have hgm : Measurable g₂ := (Measurable.mul (by fun_prop)
    ((recursion_hs_measurable hKm _ _).pow_const _)).ennreal_ofReal
  have hnm : Measurable n := ((recursion_hs_measurable hKm _ _).pow_const _).ennreal_ofReal
  have hwi := recursion_mean_measurable Qi
  have hwj := recursion_mean_measurable Qj
  have hUm := recursion_mix_measurable D
  -- the two independent factors
  set A : (Site l → ℝ) → ℝ≥0∞ := fun V => (u V ^ 2 * bi V ^ (4 * p)) ^ (1 / 2 : ℝ) *
    (∫⁻ g, f (withMean Qi g V) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) with hA
  set B : (Site l → ℝ) → ℝ≥0∞ := fun V =>
    bj V * ∫⁻ g, n (withMean Qj g V) ∂gaussianReal 0 1 with hB
  have hfim : Measurable fun V => ∫⁻ g, f (withMean Qi g V) ∂gaussianReal 0 1 :=
    (hf.comp hwi).lintegral_prod_right'
  have hnjm : Measurable fun V => ∫⁻ g, n (withMean Qj g V) ∂gaussianReal 0 1 :=
    (hnm.comp hwj).lintegral_prod_right'
  have hubm : Measurable fun V => u V ^ 2 * bi V ^ (4 * p) :=
    (hu.pow_const 2).mul (hbim.pow_const _)
  have hAm : Measurable A := (hubm.pow_const _).mul (hfim.pow_const _)
  have hBm : Measurable B := hbjm.mul hnjm
  have hAD : ∀ V V' : Site l → ℝ, (∀ z ∈ D, V z = V' z) → A V = A V' := by
    intro V V' h
    have e1 : bi V = bi V' := congrArg ENNReal.ofReal
      (recursion_bar_congr sg lam κ E fun z hz => h z (hiD hz))
    have e2 : ∀ g, f (withMean Qi g V) = f (withMean Qi g V') := fun g =>
      hfD _ _ (recursion_mean_congr hiD g h)
    simp only [hA, huD V V' h, e1, e2]
  have hAint : ∫⁻ V, A V ∂noiseLaw l ≤
      (∫⁻ V, u V ^ 2 * bi V ^ (4 * p) ∂noiseLaw l) ^ (1 / 2 : ℝ) *
        (∫⁻ V, f V ∂noiseLaw l) ^ (1 / 2 : ℝ) := by
    rw [noise_split_mean Qi hf]
    exact recursion_cauchy hubm hfim
  have hBint : ∫⁻ V, B V ∂noiseLaw l = cutB sg lam κ E L p j y := by
    have e1 : ∀ V, ENNReal.ofReal (barWeight sg lam κ E Qj V *
        hsOn (torusK sg lam κ E V)⁻¹ Qj Qy ^ p) = bj V * n V := fun V =>
      ENNReal.ofReal_mul (zero_le_one.trans (recursion_bar_one sg lam κ E Qj V))
    rw [cutB]
    simp only [← hQj, ← hQy, e1]
    have hq : Measurable fun V => bj V * n V := hbjm.mul hnm
    rw [noise_split_mean Qj hq]
    refine lintegral_congr fun V => ?_
    have e2 : ∀ g, bj (withMean Qj g V) = bj V := fun g =>
      congrArg ENNReal.ofReal (recursion_bar_mean sg lam κ E hcj0 g V)
    simp only [e2, hB]
    exact (lintegral_const_mul _ (hnm.comp (hwj.comp
      (measurable_const.prodMk measurable_id)))).symm
  -- the integrand
  set U : (Site l → ℝ) → (Site l → ℝ) → Site l → ℝ := fun V V' z =>
    if z ∈ D then V' z else V z with hU
  set H : (Site l → ℝ) → (Site l → ℝ) → ℝ≥0∞ := fun V V' =>
    u V * bi V ^ p * f V ^ (1 / 2 : ℝ) * m V ^ (1 / 2 : ℝ) *
      (bj (U V V') ^ p * g₂ (U V V') ^ (1 / 2 : ℝ)) with hH
  have hHm : Measurable (Function.uncurry H) :=
    ((((hu.mul (hbim.pow_const _)).mul (hf.pow_const _)).mul (hmm.pow_const _)).comp
      measurable_fst).mul (((hbjm.pow_const _).mul (hgm.pow_const _)).comp hUm)
  set c : ℝ≥0∞ := ENNReal.ofReal (Cm * (σ : ℝ)⁻¹) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal (Co * (σ : ℝ)⁻¹) ^ (1 / 2 : ℝ) with hc
  have hkey : ∀ᵐ V' ∂noiseLaw l, ∀ᵐ V ∂noiseLaw l,
      ∫⁻ g, ∫⁻ g', H (withMean Qj g' (withMean Qi g V)) V' ∂gaussianReal 0 1 ∂gaussianReal 0 1 ≤
        c * (A V * B (U V V')) := by
    filter_upwards [(recursion_ae D hunit).2] with V' hV'
    filter_upwards [hV', hunit] with V hV hV0
    have hVj : ∀ z ∈ Qj, U V V' z = V z := fun z hz =>
      ite_eq_right (Finset.disjoint_left.1 hjD hz)
    have eD : ∀ g g', ∀ z ∈ D, withMean Qj g' (withMean Qi g V) z = withMean Qi g V z :=
      fun g g' z hz => recursion_mean_off (Finset.disjoint_right.1 hjD hz) _ _
    have eU : ∀ g g', U (withMean Qj g' (withMean Qi g V)) V' = withMean Qj g' (U V V') := by
      intro g g'
      funext z
      by_cases hz : z ∈ D
      · rw [recursion_mean_off (Finset.disjoint_right.1 hjD hz)]
        simp only [hU, hz, ite_true]
      · have hzi : z ∉ Qi := fun h => hz (hiD h)
        by_cases hzj : z ∈ Qj
        · have e1 : withMean Qj g' (withMean Qi g V) z = withMean Qj g' V z :=
            recursion_mean_congr subset_rfl g' (fun w hw =>
              recursion_mean_off (Finset.disjoint_right.1 hij hw) _ _) z hzj
          have e2 := recursion_mean_congr subset_rfl g' hVj z hzj
          rw [e2, ← e1]
          simp only [hU, hz, ite_false]
        · rw [recursion_mean_off hzj]
          simp only [hU, hz, ite_false]
          rw [recursion_mean_off hzj, recursion_mean_off hzi]
    have e1 : ∀ g g', u (withMean Qj g' (withMean Qi g V)) = u V := fun g g' => by
      rw [huD _ _ (eD g g'), hui]
    have e2 : ∀ g g', bi (withMean Qj g' (withMean Qi g V)) = bi V := fun g g' =>
      congrArg ENNReal.ofReal ((recursion_bar_congr sg lam κ E fun z hz =>
        eD g g' z (hiD hz)).trans (recursion_bar_mean sg lam κ E hci0 g V))
    have e3 : ∀ g g', f (withMean Qj g' (withMean Qi g V)) = f (withMean Qi g V) := fun g g' =>
      hfD _ _ (eD g g')
    have e4 : ∀ g', bj (withMean Qj g' (U V V')) = bj V := fun g' =>
      congrArg ENNReal.ofReal ((recursion_bar_mean sg lam κ E hcj0 g' _).trans
        (recursion_bar_congr sg lam κ E hVj))
    have e5 : bj (U V V') = bj V :=
      congrArg ENNReal.ofReal (recursion_bar_congr sg lam κ E hVj)
    have hfg : Measurable fun g => f (withMean Qi g V) :=
      hf.comp (hwi.comp (measurable_const.prodMk measurable_id))
    have hgg : Measurable fun g => g₂ (withMean Qj g (U V V')) :=
      hgm.comp (hwj.comp (measurable_const.prodMk measurable_id))
    have hmg : Measurable fun q : ℝ × ℝ => m (withMean Qj q.2 (withMean Qi q.1 V)) :=
      hmm.comp (hwj.comp ((hwi.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd))
    have hI : ∀ g g', H (withMean Qj g' (withMean Qi g V)) V' = u V * bi V ^ p * bj V ^ p *
        (f (withMean Qi g V) ^ (1 / 2 : ℝ) * m (withMean Qj g' (withMean Qi g V)) ^ (1 / 2 : ℝ) *
          g₂ (withMean Qj g' (U V V')) ^ (1 / 2 : ℝ)) := fun g g' => by
      simp only [hH, eU, e1, e2, e3, e4]
      ring
    have hIm : Measurable fun q : ℝ × ℝ => f (withMean Qi q.1 V) ^ (1 / 2 : ℝ) *
        m (withMean Qj q.2 (withMean Qi q.1 V)) ^ (1 / 2 : ℝ) *
          g₂ (withMean Qj q.2 (U V V')) ^ (1 / 2 : ℝ) :=
      (((hfg.comp measurable_fst).pow_const _).mul (hmg.pow_const _)).mul
        ((hgg.comp measurable_snd).pow_const _)
    have hsplit : ∫⁻ g, ∫⁻ g', H (withMean Qj g' (withMean Qi g V)) V'
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 = u V * bi V ^ p * bj V ^ p *
          ∫⁻ g, ∫⁻ g', f (withMean Qi g V) ^ (1 / 2 : ℝ) *
            m (withMean Qj g' (withMean Qi g V)) ^ (1 / 2 : ℝ) *
              g₂ (withMean Qj g' (U V V')) ^ (1 / 2 : ℝ) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
      simp only [hI]
      rw [← lintegral_const_mul _ (hIm.lintegral_prod_right' (ν := gaussianReal 0 1))]
      exact lintegral_congr fun g => lintegral_const_mul _
        (hIm.comp (measurable_const.prodMk measurable_id))
    rw [hsplit]
    have hM := hmid sg lam s κ E hsg hS l L hL hl V i j hij (hV0.2 _) σ hσ0 hσ2 hσQi hσQj
    have hO := hout sg lam s κ E hsg hS l L hL hl (U V V') j Qy hjy.symm (hV.2 _) σ hσ0 hσ2 hσQj
      hcj0
    set I := ∫⁻ g, n (withMean Qj g (U V V')) ∂gaussianReal 0 1 with hIdef
    have hbj1 : 1 ≤ bj V := by
      rw [hbj, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (recursion_bar_one sg lam κ E Qj V)
    have hbj0 : bj V ≠ 0 := (zero_lt_one.trans_le hbj1).ne'
    have hbjt : bj V ≠ ⊤ := ENNReal.ofReal_ne_top
    have hM' : (∫⁻ g, ∫⁻ g', m (withMean Qj g' (withMean Qi g V)) ∂gaussianReal 0 1
        ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Cm * (σ : ℝ)⁻¹) ^ (1 / 2 : ℝ) * (bi V ^ p * bj V ^ p) := by
      refine (ENNReal.rpow_le_rpow hM hh2).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hh2, ← ENNReal.rpow_mul,
        show 2 * p * (1 / 2) = p by ring, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have hO' : (∫⁻ g, g₂ (withMean Qj g (U V V')) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Co * (σ : ℝ)⁻¹) ^ (1 / 2 : ℝ) * bj V ^ (p / 2) * I := by
      refine (ENNReal.rpow_le_rpow hO hh2).trans (le_of_eq ?_)
      have e6 : ENNReal.ofReal (barWeight sg lam κ E Qj (U V V')) = bj V := e5
      rw [e6, ENNReal.mul_rpow_of_nonneg _ _ hh2, ENNReal.mul_rpow_of_nonneg _ _ hh2,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast_mul, show p * (1 / 2) = p / 2 by ring,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    have hbp : bj V ^ p * (bj V ^ p * bj V ^ (p / 2)) ≤ bj V := by
      rw [← ENNReal.rpow_add _ _ hbj0 hbjt, ← ENNReal.rpow_add _ _ hbj0 hbjt]
      calc _ ≤ bj V ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hbj1 (by linarith)
        _ = _ := ENNReal.rpow_one _
    have hub : (u V ^ 2 * bi V ^ (4 * p)) ^ (1 / 2 : ℝ) = u V * (bi V ^ p * bi V ^ p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hh2, ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
        ← ENNReal.rpow_add_of_nonneg _ _ hp.le hp.le]
      congr 2
      ring
    set J := (∫⁻ g, f (withMean Qi g V) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) with hJ
    calc _ ≤ u V * bi V ^ p * bj V ^ p * (J *
          (ENNReal.ofReal (Cm * (σ : ℝ)⁻¹) ^ (1 / 2 : ℝ) * (bi V ^ p * bj V ^ p)) *
          (ENNReal.ofReal (Co * (σ : ℝ)⁻¹) ^ (1 / 2 : ℝ) * bj V ^ (p / 2) * I)) := by
          gcongr
          exact (recursion_separate hfg hgg hmg).trans (by gcongr)
      _ = c * (u V * (bi V ^ p * bi V ^ p) * J * (bj V ^ p * (bj V ^ p * bj V ^ (p / 2)) * I)) := by
          rw [hc]
          ring
      _ ≤ c * (u V * (bi V ^ p * bi V ^ p) * J * (bj V * I)) := by gcongr
      _ = _ := by simp only [hA, hB, hub, e5, ← hJ, ← hIdef]
  have hc' : c ≤ ENNReal.ofReal (Real.sqrt Cm * Real.sqrt Co * 42 * Real.sqrt s) := by
    have hσ1 : (0 : ℝ) ≤ (σ : ℝ)⁻¹ := by positivity
    rw [hc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hh2,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hh2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul hCm.le, Real.sqrt_mul hCo.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = Real.sqrt Cm * Real.sqrt Co * (Real.sqrt (σ : ℝ)⁻¹ * Real.sqrt (σ : ℝ)⁻¹) := by ring
      _ = Real.sqrt Cm * Real.sqrt Co * (σ : ℝ)⁻¹ := by rw [Real.mul_self_sqrt hσ1]
      _ ≤ Real.sqrt Cm * Real.sqrt Co * (2 * 21 * Real.sqrt s) := by gcongr
      _ = _ := by ring
  have hABm : Measurable (Function.uncurry fun V V' => A V * B (U V V')) :=
    (hAm.comp measurable_fst).mul (hBm.comp hUm)
  have hstep : ∀ᵐ V' ∂noiseLaw l, ∫⁻ V, H V V' ∂noiseLaw l ≤
      ∫⁻ V, c * (A V * B (U V V')) ∂noiseLaw l := by
    filter_upwards [hkey] with V' hV'
    have h1 : Measurable fun V => H V V' := hHm.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable fun V => ∫⁻ g', H (withMean Qj g' V) V' ∂gaussianReal 0 1 :=
      (h1.comp hwj).lintegral_prod_right'
    rw [noise_split_mean Qj h1, noise_split_mean Qi h2]
    exact lintegral_mono_ae hV'
  calc ∫⁻ V, ∫⁻ V', H V V' ∂noiseLaw l ∂noiseLaw l =
        ∫⁻ V', ∫⁻ V, H V V' ∂noiseLaw l ∂noiseLaw l := lintegral_lintegral_swap hHm.aemeasurable
    _ ≤ ∫⁻ V', ∫⁻ V, c * (A V * B (U V V')) ∂noiseLaw l ∂noiseLaw l := lintegral_mono_ae hstep
    _ = ∫⁻ V, ∫⁻ V', c * (A V * B (U V V')) ∂noiseLaw l ∂noiseLaw l :=
        (lintegral_lintegral_swap (hABm.const_mul c).aemeasurable).symm
    _ = c * ∫⁻ V, ∫⁻ V', A V * B (U V V') ∂noiseLaw l ∂noiseLaw l := by
        have hq : Measurable fun V => ∫⁻ V', A V * B (U V V') ∂noiseLaw l :=
          hABm.lintegral_prod_right'
        rw [← lintegral_const_mul _ hq]
        exact lintegral_congr fun V => lintegral_const_mul _
          (hABm.comp (measurable_const.prodMk measurable_id))
    _ = c * ((∫⁻ V, A V ∂noiseLaw l) * ∫⁻ V, B V ∂noiseLaw l) := by
        rw [noise_resample D hAm hBm hAD]
    _ ≤ ENNReal.ofReal (Real.sqrt Cm * Real.sqrt Co * 42 * Real.sqrt s) *
        ((∫⁻ V, u V ^ 2 * bi V ^ (4 * p) ∂noiseLaw l) ^ (1 / 2 : ℝ) *
          (∫⁻ V, f V ∂noiseLaw l) ^ (1 / 2 : ℝ) * cutB sg lam κ E L p j y) := by
        rw [hBint]
        gcongr
    _ = _ := by ring

/-- The power `p` of one summand of (4.11) [fmm:pieces], with the weights bounded by those of mean
zero. -/
private theorem recursion_term {p C a a' b b' W W' F G J : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') (hW0' : 0 ≤ W')
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hW : W ≤ (1 + a) * b) (hW' : W' ≤ (1 + a') * b') :
    ENNReal.ofReal (C * W * W' * F * G * J) ^ p ≤ ENNReal.ofReal C ^ p *
      (ENNReal.ofReal b ^ p * ENNReal.ofReal ((1 + a) ^ (2 * p) * F ^ (2 * p)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (G ^ (2 * p)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal b' ^ p *
          ENNReal.ofReal ((1 + a') ^ (2 * p) * J ^ (2 * p)) ^ (1 / 2 : ℝ))) := by
  have half : ∀ z : ℝ, 0 ≤ z →
      ENNReal.ofReal (z ^ (2 * p)) ^ (1 / 2 : ℝ) = ENNReal.ofReal z ^ p := by
    intro z hz
    rw [← ENNReal.ofReal_rpow_of_nonneg hz (by linarith), ← ENNReal.rpow_mul,
      show 2 * p * (1 / 2) = p by ring]
  have h1 : 0 ≤ 1 + a := by linarith
  have h1' : 0 ≤ 1 + a' := by linarith
  rw [← Real.mul_rpow h1 hF, ← Real.mul_rpow h1' hJ, half _ (mul_nonneg h1 hF), half _ hG,
    half _ (mul_nonneg h1' hJ)]
  simp only [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  calc C * W * W' * F * G * J ≤ C * ((1 + a) * b) * ((1 + a') * b') * F * G * J := by gcongr
    _ = _ := by ring

/-- The average over both fields of a finite double sum. -/
private theorem recursion_sum {S T : Finset (Site l)} {c : ℝ≥0∞}
    {H : Site l → Site l → (Site l → ℝ) → (Site l → ℝ) → ℝ≥0∞}
    (hH : ∀ i j, Measurable (Function.uncurry (H i j))) :
    ∫⁻ V, ∫⁻ V', ∑ i ∈ S, ∑ j ∈ T, c * H i j V V' ∂noiseLaw l ∂noiseLaw l =
      ∑ i ∈ S, ∑ j ∈ T, c * ∫⁻ V, ∫⁻ V', H i j V V' ∂noiseLaw l ∂noiseLaw l := by
  have := recursion_prob l
  have hc : ∀ i j, Measurable fun V => ∫⁻ V', H i j V V' ∂noiseLaw l := fun i j =>
    (hH i j).lintegral_prod_right'
  have hs : ∀ i j V, Measurable (H i j V) := fun i j V =>
    (hH i j).comp (measurable_const.prodMk measurable_id)
  have e1 : ∀ V, ∫⁻ V', ∑ i ∈ S, ∑ j ∈ T, c * H i j V V' ∂noiseLaw l =
      ∑ i ∈ S, ∑ j ∈ T, c * ∫⁻ V', H i j V V' ∂noiseLaw l := by
    intro V
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => (hs i j V).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum _ fun j _ => (hs i j V).const_mul _]
    exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hs i j V)
  simp only [e1]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => (hc i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => (hc i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hc i j)

/-- (4.12) [fmm:recursion] and (10.8) [disp:two-cuts:8]. The inner operator `M V` acts on `D`,
depends on the potential on `D` only, and has the entries of `K` near the first cut; the power of
`s` is `1/2`, and the last factor has the same exponent `p` as the left side. -/
theorem cut_recursion {p Λ : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l],
      20 * scaleLen lam s + 2 ≤ l → ∀ (x y : Site l) (D : Finset (Site l))
      (M : (Site l → ℝ) → Matrix D D ℂ) (φ ψ : Site l → ℝ), (∀ V, (M V).IsHermitian) →
      (∀ a b, Measurable fun V => M V a b) → (∀ V V', (∀ z ∈ D, V z = V' z) → M V = M V') →
      (∀ᵐ V ∂noiseLaw l, IsUnit (M V).det) →
      (∀ V, ∀ a b : D, (φ b ≠ 0 ∨ ∃ i ∈ cutNodes (scaleLen lam s) φ,
        torusDist (a : Site l) i ≤ 5 * scaleLen lam s) → M V a b = torusK sg lam κ E V a b) →
      IsCut (scaleLen lam s) Λ φ → IsCut (scaleLen lam s) Λ ψ → (∀ z ∉ D, φ z = 0) →
      (∀ z ∈ D, ψ z = 0) → (∀ z ∈ tball x (10 * scaleLen lam s), φ z = 1) →
      (∀ z ∈ tball y (10 * scaleLen lam s), ψ z = 1) →
      (∀ i ∈ cutNodes (scaleLen lam s) φ, tball i (10 * scaleLen lam s) ⊆ D ∧
        Disjoint (tball i (10 * scaleLen lam s)) (tball x (10 * scaleLen lam s))) →
      (∀ j ∈ cutNodes (scaleLen lam s) ψ, Disjoint (tball j (10 * scaleLen lam s)) D ∧
        Disjoint (tball j (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s))) →
        cutB sg lam κ E (scaleLen lam s) p x y ≤ ENNReal.ofReal (C * Real.sqrt s) *
          ∑ i ∈ cutNodes (scaleLen lam s) φ, ∑ j ∈ cutNodes (scaleLen lam s) ψ,
            (∫⁻ V, ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * scaleLen lam s)) V ^ 2 *
              barWeight sg lam κ E (tball i (10 * scaleLen lam s)) V ^ (4 * p))
                ∂noiseLaw l) ^ (1 / 2 : ℝ) *
            (∫⁻ V, ENNReal.ofReal ((1 + |meanShift lam κ (tball i (10 * scaleLen lam s)) V|) ^
              (2 * p) * opOn (extendOn (M V)⁻¹) (tball i (5 * scaleLen lam s))
                (tball x (10 * scaleLen lam s)) ^ (2 * p)) ∂noiseLaw l) ^ (1 / 2 : ℝ) *
            cutB sg lam κ E (scaleLen lam s) p j y := by
  obtain ⟨C₀, hC₀, hpt⟩ := recursion_pointwise hΛ
  obtain ⟨C₁, hC₁, hsum⟩ := recursion_summand hp hp'
  refine ⟨C₀ ^ p * C₁, by positivity, ?_⟩
  intro sg lam s κ E hsg hS l _ hl x y D M φ ψ hMh hMm hMD hMu hMK hφ hψ hφD hψD hx hy hi hj
  have := recursion_prob l
  obtain ⟨hκ0, hL1⟩ := recursion_scale hS
  have hunit := torusK_ae_isUnit (l := l) sg E hS.lam_pos.ne' hκ0.ne'
  obtain ⟨L, hL⟩ : ∃ L, L = scaleLen lam s := ⟨_, rfl⟩
  rw [← hL] at hl hMK hφ hψ hx hy hi hj hL1 ⊢
  have hxD : tball x (10 * L) ⊆ D := fun z hz => by
    by_contra h
    have := hφD z h
    rw [hx z hz] at this
    exact one_ne_zero this
  have hKm := matrix_inv_measurable (recursion_entry (l := l) sg lam κ E)
  have hUm := recursion_mix_measurable D
  set u : (Site l → ℝ) → ℝ≥0∞ := fun V =>
    ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * L)) V) with hu
  set f : Site l → (Site l → ℝ) → ℝ≥0∞ := fun i V =>
    ENNReal.ofReal ((1 + |meanShift lam κ (tball i (10 * L)) V|) ^ (2 * p) *
      opOn (extendOn (M V)⁻¹) (tball i (5 * L)) (tball x (10 * L)) ^ (2 * p)) with hf
  have hum : Measurable u := (recursion_bar_measurable sg lam κ E _).ennreal_ofReal
  have hNm : ∀ a b, Measurable fun V => extendOn (M V)⁻¹ a b := by
    intro a b
    simp only [extendOn, Matrix.of_apply]
    split_ifs with h
    · exact matrix_inv_measurable hMm _ _
    · exact measurable_const
  have hsm : ∀ i, Measurable fun V : Site l → ℝ => meanShift lam κ (tball i (10 * L)) V := by
    intro i
    unfold meanShift
    fun_prop
  have hfm : ∀ i, Measurable (f i) := fun i => by
    have h1 := hsm i
    exact (Measurable.mul (by fun_prop)
      ((recursion_op_measurable hNm _ _).pow_const _)).ennreal_ofReal
  set b : Site l → (Site l → ℝ) → ℝ≥0∞ := fun i V =>
    ENNReal.ofReal (barWeight sg lam κ E (tball i (10 * L)) V) with hb
  have hbm : ∀ i, Measurable (b i) := fun i =>
    (recursion_bar_measurable sg lam κ E _).ennreal_ofReal
  set m : Site l → Site l → (Site l → ℝ) → ℝ≥0∞ := fun i j V => ENNReal.ofReal
    (hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * L - 4 * L)) (tball j (10 * L - 4 * L)) ^ (2 * p))
    with hm
  have hmm : ∀ i j, Measurable (m i j) := fun i j =>
    ((recursion_hs_measurable hKm _ _).pow_const _).ennreal_ofReal
  set g : Site l → (Site l → ℝ) → ℝ≥0∞ := fun j V => ENNReal.ofReal
    ((1 + |meanShift lam κ (tball j (10 * L)) V|) ^ (2 * p) * hsOn (torusK sg lam κ E V)⁻¹
      (tball j (10 * L - 4 * L)) (tball y (10 * L)) ^ (2 * p)) with hg
  have hgm : ∀ j, Measurable (g j) := fun j => by
    have h1 := hsm j
    exact (Measurable.mul (by fun_prop)
      ((recursion_hs_measurable hKm _ _).pow_const _)).ennreal_ofReal
  set H : Site l → Site l → (Site l → ℝ) → (Site l → ℝ) → ℝ≥0∞ := fun i j V V' =>
    u V * b i V ^ p * f i V ^ (1 / 2 : ℝ) * m i j V ^ (1 / 2 : ℝ) *
      (fun V'' => b j V'' ^ p * g j V'' ^ (1 / 2 : ℝ)) (fun z => if z ∈ D then V' z else V z)
    with hH
  have hHm : ∀ i j, Measurable (Function.uncurry (H i j)) := fun i j =>
    ((((hum.mul ((hbm i).pow_const _)).mul ((hfm i).pow_const _)).mul
      ((hmm i j).pow_const _)).comp measurable_fst).mul
        ((((hbm j).pow_const _).mul ((hgm j).pow_const _)).comp hUm)
  -- the bound for almost every pair of fields
  have hae : ∀ᵐ V ∂noiseLaw l, ∀ᵐ V' ∂noiseLaw l,
      ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * L)) V *
        hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ p) ≤
          ∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ, ENNReal.ofReal C₀ ^ p * H i j V V' := by
    filter_upwards [(recursion_ae D hunit).1, hunit, hMu] with V hV hV0 hV1
    filter_upwards [hV] with V' hV'
    set V₂ : Site l → ℝ := fun z => if z ∈ D then V' z else V z with hV₂
    have hoff : ∀ z ∉ D, V₂ z = V z := fun z hz => ite_eq_right hz
    have h := hpt sg lam s κ E hsg hS l L hL hL1 hl V V₂ x y D (M V) φ ψ hV0.1 hV'.1 hV1 (hMh V)
      hoff (hMK V) hφ hψ hφD hψD hx hy hi hj
    have hbar : ∀ (z : Site l) (W : Site l → ℝ),
        0 ≤ barWeight sg lam κ E (tball z (10 * L)) W := fun z W =>
      zero_le_one.trans (recursion_bar_one sg lam κ E _ W)
    have hbox : ∀ (z : Site l) (W : Site l → ℝ),
        0 ≤ boxWeight sg lam κ E (tball z (10 * L)) W := fun z W =>
      zero_le_one.trans (opWeight_spec _).1
    rw [ENNReal.ofReal_mul (hbar x V),
      ← ENNReal.ofReal_rpow_of_nonneg (recursion_hs_nonneg _ _ _) hp.le]
    set t : Site l → Site l → ℝ := fun i j =>
      C₀ * boxWeight sg lam κ E (tball i (10 * L)) V * boxWeight sg lam κ E (tball j (10 * L)) V *
        opOn (extendOn (M V)⁻¹) (tball i (5 * L)) (tball x (10 * L)) *
        hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * L - 4 * L)) (tball j (10 * L - 4 * L)) *
        hsOn (torusK sg lam κ E V₂)⁻¹ (tball j (10 * L - 4 * L)) (tball y (10 * L)) with ht
    have ht0 : ∀ i j, 0 ≤ t i j := fun i j =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (hbox i V)) (hbox j V))
        (recursion_op_nonneg _ _ _)) (recursion_hs_nonneg _ _ _)) (recursion_hs_nonneg _ _ _)
    have h1 : ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L))
        (tball y (10 * L))) ^ p ≤
          ∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ, ENNReal.ofReal (t i j) ^ p := by
      refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp.le).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht0 i j]
      refine (ENNReal.rpow_sum_le_sum_rpow _ _ hp (by linarith)).trans
        (Finset.sum_le_sum fun i _ => ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => ht0 i j]
      exact ENNReal.rpow_sum_le_sum_rpow _ _ hp (by linarith)
    refine (mul_le_mul_right h1 _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj' => ?_
    have hVj : ∀ z ∈ tball j (10 * L), V₂ z = V z := fun z hz =>
      hoff z (Finset.disjoint_left.1 (hj j hj').1 hz)
    have hWj := boxWeight_le_bar sg lam κ E (tball j (10 * L)) V₂
    rw [recursion_box_congr sg lam κ E hVj] at hWj
    have h2 := recursion_term hp hC₀.le (abs_nonneg _) (abs_nonneg _) (hbar i V) (hbar j V₂)
      (hbox j V) (recursion_op_nonneg (extendOn (M V)⁻¹) (tball i (5 * L))
        (tball x (10 * L))) (recursion_hs_nonneg (torusK sg lam κ E V)⁻¹
          (tball i (10 * L - 4 * L)) (tball j (10 * L - 4 * L)))
      (recursion_hs_nonneg (torusK sg lam κ E V₂)⁻¹ (tball j (10 * L - 4 * L))
        (tball y (10 * L))) (boxWeight_le_bar sg lam κ E (tball i (10 * L)) V) hWj
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    simp only [hH, hu, hb, hf, hm, hg, ← hV₂]
    ring
  have hC : ENNReal.ofReal C₀ ^ p * ENNReal.ofReal (C₁ * Real.sqrt s) =
      ENNReal.ofReal (C₀ ^ p * C₁ * Real.sqrt s) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC₀.le hp.le, ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc]
  calc cutB sg lam κ E L p x y
      = ∫⁻ V, ∫⁻ _V' : Site l → ℝ, ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * L)) V *
          hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ p)
            ∂noiseLaw l ∂noiseLaw l := by
        simp only [lintegral_const, measure_univ, mul_one, cutB]
    _ ≤ ∫⁻ V, ∫⁻ V', ∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ, ENNReal.ofReal C₀ ^ p * H i j V V'
          ∂noiseLaw l ∂noiseLaw l := lintegral_mono_ae (hae.mono fun V hV => lintegral_mono_ae hV)
    _ = ∑ i ∈ cutNodes L φ, ∑ j ∈ cutNodes L ψ, ENNReal.ofReal C₀ ^ p *
          ∫⁻ V, ∫⁻ V', H i j V V' ∂noiseLaw l ∂noiseLaw l :=
        recursion_sum hHm
    _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi' => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj' => ?_
        obtain ⟨hiD, hix⟩ := hi i hi'
        obtain ⟨hjD, hjy⟩ := hj j hj'
        have h := hsum sg lam s κ E hsg hS l L hL hL1 hl y i j D hiD hjD hjy u (f i) hum (hfm i)
          (fun V V' h => congrArg ENNReal.ofReal
            (recursion_bar_congr sg lam κ E fun z hz => h z (hxD hz)))
          (fun V V' h => by
            simp only [hf, hMD V V' h, meanShift, Finset.sum_congr rfl fun z hz => h z (hiD hz)])
          (fun a V => congrArg ENNReal.ofReal (recursion_bar_congr sg lam κ E fun z hz =>
            recursion_mean_off (Finset.disjoint_right.1 hix hz) a V))
        refine (mul_le_mul_right h _).trans (le_of_eq ?_)
        have e2 : ∀ V, ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * L)) V ^ 2 *
            barWeight sg lam κ E (tball i (10 * L)) V ^ (4 * p)) = u V ^ 2 * b i V ^ (4 * p) := by
          intro V
          have h0 := zero_le_one.trans (recursion_bar_one sg lam κ E (tball x (10 * L)) V)
          have h0' := zero_le_one.trans (recursion_bar_one sg lam κ E (tball i (10 * L)) V)
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h0,
            ENNReal.ofReal_rpow_of_nonneg h0' (by linarith)]
        simp only [e2, ← hC]
        ring

end AndersonEdge
