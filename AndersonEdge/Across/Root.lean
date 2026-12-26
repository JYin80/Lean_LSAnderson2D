module

public import AndersonEdge.Period.Lift
public import AndersonEdge.Period.Test

/-!
# A near root for every boundary correction

(68.5) [disp:lower:4] as a condition on the field on a square, for every self-adjoint correction on
its inner boundary, on tori of any side and for both signs.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- `dist(0, σ(S)) ≤ ε` for every matrix `S = K_D + B` on the ball `D` of radius `ρ` about the
origin, where `B` is self-adjoint and lives on the inner boundary of `D`, (68.5) [disp:lower:4]:
some unit vector `w` on `D` has `‖S w‖ ≤ ε`. -/
def NearRoot (sg lam v ε : ℝ) (ρ : ℕ) (V : Site l → ℝ) : Prop :=
  ∀ B : Matrix (Site l) (Site l) ℂ, B.IsHermitian →
    (∀ x y, B x y ≠ 0 → torusDist x 0 = ρ ∧ torusDist y 0 = ρ) →
    ∃ w : Site l → ℂ, (∀ x ∉ tball 0 ρ, w x = 0) ∧ ∑ x, ‖w x‖ ^ 2 = 1 ∧
      ∑ x ∈ tball 0 ρ, ‖((scaledK sg lam v V + B) *ᵥ w) x‖ ^ 2 ≤ ε ^ 2

/-- The condition (68.5) [disp:lower:4] is monotone in the distance. -/
theorem NearRoot.mono {sg lam v ε ε' : ℝ} {ρ : ℕ} {V : Site l → ℝ}
    (h : NearRoot sg lam v ε ρ V) (h0 : 0 ≤ ε) (hε : ε ≤ ε') : NearRoot sg lam v ε' ρ V := by
  intro B hB hB'
  obtain ⟨w, h1, h2, h3⟩ := h B hB hB'
  exact ⟨w, h1, h2, h3.trans (by gcongr)⟩

/-- The matrix `K` of (68.5) [disp:lower:4] is continuous in the field, for every sign. -/
private theorem nearRoot_continuous (sg lam v : ℝ) :
    Continuous fun V : Site l → ℝ => scaledK sg lam v V := by
  have hD : Continuous fun V : Site l → ℝ =>
      diagonal fun x : Site l => ((lam * V x : ℝ) : ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun x =>
      Complex.continuous_ofReal.comp ((continuous_apply x).const_mul _))
  exact (continuous_const.sub (continuous_const.add hD)).const_smul (invDisorder lam : ℂ)

/-- (68.5) [disp:lower:4] is a closed condition on the field. -/
theorem nearRoot_isClosed (sg lam v ε : ℝ) (ρ : ℕ) :
    IsClosed {V : Site l → ℝ | NearRoot sg lam v ε ρ V} := by
  set U : Set (Site l → ℂ) := {w | (∀ x ∉ tball 0 ρ, w x = 0) ∧ ∑ x, ‖w x‖ ^ 2 = 1} with hU
  have hUc : IsCompact U := by
    refine (isCompact_univ_pi fun _ : Site l => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ?_ fun w hw x _ => ?_
    · have e : U = (⋂ (x : Site l) (_ : x ∉ tball 0 ρ), {w : Site l → ℂ | w x = 0}) ∩
          {w | ∑ x, ‖w x‖ ^ 2 = 1} := by
        ext w
        simp only [hU, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [e]
      exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply x) continuous_const).inter
          (isClosed_eq (continuous_finsetSum _ fun x _ => (continuous_apply x).norm.pow 2)
            continuous_const)
    · have h1 : ‖w x‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun y _ => sq_nonneg ‖w y‖) (Finset.mem_univ x)).trans_eq hw.2
      rw [mem_closedBall_zero_iff]
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have hs : {V : Site l → ℝ | NearRoot sg lam v ε ρ V} =
      ⋂ (B : Matrix (Site l) (Site l) ℂ) (_ : B.IsHermitian)
        (_ : ∀ x y, B x y ≠ 0 → torusDist x 0 = ρ ∧ torusDist y 0 = ρ),
        Prod.fst '' {p : (Site l → ℝ) × U | ∑ x ∈ tball 0 ρ,
          ‖((scaledK sg lam v p.1 + B) *ᵥ (p.2 : Site l → ℂ)) x‖ ^ 2 ≤ ε ^ 2} := by
    ext V
    simp only [NearRoot, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_image]
    refine forall_congr' fun B => forall_congr' fun _ => forall_congr' fun _ => ?_
    constructor
    · rintro ⟨w, h1, h2, h3⟩
      exact ⟨(V, ⟨w, h1, h2⟩), h3, rfl⟩
    · rintro ⟨⟨V', w, h1, h2⟩, h3, rfl⟩
      exact ⟨w, h1, h2, h3⟩
  rw [hs]
  refine isClosed_iInter fun B => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  refine isClosedMap_fst_of_compactSpace _ (isClosed_le ?_ continuous_const)
  refine continuous_finsetSum _ fun x _ => Continuous.pow (Continuous.norm ?_) 2
  exact (continuous_apply x).comp
    ((((nearRoot_continuous sg lam v).comp continuous_fst).add continuous_const).matrix_mulVec
      (continuous_subtypeVal.comp continuous_snd))

/-! ### The square in a torus of any side, §68.3 [ss:lower:3] -/

/-- A site of the ball of radius `ρ` about the origin has both representatives at most `ρ`. -/
private theorem nearRoot_coord {m ρ : ℕ} [NeZero m] {a : Site m} (ha : a ∈ tball 0 ρ) :
    a.1.valMinAbs.natAbs ≤ ρ ∧ a.2.valMinAbs.natAbs ≤ ρ := by
  have key : ∀ x : ZMod m, cyclicDist x 0 = x.valMinAbs.natAbs := fun x => by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, sub_zero, zero_sub, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : torusDist a 0 ≤ ρ := (Finset.mem_filter.1 ha).2
  rw [torusDist, Prod.fst_zero, Prod.snd_zero, key, key] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- One step between two coordinates of the square is the same modulo `n > 2 ρ + 1` as in `ℤ`. -/
private theorem nearRoot_step {n ρ : ℕ} (hn : 2 * ρ + 2 ≤ n) {p q s : ℤ} (hp : p.natAbs ≤ ρ)
    (hq : q.natAbs ≤ ρ) (hs : s.natAbs ≤ 1) :
    (q : ZMod n) = (p : ZMod n) + (s : ZMod n) ↔ q = p + s := by
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
      (by omega : (p + s - q).natAbs < (n : ℤ).natAbs)
    omega
  · rintro rfl
    simp

/-- A step between two sites of the square is a step of the representatives, on every torus of side
at least `2 ρ + 2` that carries the lift. -/
private theorem nearRoot_bond {m n ρ : ℕ} [NeZero m] [NeZero n] (hm : 2 * ρ + 2 ≤ m) (hmn : m ≤ n)
    {a b : Site m} (ha : a ∈ tball 0 ρ) (hb : b ∈ tball 0 ρ) {s t : ℤ} (hs : s.natAbs ≤ 1)
    (ht : t.natAbs ≤ 1) :
    (liftSite (0 : Site n) b = liftSite 0 a + ((s : ZMod n), (t : ZMod n)) ↔
        b.1.valMinAbs = a.1.valMinAbs + s ∧ b.2.valMinAbs = a.2.valMinAbs + t) ∧
      (b = a + ((s : ZMod m), (t : ZMod m)) ↔
        b.1.valMinAbs = a.1.valMinAbs + s ∧ b.2.valMinAbs = a.2.valMinAbs + t) := by
  obtain ⟨ha₁, ha₂⟩ := nearRoot_coord ha
  obtain ⟨hb₁, hb₂⟩ := nearRoot_coord hb
  constructor
  · simp only [liftSite, Prod.fst_zero, Prod.snd_zero, zero_add, Prod.mk_add_mk, Prod.mk.injEq]
    rw [nearRoot_step (hm.trans hmn) ha₁ hb₁ hs, nearRoot_step (hm.trans hmn) ha₂ hb₂ ht]
  · rw [Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      ← nearRoot_step hm ha₁ hb₁ hs, ← nearRoot_step hm ha₂ hb₂ ht]
    simp only [ZMod.coe_valMinAbs]

/-- On the square the entries of `K` are those on the torus of side `m`, conjugated by the
alternating sign, rows of the inner boundary included, §68.3 [ss:lower:3]. -/
private theorem nearRoot_entry {m n ρ : ℕ} [NeZero m] [NeZero n] (hm : 2 * ρ + 2 ≤ m)
    (hmn : m ≤ n) {sg : ℝ} (hsg : IsEdgeSign sg) (lam v : ℝ) (V : Site n → ℝ) {a b : Site m}
    (ha : a ∈ tball 0 ρ) (hb : b ∈ tball 0 ρ) :
    scaledK sg lam v V (liftSite 0 a) (liftSite 0 b) =
      stagger sg (a.1.valMinAbs, a.2.valMinAbs) * stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
        scaledK 1 lam v (fun z => V (liftSite 0 z)) a b := by
  have hsq : stagger sg (a.1.valMinAbs, a.2.valMinAbs) *
      stagger sg (a.1.valMinAbs, a.2.valMinAbs) = 1 := by
    unfold stagger
    split_ifs <;> simp
  have hinj : liftSite (0 : Site n) a = liftSite 0 b ↔ a = b := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h' := congrArg (liftBack m (0 : Site n)) h
    rwa [(liftBack_liftSite hmn 1 0 a).1, (liftBack_liftSite hmn 1 0 b).1] at h'
  have bond : ∀ s t : ℤ, s.natAbs + t.natAbs = 1 →
      (sg : ℂ) *
          (if liftSite (0 : Site n) b = liftSite 0 a + ((s : ZMod n), (t : ZMod n)) then 1 else 0) =
        stagger sg (a.1.valMinAbs, a.2.valMinAbs) * stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
          (if b = a + ((s : ZMod m), (t : ZMod m)) then 1 else 0) := by
    intro s t hst
    obtain ⟨e₁, e₂⟩ := nearRoot_bond (n := n) hm hmn ha hb (s := s) (t := t) (by omega) (by omega)
    simp only [e₁, e₂]
    split_ifs with h
    · have hodd : Odd (b.1.valMinAbs + b.2.valMinAbs - (a.1.valMinAbs + a.2.valMinAbs)) := by
        rw [h.1, h.2, Int.odd_iff]
        omega
      rw [mul_one, mul_one]
      rcases hsg with rfl | rfl
      · have e : (1 : ℝ) ≠ -1 := by norm_num
        simp [stagger, e]
      · have h' : Odd (b.1.valMinAbs + b.2.valMinAbs) ↔
            ¬Odd (a.1.valMinAbs + a.2.valMinAbs) := by
          rw [Int.odd_iff] at hodd
          rw [Int.odd_iff, Int.odd_iff]
          omega
        by_cases h0 : Odd (a.1.valMinAbs + a.2.valMinAbs) <;> simp [stagger, h', h0]
    · rw [mul_zero, mul_zero]
  have hhop : (sg : ℂ) * hopping n (liftSite 0 a) (liftSite 0 b) =
      stagger sg (a.1.valMinAbs, a.2.valMinAbs) * stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
        hopping m a b := by
    have h₁ := bond 1 0 rfl
    have h₂ := bond (-1) 0 rfl
    have h₃ := bond 0 1 rfl
    have h₄ := bond 0 (-1) rfl
    simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at h₁ h₂ h₃ h₄
    simp only [hopping, Matrix.of_apply, sub_eq_add_neg, Prod.neg_mk, neg_zero, mul_add]
    rw [h₁, h₂, h₃, h₄]
  have hone : stagger sg (a.1.valMinAbs, a.2.valMinAbs) *
        stagger sg (b.1.valMinAbs, b.2.valMinAbs) * (1 : Matrix (Site m) (Site m) ℂ) a b =
      (1 : Matrix (Site n) (Site n) ℂ) (liftSite 0 a) (liftSite 0 b) := by
    by_cases h : a = b
    · subst h
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, hsq]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (mt hinj.1 h), mul_zero]
  have hdiag : stagger sg (a.1.valMinAbs, a.2.valMinAbs) *
        stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
        diagonal (fun z : Site m => ((lam * V (liftSite 0 z) : ℝ) : ℂ)) a b =
      diagonal (fun x : Site n => ((lam * V x : ℝ) : ℂ)) (liftSite 0 a) (liftSite 0 b) := by
    by_cases h : a = b
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hsq, one_mul]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (mt hinj.1 h), mul_zero]
  simp only [scaledK, torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul, Complex.ofReal_one, one_mul]
  linear_combination
    (-(invDisorder lam : ℂ) * ((shiftedEdge lam - lam ^ 2 * v : ℝ) : ℂ)) * hone +
      (-(invDisorder lam : ℂ)) * hhop + (invDisorder lam : ℂ) * hdiag

/-- Two vectors on the square that differ by signs, and two matrices that are conjugate by them on
the square, have the same norms. -/
private theorem nearRoot_sums {m n ρ : ℕ} [NeZero m] [NeZero n] (hm : 2 * ρ + 2 ≤ m) (hmn : m ≤ n)
    {σ : Site m → ℂ} (hσ : ∀ a, σ a * σ a = 1) (hσ' : ∀ a, ‖σ a‖ = 1)
    {M : Matrix (Site n) (Site n) ℂ} {N : Matrix (Site m) (Site m) ℂ}
    (hMN : ∀ a ∈ tball (0 : Site m) ρ, ∀ b ∈ tball (0 : Site m) ρ,
      M (liftSite 0 a) (liftSite 0 b) = σ a * σ b * N a b)
    {u : Site n → ℂ} {w : Site m → ℂ} (hu : ∀ x ∉ tball 0 ρ, u x = 0)
    (hw : ∀ a ∉ tball 0 ρ, w a = 0)
    (huw : ∀ a ∈ tball (0 : Site m) ρ, u (liftSite 0 a) = σ a * w a) :
    ∑ x, ‖u x‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 ∧
      ∑ x ∈ tball 0 ρ, ‖(M *ᵥ u) x‖ ^ 2 = ∑ a ∈ tball 0 ρ, ‖(N *ᵥ w) a‖ ^ 2 := by
  have himg : (tball (0 : Site m) ρ).image (liftSite (0 : Site n)) = tball 0 ρ := by
    have h := tball_liftSite hmn (0 : Site n) (0 : Site m) (r := ρ)
      (by simp [torusDist, cyclicDist]; omega)
    have e : liftSite (0 : Site n) (0 : Site m) = 0 := by simp [liftSite, Prod.ext_iff]
    rwa [e] at h
  have hinj : Set.InjOn (liftSite (0 : Site n)) (tball (0 : Site m) ρ : Set (Site m)) :=
    (Function.LeftInverse.injective (g := liftBack m (0 : Site n))
      fun z => (liftBack_liftSite hmn 1 0 z).1).injOn
  have husum : ∑ x, ‖u x‖ ^ 2 = ∑ x ∈ tball 0 ρ, ‖u x‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hu x hx]).symm
  have hwsum : ∑ a, ‖w a‖ ^ 2 = ∑ a ∈ tball 0 ρ, ‖w a‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [hw a ha]).symm
  refine ⟨?_, ?_⟩
  · rw [husum, hwsum, ← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [huw a ha, norm_mul, hσ', one_mul]
  · rw [← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h : (M *ᵥ u) (liftSite 0 a) = σ a * (N *ᵥ w) a := by
      have hM : (M *ᵥ u) (liftSite 0 a) = ∑ y ∈ tball 0 ρ, M (liftSite 0 a) y * u y :=
        (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by rw [hu y hy, mul_zero]).symm
      have hN : (N *ᵥ w) a = ∑ b ∈ tball 0 ρ, N a b * w b :=
        (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by rw [hw b hb, mul_zero]).symm
      rw [hM, hN, ← himg, Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hMN a ha b hb, huw b hb]
      linear_combination (σ a * N a b * w b) * hσ b
    rw [h, norm_mul, hσ', one_mul]

/-- The condition (68.5) [disp:lower:4] on a torus of side `n` at either edge is the condition
at the upper edge on the torus of side `m`, for the field on the square, when `2 ρ + 2 ≤ m ≤ n`. -/
private theorem nearRoot_iff {m n ρ : ℕ} [NeZero m] [NeZero n] (hm : 2 * ρ + 2 ≤ m) (hmn : m ≤ n)
    {sg : ℝ} (hsg : IsEdgeSign sg) (lam v ε : ℝ) (V : Site n → ℝ) :
    NearRoot sg lam v ε ρ V ↔ NearRoot 1 lam v ε ρ (fun z : Site m => V (liftSite 0 z)) := by
  obtain ⟨σ, hσdef⟩ : ∃ σ : Site m → ℂ,
      σ = fun a => stagger sg (a.1.valMinAbs, a.2.valMinAbs) := ⟨_, rfl⟩
  have hσ : ∀ a, σ a * σ a = 1 := fun a => by
    simp only [hσdef, stagger]
    split_ifs <;> simp
  have hσ' : ∀ a, ‖σ a‖ = 1 := fun a => by
    simp only [hσdef, stagger]
    split_ifs <;> simp
  have hσs : ∀ a, star (σ a) = σ a := fun a => by
    simp only [hσdef, stagger]
    split_ifs <;> simp
  have hdist : ∀ a : Site m, torusDist (liftSite (0 : Site n) a) 0 = torusDist a 0 := fun a =>
    (torusDist_liftSite hmn 0 a a).1
  have hmem : ∀ a : Site m, liftSite (0 : Site n) a ∈ tball 0 ρ ↔ a ∈ tball 0 ρ := fun a => by
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, hdist]
  have hback : ∀ a : Site m, liftBack m 0 (liftSite (0 : Site n) a) = a := fun a =>
    (liftBack_liftSite hmn 1 0 a).1
  have hsurj : ∀ x ∈ tball (0 : Site n) ρ, liftSite (0 : Site n) (liftBack m 0 x) = x := by
    intro x hx
    have h := tball_liftSite hmn (0 : Site n) (0 : Site m) (r := ρ)
      (by simp [torusDist, cyclicDist]; omega)
    have e : liftSite (0 : Site n) (0 : Site m) = 0 := by simp [liftSite, Prod.ext_iff]
    rw [e] at h
    rw [← h] at hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hback]
  have hent : ∀ a ∈ tball (0 : Site m) ρ, ∀ b ∈ tball (0 : Site m) ρ,
      scaledK sg lam v V (liftSite 0 a) (liftSite 0 b) =
        σ a * σ b * scaledK 1 lam v (fun z => V (liftSite 0 z)) a b := fun a ha b hb => by
    simp only [hσdef]
    exact nearRoot_entry hm hmn hsg lam v V ha hb
  constructor
  · intro h B' hB' hsupp
    obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Site n) (Site n) ℂ, B = Matrix.of fun x y =>
        if x ∈ tball 0 ρ ∧ y ∈ tball 0 ρ then
          σ (liftBack m 0 x) * σ (liftBack m 0 y) * B' (liftBack m 0 x) (liftBack m 0 y)
        else 0 := ⟨_, rfl⟩
    have hB : B.IsHermitian := by
      refine Matrix.IsHermitian.ext fun x y => ?_
      simp only [hBdef, Matrix.of_apply]
      by_cases hxy : x ∈ tball 0 ρ ∧ y ∈ tball 0 ρ
      · rw [ite_eq_left hxy, ite_eq_left hxy.symm, star_mul', star_mul', hσs, hσs, hB'.apply,
          mul_comm (σ (liftBack m 0 y))]
      · rw [ite_eq_right hxy, ite_eq_right (mt And.symm hxy), star_zero]
    have hBsupp : ∀ x y, B x y ≠ 0 → torusDist x 0 = ρ ∧ torusDist y 0 = ρ := by
      intro x y hxy
      simp only [hBdef, Matrix.of_apply] at hxy
      obtain ⟨⟨hx, hy⟩, h0⟩ := ite_ne_right_iff.1 hxy
      obtain ⟨h1, h2⟩ := hsupp _ _ (right_ne_zero_of_mul h0)
      rw [← hsurj x hx, ← hsurj y hy, hdist, hdist]
      exact ⟨h1, h2⟩
    obtain ⟨u, hu, hu1, hu2⟩ := h B hB hBsupp
    obtain ⟨w, hwdef⟩ : ∃ w : Site m → ℂ,
        w = fun a => if a ∈ tball 0 ρ then σ a * u (liftSite 0 a) else 0 := ⟨_, rfl⟩
    have hw : ∀ a ∉ tball 0 ρ, w a = 0 := fun a ha => by simp only [hwdef, ite_eq_right ha]
    have huw : ∀ a ∈ tball (0 : Site m) ρ, u (liftSite 0 a) = σ a * w a := fun a ha => by
      simp only [hwdef, ite_eq_left ha]
      rw [← mul_assoc, hσ, one_mul]
    have hMN : ∀ a ∈ tball (0 : Site m) ρ, ∀ b ∈ tball (0 : Site m) ρ,
        (scaledK sg lam v V + B) (liftSite 0 a) (liftSite 0 b) =
          σ a * σ b * (scaledK 1 lam v (fun z : Site m => V (liftSite 0 z)) + B') a b := by
      intro a ha b hb
      have e : B (liftSite 0 a) (liftSite 0 b) = σ a * σ b * B' a b := by
        simp only [hBdef, Matrix.of_apply, hback]
        rw [ite_eq_left ⟨(hmem a).2 ha, (hmem b).2 hb⟩]
      rw [Matrix.add_apply, Matrix.add_apply, hent a ha b hb, e, mul_add]
    obtain ⟨e₁, e₂⟩ := nearRoot_sums hm hmn hσ hσ' hMN hu hw huw
    exact ⟨w, hw, e₁ ▸ hu1, e₂ ▸ hu2⟩
  · intro h B hB hsupp
    obtain ⟨B', hBdef⟩ : ∃ B' : Matrix (Site m) (Site m) ℂ,
        B' = Matrix.of fun a b => σ a * σ b * B (liftSite 0 a) (liftSite 0 b) := ⟨_, rfl⟩
    have hB' : B'.IsHermitian := by
      refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [hBdef, Matrix.of_apply]
      rw [star_mul', star_mul', hσs, hσs, hB.apply, mul_comm (σ b)]
    have hBsupp : ∀ a b, B' a b ≠ 0 → torusDist a 0 = ρ ∧ torusDist b 0 = ρ := by
      intro a b hab
      simp only [hBdef, Matrix.of_apply] at hab
      obtain ⟨h1, h2⟩ := hsupp _ _ (right_ne_zero_of_mul hab)
      rw [hdist] at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨w, hw, hw1, hw2⟩ := h B' hB' hBsupp
    obtain ⟨u, hudef⟩ : ∃ u : Site n → ℂ,
        u = fun x => if x ∈ tball 0 ρ then σ (liftBack m 0 x) * w (liftBack m 0 x) else 0 :=
      ⟨_, rfl⟩
    have hu : ∀ x ∉ tball 0 ρ, u x = 0 := fun x hx => by simp only [hudef, ite_eq_right hx]
    have huw : ∀ a ∈ tball (0 : Site m) ρ, u (liftSite 0 a) = σ a * w a := fun a ha => by
      simp only [hudef, hback, ite_eq_left ((hmem a).2 ha)]
    have hMN : ∀ a ∈ tball (0 : Site m) ρ, ∀ b ∈ tball (0 : Site m) ρ,
        (scaledK sg lam v V + B) (liftSite 0 a) (liftSite 0 b) =
          σ a * σ b * (scaledK 1 lam v (fun z : Site m => V (liftSite 0 z)) + B') a b := by
      intro a ha b hb
      have e : B (liftSite 0 a) (liftSite 0 b) = σ a * σ b * B' a b := by
        simp only [hBdef, Matrix.of_apply]
        linear_combination (-(B (liftSite 0 a) (liftSite 0 b)) * (σ b * σ b)) * hσ a -
          B (liftSite 0 a) (liftSite 0 b) * hσ b
      rw [Matrix.add_apply, Matrix.add_apply, hent a ha b hb, e, mul_add]
    obtain ⟨e₁, e₂⟩ := nearRoot_sums hm hmn hσ hσ' hMN hu hw huw
    exact ⟨u, hu, e₁.trans hw1, e₂ ▸ hw2⟩

/-- (68.5) [disp:lower:4] depends on the field on the square only, and the alternating sign removes
the sign of the hopping, so its probability is the same on every torus that contains the square, of
either parity, and at both edges. -/
theorem nearRoot_prob {l l' : ℕ} [NeZero l] [NeZero l'] {sg : ℝ} (hsg : IsEdgeSign sg)
    (lam v ε : ℝ) {ρ : ℕ} (hl : 2 * ρ + 2 ≤ l) (hl' : 2 * ρ + 2 ≤ l') :
    noiseLaw l' {V : Site l' → ℝ | NearRoot 1 lam v ε ρ V} =
      noiseLaw l {V : Site l → ℝ | NearRoot sg lam v ε ρ V} := by
  have : NeZero (2 * ρ + 2) := ⟨by omega⟩
  have key : ∀ (n : ℕ) [NeZero n], 2 * ρ + 2 ≤ n → ∀ sg' : ℝ, IsEdgeSign sg' →
      noiseLaw n {V : Site n → ℝ | NearRoot sg' lam v ε ρ V} =
        noiseLaw (2 * ρ + 2) {W : Site (2 * ρ + 2) → ℝ | NearRoot 1 lam v ε ρ W} := by
    intro n _ hn sg' h'
    have e : {V : Site n → ℝ | NearRoot sg' lam v ε ρ V} =
        (fun (V : Site n → ℝ) (z : Site (2 * ρ + 2)) => V (liftSite 0 z)) ⁻¹'
          {W | NearRoot 1 lam v ε ρ W} :=
      Set.ext fun V => nearRoot_iff le_rfl hn h' lam v ε V
    rw [e]
    exact (noiseLaw_liftSite hn (0 : Site n)).measure_preimage
      (nearRoot_isClosed 1 lam v ε ρ).measurableSet.nullMeasurableSet
  rw [key l' hl' 1 (Or.inl rfl), key l hl sg hsg]

end AndersonEdge
