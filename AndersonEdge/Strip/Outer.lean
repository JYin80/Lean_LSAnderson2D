module

public import AndersonEdge.Decay.Theorem
public import AndersonEdge.Period.Corr
public import AndersonEdge.Count.Mass
public import AndersonEdge.Plane.Transport

/-!
# The pair bound outside the band, in the units of the strip

The exterior part of (69.3) [disp:limit:3]: Theorem 8 [main:decay] at the fixed exterior parameter
`s_X`, on the blocks of radius `10⌈1/h⌉`, and the union of two windows.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Sums over states -/

/-- A weight below a finite sum of weights has a sum over states below the sum of the sums. -/
private theorem stripOuter_sum_le {α κ : Type*} {Q : ℝ → α → Prop} (I : Finset κ)
    {g : ℝ → α → ℝ≥0∞} {g' : κ → ℝ → α → ℝ≥0∞} (h : ∀ e ψ, g e ψ ≤ ∑ k ∈ I, g' k e ψ) :
    (∑' e : ℝ, ⨆ (ψ : α) (_ : Q e ψ), g e ψ) ≤
      ∑ k ∈ I, ∑' e : ℝ, ⨆ (ψ : α) (_ : Q e ψ), g' k e ψ := by
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  exact (h e ψ).trans (Finset.sum_le_sum fun k _ => le_iSup₂_of_le ψ hψ le_rfl)

/-- The sum over states on two disjoint windows is the sum of the two sums. -/
private theorem stripOuter_sum_union {α : Type*} {Q : ℝ → α → Prop} {J₁ J₂ : Set ℝ}
    (hd : Disjoint J₁ J₂) (g : ℝ → α → ℝ≥0∞) :
    (∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₁ ∪ J₂ ∧ Q e ψ), g e ψ) =
      (∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₁ ∧ Q e ψ), g e ψ) +
        ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₂ ∧ Q e ψ), g e ψ := by
  rw [← tsum_add]
  refine tsum_congr fun e => ?_
  by_cases h1 : e ∈ J₁
  · have h2 : e ∉ J₂ := Set.disjoint_left.1 hd h1
    simp [h1, h2]
  · simp [h1]

/-- The mean of the sum over states on two disjoint windows is the sum of the two means. -/
private theorem stripOuter_int_union {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Q : Ω → ℝ → α → Prop) {J₁ J₂ : Set ℝ} (hd : Disjoint J₁ J₂) (g : ℝ → α → ℝ≥0∞)
    (hm : AEMeasurable (fun ω => ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₁ ∧ Q ω e ψ), g e ψ) μ) :
    ∫⁻ ω, ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₁ ∪ J₂ ∧ Q ω e ψ), g e ψ ∂μ =
      ∫⁻ ω, ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₁ ∧ Q ω e ψ), g e ψ ∂μ +
        ∫⁻ ω, ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J₂ ∧ Q ω e ψ), g e ψ ∂μ := by
  rw [← lintegral_add_left' hm]
  exact lintegral_congr fun ω => stripOuter_sum_union hd g

/-! ### Block norms -/

/-- The norm on a set covered by finitely many sets is at most the sum of the norms on them. -/
private theorem stripOuter_vecOn_le {α κ : Type*} (ψ : α → ℂ) {X : Finset α} (I : Finset κ)
    (A : κ → Finset α) (hX : ∀ x ∈ X, ∃ i ∈ I, x ∈ A i) : vecOn ψ X ≤ ∑ i ∈ I, vecOn ψ (A i) := by
  classical
  have h0 : ∀ i ∈ I, 0 ≤ vecOn ψ (A i) := fun _ _ => Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg h0, ?_⟩
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg h0)
  have e : ∀ i, vecOn ψ (A i) ^ 2 = ∑ x ∈ A i, ‖ψ x‖ ^ 2 := fun i =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [e]
  have h1 : ∑ x ∈ X, ‖ψ x‖ ^ 2 ≤ ∑ x ∈ X, ∑ i ∈ I, if x ∈ A i then ‖ψ x‖ ^ 2 else 0 := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := hX x hx
    refine le_of_eq_of_le (ite_eq_left hxi).symm
      (Finset.single_le_sum (f := fun i => if x ∈ A i then ‖ψ x‖ ^ 2 else 0) (fun j _ => ?_) hi)
    split_ifs <;> positivity
  rw [Finset.sum_comm] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _

/-- The product of two block norms is at most the sum of the products over two coverings. -/
private theorem stripOuter_weight_le {α κ : Type*} (ψ : α → ℂ) {X Y : Finset α} (I : Finset κ)
    (A B : κ → Finset α) (hX : ∀ x ∈ X, ∃ i ∈ I, x ∈ A i) (hY : ∀ x ∈ Y, ∃ i ∈ I, x ∈ B i) :
    ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) ≤
      ∑ p ∈ I ×ˢ I, ENNReal.ofReal (vecOn ψ (A p.1) * vecOn ψ (B p.2)) := by
  have h0 : ∀ Z : Finset α, 0 ≤ vecOn ψ Z := fun _ => Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (h0 _) (h0 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul (stripOuter_vecOn_le ψ I A hX) (stripOuter_vecOn_le ψ I B hY) (h0 _)
    (Finset.sum_nonneg fun _ _ => h0 _)

/-- The norm on a ball of a torus is the norm on the finite set of its sites. -/
private theorem stripOuter_torusBlock {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (x : Site l) (R : ℕ) :
    torusBlock ψ x R = vecOn ψ (tball x R) := by
  rw [torusBlock, vecOn, tball, Finset.sum_filter]

/-- Membership in a ball of the plane is the bound on the max distance. -/
private theorem stripOuter_mem_pball {x z : Plane} {r : ℕ} : z ∈ pball x r ↔ planeDist z x ≤ r := by
  simp only [pball, square, Finset.mem_product, Finset.mem_Ico, planeDist, max_le_iff]
  push_cast
  omega

/-- The norm on a ball of the plane is the norm on the finite set of its sites. -/
private theorem stripOuter_planeBlock (ψ : Plane → ℂ) (x : Plane) (R : ℕ) :
    planeBlock ψ x R = vecOn ψ (pball x R) := by
  rw [planeBlock, vecOn,
    tsum_eq_sum (s := pball x R) fun z hz => ite_eq_right (mt stripOuter_mem_pball.2 hz)]
  exact congrArg Real.sqrt
    (Finset.sum_congr rfl fun z hz => ite_eq_left (stripOuter_mem_pball.1 hz))

/-- The sum over states of a product of two block norms is a.e. measurable on the plane. -/
private theorem stripOuter_plane_meas {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (X Y : Finset Plane) : AEMeasurable
      (planeSum M J fun _ ψ => ENNReal.ofReal (vecOn ψ X * vecOn ψ Y)) planeLaw := by
  refine planeSum_mark_aemeasurable hM hJ
    (m := fun _ _ ψ => ENNReal.ofReal (vecOn ψ X * vecOn ψ Y)) ?_ ?_
  · unfold vecOn
    fun_prop
  · intro _ _ ψ c hc
    simp only [vecOn, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-! ### Covering a block by smaller blocks -/

/-- A step of the line of length at most `R₁` is within `R₂` of a multiple of `2 R₂ + 1`, and the
multiple has index at most `(R₁ + R₂) / (2 R₂ + 1)`. -/
private theorem stripOuter_line {R₁ R₂ : ℕ} {a : ℤ} (ha : a.natAbs ≤ R₁) :
    ∃ i : ℤ, i.natAbs ≤ (R₁ + R₂) / (2 * R₂ + 1) ∧ (a - i * (2 * R₂ + 1 : ℕ)).natAbs ≤ R₂ := by
  have hw : (0 : ℤ) < (2 * R₂ + 1 : ℕ) := by positivity
  have h1 := Int.emod_nonneg (a + R₂) hw.ne'
  have h2 := Int.emod_lt_of_pos (a + R₂) hw
  have h3 := Int.mul_ediv_add_emod (a + R₂) (2 * R₂ + 1 : ℕ)
  refine ⟨(a + R₂) / (2 * R₂ + 1 : ℕ), ?_⟩
  generalize (a + R₂) / (2 * R₂ + 1 : ℕ) = i at h3 ⊢
  rw [mul_comm] at h3
  have h4 : (a - i * (2 * R₂ + 1 : ℕ)).natAbs ≤ R₂ := by omega
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 ?_, h4⟩
  have h5 : (i * (2 * R₂ + 1 : ℕ)).natAbs ≤ R₁ + R₂ := by omega
  rwa [Int.natAbs_mul, Int.natAbs_natCast] at h5

/-- One block of radius `R₁` is covered by blocks of radius `R₂`, so a bound for the pairs of small
blocks gives one for the pairs of large blocks: "cover a unit patch by a fixed number of exterior
blocks", §69.2 [ss:limit:2]. The space is any set with a distance on which `ℤ²` acts by steps. -/
private theorem stripOuter_cover {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Q : Ω → ℝ → (S → ℂ) → Prop) (dist : S → S → ℕ) (ball : S → ℕ → Finset S)
    (shift : ℤ × ℤ → S → S) (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hmem : ∀ z x r, z ∈ ball x r ↔ dist z x ≤ r)
    (hadd : ∀ m n x, shift m (shift n x) = shift (m + n) x)
    (hshift : ∀ (m : ℤ × ℤ) x (r : ℕ), m.1.natAbs ≤ r → m.2.natAbs ≤ r → dist (shift m x) x ≤ r)
    (hstep : ∀ z x (r : ℕ), dist z x ≤ r →
      ∃ m : ℤ × ℤ, m.1.natAbs ≤ r ∧ m.2.natAbs ≤ r ∧ z = shift m x)
    (hm : ∀ a b r, AEMeasurable (fun ω => ∑' e : ℝ, ⨆ (ψ : S → ℂ) (_ : Q ω e ψ),
      ENNReal.ofReal (vecOn ψ (ball a r) * vecOn ψ (ball b r))) μ)
    {R₁ R₂ : ℕ} (hR : R₂ ≤ R₁) (x y : S) {b : ℝ≥0∞}
    (hb : ∀ a a', dist x y ≤ dist a a' + 4 * R₁ → ∫⁻ ω, ∑' e : ℝ, ⨆ (ψ : S → ℂ) (_ : Q ω e ψ),
      ENNReal.ofReal (vecOn ψ (ball a R₂) * vecOn ψ (ball a' R₂)) ∂μ ≤ b) :
    ∫⁻ ω, ∑' e : ℝ, ⨆ (ψ : S → ℂ) (_ : Q ω e ψ),
        ENNReal.ofReal (vecOn ψ (ball x R₁) * vecOn ψ (ball y R₁)) ∂μ ≤
      (((2 * ((R₁ + R₂) / (2 * R₂ + 1)) + 1) ^ 4 : ℕ) : ℝ≥0∞) * b := by
  set K : ℕ := (R₁ + R₂) / (2 * R₂ + 1) with hK
  set I : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K with hI
  set c : ℤ × ℤ → S → S := fun p z =>
    shift (p.1 * (2 * R₂ + 1 : ℕ), p.2 * (2 * R₂ + 1 : ℕ)) z with hc
  have hcard : (I ×ˢ I).card = (2 * K + 1) ^ 4 := by
    have h1 : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Finset.card_product, hI, Finset.card_product, h1]
    ring
  have hcov : ∀ x z, z ∈ ball x R₁ → ∃ p ∈ I, z ∈ ball (c p x) R₂ := by
    intro x z hz
    obtain ⟨m, hm1, hm2, rfl⟩ := hstep z x R₁ ((hmem _ _ _).1 hz)
    obtain ⟨i, hi, hi'⟩ := stripOuter_line (R₂ := R₂) hm1
    obtain ⟨j, hj, hj'⟩ := stripOuter_line (R₂ := R₂) hm2
    rw [← hK] at hi hj
    refine ⟨(i, j), ?_, (hmem _ _ _).2 ?_⟩
    · simp only [hI, Finset.mem_product, Finset.mem_Icc]
      omega
    · have e : shift m x = shift (m.1 - i * (2 * R₂ + 1 : ℕ), m.2 - j * (2 * R₂ + 1 : ℕ))
          (c (i, j) x) := by
        simp only [hc]
        rw [hadd]
        exact congrArg (fun k => shift k x) (Prod.ext (by simp) (by simp))
      rw [e]
      exact hshift _ _ _ hi' hj'
  have hnear : ∀ x, ∀ p ∈ I, dist (c p x) x ≤ 2 * R₁ := by
    intro x p hp
    simp only [hI, Finset.mem_product, Finset.mem_Icc] at hp
    have h1 : ∀ i : ℤ, -(K : ℤ) ≤ i → i ≤ K → (i * (2 * R₂ + 1 : ℕ)).natAbs ≤ R₁ + R₂ := by
      intro i hi hi'
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_right _ (by omega : i.natAbs ≤ K)).trans (Nat.div_mul_le_self _ _)
    exact (hshift _ _ _ (h1 _ hp.1.1 hp.1.2) (h1 _ hp.2.1 hp.2.2)).trans (by omega)
  have key := fun ω => stripOuter_sum_le (Q := Q ω) (I ×ˢ I)
    (g := fun _ ψ => ENNReal.ofReal (vecOn ψ (ball x R₁) * vecOn ψ (ball y R₁)))
    (g' := fun p _ ψ => ENNReal.ofReal (vecOn ψ (ball (c p.1 x) R₂) * vecOn ψ (ball (c p.2 y) R₂)))
    fun _ ψ => stripOuter_weight_le ψ I (fun p => ball (c p x) R₂) (fun p => ball (c p y) R₂)
      (hcov x) (hcov y)
  refine (lintegral_mono key).trans ?_
  rw [lintegral_finsetSum' _ fun p _ => hm _ _ _, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => hb _ _ ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  have h1 := htri x (c p.1 x) y
  have h2 := htri (c p.1 x) (c p.2 y) y
  have h3 := hnear x p.1 hp1
  have h4 := hnear y p.2 hp2
  rw [hsymm x (c p.1 x)] at h1
  omega

/-! ### The two spaces -/

/-- The cyclic distance of two residues that differ by the integer `m` is at most `|m|`. -/
private theorem stripOuter_cyclic_le {l : ℕ} [NeZero l] {a b : ZMod l} {m : ℤ}
    (h : a - b = (m : ZMod l)) : cyclicDist a b ≤ m.natAbs := by
  have e : cyclicDist a b = (a - b).valMinAbs.natAbs := by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [e]
  exact ZMod.natAbs_min_of_le_div_two l _ _ (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem stripOuter_cyclic {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The covering bound for the pairs of blocks on a torus. -/
private theorem stripOuter_torus {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {R₁ R₂ : ℕ} (hR : R₂ ≤ R₁) (x y : Site l) {b : ℝ≥0∞}
    (hb : ∀ a a', torusDist x y ≤ torusDist a a' + 4 * R₁ → ∫⁻ V, torusSum M J (fun _ ψ =>
      ENNReal.ofReal (torusBlock ψ a R₂ * torusBlock ψ a' R₂)) V ∂noiseLaw l ≤ b) :
    ∫⁻ V, torusSum M J (fun _ ψ =>
        ENNReal.ofReal (torusBlock ψ x R₁ * torusBlock ψ y R₁)) V ∂noiseLaw l ≤
      (((2 * ((R₁ + R₂) / (2 * R₂ + 1)) + 1) ^ 4 : ℕ) : ℝ≥0∞) * b := by
  simp only [stripOuter_torusBlock] at hb ⊢
  refine stripOuter_cover (μ := noiseLaw l) (fun V e ψ => e ∈ J ∧ TorusState M V e ψ) torusDist
    tball (fun m z => (z.1 + (m.1 : ZMod l), z.2 + (m.2 : ZMod l))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hR x y hb
  · intro a a'
    simp only [torusDist, cyclicDist, min_comm]
  · intro a a' a''
    have h : ∀ p q r : ZMod l, cyclicDist p r ≤ cyclicDist p q + cyclicDist q r := by
      intro p q r
      simp only [stripOuter_cyclic]
      have := ZMod.natAbs_valMinAbs_add_le (p - q) (q - r)
      rw [sub_add_sub_cancel] at this
      exact this.trans (Int.natAbs_add_le _ _)
    have h1 := h a.1 a'.1 a''.1
    have h2 := h a.2 a'.2 a''.2
    simp only [torusDist]
    omega
  · intro z a r
    simp [tball]
  · intro m n z
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring
  · intro m z r h1 h2
    exact max_le ((stripOuter_cyclic_le (add_sub_cancel_left _ _)).trans h1)
      ((stripOuter_cyclic_le (add_sub_cancel_left _ _)).trans h2)
  · intro z a r h
    obtain ⟨h1, h2⟩ := max_le_iff.1 h
    rw [stripOuter_cyclic] at h1 h2
    refine ⟨((z.1 - a.1).valMinAbs, (z.2 - a.2).valMinAbs), h1, h2, Prod.ext ?_ ?_⟩ <;>
      simp only [ZMod.coe_valMinAbs, add_sub_cancel]
  · intro a a' r
    exact torusSum_block_aemeasurable hM hJ (tball a r) (tball a' r)
      (g := fun p => ENNReal.ofReal (p.1 * p.2)) (by fun_prop)

/-- The covering bound for the pairs of blocks on the plane. -/
private theorem stripOuter_plane {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {R₁ R₂ : ℕ} (hR : R₂ ≤ R₁) (x y : Plane) {b : ℝ≥0∞}
    (hb : ∀ a a', planeDist x y ≤ planeDist a a' + 4 * R₁ → ∫⁻ ω, planeSum M J (fun _ ψ =>
      ENNReal.ofReal (planeBlock ψ a R₂ * planeBlock ψ a' R₂)) ω ∂planeLaw ≤ b) :
    ∫⁻ ω, planeSum M J (fun _ ψ =>
        ENNReal.ofReal (planeBlock ψ x R₁ * planeBlock ψ y R₁)) ω ∂planeLaw ≤
      (((2 * ((R₁ + R₂) / (2 * R₂ + 1)) + 1) ^ 4 : ℕ) : ℝ≥0∞) * b := by
  simp only [stripOuter_planeBlock] at hb ⊢
  refine stripOuter_cover (μ := planeLaw) (fun ω e ψ => e ∈ J ∧ PlaneState M ω e ψ) planeDist
    pball (fun m z => z + m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hR x y hb
  · intro a a'
    simp only [planeDist]
    omega
  · intro a a' a''
    simp only [planeDist]
    omega
  · intro z a r
    exact stripOuter_mem_pball
  · intro m n z
    rw [add_assoc, add_comm n m]
  · intro m z r h1 h2
    simp only [planeDist, Prod.fst_add, Prod.snd_add]
    omega
  · intro z a r h
    simp only [planeDist] at h
    refine ⟨z - a, ?_, ?_, (add_sub_cancel a z).symm⟩ <;>
      simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
  · intro a a' r
    exact stripOuter_plane_meas hM hJ (pball a r) (pball a' r)

/-! ### The exterior lengths -/

/-- The lengths `⌈1/h⌉` of the unit blocks and `⌈1/(h √s)⌉` of the exterior blocks, for `1 ≤ s` and
`h √s ≤ 1`. -/
private theorem stripOuter_lengths {h t : ℝ} (hh : 0 < h) (ht : 1 ≤ t) (hht : h * t ≤ 1) :
    ⌈1 / (h * t)⌉₊ ≤ ⌈1 / h⌉₊ ∧ 1 ≤ (⌈1 / (h * t)⌉₊ : ℝ) * (h * t) ∧
      (⌈1 / (h * t)⌉₊ : ℝ) * (h * t) ≤ 2 ∧ (⌈1 / h⌉₊ : ℝ) * h ≤ 2 := by
  have ht0 : 0 < h * t := mul_pos hh (by linarith)
  have hle : h ≤ h * t := le_mul_of_one_le_right hh.le ht
  have h1 : h ≤ 1 := hle.trans hht
  have a := Nat.le_ceil (1 / (h * t))
  have b := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / (h * t))).le
  have c := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / h)).le
  refine ⟨Nat.ceil_mono (one_div_le_one_div_of_le hh hle), ?_, ?_, ?_⟩
  · exact (div_le_iff₀ ht0).1 a
  · have := mul_le_mul_of_nonneg_right b ht0.le
    rw [add_mul, one_div_mul_cancel ht0.ne', one_mul] at this
    linarith
  · have := mul_le_mul_of_nonneg_right c hh.le
    rw [add_mul, one_div_mul_cancel hh.ne', one_mul] at this
    linarith

/-- The number of pairs of exterior blocks for one pair of unit blocks is bounded in terms of `s`
alone. -/
private theorem stripOuter_count {t : ℝ} {L N : ℕ} (hL : 1 ≤ L) (hN : (N : ℝ) ≤ 2 * t * L) :
    (((2 * ((10 * N + 10 * L) / (2 * (10 * L) + 1)) + 1) ^ 4 : ℕ) : ℝ) ≤ (2 * t + 2) ^ 4 := by
  set K : ℕ := (10 * N + 10 * L) / (2 * (10 * L) + 1) with hK
  have h1 : K * (2 * (10 * L) + 1) ≤ 10 * N + 10 * L := Nat.div_mul_le_self _ _
  have h2 : (K : ℝ) * (2 * (10 * L) + 1) ≤ 10 * N + 10 * L := by exact_mod_cast h1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h3 : (K : ℝ) * (20 * L) ≤ (t + 1 / 2) * (20 * L) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have h4 : (K : ℝ) ≤ t + 1 / 2 := le_of_mul_le_mul_right h3 (by positivity)
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) 4

/-- The bound of (4.2) [fmm:corr] for two exterior blocks, after the change of the energy variable,
is a bound in the scaled distance `h d` of the unit blocks, (69.3) [disp:limit:3]. -/
private theorem stripOuter_row {h t c A : ℝ} {L N d d' : ℕ} (hh : 0 < h) (ht : 1 ≤ t) (hc : 0 < c)
    (hA : 0 ≤ A) (hL1 : 1 ≤ (L : ℝ) * (h * t)) (hL2 : (L : ℝ) * (h * t) ≤ 2)
    (hN : (N : ℝ) * h ≤ 2) (hd : d ≤ d' + 4 * (10 * N)) :
    A * (L : ℝ) ^ 2 * Real.exp (-c * d' / L) * h ^ 2 ≤
      A * (4 / t ^ 2) * Real.exp (80 * c * t) * Real.exp (-(c * t / 2 * (h * d))) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hL0 : (0 : ℝ) < L := by
    refine lt_of_le_of_ne (Nat.cast_nonneg L) fun h0 => ?_
    rw [← h0, zero_mul] at hL1
    linarith
  have h1 : (L : ℝ) ^ 2 * h ^ 2 ≤ 4 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hL2 2
    nlinarith
  have h2 : (N : ℝ) ≤ 2 * t * L := by
    refine le_of_mul_le_mul_right ?_ hh
    nlinarith
  have h3 : -c * d' / L ≤ 80 * c * t + -(c * t / 2 * (h * d)) := by
    rw [div_le_iff₀ hL0]
    have h4 : (d : ℝ) ≤ d' + 4 * (10 * N) := by exact_mod_cast hd
    have h5 : c * d * ((L : ℝ) * (h * t)) ≤ c * d * 2 :=
      mul_le_mul_of_nonneg_left hL2 (mul_nonneg hc.le (Nat.cast_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h4 hc.le]
  have h6 := Real.exp_le_exp.2 h3
  rw [Real.exp_add] at h6
  calc A * (L : ℝ) ^ 2 * Real.exp (-c * d' / L) * h ^ 2
      = A * ((L : ℝ) ^ 2 * h ^ 2) * Real.exp (-c * d' / L) := by ring
    _ ≤ A * (4 / t ^ 2) * (Real.exp (80 * c * t) * Real.exp (-(c * t / 2 * (h * d)))) := by
        gcongr
    _ = _ := by ring

/-- `n` terms, each at most `A v`, are at most `N A v` when `n ≤ N`. -/
private theorem stripOuter_total {n : ℕ} {N A : ℝ} (hn : (n : ℝ) ≤ N) (hA : 0 ≤ A) (v : ℝ≥0∞) :
    (n : ℝ≥0∞) * (ENNReal.ofReal A * v) ≤ ENNReal.ofReal (N * A) * v := by
  rw [← mul_assoc, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn hA)) le_rfl

/-- The simple pure point family passes to a subset of the energies. -/
private theorem stripOuter_localized_mono {M : ℝ} {S T : Set ℝ} (h : PlaneLocalized M S)
    (hT : T ⊆ S) : PlaneLocalized M T :=
  h.mono fun _ h => ⟨h.1.mono hT, fun e he => h.2.1 e (hT he), fun e he => h.2.2 e (hT he)⟩

/-- The energy of the scaled coordinate is injective, so the two edges keep windows disjoint. -/
private theorem stripOuter_injective {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    Function.Injective (branchEnergy sg h) := by
  intro a b hab
  unfold branchEnergy at hab
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have h1 := mul_left_cancel₀ hsg0 hab
  exact mul_left_cancel₀ (pow_ne_zero 2 hh.ne') (by linarith : h ^ 2 * a = h ^ 2 * b)

/-! ### The exterior range and the union of windows -/

/-- The exterior range of (69.3) [disp:limit:3], §69.2 [ss:limit:2]: for scaled energies at most
`-s_X` the pair bound holds with rate `c` per unit of scaled length, on tori of scaled side at least
`1000` and on the plane, with the pure point statement. From (4.2) [fmm:corr] at `τ₀ = 1` and
`s = s_X`, with a fixed number of exterior blocks for one block. -/
theorem outer_pairs : ∃ sX c C : ℝ, 1 ≤ sX ∧ 0 < c ∧ 0 < C ∧ ∀ h : ℝ, 0 < h →
    h * Real.sqrt sX ≤ 1 → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
      (∀ u ∈ J, u ≤ -sX) → PlaneLocalized (invDisorder h) (branchSet sg h J) ∧
        ∀ X : Space, X.SideGE (1000 / h) →
          X.PairLe sg h J fun d => ENNReal.ofReal (C * Real.exp (-(c * (h * d)))) := by
  obtain ⟨s₀, H, -⟩ := decay_holds
  obtain ⟨c₁, C₁, hc₁, hC₁, -, H⟩ := H 1 one_pos
  set s : ℝ := max 1 (s₀ 1) with hsdef
  have hs : 1 ≤ s := le_max_left _ _
  have hs0 : 0 < s := one_pos.trans_le hs
  have ht : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs
  have ht2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  set A : ℝ := C₁ * (1 + s) ^ C₁ with hAdef
  have hA : 0 < A := mul_pos hC₁ (Real.rpow_pos_of_pos (by linarith) _)
  set K₀ : ℝ := A * (4 / Real.sqrt s ^ 2) * Real.exp (80 * c₁ * Real.sqrt s) with hK₀
  have hK : 0 < K₀ := by positivity
  refine ⟨s, c₁ * Real.sqrt s / 2, (2 * Real.sqrt s + 2) ^ 4 * K₀, hs, by positivity,
    by positivity, ?_⟩
  intro h hh hhs sg hsg J hJ hJs
  have hM : 0 < invDisorder h := inv_pos.2 (pow_pos hh 2)
  have hB := (measurableSet_branchSet_iff hsg hh J).2 hJ
  have hE : ∀ E ∈ branchSet sg h J, 1 * (h ^ 2 * s) ≤ sg * E - shiftedEdge h := by
    rintro _ ⟨u, hu, rfl⟩
    have h2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have e : sg * branchEnergy sg h u = shiftedEdge h - h ^ 2 * u := by
      rw [branchEnergy, ← mul_assoc, h2, one_mul]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (hJs u hu) (sq_nonneg h)]
  obtain ⟨-, hpair, hloc⟩ := H h s hh (le_max_right _ _) hhs
  refine ⟨stripOuter_localized_mono hloc fun E hEJ => ?_, fun X hX => ?_⟩
  · have h1 := hE E hEJ
    have h2 : sg * E ≤ |E| := by
      rcases hsg with rfl | rfl
      · rw [one_mul]
        exact le_abs_self E
      · rw [neg_one_mul]
        exact neg_le_abs E
    rw [Set.mem_ofPred_eq]
    linarith
  obtain ⟨hpairT, hpairP⟩ := hpair sg hsg _ hB hE
  obtain ⟨hLN, hL1, hL2, hN⟩ := stripOuter_lengths hh ht hhs
  set L : ℕ := ⌈1 / (h * Real.sqrt s)⌉₊ with hLdef
  set N : ℕ := ⌈1 / h⌉₊ with hNdef
  have hunit : scaleLen h 1 = N := by simp [hNdef, scaleLen, formLen]
  have hL0 : 1 ≤ L := Nat.one_le_ceil_iff.2 (by positivity)
  have hNL : (N : ℝ) ≤ 2 * Real.sqrt s * L := by
    refine le_of_mul_le_mul_right ?_ hh
    nlinarith
  have hcount := stripOuter_count hL0 hNL
  -- one pair of exterior blocks, in the scaled window and the scaled distance of the unit blocks
  have hrow : ∀ d d' : ℕ, d ≤ d' + 4 * (10 * N) →
      ENNReal.ofReal (C₁ * (1 + s) ^ C₁ * (L : ℝ) ^ 2 * Real.exp (-c₁ * d' / L)) *
          volume (branchSet sg h J) ≤
        ENNReal.ofReal (K₀ * Real.exp (-(c₁ * Real.sqrt s / 2 * (h * d)))) * volume J := by
    intro d d' hd
    rw [volume_branchSet hsg hh, ← mul_assoc, ← hAdef,
      ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (stripOuter_row hh ht hc₁ hA.le hL1 hL2 hN hd)) le_rfl
  have hfinal : ∀ d : ℕ, (((2 * ((10 * N + 10 * L) / (2 * (10 * L) + 1)) + 1) ^ 4 : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (K₀ * Real.exp (-(c₁ * Real.sqrt s / 2 * (h * d)))) * volume J) ≤
        ENNReal.ofReal ((2 * Real.sqrt s + 2) ^ 4 * K₀ *
          Real.exp (-(c₁ * Real.sqrt s / 2 * (h * d)))) * volume J := by
    intro d
    rw [mul_assoc ((2 * Real.sqrt s + 2) ^ 4)]
    exact stripOuter_total hcount (by positivity) _
  cases X with
  | plane =>
    intro x y
    rw [hunit]
    exact (stripOuter_plane hM hB (Nat.mul_le_mul_left 10 hLN) x y fun a a' hd =>
      (hpairP a a').trans (hrow _ _ hd)).trans (hfinal _)
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hlen : 500 * L ≤ l := by
      have h1 : 1000 / h ≤ (l : ℝ) := hX
      have h2 : (500 * L : ℝ) ≤ 1000 / h := by
        rw [le_div_iff₀ hh]
        have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ (L : ℝ) * h)
        nlinarith
      exact_mod_cast h2.trans h1
    intro x y
    rw [hunit]
    exact (stripOuter_torus hM hB (Nat.mul_le_mul_left 10 hLN) x y fun a a' hd =>
      (hpairT l hlen a a').trans (hrow _ _ hd)).trans (hfinal _)

/-- A pair bound on two disjoint windows is one on their union: "harmless by partition of `J`",
§69.2 [ss:limit:2]. -/
theorem pairLe_union (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {J₁ J₂ : Set ℝ}
    (h₁ : MeasurableSet J₁) (h₂ : MeasurableSet J₂) (hd : Disjoint J₁ J₂) {f : ℕ → ℝ≥0∞}
    (p₁ : X.PairLe sg h J₁ f) (p₂ : X.PairLe sg h J₂ f) : X.PairLe sg h (J₁ ∪ J₂) f := by
  have hM : 0 < invDisorder h := inv_pos.2 (pow_pos hh 2)
  have hB := (measurableSet_branchSet_iff hsg hh J₁).2 h₁
  have hdis : Disjoint (branchSet sg h J₁) (branchSet sg h J₂) :=
    Set.disjoint_image_of_injective (stripOuter_injective hsg hh) hd
  have hU : branchSet sg h (J₁ ∪ J₂) = branchSet sg h J₁ ∪ branchSet sg h J₂ :=
    Set.image_union _ _ _
  cases X with
  | plane =>
    intro x y
    have hm := stripOuter_plane_meas hM hB (pball x (10 * scaleLen h 1))
      (pball y (10 * scaleLen h 1))
    simp only [← stripOuter_planeBlock] at hm
    rw [hU, measure_union hd h₂, mul_add]
    refine (stripOuter_int_union (μ := planeLaw)
      (fun ω e ψ => PlaneState (invDisorder h) ω e ψ) hdis _ hm).le.trans ?_
    exact add_le_add (p₁ x y) (p₂ x y)
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    intro x y
    have hm := torusSum_block_aemeasurable (l := l) hM hB (tball x (10 * scaleLen h 1))
      (tball y (10 * scaleLen h 1)) (g := fun p => ENNReal.ofReal (p.1 * p.2)) (by fun_prop)
    simp only [← stripOuter_torusBlock] at hm
    rw [hU, measure_union hd h₂, mul_add]
    refine (stripOuter_int_union (μ := noiseLaw l)
      (fun V e ψ => TorusState (invDisorder h) V e ψ) hdis _ hm).le.trans ?_
    exact add_le_add (p₁ x y) (p₂ x y)

/-- The pair bound is monotone in the rate function. -/
theorem pairLe_mono (X : Space) {sg h : ℝ} {J : Set ℝ} {f g : ℕ → ℝ≥0∞} (hfg : ∀ d, f d ≤ g d)
    (p : X.PairLe sg h J f) : X.PairLe sg h J g := by
  cases X with
  | plane => exact fun x y => (p x y).trans (mul_le_mul' (hfg _) le_rfl)
  | torus l hl => exact fun x y => (p x y).trans (mul_le_mul' (hfg _) le_rfl)

/-- The simple pure point family on two disjoint windows is one on their union,
§69.2 [ss:limit:2]. -/
theorem planeLocalized_union {M : ℝ} {S₁ S₂ : Set ℝ} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (p₁ : PlaneLocalized M S₁) (p₂ : PlaneLocalized M S₂) :
    PlaneLocalized M (S₁ ∪ S₂) := by
  filter_upwards [p₁, p₂] with ω a b
  exact ⟨a.1.union b.1, fun e he => he.elim (a.2.1 e) (b.2.1 e),
    fun e he => he.elim (a.2.2 e) (b.2.2 e)⟩

end AndersonEdge
