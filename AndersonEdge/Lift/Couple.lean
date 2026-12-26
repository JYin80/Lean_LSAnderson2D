module

public import AndersonEdge.Lift.Map
public import AndersonEdge.Restart.Interp

/-!
# The coupling of the two endpoints

§23.1 [sub:warm-lift-1]: the two endpoint potentials share one normalized sum `w_Q` on each square,
the primed potential has exactly its product law, and the primed past is completed by Gaussian
bridges.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The normalized sum `w_Q = (n/√N_Q)∑_{x ∈ Q}X_x` of §23.1 [sub:warm-lift-1] on the cell `I`,
with `n = δ/h`. -/
def cellW {l : ℕ} [NeZero l] (cg : CellGrid l) (n : ℝ) (X : Site l → ℝ)
    (I : Fin cg.k₁ × Fin cg.k₂) : ℝ :=
  n / Real.sqrt ((Finset.univ.filter fun x => cg.cell x = I).card : ℝ) *
    ∑ x with cg.cell x = I, X x

/-- The primed endpoint `X'` of §23.1 [sub:warm-lift-1]: the sums `w_Q` of the fine field `X`, and
the orthogonal complements of an independent primed field `Y`. -/
def coupleField {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l') (cg' : CellGrid l')
    (n n' : ℝ) (X : Site l → ℝ) (Y : Site l' → ℝ) (b : Site l') : ℝ :=
  Y b + (n' * Real.sqrt ((Finset.univ.filter fun b' => cg'.cell b' = cg'.cell b).card : ℝ))⁻¹ *
    (cellW (liftCells a₀ cg') n X (cg'.cell b) - cellW cg' n' Y (cg'.cell b))

/-! ### The squares and the sums on them -/

/-- A cell of a partition comparable to a side `ℓ` has a site, §23.1 [sub:warm-lift-1]. -/
private lemma couple_card_pos {l : ℕ} [NeZero l] {cg : CellGrid l} {κm κp ℓ : ℝ}
    (hc : cg.Comparable κm κp ℓ) (I : Fin cg.k₁ × Fin cg.k₂) :
    0 < (Finset.univ.filter fun x => cg.cell x = I).card := by
  obtain ⟨a, len, hlen, -, hiff, -⟩ := hc.1 I.1
  obtain ⟨a', len', hlen', -, hiff', -⟩ := hc.2 I.2
  refine Finset.card_pos.2 ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  refine Prod.ext ((hiff a).2 ?_) ((hiff' a').2 ?_)
  · rwa [sub_self, ZMod.val_zero]
  · rwa [sub_self, ZMod.val_zero]

/-- The cell of a site in the lifted partition is the primed cell of its image, §23.1
[sub:warm-lift-1]. -/
private lemma couple_cell {l l' : ℕ} (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (x : Site l) :
    (liftCells a₀ cg').cell x = cg'.cell (fibreSite a₀ x) := by
  simp only [CellGrid.cell, liftCells, fibreSite]

/-- At a representative the grouped field of §22.1 [sub:restart-1] is the sum `w_Q` of its cell. -/
private lemma couple_groupField {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l}
    {n : ℝ} {X : Site l → ℝ} {x : Site l} (hx : o x = x) :
    groupField cg o n X x = cellW cg n X (cg.cell x) := by
  simp only [groupField, hx, ite_true, cellW, cellCard]

/-- The sum `w_Q` is additive in the field. -/
private lemma couple_cellW_add {l : ℕ} [NeZero l] (cg : CellGrid l) (n : ℝ) (X Z : Site l → ℝ)
    (I : Fin cg.k₁ × Fin cg.k₂) : cellW cg n (X + Z) I = cellW cg n X I + cellW cg n Z I := by
  simp only [cellW, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- The sum `w_Q` is homogeneous in the field. -/
private lemma couple_cellW_smul {l : ℕ} [NeZero l] (cg : CellGrid l) (n r : ℝ) (X : Site l → ℝ)
    (I : Fin cg.k₁ × Fin cg.k₂) : cellW cg n (r • X) I = r * cellW cg n X I := by
  simp only [cellW, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The sum `w_Q` of the zero field vanishes. -/
private lemma couple_cellW_zero {l : ℕ} [NeZero l] (cg : CellGrid l) (n : ℝ)
    (I : Fin cg.k₁ × Fin cg.k₂) : cellW cg n 0 I = 0 := by
  simp only [cellW, Pi.zero_apply, Finset.sum_const_zero, mul_zero]

/-- The sum `w_Q` of the field of one site. -/
private lemma couple_cellW_single {l : ℕ} [NeZero l] (cg : CellGrid l) (n : ℝ) (a : Site l)
    (I : Fin cg.k₁ × Fin cg.k₂) :
    cellW cg n (Pi.single a 1) I = if cg.cell a = I then
      n / Real.sqrt ((Finset.univ.filter fun x => cg.cell x = I).card : ℝ) else 0 := by
  rw [cellW, Finset.sum_pi_single']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_ite, mul_one, mul_zero]

/-- A cell of the lifted partition of §23.1 [sub:warm-lift-1] has a fine site. -/
private lemma couple_lift_pos {l l' : ℕ} [NeZero l] {a₀ : ZMod l → ZMod l'} {cg' : CellGrid l'}
    {κm κp ℓ : ℝ} (hc : (liftCells a₀ cg').Comparable κm κp ℓ) (I : Fin cg'.k₁ × Fin cg'.k₂) :
    0 < (Finset.univ.filter fun x => cg'.cell (fibreSite a₀ x) = I).card := by
  obtain ⟨a, len, hlen, -, hiff, -⟩ := hc.1 I.1
  obtain ⟨a', len', hlen', -, hiff', -⟩ := hc.2 I.2
  refine Finset.card_pos.2 ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  exact Prod.ext ((hiff a).2 (by rwa [sub_self, ZMod.val_zero]))
    ((hiff' a').2 (by rwa [sub_self, ZMod.val_zero]))

/-- The sum `w_Q` with the cells of the partition given by any function equal to them. -/
private lemma couple_cellW_congr {l : ℕ} [NeZero l] (cg : CellGrid l)
    (f : Site l → Fin cg.k₁ × Fin cg.k₂) (hf : ∀ x, cg.cell x = f x) (n : ℝ) (X : Site l → ℝ)
    (I : Fin cg.k₁ × Fin cg.k₂) :
    cellW cg n X I = n / Real.sqrt ((Finset.univ.filter fun x => f x = I).card : ℝ) *
      ∑ x with f x = I, X x := by
  rw [← funext hf, cellW]

/-- The fine sum `w_Q` of §23.1 [sub:warm-lift-1] is taken over the sites above the primed cell. -/
private lemma couple_cellW_lift {l l' : ℕ} [NeZero l] (a₀ : ZMod l → ZMod l')
    (cg' : CellGrid l') (n : ℝ) (X : Site l → ℝ) (I : Fin cg'.k₁ × Fin cg'.k₂) :
    cellW (liftCells a₀ cg') n X I =
      n / Real.sqrt ((Finset.univ.filter fun x => cg'.cell (fibreSite a₀ x) = I).card : ℝ) *
        ∑ x with cg'.cell (fibreSite a₀ x) = I, X x := by
  exact couple_cellW_congr (liftCells a₀ cg') (fun x => cg'.cell (fibreSite a₀ x))
    (couple_cell a₀ cg') n X I

/-- `X'` of §23.1 [sub:warm-lift-1] with the fine sum taken over the sites above the primed cell. -/
private lemma couple_field {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (cg' : CellGrid l') (n n' : ℝ) (X : Site l → ℝ) (Y : Site l' → ℝ) (b : Site l') :
    coupleField a₀ cg' n n' X Y b = Y b +
      (n' * Real.sqrt ((Finset.univ.filter fun b' => cg'.cell b' = cg'.cell b).card : ℝ))⁻¹ *
        (n / Real.sqrt
            ((Finset.univ.filter fun x => cg'.cell (fibreSite a₀ x) = cg'.cell b).card : ℝ) *
          (∑ x with cg'.cell (fibreSite a₀ x) = cg'.cell b, X x) -
            cellW cg' n' Y (cg'.cell b)) :=
  congrArg (fun w => Y b +
      (n' * Real.sqrt ((Finset.univ.filter fun b' => cg'.cell b' = cg'.cell b).card : ℝ))⁻¹ *
        (w - cellW cg' n' Y (cg'.cell b)))
    (couple_cellW_lift a₀ cg' n X (cg'.cell b))

/-- The two fields of §23.1 [sub:warm-lift-1] enter `X'` linearly. -/
private lemma couple_clm {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (cg' : CellGrid l') (n n' : ℝ) :
    ∃ T : (Site l → ℝ) × (Site l' → ℝ) →L[ℝ] (Site l' → ℝ),
      ∀ q, T q = coupleField a₀ cg' n n' q.1 q.2 :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := fun q => coupleField a₀ cg' n n' q.1 q.2
      map_add' := fun q r => by
        funext b
        simp only [couple_field, Prod.fst_add, Prod.snd_add, Pi.add_apply, couple_cellW_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c q => by
        funext b
        simp only [couple_field, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          couple_cellW_smul, ← Finset.mul_sum, RingHom.id_apply]
        ring }, fun _ => rfl⟩

/-! ### Laws of linear images of independent Gaussians -/

/-- A linear functional on `ℝ^α` in coordinates. -/
private lemma couple_dual_sum {α : Type*} [Fintype α] [DecidableEq α]
    (L : StrongDual ℝ (α → ℝ)) (z : α → ℝ) : L z = ∑ a, z a * L (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show Pi.single a (z a) = z a • Pi.single a (1 : ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- The characteristic functional of independent centered Gaussian coordinates. -/
private lemma couple_charFun {α : Type*} [Fintype α] [DecidableEq α] (v : α → NNReal)
    (L : StrongDual ℝ (α → ℝ)) :
    charFunDual (Measure.pi fun a => gaussianReal 0 (v a)) L =
      Complex.exp (-(((∑ a, (v a : ℝ) * L (Pi.single a 1) ^ 2 : ℝ) : ℂ) / 2)) := by
  rw [charFunDual_pi]
  have h1 : ∀ a, charFunDual (gaussianReal 0 (v a))
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : α => ℝ) a)) =
        Complex.exp (-((((v a : ℝ) * L (Pi.single a 1) ^ 2 : ℝ) : ℂ) / 2)) := fun a => by
    rw [charFunDual_eq_charFun_map_one, gaussianReal_map_continuousLinearMap, charFun_gaussianReal]
    simp [Real.coe_toNNReal _ (sq_nonneg _), mul_comm]
  simp only [h1]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_div, Finset.sum_neg_distrib]

/-- The characteristic functional of the standard Gaussian draws of all steps. -/
private lemma couple_charFun_draws {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (L : StrongDual ℝ (Fin n → ι → ℝ)) :
    charFunDual (Measure.pi fun _ : Fin n => stdGauss ι) L =
      Complex.exp (-(((∑ m, ∑ i, L (Pi.single m (Pi.single i 1)) ^ 2 : ℝ) : ℂ) / 2)) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  rw [charFunDual_pi]
  have h1 : ∀ m, charFunDual (stdGauss ι)
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ι → ℝ) m)) =
        Complex.exp (-(((∑ i, L (Pi.single m (Pi.single i 1)) ^ 2 : ℝ) : ℂ) / 2)) := fun m => by
    rw [stdGauss, couple_charFun]
    simp
  simp only [h1]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_div, Finset.sum_neg_distrib]

/-- A linear map of two families of independent centered Gaussians has independent centered
Gaussian coordinates if every linear functional keeps the expected variance. -/
private lemma couple_map_prod {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] (v : α → NNReal) (w : β → NNReal)
    (t : γ → NNReal) (T : (α → ℝ) × (β → ℝ) →L[ℝ] (γ → ℝ))
    (hT : ∀ c : γ → ℝ, (∑ a, (v a : ℝ) * (∑ g, T (Pi.single a 1, 0) g * c g) ^ 2) +
      ∑ b, (w b : ℝ) * (∑ g, T (0, Pi.single b 1) g * c g) ^ 2 = ∑ g, (t g : ℝ) * c g ^ 2) :
    ((Measure.pi fun a => gaussianReal 0 (v a)).prod
        (Measure.pi fun b => gaussianReal 0 (w b))).map T =
      Measure.pi fun g => gaussianReal 0 (t g) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : ∀ p, L (T p) = ∑ g, T p g * L (Pi.single g 1) := fun p => couple_dual_sum L (T p)
  rw [charFunDual_map, charFunDual_prod, couple_charFun, couple_charFun, couple_charFun,
    ← Complex.exp_add, ← neg_add, ← add_div, ← Complex.ofReal_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, hL]
  rw [hT fun g => L (Pi.single g 1)]

/-! ### The primed endpoint -/

/-- §23.1 [sub:warm-lift-1]: the two fields have the same sums `w_Q`, so the grouped fields of
(23.4) [eq:G43] agree at corresponding representatives. -/
theorem couple_sum {l l' : ℕ} [NeZero l] [NeZero l'] {h h' δ : ℝ} {a₀ : ZMod l → ZMod l'}
    {cg' : CellGrid l'} {o : Site l → Site l} {o' : Site l' → Site l'} {p : ℕ}
    (hc : CellPair h h' δ a₀ cg' o o' p) (X : Site l → ℝ) (Y : Site l' → ℝ) :
    (∀ I, cellW cg' p (coupleField a₀ cg' (δ / h) p X Y) I =
      cellW (liftCells a₀ cg') (δ / h) X I) ∧
    ∀ x, o x = x → groupField (liftCells a₀ cg') o (δ / h) X x =
      groupField cg' o' p (coupleField a₀ cg' (δ / h) p X Y) (fibreSite a₀ x) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hc.size.1)
  have sums : ∀ I, cellW cg' p (coupleField a₀ cg' (δ / h) p X Y) I =
      cellW (liftCells a₀ cg') (δ / h) X I := by
    intro I
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((Finset.univ.filter fun b => cg'.cell b = I).card : ℝ) :=
      ⟨_, rfl⟩
    have hN0 : 0 < N := by
      rw [hN]
      exact_mod_cast couple_card_pos hc.exact I
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
    have hsq0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
    have hw : cellW cg' p Y I = p / Real.sqrt N * ∑ b with cg'.cell b = I, Y b := by
      rw [cellW, ← hN]
    have hsum : ∑ b with cg'.cell b = I, coupleField a₀ cg' (δ / h) p X Y b =
        ∑ b with cg'.cell b = I, (Y b + (p * Real.sqrt N)⁻¹ *
          (cellW (liftCells a₀ cg') (δ / h) X I - cellW cg' p Y I)) :=
      Finset.sum_congr rfl fun b hb => by
        rw [coupleField, (Finset.mem_filter.1 hb).2, hN]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hN] at hsum
    rw [cellW, ← hN, hsum, hw]
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt N := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := hr ▸ hsq0
    have hNr : N = r ^ 2 := by rw [hr, hsq]
    rw [← hr, hNr]
    field_simp
    ring
  refine ⟨sums, fun x hx => ?_⟩
  have hx' : o' (fibreSite a₀ x) = fibreSite a₀ x := by rw [← hc.rep, hx]
  rw [couple_groupField hx, couple_groupField hx', sums, couple_cell]

/-- The variances of `X'` on one cell add to those of the primed field, §23.1 [sub:warm-lift-1]. -/
private lemma couple_cell_var {β : Type*} (s : Finset β) (c : β → ℝ) {N : ℝ} (hN : N = s.card)
    (h0 : 0 < N) :
    (∑ b ∈ s, c b) ^ 2 / N + ∑ b ∈ s, (c b - (∑ b ∈ s, c b) / N) ^ 2 = ∑ b ∈ s, c b ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ b ∈ s, c b := ⟨_, rfl⟩
  have e : ∑ b ∈ s, (c b - S / N) ^ 2 =
      ((∑ b ∈ s, c b ^ 2) - 2 * (S / N) * (∑ b ∈ s, c b)) + s.card * (S / N) ^ 2 := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [← hS, e, ← hS, ← hN]
  field_simp
  ring

/-- §23.1 [sub:warm-lift-1]: `X'` has precisely its product law, with no condition; the variances
are `h²v` and `(h')²v`. -/
theorem couple_law {l l' : ℕ} [NeZero l] [NeZero l'] {h h' δ v : ℝ} {a₀ : ZMod l → ZMod l'}
    {cg' : CellGrid l'} {o : Site l → Site l} {o' : Site l' → Site l'} {p : ℕ} (hh : 0 < h)
    (hv : 0 ≤ v) (hc : CellPair h h' δ a₀ cg' o o' p) :
    Measurable (fun q : (Site l → ℝ) × (Site l' → ℝ) =>
        coupleField a₀ cg' (δ / h) p q.1 q.2) ∧
      ((fieldLaw fun _ : Site l => h ^ 2 * v).prod (fieldLaw fun _ : Site l' => h' ^ 2 * v)).map
        (fun q => coupleField a₀ cg' (δ / h) p q.1 q.2) =
          fieldLaw fun _ : Site l' => h' ^ 2 * v := by
  obtain ⟨T, hT⟩ := couple_clm a₀ cg' (δ / h) p
  have hfun : (fun q : (Site l → ℝ) × (Site l' → ℝ) => coupleField a₀ cg' (δ / h) p q.1 q.2) =
      T := funext fun q => (hT q).symm
  rw [hfun]
  refine ⟨T.continuous.measurable, ?_⟩
  unfold fieldLaw
  refine couple_map_prod _ _ _ T fun c => ?_
  have hv1 : ((h ^ 2 * v).toNNReal : ℝ) = h ^ 2 * v := Real.coe_toNNReal _ (by positivity)
  have hv2 : ((h' ^ 2 * v).toNNReal : ℝ) = h' ^ 2 * v := Real.coe_toNNReal _ (by positivity)
  simp only [hv1, hv2]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hc.size.1)
  have hnh : h * (δ / h) = h' * p := by rw [mul_div_cancel₀ _ hh.ne', hc.size.2]
  obtain ⟨Q, hQ⟩ : ∃ Q : Site l → Fin cg'.k₁ × Fin cg'.k₂,
      ∀ x, Q x = cg'.cell (fibreSite a₀ x) := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin cg'.k₁ × Fin cg'.k₂ → ℝ,
      ∀ I, N I = ((Finset.univ.filter fun x => Q x = I).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Fin cg'.k₁ × Fin cg'.k₂ → ℝ,
      ∀ I, N' I = ((Finset.univ.filter fun b => cg'.cell b = I).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin cg'.k₁ × Fin cg'.k₂ → ℝ,
      ∀ I, S I = ∑ b with cg'.cell b = I, c b := ⟨_, fun _ => rfl⟩
  have hN0 : ∀ I, 0 < N I := fun I => by
    rw [hN]
    simp only [hQ]
    exact_mod_cast couple_lift_pos hc.fine.cells I
  have hN'0 : ∀ I, 0 < N' I := fun I => by
    rw [hN']
    exact_mod_cast couple_card_pos hc.exact I
  -- the coefficient of a fine site
  have fine : ∀ a : Site l, ∑ b, T (Pi.single a 1, 0) b * c b =
      S (Q a) * ((p * Real.sqrt (N' (Q a)))⁻¹ * (δ / h / Real.sqrt (N (Q a)))) := by
    intro a
    rw [hS, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hT, couple_field, ← hQ, Pi.zero_apply, zero_add, couple_cellW_zero, sub_zero,
      Finset.sum_pi_single', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hN, ← hN']
    by_cases hab : cg'.cell b = Q a
    · rw [ite_eq_left hab, ite_eq_left hab.symm, hab]
      ring
    · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), mul_zero, mul_zero, zero_mul]
  -- the coefficient of a primed site
  have primed : ∀ a : Site l', ∑ b, T (0, Pi.single a 1) b * c b =
      c a - S (cg'.cell a) / N' (cg'.cell a) := by
    intro a
    have e : ∀ b, T (0, Pi.single a 1) b * c b = (Pi.single a 1 : Site l' → ℝ) b * c b -
        if cg'.cell b = cg'.cell a then c b / N' (cg'.cell a) else 0 := fun b => by
      simp only [hT, couple_field, ← hQ, Pi.zero_apply, Finset.sum_const_zero, mul_zero]
      rw [couple_cellW_single cg' (p : ℝ) a (cg'.cell b), ← hN', zero_sub]
      by_cases hab : cg'.cell a = cg'.cell b
      · obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (N' (cg'.cell a)) := ⟨_, rfl⟩
        have hr0 : r ≠ 0 := hr ▸ (Real.sqrt_pos.2 (hN'0 _)).ne'
        have hNr : N' (cg'.cell a) = r ^ 2 := by rw [hr, Real.sq_sqrt (hN'0 _).le]
        rw [ite_eq_left hab, ite_eq_left hab.symm, ← hab, ← hr, hNr]
        field_simp
        ring
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), neg_zero, mul_zero, add_zero, sub_zero]
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, ← Finset.sum_filter,
      ← Finset.sum_div, ← hS]
    refine congrArg (fun r => r - S (cg'.cell a) / N' (cg'.cell a)) ?_
    rw [Finset.sum_eq_single a, Pi.single_eq_same, one_mul]
    · exact fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]
    · exact fun ha => (ha (Finset.mem_univ a)).elim
  simp only [fine, primed]
  rw [← Finset.sum_fiberwise Finset.univ Q, ← Finset.sum_fiberwise Finset.univ cg'.cell
    (fun a => h' ^ 2 * v * (c a - S (cg'.cell a) / N' (cg'.cell a)) ^ 2),
    ← Finset.sum_fiberwise Finset.univ cg'.cell (fun a => h' ^ 2 * v * c a ^ 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e1 : ∑ a with Q a = I, h ^ 2 * v *
      (S (Q a) * ((p * Real.sqrt (N' (Q a)))⁻¹ * (δ / h / Real.sqrt (N (Q a))))) ^ 2 =
        h' ^ 2 * v * (S I ^ 2 / N' I) := by
    have e : ∀ a ∈ Finset.univ.filter (fun a => Q a = I), h ^ 2 * v *
        (S (Q a) * ((p * Real.sqrt (N' (Q a)))⁻¹ * (δ / h / Real.sqrt (N (Q a))))) ^ 2 =
          h ^ 2 * v * (S I * ((p * Real.sqrt (N' I))⁻¹ * (δ / h / Real.sqrt (N I)))) ^ 2 :=
      fun a ha => by rw [(Finset.mem_filter.1 ha).2]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, ← hN]
    have hs1 : Real.sqrt (N I) ^ 2 = N I := Real.sq_sqrt (hN0 I).le
    have hs2 : Real.sqrt (N' I) ^ 2 = N' I := Real.sq_sqrt (hN'0 I).le
    have hn0 := (hN0 I).ne'
    have hn0' := (hN'0 I).ne'
    have hkey : h ^ 2 * (δ / h) ^ 2 = h' ^ 2 * (p : ℝ) ^ 2 := by
      rw [← mul_pow, hnh, mul_pow]
    rw [mul_pow, mul_pow, inv_pow, mul_pow, div_pow (δ / h), hs1, hs2]
    field_simp
    field_simp at hkey
    linear_combination (v * S I ^ 2) * hkey
  have e2 : ∑ a with cg'.cell a = I, h' ^ 2 * v * (c a - S (cg'.cell a) / N' (cg'.cell a)) ^ 2 =
      h' ^ 2 * v * ∑ a with cg'.cell a = I, (c a - S I / N' I) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
  rw [e1, e2, ← mul_add, ← Finset.mul_sum, hS]
  exact congrArg _ (couple_cell_var _ c (hN' I) (hN'0 I))

/-! ### The past of the primed path -/

/-- The bridge map: the draws of the copy, moved by `a_j` times the missing endpoint. -/
private lemma couple_bridge {ι : Type*} [Finite ι] {n : ℕ} (a b : Fin n → ℝ) :
    ∃ T : (ι → ℝ) × (Fin n → ι → ℝ) →L[ℝ] (Fin n → ι → ℝ),
      ∀ p j i, T p j i = p.2 j i + a j * (p.1 i - ∑ m, b m * p.2 m i) := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun p j i => p.2 j i + a j * (p.1 i - ∑ m, b m * p.2 m i)
      map_add' := fun p q => ?_
      map_smul' := fun r p => ?_ }, fun _ _ _ => rfl⟩
  · funext j i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · funext j i
    have e : ∑ m, b m * (r * p.2 m i) = r * ∑ m, b m * p.2 m i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, e]
    ring

/-- The bridge map sends a centered Gaussian endpoint of variance `V = ∑ b_m²` and independent
standard draws to standard draws. -/
private lemma couple_bridge_map {ι : Type*} [Fintype ι] {n : ℕ} (b : Fin n → ℝ)
    {V : ℝ} (hV : 0 < V) (hb : ∑ m, b m ^ 2 = V)
    (T : (ι → ℝ) × (Fin n → ι → ℝ) →L[ℝ] (Fin n → ι → ℝ))
    (hT : ∀ p j i, T p j i = p.2 j i + b j / V * (p.1 i - ∑ m, b m * p.2 m i)) :
    ((Measure.pi fun _ : ι => gaussianReal 0 V.toNNReal).prod
        (Measure.pi fun _ : Fin n => stdGauss ι)).map T =
      Measure.pi fun _ : Fin n => stdGauss ι := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_prod, couple_charFun, couple_charFun_draws,
    couple_charFun_draws, ← Complex.exp_add, ← neg_add, ← add_div, ← Complex.ofReal_add]
  refine congrArg (fun r : ℝ => Complex.exp (-((r : ℂ) / 2))) ?_
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ι → ℝ, ∀ m i, c m i = L (Pi.single m (Pi.single i 1)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ι → ℝ, ∀ i, t i = ∑ j, b j / V * c j i := ⟨_, fun _ => rfl⟩
  have hL : ∀ z : Fin n → ι → ℝ, L z = ∑ m, ∑ i, z m i * c m i := fun z => by
    rw [← L.sum_comp_single]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [couple_dual_sum (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ι → ℝ) m)) (z m)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  have adj : ∀ p, L (T p) =
      (∑ i, p.1 i * t i) + ∑ m, ∑ i, p.2 m i * (c m i - b m * t i) := fun p => by
    obtain ⟨S, hS⟩ : ∃ S : ι → ℝ, ∀ i, S i = ∑ m, b m * p.2 m i := ⟨_, fun _ => rfl⟩
    have A : ∑ m, ∑ i, b m / V * (p.1 i - S i) * c m i = ∑ i, (p.1 i - S i) * t i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have B : ∑ i, S i * t i = ∑ m, ∑ i, p.2 m i * (b m * t i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hS, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    have e : ∑ m, ∑ i, T p m i * c m i =
        (∑ m, ∑ i, p.2 m i * c m i) + ∑ m, ∑ i, b m / V * (p.1 i - S i) * c m i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hT, ← hS, add_mul]
    rw [hL, e, A]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [B]
    ring
  have end_coeff : ∀ i, L (T (Pi.single i 1, 0)) = t i := fun i => by
    rw [adj]
    simp [Pi.single_apply]
  have draw_coeff : ∀ m i, L (T (0, Pi.single m (Pi.single i 1))) = c m i - b m * t i := by
    intro m i
    have e : ∑ m', ∑ i', (Pi.single m (Pi.single i 1) : Fin n → ι → ℝ) m' i' *
        (c m' i' - b m' * t i') = c m i - b m * t i := by
      rw [Finset.sum_eq_single m, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
      · exact fun i' _ hi => by rw [Pi.single_eq_same, Pi.single_eq_of_ne hi, zero_mul]
      · exact fun hi => (hi (Finset.mem_univ i)).elim
      · exact fun m' _ hm => Finset.sum_eq_zero fun i' _ => by
          rw [Pi.single_eq_of_ne hm, Pi.zero_apply, zero_mul]
      · exact fun hm => (hm (Finset.mem_univ m)).elim
    rw [adj]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact e
  have var : ∀ i, V * t i ^ 2 + ∑ m, (c m i - b m * t i) ^ 2 = ∑ m, c m i ^ 2 := fun i => by
    have e1 : ∑ m, c m i * b m = V * t i := by
      rw [ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by field_simp
    have e2 : ∑ m, (c m i - b m * t i) ^ 2 =
        ((∑ m, c m i ^ 2) - 2 * t i * (∑ m, c m i * b m)) + t i ^ 2 * (∑ m, b m ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e2, e1, hb]
    ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, end_coeff, draw_coeff, ← hc, Real.coe_toNNReal V hV.le]
  rw [Finset.sum_comm (f := fun m i => (c m i - b m * t i) ^ 2), ← Finset.sum_add_distrib,
    Finset.sum_comm (f := fun m i => c m i ^ 2)]
  exact Finset.sum_congr rfl fun i _ => var i

/-- The past of the primed path given its endpoint, §23.1 [sub:warm-lift-1]: from the endpoint and
an independent copy of the grid one gets a point of the grid with exactly the grid law and with
this endpoint at the node `k`; it depends measurably on both. -/
theorem couple_path {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ Φ : (ι → ℝ) × GridSpace ι n Ωs → GridSpace ι n Ωs, Measurable Φ ∧
      (∀ x ω i, gridX g γ k (Φ (x, ω)) i = x i) ∧
      ((Measure.pi fun _ : ι => gaussianReal 0
          (γ * (1 - Real.exp (-(gridTime g k)))).toNNReal).prod (gridMeasure P)).map Φ =
        gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  obtain ⟨V, hVdef⟩ : ∃ V, V = γ * (1 - Real.exp (-(gridTime g k))) := ⟨_, rfl⟩
  have htime : 0 < gridTime g k := by
    have : g.time 0 < g.time ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩ :=
      g.strictMono (Fin.lt_def.2 (lt_min hk (le_trans hk hkn)))
    rwa [g.time_zero] at this
  have hV : 0 < V := by
    rw [hVdef]
    have : Real.exp (-(gridTime g k)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact mul_pos hγ (by linarith)
  have hstep : ∀ j : Fin n, 0 ≤ g.stepVar γ j := fun j => by
    have : g.time j.castSucc ≤ g.time j.succ :=
      g.strictMono.monotone (by rw [Fin.le_def]; simp)
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg this)) hγ.le)
  have hsum : ∑ j : Fin n, (if (j : ℕ) < k then g.stepVar γ j else 0) = V := by
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ m, f m = remVar γ (gridTime g m) := ⟨_, fun _ => rfl⟩
    have hnode : ∀ (m : ℕ) (i : Fin (n + 1)), (i : ℕ) = m → g.time i = gridTime g m := by
      intro m i hi
      have := i.isLt
      exact congrArg g.time (Fin.ext (show (i : ℕ) = min m n by omega))
    have e : ∀ j : Fin n, g.stepVar γ j = f j - f (j + 1) := fun j => by
      rw [hf, hf, ← hnode _ j.castSucc (by simp), ← hnode _ j.succ (by simp)]
      rfl
    have hrange : (Finset.range n).filter (fun m => m < k) = Finset.range k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun m => if m < k then f m - f (m + 1) else 0),
      ← Finset.sum_filter, hrange, Finset.sum_range_sub', hf, hf,
      ← hnode 0 0 (by simp), g.time_zero, hVdef]
    simp only [remVar, neg_zero, Real.exp_zero]
    ring
  obtain ⟨b, hb⟩ : ∃ b : Fin n → ℝ,
      ∀ j, b j = if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) else 0 := ⟨_, fun _ => rfl⟩
  have hb2 : ∑ j, b j ^ 2 = V := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb]
    split_ifs
    · exact Real.sq_sqrt (hstep j)
    · exact zero_pow two_ne_zero
  have hX : ∀ (ω : GridSpace ι n Ωs) i, gridX g γ k ω i = ∑ j, b j * ω.2.1 j i := fun ω i => by
    simp only [gridX, hb, ite_mul, zero_mul]
  obtain ⟨T, hT⟩ := couple_bridge (ι := ι) (fun j => b j / V) b
  refine ⟨fun q => (q.2.1, T (q.1, q.2.2.1), q.2.2.2), ?_, fun x ω i => ?_, ?_⟩
  · exact (measurable_fst.comp measurable_snd).prodMk ((T.continuous.measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ m, b m * ω.2.1 m i := ⟨_, rfl⟩
    have e : ∑ j, b j * (b j / V * (x i - S)) = x i - S := by
      have : ∑ j, b j * (b j / V * (x i - S)) = (∑ j, b j ^ 2) * ((x i - S) / V) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hb2, mul_div_cancel₀ _ hV.ne']
    rw [hX]
    simp only [hT, ← hS, mul_add, Finset.sum_add_distrib]
    rw [e, add_sub_cancel]
  · rw [← hVdef]
    unfold gridMeasure
    have hbridge : MeasurePreserving T
        ((Measure.pi fun _ : ι => gaussianReal 0 V.toNNReal).prod
          (Measure.pi fun _ : Fin n => stdGauss ι))
        (Measure.pi fun _ : Fin n => stdGauss ι) :=
      ⟨T.continuous.measurable, couple_bridge_map b hV hb2 T hT⟩
    have : IsProbabilityMeasure (Measure.pi fun _ : ι => gaussianReal 0 V.toNNReal) :=
      inferInstance
    obtain ⟨μx, hμx⟩ : ∃ μ, μ = Measure.pi fun _ : ι => gaussianReal 0 V.toNNReal := ⟨_, rfl⟩
    obtain ⟨μs, hμs⟩ : ∃ μ, μ = Measure.pi P := ⟨_, rfl⟩
    obtain ⟨μd, hμd⟩ : ∃ μ, μ = Measure.pi fun _ : Fin n => stdGauss ι := ⟨_, rfl⟩
    obtain ⟨μf, hμf⟩ : ∃ μ, μ = stdGauss ι := ⟨_, rfl⟩
    rw [← hμx, ← hμd] at hbridge
    rw [← hμx, ← hμs, ← hμd, ← hμf]
    have : IsProbabilityMeasure μx := by rw [hμx]; infer_instance
    have : IsProbabilityMeasure μs := by rw [hμs]; infer_instance
    have : IsProbabilityMeasure μd := by rw [hμd]; infer_instance
    have : IsProbabilityMeasure μf := by rw [hμf]; infer_instance
    have h1 := (measurePreserving_prodAssoc μx μs (μd.prod μf)).symm MeasurableEquiv.prodAssoc
    have h2 := (Measure.measurePreserving_swap (μ := μx) (ν := μs)).prod
      (MeasurePreserving.id (μd.prod μf))
    have h3 := measurePreserving_prodAssoc μs μx (μd.prod μf)
    have h4 := (MeasurePreserving.id μs).prod
      ((measurePreserving_prodAssoc μx μd μf).symm MeasurableEquiv.prodAssoc)
    have h5 := (MeasurePreserving.id μs).prod (hbridge.prod (MeasurePreserving.id μf))
    exact (h5.comp (h4.comp (h3.comp (h2.comp h1)))).map_eq

end AndersonEdge
