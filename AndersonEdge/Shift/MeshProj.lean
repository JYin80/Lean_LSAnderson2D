module

public import AndersonEdge.Removal.Experiment
public import AndersonEdge.Shift.LateTile

/-!
# Projection of tile densities to a coarser mesh

White noise on the common refinement of two meshes with `q` and `q'` sites per unit gives a standard
Gaussian field on each of them by averages over cells (§8, §61.1). The projected density is the
conditional expectation of a density given the coarse field (§62), written as an integral, so that
it is defined at every coarse field and depends only on the coarse cells that meet the core.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The normalized sums over the cells of side `r` of a square of side `Q r`. -/
def cellAvg (P Q r : ℕ) (g : TileField P) : TileField Q := fun x =>
  (r : ℝ)⁻¹ * ∑ y : Fin P × Fin P, if y.1.val / r = x.1.val ∧ y.2.val / r = x.2.val then g y else 0

/-- The projection to `q'` sites per unit of a function of the field with `q` sites per unit: the
average over the common refinement, with the coarse averages set to `v`. -/
def meshProj (b q q' : ℕ) [NeZero b] [NeZero q'] (F : TileField (b * q) → ℝ≥0∞)
    (v : TileField (b * q')) : ℝ≥0∞ :=
  ∫⁻ g, F (cellAvg (b * (q * q')) (b * q) q' fun y =>
    g y + (v (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q)) -
      cellAvg (b * (q * q')) (b * q') q g
        (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q))) / q)
    ∂tileGauss (b * (q * q'))

/-! ### Gaussian images and cell averages -/

/-- A map of coordinates whose transpose keeps the sum of squares keeps the product standard
Gaussian law (§8). -/
private theorem meshProj_gauss {ι κ : Type*} [Fintype ι] [Fintype κ] {f : (ι → ℝ) → κ → ℝ}
    (hf : Measurable f) (f' : (κ → ℝ) → ι → ℝ)
    (hadj : ∀ g t, ∑ k, f g k * t k = ∑ i, g i * f' t i)
    (hiso : ∀ t, ∑ i, f' t i ^ 2 = ∑ k, t k ^ 2) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map f =
      Measure.pi fun _ : κ => gaussianReal 0 1 := by
  refine (MeasurableEquiv.toLp 2 (κ → ℝ)).map_measurableEquiv_injective
    (Measure.ext_of_charFun (funext fun t => ?_))
  have h : charFun (((Measure.pi fun _ : ι => gaussianReal 0 1).map f).map (WithLp.toLp 2)) t =
      charFun ((Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2))
        (WithLp.toLp 2 (f' t.ofLp)) := by
    rw [Measure.map_map (by fun_prop) hf, charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [show ∑ k, t.ofLp k * f g k = ∑ i, f' t.ofLp i * g i by
      simp only [mul_comm (t.ofLp _), mul_comm (f' t.ofLp _)]
      exact hadj g t.ofLp]
  rw [MeasurableEquiv.coe_toLp, h, charFun_pi, charFun_pi]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
    Complex.ofReal_one, one_mul, zero_sub, ← Complex.exp_sum, Finset.sum_neg_distrib,
    ← Finset.sum_div, ← Complex.ofReal_pow, ← Complex.ofReal_sum, hiso]

/-- Each cell of side `r` has `r ^ 2` sites (§8). -/
private theorem meshProj_sum_cell {P Q r : ℕ} (h : P = Q * r) {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (φ : Fin Q × Fin Q → ℝ) :
    ∑ y, φ (π y) = (r : ℝ) ^ 2 * ∑ x, φ x := by
  subst h
  have e : π = fun y => (y.1.divNat, y.2.divNat) := funext fun y =>
    Prod.ext (Fin.ext (by simp [(hπ y).1])) (Fin.ext (by simp [(hπ y).2]))
  have h1 : ∀ ψ : Fin Q → ℝ, ∑ a : Fin (Q * r), ψ a.divNat = r * ∑ j, ψ j := fun ψ => by
    have hd : ∀ (j : Fin Q) (k : Fin r), (finProdFinEquiv (j, k)).divNat = j := fun j k =>
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k))
    rw [← finProdFinEquiv.sum_comp (fun a => ψ a.divNat), Fintype.sum_prod_type, Finset.mul_sum]
    simp [hd]
  simp only [e, Fintype.sum_prod_type]
  rw [h1 fun j => ∑ a : Fin (Q * r), φ (j, a.divNat)]
  simp_rw [fun j => h1 fun k => φ (j, k)]
  rw [← Finset.mul_sum, sq, mul_assoc]

/-- The cell average as a sum over the fibre of the cell map (§8). -/
private theorem meshProj_avg_eq {P Q r : ℕ} {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (g : TileField P)
    (x : Fin Q × Fin Q) :
    cellAvg P Q r g x = (r : ℝ)⁻¹ * ∑ y, if π y = x then g y else 0 := by
  unfold cellAvg
  refine congrArg _ (Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl)
  rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, (hπ y).1, (hπ y).2]

/-- The transpose of the cell average (§8). -/
private theorem meshProj_adj {P Q r : ℕ} {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (g : TileField P)
    (a : TileField Q) :
    ∑ x, cellAvg P Q r g x * a x = ∑ y, g y * ((r : ℝ)⁻¹ * a (π y)) := by
  have e : ∀ x, cellAvg P Q r g x * a x =
      ∑ y, if π y = x then g y * ((r : ℝ)⁻¹ * a (π y)) else 0 := fun x => by
    rw [meshProj_avg_eq hπ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [h]
      ring
    · simp
  simp only [e]
  rw [Finset.sum_comm]
  simp

/-- The transpose of the cell average keeps the sum of squares (§8). -/
private theorem meshProj_iso {P Q r : ℕ} (h : P = Q * r) {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (hr : r ≠ 0)
    (a : TileField Q) : ∑ y, ((r : ℝ)⁻¹ * a (π y)) ^ 2 = ∑ x, a x ^ 2 := by
  simp only [mul_pow]
  rw [← Finset.mul_sum, meshProj_sum_cell h hπ fun x => a x ^ 2, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 hr)), one_mul]

/-- The cell average of its transpose is the identity (§8). -/
private theorem meshProj_rinv {P Q r : ℕ} (h : P = Q * r) {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (hr : r ≠ 0)
    (a : TileField Q) : cellAvg P Q r (fun y => (r : ℝ)⁻¹ * a (π y)) = a := by
  funext x
  rw [meshProj_avg_eq hπ,
    meshProj_sum_cell h hπ fun x' => if x' = x then (r : ℝ)⁻¹ * a x' else 0, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  field_simp

/-- The cell average is additive (§8). -/
private theorem meshProj_linear (P Q r : ℕ) (g k l : TileField P) :
    cellAvg P Q r (fun y => g y - k y + l y) =
      fun x => cellAvg P Q r g x - cellAvg P Q r k x + cellAvg P Q r l x := by
  funext x
  simp only [cellAvg]
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  split_ifs <;> simp

/-- The cell average is measurable (§8). -/
private theorem meshProj_meas_avg (P Q r : ℕ) : Measurable (cellAvg P Q r) := by
  refine Measurable.of_eval fun x => Measurable.const_mul (Finset.measurable_sum _ fun y _ => ?_) _
  split_ifs <;> fun_prop

/-- The field with the coarse averages set to `v` has the averages `v` (§62). -/
private theorem meshProj_lift_avg {P Q r : ℕ} (h : P = Q * r) {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (hr : r ≠ 0)
    (g : TileField P) (v : TileField Q) :
    cellAvg P Q r (fun y => g y + (v (π y) - cellAvg P Q r g (π y)) / r) = v := by
  have e : (fun y => g y + (v (π y) - cellAvg P Q r g (π y)) / r) =
      fun y => g y - (r : ℝ)⁻¹ * cellAvg P Q r g (π y) + (r : ℝ)⁻¹ * v (π y) := by
    funext y
    ring
  rw [e, meshProj_linear P Q r g (fun y => (r : ℝ)⁻¹ * cellAvg P Q r g (π y))
    (fun y => (r : ℝ)⁻¹ * v (π y)), meshProj_rinv h hπ hr, meshProj_rinv h hπ hr]
  funext x
  ring

/-- The field off the coarse averages and an independent coarse field give white noise on the fine
mesh (§62). -/
private theorem meshProj_lift_gauss {P Q r : ℕ} (h : P = Q * r)
    {π : Fin P × Fin P → Fin Q × Fin Q}
    (hπ : ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r) (hr : r ≠ 0) :
    ((tileGauss P).prod (tileGauss Q)).map
        (fun w y => w.1 y + (w.2 (π y) - cellAvg P Q r w.1 (π y)) / r) = tileGauss P := by
  have hs := measurePreserving_sumPiEquivProdPi
    (X := fun _ : (Fin P × Fin P) ⊕ (Fin Q × Fin Q) => ℝ) fun _ => gaussianReal 0 1
  have mL : Measurable fun (w : TileField P × TileField Q) y =>
      w.1 y + (w.2 (π y) - cellAvg P Q r w.1 (π y)) / r := by
    refine Measurable.of_eval fun y => ?_
    have h1 : Measurable fun w : TileField P × TileField Q => cellAvg P Q r w.1 (π y) :=
      (measurable_pi_apply (π y)).comp ((meshProj_meas_avg P Q r).comp measurable_fst)
    fun_prop
  unfold tileGauss
  rw [← hs.map_eq, Measure.map_map mL hs.measurable]
  refine meshProj_gauss (mL.comp hs.measurable)
    (fun t => Sum.elim (fun y => t y - (r : ℝ)⁻¹ * cellAvg P Q r t (π y)) (cellAvg P Q r t))
    (fun z t => ?_) fun t => ?_
  · set g : TileField P := fun y => z (Sum.inl y)
    set v : TileField Q := fun x => z (Sum.inr x)
    change ∑ y, (g y + (v (π y) - cellAvg P Q r g (π y)) / r) * t y = _
    have h1 := meshProj_adj hπ t v
    have h2 := meshProj_adj hπ t (cellAvg P Q r g)
    have h3 := meshProj_adj hπ g (cellAvg P Q r t)
    have h4 : ∑ x, cellAvg P Q r t x * cellAvg P Q r g x =
        ∑ x, cellAvg P Q r g x * cellAvg P Q r t x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have e1 : ∀ y, (g y + (v (π y) - cellAvg P Q r g (π y)) / r) * t y =
        g y * t y + t y * ((r : ℝ)⁻¹ * v (π y)) -
          t y * ((r : ℝ)⁻¹ * cellAvg P Q r g (π y)) := fun y => by ring
    have e2 : ∀ y, g y * (t y - (r : ℝ)⁻¹ * cellAvg P Q r t (π y)) =
        g y * t y - g y * ((r : ℝ)⁻¹ * cellAvg P Q r t (π y)) := fun y => by ring
    have e3 : ∑ x, v x * cellAvg P Q r t x = ∑ x, cellAvg P Q r t x * v x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    change _ = (∑ y, g y * (t y - (r : ℝ)⁻¹ * cellAvg P Q r t (π y))) +
      ∑ x, v x * cellAvg P Q r t x
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_congr rfl fun y _ => e2 y,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h1, ← h2, ← h3,
      e3, h4]
    ring
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := meshProj_adj hπ t (cellAvg P Q r t)
    have h2 := meshProj_iso h hπ hr (cellAvg P Q r t)
    have h3 : ∑ x, cellAvg P Q r t x * cellAvg P Q r t x = ∑ x, cellAvg P Q r t x ^ 2 :=
      Finset.sum_congr rfl fun x _ => (sq _).symm
    have e : ∀ y, (t y - (r : ℝ)⁻¹ * cellAvg P Q r t (π y)) ^ 2 =
        t y ^ 2 - 2 * (t y * ((r : ℝ)⁻¹ * cellAvg P Q r t (π y))) +
          ((r : ℝ)⁻¹ * cellAvg P Q r t (π y)) ^ 2 := fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← h1, h2, h3]
    ring

/-! ### The coarse cells -/

/-- The coarse cell of a site of the common refinement (§62). -/
private theorem meshProj_coarse (b q q' : ℕ) [NeZero b] [NeZero q']
    (y : Fin (b * (q * q')) × Fin (b * (q * q'))) :
    (Fin.ofNat (b * q') (y.1.val / q)).val = y.1.val / q ∧
      (Fin.ofNat (b * q') (y.2.val / q)).val = y.2.val / q := by
  have h : ∀ a : Fin (b * (q * q')), a.val / q < b * q' := fun a =>
    Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by ring))
  rw [Fin.val_ofNat, Fin.val_ofNat]
  exact ⟨Nat.mod_eq_of_lt (h _), Nat.mod_eq_of_lt (h _)⟩

/-- The projected function is measurable (§62). -/
private theorem meshProj_meas (b q q' : ℕ) [NeZero b] [NeZero q']
    {F : TileField (b * q) → ℝ≥0∞} (hF : Measurable F) : Measurable (meshProj b q q' F) := by
  have : IsProbabilityMeasure (tileGauss (b * (q * q'))) := by
    unfold tileGauss
    infer_instance
  unfold meshProj
  refine Measurable.lintegral_prod_right'
    (f := fun w : TileField (b * q') × TileField (b * (q * q')) =>
      F (cellAvg (b * (q * q')) (b * q) q' fun y =>
        w.2 y + (w.1 (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q)) -
          cellAvg (b * (q * q')) (b * q') q w.2
            (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q))) / q))
    (hF.comp ((meshProj_meas_avg _ _ _).comp (Measurable.of_eval fun y => ?_)))
  have h1 : Measurable fun w : TileField (b * q') × TileField (b * (q * q')) =>
      cellAvg (b * (q * q')) (b * q') q w.2
        (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q)) :=
    (measurable_pi_apply _).comp ((meshProj_meas_avg _ _ _).comp measurable_snd)
  fun_prop

/-- The centre of a tile is the site of index `b / 2 * q` in each direction (§44.2). -/
private theorem meshProj_ctr (b q : ℕ) [NeZero b] [NeZero q] :
    (tileCtr b q).1.val = b / 2 * q ∧ (tileCtr b q).2.val = b / 2 * q := by
  have h : b / 2 * q < b * q :=
    Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two)
      (Nat.pos_of_neZero q)
  exact ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩

/-- One coordinate of the statement of §61.1 on the cores: a coarse cell that meets the square of
radius `8 q` about the centre is within `9 q'` of the coarse centre. -/
private theorem meshProj_reach_coord {c q q' r z y : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hr : r ≤ 8 * q) (hz : |(z : ℤ) - (c * q : ℕ)| ≤ (r : ℤ)) (hy : y / q' = z) :
    |((y / q : ℕ) : ℤ) - (c * q' : ℕ)| ≤ ((9 * q' : ℕ) : ℤ) := by
  rw [abs_le] at hz ⊢
  have h1 : c * q ≤ z + 8 * q := by omega
  have h2 : z ≤ c * q + 8 * q := by omega
  have h3 : q' * z ≤ y := hy ▸ Nat.mul_div_le y q'
  have h4 : y < q' * (z + 1) := hy ▸ Nat.lt_mul_div_succ y hq'
  have h5 : (c - 8) * q' ≤ y / q := by
    rw [Nat.le_div_iff_mul_le hq]
    have h6 : (c - 8) * q ≤ z := by
      rw [Nat.sub_mul]
      omega
    calc (c - 8) * q' * q = q' * ((c - 8) * q) := by ring
      _ ≤ q' * z := Nat.mul_le_mul_left _ h6
      _ ≤ y := h3
  have h7 : y / q < c * q' + 9 * q' + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have h8 : q' ≤ q' * q := Nat.le_mul_of_pos_right q' hq
    calc y < q' * (z + 1) := h4
      _ ≤ q' * (c * q + 8 * q + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = c * q' * q + 8 * (q' * q) + q' := by ring
      _ ≤ c * q' * q + 9 * (q' * q) + q := by omega
      _ = (c * q' + 9 * q' + 1) * q := by ring
  rw [Nat.sub_mul] at h5
  omega

/-- The coarse cells that meet the square of radius `r ≤ 8 q` lie in the coarse square of radius
`9 q'` (§61.1). -/
private theorem meshProj_reach {b q q' r : ℕ} [NeZero b] [NeZero q] [NeZero q'] (hr : r ≤ 8 * q)
    {z : Fin (b * q) × Fin (b * q)} (hz : z ∈ tileSquare b q r)
    {y : Fin (b * (q * q')) × Fin (b * (q * q'))}
    (hy : y.1.val / q' = z.1.val ∧ y.2.val / q' = z.2.val) :
    (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q)) ∈
      tileSquare b q' (9 * q') := by
  have hc := meshProj_ctr b q
  have hc' := meshProj_ctr b q'
  have hb := meshProj_coarse b q q' y
  have hz1 := hz.1
  have hz2 := hz.2
  rw [hc.1] at hz1
  rw [hc.2] at hz2
  refine ⟨?_, ?_⟩
  · rw [hb.1, hc'.1]
    exact meshProj_reach_coord (Nat.pos_of_neZero q) (Nat.pos_of_neZero q') hr hz1 hy.1
  · rw [hb.2, hc'.2]
    exact meshProj_reach_coord (Nat.pos_of_neZero q) (Nat.pos_of_neZero q') hr hz2 hy.2

/-! ### A second alternative and a larger core -/

/-- The squares about the centre increase with the radius (§44.2). -/
private theorem meshProj_square_mono {b q r r' : ℕ} [NeZero b] [NeZero q] (h : r ≤ r') :
    tileSquare b q r ⊆ tileSquare b q r' := fun _ hi =>
  ⟨hi.1.trans (by exact_mod_cast h), hi.2.trans (by exact_mod_cast h)⟩

/-- The chart integer `n₀` of §44.2 reads neither the second alternative nor the core radius. -/
private theorem meshProj_chartN (s : TileScale) (p' σ' Λ' : ℝ) (rc : ℕ) :
    (s.withLate p' σ' Λ' rc).chartN = s.chartN := by
  simp only [TileScale.chartN, TileScale.chartK, TileScale.withLate]

/-- The fine regime of §44.2 reads neither the second alternative nor the core radius. -/
private theorem meshProj_isFine (s : TileScale) (p' σ' Λ' : ℝ) (rc : ℕ) :
    (s.withLate p' σ' Λ' rc).IsFine ↔ s.IsFine := by
  simp only [TileScale.IsFine, TileScale.chartN, TileScale.chartK, TileScale.withLate]

/-- The exterior condition (29.9) [eq:P34] reads neither the second alternative nor the core
radius. -/
private theorem meshProj_exteriorOK {b q : ℕ} [NeZero b] [NeZero q] (t : Tile b q) (s : TileScale)
    (L₁ Lc : TileField (b * q) → ℝ≥0∞) (p' σ' Λ' : ℝ) (rc : ℕ) (ℓ : t.Lab)
    (x : TileField (b * q)) :
    (t.withLate L₁ Lc).ExteriorOK (s.withLate p' σ' Λ' rc) ℓ x ↔ t.ExteriorOK s ℓ x := by
  unfold Tile.ExteriorOK squareSchur squarePencil
  rw [meshProj_chartN]
  simp only [TileScale.withLate, Tile.withLate]

/-- The law of labels and field on presence does not read the second alternative (§63.1). -/
private theorem meshProj_present {b q : ℕ} (t : Tile b q) (L₁ Lc : TileField (b * q) → ℝ≥0∞) :
    (t.withLate L₁ Lc).present = t.present := by
  obtain ⟨Lab, prior, dens, chg, shiftDens, lateIn, lateOut⟩ := t
  dsimp only [Tile.present, Tile.withLate]

/-- A tile law stays one when the second alternative is replaced by densities of mass one and the
core is enlarged, §64.2 [ss:recursion:2]. -/
private theorem meshProj_isTileLaw {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q} {s : TileScale}
    (h : t.IsTileLaw s) {L₁ Lc : TileField (b * q) → ℝ≥0∞} {p' Λ' : ℝ} {rc : ℕ} (hp' : 0 ≤ p')
    (hΛ : 0 ≤ Λ') (hsm : s.p * s.Λ + p' * Λ' ≤ 1 / 2) (hrc : s.rc ≤ rc)
    (hroom : rc + 1 ≤ b / 2 * q ∧ b / 2 * q + rc + 2 ≤ b * q)
    (hm : Measurable L₁ ∧ Measurable Lc)
    (hsup : ∀ x, L₁ x ≤ ENNReal.ofReal Λ' ∧ Lc x ≤ ENNReal.ofReal Λ')
    (hmass : ∫⁻ x, L₁ x ∂tileGauss (b * q) = 1 ∧ ∫⁻ x, Lc x ∂tileGauss (b * q) = 1)
    (hcore : ∀ x x', (∀ i ∈ tileSquare b q rc, x i = x' i) → L₁ x = L₁ x' ∧ Lc x = Lc x') :
    (t.withLate L₁ Lc).IsTileLaw (s.withLate p' p' Λ' rc) := by
  have hsq : tileSquare b q s.rc ⊆ tileSquare b q rc := meshProj_square_mono hrc
  have hpr := meshProj_present t L₁ Lc
  exact
    { M_pos := h.M_pos
      p_pos := h.p_pos
      late_nonneg := ⟨hp', hp'⟩
      dens_nonneg := ⟨h.dens_nonneg.1, hΛ⟩
      small := hsm
      room := hroom
      chart_core := by
        rw [meshProj_chartN]
        exact h.chart_core.trans hrc
      prior := h.prior
      meas_dens := h.meas_dens
      sup_dens := h.sup_dens
      mass := by
        rw [hpr]
        exact h.mass
      core_dens := fun ℓ x x' hx => h.core_dens ℓ x x' fun i hi => hx i (hsq hi)
      meas_chg := h.meas_chg
      meas_shift := h.meas_shift
      sup_shift := h.sup_shift
      core_shift := fun y hy x x' hx => h.core_shift y hy x x' fun i hi => hx i (hsq hi)
      shift_law := fun y hy => by
        rw [hpr]
        exact h.shift_law y hy
      literal := fun hf => h.literal (mt (meshProj_isFine s p' p' Λ' rc).2 hf)
      moves := fun hf => by
        rw [meshProj_chartN]
        exact h.moves ((meshProj_isFine s p' p' Λ' rc).1 hf)
      exterior := fun hf => by
        have e : {w : t.Lab × TileField (b * q) |
              ¬ (t.withLate L₁ Lc).ExteriorOK (s.withLate p' p' Λ' rc) w.1 w.2} =
            {w | ¬ t.ExteriorOK s w.1 w.2} := by
          ext w
          simp only [Set.mem_ofPred_eq, meshProj_exteriorOK]
        rw [hpr]
        exact (congrArg t.present e).trans_le (h.exterior ((meshProj_isFine s p' p' Λ' rc).1 hf))
      meas_late := hm
      sup_late := hsup
      mass_late := hmass
      core_late := hcore }

/-- The incident average (44.2) [eq:A3] does not read the second alternative, and a larger core
admits fewer exteriors. -/
private theorem meshProj_incident {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q} {s : TileScale}
    {χ : ℝ → ℝ} {A τ ξ ε θ δ : ℝ} {n : ℕ} (L₁ Lc : TileField (b * q) → ℝ≥0∞) (p' σ' Λ' : ℝ)
    {rc : ℕ} (hrc : s.rc ≤ rc) (h : LocalIncident χ s A τ ξ ε θ δ t n) :
    LocalIncident χ (s.withLate p' σ' Λ' rc) A τ ξ ε θ δ (t.withLate L₁ Lc) n := by
  intro r hr Z g hZ
  have hsq : tileSquare b q s.rc ⊆ tileSquare b q (s.withLate p' σ' Λ' rc).rc :=
    meshProj_square_mono hrc
  have hZ' : IsExterior s Z g :=
    ⟨hZ.symm, fun i hi j => hZ.core i (hsq hi) j, fun i hi => hZ.source i (hsq hi), hZ.passive⟩
  have e := h r hr Z g hZ'
  obtain ⟨Lab, prior, dens, chg, shiftDens, lateIn, lateOut⟩ := t
  obtain ⟨M, E, v, p, Λ, R, a₀, Bch, CΘ, q', τ', K', r'⟩ := s
  dsimp only [localG, Tile.present, TileScale.withLate, Tile.withLate] at e ⊢
  exact e

section

variable {b q q' : ℕ} [NeZero b] [NeZero q] [NeZero q']

/-- The averages over cells of white noise are standard Gaussian fields. -/
theorem cellAvg_gauss (P Q r : ℕ) [NeZero r] (h : P = Q * r) :
    (tileGauss P).map (cellAvg P Q r) = tileGauss Q := by
  obtain ⟨π, hπ⟩ : ∃ π : Fin P × Fin P → Fin Q × Fin Q,
      ∀ y, (π y).1.val = y.1.val / r ∧ (π y).2.val = y.2.val / r := by
    subst h
    exact ⟨fun y => (y.1.divNat, y.2.divNat), fun y => ⟨Fin.coe_divNat _, Fin.coe_divNat _⟩⟩
  unfold tileGauss
  exact meshProj_gauss (meshProj_meas_avg P Q r) (fun a y => (r : ℝ)⁻¹ * a (π y))
    (meshProj_adj hπ) (meshProj_iso h hπ (NeZero.ne r))

/-- The projected function is the density of the coarse field when the fine field has density `F`
(§62): the flags keep their probabilities. -/
theorem meshProj_spec {F : TileField (b * q) → ℝ≥0∞} (hF : Measurable F) :
    ((tileGauss (b * (q * q'))).withDensity
        fun g => F (cellAvg (b * (q * q')) (b * q) q' g)).map
      (cellAvg (b * (q * q')) (b * q') q) = (tileGauss (b * q')).withDensity (meshProj b q q' F) :=
  by
  have hP : b * (q * q') = b * q' * q := by ring
  have hπ := meshProj_coarse b q q'
  have mT := meshProj_meas_avg (b * (q * q')) (b * q') q
  have mF : Measurable fun g => F (cellAvg (b * (q * q')) (b * q) q' g) :=
    hF.comp (meshProj_meas_avg (b * (q * q')) (b * q) q')
  have h1 : IsProbabilityMeasure (tileGauss (b * (q * q'))) := by
    unfold tileGauss
    infer_instance
  have h2 : IsProbabilityMeasure (tileGauss (b * q')) := by
    unfold tileGauss
    infer_instance
  have hL := meshProj_lift_gauss hP
    (π := fun y => (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q))) hπ
    (NeZero.ne q)
  have mL : Measurable fun (w : TileField (b * (q * q')) × TileField (b * q')) y =>
      w.1 y + (w.2 (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q)) -
        cellAvg (b * (q * q')) (b * q') q w.1
          (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q))) / q := by
    refine Measurable.of_eval fun y => ?_
    have h3 : Measurable fun w : TileField (b * (q * q')) × TileField (b * q') =>
        cellAvg (b * (q * q')) (b * q') q w.1
          (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q)) :=
      (measurable_pi_apply _).comp (mT.comp measurable_fst)
    fun_prop
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have mG : Measurable fun g => F (cellAvg (b * (q * q')) (b * q) q' g) *
      φ (cellAvg (b * (q * q')) (b * q') q g) := mF.mul (hφ.comp mT)
  rw [lintegral_map hφ mT, lintegral_withDensity_eq_lintegral_mul _ mF
      (g := fun g => φ (cellAvg (b * (q * q')) (b * q') q g)) (hφ.comp mT),
    lintegral_withDensity_eq_lintegral_mul _ (meshProj_meas b q q' hF) hφ]
  simp only [Pi.mul_apply]
  conv_lhs => rw [← hL]
  rw [lintegral_map mG mL]
  refine (lintegral_prod_symm' _ (mG.comp mL)).trans ?_
  refine lintegral_congr fun v => ?_
  simp only [Function.comp_apply, meshProj_lift_avg hP
    (π := fun y => (Fin.ofNat (b * q') (y.1.val / q), Fin.ofNat (b * q') (y.2.val / q))) hπ
    (NeZero.ne q)]
  rw [lintegral_mul_const]
  · simp only [meshProj]
  · exact mF.comp (mL.comp (measurable_id.prodMk measurable_const))

/-- Measurability, mass and upper bound of the projected function. -/
theorem meshProj_bounds {F : TileField (b * q) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (meshProj b q q' F) ∧
      ∫⁻ v, meshProj b q q' F v ∂tileGauss (b * q') = ∫⁻ x, F x ∂tileGauss (b * q) ∧
      ∀ Λ : ℝ≥0∞, (∀ x, F x ≤ Λ) → ∀ v, meshProj b q q' F v ≤ Λ := by
  refine ⟨meshProj_meas b q q' hF, ?_, fun Λ hΛ v => ?_⟩
  · have hP : b * (q * q') = b * q * q' := by ring
    have h1 := congrArg (fun m : Measure (TileField (b * q')) => m Set.univ)
      (meshProj_spec (q' := q') hF)
    simp only [Measure.map_apply (meshProj_meas_avg _ _ _) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [← h1, ← cellAvg_gauss (b * (q * q')) (b * q) q' hP,
      lintegral_map hF (meshProj_meas_avg _ _ _)]
  · have : IsProbabilityMeasure (tileGauss (b * (q * q'))) := by
      unfold tileGauss
      infer_instance
    exact (lintegral_mono fun g => hΛ _).trans (by simp)

/-- A function of the core of radius `8` units projects to a function of the core of radius `9`
units (§61.1). -/
theorem meshProj_core {F : TileField (b * q) → ℝ≥0∞} {r : ℕ} (hr : r ≤ 8 * q)
    (hF : ∀ x x', (∀ i ∈ tileSquare b q r, x i = x' i) → F x = F x') (v v' : TileField (b * q'))
    (h : ∀ i ∈ tileSquare b q' (9 * q'), v i = v' i) :
    meshProj b q q' F v = meshProj b q q' F v' := by
  refine lintegral_congr fun g => hF _ _ fun z hz => ?_
  unfold cellAvg
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  split_ifs with hy
  · dsimp only
    rw [h _ (meshProj_reach hr hz hy)]
  · rfl

end

/-- The tile law of a level `t` on the coarse mesh with the projected densities of a pure tile law
of the fine mesh as second alternative: (64.2) [disp:recursion:2], (66.4) [disp:growing:4]. -/
def Tile.mixed {q q' : ℕ} [NeZero q'] (t' : Tile 100 q') (t : Tile 100 q) (ν : Measure ℝ) :
    Tile 100 q' := t'.withLate (meshProj 100 q q' t.F₁) (meshProj 100 q q' (t.Fc ν))

/-- The parameters of the mixed law: the second alternative has the probability, the strength and
the density bound of the fine law, and the core has radius `9` units. -/
def TileScale.mixed (s' s : TileScale) (q' : ℕ) : TileScale := s'.withLate s.p s.p s.Λ (9 * q')

/-- The mixed law (64.2) [disp:recursion:2], (66.4) [disp:growing:4] is a tile law. -/
theorem mixed_isTileLaw {q q' : ℕ} [NeZero q] [NeZero q'] {s s' : TileScale} {t : Tile 100 q}
    {t' : Tile 100 q'} {ν : Measure ℝ} (h : t.IsTileLaw s) (h' : t'.IsTileLaw s')
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hr : s.rc ≤ 8 * q)
    (hr' : s'.rc ≤ 9 * q') (hs : s'.p * s'.Λ + s.p * s.Λ ≤ 1 / 2) :
    (t'.mixed t ν).IsTileLaw (s'.mixed s q') := by
  have hγ : IsProbabilityMeasure (tileGauss (100 * q)) := by
    unfold tileGauss
    infer_instance
  have hpr := h.prior
  have mF : Measurable t.F₁ := Measurable.lintegral_prod_left' h.meas_dens
  have mc : Measurable (t.Fc ν) := Measurable.lintegral_prod_left'
    (f := fun w : ℝ × TileField (100 * q) => t.shiftDens w.1 w.2) h.meas_shift
  have bF : ∀ x, t.F₁ x ≤ ENNReal.ofReal s.Λ := fun x =>
    (lintegral_mono fun ℓ => h.sup_dens (ℓ, x)).trans (by simp)
  have bc : ∀ x, t.Fc ν x ≤ ENNReal.ofReal s.Λ := Tile.Fc_le h hν hR
  have m1 : ∫⁻ x, t.F₁ x ∂tileGauss (100 * q) = 1 := by
    rw [← h.mass, Tile.present, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod_symm' _ h.meas_dens]
    simp only [Tile.F₁]
  have m2 : ∫⁻ x, t.Fc ν x ∂tileGauss (100 * q) = 1 := by
    have h1 : ∀ᵐ y ∂ν, ∫⁻ x, t.shiftDens y x ∂tileGauss (100 * q) = 1 := hR.mono fun y hy => by
      have mg : Measurable fun w : t.Lab × TileField (100 * q) => t.chg w.1 y w.2 :=
        h.meas_chg.comp (measurable_id.prodMk measurable_const)
      have h2 := congrArg (fun m : Measure (TileField (100 * q)) => m Set.univ) (h.shift_law y hy)
      simp only [Measure.map_apply mg MeasurableSet.univ, Set.preimage_univ, h.mass,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
      exact h2.symm
    have m3 : Measurable (Function.uncurry fun (x : TileField (100 * q)) y => t.shiftDens y x) :=
      h.meas_shift.comp measurable_swap
    simp only [Tile.Fc]
    rw [lintegral_lintegral_swap m3.aemeasurable, lintegral_congr_ae h1, lintegral_one,
      measure_univ]
  have core : ∀ x x', (∀ i ∈ tileSquare 100 q s.rc, x i = x' i) →
      t.F₁ x = t.F₁ x' ∧ t.Fc ν x = t.Fc ν x' := fun x x' hx =>
    ⟨lintegral_congr fun ℓ => h.core_dens ℓ x x' hx,
      lintegral_congr_ae (hR.mono fun y hy => h.core_shift y hy x x' hx)⟩
  have B1 := meshProj_bounds (b := 100) (q := q) (q' := q') mF
  have Bc := meshProj_bounds (b := 100) (q := q) (q' := q') mc
  have hroom : 9 * q' + 1 ≤ 100 / 2 * q' ∧ 100 / 2 * q' + 9 * q' + 2 ≤ 100 * q' := by
    have := Nat.pos_of_neZero q'
    rw [show 100 / 2 = 50 by norm_num]
    omega
  unfold Tile.mixed TileScale.mixed
  exact meshProj_isTileLaw h' h.p_pos.le h.dens_nonneg.1 hs hr' hroom ⟨B1.1, Bc.1⟩
    (fun x => ⟨B1.2.2 _ bF x, Bc.2.2 _ bc x⟩) ⟨B1.2.1.trans m1, Bc.2.1.trans m2⟩
    fun x x' hx => ⟨meshProj_core hr (fun y y' hy => (core y y' hy).1) x x' hx,
      meshProj_core hr (fun y y' hy => (core y y' hy).2) x x' hx⟩

/-- The incident average of the marked alternative of the mixed law is that of the pure law of the
same level: it does not contain the second alternative, and a larger core admits fewer
exteriors. -/
theorem mixed_incident {χ : ℝ → ℝ} {q q' : ℕ} [NeZero q] [NeZero q'] {s s' : TileScale}
    {t : Tile 100 q} {t' : Tile 100 q'} {ν : Measure ℝ} {A τ ξ ε θ δ : ℝ} {n : ℕ}
    (hr' : s'.rc ≤ 9 * q') (h : LocalIncident χ s' A τ ξ ε θ δ t' n) :
    LocalIncident χ (s'.mixed s q') A τ ξ ε θ δ (t'.mixed t ν) n := by
  unfold Tile.mixed TileScale.mixed
  exact meshProj_incident _ _ _ _ _ hr' h

end AndersonEdge
