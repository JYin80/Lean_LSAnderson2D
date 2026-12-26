module

public import AndersonEdge.Curve.Torus
public import AndersonEdge.Mesh.Cells

/-!
# The curves of two states at different meshes

Radii are divided by the periods, both densities live on the unit torus, and the passage back to
physical radii costs a thin annulus, §69.5 [ss:limit:5].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-! ### The density of the unit torus -/

omit [NeZero n] in
/-- The density of the unit torus at mesh `1/n` is `n² |f|²` at the site of the point. -/
private theorem curve_dens (ψ : Site n → ℂ) (p : ℝ × ℝ) :
    ‖stepFun (n : ℝ)⁻¹ (periodic ψ) p‖ ^ 2 = (n : ℝ) ^ 2 * ‖ψ (siteOf n p)‖ ^ 2 := by
  have e : stepFun (n : ℝ)⁻¹ (periodic ψ) p = ψ (siteOf n p) / (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [stepFun, periodic, siteOf, div_inv_eq_mul, mul_comm]
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, inv_pow,
    div_inv_eq_mul, mul_comm]

/-- A point of the cell of a site has this site. -/
private theorem curve_site_of_mem {x : Site n} {p : ℝ × ℝ} (hp : p ∈ meshCell n x) :
    siteOf n p = x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have key (a : ZMod n) (t : ℝ) (ht : t ∈ Set.Ico ((a.val : ℝ) / n) ((a.val + 1) / n)) :
      ((⌊(n : ℝ) * t⌋ : ℤ) : ZMod n) = a := by
    have h1 : ⌊(n : ℝ) * t⌋ = (a.val : ℤ) := by
      rw [Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn] at ht
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact Prod.ext (key _ _ hp.1) (key _ _ hp.2)

omit [NeZero n] in
/-- The site of a point has period `1` in each coordinate. -/
private theorem curve_site_period (x y : ℝ) :
    siteOf n (x + 1, y) = siteOf n (x, y) ∧ siteOf n (x, y + 1) = siteOf n (x, y) := by
  have key (t : ℝ) : ((⌊(n : ℝ) * (t + 1)⌋ : ℤ) : ZMod n) = ((⌊(n : ℝ) * t⌋ : ℤ) : ZMod n) := by
    rw [mul_add, mul_one, Int.floor_add_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
      add_zero]
  constructor <;> simp only [siteOf, key]

omit [NeZero n] in
/-- A function of the site is Borel on the plane. -/
private theorem curve_site_measurable (F : Site n → ℝ) :
    Measurable fun p : ℝ × ℝ => F (siteOf n p) := by
  have h1 : Measurable fun p : ℝ × ℝ => (⌊(n : ℝ) * p.1⌋, ⌊(n : ℝ) * p.2⌋) :=
    (Int.measurable_floor.comp (measurable_fst.const_mul _)).prodMk
      (Int.measurable_floor.comp (measurable_snd.const_mul _))
  exact (measurable_of_countable fun k : ℤ × ℤ => F ((k.1 : ZMod n), (k.2 : ZMod n))).comp h1

/-- A function of the site is bounded. -/
private theorem curve_site_bound (F : Site n → ℝ) (p : ℝ × ℝ) :
    ‖F (siteOf n p)‖ ≤ ∑ x, ‖F x‖ :=
  Finset.single_le_sum (f := fun x => ‖F x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

/-! ### Integrals of periodic functions over squares -/

/-- A bounded Borel function is integrable on a set of finite area. -/
private theorem curve_integrableOn {D : ℝ × ℝ → ℝ} (hm : Measurable D) {C : ℝ}
    (hC : ∀ p, ‖D p‖ ≤ C) {s : Set (ℝ × ℝ)} (hs : volume s ≠ ⊤) : IntegrableOn D s :=
  Measure.integrableOn_of_bounded hs hm.aestronglyMeasurable (ae_of_all _ hC)

/-- The integral over a rectangle of side `1` of a function with period `1` in each coordinate does
not depend on the rectangle. -/
private theorem curve_period_box {D : ℝ × ℝ → ℝ} (hm : Measurable D) {C : ℝ}
    (hC : ∀ p, ‖D p‖ ≤ C) (h1 : ∀ x y : ℝ, D (x + 1, y) = D (x, y))
    (h2 : ∀ x y : ℝ, D (x, y + 1) = D (x, y)) (a b : ℝ) :
    ∫ p in Set.Ioc a (a + 1) ×ˢ Set.Ioc b (b + 1), D p =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1, D p := by
  have hfin (u v : ℝ) : volume (Set.Ioc u (u + 1) ×ˢ Set.Ioc v (v + 1)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hper {G : ℝ → ℝ} (hG : Function.Periodic G 1) (u : ℝ) :
      ∫ x in Set.Ioc u (u + 1), G x = ∫ x in Set.Ioc (0 : ℝ) 1, G x := by
    have h := hG.intervalIntegral_add_eq u 0
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), zero_add] at h
    exact h
  have hfub (u v : ℝ) : ∫ p in Set.Ioc u (u + 1) ×ˢ Set.Ioc v (v + 1), D p =
      ∫ x in Set.Ioc u (u + 1), ∫ y in Set.Ioc v (v + 1), D (x, y) := by
    have h := curve_integrableOn hm hC (hfin u v)
    rw [Measure.volume_eq_prod] at h ⊢
    exact setIntegral_prod D h
  have h00 := hfub 0 0
  rw [zero_add] at h00
  rw [hfub a b, h00]
  have inner (x : ℝ) : ∫ y in Set.Ioc b (b + 1), D (x, y) = ∫ y in Set.Ioc (0 : ℝ) 1, D (x, y) :=
    hper (fun y => h2 x y) b
  simp only [inner]
  exact hper (fun x => integral_congr_ae (ae_of_all _ fun y => h1 x y)) a

/-- A closed square of side at most `1` lies, up to a null set, in one period. -/
private theorem curve_square_le {D : ℝ × ℝ → ℝ} (hm : Measurable D) {C : ℝ}
    (hC : ∀ p, ‖D p‖ ≤ C) (h0 : ∀ p, 0 ≤ D p) (h1 : ∀ x y : ℝ, D (x + 1, y) = D (x, y))
    (h2 : ∀ x y : ℝ, D (x, y + 1) = D (x, y)) (z : ℝ × ℝ) {s : ℝ} (hs : 2 * s ≤ 1) :
    ∫ p in Metric.closedBall z s, D p ≤ ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, D p := by
  set a : ℝ := z.1 - s with ha
  set b : ℝ := z.2 - s with hb
  have hsub : Metric.closedBall z s ⊆ Set.Icc a (a + 1) ×ˢ Set.Icc b (b + 1) := by
    rw [← Prod.mk.eta (p := z), ← closedBall_prod_same, Real.closedBall_eq_Icc,
      Real.closedBall_eq_Icc]
    exact Set.prod_mono (Set.Icc_subset_Icc le_rfl (by rw [ha]; linarith))
      (Set.Icc_subset_Icc le_rfl (by rw [hb]; linarith))
  have hfin : volume (Set.Icc a (a + 1) ×ˢ Set.Icc b (b + 1)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h3 : ∫ p in Set.Icc a (a + 1) ×ˢ Set.Icc b (b + 1), D p =
      ∫ p in Set.Ioc a (a + 1) ×ˢ Set.Ioc b (b + 1), D p := by
    refine setIntegral_congr_set ?_
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm
  have h4 : ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1, D p =
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, D p := by
    refine setIntegral_congr_set ?_
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ico_ae_eq_Ioc.symm Ico_ae_eq_Ioc.symm
  refine (setIntegral_mono_set (curve_integrableOn hm hC hfin) (ae_of_all _ h0)
    (ae_of_all _ fun _ hp => hsub hp)).trans_eq ?_
  rw [h3, curve_period_box hm hC h1 h2, h4]

/-! ### Integrals over one period -/

/-- The integral over the unit square of a function that is constant on each piece. -/
private theorem curve_sum_pieces {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)} (hS : IsPieces S)
    {D : ℝ × ℝ → ℝ} (v : ι → ℝ) (hv : ∀ i, ∀ p ∈ S i, D p = v i) :
    ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, D p = ∑ i, pieceArea S i * v i := by
  have hfin (i : ι) : volume (S i) ≠ ⊤ := by
    refine measure_ne_top_of_subset (hS.cover ▸ Set.subset_iUnion S i) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint (i : ι) : IntegrableOn D (S i) :=
    (integrableOn_const (C := v i) (hfin i)).congr_fun (fun p hp => (hv i p hp).symm) (hS.meas i)
  rw [← hS.cover, integral_iUnion_fintype hS.meas hS.disj hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (hS.meas i) (hv i), setIntegral_const, smul_eq_mul, measureReal_def,
    pieceArea]

/-- The cells of the mesh of side `n` are pieces of the unit square. -/
private theorem curve_cells (n : ℕ) [NeZero n] : IsPieces (meshCell n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨fun x => measurableSet_Ico.prod measurableSet_Ico, fun x y hxy => ?_, ?_⟩
  · exact Set.disjoint_left.2 fun p hx hy =>
      hxy ((curve_site_of_mem hx).symm.trans (curve_site_of_mem hy))
  · refine Set.Subset.antisymm (Set.iUnion_subset fun x => ?_) fun p hp => ?_
    · have key (a : ZMod n) : Set.Ico ((a.val : ℝ) / n) ((a.val + 1) / n) ⊆ Set.Ico 0 1 :=
        Set.Ico_subset_Ico (by positivity)
          ((div_le_one hn).2 (by exact_mod_cast ZMod.val_lt a))
      exact Set.prod_mono (key _) (key _)
    · have key (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
          ∃ a : ZMod n, t ∈ Set.Ico ((a.val : ℝ) / n) ((a.val + 1) / n) := by
        have h0 : 0 ≤ (n : ℝ) * t := mul_nonneg hn.le ht.1
        have hlt : ⌊(n : ℝ) * t⌋₊ < n := (Nat.floor_lt h0).2 (mul_lt_of_lt_one_right hn ht.2)
        refine ⟨(⌊(n : ℝ) * t⌋₊ : ZMod n), ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn,
          mul_comm t]
        exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
      obtain ⟨a, ha⟩ := key _ hp.1
      obtain ⟨b, hb⟩ := key _ hp.2
      exact Set.mem_iUnion.2 ⟨(a, b), ha, hb⟩

omit [NeZero n] in
/-- The area of a cell is `n⁻²`. -/
private theorem curve_area (x : Site n) : pieceArea (meshCell n) x = (n : ℝ)⁻¹ ^ 2 := by
  have key (a : ℝ) : (a + 1) / n - a / n = (n : ℝ)⁻¹ := by ring
  rw [pieceArea, meshCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_Ico, key, key, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), sq]

/-- The integral of a function of the site over one period. -/
private theorem curve_integral_site (F : Site n → ℝ) :
    ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, F (siteOf n p) = (n : ℝ)⁻¹ ^ 2 * ∑ x, F x := by
  rw [curve_sum_pieces (curve_cells n) F fun x p hp => by rw [curve_site_of_mem hp],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [curve_area]

/-- The mass function at mesh `1/n` as a supremum of integrals of the density of the unit torus. -/
private theorem curve_mass_eq (ψ : Site n → ℂ) (t : ℝ) :
    torusMass (n : ℝ)⁻¹ ψ t = ⨆ z : ℝ × ℝ, ∫ p in Metric.closedBall z (min t (1 / 2)),
      (n : ℝ) ^ 2 * ‖ψ (siteOf n p)‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [torusMass, boxMass, mul_inv_cancel₀ hn, curve_dens]

/-- The integrals over the squares of one half side are bounded over the centres. -/
private theorem curve_mass_bdd (F : Site n → ℝ) (hF : ∀ x, 0 ≤ F x) {s : ℝ} (hs : 2 * s ≤ 1) :
    BddAbove (Set.range fun z : ℝ × ℝ => ∫ p in Metric.closedBall z s, F (siteOf n p)) :=
  ⟨_, Set.forall_mem_range.2 fun z =>
    curve_square_le (curve_site_measurable F) (curve_site_bound F) (fun _ => hF _)
      (fun x y => by rw [(curve_site_period x y).1]) (fun x y => by rw [(curve_site_period x y).2])
      z hs⟩

/-! ### The radii divided by the periods -/

open scoped Pointwise in
/-- The change of variable `x = r y` in the integral over a square. -/
private theorem curve_comp_smul (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (s : ℝ) {r : ℝ} (r0 : 0 < r) :
    ∫ x in Metric.closedBall z s, r ^ 2 * φ (r • x) =
      ∫ x in Metric.closedBall (r • z) (r * s), φ x := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hb : Metric.closedBall (r • z) (r * s) = r • Metric.closedBall z s := by
    rw [smul_closedBall' r0.ne', Real.norm_of_nonneg r0.le]
  have key := Measure.setIntegral_comp_smul_of_pos (volume : Measure (ℝ × ℝ)) φ
    (Metric.closedBall z s) r0
  rw [← hb, Module.finrank_prod, Module.finrank_self] at key
  rw [integral_const_mul, key, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 r0.ne')]

/-- "Radii divided by their periods", §69.5 [ss:limit:5]: the mass function at mesh `h` is the one
of the unit torus, at mesh `1/n`. -/
theorem torusMass_unit {h : ℝ} (hh : 0 < h) (f : Site n → ℂ) (t : ℝ) :
    torusMass h f t = torusMass (n : ℝ)⁻¹ f (t / (n * h)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set r : ℝ := n * h with hr
  have r0 : 0 < r := by positivity
  have hs : min t (r / 2) = r * min (t / r) (1 / 2) := by
    rw [mul_min_of_nonneg _ _ r0.le, mul_div_cancel₀ _ r0.ne', mul_one_div]
  have e : (n : ℝ) * (n : ℝ)⁻¹ / 2 = 1 / 2 := by rw [mul_inv_cancel₀ hn.ne']
  unfold torusMass boxMass
  rw [← hr, e, hs]
  set s := min (t / r) (1 / 2)
  have hsurj : Function.Surjective fun z : ℝ × ℝ => r • z := fun w =>
    ⟨r⁻¹ • w, smul_inv_smul₀ r0.ne' w⟩
  rw [← hsurj.iSup_comp]
  refine iSup_congr fun z => ?_
  have hpt (x : ℝ × ℝ) : ‖stepFun (n : ℝ)⁻¹ (periodic f) x‖ ^ 2 =
      r ^ 2 * ‖stepFun h (periodic f) (r • x)‖ ^ 2 := by
    have e1 : (r • x).1 / h = x.1 / (n : ℝ)⁻¹ := by
      rw [Prod.smul_fst, smul_eq_mul, hr]
      field_simp
    have e2 : (r • x).2 / h = x.2 / (n : ℝ)⁻¹ := by
      rw [Prod.smul_snd, smul_eq_mul, hr]
      field_simp
    unfold stepFun
    rw [e1, e2, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (inv_nonneg.2 hn.le), hr]
    field_simp
  simp only [hpt]
  exact (curve_comp_smul (fun x => ‖stepFun h (periodic f) x‖ ^ 2) z s r0).symm

/-! ### The same half side -/

omit [NeZero n] in
/-- The squared modulus of a coefficient of the embedded vector. -/
private theorem curve_iso_sq {ι : Type*} (S : ι → Set (ℝ × ℝ)) (c : ι → Site n) [NeZero n]
    (f : Site n → ℂ) (i : ι) :
    ‖(meshIso S c).mulVec f i‖ ^ 2 = pieceArea S i * ((n : ℝ) ^ 2 * ‖f (c i)‖ ^ 2) := by
  have e : (meshIso S c).mulVec f i =
      (((n : ℝ) * Real.sqrt (pieceArea S i) : ℝ) : ℂ) * f (c i) := by
    simp only [meshIso, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h0 : 0 ≤ pieceArea S i := ENNReal.toReal_nonneg
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt h0]
  ring

/-- The difference of the squared moduli of two unit vectors, after a phase. -/
private theorem curve_sq_diff_le {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    ∑ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2| ≤ 2 * Real.sqrt (∑ i, ‖u i - θ * v i‖ ^ 2) := by
  have hw (i : ι) : ‖θ * v i‖ = ‖v i‖ := by rw [norm_mul, hθ, one_mul]
  have h1 : ∑ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2| ≤ ∑ i, ‖u i - θ * v i‖ * (‖u i‖ + ‖v i‖) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hn : (0 : ℝ) ≤ ‖u i‖ + ‖v i‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg hn, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hn
    rw [← hw i]
    exact abs_norm_sub_norm_le _ _
  have h2 : ∑ i, (‖u i‖ + ‖v i‖) ^ 2 ≤ 2 ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => add_sq_le).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hu, hv]
    norm_num
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq zero_le_two)

/-- "With a common unit torus these vectors give matching curves", §69.5 [ss:limit:5]: at one
radius of the unit torus the two masses differ by at most twice the embedded distance. -/
theorem unitMass_sub_le {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)} {c : ι → Site n}
    {c' : ι → Site n'} (hS : IsPieces S) (hc : IsRefined n S c) (hc' : IsRefined n' S c')
    {f : Site n → ℂ} {g : Site n' → ℂ} (hf : ∑ x, ‖f x‖ ^ 2 = 1) (hg : ∑ x, ‖g x‖ ^ 2 = 1) {θ : ℂ}
    (hθ : ‖θ‖ = 1) (τ : ℝ) :
    |torusMass (n : ℝ)⁻¹ f τ - torusMass (n' : ℝ)⁻¹ g τ| ≤ 2 * Real.sqrt
      (∑ i, ‖(meshIso S c).mulVec f i - θ * (meshIso S c').mulVec g i‖ ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hn' : (n' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n'
  set s := min τ (1 / 2) with hs
  have hs2 : 2 * s ≤ 1 := by linarith [min_le_right τ (1 / 2)]
  set a : Site n → ℝ := fun x => (n : ℝ) ^ 2 * ‖f x‖ ^ 2 with ha
  set b : Site n' → ℝ := fun x => (n' : ℝ) ^ 2 * ‖g x‖ ^ 2 with hb
  have a0 (x) : 0 ≤ a x := by positivity
  have b0 (x) : 0 ≤ b x := by positivity
  set D : ℝ × ℝ → ℝ := fun p => |a (siteOf n p) - b (siteOf n' p)| with hD
  have hDm : Measurable D :=
    ((curve_site_measurable a).sub (curve_site_measurable b)).norm
  have hDC (p : ℝ × ℝ) : ‖D p‖ ≤ (∑ x, ‖a x‖) + ∑ x, ‖b x‖ := by
    rw [hD, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (curve_site_bound a p) (curve_site_bound b p))
  have hD1 (x y : ℝ) : D (x + 1, y) = D (x, y) := by
    simp only [hD, (curve_site_period (n := n) x y).1, (curve_site_period (n := n') x y).1]
  have hD2 (x y : ℝ) : D (x, y + 1) = D (x, y) := by
    simp only [hD, (curve_site_period (n := n) x y).2, (curve_site_period (n := n') x y).2]
  have hfin (z : ℝ × ℝ) : volume (Metric.closedBall z s) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hia (z : ℝ × ℝ) : IntegrableOn (fun p => a (siteOf n p)) (Metric.closedBall z s) :=
    curve_integrableOn (curve_site_measurable a) (curve_site_bound a) (hfin z)
  have hib (z : ℝ × ℝ) : IntegrableOn (fun p => b (siteOf n' p)) (Metric.closedBall z s) :=
    curve_integrableOn (curve_site_measurable b) (curve_site_bound b) (hfin z)
  set M := ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, D p with hM
  have key (z : ℝ × ℝ) : |(∫ p in Metric.closedBall z s, a (siteOf n p)) -
      ∫ p in Metric.closedBall z s, b (siteOf n' p)| ≤ M := by
    rw [← integral_sub (hia z) (hib z)]
    exact abs_integral_le_integral_abs.trans
      (curve_square_le hDm hDC (fun _ => abs_nonneg _) hD1 hD2 z hs2)
  have hsite (i : ι) (p : ℝ × ℝ) (hp : p ∈ S i) : siteOf n p = c i ∧ siteOf n' p = c' i :=
    ⟨curve_site_of_mem (hc i hp), curve_site_of_mem (hc' i hp)⟩
  set u : ι → ℂ := (meshIso S c).mulVec f with hu
  set v : ι → ℂ := (meshIso S c').mulVec g with hv
  have hu1 : ∑ i, ‖u i‖ ^ 2 = 1 := by
    have h1 := curve_sum_pieces hS (D := fun p => a (siteOf n p)) (fun i => a (c i))
      fun i p hp => by rw [(hsite i p hp).1]
    rw [curve_integral_site a] at h1
    simp only [hu, curve_iso_sq]
    rw [← h1]
    simp only [ha]
    rw [← Finset.mul_sum, hf, mul_one]
    field_simp
  have hv1 : ∑ i, ‖v i‖ ^ 2 = 1 := by
    have h1 := curve_sum_pieces hS (D := fun p => b (siteOf n' p)) (fun i => b (c' i))
      fun i p hp => by rw [(hsite i p hp).2]
    rw [curve_integral_site b] at h1
    simp only [hv, curve_iso_sq]
    rw [← h1]
    simp only [hb]
    rw [← Finset.mul_sum, hg, mul_one]
    field_simp
  have hMsum : M = ∑ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2| := by
    rw [hM, curve_sum_pieces hS (fun i => |a (c i) - b (c' i)|) fun i p hp => by
      simp only [hD, (hsite i p hp).1, (hsite i p hp).2]]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : 0 ≤ pieceArea S i := ENNReal.toReal_nonneg
    rw [hu, hv, curve_iso_sq, curve_iso_sq, ← mul_sub, abs_mul, abs_of_nonneg h0]
  have hMle : M ≤ 2 * Real.sqrt (∑ i, ‖u i - θ * v i‖ ^ 2) :=
    hMsum.trans_le (curve_sq_diff_le hu1 hv1 hθ)
  refine le_trans ?_ hMle
  rw [curve_mass_eq, curve_mass_eq, ← hs]
  have hba := curve_mass_bdd a a0 hs2
  have hbb := curve_mass_bdd b b0 hs2
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun z => ?_
    have h1 := (le_abs_self _).trans (key z)
    have h2 := le_ciSup hbb z
    linarith
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun z => ?_
    have h1 := (neg_le_abs _).trans (key z)
    have h2 := le_ciSup hba z
    linarith

/-! ### The annulus -/

/-- Cauchy-Schwarz for a bounded nonnegative function on a set of finite area. -/
private theorem curve_cs {D : ℝ × ℝ → ℝ} (hm : Measurable D) {C : ℝ} (hC : ∀ p, ‖D p‖ ≤ C)
    (h0 : ∀ p, 0 ≤ D p) {A : Set (ℝ × ℝ)} (hA : volume A ≠ ⊤) :
    ∫ p in A, D p ≤ Real.sqrt (volume.real A) * Real.sqrt (∫ p in A, D p ^ 2) := by
  have : Fact (volume A < ⊤) := ⟨hA.lt_top⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict A)
    Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ)) (g := D) (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ h0) (memLp_const 1)
    (MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC))
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ, ← Real.sqrt_eq_rpow] at h
  exact h

/-- The mass of an annulus of the unit torus by Cauchy-Schwarz and the fourth norm: its area is at
most `4 (τ' - τ)`, §69.5 [ss:limit:5]. -/
theorem unitMass_annulus {g : Site n → ℂ} (hg : ∑ x, ‖g x‖ ^ 2 = 1) {τ τ' : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ τ') (h2 : τ' ≤ 1 / 2) :
    torusMass (n : ℝ)⁻¹ g τ' - torusMass (n : ℝ)⁻¹ g τ ≤
      2 * Real.sqrt ((n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4) * Real.sqrt (τ' - τ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  set a : Site n → ℝ := fun x => (n : ℝ) ^ 2 * ‖g x‖ ^ 2 with ha
  have a0 (x) : 0 ≤ a x := by positivity
  have hτ : τ ≤ 1 / 2 := h1.trans h2
  have e1 : min τ (1 / 2) = τ := min_eq_left hτ
  have e2 : min τ' (1 / 2) = τ' := min_eq_left h2
  rw [curve_mass_eq, curve_mass_eq, e1, e2, sub_le_iff_le_add]
  refine ciSup_le fun z => ?_
  have hG := le_ciSup (curve_mass_bdd a a0 (s := τ) (by linarith)) z
  set B := Metric.closedBall z τ
  set B' := Metric.closedBall z τ'
  have hBB : B ⊆ B' := Metric.closedBall_subset_closedBall h1
  have hfin : volume B' ≠ ⊤ := measure_closedBall_lt_top.ne
  have hint : IntegrableOn (fun p => a (siteOf n p)) B' :=
    curve_integrableOn (curve_site_measurable a) (curve_site_bound a) hfin
  have hsplit : ∫ p in B' \ B, a (siteOf n p) =
      (∫ p in B', a (siteOf n p)) - ∫ p in B, a (siteOf n p) :=
    setIntegral_sdiff measurableSet_closedBall hint hBB
  have hAfin : volume (B' \ B) ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset hfin
  have harea : volume.real (B' \ B) ≤ 4 * (τ' - τ) := by
    have hball (r : ℝ) (hr : 0 ≤ r) :
        volume.real (Metric.closedBall z r) = (2 * r) * (2 * r) := by
      rw [← Prod.mk.eta (p := z), ← closedBall_prod_same, Measure.volume_eq_prod,
        measureReal_prod_prod, Real.volume_real_closedBall hr, Real.volume_real_closedBall hr]
    rw [measureReal_sdiff hBB measurableSet_closedBall hfin, hball τ' (h0.trans h1), hball τ h0]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : τ' + τ ≤ 1) (sub_nonneg.2 h1)]
  have hsqm : Measurable fun p => a (siteOf n p) ^ 2 := (curve_site_measurable a).pow_const 2
  have hsqC (p : ℝ × ℝ) : ‖a (siteOf n p) ^ 2‖ ≤ ∑ x, ‖a x ^ 2‖ :=
    curve_site_bound (fun x => a x ^ 2) p
  have hsq : ∫ p in B' \ B, a (siteOf n p) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4 := by
    have h3 : ∫ p in B' \ B, a (siteOf n p) ^ 2 ≤ ∫ p in B', a (siteOf n p) ^ 2 :=
      setIntegral_mono_set (curve_integrableOn hsqm hsqC hfin) (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ fun _ hp => hp.1)
    have h4 := curve_square_le hsqm hsqC (fun _ => sq_nonneg _)
      (fun x y => by rw [(curve_site_period x y).1]) (fun x y => by rw [(curve_site_period x y).2])
      z (s := τ') (by linarith)
    have h5 := curve_integral_site fun x => a x ^ 2
    have h6 : (n : ℝ)⁻¹ ^ 2 * ∑ x, a x ^ 2 = (n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ha]
      field_simp
    exact h3.trans (h4.trans_eq (h5.trans h6))
  have hcs := curve_cs (curve_site_measurable a) (curve_site_bound a) (fun _ => a0 _) hAfin
  have h4 : Real.sqrt (volume.real (B' \ B)) ≤ 2 * Real.sqrt (τ' - τ) := by
    refine (Real.sqrt_le_sqrt harea).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hA : ∫ p in B' \ B, a (siteOf n p) ≤
      2 * Real.sqrt (τ' - τ) * Real.sqrt ((n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4) :=
    hcs.trans (mul_le_mul h4 (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _) (by positivity))
  rw [hsplit] at hA
  linarith

/-! ### The curves -/

/-- Two half sides of the unit torus for one physical radius. -/
private theorem curve_half_side {r r' t : ℝ} (hr : 0 < r) (hrr : r ≤ r') (ht : 0 ≤ t) :
    min (t / r') (1 / 2) ≤ min (t / r) (1 / 2) ∧
      min (t / r) (1 / 2) - min (t / r') (1 / 2) ≤ (r' - r) / r' := by
  have hr' : 0 < r' := hr.trans_le hrr
  have h1 : t / r' ≤ t / r := div_le_div_of_nonneg_left ht hr hrr
  refine ⟨min_le_min_right _ h1, ?_⟩
  have h0 : 0 ≤ (r' - r) / r' := div_nonneg (by linarith) hr'.le
  rcases le_total (1 / 2) (t / r') with h2 | h2
  · rw [min_eq_right h2, min_eq_right (h2.trans h1), sub_self]; exact h0
  rw [min_eq_left h2]
  rcases le_total (t / r) (1 / 2) with h3 | h3
  · rw [min_eq_left h3]
    have e : t / r - t / r' = t / r * ((r' - r) / r') := by field_simp
    rw [e]
    calc t / r * ((r' - r) / r') ≤ 1 * ((r' - r) / r') := by gcongr; linarith
      _ = _ := one_mul _
  · rw [min_eq_right h3]
    have h4 : r / 2 ≤ t := by rw [le_div_iff₀ hr] at h3; linarith
    have h5 : r / 2 / r' ≤ t / r' := by gcongr
    have e : (r' - r) / r' = 1 - r / r' := by field_simp
    have e2 : r / 2 / r' = r / r' / 2 := by ring
    have h6 : r / r' ≤ 1 := (div_le_one hr').2 hrr
    rw [e]; rw [e2] at h5; linarith

/-- **The curves at two meshes, §69.5 [ss:limit:5].** The distance in `𝒞` of the curves of two unit
vectors is at most twice their embedded distance plus the cost of the dilation, with the fourth norm
of one of them. -/
theorem meshCurve_dist {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)} {c : ι → Site n}
    {c' : ι → Site n'} (hS : IsPieces S) (hc : IsRefined n S c) (hc' : IsRefined n' S c')
    {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {f : Site n → ℂ} {g : Site n' → ℂ}
    (hf : ∑ x, ‖f x‖ ^ 2 = 1) (hg : ∑ x, ‖g x‖ ^ 2 = 1) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    dist (torusCurve h f) (torusCurve h' g) ≤
      2 * Real.sqrt (∑ i, ‖(meshIso S c).mulVec f i - θ * (meshIso S c').mulVec g i‖ ^ 2) +
      2 * Real.sqrt ((n' : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4) *
        Real.sqrt (|n * h - n' * h'| / max (n * h) (n' * h')) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn' : (0 : ℝ) < n' := by exact_mod_cast NeZero.pos n'
  set r : ℝ := n * h with hr
  set r' : ℝ := n' * h' with hr'
  have r0 : 0 < r := by positivity
  have r0' : 0 < r' := by positivity
  rw [curve_dist_le_iff _ _ (by positivity)]
  intro t ht
  rw [torusCurve_fn hh hf ht, torusCurve_fn hh' hg ht, torusMass_unit hh, torusMass_unit hh']
  have hcap : ∀ τ : ℝ, torusMass (n' : ℝ)⁻¹ g τ = torusMass (n' : ℝ)⁻¹ g (min τ (1 / 2)) := by
    intro τ
    rw [curve_mass_eq, curve_mass_eq, min_assoc, min_self]
  have h1 := unitMass_sub_le hS hc hc' hf hg hθ (t / r)
  set F := (n' : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4 with hF
  have hstep : ∀ {τ τ' : ℝ}, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 / 2 →
      |torusMass (n' : ℝ)⁻¹ g τ - torusMass (n' : ℝ)⁻¹ g τ'| ≤
        2 * Real.sqrt F * Real.sqrt (τ' - τ) := by
    intro τ τ' k0 k1 k2
    have k3 := unitMass_annulus hg k0 k1 k2
    have k4 : torusMass (n' : ℝ)⁻¹ g τ ≤ torusMass (n' : ℝ)⁻¹ g τ' :=
      (torusMass_spec (inv_pos.2 hn') hg).2.1 k0 (k0.trans k1) k1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact k3
  have h2 : |torusMass (n' : ℝ)⁻¹ g (t / r) - torusMass (n' : ℝ)⁻¹ g (t / r')| ≤
      2 * Real.sqrt F * Real.sqrt (|r - r'| / max r r') := by
    rw [hcap (t / r), hcap (t / r')]
    rcases le_total r r' with hle | hle
    · obtain ⟨k1, k2⟩ := curve_half_side r0 hle ht
      rw [abs_sub_comm]
      refine (hstep (by positivity) k1 (min_le_right _ _)).trans ?_
      rw [max_eq_right hle, abs_sub_comm r r', abs_of_nonneg (by linarith : 0 ≤ r' - r)]
      gcongr
    · obtain ⟨k1, k2⟩ := curve_half_side r0' hle ht
      refine (hstep (by positivity) k1 (min_le_right _ _)).trans ?_
      rw [max_eq_left hle, abs_of_nonneg (by linarith : 0 ≤ r - r')]
      gcongr
  calc |torusMass (n : ℝ)⁻¹ f (t / r) - torusMass (n' : ℝ)⁻¹ g (t / r')|
      ≤ |torusMass (n : ℝ)⁻¹ f (t / r) - torusMass (n' : ℝ)⁻¹ g (t / r)| +
        |torusMass (n' : ℝ)⁻¹ g (t / r) - torusMass (n' : ℝ)⁻¹ g (t / r')| :=
          abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

end AndersonEdge
