module

public import AndersonEdge.Common.State
public import Anderson2D.Return.JointSteps
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The Gaussian section in the cells

§25.5 [sub:common-path-5]: the increment of the native potential between the times `θt` and `t`,
its constant part on small cells, and the passage from a bound on every section to a joint bound.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The potential with the coordinates `a` in the orthonormal basis `1_Q/|Q|^{1/2}` of the cell
constants, §25.5 [sub:common-path-5]: the cells are the fibres of `cell` over `some i`, and
the potential is zero on the other sites. -/
def cellField {ι : Type} (cell : Site l → Option ι) (a : ι → ℝ) (x : Site l) : ℝ :=
  match cell x with
  | none => 0
  | some i => a i / Real.sqrt (Nat.card {y // cell y = some i})

/-- The coordinates of a potential in the basis of the cell constants. -/
def cellCoef {ι : Type} [DecidableEq ι] (cell : Site l → Option ι) (Z : Site l → ℝ) (i : ι) : ℝ :=
  (∑ x, if cell x = some i then Z x else 0) / Real.sqrt (Nat.card {y // cell y = some i})

/-! ### The basis of the cell constants -/

/-- The pairing of a combination of cell constants with a potential, §25.5
[sub:common-path-5]. -/
private theorem cellGauss_pair {ι : Type} [Fintype ι] [DecidableEq ι] (cell : Site l → Option ι)
    (b : ι → ℝ) (Z : Site l → ℝ) :
    ∑ x, cellField cell b x * Z x = ∑ i, b i * cellCoef cell Z i := by
  have h1 : ∀ x, cellField cell b x * Z x =
      ∑ i, b i / Real.sqrt (Nat.card {y // cell y = some i}) *
        (if cell x = some i then Z x else 0) := by
    intro x
    unfold cellField
    rcases h : cell x with _ | j
    · simp
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  unfold cellCoef
  ring

/-- The cell constants `1_Q/|Q|^{1/2}` of nonempty cells are orthonormal, §25.5
[sub:common-path-5]. -/
private theorem cellGauss_coef_field {ι : Type} [DecidableEq ι] {cell : Site l → Option ι}
    (hc : ∀ i, ∃ x, cell x = some i) (b : ι → ℝ) : cellCoef cell (cellField cell b) = b := by
  funext i
  have hN : (0 : ℝ) < Nat.card {y // cell y = some i} := by
    obtain ⟨x, hx⟩ := hc i
    have : Nonempty {y // cell y = some i} := ⟨⟨x, hx⟩⟩
    exact_mod_cast Nat.card_pos
  have h1 : ∀ x, (if cell x = some i then cellField cell b x else 0) =
      if cell x = some i then b i / Real.sqrt (Nat.card {y // cell y = some i}) else 0 := by
    intro x
    split_ifs with h
    · unfold cellField
      rw [h]
    · rfl
  have h2 : (Finset.univ.filter fun x => cell x = some i).card =
      Nat.card {y // cell y = some i} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cellCoef
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, h2, nsmul_eq_mul]
  have hs := Real.mul_self_sqrt hN.le
  have hs0 := Real.sqrt_pos.2 hN
  rw [div_eq_iff hs0.ne', mul_div_assoc', div_eq_iff hs0.ne', mul_assoc, hs, mul_comm]

omit [NeZero l] in
/-- The synthesis of cell constants is linear, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_field_sub {ι : Type} (cell : Site l → Option ι) (a b : ι → ℝ)
    (x : Site l) :
    cellField cell (fun i => a i - b i) x = cellField cell a x - cellField cell b x := by
  unfold cellField
  rcases cell x with _ | j
  · simp
  · exact sub_div _ _ _

omit [NeZero l] in
/-- The synthesis of cell constants commutes with sums, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_field_add {ι : Type} (cell : Site l → Option ι) (a b : ι → ℝ)
    (x : Site l) :
    cellField cell (fun i => a i + b i) x = cellField cell a x + cellField cell b x := by
  unfold cellField
  rcases cell x with _ | j
  · simp
  · exact add_div _ _ _

omit [NeZero l] in
/-- The synthesis of cell constants commutes with scalars, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_field_smul {ι : Type} (cell : Site l → Option ι) (c : ℝ) (a : ι → ℝ)
    (x : Site l) : cellField cell (fun i => c * a i) x = c * cellField cell a x := by
  unfold cellField
  rcases cell x with _ | j
  · simp
  · exact mul_div_assoc _ _ _

/-- The coordinates of a combination of potentials, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_coef_sum {ι κ : Type} [DecidableEq ι] (cell : Site l → Option ι)
    (s : Finset κ) (c : κ → ℝ) (Z : κ → Site l → ℝ) (i : ι) :
    cellCoef cell (fun y => ∑ k ∈ s, c k * Z k y) i = ∑ k ∈ s, c k * cellCoef cell (Z k) i := by
  have h1 : ∀ x, (if cell x = some i then ∑ k ∈ s, c k * Z k x else 0) =
      ∑ k ∈ s, c k * (if cell x = some i then Z k x else 0) := by
    intro x
    split_ifs <;> simp
  unfold cellCoef
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The coordinates of a sum of two potentials, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_coef_add {ι : Type} [DecidableEq ι] (cell : Site l → Option ι)
    (Z W : Site l → ℝ) (i : ι) :
    cellCoef cell (fun y => Z y + W y) i = cellCoef cell Z i + cellCoef cell W i := by
  have h1 : ∀ x, (if cell x = some i then Z x + W x else 0) =
      (if cell x = some i then Z x else 0) + (if cell x = some i then W x else 0) := by
    intro x
    split_ifs <;> simp
  unfold cellCoef
  simp only [h1]
  rw [Finset.sum_add_distrib, add_div]

/-- The coordinates of a multiple of a potential, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_coef_smul {ι : Type} [DecidableEq ι] (cell : Site l → Option ι) (c : ℝ)
    (Z : Site l → ℝ) (i : ι) :
    cellCoef cell (fun y => c * Z y) i = c * cellCoef cell Z i := by
  have h1 : ∀ x, (if cell x = some i then c * Z x else 0) =
      c * (if cell x = some i then Z x else 0) := by
    intro x
    split_ifs <;> simp
  unfold cellCoef
  simp only [h1]
  rw [← Finset.mul_sum, mul_div_assoc]

/-! ### Small cells -/

/-- The cells of one cyclic factor, §25.5 [sub:common-path-5]: intervals of balanced length, of
diameter at most `m` and with at least `(m+1)/10` points. -/
private theorem cellGauss_arcs (l : ℕ) [NeZero l] {m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) :
    ∃ b : ZMod l → ℕ, (∀ x y, b x = b y → cyclicDist x y ≤ m) ∧
      ∀ x, ∃ k : ℕ, m + 1 ≤ 10 * k ∧ k ≤ Nat.card {y // b y = b x} := by
  have hl : 0 < l := NeZero.pos l
  obtain ⟨K, hK⟩ : ∃ K, K = (l + m) / (m + 1) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK, Nat.le_div_iff_mul_le (by omega)]; omega
  have hKu : K * (m + 1) ≤ l + m := hK ▸ Nat.div_mul_le_self _ _
  have hKl : l ≤ K * (m + 1) := by
    have h1 : l + m < (m + 1) * ((l + m) / (m + 1) + 1) := Nat.lt_mul_div_succ _ (by omega)
    rw [← hK, mul_comm, add_one_mul] at h1
    omega
  refine ⟨fun x => x.val * K / l, fun x y hxy => ?_, fun x => ?_⟩
  · have key : ∀ a b : ZMod l, a.val * K / l = b.val * K / l → b.val ≤ a.val →
        (a - b).val ≤ m := by
      intro a b hab hle
      rw [ZMod.val_sub hle]
      have h1 : a.val * K < (b.val * K / l + 1) * l := by
        rw [← hab, ← Nat.div_lt_iff_lt_mul hl]; omega
      have h2 : b.val * K / l * l ≤ b.val * K := Nat.div_mul_le_self _ _
      have h3 : (a.val - b.val) * K < (m + 1) * K := by
        rw [Nat.sub_mul, mul_comm (m + 1)]
        rw [add_one_mul] at h1
        omega
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    unfold cyclicDist
    rcases le_total y.val x.val with h | h
    · exact (min_le_left _ _).trans (key x y hxy h)
    · exact (min_le_right _ _).trans (key y x hxy.symm h)
  · obtain ⟨q, hq⟩ : ∃ q, q = x.val * K / l := ⟨_, rfl⟩
    have hqK : q < K := by
      rw [hq, Nat.div_lt_iff_lt_mul hl, mul_comm K]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) (by omega)
    refine ⟨l / K, ?_, ?_⟩
    · rcases lt_or_ge l (m + 1) with h | h
      · have hlm : l = m := by omega
        have hK' : K = 1 := by
          rw [hK, hlm]
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hK', Nat.div_one]; omega
      · have h1 : K * ((m + 1) / 2) < l := by
          have h2 : K * ((m + 1) / 2) * 2 ≤ K * (m + 1) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          omega
        have h3 : (m + 1) / 2 ≤ l / K := by
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
        omega
    · -- the block `q` contains the integers from `⌈ql/K⌉` on
      obtain ⟨c, hc⟩ : ∃ c, c = (q * l + K - 1) / K := ⟨_, rfl⟩
      have hc1 : c * K ≤ q * l + K - 1 := hc ▸ Nat.div_mul_le_self _ _
      have hc2 : q * l ≤ c * K := by
        have h1 : q * l + K - 1 < K * ((q * l + K - 1) / K + 1) := Nat.lt_mul_div_succ _ hK1
        rw [← hc, mul_comm K, add_one_mul] at h1
        omega
      have hmem : ∀ i < l / K, c + i < l ∧ (c + i) * K / l = q := by
        intro i hi
        have h1 : (i + 1) * K ≤ l :=
          (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
        rw [add_one_mul] at h1
        have h2 : (c + i) * K < (q + 1) * l := by
          rw [add_mul, add_one_mul]; omega
        have h3 : q * l ≤ (c + i) * K := by
          rw [add_mul]; omega
        have h4 : (q + 1) * l ≤ l * K := by
          rw [mul_comm l]; exact Nat.mul_le_mul_right _ hqK
        exact ⟨Nat.lt_of_mul_lt_mul_right (h2.trans_le h4), Nat.div_eq_of_lt_le h3 h2⟩
      have hv : ∀ i < l / K, ((c + i : ℕ) : ZMod l).val = c + i := fun i hi =>
        ZMod.val_natCast_of_lt (hmem i hi).1
      let f : Fin (l / K) → {y : ZMod l // y.val * K / l = x.val * K / l} := fun i =>
        ⟨((c + i.val : ℕ) : ZMod l), by rw [hv i.val i.isLt, (hmem i.val i.isLt).2, hq]⟩
      have hf : Function.Injective f := by
        intro i j hij
        have h1 := congrArg (fun z => ZMod.val z.val) hij
        simp only [f, hv i.val i.isLt, hv j.val j.isLt] at h1
        exact Fin.ext (by omega)
      have := Nat.card_le_card_of_injective f hf
      rwa [Nat.card_fin] at this

/-- Small cells of the torus, §25.5 [sub:common-path-5]: scaled diameter at most `ρ` and scaled area
at least `ρ²/100`; they are single sites if `ρ < h`. -/
theorem cells_exist (l : ℕ) [NeZero l] {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ ∧ ρ ≤ h * l) :
    ∃ cell : Site l → ℕ, (∀ x y, cell x = cell y → h * torusDist x y ≤ ρ) ∧
      ∀ x, ρ ^ 2 / 100 ≤ h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ) := by
  rcases lt_or_ge ρ h with h1 | h1
  · refine ⟨fun x => (Fintype.equivFin (Site l) x : ℕ), fun x y hxy => ?_, fun x => ?_⟩
    · have e : x = y := (Fintype.equivFin (Site l)).injective (Fin.val_injective hxy)
      have e0 : torusDist x y = 0 := by simp [e, torusDist, cyclicDist]
      rw [e0, Nat.cast_zero, mul_zero]
      exact hρ.1.le
    · have e : Nat.card {y : Site l // (Fintype.equivFin (Site l) y : ℕ) =
          (Fintype.equivFin (Site l) x : ℕ)} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨x, rfl⟩⟩⟩
        exact (Fintype.equivFin (Site l)).injective
          (Fin.val_injective (a.property.trans b.property.symm))
      rw [e, Nat.cast_one, mul_one]
      nlinarith [hρ.1]
  · obtain ⟨m, hm⟩ : ∃ m, m = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by
      rw [hm]
      refine Nat.le_floor ?_
      rw [Nat.cast_one, one_le_div hh]
      exact h1
    have hml : m ≤ l := by
      rw [hm]
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hh, mul_comm]
      exact hρ.2
    have hmh : (m : ℝ) * h ≤ ρ :=
      (le_div_iff₀ hh).1 (hm ▸ Nat.floor_le (div_nonneg hρ.1.le hh.le))
    have hlt : ρ < (m + 1) * h :=
      (div_lt_iff₀ hh).1 (hm ▸ Nat.lt_floor_add_one (ρ / h))
    obtain ⟨b, hb1, hb2⟩ := cellGauss_arcs l hm1 hml
    refine ⟨fun x => Nat.pair (b x.1) (b x.2), fun x y hxy => ?_, fun x => ?_⟩
    · rw [Nat.pair_eq_pair] at hxy
      have h2 : torusDist x y ≤ m := max_le (hb1 _ _ hxy.1) (hb1 _ _ hxy.2)
      calc h * (torusDist x y : ℝ) ≤ h * m := by gcongr
        _ ≤ ρ := by rw [mul_comm]; exact hmh
    · obtain ⟨k1, a1, c1⟩ := hb2 x.1
      obtain ⟨k2, a2, c2⟩ := hb2 x.2
      have hcard : k1 * k2 ≤
          Nat.card {y : Site l // Nat.pair (b y.1) (b y.2) = Nat.pair (b x.1) (b x.2)} := by
        simp only [Nat.pair_eq_pair]
        rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun z => b z = b x.1)
          (q := fun z => b z = b x.2)), Nat.card_prod]
        exact Nat.mul_le_mul c1 c2
      have side : ∀ k : ℕ, m + 1 ≤ 10 * k → ρ ≤ 10 * ((k : ℝ) * h) := by
        intro k hk
        have h2 : (m : ℝ) + 1 ≤ 10 * k := by exact_mod_cast hk
        nlinarith
      have h3 : ρ * ρ ≤ (10 * ((k1 : ℝ) * h)) * (10 * ((k2 : ℝ) * h)) :=
        mul_le_mul (side k1 a1) (side k2 a2) hρ.1.le (by positivity)
      have h4 : (k1 : ℝ) * k2 ≤
          Nat.card {y : Site l // Nat.pair (b y.1) (b y.2) = Nat.pair (b x.1) (b x.2)} := by
        exact_mod_cast hcard
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg h)
      nlinarith

/-! ### The Gaussian laws -/

section Gauss

open ProbabilityTheory

/-- The standard Gaussian law of finitely many coordinates is invariant under a linear map that
preserves the sum of the squares, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_map_isometry {κ : Type*} [Fintype κ] (L : (κ → ℝ) →ₗ[ℝ] (κ → ℝ))
    (hL : ∀ w, ∑ k, L w k ^ 2 = ∑ k, w k ^ 2) :
    (Measure.pi fun _ : κ => gaussianReal 0 1).map L =
      Measure.pi fun _ : κ => gaussianReal 0 1 := by
  obtain ⟨M, hM⟩ : ∃ M : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ,
      ∀ x, M x = WithLp.toLp 2 (L (WithLp.ofLp x)) :=
    ⟨(WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap ∘ₗ L ∘ₗ
      (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap, fun _ => rfl⟩
  have hn : ∀ x, ‖M x‖ = ‖x‖ := fun x => by
    have h1 : ‖M x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hM]
      exact hL _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  let f := (LinearIsometry.mk M hn).toLinearIsometryEquiv rfl
  have hf : ∀ x, WithLp.ofLp (f x) = L (WithLp.ofLp x) := fun x => by
    have : f x = M x := rfl
    rw [this, hM]
  have h0 : (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => WithLp.ofLp x) =
      Measure.pi fun _ : κ => gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  calc (Measure.pi fun _ : κ => gaussianReal 0 1).map L
      = (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => L (WithLp.ofLp x)) := by
        rw [← h0, Measure.map_map hLm (by fun_prop)]
        rfl
    _ = ((stdGaussian (EuclideanSpace ℝ κ)).map f).map (fun x => WithLp.ofLp x) := by
        rw [Measure.map_map (by fun_prop) f.continuous.measurable]
        exact congrArg (fun F => Measure.map F _) (funext fun x => (hf x).symm)
    _ = Measure.pi fun _ : κ => gaussianReal 0 1 := by rw [stdGaussian_map f, h0]

/-- A doubly indexed family of independent standard Gaussians is one indexed family, §25.5
[sub:common-path-5]. -/
private theorem cellGauss_uncurry (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (MeasurableEquiv.curry α β ℝ).symm
      (Measure.pi fun _ : α => Measure.pi fun _ : β => gaussianReal 0 1)
      (Measure.pi fun _ : α × β => gaussianReal 0 1) := by
  refine ⟨(MeasurableEquiv.curry α β ℝ).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have e : (MeasurableEquiv.curry α β ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) := by
    ext w
    simp [MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [MeasurableEquiv.map_apply, e, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

/-- The exchange of the cell coordinates of the increment with independent standard Gaussians
preserves the law, §25.5 [sub:common-path-5]. Here `e` is the unit vector of the steps of the
increment. -/
private theorem cellGauss_rotate {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {cell : Site l → Option ι} (hc : ∀ i, ∃ x, cell x = some i) (e : Fin n → ℝ)
    (he : ∑ j, e j ^ 2 = 1) :
    MeasurePreserving
      (fun p : (Fin n → Site l → ℝ) × (ι → ℝ) =>
        ((fun j x => p.1 j x +
            e j * cellField cell (fun i => p.2 i - ∑ k, e k * cellCoef cell (p.1 k) i) x),
          fun i => ∑ k, e k * cellCoef cell (p.1 k) i))
      ((Measure.pi fun _ : Fin n => stdGauss (Site l)).prod (stdGauss ι))
      ((Measure.pi fun _ : Fin n => stdGauss (Site l)).prod (stdGauss ι)) := by
  obtain ⟨E, hE, hEap⟩ : ∃ E : ((Fin n → Site l → ℝ) × (ι → ℝ)) ≃ᵐ
        ((Fin n × Site l) ⊕ ι → ℝ),
      MeasurePreserving E ((Measure.pi fun _ : Fin n => stdGauss (Site l)).prod (stdGauss ι))
        (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∀ p, E p = Sum.elim (fun q => p.1 q.1 q.2) p.2 := by
    refine ⟨(MeasurableEquiv.prodCongr (MeasurableEquiv.curry (Fin n) (Site l) ℝ).symm
      (MeasurableEquiv.refl (ι → ℝ))).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin n × Site l) ⊕ ι => ℝ).symm, ?_,
      fun p => ?_⟩
    · unfold stdGauss
      exact (measurePreserving_sumPiEquivProdPi_symm
        (fun _ : (Fin n × Site l) ⊕ ι => gaussianReal 0 1)).comp
        ((cellGauss_uncurry (Fin n) (Site l)).prod (MeasurePreserving.id _))
    · funext k
      rcases k with q | i <;> rfl
  obtain ⟨Z, hZ⟩ : ∃ Z : ((Fin n × Site l) ⊕ ι → ℝ) → ι → ℝ,
      ∀ w i, Z w i = ∑ k, e k * cellCoef cell (fun y => w (.inl (k, y))) i :=
    ⟨_, fun _ _ => rfl⟩
  have hZa : ∀ v w i, Z (v + w) i = Z v i + Z w i := fun v w i => by
    simp only [hZ, Pi.add_apply, cellGauss_coef_add, mul_add, Finset.sum_add_distrib]
  have hZs : ∀ (c : ℝ) w i, Z (c • w) i = c * Z w i := fun c w i => by
    simp only [hZ, Pi.smul_apply, smul_eq_mul, cellGauss_coef_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨L, hLl, hLr⟩ : ∃ L : ((Fin n × Site l) ⊕ ι → ℝ) →ₗ[ℝ] ((Fin n × Site l) ⊕ ι → ℝ),
      (∀ w j x, L w (.inl (j, x)) =
        w (.inl (j, x)) + e j * cellField cell (fun i => w (.inr i) - Z w i) x) ∧
      ∀ w i, L w (.inr i) = Z w i := by
    refine ⟨{
      toFun := fun w => Sum.elim
        (fun q => w (.inl q) + e q.1 * cellField cell (fun i => w (.inr i) - Z w i) q.2) (Z w)
      map_add' := fun v w => ?_
      map_smul' := fun c w => ?_ }, fun w j x => rfl, fun w i => rfl⟩
    · funext k
      rcases k with ⟨j, x⟩ | i
      · have h1 : (fun i => (v + w) (.inr i) - Z (v + w) i) =
            fun i => (v (.inr i) - Z v i) + (w (.inr i) - Z w i) := by
          funext i
          rw [hZa, Pi.add_apply]
          ring
        simp only [Sum.elim_inl, Pi.add_apply] at h1 ⊢
        rw [h1, cellGauss_field_add]
        ring
      · simp only [Sum.elim_inr, Pi.add_apply, hZa]
    · funext k
      rcases k with ⟨j, x⟩ | i
      · have h1 : (fun i => (c • w) (.inr i) - Z (c • w) i) =
            fun i => c * (w (.inr i) - Z w i) := by
          funext i
          rw [hZs, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h1 ⊢
        rw [h1, cellGauss_field_smul]
        ring
      · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hZs]
  have hiso : ∀ w, ∑ k, L w k ^ 2 = ∑ k, w k ^ 2 := by
    intro w
    obtain ⟨b, hb⟩ : ∃ b : ι → ℝ, b = fun i => w (.inr i) - Z w i := ⟨_, rfl⟩
    have hbi : ∀ i, w (.inr i) = b i + Z w i := fun i => by rw [hb]; ring
    have hbb : ∑ x, cellField cell b x * cellField cell b x = ∑ i, b i ^ 2 := by
      rw [cellGauss_pair, cellGauss_coef_field hc]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have hj : ∀ j, ∑ x, (w (.inl (j, x)) + e j * cellField cell b x) ^ 2 =
        (∑ x, w (.inl (j, x)) ^ 2) +
          2 * (∑ i, b i * (e j * cellCoef cell (fun y => w (.inl (j, y))) i)) +
          e j ^ 2 * ∑ i, b i ^ 2 := by
      intro j
      have h1 : ∀ x, (w (.inl (j, x)) + e j * cellField cell b x) ^ 2 =
          w (.inl (j, x)) ^ 2 + 2 * e j * (cellField cell b x * w (.inl (j, x))) +
            e j ^ 2 * (cellField cell b x * cellField cell b x) := fun x => by ring
      have h2 : ∑ i, b i * (e j * cellCoef cell (fun y => w (.inl (j, y))) i) =
          e j * ∑ i, b i * cellCoef cell (fun y => w (.inl (j, y))) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hbb, cellGauss_pair, h2]
      ring
    have hcross : ∑ j, ∑ i, b i * (e j * cellCoef cell (fun y => w (.inl (j, y))) i) =
        ∑ i, b i * Z w i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [hZ, Finset.mul_sum]
    have hsq : ∑ i, w (.inr i) ^ 2 =
        2 * (∑ i, b i * Z w i) + (∑ i, b i ^ 2) + ∑ i, Z w i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hbi i]; ring
    have hleft : ∑ q, L w (.inl q) ^ 2 =
        ∑ j, ∑ x, (w (.inl (j, x)) + e j * cellField cell b x) ^ 2 := by
      rw [Fintype.sum_prod_type, hb]
      simp only [hLl]
    have hright : ∑ q, w (.inl q) ^ 2 = ∑ j, ∑ x, w (.inl (j, x)) ^ 2 :=
      Fintype.sum_prod_type _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hleft, hright, hsq]
    simp only [hLr, hj, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, he, hcross]
    ring
  have hLp : MeasurePreserving L (Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    ⟨L.continuous_of_finiteDimensional.measurable, cellGauss_map_isometry L hiso⟩
  have key : ∀ p : (Fin n → Site l → ℝ) × (ι → ℝ),
      E ((fun j x => p.1 j x +
          e j * cellField cell (fun i => p.2 i - ∑ k, e k * cellCoef cell (p.1 k) i) x),
        fun i => ∑ k, e k * cellCoef cell (p.1 k) i) = L (E p) := by
    intro p
    have hZp : ∀ i, Z (E p) i = ∑ k, e k * cellCoef cell (p.1 k) i := fun i => by
      rw [hZ, hEap]
      rfl
    funext k
    rcases k with ⟨j, x⟩ | i
    · have h1 : (fun i => E p (.inr i) - Z (E p) i) =
          fun i => p.2 i - ∑ k, e k * cellCoef cell (p.1 k) i := by
        funext i
        rw [hZp, hEap, Sum.elim_inr]
      rw [hLl, h1, hEap, hEap]
      rfl
    · rw [hLr, hZp, hEap, Sum.elim_inr]
  have hT : (fun p : (Fin n → Site l → ℝ) × (ι → ℝ) =>
        ((fun j x => p.1 j x +
            e j * cellField cell (fun i => p.2 i - ∑ k, e k * cellCoef cell (p.1 k) i) x),
          fun i => ∑ k, e k * cellCoef cell (p.1 k) i)) = E.symm ∘ L ∘ E :=
    funext fun p => by
      rw [Function.comp_apply, Function.comp_apply, ← key, E.symm_apply_apply]
  rw [hT]
  exact (hE.symm E).comp (hLp.comp hE)

end Gauss

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The section of §25.5 [sub:common-path-5] through `ω₀` over the point `a`: the histories with the
same past at `kₐ` whose native potential at `k₁` is that of `ω₀` with the cell coordinates of the
increment replaced by `a`; `v` is the variance of the increment. -/
def onSection {ι : Type} [DecidableEq ι] (g : GridNodes n) (u : ℝ) (n₀ ka k₁ : ℕ)
    (cell : Site l → Option ι) (ω₀ : GridSpace (Site l) n Ωs) (a : ι → ℝ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (∀ B, MeasurableSet[gridPast ka] B → (ω ∈ B ↔ ω₀ ∈ B)) ∧
    ∀ x, nativeX g (1 / u) n₀ k₁ ω x = nativeX g (1 / u) n₀ k₁ ω₀ x +
      Real.sqrt (remVar (1 / u) (gridTime g ka) - remVar (1 / u) (gridTime g k₁)) *
          cellField cell a x -
        cellField cell (cellCoef cell fun y =>
          nativeX g (1 / u) n₀ k₁ ω₀ y - nativeX g (1 / u) n₀ ka ω₀ y) x}

/-! ### The increment between two nodes -/

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native potential between two nodes is the weighted sum of the draws of
the steps between them, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_increment (g : GridNodes n) (γ : ℝ) (n₀ : ℕ) {ka k₁ : ℕ}
    (hk : ka ≤ k₁) (ω : GridSpace (Site l) n Ωs) (x : Site l) :
    nativeX g γ n₀ k₁ ω x - nativeX g γ n₀ ka ω x =
      ∑ j : Fin n, (if ka ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then Real.sqrt (g.stepVar γ j) else 0) *
        ω.2.1 j x := by
  unfold nativeX gridX
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The native potential at a node depends on the draws before it, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_native_congr (g : GridNodes n) (γ : ℝ) {n₀ ka : ℕ} (hn : n₀ ≤ ka)
    {ω ω' : GridSpace (Site l) n Ωs} (h : ∀ j : Fin n, (j : ℕ) < ka → ω'.2.1 j = ω.2.1 j)
    (x : Site l) : nativeX g γ n₀ ka ω' x = nativeX g γ n₀ ka ω x := by
  have hgrid : ∀ m ≤ ka, gridX g γ m ω' x = gridX g γ m ω x := fun m hm => by
    unfold gridX
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1
    · rw [h j (h1.trans_le hm)]
    · rfl
  unfold nativeX
  rw [hgrid ka le_rfl, hgrid n₀ hn]

/-- A set of the past of `kₐ` cannot separate two histories with the same seeds and the same
draws before `kₐ`, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_past {ι : Type*} {ka : ℕ} {ω ω' : GridSpace ι n Ωs}
    (h1 : ω'.1 = ω.1) (h2 : ∀ j : Fin n, (j : ℕ) < ka → ω'.2.1 j = ω.2.1 j)
    {B : Set (GridSpace ι n Ωs)} (hB : MeasurableSet[gridPast ka] B) : ω' ∈ B ↔ ω ∈ B := by
  let m : MeasurableSpace (GridSpace ι n Ωs) :=
    { MeasurableSet' := fun S => ω' ∈ S ↔ ω ∈ S
      measurableSet_empty := Iff.rfl
      measurableSet_compl := fun _ hS => not_congr hS
      measurableSet_iUnion := fun f hf => by
        simp only [Set.mem_iUnion]
        exact exists_congr hf }
  have hle : gridPast ka ≤ m := by
    refine sup_le (iSup₂_le fun j _ => ?_) (iSup₂_le fun j hj => ?_)
    · rintro _ ⟨C, -, rfl⟩
      have : ω'.1 j = ω.1 j := by rw [h1]
      exact Iff.of_eq (congrArg (· ∈ C) this)
    · rintro _ ⟨C, -, rfl⟩
      exact Iff.of_eq (congrArg (· ∈ C) (h2 j hj))
  exact hle _ hB

/-- The step variances are positive, §25.5 [sub:common-path-5]. -/
private theorem cellGauss_stepVar_pos (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : Fin n) :
    0 < g.stepVar γ j := by
  have h : g.time j.castSucc < g.time j.succ := g.strictMono Fin.castSucc_lt_succ
  unfold GridNodes.stepVar remVar
  exact sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h)) hγ)

/-- The step variances between two nodes add up to the variance of the increment, §25.5
[sub:common-path-5]. -/
private theorem cellGauss_sum_stepVar (g : GridNodes n) (γ : ℝ) {ka k₁ : ℕ} (hk : ka ≤ k₁)
    (hk₁ : k₁ ≤ n) :
    ∑ j : Fin n, (if ka ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then g.stepVar γ j else 0) =
      remVar γ (gridTime g ka) - remVar γ (gridTime g k₁) := by
  set f : ℕ → ℝ := fun i => remVar γ (gridTime g i) with hf
  have ht : ∀ i : Fin (n + 1), gridTime g i = g.time i := fun i => by
    unfold gridTime
    exact congrArg g.time (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.isLt)))
  have hstep : ∀ j : Fin n, g.stepVar γ j = f j - f (j + 1) := fun j => by
    have h1 := ht j.castSucc
    have h2 := ht j.succ
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ] at h2
    simp only [GridNodes.stepVar, hf, h1, h2]
  have hset : (Finset.range n).filter (fun i => ka ≤ i ∧ i < k₁) = Finset.Ico ka k₁ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have htel : ∀ m, ka ≤ m → ∑ i ∈ Finset.Ico ka m, (f i - f (i + 1)) = f ka - f m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      ring
  rw [Finset.sum_congr rfl fun j _ => by rw [hstep j],
    Fin.sum_univ_eq_sum_range (fun i => if ka ≤ i ∧ i < k₁ then f i - f (i + 1) else 0) n,
    ← Finset.sum_filter, hset, htel k₁ hk]

/-- The variance of the increment between two different nodes is positive, §25.5
[sub:common-path-5]. -/
private theorem cellGauss_var_pos (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {ka k₁ : ℕ}
    (hk : ka < k₁) (hk₁ : k₁ ≤ n) :
    0 < remVar γ (gridTime g ka) - remVar γ (gridTime g k₁) := by
  rw [← cellGauss_sum_stepVar g γ hk.le hk₁]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨⟨ka, hk.trans_le hk₁⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (cellGauss_stepVar_pos g hγ j).le
    · exact le_rfl
  · rw [ite_eq_left ⟨le_rfl, hk⟩]
    exact cellGauss_stepVar_pos g hγ _

/-! ### From the sections to the joint bound -/

/-- From the sections to the joint bound, §25.5 [sub:common-path-5]: if on every section through a
point `ω₀` of the event the Gaussian measure of the cell coordinates is at most `r`, then `r` is a
joint bound given the past of `kₐ`. The base `ω₀` need not be chosen measurably. -/
theorem section_joint (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] {ι : Type}
    [Fintype ι] [DecidableEq ι] (g : GridNodes n) {u : ℝ} (hu : 0 < u) {n₀ ka k₁ : ℕ}
    (hn : n₀ ≤ ka) (hk : ka < k₁) (hk₁ : k₁ ≤ n) (cell : Site l → Option ι)
    (hc : ∀ i, ∃ x, cell x = some i) {Bad : Set (GridSpace (Site l) n Ωs)} (hB : MeasurableSet Bad)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ ω₀ ∈ Bad, stdGauss ι
      {a | (onSection g u n₀ ka k₁ cell ω₀ a ∩ Bad).Nonempty} ≤ ENNReal.ofReal r) :
    JointFailureBound (gridMeasure P) (gridPast ka) Bad r := by
  intro E hE
  have hγ : (0 : ℝ) < 1 / u := one_div_pos.2 hu
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  -- the variance `v` of the increment and the unit vector `e` of its steps
  obtain ⟨v, hv⟩ : ∃ v, v = remVar (1 / u) (gridTime g ka) - remVar (1 / u) (gridTime g k₁) :=
    ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ cellGauss_var_pos g hγ hk hk₁
  have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, ∀ j, e j =
      (if ka ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then Real.sqrt (g.stepVar (1 / u) j) else 0) /
        Real.sqrt v := ⟨_, fun _ => rfl⟩
  have he2 : ∑ j, e j ^ 2 = 1 := by
    have h1 : ∀ j : Fin n, e j ^ 2 =
        (if ka ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then g.stepVar (1 / u) j else 0) / v := fun j => by
      rw [he, div_pow, Real.sq_sqrt hv0.le]
      split_ifs
      · rw [Real.sq_sqrt (cellGauss_stepVar_pos g hγ j).le]
      · simp
    simp only [h1]
    rw [← Finset.sum_div, cellGauss_sum_stepVar g (1 / u) hk.le hk₁, ← hv, div_self hv0.ne']
  have he0 : ∀ j : Fin n, (j : ℕ) < ka → e j = 0 := fun j hj => by
    rw [he, ite_eq_right (fun h' => absurd h'.1 (not_le.2 hj)), zero_div]
  have hΔ : ∀ (ω : GridSpace (Site l) n Ωs) (x : Site l),
      nativeX g (1 / u) n₀ k₁ ω x - nativeX g (1 / u) n₀ ka ω x =
        ∑ j, (Real.sqrt v * e j) * ω.2.1 j x := fun ω x => by
    rw [cellGauss_increment g (1 / u) n₀ hk.le]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he, mul_div_cancel₀ _ hsv]
  have hrot := cellGauss_rotate hc e he2
  have hEm : MeasurableSet E := gridPast_le ka E hE
  have hsB : MeasurableSet (E ∩ Bad) := hEm.inter hB
  unfold gridMeasure
  rw [Measure.prod_apply hsB, Measure.prod_apply hEm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  rw [Measure.prod_apply_symm (measurable_prodMk_left hsB),
    Measure.prod_apply_symm (measurable_prodMk_left hEm),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun f => ?_
  -- the seeds `s` and the final draw `f` are fixed
  obtain ⟨W, hW⟩ : ∃ W : (Fin n → Site l → ℝ) → GridSpace (Site l) n Ωs,
      ∀ d, W d = (s, (d, f)) := ⟨_, fun _ => rfl⟩
  have hWm : Measurable W := by
    have : W = fun d => (s, (d, f)) := funext hW
    rw [this]
    fun_prop
  change (Measure.pi fun _ : Fin n => stdGauss (Site l)) ((fun d => (s, (d, f))) ⁻¹' (E ∩ Bad)) ≤
    ENNReal.ofReal r *
      (Measure.pi fun _ : Fin n => stdGauss (Site l)) ((fun d => (s, (d, f))) ⁻¹' E)
  have hWf : (fun d : Fin n → Site l → ℝ => ((s, (d, f)) : GridSpace (Site l) n Ωs)) = W :=
    funext fun d => (hW d).symm
  rw [hWf, Set.preimage_inter]
  obtain ⟨D, hD⟩ : ∃ D, D = Measure.pi fun _ : Fin n => stdGauss (Site l) := ⟨_, rfl⟩
  rw [← hD] at hrot ⊢
  have : IsProbabilityMeasure D := by rw [hD]; infer_instance
  obtain ⟨mv, hmv⟩ : ∃ mv : (Fin n → Site l → ℝ) → (ι → ℝ) → Fin n → Site l → ℝ,
      ∀ d a j x, mv d a j x = d j x +
        e j * cellField cell (fun i => a i - ∑ k, e k * cellCoef cell (d k) i) x :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hmve : (fun p : (Fin n → Site l → ℝ) × (ι → ℝ) =>
        ((fun j x => p.1 j x +
            e j * cellField cell (fun i => p.2 i - ∑ k, e k * cellCoef cell (p.1 k) i) x),
          fun i => ∑ k, e k * cellCoef cell (p.1 k) i)) =
      fun p => (mv p.1 p.2, fun i => ∑ k, e k * cellCoef cell (p.1 k) i) :=
    funext fun p => Prod.ext (funext fun j => funext fun x => (hmv p.1 p.2 j x).symm) rfl
  rw [hmve] at hrot
  have hmv0 : ∀ d a (j : Fin n), (j : ℕ) < ka → mv d a j = d j := fun d a j hj => by
    funext x
    rw [hmv, he0 j hj, zero_mul, add_zero]
  have hpast : ∀ d a, W (mv d a) ∈ E ↔ W d ∈ E := fun d a =>
    cellGauss_past (by rw [hW, hW]) (fun j hj => by rw [hW, hW]; exact hmv0 d a j hj) hE
  have hincr : ∀ d a x,
      nativeX g (1 / u) n₀ k₁ (W (mv d a)) x - nativeX g (1 / u) n₀ ka (W (mv d a)) x =
        nativeX g (1 / u) n₀ k₁ (W d) x - nativeX g (1 / u) n₀ ka (W d) x +
          Real.sqrt v * (cellField cell a x -
            cellField cell (fun i => ∑ k, e k * cellCoef cell (d k) i) x) := by
    intro d a x
    rw [hΔ, hΔ, hW, hW, ← cellGauss_field_sub]
    have h1 : ∀ j, Real.sqrt v * e j * mv d a j x =
        Real.sqrt v * e j * d j x + e j ^ 2 * (Real.sqrt v *
          cellField cell (fun i => a i - ∑ k, e k * cellCoef cell (d k) i) x) := fun j => by
      rw [hmv]
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, he2, one_mul]
  have hsame : ∀ d a x, nativeX g (1 / u) n₀ ka (W (mv d a)) x =
      nativeX g (1 / u) n₀ ka (W d) x := fun d a x =>
    cellGauss_native_congr g (1 / u) hn (fun j hj => by rw [hW, hW]; exact hmv0 d a j hj) x
  have hcoef : ∀ d a, cellCoef cell (fun y =>
      nativeX g (1 / u) n₀ k₁ (W (mv d a)) y - nativeX g (1 / u) n₀ ka (W (mv d a)) y) =
        fun i => Real.sqrt v * a i := by
    intro d a
    funext i
    have h1 : (fun y => nativeX g (1 / u) n₀ k₁ (W (mv d a)) y -
          nativeX g (1 / u) n₀ ka (W (mv d a)) y) =
        fun y => (∑ j, (Real.sqrt v * e j) * d j y) + Real.sqrt v *
          cellField cell (fun i => a i - ∑ k, e k * cellCoef cell (d k) i) y := by
      funext y
      rw [hincr, hΔ, hW, ← cellGauss_field_sub]
    have h2 : ∑ k, Real.sqrt v * e k * cellCoef cell (d k) i =
        Real.sqrt v * ∑ k, e k * cellCoef cell (d k) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, cellGauss_coef_add, cellGauss_coef_sum, cellGauss_coef_smul,
      cellGauss_coef_field hc, h2]
    ring
  have hsec : ∀ d a₀ a, W (mv d a) ∈ onSection g u n₀ ka k₁ cell (W (mv d a₀)) a := by
    intro d a₀ a
    refine ⟨fun B hBm => cellGauss_past (by rw [hW, hW])
      (fun j hj => by rw [hW, hW]; exact (hmv0 d a j hj).trans (hmv0 d a₀ j hj).symm) hBm,
      fun x => ?_⟩
    rw [hcoef, cellGauss_field_smul, ← hv]
    have h1 := hincr d a x
    have h2 := hincr d a₀ x
    rw [hsame] at h1 h2
    linear_combination h1 - h2
  have hm : MeasurableSet (((W ⁻¹' E) ∩ (W ⁻¹' Bad)) ×ˢ (Set.univ : Set (ι → ℝ))) :=
    ((hWm hEm).inter (hWm hB)).prod MeasurableSet.univ
  calc D ((W ⁻¹' E) ∩ (W ⁻¹' Bad))
      = (D.prod (stdGauss ι)) (((W ⁻¹' E) ∩ (W ⁻¹' Bad)) ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ = (D.prod (stdGauss ι)) ((fun p => (mv p.1 p.2,
          fun i => ∑ k, e k * cellCoef cell (p.1 k) i)) ⁻¹'
            (((W ⁻¹' E) ∩ (W ⁻¹' Bad)) ×ˢ Set.univ)) :=
        (hrot.measure_preimage hm.nullMeasurableSet).symm
    _ = ∫⁻ d, stdGauss ι (Prod.mk d ⁻¹' ((fun p => (mv p.1 p.2,
          fun i => ∑ k, e k * cellCoef cell (p.1 k) i)) ⁻¹'
            (((W ⁻¹' E) ∩ (W ⁻¹' Bad)) ×ˢ Set.univ))) ∂D :=
        Measure.prod_apply (hrot.measurable hm)
    _ ≤ ∫⁻ d, (W ⁻¹' E).indicator (fun _ => ENNReal.ofReal r) d ∂D := by
        refine lintegral_mono fun d => ?_
        have hsub : Prod.mk d ⁻¹' ((fun p => (mv p.1 p.2,
              fun i => ∑ k, e k * cellCoef cell (p.1 k) i)) ⁻¹'
                (((W ⁻¹' E) ∩ (W ⁻¹' Bad)) ×ˢ Set.univ)) =
            {a | W (mv d a) ∈ E ∧ W (mv d a) ∈ Bad} := by
          ext a
          simp
        rw [hsub]
        by_cases hd : d ∈ W ⁻¹' E
        · rw [Set.indicator_of_mem hd]
          by_cases hne : ∃ a₀, W (mv d a₀) ∈ Bad
          · obtain ⟨a₀, ha₀⟩ := hne
            refine le_trans (measure_mono fun a ha => ?_) (h _ ha₀)
            exact ⟨W (mv d a), hsec d a₀ a, ha.2⟩
          · have : {a | W (mv d a) ∈ E ∧ W (mv d a) ∈ Bad} = ∅ :=
              Set.eq_empty_of_forall_notMem fun a ha => hne ⟨a, ha.2⟩
            simp [this]
        · have : {a | W (mv d a) ∈ E ∧ W (mv d a) ∈ Bad} = ∅ :=
            Set.eq_empty_of_forall_notMem fun a ha => hd ((hpast d a).1 ha.1)
          simp [this]
    _ = ENNReal.ofReal r * D (W ⁻¹' E) := lintegral_indicator_const (hWm hEm) _

/-! ### Products over regions -/

/-- Regions of different components have independent coordinates, §25.5 [sub:common-path-5]: the
probabilities multiply. -/
theorem stdGauss_sigma_le {J : Type} [Fintype J] [DecidableEq J] (ι : J → Type)
    [∀ j, Fintype (ι j)] (B : ∀ j, Set (ι j → ℝ)) :
    stdGauss (Σ j, ι j) {a | ∀ j, (fun i => a ⟨j, i⟩) ∈ B j} ≤ ∏ j, stdGauss (ι j) (B j) := by
  have : ∀ j, IsProbabilityMeasure (stdGauss (ι j)) := fun j => by unfold stdGauss; infer_instance
  have hsymm : MeasurePreserving (MeasurableEquiv.piCurry fun (j : J) (_ : ι j) => ℝ).symm
      (Measure.pi fun j => stdGauss (ι j)) (stdGauss (Σ j, ι j)) := by
    refine ⟨(MeasurableEquiv.piCurry _).symm.measurable, ?_⟩
    unfold stdGauss
    refine (Measure.pi_eq fun t _ => ?_).symm
    have e : (MeasurableEquiv.piCurry fun (j : J) (_ : ι j) => ℝ).symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun j => Set.univ.pi fun i => t ⟨j, i⟩ := by
      ext w
      simp [MeasurableEquiv.coe_piCurry_symm, Set.mem_pi, Sigma.forall, Sigma.uncurry]
    rw [MeasurableEquiv.map_apply, e, Measure.pi_pi]
    simp only [Measure.pi_pi]
    rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  have hmp := hsymm.symm (MeasurableEquiv.piCurry fun (j : J) (_ : ι j) => ℝ).symm
  rw [MeasurableEquiv.symm_symm] at hmp
  have hC : MeasurableSet (Set.univ.pi fun j => toMeasurable (stdGauss (ι j)) (B j)) :=
    MeasurableSet.univ_pi fun j => measurableSet_toMeasurable _ _
  calc stdGauss (Σ j, ι j) {a | ∀ j, (fun i => a ⟨j, i⟩) ∈ B j}
      ≤ stdGauss (Σ j, ι j) ((MeasurableEquiv.piCurry fun (j : J) (_ : ι j) => ℝ) ⁻¹'
          Set.univ.pi fun j => toMeasurable (stdGauss (ι j)) (B j)) :=
        measure_mono fun a ha j _ => subset_toMeasurable _ _ (ha j)
    _ = (Measure.pi fun j => stdGauss (ι j))
          (Set.univ.pi fun j => toMeasurable (stdGauss (ι j)) (B j)) :=
        hmp.measure_preimage hC.nullMeasurableSet
    _ = ∏ j, stdGauss (ι j) (B j) := by
        rw [Measure.pi_pi]
        exact Finset.prod_congr rfl fun j _ => measure_toMeasurable _

/-! ### The guard on the cell values -/

/-- The two-sided tail of a sum of independent centered Gaussian coordinates, §25.5
[sub:common-path-5]. -/
private theorem cellGauss_tail {κ : Type*} [Fintype κ] (w : NNReal) (Q : Finset κ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 w) {z | lam < |∑ y ∈ Q, z y|} ≤
      ENNReal.ofReal (2 * Real.exp (-lam ^ 2 / (2 * (Q.card * w)))) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 w :=
    ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hind : ProbabilityTheory.iIndepFun (fun (y : κ) (z : κ → ℝ) => z y) μ := by
    rw [hμ]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have hsub : ∀ y ∈ Q, ProbabilityTheory.HasSubgaussianMGF (fun z : κ → ℝ => z y) w μ := by
    intro y _
    have hmap : μ.map (fun z => z y) = ProbabilityTheory.gaussianReal 0 w := by
      rw [hμ]
      exact (measurePreserving_eval (fun _ : κ => ProbabilityTheory.gaussianReal 0 w) y).map_eq
    refine (ProbabilityTheory.HasSubgaussianMGF.id_map_iff
      (measurable_pi_apply y).aemeasurable).1 ?_
    rw [hmap]
    refine ⟨fun t => ProbabilityTheory.integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp
  have hS := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hind (c := fun _ => w) hsub
  have h1 := hS.measure_ge_le hlam
  have h2 := hS.neg.measure_ge_le hlam
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Pi.neg_apply] at h1 h2
  have hsubset : {z : κ → ℝ | lam < |∑ y ∈ Q, z y|} ⊆
      {z | lam ≤ ∑ y ∈ Q, z y} ∪ {z | lam ≤ -∑ y ∈ Q, z y} := fun z hz => by
    have h : lam < |∑ y ∈ Q, z y| := hz
    rcases le_total 0 (∑ y ∈ Q, z y) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact Or.inl h.le
    · rw [abs_of_nonpos h0] at h
      exact Or.inr h.le
  rw [← hμ, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := measureReal_mono (μ := μ) hsubset
  have h4 := measureReal_union_le (μ := μ) {z : κ → ℝ | lam ≤ ∑ y ∈ Q, z y}
    {z | lam ≤ -∑ y ∈ Q, z y}
  linarith

/-- The guard on the cell values, §25.5 [sub:common-path-5]: the means of the increment from `θt` to
`t` over cells of scaled area at least `ρ²/100`, `ρ = e^{−θt/32}`, are at most `h²e^{−7θt/16}`,
except for a probability `e^{−aT}`; the cost of one cell is `exp(−cue^{θt/16})`. -/
theorem cell_guard (θ a t₀ : ℝ) (hθ : 0 < θ ∧ θ ≤ 1 / 2) (ht₀ : 0 < t₀) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T t : ℝ) (g : GridNodes n)
      (n₀ ka k₁ : ℕ) (cell : Site l → ℕ), NatScale ε l u h E T → n₀ ≤ ka → ka < k₁ → k₁ ≤ n →
      physTime g h ka = θ * t → physTime g h k₁ = t → u ^ t₀ ≤ t → t ≤ T →
      (∀ x, Real.exp (-(θ * t / 32)) ^ 2 / 100 ≤ h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ)) →
      gridMeasure P {ω | ∃ x, h ^ 2 * Real.exp (-(7 * θ * t / 16)) *
          (Nat.card {y // cell y = cell x} : ℝ) <
        |∑ y, if cell y = cell x then nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y
          else 0|} ≤ ENNReal.ofReal (Real.exp (-(a * T))) := by
  have hA : (0 : ℝ) < |a| + 13 := by positivity
  refine ⟨1 / (400 * (|a| + 13)), by positivity, ?_⟩
  intro l n _ Ωs _ P _ u h E T t g n₀ ka k₁ cell hs _ hk hk₁ hta htk hut _ harea
  have hu : 400 * (|a| + 13) ≤ u := by
    have := hs.large
    rwa [one_div_one_div] at this
  have hu1 : (5200 : ℝ) ≤ u := by linarith [abs_nonneg a]
  have hu0 : 0 < u := by linarith
  obtain ⟨hh, -⟩ := hs.base.mesh
  have hT0 : 0 < T := by
    have h1 : 0 < Real.log u := Real.log_pos (by linarith)
    have h2 := h1.trans_le hs.log_small
    exact pos_of_mul_pos_right h2 (by positivity)
  have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hu0 t₀).le.trans hut
  have hγ : (0 : ℝ) < 1 / u := one_div_pos.2 hu0
  -- the variance `v` of the increment at one site
  obtain ⟨v, hv⟩ : ∃ v, v = remVar (1 / u) (gridTime g ka) - remVar (1 / u) (gridTime g k₁) :=
    ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ cellGauss_var_pos g hγ hk hk₁
  have hvle : v ≤ h ^ 2 * Real.exp (-(θ * t)) / u := by
    have h1 : remVar (1 / u) (gridTime g ka) = h ^ 2 * Real.exp (-(θ * t)) / u := by
      have h2 : gridTime g ka = θ * t - 2 * Real.log h := by
        unfold physTime at hta
        linarith
      have h3 : Real.exp (2 * Real.log h) = h ^ 2 := by
        rw [two_mul, Real.exp_add, Real.exp_log hh, sq]
      unfold remVar
      rw [h2, neg_sub, sub_eq_add_neg, Real.exp_add, h3]
      ring
    have h4 : 0 ≤ remVar (1 / u) (gridTime g k₁) := by
      unfold remVar
      positivity
    linarith
  -- the law of the increment
  have hlaw : (gridMeasure P).map (fun ω y =>
        nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y) =
      Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 v.toNNReal := by
    have htime : ∀ (k : ℕ) (hkn : k < n + 1), gridTime g k = g.time ⟨k, hkn⟩ := fun k hkn => by
      unfold gridTime
      exact congrArg g.time (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 hkn)))
    have h1 := (gridX_increment (ι := Site l) P g hγ ⟨ka, by omega⟩ ⟨k₁, by omega⟩
      (Fin.mk_le_mk.2 hk.le)).2
    have h2 : (fun (ω : GridSpace (Site l) n Ωs) y =>
          nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y) =
        fun ω y => gridX g (1 / u) k₁ ω y - gridX g (1 / u) ka ω y := by
      funext ω y
      unfold nativeX
      ring
    rw [h2, h1, hv, htime ka (by omega), htime k₁ (by omega)]
  have hXm : Measurable (fun (ω : GridSpace (Site l) n Ωs) y =>
      nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y) := by
    unfold nativeX gridX
    refine Measurable.of_eval fun y => ?_
    have h1 : ∀ m : ℕ, Measurable fun ω : GridSpace (Site l) n Ωs =>
        ∑ j : Fin n, if (j : ℕ) < m then Real.sqrt (g.stepVar (1 / u) j) * ω.2.1 j y else 0 := by
      intro m
      refine Finset.measurable_sum _ fun j _ => ?_
      split_ifs
      · have : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 j y := by fun_prop
        exact this.const_mul _
      · exact measurable_const
    exact ((h1 k₁).sub (h1 n₀)).sub ((h1 ka).sub (h1 n₀))
  -- the cells
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Finset (Site l), ∀ c, F c = Finset.univ.filter fun y => cell y = c :=
    ⟨_, fun _ => rfl⟩
  have hcard : ∀ x, Nat.card {y // cell y = cell x} = (F (cell x)).card := fun x => by
    rw [hF, Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨C, hC⟩ : ∃ C, C = Finset.univ.image cell := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = θ * t / 16 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    have := mul_nonneg hθ.1.le ht0
    linarith
  have harea' : ∀ c ∈ C, Real.exp (-X) ≤ 100 * (h ^ 2 * ((F c).card : ℝ)) := by
    intro c hc
    rw [hC, Finset.mem_image] at hc
    obtain ⟨x, -, rfl⟩ := hc
    have h1 := harea x
    rw [hcard] at h1
    have h2 : Real.exp (-(θ * t / 32)) ^ 2 = Real.exp (-X) := by
      rw [sq, ← Real.exp_add, hX]
      ring_nf
    rw [h2] at h1
    linarith
  have hcount : (C.card : ℝ) ≤ 100 * Real.exp (12 * T + X) := by
    have h1 : ∑ c ∈ C, ((F c).card : ℝ) = (l : ℝ) ^ 2 := by
      have h2 : ∑ c ∈ C, (F c).card = Fintype.card (Site l) := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_image cell, ← hC]
        exact Finset.sum_congr rfl fun c _ => by rw [hF]
      have h3 : Fintype.card (Site l) = l ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
      exact_mod_cast h2.trans h3
    have h4 : (C.card : ℝ) * Real.exp (-X) ≤ 100 * (h * l) ^ 2 := by
      have h5 := Finset.sum_le_sum harea'
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, h1,
        ← mul_pow] at h5
      exact h5
    have h6 : (h * l) ^ 2 ≤ Real.exp (12 * T) := by
      have h7 := pow_le_pow_left₀ (mul_nonneg hh.le (Nat.cast_nonneg l)) hs.side.2 2
      have h8 : Real.exp (6 * T) ^ 2 = Real.exp (12 * T) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rwa [h8] at h7
    have h9 : (C.card : ℝ) = (C.card : ℝ) * Real.exp (-X) * Real.exp X := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc (C.card : ℝ) = (C.card : ℝ) * Real.exp (-X) * Real.exp X := h9
      _ ≤ 100 * Real.exp (12 * T) * Real.exp X := by
          exact mul_le_mul_of_nonneg_right (h4.trans (by linarith)) (Real.exp_pos _).le
      _ = 100 * Real.exp (12 * T + X) := by rw [mul_assoc, ← Real.exp_add]
  -- one cell
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * Real.exp (-(u * Real.exp X / 200)) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hone : ∀ c ∈ C, gridMeasure P {ω : GridSpace (Site l) n Ωs |
        h ^ 2 * Real.exp (-(7 * θ * t / 16)) * ((F c).card : ℝ) <
          |∑ y ∈ F c, (nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y)|} ≤
      ENNReal.ofReal p := by
    intro c hc
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = h ^ 2 * Real.exp (-(7 * θ * t / 16)) * ((F c).card : ℝ) :=
      ⟨_, rfl⟩
    have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
    have hN : (0 : ℝ) < (F c).card := by
      rcases Nat.eq_zero_or_pos (F c).card with h0 | h0
      · have h1 := harea' c hc
        rw [h0, Nat.cast_zero, mul_zero, mul_zero] at h1
        exact absurd h1 (not_le.2 (Real.exp_pos _))
      · exact_mod_cast h0
    have hms : MeasurableSet {z : Site l → ℝ | lam < |∑ y ∈ F c, z y|} := by
      have : Measurable fun z : Site l → ℝ => |∑ y ∈ F c, z y| := by fun_prop
      exact measurableSet_lt measurable_const this
    have h1 : gridMeasure P {ω : GridSpace (Site l) n Ωs | lam <
          |∑ y ∈ F c, (nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y)|} =
        (Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 v.toNNReal)
          {z | lam < |∑ y ∈ F c, z y|} := by
      rw [← hlaw, Measure.map_apply hXm hms]
      rfl
    rw [← hlam, h1]
    refine (cellGauss_tail v.toNNReal (F c) hlam0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hp, Real.coe_toNNReal v hv0.le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h2 : (F c).card * v ≤ (F c).card * (h ^ 2 * Real.exp (-(θ * t)) / u) :=
      mul_le_mul_of_nonneg_left hvle hN.le
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (by positivity)) ?_
    have hE1 : Real.exp X * Real.exp (-(θ * t)) =
        Real.exp (-(7 * θ * t / 16)) ^ 2 * Real.exp (-X) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hX]
      ring_nf
    have h3 : u * Real.exp X / 200 * (2 * ((F c).card * (h ^ 2 * Real.exp (-(θ * t)) / u))) =
        h ^ 2 * (F c).card * Real.exp (-(7 * θ * t / 16)) ^ 2 * (Real.exp (-X) / 100) := by
      have e1 : u * Real.exp X / 200 * (2 * ((F c).card * (h ^ 2 * Real.exp (-(θ * t)) / u))) =
          h ^ 2 * (F c).card * (Real.exp X * Real.exp (-(θ * t))) / 100 := by
        field_simp
        ring
      rw [e1, hE1]
      ring
    have h4 : Real.exp (-X) / 100 ≤ h ^ 2 * (F c).card := by
      linarith [harea' c hc]
    rw [h3, hlam]
    refine le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) (le_of_eq ?_)
    ring
  -- the union over the cells
  have hsubset : {ω : GridSpace (Site l) n Ωs | ∃ x, h ^ 2 * Real.exp (-(7 * θ * t / 16)) *
          (Nat.card {y // cell y = cell x} : ℝ) <
        |∑ y, if cell y = cell x then nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y
          else 0|} ⊆
      ⋃ c ∈ C, {ω | h ^ 2 * Real.exp (-(7 * θ * t / 16)) * ((F c).card : ℝ) <
        |∑ y ∈ F c, (nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y)|} := by
    rintro ω ⟨x, hx⟩
    refine Set.mem_iUnion₂.2 ⟨cell x, ?_, ?_⟩
    · rw [hC]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [hcard, ← Finset.sum_filter, ← hF] at hx
      exact hx
  have hfinal : (C.card : ℝ) * p ≤ Real.exp (-(a * T)) := by
    have h1 : (C.card : ℝ) * p ≤ 100 * Real.exp (12 * T + X) * p :=
      mul_le_mul_of_nonneg_right hcount hp0
    have h2 : (200 : ℝ) ≤ Real.exp 6 := by
      have h3 : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [Real.exp_one_pow]
        norm_num
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h5 := pow_le_pow_left₀ (by norm_num) h4 6
      rw [h3]
      exact le_trans (by norm_num) h5
    have h6 : 100 * Real.exp (12 * T + X) * p =
        200 * Real.exp (12 * T + X - u * Real.exp X / 200) := by
      rw [hp, sub_eq_add_neg (12 * T + X), Real.exp_add (12 * T + X)]
      ring
    have h7 : 200 * Real.exp (12 * T + X - u * Real.exp X / 200) ≤
        Real.exp (6 + (12 * T + X - u * Real.exp X / 200)) := by
      rw [Real.exp_add 6]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have h8 : 6 + (12 * T + X - u * Real.exp X / 200) ≤ -(a * T) := by
      have h9 : u * (X + 1) ≤ u * Real.exp X :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp X) hu0.le
      have h10 : 200 * X ≤ u * X := mul_le_mul_of_nonneg_right (by linarith) hX0
      have h11 : (|a| + 13) * T ≤ u / 400 := by
        have h12 := mul_le_mul_of_nonneg_left hs.clock hA.le
        have h13 : (|a| + 13) * (1 / (400 * (|a| + 13)) * u) = u / 400 := by
          field_simp
        rwa [h13] at h12
      have h14 : a * T ≤ |a| * T := mul_le_mul_of_nonneg_right (le_abs_self a) hT0.le
      linarith
    exact h1.trans (h6.le.trans (h7.trans (Real.exp_le_exp.2 h8)))
  refine (measure_mono hsubset).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hfinal

end AndersonEdge
