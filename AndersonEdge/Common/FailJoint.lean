module

public import AndersonEdge.Common.ListLeg
public import AndersonEdge.Common.RangeNet
public import AndersonEdge.Common.SingValue

/-!
# The joint failure of eligible components

(25.5) [eq:G99]: `q` distinct eligible components given at the start of an interval fail together,
within the guards, with probability at most `exp(−c q t²/log(2 + t))`, with no additional term.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-! ### One candidate -/

/-- The square root of `l2sq` is the Euclidean norm, §25.5 [sub:common-path-5]. -/
private theorem failJoint_lp {l : ℕ} [NeZero l] (v : Site l → ℂ) :
    Real.sqrt (l2sq v) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- An expansion in the cells is linear in its coordinates, §25.5 [sub:common-path-5]. -/
private theorem failJoint_field_lin {l : ℕ} [NeZero l] {ι : Type} (cell : Site l → Option ι)
    (s : ℝ) (a b : ι → ℝ) (x : Site l) :
    cellField cell (fun i => s * a i + b i) x = s * cellField cell a x + cellField cell b x := by
  unfold cellField
  split <;> ring

/-- The expansion with zero coordinates is zero, §25.5 [sub:common-path-5]. -/
private theorem failJoint_field_zero {l : ℕ} [NeZero l] {ι : Type} (cell : Site l → Option ι)
    (x : Site l) : cellField cell (fun _ : ι => (0 : ℝ)) x = 0 := by
  unfold cellField
  split <;> simp

/-- The real linear map `a ↦ M(w · a)` on the cell coordinates, §25.5 [sub:common-path-5]. -/
private theorem failJoint_map {l : ℕ} [NeZero l] {ι : Type}
    (M : Matrix (Site l) (Site l) ℂ) (cell : Site l → Option ι) (w : Site l → ℂ) :
    ∃ U : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℂ (Site l), ∀ a,
      U a = WithLp.toLp 2 (M *ᵥ fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ)) := by
  refine ⟨
    { toFun := fun a =>
        WithLp.toLp 2 (M *ᵥ fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ))
      map_add' := fun a b => ?_
      map_smul' := fun s a => ?_ }, fun a => rfl⟩
  · have e : (fun x => w x * ((cellField cell (fun i => (a + b) i) x : ℝ) : ℂ)) =
        (fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ)) +
          fun x => w x * ((cellField cell (fun i => b i) x : ℝ) : ℂ) := by
      funext x
      have := failJoint_field_lin cell 1 (fun i => a i) (fun i => b i) x
      simp only [one_mul] at this
      rw [Pi.add_apply, ← mul_add, ← Complex.ofReal_add, ← this]
      rfl
    rw [e, mulVec_add, WithLp.toLp_add]
  · have e : (fun x => w x * ((cellField cell (fun i => (s • a) i) x : ℝ) : ℂ)) =
        s • fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ) := by
      funext x
      have := failJoint_field_lin cell s (fun i => a i) (fun _ => 0) x
      simp only [add_zero, failJoint_field_zero] at this
      rw [Pi.smul_apply, Complex.real_smul, mul_left_comm, ← Complex.ofReal_mul, ← this]
      rfl
    rw [e, mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]

/-- One candidate, §25.5 [sub:common-path-5] after (25.8) [eq:G102]: the density of the leading real
singular coordinates gives `exp(−(θt/8)n)` for the event `‖v₀ + √v R⁰G⁰(w · a)‖ ≤ e^{−3θt/4}`,
uniformly in the center `v₀`; here `v = h²(e^{−θt} − e^{−t})/u`. -/
theorem candidate_small {l : ℕ} [NeZero l] {ι : Type} [Fintype ι] [DecidableEq ι] {d : RespData l}
    {θ η t h u : ℝ} (hθ : 0 < θ ∧ θ ≤ 1 / 2) (hη : 0 < η ∧ 2000 * η ≤ θ) (hh : 0 < h) (hu : 1 ≤ u)
    (ht : 100 * (1 + Real.log u) ≤ θ * t) {cell : Site l → Option ι}
    (hc : ∀ i, ∃ x, cell x = some i) {w v₀ : Site l → ℂ} {V : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hV : ∀ a ∈ V, Real.exp (-(6 * η * t)) / h * ‖a‖ ≤ Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
      w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ)))) :
    stdGauss ι {a | Real.sqrt (l2sq (v₀ + (Rmat d * d.G) *ᵥ fun x => w x *
        ((Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) * cellField cell a x : ℝ)
          : ℂ))) ≤ Real.exp (-(3 * θ * t / 4))} ≤
      ENNReal.ofReal (Real.exp (-(θ * t / 8 * Module.finrank ℝ V))) := by
  have _ := hc
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hθt : 100 ≤ θ * t := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith) hθ.1.le
  have hηt : 2000 * (η * t) ≤ θ * t := by
    have := mul_le_mul_of_nonneg_right hη.2 ht0.le
    linarith
  have ht2 : 2 * (θ * t) ≤ t := by
    have := mul_le_mul_of_nonneg_right hθ.2 ht0.le
    linarith
  obtain ⟨U, hU⟩ := failJoint_map (Rmat d * d.G) cell w
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (-(6 * η * t)) / h := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) :=
    ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ div_pos (Real.exp_pos _) hh
  -- the variance is at least a quarter of its first part
  have hE : Real.exp (-(θ * t)) / 4 ≤ Real.exp (-(θ * t)) - Real.exp (-t) := by
    have h1 : Real.exp (-t) ≤ Real.exp (-(θ * t)) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_neg_one_lt_d9
    nlinarith [Real.exp_pos (-(θ * t))]
  have hσl : h * Real.exp (-(θ * t / 2)) / (2 * Real.exp (Real.log u / 2)) ≤ σ := by
    rw [hσ]
    refine Real.le_sqrt_of_sq_le ?_
    have e1 : Real.exp (-(θ * t / 2)) ^ 2 = Real.exp (-(θ * t)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (Real.log u / 2) ^ 2 = u := by
      rw [← Real.exp_natCast_mul]
      rw [show ((2 : ℕ) : ℝ) * (Real.log u / 2) = Real.log u by push_cast; ring, Real.exp_log hu0]
    rw [div_pow, mul_pow, mul_pow, e1, e2, div_le_div_iff₀ (by positivity) hu0]
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ h ^ 2 * (4 * u))
    linarith
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσl
  have hsmall := smallBall_of_protected U (WithLp.toLp 2 v₀) V s σ (Real.exp (-(3 * θ * t / 4)))
    hs0 hσ0 (Real.exp_pos _).le fun a ha => by
      rw [hs, hU, ← failJoint_lp]; exact hV a ha
  have hS : MeasurableSet {x : EuclideanSpace ℝ ι |
      ‖WithLp.toLp 2 v₀ + U x‖ ≤ Real.exp (-(3 * θ * t / 4))} :=
    (isClosed_le (Continuous.norm (continuous_const.add
      U.continuous_of_finiteDimensional)) continuous_const).measurableSet
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map (measurable_const_smul σ)
    (WithLp.measurable_toLp 2 _), Measure.map_apply ((measurable_const_smul σ).comp
      (WithLp.measurable_toLp 2 _)) hS] at hsmall
  have hset : {a : ι → ℝ | Real.sqrt (l2sq (v₀ + (Rmat d * d.G) *ᵥ fun x => w x *
        ((Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) * cellField cell a x : ℝ)
          : ℂ))) ≤ Real.exp (-(3 * θ * t / 4))} = ((fun x => σ • x) ∘ WithLp.toLp 2) ⁻¹'
        {x : EuclideanSpace ℝ ι | ‖WithLp.toLp 2 v₀ + U x‖ ≤ Real.exp (-(3 * θ * t / 4))} := by
    ext a
    have e : (fun x : Site l => w x * ((cellField cell
        (fun i => (σ • WithLp.toLp 2 a : EuclideanSpace ℝ ι) i) x : ℝ) : ℂ)) =
        fun x => w x * ((σ * cellField cell a x : ℝ) : ℂ) := by
      funext x
      have := failJoint_field_lin cell σ a (fun _ => 0) x
      simp only [add_zero, failJoint_field_zero] at this
      rw [← this]
      rfl
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Function.comp_apply, hU, e,
      ← WithLp.toLp_add, ← failJoint_lp, hσ]
  rw [hset]
  refine hsmall.trans (ENNReal.ofReal_le_ofReal ?_)
  have hq : Real.exp (-(3 * θ * t / 4)) / (s * σ) ≤ Real.exp (-(θ * t / 8)) := by
    rw [div_le_iff₀ (mul_pos hs0 hσ0)]
    have h1 : Real.exp (-(6 * η * t)) * Real.exp (-(θ * t / 2)) /
        (2 * Real.exp (Real.log u / 2)) ≤ s * σ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hσl hs0.le)
      rw [hs]; field_simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc Real.exp (-(3 * θ * t / 4)) * (2 * Real.exp (Real.log u / 2))
        ≤ Real.exp (-(3 * θ * t / 4)) * (Real.exp 1 * Real.exp (Real.log u / 2)) := by gcongr
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
  calc (Real.exp (-(3 * θ * t / 4)) / (s * σ)) ^ Module.finrank ℝ V
      ≤ Real.exp (-(θ * t / 8)) ^ Module.finrank ℝ V :=
        pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (mul_pos hs0 hσ0).le) hq _
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 1; ring

/-- The region `D_S` of the freezing, §25.5 [sub:common-path-5]: the sites within the scaled
distance `4t` of the region of the component. -/
def freezeReg {l : ℕ} [NeZero l] (h t : ℝ) (F : Finset (Site l)) : Finset (Site l) := by
  classical
  exact Finset.univ.filter fun x => ∃ s ∈ F, h * torusDist x s ≤ 4 * t

/-! ### Sizes for large `u` -/

/-- Powers of `u` are above every multiple of `1 + log u`, §25.5 [sub:common-path-5]. -/
private theorem failJoint_large (M a : ℝ) (ha : 0 < a) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    M * (1 + Real.log u) ≤ u ^ a := by
  have hc : 0 < 1 / (2 * (|M| + 1)) := by positivity
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1
    (((isLittleO_log_rpow_atTop ha).bound hc).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith [(le_max_right u₁ 2).trans hu]
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  have h3 : M * (1 + Real.log u) ≤ (|M| + 1) * (2 * Real.log u) :=
    mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by linarith) (by positivity)
  linarith

/-! ### Distances on the torus -/

/-- The triangle inequality for the scaled distance on the torus, §2 [sec:results]. -/
private theorem failJoint_tri {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 ≤ h) (x y z : Site l) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have hc : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  have ht : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [hc a b, hc b c, hc a c]
    refine (ZMod.natAbs_min_of_le_div_two l _ ((a - b).valMinAbs + (b - c).valMinAbs)
      (by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring)
      (ZMod.natAbs_valMinAbs_le _)).trans (Int.natAbs_add_le _ _)
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((ht x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((ht x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

/-- The distance on the torus is symmetric, §2 [sec:results]. -/
private theorem failJoint_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- At most `2m + 1` classes are within distance `m` of a class, §2 [sec:results]. -/
private theorem failJoint_cyc_ball {l : ℕ} [NeZero l] (x : ZMod l) (m : ℕ) (s : Finset (ZMod l))
    (hs : ∀ z ∈ s, cyclicDist x z ≤ m) : s.card ≤ 2 * m + 1 := by
  classical
  have h1 : ∀ z ∈ s, z ∈ ((Finset.range (m + 1)).image fun j : ℕ => x - (j : ZMod l)) ∪
      ((Finset.range m).image fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l)) := fun z hz => by
    have h2 := hs z hz
    unfold cyclicDist at h2
    rcases min_le_iff.1 h2 with h3 | h3
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x - z).val,
        Finset.mem_range.2 (by omega), ?_⟩)
      rw [ZMod.natCast_zmod_val]; ring
    · by_cases h0 : (z - x).val = 0
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩)
        rw [ZMod.val_eq_zero, sub_eq_zero] at h0
        rw [h0]; simp
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(z - x).val - 1,
          Finset.mem_range.2 (by omega), ?_⟩)
        rw [show (z - x).val - 1 + 1 = (z - x).val by omega, ZMod.natCast_zmod_val]; ring
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun j : ℕ => x - (j : ZMod l))
  have h3 := Finset.card_image_le (s := Finset.range m)
    (f := fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l))
  rw [Finset.card_range] at h2 h3
  omega

/-- A set in a ball of scaled radius `ρ ≥ h` has scaled area at most `9ρ²`, §2 [sec:results]. -/
private theorem failJoint_ball {l : ℕ} [NeZero l] {h ρ : ℝ} (hh : 0 < h) (hρ : h ≤ ρ) (x : Site l)
    (F : Finset (Site l)) (hF : ∀ z ∈ F, h * torusDist x z ≤ ρ) :
    h ^ 2 * (F.card : ℝ) ≤ 9 * ρ ^ 2 := by
  have hD : 1 ≤ ρ / h := (one_le_div hh).2 hρ
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.le_floor (by exact_mod_cast hD)
  have hmD : (m : ℝ) ≤ ρ / h := hm ▸ Nat.floor_le (by linarith)
  have hd : ∀ z ∈ F, torusDist x z ≤ m := fun z hz => by
    rw [hm]
    exact Nat.le_floor ((le_div_iff₀ hh).2 (by linarith [hF z hz]))
  have h1 : (F.image Prod.fst).card ≤ 2 * m + 1 := failJoint_cyc_ball x.1 m _ fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact le_trans (le_max_left _ _) (hd y hy)
  have h2 : (F.image Prod.snd).card ≤ 2 * m + 1 := failJoint_cyc_ball x.2 m _ fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact le_trans (le_max_right _ _) (hd y hy)
  have h3 : F.card ≤ (3 * m) * (3 * m) := by
    refine (Finset.card_le_card Finset.subset_product).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (h1.trans (by omega)) (h2.trans (by omega))
  have h4 : (F.card : ℝ) ≤ 9 * (ρ / h) ^ 2 := by
    refine (show (F.card : ℝ) ≤ 9 * (m : ℝ) ^ 2 by exact_mod_cast h3.trans_eq (by ring)).trans ?_
    gcongr
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg h)).trans_eq ?_
  field_simp

/-- For `T ≥ 2` the mesh of the physical path is at most `(5/4)√(u/M)`, (15.4)
[eq:dictionary]. -/
private theorem failJoint_mesh {u T M dd h : ℝ} (hu : 0 < u) (hT : 2 ≤ T)
    (hg : EdgeGrid u T M dd h) : h ≤ 5 / 4 * annH u M := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hw : annH u M ^ 2 = u / M := Real.sq_sqrt (by positivity)
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have e : h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 := by
    rw [hsq, hw]
    field_simp
  refine (pow_le_pow_iff_left₀ hh0.le (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← e]
  have h1 : Real.exp (-T) ≤ 9 / 25 := by
    have h2 : Real.exp (-T) ≤ Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1)]
  nlinarith [sq_nonneg h]

/-! ### The state before a return -/

/-- The operator with the residual of the surviving tiles is real symmetric,
§25.4 [sub:common-path-4]. -/
private theorem failJoint_real {l kt : ℕ} [NeZero l] [NeZero kt] {Ω : Type}
    {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω} {κ Ca u h T : ℝ} {A : Set Ω}
    {Fa : TileIndex kt kt → Finset (Site l)}
    {R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ} {BA : Ω → TileIndex kt kt → ℝ}
    (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 1 ≤ u) (hκ : 0 ≤ κ) (ω : Ω)
    (X : Finset (TileIndex kt kt)) : RealSym (tileOp (R ω) X) := by
  have h1 := (tilePt_size hR hu hκ ω X).1
  refine ⟨Anderson2D.hopping_isHermitian.sub h1.1, fun x z => ?_⟩
  have h2 : (tilePt (R ω) X x z).im = 0 := h1.2 x z
  have h3 : (Anderson2D.hopping l x z).im = 0 := by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  rw [show tileOp (R ω) X = Anderson2D.hopping l - tilePt (R ω) X from rfl, Matrix.sub_apply,
    Complex.sub_im, h2, h3, sub_zero]

/-- The state before a return is a positive solution, §25.5 [sub:common-path-5]. -/
private theorem failJoint_src {l : ℕ} [NeZero l] {p : GoodPar} {m₀ : ℂ} {e κ ε α u h E t : ℝ}
    {m : ℕ} {C : ℕ → ℝ} {H : Matrix (Site l) (Site l) ℂ} {Z : Site l → ℝ} {d : RespData l}
    (hH : RealSym H) (hd : RetState p m₀ e κ ε α m C u h E t H Z d) :
    Anderson2D.Stage.SrcRoot d := by
  have hu : 0 < u := by linarith [hd.scale.base.size]
  have hZ : RealSym (respHam' H Z) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have hβ : 0 < d.β := by
    rw [hd.size.2]
    have := hd.scale.base.mesh.1
    positivity
  have hm : 0 < d.m := hd.size.1 ▸ hu
  obtain ⟨hL, hC⟩ := Anderson2D.Stage.conjPassiveCol_lap d
    ⟨hβ, hm, respHam' H Z, E, hZ, hd.root, hd.res⟩
  refine ⟨hm, hβ, fun x => hd.root.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hd.res]
    exact hd.root.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- The cap of the state before a return, §25.5 [sub:common-path-5]. -/
private theorem failJoint_cap {l : ℕ} [NeZero l] {p : GoodPar} {m₀ : ℂ} {e κ ε α u h E t : ℝ}
    {m : ℕ} {C : ℕ → ℝ} {H : Matrix (Site l) (Site l) ℂ} {Z : Site l → ℝ} {d : RespData l}
    (hy : ∀ x, 0 < d.y x) (hα : 0 ≤ α * t)
    (hd : RetState p m₀ e κ ε α m C u h E t H Z d) (x z : Site l) :
    ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t) := by
  have h0 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
  have h1 := (Real.log_le_iff_le_exp (by positivity)).1 (hd.good.cap x z)
  have h2 : Real.exp (α * t / 2) ≤ Real.exp (α * t) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The state before a return for a larger range parameter. -/
private theorem failJoint_mono {l : ℕ} [NeZero l] {p : GoodPar} {m₀ : ℂ} {e κ ε ε' α u h E t : ℝ}
    {m : ℕ} {C : ℕ → ℝ} {H : Matrix (Site l) (Site l) ℂ} {Z : Site l → ℝ} {d : RespData l}
    (hε : 0 < ε) (he : ε ≤ ε') (hd : RetState p m₀ e κ ε α m C u h E t H Z d) :
    RetState p m₀ e κ ε' α m C u h E t H Z d := by
  have hT : 0 ≤ upT u := by
    have : 0 ≤ u := by linarith [hd.scale.base.size]
    unfold upT; positivity
  exact ⟨hd.scale.mono hε he hT, hd.time, hd.good, hd.native, hd.root, hd.res, hd.size, hd.sites⟩

/-! ### The component of a failure -/

/-- The set of the sites within `4t` of the region, §25.5 [sub:common-path-5]. -/
private theorem failJoint_mem {l : ℕ} [NeZero l] {h t : ℝ} {F : Finset (Site l)} {x : Site l} :
    x ∈ freezeReg h t F ↔ ∃ s ∈ F, h * torusDist x s ≤ 4 * t := by
  classical
  simp [freezeReg]

/-- (25.3) [eq:G97] for an eligible component of active tiles: its rank and its number of tiles are
at most `tu^{−.0001}`, its residual has first norm at most `u^C`, and the region of the freezing
has scaled area at most `u^{2κ+2}`. -/
private theorem failJoint_comp (κ Ca : ℝ) (hκ : 3 ≤ κ) : ∃ C u₀ : ℝ, 0 < C ∧ 36 ≤ u₀ ∧
    ∀ (l kt : ℕ) [NeZero l] [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h t : ℝ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X S : Finset (TileIndex kt kt)), u₀ ≤ u → 0 < h → h ≤ 1 → 1 ≤ t → t ≤ u →
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A → (∀ a ∈ X, 0 < actCh A R BA ω a) →
      EligComp u h t Fa (actCh A R BA ω) X S →
      ((tilePt (R ω) S).rank : ℝ) ≤ t * u ^ (-(0.0001 : ℝ)) ∧
      (S.card : ℝ) ≤ t * u ^ (-(0.0001 : ℝ)) ∧ (S.card : ℝ) ≤ u ∧
      ∑ x, ∑ z, ‖tilePt (R ω) S x z‖ ≤ u ^ C ∧
      h ^ 2 * ((freezeReg h t (tileReg Fa S)).card : ℝ) ≤ u ^ (2 * κ + 2) := by
  classical
  obtain ⟨C, u₁, hC, H⟩ := comp_rank κ (max Ca 0) (by linarith) (le_max_right _ _)
  refine ⟨C, max u₁ 36, hC, le_max_right _ _, ?_⟩
  intro l kt _ _ Ω mp _ μ u h t A Fa R BA ω X S hu hh hh1 ht htu hR hω hact hS
  have hu36 : 36 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hR' : TileSum mp μ κ (max Ca 0) u h (upT u) A Fa R BA :=
    { hR with
      charge := ⟨hR.charge.1, fun ω hω a => (hR.charge.2 ω hω a).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold upT; positivity))⟩ }
  obtain ⟨h1, h2, h3⟩ := H l kt Ω mp μ u h A Fa R BA ((le_max_left _ _).trans hu) hh hh1 hR' ω hω
    S t ht htu hS.2
  have hcard : (S.card : ℝ) ≤ t * u ^ (-(0.0001 : ℝ)) := by
    have hne : ∀ a ∈ S, R ω a ≠ 0 := fun a ha h0 => by
      have h4 := hact a (Anderson2D.Inner.graphs_subset hS.1 ha)
      rw [actCh, ite_eq_right fun h5 => h5.2 h0] at h4
      exact lt_irrefl _ h4
    refine le_trans (le_of_eq ?_) h2
    rw [Nat.subtype_card S fun a => ⟨fun ha => ⟨ha, hne a ha⟩, fun ha => ha.1⟩]
  have hcu : (S.card : ℝ) ≤ u := by
    refine hcard.trans ?_
    have h4 : u ^ (-(0.0001 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
    calc t * u ^ (-(0.0001 : ℝ)) ≤ t * 1 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ u := by linarith
  refine ⟨h1, hcard, hcu, h3, ?_⟩
  have hκu : 4 * u ≤ u ^ κ := by
    have h5 : u ^ (3 : ℝ) ≤ u ^ κ := Real.rpow_le_rpow_of_exponent_le hu1 hκ
    have h6 : u ^ (3 : ℝ) = u ^ 3 := by exact_mod_cast Real.rpow_natCast u 3
    rw [h6] at h5
    nlinarith [mul_pos hu0 hu0]
  -- the enlarged region of one tile
  have hone : ∀ a, h ^ 2 * ((freezeReg h t (Fa a)).card : ℝ) ≤ 36 * u ^ (2 * κ) := fun a => by
    obtain ⟨x₀, hx₀⟩ := hR.near.1 a
    refine (failJoint_ball hh (ρ := 2 * u ^ κ) (by linarith) x₀ _ fun z hz => ?_).trans_eq ?_
    · obtain ⟨s, hs, hzs⟩ := failJoint_mem.1 hz
      have h5 := failJoint_tri hh.le x₀ s z
      rw [failJoint_comm s z] at h5
      have h6 := (hR.near.2 a a x₀ hx₀ s hs).1
      rw [show indexDist a a = 0 by simp [indexDist, Anderson2D.cyclicDist], Nat.cast_zero,
        add_zero, mul_one] at h6
      linarith
    · rw [two_mul κ, Real.rpow_add hu0]; ring
  have hsub : freezeReg h t (tileReg Fa S) ⊆ S.biUnion fun a => freezeReg h t (Fa a) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := failJoint_mem.1 hx
    obtain ⟨a, ha, hsa⟩ := Finset.mem_biUnion.1 hs
    exact Finset.mem_biUnion.2 ⟨a, ha, failJoint_mem.2 ⟨s, hsa, hxs⟩⟩
  have h7 : ((freezeReg h t (tileReg Fa S)).card : ℝ) ≤
      ∑ a ∈ S, ((freezeReg h t (Fa a)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc h ^ 2 * ((freezeReg h t (tileReg Fa S)).card : ℝ)
      ≤ h ^ 2 * ∑ a ∈ S, ((freezeReg h t (Fa a)).card : ℝ) :=
        mul_le_mul_of_nonneg_left h7 (sq_nonneg h)
    _ = ∑ a ∈ S, h ^ 2 * ((freezeReg h t (Fa a)).card : ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ S, 36 * u ^ (2 * κ) := Finset.sum_le_sum fun a _ => hone a
    _ = S.card * (36 * u ^ (2 * κ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ u * (u * u ^ (2 * κ)) := by gcongr
    _ = u ^ (2 * κ + 2) := by
        rw [Real.rpow_add hu0, Real.rpow_two]; ring

/-- The Ward identity, column by column, at a positive solution, §25.5 [sub:common-path-5]. -/
private theorem failJoint_ward {l : ℕ} [NeZero l] {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    (x : Site l) : ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 = d.y x := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = (Anderson2D.Stage.realL d).map Complex.ofReal - Complex.I • 1 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hCu : IsUnit d.C.det := by
    by_contra h
    rw [nonsing_inv_apply_not_isUnit _ h, hM] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp at this
  have hMC : M * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hCu
  have hward : ∀ v, l2sq v = (star (M *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hLH : ((Anderson2D.Stage.realL d).map Complex.ofReal).IsHermitian := by
      refine IsHermitian.ext fun x z => ?_
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hL.apply]
    have e2 : (star (((Anderson2D.Stage.realL d).map Complex.ofReal) *ᵥ v) ⬝ᵥ v).im = 0 := by
      have h := hLH.im_star_dotProduct_mulVec_self v
      rw [star_mulVec, hLH.eq, ← dotProduct_mulVec]
      exact h
    have e3 : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul, sub_dotProduct,
      smul_dotProduct, e3, Complex.sub_im, e2, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  have h1 : M *ᵥ (d.C *ᵥ Pi.single x 1) = Pi.single x 1 := by
    rw [mulVec_mulVec, hMC, one_mulVec]
  have h2 := hward (d.C *ᵥ Pi.single x 1)
  rw [h1, ← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h2
  have h3 : ∀ z, ‖d.C.col x z‖ ^ 2 = d.β * d.y x * (d.β * d.y z * ‖d.G z x‖ ^ 2) := fun z => by
    have e : d.C.col x z =
        (d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * d.G z x * (Real.sqrt (d.y x) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy x).le]
    ring
  have h4 : (d.C.col x x).im = d.β * d.y x * d.y x := by
    have e : d.C.col x x =
        (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) := rfl
    have e' : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have e'' : (d.G x x).im = d.y x := by rw [← hν x]; rfl
    rw [e, show (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) =
        ((d.β * d.y x : ℝ) : ℂ) * d.G x x by push_cast; rw [← e']; ring,
      Complex.im_ofReal_mul, e'']
  have h5 : l2sq (d.C.col x) = d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 := by
    unfold l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => h3 z
  rw [h5, h4] at h2
  exact mul_left_cancel₀ (mul_pos hβ (hy x)).ne' h2

/-- The map `f ↦ R⁰G⁰f` from the first norm: `‖R⁰G⁰f‖ ≤ a^{1/2}∑|f_x|` for entries at most `a`,
§25.5 [sub:common-path-5]. -/
private theorem failJoint_rg {l : ℕ} [NeZero l] {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    {a : ℝ} (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ a) (f : Site l → ℂ) :
    Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ f)) ≤ Real.sqrt a * ∑ x, ‖f x‖ := by
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hcol : ∀ x, Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ Pi.single x 1)) ≤ Real.sqrt a := fun x => by
    refine Real.sqrt_le_sqrt ?_
    have h1 : l2sq ((Rmat d * d.G) *ᵥ Pi.single x 1) = d.y x := by
      rw [← failJoint_ward hd x]
      unfold l2sq
      refine Finset.sum_congr rfl fun b _ => ?_
      have e : ((Rmat d * d.G) *ᵥ Pi.single x 1) b =
          ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) * d.G b x := by
        rw [mulVec_single_one]
        unfold Rmat
        exact diagonal_mul _ _ _ _
      rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_pos hd.2.1 (hy b)).le]
    have h2 : d.y x ≤ ‖d.G x x‖ := by
      rw [← hd.2.2.2.1 x]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 := one_div_pos.2 (hy x)
    rw [h1]
    linarith [hcap x x]
  have e : f = ∑ x, f x • (Pi.single x 1 : Site l → ℂ) := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  rw [failJoint_lp]
  have e2 : WithLp.toLp 2 ((Rmat d * d.G) *ᵥ f) = ∑ x, f x •
      WithLp.toLp 2 ((Rmat d * d.G) *ᵥ (Pi.single x 1 : Site l → ℂ)) := by
    conv_lhs => rw [e]
    rw [mulVec_sum, WithLp.toLp_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mulVec_smul, WithLp.toLp_smul]
  rw [e2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_smul, ← failJoint_lp, mul_comm]
  exact mul_le_mul_of_nonneg_right (hcol x) (norm_nonneg _)

/-- The projection at a site depends on the cell of the site only, §25.5 [sub:common-path-5]. -/
private theorem failJoint_mean {l : ℕ} [NeZero l] {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    {cell : Site l → Option ι} {cell' : Site l → Option ι'} {x : Site l}
    (hx : ∀ y, cell y = cell x ↔ cell' y = cell' x) (w : Site l → ℂ) :
    cellMean cell w x = cellMean cell' w x := by
  unfold cellMean
  have e : Nat.card {y // cell y = cell x} = Nat.card {y // cell' y = cell' x} :=
    Nat.card_congr (Equiv.subtypeEquivRight hx)
  rw [e]
  refine congrArg (fun z => z / _) (Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : cell y = cell x
  · rw [ite_eq_left h, ite_eq_left ((hx y).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hx y).2 h')]

/-- The sets of a permitted list have scaled area at most one, §25.5 [sub:common-path-5]. -/
private theorem failJoint_list {l k : ℕ} [NeZero l] {h u cs Cs : ℝ} (hh : 0 < h) (hh3 : h ≤ 1 / 3)
    {𝒬 : Site l → Finset (Finset (Site l))} {c : Site l} {L : Fin k → Finset (Site l)}
    (hL : IsList h u cs Cs 𝒬 c L) (i : Fin k) : h ^ 2 * ((L i).card : ℝ) ≤ 1 := by
  obtain ⟨z, hz, -⟩ := hL.2.2.2.2
  refine (failJoint_ball hh hh3 (z i) (L i) fun x hx => ?_).trans (by norm_num)
  have h1 : listMat L x i ≠ 0 := by
    have h2 : 0 < (L i).card := Finset.card_pos.2 ⟨x, hx⟩
    simp only [listMat, hx, ite_true]
    positivity
  have h3 : 5 / 4 * h * (torusDist x (z i) : ℝ) ≤ 1 / 8 := hz x i h1
  rw [failJoint_comm]
  have h4 : 0 ≤ h * torusDist x (z i) := by positivity
  linarith

/-! ### The candidate of a failure -/

/-- The sizes of §25.5 [sub:common-path-5] for large `u`, on the interval of times of a return. -/
private theorem failJoint_rows {α θ κ C₁ : ℝ} (hα : 0 < α) (hαθ : α ≤ θ / 10 ^ 9)
    (hθ : θ ≤ 1 / 1000) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁) : ∃ U : ℝ, 36 ≤ U ∧
    ∀ (l : ℕ) [NeZero l] (u h E t ε : ℝ), U ≤ u → 0 < ε → ε ≤ 1 → NatScale ε l u h E (upT u) →
      u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u →
      (1 ≤ t ∧ t ≤ u ∧ 2 ≤ upT u) ∧
      (10 ^ 6 * (1 + Real.log u) ≤ α * t ∧ 10 ^ 9 * (α * t) ≤ θ * t ∧ 1000 * (θ * t) ≤ t) ∧
      u ^ C₁ ≤ Real.exp (α * t) ∧ u ^ (2 * κ + 2) ≤ Real.exp (θ * t / 100) ∧
      Real.log ((l : ℝ) ^ 2) ≤ 28 * u := by
  obtain ⟨u₃, hu₃, HL⟩ := failJoint_large ((10 ^ 6 + C₁ + 1000 * (2 * κ + 2)) / α) 0.00016
    (by norm_num)
  refine ⟨max u₃ 36, le_max_right _ _, ?_⟩
  intro l _ u h E t ε hu hε0 hε1 hs ht1 ht2
  have hu36 : 36 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hP : (10 ^ 6 + C₁ + 1000 * (2 * κ + 2)) * (1 + Real.log u) ≤ α * t := by
    have h1 := (HL u ((le_max_left _ _).trans hu)).trans ht1
    rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
    linarith
  have hP1 : 10 ^ 6 * (1 + Real.log u) ≤ α * t :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hP
  have hP2 : C₁ * Real.log u ≤ α * t :=
    le_trans (mul_le_mul (by linarith) (by linarith) hlu (by linarith)) hP
  have hP3 : 1000 * (2 * κ + 2) * Real.log u ≤ α * t :=
    le_trans (mul_le_mul (by linarith) (by linarith) hlu (by linarith)) hP
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith) hα.le
  have hαt : 10 ^ 9 * (α * t) ≤ θ * t := by
    have := mul_le_mul_of_nonneg_right hαθ ht0.le
    linarith
  have hθt : 1000 * (θ * t) ≤ t := by
    have := mul_le_mul_of_nonneg_right hθ ht0.le
    linarith
  have hTu : upT u ≤ u := hs.clock.trans (mul_le_of_le_one_left hu0.le hε1)
  refine ⟨⟨by linarith, ht2.trans hTu, ?_⟩, ⟨hP1, hαt, hθt⟩, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    unfold upT; linarith
  · rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 (by linarith)
  · have h1 := hs.base.log_le
    have hh0 := hs.base.mesh.1
    have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
    have h2 := (Real.log_le_iff_le_exp (by positivity)).2 hs.side.2
    rw [Real.log_mul hh0.ne' hl0.ne'] at h2
    rw [one_div, Real.log_inv] at h1
    rw [Real.log_pow]
    push_cast
    linarith

/-- The column and its approximation `w = G⁰ξ₀` on a part `U` of the region `D`,
§25.5 [sub:common-path-5] before (25.8) [eq:G102]: `‖W − w‖ ≤ e^{−s/3}` from the sup norm of
`W − G⁰ξ` on `D` and the second part of the norm of `ξ − ξ₀`. -/
private theorem failJoint_near {l : ℕ} [NeZero l] {G : Matrix (Site l) (Site l) ℂ}
    {W ξ ξ₀ : Site l → ℂ} {D U : Finset (Site l)} {h s t : ℝ} (hs : 10000 ≤ s) (hst : s ≤ t)
    (hU : U ⊆ D) (hD : h ^ 2 * (D.card : ℝ) ≤ Real.exp (s / 100))
    (h1 : ∀ x ∈ D, ‖W x - (G *ᵥ ξ) x‖ ≤ Real.exp (-(2 * s / 5)))
    (h2 : h ^ 2 * ∑ x ∈ D, ‖(G *ᵥ (ξ - ξ₀)) x‖ ^ 2 ≤ Real.exp (-(4 * t))) :
    h ^ 2 * ∑ x ∈ U, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2 ≤ Real.exp (-(2 * s / 3)) := by
  obtain ⟨v, hv⟩ : ∃ v, v = G *ᵥ (ξ - ξ₀) := ⟨_, rfl⟩
  have hG0 : ∀ x, (G *ᵥ ξ₀) x = (G *ᵥ ξ) x - v x := fun x => by
    rw [hv, mulVec_sub, Pi.sub_apply, sub_sub_cancel]
  rw [← hv] at h2
  have h3 : Real.exp (-(2 * s / 5)) ^ 2 = Real.exp (-(4 * s / 5)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : ∀ x ∈ D, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2 ≤
      2 * Real.exp (-(4 * s / 5)) + 2 * ‖v x‖ ^ 2 := fun x hx => by
    have h5 : ‖W x - (G *ᵥ ξ₀) x‖ ≤ Real.exp (-(2 * s / 5)) + ‖v x‖ := by
      rw [hG0 x, ← sub_add]
      exact (norm_add_le _ _).trans (add_le_add_left (h1 x hx) _)
    rw [← h3]
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
    nlinarith [sq_nonneg (Real.exp (-(2 * s / 5)) - ‖v x‖)]
  have h5 : h ^ 2 * (D.card : ℝ) * Real.exp (-(4 * s / 5)) ≤
      Real.exp (s / 100) * Real.exp (-(4 * s / 5)) :=
    mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
  have h6 : Real.exp (-(4 * t)) ≤ Real.exp (s / 100) * Real.exp (-(4 * s / 5)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h7 : 4 * (Real.exp (s / 100) * Real.exp (-(4 * s / 5))) ≤ Real.exp (-(2 * s / 3)) := by
    calc 4 * (Real.exp (s / 100) * Real.exp (-(4 * s / 5)))
        ≤ Real.exp (s / 100) * (Real.exp (s / 100) * Real.exp (-(4 * s / 5))) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s / 100)]) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc h ^ 2 * ∑ x ∈ U, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2
      ≤ h ^ 2 * ∑ x ∈ D, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hU
          fun _ _ _ => sq_nonneg _) (sq_nonneg h)
    _ ≤ h ^ 2 * ∑ x ∈ D, (2 * Real.exp (-(4 * s / 5)) + 2 * ‖v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h4) (sq_nonneg h)
    _ = 2 * ((h ^ 2 * (D.card : ℝ)) * Real.exp (-(4 * s / 5))) +
          2 * (h ^ 2 * ∑ x ∈ D, ‖v x‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ _ := by linarith

/-- The first norm of `1_Dqv` for a potential `|q| ≤ 2h²`, by Cauchy–Schwarz on the region `D`,
§25.5 [sub:common-path-5]. -/
private theorem failJoint_first {l : ℕ} [NeZero l] {D : Finset (Site l)} {h a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {q : Site l → ℝ} {v ψ : Site l → ℂ} (hq : ∀ x, |q x| ≤ 2 * h ^ 2)
    (hψ : ∀ x, ψ x = if x ∈ D then (q x : ℂ) * v x else 0) (hD : h ^ 2 * (D.card : ℝ) ≤ a ^ 2)
    (hv : h ^ 2 * ∑ x ∈ D, ‖v x‖ ^ 2 ≤ b ^ 2) : ∑ x, ‖ψ x‖ ≤ 2 * (a * b) := by
  classical
  have h1 : ∑ x, ‖ψ x‖ = ∑ x ∈ D, ‖ψ x‖ :=
    (Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by
      rw [hψ, ite_eq_right hx, norm_zero]).symm
  have h2 : ∀ x ∈ D, ‖ψ x‖ ≤ 2 * h ^ 2 * ‖v x‖ := fun x hx => by
    rw [hψ, ite_eq_left hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq x) (norm_nonneg _)
  have h3 : (∑ x ∈ D, ‖v x‖) ^ 2 ≤ D.card * ∑ x ∈ D, ‖v x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have h4 : h ^ 2 * ∑ x ∈ D, ‖v x‖ ≤ a * b := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (h ^ 2 * ∑ x ∈ D, ‖v x‖) ^ 2 = h ^ 2 * h ^ 2 * (∑ x ∈ D, ‖v x‖) ^ 2 := by ring
      _ ≤ h ^ 2 * h ^ 2 * (D.card * ∑ x ∈ D, ‖v x‖ ^ 2) := by gcongr
      _ = (h ^ 2 * (D.card : ℝ)) * (h ^ 2 * ∑ x ∈ D, ‖v x‖ ^ 2) := by ring
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hD hv (by positivity) (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  calc ∑ x, ‖ψ x‖ ≤ ∑ x ∈ D, 2 * h ^ 2 * ‖v x‖ := h1.trans_le (Finset.sum_le_sum h2)
    _ = 2 * (h ^ 2 * ∑ x ∈ D, ‖v x‖) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := by linarith

/-- The last bound of (25.8) [eq:G102] passes from the source `ξ` to a member `ξ₀` of the net. -/
private theorem failJoint_out {l : ℕ} [NeZero l] {d : RespData l}
    (hd : Anderson2D.Stage.SrcRoot d) {α t h s : ℝ}
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) {ξ ξ₀ : Site l → ℂ} {q : Site l → ℝ}
    {D : Finset (Site l)} (hs : 10000 ≤ s) (hst : s ≤ t) (hα : α * t ≤ s / 100)
    (hD : h ^ 2 * (D.card : ℝ) ≤ Real.exp (s / 100)) (hq : ∀ x, |q x| ≤ 2 * h ^ 2)
    (h1 : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
      ξ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ) x else 0)) ≤ Real.exp (-(4 * s / 5)))
    (h2 : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ (ξ - ξ₀))) ≤ Real.exp (-(2 * t)))
    (h3 : h ^ 2 * ∑ x ∈ D, ‖(d.G *ᵥ (ξ - ξ₀)) x‖ ^ 2 ≤ Real.exp (-(4 * t))) :
    Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
      ξ₀ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ₀) x else 0)) ≤ Real.exp (-(3 * s / 4)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = ξ - ξ₀ := ⟨_, rfl⟩
  rw [← hg] at h2 h3
  have hG0 : ∀ x, (d.G *ᵥ ξ₀) x = (d.G *ᵥ ξ) x - (d.G *ᵥ g) x := fun x => by
    rw [hg, mulVec_sub, Pi.sub_apply, sub_sub_cancel]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Site l → ℂ, ∀ x, ψ x =
      if x ∈ D then (q x : ℂ) * (d.G *ᵥ g) x else 0 := ⟨_, fun _ => rfl⟩
  have hsplit : (fun x => ξ₀ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ₀) x else 0) =
      (fun x => ξ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ) x else 0) - g - ψ := by
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, hψ, hG0 x, hg, Pi.sub_apply]
    split_ifs <;> ring
  have h4 := failJoint_first (a := Real.exp (s / 200)) (b := Real.exp (-(2 * t)))
    (Real.exp_pos _).le (Real.exp_pos _).le hq hψ
    (hD.trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring))
    (h3.trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring))
  have h5 := failJoint_rg hd hcap ψ
  have hsq : Real.sqrt (Real.exp (α * t)) = Real.exp (α * t / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  rw [hsq] at h5
  have h8 : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ ψ)) ≤ 2 * Real.exp (-(4 * s / 5)) := by
    refine (h5.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)).trans ?_
    rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) two_pos.le
  have h9 : Real.exp (-(2 * t)) ≤ Real.exp (-(4 * s / 5)) := Real.exp_le_exp.2 (by linarith)
  have h10 : 4 * Real.exp (-(4 * s / 5)) ≤ Real.exp (-(3 * s / 4)) := by
    calc 4 * Real.exp (-(4 * s / 5)) ≤ Real.exp (s / 100) * Real.exp (-(4 * s / 5)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s / 100)])
            (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [failJoint_lp] at h1 h2 h8
  rw [hsplit, mulVec_sub, mulVec_sub, failJoint_lp, WithLp.toLp_sub, WithLp.toLp_sub]
  refine ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans ?_
  linarith

/-- (25.8) [eq:G102] for a member of a net, at two states on one section: `d` with the failure of
the component `S`, and the base `d'`. One of the vectors `ξ₀` of a net at the base gives with
`w = G⁰ξ₀` the two conditions of the candidate on a permitted list and
`‖R⁰G⁰(ξ₀ + (Z⁰ − Z)1_D w)‖ ≤ e^{−3θt/4}`. The potentials differ on `D_S` by at most
`2h²e^{−7θt/16}`. -/
theorem fail_contain (Cc : ℝ) (hCc : 0 < Cc) : ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 1000 → ∃ cl cρ : ℝ, 0 < cl ∧ cl ≤ 1 ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧
    ∀ (p : GoodPar) (k : ℕ) (κ Ca : ℝ) (C : ℕ → ℝ) (α Cf : ℝ), p.O.Holds → 0 ∈ p.low →
      0 ≤ p.q → p.q < 1 → 120 ≤ k → 4 * k ≤ p.k → 3 ≤ κ → Monotone C → (∀ j, 1 ≤ C j) →
      TestExp k (1 / 200) θ α → α ≤ θ / 10 ^ 9 → 1 ≤ Cf → ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (Ω : Type) (mp : MeasurableSpace Ω)
      [MeasurableSpace Ω] (μ : Measure Ω) (u M dd h t e e' : ℝ) (m₀ : ℂ) (A : Set Ω)
      (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X S : Finset (TileIndex kt kt)) (Z Z' : Site l → ℝ) (d d' : RespData l)
      (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l)))
      (𝒩 : Finset (Site l → ℂ)),
      let D := freezeReg h t (tileReg Fa S)
      EdgeGrid u (upT u) M dd h → annH u M ≤ 1 / 200 →
      5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l →
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A →
      (∀ a ∈ X, 0 < actCh A R BA ω a) → EligComp u h t Fa (actCh A R BA ω) X S →
      RetState p m₀ e κ ε α (k + 10) C u h (4 - dd) t (tileOp (R ω) X) Z d →
      RetState p m₀ e' κ ε α (k + 10) C u h (4 - dd) t (tileOp (R ω) X) Z' d' →
      ChartsGood N Cc u M dd net Z → ChartFam Cf cρ h t cell net 𝒬 →
      (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) →
      (∀ x, |Z' x - Z x| ≤ 2 * h ^ 2 * Real.exp (-(7 * θ * t / 16))) →
      (∀ x ∉ D, Z' x ≠ Z x → ∀ s ∈ tileReg Fa S, Real.exp (4 * t) ≤ h * torusDist x s) →
      ¬ Success d (tilePt (R ω) S) (tileReg Fa S) θ t (-(2 * Real.log h)) →
      (∀ j, (∃ s ∈ tileReg Fa S, h * torusDist j s ≤ 10 * Real.exp (3 * t)) →
        ∀ (μ' : ℝ) (W' : Site l → ℂ), 0 ≤ μ' → μ' ≤ Real.exp (t / 2) →
          ∑ x, ‖(Pi.single j (μ' : ℂ) - tilePt (R ω) S *ᵥ W' : Site l → ℂ) x‖ ≤ Real.exp (t / 2) →
          ∃ ξ₀ ∈ 𝒩, pairSq d' h D (Pi.single j (μ' : ℂ) - tilePt (R ω) S *ᵥ W' - ξ₀) ≤
            Real.exp (-(4 * t))) →
      ∃ ξ₀ ∈ 𝒩, ∃ c ∈ net, (∃ s ∈ tileReg Fa S, h * torusDist c s ≤ 1 / 2) ∧
        ∃ L : Fin ⌊cl * t⌋₊ → Finset (Site l), IsList h u cs Cs 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d'.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d'.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * t / 100)) ∧
          (∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d'.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * t / 50000))} : ℝ)
            ≤ Real.exp (-(θ * t / 3))) ∧
          Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ fun x =>
            ξ₀ x + if x ∈ D then ((Z' x - Z x : ℝ) : ℂ) * (d'.G *ᵥ ξ₀) x else 0)) ≤
              Real.exp (-(3 * θ * t / 4)) := by
  classical
  obtain ⟨cs, Cs, hcs, hCs, FL⟩ := fail_list Cc hCc
  refine ⟨cs, Cs, hcs, hCs, fun θ hθ hθ1 => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, η = θ / 100000 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, FL⟩ := FL θ η hη0 hη.le hθ1
  refine ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, ?_⟩
  intro p k κ Ca C α Cf hO hlow hq0 hq1 hk hkp hκ hC hC1 hexp hαθ hCf
  have hα : 0 < α := hexp.cap.1
  obtain ⟨ε₁, hε₁, FL⟩ := FL (5 * α) (by positivity) (by rw [hη]; linarith) Cf hCf
  obtain ⟨ε₂, hε₂, TD⟩ := return_test_decay p hO hlow ⟨hq0, hq1⟩ k ⟨hk, hkp⟩ κ Ca hκ C hC hC1 θ α
    hexp
  obtain ⟨C₁, u₁, hC₁, hu₁, CR⟩ := failJoint_comp κ Ca hκ
  obtain ⟨u₂, hu₂, DO⟩ := diff_outputs θ (2 * κ + 2) ⟨hθ, hθ1⟩
  obtain ⟨u₃, hu₃, HL⟩ := failJoint_rows (κ := κ) (C₁ := C₁) hα hαθ hθ1 (by linarith) hC₁.le
  obtain ⟨U, hU⟩ : ∃ U, U = max (max u₁ u₂) u₃ := ⟨_, rfl⟩
  have hU0 : 0 < U := by rw [hU]; exact lt_max_of_lt_right (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε₁ ε₂) (min 1 (1 / U)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεa : ε ≤ ε₁ := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ε₂ := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ 1 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ 1 / U := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, ?_⟩
  intro l kt N _ _ _ Ω mp _ μ u M dd h t e e' m₀ A Fa R BA ω X S Z Z' d d' cell net 𝒬 𝒩 D hg hann
    hN5 hN8 hNl hR hω hact hS hd hd' hCG hfam hcell hZ hfar hfail hnet
  -- the sizes
  have hs := hd.scale
  have hUu : U ≤ u := by
    have h1 := (one_div_le_one_div_of_le hε0 hεd).trans hs.large
    rwa [one_div_one_div] at h1
  rw [hU] at hUu
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hUu)
  have hu2' : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hUu)
  have hu36 : 36 ≤ u := hu₁.trans hu1'
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨hh0, hh1⟩ := hs.base.mesh
  obtain ⟨⟨ht1, htu, hT2⟩, ⟨hP1, hαt, hθt⟩, hCα, hAexp, hl2⟩ := HL l u h (4 - dd) t ε
    ((le_max_right _ _).trans hUu) hε0 hεc hs hd.time.1 hd.time.2
  have ht0 : 0 < t := by linarith
  have hηt : η * t = θ * t / 100000 := by rw [hη]; ring
  have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hann0 : h ≤ 1 / 3 := by linarith [failJoint_mesh hu0 hT2 hg]
  -- the component
  obtain ⟨-, -, -, hsum, harea⟩ := CR l kt Ω mp μ u h t A Fa R BA ω X S hu1' hh0 hh1 ht1 htu hR hω
    hact hS
  have hκ0 : 0 ≤ κ := by linarith
  have hH := failJoint_real hR hu1 hκ0 ω X
  have hsrc := failJoint_src hH hd
  have hsrc' := failJoint_src hH hd'
  have hcap := failJoint_cap hsrc.2.2.1 (by positivity) hd
  have hcap' := failJoint_cap hsrc'.2.2.1 (by positivity) hd'
  have hF : (tileReg Fa S).Nonempty := by
    obtain ⟨a, ha⟩ := Anderson2D.Inner.graphs_nonempty hS.1
    obtain ⟨x, hx⟩ := hR.near.1 a
    exact ⟨x, Finset.mem_biUnion.2 ⟨a, ha, hx⟩⟩
  have hsupp : ∀ x z, tilePt (R ω) S x z ≠ 0 → x ∈ tileReg Fa S ∧ z ∈ tileReg Fa S := by
    intro x z hxz
    rw [tilePt, Matrix.sum_apply] at hxz
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
    have h1 := hR.support ω a x z hne
    exact ⟨Finset.mem_biUnion.2 ⟨a, ha, h1.1⟩, Finset.mem_biUnion.2 ⟨a, ha, h1.2⟩⟩
  -- the column of the failure
  obtain ⟨j, μ', W, ξ, hW⟩ := fail_column hsrc hh0 (tilePt_size hR hu1 hκ0 ω S).1 hF hsupp
    ⟨hα, by linarith⟩ (by linarith) hcap (hsum.trans hCα) hfail
  have hSX : S ⊆ X := Anderson2D.Inner.graphs_subset hS.1
  -- its list
  obtain ⟨c, hc, hcs', L, hL, hLW⟩ := FL l kt N u M dd h t μ' j Fa (R ω) X S Z d W ξ cell net 𝒬
    (hs.mono hε0 hεa (by unfold upT; positivity)) hg hann hd.time.1 hd.time.2 hN5 hN8 hNl
    (hR.support ω) hSX (fun x hx z hz => by
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨hbX, hbS⟩ := Finset.mem_sdiff.1 hb
      exact comps_apart Fa hS.1 ha hbX hbS hxa hzb)
    hsrc hd.size.2 hd.res (fun x => by
      have h1 := one_div_pos.2 (hsrc.2.2.1 x)
      have h2 := hcap x x
      rw [hsrc.2.2.2.1 x]
      have h3 : Real.exp (α * t) ≤ Real.exp (5 * α * t) :=
        Real.exp_le_exp.2 (by nlinarith [mul_pos hα ht0])
      linarith) hCG hcell hfam hW
  -- the two outputs at the base
  have hDc : D = freezeReg h t (tileReg Fa S) := rfl
  have hdec := TD l kt Ω mp μ u h (4 - dd) t e m₀ A Fa R BA ω X S Z d hR hω
    (failJoint_mono hε0 hεb hd)
  obtain ⟨hO1, hO2⟩ := DO l u h t α μ' (tileOp (R ω) X) (tilePt (R ω) S) (4 - dd) Z Z' d d'
    (tileReg Fa S) D j W ξ hu2' hh0 hh1 hl2 hd.time.1 hα (by linarith) hsrc hsrc' hd.size.2
    (by rw [hd'.size.2, hd.size.2]) hd.res hd'.res hcap hcap' hdec hW harea hZ hfar
  -- the member of the net
  have h5α : Real.exp (5 * α * t) ≤ Real.exp (t / 2) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨ξ₀, hξ₀, hpair⟩ := hnet j hW.near μ' W hW.coef.1.le (hW.coef.2.trans h5α) (by
    rw [← hW.src]; exact hW.size.2.trans h5α)
  rw [← hW.src] at hpair
  obtain ⟨g, hgd⟩ : ∃ g, g = ξ - ξ₀ := ⟨_, rfl⟩
  rw [← hgd] at hpair
  have hpa : Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ g)) ≤ Real.exp (-(2 * t)) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * -(2 * t) = -(4 * t) by push_cast; ring]
    refine le_trans ?_ hpair
    exact le_add_of_nonneg_right (by positivity)
  have hpb : h ^ 2 * ∑ x ∈ D, ‖(d'.G *ᵥ g) x‖ ^ 2 ≤ Real.exp (-(4 * t)) := by
    refine le_trans ?_ hpair
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => sq_nonneg _)
  -- the area
  have hareaD : h ^ 2 * (D.card : ℝ) ≤ Real.exp (θ * t / 100) := harea.trans hAexp
  have hLD : ∀ i, L i ⊆ D := fun i x hx => by
    obtain ⟨s, hsF, hs1⟩ := hcs'
    refine failJoint_mem.2 ⟨s, hsF, ?_⟩
    have h1 := failJoint_tri hh0.le x c s
    rw [failJoint_comm x c] at h1
    linarith [(hLW i x hx).2.2.1]
  have hUD : Finset.univ.biUnion L ⊆ D := Finset.biUnion_subset.2 fun i _ => hLD i
  have hw := failJoint_near (G := d'.G) (W := W) (ξ := ξ) (ξ₀ := ξ₀) (h := h) (s := θ * t) (t := t)
    (by linarith) (by linarith) hUD hareaD (fun x hx => (hO1 x hx).trans_eq (by ring_nf))
    (by rw [← hgd]; exact hpb)
  -- the cells that occur
  obtain ⟨I, hI⟩ : ∃ I, I = Finset.univ.image cell := ⟨_, rfl⟩
  obtain ⟨cell', hcell'⟩ : ∃ cell' : Site l → Option {i // i ∈ I}, ∀ x, cell' x =
      some ⟨cell x, hI ▸ Finset.mem_image_of_mem cell (Finset.mem_univ x)⟩ := ⟨_, fun _ => rfl⟩
  have hiff : ∀ x y, cell' x = cell' y ↔ cell x = cell y := fun x y => by
    rw [hcell', hcell', Option.some_inj, Subtype.mk.injEq]
  have hmean : ∀ x, cellMean cell' (d'.G *ᵥ ξ₀) x =
      cellMean (fun y => some (cell y)) (d'.G *ᵥ ξ₀) x := fun x =>
    failJoint_mean (fun y => by rw [hiff, Option.some_inj]) _
  have h2η : 2 * η * t = θ * t / 50000 := by rw [hη]; ring
  obtain ⟨hc1, hc2⟩ := candidate_rows (θ := θ) (η := η) (t := t) (h := h)
    ⟨hη0, by rw [hη]; linarith⟩
    (by linarith) (by linarith) hh0 (cell := cell') (L := L)
    (fun i x hx => ⟨by rw [hcell']; exact Option.some_ne_none _, fun y hxy =>
      (hfam.mass c (L i) (hL.1 i)).2 x hx y ((hiff x y).1 hxy)⟩) hL.2.1
    (failJoint_list hh0 hann0 hL) (by
      refine (Nat.floor_le (by positivity)).trans ?_
      have h1 : cl * t ≤ t := by nlinarith
      have h2 : u ≤ Real.exp (θ * t / 1000) := by
        rw [← Real.log_le_iff_le_exp hu0]; linarith
      linarith) (W := W) (w := d'.G *ᵥ ξ₀)
    (fun i x hx => ⟨(hLW i x hx).1, fun y hxy => (hLW i x hx).2.2.2 y ((hiff x y).1 hxy)⟩)
    (hw.trans_eq (by ring_nf))
  simp only [hmean, h2η] at hc1 hc2
  refine ⟨ξ₀, hξ₀, c, hc, hcs', L, hL, hLD, hc1, hc2, ?_⟩
  refine (failJoint_out hsrc' hcap' (ξ := ξ) (ξ₀ := ξ₀) (q := fun x => Z' x - Z x) (D := D)
    (s := θ * t) (by linarith) (by linarith) (by linarith) hareaD (fun x => (hZ x).trans ?_)
    (hO2.trans_eq (by ring_nf)) (by rw [← hgd]; exact hpa) (by rw [← hgd]; exact hpb)).trans_eq
    (by ring_nf)
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))

/-! ### The net of a component at the base -/

/-- The net of §25.5 [sub:common-path-5] for one eligible component at the state of the base: its
logarithm is at most `C(t + t·tu^{−.0001} + log u)`, and it contains a vector within `e^{−2t}` of
every source `ξ` of a failure. -/
private theorem failJoint_net (Cc κ Ca : ℝ) (hCc : 0 < Cc) (hκ : 3 ≤ κ) : ∃ C U : ℝ, 0 < C ∧
    36 ≤ U ∧ ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (Ω : Type) (mp : MeasurableSpace Ω)
      [MeasurableSpace Ω] (μ : Measure Ω) (u M dd h t e α ε : ℝ) (m₀ : ℂ) (p : GoodPar) (m : ℕ)
      (Cj : ℕ → ℝ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X S : Finset (TileIndex kt kt)) (Z : Site l → ℝ) (d : RespData l)
      (net : Finset (Site l)), U ≤ u → 0 < α → α ≤ 1 / 100 → 0 < ε → ε ≤ 1 / U → 1 ≤ t → t ≤ u →
      EdgeGrid u (upT u) M dd h → 5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l →
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A → (∀ a ∈ X, 0 < actCh A R BA ω a) →
      EligComp u h t Fa (actCh A R BA ω) X S →
      RetState p m₀ e κ ε α m Cj u h (4 - dd) t (tileOp (R ω) X) Z d →
      ChartsGood N Cc u M dd net Z → (∀ x, ∃ c ∈ net, h * torusDist c x ≤ 1 / 2) →
      ∃ 𝒩 : Finset (Site l → ℂ),
        (𝒩.card : ℝ) ≤ Real.exp (C * (t + t * (t * u ^ (-(0.0001 : ℝ))) + Real.log u)) ∧
        ∀ j, (∃ s ∈ tileReg Fa S, h * torusDist j s ≤ 10 * Real.exp (3 * t)) →
          ∀ (μ' : ℝ) (W' : Site l → ℂ), 0 ≤ μ' → μ' ≤ Real.exp (t / 2) →
            ∑ x, ‖(Pi.single j (μ' : ℂ) - tilePt (R ω) S *ᵥ W' : Site l → ℂ) x‖ ≤
              Real.exp (t / 2) →
            ∃ ξ₀ ∈ 𝒩, pairSq d h (freezeReg h t (tileReg Fa S))
              (Pi.single j (μ' : ℂ) - tilePt (R ω) S *ᵥ W' - ξ₀) ≤ Real.exp (-(4 * t)) := by
  classical
  obtain ⟨C, u₁, hC, -, RN⟩ := range_net (2 * κ + 90) (2 * κ + 2)
  obtain ⟨ε₁, hε₁, QH⟩ := quotient_holder Cc (2 * κ + 2) hCc
  obtain ⟨C₂, u₂, -, hu₂, CR⟩ := failJoint_comp κ Ca hκ
  obtain ⟨U, hU⟩ : ∃ U, U = max (max u₁ u₂) (1 / ε₁) := ⟨_, rfl⟩
  have hU36 : 36 ≤ U := hU ▸ hu₂.trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C, U, hC, hU36, ?_⟩
  intro l kt N _ _ _ Ω mp _ μ u M dd h t e α ε m₀ p m Cj A Fa R BA ω X S Z d net hUu hα hα1 hε0 hεU
    ht1 htu hg hN5 hN8 hNl hR hω hact hS hd hCG hdense
  have hεa : ε ≤ ε₁ := by
    refine hεU.trans ?_
    rw [one_div_le (by linarith) hε₁, hU]
    exact le_max_right _ _
  have hu36 : 36 ≤ u := hU36.trans hUu
  rw [hU] at hUu
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hUu)
  have hu2' : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hUu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨hh0, hh1⟩ := hd.scale.base.mesh
  obtain ⟨hrk, -, hcu, -, harea⟩ := CR l kt Ω mp μ u h t A Fa R BA ω X S hu2' hh0 hh1 ht1 htu hR hω
    hact hS
  have hsrc := failJoint_src (failJoint_real hR hu1 hκ0 ω X) hd
  have hcap := failJoint_cap hsrc.2.2.1 (by positivity) hd
  obtain ⟨N₀, hN₀, -, hN₀'⟩ := site_net (Fa := Fa) ⟨hh0, hh1⟩ hu1 hκ0 ht1
    (tileReg_area hR hu1 hκ0 ⟨hh0, hh1⟩) (fun a x hx y hy => by
      have h6 := (hR.near.2 a a x hx y hy).1
      rwa [show indexDist a a = 0 by simp [indexDist, Anderson2D.cyclicDist], Nat.cast_zero,
        add_zero, mul_one] at h6) S
  have hNc : (N₀.card : ℝ) ≤ Real.exp ((2 * κ + 90) * (t + Real.log u)) := by
    refine hN₀.trans ?_
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
    calc (S.card : ℝ) * (9 * u ^ (2 * κ) * Real.exp (80 * t))
        ≤ Real.exp (Real.log u) * (Real.exp 8 * Real.exp (Real.log u * (2 * κ)) *
            Real.exp (80 * t)) := by
          rw [Real.exp_log hu0, ← Real.rpow_def_of_pos hu0]
          gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_nonneg hκ0 (by linarith : (0 : ℝ) ≤ t)]
  have hreal : ∀ a, RealSym (R ω a) := fun a => by
    have h1 := (tilePt_size hR hu1 hκ0 ω {a}).1
    rwa [tilePt, Finset.sum_singleton] at h1
  have hsep : ∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S),
      Real.exp (10 * t) < h * torusDist x z := fun x hx z hz => by
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hbX, hbS⟩ := Finset.mem_sdiff.1 hb
    exact comps_apart Fa hS.1 ha hbX hbS hxa hzb
  obtain ⟨𝒩, h𝒩, hnet⟩ := RN l u h t (t * u ^ (-(0.0001 : ℝ))) α (tilePt (R ω) S) d
    (freezeReg h t (tileReg Fa S)) N₀
    (Finset.univ.filter fun j => ∃ s ∈ tileReg Fa S, h * torusDist j s ≤ 10 * Real.exp (3 * t))
    hu1' hh0 hh1 hd.time.1 hα hα1 hsrc hcap harea (tilePt_size hR hu1 hκ0 ω S).1 hrk hNc
    fun j hj => by
      have hj' := (Finset.mem_filter.1 hj).2
      obtain ⟨y, hy, hjy⟩ := hN₀' j hj'
      refine ⟨y, hy, fun o p' hop hker => ?_⟩
      exact QH l kt N u M dd h t α Fa (R ω) X S Z d net (freezeReg h t (tileReg Fa S)) o p' j y
        (hd.scale.mono hε0 hεa (by unfold upT; positivity)) hg hd.time.1 hd.time.2 hN5 hN8 hNl hα
        hα1 hreal (hR.support ω) (Anderson2D.Inner.graphs_subset hS.1) hsep hsrc hd.size.2 hd.res
        hcap hCG hdense harea hop hker hj' hjy
  exact ⟨𝒩, h𝒩, fun j hj => hnet j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩

/-! ### The probability of the candidates of one component -/

/-- The union over the net of §25.5 [sub:common-path-5]: the cell coordinates `a` for which some
member of the net satisfies (25.8) [eq:G102] with the potential `q − √v a` on `D` have
Gaussian measure at most the size of the net times `exp(−(θt/8)c₂k/log(2 + k))`. -/
private theorem failJoint_set {l k : ℕ} [NeZero l] {ι : Type} [Fintype ι]
    {θ α t h u Cf cρ cs Cs c₂ Hs : ℝ} (hθ : 0 < θ ∧ θ ≤ 1 / 1000) (hα : 0 < α ∧ α ≤ θ / 10 ^ 9)
    (hh : 0 < h ∧ h ≤ 1 / 3) (hu : 1 ≤ u) (ht : 1 ≤ t) (ht1 : 100 * (1 + Real.log u) ≤ θ * t)
    (ht2 : 1000 + 8 * Real.log (2 + Cf + t) ≤ θ / 100000 * t) (hCf : 1 ≤ Cf)
    (hk : 1 ≤ k ∧ (k : ℝ) ≤ t) {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) {cell : Site l → ℕ}
    {net : Finset (Site l)} {𝒬 : Site l → Finset (Finset (Site l))}
    (hfam : ChartFam Cf cρ h t cell net 𝒬) {D : Finset (Site l)} {cellS : Site l → Option ι}
    (hc : ∀ i, ∃ x, cellS x = some i)
    (hc1 : ∀ x y, cellS x ≠ none → (cellS y = cellS x ↔ cell y = cell x))
    (hc2 : ∀ x, (∀ y, cell y = cell x → y ∈ D) → cellS x ≠ none) (hc3 : ∀ x ∉ D, cellS x = none)
    {near : Site l → Prop}
    (hlist : ∀ c ∈ net, near c → ∀ L : Fin k → Finset (Site l), IsList h u cs Cs 𝒬 c L →
      SpanOK d (listMat L) c₂ (Real.exp (-(θ * t / 50000))) Hs) (q : Site l → ℝ)
    (𝒩 : Finset (Site l → ℂ)) :
    stdGauss ι {a | ∃ ξ₀ ∈ 𝒩, ∃ c ∈ net, near c ∧
        ∃ L : Fin k → Finset (Site l), IsList h u cs Cs 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * t / 100)) ∧
          (∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * t / 50000))} : ℝ)
            ≤ Real.exp (-(θ * t / 3))) ∧
          Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x => ξ₀ x + if x ∈ D then
            ((q x - Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) *
              cellField cellS a x : ℝ) : ℂ) * (d.G *ᵥ ξ₀) x else 0)) ≤
              Real.exp (-(3 * θ * t / 4))} ≤
      ENNReal.ofReal (𝒩.card * Real.exp (-(θ * t / 8 * (c₂ * (k / Real.log (2 + k)))))) := by
  classical
  obtain ⟨η, hη⟩ : ∃ η, η = θ / 100000 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos hθ.1 (by norm_num)
  have h2η : 2 * η * t = θ * t / 50000 := by rw [hη]; ring
  have hθt : 0 ≤ θ * t := mul_nonneg hθ.1.le (by linarith)
  -- one member of the net
  have hone : ∀ ξ₀ : Site l → ℂ, stdGauss ι {a | ∃ c ∈ net, near c ∧
        ∃ L : Fin k → Finset (Site l), IsList h u cs Cs 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * t / 100)) ∧
          (∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * t / 50000))} : ℝ)
            ≤ Real.exp (-(θ * t / 3))) ∧
          Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x => ξ₀ x + if x ∈ D then
            ((q x - Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) *
              cellField cellS a x : ℝ) : ℂ) * (d.G *ᵥ ξ₀) x else 0)) ≤
              Real.exp (-(3 * θ * t / 4))} ≤
      ENNReal.ofReal (Real.exp (-(θ * t / 8 * (c₂ * (k / Real.log (2 + k)))))) := by
    intro ξ₀
    by_cases hgood : ∃ c ∈ net, near c ∧
        ∃ L : Fin k → Finset (Site l), IsList h u cs Cs 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * t / 100)) ∧
          ∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * t / 50000))} : ℝ)
            ≤ Real.exp (-(θ * t / 3))
    · obtain ⟨c, hcn, hnear, L, hL, hLD, h1, h2⟩ := hgood
      have hin : ∀ i, ∀ x ∈ L i, cellS x ≠ none := fun i x hx =>
        hc2 x fun y hy => hLD i ((hfam.mass c (L i) (hL.1 i)).2 x hx y hy.symm)
      have hmean : ∀ i, ∀ x ∈ L i, cellMean cellS (d.G *ᵥ ξ₀) x =
          cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x := fun i x hx =>
        failJoint_mean (fun y => by rw [hc1 x y (hin i x hx), Option.some_inj]) _
      have hs := hlist c hcn hnear L hL
      rw [← h2η] at hs
      obtain ⟨V, hV1, hV2⟩ := singular_space (θ := θ) (η := η) (α := α) (C := Cf) (c₂ := c₂)
        (w := d.G *ᵥ ξ₀) ⟨hη0, by rw [hη]; linarith [hθ.1]⟩ ⟨hα.1, by rw [hη]; linarith [hα.2]⟩
        (by rw [hη]; exact ht2) hh.1 hCf ht hd hcap hc hk (L := L)
        (fun i x hx => ⟨hin i x hx, fun y hxy =>
          (hfam.mass c (L i) (hL.1 i)).2 x hx y ((hc1 x y (hin i x hx)).1 hxy.symm).symm⟩)
        hL.2.1 (fun i => ⟨(hfam.mass c (L i) (hL.1 i)).1, failJoint_list hh.1 hh.2 hL i⟩) hs
        (by
          refine le_trans (le_of_eq ?_) h1
          refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
          rw [hmean i x hi])
        (fun i => by
          refine le_trans (le_of_eq ?_) (h2 i)
          rw [h2η]
          refine congrArg (fun n : ℕ => h ^ 2 * (n : ℝ))
            (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_))
          exact and_congr_right fun hx => by rw [hmean i x hx])
      -- the affine map on the coordinates
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) :=
        ⟨_, rfl⟩
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Site l → ℂ, ∀ x, v₁ x =
          ξ₀ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ₀) x else 0 := ⟨_, fun _ => rfl⟩
      have hV3 : ∀ a ∈ V, Real.exp (-(6 * η * t)) / h * ‖a‖ ≤
          Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
            (-(d.G *ᵥ ξ₀)) x * ((cellField cellS (fun i => a i) x : ℝ) : ℂ))) := fun a ha => by
        refine (hV2 a ha).trans_eq ?_
        have e : (fun x => (-(d.G *ᵥ ξ₀)) x * ((cellField cellS (fun i => a i) x : ℝ) : ℂ)) =
            -fun x => (d.G *ᵥ ξ₀) x * ((cellField cellS (fun i => a i) x : ℝ) : ℂ) := by
          funext x
          rw [Pi.neg_apply, Pi.neg_apply, neg_mul]
        rw [e, mulVec_neg]
        unfold l2sq
        simp only [Pi.neg_apply, norm_neg]
      have h3 := candidate_small (v₀ := (Rmat d * d.G) *ᵥ v₁) ⟨hθ.1, by linarith [hθ.2]⟩
        ⟨hη0, by rw [hη]; linarith [hθ.1]⟩ hh.1 hu ht1 hc hV3
      refine (measure_mono ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left hV1 (by positivity))))))
      rintro a ⟨-, -, -, -, -, -, -, -, h4⟩
      refine le_trans (le_of_eq ?_) h4
      rw [← hσ, ← mulVec_add]
      refine congrArg (fun f => Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ f))) (funext fun x => ?_)
      rw [Pi.add_apply, hv₁, Pi.neg_apply]
      by_cases hx : x ∈ D
      · rw [ite_eq_left hx, ite_eq_left hx]
        push_cast
        ring
      · have h5 : cellField cellS a x = 0 := by
          unfold cellField
          rw [hc3 x hx]
        rw [ite_eq_right hx, ite_eq_right hx, h5]
        simp
    · refine (measure_mono_null (fun a ha => hgood ?_) measure_empty).le.trans zero_le
      obtain ⟨c, hcn, hnear, L, hL, hLD, h1, h2, -⟩ := ha
      exact ⟨c, hcn, hnear, L, hL, hLD, h1, h2⟩
  calc _ ≤ ∑ ξ₀ ∈ 𝒩, _ := by
        refine le_trans (measure_mono fun a ha => ?_) (measure_biUnion_finset_le 𝒩 _)
        obtain ⟨ξ₀, hξ₀, h1⟩ := ha
        exact Set.mem_iUnion₂.2 ⟨ξ₀, hξ₀, h1⟩
    _ ≤ ∑ ξ₀ ∈ 𝒩, ENNReal.ofReal (Real.exp (-(θ * t / 8 * (c₂ * (k / Real.log (2 + k)))))) :=
        Finset.sum_le_sum fun ξ₀ _ => hone ξ₀
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-! ### The exponent of one component -/

/-- The gain of the small ball against the net of §25.5 [sub:common-path-5] for large `u`: the
ratios of `t`, `t·tu^{−.0001}` and `log u` to `t²/log(2 + t)` tend to zero. -/
private theorem failJoint_gain {θ c₂ cl CN Cf : ℝ} (hθ : 0 < θ) (hc₂ : 0 < c₂) (hcl : 0 < cl)
    (hcl1 : cl ≤ 1) (hCN : 0 < CN) (hCf : 1 ≤ Cf) : ∃ U : ℝ, 36 ≤ U ∧ ∀ u t : ℝ, U ≤ u →
      u ^ (0.00016 : ℝ) ≤ t → t ≤ u →
      100 * (1 + Real.log u) ≤ θ * t ∧
      1000 + 8 * Real.log (2 + Cf + t) ≤ θ / 100000 * t ∧
      (1 ≤ ⌊cl * t⌋₊ ∧ (⌊cl * t⌋₊ : ℝ) ≤ t) ∧
      CN * (t + t * (t * u ^ (-(0.0001 : ℝ))) + Real.log u) +
          -(θ * t / 8 * (c₂ * ((⌊cl * t⌋₊ : ℝ) / Real.log (2 + (⌊cl * t⌋₊ : ℝ))))) ≤
        -(θ * c₂ * cl / 32 * (t ^ 2 / Real.log (2 + t))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = θ * c₂ * cl / 32 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 6 * CN / c + 1 + 2 / cl + 100 / θ +
      (1008 + 8 * (3 + Cf)) / (θ / 100000) := ⟨_, rfl⟩
  have k1 : 0 < 6 * CN / c := by positivity
  have k2 : 0 < 2 / cl := by positivity
  have k3 : 0 < 100 / θ := by positivity
  have k4 : 0 < (1008 + 8 * (3 + Cf)) / (θ / 100000) := by positivity
  obtain ⟨u₁, -, H₁⟩ := failJoint_large K 0.00016 (by norm_num)
  obtain ⟨u₂, -, H₂⟩ := failJoint_large K 0.0001 (by norm_num)
  refine ⟨max (max u₁ u₂) 36, le_max_right _ _, fun u t hu ht htu => ?_⟩
  have hu36 : 36 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h1 := (H₁ u ((le_max_left _ _).trans ((le_max_left _ _).trans hu))).trans ht
  have h2 := H₂ u ((le_max_right _ _).trans ((le_max_left _ _).trans hu))
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + Real.log u := ⟨_, rfl⟩
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ L := by linarith
  rw [← hL] at h1 h2 ⊢
  -- every constant is absorbed
  have habs : ∀ a b : ℝ, 0 < b → a / b ≤ K → a * L ≤ b * t := fun a b hb hab => by
    have h3 : a / b * L ≤ t := (mul_le_mul_of_nonneg_right hab (by linarith)).trans h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h3
    linarith
  have g1 : 6 * CN * L ≤ c * t := habs _ _ hc0 (by rw [hK]; linarith)
  have g2 : L ≤ t := by
    have := habs 1 1 one_pos (by rw [hK, div_one]; linarith)
    linarith
  have g3 : 2 * L ≤ cl * t := habs _ _ hcl (by rw [hK]; linarith)
  have g4 : 100 * L ≤ θ * t := habs _ _ hθ (by rw [hK]; linarith)
  have g5 : (1008 + 8 * (3 + Cf)) * L ≤ θ / 100000 * t :=
    habs _ _ (by positivity) (by rw [hK]; linarith)
  have ht0 : 0 < t := by linarith
  refine ⟨g4, ?_, ?_⟩
  · have h3 : Real.log (2 + Cf + t) ≤ (3 + Cf) + Real.log u := by
      have h4 : 2 + Cf + t ≤ (3 + Cf) * u := by nlinarith
      refine (Real.log_le_log (by linarith) h4).trans ?_
      rw [Real.log_mul (by positivity) hu0.ne']
      linarith [Real.log_le_self (by linarith : (0 : ℝ) ≤ 3 + Cf)]
    have h5 : (1008 + 8 * (3 + Cf)) * 1 ≤ (1008 + 8 * (3 + Cf)) * L :=
      mul_le_mul_of_nonneg_left hL1 (by linarith)
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊cl * t⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : (n : ℝ) ≤ t := by
    rw [hn]
    exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left ht0.le hcl1)
  have hn2 : cl * t / 2 ≤ n := by
    have := Nat.lt_floor_add_one (cl * t)
    rw [← hn] at this
    linarith
  refine ⟨⟨hn ▸ Nat.le_floor (by push_cast; linarith), hn1⟩, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (2 + t) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb1 : 0 < Real.log (2 + (n : ℝ)) := Real.log_pos (by linarith)
  have hb2 : Real.log (2 + (n : ℝ)) ≤ b := hb ▸ Real.log_le_log (by linarith) (by linarith)
  have hb0 : 0 < b := hb1.trans_le hb2
  have hbL : b ≤ 2 * L := by
    rw [hb]
    refine (Real.log_le_log (by linarith) (by linarith : 2 + t ≤ 2 * u)).trans ?_
    rw [Real.log_mul two_ne_zero hu0.ne']
    linarith [Real.log_two_lt_d9]
  rw [← hb]
  -- the gain
  have hg1 : 2 * (c * (t ^ 2 / b)) ≤ θ * t / 8 * (c₂ * ((n : ℝ) / Real.log (2 + (n : ℝ)))) := by
    have h3 : cl * t / 2 / b ≤ (n : ℝ) / Real.log (2 + (n : ℝ)) := by gcongr
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 hc₂.le) (by positivity))
    rw [hc]; field_simp; ring
  -- the net
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = u ^ (-(0.0001 : ℝ)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.rpow_pos_of_pos hu0 _
  have hρ1 : 6 * CN * L * ρ ≤ c := by
    have h3 : K * L * ρ ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_right h2 hρ0.le
      have h5 : u ^ (0.0001 : ℝ) * ρ = 1 := by
        rw [hρ, ← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
      linarith
    have h6 : 6 * CN / c * L * ρ ≤ K * L * ρ := by
      have : 6 * CN / c ≤ K := by rw [hK]; linarith
      gcongr
    have h7 : 6 * CN / c * L * ρ = 6 * CN * L * ρ / c := by ring
    rw [h7] at h6
    exact (div_le_one hc0).1 (h6.trans h3)
  have hnet : CN * (t + t * (t * ρ) + Real.log u) ≤ c * (t ^ 2 / b) := by
    rw [← mul_div_assoc, le_div_iff₀ hb0]
    have h3 : CN * (t + t * (t * ρ) + Real.log u) * b ≤
        CN * (t + t * (t * ρ) + t) * (2 * L) := by
      have : Real.log u ≤ t := by linarith
      gcongr
    have h4 : 6 * CN * L * t ≤ c * t * t := mul_le_mul_of_nonneg_right g1 ht0.le
    have h5 : 6 * CN * L * ρ * t ^ 2 ≤ c * t ^ 2 := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg t)
    nlinarith
  rw [← hρ, ← hc]
  linarith

/-! ### The cells of the regions -/

/-- The cells contained in disjoint regions `D_j`, §25.5 [sub:common-path-5]: the coordinates of all
regions together split into those of the single regions. -/
private theorem failJoint_cells {l : ℕ} [NeZero l] {J : Type}
    (cell : Site l → ℕ) (D : J → Finset (Site l))
    (hD : ∀ j j' x, x ∈ D j → x ∈ D j' → j = j') : ∃ (I : J → Finset ℕ)
      (cS : ∀ j, Site l → Option {i // i ∈ I j}) (cA : Site l → Option (Σ j, {i // i ∈ I j})),
      (∀ j i, ∃ x, cS j x = some i) ∧ (∀ p, ∃ x, cA x = some p) ∧
      (∀ j x y, cS j x ≠ none → (cS j y = cS j x ↔ cell y = cell x)) ∧
      (∀ j x, (∀ y, cell y = cell x → y ∈ D j) → cS j x ≠ none) ∧
      (∀ j, ∀ x ∉ D j, cS j x = none) ∧
      (∀ x y, cell y = cell x → cA y = cA x) ∧
      (∀ x p, cA x = some p → x ∈ D p.1) ∧
      ∀ j, ∀ x ∈ D j, ∀ a : (Σ j, {i // i ∈ I j}) → ℝ,
        cellField cA a x = cellField (cS j) (fun i => a ⟨j, i⟩) x := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : J → Finset ℕ, ∀ j i, i ∈ I j ↔
      (∃ x, cell x = i) ∧ ∀ x, cell x = i → x ∈ D j :=
    ⟨fun j => (Finset.univ.image cell).filter fun i => ∀ x, cell x = i → x ∈ D j, fun j i => by
      simp⟩
  obtain ⟨cS, hcS⟩ : ∃ cS : ∀ j, Site l → Option {i // i ∈ I j}, ∀ j x i,
      cS j x = some i ↔ (i : ℕ) = cell x := by
    refine ⟨fun j x => if h : cell x ∈ I j then some ⟨cell x, h⟩ else none, fun j x i => ?_⟩
    beta_reduce
    split_ifs with h
    · rw [Option.some_inj, Subtype.ext_iff, eq_comm]
    · exact ⟨fun h1 => by simp at h1, fun h1 => (h (h1 ▸ i.property)).elim⟩
  have hmem : ∀ j (i : {i // i ∈ I j}) x, (i : ℕ) = cell x → x ∈ D j := fun j i x h =>
    ((hI j i).1 i.property).2 x h.symm
  obtain ⟨cA, hcA⟩ : ∃ cA : Site l → Option (Σ j, {i // i ∈ I j}), ∀ x p,
      cA x = some p ↔ (p.2 : ℕ) = cell x := by
    refine ⟨fun x => if h : ∃ j, cell x ∈ I j then some ⟨h.choose, cell x, h.choose_spec⟩ else none,
      fun x p => ?_⟩
    beta_reduce
    split_ifs with h
    · rw [Option.some_inj]
      constructor
      · rintro rfl; rfl
      · intro h1
        have h2 : h.choose = p.1 := hD _ _ x
          (hmem _ ⟨cell x, h.choose_spec⟩ x rfl) (hmem _ p.2 x h1)
        obtain ⟨j, i⟩ := p
        obtain ⟨j', hj'⟩ : ∃ j', j' = h.choose := ⟨_, rfl⟩
        have h3 : cell x ∈ I j' := hj' ▸ h.choose_spec
        have h4 : (⟨h.choose, ⟨cell x, h.choose_spec⟩⟩ : Σ j, {i // i ∈ I j}) =
            ⟨j', ⟨cell x, h3⟩⟩ := by
          subst hj'; rfl
        rw [h4]
        have h5 : j' = j := hj'.trans h2
        subst h5
        exact congrArg (Sigma.mk j') (Subtype.ext h1.symm)
    · exact ⟨fun h1 => by simp at h1, fun h1 => (h ⟨p.1, h1 ▸ p.2.property⟩).elim⟩
  have hsome : ∀ j x, cS j x ≠ none → ∃ i, cS j x = some i := fun j x h =>
    Option.ne_none_iff_exists'.1 h
  refine ⟨I, cS, cA, fun j i => ?_, fun p => ?_, fun j x y hx => ?_, fun j x hx => ?_,
    fun j x hx => ?_, fun x y hxy => ?_, fun x p hp => hmem _ p.2 x ((hcA x p).1 hp),
    fun j x hx a => ?_⟩
  · obtain ⟨x, hx⟩ := ((hI j i).1 i.property).1
    exact ⟨x, (hcS j x i).2 hx.symm⟩
  · obtain ⟨x, hx⟩ := ((hI p.1 p.2).1 p.2.property).1
    exact ⟨x, (hcA x p).2 hx.symm⟩
  · obtain ⟨i, hi⟩ := hsome j x hx
    rw [hi, hcS, ← (hcS j x i).1 hi, eq_comm]
  · have h1 : cell x ∈ I j := (hI j _).2 ⟨⟨x, rfl⟩, hx⟩
    rw [(hcS j x ⟨cell x, h1⟩).2 rfl]
    exact Option.some_ne_none _
  · by_contra h
    obtain ⟨i, hi⟩ := hsome j x h
    exact hx (hmem j i x ((hcS j x i).1 hi))
  · refine Option.ext fun p => ?_
    rw [hcA, hcA, hxy]
  · -- the two expansions on `D_j`
    by_cases hn : cS j x = none
    · have h1 : cA x = none := by
        by_contra h
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h
        have h2 := (hcA x p).1 hp
        have h3 : p.1 = j := hD _ _ x (hmem _ p.2 x h2) hx
        obtain ⟨j', i⟩ := p
        subst h3
        rw [(hcS j' x i).2 h2] at hn
        exact Option.some_ne_none i hn
      unfold cellField
      rw [h1, hn]
    · obtain ⟨i, hi⟩ := hsome j x hn
      have h1 := (hcS j x i).1 hi
      have h2 : cA x = some ⟨j, i⟩ := (hcA x ⟨j, i⟩).2 h1
      have h3 : Nat.card {y // cA y = some ⟨j, i⟩} = Nat.card {y // cS j y = some i} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun y => by rw [hcA, hcS])
      unfold cellField
      rw [h2, hi]
      simp only [h3]

/-- The guards of (25.5) [eq:G99] at the end `t` of an interval, for the surviving tiles `X`: the
state before the return, the chart event, the values of the increment from `θt` on the cells, and
the retained span (25.4) [eq:G98] of every list of the family near a surviving tile. -/
structure FailGuard {l kt n N : ℕ} [NeZero l] [NeZero kt] [NeZero N] {Ωs : Fin (n + 1) → Type}
    (p : GoodPar) (m₀ : ℂ) (e κ ε α θ : ℝ) (m : ℕ) (C : ℕ → ℝ) (u M dd h t Cc cs Cs cl c₂ Hs : ℝ)
    (g : GridNodes n) (n₀ ka k₁ : ℕ) (Fa : TileIndex kt kt → Finset (Site l))
    (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l)))
    (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (X : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The point lies in the domain of the positive root. -/
  dom : nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp R X) (4 - dd) (1 / u)
  /-- The state before the return. -/
  state : RetState p m₀ e κ ε α m C u h (4 - dd) t (tileOp R X) (nativeX g (1 / u) n₀ k₁ ω)
    (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω)
  /-- The chart event. -/
  charts : ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)
  /-- The guard on the cells. -/
  cells : ∀ x, |∑ y, if cell y = cell x then
      nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
    h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ)
  /-- The lists near the surviving tiles. -/
  lists : ∀ c ∈ net, (∃ s ∈ tileReg Fa X, h * torusDist c s ≤ 1 / 2) →
    ∀ L : Fin ⌊cl * t⌋₊ → Finset (Site l), IsList h u cs Cs 𝒬 c L →
      SpanOK (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω) (listMat L) c₂
        (Real.exp (-(θ * t / 50000))) Hs

/-! ### The event of the failures -/

section Event

variable {l kt n N : ℕ} [NeZero l] [NeZero kt] [NeZero N] {Ωs : Fin (n + 1) → Type}

omit [NeZero kt] in
/-- The root of a state of the domain is positive, and `G` is its resolvent,
§25.5 [sub:common-path-5]. -/
private theorem failJoint_root {g : GridNodes n} {u E : ℝ} {n₀ k : ℕ}
    {H : Matrix (Site l) (Site l) ℂ} {ω : GridSpace (Site l) n Ωs}
    (h : nodePt g u n₀ k ω ∈ rootDomain' H E (1 / u)) :
    IsPositiveRoot (respHam' H (nativeX g (1 / u) n₀ k ω)) E (nodeSt g u E n₀ H k ω).β
        (nodeSt g u E n₀ H k ω).ν ∧
      (nodeSt g u E n₀ H k ω).G = (fieldPencil (respHam' H (nativeX g (1 / u) n₀ k ω)) E
        (nodeSt g u E n₀ H k ω).β (nodeSt g u E n₀ H k ω).ν)⁻¹ := by
  obtain ⟨q, hq⟩ := h.choose_spec
  have e : (nodeSt g u E n₀ H k ω).ν = h.choose := by
    unfold nodeSt stateData' rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  refine ⟨?_, rfl⟩
  rw [e]
  exact hq.1

variable [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native potential at a node is known in the past of the node, §25.5 [sub:common-path-5]. -/
private theorem failJoint_native (g : GridNodes n) (γ : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) :
    Measurable[gridPast k] (nativeX g γ n₀ k : GridSpace (Site l) n Ωs → Site l → ℝ) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp
      (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ hk))

omit [NeZero kt] [∀ k, MeasurableSpace (Ωs k)] in
/-- The operator with the residual of a fixed set of tiles is known at the start,
§25.5 [sub:common-path-5]. -/
private theorem failJoint_pt {mp : MeasurableSpace (GridSpace (Site l) n Ωs)}
    {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    (hR : ∀ a, Measurable[mp] fun ω => R ω a) (S : Finset (TileIndex kt kt)) :
    (Measurable[mp] fun ω => tilePt (R ω) S) ∧ Measurable[mp] fun ω => tileOp (R ω) S := by
  have h1 : ∀ x z, Measurable[mp] fun ω => tilePt (R ω) S x z := fun x z => by
    have e : (fun ω => tilePt (R ω) S x z) = fun ω => ∑ a ∈ S, R ω a x z := by
      funext ω
      rw [tilePt, Matrix.sum_apply]
    rw [e]
    exact Finset.measurable_sum S fun a _ =>
      (measurable_pi_apply z).comp ((measurable_pi_apply x).comp (hR a))
  refine ⟨Measurable.of_eval fun x => Measurable.of_eval fun z => h1 x z,
    Measurable.of_eval fun x => Measurable.of_eval fun z => ?_⟩
  have e : (fun ω => tileOp (R ω) S x z) =
      fun ω => Anderson2D.hopping l x z - tilePt (R ω) S x z := by
    funext ω
    rfl
  rw [e]
  exact (h1 x z).const_sub _

/-- The guards and the failures of (25.5) [eq:G99] for a fixed set `X` of surviving tiles form a
measurable event. -/
private theorem failJoint_event (p : GoodPar) (m₀ : ℂ) (e κ ε α θ : ℝ) (m : ℕ) (C : ℕ → ℝ)
    {u M dd h t Cc cs Cs cl c₂ Hs Ca T : ℝ} (g : GridNodes n) {n₀ kw ka k₁ : ℕ}
    (Fa : TileIndex kt kt → Finset (Site l)) (cell : Site l → ℕ) (net : Finset (Site l))
    (𝒬 : Site l → Finset (Finset (Site l)))
    {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    {BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ} {A : Set (GridSpace (Site l) n Ωs)}
    {μ : Measure (GridSpace (Site l) n Ωs)}
    (hR : TileSum (gridPast kw) μ κ Ca u h T A Fa R BA) (hκ : 0 ≤ κ) (hu : 1 ≤ u) (hCc : 0 < Cc)
    (hM : 0 < M) (hn : n₀ ≤ ka) (hka : ka ≤ k₁) (hkw : kw ≤ k₁) (X : Finset (TileIndex kt kt))
    (Q : Finset (Finset (TileIndex kt kt))) :
    MeasurableSet {ω : GridSpace (Site l) n Ωs | ω ∈ A ∧
      FailGuard (N := N) p m₀ e κ ε α θ m C u M dd h t Cc cs Cs cl c₂ Hs g n₀ ka k₁ Fa cell net 𝒬
        (R ω) X ω ∧
      ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) X S ∧
        ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω) (tilePt (R ω) S)
          (tileReg Fa S) θ t (-(2 * Real.log h))} := by
  classical
  have hu0 : 0 < u := by linarith
  have hn1 : n₀ ≤ k₁ := hn.trans hka
  have hH := (failJoint_pt (fun a => (hR.meas.2 a).1) X).2
  have hr := fun ω => failJoint_real hR hu hκ ω X
  have hle := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) k₁
  obtain ⟨hdom, hmm, hβm, -, -⟩ := stateDat_node g hu0 (4 - dd) hn1 hkw hH hr
  have hA : MeasurableSet A := gridPast_le kw _ hR.meas.1
  have hX₁ : Measurable (nativeX g (1 / u) n₀ k₁ : GridSpace (Site l) n Ωs → Site l → ℝ) :=
    (failJoint_native g (1 / u) hn1).mono hle le_rfl
  have hXa : Measurable (nativeX g (1 / u) n₀ ka : GridSpace (Site l) n Ωs → Site l → ℝ) :=
    (failJoint_native g (1 / u) hn).mono (gridPast_le ka) le_rfl
  have hgood := hle _ (stateGood_meas g hu0 (4 - dd) e (α * t / 2) p m₀ hn1 hkw hH hr)
  have hsrc := fun z => hle _ (sourceFirst_meas g hu0 (4 - dd) (Real.exp (-(t / 150))) m C hn1 hkw
    hH hr (measurable_const (a := siteCol (l := l) z)))
  have hspan := fun L : Fin ⌊cl * t⌋₊ → Finset (Site l) => hle _ (spanMeas_ok g hu0 (4 - dd) c₂
    (Real.exp (-(θ * t / 50000))) Hs hn1 hkw hH hr (listMat L))
  have hsucc := fun S => hle _ (success_meas g hu0 (4 - dd) θ t (-(2 * Real.log h)) (tileReg Fa S)
    hn1 hkw hH hr (failJoint_pt (fun a => (hR.meas.2 a).1) S).1)
  have hsize : MeasurableSet {ω : GridSpace (Site l) n Ωs |
      (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω).m = u ∧
        (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω).β = h ^ 2 * Real.exp (-t) / u} :=
    (measurableSet_eq_fun (hmm.mono hle le_rfl) measurable_const).inter
      (measurableSet_eq_fun (hβm.mono hle le_rfl) measurable_const)
  have hloc : MeasurableSet {ω : GridSpace (Site l) n Ωs |
      LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ k₁ ω)} :=
    hX₁ (localGood_closed h (u ^ κ) 0 (u ^ κ)).measurableSet
  have hcharts : MeasurableSet {ω : GridSpace (Site l) n Ωs |
      ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)} :=
    hX₁ (chartsGood_closed hCc hu0 hM net).measurableSet
  have hcells : MeasurableSet {ω : GridSpace (Site l) n Ωs | ∀ x, |∑ y, if cell y = cell x then
      nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
      h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun y _ => ?_)
    split_ifs
    · exact ((measurable_pi_apply y).comp hX₁).sub ((measurable_pi_apply y).comp hXa)
    · exact measurable_const
  have hact : ∀ a, Measurable fun ω => actCh A R BA ω a := fun a => by
    unfold actCh
    have h1 : Measurable fun ω => R ω a := (hR.meas.2 a).1.mono (gridPast_le kw) le_rfl
    have h2 : Measurable fun ω => BA ω a := (hR.meas.2 a).2.mono (gridPast_le kw) le_rfl
    have e : {ω | R ω a ≠ 0} = ⋃ x, ⋃ z, {ω | R ω a x z ≠ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hne
        by_contra hc
        push Not at hc
        exact hne (Matrix.ext hc)
      · rintro ⟨x, z, hxz⟩ h0
        exact hxz (by rw [h0]; rfl)
    have h3 : MeasurableSet {ω | R ω a ≠ 0} := by
      rw [e]
      exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun z =>
        (((measurable_pi_apply z).comp ((measurable_pi_apply x).comp h1))
          (measurableSet_singleton 0)).compl
    exact Measurable.ite (hA.inter h3) h2 measurable_const
  have helig : ∀ S, MeasurableSet {ω | EligComp u h t Fa (actCh A R BA ω) X S} := fun S =>
    (MeasurableSet.const _).inter
      (measurableSet_le (Finset.measurable_sum S fun a _ => hact a) measurable_const)
  -- the event as an intersection
  have e : {ω : GridSpace (Site l) n Ωs | ω ∈ A ∧
      FailGuard (N := N) p m₀ e κ ε α θ m C u M dd h t Cc cs Cs cl c₂ Hs g n₀ ka k₁ Fa cell net 𝒬
        (R ω) X ω ∧
      ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) X S ∧
        ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω) (tilePt (R ω) S)
          (tileReg Fa S) θ t (-(2 * Real.log h))} =
      A ∩ ({ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
          StateGood p m₀ e (α * t / 2) (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω)} ∩
        {_ω | NatScale ε l u h (4 - dd) (upT u) ∧ u ^ (0.00016 : ℝ) ≤ t ∧ t ≤ upT u} ∩
        {ω | LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ k₁ ω)} ∩
        {ω | (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω).m = u ∧
          (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω).β = h ^ 2 * Real.exp (-t) / u} ∩
        (⋂ z, {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
          ∀ x, SourceFirst (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω)
            (Real.exp (-(t / 150))) m C (siteCol z) x}) ∩
        {ω | ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)} ∩
        {ω | ∀ x, |∑ y, if cell y = cell x then
          nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
          h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ)} ∩
        (⋂ (L : Fin ⌊cl * t⌋₊ → Finset (Site l)) (_ : ∃ c ∈ net,
            (∃ s ∈ tileReg Fa X, h * torusDist c s ≤ 1 / 2) ∧ IsList h u cs Cs 𝒬 c L),
          {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
            SpanOK (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω) (listMat L) c₂
              (Real.exp (-(θ * t / 50000))) Hs})) ∩
      ⋂ (S : Finset (TileIndex kt kt)) (_ : S ∈ Q),
        ({ω | EligComp u h t Fa (actCh A R BA ω) X S} ∩
          {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
            Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω) (tilePt (R ω) S)
              (tileReg Fa S) θ t (-(2 * Real.log h))}ᶜ) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, hG, h3⟩
      have hs := hG.state
      exact ⟨⟨h1, ⟨⟨⟨⟨⟨⟨⟨hG.dom, hs.good⟩, hs.scale, hs.time⟩, hs.native⟩, hs.size⟩,
        fun z => ⟨hG.dom, fun x => hs.sites x z⟩⟩, hG.charts⟩, hG.cells⟩,
        fun L ⟨c, hc, hcs, hL⟩ => ⟨hG.dom, hG.lists c hc hcs L hL⟩⟩,
        fun S hS => ⟨(h3 S hS).1, fun h4 => (h3 S hS).2 h4.2⟩⟩
    · rintro ⟨⟨h1, ⟨⟨⟨⟨⟨⟨⟨hd, hg⟩, hsc, hti⟩, hna⟩, hsi⟩, hso⟩, hch⟩, hce⟩, hli⟩, h3⟩
      obtain ⟨hr1, hr2⟩ := failJoint_root hd
      exact ⟨h1, ⟨hd, ⟨hsc, hti, hg, hna, hr1, hr2, hsi, fun y z => (hso z).2 y⟩, hch, hce,
        fun c hc hcs L hL => (hli L ⟨c, hc, hcs, hL⟩).2⟩,
        fun S hS => ⟨(h3 S hS).1, fun h4 => (h3 S hS).2 ⟨hd, h4⟩⟩⟩
  rw [e]
  refine (hA.inter (((((((hgood.inter (MeasurableSet.const _)).inter hloc).inter hsize).inter
    (MeasurableSet.iInter hsrc)).inter hcharts).inter hcells).inter
    (MeasurableSet.iInter fun L => MeasurableSet.iInter fun _ => hspan L))).inter
    (MeasurableSet.iInter fun S => MeasurableSet.iInter fun _ => (helig S).inter (hsucc S).compl)

end Event

/-! ### The section through a base realization -/

/-- Two histories with the same past have the same values of every function of the past,
§25.5 [sub:common-path-5]. -/
private theorem failJoint_same {Ω β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {mp : MeasurableSpace Ω} {ω ω₀ : Ω} (h : ∀ B, MeasurableSet[mp] B → (ω ∈ B ↔ ω₀ ∈ B))
    {f : Ω → β} (hf : Measurable[mp] f) : f ω = f ω₀ :=
  (h _ (hf (measurableSet_singleton (f ω₀)))).2 rfl

/-- An expansion in the cells depends on the cell of the site only, §25.5 [sub:common-path-5]. -/
private theorem failJoint_const {l : ℕ} {ι : Type} {cell : Site l → Option ι} (a : ι → ℝ)
    {x y : Site l} (h : cell y = cell x) : cellField cell a y = cellField cell a x := by
  unfold cellField
  rw [h]

/-- The two guards on the cells of §25.5 [sub:common-path-5]: a potential that is constant on the
cells and is the difference of two increments with means at most `b` on the cells is at most
`2b`. -/
private theorem failJoint_guard {l : ℕ} [NeZero l] {cell : Site l → ℕ} {b : ℝ}
    {Y Y' δ : Site l → ℝ} (hδ : ∀ x y, cell y = cell x → δ y = δ x) (hd : ∀ x, δ x = Y' x - Y x)
    (h1 : ∀ x, |∑ y, if cell y = cell x then Y y else 0| ≤
      b * (Nat.card {y // cell y = cell x} : ℝ))
    (h2 : ∀ x, |∑ y, if cell y = cell x then Y' y else 0| ≤
      b * (Nat.card {y // cell y = cell x} : ℝ)) (x : Site l) : |δ x| ≤ 2 * b := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Nat.card {y // cell y = cell x} : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    have : Nonempty {y // cell y = cell x} := ⟨⟨x, rfl⟩⟩
    rw [hn]
    exact_mod_cast Nat.card_pos
  have h3 : n * δ x = (∑ y, if cell y = cell x then Y' y else 0) -
      ∑ y, if cell y = cell x then Y y else 0 := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ y, ((if cell y = cell x then Y' y else 0) - if cell y = cell x then Y y else 0) =
        if cell y = cell x then δ x else 0 := fun y => by
      split_ifs with h
      · rw [← hδ x y h, hd]
      · exact sub_zero 0
    rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hn, Nat.subtype_card (Finset.univ.filter fun y => cell y = cell x) fun y => by simp]
  have h4 : n * |δ x| ≤ n * (2 * b) := by
    rw [← abs_of_pos hn0, ← abs_mul, h3, abs_of_pos hn0]
    refine (abs_sub _ _).trans ?_
    have := h1 x
    have := h2 x
    rw [← hn] at *
    linarith
  exact le_of_mul_le_mul_left h4 hn0

/-- The variance of the increment between the times `θt` and `t`, (15.4) [eq:dictionary]. -/
private theorem failJoint_var {n : ℕ} {g : GridNodes n} {u h s t : ℝ} {ka k₁ : ℕ} (hu : 0 < u)
    (hh : 0 < h) (h1 : physTime g h ka = s) (h2 : physTime g h k₁ = t) :
    remVar (1 / u) (gridTime g ka) - remVar (1 / u) (gridTime g k₁) =
      h ^ 2 * (Real.exp (-s) - Real.exp (-t)) / u := by
  have e : ∀ (k : ℕ) (r : ℝ), physTime g h k = r →
      remVar (1 / u) (gridTime g k) = h ^ 2 * Real.exp (-r) / u := fun k r hr => by
    have e1 : gridTime g k = r - 2 * Real.log h := by
      unfold physTime at hr
      linarith
    rw [e1, remVar, show -(r - 2 * Real.log h) = Real.log h + Real.log h + -r by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hh]
    field_simp
  rw [e ka s h1, e k₁ t h2]
  ring

/-- The regions of different components of one graph are at scaled distance more than `e^{10t}`,
§25.5 [sub:common-path-5]. -/
private theorem failJoint_apart {l kt : ℕ} [NeZero l] [NeZero kt] {h t : ℝ}
    (Fa : TileIndex kt kt → Finset (Site l)) {X S S' : Finset (TileIndex kt kt)}
    (hS : S ∈ Anderson2D.Inner.comps (joinG h Fa t) X)
    (hS' : S' ∈ Anderson2D.Inner.comps (joinG h Fa t) X) (hne : S ≠ S') {x z : Site l}
    (hx : x ∈ tileReg Fa S) (hz : z ∈ tileReg Fa S') :
    Real.exp (10 * t) < h * torusDist x z := by
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.1 hz
  refine comps_apart Fa hS ha (Anderson2D.Inner.graphs_subset hS' hb) (fun hbS => hne ?_) hxa hzb
  rw [← Anderson2D.Inner.graphs_eq_compOf hS hbS, Anderson2D.Inner.graphs_eq_compOf hS' hb]

/-- (25.5) [eq:G99]: for every finite set `Q` of components prescribed at the start `k₀` of the
interval the event that the guards hold at the end `t`, that all members of `Q` are eligible and
that all of them fail has joint probability at most `exp(−c|Q|t²/log(2 + t))` given the past of
`k₀`. -/
theorem fail_joint (Cc : ℝ) (hCc : 0 < Cc) : ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 1000 → ∃ cl cρ : ℝ, 0 < cl ∧ cl ≤ 1 ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧
    ∀ (p : GoodPar) (k : ℕ) (κ Ca : ℝ) (C : ℕ → ℝ) (α Cf c₂ : ℝ), p.O.Holds → 0 ∈ p.low →
      0 ≤ p.q → p.q < 1 → 120 ≤ k → 4 * k ≤ p.k → 3 ≤ κ → Monotone C → (∀ j, 1 ≤ C j) →
      TestExp k (1 / 200) θ α → α ≤ θ / 10 ^ 9 → 1 ≤ Cf → 0 < c₂ → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ (l kt n N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (u M dd h t e Hs : ℝ) (m₀ : ℂ) (g : GridNodes n) (n₀ kw k₀ ka k₁ : ℕ)
      (Fa : TileIndex kt kt → Finset (Site l))
      (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (A : Set (GridSpace (Site l) n Ωs))
      (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)) (cell : Site l → ℕ)
      (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l)))
      (Q : Finset (Finset (TileIndex kt kt))),
      EdgeGrid u (upT u) M dd h → annH u M ≤ 1 / 200 →
      NatScale ε l u h (4 - dd) (upT u) → n₀ ≤ kw → kw ≤ k₀ →
      k₀ ≤ ka → ka < k₁ → k₁ ≤ n → physTime g h n₀ = 0 → physTime g h ka = θ * t →
      physTime g h k₁ = t → 5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l →
      TileSum (gridPast kw) (gridMeasure P) κ Ca u h (upT u) A Fa R BA →
      (∀ S, MeasurableSet[gridPast k₀] {ω | X ω = S}) →
      (∀ ω ∈ A, ∀ a ∈ X ω, 0 < actCh A R BA ω a) → ChartFam Cf cρ h t cell net 𝒬 →
      (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) →
      (∀ x, Real.exp (-(θ * t / 32)) ^ 2 / 100 ≤ h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ)) →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | ω ∈ A ∧ FailGuard (N := N) p m₀ e κ ε α θ (k + 10) C u M dd h t Cc cs Cs cl c₂ Hs g n₀
            ka k₁ Fa cell net 𝒬 (R ω) (X ω) ω ∧
          ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) (X ω) S ∧
            ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) (X ω)) k₁ ω) (tilePt (R ω) S)
              (tileReg Fa S) θ t (-(2 * Real.log h))}
        (Real.exp (-(c * Q.card * (t ^ 2 / Real.log (2 + t))))) := by
  classical
  obtain ⟨cs, Cs, hcs, hCs, FC⟩ := fail_contain Cc hCc
  refine ⟨cs, Cs, hcs, hCs, fun θ hθ hθ1 => ?_⟩
  obtain ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, FC⟩ := FC θ hθ hθ1
  refine ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, ?_⟩
  intro p k κ Ca C α Cf c₂ hO hlow hq0 hq1 hk hkp hκ hC hC1 hexp hαθ hCf hc₂
  have hα : 0 < α := hexp.cap.1
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨ε₁, hε₁, FC⟩ := FC p k κ Ca C α Cf hO hlow hq0 hq1 hk hkp hκ hC hC1 hexp hαθ hCf
  obtain ⟨CN, U₁, hCN, hU₁, NT⟩ := failJoint_net Cc κ Ca hCc hκ
  obtain ⟨U₂, hU₂, HL⟩ := failJoint_rows (κ := κ) (C₁ := 0) hα hαθ hθ1 hκ0 le_rfl
  obtain ⟨U₃, hU₃, HG⟩ := failJoint_gain hθ hc₂ hcl hcl1 hCN hCf
  obtain ⟨U, hU⟩ : ∃ U, U = max (max U₁ U₂) U₃ := ⟨_, rfl⟩
  have hUa : U₁ ≤ U := hU ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hUb : U₂ ≤ U := hU ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hUc : U₃ ≤ U := hU ▸ le_max_right _ _
  have hU0 : 0 < U := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε₁ (min 1 (1 / U)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεa : ε ≤ ε₁ := hε ▸ min_le_left _ _
  have hεc : ε ≤ 1 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ 1 / U := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ * c₂ * cl / 32, ε, by positivity, hε0, ?_⟩
  intro l kt n N _ _ _ Ωs _ P _ u M dd h t e Hs m₀ g n₀ kw k₀ ka k₁ Fa R BA A X cell net 𝒬 Q hg hann
    hs hn1 hn2 hn3 hn4 hn5 _ hta ht1 hN5 hN8 hNl hR hX hact hfam hcell _
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (GridSpace (Site l) n Ωs), Bad = {ω | ω ∈ A ∧
      FailGuard (N := N) p m₀ e κ ε α θ (k + 10) C u M dd h t Cc cs Cs cl c₂ Hs g n₀
        ka k₁ Fa cell net 𝒬 (R ω) (X ω) ω ∧
      ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) (X ω) S ∧
        ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) (X ω)) k₁ ω) (tilePt (R ω) S)
          (tileReg Fa S) θ t (-(2 * Real.log h))} := ⟨_, rfl⟩
  rw [← hBad]
  have hBadm : ∀ ω, ω ∈ Bad → ω ∈ A ∧
      FailGuard (N := N) p m₀ e κ ε α θ (k + 10) C u M dd h t Cc cs Cs cl c₂ Hs g n₀
        ka k₁ Fa cell net 𝒬 (R ω) (X ω) ω ∧
      ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) (X ω) S ∧
        ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) (X ω)) k₁ ω) (tilePt (R ω) S)
          (tileReg Fa S) θ t (-(2 * Real.log h)) := fun ω h => by rw [hBad] at h; exact h
  rcases Set.eq_empty_or_nonempty Bad with h0 | ⟨ω₁, hω₁⟩
  · intro E _
    rw [h0, Set.inter_empty, measure_empty]
    exact zero_le
  -- the sizes
  have hUu : U ≤ u := by
    have h1 := (one_div_le_one_div_of_le hε0 hεd).trans hs.large
    rwa [one_div_one_div] at h1
  have hu36 : 36 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hM : 0 < M := by linarith [hg.one_le]
  obtain ⟨hh0, hh1⟩ := hs.base.mesh
  have htime := (hBadm ω₁ hω₁).2.1.state.time
  obtain ⟨⟨ht0, htu, hT2⟩, ⟨-, hαt, hθt⟩, -, -, -⟩ := HL l u h (4 - dd) t ε
    (hUb.trans hUu) hε0 hεc hs htime.1 htime.2
  obtain ⟨hg1, hg2, hg3, hgain⟩ := HG u t (hUc.trans hUu) htime.1 htu
  have hh3 : h ≤ 1 / 3 := by linarith [failJoint_mesh hu0 hT2 hg]
  -- the event is measurable
  have hBm : MeasurableSet Bad := by
    have hU' : Bad = ⋃ X₀ : Finset (TileIndex kt kt), {ω | X ω = X₀} ∩ {ω | ω ∈ A ∧
      FailGuard (N := N) p m₀ e κ ε α θ (k + 10) C u M dd h t Cc cs Cs cl c₂ Hs g n₀ ka k₁ Fa cell
        net 𝒬 (R ω) X₀ ω ∧
      ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) X₀ S ∧
        ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X₀) k₁ ω) (tilePt (R ω) S)
          (tileReg Fa S) θ t (-(2 * Real.log h))} := by
      rw [hBad]
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨X ω, rfl, h⟩
      · rintro ⟨X₀, h1, h2⟩
        rw [h1]
        exact h2
    rw [hU']
    exact MeasurableSet.iUnion fun X₀ => (gridPast_le k₀ _ (hX X₀)).inter
      (failJoint_event p m₀ e κ ε α θ (k + 10) C g Fa cell net 𝒬 hR hκ0 hu1 hCc hM
        (hn1.trans (hn2.trans hn3)) hn4.le (hn2.trans (hn3.trans hn4.le)) X₀ Q)
  -- the regions of the components are disjoint
  have hcomp : ∀ S ∈ Q, S ∈ Anderson2D.Inner.comps (joinG h Fa t) (X ω₁) := fun S hS =>
    ((hBadm ω₁ hω₁).2.2 S hS).1.1
  have hexp10 : Real.exp (4 * t) + 8 * t ≤ Real.exp (10 * t) := by
    have h1 : Real.exp (4 * t) * (1 + 6 * t) ≤ Real.exp (10 * t) := by
      have h2 : Real.exp (10 * t) = Real.exp (4 * t) * Real.exp (6 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (6 * t)])
        (Real.exp_pos _).le
    have h3 : 2 ≤ Real.exp (4 * t) := by linarith [Real.add_one_le_exp (4 * t)]
    nlinarith
  have hfar : ∀ S ∈ Q, ∀ S' ∈ Q, S ≠ S' → ∀ x ∈ freezeReg h t (tileReg Fa S'),
      ∀ s ∈ tileReg Fa S, Real.exp (4 * t) + 4 * t < h * torusDist x s := by
    intro S hS S' hS' hne x hx s hs'
    obtain ⟨z, hz, hxz⟩ := failJoint_mem.1 hx
    have h1 := failJoint_apart Fa (hcomp S hS) (hcomp S' hS') hne hs' hz
    have h2 := failJoint_tri hh0.le s x z
    rw [failJoint_comm s x] at h2
    linarith
  obtain ⟨I, cS, cA, hcS, hcA, hc1, hc2, hc3, hcA1, hcA2, hcA3⟩ := failJoint_cells
    (J := {S // S ∈ Q}) cell (fun S => freezeReg h t (tileReg Fa S.val)) fun S S' x hx hx' => by
      by_contra hne
      obtain ⟨s, hs1, hs2⟩ := failJoint_mem.1 hx
      have h1 := hfar S.val S.property S'.val S'.property (fun h => hne (Subtype.ext h)) x hx' s hs1
      linarith [Real.exp_pos (4 * t)]
  -- the sections
  have hJ := section_joint P g hu0 (hn1.trans (hn2.trans hn3)) hn4 hn5 cA hcA hBm
    (Real.exp_pos (-(θ * c₂ * cl / 32 * Q.card * (t ^ 2 / Real.log (2 + t))))).le ?_
  · exact fun E hE => hJ E (gridPast_mono hn3 _ hE)
  intro ω₀ hω₀
  obtain ⟨hA₀, hG₀, hQ₀⟩ := hBadm ω₀ hω₀
  have hd₀ := hG₀.state
  have hsrc₀ := failJoint_src (failJoint_real hR hu1 hκ0 ω₀ (X ω₀)) hd₀
  have hcap₀ := failJoint_cap hsrc₀.2.2.1 (by positivity) hd₀
  -- the nets at the base
  have hnet := fun S : {S // S ∈ Q} => NT l kt N (GridSpace (Site l) n Ωs) (gridPast kw)
    (gridMeasure P) u M dd h t e α ε m₀ p (k + 10) C A Fa R BA ω₀ (X ω₀) S.val
    (nativeX g (1 / u) n₀ k₁ ω₀) (nodeSt g u (4 - dd) n₀ (tileOp (R ω₀) (X ω₀)) k₁ ω₀) net
    (hUa.trans hUu) hα (by linarith) hε0 (hεd.trans (one_div_le_one_div_of_le (by linarith) hUa))
    ht0 htu hg hN5 hN8 hNl hR hA₀ (hact ω₀ hA₀) (hQ₀ S.val S.property).1 hd₀ hG₀.charts hfam.dense
  choose 𝒩 h𝒩 hnet using hnet
  obtain ⟨q, hq⟩ : ∃ q : Site l → ℝ, q = cellField cA (cellCoef cA fun y =>
      nativeX g (1 / u) n₀ k₁ ω₀ y - nativeX g (1 / u) n₀ ka ω₀ y) := ⟨_, rfl⟩
  have hset := fun S : {S // S ∈ Q} => failJoint_set (cs := cs) (Cs := Cs) (Hs := Hs) ⟨hθ, hθ1⟩
    ⟨hα, hαθ⟩ ⟨hh0, hh3⟩ hu1 ht0 hg1 hg2 hCf hg3 hsrc₀ hcap₀ hfam (hcS S) (hc1 S) (hc2 S) (hc3 S)
    (near := fun c => ∃ s ∈ tileReg Fa S.val, h * torusDist c s ≤ 1 / 2)
    (fun c hc ⟨s, hs1, hs2⟩ L hL => hG₀.lists c hc ⟨s, Finset.biUnion_subset_biUnion_of_subset_left
      Fa (Anderson2D.Inner.graphs_subset (hQ₀ S.val S.property).1.1) hs1, hs2⟩ L hL) q (𝒩 S)
  refine le_trans (measure_mono ?_) ((stdGauss_sigma_le _ _).trans
    ((Finset.prod_le_prod fun S _ => (hset S).trans (ENNReal.ofReal_le_ofReal
      (q := Real.exp (-(θ * c₂ * cl / 32 * (t ^ 2 / Real.log (2 + t))))) ?_)).trans_eq ?_))
  rotate_left
  · refine (mul_le_mul_of_nonneg_right (h𝒩 S) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hgain
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_pow
      (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 2; ring
  -- a failure on the section
  rintro a ⟨ω, ⟨hpast, hZω⟩, hω⟩ S
  obtain ⟨hAω, hG, hQω⟩ := hBadm ω hω
  have hpast' : ∀ k' ≤ ka, ∀ B, MeasurableSet[gridPast k'] B → (ω ∈ B ↔ ω₀ ∈ B) :=
    fun k' hk' B hB => hpast B (gridPast_mono hk' _ hB)
  have hRω : R ω = R ω₀ := funext fun a => Matrix.ext fun x z =>
    failJoint_same (hpast' kw (hn2.trans hn3)) (f := fun ω => R ω a x z)
      ((measurable_pi_apply z).comp ((measurable_pi_apply x).comp (hR.meas.2 a).1))
  have hXω : X ω = X ω₀ := (hpast' k₀ hn3 _ (hX (X ω₀))).2 rfl
  have hnat : ∀ y, nativeX g (1 / u) n₀ ka ω y = nativeX g (1 / u) n₀ ka ω₀ y := fun y =>
    failJoint_same hpast (f := fun ω => nativeX g (1 / u) n₀ ka ω y)
      ((measurable_pi_apply y).comp (failJoint_native g (1 / u) (hn1.trans (hn2.trans hn3))))
  rw [failJoint_var hu0 hh0 hta ht1, ← hq] at hZω
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (h ^ 2 * (Real.exp (-(θ * t)) - Real.exp (-t)) / u) :=
    ⟨_, rfl⟩
  rw [← hσ] at hZω
  have hdiff : ∀ x, nativeX g (1 / u) n₀ k₁ ω₀ x - nativeX g (1 / u) n₀ k₁ ω x =
      q x - σ * cellField cA a x := fun x => by rw [hZω x]; ring
  have hstate := hG.state
  have hfail := (hQω S.val S.property).2
  rw [hRω, hXω] at hstate hfail
  have hZ2 : ∀ x, |nativeX g (1 / u) n₀ k₁ ω₀ x - nativeX g (1 / u) n₀ k₁ ω x| ≤
      2 * h ^ 2 * Real.exp (-(7 * θ * t / 16)) := fun x => by
    refine (failJoint_guard (cell := cell) (b := h ^ 2 * Real.exp (-(7 * θ * t / 16)))
      (δ := fun x => nativeX g (1 / u) n₀ k₁ ω₀ x - nativeX g (1 / u) n₀ k₁ ω x)
      (fun x y hxy => ?_) (fun x => ?_) hG.cells hG₀.cells x).trans_eq (by ring)
    · rw [hdiff, hdiff, hq, failJoint_const _ (hcA1 x y hxy), failJoint_const _ (hcA1 x y hxy)]
    · rw [hnat x]; ring
  obtain ⟨ξ₀, hξ₀, c, hc, hcs', L, hL, hLD, h1, h2, h3⟩ := FC l kt N (GridSpace (Site l) n Ωs)
    (gridPast kw) (gridMeasure P) u M dd h t e e m₀ A Fa R BA ω₀ (X ω₀) S.val
    (nativeX g (1 / u) n₀ k₁ ω) (nativeX g (1 / u) n₀ k₁ ω₀)
    (nodeSt g u (4 - dd) n₀ (tileOp (R ω₀) (X ω₀)) k₁ ω)
    (nodeSt g u (4 - dd) n₀ (tileOp (R ω₀) (X ω₀)) k₁ ω₀) cell net 𝒬 (𝒩 S) hg hann hN5 hN8 hNl hR
    hA₀ (hact ω₀ hA₀) (hQ₀ S.val S.property).1 (failJoint_mono hε0 hεa hstate)
    (failJoint_mono hε0 hεa hd₀) hG.charts hfam hcell hZ2 (fun x hx hne s hs1 => by
      by_cases hn : cA x = none
      · refine (hne ?_).elim
        have h4 := hdiff x
        have h5 : ∀ b, cellField cA b x = 0 := fun b => by unfold cellField; rw [hn]
        rw [hq, h5, h5] at h4
        linarith
      · obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 hn
        have h4 := hcA2 x p' hp'
        have h5 := hfar S.val S.property p'.1.val p'.1.property (fun h => hx (h ▸ h4)) x h4 s hs1
        linarith) hfail (hnet S)
  refine ⟨ξ₀, hξ₀, c, hc, hcs', L, hL, hLD, h1, h2, le_trans (le_of_eq ?_) h3⟩
  rw [← hσ]
  refine congrArg (fun f => Real.sqrt (l2sq ((Rmat (nodeSt g u (4 - dd) n₀
    (tileOp (R ω₀) (X ω₀)) k₁ ω₀) * (nodeSt g u (4 - dd) n₀ (tileOp (R ω₀) (X ω₀)) k₁ ω₀).G) *ᵥ
      f))) (funext fun x => ?_)
  by_cases hx : x ∈ freezeReg h t (tileReg Fa S.val)
  · rw [ite_eq_left hx, ite_eq_left hx, hdiff x, hcA3 S x hx a]
  · rw [ite_eq_right hx, ite_eq_right hx]

end AndersonEdge
