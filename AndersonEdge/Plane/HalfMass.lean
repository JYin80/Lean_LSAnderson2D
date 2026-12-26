module

public import AndersonEdge.Action.Profile
public import AndersonEdge.Count.Radius
public import AndersonEdge.Gs.Stability

/-!
# The radius of a state near the profile

The deterministic step at the end of §6.2 [ext:5.2]: a state whose lift is near the normalized
profile of the ground state has a rescaled radius near `r_□`, on the plane and on a torus of large
rescaled side.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations of
§6.2 [ext:5.2]. -/
private lemma halfMass_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] halfMass_haar

/-! ### Cells and squares -/

/-- On a line, a point of a cell whose index is within `n` of `a` lies within `h (n + 1/2)` of the
point `h (a + 1/2)`, §6.2 [ext:5.2]. -/
private lemma halfMass_coord_mem {h : ℝ} (hh : 0 < h) {t : ℝ} {a : ℤ} {n : ℕ}
    (ht : (⌊t / h⌋ - a).natAbs ≤ n) : |t - h * (a + 1 / 2)| ≤ h * (n + 1 / 2) := by
  have h1 : (⌊t / h⌋ : ℝ) * h ≤ t := (le_div_iff₀ hh).1 (Int.floor_le _)
  have h2 : t < ((⌊t / h⌋ : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
  have h3 : -(n : ℤ) ≤ ⌊t / h⌋ - a ∧ ⌊t / h⌋ - a ≤ n := by omega
  have h4 : -(n : ℝ) ≤ (⌊t / h⌋ : ℝ) - a := by exact_mod_cast h3.1
  have h5 : (⌊t / h⌋ : ℝ) - a ≤ n := by exact_mod_cast h3.2
  have h6 := mul_le_mul_of_nonneg_left h4 hh.le
  have h7 := mul_le_mul_of_nonneg_left h5 hh.le
  rw [abs_le]
  constructor <;> linarith

/-- A cell of the box of radius `n` about `w` lies in the square of radius `h (n + 1/2)` about
`h (w + (1/2, 1/2))`, §6.2 [ext:5.2]. -/
private lemma halfMass_cell_mem {h : ℝ} (hh : 0 < h) {x : ℝ × ℝ} {w : Plane} {n : ℕ}
    (hx : planeDist (⌊x.1 / h⌋, ⌊x.2 / h⌋) w ≤ n) :
    x ∈ Metric.closedBall ((h * (w.1 + 1 / 2), h * (w.2 + 1 / 2)) : ℝ × ℝ) (h * (n + 1 / 2)) := by
  rw [planeDist, max_le_iff] at hx
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨halfMass_coord_mem hh hx.1, halfMass_coord_mem hh hx.2⟩

/-- On a line, the cells of two points at distance at most `t` have indices within `t / h + 2`,
§6.2 [ext:5.2]. -/
private lemma halfMass_coord_dist {h : ℝ} (hh : 0 < h) {x c t : ℝ} (hx : |x - c| ≤ t) :
    ((⌊x / h⌋ - ⌊c / h⌋).natAbs : ℝ) ≤ t / h + 2 := by
  have h1 := Int.floor_le (x / h)
  have h2 := Int.lt_floor_add_one (x / h)
  have h3 := Int.floor_le (c / h)
  have h4 := Int.lt_floor_add_one (c / h)
  have h5 : |x / h - c / h| ≤ t / h := by
    rw [div_sub_div_same, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hx hh.le
  rw [abs_le] at h5
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_le]
  constructor <;> linarith [h5.1, h5.2]

/-- A square of radius `t` meets only cells of the box of radius `t / h + 2` about the cell of its
centre, §6.2 [ext:5.2]. -/
private lemma halfMass_cell_dist {h : ℝ} (hh : 0 < h) {x c : ℝ × ℝ} {t : ℝ}
    (hx : x ∈ Metric.closedBall c t) :
    (planeDist (⌊x.1 / h⌋, ⌊x.2 / h⌋) (⌊c.1 / h⌋, ⌊c.2 / h⌋) : ℝ) ≤ t / h + 2 := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
  rw [planeDist, Nat.cast_max, max_le_iff]
  exact ⟨halfMass_coord_dist hh hx.1, halfMass_coord_dist hh hx.2⟩

/-! ### Masses of step functions on sets -/

/-- The step function of the restriction of `g` to a set of sites is in `L²`, and its mass is the
mass of `g` on these sites, §6.2 [ext:5.2]. -/
private lemma halfMass_restrict {h : ℝ} (hh : 0 < h) {g : Plane → ℂ} (hg : Memℓp g 2)
    (P : Plane → Prop) [DecidablePred P] :
    MemLp (stepFun h fun y => if P y then g y else 0) 2 ∧
      ∫ x, ‖stepFun h (fun y => if P y then g y else 0) x‖ ^ 2 =
        ∑' y, if P y then ‖g y‖ ^ 2 else 0 := by
  have e : ∀ y, ‖(if P y then g y else 0)‖ ^ 2 = if P y then ‖g y‖ ^ 2 else 0 := fun y => by
    split_ifs <;> simp
  have hs : Summable fun y => ‖g y‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 hg
  have hP : Memℓp (fun y => if P y then g y else 0) 2 := by
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ => by positivity) (fun y => ?_) hs)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, e]
    split_ifs
    exacts [le_rfl, sq_nonneg _]
  obtain ⟨h2, -, hm, -⟩ := step_integrals hh hP
  exact ⟨h2, hm.trans (tsum_congr e)⟩

/-- The mass of `g` on a set of sites is at most the mass of its step function on a set that
contains the cells of these sites, §6.2 [ext:5.2]. -/
private lemma halfMass_restrict_le {h : ℝ} (hh : 0 < h) {g : Plane → ℂ} (hg : Memℓp g 2)
    (P : Plane → Prop) [DecidablePred P] {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (hPB : ∀ x : ℝ × ℝ, P (⌊x.1 / h⌋, ⌊x.2 / h⌋) → x ∈ B) :
    (∑' y, if P y then ‖g y‖ ^ 2 else 0) ≤ ∫ x in B, ‖stepFun h g x‖ ^ 2 := by
  obtain ⟨h2, e⟩ := halfMass_restrict hh hg P
  rw [← e, ← integral_indicator hB]
  refine integral_mono (h2.integrable_norm_pow two_ne_zero)
    (((step_integrals hh hg).1.integrable_norm_pow two_ne_zero).indicator hB) fun x => ?_
  by_cases hx : P (⌊x.1 / h⌋, ⌊x.2 / h⌋)
  · rw [Set.indicator_of_mem (hPB x hx)]
    simp only [stepFun, ite_eq_left hx, le_refl]
  · simp only [stepFun, ite_eq_right hx, zero_div, norm_zero]
    rw [zero_pow two_ne_zero]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- The mass of an `L²` function on a square is at most `m_f` at its radius, §6.2 [ext:5.2]. -/
private lemma halfMass_le_massFun {𝕜 : Type*} [RCLike 𝕜] {f : ℝ × ℝ → 𝕜} (hf : MemLp f 2)
    (c : ℝ × ℝ) (t : ℝ) : ∫ x in Metric.closedBall c t, ‖f x‖ ^ 2 ≤ massFun f t :=
  le_ciSup (f := fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, ‖f x‖ ^ 2)
    ⟨∫ x, ‖f x‖ ^ 2, Set.forall_mem_range.2 fun _ =>
      setIntegral_le_integral (hf.integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun x => by positivity)⟩ c

/-- `m_f` is monotone in the radius for an `L²` function, §6.2 [ext:5.2]. -/
private lemma halfMass_massFun_mono {𝕜 : Type*} [RCLike 𝕜] {f : ℝ × ℝ → 𝕜} (hf : MemLp f 2)
    {s t : ℝ} (hst : s ≤ t) : massFun f s ≤ massFun f t :=
  ciSup_le fun c =>
    (setIntegral_mono_set (hf.integrable_norm_pow two_ne_zero).integrableOn
      (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall fun x hx => Metric.closedBall_subset_closedBall hst hx)).trans
      (halfMass_le_massFun hf c t)

/-! ### Balls of the lattice and squares of the plane -/

/-- Balls of the lattice and squares of the plane for the step function, §6.2 [ext:5.2]: a ball of
radius `r` is a square of radius `h (r + 1/2)`, and a square of radius `t` meets only cells of a
ball of radius `t / h + 2`. -/
theorem step_halfMass {h : ℝ} (hh : 0 < h) {f : Plane → ℂ} (hf : Memℓp f 2) :
    (∀ r : ℕ, planeHalfMassWithin f r → 1 / 2 ≤ massFun (stepFun h f) (h * (r + 1 / 2))) ∧
      ∀ t : ℝ, 1 / 2 < massFun (stepFun h f) t → planeHalfMassWithin f (t / h + 2) := by
  have F2 := (step_integrals hh hf).1
  refine ⟨fun r ⟨z, hz⟩ => hz.trans ?_, fun t ht => ?_⟩
  · refine (halfMass_restrict_le hh hf (fun y => (planeDist y z : ℝ) ≤ r)
      (B := Metric.closedBall ((h * (z.1 + 1 / 2), h * (z.2 + 1 / 2)) : ℝ × ℝ) (h * (r + 1 / 2)))
      Metric.isClosed_closedBall.measurableSet fun x hx => ?_).trans (halfMass_le_massFun F2 _ _)
    exact halfMass_cell_mem hh (Nat.cast_le.1 hx)
  · obtain ⟨c, hc⟩ := exists_lt_of_lt_ciSup ht
    refine ⟨(⌊c.1 / h⌋, ⌊c.2 / h⌋), hc.le.trans ?_⟩
    obtain ⟨h2, e⟩ := halfMass_restrict hh hf
      (fun y => (planeDist y (⌊c.1 / h⌋, ⌊c.2 / h⌋) : ℝ) ≤ t / h + 2)
    rw [← e, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_mono ((F2.integrable_norm_pow two_ne_zero).indicator
      Metric.isClosed_closedBall.measurableSet) (h2.integrable_norm_pow two_ne_zero) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall c t
    · rw [Set.indicator_of_mem hx]
      simp only [stepFun, ite_eq_left (halfMass_cell_dist hh hx), le_refl]
    · rw [Set.indicator_of_notMem hx]
      positivity

/-! ### The minimizers at mesh zero -/

/-- At `(h₀, τ₀) = (0, 1)` the set of minimizers of (5.3) [pt:action] is the set of translates and
constant phases of the normalized profile, §6.2 [ext:5.2]. -/
theorem nearSet_profile {Q : ℝ × ℝ → ℝ} (hQ : IsGroundState Q) (h ε : ℝ) (g : Plane → ℂ) :
    NearSet 0 1 h ε g ↔ NearProfile h ε (normProfile Q) g := by
  rw [NearSet, ite_eq_left rfl]
  simp only [Real.sqrt_one, one_smul]
  constructor
  · rintro ⟨w, w₁, w₂, hw, hle⟩
    obtain ⟨z, θ, hθ, e⟩ := optimizer_orbit hQ hw
    refine ⟨z, θ, hθ, le_trans (le_of_eq (lintegral_congr_ae ?_)) hle⟩
    filter_upwards [e] with x hx
    rw [hx]
  · rintro ⟨z, θ, hθ, hle⟩
    obtain ⟨f₁, f₂, hf⟩ := orbit_optimizer hQ z hθ
    exact ⟨_, f₁, f₂, hf, hle⟩

/-! ### The radius on the plane -/

/-- The radius (2.3) [eq:radius] on the plane depends only on the moduli of the amplitudes. -/
private lemma halfMass_radius_congr {f g : Plane → ℂ} (h : ∀ y, ‖f y‖ = ‖g y‖) :
    planeRadius f = planeRadius g := by
  have e : planeHalfMassWithin f = planeHalfMassWithin g := by
    funext r
    simp only [planeHalfMassWithin, h]
  simp only [planeRadius, e]

/-- The alternating sign of Theorem 6 [main:rare] has modulus one. -/
private lemma halfMass_norm_stagger (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The radius of a unit vector on the plane that is near the profile, §6.2 [ext:5.2]. -/
theorem radius_of_planeLift {Q : ℝ × ℝ → ℝ} (hQ : IsGroundState Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ h₁ : ℝ, 0 < γ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ (sg : ℝ) (ψ : Plane → ℂ),
      IsUnitVec ψ → (∃ a, NearProfile h γ (normProfile Q) (planeLift sg a ψ)) →
        |h * planeRadius ψ - squareRadius (normProfile Q)| ≤ ε := by
  obtain ⟨γ, hγ, hwin⟩ := radius_window hQ (half_pos hε)
  refine ⟨γ, ε / 4, hγ, by positivity, fun h hh hh1 sg ψ hψ ⟨a, hN⟩ => ?_⟩
  have hn : ∀ y, ‖planeLift sg a ψ y‖ = ‖ψ (y + a)‖ := fun y => by
    rw [planeLift, norm_mul, halfMass_norm_stagger, one_mul, add_comm]
  have hs : Summable fun y => ‖ψ y‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 hψ.1
  have hg : IsUnitVec (planeLift sg a ψ) := by
    refine ⟨memℓp_gen ?_, ?_⟩
    · simp only [ENNReal.toReal_ofNat, Real.rpow_two, hn]
      exact hs.comp_injective (add_left_injective a)
    · simp only [hn]
      exact ((Equiv.addRight a).tsum_eq fun y => ‖ψ y‖ ^ 2).trans hψ.2
  have hR : planeRadius (planeLift sg a ψ) = planeRadius ψ :=
    (halfMass_radius_congr hn).trans (planeRadius_shift ψ a)
  rw [← hR]
  set g := planeLift sg a ψ
  obtain ⟨F2, -, Fm, -⟩ := step_integrals hh hg.1
  have hw := hwin _ F2 (Fm.trans hg.2) hN
  obtain ⟨p1, p2⟩ := step_halfMass hh hg.1
  have up := (planeHalfMassWithin_iff_radius_le hg _).1 (p2 _ hw.2)
  have low := p1 _ ((planeHalfMassWithin_iff_radius_le hg _).2 le_rfl)
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    have : h * (planeRadius g + 1 / 2) ≤ squareRadius (normProfile Q) - ε / 2 := by
      rw [mul_add]
      linarith
    have := low.trans (halfMass_massFun_mono F2 this)
    linarith [hw.1]
  · have := mul_le_mul_of_nonneg_left up hh.le
    rw [mul_add, mul_div_cancel₀ _ hh.ne'] at this
    linarith

/-! ### The torus: the lift and its pieces -/

/-- The periodic distance of the classes of two integers is at most their distance, as in (2.3)
[eq:radius]. -/
private lemma halfMass_cyclic_le (l : ℕ) [NeZero l] (a b : ℤ) :
    cyclicDist (a : ZMod l) b ≤ (a - b).natAbs := by
  have key : ∀ n : ℤ, 0 ≤ n → (n : ZMod l).val ≤ n.natAbs := fun n hn => by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _
  rcases le_total 0 (a - b) with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← Int.cast_sub]
    exact key _ h
  · refine (min_le_right _ _).trans ?_
    rw [← Int.cast_sub, show (a - b).natAbs = (b - a).natAbs by omega]
    exact key _ (by omega)

/-- If the classes of `a` and `b` are at periodic distance at most `n`, then `a` is within `n` of an
integer of the class of `b`, as in (2.3) [eq:radius]. -/
private lemma halfMass_cyclic_lift {l : ℕ} [NeZero l] {a b : ℤ} {n : ℕ}
    (h : cyclicDist (a : ZMod l) b ≤ n) : ∃ w : ℤ, (l : ℤ) ∣ w - b ∧ (a - w).natAbs ≤ n := by
  have key : ∀ m : ℤ, (m : ZMod l).val ≤ n → ∃ k : ℤ, (m - l * k).natAbs ≤ n := fun m hm => by
    refine ⟨m / l, ?_⟩
    have h1 := ZMod.val_intCast (n := l) m
    have h2 := Int.emod_def m l
    omega
  rw [cyclicDist, min_le_iff, ← Int.cast_sub, ← Int.cast_sub] at h
  rcases h with h | h
  · obtain ⟨k, hk⟩ := key _ h
    exact ⟨b + l * k, ⟨k, by ring⟩, by omega⟩
  · obtain ⟨k, hk⟩ := key _ h
    refine ⟨b - l * k, ⟨-k, by ring⟩, ?_⟩
    rw [show a - (b - l * k) = -(b - a - l * k) by ring, Int.natAbs_neg]
    exact hk

/-- The periodic distance (2.3) [eq:radius] on a torus is unchanged when both points are
translated. -/
private lemma halfMass_torusDist_shift {l : ℕ} [NeZero l] (a x z : Site l) :
    torusDist (a + x) z = torusDist x (z - a) := by
  have e : ∀ s t u : ZMod l, cyclicDist (s + t) u = cyclicDist t (u - s) := fun s t u => by
    have h1 : s + t - u = t - (u - s) := by ring
    have h2 : u - (s + t) = u - s - t := by ring
    rw [cyclicDist, cyclicDist, h1, h2]
  rw [torusDist, torusDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, e, e]

/-- The mass of the centred lift on a set of sites of the plane, as a sum over the torus,
§6.2 [ext:5.2]. -/
private lemma halfMass_torusLift_sum {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) (ψ : Site l → ℂ)
    (P : Plane → Prop) [DecidablePred P] :
    (∑' y, if P y then ‖torusLift sg a ψ y‖ ^ 2 else 0) =
      ∑ x : Site l, if P (x.1.valMinAbs, x.2.valMinAbs) then ‖ψ (a + x)‖ ^ 2 else 0 := by
  have inj : Function.Injective fun x : Site l => ((x.1.valMinAbs, x.2.valMinAbs) : Plane) :=
    fun x x' h => by
      simp only [Prod.mk.injEq, ZMod.valMinAbs_inj] at h
      exact Prod.ext h.1 h.2
  rw [tsum_eq_sum (s := Finset.univ.image fun x : Site l =>
    ((x.1.valMinAbs, x.2.valMinAbs) : Plane)) fun y hy => ?_, Finset.sum_image inj.injOn]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have e : torusLift sg a ψ (x.1.valMinAbs, x.2.valMinAbs) =
        stagger sg (x.1.valMinAbs, x.2.valMinAbs) * ψ (a + x) := by
      have h1 := ZMod.valMinAbs_mem_Ioc x.1
      have h2 := ZMod.valMinAbs_mem_Ioc x.2
      rw [Set.mem_Ioc, mul_comm] at h1 h2
      rw [torusLift, ite_eq_left ⟨h1, h2⟩]
      simp only [ZMod.coe_valMinAbs, Prod.mk.eta]
    simp only [e, norm_mul, halfMass_norm_stagger, one_mul]
  · have : torusLift sg a ψ y = 0 := by
      rw [torusLift, ite_eq_right fun hW => hy ?_]
      refine Finset.mem_image.2 ⟨((y.1 : ZMod l), (y.2 : ZMod l)), Finset.mem_univ _, ?_⟩
      refine Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩)
        ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩)
      · rw [Set.mem_Ioc, mul_comm]
        exact hW.1
      · rw [Set.mem_Ioc, mul_comm]
        exact hW.2
    simp [this]

/-- Two sites that agree modulo `l` and whose centred cells are less than `h l` apart are equal, as
for the pieces of a ball of the torus in §6.2 [ext:5.2]. -/
private lemma halfMass_unique {h : ℝ} (hh : 0 < h) {l : ℕ} {w w' : Plane}
    (h1 : (l : ℤ) ∣ w.1 - w'.1) (h2 : (l : ℤ) ∣ w.2 - w'.2)
    (hd : dist ((h * (w.1 + 1 / 2), h * (w.2 + 1 / 2)) : ℝ × ℝ)
      (h * (w'.1 + 1 / 2), h * (w'.2 + 1 / 2)) < h * l) : w = w' := by
  have key : ∀ a b : ℤ, (l : ℤ) ∣ a - b →
      dist (h * (a + 1 / 2)) (h * (b + 1 / 2)) < h * l → a = b := fun a b hab hlt => by
    by_contra hne
    have h3 : (l : ℤ) ≤ |a - b| :=
      Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hne)) ((dvd_abs _ _).2 hab)
    have h4 : (l : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast h3
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hh, add_sub_add_right_eq_sub] at hlt
    exact not_lt.2 (mul_le_mul_of_nonneg_left h4 hh.le) hlt
  rw [Prod.dist_eq, max_lt_iff] at hd
  exact Prod.ext (key _ _ h1 hd.1) (key _ _ h2 hd.2)

/-! ### The profile in `L²` -/

/-- A translate and constant phase of a real `L²` function has on every square at most the largest
mass of the function, §6.2 [ext:5.2]. -/
private lemma halfMass_massFun_orbit {q : ℝ × ℝ → ℝ} (hq : MemLp q 2) (z : ℝ × ℝ) {θ : ℂ}
    (hθ : ‖θ‖ = 1) (t : ℝ) : massFun (fun x => θ * (q (x - z) : ℂ)) t ≤ massFun q t := by
  refine ciSup_le fun c => ?_
  have e : (fun x : ℝ × ℝ => x + -z) ⁻¹' Metric.closedBall (c - z) t = Metric.closedBall c t := by
    ext x
    rw [Set.mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, ← sub_eq_add_neg,
      dist_sub_right]
  have h := MeasurePreserving.setIntegral_preimage_emb (measurePreserving_add_right volume (-z))
    (measurableEmbedding_addRight (-z)) (fun y => ‖q y‖ ^ 2) (Metric.closedBall (c - z) t)
  rw [e] at h
  refine le_of_eq_of_le ?_ (halfMass_le_massFun hq (c - z) t)
  rw [← h]
  simp only [norm_mul, hθ, one_mul, Complex.norm_real, ← sub_eq_add_neg]

/-- A bound on the squared `L²` distance as a lower integral is a bound on the integral,
§6.2 [ext:5.2]. -/
private lemma halfMass_sq_le {u : ℝ × ℝ → ℂ} (hu : MemLp u 2) {γ : ℝ}
    (h : ∫⁻ x, ‖u x‖ₑ ^ 2 ≤ ENNReal.ofReal (γ ^ 2)) : ∫ x, ‖u x‖ ^ 2 ≤ γ ^ 2 := by
  have e : ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg γ)).1 h

/-- The normalized profile has all but `γ²` of its mass in a square about the origin, as in
§6.2 [ext:5.2]. -/
private lemma halfMass_tail {Q : ℝ × ℝ → ℝ} (hQ : IsGroundState Q) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℕ, ∫ x in (Metric.closedBall (0 : ℝ × ℝ) K)ᶜ, ‖normProfile Q x‖ ^ 2 ≤ γ ^ 2 := by
  have hopt := (groundState_profile hQ).2.2
  have hi : Integrable fun x => ‖normProfile Q x‖ ^ 2 :=
    hopt.1.1.integrable_norm_pow two_ne_zero
  have one : ∫ x, ‖normProfile Q x‖ ^ 2 = 1 := hopt.2.1
  have lim : Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : ℝ × ℝ) n,
      ‖normProfile Q x‖ ^ 2) atTop (𝓝 1) := by
    have := tendsto_setIntegral_of_monotone (μ := volume) (f := fun x => ‖normProfile Q x‖ ^ 2)
      (s := fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n)
      (fun _ => Metric.isClosed_closedBall.measurableSet)
      (fun a b hab => Metric.closedBall_subset_closedBall (Nat.cast_le.2 hab)) hi.integrableOn
    rwa [Metric.iUnion_closedBall_nat, setIntegral_univ, one] at this
  obtain ⟨n, hn⟩ := (lim.eventually_const_le
    (show 1 - γ ^ 2 < 1 by linarith [pow_pos hγ 2])).exists
  refine ⟨n, ?_⟩
  have := integral_add_compl (s := Metric.closedBall (0 : ℝ × ℝ) n)
    Metric.isClosed_closedBall.measurableSet hi
  rw [one] at this
  linarith

/-- A function within `γ` of a translate and constant phase of the profile has mass at most `4 γ²`
outside a square about the centre that carries all but `γ²` of the profile, §6.2 [ext:5.2]. -/
private lemma halfMass_outside {q : ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℂ} (hF : MemLp F 2) (z : ℝ × ℝ)
    {θ : ℂ} (hθ : ‖θ‖ = 1) (hu : MemLp (fun x => θ * (q (x - z) : ℂ)) 2) {γ K : ℝ}
    (hd : ∫ x, ‖F x - θ * (q (x - z) : ℂ)‖ ^ 2 ≤ γ ^ 2)
    (hK : ∫ x in (Metric.closedBall (0 : ℝ × ℝ) K)ᶜ, ‖q x‖ ^ 2 ≤ γ ^ 2) :
    ∫ x in (Metric.closedBall z K)ᶜ, ‖F x‖ ^ 2 ≤ 4 * γ ^ 2 := by
  have e : (fun x : ℝ × ℝ => x + -z) ⁻¹' (Metric.closedBall 0 K)ᶜ = (Metric.closedBall z K)ᶜ := by
    ext x
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_compl_iff, Metric.mem_closedBall,
      Metric.mem_closedBall, ← sub_eq_add_neg, dist_zero_right, dist_eq_norm]
  have h := MeasurePreserving.setIntegral_preimage_emb (measurePreserving_add_right volume (-z))
    (measurableEmbedding_addRight (-z)) (fun y => ‖q y‖ ^ 2) (Metric.closedBall 0 K)ᶜ
  rw [e] at h
  have i1 : Integrable fun x => ‖θ * (q (x - z) : ℂ)‖ ^ 2 := hu.integrable_norm_pow two_ne_zero
  have i2 : Integrable fun x => ‖F x - θ * (q (x - z) : ℂ)‖ ^ 2 :=
    (hF.sub hu).integrable_norm_pow two_ne_zero
  have a : ∫ x in (Metric.closedBall z K)ᶜ, ‖θ * (q (x - z) : ℂ)‖ ^ 2 ≤ γ ^ 2 := by
    refine le_of_eq_of_le ?_ hK
    rw [← h]
    simp only [norm_mul, hθ, one_mul, Complex.norm_real, ← sub_eq_add_neg]
  have b : ∫ x in (Metric.closedBall z K)ᶜ, ‖F x - θ * (q (x - z) : ℂ)‖ ^ 2 ≤ γ ^ 2 :=
    (setIntegral_le_integral i2 (Eventually.of_forall fun x => by positivity)).trans hd
  have c : ∫ x in (Metric.closedBall z K)ᶜ, ‖F x‖ ^ 2 ≤ ∫ x in (Metric.closedBall z K)ᶜ,
      (2 * ‖θ * (q (x - z) : ℂ)‖ ^ 2 + 2 * ‖F x - θ * (q (x - z) : ℂ)‖ ^ 2) := by
    refine integral_mono (hF.integrable_norm_pow two_ne_zero).integrableOn
      ((i1.const_mul 2).add (i2.const_mul 2)).integrableOn fun x => ?_
    have t := norm_le_norm_add_norm_sub' (F x) (θ * (q (x - z) : ℂ))
    have s := pow_le_pow_left₀ (norm_nonneg (F x)) t 2
    dsimp only
    nlinarith [sq_nonneg (‖θ * (q (x - z) : ℂ)‖ - ‖F x - θ * (q (x - z) : ℂ)‖)]
  rw [integral_add (i1.const_mul 2).integrableOn (i2.const_mul 2).integrableOn,
    integral_const_mul, integral_const_mul] at c
  linarith

/-! ### The radius on a torus -/

/-- The radius of a unit vector on a torus of rescaled side at least `S` with a lift near the
profile, §6.2 [ext:5.2]. A ball of the torus may consist of several pieces in the lift. -/
theorem radius_of_torusLift {Q : ℝ × ℝ → ℝ} (hQ : IsGroundState Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ h₁ S : ℝ, 0 < γ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ (l : ℕ) [NeZero l], S ≤ l * h →
      ∀ (sg : ℝ) (ψ : Site l → ℂ), ∑ y, ‖ψ y‖ ^ 2 = 1 →
        (∃ a, NearProfile h γ (normProfile Q) (torusLift sg a ψ)) →
          |h * torusRadius ψ - squareRadius (normProfile Q)| ≤ ε := by
  obtain ⟨-, mono, r0, er⟩ := halfMass hQ
  obtain ⟨γ₁, hγ₁, hwin⟩ := radius_window hQ (half_pos hε)
  have qL : MemLp (normProfile Q) 2 := (groundState_profile hQ).2.2.1.1
  set q := normProfile Q
  set r := squareRadius q
  set m := massFun q (max (r - ε / 2) 0) with hm
  have m2 : m < 1 / 2 := by
    rw [← er]
    exact mono (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 r0.le)
      (max_lt (by linarith) r0)
  have m0 : 0 ≤ m := Real.iSup_nonneg fun _ => integral_nonneg fun _ => by positivity
  set γ := min γ₁ ((1 / 2 - m) / 4) with hγdef
  have γ0 : 0 < γ := lt_min hγ₁ (by linarith)
  obtain ⟨K, hK⟩ := halfMass_tail hQ γ0
  refine ⟨γ, min (ε / 4) 1, 2 * (K + r + 2), γ0, lt_min (by positivity) one_pos,
    fun h hh hh1 l _ hS sg ψ hψ ⟨a, hN⟩ => ?_⟩
  have h4 : h ≤ ε / 4 := hh1.trans (min_le_left _ _)
  have h1 : h ≤ 1 := hh1.trans (min_le_right _ _)
  set g := torusLift sg a ψ with hgdef
  -- the lift is a unit vector on the plane
  have gs : Memℓp g 2 := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.univ.image fun x : Site l =>
      ((x.1.valMinAbs, x.2.valMinAbs) : Plane)) fun y hy => ?_)
    have : g y = 0 := by
      rw [hgdef, torusLift, ite_eq_right fun hW => hy ?_]
      refine Finset.mem_image.2 ⟨((y.1 : ZMod l), (y.2 : ZMod l)), Finset.mem_univ _, ?_⟩
      refine Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩)
        ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩)
      · rw [Set.mem_Ioc, mul_comm]
        exact hW.1
      · rw [Set.mem_Ioc, mul_comm]
        exact hW.2
    simp [this]
  have gm : mass g = 1 := by
    have e := halfMass_torusLift_sum sg a ψ fun _ => True
    simp only [ite_true] at e
    exact e.trans ((Equiv.sum_comp (Equiv.addLeft a) fun u => ‖ψ u‖ ^ 2).trans hψ)
  obtain ⟨F2, -, Fm, -⟩ := step_integrals hh gs
  have F1 : cMass (stepFun h g) = 1 := Fm.trans gm
  obtain ⟨z₀, θ, hθ, hn⟩ := hN
  have hw := hwin _ F2 F1 ⟨z₀, θ, hθ, hn.trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ γ0.le (min_le_left _ _) 2))⟩
  rw [abs_le]
  constructor
  swap
  · -- upper bound: a box of the plane for the lift gives a ball of the torus
    obtain ⟨w, hw'⟩ := (step_halfMass hh gs).2 _ hw.2
    rw [hgdef, halfMass_torusLift_sum sg a ψ
      fun y => (planeDist y w : ℝ) ≤ (r + ε / 2) / h + 2] at hw'
    have htest : halfMassWithin ψ ((r + ε / 2) / h + 2) := by
      refine ⟨a + ((w.1 : ZMod l), (w.2 : ZMod l)), hw'.trans ?_⟩
      have re : (∑ u, if (torusDist u (a + ((w.1 : ZMod l), (w.2 : ZMod l))) : ℝ) ≤
            (r + ε / 2) / h + 2 then ‖ψ u‖ ^ 2 else 0) =
          ∑ x, if (torusDist (a + x) (a + ((w.1 : ZMod l), (w.2 : ZMod l))) : ℝ) ≤
            (r + ε / 2) / h + 2 then ‖ψ (a + x)‖ ^ 2 else 0 :=
        (Equiv.sum_comp (Equiv.addLeft a) fun u =>
          if (torusDist u (a + ((w.1 : ZMod l), (w.2 : ZMod l))) : ℝ) ≤ (r + ε / 2) / h + 2
          then ‖ψ u‖ ^ 2 else 0).symm
      rw [re]
      refine Finset.sum_le_sum fun x _ => ?_
      have hd : torusDist (a + x) (a + ((w.1 : ZMod l), (w.2 : ZMod l))) ≤
          planeDist (x.1.valMinAbs, x.2.valMinAbs) w := by
        have e : torusDist (a + x) (a + ((w.1 : ZMod l), (w.2 : ZMod l))) =
            torusDist x ((w.1 : ZMod l), (w.2 : ZMod l)) := by
          rw [halfMass_torusDist_shift, add_sub_cancel_left]
        have c1 := halfMass_cyclic_le l x.1.valMinAbs w.1
        have c2 := halfMass_cyclic_le l x.2.valMinAbs w.2
        rw [ZMod.coe_valMinAbs] at c1 c2
        rw [e]
        exact max_le_max c1 c2
      by_cases p1 : (planeDist (x.1.valMinAbs, x.2.valMinAbs) w : ℝ) ≤ (r + ε / 2) / h + 2
      · rw [ite_eq_left p1, ite_eq_left ((Nat.cast_le.2 hd).trans p1)]
      · rw [ite_eq_right p1]
        split_ifs <;> positivity
    have up : (torusRadius ψ : ℝ) ≤ (r + ε / 2) / h + 2 :=
      not_lt.1 fun hlt => (torusRadius_tests hψ _).2.1 hlt htest
    have := mul_le_mul_of_nonneg_left up hh.le
    rw [mul_add, mul_div_cancel₀ _ hh.ne'] at this
    linarith
  · -- lower bound: the pieces of a ball of the torus in the lift
    by_contra hc
    push Not at hc
    set R := torusRadius ψ
    have hR0 : (0 : ℝ) ≤ h * R := by positivity
    have htest : halfMassWithin ψ (R : ℝ) :=
      not_not.1 (mt (torusRadius_tests hψ (R : ℝ)).2.2 (lt_irrefl _))
    obtain ⟨z, hz⟩ := htest
    set c : Plane := ((z - a).1.valMinAbs, (z - a).2.valMinAbs) with hcdef
    have c1 : (c.1 : ZMod l) = (z - a).1 := ZMod.coe_valMinAbs _
    have c2 : (c.2 : ZMod l) = (z - a).2 := ZMod.coe_valMinAbs _
    -- the sites whose class lies in the ball, and the mass of the lift on them
    let P : Plane → Prop := fun y =>
      torusDist ((y.1 : ZMod l), (y.2 : ZMod l)) ((c.1 : ZMod l), (c.2 : ZMod l)) ≤ R
    have half : (1 : ℝ) / 2 ≤ ∑' y, if P y then ‖g y‖ ^ 2 else 0 := by
      rw [hgdef, halfMass_torusLift_sum sg a ψ P]
      refine hz.trans (le_of_eq ?_)
      have re : (∑ u, if (torusDist u z : ℝ) ≤ R then ‖ψ u‖ ^ 2 else 0) =
          ∑ x, if (torusDist (a + x) z : ℝ) ≤ R then ‖ψ (a + x)‖ ^ 2 else 0 :=
        (Equiv.sum_comp (Equiv.addLeft a) fun u =>
          if (torusDist u z : ℝ) ≤ R then ‖ψ u‖ ^ 2 else 0).symm
      rw [re]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e' : P (x.1.valMinAbs, x.2.valMinAbs) ↔ (torusDist (a + x) z : ℝ) ≤ R := by
        simp only [P, c1, c2, ZMod.coe_valMinAbs, Prod.mk.eta, halfMass_torusDist_shift,
          Nat.cast_le]
      exact if_congr e'.symm rfl rfl
    have pieces : ∀ y, P y → ∃ w : Plane, ((l : ℤ) ∣ w.1 - c.1 ∧ (l : ℤ) ∣ w.2 - c.2) ∧
        planeDist y w ≤ R := fun y hy => by
      obtain ⟨w1, d1, e1⟩ := halfMass_cyclic_lift ((le_max_left _ _).trans hy)
      obtain ⟨w2, d2, e2⟩ := halfMass_cyclic_lift ((le_max_right _ _).trans hy)
      exact ⟨(w1, w2), ⟨d1, d2⟩, max_le e1 e2⟩
    -- at most one piece meets the square that carries the profile
    have one : ∃ d : ℝ × ℝ, ∀ x : ℝ × ℝ, P (⌊x.1 / h⌋, ⌊x.2 / h⌋) →
        x ∈ Metric.closedBall d (h * (R + 1 / 2)) ∪ (Metric.closedBall z₀ K)ᶜ := by
      by_cases hex : ∃ w : Plane, ((l : ℤ) ∣ w.1 - c.1 ∧ (l : ℤ) ∣ w.2 - c.2) ∧
          ∃ x ∈ Metric.closedBall z₀ (K : ℝ), planeDist (⌊x.1 / h⌋, ⌊x.2 / h⌋) w ≤ R
      · obtain ⟨w, hw1, x', hx', hd'⟩ := hex
        refine ⟨(h * (w.1 + 1 / 2), h * (w.2 + 1 / 2)), fun x hx => ?_⟩
        obtain ⟨v, hv1, hd⟩ := pieces _ hx
        by_cases hxK : x ∈ Metric.closedBall z₀ (K : ℝ)
        · left
          have m1 := halfMass_cell_mem hh hd
          have m2 := halfMass_cell_mem hh hd'
          have : v = w := by
            refine halfMass_unique hh (l := l) ?_ ?_ ?_
            · have := dvd_sub hv1.1 hw1.1
              rwa [sub_sub_sub_cancel_right] at this
            · have := dvd_sub hv1.2 hw1.2
              rwa [sub_sub_sub_cancel_right] at this
            · rw [Metric.mem_closedBall] at m1 m2 hxK hx'
              have t1 := dist_triangle4 ((h * (v.1 + 1 / 2), h * (v.2 + 1 / 2)) : ℝ × ℝ) x x'
                (h * (w.1 + 1 / 2), h * (w.2 + 1 / 2))
              have t2 := dist_triangle_right x x' z₀
              rw [dist_comm] at m1
              have hRr : h * R < r - ε := by linarith
              have e3 : h * (R + 1 / 2) = h * R + h / 2 := by ring
              have e4 : h * l = l * h := mul_comm _ _
              linarith
          rwa [this] at m1
        · exact Or.inr hxK
      · refine ⟨z₀, fun x hx => Or.inr fun hxK => hex ?_⟩
        obtain ⟨v, hv1, hd⟩ := pieces _ hx
        exact ⟨v, hv1, x, hxK, hd⟩
    obtain ⟨d, hd⟩ := one
    set F := stepFun h g
    have Fi : Integrable fun x => ‖F x‖ ^ 2 := F2.integrable_norm_pow two_ne_zero
    have split : (∑' y, if P y then ‖g y‖ ^ 2 else 0) ≤
        (∫ x in Metric.closedBall d (h * (R + 1 / 2)), ‖F x‖ ^ 2) +
          ∫ x in (Metric.closedBall z₀ K)ᶜ, ‖F x‖ ^ 2 := by
      refine (halfMass_restrict_le hh gs P (Metric.isClosed_closedBall.measurableSet.union
        Metric.isClosed_closedBall.measurableSet.compl) hd).trans ?_
      rw [← integral_add_measure Fi.integrableOn Fi.integrableOn]
      exact integral_mono_measure (Measure.restrict_union_le _ _)
        (Eventually.of_forall fun x => by positivity)
        (Integrable.add_measure Fi.integrableOn Fi.integrableOn)
    -- the piece in the square of the profile
    obtain ⟨f₁, f₂, hopt⟩ := orbit_optimizer hQ z₀ hθ
    have uL : MemLp (fun x => θ * (q (x - z₀) : ℂ)) 2 := hopt.1.1
    have um : cMass (fun x => θ * (q (x - z₀) : ℂ)) = 1 := hopt.2.1
    have dist2 : ∫ x, ‖F x - θ * (q (x - z₀) : ℂ)‖ ^ 2 ≤ γ ^ 2 :=
      halfMass_sq_le (F2.sub uL) hn
    have near : (∫ x in Metric.closedBall d (h * (R + 1 / 2)), ‖F x‖ ^ 2) ≤ m + 2 * γ := by
      have hρ : h * (R + 1 / 2) ≤ r - ε / 2 := by
        rw [mul_add]
        linarith
      have hmax : max (r - ε / 2) 0 = r - ε / 2 := max_eq_left (by linarith)
      have s : Real.sqrt (cMass fun x => F x - θ * (q (x - z₀) : ℂ)) ≤ γ :=
        (Real.sqrt_le_left γ0.le).2 dist2
      have cl := (abs_le.1 (massFun_close F2 uL F1 um (r - ε / 2))).2
      have orb := halfMass_massFun_orbit qL z₀ hθ (r - ε / 2)
      rw [hm, hmax]
      linarith [(halfMass_le_massFun F2 d (h * (R + 1 / 2))).trans (halfMass_massFun_mono F2 hρ)]
    have far := halfMass_outside F2 z₀ hθ uL dist2 hK
    have γm : γ ≤ (1 / 2 - m) / 4 := min_le_right _ _
    have γ8 : γ ≤ 1 / 8 := by linarith
    have : γ * γ ≤ (1 / 2 - m) / 4 * (1 / 8) := mul_le_mul γm γ8 γ0.le (by linarith)
    nlinarith

end AndersonEdge
