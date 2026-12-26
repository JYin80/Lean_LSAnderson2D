module

public import AndersonEdge.Action.Lattice
public import AndersonEdge.Form.LocalForm

/-!
# The window and the distance to the fields with a gauge

The parameters near a limit point `(h₀, τ₀)` for the statements of §§5.3–5.5 on tori, and the event
`𝒜(D, r)` of §5.4 [ext:4.4]: the Euclidean distance of the potential on a square to the set on which
the comparison (3.2) [gauge:close] holds.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The parameters of §5.3 [ext:4.3] near a limit point `(h₀, τ₀)`: the mesh `h = λ√s` is within `δ`
of `h₀`, `s ≥ s₀`, the scaled energies `(sg E - B_λ) / h²` in the Borel set `J` are within `δ` of
`τ₀`, and the side of the torus is at least `S / h`. There is no condition on the length of `J`. -/
structure WindowAt (h₀ τ₀ δ s₀ S sg lam s : ℝ) (J : Set ℝ) (l : ℕ) : Prop where
  /-- The edge. -/
  sign : IsEdgeSign sg
  /-- The disorder is positive. -/
  lam_pos : 0 < lam
  /-- The parameter `s` is at least one. -/
  one_le : 1 ≤ s
  /-- The parameter `s` is above the threshold. -/
  s_ge : s₀ ≤ s
  /-- The mesh is at most one. -/
  h_le : lam * Real.sqrt s ≤ 1
  /-- The mesh is near its limit. -/
  h_near : |lam * Real.sqrt s - h₀| ≤ δ
  /-- The window is a Borel set. -/
  meas : MeasurableSet J
  /-- The scaled energies are near their limit. -/
  energy : ∀ E ∈ J, |sg * E - (shiftedEdge lam + τ₀ * (lam ^ 2 * s))| ≤ δ * (lam ^ 2 * s)
  /-- The side of the torus. -/
  side : S ≤ l * (lam * Real.sqrt s)

/-- The set `Ω` of §5.4 [ext:4.4] on the square of radius `R`: the potentials there for which one
multiplier gives (3.2) [gauge:close] at the precision `ζ`. -/
def rareBase (lam h ζ : ℝ) (R : ℕ) : Set (cbox R → ℝ) :=
  {v | ∃ ω : Plane → ℝ, (∀ p : cbox R, ω p = v p) ∧ FormClose lam h ζ (cbox R) ω}

/-- The Euclidean distance of the potential on the square of radius `R` to the set `Ω` of
§5.4 [ext:4.4]. The event `𝒜(D, r)` is `r √s < rareDist`. -/
def rareDist (lam s ζ : ℝ) (R : ℕ) (ω : Plane → ℝ) : ℝ :=
  Metric.infDist (WithLp.toLp 2 fun p : cbox R => ω p)
    (WithLp.toLp 2 '' rareBase lam (lam * Real.sqrt s) ζ R)

/-! ### The distance on a square -/

/-- The Euclidean distance of two restrictions to the square of radius `R`. -/
private lemma distance_dist (R : ℕ) (ω ω' : Plane → ℝ) :
    dist (WithLp.toLp 2 fun p : cbox R => ω p) (WithLp.toLp 2 fun p : cbox R => ω' p) =
      Real.sqrt (∑ p ∈ cbox R, (ω p - ω' p) ^ 2) := by
  rw [EuclideanSpace.dist_eq, ← Finset.sum_coe_sort (cbox R)]
  simp [Real.dist_eq, sq_abs]

/-- The distance to `Ω` is continuous in the potential on the plane. -/
private lemma distance_continuous (lam s ζ : ℝ) (R : ℕ) : Continuous (rareDist lam s ζ R) :=
  (Metric.continuous_infDist_pt _).comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p : cbox R => continuous_apply (p : Plane)))

/-- The set `Ω` is closed. -/
private lemma distance_closed (lam h ζ : ℝ) (R : ℕ) : IsClosed (rareBase lam h ζ R) := by
  let E : (cbox R → ℝ) → Plane → ℝ := fun v x => if hx : x ∈ cbox R then v ⟨x, hx⟩ else 0
  have hE : Continuous E := continuous_pi fun x => by
    by_cases hx : x ∈ cbox R
    · simp only [E, hx, dite_true]
      exact continuous_apply _
    · simp only [E, hx, dite_false]
      exact continuous_const
  have h' : rareBase lam h ζ R = E ⁻¹' {ω | FormClose lam h ζ (cbox R) ω} := by
    ext v
    constructor
    · rintro ⟨ω, hω, hc⟩
      exact (form_congr fun x hx => by simp [E, hx, ← hω ⟨x, hx⟩]).1.1 hc
    · exact fun hc => ⟨E v, fun p => by simp [E, p.property], hc⟩
  rw [h']
  exact (formClose_isClosed _).preimage hE

/-! ### The constant potential -/

/-- For the constant potential `λω = λ² c_λ` the form of `K_h` is `d_h`, (3.1) [gauge:units]. -/
private lemma distance_localForm {lam h : ℝ} (hlam : 0 < lam) {D : Finset Plane} {v : Plane → ℂ}
    (hv : ∀ x ∉ D, v x = 0) :
    localForm lam h (fun _ => lam * edgeShift lam) v = kinetic h v := by
  have sf : ∀ f : Plane → ℂ, Summable fun x => star (v x) * f x := fun f =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have sre : ∀ f : Plane → ℂ, Summable fun x => (star (v x) * f x).re := fun f =>
    (Complex.hasSum_re (sf f).hasSum).summable
  have sm : Summable fun x => ‖v x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have dir : ∀ e : Plane, Summable (fun x => ‖v (x + e) - v x‖ ^ 2) ∧
      ∑' x, ‖v (x + e) - v x‖ ^ 2 = 2 * (∑' x, ‖v x‖ ^ 2) -
        (∑' x, (star (v x) * v (x + e)).re) - ∑' x, (star (v x) * v (x - e)).re := by
    intro e
    have sm' : Summable fun x => ‖v (x + e)‖ ^ 2 := sm.comp_injective (add_left_injective e)
    have m' : ∑' x, ‖v (x + e)‖ ^ 2 = ∑' x, ‖v x‖ ^ 2 :=
      (Equiv.addRight e).tsum_eq fun x => ‖v x‖ ^ 2
    have back : ∑' x, (star (v x) * v (x - e)).re = ∑' x, (star (v x) * v (x + e)).re := by
      rw [← (Equiv.addRight e).tsum_eq fun x => (star (v x) * v (x - e)).re]
      refine tsum_congr fun x => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have pt : ∀ x, ‖v (x + e) - v x‖ ^ 2 =
        ‖v (x + e)‖ ^ 2 + ‖v x‖ ^ 2 - 2 * (star (v x) * v (x + e)).re := fun x => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have s2 := (sre fun x => v (x + e)).mul_left 2
    refine ⟨((sm'.add sm).sub s2).congr fun x => (pt x).symm, ?_⟩
    rw [tsum_congr pt, (sm'.add sm).tsum_sub s2, sm'.tsum_add sm, tsum_mul_left, m', back]
    ring
  obtain ⟨s1, d1⟩ := dir (1, 0)
  obtain ⟨s2, d2⟩ := dir (0, 1)
  have hω : lam * edgeShift lam / Real.sqrt (invDisorder lam) = lam ^ 2 * edgeShift lam := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le, div_inv_eq_mul]
    ring
  have pt : ∀ x, (star (v x) * ((shiftedEdge lam : ℂ) * v x -
      planeApply (invDisorder lam) (fun _ => lam * edgeShift lam) v x)).re =
      4 * ‖v x‖ ^ 2 - (star (v x) * v (x + (1, 0))).re - (star (v x) * v (x - (1, 0))).re -
        (star (v x) * v (x + (0, 1))).re - (star (v x) * v (x - (0, 1))).re := fun x => by
    have e : (shiftedEdge lam : ℂ) * v x -
        planeApply (invDisorder lam) (fun _ => lam * edgeShift lam) v x =
        4 * v x - v (x + (1, 0)) - v (x - (1, 0)) - v (x + (0, 1)) - v (x - (0, 1)) := by
      simp only [planeApply, hω, shiftedEdge]
      push_cast
      ring
    rw [e]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have t1 := (sm.mul_left 4).sub (sre fun x => v (x + (1, 0)))
  have t2 := t1.sub (sre fun x => v (x - (1, 0)))
  have t3 := t2.sub (sre fun x => v (x + (0, 1)))
  rw [localForm, kinetic, Complex.re_tsum (sf _), tsum_congr pt, s1.tsum_add s2, d1, d2,
    t3.tsum_sub (sre fun x => v (x - (0, 1))), t2.tsum_sub (sre fun x => v (x + (0, 1))),
    t1.tsum_sub (sre fun x => v (x - (1, 0))),
    (sm.mul_left 4).tsum_sub (sre fun x => v (x + (1, 0))), tsum_mul_left]
  ring

/-- The constant potential satisfies (3.2) [gauge:close] with `Y = 0` at every precision. -/
private lemma distance_close_const {lam h ζ : ℝ} (hlam : 0 < lam) (hζ : 0 ≤ ζ)
    (D : Finset Plane) : FormClose lam h ζ D fun _ => lam * edgeShift lam := by
  refine ⟨fun _ => 0, fun _ _ => by simpa using hζ, fun v hv => ?_⟩
  have hg : gaugeMul (fun _ => 0) v = v := by
    funext x
    simp [gaugeMul]
  rw [hg, distance_localForm hlam hv, sub_self, abs_zero]
  exact mul_nonneg hζ (add_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (tsum_nonneg fun _ => by positivity)) (tsum_nonneg fun _ => by positivity))

/-! ### Translations -/

/-- The event (3.2) [gauge:close] on `D'` gives the event for the translated potential on every set
that the translation by `c` maps into `D'`. -/
private lemma distance_translate {lam h ζ : ℝ} {D D' : Finset Plane} {c : Plane}
    (hD : ∀ x ∈ D, c + x ∈ D') {ω : Plane → ℝ} (hω : FormClose lam h ζ D' ω) :
    FormClose lam h ζ D fun y => ω (c + y) := by
  obtain ⟨Y, hY, hf⟩ := hω
  refine ⟨fun x => Y (c + x), fun x hx => hY _ (hD x hx), fun v hv => ?_⟩
  set w : Plane → ℂ := fun x => v (x - c) with hw
  have hwt : ∀ y, w (c + y) = v y := fun y => congrArg v (add_sub_cancel_left c y)
  have hw0 : ∀ x ∉ D', w x = 0 := fun x hx => by
    refine hv _ fun h' => hx ?_
    simpa using hD _ h'
  have hk : kinetic h w = kinetic h v := by
    rw [kinetic, kinetic]
    refine congrArg _ ?_
    rw [← (Equiv.addLeft c).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [Equiv.coe_addLeft, add_assoc, hwt]
  have hm : mass w = mass v := by
    rw [mass, mass, ← (Equiv.addLeft c).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [Equiv.coe_addLeft, hwt]
  have hq : localForm lam h ω (gaugeMul Y w) =
      localForm lam h (fun y => ω (c + y)) (gaugeMul (fun x => Y (c + x)) v) := by
    rw [localForm, localForm]
    refine congrArg (fun z : ℂ => (h ^ 2)⁻¹ * z.re) ?_
    rw [← (Equiv.addLeft c).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [planeApply, gaugeMul, Equiv.coe_addLeft, add_assoc, add_sub_assoc, hwt]
  have h1 := hf w hw0
  rwa [hq, hk, hm] at h1

/-- Membership in the square of radius `R` in the max distance. -/
private lemma distance_mem {R : ℕ} {y : Plane} : y ∈ cbox R ↔ planeDist y 0 ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero, max_le_iff]
  push_cast
  omega

/-! ### The statements -/

/-- The distance of §5.4 [ext:4.4] changes by at most the Euclidean norm of a change of the
potential on the square. In particular it is measurable and depends on the potential on the square
only. -/
theorem rareDist_sub_le (lam s ζ : ℝ) (R : ℕ) (ω ω' : Plane → ℝ) :
    |rareDist lam s ζ R ω - rareDist lam s ζ R ω'| ≤
      Real.sqrt (∑ p ∈ cbox R, (ω p - ω' p) ^ 2) := by
  have h := (Metric.lipschitz_infDist_pt
    (WithLp.toLp 2 '' rareBase lam (lam * Real.sqrt s) ζ R)).dist_le_mul
    (WithLp.toLp 2 fun p : cbox R => ω p) (WithLp.toLp 2 fun p : cbox R => ω' p)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, distance_dist] at h
  exact h

/-- The decomposition `V = V_base + ΔV` before (5.6) [pt:charge]. The set `Ω` is closed and never
empty. -/
theorem rareDist_base {lam s ζ : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hζ : 0 ≤ ζ) (R : ℕ)
    (ω : Plane → ℝ) : ∃ ω', FormClose lam (lam * Real.sqrt s) ζ (cbox R) ω' ∧
      Real.sqrt (∑ p ∈ cbox R, (ω p - ω' p) ^ 2) = rareDist lam s ζ R ω := by
  have hclosed : IsClosed (WithLp.toLp 2 '' rareBase lam (lam * Real.sqrt s) ζ R) := by
    have e : WithLp.toLp 2 '' rareBase lam (lam * Real.sqrt s) ζ R =
        WithLp.ofLp ⁻¹' rareBase lam (lam * Real.sqrt s) ζ R := by
      ext y
      exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun hy => ⟨_, hy, WithLp.toLp_ofLp _ _⟩⟩
    rw [e]
    exact (distance_closed _ _ _ _).preimage (PiLp.continuous_ofLp 2 _)
  have hne : (WithLp.toLp 2 '' rareBase lam (lam * Real.sqrt s) ζ R).Nonempty :=
    Set.Nonempty.image _ ⟨fun _ => lam * edgeShift lam, fun _ => lam * edgeShift lam,
      fun _ => rfl, distance_close_const hlam hζ _⟩
  obtain ⟨y, ⟨v, ⟨ω', hω', hc⟩, rfl⟩, hd⟩ :=
    hclosed.exists_infDist_eq_dist hne (WithLp.toLp 2 fun p : cbox R => ω p)
  refine ⟨ω', hc, ?_⟩
  have ev : (fun p : cbox R => ω' p) = v := funext hω'
  rw [← distance_dist R ω ω', ev]
  exact hd.symm

/-- The event of §5.4 [ext:4.4] on a square implies the event at the same `r` on every larger
square. -/
theorem rareDist_mono {lam s ζ : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hζ : 0 ≤ ζ) {R R' : ℕ}
    {c : Plane} (hc : planeDist c 0 + R ≤ R') (ω : Plane → ℝ) :
    rareDist lam s ζ R (fun y => ω (c + y)) ≤ rareDist lam s ζ R' ω := by
  obtain ⟨ω', hc', hd⟩ := rareDist_base hlam hs hζ R' ω
  have hsub : ∀ p ∈ cbox R, c + p ∈ cbox R' := fun p hp => by
    rw [distance_mem] at hp ⊢
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add, Prod.snd_add,
      max_le_iff] at hp hc ⊢
    omega
  refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _
    (show (fun p : cbox R => ω' (c + p)) ∈ rareBase lam (lam * Real.sqrt s) ζ R from
      ⟨_, fun _ => rfl, distance_translate hsub hc'⟩))).trans ?_
  rw [distance_dist R (fun y => ω (c + y)) (fun y => ω' (c + y)), ← hd]
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_image (s := cbox R) (g := fun p => c + p) (f := fun q => (ω q - ω' q) ^ 2)
    (add_right_injective c).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hsub)
    fun _ _ _ => sq_nonneg _

/-- The probability of the event of §5.4 [ext:4.4] with the sharp constant `1/2`, on the plane and
on a torus, from (3.11) [gauge:distance]. The size `B` of the square enters the threshold only. -/
theorem rareDist_tail {ζ B : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1) (hB : 1 ≤ B) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ R : ℕ,
      (R : ℝ) ≤ B * formLen (lam * Real.sqrt s) → ∀ t : ℝ, 0 ≤ t →
        planeLaw {ω | t < rareDist lam s ζ R ω} ≤
            ENNReal.ofReal (Real.exp (-(max (t - Real.sqrt (2 * Real.log 2)) 0 ^ 2 / 2))) ∧
          ∀ (l : ℕ) [NeZero l] (x : Site l), 2 * R + 1 ≤ l →
            noiseLaw l {V | t < rareDist lam s ζ R (torusPull x V)} ≤
              ENNReal.ofReal (Real.exp (-(max (t - Real.sqrt (2 * Real.log 2)) 0 ^ 2 / 2))) := by
  obtain ⟨c, C, hc, hC, hloc⟩ := localForm_close (a₀ := 2 * B + 1) (by linarith) hζ hζ'
  refine ⟨max 1 (Real.log (2 * C) / c), le_max_left _ _, fun lam s hlam hs hh R hR t ht => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hsmall : C * Real.exp (-c * s) ≤ 1 / 2 := by
    have h1 := (le_max_right _ _).trans hs
    rw [div_le_iff₀ hc] at h1
    have h2 : 2 * C ≤ Real.exp (c * s) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hlam1 : lam ≤ 1 := (le_mul_of_one_le_right hlam.le (Real.one_le_sqrt.2 hs1)).trans hh
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hL : (1 : ℝ) ≤ formLen (lam * Real.sqrt s) := by
    exact_mod_cast (Nat.one_le_ceil_iff.2 (one_div_pos.2 hh0) : 1 ≤ formLen (lam * Real.sqrt s))
  have hm : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * B + 1) * formLen (lam * Real.sqrt s) := by
    push_cast
    nlinarith
  have hbad : planeLaw {ω | ¬FormClose lam (lam * Real.sqrt s) ζ (cbox R) ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * s)) :=
    hloc lam s hlam hlam1 hs1 hh (-(R : ℤ), -(R : ℤ)) (2 * R + 1) hm
  have : IsProbabilityMeasure planeLaw := by
    unfold planeLaw
    infer_instance
  -- the event (3.2) has probability at least one half
  set G : Set (Plane → ℝ) := {ω | FormClose lam (lam * Real.sqrt s) ζ (cbox R) ω} with hG
  have hGm : MeasurableSet G := (formClose_isClosed (cbox R)).measurableSet
  have hGhalf : (1 / 2 : ENNReal) ≤ planeLaw G := by
    have h1 : planeLaw Gᶜ ≤ 1 / 2 := by
      refine (show planeLaw Gᶜ ≤ _ from hbad).trans
        ((ENNReal.ofReal_le_ofReal hsmall).trans_eq ?_)
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have h2 : (1 / 2 : ENNReal) + 1 / 2 ≤ planeLaw G + 1 / 2 :=
      calc (1 / 2 : ENNReal) + 1 / 2 = planeLaw G + planeLaw Gᶜ := by
            rw [ENNReal.add_halves, prob_add_prob_compl hGm]
        _ ≤ planeLaw G + 1 / 2 := add_le_add le_rfl h1
    exact (ENNReal.add_le_add_iff_right (by simp)).1 h2
  -- the restriction of the plane law to the square is the finite Gaussian product
  have hres : Measurable fun (ω : Plane → ℝ) (p : cbox R) => ω p := by fun_prop
  have hmap : planeLaw.map (fun (ω : Plane → ℝ) (p : cbox R) => ω p) =
      Anderson2D.Grid.stdGauss (cbox R) :=
    Measure.infinitePi_map_restrict (μ := fun _ : Plane => ProbabilityTheory.gaussianReal 0 1)
      (I := cbox R)
  set Ω := rareBase lam (lam * Real.sqrt s) ζ R with hΩ
  have hΩhalf : 1 / 2 ≤ Anderson2D.Grid.stdGauss (cbox R) Ω := by
    have hpre : (fun (ω : Plane → ℝ) (p : cbox R) => ω p) ⁻¹' Ω = G := by
      ext ω
      constructor
      · rintro ⟨ω', h1, h2⟩
        exact (form_congr fun x hx => h1 ⟨x, hx⟩).1.1 h2
      · exact fun h => ⟨ω, fun _ => rfl, h⟩
    rw [← hmap, Measure.map_apply hres (distance_closed _ _ _ _).measurableSet, hpre]
    exact hGhalf
  have htail := gaussDist_tail_le Ω hΩhalf ht
  have hE : MeasurableSet {ω : Plane → ℝ | t < rareDist lam s ζ R ω} :=
    (isOpen_lt continuous_const (distance_continuous lam s ζ R)).measurableSet
  have hplane : planeLaw {ω | t < rareDist lam s ζ R ω} ≤
      ENNReal.ofReal (Real.exp (-(max (t - Real.sqrt (2 * Real.log 2)) 0 ^ 2 / 2))) := by
    have hT : MeasurableSet {x : cbox R → ℝ |
        t < Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' Ω)} :=
      (isOpen_lt continuous_const
        ((Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 _))).measurableSet
    rw [← hmap, Measure.map_apply hres hT] at htail
    exact htail
  refine ⟨hplane, fun l _ x hl => ?_⟩
  -- the same law on an embedded square of the torus
  have hpull : Measurable (torusPull x) := Measurable.of_eval fun y =>
    measurable_pi_apply ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l)
  have h := lintegral_torusPull x (a := (-(R : ℤ), -(R : ℤ))) (m := 2 * R + 1) hl
    (F := Set.indicator {ω : Plane → ℝ | t < rareDist lam s ζ R ω} 1)
    (measurable_const.indicator hE) fun ω ω' hω => by
      have e : rareDist lam s ζ R ω = rareDist lam s ζ R ω' := by
        unfold rareDist
        congr 2
        funext p
        exact hω p p.property
      simp only [Set.indicator, Set.mem_ofPred_eq, e, Pi.one_apply]
  rw [lintegral_indicator_one hE] at h
  refine le_trans (le_of_eq ?_) (h.le.trans hplane)
  exact (lintegral_indicator_one (hpull hE)).symm

end AndersonEdge
