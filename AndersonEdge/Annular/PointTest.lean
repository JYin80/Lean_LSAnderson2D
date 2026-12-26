module

public import AndersonEdge.Annular.Column
public import AndersonEdge.Annular.Event
public import AndersonEdge.Annular.Interior

/-!
# The point test

(21.12) [eq:W34] on a finite square: the two tilted responses to one source, averaged over the box
off the centre, differ by a fixed amount.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

/-- The properties of the gauge and of the field used in §§21.4–21.6 on one square: ranges of the
mesh, of the side and of `m`, local bounds `K`, both tilted forms within `ε` of the free ones, and
the bond expansion. -/
structure NearFree {N : ℕ} [NeZero N] (K ε h m₀ m : ℝ) (Y Z q : Site N → ℝ) : Prop where
  /-- The mesh is positive. -/
  h_pos : 0 < h
  /-- The mesh is small. -/
  h_le : h ≤ 1 / 200
  /-- The scaled side. -/
  side : 8 ≤ h * N
  /-- The constant `m` from below. -/
  m_ge : 1 / 3 ≤ m
  /-- The constant `m` from above. -/
  m_le : m ≤ 3
  /-- The supremum of the gauge. -/
  sup : ∀ x, |Y x| ≤ ε
  /-- The first differences of the gauge. -/
  grad : GradLoc K h Y
  /-- The potential of the bond expansion. -/
  pot : PotLoc K h q
  /-- The two tilted forms. -/
  close : TiltClose ε h m₀ m Y Z
  /-- The bond expansion. -/
  bond : BondExp h m₀ Y Z q

/-- The mean of the difference of the two unweighted columns over the box: the left side of
(21.12) [eq:W34] with the normalized indicator of the box as bump. -/
def boxTest {N : ℕ} [NeZero N] (h : ℝ) (z : Site N) (g : ℝ → Site N → ℂ) : ℂ :=
  (((bumpBox h z).card : ℝ)⁻¹ : ℂ) * ∑ x ∈ bumpBox h z, colDiff h z g x

/-! ### The adjoint and the inverse -/

/-- The adjoint of the pencil has the shift factor `1/ζ̄`; for `ζ_τ` it is `ζ_{-τ}`, that is
`G₋₁ = G₁^*` in §21.5 [sub:propagate-5]. -/
theorem annPen_adjoint {N : ℕ} [NeZero N] (h m₀ : ℝ) {ζ ζ' : ℂ} (hζ : ζ' * star ζ = 1)
    (Z : Site N → ℝ) (f g : Site N → ℂ) :
    ∑ x, star (f x) * annPen h ζ m₀ Z g x = ∑ x, star (annPen h ζ' m₀ Z f x) * g x := by
  have h1 : star ζ' = ζ⁻¹ := by
    have h := congrArg star hζ
    rw [star_mul, star_star, star_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have h2 : star ζ'⁻¹ = ζ := by rw [star_inv₀, h1, inv_inv]
  have sh : ∀ e : Site N, ∑ x, star (f x) * g (x + e) = ∑ x, star (f (x - e)) * g x := fun e => by
    rw [← Equiv.sum_comp (Equiv.addRight e) fun x => star (f (x - e)) * g x]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have sh' : ∀ e : Site N, ∑ x, star (f x) * g (x - e) = ∑ x, star (f (x + e)) * g x := fun e => by
    have h := sh (-e)
    simpa only [← sub_eq_add_neg, sub_neg_eq_add] using h
  have hl : ∀ x, star (f x) * annPen h ζ m₀ Z g x = ((h : ℂ) ^ 2)⁻¹ * (4 * (star (f x) * g x) -
      ζ * (star (f x) * g (x + (1, 0))) - ζ⁻¹ * (star (f x) * g (x - (1, 0))) -
      star (f x) * g (x + (0, 1)) - star (f x) * g (x - (0, 1))) -
      ((m₀ + Z x : ℝ) : ℂ) * (star (f x) * g x) := fun x => by
    rw [annPen, annLap]
    ring
  have hr : ∀ x, star (annPen h ζ' m₀ Z f x) * g x = ((h : ℂ) ^ 2)⁻¹ * (4 * (star (f x) * g x) -
      ζ * (star (f (x - (1, 0))) * g x) - ζ⁻¹ * (star (f (x + (1, 0))) * g x) -
      star (f (x - (0, 1))) * g x - star (f (x + (0, 1))) * g x) -
      ((m₀ + Z x : ℝ) : ℂ) * (star (f x) * g x) := fun x => by
    have e1 : star (h : ℂ) = h := Complex.conj_ofReal h
    have e2 : star ((m₀ + Z x : ℝ) : ℂ) = ((m₀ + Z x : ℝ) : ℂ) := Complex.conj_ofReal _
    have e3 : star (4 : ℂ) = 4 := star_ofNat 4
    rw [annPen, annLap]
    simp only [star_sub, star_mul', star_inv₀, star_pow, e1, e2, e3, h1] at h2 ⊢
    rw [h2]
    ring
  simp only [hl, hr, Finset.sum_sub_distrib, ← Finset.mul_sum, sh, sh']

variable {N : ℕ} [NeZero N]

/-- The weight is positive for the parameters of `NearFree`. -/
private lemma point_weight_pos {A h m : ℝ} (hA : 0 < A) (hR : 1 ≤ h * N)
    (hw : CountWeight A (h * N) (tiltW h 1 m : Site N → ℝ)) (k : Site N) : 0 < tiltW h 1 m k :=
  (inv_pos.mpr (mul_pos hA (by linarith))).trans_le (hw.lower k)

/-- The weighted norm of a positive weight is not negative. -/
private lemma point_wForm_nonneg (R : ℝ) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    (f : Site N → ℂ) : 0 ≤ wForm R w f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _))

omit [NeZero N] in
/-- `v = e^Y (e^{-Y} v)`. -/
private lemma point_regauge (Y : Site N → ℝ) (v : Site N → ℂ) (x : Site N) :
    (Real.exp (Y x) : ℂ) * unGauge Y v x = v x := by
  rw [unGauge, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

omit [NeZero N] in
/-- `𝓑_τ (e^{-Y} g) = e^Y (L_τ - m₀ - Z) g` (§21.5 [sub:propagate-5]). -/
private lemma point_conj (h : ℝ) (ζ : ℂ) (m₀ : ℝ) (Y Z : Site N → ℝ) (g : Site N → ℂ)
    (x : Site N) :
    conjOp h ζ m₀ Y Z (unGauge Y g) x = (Real.exp (Y x) : ℂ) * annPen h ζ m₀ Z g x := by
  simp only [conjOp, point_regauge, annPen]

/-- The two tilted pencils are invertible (§21.5 [sub:propagate-5]). -/
theorem tilt_solve {N : ℕ} [NeZero N] {K ε h m₀ m : ℝ} {Y Z q : Site N → ℝ}
    (hF : NearFree K ε h m₀ m Y Z q) (hε : ε ≤ 1 / 2) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (f : Site N → ℂ) : ∃! g : Site N → ℂ, ∀ x, annPen h (tiltZ N h τ) m₀ Z g x = f x := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  have hR : 1 ≤ h * N := by linarith [hF.side]
  have hw := HA N h m hF.h_pos (hF.h_le.trans (by norm_num)) hR hF.m_ge hF.m_le
  have hpos := point_weight_pos hA hR hw
  let T : (Site N → ℂ) →ₗ[ℂ] (Site N → ℂ) :=
    { toFun := annPen h (tiltZ N h τ) m₀ Z
      map_add' := fun g g' => funext fun x => by
        simp only [annPen, annLap, Pi.add_apply]
        ring
      map_smul' := fun c g => funext fun x => by
        simp only [annPen, annLap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hT : ∀ g x, T g x = annPen h (tiltZ N h τ) m₀ Z g x := fun _ _ => rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun g hg => ?_
    have h1 : conjOp h (tiltZ N h τ) m₀ Y Z (unGauge Y g) = 0 := funext fun x => by
      rw [point_conj, ← hT, hg, Pi.zero_apply, mul_zero]
    have h2 := tilt_inverse hF.h_pos hε hpos hF.close hτ (unGauge Y g)
    have h3 : wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) (0 : Site N → ℂ) = 0 := by
      simp [wForm, gridHat]
    rw [h1, h3, Real.sqrt_zero, mul_zero] at h2
    have h4 : wForm (h * N) (tiltW h 1 m) (unGauge Y g) = 0 :=
      (Real.sqrt_eq_zero (point_wForm_nonneg _ hpos _)).mp (le_antisymm h2 (Real.sqrt_nonneg _))
    have h5 : ∀ k, gridHat (unGauge Y g) k = 0 := fun k => by
      have h6 := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 (by linarith))
      have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hpos k).le (sq_nonneg _)).mp h6 k (Finset.mem_univ _)
      simpa using (mul_eq_zero.mp h7).resolve_left (hpos k).ne'
    funext x
    rw [← point_regauge Y g x, ← gridHat_inversion (unGauge Y g) x]
    simp only [h5, zero_mul, Finset.sum_const_zero, mul_zero, Pi.zero_apply]
  have hbij : Function.Bijective T := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨g, hg, hu⟩ := hbij.existsUnique f
  exact ⟨g, fun x => by rw [← hT, hg], fun g' hg' => hu g' (funext fun x => by rw [hT, hg'])⟩

/-! ### The comparison in the fourth norm -/

/-- The norm of weight `1/w` is attained: some `f` has the norm of `F` in the space of weight `w`
and pairs with `F` to its square (§21.2 [sub:propagate-2]). -/
private lemma point_dual (h : ℝ) {w : Site N → ℝ} (hw : ∀ k, 0 < w k) (F : Site N → ℂ) :
    ∃ f : Site N → ℂ, wForm (h * N) w f = wForm (h * N) (fun k => (w k)⁻¹) F ∧
      (h : ℂ) ^ 2 * ∑ x, star (f x) * F x =
        ((wForm (h * N) (fun k => (w k)⁻¹) F : ℝ) : ℂ) := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  let T : (Site N → ℂ) →ₗ[ℂ] (Site N → ℂ) :=
    { toFun := gridHat
      map_add' := fun f g => funext fun k => by
        simp only [gridHat, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a f => funext fun k => by
        simp only [gridHat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have hT : ∀ f k, T f k = gridHat f k := fun _ _ => rfl
  have hinj : Function.Injective T := fun f g hfg => funext fun x => by
    rw [← gridHat_inversion f x, ← gridHat_inversion g x]
    exact Finset.sum_congr rfl fun k _ => by rw [← hT, hfg, hT]
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.mp hinj
    fun k => (((w k)⁻¹ : ℝ) : ℂ) * gridHat F k
  have hf' : ∀ k, gridHat f k = (((w k)⁻¹ : ℝ) : ℂ) * gridHat F k := fun k => by rw [← hT, hf]
  refine ⟨f, ?_, ?_⟩
  · rw [wForm, wForm]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hk : w k ≠ 0 := (hw k).ne'
    rw [hf', norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw k).le)]
    field_simp
  · have e1 : ∀ k, (N : ℂ) ^ 2 * star (gridHat f k) =
        ∑ x, star (f x) * Anderson2D.Fourier.phase N k x := fun k => by
      rw [gridHat, star_mul', star_inv₀, star_pow, star_natCast, mul_inv_cancel_left₀ hN, star_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul', star_star, mul_comm]
    have e2 : ∑ x, star (f x) * F x = ∑ k, (N : ℂ) ^ 2 * star (gridHat f k) * gridHat F k := by
      simp only [e1, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← gridHat_inversion F x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e3 : ∀ k, (N : ℂ) ^ 2 * star (gridHat f k) * gridHat F k =
        (N : ℂ) ^ 2 * (((w k)⁻¹ * ‖gridHat F k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      have e4 : star (((w k)⁻¹ : ℝ) : ℂ) = (((w k)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      have e5 : star (gridHat F k) * gridHat F k = (‖gridHat F k‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        exact Complex.ofReal_pow _ _
      rw [hf', star_mul', e4, Complex.ofReal_mul, Complex.ofReal_pow, ← e5]
      ring
    rw [e2, Finset.sum_congr rfl fun k _ => e3 k, ← Finset.mul_sum, wForm]
    push_cast
    ring

/-- For `Y = 0`, `Z = 0` and `m₀ = m` both forms are the free ones. -/
private lemma point_close_free (h m : ℝ) : TiltClose 0 h m m (0 : Site N → ℝ) 0 := by
  intro τ _ f g
  have e : ∀ x, conjOp h (tiltZ N h τ) m 0 0 g x -
      (annLap h (tiltZ N h τ) g x - ((m : ℝ) : ℂ) * g x) = 0 := fun x => by
    simp only [conjOp, Pi.zero_apply, Real.exp_zero, Complex.ofReal_one, one_mul, add_zero,
      sub_self]
  simp only [e, mul_zero, Finset.sum_const_zero, norm_zero, zero_mul, le_refl]

/-- `|e^t - 1| ≤ 2 |t|` and `e^t ≤ 2` for `|t| ≤ 1/2`. -/
private lemma point_exp {t ε : ℝ} (ht : |t| ≤ ε) (hε : ε ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * ε ∧ Real.exp t ≤ 2 := by
  have h1 := Real.abs_exp_sub_one_le (ht.trans (hε.trans (by norm_num)))
  have h2 := (abs_le.mp h1).2
  exact ⟨by linarith, by linarith⟩

/-- `embed_dual` for a function dominated by a multiple of `φ`. -/
private lemma point_dual_le {A C h : ℝ} (hC : 0 < C) {w : Site N → ℝ}
    (H : ∀ f : Site N → ℂ, wForm (h * N) (fun k => (w k)⁻¹) f ≤
      C * (h ^ 2 * ∑ x, ‖f x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ))
    (hA : 0 ≤ A) {φ f : Site N → ℂ} (hf : ∀ x, ‖f x‖ ≤ A * ‖φ x‖) :
    Real.sqrt (wForm (h * N) (fun k => (w k)⁻¹) f) ≤
      A * Real.sqrt (C * (h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
  set P := h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ) with hP
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : h ^ 2 * ∑ x, ‖f x‖ ^ (4 / 3 : ℝ) ≤ A ^ (4 / 3 : ℝ) * P := by
    rw [hP, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Real.mul_rpow hA (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hf x) (by norm_num)
  have h2 : (A ^ (4 / 3 : ℝ) * P) ^ (3 / 2 : ℝ) = A ^ 2 * P ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) hP0, ← Real.rpow_mul hA]
    norm_num
  have h3 : wForm (h * N) (fun k => (w k)⁻¹) f ≤ A ^ 2 * (C * P ^ (3 / 2 : ℝ)) := by
    refine (H f).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => by positivity)) h1 (by norm_num)) hC.le).trans
      (le_of_eq ?_))
    rw [h2]
    ring
  refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]

/-- The two bounds in the fourth norm of §21.5 [sub:propagate-5]: a solution against its right side
in the norm of exponent `4/3`, and the difference of the solution and the free solution. -/
private lemma point_four : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (K ε h m₀ m : ℝ)
    (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q → ε ≤ 1 / 2 → ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
    ∀ φ g : Site N → ℂ, (∀ x, annPen h (tiltZ N h τ) m₀ Z g x = φ x) →
      h ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ C * (h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ)) ^ 3 ∧
      ∀ g₀ : Site N → ℂ, (∀ x, annPen h (tiltZ N h τ) m 0 g₀ x = φ x) →
        h ^ 2 * ∑ x, ‖g x - g₀ x‖ ^ 4 ≤
          C * ε ^ 4 * (h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨C₄, hC₄, H₄⟩ := embed_four hA
  obtain ⟨Cd, hCd, Hd⟩ := embed_dual hA
  refine ⟨198656 * C₄ * Cd ^ 2, by positivity, ?_⟩
  intro N _ K ε h m₀ m Y Z q hF hε τ hτ φ g hg
  have hh := hF.h_pos
  have hR : 1 ≤ h * N := by linarith [hF.side]
  have hw := HA N h m hh (hF.h_le.trans (by norm_num)) hR hF.m_ge hF.m_le
  have hpos := point_weight_pos hA hR hw
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF.sup 0)
  have hdual := fun f => Hd N h _ hh hR hw f
  obtain ⟨P, hP⟩ : ∃ P, P = h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨D, hD⟩ : ∃ D, D = Real.sqrt (Cd * P ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hD4 : D ^ 4 = Cd ^ 2 * P ^ 3 := by
    have e1 : D ^ 2 = Cd * P ^ (3 / 2 : ℝ) := by
      rw [hD, Real.sq_sqrt (mul_nonneg hCd.le (Real.rpow_nonneg hP0 _))]
    have e2 : (P ^ (3 / 2 : ℝ)) ^ 2 = P ^ 3 := by
      rw [← Real.rpow_mul_natCast hP0, ← Real.rpow_natCast P 3]
      norm_num
    calc D ^ 4 = (D ^ 2) ^ 2 := by ring
      _ = Cd ^ 2 * P ^ 3 := by rw [e1, mul_pow, e2]
  -- the embedding in the form used below
  have four : ∀ (f : Site N → ℂ) (a : ℝ), 0 ≤ a →
      Real.sqrt (wForm (h * N) (tiltW h 1 m) f) ≤ a → h ^ 2 * ∑ x, ‖f x‖ ^ 4 ≤ C₄ * a ^ 4 := by
    intro f a ha hf
    refine (H₄ N h _ hh hR hw f).trans (mul_le_mul_of_nonneg_left ?_ hC₄.le)
    have h1 := (Real.sqrt_le_left ha).mp hf
    calc wForm (h * N) (tiltW h 1 m) f ^ 2 ≤ (a ^ 2) ^ 2 :=
          pow_le_pow_left₀ (point_wForm_nonneg _ hpos f) h1 2
      _ = a ^ 4 := by ring
  have hexp : ∀ x, |Real.exp (Y x) - 1| ≤ 2 * ε ∧ Real.exp (Y x) ≤ 2 := fun x =>
    point_exp (hF.sup x) hε
  obtain ⟨p, hp⟩ : ∃ p, p = unGauge Y g := ⟨_, rfl⟩
  have hpg : ∀ x, (Real.exp (Y x) : ℂ) * p x = g x := fun x => by rw [hp, point_regauge]
  have hBp : ∀ x, conjOp h (tiltZ N h τ) m₀ Y Z p x = (Real.exp (Y x) : ℂ) * φ x := fun x => by
    rw [hp, point_conj, hg]
  -- the weighted norm of the solution
  have hpX : Real.sqrt (wForm (h * N) (tiltW h 1 m) p) ≤ 4 * D := by
    have h1 := tilt_inverse hh hε hpos hF.close hτ p
    have h2 := point_dual_le hCd hdual zero_le_two (φ := φ)
      (f := conjOp h (tiltZ N h τ) m₀ Y Z p) fun x => by
        rw [hBp, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hexp x).2 (norm_nonneg _)
    rw [← hP, ← hD] at h2
    linarith
  have hp4 := four p _ (by positivity) hpX
  refine ⟨?_, fun g₀ hg₀ => ?_⟩
  · have h1 : h ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ 16 * (h ^ 2 * ∑ x, ‖p x‖ ^ 4) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← hpg x, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (hexp x).2 4).trans (by norm_num)
    have h2 : C₄ * (4 * D) ^ 4 = 256 * C₄ * Cd ^ 2 * P ^ 3 := by rw [mul_pow, hD4]; ring
    have h3 : 0 ≤ C₄ * Cd ^ 2 * P ^ 3 := by positivity
    rw [← hP]
    linarith
  -- the difference in the weighted norm
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℂ, v = fun x => p x - g₀ x := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : Site N → ℂ, F = conjOp h (tiltZ N h τ) m 0 0 v := ⟨_, rfl⟩
  have hFx : ∀ x, F x = ((Real.exp (Y x) - 1 : ℝ) : ℂ) * φ x -
      (conjOp h (tiltZ N h τ) m₀ Y Z p x -
        (annLap h (tiltZ N h τ) p x - ((m : ℝ) : ℂ) * p x)) := fun x => by
    have h1 := hg₀ x
    rw [annPen, Pi.zero_apply, add_zero] at h1
    have h2 : annLap h (tiltZ N h τ) v x =
        annLap h (tiltZ N h τ) p x - annLap h (tiltZ N h τ) g₀ x := by
      rw [hv]
      simp only [annLap]
      ring
    have h3 : F x = annLap h (tiltZ N h τ) v x - ((m : ℝ) : ℂ) * v x := by
      rw [hFd]
      simp only [conjOp, Pi.zero_apply, Real.exp_zero, Complex.ofReal_one, one_mul, add_zero]
    have h4 : v x = p x - g₀ x := by rw [hv]
    rw [h3, h2, h4, hBp]
    push_cast
    linear_combination -h1
  have hvX : Real.sqrt (wForm (h * N) (tiltW h 1 m) v) ≤ 12 * ε * D := by
    have h1 := tilt_inverse hh (by norm_num) hpos (point_close_free h m) hτ v
    rw [← hFd] at h1
    obtain ⟨f, hf, hfF⟩ := point_dual h hpos F
    set b := Real.sqrt (wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) F) with hb
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hbb : b * b = wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) F :=
      Real.mul_self_sqrt (point_wForm_nonneg _ (fun k => inv_pos.mpr (hpos k)) F)
    have h2 := wForm_duality hh hpos f fun x => ((Real.exp (Y x) - 1 : ℝ) : ℂ) * φ x
    have h3 := hF.close τ hτ f p
    rw [hf, ← hb] at h2 h3
    have h4 := point_dual_le hCd hdual (mul_nonneg zero_le_two hε0) (φ := φ)
      (f := fun x => ((Real.exp (Y x) - 1 : ℝ) : ℂ) * φ x) fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hexp x).1 (norm_nonneg _)
    rw [← hP, ← hD] at h4
    have h5 : b * b ≤ b * (2 * ε * D) + ε * (b * (4 * D)) := by
      have h6 : ((b * b : ℝ) : ℂ) =
          (h : ℂ) ^ 2 * (∑ x, star (f x) * (((Real.exp (Y x) - 1 : ℝ) : ℂ) * φ x)) -
          (h : ℂ) ^ 2 * ∑ x, star (f x) * (conjOp h (tiltZ N h τ) m₀ Y Z p x -
            (annLap h (tiltZ N h τ) p x - ((m : ℝ) : ℂ) * p x)) := by
        rw [hbb, ← hfF, ← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [hFx, mul_sub])
      have h7 : b * b = ‖((b * b : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hb0 hb0)]
      rw [h7, h6]
      exact (norm_sub_le _ _).trans (add_le_add (h2.trans (mul_le_mul_of_nonneg_left h4 hb0))
        (h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpX hb0) hε0)))
    have h8 : b ≤ 6 * ε * D := by
      rcases hb0.eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      · exact le_of_mul_le_mul_left (h5.trans (le_of_eq (by ring))) h0
    linarith
  have hv4 := four v _ (by positivity) hvX
  have h1 : h ^ 2 * ∑ x, ‖g x - g₀ x‖ ^ 4 ≤
      8 * ((2 * ε) ^ 4 * (h ^ 2 * ∑ x, ‖p x‖ ^ 4) + h ^ 2 * ∑ x, ‖v x‖ ^ 4) := by
    have e : 8 * ((2 * ε) ^ 4 * (h ^ 2 * ∑ x, ‖p x‖ ^ 4) + h ^ 2 * ∑ x, ‖v x‖ ^ 4) =
        h ^ 2 * ∑ x, 8 * ((2 * ε) ^ 4 * ‖p x‖ ^ 4 + ‖v x‖ ^ 4) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    have h2 : g x - g₀ x = ((Real.exp (Y x) - 1 : ℝ) : ℂ) * p x + v x := by
      rw [← hpg x, hv]
      push_cast
      ring
    have h3 : ‖g x - g₀ x‖ ≤ 2 * ε * ‖p x‖ + ‖v x‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hexp x).1 (norm_nonneg _)
    have h4 := add_pow_le (show 0 ≤ 2 * ε * ‖p x‖ by positivity) (norm_nonneg (v x)) 4
    rw [mul_pow] at h4
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 4).trans (h4.trans (le_of_eq (by norm_num)))
  have h2 := mul_le_mul_of_nonneg_left hp4 (show 0 ≤ (2 * ε) ^ 4 by positivity)
  have h3 : 8 * ((2 * ε) ^ 4 * (C₄ * (4 * D) ^ 4) + C₄ * (12 * ε * D) ^ 4) =
      198656 * C₄ * ε ^ 4 * D ^ 4 := by ring
  have h4 : 198656 * C₄ * ε ^ 4 * D ^ 4 = 198656 * C₄ * Cd ^ 2 * ε ^ 4 * P ^ 3 := by
    rw [hD4]
    ring
  rw [← hP]
  linarith

/-! ### Balls on the torus and the unweighted solutions -/

/-- The cyclic distance through the centred representative of the difference. -/
private lemma point_cyc (s t : ZMod N) : cyclicDist s t = (t - s).valMinAbs.natAbs := by
  rw [← neg_sub s t, ZMod.natAbs_valMinAbs_neg, cyclicDist, ZMod.valMinAbs_natAbs_eq_min,
    ← neg_sub s t, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The scaled first centred coordinate is at most the scaled distance. -/
private lemma point_cen_le {h : ℝ} (hh : 0 ≤ h) (z x : Site N) :
    |h * (Packet.cen (x - z)).1| ≤ h * torusDist z x := by
  have h1 : (x.1 - z.1).valMinAbs.natAbs ≤ torusDist z x := by
    rw [← point_cyc]
    exact le_max_left _ _
  have h2 : |((Packet.cen (x - z)).1 : ℝ)| ≤ torusDist z x := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h1
  rw [abs_mul, abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left h2 hh

/-- The centred representative of an integer is not larger than the integer. -/
private lemma point_abs_cast (k : ℤ) : (k : ZMod N).valMinAbs.natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two N _ k (ZMod.coe_valMinAbs (k : ZMod N))
    (ZMod.natAbs_valMinAbs_le _)

/-- The mass of a ball from above. -/
private lemma point_ball_le (z : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) ≤
      (2 * r + h) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r / h⌋₊ := ⟨_, rfl⟩
  have hnr : h * n ≤ r := by
    have h1 : (n : ℝ) ≤ r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hsub : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r) ⊆
      (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).image
        fun p => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) := by
    intro y hy
    have h1 : torusDist z y ≤ n := by
      rw [hn]
      exact Nat.le_floor ((le_div_iff₀' hh).mpr (Finset.mem_filter.mp hy).2)
    rw [torusDist, point_cyc, point_cyc] at h1
    refine Finset.mem_image.mpr ⟨((y.1 - z.1).valMinAbs, (y.2 - z.2).valMinAbs),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩, ?_⟩
    simp only [ZMod.coe_valMinAbs, add_sub_cancel]
  have h2 : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card ≤
      (2 * n + 1) * (2 * n + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    have h3 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [Finset.card_product, Int.card_Icc, h3]
  have h3 : ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) ≤
      (2 * n + 1) * (2 * n + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * n + 1) * (2 * n + 1)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (2 * (h * n) + h) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The mass of a ball from below, also for a ball of one site. -/
private lemma point_ball_ge (z : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hN : r < h * N) :
    r ^ 2 ≤ h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r / h⌋₊ := ⟨_, rfl⟩
  have hnr : h * n ≤ r := by
    have h1 : (n : ℝ) ≤ r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hnr' : r ≤ h * (n + 1) := by
    have h1 : r / h < n + 1 := hn ▸ Nat.lt_floor_add_one _
    exact ((div_lt_iff₀' hh).mp h1).le
  have hnN : n < N := by
    have h1 : (n : ℝ) < N := lt_of_mul_lt_mul_left (hnr.trans_lt hN) hh.le
    exact_mod_cast h1
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → Site N,
      F = fun p => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) := ⟨_, rfl⟩
  have cast_inj : ∀ i j : ℕ, i < n + 1 → j < n + 1 → (i : ZMod N) = j → i = j := by
    intro i j hi hj hij
    have h1 := congrArg ZMod.val hij
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h1
  have hsub : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image F ⊆
      Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    have h3 : torusDist z (F p) ≤ n := by
      rw [torusDist, point_cyc, point_cyc, hF]
      simp only [add_sub_cancel_left]
      have h4 := point_abs_cast (N := N) p.1
      have h5 := point_abs_cast (N := N) p.2
      rw [Int.cast_natCast, Int.natAbs_natCast] at h4 h5
      omega
    have h4 : (torusDist z (F p) : ℝ) ≤ n := by exact_mod_cast h3
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mul_le_mul_of_nonneg_left h4 hh.le).trans hnr⟩
  have hcard : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image F).card =
      (n + 1) * (n + 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro p hp p' hp' hpp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨h1', h2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp')
    rw [hF] at hpp
    obtain ⟨e1, e2⟩ := Prod.mk.inj hpp
    exact Prod.ext
      (cast_inj _ _ (Finset.mem_range.mp h1) (Finset.mem_range.mp h1') (add_left_cancel e1))
      (cast_inj _ _ (Finset.mem_range.mp h2) (Finset.mem_range.mp h2') (add_left_cancel e2))
  have h1 : ((n : ℝ) + 1) * (n + 1) ≤
      ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) := by
    have h2 := Finset.card_le_card hsub
    rw [hcard] at h2
    exact_mod_cast h2
  calc r ^ 2 ≤ (h * (n + 1)) ^ 2 := pow_le_pow_left₀ hr hnr' 2
    _ = h ^ 2 * ((n + 1) * (n + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

omit [NeZero N] in
/-- The bond expansion for `Y = t` constant: the potential is `m₀ + Z`. -/
private lemma point_bond_const (h m₀ t : ℝ) (Z : Site N → ℝ) :
    BondExp h m₀ (fun _ => t) Z fun x => m₀ + Z x := by
  intro ζ g x
  simp only [conjOp, annLap, annDiv, two_mul, Real.exp_add]
  push_cast
  ring

/-- The free pencil is the case `Y = 0`, `Z = 0`, `m₀ = m`, `q = m`; `37` bounds `m²` times the mass
of a unit ball. -/
private lemma point_free {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 200) (hN : 8 ≤ h * N)
    (hm : 1 / 3 ≤ m) (hm' : m ≤ 3) :
    NearFree 37 0 h m m (0 : Site N → ℝ) 0 fun x => m + (0 : Site N → ℝ) x where
  h_pos := hh
  h_le := hh'
  side := hN
  m_ge := hm
  m_le := hm'
  sup x := by rw [Pi.zero_apply, abs_zero]
  grad a := by simp
  pot a := by
    have h1 := point_ball_le a hh zero_le_one
    have h2 : m ^ 2 ≤ 9 := by nlinarith
    have h3 : (2 * 1 + h) ^ 2 ≤ (401 / 200) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    simp only [Pi.zero_apply, add_zero, Finset.sum_const, nsmul_eq_mul]
    calc _ = h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist a y ≤ 1).card : ℝ) *
          m ^ 2 := by ring
      _ ≤ (401 / 200) ^ 2 * 9 := mul_le_mul (h1.trans h3) h2 (sq_nonneg _) (by norm_num)
      _ ≤ 37 := by norm_num
  close := point_close_free h m
  bond := point_bond_const h m 0 0

omit [NeZero N] in
/-- The modulus of the exponential weight. -/
private lemma point_shift_norm {h τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (z x : Site N) {r : ℝ}
    (hr : |h * (Packet.cen (x - z)).1| ≤ r) : ‖shiftPow (tiltZ N h τ) z x‖ ≤ Real.exp r := by
  have h1 : ‖tiltZ N h τ‖ = Real.exp (-(τ * h)) := by
    rw [tiltZ, Complex.norm_exp]
    simp
  rw [shiftPow, norm_zpow, h1, ← Real.rpow_intCast, ← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  have h2 := abs_le.mp hr
  rcases hτ with rfl | rfl <;> linarith [h2.1, h2.2]

/-- Multiplication by the exponential weight removes the tilt away from the seam
(§21.5 [sub:propagate-5]). -/
private lemma point_untilt (h m₀ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (Z : Site N → ℝ) (z y : Site N)
    (hy : 2 * |(Packet.cen (y - z)).1| + 2 < N) (ψ : Site N → ℂ) :
    annPen h 1 m₀ Z (fun x => shiftPow ζ z x * ψ x) y =
      shiftPow ζ z y * annPen h ζ m₀ Z ψ y := by
  have step : ∀ n : ZMod N, 2 * |n.valMinAbs| + 2 < N →
      (n + 1).valMinAbs = n.valMinAbs + 1 ∧ (n - 1).valMinAbs = n.valMinAbs - 1 := by
    intro n hn
    have h1 := abs_lt.mp (show |n.valMinAbs| < N by omega)
    have h2 := le_abs_self n.valMinAbs
    have h3 := neg_abs_le n.valMinAbs
    constructor <;> rw [ZMod.valMinAbs_spec] <;>
      refine ⟨by simp [ZMod.coe_valMinAbs], ?_, ?_⟩ <;> omega
  obtain ⟨s1, s2⟩ := step (y - z).1 hy
  have e1 : shiftPow ζ z (y + (1, 0)) = shiftPow ζ z y * ζ := by
    have e : (Packet.cen (y + (1, 0) - z)).1 = (Packet.cen (y - z)).1 + 1 := by
      simp only [Packet.cen]
      rw [← s1, add_sub_right_comm, Prod.fst_add]
    rw [shiftPow, shiftPow, e, zpow_add_one₀ hζ]
  have e2 : shiftPow ζ z (y - (1, 0)) = shiftPow ζ z y * ζ⁻¹ := by
    have e : (Packet.cen (y - (1, 0) - z)).1 = (Packet.cen (y - z)).1 - 1 := by
      simp only [Packet.cen]
      rw [← s2, sub_right_comm, Prod.fst_sub]
    rw [shiftPow, shiftPow, e, zpow_sub_one₀ hζ]
  have e3 : shiftPow ζ z (y + (0, 1)) = shiftPow ζ z y := by simp [shiftPow, Packet.cen]
  have e4 : shiftPow ζ z (y - (0, 1)) = shiftPow ζ z y := by simp [shiftPow, Packet.cen]
  simp only [annPen, annLap, e1, e2, e3, e4, inv_one, one_mul]
  ring

/-- The Hölder bound near `z` of the unweighted solution (§21.5 [sub:propagate-5]). -/
private lemma point_holder (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) : ∃ L : ℝ, 0 < L ∧
    ∀ (N : ℕ) [NeZero N] (ε h m₀ m : ℝ) (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q →
    ε ≤ 1 / 2 → ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ (z : Site N) (φ ψ : Site N → ℂ),
    (∀ x, annPen h (tiltZ N h τ) m₀ Z ψ x = φ x) →
    (h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ)) ^ 3 ≤ M → h ^ 2 * ∑ x, ‖φ x‖ ^ 2 ≤ M →
    ∀ y : Site N, h * torusDist z y ≤ 1 →
      ‖ψ z - shiftPow (tiltZ N h τ) z y * ψ y‖ ≤ L * Real.sqrt (h * torusDist z y) := by
  obtain ⟨C₄, hC₄, H₄⟩ := point_four
  obtain ⟨C, hC, H⟩ := interior_gauge
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 2 := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos 2
  have hK0 : 0 < K := by linarith
  have hKr : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK0 _
  refine ⟨C * K ^ (3 / 2 : ℝ) * (Real.sqrt (17 + E ^ 4 * (C₄ * M)) + Real.sqrt (E ^ 2 * M)),
    by positivity, ?_⟩
  intro N _ ε h m₀ m Y Z q hF hε τ hτ z φ ψ hψ hφ₁ hφ₂ y hy
  have hh := hF.h_pos
  have hh' := hF.h_le
  have hside := hF.side
  have hN0 : (1600 : ℝ) ≤ N := by nlinarith
  obtain ⟨U, hU⟩ : ∃ U : Site N → ℂ, U = fun x => shiftPow (tiltZ N h τ) z x * ψ x := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℂ, f = fun x => shiftPow (tiltZ N h τ) z x * φ x := ⟨_, rfl⟩
  have hw : ∀ x : Site N, h * torusDist z x ≤ 2 * 1 → ‖shiftPow (tiltZ N h τ) z x‖ ≤ E :=
    fun x hx => hE ▸ point_shift_norm hτ z x ((point_cen_le hh.le z x).trans (by linarith))
  have heq : ∀ x, h * torusDist z x ≤ 2 * 1 → annPen h 1 m₀ Z U x = f x := fun x hx => by
    have h0 : tiltZ N h τ ≠ 0 := Complex.exp_ne_zero _
    rw [hU, hf, point_untilt h m₀ h0 Z z x ?_ ψ, hψ]
    have h1 := (point_cen_le hh.le z x).trans hx
    rw [abs_mul, abs_of_pos hh] at h1
    have h2 : h * |((Packet.cen (x - z)).1 : ℝ)| ≤ h * (N / 4) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hh
    have h4 : 2 * |((Packet.cen (x - z)).1 : ℝ)| + 2 < N := by linarith
    exact_mod_cast h4
  have hI := H N h 1 K m₀ Y Z q U f z hh (by linarith) le_rfl hside hK
    (fun x => (hF.sup x).trans (hε.trans (by norm_num))) hF.grad hF.pot hF.bond heq
  have d0 : h * (torusDist z z : ℝ) ≤ 1 := by
    have h1 : torusDist z z = 0 := by simp [torusDist, point_cyc]
    rw [h1, Nat.cast_zero, mul_zero]
    exact zero_le_one
  have h1 := hI.holder z y d0 hy
  have hUz : U z = ψ z := by simp [hU, shiftPow, Packet.cen]
  have hUy : U y = shiftPow (tiltZ N h τ) z y * ψ y := by rw [hU]
  rw [hUz, hUy, div_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.sqrt_nonneg _))
  -- the two second norms
  have b1 : ballSq h z (2 * 1) U ≤ 17 + E ^ 4 * (C₄ * M) := by
    have c1 := point_ball_le z hh (show (0 : ℝ) ≤ 2 * 1 by norm_num)
    have c2 : (2 * (2 * 1) + h) ^ 2 ≤ (17 : ℝ) := by nlinarith
    have c3 := (H₄ N K ε h m₀ m Y Z q hF hε τ hτ φ ψ hψ).1.trans
      (mul_le_mul_of_nonneg_left hφ₁ hC₄.le)
    have c4 : ballSq h z (2 * 1) U ≤
        h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ 2 * 1).card : ℝ) +
          E ^ 4 * (h ^ 2 * ∑ x, ‖ψ x‖ ^ 4) := by
      have c5 : ∑ x with h * torusDist z x ≤ 2 * 1, ‖U x‖ ^ 2 ≤
          ∑ x with h * torusDist z x ≤ 2 * 1, (1 + E ^ 4 * ‖ψ x‖ ^ 4) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have c6 : ‖U x‖ ≤ E * ‖ψ x‖ := by
          rw [hU, norm_mul]
          exact mul_le_mul_of_nonneg_right (hw x (Finset.mem_filter.mp hx).2) (norm_nonneg _)
        have c7 := pow_le_pow_left₀ (norm_nonneg _) c6 4
        rw [mul_pow] at c7
        nlinarith [sq_nonneg (‖U x‖ ^ 2 - 1), sq_nonneg (‖U x‖ ^ 2)]
      have c8 : ∑ x with h * torusDist z x ≤ 2 * 1, ‖ψ x‖ ^ 4 ≤ ∑ x, ‖ψ x‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => by positivity
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_one ((Finset.card _ : ℕ) : ℝ)] at c5
      have c9 := mul_le_mul_of_nonneg_left (c5.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left c8 (show 0 ≤ E ^ 4 by positivity)))) (sq_nonneg h)
      rw [ballSq]
      linarith
    have c10 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ E ^ 4 by positivity)
    linarith
  have b2 : ballSq h z (2 * 1) f ≤ E ^ 2 * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hφ₂ (sq_nonneg E))
    rw [ballSq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun x _ _ => by positivity)
    rw [hf, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (hw x (Finset.mem_filter.mp hx).2) 2) (sq_nonneg _)
  rw [dataNorm, inv_one, one_mul, one_mul]
  exact add_le_add (Real.sqrt_le_sqrt b1) (Real.sqrt_le_sqrt b2)

/-- The difference at `z` of the solution and the free solution is of order `ε^{1/2}`: the average
over the ball of radius `ε` in §21.5 [sub:propagate-5]. -/
private lemma point_value (K M : ℝ) (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (ε h m₀ m : ℝ) (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q →
    0 < ε → ε ≤ 1 / 2 → ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ (z : Site N) (φ ψ ψ₀ : Site N → ℂ),
    (∀ x, annPen h (tiltZ N h τ) m₀ Z ψ x = φ x) → (∀ x, annPen h (tiltZ N h τ) m 0 ψ₀ x = φ x) →
    (h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ)) ^ 3 ≤ M → h ^ 2 * ∑ x, ‖φ x‖ ^ 2 ≤ M →
      ‖ψ z - ψ₀ z‖ ≤ C * Real.sqrt ε := by
  obtain ⟨C₄, hC₄, H₄⟩ := point_four
  obtain ⟨L, hL, HL⟩ := point_holder (max K 1) M (le_max_right _ _) hM
  obtain ⟨L₀, hL₀, HL₀⟩ := point_holder 37 M (by norm_num) hM
  have hE0 := Real.exp_pos 1
  refine ⟨L + L₀ + Real.exp 1 * (1 + C₄ * M), by positivity, ?_⟩
  intro N _ ε h m₀ m Y Z q hF hε0 hε τ hτ z φ ψ ψ₀ hψ hψ₀ hφ₁ hφ₂
  have hh := hF.h_pos
  have hF' : NearFree (max K 1) ε h m₀ m Y Z q :=
    { hF with
      grad := fun a => (hF.grad a).trans (le_max_left _ _)
      pot := fun a => (hF.pot a).trans (le_max_left _ _) }
  have hF₀ := point_free (N := N) hh hF.h_le hF.side hF.m_ge hF.m_le
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun y : Site N => h * torusDist z y ≤ ε := ⟨_, rfl⟩
  have hmass : ε ^ 2 ≤ h ^ 2 * (S.card : ℝ) :=
    hS ▸ point_ball_ge z hh hε0.le (by linarith [hF.side])
  have hne : S.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp fun h0 => ?_
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero] at hmass
    exact absurd hmass (not_le.mpr (by positivity))
  -- a site of the ball at which the difference is at most its mean
  obtain ⟨y, hyS, hy⟩ := Finset.exists_min_image S (fun x => ‖ψ x - ψ₀ x‖ ^ 4) hne
  have h1 : ‖ψ y - ψ₀ y‖ ≤ (1 + C₄ * M) * Real.sqrt ε := by
    have a1 : (S.card : ℝ) * ‖ψ y - ψ₀ y‖ ^ 4 ≤ ∑ x, ‖ψ x - ψ₀ x‖ ^ 4 := by
      rw [← nsmul_eq_mul]
      exact (Finset.card_nsmul_le_sum S _ _ hy).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun x _ _ => by positivity)
    have a2 := (H₄ N K ε h m₀ m Y Z q hF hε τ hτ φ ψ hψ).2 ψ₀ hψ₀
    have a3 := mul_le_mul_of_nonneg_left hφ₁ (show 0 ≤ C₄ * ε ^ 4 by positivity)
    have a4 := mul_le_mul_of_nonneg_right hmass (show 0 ≤ ‖ψ y - ψ₀ y‖ ^ 4 by positivity)
    have a5 := mul_le_mul_of_nonneg_left a1 (sq_nonneg h)
    have a6 : ε ^ 2 * ‖ψ y - ψ₀ y‖ ^ 4 ≤ ε ^ 2 * (C₄ * M * ε ^ 2) := by linarith
    have a7 := le_of_mul_le_mul_left a6 (by positivity)
    have a8 : C₄ * M ≤ (1 + C₄ * M) ^ 4 := by
      have a9 : 0 ≤ C₄ * M := by positivity
      have a10 := le_self_pow₀ (show 1 ≤ 1 + C₄ * M by linarith) (four_ne_zero)
      linarith
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (a7.trans ?_)
    have a11 : Real.sqrt ε ^ 4 = ε ^ 2 := by
      calc Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 := by ring
        _ = ε ^ 2 := by rw [Real.sq_sqrt hε0.le]
    rw [mul_pow, a11]
    exact mul_le_mul_of_nonneg_right a8 (sq_nonneg _)
  have hyε : h * torusDist z y ≤ ε := by
    rw [hS] at hyS
    exact (Finset.mem_filter.mp hyS).2
  have hy1 : h * torusDist z y ≤ 1 := by linarith
  have hroot := Real.sqrt_le_sqrt hyε
  have h2 := (HL N ε h m₀ m Y Z q hF' hε τ hτ z φ ψ hψ hφ₁ hφ₂ y hy1).trans
    (mul_le_mul_of_nonneg_left hroot hL.le)
  have h3 := (HL₀ N 0 h m m 0 0 _ hF₀ (by norm_num) τ hτ z φ ψ₀ hψ₀ hφ₁ hφ₂ y hy1).trans
    (mul_le_mul_of_nonneg_left hroot hL₀.le)
  have h4 : ‖shiftPow (tiltZ N h τ) z y‖ ≤ Real.exp 1 :=
    point_shift_norm hτ z y ((point_cen_le hh.le z y).trans hy1)
  have h5 := mul_le_mul h4 h1 (norm_nonneg _) hE0.le
  rw [← norm_mul] at h5
  have e : ψ z - ψ₀ z = (ψ z - shiftPow (tiltZ N h τ) z y * ψ y) -
      (ψ₀ z - shiftPow (tiltZ N h τ) z y * ψ₀ y) +
        shiftPow (tiltZ N h τ) z y * (ψ y - ψ₀ y) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

/-! ### The transposed equation -/

omit [NeZero N] in
/-- The shift factor of the adjoint pencil is `ζ_{-τ}`. -/
private lemma point_tilt_adjoint (h τ : ℝ) : tiltZ N h (-τ) * star (tiltZ N h τ) = 1 := by
  rw [tiltZ, tiltZ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]
  refine congrArg Complex.exp ?_
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The mean of an unweighted column over the box is the value at `z` of the solution for the
opposite slope (§21.5 [sub:propagate-5]). -/
private lemma point_transpose {h m₀ τ : ℝ} (hh : 0 < h) (Z : Site N → ℝ) (z : Site N)
    {φ ψ g : Site N → ℂ} (hφ : ∀ x, φ x = if x ∈ bumpBox h z then
      ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ)⁻¹ * star (shiftPow (tiltZ N h τ) z x) else 0)
    (hψ : ∀ x, annPen h (tiltZ N h (-τ)) m₀ Z ψ x = φ x)
    (hg : ∀ x, annPen h (tiltZ N h τ) m₀ Z g x = pointMass h z x) :
    (((bumpBox h z).card : ℝ)⁻¹ : ℂ) *
      ∑ x ∈ bumpBox h z, shiftPow (tiltZ N h τ) z x * g x = star (ψ z) := by
  have h1 := annPen_adjoint h m₀ (point_tilt_adjoint (N := N) h τ) Z ψ g
  have hh2 : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')
  have h2 : ∑ x, star (ψ x) * annPen h (tiltZ N h τ) m₀ Z g x =
      star (ψ z) * ((h : ℂ) ^ 2)⁻¹ := by
    rw [Finset.sum_eq_single z (fun x _ hx => by rw [hg, pointMass, ite_eq_right hx, mul_zero])
      fun hz => absurd (Finset.mem_univ z) hz, hg, pointMass, ite_eq_left rfl]
  have h3 : ∑ x, star (annPen h (tiltZ N h (-τ)) m₀ Z ψ x) * g x =
      ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ)⁻¹ *
        ∑ x ∈ bumpBox h z, shiftPow (tiltZ N h τ) z x * g x := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ bumpBox h z),
      Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ bumpBox h z), add_zero]
    · refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
      have e : star ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ) =
          ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [hψ, hφ, ite_eq_left hx, star_mul', star_star, star_inv₀, e, mul_assoc]
    · intro x hx
      rw [hψ, hφ, ite_eq_right (Finset.mem_filter.mp hx).2, star_zero, zero_mul]
  rw [h2, h3] at h1
  have h4 : star (ψ z) = (h : ℂ) ^ 2 * (star (ψ z) * ((h : ℂ) ^ 2)⁻¹) := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hh2, mul_one]
  rw [h4, h1, ← mul_assoc]
  refine congrArg (· * _) ?_
  push_cast
  rw [mul_inv, mul_inv_cancel_left₀ hh2]

/-- The two norms of the normalized indicator of the box times a bounded weight. -/
private lemma point_data {h c τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (z : Site N) (hc : 0 < c)
    (hB : c ≤ h ^ 2 * (bumpBox h z).card) {φ : Site N → ℂ}
    (hφ : ∀ x, φ x = if x ∈ bumpBox h z then
      ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ)⁻¹ * star (shiftPow (tiltZ N h τ) z x) else 0) :
    (h ^ 2 * ∑ x, ‖φ x‖ ^ (4 / 3 : ℝ)) ^ 3 ≤ Real.exp 1 ^ 4 / c ∧
      h ^ 2 * ∑ x, ‖φ x‖ ^ 2 ≤ Real.exp 1 ^ 4 / c := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = h ^ 2 * (bumpBox h z).card := ⟨_, rfl⟩
  rw [← hb] at hB hφ
  have hb0 : 0 < b := hc.trans_le hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ Real.one_le_exp zero_le_one
  have hE0 : 0 < E := by linarith
  have h1 : ∀ x ∈ bumpBox h z, ‖φ x‖ ≤ E / b := fun x hx => by
    obtain ⟨-, a1, a2, -⟩ := Finset.mem_filter.mp hx
    rw [hφ, ite_eq_left hx, norm_mul, norm_star, norm_inv, Complex.norm_of_nonneg hb0.le,
      div_eq_inv_mul, hE]
    exact mul_le_mul_of_nonneg_left (point_shift_norm hτ z x
      (abs_le.mpr ⟨by linarith, by linarith⟩)) (inv_nonneg.mpr hb0.le)
  have h2 : ∀ x ∉ bumpBox h z, ‖φ x‖ = 0 := fun x hx => by rw [hφ, ite_eq_right hx, norm_zero]
  have h3 : ∀ (F : ℝ → ℝ) (a : ℝ), F 0 = 0 → (∀ x ∈ bumpBox h z, F ‖φ x‖ ≤ a) →
      h ^ 2 * ∑ x, F ‖φ x‖ ≤ b * a := fun F a h0 ha => by
    rw [← Finset.sum_subset (Finset.subset_univ (bumpBox h z)) fun x _ hx => by rw [h2 x hx, h0],
      hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ ha
  have hcb : ∀ a : ℝ, 0 ≤ a → a / b ≤ a / c := fun a ha =>
    div_le_div_of_nonneg_left ha hc hB
  rw [← hE]
  constructor
  · have h4 := h3 (fun t => t ^ (4 / 3 : ℝ)) ((E / b) ^ (4 / 3 : ℝ))
      (Real.zero_rpow (by norm_num)) fun x hx =>
        Real.rpow_le_rpow (norm_nonneg _) (h1 x hx) (by norm_num)
    have h5 : ((E / b) ^ (4 / 3 : ℝ)) ^ 3 = (E / b) ^ 4 := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast (E / b) 4]
      norm_num
    refine (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => by positivity)) h4 3).trans ?_
    rw [mul_pow, h5]
    refine le_trans (le_of_eq ?_) (hcb _ (by positivity))
    field_simp
  · have h4 := h3 (fun t => t ^ 2) ((E / b) ^ 2) (by norm_num) fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (h1 x hx) 2
    refine h4.trans (le_trans (le_of_eq ?_) ((hcb (E ^ 2) (by positivity)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hE1 (by norm_num)) hc.le)))
    field_simp

/-- The mean over the box through the two transposed solutions. -/
private lemma point_boxTest {h m₀ : ℝ} (hh : 0 < h) (Z : Site N → ℝ) (z : Site N)
    {φ ψ : ℝ → Site N → ℂ} {g : ℝ → Site N → ℂ}
    (hφ : ∀ τ x, φ τ x = if x ∈ bumpBox h z then
      ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ)⁻¹ * star (shiftPow (tiltZ N h τ) z x) else 0)
    (hψ : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ x, annPen h (tiltZ N h (-τ)) m₀ Z (ψ τ) x = φ τ x)
    (hg : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ x,
      annPen h (tiltZ N h τ) m₀ Z (g τ) x = pointMass h z x) :
    boxTest h z g = star (ψ 1 z) - star (ψ (-1) z) := by
  rw [← point_transpose hh Z z (hφ 1) (hψ 1 (Or.inl rfl)) (hg 1 (Or.inl rfl)),
    ← point_transpose hh Z z (hφ (-1)) (hψ (-1) (Or.inr rfl)) (hg (-1) (Or.inr rfl)),
    ← mul_sub, ← Finset.sum_sub_distrib, boxTest]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [colDiff])

/-- (21.12) [eq:W34]. The lower bound `c` is absolute, and the closeness `ε` depends on the local
bounds `K` only. -/
theorem point_test : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ (N : ℕ) [NeZero N] (h m₀ m : ℝ) (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q →
    ∀ (z : Site N) (g : ℝ → Site N → ℂ),
    (∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ x, annPen h (tiltZ N h τ) m₀ Z (g τ) x = pointMass h z x) →
      c ≤ ‖boxTest h z g‖ := by
  obtain ⟨c, hc, Hc⟩ := free_lower
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp 1 ^ 4 / c := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  refine ⟨c / 2, by positivity, fun K => ?_⟩
  obtain ⟨C, hC, HC⟩ := point_value K M hM0
  refine ⟨min (1 / 2) ((c / (4 * C)) ^ 2), by positivity, min_le_left _ _, ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 2) ((c / (4 * C)) ^ 2) := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hε1 : ε ≤ 1 / 2 := hε ▸ min_le_left _ _
  have hroot : C * Real.sqrt ε ≤ c / 4 := by
    have h1 : Real.sqrt ε ≤ c / (4 * C) :=
      (Real.sqrt_le_left (by positivity)).mpr (hε ▸ min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left h1 hC.le).trans (le_of_eq ?_)
    field_simp
  intro N _ h m₀ m Y Z q hF z g hg
  have hh := hF.h_pos
  have hF₀ := point_free (N := N) hh hF.h_le hF.side hF.m_ge hF.m_le
  have neg : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → -τ = 1 ∨ -τ = -1 := by
    rintro τ (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  -- the free columns and the transposed solutions
  choose! g₀ hg₀ using fun (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) =>
    (tilt_solve hF₀ (by norm_num) hτ (pointMass h z)).exists
  obtain ⟨hB, hlow⟩ := Hc N h m hh (hF.h_le.trans (by norm_num)) hF.side hF.m_ge hF.m_le z g₀ hg₀
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → Site N → ℂ, ∀ τ x, φ τ x = if x ∈ bumpBox h z then
      ((h ^ 2 * (bumpBox h z).card : ℝ) : ℂ)⁻¹ * star (shiftPow (tiltZ N h τ) z x) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  choose! ψ hψ using fun (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) =>
    (tilt_solve hF hε1 (neg τ hτ) (φ τ)).exists
  choose! ψ₀ hψ₀ using fun (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) =>
    (tilt_solve hF₀ (by norm_num) (neg τ hτ) (φ τ)).exists
  have hdiff : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ‖ψ τ z - ψ₀ τ z‖ ≤ c / 4 := fun τ hτ => by
    obtain ⟨h1, h2⟩ := point_data hτ z hc hB (hφ τ)
    rw [← hM] at h1 h2
    exact (HC N ε h m₀ m Y Z q hF hε0 hε1 (-τ) (neg τ hτ) z (φ τ) (ψ τ) (ψ₀ τ) (hψ τ hτ)
      (hψ₀ τ hτ) h1 h2).trans hroot
  have e := point_boxTest hh Z z hφ hψ hg
  have e₀ := point_boxTest hh 0 z hφ hψ₀ hg₀
  -- the free mean
  have hcard : 0 < ((bumpBox h z).card : ℝ) :=
    pos_of_mul_pos_right (hc.trans_le hB) (sq_nonneg h)
  have hfree : c ≤ ‖boxTest h z g₀‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have h1 : (boxTest h z g₀).re =
        ((bumpBox h z).card : ℝ)⁻¹ * ∑ x ∈ bumpBox h z, (colDiff h z g₀ x).re := by
      rw [boxTest, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    have h2 := Finset.card_nsmul_le_sum (bumpBox h z) _ c hlow
    rw [nsmul_eq_mul] at h2
    rw [h1, le_inv_mul_iff₀ hcard]
    exact h2
  have hclose : ‖boxTest h z g₀ - boxTest h z g‖ ≤ c / 4 + c / 4 := by
    have h1 : boxTest h z g₀ - boxTest h z g =
        star (ψ (-1) z - ψ₀ (-1) z) - star (ψ 1 z - ψ₀ 1 z) := by
      rw [e, e₀, star_sub, star_sub]
      ring
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star, norm_star]
    exact add_le_add (hdiff _ (Or.inr rfl)) (hdiff _ (Or.inl rfl))
  have h1 := norm_sub_norm_le (boxTest h z g₀) (boxTest h z g)
  linarith

end AndersonEdge.Annular
