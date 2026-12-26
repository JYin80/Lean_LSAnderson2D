module

public import AndersonEdge.Chart.Blocks
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localization of a two-point solution, §26.2

The solutions (26.1) [eq:P1], the localized and normalized pair (26.3) [eq:P3] with its equations
(26.6) [eq:P6], and the passage from the first to the second.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace AndersonEdge.Chart

variable {N : ℕ} [NeZero N]

/-- `A f = -Δ_h f - m f - ε ξ f = N² (4 - A_hop - d - λ X) f`, §26 [sec:lattice]. -/
def siteOp (M d : ℝ) (X : Site N → ℝ) (f : Site N → ℂ) (x : Site N) : ℂ :=
  (N : ℂ) ^ 2 * ((∑ i, (f x - f (x + toSite (unitStep i)))) -
    ((d + X x / Real.sqrt M : ℝ) : ℂ) * f x)

/-- Interior sites of the square of `N` sites per side about the origin. -/
def Inner (x : Site N) : Prop := 2 * |(lift x).1| + 4 ≤ N ∧ 2 * |(lift x).2| + 4 ≤ N

/-- The symmetric solutions `(W, v)` of (26.1) [eq:P1] with suprema at most `exp (A u)`. -/
structure SymmSol (A u M d : ℝ) (X : Site N → ℝ) (W : Site N → Site N → ℂ) (v : Site N → ℂ) :
    Prop where
  /-- `W` is symmetric. -/
  symm : ∀ x y, W x y = W y x
  /-- The bound of `W`. -/
  bound : ∀ x y, ‖W x y‖ ≤ Real.exp (A * u)
  /-- The bound of `v`. -/
  bound_slot : ∀ x, ‖v x‖ ≤ Real.exp (A * u)
  /-- `A_x W = δ₀(x) v(y)` in the interior; the equation in `y` follows by symmetry. -/
  eq_pair : ∀ x y, Inner x → Inner y →
    siteOp M d X (fun x' => W x' y) x = if x = 0 then (N : ℂ) ^ 2 * v y else 0
  /-- `A v = 0` in the interior. -/
  eq_slot : ∀ x, Inner x → siteOp M d X v x = 0

/-- A localized and normalized pair `(w, a)`, (26.3) [eq:P3], with the equations of
(26.6) [eq:P6]. The number `Γ` bounds the smooth coefficients of the commutators. -/
structure Loc (A B u M d Γ : ℝ) (X : Site N → ℝ) (w : Site N → Plane → ℂ) (a : Plane → ℂ) :
    Prop where
  /-- Symmetry of `w`. -/
  symm : ∀ x n, w x n = w (x - toSite n) (-n)
  /-- The support of `w` in the difference. -/
  supp_pair : ∀ x n, 2 * parCut A u < parMesh u B N * lenZ n → w x n = 0
  /-- The support of the profile. -/
  supp_slot : ∀ n, 2 * parCut A u < parMesh u B N * lenZ n → a n = 0
  /-- The normalization `D = 1` in (26.3) [eq:P3]. -/
  normal : Real.sqrt (pairL2Sq (parMesh u B N) 1 w) +
    (parEps M N)⁻¹ * Real.sqrt (l2Sq (parMesh u B N) 1 a) = 1
  /-- The equation (26.6) [eq:P6] for `B w`. -/
  eq_sum : ∃ (c : Option (Fin 4 × Bool) → Plane → ℂ) (e : Site N → Plane → ℂ),
    (∀ t, CoefLe Γ (c t)) ∧ (∀ x, (e x).support.Finite) ∧
    Real.sqrt (pairL2Sq (parMesh u B N) 1 e) ≤ Real.exp (-(100 * u)) ∧
    ∀ x n, opB (parMesh u B N) w x n = ((2 / parK u B ^ 2 : ℝ) : ℂ) *
      (((2 * (d * N ^ 2) + parEps M N * (N * X x + N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
        (N : ℂ) ^ 2 * (srcX a x n + srcY a x n)) + pairComm (parMesh u B N) c w x n + e x n
  /-- The equation for `C w`, with signed terms and half the prefactors. -/
  eq_diff : ∃ (c : Option (Fin 4 × Bool) → Plane → ℂ) (e : Site N → Plane → ℂ),
    (∀ t, CoefLe Γ (c t)) ∧ (∀ x, (e x).support.Finite) ∧
    Real.sqrt (pairL2Sq (parMesh u B N) 1 e) ≤ Real.exp (-(100 * u)) ∧
    ∀ x n, opC (parMesh u B N) w x n = ((1 / parK u B ^ 2 : ℝ) : ℂ) *
      (((parEps M N * (N * X x - N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
        (N : ℂ) ^ 2 * (srcX a x n - srcY a x n)) + pairComm (parMesh u B N) c w x n + e x n
  /-- The profile equation, with potential `4 K⁻² (m + ε ξ(2b/K))`. -/
  eq_slot : ∃ r : Plane → ℂ, r.support.Finite ∧
    Real.sqrt (l2Sq (parMesh u B N) 1 r) ≤
      Γ * Real.sqrt (h1Sq (parMesh u B N) 1 0 a) + Real.exp (-(100 * u)) ∧
    ∀ n, blkB (parMesh u B N) (0, 0) a n = ((4 / parK u B ^ 2 : ℝ) : ℂ) *
      ((d * N ^ 2 + parEps M N * (N * X (toSite n)) : ℝ) : ℂ) * a n + r n

/-! ### Fourier coefficients of a smooth periodic function -/

/-- One difference costs one derivative. -/
private lemma localize_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {k : ℕ} {Γ : ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (h : ∀ z, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ Γ) (e z : E) :
    ‖iteratedFDeriv ℝ k (fun z => f (z + e) - f z) z‖ ≤ Γ * ‖e‖ := by
  have hk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
  have hs : ContDiff ℝ k fun z => f (z + e) := hk.comp (contDiff_id.add contDiff_const)
  have h1 : iteratedFDeriv ℝ k (fun z => f (z + e) - f z) z =
      iteratedFDeriv ℝ k f (z + e) - iteratedFDeriv ℝ k f z := by
    rw [← iteratedFDeriv_comp_add_right k e z]
    exact iteratedFDeriv_sub_apply hs.contDiffAt hk.contDiffAt
  rw [h1]
  have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ k f)
    (s := Set.univ) (x := z) (y := z + e) (C := Γ)
    (fun x _ => (hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)) x)
    (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact h x) convex_univ trivial trivial
  simpa using h2

/-- The difference of order `m` along a vector. -/
private lemma localize_iter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E) (m : ℕ) : ∀ (f : E → F) (Γ : ℝ),
    ContDiff ℝ m f → (∀ z, ‖iteratedFDeriv ℝ m f z‖ ≤ Γ) → ∀ z,
      ‖(fwdDiff e)^[m] f z‖ ≤ Γ * ‖e‖ ^ m := by
  induction m with
  | zero =>
    intro f Γ _ h z
    simpa using h z
  | succ m ih =>
    intro f Γ hf h z
    have hk : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have := ih (fwdDiff e f) (Γ * ‖e‖)
      ((hk.comp (contDiff_id.add contDiff_const)).sub hk) (localize_diff hf h e) z
    rw [Function.iterate_succ_apply]
    refine this.trans (le_of_eq ?_)
    ring

/-- A function on the plane with periods `(1, 0)` and `(0, 1)` has all integer periods. -/
private lemma localize_period {α : Type*} {f : ℝ × ℝ → α}
    (hf : ∀ z, f (z + (1, 0)) = f z ∧ f (z + (0, 1)) = f z) (z : ℝ × ℝ) (k : Plane) :
    f (z + ((k.1 : ℝ), (k.2 : ℝ))) = f z := by
  have h1 : ∀ b, Function.Periodic (fun t => f (t, b)) 1 := fun b t => by
    simpa using (hf (t, b)).1
  have h2 : ∀ a, Function.Periodic (fun t => f (a, t)) 1 := fun a t => by
    simpa using (hf (a, t)).2
  have e1 := (h1 (z.2 + k.2)).int_mul k.1 z.1
  have e2 := (h2 z.1).int_mul k.2 z.2
  simp only [mul_one] at e1 e2
  rw [← Prod.mk.eta (p := z), ← e2, ← e1]
  rfl

section Torus

open MeasureTheory UnitAddTorus

/-- The class on the torus of a point of the plane, `![z.1, z.2]`, and the function induced on the
torus by a periodic function. -/
private lemma localize_descend {f : ℝ × ℝ → ℂ} (hc : Continuous f)
    (hf : ∀ z, f (z + (1, 0)) = f z ∧ f (z + (0, 1)) = f z) :
    ∃ F : C(UnitAddTorus (Fin 2), ℂ),
      (∀ z : ℝ × ℝ, F ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)] = f z) ∧
      ∀ t : UnitAddTorus (Fin 2), ∃ z : ℝ × ℝ,
        t = ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)] := by
  have q1 : IsOpenQuotientMap (QuotientAddGroup.mk : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have q := (Homeomorph.finTwoArrow (X := UnitAddCircle)).symm.isOpenQuotientMap.comp
    (q1.prodMap q1)
  have hq : Topology.IsQuotientMap (⟨_, q.continuous⟩ : C(ℝ × ℝ, UnitAddTorus (Fin 2))) :=
    q.isQuotientMap
  have hfac : Function.FactorsThrough (⟨f, hc⟩ : C(ℝ × ℝ, ℂ))
      (⟨_, q.continuous⟩ : C(ℝ × ℝ, UnitAddTorus (Fin 2))) := by
    intro z z' h
    have h' := (Homeomorph.finTwoArrow (X := UnitAddCircle)).symm.injective h
    have key : ∀ s t : ℝ, (s : UnitAddCircle) = t → ∃ k : ℤ, s = t + k := fun s t hst => by
      have h0 : ((s - t : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hst, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
      exact ⟨k, by simp at hk; linarith⟩
    obtain ⟨a, ha⟩ := key _ _ (congrArg Prod.fst h')
    obtain ⟨b, hb⟩ := key _ _ (congrArg Prod.snd h')
    exact (congrArg f (Prod.ext ha hb)).trans (localize_period hf z' (a, b))
  refine ⟨hq.lift ⟨f, hc⟩ hfac, fun z => ?_, fun t => ?_⟩
  · exact congrArg (fun g => g z) (hq.lift_comp ⟨f, hc⟩ hfac)
  · obtain ⟨z, hz⟩ := q.surjective t
    exact ⟨z, hz.symm⟩

/-- The Fourier coefficient of a difference on the torus. -/
private lemma localize_coef_diff {F : UnitAddTorus (Fin 2) → ℂ} (hF : Continuous F)
    (a : UnitAddTorus (Fin 2)) (n : Fin 2 → ℤ) :
    mFourierCoeff (fwdDiff a F) n = (mFourier n a - 1) * mFourierCoeff F n := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  have hi : ∀ G : UnitAddTorus (Fin 2) → ℂ, Continuous G → Integrable G := fun G hG =>
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : mFourierCoeff (fun t => F (t + a)) n = mFourier n a * mFourierCoeff F n := by
    unfold mFourierCoeff
    rw [← integral_const_mul,
      ← integral_add_right_eq_self (fun t => mFourier n a * mFourier (-n) t • F t) a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h2 : (mFourier (-n) (t + a) : ℂ) * mFourier n a = mFourier (-n) t := by
      simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, Pi.add_apply,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h3 : (fourier (-n i) (a i) : ℂ) * fourier (n i) (a i) = 1 := by
        rw [← fourier_add, neg_add_cancel, fourier_zero]
      rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_assoc,
        ← fourier_apply, ← fourier_apply, h3, mul_one]
    simp only [smul_eq_mul]
    rw [← h2]
    ring
  have h3 : mFourierCoeff (fwdDiff a F) n =
      mFourierCoeff (fun t => F (t + a)) n - mFourierCoeff F n := by
    unfold mFourierCoeff fwdDiff
    rw [← integral_sub]
    · simp only [smul_sub]
    · exact hi _ (by fun_prop)
    · exact hi _ (by fun_prop)
  rw [h3, h1]
  ring

private lemma localize_coef_iter {F : UnitAddTorus (Fin 2) → ℂ} (hF : Continuous F)
    (a : UnitAddTorus (Fin 2)) (n : Fin 2 → ℤ) (m : ℕ) :
    Continuous ((fwdDiff a)^[m] F) ∧
      mFourierCoeff ((fwdDiff a)^[m] F) n = (mFourier n a - 1) ^ m * mFourierCoeff F n := by
  induction m with
  | zero => simpa using hF
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(ih.1.comp (continuous_id.add continuous_const)).sub ih.1, ?_⟩
    rw [localize_coef_diff ih.1, ih.2]
    ring

private lemma localize_coef_norm {F : UnitAddTorus (Fin 2) → ℂ} {C : ℝ} (h : ∀ t, ‖F t‖ ≤ C)
    (n : Fin 2 → ℤ) : ‖mFourierCoeff F n‖ ≤ C := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin 2))))
    (f := fun t => mFourier (-n) t • F t) (C := C) (Filter.Eventually.of_forall fun t => by
      rw [norm_smul]
      have h1 : ‖mFourier (-n) t‖ ≤ 1 := by
        have := (mFourier (-n)).norm_coe_le_norm t
        rwa [mFourier_norm] at this
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (h t))
  simpa only [mFourierCoeff, probReal_univ, mul_one] using this

/-- Decay of a coefficient from the difference of order twenty along a half period. -/
private lemma localize_decay {f : ℝ × ℝ → ℂ} {Γ : ℝ} (hf : ContDiff ℝ 20 f)
    (hb : ∀ z, ‖iteratedFDeriv ℝ 20 f z‖ ≤ Γ) (hΓ : 0 ≤ Γ) {F : C(UnitAddTorus (Fin 2), ℂ)}
    (hF : ∀ z : ℝ × ℝ, F ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)] = f z)
    (hs : ∀ t : UnitAddTorus (Fin 2), ∃ z : ℝ × ℝ,
      t = ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)])
    (n : Fin 2 → ℤ) (e : ℝ × ℝ) {q : ℝ} (hq : 0 < q) (he : ‖e‖ ≤ 1 / (2 * q))
    (hn : mFourier n ![(e.1 : UnitAddCircle), (e.2 : UnitAddCircle)] = -1) :
    ‖mFourierCoeff F n‖ * (4 * q) ^ 20 ≤ Γ := by
  set a : UnitAddTorus (Fin 2) := ![(e.1 : UnitAddCircle), (e.2 : UnitAddCircle)] with ha
  obtain ⟨-, h1⟩ := localize_coef_iter F.continuous a n 20
  have h2 : ∀ t, ‖(fwdDiff a)^[20] F t‖ ≤ Γ * (1 / (2 * q)) ^ 20 := by
    intro t
    obtain ⟨z, rfl⟩ := hs t
    have h3 : (fwdDiff a)^[20] F ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)] =
        (fwdDiff e)^[20] f z := by
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hF]
      congr 2
      ext i
      fin_cases i <;> simp [ha]
    rw [h3]
    exact (localize_iter e 20 f Γ hf hb z).trans (by gcongr)
  have h4 := localize_coef_norm h2 n
  rw [h1, hn, norm_mul, norm_pow, show ‖(-1 : ℂ) - 1‖ = 2 by norm_num] at h4
  calc ‖mFourierCoeff F n‖ * (4 * q) ^ 20
      = 2 ^ 20 * ‖mFourierCoeff F n‖ * (2 * q) ^ 20 := by ring
    _ ≤ Γ * (1 / (2 * q)) ^ 20 * (2 * q) ^ 20 := by gcongr
    _ = Γ := by field_simp

end Torus

private lemma localize_weight_summable : Summable fun p : Plane => ((1 + lenZ p) ^ 20)⁻¹ := by
  have h1 : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow (b := 2) (by norm_num))
      ?_
    filter_upwards [Set.Finite.compl_mem_cofinite (Set.finite_singleton (0 : ℤ))] with k hk
    have hk' : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hk'.le, Real.rpow_two]
    gcongr
    linarith
  refine Summable.of_nonneg_of_le (fun p => inv_nonneg.2 (pow_nonneg
    (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)) (fun p => ?_)
    (h1.mul_of_nonneg h1 (fun _ => by positivity) fun _ => by positivity)
  have a1 : |(p.1 : ℝ)| ≤ lenZ p := Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.2 : ℝ)])
  have a2 : |(p.2 : ℝ)| ≤ lenZ p := Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 : ℝ)])
  have a0 := abs_nonneg (p.1 : ℝ)
  have b0 := abs_nonneg (p.2 : ℝ)
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + |(p.1 : ℝ)|) ^ 2 * (1 + |(p.2 : ℝ)|) ^ 2 ≤ (1 + lenZ p) ^ 2 * (1 + lenZ p) ^ 2 := by
        gcongr
    _ = (1 + lenZ p) ^ 4 := by ring
    _ ≤ (1 + lenZ p) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- The Fourier coefficients of a periodic function with twenty bounded derivatives, used for the
commutators after (26.6) [eq:P6]. -/
theorem coefLe_of_contDiff : ∃ C : ℝ, 0 < C ∧ ∀ (Γ : ℝ) (f : ℝ × ℝ → ℂ), ContDiff ℝ 20 f →
    (∀ z, f (z + (1, 0)) = f z ∧ f (z + (0, 1)) = f z) →
    (∀ k : ℕ, k ≤ 20 → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ Γ) →
    ∃ c, CoefLe (C * Γ) c ∧ ∀ z, coefFn c z = f z := by
  refine ⟨1, one_pos, fun Γ f hf hp hb => ?_⟩
  obtain ⟨F, hF, hs⟩ := localize_descend hf.continuous hp
  have hf0 : ∀ z, ‖f z‖ ≤ Γ := fun z => by simpa using hb 0 (by norm_num) z
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (hf0 0)
  set c : Plane → ℂ := fun p => UnitAddTorus.mFourierCoeff F ![p.1, p.2] with hcdef
  have hc : CoefLe (1 * Γ) c := by
    intro p
    rw [one_mul]
    have key : ∀ (e : ℝ × ℝ) (q : ℤ), q ≠ 0 → |(p.1 : ℝ)| ≤ |(q : ℝ)| → |(p.2 : ℝ)| ≤ |(q : ℝ)| →
        ‖e‖ ≤ 1 / (2 * |(q : ℝ)|) →
        UnitAddTorus.mFourier ![p.1, p.2] ![(e.1 : UnitAddCircle), (e.2 : UnitAddCircle)] = -1 →
        ‖c p‖ * (1 + lenZ p) ^ 20 ≤ Γ := by
      intro e q hq h1 h2 he hn
      have hq1 : 1 ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
      have hl : lenZ p ≤ 2 * |(q : ℝ)| := by
        refine (Real.sqrt_le_left (by positivity)).2 ?_
        nlinarith [sq_le_sq' (by linarith [abs_nonneg (p.1 : ℝ)]) h1,
          sq_le_sq' (by linarith [abs_nonneg (p.2 : ℝ)]) h2, sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
      have h0 : 0 ≤ lenZ p := Real.sqrt_nonneg _
      refine le_trans ?_ (localize_decay hf (hb 20 le_rfl) hΓ hF hs ![p.1, p.2] e
        (by linarith : 0 < |(q : ℝ)|) he hn)
      gcongr
      linarith
    have hexp : ∀ q : ℤ, q ≠ 0 →
        fourier q (((1 / (2 * (q : ℝ)) : ℝ)) : UnitAddCircle) = (-1 : ℂ) := by
      intro q hq
      have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
      rw [fourier_coe_apply, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      field_simp
    have hnorm : ∀ q : ℤ, |1 / (2 * (q : ℝ))| = 1 / (2 * |(q : ℝ)|) := fun q => by
      rw [abs_div, abs_mul]
      norm_num
    by_cases h0 : p = 0
    · subst h0
      have : lenZ 0 = 0 := by simp [lenZ]
      rw [this]
      rw [add_zero, one_pow, mul_one]
      refine localize_coef_norm (F := F) (fun t => ?_) _
      obtain ⟨z, rfl⟩ := hs t
      rw [hF]
      exact hf0 z
    · rcases le_total |(p.2 : ℝ)| |(p.1 : ℝ)| with h | h
      · have hq : p.1 ≠ 0 := by
          intro h1
          rw [h1] at h
          have : p.2 = 0 := by simpa using h
          exact h0 (Prod.ext h1 this)
        refine key (1 / (2 * (p.1 : ℝ)), 0) p.1 hq le_rfl h ?_ ?_
        · rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, hnorm]
          exact max_le le_rfl (by positivity)
        · simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, hexp _ hq]
          simp
      · have hq : p.2 ≠ 0 := by
          intro h1
          rw [h1] at h
          have : p.1 = 0 := by simpa using h
          exact h0 (Prod.ext this h1)
        refine key (0, 1 / (2 * (p.2 : ℝ))) p.2 hq h le_rfl ?_ ?_
        · rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, hnorm]
          exact max_le (by positivity) le_rfl
        · simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, hexp _ hq]
          simp
  refine ⟨c, hc, fun z => ?_⟩
  have hsc : Summable c := by
    refine Summable.of_norm_bounded ((localize_weight_summable).mul_left Γ) fun p => ?_
    have h0 : 0 ≤ lenZ p := Real.sqrt_nonneg _
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using hc p
  have hsF : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [← (finTwoArrowEquiv ℤ).symm.summable_iff]
    exact hsc
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsF
    ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)]
  rw [hF, ← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  refine Eq.trans (tsum_congr fun p => ?_) h.tsum_eq
  simp only [Function.comp_apply, hcdef, smul_eq_mul]
  congr 1
  simp only [finTwoArrowEquiv_symm_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The cutoffs `θ` and `φ = exp (-U ψ)` of §26.2 [sub:lattice-2]: `ψ` is periodic, zero near the
origin and at least one near the transition of `θ`. -/
theorem cutoffs_exist : ∃ θ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ ψ ∧
    (∀ z, θ (-z) = θ z ∧ ψ (-z) = ψ z ∧ 0 ≤ θ z ∧ θ z ≤ 1 ∧ 0 ≤ ψ z) ∧
    (∀ z, ψ (z + (1, 0)) = ψ z ∧ ψ (z + (0, 1)) = ψ z) ∧
    (∀ z, lenR z ≤ 1 / 5 → θ z = 1) ∧ (∀ z, 1 / 3 ≤ lenR z → θ z = 0) ∧
    (∀ z, lenR z ≤ 1 / 10 → ψ z = 0) ∧
    ∀ z, 19 / 100 ≤ lenR z → lenR z ≤ 17 / 50 → 1 ≤ ψ z := by
  have sq_le : ∀ (z : ℝ × ℝ) (r : ℝ), lenR z ≤ r → z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 := fun z r h =>
    (Real.sqrt_le_iff.1 h).2
  have le_sq : ∀ (z : ℝ × ℝ) (r : ℝ), 0 ≤ r → r ≤ lenR z → r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 :=
    fun z r hr h => (Real.le_sqrt hr (by positivity)).1 h
  refine ⟨fun z => Real.smoothTransition (225 / 16 * (1 / 9 - (z.1 ^ 2 + z.2 ^ 2))),
    fun z => Real.smoothTransition
      (25 * (Real.sin (Real.pi * z.1) ^ 2 + Real.sin (Real.pi * z.2) ^ 2 - 1 / 10)),
    ?_, ?_, fun z => ⟨by simp, by simp, Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _, Real.smoothTransition.nonneg _⟩, fun z => ⟨?_, ?_⟩,
    fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h1 h2 => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · simp [mul_add, Real.sin_add_pi]
  · simp [mul_add, Real.sin_add_pi]
  · apply Real.smoothTransition.one_of_one_le
    linarith [sq_le z _ h]
  · apply Real.smoothTransition.zero_of_nonpos
    linarith [le_sq z _ (by norm_num) h]
  · apply Real.smoothTransition.zero_of_nonpos
    have hs : ∀ t : ℝ, Real.sin (Real.pi * t) ^ 2 ≤ 9.99 * t ^ 2 := fun t => by
      have h1 := sq_le_sq.2 (Real.abs_sin_le_abs (x := Real.pi * t))
      have h2 : Real.pi ^ 2 ≤ 9.99 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      calc _ ≤ (Real.pi * t) ^ 2 := h1
        _ = Real.pi ^ 2 * t ^ 2 := by ring
        _ ≤ _ := by gcongr
    have := sq_le z _ h
    linarith [hs z.1, hs z.2]
  · refine (Real.smoothTransition.one_of_one_le ?_).ge
    have hs : ∀ t : ℝ, t ^ 2 ≤ (17 / 50) ^ 2 → 4 * t ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
      intro t ht
      have h3 : |t| ≤ 17 / 50 := abs_le_of_sq_le_sq ht (by norm_num)
      have h4 := Real.mul_le_sin (x := Real.pi * |t|) (by positivity)
        (by nlinarith [Real.pi_pos])
      have h5 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
      rw [h5] at h4
      have h6 : Real.sin (Real.pi * |t|) ^ 2 = Real.sin (Real.pi * t) ^ 2 := by
        rcases abs_choice t with h | h <;> rw [h]
        rw [mul_neg, Real.sin_neg, neg_sq]
      rw [← h6, ← sq_abs t]
      nlinarith [abs_nonneg t]
    have a := le_sq z _ (by norm_num) h1
    have b := sq_le z _ h2
    linarith [hs z.1 (by nlinarith [sq_nonneg z.2]), hs z.2 (by nlinarith [sq_nonneg z.1])]

/-! ### The ratios of the weight `φ` -/

/-- The unit steps of length `ν` in the plane of the centers. -/
def localize_vec (ν : ℝ) (i : Fin 4) : ℝ × ℝ := (ν * (unitStep i).1, ν * (unitStep i).2)

/-- The deviation from one of the ratio of `φ = exp (-U ψ)` at `z` and at `z + e`. -/
def localize_rat (U : ℝ) (ψ : ℝ × ℝ → ℝ) (e z : ℝ × ℝ) : ℝ :=
  Real.exp (U * (ψ (z + e) - ψ z)) - 1

private lemma localize_nat {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ k f :=
  hf.of_le (by exact_mod_cast le_top)

/-- A smooth periodic function has bounded derivatives. -/
private lemma localize_bdd {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hp : ∀ z, ψ (z + (1, 0)) = ψ z ∧ ψ (z + (0, 1)) = ψ z) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, k ≤ m → ∀ z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ C := by
  have h1 : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ C := by
    intro k
    have hc : Continuous (iteratedFDeriv ℝ k ψ) :=
      (localize_nat hψ k).continuous_iteratedFDeriv le_rfl
    have hI : IsCompact (Set.Icc ((0, 0) : ℝ × ℝ) (1, 1)) := isCompact_Icc
    obtain ⟨C, hC⟩ := hI.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun z => ?_⟩
    have hper : ∀ z, iteratedFDeriv ℝ k ψ (z + (1, 0)) = iteratedFDeriv ℝ k ψ z ∧
        iteratedFDeriv ℝ k ψ (z + (0, 1)) = iteratedFDeriv ℝ k ψ z := fun z => by
      rw [← iteratedFDeriv_comp_add_right k ((1, 0) : ℝ × ℝ) z,
        ← iteratedFDeriv_comp_add_right k ((0, 1) : ℝ × ℝ) z]
      simp only [(hp _).1, (hp _).2, and_self]
    have h2 := localize_period hper (Int.fract z.1, Int.fract z.2) (⌊z.1⌋, ⌊z.2⌋)
    have h3 : (Int.fract z.1, Int.fract z.2) + ((⌊z.1⌋ : ℝ), (⌊z.2⌋ : ℝ)) = z :=
      Prod.ext (Int.fract_add_floor z.1) (Int.fract_add_floor z.2)
    simp only at h2
    rw [h3] at h2
    rw [h2]
    exact hC _ ⟨⟨Int.fract_nonneg _, Int.fract_nonneg _⟩,
      ⟨(Int.fract_lt_one _).le, (Int.fract_lt_one _).le⟩⟩
  choose C hC using h1
  have h0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k 0)
  refine ⟨1 + ∑ k ∈ Finset.range (m + 1), C k,
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => h0 k), fun k hk z => ?_⟩
  have := Finset.single_le_sum (f := C) (fun i _ => h0 i)
    (Finset.mem_range.2 (by omega : k < m + 1))
  linarith [hC k z]

/-- The derivatives of `exp f - 1` are bounded by a multiple of the bound of those of `f`. -/
private lemma localize_exp {A₀ : ℝ} (hA : 1 ≤ A₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℝ × ℝ → ℝ) (a : ℝ),
    ContDiff ℝ ∞ f → a ≤ A₀ → (∀ k : ℕ, k ≤ 21 → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ a) →
    ∀ k : ℕ, k ≤ 20 → ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.exp (f z) - 1) z‖ ≤ C * a := by
  set C₁ : ℝ := (Nat.factorial 20 : ℝ) * Real.exp A₀ * A₀ ^ 20 with hC₁
  have hf1 : (1 : ℝ) ≤ Nat.factorial 20 := by
    exact_mod_cast Nat.factorial_pos 20
  have he1 : 1 ≤ Real.exp A₀ := Real.one_le_exp (by linarith)
  have hAp : 1 ≤ A₀ ^ 20 := one_le_pow₀ hA
  have hCe : Real.exp A₀ ≤ C₁ := by
    rw [hC₁]
    calc Real.exp A₀ = 1 * Real.exp A₀ * 1 := by ring
      _ ≤ _ := by gcongr
  have hC0 : 1 ≤ C₁ := he1.trans hCe
  refine ⟨2 ^ 20 * C₁, by linarith, fun f a hf ha hb k hk z => ?_⟩
  have hf0 : ∀ z, |f z| ≤ a := fun z => by simpa using hb 0 (by norm_num) z
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hf0 0)
  have hexp : ∀ i : ℕ, i ≤ 20 → ∀ z, ‖iteratedFDeriv ℝ i (fun z => Real.exp (f z)) z‖ ≤ C₁ := by
    intro i hi z
    have h := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := f) (n := i) (N := (i : ℕ∞ω))
      (C := Real.exp A₀) (D := A₀) Real.contDiff_exp (localize_nat hf i) le_rfl z
      (fun j _ => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans ((hf0 z).trans ha)))
      (fun j h1 h2 => ((hb j (by omega) z).trans ha).trans (le_self_pow₀ hA (by omega)))
    refine h.trans ?_
    rw [hC₁]
    gcongr
  rcases k with _ | j
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1 : |Real.exp (f z) - 1| ≤ Real.exp A₀ * a := by
      have hz := abs_le.1 (hf0 z)
      have e1 := Real.add_one_le_exp (f z)
      have e2 := Real.add_one_le_exp (-(f z))
      have e3 : Real.exp (f z) * Real.exp (-(f z)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have e4 : Real.exp (f z) ≤ Real.exp A₀ := Real.exp_le_exp.2 (by linarith)
      have e5 := Real.exp_pos (f z)
      rw [abs_le]
      constructor
      · nlinarith
      · have : Real.exp (f z) - 1 ≤ Real.exp (f z) * f z := by nlinarith
        refine this.trans ((mul_le_mul_of_nonneg_left hz.2 e5.le).trans ?_)
        gcongr
    refine h1.trans ?_
    gcongr
    linarith
  · have hd : fderiv ℝ (fun z => Real.exp (f z) - 1) = fun z => Real.exp (f z) • fderiv ℝ f z := by
      funext y
      have hfy : HasFDerivAt f (fderiv ℝ f y) y :=
        ((localize_nat hf 1).differentiable (by norm_num) y).hasFDerivAt
      exact (hfy.exp.sub_const 1).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    have h := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (f := fun z => Real.exp (f z))
      (g := fderiv ℝ f) (N := (j : ℕ∞ω)) (localize_nat hf j).exp
      ((localize_nat hf (j + 1)).fderiv_right (by norm_cast)) z (n := j) le_rfl
    refine h.trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C₁ * a := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp i (by omega) z) (by positivity))
            (hb _ (by omega) z) (norm_nonneg _) (by positivity)
      _ = 2 ^ j * C₁ * a := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose j
      _ ≤ 2 ^ 20 * C₁ * a := by
          gcongr
          · norm_num
          · omega

private lemma localize_mul {f g : ℝ × ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (ha : ∀ k : ℕ, k ≤ 20 → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ a)
    (hb : ∀ k : ℕ, k ≤ 20 → ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ b) (k : ℕ) (hk : k ≤ 20)
    (z : ℝ × ℝ) : ‖iteratedFDeriv ℝ k (fun z => f z * g z) z‖ ≤ 2 ^ 20 * (a * b) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by norm_num) 0)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (by norm_num) 0)
  refine (norm_iteratedFDeriv_mul_le (N := (k : ℕ∞ω)) (localize_nat hf k) (localize_nat hg k) z
    le_rfl).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a * b := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i (by omega) z) (by positivity))
          (hb _ (by omega) z) (norm_nonneg _) (by positivity)
    _ = 2 ^ k * (a * b) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2 ^ 20 * (a * b) := by
        gcongr
        · norm_num

private lemma localize_scale {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (U : ℝ) (k : ℕ)
    (z : ℝ × ℝ) : ‖iteratedFDeriv ℝ k (fun z => U * f z) z‖ = |U| * ‖iteratedFDeriv ℝ k f z‖ := by
  have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := U) (f := f) (x := z)
    (localize_nat hf k).contDiffAt
  change ‖iteratedFDeriv ℝ k (U • f) z‖ = _
  rw [this, norm_smul, Real.norm_eq_abs]

private lemma localize_ratio_smooth {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (U : ℝ) (e : ℝ × ℝ) :
    ContDiff ℝ ∞ (localize_rat U ψ e) :=
  ((contDiff_const.mul ((hψ.comp (contDiff_id.add contDiff_const)).sub hψ)).exp).sub
    contDiff_const

/-- The deviations of the ratios are of the order of the step, and those at opposite steps cancel
to second order. -/
private lemma localize_ratio {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hp : ∀ z, ψ (z + (1, 0)) = ψ z ∧ ψ (z + (0, 1)) = ψ z) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (U ν : ℝ) (e : ℝ × ℝ), 1 ≤ U → ν ≤ 1 → U * ν ≤ 1 → ‖e‖ ≤ ν → ∀ k : ℕ, k ≤ 20 → ∀ z,
      ‖iteratedFDeriv ℝ k (localize_rat U ψ e) z‖ ≤ C * (U * ν) ∧
      ‖iteratedFDeriv ℝ k (fun z => localize_rat U ψ e z + localize_rat U ψ (-e) z) z‖ ≤
        C * (U * ν) ^ 2 := by
  obtain ⟨A₀, hA, hb⟩ := localize_bdd hψ hp 23
  obtain ⟨C, hC, hexp⟩ := localize_exp hA
  have hA0 : 0 < A₀ := by linarith
  have hC0 : 0 < C := by linarith
  have hCA : 1 ≤ C * A₀ := one_le_mul_of_one_le_of_one_le hC hA
  refine ⟨C * A₀ + 2 ^ 20 * (C * A₀) ^ 2, by nlinarith [sq_nonneg (C * A₀)],
    fun U ν e hU hν1 hUν he => ?_⟩
  have hU0 : 0 < U := by linarith
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans he
  have hd : ∀ e : ℝ × ℝ, ContDiff ℝ ∞ fun z => ψ (z + e) - ψ z := fun e =>
    (hψ.comp (contDiff_id.add contDiff_const)).sub hψ
  have h1 : ∀ e : ℝ × ℝ, ‖e‖ ≤ ν → ∀ k : ℕ, k ≤ 22 → ∀ z,
      ‖iteratedFDeriv ℝ k (fun z => ψ (z + e) - ψ z) z‖ ≤ A₀ * ν := fun e he k hk z =>
    (localize_diff (localize_nat hψ (k + 1)) (hb (k + 1) (by omega)) e z).trans (by gcongr)
  have h2 : ∀ e : ℝ × ℝ, ‖e‖ ≤ ν → ∀ k : ℕ, k ≤ 20 → ∀ z,
      ‖iteratedFDeriv ℝ k (localize_rat U ψ e) z‖ ≤ C * (A₀ * (U * ν)) := by
    intro e he
    refine hexp (fun z => U * (ψ (z + e) - ψ z)) (A₀ * (U * ν)) (contDiff_const.mul (hd e))
      (mul_le_of_le_one_right hA0.le hUν) fun k hk z => ?_
    rw [localize_scale (hd e), abs_of_pos hU0]
    calc U * _ ≤ U * (A₀ * ν) := by gcongr; exact h1 e he k (by omega) z
      _ = _ := by ring
  have h3 : ∀ k : ℕ, k ≤ 21 → ∀ z, ‖iteratedFDeriv ℝ k (fun z => (ψ (z + -e + e) - ψ (z + -e)) -
      (ψ (z + e) - ψ z)) z‖ ≤ A₀ * ν * ν := fun k hk z =>
    (localize_diff (localize_nat (hd e) (k + 1)) (h1 e he (k + 1) (by omega)) (-e) z).trans
      (by rw [norm_neg]; gcongr)
  have h3s : ContDiff ℝ ∞ (fun z => (ψ (z + -e + e) - ψ (z + -e)) - (ψ (z + e) - ψ z)) :=
    ((hd e).comp (contDiff_id.add contDiff_const)).sub (hd e)
  have h4 := hexp (fun z => -U * ((ψ (z + -e + e) - ψ (z + -e)) - (ψ (z + e) - ψ z)))
    (A₀ * (U * ν ^ 2)) (contDiff_const.mul h3s)
    (mul_le_of_le_one_right hA0.le (by nlinarith)) (fun k hk z => by
      rw [localize_scale h3s, abs_neg, abs_of_pos hU0]
      calc U * _ ≤ U * (A₀ * ν * ν) := by gcongr; exact h3 k hk z
        _ = _ := by ring)
  have hid : (fun z => localize_rat U ψ e z + localize_rat U ψ (-e) z) = fun z =>
      (Real.exp (-U * ((ψ (z + -e + e) - ψ (z + -e)) - (ψ (z + e) - ψ z))) - 1) -
        localize_rat U ψ e z * localize_rat U ψ (-e) z := by
    funext z
    have h5 : Real.exp (-U * ((ψ (z + -e + e) - ψ (z + -e)) - (ψ (z + e) - ψ z))) =
        Real.exp (U * (ψ (z + e) - ψ z)) * Real.exp (U * (ψ (z + -e) - ψ z)) := by
      rw [← Real.exp_add, neg_add_cancel_right]
      congr 1
      ring
    rw [h5]
    unfold localize_rat
    ring
  intro k hk z
  have hUn : 0 ≤ U * ν := by positivity
  refine ⟨(h2 e he k hk z).trans ?_, ?_⟩
  · rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have s1 : ContDiff ℝ ∞ fun z => Real.exp (-U * ((ψ (z + -e + e) - ψ (z + -e)) -
        (ψ (z + e) - ψ z))) - 1 := (contDiff_const.mul h3s).exp.sub contDiff_const
    have s2 : ContDiff ℝ ∞ fun z => localize_rat U ψ e z * localize_rat U ψ (-e) z :=
      (localize_ratio_smooth hψ U e).mul (localize_ratio_smooth hψ U (-e))
    have h6 := iteratedFDeriv_sub_apply (localize_nat s1 k).contDiffAt (x := z)
      (localize_nat s2 k).contDiffAt
    rw [hid]
    change ‖iteratedFDeriv ℝ k ((fun z => Real.exp (-U * ((ψ (z + -e + e) - ψ (z + -e)) -
        (ψ (z + e) - ψ z))) - 1) - fun z => localize_rat U ψ e z * localize_rat U ψ (-e) z) z‖ ≤ _
    rw [h6]
    refine (norm_sub_le _ _).trans ((add_le_add (h4 k hk z)
      (localize_mul (localize_ratio_smooth hψ U e) (localize_ratio_smooth hψ U (-e)) (h2 e he)
        (h2 (-e) (by rwa [norm_neg])) k hk z)).trans ?_)
    have : U * ν ^ 2 ≤ (U * ν) ^ 2 := by nlinarith [sq_nonneg ν, mul_nonneg hU0.le (sq_nonneg ν)]
    calc C * (A₀ * (U * ν ^ 2)) + 2 ^ 20 * (C * (A₀ * (U * ν)) * (C * (A₀ * (U * ν))))
        ≤ C * (A₀ * (U * ν) ^ 2) + 2 ^ 20 * (C * (A₀ * (U * ν)) * (C * (A₀ * (U * ν)))) := by
          gcongr
      _ = _ := by ring

private lemma localize_step_norm {ν : ℝ} (hν : 0 ≤ ν) (i : Fin 4) : ‖localize_vec ν i‖ ≤ ν := by
  fin_cases i <;> simp [localize_vec, unitStep, Prod.norm_mk, abs_of_nonneg hν, hν]

/-- The Fourier coefficients of the ratios and of their sum. -/
private lemma localize_coefs {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hp : ∀ z, ψ (z + (1, 0)) = ψ z ∧ ψ (z + (0, 1)) = ψ z) : ∃ C : ℝ, 0 < C ∧
    ∀ U ν : ℝ, 1 ≤ U → 0 ≤ ν → ν ≤ 1 → U * ν ≤ 1 →
      (∀ i, ∃ c, CoefLe (C * (U * ν)) c ∧
        ∀ z, coefFn c z = (localize_rat U ψ (localize_vec ν i) z : ℂ)) ∧
      ∃ c, CoefLe (C * (U * ν) ^ 2) c ∧
        ∀ z, coefFn c z = ((∑ i, localize_rat U ψ (localize_vec ν i) z : ℝ) : ℂ) := by
  obtain ⟨C₁, hC₁, h1⟩ := localize_ratio hψ hp
  obtain ⟨C₂, hC₂, h2⟩ := coefLe_of_contDiff
  have hcast : ∀ (f : ℝ × ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ f →
      (∀ z, f (z + (1, 0)) = f z ∧ f (z + (0, 1)) = f z) →
      (∀ k : ℕ, k ≤ 20 → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ a) →
      ∃ c, CoefLe (C₂ * a) c ∧ ∀ z, coefFn c z = (f z : ℂ) := by
    intro f a hf hper hb
    refine h2 a (fun z => (f z : ℂ)) (Complex.ofRealCLM.contDiff.comp (localize_nat hf 20))
      (fun z => ⟨by rw [(hper z).1], by rw [(hper z).2]⟩) fun k hk z => ?_
    have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (localize_nat hf k).contDiffAt
      (x := z) le_rfl
    exact this.le.trans (hb k hk z)
  have hper : ∀ U e z, localize_rat U ψ e (z + (1, 0)) = localize_rat U ψ e z ∧
      localize_rat U ψ e (z + (0, 1)) = localize_rat U ψ e z := fun U e z => by
    unfold localize_rat
    rw [add_right_comm, (hp _).1, (hp _).1, add_right_comm, (hp _).2, (hp _).2]
    exact ⟨rfl, rfl⟩
  refine ⟨C₂ * (2 * C₁), by positivity, fun U ν hU hν0 hν hUν => ⟨fun i => ?_, ?_⟩⟩
  · obtain ⟨c, hc, h⟩ := hcast _ (C₁ * (U * ν)) (localize_ratio_smooth hψ U (localize_vec ν i))
      (hper U _) fun k hk z => (h1 U ν _ hU hν hUν (localize_step_norm hν0 i) k hk z).1
    refine ⟨c, fun p => (hc p).trans ?_, h⟩
    have : 0 ≤ C₁ * (U * ν) := by positivity
    nlinarith
  · have e1 : localize_vec ν 1 = -localize_vec ν 0 := by simp [localize_vec, unitStep]
    have e3 : localize_vec ν 3 = -localize_vec ν 2 := by simp [localize_vec, unitStep]
    have sm : ∀ i : Fin 4, ContDiff ℝ ∞ fun z => localize_rat U ψ (localize_vec ν i) z +
        localize_rat U ψ (-localize_vec ν i) z := fun i =>
      (localize_ratio_smooth hψ U _).add (localize_ratio_smooth hψ U _)
    obtain ⟨c, hc, h⟩ := hcast (fun z => (localize_rat U ψ (localize_vec ν 0) z +
        localize_rat U ψ (-localize_vec ν 0) z) + (localize_rat U ψ (localize_vec ν 2) z +
        localize_rat U ψ (-localize_vec ν 2) z)) (2 * C₁ * (U * ν) ^ 2) ((sm 0).add (sm 2))
      (fun z => ⟨by simp only [(hper U _ z).1], by simp only [(hper U _ z).2]⟩) fun k hk z => by
        have h6 := iteratedFDeriv_add_apply (localize_nat (sm 0) k).contDiffAt (x := z)
          (localize_nat (sm 2) k).contDiffAt
        refine (le_of_eq (congrArg norm h6)).trans ((norm_add_le _ _).trans ?_)
        have a := (h1 U ν _ hU hν hUν (localize_step_norm hν0 0) k hk z).2
        have b := (h1 U ν _ hU hν hUν (localize_step_norm hν0 2) k hk z).2
        linarith
    refine ⟨c, fun p => (hc p).trans (le_of_eq (by ring)), fun z => ?_⟩
    rw [h, Fin.sum_univ_four, e1, e3]
    congr 1
    ring

/-! ### Cutoffs on the torus of the centers -/

private lemma localize_lenR (a : ℝ × ℝ) : lenR a = ‖(⟨a.1, a.2⟩ : ℂ)‖ := by
  rw [lenR, Complex.norm_def, Complex.normSq_mk]
  congr 1
  ring

private lemma localize_lenR_add (a b : ℝ × ℝ) : lenR (a + b) ≤ lenR a + lenR b := by
  simp only [localize_lenR]
  exact norm_add_le (⟨a.1, a.2⟩ : ℂ) ⟨b.1, b.2⟩

private lemma localize_lenR_neg (a : ℝ × ℝ) : lenR (-a) = lenR a := by simp [lenR]

private lemma localize_abs_le (a : ℝ × ℝ) : |a.1| ≤ lenR a ∧ |a.2| ≤ lenR a :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg a.2]), Real.abs_le_sqrt (by nlinarith [sq_nonneg a.1])⟩

/-- The cutoffs on the torus of the centers: `T` is `θ` on the representative nearest to the
origin. -/
private lemma localize_cut : ∃ T ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ z, ψ (z + (1, 0)) = ψ z ∧ ψ (z + (0, 1)) = ψ z) ∧
    (∀ z, 0 ≤ T z ∧ T z ≤ 1 ∧ 0 ≤ ψ z) ∧
    (∀ (z : ℝ × ℝ) (k : Plane), T (z + ((k.1 : ℝ), (k.2 : ℝ))) = T z) ∧
    (∀ z, lenR z ≤ 1 / 10 → T z = 1 ∧ ψ z = 0) ∧
    (∀ z, T z ≠ 0 → ∃ k : Plane, lenR (z + ((k.1 : ℝ), (k.2 : ℝ))) < 1 / 3) ∧
    ∀ z e, lenR e ≤ 1 / 150 → T (z + e) ≠ T z → 1 ≤ ψ z := by
  obtain ⟨θ, ψ, -, hψ, hb, hp, h5, h3, h10, ha⟩ := cutoffs_exist
  set rd : ℝ × ℝ → ℝ × ℝ := fun z => z + (((-round z.1 : ℤ) : ℝ), ((-round z.2 : ℤ) : ℝ)) with hrd
  have hper : ∀ (z : ℝ × ℝ) (k : Plane), rd (z + ((k.1 : ℝ), (k.2 : ℝ))) = rd z := by
    intro z k
    simp only [hrd, Prod.fst_add, Prod.snd_add, round_add_intCast]
    ext <;> simp
  have hrd0 : ∀ z : ℝ × ℝ, lenR z < 1 / 2 → rd z = z := by
    intro z hz
    have h1 := abs_lt.1 ((localize_abs_le z).1.trans_lt hz)
    have h2 := abs_lt.1 ((localize_abs_le z).2.trans_lt hz)
    have e1 : round z.1 = 0 := round_eq_zero_iff.2 ⟨by linarith, by linarith⟩
    have e2 : round z.2 = 0 := round_eq_zero_iff.2 ⟨by linarith, by linarith⟩
    simp only [hrd, e1, e2]
    ext <;> simp
  have hψp := localize_period hp
  refine ⟨fun z => θ (rd z), ψ, hψ, hp, fun z => ⟨(hb _).2.2.1, (hb _).2.2.2.1, (hb z).2.2.2.2⟩,
    fun z k => by simp only [hper], fun z hz => ⟨?_, h10 z hz⟩, fun z hz => ?_,
    fun z e he hne => ?_⟩
  · simp only [hrd0 z (by linarith)]
    exact h5 z (by linarith)
  · refine ⟨(-round z.1, -round z.2), ?_⟩
    by_contra h
    exact hz (h3 _ (not_lt.1 h))
  · have hz : ψ z = ψ (rd z) := (hψp z (-round z.1, -round z.2)).symm
    rw [hz]
    by_cases c1 : lenR (rd z) < 19 / 100
    · exfalso
      apply hne
      have e1 : rd (z + e) = rd z + e := by
        have := hper (z + e) (-round z.1, -round z.2)
        rw [← this, add_right_comm]
        exact hrd0 _ (by linarith [localize_lenR_add (rd z) e])
      simp only [e1]
      rw [h5 _ (by linarith [localize_lenR_add (rd z) e]), h5 _ (by linarith)]
    · by_cases c2 : lenR (rd z) ≤ 17 / 50
      · exact ha _ (not_lt.1 c1) c2
      · exfalso
        apply hne
        have h0 : θ (rd z) = 0 := h3 _ (by linarith)
        simp only [h0]
        by_contra h
        have h1 : lenR (rd (z + e)) < 1 / 3 := by
          by_contra h'
          exact h (h3 _ (not_lt.1 h'))
        apply c2
        set k : Plane := (-round (z + e).1, -round (z + e).2) with hk
        have e2 : z + ((k.1 : ℝ), (k.2 : ℝ)) = rd (z + e) + -e := by
          simp only [hrd, hk]
          abel
        have h4 := localize_lenR_add (rd (z + e)) (-e)
        rw [localize_lenR_neg, ← e2] at h4
        rw [← hper z k, hrd0 _ (by linarith)]
        linarith

/-! ### Representatives of the sites -/

/-- The center of the pair of integer points `m` and `m - n`. -/
def localize_mpt (N : ℕ) (m n : Plane) : ℝ × ℝ :=
  ((m.1 - (n.1 : ℝ) / 2) / N, (m.2 - (n.2 : ℝ) / 2) / N)

omit [NeZero N] in
private lemma localize_toSite_add (a b : Plane) :
    (toSite (a + b) : Site N) = toSite a + toSite b := by
  simp [toSite]

omit [NeZero N] in
private lemma localize_toSite_sub (a b : Plane) :
    (toSite (a - b) : Site N) = toSite a - toSite b := by
  simp [toSite]

omit [NeZero N] in
private lemma localize_toSite_neg (a : Plane) : (toSite (-a) : Site N) = -toSite a := by
  simp [toSite]

omit [NeZero N] in
private lemma localize_toSite_lift (x : Site N) : toSite (lift x) = x := by
  simp [toSite, lift, ZMod.coe_valMinAbs]

private lemma localize_mid {α : Type*} {g : ℝ × ℝ → α}
    (hg : ∀ (z : ℝ × ℝ) (k : Plane), g (z + ((k.1 : ℝ), (k.2 : ℝ))) = g z) (m n : Plane) :
    g (pairMid (toSite m : Site N) n) = g (localize_mpt N m n) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : ∀ a : ℤ, ((((a : ℤ) : ZMod N).val : ℕ) : ℝ) = a + N * ((-(a / N) : ℤ) : ℝ) := by
    intro a
    have h1 : (((a : ZMod N).val : ℕ) : ℤ) = a % N := ZMod.val_intCast a
    have h2 : (((a : ZMod N).val : ℕ) : ℤ) = a + N * (-(a / N)) := by
      rw [h1, Int.emod_def]
      ring
    exact_mod_cast h2
  rw [← hg (localize_mpt N m n) (-(m.1 / N), -(m.2 / N))]
  congr 1
  simp only [pairMid, toSite, localize_mpt, h]
  ext
  · simp only [Prod.fst_add]
    field_simp
    ring
  · simp only [Prod.snd_add]
    field_simp
    ring

private lemma localize_mid_shift {α : Type*} {g : ℝ × ℝ → α}
    (hg : ∀ (z : ℝ × ℝ) (k : Plane), g (z + ((k.1 : ℝ), (k.2 : ℝ))) = g z) (x : Site N) (n : Plane)
    (i : Fin 4) : g (pairMid (x + toSite (unitStep i)) (n + unitStep i)) =
      g (pairMid x n + localize_vec (1 / (2 * N)) i) := by
  have hg' : ∀ (z : ℝ × ℝ) (k : Plane), g (z + ((k.1 : ℝ), (k.2 : ℝ)) +
      localize_vec (1 / (2 * N)) i) = g (z + localize_vec (1 / (2 * N)) i) := fun z k => by
    rw [add_right_comm, hg]
  rw [← localize_toSite_lift x, ← localize_toSite_add, localize_mid hg,
    localize_mid (g := fun z => g (z + localize_vec (1 / (2 * N)) i)) hg']
  congr 1
  simp only [localize_mpt, localize_vec]
  ext <;> simp <;> ring

private lemma localize_mid_symm {α : Type*} {g : ℝ × ℝ → α}
    (hg : ∀ (z : ℝ × ℝ) (k : Plane), g (z + ((k.1 : ℝ), (k.2 : ℝ))) = g z) (x : Site N)
    (n : Plane) : g (pairMid (x - toSite n) (-n)) = g (pairMid x n) := by
  rw [← localize_toSite_lift x, ← localize_toSite_sub, localize_mid hg, localize_mid hg]
  congr 1
  simp only [localize_mpt]
  ext <;> simp <;> ring

private lemma localize_inner_of {m : Plane} (h1 : 2 * |m.1| + 4 ≤ N) (h2 : 2 * |m.2| + 4 ≤ N) :
    Inner (toSite m : Site N) := by
  have h : ∀ a : ℤ, 2 * |a| + 4 ≤ N → ((a : ZMod N)).valMinAbs = a := by
    intro a ha
    have := abs_le.1 (le_refl |a|)
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  unfold Inner
  simp only [lift, toSite, h _ h1, h _ h2]
  exact ⟨h1, h2⟩

private lemma localize_lenZ_abs (n : Plane) : |(n.1 : ℝ)| ≤ lenZ n ∧ |(n.2 : ℝ)| ≤ lenZ n :=
  localize_abs_le ((n.1 : ℝ), (n.2 : ℝ))

/-- A pair with center in the disk of radius `1 / 3` and a small difference is interior. -/
private lemma localize_inner {x : Site N} {n k : Plane} (hN : 24 ≤ N)
    (hk : lenR (pairMid x n + ((k.1 : ℝ), (k.2 : ℝ))) < 1 / 3) (hn : lenZ n ≤ N / 6) :
    Inner x ∧ Inner (x - toSite n) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN24 : (24 : ℝ) ≤ N := by exact_mod_cast hN
  have ha := localize_abs_le (pairMid x n + ((k.1 : ℝ), (k.2 : ℝ)))
  have hb := localize_lenZ_abs n
  set m : Plane := ((x.1.val : ℤ) + N * k.1, (x.2.val : ℤ) + N * k.2) with hm
  have hx : (toSite m : Site N) = x := by simp [toSite, hm]
  have key : ∀ (v : ℕ) (n k : ℤ), |((v : ℝ) - (n : ℝ) / 2) / N + k| < 1 / 3 → |(n : ℝ)| ≤ N / 6 →
      2 * |(v : ℤ) + N * k| + 4 ≤ N ∧ 2 * |(v : ℤ) + N * k - n| + 4 ≤ N := by
    intro v n k h1 h2
    have e : ((v : ℝ) - (n : ℝ) / 2) / N + k = (v + N * k - n / 2) / N := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0] at h1
    have h3 := abs_lt.1 h1
    have h4 := abs_le.1 h2
    have g1 : 2 * |(v : ℝ) + N * k| + 4 ≤ N := by
      have : |(v : ℝ) + N * k| ≤ 5 / 12 * N := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have g2 : 2 * |(v : ℝ) + N * k - n| + 4 ≤ N := by
      have : |(v : ℝ) + N * k - n| ≤ 5 / 12 * N := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    exact ⟨by exact_mod_cast g1, by exact_mod_cast g2⟩
  obtain ⟨a1, a2⟩ := key x.1.val n.1 k.1 (ha.1.trans_lt hk) (hb.1.trans hn)
  obtain ⟨b1, b2⟩ := key x.2.val n.2 k.2 (ha.2.trans_lt hk) (hb.2.trans hn)
  refine ⟨hx ▸ localize_inner_of (m := m) a1 b1, ?_⟩
  rw [← hx, ← localize_toSite_sub]
  exact localize_inner_of (m := m - n) a2 b2

/-! ### The localized functions -/

/-- The radial cutoff `χ` of §26.2 [sub:lattice-2] at `b = δ n`: one through `U`, zero beyond
`2 U`. -/
def localize_bump (δ U : ℝ) (n : Plane) : ℝ := Real.smoothTransition (2 - δ * lenZ n / U)

/-- The profile `a` of (26.3) [eq:P3] before normalization. -/
def localize_prof {N : ℕ} (δ U : ℝ) (v : Site N → ℂ) (n : Plane) : ℂ :=
  (localize_bump δ U n : ℂ) * v (toSite n)

/-- The product `θ χ` of (26.3) [eq:P3], for a periodic cutoff `T` of the center. -/
def localize_amp {N : ℕ} [NeZero N] (T : ℝ × ℝ → ℝ) (δ U : ℝ) (x : Site N) (n : Plane) : ℝ :=
  T (pairMid x n) * localize_bump δ U n

/-- The function `w` of (26.3) [eq:P3] before normalization. -/
def localize_fun {N : ℕ} [NeZero N] (T ψ : ℝ × ℝ → ℝ) (δ U : ℝ) (W : Site N → Site N → ℂ)
    (x : Site N) (n : Plane) : ℂ :=
  ((localize_amp T δ U x n * Real.exp (-U * ψ (pairMid x n)) : ℝ) : ℂ) * W x (x - toSite n)

private lemma localize_lenZ_neg (n : Plane) : lenZ (-n) = lenZ n := by simp [lenZ]

private lemma localize_lenZ_add (a b : Plane) : lenZ (a + b) ≤ lenZ a + lenZ b := by
  have h : ∀ a : Plane, lenZ a = lenR ((a.1 : ℝ), (a.2 : ℝ)) := fun _ => rfl
  rw [h, h, h]
  refine le_trans (le_of_eq ?_) (localize_lenR_add _ _)
  simp

private lemma localize_lenZ_unit (i : Fin 4) : lenZ (unitStep i) = 1 := by
  fin_cases i <;> simp [lenZ, unitStep]

private lemma localize_lenZ_step (n : Plane) (i : Fin 4) :
    lenZ (n + unitStep i) ≤ lenZ n + 1 ∧ lenZ n ≤ lenZ (n + unitStep i) + 1 := by
  have h1 := localize_lenZ_add n (unitStep i)
  have h2 := localize_lenZ_add (n + unitStep i) (-unitStep i)
  rw [localize_lenZ_neg, localize_lenZ_unit, add_neg_cancel_right] at h2
  rw [localize_lenZ_unit] at h1
  exact ⟨h1, h2⟩

private lemma localize_chi {δ U : ℝ} (hU : 0 < U) (n : Plane) :
    0 ≤ localize_bump δ U n ∧ localize_bump δ U n ≤ 1 ∧
      localize_bump δ U (-n) = localize_bump δ U n ∧
      (δ * lenZ n ≤ U → localize_bump δ U n = 1) ∧
      (localize_bump δ U n ≠ 0 → δ * lenZ n < 2 * U) := by
  refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, ?_, fun h => ?_,
    fun h => ?_⟩
  · unfold localize_bump
    rw [localize_lenZ_neg]
  · apply Real.smoothTransition.one_of_one_le
    have : δ * lenZ n / U ≤ 1 := (div_le_one hU).2 h
    linarith
  · by_contra h'
    apply h
    apply Real.smoothTransition.zero_of_nonpos
    have : 2 ≤ δ * lenZ n / U := (le_div_iff₀ hU).2 (not_lt.1 h')
    linarith

private lemma localize_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

private lemma localize_wgt_le {δ r : ℝ} {n : Plane} (h : r ≤ δ * lenZ n) (hr : 0 ≤ r) :
    wgt δ n ≤ Real.exp (-r) := by
  refine Real.exp_le_exp.2 (neg_le_neg (Real.le_sqrt_of_sq_le ?_))
  nlinarith

/-- The change of the cutoff `χ` over one step lies where the weight is small. -/
private lemma localize_chi_step {δ U : ℝ} (hU : 1 ≤ U) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : Plane)
    (i : Fin 4) (h : localize_bump δ U (n + unitStep i) ≠ localize_bump δ U n) :
    wgt δ n ≤ Real.exp (1 - U) := by
  have hc := localize_lenZ_step n i
  have h1 : U - 1 ≤ δ * lenZ n := by
    by_contra h'
    have h' := not_le.1 h'
    apply h
    rw [(localize_chi (by linarith) n).2.2.2.1 (by linarith),
      (localize_chi (by linarith) _).2.2.2.1 (by nlinarith)]
  exact (localize_wgt_le h1 (by linarith)).trans (le_of_eq (by congr 1; ring))

private lemma localize_chi_far {δ U : ℝ} (hU : 0 < U) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : Plane)
    (h : 2 * U + 1 < δ * lenZ n) : localize_bump δ U n = 0 ∧
      ∀ i, localize_bump δ U (n + unitStep i) = 0 := by
  constructor
  · by_contra h'
    linarith [(localize_chi hU n).2.2.2.2 h']
  · intro i
    by_contra h'
    have h1 := (localize_chi hU _).2.2.2.2 h'
    have hc := localize_lenZ_step n i
    nlinarith

/-- The second norm of a function with a small weighted bound and a bounded support. -/
private lemma localize_l2 {δ U b : ℝ} (hU : 3 ≤ U) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : Plane → ℂ}
    (hb : ∀ n, wgt δ n * ‖g n‖ ≤ b) (hs : ∀ n, 2 * U + 1 < δ * lenZ n → g n = 0) :
    g.support.Finite ∧ l2Sq δ 1 g ≤ (5 * U * b) ^ 2 := by
  have hb0 : 0 ≤ b := (mul_nonneg (localize_wgt_pos δ 0).le (norm_nonneg _)).trans (hb 0)
  set R := ⌊(2 * U + 1) / δ⌋₊ with hR
  set B : Finset Plane := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R with hB
  have hout : ∀ n ∉ B, g n = 0 := by
    intro n hn
    by_contra h
    apply hn
    have h1 : lenZ n ≤ (2 * U + 1) / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      exact not_lt.1 fun h' => h (hs n h')
    have h2 := localize_lenZ_abs n
    have h3 : ∀ a : ℤ, |(a : ℝ)| ≤ lenZ n → a ∈ Finset.Icc (-(R : ℤ)) R := by
      intro a ha
      have : a.natAbs ≤ R := by
        refine Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact ha.trans h1
      rw [Finset.mem_Icc]
      omega
    exact Finset.mem_product.2 ⟨h3 _ h2.1, h3 _ h2.2⟩
  refine ⟨B.finite_toSet.subset fun n hn => ?_, ?_⟩
  · by_contra h
    exact hn (hout n h)
  · unfold l2Sq
    rw [tsum_eq_sum (s := B) fun n hn => by rw [hout n hn, norm_zero, mul_zero]; norm_num]
    have h1 : ∑ n ∈ B, (wgt δ n ^ (1 : ℤ) * ‖g n‖) ^ 2 ≤ B.card • b ^ 2 := by
      refine Finset.sum_le_card_nsmul _ _ _ fun n _ => ?_
      rw [zpow_one]
      exact pow_le_pow_left₀ (mul_nonneg (localize_wgt_pos δ n).le (norm_nonneg _)) (hb n) 2
    have h2 : (B.card : ℝ) = (2 * R + 1) ^ 2 := by
      have : B.card = (2 * R + 1) ^ 2 := by
        rw [hB, Finset.card_product, Int.card_Icc,
          show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
        ring
      rw [this]
      push_cast
      ring
    rw [nsmul_eq_mul, h2] at h1
    have h3 : δ * (2 * R + 1) ≤ 5 * U := by
      have : (R : ℝ) ≤ (2 * U + 1) / δ := Nat.floor_le (by positivity)
      rw [le_div_iff₀ hδ] at this
      nlinarith
    calc δ ^ 2 * _ ≤ δ ^ 2 * ((2 * R + 1) ^ 2 * b ^ 2) := by gcongr
      _ = (δ * (2 * R + 1) * b) ^ 2 := by ring
      _ ≤ (5 * U * b) ^ 2 := by gcongr

private lemma localize_pairL2 {N : ℕ} [NeZero N] {δ U b : ℝ} (hU : 3 ≤ U) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {g : Site N → Plane → ℂ} (hb : ∀ x n, wgt δ n * ‖g x n‖ ≤ b)
    (hs : ∀ x n, 2 * U + 1 < δ * lenZ n → g x n = 0) :
    (∀ x, (g x).support.Finite) ∧ Real.sqrt (pairL2Sq δ 1 g) ≤ 5 * U * b := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hb0 : 0 ≤ b := (mul_nonneg (localize_wgt_pos δ 0).le (norm_nonneg _)).trans (hb 0 0)
  refine ⟨fun x => (localize_l2 hU hδ hδ1 (hb x) (hs x)).1, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have h1 : pairL2Sq δ 1 g = ((N : ℝ) ^ 2)⁻¹ * ∑ x, l2Sq δ 1 (g x) := by
    unfold pairL2Sq l2Sq
    rw [← Finset.mul_sum, div_pow]
    ring
  rw [h1]
  calc _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _x : Site N, (5 * U * b) ^ 2 := by
        gcongr with x
        exact (localize_l2 hU hδ hδ1 (hb x) (hs x)).2
    _ = (5 * U * b) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp

/-! ### The localized equations -/

/-- The equation in `x` of the localized function: the ratios of `φ` multiply the shifted
function, and the error `E` contains the changes of `θ χ`. -/
private lemma localize_eq_x {T ψ : ℝ × ℝ → ℝ} (h01 : ∀ z, 0 ≤ T z ∧ T z ≤ 1 ∧ 0 ≤ ψ z)
    (hT : ∀ (z : ℝ × ℝ) (k : Plane), T (z + ((k.1 : ℝ), (k.2 : ℝ))) = T z)
    (hψ : ∀ (z : ℝ × ℝ) (k : Plane), ψ (z + ((k.1 : ℝ), (k.2 : ℝ))) = ψ z)
    (hnear : ∀ z, lenR z ≤ 1 / 10 → T z = 1 ∧ ψ z = 0)
    (hsupp : ∀ z, T z ≠ 0 → ∃ k : Plane, lenR (z + ((k.1 : ℝ), (k.2 : ℝ))) < 1 / 3)
    (hstep : ∀ z e, lenR e ≤ 1 / 150 → T (z + e) ≠ T z → 1 ≤ ψ z)
    {K U M d b : ℝ} {X : Site N → ℝ} {W : Site N → Site N → ℂ} {v : Site N → ℂ}
    (hU : 10 ≤ U) (hKU : 24 * U ≤ K) (hKN : K ≤ N) (hb : ∀ x y, ‖W x y‖ ≤ b)
    (heq : ∀ x y, Inner x → Inner y →
      siteOp M d X (fun x' => W x' y) x = if x = 0 then (N : ℂ) ^ 2 * v y else 0) :
    ∃ E : Site N → Plane → ℂ,
      (∀ x n, (N : ℂ) ^ 2 * ∑ i, (localize_fun T ψ (K / (2 * N)) U W x n -
          localize_fun T ψ (K / (2 * N)) U W (x + toSite (unitStep i)) (n + unitStep i)) =
        ((d * N ^ 2 + parEps M N * (N * X x) : ℝ) : ℂ) *
            localize_fun T ψ (K / (2 * N)) U W x n +
          (N : ℂ) ^ 2 * srcX (localize_prof (K / (2 * N)) U v) x n +
          (N : ℂ) ^ 2 * (∑ i, (localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid x n) : ℂ) *
            localize_fun T ψ (K / (2 * N)) U W (x + toSite (unitStep i)) (n + unitStep i)) +
          E x n) ∧
      (∀ x n, wgt (K / (2 * N)) n * ‖E x n‖ ≤ 4 * (N : ℝ) ^ 2 * (Real.exp (1 - U) * b)) ∧
      ∀ x n, 2 * U + 1 < K / (2 * N) * lenZ n → E x n = 0 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hK0 : 0 < K := by linarith
  have hU0 : 0 < U := by linarith
  set δ : ℝ := K / (2 * N) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have hN24 : 24 ≤ N := by exact_mod_cast (by linarith : (24 : ℝ) ≤ N)
  set ph : Site N → Plane → ℝ := fun x n => Real.exp (-U * ψ (pairMid x n)) with hph
  have hph0 : ∀ x n, 0 < ph x n := fun _ _ => Real.exp_pos _
  have hph1 : ∀ x n, ph x n ≤ 1 := fun x n => Real.exp_le_one_iff.2 (by
    have := (h01 (pairMid x n)).2.2
    nlinarith)
  have hδn : ∀ n, δ * lenZ n = K * (lenZ n / (2 * N)) := fun n => by
    rw [hδdef]
    ring
  have hsmall : ∀ n, localize_bump δ U n ≠ 0 → lenZ n / (2 * N) ≤ 1 / 12 := fun n hn => by
    have h1 := (localize_chi hU0 n).2.2.2.2 hn
    rw [hδn] at h1
    by_contra h2
    have h2 := not_le.1 h2
    nlinarith
  have hinner : ∀ (x : Site N) (n : Plane), localize_amp T δ U x n ≠ 0 →
      Inner x ∧ Inner (x - toSite n) := by
    intro x n h
    obtain ⟨k, hk⟩ := hsupp _ (left_ne_zero_of_mul h)
    refine localize_inner hN24 hk ?_
    have := hsmall n (right_ne_zero_of_mul h)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  -- the source
  have hsrc : ∀ n, localize_amp T δ U (0 : Site N) n * ph 0 n = localize_bump δ U n := by
    intro n
    by_cases h : localize_bump δ U n = 0
    · simp [localize_amp, h]
    have h0 : (0 : Site N) = toSite 0 := by
      simp [toSite]
      rfl
    have h1 : lenR (localize_mpt N 0 n) ≤ 1 / 10 := by
      have e : lenR (localize_mpt N 0 n) = lenZ n / (2 * N) := by
        simp only [lenR, localize_mpt, lenZ]
        rw [show (((0 : Plane).1 - (n.1 : ℝ) / 2) / N) ^ 2 +
            (((0 : Plane).2 - (n.2 : ℝ) / 2) / N) ^ 2 =
          ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) / (2 * N) ^ 2 by
            simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
            field_simp
            ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      rw [e]
      linarith [hsmall n h]
    simp only [localize_amp, hph]
    rw [h0, localize_mid hT, localize_mid hψ, (hnear _ h1).1, (hnear _ h1).2]
    simp
  -- the ratio
  have hrat : ∀ (x : Site N) (n : Plane) (i : Fin 4),
      ph (x + toSite (unitStep i)) (n + unitStep i) *
      (1 + localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid x n)) = ph x n := by
    intro x n i
    simp only [hph, localize_rat, localize_mid_shift hψ]
    rw [add_sub_cancel, ← Real.exp_add]
    congr 1
    ring
  set P : Site N → Plane → ℝ := localize_amp T δ U with hP
  have hP01 : ∀ x n, 0 ≤ P x n ∧ P x n ≤ 1 := fun x n => by
    have h1 := h01 (pairMid x n)
    have h2 := localize_chi (δ := δ) hU0 n
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2.1).trans h2.2.1⟩
  have hchange : ∀ (x : Site N) (n : Plane) (i : Fin 4), wgt δ n * (ph x n *
      |P x n - P (x + toSite (unitStep i)) (n + unitStep i)|) ≤ Real.exp (1 - U) := by
    intro x n i
    have a1 := hP01 x n
    have a2 := hP01 (x + toSite (unitStep i)) (n + unitStep i)
    have h1 : |P x n - P (x + toSite (unitStep i)) (n + unitStep i)| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hw1 : wgt δ n ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _))
    have hw0 := localize_wgt_pos δ n
    have p0 := hph0 x n
    have p1 := hph1 x n
    by_cases c1 : localize_bump δ U (n + unitStep i) = localize_bump δ U n
    · by_cases c2 : T (pairMid (x + toSite (unitStep i)) (n + unitStep i)) = T (pairMid x n)
      · rw [hP]
        simp only [localize_amp, c1, c2, sub_self, abs_zero, mul_zero]
        exact (Real.exp_pos _).le
      · rw [localize_mid_shift hT] at c2
        have h2 : lenR (localize_vec (1 / (2 * N)) i) ≤ 1 / 150 := by
          have e : lenR (localize_vec (1 / (2 * (N : ℝ))) i) = 1 / (2 * N) := by
            have h3 : (0 : ℝ) ≤ 1 / (2 * N) := by positivity
            unfold lenR localize_vec
            fin_cases i <;> simp only [unitStep] <;> simp
          rw [e]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h3 := hstep _ _ h2 c2
        have h4 : ph x n ≤ Real.exp (1 - U) := Real.exp_le_exp.2 (by nlinarith)
        calc _ ≤ 1 * (ph x n * 1) := by gcongr
          _ ≤ _ := by linarith
    · calc _ ≤ Real.exp (1 - U) * (1 * 1) := by
            gcongr
            exact localize_chi_step (by linarith) hδ hδ1 n i c1
        _ = _ := by ring
  refine ⟨fun (x : Site N) (n : Plane) => (N : ℂ) ^ 2 * ∑ i, ((ph x n * (P x n -
    P (x + toSite (unitStep i)) (n + unitStep i)) : ℝ) : ℂ) *
      W (x + toSite (unitStep i)) (x - toSite n), fun x n => ?_, fun x n => ?_, fun x n h => ?_⟩
  · have hy : ∀ i, x + toSite (unitStep i) - toSite (n + unitStep i) = x - toSite n := fun i => by
      rw [localize_toSite_add]
      abel
    have hw : ∀ (x : Site N) (n : Plane), localize_fun T ψ δ U W x n =
        ((P x n * ph x n : ℝ) : ℂ) * W x (x - toSite n) :=
      fun _ _ => rfl
    simp only [hw, hy]
    have hterm : ∀ i, ((P x n * ph x n : ℝ) : ℂ) * W x (x - toSite n) -
        ((P (x + toSite (unitStep i)) (n + unitStep i) *
          ph (x + toSite (unitStep i)) (n + unitStep i) : ℝ) : ℂ) *
            W (x + toSite (unitStep i)) (x - toSite n) =
        ((P x n * ph x n : ℝ) : ℂ) * (W x (x - toSite n) -
            W (x + toSite (unitStep i)) (x - toSite n)) +
          (localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid x n) : ℂ) *
            (((P (x + toSite (unitStep i)) (n + unitStep i) *
              ph (x + toSite (unitStep i)) (n + unitStep i) : ℝ) : ℂ) *
                W (x + toSite (unitStep i)) (x - toSite n)) +
          ((ph x n * (P x n - P (x + toSite (unitStep i)) (n + unitStep i)) : ℝ) : ℂ) *
            W (x + toSite (unitStep i)) (x - toSite n) := by
      intro i
      have := congrArg (fun r : ℝ => (r : ℂ)) (hrat x n i)
      push_cast at this ⊢
      linear_combination (-(P (x + toSite (unitStep i)) (n + unitStep i) : ℂ) *
        W (x + toSite (unitStep i)) (x - toSite n)) * this
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hmain : ((P x n * ph x n : ℝ) : ℂ) * ((N : ℂ) ^ 2 * ∑ i, (W x (x - toSite n) -
          W (x + toSite (unitStep i)) (x - toSite n))) =
        ((d * N ^ 2 + parEps M N * (N * X x) : ℝ) : ℂ) *
          (((P x n * ph x n : ℝ) : ℂ) * W x (x - toSite n)) +
        (N : ℂ) ^ 2 * srcX (localize_prof δ U v) x n := by
      by_cases hz : P x n = 0
      · have : srcX (localize_prof δ U v) x n = 0 := by
          unfold srcX localize_prof
          split_ifs with h0
          · have h1 := hsrc n
            rw [← h0, hz, zero_mul] at h1
            rw [(localize_chi hU0 n).2.2.1, ← h1]
            simp
          · rfl
        rw [this, hz]
        simp
      · obtain ⟨i1, i2⟩ := hinner x n hz
        have h1 := heq x (x - toSite n) i1 i2
        unfold siteOp at h1
        have h2 : (N : ℂ) ^ 2 * ∑ i, (W x (x - toSite n) -
            W (x + toSite (unitStep i)) (x - toSite n)) =
            ((d * N ^ 2 + parEps M N * (N * X x) : ℝ) : ℂ) * W x (x - toSite n) +
              if x = 0 then (N : ℂ) ^ 2 * v (x - toSite n) else 0 := by
          rw [← h1, parEps]
          push_cast
          ring
        rw [h2, mul_add]
        congr 1
        · ring
        · unfold srcX localize_prof
          split_ifs with h0
          · subst h0
            rw [(localize_chi hU0 n).2.2.1, localize_toSite_neg, zero_sub, ← hsrc n]
            ring
          · ring
    linear_combination hmain
  · rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : wgt δ n * ‖∑ i, ((ph x n * (P x n - P (x + toSite (unitStep i)) (n + unitStep i)) :
        ℝ) : ℂ) * W (x + toSite (unitStep i)) (x - toSite n)‖ ≤
          ∑ _i : Fin 4, Real.exp (1 - U) * b := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (localize_wgt_pos δ n).le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hph0 x n),
        ← mul_assoc]
      exact mul_le_mul (hchange x n i) (hb _ _) (norm_nonneg _) (Real.exp_pos _).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    calc _ = (N : ℝ) ^ 2 * (wgt δ n * ‖∑ i, ((ph x n * (P x n -
          P (x + toSite (unitStep i)) (n + unitStep i)) : ℝ) : ℂ) *
            W (x + toSite (unitStep i)) (x - toSite n)‖) := by ring
      _ ≤ (N : ℝ) ^ 2 * (((4 : ℕ) : ℝ) * (Real.exp (1 - U) * b)) := by gcongr
      _ = _ := by
        push_cast
        ring
  · obtain ⟨h1, h2⟩ := localize_chi_far hU0 hδ hδ1 n h
    simp only [hP, localize_amp, h1, h2, mul_zero, sub_self, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero]

private lemma localize_pair_symm {T ψ : ℝ × ℝ → ℝ}
    (hT : ∀ (z : ℝ × ℝ) (k : Plane), T (z + ((k.1 : ℝ), (k.2 : ℝ))) = T z)
    (hψ : ∀ (z : ℝ × ℝ) (k : Plane), ψ (z + ((k.1 : ℝ), (k.2 : ℝ))) = ψ z) {δ U : ℝ} (hU : 0 < U)
    {W : Site N → Site N → ℂ} (hs : ∀ x y, W x y = W y x) (x : Site N) (n : Plane) :
    localize_fun T ψ δ U W x n = localize_fun T ψ δ U W (x - toSite n) (-n) := by
  unfold localize_fun localize_amp
  rw [localize_mid_symm hT, localize_mid_symm hψ, (localize_chi hU n).2.2.1, localize_toSite_neg,
    sub_neg_eq_add, sub_add_cancel, hs]

/-- The equation in `y` of the localized function. -/
private lemma localize_eq_y {T ψ : ℝ × ℝ → ℝ}
    (hT : ∀ (z : ℝ × ℝ) (k : Plane), T (z + ((k.1 : ℝ), (k.2 : ℝ))) = T z)
    (hψ : ∀ (z : ℝ × ℝ) (k : Plane), ψ (z + ((k.1 : ℝ), (k.2 : ℝ))) = ψ z)
    {δ U M d : ℝ} {X : Site N → ℝ} {W : Site N → Site N → ℂ} {v : Site N → ℂ}
    (hU : 0 < U) (hs : ∀ x y, W x y = W y x) {E : Site N → Plane → ℂ}
    (hE : ∀ x n, (N : ℂ) ^ 2 * ∑ i, (localize_fun T ψ δ U W x n -
          localize_fun T ψ δ U W (x + toSite (unitStep i)) (n + unitStep i)) =
        ((d * N ^ 2 + parEps M N * (N * X x) : ℝ) : ℂ) * localize_fun T ψ δ U W x n +
          (N : ℂ) ^ 2 * srcX (localize_prof δ U v) x n +
          (N : ℂ) ^ 2 * (∑ i, (localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid x n) : ℂ) *
            localize_fun T ψ δ U W (x + toSite (unitStep i)) (n + unitStep i)) + E x n)
    (x : Site N) (n : Plane) :
    (N : ℂ) ^ 2 * ∑ i, (localize_fun T ψ δ U W x n - localize_fun T ψ δ U W x (n - unitStep i)) =
        ((d * N ^ 2 + parEps M N * (N * X (x - toSite n)) : ℝ) : ℂ) *
            localize_fun T ψ δ U W x n +
          (N : ℂ) ^ 2 * srcY (localize_prof δ U v) x n +
          (N : ℂ) ^ 2 * (∑ i, (localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid x n) : ℂ) *
            localize_fun T ψ δ U W x (n - unitStep i)) + E (x - toSite n) (-n) := by
  have h := hE (x - toSite n) (-n)
  have h1 : ∀ i, localize_fun T ψ δ U W (x - toSite n + toSite (unitStep i)) (-n + unitStep i) =
      localize_fun T ψ δ U W x (n - unitStep i) := fun i => by
    rw [localize_pair_symm hT hψ hU hs x (n - unitStep i), localize_toSite_sub, neg_sub]
    congr 1 <;> abel
  have h2 : ∀ i, localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid (x - toSite n) (-n)) =
      localize_rat U ψ (localize_vec (1 / (2 * N)) i) (pairMid x n) := fun i =>
    localize_mid_symm (g := localize_rat U ψ (localize_vec (1 / (2 * N)) i)) (fun z k => by
      unfold localize_rat
      rw [add_right_comm, hψ, hψ]) x n
  have h3 : srcX (localize_prof δ U v) (x - toSite n) (-n) = srcY (localize_prof δ U v) x n := by
    simp only [srcX, srcY, sub_eq_zero, neg_neg]
  simp only [h1, h2, h3, ← localize_pair_symm hT hψ hU hs x n] at h
  exact h

/-- The equation of the localized profile. -/
private lemma localize_eq_slot {K U M d b : ℝ} {X : Site N → ℝ} {v : Site N → ℂ}
    (hU : 10 ≤ U) (hKU : 24 * U ≤ K) (hKN : K ≤ N) (hb : ∀ x, ‖v x‖ ≤ b)
    (heq : ∀ x, Inner x → siteOp M d X v x = 0) :
    ∃ E : Plane → ℂ, (∀ n, (N : ℂ) ^ 2 * ∑ i, (localize_prof (K / (2 * N)) U v n -
          localize_prof (K / (2 * N)) U v (n + unitStep i)) =
        ((d * N ^ 2 + parEps M N * (N * X (toSite n)) : ℝ) : ℂ) *
          localize_prof (K / (2 * N)) U v n + E n) ∧
      (∀ n, wgt (K / (2 * N)) n * ‖E n‖ ≤ 4 * (N : ℝ) ^ 2 * (Real.exp (1 - U) * b)) ∧
      ∀ n, 2 * U + 1 < K / (2 * N) * lenZ n → E n = 0 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hK0 : 0 < K := by linarith
  have hU0 : 0 < U := by linarith
  set δ : ℝ := K / (2 * N) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith
  set χ := localize_bump δ U with hχ
  have hinner : ∀ n, χ n ≠ 0 → Inner (toSite n : Site N) := by
    intro n hn
    have h1 := (localize_chi hU0 n).2.2.2.2 hn
    have h2 : lenZ n ≤ N / 6 := by
      rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h1
      by_contra h
      have h := not_le.1 h
      nlinarith
    have h3 := localize_lenZ_abs n
    have h4 : ∀ a : ℤ, |(a : ℝ)| ≤ lenZ n → 2 * |a| + 4 ≤ N := fun a ha => by
      have : 2 * |(a : ℝ)| + 4 ≤ N := by linarith
      exact_mod_cast this
    exact localize_inner_of (h4 _ h3.1) (h4 _ h3.2)
  refine ⟨fun n => (N : ℂ) ^ 2 * ∑ i, ((χ n - χ (n + unitStep i) : ℝ) : ℂ) *
    v (toSite n + toSite (unitStep i)), fun n => ?_, fun n => ?_, fun n h => ?_⟩
  · have ha : ∀ n, localize_prof δ U v n = (χ n : ℂ) * v (toSite n) := fun _ => rfl
    simp only [ha, localize_toSite_add]
    have hmain : (χ n : ℂ) *
        ((N : ℂ) ^ 2 * ∑ i, (v (toSite n) - v (toSite n + toSite (unitStep i)))) =
        ((d * N ^ 2 + parEps M N * (N * X (toSite n)) : ℝ) : ℂ) * ((χ n : ℂ) * v (toSite n)) := by
      by_cases hz : χ n = 0
      · rw [hz]
        simp
      · have h1 := heq _ (hinner n hz)
        unfold siteOp at h1
        rw [parEps]
        push_cast at h1 ⊢
        linear_combination (χ n : ℂ) * h1
    have hterm : ∀ i, (χ n : ℂ) * v (toSite n) - (χ (n + unitStep i) : ℂ) *
        v (toSite n + toSite (unitStep i)) =
        (χ n : ℂ) * (v (toSite n) - v (toSite n + toSite (unitStep i))) +
          ((χ n - χ (n + unitStep i) : ℝ) : ℂ) * v (toSite n + toSite (unitStep i)) := fun i => by
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination hmain
  · rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : wgt δ n * ‖∑ i, ((χ n - χ (n + unitStep i) : ℝ) : ℂ) *
        v (toSite n + toSite (unitStep i))‖ ≤ ∑ _i : Fin 4, Real.exp (1 - U) * b := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (localize_wgt_pos δ n).le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      refine mul_le_mul ?_ (hb _) (norm_nonneg _) (Real.exp_pos _).le
      by_cases c : χ (n + unitStep i) = χ n
      · rw [c, sub_self, abs_zero, mul_zero]
        exact (Real.exp_pos _).le
      · have a1 := localize_chi (δ := δ) hU0 n
        have a2 := localize_chi (δ := δ) hU0 (n + unitStep i)
        have h2 : |χ n - χ (n + unitStep i)| ≤ 1 :=
          abs_le.2 ⟨by linarith [a1.1, a2.2.1], by linarith [a1.2.1, a2.1]⟩
        have h3 := localize_chi_step (by linarith) hδ hδ1 n i c
        exact (mul_le_of_le_one_right (localize_wgt_pos δ n).le h2).trans h3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    calc _ = (N : ℝ) ^ 2 * (wgt δ n * ‖∑ i, ((χ n - χ (n + unitStep i) : ℝ) : ℂ) *
            v (toSite n + toSite (unitStep i))‖) := by ring
      _ ≤ (N : ℝ) ^ 2 * (((4 : ℕ) : ℝ) * (Real.exp (1 - U) * b)) := by gcongr
      _ = _ := by
        push_cast
        ring
  · obtain ⟨h1, h2⟩ := localize_chi_far hU0 hδ hδ1 n h
    simp only [hχ, h1, h2, sub_self, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero]

/-! ### Normalization -/

omit [NeZero N] in
private lemma localize_siteOp_smul (M d : ℝ) (X : Site N → ℝ) (c : ℂ) (f : Site N → ℂ)
    (x : Site N) : siteOp M d X (fun x => c * f x) x = c * siteOp M d X f x := by
  unfold siteOp
  simp only [← mul_sub, ← Finset.mul_sum]
  ring

private lemma localize_l2_smul (δ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ g : Plane → ℂ, Real.sqrt (l2Sq δ 1 fun n => (c : ℂ) * g n) = c * Real.sqrt (l2Sq δ 1 g)) ∧
    ∀ g : Site N → Plane → ℂ, Real.sqrt (pairL2Sq δ 1 fun x n => (c : ℂ) * g x n) =
      c * Real.sqrt (pairL2Sq δ 1 g) := by
  have h : ∀ (g : Plane → ℂ), ∑' n, (wgt δ n ^ (1 : ℤ) * ‖(c : ℂ) * g n‖) ^ 2 =
      c ^ 2 * ∑' n, (wgt δ n ^ (1 : ℤ) * ‖g n‖) ^ 2 := fun g => by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    ring
  constructor
  · intro g
    have : l2Sq δ 1 (fun n => (c : ℂ) * g n) = c ^ 2 * l2Sq δ 1 g := by
      unfold l2Sq
      rw [h]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  · intro g
    have : pairL2Sq δ 1 (fun x n => (c : ℂ) * g x n) = c ^ 2 * pairL2Sq δ 1 g := by
      unfold pairL2Sq
      rw [Finset.sum_congr rfl fun x _ => h (g x), ← Finset.mul_sum]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private lemma localize_coef_scale {a Γ : ℝ} {c : Plane → ℂ} (hc : CoefLe a c) (r : ℝ)
    (h : |r| * a ≤ Γ) : CoefLe Γ (fun p => (r : ℂ) * c p) ∧
      ∀ z, coefFn (fun p => (r : ℂ) * c p) z = r * coefFn c z := by
  refine ⟨fun p => ?_, fun z => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hc p) (abs_nonneg r)).trans h
  · unfold coefFn
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by ring

/-- The commutator term for coefficients which are multiples of the ratios. -/
private lemma localize_comm {δ : ℝ} {c : Option (Fin 4 × Bool) → Plane → ℂ}
    (w : Site N → Plane → ℂ) (x : Site N) (n : Plane) {r α β : ℂ} {ρ : Fin 4 → ℂ}
    (h0 : coefFn (c none) (pairMid x n) = r)
    (h1 : ∀ i, coefFn (c (some (i, false))) (pairMid x n) = α * ρ i)
    (h2 : ∀ i, coefFn (c (some (i, true))) (pairMid x n) = β * ρ i) :
    pairComm δ c w x n = r * w x n + ((1 / (2 * δ) : ℝ) : ℂ) *
      (α * ((∑ i, ρ i * w (x + toSite (unitStep i)) (n + unitStep i)) - (∑ i, ρ i) * w x n) +
        β * ((∑ i, ρ i * w x (n - unitStep i)) - (∑ i, ρ i) * w x n)) := by
  unfold pairComm
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairStep, h0, h1, h2, Fin.sum_univ_four]
  ring

/-- The sum and difference equations from the equations in `x` and in `y`. -/
private lemma localize_ops {K M d Γ β : ℝ} {X : Site N → ℝ} {w : Site N → Plane → ℂ}
    {a : Plane → ℂ} {E E' : Site N → Plane → ℂ} {ρ : Fin 4 → ℝ × ℝ → ℝ} {c₀ : Plane → ℂ}
    {c₁ : Fin 4 → Plane → ℂ} {β₀ : ℝ} (hN : (0 : ℝ) < N) (hK : 0 < K) (hΓ : 0 ≤ Γ)
    (g0 : 4 * N ^ 2 / K ^ 2 * β₀ ≤ Γ) (g1 : 2 * N / K * β ≤ Γ)
    (hc₀ : CoefLe β₀ c₀) (hc₁ : ∀ i, CoefLe β (c₁ i))
    (hc₀' : ∀ z, coefFn c₀ z = ((∑ i, ρ i z : ℝ) : ℂ)) (hc₁' : ∀ i z, coefFn (c₁ i) z = (ρ i z : ℂ))
    (hE : ∀ x n, (N : ℂ) ^ 2 * ∑ i, (w x n - w (x + toSite (unitStep i)) (n + unitStep i)) =
        ((d * N ^ 2 + parEps M N * (N * X x) : ℝ) : ℂ) * w x n + (N : ℂ) ^ 2 * srcX a x n +
          (N : ℂ) ^ 2 * (∑ i, (ρ i (pairMid x n) : ℂ) *
            w (x + toSite (unitStep i)) (n + unitStep i)) + E x n)
    (hE' : ∀ x n, (N : ℂ) ^ 2 * ∑ i, (w x n - w x (n - unitStep i)) =
        ((d * N ^ 2 + parEps M N * (N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
          (N : ℂ) ^ 2 * srcY a x n +
          (N : ℂ) ^ 2 * (∑ i, (ρ i (pairMid x n) : ℂ) * w x (n - unitStep i)) + E' x n) :
    (∃ c : Option (Fin 4 × Bool) → Plane → ℂ, (∀ t, CoefLe Γ (c t)) ∧
      ∀ x n, opB (K / (2 * N)) w x n = ((2 / K ^ 2 : ℝ) : ℂ) *
        (((2 * (d * N ^ 2) + parEps M N * (N * X x + N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
          (N : ℂ) ^ 2 * (srcX a x n + srcY a x n)) + pairComm (K / (2 * N)) c w x n +
        (((2 / K ^ 2 : ℝ) : ℂ) * E x n + ((2 / K ^ 2 : ℝ) : ℂ) * E' x n)) ∧
    ∃ c : Option (Fin 4 × Bool) → Plane → ℂ, (∀ t, CoefLe Γ (c t)) ∧
      ∀ x n, opC (K / (2 * N)) w x n = ((1 / K ^ 2 : ℝ) : ℂ) *
        (((parEps M N * (N * X x - N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
          (N : ℂ) ^ 2 * (srcX a x n - srcY a x n)) + pairComm (K / (2 * N)) c w x n +
        (((1 / K ^ 2 : ℝ) : ℂ) * E x n + ((-(1 / K ^ 2) : ℝ) : ℂ) * E' x n) := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have k1 : ((1 / (2 * (K / (2 * N)) ^ 2) : ℝ) : ℂ) = 2 * N ^ 2 / K ^ 2 := by
    push_cast
    field_simp
  have k2 : ((1 / (4 * (K / (2 * N)) ^ 2) : ℝ) : ℂ) = N ^ 2 / K ^ 2 := by
    push_cast
    field_simp
    norm_num
  have k3 : ((1 / (2 * (K / (2 * N))) : ℝ) : ℂ) = N / K := by
    push_cast
    field_simp
  have s0 := localize_coef_scale hc₀ (4 * N ^ 2 / K ^ 2) (Γ := Γ)
    (by rwa [abs_of_nonneg (by positivity)])
  have s1 := fun i => localize_coef_scale (hc₁ i) (2 * N / K) (Γ := Γ)
    (by rwa [abs_of_nonneg (by positivity)])
  have g3 : N / K * β ≤ Γ := by
    have : N / K * β = 2 * N / K * β / 2 := by ring
    rw [this]
    linarith
  have s2 := fun i => localize_coef_scale (hc₁ i) (-(N / K)) (Γ := Γ)
    (by rwa [abs_neg, abs_of_nonneg (by positivity)])
  have s3 := fun i => localize_coef_scale (hc₁ i) (N / K) (Γ := Γ)
    (by rwa [abs_of_nonneg (by positivity)])
  constructor
  · refine ⟨fun t => t.elim (fun p => ((4 * N ^ 2 / K ^ 2 : ℝ) : ℂ) * c₀ p)
      fun q p => ((2 * N / K : ℝ) : ℂ) * c₁ q.1 p, ?_, fun x n => ?_⟩
    · rintro (_ | ⟨i, _⟩)
      · exact s0.1
      · exact (s1 i).1
    · have e1 := hE x n
      have e2 := hE' x n
      have hS : ∑ i, (2 * w x n - w (x + toSite (unitStep i)) (n + unitStep i) -
          w x (n - unitStep i)) =
          (∑ i, (w x n - w (x + toSite (unitStep i)) (n + unitStep i))) +
          ∑ i, (w x n - w x (n - unitStep i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [localize_comm w x n (ρ := fun i => (ρ i (pairMid x n) : ℂ))
        (r := ((4 * N ^ 2 / K ^ 2 : ℝ) : ℂ) * ∑ i, (ρ i (pairMid x n) : ℂ))
        (α := ((2 * N / K : ℝ) : ℂ)) (β := ((2 * N / K : ℝ) : ℂ))
        ((s0.2 _).trans (by rw [hc₀', Complex.ofReal_sum]))
        (fun i => ((s1 i).2 _).trans (by rw [hc₁']))
        (fun i => ((s1 i).2 _).trans (by rw [hc₁']))]
      unfold opB
      rw [hS, k1, k3]
      push_cast at e1 e2 ⊢
      linear_combination (2 / (K : ℂ) ^ 2) * e1 + (2 / (K : ℂ) ^ 2) * e2
  · refine ⟨fun t => t.elim (fun _ => 0)
      fun q p => ((bif q.2 then -(N / K) else N / K : ℝ) : ℂ) * c₁ q.1 p, ?_, fun x n => ?_⟩
    · rintro (_ | ⟨i, _ | _⟩)
      · exact fun p => by simpa using hΓ
      · exact (s3 i).1
      · exact (s2 i).1
    · have e1 := hE x n
      have e2 := hE' x n
      have hS : ∑ i, (w x (n - unitStep i) - w (x + toSite (unitStep i)) (n + unitStep i)) =
          (∑ i, (w x n - w (x + toSite (unitStep i)) (n + unitStep i))) -
          ∑ i, (w x n - w x (n - unitStep i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [localize_comm w x n (ρ := fun i => (ρ i (pairMid x n) : ℂ)) (r := 0)
        (α := ((N / K : ℝ) : ℂ)) (β := ((-(N / K) : ℝ) : ℂ))
        (by simp [coefFn])
        (fun i => ((s3 i).2 _).trans (by rw [hc₁']))
        (fun i => ((s2 i).2 _).trans (by rw [hc₁']))]
      unfold opC
      rw [hS, k2, k3]
      push_cast at e1 e2 ⊢
      linear_combination (1 / (K : ℂ) ^ 2) * e1 - (1 / (K : ℂ) ^ 2) * e2

omit [NeZero N] in
/-- The profile equation for the block at frequency zero. -/
private lemma localize_blk {K m : ℝ} {a F : Plane → ℂ} {n : Plane} (hN : (0 : ℝ) < N) (hK : 0 < K)
    (h : (N : ℂ) ^ 2 * ∑ i, (a n - a (n + unitStep i)) = (m : ℂ) * a n + F n) :
    blkB (K / (2 * N)) (0, 0) a n = ((4 / K ^ 2 : ℝ) : ℂ) * (m : ℂ) * a n +
      ((4 / K ^ 2 : ℝ) : ℂ) * F n := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have k1 : ((1 / (K / (2 * N)) ^ 2 : ℝ) : ℂ) = 4 * N ^ 2 / K ^ 2 := by
    push_cast
    field_simp
    norm_num
  have e1 : n - (1, 0) = n + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : n - (0, 1) = n + (0, -1) := by ext <;> simp [sub_eq_add_neg]
  have h' : ∑ i, (a n - a (n + unitStep i)) = (2 * a n - a (n + (1, 0)) - a (n - (1, 0))) +
      (2 * a n - a (n + (0, 1)) - a (n - (0, 1))) := by
    rw [e1, e2]
    simp only [Fin.sum_univ_four, unitStep, Matrix.cons_val]
    ring
  rw [h'] at h
  unfold blkB
  rw [k1]
  simp only [mul_zero, Real.cos_zero, sub_self, add_zero]
  push_cast
  linear_combination (4 / (K : ℂ) ^ 2) * h

omit [NeZero N] in
/-- The errors at the cutoffs are below `exp (-100 u)`. -/
private lemma localize_small {A u K b : ℝ} (hA : 20 < A) (hu : 1 ≤ u) (hK : 1 ≤ K)
    (hN : (N : ℝ) ^ 2 ≤ Real.exp (13 * u))
    (hb0 : 0 ≤ b) (hb : b ≤ Real.exp ((2 * A + 30) * u)) :
    5 * parCut A u * (16 * ((N : ℝ) ^ 2 / K ^ 2) * (Real.exp (1 - parCut A u) * b)) ≤
      Real.exp (-(100 * u)) := by
  have hU : 10 ^ 7 ≤ parCut A u := by
    unfold parCut
    nlinarith
  have hU2 : (2 * A + 143) * u ≤ parCut A u / 2 := by
    unfold parCut
    nlinarith
  set U := parCut A u
  have h1 : 240 * U ≤ Real.exp (U / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := U / 2) (by linarith)
    nlinarith
  have h2 : (N : ℝ) ^ 2 / K ^ 2 ≤ Real.exp (13 * u) :=
    (div_le_self (sq_nonneg _) (one_le_pow₀ hK)).trans hN
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp (1 - U) = Real.exp 1 * Real.exp (-U) := by
    rw [← Real.exp_add]
    congr 1
  calc _ ≤ 5 * U * (16 * Real.exp (13 * u) * (3 * Real.exp (-U) *
          Real.exp ((2 * A + 30) * u))) := by
        rw [h4]
        gcongr
    _ = 240 * U * (Real.exp (13 * u) * Real.exp (-U) * Real.exp ((2 * A + 30) * u)) := by ring
    _ ≤ Real.exp (U / 2) * (Real.exp (13 * u) * Real.exp (-U) * Real.exp ((2 * A + 30) * u)) := by
        gcongr
    _ = Real.exp (U / 2 + (13 * u + -U + (2 * A + 30) * u)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

omit [NeZero N] in
/-- The sizes of the parameters. -/
private lemma localize_par {A B u M d : ℝ} (hA : 20 < A) (hB : 1 ≤ B)
    (h : TracePar B (24 * 10 ^ 5 * (A + 100)) u M d N) :
    1 ≤ u ∧ 10 ≤ parCut A u ∧ 24 * parCut A u ≤ parK u B ∧ parK u B ≤ N ∧
      (N : ℝ) ^ 2 ≤ Real.exp (13 * u) ∧ 0 < M := by
  have hu0 := h.large
  have hu : 1 ≤ u := by linarith
  have hM : 0 < M := by linarith [h.one_le]
  have h1 : ∀ a b : ℝ, a ≤ b → u ^ a ≤ u ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hu hab
  refine ⟨hu, ?_, ?_, ?_, ?_, hM⟩
  · unfold parCut
    nlinarith
  · have := h1 2 (12 * B) (by linarith)
    rw [Real.rpow_two] at this
    refine le_trans ?_ this
    unfold parCut
    nlinarith
  · exact (h1 (12 * B) (1200000 * B) (by linarith)).trans h.fine
  · have h2 : (N : ℝ) ≤ Real.sqrt M := by
      rw [h.side]
      refine (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
      exact Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)
    calc (N : ℝ) ^ 2 ≤ Real.sqrt M ^ 2 := by gcongr
      _ = Real.exp (Real.log M) := by rw [Real.sq_sqrt hM.le, Real.exp_log hM]
      _ ≤ _ := Real.exp_le_exp.2 h.log_le

/-- The cutoff product and the weight are at most one, and both are one near the origin. -/
private lemma localize_values {T ψ : ℝ × ℝ → ℝ} (h01 : ∀ z, 0 ≤ T z ∧ T z ≤ 1 ∧ 0 ≤ ψ z)
    (hT : ∀ (z : ℝ × ℝ) (k : Plane), T (z + ((k.1 : ℝ), (k.2 : ℝ))) = T z)
    (hψ : ∀ (z : ℝ × ℝ) (k : Plane), ψ (z + ((k.1 : ℝ), (k.2 : ℝ))) = ψ z)
    (hnear : ∀ z, lenR z ≤ 1 / 10 → T z = 1 ∧ ψ z = 0) {K U : ℝ} (hU : 10 ≤ U)
    (hKU : 24 * U ≤ K) (hKN : K ≤ N) (W : Site N → Site N → ℂ) :
    (∀ x n, ‖localize_fun T ψ (K / (2 * N)) U W x n‖ ≤ ‖W x (x - toSite n)‖) ∧
    (∀ x y, K * lenZ (lift x) ≤ 2 * N → K * lenZ (lift y) ≤ 2 * N →
      localize_fun T ψ (K / (2 * N)) U W x (lift x - lift y) = W x y) ∧
    localize_fun T ψ (K / (2 * N)) U W 0 0 = W 0 0 ∧
    ∀ x n, 2 * U < K / (2 * N) * lenZ n → localize_fun T ψ (K / (2 * N)) U W x n = 0 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hK0 : 0 < K := by linarith
  have hU0 : 0 < U := by linarith
  set δ := K / (2 * N) with hmesh
  have hph : ∀ x n, 0 ≤ localize_amp T δ U x n * Real.exp (-U * ψ (pairMid (N := N) x n)) ∧
      localize_amp T δ U x n * Real.exp (-U * ψ (pairMid (N := N) x n)) ≤ 1 := fun x n => by
    have h1 := h01 (pairMid x n)
    have h2 := localize_chi (δ := δ) hU0 n
    have h3 : Real.exp (-U * ψ (pairMid x n)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h4 : 0 ≤ localize_amp T δ U x n := mul_nonneg h1.1 h2.1
    have h5 : localize_amp T δ U x n ≤ 1 := (mul_le_of_le_one_left h2.1 h1.2.1).trans h2.2.1
    exact ⟨by positivity, (mul_le_of_le_one_right h4 h3).trans h5⟩
  have hnorm : ∀ x n,
      ‖localize_fun T ψ δ U W x n‖ ≤ ‖W x (x - toSite n)‖ := fun x n => by
    unfold localize_fun
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hph x n).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hph x n).2
  have hone : ∀ x y, K * lenZ (lift x) ≤ 2 * N →
      K * lenZ (lift y) ≤ 2 * N → localize_fun T ψ δ U W x (lift x - lift y) = W x y := by
    intro x y hx hy
    have g1 : lenZ (lift x - lift y) ≤ lenZ (lift x) + lenZ (lift y) := by
      have := localize_lenZ_add (lift x) (-lift y)
      rwa [localize_lenZ_neg, ← sub_eq_add_neg] at this
    have g2 : lenR (localize_mpt N (lift x) (lift x - lift y)) ≤ 1 / 10 := by
      have e : lenR (localize_mpt N (lift x) (lift x - lift y)) =
          lenZ (lift x + lift y) / (2 * N) := by
        simp only [lenR, localize_mpt, lenZ]
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * N), ← Real.sqrt_div (by positivity)]
        congr 1
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        push_cast
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      have g3 := localize_lenZ_add (lift x) (lift y)
      have g4 : K * lenZ (lift x + lift y) ≤ 4 * N := by nlinarith
      by_contra h
      have h := not_le.1 h
      nlinarith
    have g5 : δ * lenZ (lift x - lift y) ≤ U := by
      rw [hmesh, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    unfold localize_fun localize_amp
    rw [(localize_chi hU0 _).2.2.2.1 g5, localize_toSite_sub, localize_toSite_lift,
      localize_toSite_lift, sub_sub_cancel]
    have g6 : ∀ {g : ℝ × ℝ → ℝ},
        (∀ (z : ℝ × ℝ) (k : Plane), g (z + ((k.1 : ℝ), (k.2 : ℝ))) = g z) →
        g (pairMid x (lift x - lift y)) = g (localize_mpt N (lift x) (lift x - lift y)) :=
      fun hg => by
        have := localize_mid (N := N) hg (lift x) (lift x - lift y)
        rwa [localize_toSite_lift] at this
    rw [g6 hT, g6 hψ, (hnear _ g2).1, (hnear _ g2).2]
    simp
  have hlift0 : lift (0 : Site N) = 0 := by simp [lift]
  refine ⟨hnorm, hone, ?_, fun x n h => ?_⟩
  · have h0 : K * lenZ (lift (0 : Site N)) ≤ 2 * N := by
      rw [hlift0]
      simp [lenZ]
    have := hone 0 0 h0 h0
    rwa [sub_self] at this
  · have : localize_bump δ U n = 0 := by
      by_contra h'
      linarith [(localize_chi hU0 n).2.2.2.2 h']
    simp [localize_fun, localize_amp, this]

/-- The value at the origin is bounded by the norm before normalization. -/
private lemma localize_origin {T ψ : ℝ × ℝ → ℝ} (h01 : ∀ z, 0 ≤ T z ∧ T z ≤ 1 ∧ 0 ≤ ψ z)
    (hT : ∀ (z : ℝ × ℝ) (k : Plane), T (z + ((k.1 : ℝ), (k.2 : ℝ))) = T z)
    (hψ : ∀ (z : ℝ × ℝ) (k : Plane), ψ (z + ((k.1 : ℝ), (k.2 : ℝ))) = ψ z)
    (hnear : ∀ z, lenR z ≤ 1 / 10 → T z = 1 ∧ ψ z = 0) {K U b : ℝ} (hU : 10 ≤ U)
    (hKU : 24 * U ≤ K) (hKN : K ≤ N) {W : Site N → Site N → ℂ} (hb : ∀ x y, ‖W x y‖ ≤ b) :
    K / (6 * (N : ℝ) ^ 2) * ‖W 0 0‖ ≤
      Real.sqrt (pairL2Sq (K / (2 * N)) 1 (localize_fun T ψ (K / (2 * N)) U W)) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨hnorm, -, hW00, hfar⟩ := localize_values h01 hT hψ hnear hU hKU hKN W
  set δ := K / (2 * N) with hmesh
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hmesh, div_le_one (by positivity)]
    linarith
  set w₀ := localize_fun T ψ δ U W with hw₀
  have hfin : ∀ x, (w₀ x).support.Finite :=
    (localize_pairL2 (by linarith : 3 ≤ U) hδ hδ1 (g := w₀) (b := 1 * b)
      (fun x n => mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
        ((hnorm x n).trans (hb _ _)) (norm_nonneg _) zero_le_one)
      fun x n h => hfar x n (by linarith)).1
  have h1 : (δ / N * (Real.exp (-1) * ‖W 0 0‖)) ^ 2 ≤ pairL2Sq δ 1 w₀ := by
    unfold pairL2Sq
    rw [mul_pow]
    gcongr
    have hs : Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖w₀ 0 n‖) ^ 2 :=
      summable_of_hasFiniteSupport ((hfin 0).subset fun n hn h => hn (by simp [h]))
    have h2 := hs.le_tsum 0 fun n _ => sq_nonneg _
    have h3 : wgt δ 0 = Real.exp (-1) := by simp [wgt, lenZ]
    rw [hW00, h3, zpow_one] at h2
    exact h2.trans (Finset.single_le_sum
      (f := fun x => ∑' n, (wgt δ n ^ (1 : ℤ) * ‖w₀ x n‖) ^ 2)
      (fun x _ => tsum_nonneg fun n => sq_nonneg _) (Finset.mem_univ 0))
  have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
  calc _ = δ / N * (1 / 3 * ‖W 0 0‖) := by
        rw [hmesh]
        field_simp
        ring
    _ ≤ δ / N * (Real.exp (-1) * ‖W 0 0‖) := by gcongr
    _ ≤ _ := Real.le_sqrt_of_sq_le h1

/-- The second norms of the errors in the sum, difference and profile equations. -/
private lemma localize_errors {K U Q t : ℝ} {E : Site N → Plane → ℂ} {F : Plane → ℂ}
    (hU : 10 ≤ U) (hKU : 24 * U ≤ K) (hKN : K ≤ N)
    (hEb : ∀ x n, wgt (K / (2 * N)) n * ‖E x n‖ ≤ 4 * (N : ℝ) ^ 2 * Q)
    (hEs : ∀ x n, 2 * U + 1 < K / (2 * N) * lenZ n → E x n = 0)
    (hFb : ∀ n, wgt (K / (2 * N)) n * ‖F n‖ ≤ 4 * (N : ℝ) ^ 2 * Q)
    (hFs : ∀ n, 2 * U + 1 < K / (2 * N) * lenZ n → F n = 0) (hQ : 0 ≤ Q)
    (ht : 5 * U * (16 * ((N : ℝ) ^ 2 / K ^ 2) * Q) ≤ t) :
    (∀ r s : ℝ, |r| + |s| ≤ 4 / K ^ 2 →
      (∀ x, (fun n => (r : ℂ) * E x n + (s : ℂ) * E (x - toSite n) (-n)).support.Finite) ∧
      Real.sqrt (pairL2Sq (K / (2 * N)) 1
        fun x n => (r : ℂ) * E x n + (s : ℂ) * E (x - toSite n) (-n)) ≤ t) ∧
    (fun n => ((4 / K ^ 2 : ℝ) : ℂ) * F n).support.Finite ∧
      Real.sqrt (l2Sq (K / (2 * N)) 1 fun n => ((4 / K ^ 2 : ℝ) : ℂ) * F n) ≤ t := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hK0 : 0 < K := by linarith
  set δ := K / (2 * N) with hmesh
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hmesh, div_le_one (by positivity)]
    linarith
  have hneg : ∀ n : Plane, wgt δ (-n) = wgt δ n := fun n => by simp [wgt, localize_lenZ_neg]
  constructor
  · intro r s hrs
    refine (localize_pairL2 (b := 16 * ((N : ℝ) ^ 2 / K ^ 2) * Q) (by linarith : 3 ≤ U) hδ hδ1
      (fun x n => ?_) fun x n h => ?_).imp_right fun h => h.trans ht
    · have b1 := hEb x n
      have b2 := hEb (x - toSite n) (-n)
      rw [hneg] at b2
      have hw0 := localize_wgt_pos δ n
      calc _ ≤ wgt δ n * (|r| * ‖E x n‖ + |s| * ‖E (x - toSite n) (-n)‖) := by
            gcongr
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
        _ = |r| * (wgt δ n * ‖E x n‖) + |s| * (wgt δ n * ‖E (x - toSite n) (-n)‖) := by ring
        _ ≤ |r| * (4 * (N : ℝ) ^ 2 * Q) + |s| * (4 * (N : ℝ) ^ 2 * Q) := by gcongr
        _ = (|r| + |s|) * (4 * (N : ℝ) ^ 2 * Q) := by ring
        _ ≤ 4 / K ^ 2 * (4 * (N : ℝ) ^ 2 * Q) := by gcongr
        _ = _ := by ring
    · rw [hEs x n h, hEs _ (-n) (by rwa [localize_lenZ_neg])]
      ring
  · have h := localize_l2 (by linarith : 3 ≤ U) hδ hδ1
      (g := fun n => ((4 / K ^ 2 : ℝ) : ℂ) * F n)
      (b := 16 * ((N : ℝ) ^ 2 / K ^ 2) * Q) (fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc _ = 4 / K ^ 2 * (wgt δ n * ‖F n‖) := by ring
          _ ≤ 4 / K ^ 2 * (4 * (N : ℝ) ^ 2 * Q) :=
            mul_le_mul_of_nonneg_left (hFb n) (by positivity)
          _ = _ := by ring) (fun n h => by simp only [hFs n h, mul_zero])
    refine ⟨h.1, (Real.sqrt_le_sqrt h.2).trans ?_⟩
    rwa [Real.sqrt_sq (by positivity)]

/-- Localization and normalization, (26.3) [eq:P3] and (26.6) [eq:P6]. The number `D` is the norm
before normalization. For `D < exp (-(A + 30) u)` only the bound at the origin is used. -/
theorem localize : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧ ∀ B : ℝ, B₁ ≤ B →
    ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ (X : Site N → ℝ) (W : Site N → Site N → ℂ) (v : Site N → ℂ), SymmSol A u M d X W v →
    ∃ D : ℝ, 0 ≤ D ∧ ‖W 0 0‖ ≤ 6 * (N : ℝ) ^ 2 / parK u B * D ∧
      (Real.exp (-((A + 30) * u)) ≤ D → ∃ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
        Loc A B u M d (C * u ^ ℓ / parK u B) X w a ∧ (∀ x, ‖w x 0‖ * D ≤ ‖W x x‖) ∧
        (∀ x y, parK u B * lenZ (lift x) ≤ 2 * N → parK u B * lenZ (lift y) ≤ 2 * N →
          W x y = D * w x (lift x - lift y)) ∧
        ∀ x, parK u B * lenZ (lift x) ≤ 2 * N → v x = D * a (lift x)) := by
  obtain ⟨T, ψ, hψs, hψu, h01, hT, hnear, hsupp, hstep⟩ := localize_cut
  have hψ := localize_period hψu
  obtain ⟨C₁, hC₁, hcoef⟩ := localize_coefs hψs hψu
  refine ⟨2, by norm_num, fun A hA => ⟨C₁ * (10 ^ 5 * (A + 100)) ^ 2, 1, by positivity,
    fun B hB => ⟨24 * 10 ^ 5 * (A + 100), fun u M d N _ hp X W v hS => ?_⟩⟩⟩
  obtain ⟨hu, hU, hKU, hKN, hN2, hM⟩ := localize_par hA hB hp
  have hN0 : (0 : ℝ) < N := by linarith
  set K := parK u B with hK
  have hUdef : parCut A u = 10 ^ 5 * (A + 100) * u := rfl
  have hsmall := fun b => localize_small (N := N) (A := A) (u := u) (K := K) (b := b) hA hu
    (by linarith) hN2
  have hmesh : parMesh u B N = K / (2 * N) := rfl
  set U := parCut A u with hUU
  have hK0 : 0 < K := by linarith
  have hU0 : 0 < U := by linarith
  set δ := parMesh u B N with hδdef
  have hδ : 0 < δ := by
    rw [hmesh]
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [hmesh, div_le_one (by positivity)]
    linarith
  have heps : 0 < parEps M N := div_pos hN0 (Real.sqrt_pos.2 hM)
  have hval := localize_values h01 hT hψ hnear hU hKU hKN
  rw [← hmesh] at hval
  -- the norm before normalization
  set w₀ := localize_fun T ψ δ U W with hw₀
  set a₀ := localize_prof δ U v with ha₀
  set D : ℝ := Real.sqrt (pairL2Sq δ 1 w₀) + (parEps M N)⁻¹ * Real.sqrt (l2Sq δ 1 a₀) with hD
  have hfar' : ∀ (v : Site N → ℂ) n, 2 * U < δ * lenZ n → localize_prof δ U v n = 0 :=
    fun v n h => by
      have : localize_bump δ U n = 0 := by
        by_contra h'
        linarith [(localize_chi hU0 n).2.2.2.2 h']
      simp [localize_prof, this]
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, ?_, fun hDl => ?_⟩
  · have h1 := localize_origin h01 hT hψ hnear hU hKU hKN hS.bound
    rw [← hmesh] at h1
    have h2 : K / (6 * (N : ℝ) ^ 2) * ‖W 0 0‖ ≤ D :=
      h1.trans (le_add_of_nonneg_right (by positivity))
    calc ‖W 0 0‖ = 6 * (N : ℝ) ^ 2 / K * (K / (6 * (N : ℝ) ^ 2) * ‖W 0 0‖) := by field_simp
      _ ≤ _ := by gcongr
  · have hDpos : 0 < D := (Real.exp_pos _).trans_le hDl
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hDi : D⁻¹ ≤ Real.exp ((A + 30) * u) := by
      rw [← neg_neg ((A + 30) * u), Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hDl
    set b : ℝ := Real.exp ((2 * A + 30) * u) with hb
    have hscale : ∀ t : ℂ, ‖t‖ ≤ Real.exp (A * u) → ‖((D⁻¹ : ℝ) : ℂ) * t‖ ≤ b := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hD0), hb,
        show (2 * A + 30) * u = (A + 30) * u + A * u by ring, Real.exp_add]
      gcongr
    set W₁ : Site N → Site N → ℂ := fun x y => ((D⁻¹ : ℝ) : ℂ) * W x y with hW₁
    set v₁ : Site N → ℂ := fun x => ((D⁻¹ : ℝ) : ℂ) * v x with hv₁
    have hsymm : ∀ x y, W₁ x y = W₁ y x := fun x y => by simp only [hW₁, hS.symm x y]
    obtain ⟨E, hE, hEb, hEs⟩ := localize_eq_x h01 hT hψ hnear hsupp hstep (M := M) (d := d) (X := X)
      (W := W₁) (v := v₁) hU hKU hKN (fun x y => hscale _ (hS.bound x y)) (fun x y hx hy => by
        have := hS.eq_pair x y hx hy
        simp only [hW₁, hv₁]
        rw [localize_siteOp_smul, this]
        split_ifs <;> ring)
    obtain ⟨F, hF, hFb, hFs⟩ := localize_eq_slot (M := M) (d := d) (X := X) (v := v₁) hU hKU hKN
      (fun x => hscale _ (hS.bound_slot x)) (fun x hx => by
        simp only [hv₁]
        rw [localize_siteOp_smul, hS.eq_slot x hx, mul_zero])
    rw [← hmesh] at hE hF
    have hE' := localize_eq_y hT hψ hU0 hsymm hE
    set w := localize_fun T ψ δ U W₁ with hw
    set a := localize_prof δ U v₁ with ha
    have hww : w = fun x n => ((D⁻¹ : ℝ) : ℂ) * w₀ x n := by
      funext x n
      simp only [hw, hw₀, localize_fun, hW₁]
      ring
    have haa : a = fun n => ((D⁻¹ : ℝ) : ℂ) * a₀ n := by
      funext n
      simp only [ha, ha₀, localize_prof, hv₁]
      ring
    -- the coefficients
    set ν : ℝ := 1 / (2 * N) with hν
    have hν0 : 0 ≤ ν := by positivity
    have hν1 : ν ≤ 1 := by
      rw [hν, div_le_one (by positivity)]
      linarith
    have hUν : U * ν ≤ 1 := by
      rw [hν, mul_one_div, div_le_one (by positivity)]
      linarith
    obtain ⟨hc1, c₀, hc₀, hc₀'⟩ := hcoef U ν (by linarith) hν0 hν1 hUν
    choose c₁ hc₁ hc₁' using hc1
    set Γ : ℝ := C₁ * (10 ^ 5 * (A + 100)) ^ 2 * u ^ (2 : ℝ) / K with hΓ
    have hΓ' : Γ = C₁ * U ^ 2 / K := by
      rw [hΓ, Real.rpow_two, hUdef]
      ring
    have hΓ0 : 0 ≤ Γ := by
      rw [hΓ']
      positivity
    have g1 : C₁ * U / K ≤ Γ := by
      rw [hΓ']
      gcongr
      nlinarith
    have g2 : C₁ * U ^ 2 / K ^ 2 ≤ Γ := by
      rw [hΓ']
      gcongr
      nlinarith
    have g0 : 4 * N ^ 2 / K ^ 2 * (C₁ * (U * ν) ^ 2) ≤ Γ := by
      rw [hν]
      refine (le_of_eq ?_).trans g2
      field_simp
      norm_num
    have g3 : 2 * N / K * (C₁ * (U * ν)) ≤ Γ := by
      rw [hν]
      refine (le_of_eq ?_).trans g1
      field_simp
    obtain ⟨⟨cB, hcB, hB'⟩, cC, hcC, hC'⟩ := localize_ops (w := w) (a := a) (E := E)
      (E' := fun x n => E (x - toSite n) (-n)) hN0 hK0 hΓ0 g0 g3 hc₀ hc₁ hc₀' hc₁' hE hE'
    have hK2 : |2 / K ^ 2| = 2 / K ^ 2 := abs_of_nonneg (by positivity)
    have hK1 : |1 / K ^ 2| = 1 / K ^ 2 := abs_of_nonneg (by positivity)
    obtain ⟨hr, n3⟩ := localize_errors hU hKU hKN hEb hEs hFb hFs (by positivity)
      (hsmall b (Real.exp_pos _).le le_rfl)
    have n1 := hr (2 / K ^ 2) (2 / K ^ 2) (by
      rw [hK2]
      exact le_of_eq (by ring))
    have n2 := hr (1 / K ^ 2) (-(1 / K ^ 2)) (by
      rw [abs_neg, hK1, ← add_div]
      gcongr
      norm_num)
    clear hr hEb hEs hFb hFs hcoef hS hc₀ hc₁ hc₀' hc₁' hE hE' hstep hsupp
    refine ⟨w, a, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x => ?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · exact localize_pair_symm hT hψ hU0 hsymm
    · exact fun x n h => (hval W₁).2.2.2 x n h
    · exact fun n h => hfar' v₁ n h
    · rw [hww, haa, (localize_l2_smul δ (inv_nonneg.2 hD0)).2,
        (localize_l2_smul (N := N) δ (inv_nonneg.2 hD0)).1]
      calc _ = D⁻¹ * D := by
            rw [hD]
            ring
        _ = 1 := inv_mul_cancel₀ hDpos.ne'
    · exact ⟨cB, _, hcB, n1.1, n1.2, hB'⟩
    · exact ⟨cC, _, hcC, n2.1, n2.2, hC'⟩
    · refine ⟨fun n => ((4 / K ^ 2 : ℝ) : ℂ) * F n, n3.1, ?_, fun n => ?_⟩
      · exact n3.2.trans (le_add_of_nonneg_left (mul_nonneg hΓ0 (Real.sqrt_nonneg _)))
      · exact localize_blk hN0 hK0 (hF n)
    · have h1 := (hval W₁).1 x 0
      have h2 : x - toSite 0 = x := by simp [toSite]
      rw [h2] at h1
      have h3 : ‖W₁ x x‖ = D⁻¹ * ‖W x x‖ := by
        simp only [hW₁]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hD0)]
      rw [h3, inv_mul_eq_div, le_div_iff₀ hDpos] at h1
      exact h1
    · rw [hw, (hval W₁).2.1 x y hx hy]
      simp only [hW₁]
      push_cast
      field_simp
    · have h1 : localize_bump δ U (lift x) = 1 := by
        refine (localize_chi hU0 _).2.2.2.1 ?_
        rw [hmesh, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      simp only [ha, localize_prof, h1, hv₁, localize_toSite_lift]
      push_cast
      field_simp

end AndersonEdge.Chart
