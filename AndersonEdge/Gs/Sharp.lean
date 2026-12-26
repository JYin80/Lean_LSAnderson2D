module

public import AndersonEdge.Gs.ClassHMaps
public import AndersonEdge.Gs.Quartic

/-!
# The sharp quartic inequality on `H¹(ℝ²)`

Extension from test functions to `H¹`, the local form on unit squares and the bound in `L⁶`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The unit square with lower left corner `z`. -/
def unitSq (z : ℝ × ℝ) : Set (ℝ × ℝ) := Set.Ico z.1 (z.1 + 1) ×ˢ Set.Ico z.2 (z.2 + 1)

/-! ### Limits of integrals -/

/-- Fatou's lemma for nonnegative integrable functions with convergent bounds on their integrals,
for the passage to `H¹` in (5.3) [pt:action]. -/
private lemma sharp_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℝ}
    {h : α → ℝ} {c : ℕ → ℝ} {C : ℝ} (hg : ∀ n, Integrable (g n) μ) (hg0 : ∀ n x, 0 ≤ g n x)
    (hh : AEStronglyMeasurable h μ) (hh0 : ∀ x, 0 ≤ h x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (h x)))
    (hle : ∀ n, ∫ x, g n x ∂μ ≤ c n) (hc : Tendsto c atTop (𝓝 C)) :
    Integrable h μ ∧ ∫ x, h x ∂μ ≤ C := by
  have key : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun x hx => (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hg n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (c n)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (Eventually.of_forall (hg0 n))]
          exact ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal C := (ENNReal.tendsto_ofReal hc).liminf_eq
  have hC : 0 ≤ C := ge_of_tendsto' hc fun n => (integral_nonneg (hg0 n)).trans (hle n)
  have hi : Integrable h μ := ⟨hh, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hh0)]
    exact key.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hh0),
    ENNReal.ofReal_le_ofReal_iff hC] at key

/-- Convergence in `Lᵏ` implies convergence of the integrals of the `k`-th powers of the norms, for
the integrals in (5.3) [pt:action]. -/
private lemma sharp_tendsto_pow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {k : ℕ} (hk : k ≠ 0) {u : ℕ → α → E} {v : α → E} (hu : ∀ n, MemLp (u n) k μ)
    (hv : MemLp v k μ) (h : Tendsto (fun n => eLpNorm (u n - v) k μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖u n x‖ ^ k ∂μ) atTop (𝓝 (∫ x, ‖v x‖ ^ k ∂μ)) := by
  have : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk⟩
  have key : ∀ (w : α → E) (hw : MemLp w k μ), ‖hw.toLp w‖ ^ k = ∫ x, ‖w x‖ ^ k ∂μ := by
    intro w hw
    have h0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
    have hI : 0 ≤ ∫ x, ‖w x‖ ^ k ∂μ := integral_nonneg fun _ => by positivity
    rw [Lp.norm_toLp, hw.eLpNorm_eq_integral_rpow_norm h0 (ENNReal.natCast_ne_top k)]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_natCast_pow hI hk]
  have t := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 h).norm.pow k
  rw [key v hv] at t
  exact t.congr fun n => key (u n) (hu n)

/-- Convergence in `L²` of the plane implies convergence of the `L²` masses on every set, for the
integrals in (5.3) [pt:action] and on the squares of Lemma 14 [pt:compact]. -/
private lemma sharp_tendsto_sq {u : ℕ → ℝ × ℝ → 𝕜} {v : ℝ × ℝ → 𝕜} (hu : ∀ n, MemLp (u n) 2)
    (hv : MemLp v 2) (h : Tendsto (fun n => eLpNorm (u n - v) 2) atTop (𝓝 0))
    (s : Set (ℝ × ℝ)) :
    Tendsto (fun n => ∫ x in s, ‖u n x‖ ^ 2) atTop (𝓝 (∫ x in s, ‖v x‖ ^ 2)) := by
  refine sharp_tendsto_pow (μ := volume.restrict s) two_ne_zero
    (fun n => by exact_mod_cast (hu n).restrict s) (by exact_mod_cast hv.restrict s) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  exact_mod_cast eLpNorm_restrict_le (u n - v) 2 volume s

/-- Convergence of the kinetic energies on every set, from convergence in `L²` of both entries of
the gradient, as in (5.3) [pt:action]. -/
private lemma sharp_tendsto_kin {u₁ u₂ : ℕ → ℝ × ℝ → 𝕜} {v₁ v₂ : ℝ × ℝ → 𝕜}
    (hu₁ : ∀ n, MemLp (u₁ n) 2) (hv₁ : MemLp v₁ 2)
    (h₁ : Tendsto (fun n => eLpNorm (u₁ n - v₁) 2) atTop (𝓝 0))
    (hu₂ : ∀ n, MemLp (u₂ n) 2) (hv₂ : MemLp v₂ 2)
    (h₂ : Tendsto (fun n => eLpNorm (u₂ n - v₂) 2) atTop (𝓝 0)) (s : Set (ℝ × ℝ)) :
    Tendsto (fun n => ∫ x in s, (‖u₁ n x‖ ^ 2 + ‖u₂ n x‖ ^ 2)) atTop
      (𝓝 (∫ x in s, (‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2))) := by
  have i : ∀ w : ℝ × ℝ → 𝕜, MemLp w 2 → Integrable (fun x => ‖w x‖ ^ 2) (volume.restrict s) :=
    fun w hw => MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hw.restrict s) two_ne_zero
  rw [integral_add (i _ hv₁) (i _ hv₂)]
  refine ((sharp_tendsto_sq hu₁ hv₁ h₁ s).add (sharp_tendsto_sq hu₂ hv₂ h₂ s)).congr fun n => ?_
  exact (integral_add (i _ (hu₁ n)) (i _ (hu₂ n))).symm

/-- The Cauchy–Schwarz inequality for two real square integrable functions, as used for the
quartic inequality of (5.3) [pt:action]. -/
private lemma sharp_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ := by
  have ia : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have ib : Integrable (fun x => b x ^ 2) μ := hb.integrable_sq
  have iab : Integrable (fun x => a x * b x) μ := ha.integrable_mul hb
  have key : ∀ t : ℝ, 0 ≤ (∫ x, a x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, a x * b x ∂μ) * t
      + ∫ x, b x ^ 2 ∂μ := by
    intro t
    have e : (fun x => (t * a x + b x) ^ 2)
        = fun x => (t * t) * a x ^ 2 + (2 * t) * (a x * b x) + b x ^ 2 := by
      funext x
      ring
    have h0 : 0 ≤ ∫ x, (t * a x + b x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have i1 : Integrable (fun x => (t * t) * a x ^ 2) μ := ia.const_mul _
    have i2 : Integrable (fun x => (2 * t) * (a x * b x)) μ := iab.const_mul _
    have i12 : Integrable (fun x => (t * t) * a x ^ 2 + (2 * t) * (a x * b x)) μ := i1.add i2
    rw [e, integral_add i12 ib, integral_add i1 i2, integral_const_mul, integral_const_mul] at h0
    linarith
  have h := discrim_le_zero key
  rw [discrim] at h
  linarith

/-! ### Test functions and approximating sequences -/

/-- A test function belongs to every `Lᵖ`, for the class of (5.3) [pt:action]. -/
private lemma sharp_memLp {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (p : ℝ≥0∞) : MemLp φ p :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

/-- A directional derivative of a test function is continuous, for (5.3) [pt:action]. -/
private lemma sharp_continuous_pd {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (e : ℝ × ℝ) :
    Continuous (pd e φ) :=
  (h.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A directional derivative of a test function has compact support, for (5.3) [pt:action]. -/
private lemma sharp_compact_pd {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (e : ℝ × ℝ) :
    HasCompactSupport (pd e φ) :=
  h.2.fderiv_apply (𝕜 := ℝ) e

/-- A directional derivative of a test function belongs to every `Lᵖ`, for (5.3) [pt:action]. -/
private lemma sharp_memLp_pd {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (e : ℝ × ℝ) (p : ℝ≥0∞) :
    MemLp (pd e φ) p :=
  (sharp_continuous_pd h e).memLp_of_hasCompactSupport (sharp_compact_pd h e)

/-- A test function is in `H¹(ℝ²)` with its classical gradient, for (5.3) [pt:action]. -/
private lemma sharp_memH_of_isTest {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) :
    MemH φ (pd (1, 0) φ) (pd (0, 1) φ) :=
  ⟨sharp_memLp h 2, sharp_memLp_pd h _ 2, sharp_memLp_pd h _ 2, fun _ => φ, fun _ => h,
    by simp, by simp, by simp⟩

/-- A positive power of a continuous function of compact support is integrable, for the integrals
in (5.3) [pt:action]. -/
private lemma sharp_integrable_pow {g : ℝ × ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    {n : ℕ} (hn : n ≠ 0) : Integrable fun x => g x ^ n :=
  (hc.pow n).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun t : ℝ => t ^ n) (zero_pow hn))

/-- An element of `H¹` has approximating test functions that also converge almost everywhere, for
the class of (5.3) [pt:action]. -/
private lemma sharp_approx {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) :
    ∃ φ : ℕ → ℝ × ℝ → 𝕜, (∀ n, IsTest (φ n)) ∧
      (∀ᵐ x, Tendsto (fun n => φ n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => eLpNorm (φ n - f) 2) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (pd (1, 0) (φ n) - f₁) 2) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (pd (0, 1) (φ n) - f₂) 2) atTop (𝓝 0) := by
  obtain ⟨-, -, -, φ, hφ, t0, t1, t2⟩ := h
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero t0).exists_seq_tendsto_ae
  exact ⟨fun n => φ (ns n), fun n => hφ _, hae, t0.comp hns.tendsto_atTop,
    t1.comp hns.tendsto_atTop, t2.comp hns.tendsto_atTop⟩

/-! ### The sharp inequality -/

/-- The sharp inequality of (5.3) [pt:action] for real test functions: the definition of `κ_GN`. -/
private lemma sharp_gn_real {φ : ℝ × ℝ → ℝ} (h : IsTest φ) :
    cQuart φ ≤ gnConst * (cMass φ * cKin (pd (1, 0) φ) (pd (0, 1) φ)) := by
  have eF : cQuart φ = ∫ x, φ x ^ 4 := by
    simp only [cQuart, Real.norm_eq_abs, (by decide : Even 4).pow_abs]
  have em : cMass φ = ∫ x, φ x ^ 2 := by simp [cMass]
  have eG : cKin (pd (1, 0) φ) (pd (0, 1) φ)
      = ∫ x, (fderiv ℝ φ x (1, 0) ^ 2 + fderiv ℝ φ x (0, 1) ^ 2) := by simp [cKin, pd]
  have hm : 0 ≤ cMass φ := integral_nonneg fun _ => by positivity
  have hG : 0 ≤ cKin (pd (1, 0) φ) (pd (0, 1) φ) := integral_nonneg fun _ => by positivity
  rcases (mul_nonneg hm hG).eq_or_lt with h0 | h0
  · have hq := quartic_test h
    rw [← h0] at hq ⊢
    simpa using hq
  by_cases hφ : φ = 0
  · have : cQuart φ = 0 := by simp [hφ, cQuart]
    rw [this]
    exact mul_nonneg gnConst_pos.le (mul_nonneg hm hG)
  have hb : BddAbove {t : ℝ | ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      HasCompactSupport f ∧ f ≠ 0 ∧ t = (∫ x, f x ^ 4) /
        ((∫ x, f x ^ 2) * ∫ x, (fderiv ℝ f x (1, 0) ^ 2 + fderiv ℝ f x (0, 1) ^ 2))} := by
    refine ⟨1 / 2, ?_⟩
    rintro t ⟨f, hf, hfc, -, rfl⟩
    refine div_le_of_le_mul₀ (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num) ?_
    have := quartic_test (φ := f) ⟨hf, hfc⟩
    simpa [cQuart, cMass, cKin, pd, (by decide : Even 4).pow_abs] using this
  have hle := le_csSup hb ⟨φ, h.1, h.2, hφ, rfl⟩
  change _ ≤ gnConst at hle
  rw [← eF, ← em, ← eG, div_le_iff₀ h0] at hle
  exact hle

/-- The sharp inequality of (5.3) [pt:action] for real and complex test functions, with the same
constant: the real and imaginary parts are combined by the Cauchy–Schwarz inequality. -/
private lemma sharp_gn_test {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) :
    cQuart φ ≤ gnConst * (cMass φ * cKin (pd (1, 0) φ) (pd (0, 1) φ)) := by
  set u : ℝ × ℝ → ℝ := fun x => RCLike.re (φ x) with hu_def
  set v : ℝ × ℝ → ℝ := fun x => RCLike.im (φ x) with hv_def
  have hu : IsTest u := ⟨(RCLike.reCLM : 𝕜 →L[ℝ] ℝ).contDiff.comp h.1,
    h.2.comp_left (g := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)) (map_zero _)⟩
  have hv : IsTest v := ⟨(RCLike.imCLM : 𝕜 →L[ℝ] ℝ).contDiff.comp h.1,
    h.2.comp_left (g := (RCLike.imCLM : 𝕜 →L[ℝ] ℝ)) (map_zero _)⟩
  have hpd : ∀ (L : 𝕜 →L[ℝ] ℝ) (e x : ℝ × ℝ), pd e (fun y => L (φ y)) x = L (pd e φ x) := by
    intro L e x
    have d : HasFDerivAt φ (fderiv ℝ φ x) x :=
      ((h.1.differentiable (by simp)).differentiableAt).hasFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A e) (L.hasFDerivAt.comp x d).fderiv
  have hn : ∀ z : 𝕜, ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := fun z => by
    rw [RCLike.norm_sq_eq_def]
    ring
  have hnu : ∀ (e x : ℝ × ℝ), ‖pd e φ x‖ ^ 2 = pd e u x ^ 2 + pd e v x ^ 2 := by
    intro e x
    have a : pd e u x = RCLike.re (pd e φ x) := hpd RCLike.reCLM e x
    have b : pd e v x = RCLike.im (pd e φ x) := hpd RCLike.imCLM e x
    rw [a, b, hn]
  have iu : ∀ n : ℕ, n ≠ 0 → Integrable fun x => u x ^ n := fun n hn' =>
    sharp_integrable_pow hu.1.continuous hu.2 hn'
  have iv : ∀ n : ℕ, n ≠ 0 → Integrable fun x => v x ^ n := fun n hn' =>
    sharp_integrable_pow hv.1.continuous hv.2 hn'
  have id : ∀ (w : ℝ × ℝ → ℝ), IsTest w →
      Integrable fun x => pd (1, 0) w x ^ 2 + pd (0, 1) w x ^ 2 := fun w hw =>
    (sharp_integrable_pow (sharp_continuous_pd hw _) (sharp_compact_pd hw _) two_ne_zero).add
      (sharp_integrable_pow (sharp_continuous_pd hw _) (sharp_compact_pd hw _) two_ne_zero)
  have hsqu : MemLp (fun x => u x ^ 2) 2 :=
    (hu.1.continuous.pow 2).memLp_of_hasCompactSupport
      (hu.2.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero))
  have hsqv : MemLp (fun x => v x ^ 2) 2 :=
    (hv.1.continuous.pow 2).memLp_of_hasCompactSupport
      (hv.2.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero))
  have iuv : Integrable fun x => u x ^ 2 * v x ^ 2 := hsqu.integrable_mul hsqv
  have em : cMass φ = cMass u + cMass v := by
    have a : cMass u = ∫ x, u x ^ 2 := by simp [cMass]
    have b : cMass v = ∫ x, v x ^ 2 := by simp [cMass]
    rw [a, b, ← integral_add (iu 2 two_ne_zero) (iv 2 two_ne_zero), cMass]
    exact integral_congr_ae (Eventually.of_forall fun x => hn (φ x))
  have eG : cKin (pd (1, 0) φ) (pd (0, 1) φ) =
      cKin (pd (1, 0) u) (pd (0, 1) u) + cKin (pd (1, 0) v) (pd (0, 1) v) := by
    have a : ∀ w : ℝ × ℝ → ℝ, cKin (pd (1, 0) w) (pd (0, 1) w)
        = ∫ x, (pd (1, 0) w x ^ 2 + pd (0, 1) w x ^ 2) := fun w => by simp [cKin]
    rw [a, a, ← integral_add (id u hu) (id v hv), cKin]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hnu, hnu]
    ring
  have eF : cQuart φ = cQuart u + 2 * (∫ x, u x ^ 2 * v x ^ 2) + cQuart v := by
    have a : ∀ w : ℝ × ℝ → ℝ, cQuart w = ∫ x, w x ^ 4 := fun w => by
      simp only [cQuart, Real.norm_eq_abs, (by decide : Even 4).pow_abs]
    have i1 : Integrable fun x => u x ^ 4 + 2 * (u x ^ 2 * v x ^ 2) :=
      (iu 4 four_ne_zero).add (iuv.const_mul 2)
    rw [a, a, ← integral_const_mul, ← integral_add (iu 4 four_ne_zero) (iuv.const_mul 2),
      ← integral_add i1 (iv 4 four_ne_zero), cQuart]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show ‖φ x‖ ^ 4 = (‖φ x‖ ^ 2) ^ 2 by ring, hn]
    change (u x ^ 2 + v x ^ 2) ^ 2 = _
    ring
  have hFu := sharp_gn_real hu
  have hFv := sharp_gn_real hv
  have hcs := sharp_cauchy hsqu hsqv
  have e4 : ∀ w : ℝ × ℝ → ℝ, (∫ x, (w x ^ 2) ^ 2) = cQuart w := fun w => by
    simp only [cQuart, Real.norm_eq_abs, (by decide : Even 4).pow_abs, ← pow_mul]
  rw [e4, e4] at hcs
  have hmu : 0 ≤ cMass u := integral_nonneg fun _ => by positivity
  have hmv : 0 ≤ cMass v := integral_nonneg fun _ => by positivity
  have hGu : 0 ≤ cKin (pd (1, 0) u) (pd (0, 1) u) := integral_nonneg fun _ => by positivity
  have hGv : 0 ≤ cKin (pd (1, 0) v) (pd (0, 1) v) := integral_nonneg fun _ => by positivity
  have hFv0 : 0 ≤ cQuart v := integral_nonneg fun _ => by positivity
  have hA0 : 0 ≤ ∫ x, u x ^ 2 * v x ^ 2 := integral_nonneg fun _ => by positivity
  have hκ := gnConst_pos.le
  rw [em, eG, eF]
  generalize cMass u = mu at *
  generalize cMass v = mv at *
  generalize cKin (pd (1, 0) u) (pd (0, 1) u) = Gu at *
  generalize cKin (pd (1, 0) v) (pd (0, 1) v) = Gv at *
  generalize (∫ x, u x ^ 2 * v x ^ 2) = A at *
  have hA : A ≤ gnConst * ((mu * Gv + mv * Gu) / 2) := by
    refine (pow_le_pow_iff_left₀ hA0 (by positivity) two_ne_zero).1 (hcs.trans ?_)
    calc cQuart u * cQuart v ≤ (gnConst * (mu * Gu)) * (gnConst * (mv * Gv)) :=
          mul_le_mul hFu hFv hFv0 (by positivity)
      _ = gnConst ^ 2 * ((mu * Gv) * (mv * Gu)) := by ring
      _ ≤ gnConst ^ 2 * (((mu * Gv + mv * Gu) / 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [sq_nonneg (mu * Gv - mv * Gu)]
      _ = (gnConst * ((mu * Gv + mv * Gu) / 2)) ^ 2 := by ring
  linarith

/-- The sharp inequality on `H¹`, with one constant for real and complex functions. -/
theorem gn_memH {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) :
    MemLp f 4 ∧ cQuart f ≤ gnConst * (cMass f * cKin f₁ f₂) := by
  obtain ⟨φ, hφ, hae, t0, t1, t2⟩ := sharp_approx h
  have tm := sharp_tendsto_sq (fun n => sharp_memLp (hφ n) 2) h.1 t0 Set.univ
  have tk := sharp_tendsto_kin (fun n => sharp_memLp_pd (hφ n) (1, 0) 2) h.2.1 t1
    (fun n => sharp_memLp_pd (hφ n) (0, 1) 2) h.2.2.1 t2 Set.univ
  simp only [Measure.restrict_univ] at tm tk
  have hF := sharp_fatou (μ := volume) (g := fun n x => ‖φ n x‖ ^ 4) (h := fun x => ‖f x‖ ^ 4)
    (c := fun n => gnConst * (cMass (φ n) * cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))))
    (C := gnConst * (cMass f * cKin f₁ f₂))
    (fun n => (sharp_memLp (hφ n) (4 : ℕ)).integrable_norm_pow four_ne_zero)
    (fun _ _ => by positivity) (h.1.aestronglyMeasurable.norm.pow 4) (fun _ => by positivity)
    (hae.mono fun x hx => hx.norm.pow 4) (fun n => sharp_gn_test (hφ n))
    ((tm.mul tk).const_mul gnConst)
  refine ⟨?_, hF.2⟩
  refine (integrable_norm_rpow_iff h.1.aestronglyMeasurable (p := 4) (by norm_num)
    ENNReal.ofNat_ne_top).1 ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hF.1

/-! ### The local form on unit squares -/

/-- On an interval of length one, `|g(x)|²` is at most the integral of `|g|² + 2|g g'|`: the
average over the base point. -/
private lemma sharp_line {g g' : ℝ → 𝕜} (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    {a x : ℝ} (hx : x ∈ Set.Ico a (a + 1)) :
    ‖g x‖ ^ 2 ≤ ∫ s in Set.Ico a (a + 1), (‖g s‖ ^ 2 + 2 * (‖g s‖ * ‖g' s‖)) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hk : Continuous fun s => 2 * (‖g s‖ * ‖g' s‖) :=
    continuous_const.mul (hgc.norm.mul hg'.norm)
  have i1 : IntegrableOn (fun s => ‖g s‖ ^ 2) (Set.Ico a (a + 1)) :=
    (hgc.norm.pow 2).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have i2 : IntegrableOn (fun s => 2 * (‖g s‖ * ‖g' s‖)) (Set.Ico a (a + 1)) :=
    hk.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  set K : ℝ := ∫ s in Set.Ico a (a + 1), 2 * (‖g s‖ * ‖g' s‖) with hK
  have step : ∀ s ∈ Set.Ico a (a + 1), ‖g x‖ ^ 2 ≤ ‖g s‖ ^ 2 + K := by
    intro s hs
    have hd : Continuous fun t => 2 * ⟪g t, g' t⟫_ℝ :=
      continuous_const.mul (hgc.inner hg')
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := x)
      (fun t _ => (hg t).norm_sq) (hd.intervalIntegrable _ _)
    have hsub : Set.uIoc s x ⊆ Set.Icc a (a + 1) := fun t ht =>
      Set.uIcc_subset_Icc (Set.Ico_subset_Icc_self hs) (Set.Ico_subset_Icc_self hx)
        (Set.uIoc_subset_uIcc ht)
    have b1 : ‖∫ t in s..x, 2 * ⟪g t, g' t⟫_ℝ‖ ≤ ∫ t in Set.uIoc s x, ‖2 * ⟪g t, g' t⟫_ℝ‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    have b2 : ∫ t in Set.uIoc s x, ‖2 * ⟪g t, g' t⟫_ℝ‖
        ≤ ∫ t in Set.uIoc s x, 2 * (‖g t‖ * ‖g' t‖) := by
      refine setIntegral_mono_on (hd.norm.integrableOn_Icc.mono_set hsub)
        (hk.integrableOn_Icc.mono_set hsub) measurableSet_uIoc fun t _ => ?_
      rw [norm_mul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two
    have b3 : ∫ t in Set.uIoc s x, 2 * (‖g t‖ * ‖g' t‖)
        ≤ ∫ t in Set.Icc a (a + 1), 2 * (‖g t‖ * ‖g' t‖) :=
      setIntegral_mono_set hk.integrableOn_Icc (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ ht => hsub ht)
    rw [← restrict_Ico_eq_restrict_Icc, ← hK] at b3
    rw [ftc] at b1
    have := (le_abs_self _).trans (b1.trans (b2.trans b3))
    linarith
  have hc : ∀ c : ℝ, ∫ _ in Set.Ico a (a + 1), c = c := fun c => by
    rw [setIntegral_const, Real.volume_real_Ico]
    simp
  have iK : IntegrableOn (fun _ : ℝ => K) (Set.Ico a (a + 1)) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have ic : IntegrableOn (fun _ : ℝ => ‖g x‖ ^ 2) (Set.Ico a (a + 1)) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have iR : IntegrableOn (fun s => ‖g s‖ ^ 2 + K) (Set.Ico a (a + 1)) := i1.add iK
  have m := setIntegral_mono_on ic iR measurableSet_Ico step
  rw [hc, integral_add i1 iK, hc] at m
  rw [integral_add i1 i2, ← hK]
  exact m

/-- The local quartic inequality for test functions on a unit square, as in the proof of
Lemma 14 [pt:compact]. -/
private lemma sharp_local_test {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (z : ℝ × ℝ) :
    ∫ x in unitSq z, ‖φ x‖ ^ 4 ≤ 4 * (∫ x in unitSq z, ‖φ x‖ ^ 2) *
      ((∫ x in unitSq z, ‖φ x‖ ^ 2) +
        ∫ x in unitSq z, (‖pd (1, 0) φ x‖ ^ 2 + ‖pd (0, 1) φ x‖ ^ 2)) := by
  have hφ : Continuous φ := h.1.continuous
  have hd : Differentiable ℝ φ := h.1.differentiable (by simp)
  have h1 : Continuous (pd (1, 0) φ) := sharp_continuous_pd h _
  have h2 : Continuous (pd (0, 1) φ) := sharp_continuous_pd h _
  set ν₁ : Measure ℝ := volume.restrict (Set.Ico z.1 (z.1 + 1)) with hν₁
  set ν₂ : Measure ℝ := volume.restrict (Set.Ico z.2 (z.2 + 1)) with hν₂
  have hμ : volume.restrict (unitSq z) = ν₁.prod ν₂ := by
    rw [hν₁, hν₂, Measure.prod_restrict]
    rfl
  have hmem : ∀ᵐ p ∂(volume.restrict (unitSq z)), p ∈ unitSq z :=
    ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  -- integrability on the square
  have i2 : ∀ g : ℝ × ℝ → 𝕜, Continuous g → HasCompactSupport g →
      MemLp (fun p => ‖g p‖) 2 (volume.restrict (unitSq z)) := fun g hg hs =>
    ((hg.memLp_of_hasCompactSupport hs).norm).restrict _
  have mφ := i2 φ hφ h.2
  have m1 := i2 _ h1 (sharp_compact_pd h _)
  have m2 := i2 _ h2 (sharp_compact_pd h _)
  have isq : Integrable (fun p => ‖φ p‖ ^ 2) (volume.restrict (unitSq z)) := mφ.integrable_sq
  have ip1 : Integrable (fun p => ‖φ p‖ * ‖pd (1, 0) φ p‖) (volume.restrict (unitSq z)) :=
    mφ.integrable_mul m1
  have ip2 : Integrable (fun p => ‖φ p‖ * ‖pd (0, 1) φ p‖) (volume.restrict (unitSq z)) :=
    mφ.integrable_mul m2
  have iH1 : Integrable (fun p => ‖φ p‖ ^ 2 + 2 * (‖φ p‖ * ‖pd (1, 0) φ p‖)) (ν₁.prod ν₂) :=
    hμ ▸ isq.add (ip1.const_mul 2)
  have iH2 : Integrable (fun p => ‖φ p‖ ^ 2 + 2 * (‖φ p‖ * ‖pd (0, 1) φ p‖)) (ν₁.prod ν₂) :=
    hμ ▸ isq.add (ip2.const_mul 2)
  set A : ℝ → ℝ := fun y => ∫ s, (‖φ (s, y)‖ ^ 2 + 2 * (‖φ (s, y)‖ * ‖pd (1, 0) φ (s, y)‖)) ∂ν₁
    with hA
  set B : ℝ → ℝ := fun x => ∫ t, (‖φ (x, t)‖ ^ 2 + 2 * (‖φ (x, t)‖ * ‖pd (0, 1) φ (x, t)‖)) ∂ν₂
    with hB
  have hAφ : ∀ x y, x ∈ Set.Ico z.1 (z.1 + 1) → ‖φ (x, y)‖ ^ 2 ≤ A y := by
    intro x y hx
    exact sharp_line (g := fun s => φ (s, y)) (g' := fun s => pd (1, 0) φ (s, y))
      (fun s => (hd (s, y)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y)))
      (h1.comp (continuous_id.prodMk continuous_const)) hx
  have hBφ : ∀ x y, y ∈ Set.Ico z.2 (z.2 + 1) → ‖φ (x, y)‖ ^ 2 ≤ B x := by
    intro x y hy
    exact sharp_line (g := fun t => φ (x, t)) (g' := fun t => pd (0, 1) φ (x, t))
      (fun t => (hd (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
      (h2.comp (continuous_const.prodMk continuous_id)) hy
  have intA : ∫ y, A y ∂ν₂ = ∫ p in unitSq z,
      (‖φ p‖ ^ 2 + 2 * (‖φ p‖ * ‖pd (1, 0) φ p‖)) := by
    rw [hμ]
    exact (integral_prod_symm _ iH1).symm
  have intB : ∫ x, B x ∂ν₁ = ∫ p in unitSq z,
      (‖φ p‖ ^ 2 + 2 * (‖φ p‖ * ‖pd (0, 1) φ p‖)) := by
    rw [hμ]
    exact (integral_prod _ iH2).symm
  have i4 : Integrable (fun p => ‖φ p‖ ^ 4) (volume.restrict (unitSq z)) :=
    ((sharp_memLp h (4 : ℕ)).integrable_norm_pow four_ne_zero).restrict
  have iBA : Integrable (fun p : ℝ × ℝ => B p.1 * A p.2) (volume.restrict (unitSq z)) := by
    rw [hμ]
    exact Integrable.mul_prod iH2.integral_prod_left iH1.integral_prod_right
  have hF : ∫ p in unitSq z, ‖φ p‖ ^ 4 ≤ (∫ x, B x ∂ν₁) * ∫ y, A y ∂ν₂ := by
    rw [← integral_prod_mul B A, ← hμ]
    refine integral_mono_ae i4 iBA (hmem.mono fun p hp => ?_)
    have e : ‖φ p‖ ^ 4 = ‖φ p‖ ^ 2 * ‖φ p‖ ^ 2 := by ring
    dsimp only
    rw [e]
    exact mul_le_mul (hBφ p.1 p.2 hp.2) (hAφ p.1 p.2 hp.1) (sq_nonneg _)
      ((sq_nonneg _).trans (hBφ p.1 p.2 hp.2))
  have iG1 : Integrable (fun p => ‖pd (1, 0) φ p‖ ^ 2) (volume.restrict (unitSq z)) :=
    m1.integrable_sq
  have iG2 : Integrable (fun p => ‖pd (0, 1) φ p‖ ^ 2) (volume.restrict (unitSq z)) :=
    m2.integrable_sq
  have hP := sharp_cauchy mφ m1
  have hQ := sharp_cauchy mφ m2
  rw [intA, intB, integral_add isq (ip1.const_mul 2), integral_add isq (ip2.const_mul 2),
    integral_const_mul, integral_const_mul] at hF
  rw [integral_add iG1 iG2]
  have hm0 : 0 ≤ ∫ p in unitSq z, ‖φ p‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hG1 : 0 ≤ ∫ p in unitSq z, ‖pd (1, 0) φ p‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hG2 : 0 ≤ ∫ p in unitSq z, ‖pd (0, 1) φ p‖ ^ 2 := integral_nonneg fun _ => by positivity
  generalize (∫ p in unitSq z, ‖φ p‖ ^ 2) = m at *
  generalize (∫ p in unitSq z, ‖pd (1, 0) φ p‖ ^ 2) = G1 at *
  generalize (∫ p in unitSq z, ‖pd (0, 1) φ p‖ ^ 2) = G2 at *
  generalize (∫ p in unitSq z, ‖φ p‖ * ‖pd (1, 0) φ p‖) = P at *
  generalize (∫ p in unitSq z, ‖φ p‖ * ‖pd (0, 1) φ p‖) = Q at *
  refine hF.trans ?_
  nlinarith [sq_nonneg (m - P), sq_nonneg (m - Q), sq_nonneg (P - Q), mul_nonneg hm0 hG1,
    mul_nonneg hm0 hG2, mul_nonneg hm0 hm0]

/-- The quartic integral over a unit square is controlled by the mass and the energy there. -/
theorem quartic_local {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (z : ℝ × ℝ) :
    ∫ x in unitSq z, ‖f x‖ ^ 4 ≤ 4 * (∫ x in unitSq z, ‖f x‖ ^ 2) *
      ((∫ x in unitSq z, ‖f x‖ ^ 2) + ∫ x in unitSq z, (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)) := by
  obtain ⟨φ, hφ, hae, t0, t1, t2⟩ := sharp_approx h
  have tm := sharp_tendsto_sq (fun n => sharp_memLp (hφ n) 2) h.1 t0 (unitSq z)
  have tk := sharp_tendsto_kin (fun n => sharp_memLp_pd (hφ n) (1, 0) 2) h.2.1 t1
    (fun n => sharp_memLp_pd (hφ n) (0, 1) 2) h.2.2.1 t2 (unitSq z)
  exact (sharp_fatou (μ := volume.restrict (unitSq z)) (g := fun n x => ‖φ n x‖ ^ 4)
    (h := fun x => ‖f x‖ ^ 4)
    (fun n => ((sharp_memLp (hφ n) (4 : ℕ)).integrable_norm_pow four_ne_zero).restrict)
    (fun _ _ => by positivity) (h.1.aestronglyMeasurable.restrict.norm.pow 4)
    (fun _ => by positivity) ((ae_restrict_of_ae hae).mono fun x hx => hx.norm.pow 4)
    (fun n => sharp_local_test (hφ n) z) ((tm.const_mul 4).mul (tm.add tk))).2

/-! ### The lower bound for the action -/

/-- The quotient (5.3) [pt:action] at `h = 0` is at least `2τ/κ_GN`. -/
theorem action_ge {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (hm : cMass f = 1) {τ : ℝ}
    (hτ : 0 < τ) : 2 * τ / gnConst ≤ cAction τ f f₁ f₂ := by
  obtain ⟨h4, hle⟩ := gn_memH h
  rw [hm, one_mul] at hle
  have hF0 : 0 ≤ cQuart f := integral_nonneg fun _ => by positivity
  -- a vanishing quartic integral would force `f = 0`, against the normalization
  have hF : 0 < cQuart f := by
    refine hF0.lt_of_ne fun h0 => ?_
    have hi : Integrable (fun x => ‖f x‖ ^ 4) :=
      MemLp.integrable_norm_pow (p := 4) (by exact_mod_cast h4) four_ne_zero
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hi).1 h0.symm
    have : cMass f = 0 := integral_eq_zero_of_ae (hz.mono fun x hx => by
      have : ‖f x‖ = 0 := (pow_eq_zero_iff four_ne_zero).1 hx
      simp [this])
    rw [hm] at this
    exact one_ne_zero this
  have hκ := gnConst_pos
  unfold cAction
  rw [div_le_div_iff₀ hκ (by positivity)]
  nlinarith [mul_nonneg hκ.le (sq_nonneg (τ - cKin f₁ f₂)), mul_le_mul_of_nonneg_left hle hτ.le]

end

/-! ### The bound in `L⁶` -/

/-- A `C¹` function of compact support on the line satisfies `|g(x)|³ ≤ (3/2)∫ g²|g'|`: the
average of the two half line representations of `g³`. -/
private lemma sharp_line_cube {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') (hc : HasCompactSupport g) (x : ℝ) :
    |g x| ^ 3 ≤ 3 / 2 * ∫ s, g s ^ 2 * |g' s| := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hd : ∀ s, HasDerivAt (fun s => g s ^ 3) (3 * (g s ^ 2 * g' s)) s := fun s => by
    have h := (hg s).pow 3
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, mul_assoc] at h
    exact h
  have hderiv : deriv (fun s => g s ^ 3) = fun s => 3 * (g s ^ 2 * g' s) :=
    funext fun s => (hd s).deriv
  have hcont : Continuous fun s => 3 * (g s ^ 2 * g' s) :=
    continuous_const.mul ((hgc.pow 2).mul hg')
  have hC1 : ContDiff ℝ 1 fun s => g s ^ 3 := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [hderiv]
    exact hcont
  have hsupp : HasCompactSupport fun s => g s ^ 3 :=
    hc.comp_left (g := fun t : ℝ => t ^ 3) (zero_pow three_ne_zero)
  have hIic := hsupp.integral_Iic_deriv_eq hC1 x
  have hIoi := hsupp.integral_Ioi_deriv_eq hC1 x
  simp only [hderiv] at hIic hIoi
  have hcs : HasCompactSupport fun s => g s ^ 2 * g' s :=
    (hc.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)).mul_right
  have hint : Integrable fun s => 3 * (g s ^ 2 * g' s) :=
    hcont.integrable_of_hasCompactSupport hcs.mul_left
  have habs : Integrable fun s => |3 * (g s ^ 2 * g' s)| := hint.abs
  have h1 : |g x ^ 3| ≤ ∫ s in Set.Iic x, |3 * (g s ^ 2 * g' s)| := by
    rw [← hIic]
    exact abs_integral_le_integral_abs
  have h2 : |g x ^ 3| ≤ ∫ s in Set.Ioi x, |3 * (g s ^ 2 * g' s)| := by
    rw [← abs_neg, ← hIoi]
    exact abs_integral_le_integral_abs
  have h3 := intervalIntegral.integral_Iic_add_Ioi (b := x) habs.integrableOn habs.integrableOn
  have h4 : ∫ s, |3 * (g s ^ 2 * g' s)| = 3 * ∫ s, g s ^ 2 * |g' s| := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (g s)), Nat.abs_ofNat]
  rw [abs_pow] at h1 h2
  linarith

/-- The bound `‖φ‖₆⁶ ≤ (9/8)‖φ‖₄⁴‖∇φ‖₂²` for real test functions, for the `L⁶` bounds of
Lemma 14 [pt:compact]. -/
private lemma sharp_sextic_test {φ : ℝ × ℝ → ℝ} (h : IsTest φ) :
    ∫ p, φ p ^ 6 ≤ 9 / 8 * (cQuart φ * cKin (pd (1, 0) φ) (pd (0, 1) φ)) := by
  have hφ : Continuous φ := h.1.continuous
  have hd : Differentiable ℝ φ := h.1.differentiable (by simp)
  have h1 : Continuous (pd (1, 0) φ) := sharp_continuous_pd h _
  have h2 : Continuous (pd (0, 1) φ) := sharp_continuous_pd h _
  have c1 : HasCompactSupport (pd (1, 0) φ) := sharp_compact_pd h _
  have c2 : HasCompactSupport (pd (0, 1) φ) := sharp_compact_pd h _
  have csq : HasCompactSupport fun p => φ p ^ 2 :=
    h.2.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  have msq : MemLp (fun p => φ p ^ 2) 2 := (hφ.pow 2).memLp_of_hasCompactSupport csq
  have md : ∀ e : ℝ × ℝ, MemLp (fun p => |pd e φ p|) 2 := fun e => by
    simpa only [Real.norm_eq_abs] using (sharp_memLp_pd h e 2).norm
  have iP : Integrable (fun p => φ p ^ 2 * |pd (1, 0) φ p|) (volume.prod volume) :=
    msq.integrable_mul (md _)
  have iQ : Integrable (fun p => φ p ^ 2 * |pd (0, 1) φ p|) (volume.prod volume) :=
    msq.integrable_mul (md _)
  set A : ℝ → ℝ := fun y => ∫ s, φ (s, y) ^ 2 * |pd (1, 0) φ (s, y)| with hA
  set B : ℝ → ℝ := fun x => ∫ t, φ (x, t) ^ 2 * |pd (0, 1) φ (x, t)| with hB
  have hAφ : ∀ x y, |φ (x, y)| ^ 3 ≤ 3 / 2 * A y := by
    intro x y
    refine sharp_line_cube (g := fun s => φ (s, y)) (g' := fun s => pd (1, 0) φ (s, y))
      (fun s => (hd (s, y)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y)))
      (h1.comp (continuous_id.prodMk continuous_const)) ?_ x
    refine HasCompactSupport.intro (h.2.isCompact.image continuous_fst) fun s hs => ?_
    exact image_eq_zero_of_notMem_tsupport fun hm => hs ⟨(s, y), hm, rfl⟩
  have hBφ : ∀ x y, |φ (x, y)| ^ 3 ≤ 3 / 2 * B x := by
    intro x y
    refine sharp_line_cube (g := fun t => φ (x, t)) (g' := fun t => pd (0, 1) φ (x, t))
      (fun t => (hd (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
      (h2.comp (continuous_const.prodMk continuous_id)) ?_ y
    refine HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun t ht => ?_
    exact image_eq_zero_of_notMem_tsupport fun hm => ht ⟨(x, t), hm, rfl⟩
  have intA : ∫ y, A y = ∫ p, φ p ^ 2 * |pd (1, 0) φ p| := (integral_prod_symm _ iP).symm
  have intB : ∫ x, B x = ∫ p, φ p ^ 2 * |pd (0, 1) φ p| := (integral_prod _ iQ).symm
  have i6 : Integrable fun p => φ p ^ 6 := sharp_integrable_pow hφ h.2 (by norm_num)
  have iBA : Integrable (fun p : ℝ × ℝ => B p.1 * A p.2) (volume.prod volume) :=
    Integrable.mul_prod iQ.integral_prod_left iP.integral_prod_right
  have hS : ∫ p, φ p ^ 6 ≤ 9 / 4 * ((∫ p, φ p ^ 2 * |pd (0, 1) φ p|) *
      ∫ p, φ p ^ 2 * |pd (1, 0) φ p|) := by
    rw [← intA, ← intB, ← integral_prod_mul B A, ← integral_const_mul]
    refine integral_mono i6 (iBA.const_mul _) fun p => ?_
    have e : φ p ^ 6 = |φ p| ^ 3 * |φ p| ^ 3 := by
      rw [← pow_add, (by decide : Even (3 + 3)).pow_abs]
    have hb : |φ p| ^ 3 ≤ 3 / 2 * B p.1 := hBφ p.1 p.2
    have ha : |φ p| ^ 3 ≤ 3 / 2 * A p.2 := hAφ p.1 p.2
    have h0 : 0 ≤ |φ p| ^ 3 := by positivity
    dsimp only
    rw [e]
    exact (mul_le_mul hb ha h0 (h0.trans hb)).trans_eq (by ring)
  have hP := sharp_cauchy msq (md (1, 0))
  have hQ := sharp_cauchy msq (md (0, 1))
  have e4 : (∫ p, (φ p ^ 2) ^ 2) = cQuart φ := by
    simp only [cQuart, Real.norm_eq_abs, (by decide : Even 4).pow_abs, ← pow_mul]
  simp only [sq_abs (pd (1, 0) φ _)] at hP
  simp only [sq_abs (pd (0, 1) φ _)] at hQ
  rw [e4] at hP hQ
  have iG1 : Integrable fun p => pd (1, 0) φ p ^ 2 := sharp_integrable_pow h1 c1 two_ne_zero
  have iG2 : Integrable fun p => pd (0, 1) φ p ^ 2 := sharp_integrable_pow h2 c2 two_ne_zero
  have eK : cKin (pd (1, 0) φ) (pd (0, 1) φ)
      = (∫ p, pd (1, 0) φ p ^ 2) + ∫ p, pd (0, 1) φ p ^ 2 := by
    rw [← integral_add iG1 iG2]
    simp [cKin]
  rw [eK]
  have hF0 : 0 ≤ cQuart φ := integral_nonneg fun _ => by positivity
  have hG1 : 0 ≤ ∫ p, pd (1, 0) φ p ^ 2 := integral_nonneg fun _ => by positivity
  have hG2 : 0 ≤ ∫ p, pd (0, 1) φ p ^ 2 := integral_nonneg fun _ => by positivity
  have hP0 : 0 ≤ ∫ p, φ p ^ 2 * |pd (1, 0) φ p| := integral_nonneg fun _ => by positivity
  have hQ0 : 0 ≤ ∫ p, φ p ^ 2 * |pd (0, 1) φ p| := integral_nonneg fun _ => by positivity
  generalize (∫ p, pd (1, 0) φ p ^ 2) = G1 at *
  generalize (∫ p, pd (0, 1) φ p ^ 2) = G2 at *
  generalize (∫ p, φ p ^ 2 * |pd (1, 0) φ p|) = P at *
  generalize (∫ p, φ p ^ 2 * |pd (0, 1) φ p|) = Q at *
  have hPQ : Q * P ≤ cQuart φ * ((G1 + G2) / 2) := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg hQ0 hP0) (by positivity) two_ne_zero).1 ?_
    calc (Q * P) ^ 2 = Q ^ 2 * P ^ 2 := by ring
      _ ≤ (cQuart φ * G2) * (cQuart φ * G1) :=
          mul_le_mul hQ hP (sq_nonneg _) (by positivity)
      _ = cQuart φ ^ 2 * (G1 * G2) := by ring
      _ ≤ cQuart φ ^ 2 * (((G1 + G2) / 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [sq_nonneg (G1 - G2)]
      _ = (cQuart φ * ((G1 + G2) / 2)) ^ 2 := by ring
  linarith

/-- An element of `H¹` is in `L⁶`, with an explicit bound. -/
theorem sextic_memH {f f₁ f₂ : ℝ × ℝ → ℝ} (h : MemH f f₁ f₂) :
    MemLp f 6 ∧ ∫ x, f x ^ 6 ≤ 9 / 8 * (cQuart f * cKin f₁ f₂) := by
  obtain ⟨φ, hφ, hae, t0, t1, t2⟩ := sharp_approx h
  have tk := sharp_tendsto_kin (fun n => sharp_memLp_pd (hφ n) (1, 0) 2) h.2.1 t1
    (fun n => sharp_memLp_pd (hφ n) (0, 1) 2) h.2.2.1 t2 Set.univ
  simp only [Measure.restrict_univ] at tk
  -- the differences from `f` are in `H¹`, and their quartic integrals tend to zero
  have hsub : ∀ n, MemH (φ n - f) (pd (1, 0) (φ n) - f₁) (pd (0, 1) (φ n) - f₂) := fun n => by
    have := memH_add_smul (sharp_memH_of_isTest (hφ n)) h (-1 : ℝ)
    simpa only [neg_one_smul, ← sub_eq_add_neg] using this
  have hz : ∀ w : ℕ → ℝ × ℝ → ℝ, (∀ n, MemLp (w n) 2) →
      Tendsto (fun n => eLpNorm (w n) 2) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (w n - 0) 2) atTop (𝓝 0) := fun w _ t => by
    simpa only [sub_zero] using t
  have zm := sharp_tendsto_sq (fun n => (hsub n).1) MemLp.zero
    (hz _ (fun n => (hsub n).1) t0) Set.univ
  have zk := sharp_tendsto_kin (fun n => (hsub n).2.1) MemLp.zero
    (hz _ (fun n => (hsub n).2.1) t1) (fun n => (hsub n).2.2.1) MemLp.zero
    (hz _ (fun n => (hsub n).2.2.1) t2) Set.univ
  simp only [Measure.restrict_univ, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, integral_zero] at zm zk
  have hF0 : Tendsto (fun n => cQuart (φ n - f)) atTop (𝓝 0) := by
    have t := (zm.mul zk).const_mul gnConst
    rw [mul_zero, mul_zero] at t
    exact squeeze_zero (fun _ => integral_nonneg fun _ => by positivity)
      (fun n => (gn_memH (hsub n)).2) t
  have h4 : Tendsto (fun n => eLpNorm (φ n - f) 4) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal (hF0.rpow_const (p := (4 : ℝ)⁻¹) (Or.inr (by norm_num)))
    rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at t
    refine t.congr fun n => ?_
    rw [(gn_memH (hsub n)).1.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, cQuart]
  have tF : Tendsto (fun n => cQuart (φ n)) atTop (𝓝 (cQuart f)) :=
    sharp_tendsto_pow (k := 4) four_ne_zero (fun n => sharp_memLp (hφ n) _)
      (by exact_mod_cast (gn_memH h).1) (by exact_mod_cast h4)
  have e6 : ∀ a : ℝ, ‖a‖ ^ 6 = a ^ 6 := fun a => by
    rw [Real.norm_eq_abs, (by decide : Even 6).pow_abs]
  have hF := sharp_fatou (μ := volume) (g := fun n x => φ n x ^ 6) (h := fun x => f x ^ 6)
    (c := fun n => 9 / 8 * (cQuart (φ n) * cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))))
    (C := 9 / 8 * (cQuart f * cKin f₁ f₂))
    (fun n => sharp_integrable_pow (hφ n).1.continuous (hφ n).2 (by norm_num))
    (fun _ _ => (by decide : Even 6).pow_nonneg _) (h.1.aestronglyMeasurable.pow 6)
    (fun _ => (by decide : Even 6).pow_nonneg _) (hae.mono fun x hx => hx.pow 6)
    (fun n => sharp_sextic_test (hφ n)) ((tF.mul tk).const_mul (9 / 8))
  refine ⟨?_, hF.2⟩
  refine (integrable_norm_rpow_iff h.1.aestronglyMeasurable (p := 6) (by norm_num)
    ENNReal.ofNat_ne_top).1 ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, e6] using hF.1

end AndersonEdge
