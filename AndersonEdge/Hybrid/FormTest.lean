module

public import AndersonEdge.Hybrid.FreeWidth
public import AndersonEdge.Lift.Residual
public import AndersonEdge.Lift.Scale
public import AndersonEdge.Lower.Levels
public import AndersonEdge.Restart.FormSum

/-!
# The rectangle test of the potential

§33.5 [sub:hybrid-5]: the form estimate (22.2) [eq:G28] at the order `u⁴` on one event for the
rectangles of all sides, the marked diagonal on the same rectangles, and the sum over cutoffs in the
norm `‖·‖_τ`, at the sides `u^{−12}` and `e^{−L}`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-- The potential form estimate (22.2) [eq:G28] at the order `q = u⁴` with the constant `C`,
§33.5 [sub:hybrid-5]: the form norm on every rectangle of scaled side `r₀` is at most
`C√(u⁵)r₀`. -/
def HybridForm {l : ℕ} [NeZero l] (C u h : ℝ) (X : Site l → ℝ) : Prop :=
  LocalGood h (C * Real.sqrt (u ^ 4 * u)) 0 (C * (u ^ 4 * u)) X

/-- The potentials with the bounds (22.2) [eq:G28] and (22.3) [eq:G29] form a closed set: each
bound is an inequality between continuous functions of the potential. -/
private lemma formTest_closed {l : ℕ} [NeZero l] (h a δ K : ℝ) :
    IsClosed {Z : Site l → ℝ | LocalGood h a δ K Z} := by
  have e : {Z : Site l → ℝ | LocalGood h a δ K Z} =
      {Z | ∀ (x : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l →
        FormOn h (latBox x m₁ m₂) Z (a * (h * max (m₁ : ℝ) m₂ + δ))} ∩
        {Z | PotForm (K * h ^ 2) Z} := by
    ext Z
    exact ⟨fun H => ⟨H.box, H.full⟩, fun H => ⟨H.1, H.2⟩⟩
  rw [e]
  refine IsClosed.inter ?_ ?_
  · simp only [FormOn, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun m₁ => isClosed_iInter fun m₂ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun f => isClosed_iInter fun g => ?_
    exact isClosed_le (by fun_prop) continuous_const
  · simp only [PotForm, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const

/-- One event of the endpoint potential at `s_w` for the rectangles of all sides, §33.5
[sub:hybrid-5]: it is measurable and fails with probability at most `e^{−aT}` for every rate `a`,
since the order is `u⁴` and `T ≤ u`. -/
theorem hybrid_event : ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 0 < a → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (u T h E : ℝ), u₀ ≤ u → 0 ≤ T → T ≤ u → RestartScale l u h E →
    Real.log l ≤ 13 * u →
      MeasurableSet {X : Site l → ℝ | HybridForm C u h X} ∧
      fieldLaw (fun _ : Site l => warmVar u h) {X | ¬ HybridForm C u h X} ≤
        ENNReal.ofReal (Real.exp (-(a * T))) := by
  obtain ⟨C, hC, H⟩ := localGood_tail 1 13 one_pos (by norm_num)
  refine ⟨C, hC, fun a _ => ⟨max 1 a, le_max_left _ _,
    fun l _ u T h E hu hT hTu hs hl => ⟨(formTest_closed _ _ _ _).measurableSet, ?_⟩⟩⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hau : a ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hh := hs.mesh.1
  have hv0 : 0 ≤ warmVar u h := by
    have : Real.exp (-(60 * Real.log u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu1])
    exact mul_nonneg (by positivity) (by linarith)
  have hv1 : warmVar u h ≤ 1 * h ^ 2 / u := by
    rw [one_mul]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.exp_pos (-(60 * Real.log u))])
  have h1 := H l u h E 0 (u ^ 4) (fun _ => warmVar u h) hs hl le_rfl (Or.inl rfl) (fun _ => hv0)
    (packVar_native hh hu0 hv0 hv1) (le_self_pow₀ hu1 (by norm_num))
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
  calc a * T ≤ u * u := mul_le_mul hau hTu hT hu0.le
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)

/-- A diagonal with the local second norm `C_*` on a rectangle of scaled side at most `r₀`,
§33.5 [sub:hybrid-5]: its absolute mass is at most `√C_* r₀`, so by the point evaluation (22.1)
[eq:G25] its form norm is at most `C√C_* ur₀`. -/
theorem diag_box_form : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E Cq r₀ : ℝ),
    RestartScale l u h E → 0 ≤ Cq → r₀ ≤ 1 → ∀ q : Site l → ℝ, LocalDiag h Cq q →
    ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ r₀ →
      FormOn h (latBox x m m) q (C * Real.sqrt Cq * u * r₀) := by
  obtain ⟨C, hC, H⟩ := restart_point_le
  refine ⟨C, hC, fun l _ u h E Cq r₀ hs hCq hr q hq x m hm hml hmr f g => ?_⟩
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hCu : 0 ≤ C * u := mul_nonneg hC.le (zero_le_one.trans hs.size)
  have hpt : ∀ (f : Site l → ℂ) (y : Site l),
      ‖f y‖ ≤ Real.sqrt (C * u) * Real.sqrt (Annular.h1Sq h f) := fun f y => by
    rw [← Real.sqrt_mul hCu]
    exact Real.le_sqrt_of_sq_le ((H l h hh hh1 (one_le_two.trans hs.side) f y).2 u E hs)
  have hmass : ∑ y ∈ latBox x m m, |q y| ≤ Real.sqrt Cq * r₀ := by
    have hcard : ((latBox x m m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (latBox x m m).card ≤ m * m := by
        refine Finset.card_image_le.trans_eq ?_
        rw [Finset.card_product, Finset.card_range]
      rw [sq]
      exact_mod_cast this
    have h1 := sq_sum_le_card_mul_sum_sq (s := latBox x m m) (f := fun y => |q y|)
    simp only [sq_abs] at h1
    have h2 : (∑ y ∈ latBox x m m, |q y|) ^ 2 ≤ (Real.sqrt Cq * (h * m)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCq]
      refine h1.trans ((mul_le_mul hcard (hq x m hm hml (hmr.trans hr))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_)
      ring
    have h3 := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).1 h2
    exact h3.trans (mul_le_mul_of_nonneg_left hmr (Real.sqrt_nonneg _))
  set F := Real.sqrt (Annular.h1Sq h f)
  set G := Real.sqrt (Annular.h1Sq h g)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  calc ‖∑ y ∈ latBox x m m, star (f y) * ((q y : ℝ) : ℂ) * g y‖
      ≤ ∑ y ∈ latBox x m m, |q y| * ((Real.sqrt (C * u) * F) * (Real.sqrt (C * u) * G)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          mul_comm ‖f y‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hpt f y) (hpt g y) (norm_nonneg _) (by positivity)) (abs_nonneg _)
    _ = (∑ y ∈ latBox x m m, |q y|) * (C * u * (F * G)) := by
        rw [← Finset.sum_mul]
        linear_combination (∑ y ∈ latBox x m m, |q y|) * (F * G) * Real.mul_self_sqrt hCu
    _ ≤ Real.sqrt Cq * r₀ * (C * u * (F * G)) :=
        mul_le_mul_of_nonneg_right hmass (mul_nonneg hCu (mul_nonneg hF hG))
    _ = C * Real.sqrt Cq * u * r₀ * (F * G) := by ring

/-- `Re⟨f, (4 − A)f⟩` is the sum of the squared bond differences, the gradient term of
(22.3) [eq:G29]. -/
private lemma formTest_energy {l : ℕ} [NeZero l] (f : Site l → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f)).re =
      gridEnergy f := by
  have hmul : ∀ x : Site l, (Anderson2D.hopping l *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  set c : Site l → Site l → ℝ := fun e x => (star (f x) * f (x + e)).re with hc
  have hshift : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) (fun x => ‖f x‖ ^ 2)
  have hback : ∀ e : Site l, ∑ x, (star (f x) * f (x - e)).re = ∑ x, c e x := fun e => by
    rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => (star (f x) * f (x - e)).re)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hc, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq : ∀ e x : Site l, ‖f (x + e) - f x‖ ^ 2 =
      ‖f (x + e)‖ ^ 2 + ‖f x‖ ^ 2 - 2 * c e x := fun e x => by
    simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hE : gridEnergy f = 4 * (∑ x, ‖f x‖ ^ 2) -
      (2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x)) := by
    simp only [gridEnergy, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hshift]
    ring
  have hterm : ∀ x, (star (f x) *
      (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f) x).re =
      4 * ‖f x‖ ^ 2 - (c (1, 0) x + (star (f x) * f (x - (1, 0))).re +
        c (0, 1) x + (star (f x) * f (x - (0, 1))).re) := fun x => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, hmul]
    simp only [hc, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [dotProduct, Complex.re_sum]
  simp only [Pi.star_apply, hterm]
  rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, hback]
  ring

/-- `‖f‖_τ²` of §33.5 [sub:hybrid-5] is nonnegative for `τ ≥ 0`. -/
private lemma formTest_tauSq_nonneg {l : ℕ} [NeZero l] {h τ : ℝ} (hτ : 0 ≤ τ)
    (f : Site l → ℂ) : 0 ≤ tauSq h τ f := by
  have hE : 0 ≤ gridEnergy f := by
    unfold gridEnergy
    positivity
  exact add_nonneg hE (mul_nonneg hτ (by positivity))

/-- The sum over cutoffs of §33.5 [sub:hybrid-5]: if the form of `Z` on every square of scaled side
at most `4r` is at most `κ`, then `|∑Z|f|²| ≤ Cκ(‖∇_hf‖² + r^{−2}‖f‖²)` on the torus. It is (22.3)
[eq:G29] with a free coefficient of the energy. -/
theorem form_torus : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h r κ : ℝ) (Z : Site l → ℝ), 0 < h →
    2 ≤ h * l → 8 * h ≤ r → r ≤ 1 / 8 → 0 ≤ κ →
    (∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 4 * r → FormOn h (latBox x m m) Z κ) →
    ∀ f : Site l → ℂ, |∑ x, Z x * ‖f x‖ ^ 2| ≤ C * κ * tauSq h (r⁻¹ ^ 2) f := by
  obtain ⟨c, C, hc, hC, H⟩ := formSum_potForm_square
  refine ⟨(1 / 4 + C) / c, by positivity, fun l _ h r κ Z hh hl hr hr1 hκ hZ f => ?_⟩
  have hr0 : 0 < r := by linarith
  rcases hκ.eq_or_lt with h0 | h0
  · have hZ0 : ∀ x, Z x = 0 := fun x => by
      have h1 := hZ x 1 le_rfl NeZero.one_le (by rw [Nat.cast_one]; linarith)
        (Pi.single x 1) (Pi.single x 1)
      have hbox : latBox x 1 1 = {x} := by simp [latBox]
      rw [← h0, zero_mul, hbox, Finset.sum_singleton, Pi.single_eq_same, star_one, one_mul,
        mul_one, norm_le_zero_iff] at h1
      exact_mod_cast h1
    simp [hZ0, ← h0]
  have hck : 0 ≤ c / κ := div_nonneg hc.le h0.le
  have hW : PotForm (C * r⁻¹ ^ 2 * h ^ 2) (fun x => c / κ * Z x) := by
    refine H l h r _ hh hl hr hr1 fun x m hm hml hmr f g => ?_
    have e : ∑ y ∈ latBox x m m, star (f y) * ((c / κ * Z y : ℝ) : ℂ) * g y =
        ((c / κ : ℝ) : ℂ) * ∑ y ∈ latBox x m m, star (f y) * ((Z y : ℝ) : ℂ) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hck]
    refine (mul_le_mul_of_nonneg_left (hZ x m hm hml hmr f g) hck).trans_eq ?_
    field_simp
  have h1 := hW f
  have e : ∑ x, c / κ * Z x * ‖f x‖ ^ 2 = c / κ * ∑ x, Z x * ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [formTest_energy, e, abs_mul, abs_of_nonneg hck] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg h0.le hc.le)
  have h3 : κ / c * (c / κ) = 1 := by field_simp
  rw [← mul_assoc, h3, one_mul] at h2
  have hE : 0 ≤ gridEnergy f := by
    unfold gridEnergy
    positivity
  have hM : 0 ≤ r⁻¹ ^ 2 * (h ^ 2 * ∑ x, ‖f x‖ ^ 2) := by positivity
  have h4 : 0 ≤ κ / c * (C * gridEnergy f + 1 / 4 * (r⁻¹ ^ 2 * (h ^ 2 * ∑ x, ‖f x‖ ^ 2))) :=
    mul_nonneg (div_nonneg h0.le hc.le)
      (add_nonneg (mul_nonneg hC.le hE) (mul_nonneg (by norm_num) hM))
  refine h2.trans ((le_add_of_nonneg_right h4).trans_eq ?_)
  unfold tauSq
  ring

/-- The potential minus the marked diagonal in `‖·‖_τ`, §33.5 [sub:hybrid-5]: with rectangles of
side `u^{−12}` its form is at most `u^{−9}` for `τ ≥ u^{139}`, and with rectangles of side `e^{−L}`
it is at most `u³e^{−L}` at `τ = e^{4L}`. The mesh is below an eighth of the side. -/
theorem hybrid_small (Cg Cq : ℝ) (hg : 1 ≤ Cg) (hq : 0 ≤ Cq) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h E : ℝ), u₀ ≤ u → RestartScale l u h E → ∀ X q : Site l → ℝ,
    HybridForm Cg u h X → LocalDiag h Cq q →
      (8 * h ≤ u ^ (-(12 : ℝ)) → ∀ τ : ℝ, u ^ (139 : ℝ) ≤ τ → ∀ f : Site l → ℂ,
        |∑ x, (X x - q x) * ‖f x‖ ^ 2| ≤ u ^ (-(9 : ℝ)) * tauSq h τ f) ∧
      (8 * h ≤ Real.exp (-Lower.listCost u) → ∀ f : Site l → ℂ,
        |∑ x, (X x - q x) * ‖f x‖ ^ 2| ≤ u ^ 3 * Real.exp (-Lower.listCost u) *
          tauSq h (Real.exp (4 * Lower.listCost u)) f) := by
  obtain ⟨Cd, hCd, Hd⟩ := diag_box_form
  obtain ⟨Ct, hCt, Ht⟩ := form_torus
  have hCg : 0 ≤ Cg := zero_le_one.trans hg
  set K : ℝ := 4 * Ct * (Cg + Cd * Real.sqrt Cq) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 2 * Lower.fineExp by
      norm_num [Lower.fineExp])).eventually_ge_atTop (Real.log 8))
  refine ⟨max (max 2 (K ^ 2)) u₁, le_trans one_le_two ((le_max_left _ _).trans (le_max_left _ _)),
    fun l _ u h E hu hs X q hX hqd => ?_⟩
  have hu2 : 2 ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huK : K ^ 2 ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hL : Real.log 8 ≤ Lower.listCost u := hu₁ u ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hh := hs.mesh.1
  -- the bound at a radius `r` between `8h` and `1/8`
  have key : ∀ r : ℝ, 8 * h ≤ r → r ≤ 1 / 8 → ∀ f : Site l → ℂ,
      |∑ x, (X x - q x) * ‖f x‖ ^ 2| ≤ u ^ 3 * r * tauSq h (r⁻¹ ^ 2) f := by
    intro r hr hr8 f
    have hr0 : 0 < r := by linarith
    set κ : ℝ := 4 * r * (Cg * Real.sqrt (u ^ 4 * u) + Cd * Real.sqrt Cq * u) with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hsq : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 4 * r →
        FormOn h (latBox x m m) (fun y => X y - q y) κ := by
      intro x m hm hml hmr f g
      have a := hX.box x m m hm hm hml hml f g
      have b := Hd l u h E Cq (4 * r) hs hq (by linarith) q hqd x m hm hml hmr f g
      have e : ∑ y ∈ latBox x m m, star (f y) * ((X y - q y : ℝ) : ℂ) * g y =
          (∑ y ∈ latBox x m m, star (f y) * ((X y : ℝ) : ℂ) * g y) -
            ∑ y ∈ latBox x m m, star (f y) * ((q y : ℝ) : ℂ) * g y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add a b).trans ?_)
      rw [← add_mul, max_self, add_zero]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have c1 : Cg * Real.sqrt (u ^ 4 * u) * (h * m) ≤ Cg * Real.sqrt (u ^ 4 * u) * (4 * r) :=
        mul_le_mul_of_nonneg_left hmr (by positivity)
      rw [hκ]
      linarith
    refine (Ht l h r κ _ hh hs.side hr hr8 hκ0 hsq f).trans
      (mul_le_mul_of_nonneg_right ?_ (formTest_tauSq_nonneg (sq_nonneg _) f))
    have hsu : K ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq hK0]
      exact Real.sqrt_le_sqrt huK
    have e5 : Real.sqrt (u ^ 4 * u) = u ^ 2 * Real.sqrt u := by
      rw [Real.sqrt_mul (by positivity), show u ^ 4 = (u ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have huu : u ≤ u ^ 2 * Real.sqrt u :=
      calc u = u * 1 := (mul_one u).symm
        _ ≤ u ^ 2 * Real.sqrt u := mul_le_mul (le_self_pow₀ hu1 two_ne_zero)
            (Real.one_le_sqrt.2 hu1) zero_le_one (sq_nonneg u)
    have hmain : Ct * (4 * (Cg * Real.sqrt (u ^ 4 * u) + Cd * Real.sqrt Cq * u)) ≤ u ^ 3 := by
      have h2 : Cd * Real.sqrt Cq * u ≤ Cd * Real.sqrt Cq * (u ^ 2 * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left huu (by positivity)
      calc Ct * (4 * (Cg * Real.sqrt (u ^ 4 * u) + Cd * Real.sqrt Cq * u))
          ≤ Ct * (4 * (Cg * (u ^ 2 * Real.sqrt u) +
              Cd * Real.sqrt Cq * (u ^ 2 * Real.sqrt u))) := by
            rw [e5]
            gcongr
        _ = K * (u ^ 2 * Real.sqrt u) := by
            rw [hK]
            ring
        _ ≤ Real.sqrt u * (u ^ 2 * Real.sqrt u) := mul_le_mul_of_nonneg_right hsu (by positivity)
        _ = u ^ 3 := by linear_combination u ^ 2 * Real.mul_self_sqrt hu0.le
    calc Ct * κ = Ct * (4 * (Cg * Real.sqrt (u ^ 4 * u) + Cd * Real.sqrt Cq * u)) * r := by
          rw [hκ]
          ring
      _ ≤ u ^ 3 * r := mul_le_mul_of_nonneg_right hmain hr0.le
  have mono : ∀ (τ τ' : ℝ), τ ≤ τ' → ∀ f : Site l → ℂ, tauSq h τ f ≤ tauSq h τ' f :=
    fun τ τ' hτ f => add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ (by positivity))
  refine ⟨fun hmesh τ hτ f => ?_, fun hmesh f => ?_⟩
  · have e12 : u ^ (-(12 : ℝ)) = (u ^ 12)⁻¹ := by
      rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
    have e9 : u ^ (-(9 : ℝ)) = (u ^ 9)⁻¹ := by
      rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
    rw [Real.rpow_ofNat] at hτ
    rw [e12] at hmesh
    have h8 : (u ^ 12)⁻¹ ≤ 1 / 8 := by
      rw [one_div]
      refine inv_anti₀ (by norm_num) (le_trans ?_ (pow_le_pow_left₀ zero_le_two hu2 12))
      norm_num
    have h1 := key _ hmesh h8 f
    have er : u ^ 3 * (u ^ 12)⁻¹ = (u ^ 9)⁻¹ := by
      have := hu0.ne'
      field_simp
    have et : ((u ^ 12)⁻¹)⁻¹ ^ 2 ≤ τ := by
      rw [inv_inv, ← pow_mul]
      exact (pow_le_pow_right₀ hu1 (by norm_num)).trans hτ
    rw [er] at h1
    rw [e9]
    exact h1.trans (mul_le_mul_of_nonneg_left (mono _ _ et f) (by positivity))
  · set L := Lower.listCost u
    have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hL
    have h8 : Real.exp (-L) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num)]
      exact Real.exp_le_exp.2 hL
    have et : (Real.exp (-L))⁻¹ ^ 2 ≤ Real.exp (4 * L) := by
      rw [Real.exp_neg, inv_inv, ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    exact (key _ hmesh h8 f).trans (mul_le_mul_of_nonneg_left (mono _ _ et f) (by positivity))

end AndersonEdge
