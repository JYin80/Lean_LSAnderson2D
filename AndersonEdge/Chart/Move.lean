module

public import AndersonEdge.Chart.Flow
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The time change and the maps `Θ_y`, §29.3

The time `τ` of (29.7) [eq:P32], the maps `Θ_y = Φ_τ`, their Gaussian Jacobian (29.8) [eq:P33],
coverage, and the holomorphic inverse.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

variable {ι : Type} [Fintype ι]

/-- The time change (29.7) [eq:P32] from the points of `S'` for `|y| ≤ 1 / (2 q)`: the equation, the
quadratic closeness of `τ` to `y`, and for `Θ_y = Φ_τ` the displacement, the speed in `y`,
injectivity, and coverage of `S`. -/
structure TimeMove (q : ℝ) (S S' : Set (ι → ℝ)) (g : (ι → ℝ) → ℝ) (Φ : ℝ → (ι → ℝ) → ι → ℝ)
    (τ : ℝ → (ι → ℝ) → ℝ) : Prop where
  /-- Joint measurability. -/
  meas : Measurable fun p : ℝ × (ι → ℝ) => τ p.1 p.2
  /-- The equation of (29.7) [eq:P32]. -/
  time_eq : ∀ X ∈ S', ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ → 1 + y * g X ≠ 0 ∧
    ∫ t in (0 : ℝ)..τ y X, pathC (fun s => g (Φ s X)) t ^ 2 = y / (1 + y * g X)
  /-- The time is close to `y`. -/
  time_close : ∀ X ∈ S', ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ → |τ y X - y| ≤ q * y ^ 2
  /-- The displacement. -/
  disp : ∀ X ∈ S', ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ → vlen (Φ (τ y X) X - X) ≤ q * |y|
  /-- The speed in `y`. -/
  speed : ∀ X ∈ S', ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ →
    ∃ w, HasDerivAt (fun y' => Φ (τ y' X) X) w y ∧ vlen w ≤ q
  /-- The maps are one-to-one. -/
  inj : ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ → Set.InjOn (fun X => Φ (τ y X) X) S'
  /-- Every point of `S` is a value. -/
  cover : ∀ X ∈ S, ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ → ∃ X' ∈ S', Φ (τ y X') X' = X

/-- The Gaussian log Jacobian (29.8) [eq:P33] of `Θ_y`. -/
def logJac [DecidableEq ι] (b : (ι → ℝ) → ι → ℝ) (Φ : ℝ → (ι → ℝ) → ι → ℝ) (τ : ℝ → (ι → ℝ) → ℝ)
    (y : ℝ) (X : ι → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..τ y X, gaussDiv b (Φ s X)) + Real.log (1 + fderiv ℝ (τ y) X (b X))

section Proofs

open Metric Set Filter

/-! ### Holomorphic functions on open subsets of a complex normed space -/

section Holomorphic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

private lemma move_cauchy {f : V → W} {c : V} {R C : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball c R)) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ C) :
    ‖fderiv ℂ f c‖ ≤ 2 * C / R :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (fun z hz => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f z) (f c), hb z hz, hb c (mem_ball_self hR)]) hR

/-- The Lipschitz bound from a bound on a larger ball. -/
private lemma move_lip {f : V → W} {c : V} {R C : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball c (2 * R))) (hb : ∀ z ∈ ball c (2 * R), ‖f z‖ ≤ C) {x y : V}
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) : ‖f x - f y‖ ≤ 2 * C / R * ‖x - y‖ := by
  refine (convex_ball c R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (fun z hz => ?_)
    (fun z hz => ?_) hy hx
  · exact hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
  · have hs : ball z R ⊆ ball c (2 * R) := ball_subset_ball' (by rw [mem_ball] at hz; linarith)
    exact move_cauchy hR (hd.mono hs) fun w hw => hb w (hs hw)

/-- The limit of a sequence of holomorphic functions with geometric increments. -/
private lemma move_limit [CompleteSpace W] {O : Set V} (hO : IsOpen O) {f : ℕ → V → W} {C : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) O)
    (hC : ∀ n, ∀ x ∈ O, ‖f (n + 1) x - f n x‖ ≤ C * (1 / 2) ^ n) :
    ∃ g : V → W, DifferentiableOn ℂ g O ∧ (∀ x ∈ O, Tendsto (fun n => f n x) atTop (nhds (g x))) ∧
      ∀ n, ∀ x ∈ O, ‖f n x - g x‖ ≤ 2 * C * (1 / 2) ^ n := by
  have hC' : ∀ x ∈ O, ∀ n, dist (f n x) (f (n + 1) x) ≤ C * (1 / 2) ^ n := fun x hx n => by
    rw [dist_eq_norm, norm_sub_rev]; exact hC n x hx
  choose! g hg using fun x (hx : x ∈ O) =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (hC' x hx))
  refine ⟨g, fun x hx => ?_, hg, fun n x hx => ?_⟩
  swap
  · have := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (hC' x hx) (hg x hx) n
    rw [dist_eq_norm] at this
    refine this.trans_eq (by ring)
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 hO x hx
  have hsub : ∀ y ∈ ball x (r / 2), ball y (r / 2) ⊆ O := fun y hy =>
    (ball_subset_ball' (by rw [mem_ball] at hy; linarith)).trans hxr
  have hdiff : ∀ n, ∀ y ∈ O, DifferentiableAt ℂ (f n) y := fun n y hy =>
    (hf n).differentiableAt (hO.mem_nhds hy)
  have hD : ∀ y ∈ ball x (r / 2), ∀ n, dist (fderiv ℂ (f n) y) (fderiv ℂ (f (n + 1)) y) ≤
      2 * C / (r / 2) * (1 / 2) ^ n := by
    intro y hy n
    have hyO : y ∈ O := hsub y hy (mem_ball_self (by linarith))
    rw [dist_eq_norm, norm_sub_rev, ← fderiv_sub (hdiff _ y hyO) (hdiff _ y hyO)]
    refine (move_cauchy (half_pos hr) ((hf _).sub (hf _) |>.mono (hsub y hy)) fun z hz =>
      hC n z (hsub y hy hz)).trans_eq (by ring)
  choose! g' hg' using fun y (hy : y ∈ ball x (r / 2)) =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (hD y hy))
  have hu : TendstoUniformlyOn (fun n => fderiv ℂ (f n)) g' atTop (ball x (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => 2 * C / (r / 2) * (1 / 2) ^ n / (1 - 1 / 2)) atTop
        (nhds (2 * C / (r / 2) * 0 / (1 - 1 / 2))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).div_const _
    rw [mul_zero, zero_div] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn y hy
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (hD y hy) (hg' y hy) n).trans_lt hn
  have hxx : x ∈ ball x (r / 2) := mem_ball_self (half_pos hr)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hu (fun n y hy =>
    (hdiff n y (hsub y hy (mem_ball_self (by linarith)))).hasFDerivAt) (fun y hy =>
      hg y (hsub y hy (mem_ball_self (by linarith)))) hxx).differentiableAt.differentiableWithinAt

/-- The derivative of a bounded holomorphic function is Lipschitz on a smaller ball. -/
private lemma move_fderiv_lip {f : V → W} {c : V} {ρ C : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ f (ball c (4 * ρ))) (hb : ∀ z ∈ ball c (4 * ρ), ‖f z‖ ≤ C) :
    ∀ z ∈ ball c ρ, ∀ w ∈ ball c ρ,
      ‖fderiv ℂ f z - fderiv ℂ f w‖ ≤ 2 * C / ρ ^ 2 * ‖z - w‖ := by
  intro z hz w hw
  have h42 : 4 * ρ = 2 * (2 * ρ) := by ring
  rw [h42] at hd hb
  have hsz : ∀ v ∈ ball c ρ, ∀ x ∈ ball (0 : V) ρ, x + v ∈ ball c (2 * ρ) := by
    intro v hv x hx
    rw [mem_ball_iff_norm] at hv ⊢
    rw [mem_ball_zero_iff] at hx
    calc ‖x + v - c‖ = ‖x + (v - c)‖ := by rw [add_sub_assoc]
      _ ≤ ‖x‖ + ‖v - c‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  have hF : ∀ v ∈ ball c ρ, ∀ x ∈ ball (0 : V) ρ, HasFDerivAt (fun x => f (x + v))
      (fderiv ℂ f (x + v)) x := fun v hv x hx =>
    ((hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith)
      (hsz v hv x hx)))).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const v)).congr_fderiv (ContinuousLinearMap.comp_id _)
  have h0 : (0 : V) ∈ ball (0 : V) ρ := mem_ball_self hρ
  have h2 := move_cauchy (f := fun x => f (x + z) - f (x + w)) (c := 0)
    (C := 2 * C / (2 * ρ) * ‖z - w‖) hρ
    (fun x hx => ((hF z hz x hx).sub (hF w hw x hx)).differentiableAt.differentiableWithinAt)
    fun x hx => by
      have := move_lip (by linarith) hd hb (hsz z hz x hx) (hsz w hw x hx)
      simpa using this
  have h3 := ((hF z hz 0 h0).sub (hF w hw 0 h0)).fderiv
  rw [zero_add, zero_add] at h3
  rw [← h3]
  refine h2.trans_eq ?_
  field_simp

private lemma move_fderiv_cont {O : Set V} (hO : IsOpen O) {f : V → W} {C : ℝ}
    (hf : DifferentiableOn ℂ f O) (hC : ∀ x ∈ O, ‖f x‖ ≤ C) : ContinuousOn (fderiv ℂ f) O := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 hO x hx
  have e : 4 * (r / 4) = r := by ring
  have h1 := move_fderiv_lip (f := f) (c := x) (ρ := r / 4) (C := C) (by linarith)
    (hf.mono (by rwa [e])) fun z hz => hC z (hxr (by rwa [e] at hz))
  have h2 : ContinuousOn (fderiv ℂ f) (ball x (r / 4)) :=
    (LipschitzOnWith.of_dist_le_mul (K := (2 * C / (r / 4) ^ 2).toNNReal) fun a ha b hb => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (h1 a ha b hb).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
        (norm_nonneg _))).continuousOn
  exact (h2.continuousAt (ball_mem_nhds x (by linarith))).continuousWithinAt

/-- The derivative of a bounded holomorphic function depends holomorphically on the point and the
direction. -/
private lemma move_fderiv [CompleteSpace W] {O : Set V} (hO : IsOpen O) {f : V → W} {C : ℝ}
    (hf : DifferentiableOn ℂ f O) (hC : ∀ x ∈ O, ‖f x‖ ≤ C) :
    DifferentiableOn ℂ (fun p : V × V => fderiv ℂ f p.1 p.2) (O ×ˢ univ) := by
  rintro ⟨x, v⟩ ⟨hx, -⟩
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 hO x hx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  set ρ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have e : 4 * ρ = r := by rw [hρ]; ring
  have hlip := move_fderiv_lip (f := f) (c := x) (ρ := ρ) (C := C) hρ0
    (hf.mono (by rwa [e])) fun z hz => hC z (hxr (by rwa [e] at hz))
  have hsub : ball x ρ ⊆ O := (ball_subset_ball (by linarith)).trans hxr
  -- the second order remainder
  have hrem : ∀ y ∈ ball x ρ, ∀ y' ∈ ball x ρ,
      ‖f y' - f y - fderiv ℂ f y (y' - y)‖ ≤ 2 * C / ρ ^ 2 * ‖y' - y‖ * ‖y' - y‖ := by
    intro y hy y' hy'
    have hs := (convex_ball x ρ).segment_subset hy hy'
    refine (convex_segment y y').norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℂ)
      (f' := fderiv ℂ f) (fun z hz => ((hf.differentiableAt
        (hO.mem_nhds (hsub (hs hz)))).hasFDerivAt.hasFDerivWithinAt)) (fun z hz => ?_)
      (left_mem_segment ℝ y y') (right_mem_segment ℝ y y')
    refine (hlip z (hs hz) y hy).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) (by positivity)
  let m := ‖v‖ + 1
  have hm : 0 < m := by positivity
  let s := ρ / (2 * m)
  have hs : 0 < s := by positivity
  let t : ℕ → ℝ := fun n => s * (1 / 2) ^ n
  have ht : ∀ n, 0 < t n := fun n => by positivity
  have hts : ∀ n, t n ≤ s := fun n =>
    mul_le_of_le_one_right hs.le (pow_le_one₀ (by norm_num) (by norm_num))
  let P : Set (V × V) := ball x (ρ / 2) ×ˢ ball 0 m
  have hP : IsOpen P := isOpen_ball.prod isOpen_ball
  have hmem : ∀ n, ∀ p ∈ P, p.1 ∈ ball x ρ ∧ p.1 + (t n : ℂ) • p.2 ∈ ball x ρ ∧
      ‖(t n : ℂ) • p.2‖ ≤ t n * m := by
    rintro n ⟨y, w⟩ ⟨hy, hw⟩
    simp only [mem_ball_zero_iff] at hw
    have h1 : ‖(t n : ℂ) • w‖ ≤ t n * m := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht n).le]
      exact mul_le_mul_of_nonneg_left hw.le (ht n).le
    have h2 : t n * m ≤ ρ / 2 := by
      calc t n * m ≤ s * m := mul_le_mul_of_nonneg_right (hts n) hm.le
        _ = ρ / 2 := by simp only [s]; field_simp
    refine ⟨ball_subset_ball (by linarith) hy, ?_, h1⟩
    simp only [mem_ball_iff_norm] at hy ⊢
    have h3 := norm_add_le (y - x) ((t n : ℂ) • w)
    have h4 : y + (t n : ℂ) • w - x = y - x + (t n : ℂ) • w := by abel
    rw [h4]; linarith
  let F : ℕ → V × V → W := fun n p => (t n : ℂ)⁻¹ • (f (p.1 + (t n : ℂ) • p.2) - f p.1)
  let C' := 2 * C / ρ ^ 2 * m * m * s
  have hC'0 : 0 ≤ C' := by positivity
  have hFD : ∀ n, ∀ p ∈ P, ‖F n p - fderiv ℂ f p.1 p.2‖ ≤ C' * (1 / 2) ^ n := by
    intro n p hp
    obtain ⟨h1, h2, h3⟩ := hmem n p hp
    have htc : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht n).ne'
    have h4 : F n p - fderiv ℂ f p.1 p.2 = (t n : ℂ)⁻¹ • (f (p.1 + (t n : ℂ) • p.2) - f p.1 -
        fderiv ℂ f p.1 (p.1 + (t n : ℂ) • p.2 - p.1)) := by
      rw [add_sub_cancel_left, map_smul, smul_sub _ _ ((t n : ℂ) • _), inv_smul_smul₀ htc]
    have h5 := hrem _ h1 _ h2
    rw [add_sub_cancel_left] at h5
    rw [h4, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht n).le,
      add_sub_cancel_left, inv_mul_le_iff₀ (ht n)]
    refine h5.trans ?_
    calc _ ≤ 2 * C / ρ ^ 2 * (t n * m) * (t n * m) := by gcongr
      _ = _ := by simp only [C', t]; ring
  obtain ⟨g, hg, hgt, -⟩ := move_limit (f := F) (C := 2 * C') hP (fun n p hp => by
    obtain ⟨h1, h2, h3⟩ := hmem n p hp
    have d1 : DifferentiableAt ℂ (fun p : V × V => f (p.1 + (t n : ℂ) • p.2)) p :=
      (hf.differentiableAt (hO.mem_nhds (hsub h2))).comp p
        (by fun_prop : DifferentiableAt ℂ (fun p : V × V => p.1 + (t n : ℂ) • p.2) p)
    have d2 : DifferentiableAt ℂ (fun p : V × V => f p.1) p :=
      (hf.differentiableAt (hO.mem_nhds (hsub h1))).comp p differentiableAt_fst
    exact ((d1.sub d2).const_smul _).differentiableWithinAt) fun n p hp => by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (F (n + 1) p) (fderiv ℂ f p.1 p.2) (F n p)
      have h2 := hFD (n + 1) p hp
      have h3 := hFD n p hp
      rw [norm_sub_rev] at h3
      have h4 : C' * (1 / 2) ^ (n + 1) ≤ C' * (1 / 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) hC'0
      linarith
  have hgD : EqOn (fun p : V × V => fderiv ℂ f p.1 p.2) g P := by
    intro p hp
    refine tendsto_nhds_unique ?_ (hgt p hp)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hFD n p hp) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul C'
  have hxP : ((x, v) : V × V) ∈ P :=
    ⟨mem_ball_self (by linarith), by rw [mem_ball_zero_iff]; simp only [m]; linarith⟩
  exact ((hg.congr hgD).differentiableAt (hP.mem_nhds hxP)).differentiableWithinAt

/-- The integral of a bounded holomorphic function over a real segment in one variable. -/
private lemma move_integral [CompleteSpace W] {Ω : Set (ℂ × V)} (hΩ : IsOpen Ω) {O : Set V}
    (hO : IsOpen O) (hΩO : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, ((u : ℂ), x) ∈ Ω) {H : ℂ × V → W} {C : ℝ}
    (hH : DifferentiableOn ℂ H Ω) (hC : ∀ p ∈ Ω, ‖H p‖ ≤ C) :
    DifferentiableOn ℂ (fun x => ∫ u in (0 : ℝ)..1, H (u, x)) O := by
  intro x hx
  have hmap : MapsTo (fun p : V × ℝ => ((p.2 : ℂ), p.1)) (O ×ˢ Icc (0 : ℝ) 1) Ω :=
    fun p hp => hΩO _ hp.2 _ hp.1
  have hcm : Continuous fun p : V × ℝ => ((p.2 : ℂ), p.1) := by fun_prop
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, HasFDerivAt (fun y => H (u, y))
      ((fderiv ℂ H (u, y)).comp (ContinuousLinearMap.inr ℂ ℂ V)) y := fun u hu y hy =>
    (hH.differentiableAt (hΩ.mem_nhds (hΩO u hu y hy))).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (u : ℂ) y)
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (μ := volume)
    (F := fun (y : V) (u : ℝ) => H (u, y)) (x₀ := x) (hO.mem_nhds hx) (k := Icc (0 : ℝ) 1)
    (s := Ioc (0 : ℝ) 1) isCompact_Icc measurableSet_Ioc (by simp) Ioc_subset_Icc_self
    (hH.continuousOn.comp hcm.continuousOn hmap)
    (fun u hu y hy => (hder u hu y hy).differentiableAt.differentiableWithinAt) (by
      have h1 : ContinuousOn (fun p : V × ℝ => (fderiv ℂ H ((p.2 : ℂ), p.1)).comp
          (ContinuousLinearMap.inr ℂ ℂ V)) (O ×ˢ Icc (0 : ℝ) 1) :=
        ((move_fderiv_cont hΩ hH hC).comp hcm.continuousOn hmap).clm_comp continuousOn_const
      exact h1.congr fun p hp => (hder p.2 hp.2 p.1 hp.1).fderiv)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact h.differentiableAt.differentiableWithinAt

end Holomorphic

/-! ### The flow at complex times and a scalar equation -/

section Solve

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The flow of a holomorphic field at complex times, holomorphic in the time and the start. -/
private lemma move_solve [CompleteSpace V] {U O : Set V} (hO : IsOpen O)
    {F : V → V} {Q ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hQ0 : 0 ≤ Q)
    (hOU : ∀ Z ∈ O, ball Z (2 * ρ) ⊆ U) (hF : DifferentiableOn ℂ F U) (hQ : ∀ x ∈ U, ‖F x‖ ≤ Q)
    (hQT : 2 * Q / ρ * T ≤ 1 / 2) :
    ∃ W : ℂ × V → V, DifferentiableOn ℂ W (ball 0 T ×ˢ O) ∧ ∀ Z ∈ O, W (0, Z) = Z ∧
      ∀ σ ∈ ball (0 : ℂ) T, HasDerivAt (fun s => W (s, Z)) (F (W (σ, Z))) σ ∧
        ‖W (σ, Z) - Z‖ ≤ Q * ‖σ‖ := by
  set D : Set (ℂ × V) := ball 0 T ×ˢ O with hD
  have hDo : IsOpen D := isOpen_ball.prod hO
  have hQT' : Q * T < ρ := by
    have h1 : 2 * Q / ρ * T = 2 * (Q * T) / ρ := by ring
    rw [h1, div_le_iff₀ hρ] at hQT; linarith
  have hbU : ∀ Z ∈ O, ball Z ρ ⊆ U := fun Z hZ => (ball_subset_ball (by linarith)).trans (hOU Z hZ)
  have hscale : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ D, ((u : ℂ) * p.1, p.2) ∈ D := by
    rintro u hu ⟨σ, Z⟩ ⟨hσ, hZ⟩
    refine ⟨?_, hZ⟩
    simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1] at hσ ⊢
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hσ
  let Good : (ℂ × V → V) → Prop := fun f =>
    DifferentiableOn ℂ f D ∧ ∀ p ∈ D, ‖f p - p.2‖ ≤ Q * ‖p.1‖
  have hin : ∀ f, Good f → ∀ p ∈ D, f p ∈ ball p.2 ρ := by
    intro f hf p hp
    rw [mem_ball_iff_norm]
    refine (hf.2 p hp).trans_lt (lt_of_le_of_lt ?_ hQT')
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hp.1).le hQ0
  have hFf : ∀ f, Good f → DifferentiableOn ℂ (fun p => F (f p)) D := fun f hf =>
    hF.comp hf.1 fun p hp => hbU _ hp.2 (hin f hf p hp)
  let G : (ℂ × V → V) → ℂ × V → V := fun f p =>
    p.2 + ∫ u in (0 : ℝ)..1, p.1 • F (f ((u : ℂ) * p.1, p.2))
  have hcont : ∀ f, Good f → ∀ p ∈ D, IntervalIntegrable
      (fun u : ℝ => p.1 • F (f ((u : ℂ) * p.1, p.2))) volume 0 1 := by
    intro f hf p hp
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.smul ((hFf f hf).continuousOn.comp
      (f := fun u : ℝ => ((u : ℂ) * p.1, p.2)) (by fun_prop) fun u hu => hscale u hu p hp)
  have hGood : ∀ f, Good f → Good (G f) := by
    intro f hf
    refine ⟨differentiableOn_snd.add ?_, fun p hp => ?_⟩
    · let Ω : Set (ℂ × ℂ × V) := {r | r.1 * r.2.1 ∈ ball (0 : ℂ) T ∧ r.2.1 ∈ ball (0 : ℂ) T ∧
        r.2.2 ∈ O}
      have hΩ : IsOpen Ω :=
        (isOpen_ball.preimage (by fun_prop : Continuous fun r : ℂ × ℂ × V => r.1 * r.2.1)).inter
          ((isOpen_ball.preimage (by fun_prop : Continuous fun r : ℂ × ℂ × V => r.2.1)).inter
            (hO.preimage (by fun_prop : Continuous fun r : ℂ × ℂ × V => r.2.2)))
      refine move_integral (V := ℂ × V) (H := fun r => r.2.1 • F (f (r.1 * r.2.1, r.2.2))) hΩ hDo
        (C := T * Q) (fun u hu p hp => ⟨(hscale u hu p hp).1, hp.1, hp.2⟩) ?_ ?_
      · refine DifferentiableOn.fun_smul (by fun_prop) ?_
        exact (hFf f hf).comp (f := fun r : ℂ × ℂ × V => (r.1 * r.2.1, r.2.2)) (by fun_prop)
          fun r hr => ⟨hr.1, hr.2.2⟩
      · rintro r ⟨h1, h2, h3⟩
        rw [norm_smul]
        exact mul_le_mul (mem_ball_zero_iff.1 h2).le (hQ _ (hbU _ h3 (hin f hf (_, _) ⟨h1, h3⟩)))
          (norm_nonneg _) hT.le
    · simp only [G, add_sub_cancel_left]
      have h1 : ‖∫ u in (0 : ℝ)..1, p.1 • F (f ((u : ℂ) * p.1, p.2))‖ ≤ Q * ‖p.1‖ * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [uIoc_of_le zero_le_one] at hu
        have h2 := hscale u ⟨hu.1.le, hu.2⟩ p hp
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hQ _ (hbU _ hp.2 (hin f hf _ h2))) (norm_nonneg _)
      simpa using h1
  have hstep : ∀ f, Good f → ∀ f', Good f' → ∀ ε : ℝ, (∀ p ∈ D, ‖f p - f' p‖ ≤ ε) →
      ∀ p ∈ D, ‖G f p - G f' p‖ ≤ 1 / 2 * ε := by
    intro f hf f' hf' ε hε p hp
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε p hp)
    simp only [G, add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_sub (hcont f hf p hp) (hcont f' hf' p hp)]
    have h1 : ‖∫ u in (0 : ℝ)..1, (p.1 • F (f ((u : ℂ) * p.1, p.2)) -
        p.1 • F (f' ((u : ℂ) * p.1, p.2)))‖ ≤ 1 / 2 * ε * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have h2 := hscale u ⟨hu.1.le, hu.2⟩ p hp
      have h3 := move_lip hρ (hF.mono (hOU _ hp.2)) (fun z hz => hQ z (hOU _ hp.2 hz))
        (hin f hf ((u : ℂ) * p.1, p.2) h2) (hin f' hf' ((u : ℂ) * p.1, p.2) h2)
      rw [← smul_sub, norm_smul]
      have h4 : 0 ≤ 2 * Q / ρ := by positivity
      calc _ ≤ T * (2 * Q / ρ * ε) := by
            refine mul_le_mul (mem_ball_zero_iff.1 hp.1).le
              (h3.trans (mul_le_mul_of_nonneg_left (hε ((u : ℂ) * p.1, p.2) h2) h4))
              (norm_nonneg _) hT.le
        _ = 2 * Q / ρ * T * ε := by ring
        _ ≤ 1 / 2 * ε := mul_le_mul_of_nonneg_right hQT hε0
    simpa using h1
  let w : ℕ → ℂ × V → V := fun n => G^[n] Prod.snd
  have hw1 : ∀ n, w (n + 1) = G (w n) := fun n => Function.iterate_succ_apply' _ _ _
  have hwG : ∀ n, Good (w n) := by
    intro n
    induction n with
    | zero => exact ⟨differentiableOn_snd, fun p _ => by
      rw [show w 0 p = p.2 from rfl, sub_self, norm_zero]; positivity⟩
    | succ n ih => rw [hw1]; exact hGood _ ih
  have hinc : ∀ n, ∀ p ∈ D, ‖w (n + 1) p - w n p‖ ≤ Q * T * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [pow_zero, mul_one]
      exact ((hwG 1).2 p hp).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hp.1).le hQ0)
    | succ n ih =>
      intro p hp
      have h1 := hstep _ (hwG (n + 1)) _ (hwG n) _ ih p hp
      rw [← hw1, ← hw1] at h1
      exact h1.trans_eq (by ring)
  obtain ⟨W, hW, hWt, hWe⟩ := move_limit hDo (fun n => (hwG n).1) hinc
  have hWG : Good W := ⟨hW, fun p hp => by
    refine le_of_tendsto ((hWt p hp).sub_const p.2).norm (Eventually.of_forall fun n => ?_)
    exact (hwG n).2 p hp⟩
  have hfix : ∀ p ∈ D, W p = G W p := by
    intro p hp
    refine tendsto_nhds_unique ((hWt p hp).comp (tendsto_add_atTop_nat 1)) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (g := fun n => 1 / 2 * (2 * (Q * T) * (1 / 2) ^ n)) ?_
    · simp only [Function.comp_apply, hw1]
      exact hstep _ (hwG n) _ hWG _ (hWe n) p hp
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * (Q * T))).const_mul (1 / 2 : ℝ)
  refine ⟨W, hW, fun Z hZ => ⟨?_, fun σ hσ => ⟨?_, hWG.2 (σ, Z) ⟨hσ, hZ⟩⟩⟩⟩
  · have := hWG.2 (0, Z) ⟨mem_ball_self hT, hZ⟩
    simpa [sub_eq_zero] using this
  -- the equation
  have hh : DifferentiableOn ℂ (fun s => F (W (s, Z))) (ball 0 T) :=
    (hFf W hWG).comp (f := fun s : ℂ => (s, Z)) (by fun_prop) fun s hs => ⟨hs, hZ⟩
  obtain ⟨P, hP0, hP⟩ := hh.isExactOn_ball.with_val_at 0 Z
  have hPW : ∀ s ∈ ball (0 : ℂ) T, W (s, Z) = P s := by
    intro s hs
    rw [hfix (s, Z) ⟨hs, hZ⟩]
    have h1 : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => P ((u : ℂ) * s))
        (s • F (W ((u : ℂ) * s, Z))) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have h2 := hP _ (hscale u hu (s, Z) ⟨hs, hZ⟩).1
      have h3 : HasDerivAt (fun u : ℝ => (u : ℂ) * s) s u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const s
      exact h2.scomp u h3
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont W hWG (s, Z) ⟨hs, hZ⟩)
    simp only [G, h2, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hP0]
    abel
  exact (hP σ hσ).congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds hσ] with s hs using hPW s hs)

/-- A scalar fixed point equation with a small nonlinear part and a holomorphic parameter. -/
private lemma move_scalar {O : Set V} (hO : IsOpen O) {u : ℂ × V → ℂ} {y : V → ℂ} {q K : ℝ}
    (hq : 0 < q) (hK : 0 ≤ K) (hKq : 100 * K ≤ q)
    (hu : DifferentiableOn ℂ u (ball 0 (4 * q⁻¹) ×ˢ O)) (hy : ∀ p ∈ O, ‖y p‖ < 3 / 4 * q⁻¹)
    (hb : ∀ σ ∈ ball (0 : ℂ) (4 * q⁻¹), ∀ p ∈ O, ‖u (σ, p) - y p‖ ≤ K * (‖σ‖ ^ 2 + ‖y p‖ ^ 2)) :
    ∃ T : V → ℂ, DifferentiableOn ℂ T O ∧ ∀ p ∈ O, ‖T p‖ ≤ q⁻¹ ∧ u (T p, p) = T p ∧
      ‖T p - y p‖ ≤ 5 * K * ‖y p‖ ^ 2 ∧ ‖T p‖ ≤ 2 * ‖y p‖ ∧
      (∀ σ : ℂ, ‖σ‖ ≤ q⁻¹ → u (σ, p) = σ → σ = T p) ∧
      Tendsto (fun n => (fun σ => u (σ, p))^[n] 0) atTop (nhds (T p)) ∧
      ∀ n, ‖(fun σ => u (σ, p))^[n] 0‖ ≤ q⁻¹ := by
  set s := q⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hq
  have hKs : 100 * (K * s) ≤ 1 := by
    rw [hs, ← mul_assoc, ← div_eq_mul_inv, div_le_one hq]; exact hKq
  have hKs0 : 0 ≤ K * s := by positivity
  have hmap : ∀ p ∈ O, ∀ σ : ℂ, ‖σ‖ ≤ s → ‖u (σ, p)‖ ≤ s := by
    intro p hp σ hσ
    have h1 := hb σ (mem_ball_zero_iff.2 (by linarith)) p hp
    have h2 := hy p hp
    have h3 := norm_le_norm_add_norm_sub' (u (σ, p)) (y p)
    have h4 : ‖σ‖ ^ 2 + ‖y p‖ ^ 2 ≤ 2 * s ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hσ 2
      have := pow_le_pow_left₀ (norm_nonneg _) (h2.le.trans (by linarith : 3 / 4 * s ≤ s)) 2
      linarith
    have h5 : K * (‖σ‖ ^ 2 + ‖y p‖ ^ 2) ≤ 2 * (K * s) * s :=
      (mul_le_mul_of_nonneg_left h4 hK).trans_eq (by ring)
    nlinarith
  have hlip : ∀ p ∈ O, ∀ σ : ℂ, ‖σ‖ ≤ s → ∀ σ' : ℂ, ‖σ'‖ ≤ s →
      ‖u (σ, p) - u (σ', p)‖ ≤ 1 / 2 * ‖σ - σ'‖ := by
    intro p hp σ hσ σ' hσ'
    have h1 := move_lip (f := fun σ => u (σ, p) - y p) (c := 0) (R := 2 * s) (C := 17 * (K * s) * s)
      (by positivity) (by
        refine DifferentiableOn.sub_const (hu.comp (f := fun σ : ℂ => (σ, p)) (by fun_prop)
          fun σ hσ => ⟨?_, hp⟩) _
        exact ball_subset_ball (by linarith) hσ) (fun σ hσ => by
          rw [mem_ball_zero_iff] at hσ
          refine (hb σ (mem_ball_zero_iff.2 (by linarith)) p hp).trans ?_
          have h2 := hy p hp
          have h4 : ‖σ‖ ^ 2 + ‖y p‖ ^ 2 ≤ 17 * s ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hσ.le 2
            have := pow_le_pow_left₀ (norm_nonneg _) (h2.le.trans (by linarith : 3 / 4 * s ≤ s)) 2
            linarith
          exact (mul_le_mul_of_nonneg_left h4 hK).trans_eq (by ring))
      (x := σ) (y := σ') (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith))
    rw [sub_sub_sub_cancel_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let t : ℕ → V → ℂ := fun n p => (fun σ => u (σ, p))^[n] 0
  have ht1 : ∀ n p, t (n + 1) p = u (t n p, p) := fun n p => Function.iterate_succ_apply' _ _ _
  have htb : ∀ n, ∀ p ∈ O, ‖t n p‖ ≤ s := by
    intro n
    induction n with
    | zero => intro p _; simp [t, hs0.le]
    | succ n ih => intro p hp; rw [ht1]; exact hmap p hp _ (ih p hp)
  have htd : ∀ n, DifferentiableOn ℂ (t n) O := by
    intro n
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have e : t (n + 1) = fun p => u (t n p, p) := funext (ht1 n)
      rw [e]
      exact hu.comp (f := fun p => (t n p, p)) (ih.prodMk differentiableOn_id) fun p hp =>
        ⟨mem_ball_zero_iff.2 ((htb n p hp).trans_lt (by linarith)), hp⟩
  have hinc : ∀ n, ∀ p ∈ O, ‖t (n + 1) p - t n p‖ ≤ s * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => intro p hp; simpa [t] using htb 1 p hp
    | succ n ih =>
      intro p hp
      have h1 := hlip p hp _ (htb (n + 1) p hp) _ (htb n p hp)
      rw [← ht1, ← ht1] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (ih p hp) (by norm_num))).trans_eq (by ring)
  obtain ⟨T, hT, hTt, -⟩ := move_limit hO htd hinc
  have hTb : ∀ p ∈ O, ‖T p‖ ≤ s := fun p hp =>
    le_of_tendsto (hTt p hp).norm (Eventually.of_forall fun n => htb n p hp)
  have hfix : ∀ p ∈ O, u (T p, p) = T p := by
    intro p hp
    refine (tendsto_nhds_unique ((hTt p hp).comp (tendsto_add_atTop_nat 1)) ?_).symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (g := fun n => 1 / 2 * ‖t n p - T p‖) ?_
    · simp only [Function.comp_apply, ht1]
      exact hlip p hp _ (htb n p hp) _ (hTb p hp)
    · simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hTt p hp)).const_mul (1 / 2 : ℝ))
  refine ⟨T, hT, fun p hp => ⟨hTb p hp, hfix p hp, ?_⟩⟩
  have h1 := hb (T p) (mem_ball_zero_iff.2 ((hTb p hp).trans_lt (by linarith))) p hp
  rw [hfix p hp] at h1
  have h2 := norm_le_norm_add_norm_sub' (T p) (y p)
  have h3 := hy p hp
  have h4 : ‖T p‖ ≤ 2 * ‖y p‖ := by
    have h5 : K * ‖T p‖ ^ 2 ≤ K * s * ‖T p‖ := by
      calc _ = K * ‖T p‖ * ‖T p‖ := by ring
        _ ≤ K * s * ‖T p‖ := by gcongr; exact hTb p hp
    have h6 : K * ‖y p‖ ^ 2 ≤ K * s * ‖y p‖ := by
      calc _ = K * ‖y p‖ * ‖y p‖ := by ring
        _ ≤ K * s * ‖y p‖ := by gcongr; linarith
    nlinarith [norm_nonneg (T p), norm_nonneg (y p)]
  refine ⟨?_, h4, fun σ hσ h => ?_, hTt p hp, fun n => htb n p hp⟩
  · have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h5 hK
    linarith
  · have h5 := hlip p hp σ hσ (T p) (hTb p hp)
    rw [h, hfix p hp] at h5
    have : ‖σ - T p‖ ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Two solutions of a differential equation on `[0, 1]` with the same start. -/
private lemma move_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    {s : Set E} {K : NNReal} (hf : LipschitzOnWith K f s) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (f (α t)) (Icc 0 1) t ∧ α t ∈ s)
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt β (f (β t)) (Icc 0 1) t ∧ β t ∈ s)
    (h0 : α 0 = β 0) : α 1 = β 1 := by
  have hr : ∀ {γ : ℝ → E}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (f (γ t)) (Icc 0 1) t ∧
      γ t ∈ s) → ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt γ (f (γ t)) (Ici t) t := fun h t ht =>
    ((h t ⟨ht.1, ht.2.le⟩).1.mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => s) (K := K)
    (fun _ _ => hf) (fun t ht => (hα t ht).1.continuousWithinAt) (hr hα)
    (fun t ht => (hα t ⟨ht.1, ht.2.le⟩).2) (fun t ht => (hβ t ht).1.continuousWithinAt) (hr hβ)
    (fun t ht => (hβ t ⟨ht.1, ht.2.le⟩).2) h0 (right_mem_Icc.2 zero_le_one)

end Solve

/-! ### The flow with its weights at complex times -/

section Weights

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The flow `W` of a field `B` at complex times `|σ| < T` from the points of `O`, with the
primitives `A` of `G`, `E` of `exp (-2 A)` and `L` of `l` along the paths: the left side of
(29.7) [eq:P32] and the first term of (29.8) [eq:P33] for complex times and fields. -/
structure Move_Flow (Q T : ℝ) (O : Set V) (B : V → V) (G l : V → ℂ) (W : ℂ × V → V)
    (A E L : ℂ × V → ℂ) : Prop where
  /-- The flow is holomorphic. -/
  hol : DifferentiableOn ℂ W (ball 0 T ×ˢ O)
  /-- The weight integral is holomorphic. -/
  hol_E : DifferentiableOn ℂ E (ball 0 T ×ˢ O)
  /-- The integral of the divergence is holomorphic. -/
  hol_L : DifferentiableOn ℂ L (ball 0 T ×ˢ O)
  /-- The values at time zero. -/
  start : ∀ Z ∈ O, W (0, Z) = Z ∧ A (0, Z) = 0 ∧ E (0, Z) = 0 ∧ L (0, Z) = 0
  /-- The equation of the flow. -/
  der : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, HasDerivAt (fun s => W (s, Z)) (B (W (σ, Z))) σ
  /-- The equation of `A`. -/
  der_A : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, HasDerivAt (fun s => A (s, Z)) (G (W (σ, Z))) σ
  /-- The equation of `E`. -/
  der_E : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T,
    HasDerivAt (fun s => E (s, Z)) (Complex.exp (-2 * A (σ, Z))) σ
  /-- The equation of `L`. -/
  der_L : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, HasDerivAt (fun s => L (s, Z)) (l (W (σ, Z))) σ
  /-- The displacement. -/
  small : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, ‖W (σ, Z) - Z‖ ≤ Q * ‖σ‖
  /-- The weight integral is close to the time. -/
  small_E : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, ‖E (σ, Z) - σ‖ ≤ 4 * Q * ‖σ‖ ^ 2
  /-- The bound of the integral of the divergence. -/
  small_L : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, ‖L (σ, Z)‖ ≤ Q * ‖σ‖

private lemma move_flow [CompleteSpace V] {U O : Set V} (hO : IsOpen O) {B : V → V} {G l : V → ℂ}
    {Q ρ T : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) (hT : 0 < T) (hQ : 2 ≤ Q)
    (hOU : ∀ Z ∈ O, ball Z (2 * ρ) ⊆ U) (hB : DifferentiableOn ℂ B U)
    (hG : DifferentiableOn ℂ G U) (hl : DifferentiableOn ℂ l U) (hBb : ∀ x ∈ U, ‖B x‖ ≤ Q)
    (hGb : ∀ x ∈ U, ‖G x‖ ≤ Q) (hlb : ∀ x ∈ U, ‖l x‖ ≤ Q) (hQT : 2 * Q / ρ * T ≤ 1 / 2) :
    ∃ (W : ℂ × V → V) (A E L : ℂ × V → ℂ), Move_Flow Q T O B G l W A E L := by
  let F : V × ℂ × ℂ × ℂ → V × ℂ × ℂ × ℂ := fun x => (B x.1, G x.1, Complex.exp (-2 * x.2.1), l x.1)
  let U₁ : Set (V × ℂ × ℂ × ℂ) := {x | x.1 ∈ U ∧ x.2.1 ∈ ball (0 : ℂ) (1 / 4)}
  let O₁ : Set (V × ℂ × ℂ × ℂ) := {x | x.1 ∈ O ∧ x.2.1 ∈ ball (0 : ℂ) (1 / 8)}
  have hO₁ : IsOpen O₁ := (hO.preimage continuous_fst).inter
    (isOpen_ball.preimage (continuous_fst.comp continuous_snd))
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : ∀ x ∈ O₁, ball x (2 * ρ) ⊆ U₁ := by
    intro x hx z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hz
    refine ⟨hOU _ hx.1 hz.1, ?_⟩
    have h2 := hx.2
    rw [mem_ball] at h2 ⊢
    have := dist_triangle z.2.1 x.2.1 0
    linarith [hz.2.1]
  have h2 : DifferentiableOn ℂ F U₁ := by
    have hm : MapsTo (fun x : V × ℂ × ℂ × ℂ => x.1) U₁ U := fun x hx => hx.1
    refine (hB.comp differentiableOn_fst hm).prodMk ((hG.comp differentiableOn_fst hm).prodMk
      (DifferentiableOn.prodMk ?_ (hl.comp differentiableOn_fst hm)))
    fun_prop
  have h3 : ∀ x ∈ U₁, ‖F x‖ ≤ Q := by
    intro x hx
    have h4 : ‖Complex.exp (-2 * x.2.1)‖ ≤ Q := by
      have h5 : ‖-2 * x.2.1‖ ≤ 1 / 2 := by
        have := mem_ball_zero_iff.1 hx.2
        rw [norm_mul]; norm_num; linarith
      have h6 := Complex.norm_exp_sub_one_le (h5.trans (by norm_num))
      have h7 := norm_le_norm_add_norm_sub' (Complex.exp (-2 * x.2.1)) 1
      rw [norm_one] at h7
      linarith
    exact norm_prod_le_iff.2 ⟨hBb _ hx.1, norm_prod_le_iff.2 ⟨hGb _ hx.1,
      norm_prod_le_iff.2 ⟨h4, hlb _ hx.1⟩⟩⟩
  obtain ⟨R, hR, hR'⟩ := move_solve hO₁ hρ hT hQ0 h1 h2 h3 hQT
  have hmem : ∀ Z ∈ O, ((Z, 0, 0, 0) : V × ℂ × ℂ × ℂ) ∈ O₁ := fun Z hZ =>
    ⟨hZ, mem_ball_self (by norm_num)⟩
  have hRd : DifferentiableOn ℂ (fun p : ℂ × V => R (p.1, p.2, 0, 0, 0)) (ball 0 T ×ˢ O) :=
    hR.comp (f := fun p : ℂ × V => (p.1, p.2, 0, 0, 0)) (by fun_prop) fun p hp =>
      ⟨hp.1, hmem _ hp.2⟩
  have hder := fun Z hZ σ hσ => ((hR' _ (hmem Z hZ)).2 σ hσ).1
  have hsm := fun Z hZ σ hσ => ((hR' _ (hmem Z hZ)).2 σ hσ).2
  have hsA : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, ‖(R (σ, Z, 0, 0, 0)).2.1‖ ≤ Q * ‖σ‖ := by
    intro Z hZ σ hσ
    have := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (hsm Z hZ σ hσ)).2).1
    simpa using this
  have hdE : ∀ Z ∈ O, ∀ σ ∈ ball (0 : ℂ) T, HasDerivAt (fun s => (R (s, Z, 0, 0, 0)).2.2.1)
      (Complex.exp (-2 * (R (σ, Z, 0, 0, 0)).2.1)) σ := fun Z hZ σ hσ =>
    (hder Z hZ σ hσ).snd.snd.fst
  refine ⟨fun p => (R (p.1, p.2, 0, 0, 0)).1, fun p => (R (p.1, p.2, 0, 0, 0)).2.1,
    fun p => (R (p.1, p.2, 0, 0, 0)).2.2.1, fun p => (R (p.1, p.2, 0, 0, 0)).2.2.2,
    hRd.fst, hRd.snd.snd.fst, hRd.snd.snd.snd, fun Z hZ => ?_,
    fun Z hZ σ hσ => (hder Z hZ σ hσ).fst, fun Z hZ σ hσ => (hder Z hZ σ hσ).snd.fst,
    hdE, fun Z hZ σ hσ => (hder Z hZ σ hσ).snd.snd.snd, fun Z hZ σ hσ => ?_,
    fun Z hZ σ hσ => ?_, fun Z hZ σ hσ => ?_⟩
  · have := (hR' _ (hmem Z hZ)).1
    simp [this]
  · exact (norm_prod_le_iff.1 (hsm Z hZ σ hσ)).1
  · have hsub : closedBall (0 : ℂ) ‖σ‖ ⊆ ball 0 T := closedBall_subset_ball (mem_ball_zero_iff.1 hσ)
    have hQT' : Q * T ≤ 1 / 4 := by
      have h1 : 2 * Q / ρ * T = 2 * (Q * T) / ρ := by ring
      rw [h1, div_le_iff₀ hρ] at hQT; linarith
    have h4 := (convex_closedBall (0 : ℂ) ‖σ‖).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun s => (R (s, Z, 0, 0, 0)).2.2.1 - s) (C := 4 * Q * ‖σ‖)
      (fun s hs => ((hdE Z hZ s (hsub hs)).sub (hasDerivAt_id s)).hasDerivWithinAt)
      (fun s hs => by
        have h5 := hsA Z hZ s (hsub hs)
        rw [mem_closedBall_zero_iff] at hs
        have h6 : Q * ‖s‖ ≤ Q * ‖σ‖ := mul_le_mul_of_nonneg_left hs hQ0
        have h7 : Q * ‖σ‖ ≤ Q * T :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hσ).le hQ0
        have h8 : ‖-2 * (R (s, Z, 0, 0, 0)).2.1‖ ≤ 2 * (Q * ‖σ‖) := by
          rw [norm_mul, norm_neg, Complex.norm_ofNat]; linarith
        refine (Complex.norm_exp_sub_one_le (h8.trans (by linarith))).trans ?_
        linarith)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    have h5 := (hR' _ (hmem Z hZ)).1
    simp only [h5, sub_zero] at h4
    exact h4.trans_eq (by ring)
  · have := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (hsm Z hZ σ hσ)).2).2).2
    simpa using this

/-- The map whose fixed points are the solutions of (29.7) [eq:P32]. -/
def move_stepMap (G : V → ℂ) (E : ℂ × V → ℂ) (r : ℂ × ℂ × V) : ℂ :=
  r.1 - E (r.1, r.2.2) + r.2.1 / (1 + r.2.1 * G r.2.2)

private lemma move_ratio {Q q : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q) (hQq : 400 * Q ≤ q) {y γ : ℂ}
    (hy : ‖y‖ < 3 / 4 * q⁻¹) (hγ : ‖γ‖ ≤ Q) :
    1 + y * γ ≠ 0 ∧ ‖y / (1 + y * γ) - y‖ ≤ 4 * Q * ‖y‖ ^ 2 := by
  have h1 : ‖y * γ‖ ≤ 1 / 2 := by
    rw [norm_mul]
    calc _ ≤ 3 / 4 * q⁻¹ * Q := mul_le_mul hy.le hγ (norm_nonneg _) (by positivity)
      _ = 3 / 4 * (Q / q) := by ring
      _ ≤ 1 / 2 := by
        have : Q / q ≤ 1 / 400 := by rw [div_le_iff₀ hq]; linarith
        linarith
  have h2 : 1 / 2 ≤ ‖1 + y * γ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(y * γ))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h3 : 1 + y * γ ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith
  refine ⟨h3, ?_⟩
  have h4 : y / (1 + y * γ) - y = -(y ^ 2 * γ) / (1 + y * γ) := by field_simp; ring
  rw [h4, norm_div, norm_neg, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
  have h5 : ‖y‖ ^ 2 * ‖γ‖ ≤ ‖y‖ ^ 2 * Q := by gcongr
  have h6 : 4 * Q * ‖y‖ ^ 2 * (1 / 2) ≤ 4 * Q * ‖y‖ ^ 2 * ‖1 + y * γ‖ := by gcongr
  have h7 : 0 ≤ ‖y‖ ^ 2 * Q := by positivity
  linarith

/-- The solutions of (29.7) [eq:P32] at complex fields: `τ` in terms of the start, `τ'` in terms of
the end point of the path. -/
structure Move_Times (Q q : ℝ) (O O' : Set V) (G : V → ℂ) (W : ℂ × V → V)
    (E τ τ' : ℂ × V → ℂ) : Prop where
  /-- The time is holomorphic in `y` and the start. -/
  hol : DifferentiableOn ℂ τ (ball 0 (3 / 4 * q⁻¹) ×ˢ O)
  /-- The time is holomorphic in `y` and the end point. -/
  hol' : DifferentiableOn ℂ τ' (ball 0 (3 / 4 * q⁻¹) ×ˢ O')
  /-- The equation in terms of the start, uniqueness, and the iterates that converge to `τ`. -/
  sol : ∀ p ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O, ‖τ p‖ ≤ q⁻¹ ∧
    E (τ p, p.2) = p.1 / (1 + p.1 * G p.2) ∧
    ‖τ p - p.1‖ ≤ 5 * (4 * Q) * ‖p.1‖ ^ 2 ∧ ‖τ p‖ ≤ 2 * ‖p.1‖ ∧
    (∀ σ : ℂ, ‖σ‖ ≤ q⁻¹ → E (σ, p.2) = p.1 / (1 + p.1 * G p.2) → σ = τ p) ∧
    Tendsto (fun n => (fun σ => move_stepMap G E (σ, p))^[n] 0) atTop (nhds (τ p)) ∧
    ∀ n, ‖(fun σ => move_stepMap G E (σ, p))^[n] 0‖ ≤ q⁻¹
  /-- The equation in terms of the end point, uniqueness, and the iterates that converge to
  `τ'`. -/
  sol' : ∀ p ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O', ‖τ' p‖ ≤ q⁻¹ ∧
    E (τ' p, W (-τ' p, p.2)) = p.1 / (1 + p.1 * G (W (-τ' p, p.2))) ∧ ‖τ' p‖ ≤ 2 * ‖p.1‖ ∧
    (∀ σ : ℂ, ‖σ‖ ≤ q⁻¹ → E (σ, W (-σ, p.2)) = p.1 / (1 + p.1 * G (W (-σ, p.2))) → σ = τ' p) ∧
    Tendsto (fun n => (fun σ => move_stepMap G E (σ, p.1, W (-σ, p.2)))^[n] 0) atTop
      (nhds (τ' p)) ∧
    ∀ n, ‖(fun σ => move_stepMap G E (σ, p.1, W (-σ, p.2)))^[n] 0‖ ≤ q⁻¹

private lemma move_times {Q q : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q) (hQq : 400 * Q ≤ q) {O O' : Set V}
    (hO : IsOpen O) (hO' : IsOpen O') {B : V → V} {G l : V → ℂ} {W : ℂ × V → V}
    {A E L : ℂ × V → ℂ} (h : Move_Flow Q (4 * q⁻¹) O B G l W A E L) (hG : DifferentiableOn ℂ G O)
    (hGb : ∀ Z ∈ O, ‖G Z‖ ≤ Q) (hOO : O' ⊆ O)
    (hWO : ∀ Z ∈ O', ∀ σ ∈ ball (0 : ℂ) (4 * q⁻¹), W (σ, Z) ∈ O) :
    ∃ τ τ' : ℂ × V → ℂ, Move_Times Q q O O' G W E τ τ' := by
  have hd : DifferentiableOn ℂ (move_stepMap G E)
      (ball 0 (4 * q⁻¹) ×ˢ (ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O)) := by
    have h0 : DifferentiableOn ℂ (fun r : ℂ × ℂ × V => r.1 - E (r.1, r.2.2))
        (ball 0 (4 * q⁻¹) ×ˢ (ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O)) :=
      differentiableOn_fst.sub (h.hol_E.comp (f := fun r : ℂ × ℂ × V => (r.1, r.2.2))
        (by fun_prop) fun r hr => ⟨hr.1, hr.2.2⟩)
    have h1 : DifferentiableOn ℂ (fun r : ℂ × ℂ × V => G r.2.2)
        (ball 0 (4 * q⁻¹) ×ˢ (ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O)) :=
      hG.comp (f := fun r : ℂ × ℂ × V => r.2.2) (by fun_prop) fun r hr => hr.2.2
    have h2 : DifferentiableOn ℂ (fun r : ℂ × ℂ × V => r.2.1 / (1 + r.2.1 * G r.2.2))
        (ball 0 (4 * q⁻¹) ×ˢ (ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O)) := by
      have h3 : DifferentiableOn ℂ (fun r : ℂ × ℂ × V => r.2.1)
          (ball 0 (4 * q⁻¹) ×ˢ (ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O)) := by fun_prop
      simp only [div_eq_mul_inv]
      exact h3.fun_mul (((h3.fun_mul h1).const_add 1).fun_inv fun r hr =>
        (move_ratio hQ hq hQq (mem_ball_zero_iff.1 hr.2.1) (hGb _ hr.2.2)).1)
    exact h0.add h2
  have hb : ∀ σ ∈ ball (0 : ℂ) (4 * q⁻¹), ∀ y ∈ ball (0 : ℂ) (3 / 4 * q⁻¹), ∀ Z ∈ O,
      ‖move_stepMap G E (σ, y, Z) - y‖ ≤ 4 * Q * (‖σ‖ ^ 2 + ‖y‖ ^ 2) := by
    intro σ hσ y hy Z hZ
    have h1 := (move_ratio hQ hq hQq (mem_ball_zero_iff.1 hy) (hGb _ hZ)).2
    have h2 := h.small_E Z hZ σ hσ
    rw [norm_sub_rev] at h2
    have h3 : move_stepMap G E (σ, y, Z) - y = (σ - E (σ, Z)) + (y / (1 + y * G Z) - y) := by
      simp only [move_stepMap]; ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hiff : ∀ σ y Z, move_stepMap G E (σ, y, Z) = σ ↔ E (σ, Z) = y / (1 + y * G Z) := by
    intro σ y Z
    simp only [move_stepMap]
    constructor
    · intro h; linear_combination -h
    · intro h; rw [h]; ring
  have hyb : ∀ y ∈ ball (0 : ℂ) (3 / 4 * q⁻¹), ‖y‖ < 3 / 4 * q⁻¹ := fun y => mem_ball_zero_iff.1
  obtain ⟨τ, hτ, hτ'⟩ := move_scalar (V := ℂ × V) (isOpen_ball.prod hO) (u := move_stepMap G E)
    (y := fun p => p.1) (K := 4 * Q) hq (by positivity) (by linarith) hd
    (fun p hp => hyb _ hp.1) fun σ hσ p hp => hb σ hσ p.1 hp.1 p.2 hp.2
  have hneg : ∀ σ ∈ ball (0 : ℂ) (4 * q⁻¹), -σ ∈ ball (0 : ℂ) (4 * q⁻¹) := fun σ hσ => by
    simpa using hσ
  have hd' : DifferentiableOn ℂ
      (fun r : ℂ × ℂ × V => move_stepMap G E (r.1, r.2.1, W (-r.1, r.2.2)))
      (ball 0 (4 * q⁻¹) ×ˢ (ball (0 : ℂ) (3 / 4 * q⁻¹) ×ˢ O')) := by
    refine hd.comp (f := fun r : ℂ × ℂ × V => (r.1, r.2.1, W (-r.1, r.2.2))) ?_ fun r hr =>
      ⟨hr.1, hr.2.1, hWO _ hr.2.2 _ (hneg _ hr.1)⟩
    refine differentiableOn_fst.prodMk (DifferentiableOn.prodMk (by fun_prop) ?_)
    exact h.hol.comp (f := fun r : ℂ × ℂ × V => (-r.1, r.2.2)) (by fun_prop) fun r hr =>
      ⟨hneg _ hr.1, hOO hr.2.2⟩
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := move_scalar (V := ℂ × V) (isOpen_ball.prod hO')
    (y := fun p => p.1) (K := 4 * Q) hq (by positivity) (by linarith) hd'
    (fun p hp => hyb _ hp.1) fun σ hσ p hp => hb σ hσ p.1 hp.1 _ (hWO _ hp.2 _ (hneg _ hσ))
  refine ⟨τ, τ₁, hτ, hτ₁, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hτ' p hp
    exact ⟨h1, (hiff _ _ _).1 h2, h3, h4, fun σ hσ h => h5 σ hσ ((hiff _ _ _).2 h), h6, h7⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hτ₁' p hp
    exact ⟨h1, (hiff _ _ _).1 h2, h4, fun σ hσ h => h5 σ hσ ((hiff _ _ _).2 h), h6, h7⟩

end Weights

/-! ### Comparison of paths -/

section Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Q T ρ : ℝ} {U O : Set V}
  {B : V → V} {G l : V → ℂ} {W : ℂ × V → V} {A E L : ℂ × V → ℂ}

/-- A real path that solves the equation with the speed `ω` ends at the flow at time `ω`. -/
private lemma move_compare (h : Move_Flow Q T O B G l W A E L) (hρ : 0 < ρ) (hQ : 0 < Q)
    (hQT : Q * T ≤ ρ) (hB : DifferentiableOn ℂ B U) (hBb : ∀ x ∈ U, ‖B x‖ ≤ Q) {Z : V}
    (hZ : Z ∈ O) (hZU : ball Z (2 * ρ) ⊆ U) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) T) {γ : ℝ → V}
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (ω • B (γ s)) (Icc 0 1) s ∧ γ s ∈ ball Z ρ)
    (h0 : γ 0 = Z) : γ 1 = W (ω, Z) := by
  have hL : LipschitzOnWith (‖ω‖ * (2 * Q / ρ)).toNNReal (fun x => ω • B x) (ball Z ρ) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.coe_toNNReal _ (by positivity),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (move_lip hρ (hB.mono hZU) (fun z hz => hBb z (hZU hz)) hx hy)
      (norm_nonneg _)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * ω ∈ ball (0 : ℂ) T ∧ ‖(s : ℂ) * ω‖ ≤ ‖ω‖ := by
    intro s hs
    have h1 : ‖(s : ℂ) * ω‖ ≤ ‖ω‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    exact ⟨mem_ball_zero_iff.2 (h1.trans_lt (mem_ball_zero_iff.1 hω)), h1⟩
  have h1 := move_unique (β := fun s => W ((s : ℂ) * ω, Z)) hL hγ (fun s hs' => ⟨?_, ?_⟩)
    (by simp [h0, (h.start Z hZ).1])
  · simpa using h1
  · have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * ω) ω s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ω
    exact ((h.der Z hZ _ (hs s hs').1).scomp s h3).hasDerivWithinAt
  · rw [mem_ball_iff_norm]
    refine (h.small Z hZ _ (hs s hs').1).trans_lt (lt_of_lt_of_le ?_ hQT)
    exact mul_lt_mul_of_pos_left ((hs s hs').2.trans_lt (mem_ball_zero_iff.1 hω)) hQ

/-- The flow backwards and then forwards. -/
private lemma move_back (h : Move_Flow Q T O B G l W A E L) (hρ : 0 < ρ) (hQ : 0 < Q)
    (hQT : 2 * (Q * T) ≤ ρ) (hB : DifferentiableOn ℂ B U) (hBb : ∀ x ∈ U, ‖B x‖ ≤ Q) {Z : V}
    (hZ : Z ∈ O) {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) T) (hZ' : W (-σ, Z) ∈ O)
    (hU : ball (W (-σ, Z)) (2 * ρ) ⊆ U) : W (σ, W (-σ, Z)) = Z := by
  have hσT := mem_ball_zero_iff.1 hσ
  have hT : 0 < T := (norm_nonneg _).trans_lt hσT
  have hQT0 : 0 < Q * T := mul_pos hQ hT
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, ‖-σ + (s : ℂ) * σ‖ ≤ ‖σ‖ := by
    intro s hs
    have h1 : -σ + (s : ℂ) * σ = -(((1 - s : ℝ) : ℂ) * σ) := by push_cast; ring
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
  have h1 := move_compare h hρ hQ (by linarith) hB hBb hZ' hU hσ
    (γ := fun s : ℝ => W (-σ + (s : ℂ) * σ, Z)) (fun s hs' => ⟨?_, ?_⟩) (by simp)
  · rw [← h1]; simp [(h.start Z hZ).1]
  · have h3 : HasDerivAt (fun s : ℝ => -σ + (s : ℂ) * σ) σ s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const σ).const_add (-σ)
    exact ((h.der Z hZ _ (mem_ball_zero_iff.2 ((hs s hs').trans_lt hσT))).scomp s
      h3).hasDerivWithinAt
  · have h4 := h.small Z hZ _ (mem_ball_zero_iff.2 ((hs s hs').trans_lt hσT))
    have h5 := h.small Z hZ (-σ) (by simpa using hσ)
    rw [norm_neg, norm_sub_rev] at h5
    have h6 := norm_sub_le_norm_sub_add_norm_sub (W (-σ + (s : ℂ) * σ, Z)) Z (W (-σ, Z))
    have h7 : Q * ‖-σ + (s : ℂ) * σ‖ ≤ Q * ‖σ‖ := mul_le_mul_of_nonneg_left (hs s hs') hQ.le
    have h8 : Q * ‖σ‖ < Q * T := mul_lt_mul_of_pos_left hσT hQ
    rw [mem_ball_iff_norm]
    linarith

/-- A complex primitive whose derivative is real at real points. -/
private lemma move_prim {a a' : ℂ → ℂ} {c : ℝ → ℝ} {r : ℝ}
    (ha : ∀ s ∈ ball (0 : ℂ) T, HasDerivAt a (a' s) s) (h0 : a 0 = 0) (hr : r < T)
    (hc : ∀ s : ℝ, |s| ≤ r → a' s = c s) {t : ℝ} (ht : |t| ≤ r) :
    IntervalIntegrable c volume 0 t ∧ a t = ((∫ s in (0 : ℝ)..t, c s : ℝ) : ℂ) := by
  have hs : ∀ s ∈ uIcc 0 t, |s| ≤ r := fun s hs =>
    (by simpa using abs_sub_left_of_mem_uIcc hs : |s| ≤ |t|).trans ht
  have hmem : ∀ s ∈ uIcc 0 t, (s : ℂ) ∈ ball (0 : ℂ) T := fun s h => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact (hs s h).trans_lt hr
  have hd : DifferentiableOn ℂ a (ball 0 T) := fun s h =>
    (ha s h).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fun s : ℝ => a' s) (uIcc 0 t) := by
    have h1 : ContinuousOn (deriv a) (ball 0 T) := (hd.deriv isOpen_ball).continuousOn
    have h2 : ContinuousOn (fun s : ℝ => deriv a (s : ℂ)) (uIcc 0 t) :=
      h1.comp Complex.continuous_ofReal.continuousOn hmem
    exact h2.congr fun s h => (ha _ (hmem s h)).deriv.symm
  have hci : ContinuousOn c (uIcc 0 t) := by
    refine (Complex.continuous_re.comp_continuousOn hcont).congr fun s h => ?_
    simp [hc s (hs s h)]
  refine ⟨hci.intervalIntegrable, ?_⟩
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => a s)
    (f' := fun s : ℝ => a' s) (fun s h => (ha _ (hmem s h)).comp_ofReal) hcont.intervalIntegrable
  rw [Complex.ofReal_zero, h0, sub_zero] at h1
  rw [← h1, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun s h => hc s (hs s h)

end Paths

/-! ### The tube in Euclidean coordinates -/

section Tube

/-- Real points as points of the complex Euclidean space. -/
def move_ofReal (ι : Type) [Fintype ι] : (ι → ℝ) →L[ℝ] EuclideanSpace ℂ ι :=
  ((EuclideanSpace.equiv ι ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

/-- A complex field in Euclidean coordinates. -/
def move_cfield (b : (ι → ℂ) → ι → ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (b (WithLp.ofLp z))

/-- The tube in Euclidean coordinates. -/
def move_ctube (S : Set (ι → ℂ)) (r : ℝ) : Set (EuclideanSpace ℂ ι) :=
  {z | WithLp.ofLp z ∈ tube S r}

private lemma move_real_apply (X : ι → ℝ) : move_ofReal ι X = WithLp.toLp 2 (cvec X) := rfl

private lemma move_vlen {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vlen (WithLp.ofLp x) = ‖x‖ := (EuclideanSpace.norm_eq x).symm

private lemma move_real_norm (X : ι → ℝ) : ‖move_ofReal ι X‖ = vlen X := by
  rw [← move_vlen, move_real_apply]; simp [vlen, cvec]

private lemma move_real_inj : Function.Injective (move_ofReal ι) := by
  intro X Y h
  have h1 : move_ofReal ι (X - Y) = 0 := by rw [map_sub, h, sub_self]
  funext i
  have h2 := congrArg (fun z : EuclideanSpace ℂ ι => (WithLp.ofLp z i).re) h1
  simpa [move_real_apply, cvec, sub_eq_zero] using h2

/-- The real part as a left inverse. -/
private lemma move_left_inv (ι : Type) [Fintype ι] :
    ∃ R : EuclideanSpace ℂ ι →L[ℝ] ι → ℝ, (∀ X, R (move_ofReal ι X) = X) ∧
      ∀ z, vlen (R z) ≤ ‖z‖ := by
  refine ⟨ContinuousLinearMap.pi fun i => Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι => ℂ) i).comp
      ((EuclideanSpace.equiv ι ℂ).toContinuousLinearMap.restrictScalars ℝ)), fun X => ?_,
    fun z => ?_⟩
  · funext i; rfl
  · rw [← move_vlen z]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2

private lemma move_tube_open (S : Set (ι → ℂ)) (r : ℝ) : IsOpen (tube S r) := by
  have e : tube S r = ⋃ Z₀ ∈ S, {Z | vlen (Z - Z₀) < r} := by
    ext Z; simp [tube]
  rw [e]
  refine isOpen_biUnion fun Z₀ _ => isOpen_lt ?_ continuous_const
  unfold vlen
  fun_prop

private lemma move_tube_open' (S : Set (ι → ℂ)) (r : ℝ) : IsOpen (move_ctube S r) :=
  (move_tube_open S r).preimage (EuclideanSpace.equiv ι ℂ).continuous

omit [Fintype ι] in
private lemma move_cvec_cont : Continuous (cvec : (ι → ℝ) → ι → ℂ) := by
  unfold cvec; fun_prop

private lemma move_rePts_open (S : Set (ι → ℂ)) (r : ℝ) : IsOpen (rePts (tube S r)) :=
  (move_tube_open S r).preimage move_cvec_cont

private lemma move_near {S : Set (ι → ℂ)} {r r' r'' : ℝ} (h : r + r' ≤ r'')
    {z z' : EuclideanSpace ℂ ι} (hz : z ∈ move_ctube S r) (hz' : ‖z' - z‖ < r') :
    z' ∈ move_ctube S r'' := by
  obtain ⟨Z₀, h0, h1⟩ := hz
  refine ⟨Z₀, h0, ?_⟩
  have h2 : vlen (WithLp.ofLp z - Z₀) = ‖z - WithLp.toLp 2 Z₀‖ := move_vlen (z - WithLp.toLp 2 Z₀)
  have h3 : vlen (WithLp.ofLp z' - Z₀) = ‖z' - WithLp.toLp 2 Z₀‖ :=
    move_vlen (z' - WithLp.toLp 2 Z₀)
  rw [h2] at h1
  rw [h3]
  linarith [norm_sub_le_norm_sub_add_norm_sub z' z (WithLp.toLp 2 Z₀)]

private lemma move_sub {S : Set (ι → ℂ)} {r r' : ℝ} (h : r ≤ r') : tube S r ⊆ tube S r' :=
  fun _ ⟨Z₀, h0, h1⟩ => ⟨Z₀, h0, h1.trans_le h⟩

private lemma move_base {S : Set (ι → ℂ)} {r : ℝ} (hr : 0 < r) {z : EuclideanSpace ℂ ι}
    (hz : WithLp.ofLp z ∈ S) : z ∈ move_ctube S r := ⟨_, hz, by simpa [vlen] using hr⟩

variable [DecidableEq ι] {Q q : ℝ} {S : Set (ι → ℂ)} {b : (ι → ℂ) → ι → ℂ} {g : (ι → ℂ) → ℂ}

omit [Fintype ι] [DecidableEq ι] in
private lemma move_size (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q) :
    0 < q ∧ 400 * Q ≤ q ∧ Q * (4 * q⁻¹) ≤ (64 * Q)⁻¹ ∧ 2 * Q / (8 * Q)⁻¹ * (4 * q⁻¹) ≤ 1 / 2 ∧
      640 * Q ^ 3 * q⁻¹ ≤ 1 := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h2 : 4 * Q ^ 2 ≤ Q ^ 4 := by
    have h4 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith
    calc 4 * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Q ^ 4 := by ring
  have h3 : 2 * Q ^ 3 ≤ Q ^ 4 := by
    have : 0 ≤ Q ^ 3 := by positivity
    nlinarith
  have h1 : 2 * Q ≤ Q ^ 2 := by nlinarith
  refine ⟨hq0, by linarith, ?_, ?_, ?_⟩
  · rw [← one_div (64 * Q), le_div_iff₀ (by positivity)]
    have : Q * (4 * q⁻¹) * (64 * Q) = 256 * Q ^ 2 / q := by ring
    rw [this, div_le_one hq0]; nlinarith
  · have : 2 * Q / (8 * Q)⁻¹ * (4 * q⁻¹) = 64 * Q ^ 2 / q := by field_simp; ring
    rw [this, div_le_iff₀ hq0]; nlinarith
  · rw [← div_eq_mul_inv, div_le_one hq0]; nlinarith

/-- The field and its Gaussian divergence at real points. -/
private lemma move_at_real (hF : TubeField Q S b g) {X : ι → ℝ} (hX : X ∈ rePts (tube S Q⁻¹)) :
    move_cfield b (move_ofReal ι X) = move_ofReal ι (reField b X) ∧
      g (cvec X) = ((g (cvec X)).re : ℂ) ∧ DifferentiableAt ℝ (reField b) X ∧
      holDiv b (cvec X) = (gaussDiv (reField b) X : ℂ) := by
  have h0 : ∀ Y ∈ rePts (tube S Q⁻¹), b (cvec Y) = cvec (reField b Y) := fun Y hY =>
    funext fun i => Complex.ext rfl (hF.real Y hY i)
  have h1 : HasFDerivAt b (fderiv ℂ b (cvec X)) (cvec X) :=
    (hF.hol.differentiableAt ((move_tube_open S _).mem_nhds hX)).hasFDerivAt
  let J : (ι → ℝ) →L[ℝ] ι → ℂ :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let R : (ι → ℂ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have h2 : HasFDerivAt (fun Y => b (cvec Y))
      (((fderiv ℂ b (cvec X)).restrictScalars ℝ).comp J) X :=
    (h1.restrictScalars ℝ).comp X J.hasFDerivAt
  have h3 : HasFDerivAt (reField b) (fderiv ℝ (reField b) X) X :=
    (R.hasFDerivAt.comp X h2).differentiableAt.hasFDerivAt
  have h4 : HasFDerivAt (fun Y => b (cvec Y)) (J.comp (fderiv ℝ (reField b) X)) X := by
    refine (J.hasFDerivAt.comp X h3).congr_of_eventuallyEq ?_
    filter_upwards [(move_rePts_open S _).mem_nhds hX] with Y hY using h0 Y hY
  have h5 := h2.unique h4
  refine ⟨congrArg (WithLp.toLp 2) (h0 X hX), Complex.ext rfl (hF.real_obs X hX),
    h3.differentiableAt, ?_⟩
  rw [holDiv, gaussDiv, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : J (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp [J]
    · simp [J, h]
  have h6 := congrArg (fun D : (ι → ℝ) →L[ℝ] ι → ℂ => D (Pi.single i 1) i) h5
  have h7 : fderiv ℂ b (cvec X) (Pi.single i 1) i =
      ((fderiv ℝ (reField b) X (Pi.single i 1) i : ℝ) : ℂ) := by
    rw [← e]; exact h6
  rw [h7, h0 X hX]
  simp [cvec]

private lemma move_data (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q) :
    (DifferentiableOn ℂ (move_cfield b) (move_ctube S Q⁻¹) ∧
      ∀ z ∈ move_ctube S Q⁻¹, ‖move_cfield b z‖ ≤ Q) ∧
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι => g (WithLp.ofLp z)) (move_ctube S Q⁻¹) ∧
    ∃ (W : ℂ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι) (A E L : ℂ × EuclideanSpace ℂ ι → ℂ),
      Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b)
        (fun z : EuclideanSpace ℂ ι => g (WithLp.ofLp z))
        (fun z : EuclideanSpace ℂ ι => holDiv b (WithLp.ofLp z)) W A E L := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, -, -, hqT, -⟩ := move_size hQ hq
  let e := EuclideanSpace.equiv ι ℂ
  have hm : MapsTo e (move_ctube S Q⁻¹) (tube S Q⁻¹) := fun z hz => hz
  have hB : DifferentiableOn ℂ (move_cfield b) (move_ctube S Q⁻¹) :=
    e.symm.differentiable.comp_differentiableOn
      (hF.hol.comp e.differentiable.differentiableOn hm)
  have hBb : ∀ z ∈ move_ctube S Q⁻¹, ‖move_cfield b z‖ ≤ Q := fun z hz => by
    rw [← move_vlen]; exact hF.bound _ hz
  have hG : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι => g (WithLp.ofLp z))
      (move_ctube S Q⁻¹) := hF.hol_obs.comp e.differentiable.differentiableOn hm
  have hbs : ∀ Z ∈ tube S Q⁻¹, ‖b Z‖ ≤ Q := by
    intro Z hZ
    refine (pi_norm_le_iff_of_nonneg hQ0.le).2 fun i => le_trans ?_ (hF.bound Z hZ)
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖b Z i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ i)
  have hdiv : DifferentiableOn ℂ (holDiv b) (tube S Q⁻¹) := by
    have h1 := move_fderiv (move_tube_open S Q⁻¹) hF.hol hbs
    have h2 : ∀ i : ι, DifferentiableOn ℂ (fun Z => fderiv ℂ b Z (Pi.single i 1)) (tube S Q⁻¹) :=
      fun i => h1.comp (f := fun Z : ι → ℂ => (Z, (Pi.single i 1 : ι → ℂ))) (by fun_prop)
        fun Z hZ => ⟨hZ, mem_univ _⟩
    unfold holDiv
    refine DifferentiableOn.fun_sum fun i _ => ?_
    exact (differentiableOn_pi.1 (h2 i) i).sub ((by fun_prop :
      DifferentiableOn ℂ (fun Z : ι → ℂ => Z i) _).mul (differentiableOn_pi.1 hF.hol i))
  refine ⟨⟨hB, hBb⟩, hG, ?_⟩
  have e1 : (2 * Q)⁻¹ + 2 * (8 * Q)⁻¹ ≤ Q⁻¹ := by
    rw [mul_inv, mul_inv]; have := inv_pos.2 hQ0; linarith
  have e2 : (8 * Q)⁻¹ ≤ 1 / 16 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  exact move_flow (move_tube_open' S _) (ρ := (8 * Q)⁻¹) (by positivity) e2 (by positivity) hQ
    (fun Z hZ z hz => move_near e1 hZ (mem_ball_iff_norm.1 hz)) hB hG
    (hdiv.comp e.differentiable.differentiableOn hm) hBb (fun z hz => hF.bound_obs _ hz)
    (fun z hz => hF.bound_div _ hz) hqT

/-! ### Real flows and real times -/

section Link

variable {S₀ : Set (ι → ℝ)} {Φ : ℝ → (ι → ℝ) → ι → ℝ}
  {W : ℂ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {A E L : ℂ × EuclideanSpace ℂ ι → ℂ}

local notation "G₀" => fun z : EuclideanSpace ℂ ι => g (WithLp.ofLp z)
local notation "l₀" => fun z : EuclideanSpace ℂ ι => holDiv b (WithLp.ofLp z)

/-- A real flow is the complex flow at real times and real points, with its weights. -/
private lemma move_link (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    (hΦ : RealFlow q S₀ (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ) {X : ι → ℝ}
    (hX : X ∈ rePts (tube S (4 * Q)⁻¹)) {t : ℝ} (ht : |t| ≤ q⁻¹) :
    W (t, move_ofReal ι X) = move_ofReal ι (Φ t X) ∧ Φ t X ∈ rePts (tube S (2 * Q)⁻¹) ∧
      E (t, move_ofReal ι X) =
        ((∫ s in (0 : ℝ)..t, pathC (fun s => (g (cvec (Φ s X))).re) s ^ 2 : ℝ) : ℂ) ∧
      L (t, move_ofReal ι X) = ((∫ s in (0 : ℝ)..t, gaussDiv (reField b) (Φ s X) : ℝ) : ℂ) ∧
      IntervalIntegrable (fun s => gaussDiv (reField b) (Φ s X)) volume 0 t := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, -, hQT, -, -⟩ := move_size hQ hq
  have hτ : 0 < q⁻¹ := inv_pos.2 hq0
  obtain ⟨⟨hB, hBb⟩, -, -⟩ := move_data hF hQ hq
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have e64 : (64 * Q)⁻¹ = Q⁻¹ / 64 := by rw [mul_inv]; ring
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  have hXQ : X ∈ rePts (tube S Q⁻¹) := move_sub (by linarith) hX
  have hXO : move_ofReal ι X ∈ move_ctube S (2 * Q)⁻¹ :=
    move_sub (r := (4 * Q)⁻¹) (by linarith) hX
  -- the path stays near the start
  have hdΦ : ∀ s : ℝ, |s| ≤ q⁻¹ → HasDerivAt (fun s => move_ofReal ι (Φ s X))
      (move_ofReal ι (reField b (Φ s X))) s := fun s hs =>
    (move_ofReal ι).hasFDerivAt.comp_hasDerivAt s (hΦ.deriv X hX s hs)
  have hb0 : ‖move_ofReal ι (reField b X)‖ ≤ Q := by
    rw [← (move_at_real hF hXQ).1]; exact hBb _ hXQ
  have hsp : ∀ s : ℝ, |s| ≤ q⁻¹ → ‖move_ofReal ι (reField b (Φ s X))‖ ≤ 2 * Q := by
    intro s hs
    have h1 := hΦ.lip X hX 0 s (by rw [abs_zero]; exact hτ.le) hs
    rw [hΦ.zero X hX, sub_zero, ← move_real_norm, map_sub] at h1
    have h2 : q * |s| ≤ 1 := by
      calc q * |s| ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left hs hq0.le
        _ = 1 := mul_inv_cancel₀ hq0.ne'
    have h3 := norm_le_norm_add_norm_sub' (move_ofReal ι (reField b (Φ s X)))
      (move_ofReal ι (reField b X))
    linarith
  have hnear : ∀ s : ℝ, |s| ≤ q⁻¹ → ‖move_ofReal ι (Φ s X) - move_ofReal ι X‖ < (8 * Q)⁻¹ := by
    intro s hs
    have h1 := (convex_Icc (-q⁻¹) q⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hdΦ s (abs_le.2 hs)).hasDerivWithinAt) (fun s hs => hsp s (abs_le.2 hs))
      (⟨by linarith, hτ.le⟩ : (0 : ℝ) ∈ Icc (-q⁻¹) q⁻¹) (abs_le.1 hs)
    rw [hΦ.zero X hX, sub_zero, Real.norm_eq_abs] at h1
    have h2 : 2 * Q * |s| ≤ 2 * Q * q⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
    have h3 : 2 * Q * q⁻¹ = Q * (4 * q⁻¹) / 2 := by ring
    linarith
  have hinO : ∀ s : ℝ, |s| ≤ q⁻¹ → Φ s X ∈ rePts (tube S (2 * Q)⁻¹) := fun s hs =>
    move_near (z := move_ofReal ι X) (z' := move_ofReal ι (Φ s X)) (r := (4 * Q)⁻¹)
      (r' := (8 * Q)⁻¹) (by linarith) hX (hnear s hs)
  have hinQ : ∀ s : ℝ, |s| ≤ q⁻¹ → Φ s X ∈ rePts (tube S Q⁻¹) := fun s hs =>
    move_sub (by linarith) (hinO s hs)
  have hcl : ∀ s : ℝ, |s| ≤ q⁻¹ → (s : ℂ) ∈ ball (0 : ℂ) (4 * q⁻¹) := fun s hs => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hball : ball (move_ofReal ι X) (2 * (8 * Q)⁻¹) ⊆ move_ctube S Q⁻¹ := fun z hz =>
    move_near (z := move_ofReal ι X) (r := (4 * Q)⁻¹) (by linarith) hX (mem_ball_iff_norm.1 hz)
  have hW : ∀ t : ℝ, |t| ≤ q⁻¹ → W (t, move_ofReal ι X) = move_ofReal ι (Φ t X) := by
    intro t ht
    have hst : ∀ s ∈ Icc (0 : ℝ) 1, |s * t| ≤ q⁻¹ := fun s hs => by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans ht
    have h1 := move_compare h (ρ := (8 * Q)⁻¹) (by positivity) hQ0 (by linarith) hB hBb hXO
      hball (hcl t ht) (γ := fun s => move_ofReal ι (Φ (s * t) X)) (fun s hs => ⟨?_, ?_⟩)
      (by simp [hΦ.zero X hX])
    · rw [← h1, one_mul]
    · have h2 : HasDerivAt (fun s : ℝ => s * t) t s := by
        simpa using (hasDerivAt_id s).mul_const t
      have h3 := ((hdΦ _ (hst s hs)).scomp s h2).hasDerivWithinAt (s := Icc 0 1)
      rw [(move_at_real hF (hinQ _ (hst s hs))).1]
      exact h3
    · exact mem_ball_iff_norm.2 (hnear _ (hst s hs))
  have hlt : q⁻¹ < 4 * q⁻¹ := by linarith
  have hs0 := h.start _ hXO
  have hA : ∀ t : ℝ, |t| ≤ q⁻¹ → A (t, move_ofReal ι X) =
      ((∫ s in (0 : ℝ)..t, (g (cvec (Φ s X))).re : ℝ) : ℂ) := fun t ht =>
    (move_prim (a := fun s => A (s, move_ofReal ι X)) (c := fun s => (g (cvec (Φ s X))).re)
      (h.der_A _ hXO) hs0.2.1 hlt (fun s hs => by
        rw [hW s hs]; exact (move_at_real hF (hinQ s hs)).2.1) ht).2
  have hE := move_prim (a := fun s => E (s, move_ofReal ι X))
    (c := fun s => pathC (fun s => (g (cvec (Φ s X))).re) s ^ 2)
    (h.der_E _ hXO) hs0.2.2.1 hlt (fun s hs => by
      rw [hA s hs, pathC, ← Real.exp_natCast_mul]; push_cast; congr 1; ring) ht
  have hL := move_prim (a := fun s => L (s, move_ofReal ι X))
    (c := fun s => gaussDiv (reField b) (Φ s X)) (h.der_L _ hXO) hs0.2.2.2 hlt (fun s hs => by
      rw [hW s hs]; exact (move_at_real hF (hinQ s hs)).2.2.2) ht
  exact ⟨hW t ht, hinO t ht, hE.2, hL.2, hL.1⟩

/-- Iterates of a complex function that is real on a real interval. -/
private lemma move_iter {v : ℂ → ℂ} {vr : ℝ → ℝ} {r : ℝ} (hv : ∀ x : ℝ, |x| ≤ r → v x = vr x)
    (hr : ∀ n, ‖v^[n] 0‖ ≤ r) (n : ℕ) : v^[n] 0 = ((vr^[n] 0 : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hr n
    rw [ih, Complex.norm_real] at h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hv _ h1]

private lemma move_iter_lim {v : ℂ → ℂ} {vr : ℝ → ℝ} {r : ℝ} {τ : ℂ}
    (hv : ∀ x : ℝ, |x| ≤ r → v x = vr x) (hr : ∀ n, ‖v^[n] 0‖ ≤ r)
    (hτ : Tendsto (fun n => v^[n] 0) atTop (nhds τ)) :
    τ = (τ.re : ℂ) ∧ Tendsto (fun n => vr^[n] 0) atTop (nhds τ.re) := by
  have h1 : Tendsto (fun n => vr^[n] 0) atTop (nhds τ.re) := by
    have h2 := (Complex.continuous_re.tendsto τ).comp hτ
    refine h2.congr fun n => ?_
    simp [move_iter hv hr n]
  refine ⟨tendsto_nhds_unique hτ ?_, h1⟩
  simp only [move_iter hv hr]
  exact (Complex.continuous_ofReal.tendsto _).comp h1

/-- The solutions of (29.7) [eq:P32] on the tubes. -/
private lemma move_solution (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q) :
    ∃ (W : ℂ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι)
      (A E L τ τ' : ℂ × EuclideanSpace ℂ ι → ℂ),
      Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L ∧
      Move_Times Q q (move_ctube S (2 * Q)⁻¹) (move_ctube S (4 * Q)⁻¹) G₀ W E τ τ' := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, hQq, hQT, -, -⟩ := move_size hQ hq
  obtain ⟨-, hG, W, A, E, L, h⟩ := move_data hF hQ hq
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have e64 : (64 * Q)⁻¹ = Q⁻¹ / 64 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  have hsub : move_ctube S (2 * Q)⁻¹ ⊆ move_ctube S Q⁻¹ := fun z hz => move_sub (by linarith) hz
  have hsub' : move_ctube S (4 * Q)⁻¹ ⊆ move_ctube S (2 * Q)⁻¹ :=
    fun z hz => move_sub (by linarith) hz
  obtain ⟨τ, τ', h'⟩ := move_times hQ0.le hq0 hQq (move_tube_open' S _) (move_tube_open' S _) h
    (hG.mono hsub) (fun Z hZ => hF.bound_obs _ (hsub hZ)) hsub' fun Z hZ σ hσ => by
      refine move_near (r := (4 * Q)⁻¹) (r' := (4 * Q)⁻¹) (by linarith) hZ ?_
      have h1 := h.small Z (hsub' hZ) σ hσ
      have h2 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hσ).le hQ0.le
      linarith
  exact ⟨W, A, E, L, τ, τ', h, h'⟩

/-- The end point of the path at the time of (29.7) [eq:P32]. -/
private lemma move_end (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    {Z z : EuclideanSpace ℂ ι} {r : ℝ} (hr : r ≤ (8 * Q)⁻¹) (hZ : Z ∈ move_ctube S r) {σ : ℂ}
    (hσ : ‖σ‖ ≤ q⁻¹) (hz : W (σ, Z) = z) :
    z ∈ move_ctube S (r + (128 * Q)⁻¹) ∧ W (-σ, z) = Z := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, -, hQT, -, -⟩ := move_size hQ hq
  obtain ⟨⟨hB, hBb⟩, -, -⟩ := move_data hF hQ hq
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have hτ : 0 < q⁻¹ := inv_pos.2 hq0
  have e128 : (128 * Q)⁻¹ = Q⁻¹ / 128 := by rw [mul_inv]; ring
  have e64 : (64 * Q)⁻¹ = Q⁻¹ / 64 := by rw [mul_inv]; ring
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  have hZO : Z ∈ move_ctube S (2 * Q)⁻¹ := move_sub (by linarith) hZ
  have hσT : ‖σ‖ < 4 * q⁻¹ := by linarith
  have h1 := h.small Z hZO σ (mem_ball_zero_iff.2 hσT)
  have h2 := mul_le_mul_of_nonneg_left hσ hQ0.le
  have h3 : Q * (4 * q⁻¹) = 4 * (Q * q⁻¹) := by ring
  have hzr : z ∈ move_ctube S (r + (128 * Q)⁻¹) := by
    rw [← hz]
    exact move_near le_rfl hZ (by linarith)
  refine ⟨hzr, ?_⟩
  have h4 := move_back h (ρ := (8 * Q)⁻¹) (by positivity) hQ0 (by linarith) hB hBb hZO (σ := -σ)
    (by rw [mem_ball_zero_iff, norm_neg]; exact hσT)
  rw [neg_neg, hz] at h4
  exact h4 (move_sub (by linarith) hzr) fun x hx =>
    move_near (r' := 2 * (8 * Q)⁻¹) (by linarith) hzr (mem_ball_iff_norm.1 hx)

/-- The equation (29.7) [eq:P32] at real points and real times. -/
private lemma move_eq_iff (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    (hΦ : RealFlow q S₀ (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ) {X : ι → ℝ}
    (hX : X ∈ rePts (tube S (4 * Q)⁻¹)) {t : ℝ} (ht : |t| ≤ q⁻¹) (y : ℝ) :
    (E (t, move_ofReal ι X) = (y : ℂ) / (1 + y * G₀ (move_ofReal ι X)) ↔
      ∫ s in (0 : ℝ)..t, pathC (fun s => (g (cvec (Φ s X))).re) s ^ 2 =
        y / (1 + y * (g (cvec X)).re)) ∧
    move_stepMap G₀ E (t, (y : ℂ), move_ofReal ι X) = ((t -
      (∫ s in (0 : ℝ)..t, pathC (fun s => (g (cvec (Φ s X))).re) s ^ 2) +
        y / (1 + y * (g (cvec X)).re) : ℝ) : ℂ) := by
  have hQ0 : 0 < Q := by linarith
  have h1 := (move_link hF hQ hq h hΦ hX ht).2.2.1
  have hXQ : X ∈ rePts (tube S Q⁻¹) := move_sub (by
    rw [mul_inv]; have := inv_pos.2 hQ0; linarith) hX
  have h2 : G₀ (move_ofReal ι X) = ((g (cvec X)).re : ℂ) := (move_at_real hF hXQ).2.1
  constructor
  · rw [h1, h2]
    constructor
    · intro h; apply Complex.ofReal_injective; rw [h]; push_cast; rfl
    · intro h; rw [h]; push_cast; rfl
  · have h3 : g (WithLp.ofLp (move_ofReal ι X)) = ((g (cvec X)).re : ℂ) := h2
    simp only [move_stepMap]
    rw [h1, h3]; push_cast; rfl

end Link

end Tube

/-! ### Existence of the time change -/

private lemma move_meas_integral {α : Type*} [MeasurableSpace α] {f : α → ℝ → ℝ}
    (hf : Measurable fun x : α × ℝ => f x.1 x.2) :
    Measurable fun x : α × ℝ => ∫ u in (0 : ℝ)..x.2, f x.1 u := by
  have h1 : ∀ x : α × ℝ, ∫ u in (0 : ℝ)..x.2, f x.1 u =
      x.2 * ∫ u in (0 : ℝ)..1, f x.1 (u * x.2) := fun x => by
    rw [intervalIntegral.mul_integral_comp_mul_right, zero_mul, one_mul]
  simp only [h1, intervalIntegral.integral_of_le zero_le_one]
  refine measurable_snd.mul ?_
  have h2 : Measurable fun r : (α × ℝ) × ℝ => f r.1.1 (r.2 * r.1.2) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.mul (measurable_snd.comp measurable_fst)))
  exact (h2.stronglyMeasurable.integral_prod_right
    (f := fun (x : α × ℝ) (u : ℝ) => f x.1 (u * x.2))).measurable

/-- The clauses of the time change from the complex solution. -/
private lemma move_timeMove [DecidableEq ι] {Q q : ℝ} (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    {S : Set (ι → ℂ)} {b : (ι → ℂ) → ι → ℂ} {g : (ι → ℂ) → ℂ} (hF : TubeField Q S b g)
    {Φ : ℝ → (ι → ℝ) → ι → ℝ}
    (hΦ : RealFlow q (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ)
    {W : ℂ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {A E L T T' : ℂ × EuclideanSpace ℂ ι → ℂ}
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b)
      (fun z => g (WithLp.ofLp z)) (fun z => holDiv b (WithLp.ofLp z)) W A E L)
    (hT : Move_Times Q q (move_ctube S (2 * Q)⁻¹) (move_ctube S (4 * Q)⁻¹)
      (fun z => g (WithLp.ofLp z)) W E T T') {τ : ℝ → (ι → ℝ) → ℝ}
    (hτm : Measurable fun p : ℝ × (ι → ℝ) => τ p.1 p.2)
    (key : ∀ X ∈ rePts (tube S (8 * Q)⁻¹), ∀ y : ℝ, |y| < 3 / 4 * q⁻¹ →
      T (y, move_ofReal ι X) = (τ y X : ℂ)) :
    TimeMove q (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, hQq, hQT, -, hQ3⟩ := move_size hQ hq
  have hτ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have e128 : (128 * Q)⁻¹ = Q⁻¹ / 128 := by rw [mul_inv]; ring
  have e64 : (64 * Q)⁻¹ = Q⁻¹ / 64 := by rw [mul_inv]; ring
  have e16 : (16 * Q)⁻¹ = Q⁻¹ / 16 := by rw [mul_inv]; ring
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  have hS4 : ∀ {X}, X ∈ rePts (tube S (8 * Q)⁻¹) → X ∈ rePts (tube S (4 * Q)⁻¹) :=
    fun hX => move_sub (by linarith) hX
  have hS2 : ∀ {X}, X ∈ rePts (tube S (8 * Q)⁻¹) → move_ofReal ι X ∈ move_ctube S (2 * Q)⁻¹ :=
    fun hX => move_sub (r := (8 * Q)⁻¹) (by linarith) hX
  have hyb : ∀ {y : ℝ}, |y| < 3 / 4 * q⁻¹ → (y : ℂ) ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) := fun hy => by
    rwa [mem_ball_zero_iff, Complex.norm_real]
  have hyr : ∀ {y : ℝ}, |y| ≤ (2 * q)⁻¹ → |y| < 3 / 4 * q⁻¹ ∧ |y| ≤ q⁻¹ := fun hy => by
    rw [mul_inv] at hy; constructor <;> linarith
  have hprop := fun X (hX : X ∈ rePts (tube S (8 * Q)⁻¹)) (y : ℝ) (hy : |y| < 3 / 4 * q⁻¹) =>
    hT.sol (y, move_ofReal ι X) ⟨hyb hy, hS2 hX⟩
  have hsize : ∀ X ∈ rePts (tube S (8 * Q)⁻¹), ∀ y : ℝ, |y| < 3 / 4 * q⁻¹ →
      |τ y X| ≤ q⁻¹ ∧ |τ y X| ≤ 2 * |y| := by
    intro X hX y hy
    obtain ⟨h1, -, -, h4, -⟩ := hprop X hX y hy
    rw [key X hX y hy, Complex.norm_real] at h1 h4
    simp only [Complex.norm_real] at h4
    exact ⟨h1, h4⟩
  have hlink := fun X (hX : X ∈ rePts (tube S (8 * Q)⁻¹)) (t : ℝ) (ht : |t| ≤ q⁻¹) =>
    (move_link hF hQ hq h hΦ (hS4 hX) ht).1
  refine ⟨hτm,
    fun X hX y hy => ?_, fun X hX y hy => ?_, fun X hX y hy => ?_, fun X hX y hy => ?_,
    fun y hy X hX X' hX' he => ?_, fun X hX y hy => ?_⟩
  · obtain ⟨hy1, -⟩ := hyr hy
    have h2 := (hprop X hX y hy1).2.1
    rw [key X hX y hy1] at h2
    have hXQ : X ∈ rePts (tube S Q⁻¹) := move_sub (by linarith) hX
    refine ⟨fun h0 => ?_, (move_eq_iff hF hQ hq h hΦ (hS4 hX)
      (hsize X hX y hy1).1 y).1.1 h2⟩
    have h3 := (move_ratio hQ0.le hq0 hQq (y := y) (γ := g (cvec X))
      (by rwa [Complex.norm_real]) (hF.bound_obs _ hXQ)).1
    rw [(move_at_real hF hXQ).2.1] at h3
    exact h3 (by exact_mod_cast congrArg (Complex.ofReal) h0)
  · obtain ⟨hy1, -⟩ := hyr hy
    have h2 := (hprop X hX y hy1).2.2.1
    rw [key X hX y hy1] at h2
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y))
  · obtain ⟨hy1, -⟩ := hyr hy
    obtain ⟨h1, h2⟩ := hsize X hX y hy1
    have h3 := h.small _ (hS2 hX) (τ y X : ℂ) (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith)
    rw [hlink X hX _ h1, ← map_sub, move_real_norm, Complex.norm_real, Real.norm_eq_abs] at h3
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_left h2 hQ0.le
    have h5 : 2 * Q * |y| ≤ q * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
    linarith
  · -- the speed
    obtain ⟨hy1, -⟩ := hyr hy
    let f : ℂ → EuclideanSpace ℂ ι := fun ζ =>
      W (T (ζ, move_ofReal ι X), move_ofReal ι X) - move_ofReal ι X
    have hs : ball (y : ℂ) (q⁻¹ / 4) ⊆ ball 0 (3 / 4 * q⁻¹) := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_inv] at hy; linarith
    have hTm : ∀ ζ ∈ ball (y : ℂ) (q⁻¹ / 4), ‖T (ζ, move_ofReal ι X)‖ ≤ q⁻¹ := fun ζ hζ =>
      (hT.sol (ζ, move_ofReal ι X) ⟨hs hζ, hS2 hX⟩).1
    have hTm' : ∀ ζ ∈ ball (y : ℂ) (q⁻¹ / 4), T (ζ, move_ofReal ι X) ∈ ball (0 : ℂ) (4 * q⁻¹) :=
      fun ζ hζ => mem_ball_zero_iff.2 ((hTm ζ hζ).trans_lt (by linarith))
    have hfd : DifferentiableOn ℂ f (ball (y : ℂ) (q⁻¹ / 4)) := by
      refine DifferentiableOn.sub_const ?_ _
      refine h.hol.comp (f := fun ζ => (T (ζ, move_ofReal ι X), move_ofReal ι X)) ?_
        fun ζ hζ => ⟨hTm' ζ hζ, hS2 hX⟩
      exact (hT.hol.comp (f := fun ζ : ℂ => (ζ, move_ofReal ι X)) (by fun_prop)
        fun ζ hζ => ⟨hs hζ, hS2 hX⟩).prodMk (differentiableOn_const _)
    have hfb : ∀ ζ ∈ ball (y : ℂ) (q⁻¹ / 4), ‖f ζ‖ ≤ Q * q⁻¹ := fun ζ hζ =>
      (h.small _ (hS2 hX) _ (hTm' ζ hζ)).trans (mul_le_mul_of_nonneg_left (hTm ζ hζ) hQ0.le)
    have h1 := move_cauchy (by positivity) hfd hfb
    have h2 := (hfd.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self (by positivity : 0 < q⁻¹ / 4)))).hasDerivAt
    obtain ⟨R, hR, hRb⟩ := move_left_inv ι
    refine ⟨R (deriv f y), ?_, ?_⟩
    · have h0 : HasDerivAt (fun y' : ℝ => f y') (deriv f y) y := by
        have h3 := h2.scomp y (Complex.ofRealCLM.hasDerivAt (x := y))
        rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
        exact h3
      have h3 : HasDerivAt (fun y' : ℝ => R (f y' + move_ofReal ι X)) (R (deriv f y)) y :=
        R.hasFDerivAt.comp_hasDerivAt (f := fun y' : ℝ => f y' + move_ofReal ι X) y
          (h0.add_const _)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy1] with y' hy'
      simp only [f, sub_add_cancel]
      rw [key X hX y' hy', hlink X hX _ (hsize X hX y' hy').1, hR]
    · refine (hRb _).trans ?_
      rw [← norm_deriv_eq_norm_fderiv] at h1
      refine h1.trans ?_
      have h4 : 2 * (Q * q⁻¹) / (q⁻¹ / 4) = 8 * Q := by field_simp; ring
      rw [h4]; linarith
  · -- injectivity
    obtain ⟨hy1, -⟩ := hyr hy
    have hz : W (T (y, move_ofReal ι X), move_ofReal ι X) = move_ofReal ι (Φ (τ y X) X) := by
      rw [key X hX y hy1, hlink X hX _ (hsize X hX y hy1).1]
    have hz' : W (T (y, move_ofReal ι X'), move_ofReal ι X') =
        move_ofReal ι (Φ (τ y X) X) := by
      rw [key X' hX' y hy1, hlink X' hX' _ (hsize X' hX' y hy1).1]
      exact congrArg _ he.symm
    obtain ⟨a1, a2, -, -, -⟩ := hprop X hX y hy1
    obtain ⟨b1, b2, -, -, -⟩ := hprop X' hX' y hy1
    obtain ⟨c1, c2⟩ := move_end hF hQ hq h le_rfl
      (show move_ofReal ι X ∈ move_ctube S (8 * Q)⁻¹ from hX) a1 hz
    obtain ⟨-, d2⟩ := move_end hF hQ hq h le_rfl
      (show move_ofReal ι X' ∈ move_ctube S (8 * Q)⁻¹ from hX') b1 hz'
    have hu := (hT.sol' (y, move_ofReal ι (Φ (τ y X) X))
      ⟨hyb hy1, move_sub (by linarith) c1⟩).2.2.2.1
    have e1 := hu _ a1 (by simp only [c2]; exact a2)
    have e2 := hu _ b1 (by simp only [d2]; exact b2)
    refine move_real_inj ?_
    rw [← c2, ← d2, e1, e2]
  · -- coverage
    obtain ⟨hy1, -⟩ := hyr hy
    have hX4 : move_ofReal ι X ∈ move_ctube S (4 * Q)⁻¹ := move_base (by positivity) hX
    have hX4' : X ∈ rePts (tube S (4 * Q)⁻¹) := hX4
    have hX16 : move_ofReal ι X ∈ move_ctube S (16 * Q)⁻¹ := move_base (by positivity) hX
    obtain ⟨a1, a2, -, -, a5, a6⟩ := hT.sol' (y, move_ofReal ι X) ⟨hyb hy1, hX4⟩
    have hback : ∀ t : ℝ, |t| ≤ q⁻¹ → W (-(t : ℂ), move_ofReal ι X) = move_ofReal ι (Φ (-t) X) ∧
        Φ (-t) X ∈ rePts (tube S (8 * Q)⁻¹) ∧
        W (t, move_ofReal ι (Φ (-t) X)) = move_ofReal ι X := by
      intro t ht
      have h1 := (move_link hF hQ hq h hΦ hX4' (t := -t) (by rwa [abs_neg])).1
      rw [Complex.ofReal_neg] at h1
      have h2 := move_end hF hQ hq h (r := (16 * Q)⁻¹) (by linarith) hX16 (σ := -(t : ℂ))
        (by rwa [norm_neg, Complex.norm_real]) h1
      rw [neg_neg] at h2
      exact ⟨h1, move_sub (by linarith) h2.1, h2.2⟩
    obtain ⟨hre, -⟩ := move_iter_lim (vr := fun x => (move_stepMap
      (fun z : EuclideanSpace ℂ ι => g (WithLp.ofLp z)) E
        ((x : ℂ), (y : ℂ), W (-(x : ℂ), move_ofReal ι X))).re) (fun x hx => by
        obtain ⟨h1, h2, -⟩ := hback x hx
        simp only [h1]
        rw [(move_eq_iff hF hQ hq h hΦ (hS4 h2) hx y).2, Complex.ofReal_re]) a6 a5
    set t := (T' (y, move_ofReal ι X)).re
    rw [hre] at a1 a2
    have ht : |t| ≤ q⁻¹ := by rwa [Complex.norm_real] at a1
    obtain ⟨h1, h2, h3⟩ := hback t ht
    refine ⟨Φ (-t) X, h2, ?_⟩
    have h4 := (hprop _ h2 y hy1).2.2.2.2.1 (t : ℂ) a1 (by simp only [h1] at a2; exact a2)
    rw [key _ h2 y hy1] at h4
    have h5 : t = τ y (Φ (-t) X) := Complex.ofReal_injective h4
    refine move_real_inj ?_
    rw [← h5, ← hlink _ h2 t ht, h3]

private lemma move_exists_aux {Υ : Type} [DecidableEq ι] [TopologicalSpace Υ]
    [SecondCountableTopology Υ] [MeasurableSpace Υ] [BorelSpace Υ] {Q q : ℝ} (hQ : 2 ≤ Q)
    (hq : 4096 * Q ^ 4 ≤ q) {S : Υ → Set (ι → ℂ)} {b : Υ → (ι → ℂ) → ι → ℂ}
    {g : Υ → (ι → ℂ) → ℂ} (hF : ∀ Y, TubeField Q (S Y) (b Y) (g Y))
    (hO : IsOpen {p : (ι → ℂ) × Υ | p.1 ∈ S p.2})
    (hg : Measurable fun p : (ι → ℂ) × Υ => g p.2 p.1) {Φ : ℝ → (ι → ℝ) × Υ → ι → ℝ}
    (hΦm : Measurable fun p : ℝ × ((ι → ℝ) × Υ) => Φ p.1 p.2)
    (hΦ : ∀ Y, RealFlow q (rePts (S Y)) (rePts (tube (S Y) (4 * Q)⁻¹)) (reField (b Y))
      fun t X => Φ t (X, Y)) :
    ∃ τ : ℝ → (ι → ℝ) × Υ → ℝ, (Measurable fun p : ℝ × ((ι → ℝ) × Υ) => τ p.1 p.2) ∧
      ∀ Y, TimeMove q (rePts (S Y)) (rePts (tube (S Y) (8 * Q)⁻¹))
        (fun X => (g Y (cvec X)).re) (fun t X => Φ t (X, Y)) fun y X => τ y (X, Y) := by
  classical
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, hQq, hQT, -, hQ3⟩ := move_size hQ hq
  have hτ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have e128 : (128 * Q)⁻¹ = Q⁻¹ / 128 := by rw [mul_inv]; ring
  have e64 : (64 * Q)⁻¹ = Q⁻¹ / 64 := by rw [mul_inv]; ring
  have e16 : (16 * Q)⁻¹ = Q⁻¹ / 16 := by rw [mul_inv]; ring
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  choose W A E L T T' h hT using fun Y => move_solution (hF Y) hQ hq
  let γ : (ι → ℝ) × Υ → ℝ → ℝ := fun p s => (g p.2 (cvec (Φ s p))).re
  let v : ℝ × ((ι → ℝ) × Υ) → ℝ → ℝ := fun r σ =>
    σ - (∫ s in (0 : ℝ)..σ, pathC (γ r.2) s ^ 2) + r.1 / (1 + r.1 * (g r.2.2 (cvec r.2.1)).re)
  let D : Set (ℝ × ((ι → ℝ) × Υ)) :=
    {r | |r.1| < 3 / 4 * q⁻¹ ∧ r.2.1 ∈ rePts (tube (S r.2.2) (8 * Q)⁻¹)}
  let τ : ℝ → (ι → ℝ) × Υ → ℝ := fun y p =>
    D.indicator (fun r => (T r.2.2 (r.1, move_ofReal ι r.2.1)).re) (y, p)
  -- the values of the time
  have hS4 : ∀ {Y X}, X ∈ rePts (tube (S Y) (8 * Q)⁻¹) → X ∈ rePts (tube (S Y) (4 * Q)⁻¹) :=
    fun hX => move_sub (by linarith) hX
  have hS2 : ∀ {Y X}, X ∈ rePts (tube (S Y) (8 * Q)⁻¹) →
      move_ofReal ι X ∈ move_ctube (S Y) (2 * Q)⁻¹ := fun {Y X} hX =>
    move_sub (r := (8 * Q)⁻¹) (by linarith) hX
  have hyb : ∀ {y : ℝ}, |y| < 3 / 4 * q⁻¹ → (y : ℂ) ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) := fun hy => by
    rwa [mem_ball_zero_iff, Complex.norm_real]
  have key : ∀ Y X, X ∈ rePts (tube (S Y) (8 * Q)⁻¹) → ∀ y : ℝ, |y| < 3 / 4 * q⁻¹ →
      T Y (y, move_ofReal ι X) = (τ y (X, Y) : ℂ) ∧
        Tendsto (fun n => (v (y, X, Y))^[n] 0) atTop (nhds (τ y (X, Y))) := by
    intro Y X hX y hy
    have hr : ((y, X, Y) : ℝ × ((ι → ℝ) × Υ)) ∈ D := ⟨hy, hX⟩
    have hτe : τ y (X, Y) = (T Y (y, move_ofReal ι X)).re := indicator_of_mem hr _
    obtain ⟨-, -, -, -, -, h6, h7⟩ := (hT Y).sol (y, move_ofReal ι X) ⟨hyb hy, hS2 hX⟩
    rw [hτe]
    exact move_iter_lim (vr := v (y, X, Y)) (fun x hx =>
      (move_eq_iff (hF Y) hQ hq (h Y) (hΦ Y) (hS4 hX) hx y).2) h7 h6
  -- measurability
  have hDo : IsOpen D := by
    have h1 : IsOpen {p : (ι → ℝ) × Υ | p.1 ∈ rePts (tube (S p.2) (8 * Q)⁻¹)} := by
      have h1 : {p : (ι → ℝ) × Υ | p.1 ∈ rePts (tube (S p.2) (8 * Q)⁻¹)} =
          ⋃ v ∈ {v : ι → ℂ | vlen v < (8 * Q)⁻¹},
          (fun p : (ι → ℝ) × Υ => (cvec p.1 - v, p.2)) ⁻¹' {p : (ι → ℂ) × Υ | p.1 ∈ S p.2} := by
        ext p
        simp only [rePts, tube, mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop]
        constructor
        · rintro ⟨Z₀, h0, h⟩
          exact ⟨cvec p.1 - Z₀, h, by rwa [sub_sub_cancel]⟩
        · rintro ⟨v, hv, h⟩
          exact ⟨_, h, by rwa [sub_sub_cancel]⟩
      rw [h1]
      exact isOpen_biUnion fun v _ => hO.preimage
        (((move_cvec_cont.comp continuous_fst).sub continuous_const).prodMk continuous_snd)
    exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (h1.preimage continuous_snd)
  have hγm : Measurable fun x : ((ι → ℝ) × Υ) × ℝ => γ x.1 x.2 :=
    Complex.measurable_re.comp (hg.comp ((move_cvec_cont.measurable.comp (hΦm.comp
      (measurable_snd.prodMk measurable_fst))).prodMk (measurable_snd.comp measurable_fst)))
  have hcm : Measurable fun x : ((ι → ℝ) × Υ) × ℝ => pathC (γ x.1) x.2 ^ 2 := by
    unfold pathC
    exact (Real.measurable_exp.comp (move_meas_integral hγm).neg).pow_const 2
  have hvm : Measurable fun x : (ℝ × ((ι → ℝ) × Υ)) × ℝ => v x.1 x.2 := by
    have h1 : Measurable fun x : (ℝ × ((ι → ℝ) × Υ)) × ℝ =>
        ∫ s in (0 : ℝ)..x.2, pathC (γ x.1.2) s ^ 2 :=
      (move_meas_integral (f := fun p s => pathC (γ p) s ^ 2) hcm).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun x : (ℝ × ((ι → ℝ) × Υ)) × ℝ => (g x.1.2.2 (cvec x.1.2.1)).re :=
      Complex.measurable_re.comp (hg.comp ((move_cvec_cont.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have h3 : Measurable fun x : (ℝ × ((ι → ℝ) × Υ)) × ℝ => x.1.1 :=
      measurable_fst.comp measurable_fst
    exact (measurable_snd.sub h1).add (h3.div ((h3.mul h2).const_add 1))
  have hitm : ∀ n, Measurable fun r => (v r)^[n] 0 := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hvm.comp (measurable_id.prodMk ih)
  have hτm : Measurable fun p : ℝ × ((ι → ℝ) × Υ) => τ p.1 p.2 := by
    refine measurable_of_tendsto_metrizable (f := fun n => D.indicator fun r => (v r)^[n] 0)
      (fun n => (hitm n).indicator hDo.measurableSet) (tendsto_pi_nhds.2 fun r => ?_)
    obtain ⟨y, X, Y⟩ := r
    by_cases hr : ((y, X, Y) : ℝ × ((ι → ℝ) × Υ)) ∈ D
    · simp only [indicator_of_mem hr]
      exact (key Y X hr.2 y hr.1).2
    · have : τ y (X, Y) = 0 := indicator_of_notMem hr _
      simp only [indicator_of_notMem hr, this]
      exact tendsto_const_nhds
  refine ⟨τ, hτm, fun Y => ?_⟩
  exact move_timeMove hQ hq (hF Y) (hΦ Y) (h Y) (hT Y)
    (hτm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    fun X hX y hy => (key Y X hX y hy).1

/-! ### The Jacobian -/

/-- The log Jacobian (29.8) [eq:P33] at complex fields, from the time `T` and the integral `L` of
the divergence. -/
def move_logJac (b : (ι → ℂ) → ι → ℂ) (T L : ℂ × EuclideanSpace ℂ ι → ℂ) (y : ℂ)
    (Z : EuclideanSpace ℂ ι) : ℂ :=
  L (T (y, Z), Z) + Complex.log (1 + fderiv ℂ (fun Z => T (y, Z)) Z (move_cfield b Z))

section Jacobian

variable [DecidableEq ι] {Q q : ℝ} {S : Set (ι → ℂ)} {b : (ι → ℂ) → ι → ℂ} {g : (ι → ℂ) → ℂ}
  {Φ : ℝ → (ι → ℝ) → ι → ℝ} {τ : ℝ → (ι → ℝ) → ℝ}
  {W : ℂ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {A E L T T' : ℂ × EuclideanSpace ℂ ι → ℂ}

local notation "G₀" => fun z : EuclideanSpace ℂ ι => g (WithLp.ofLp z)
local notation "l₀" => fun z : EuclideanSpace ℂ ι => holDiv b (WithLp.ofLp z)

private lemma move_jac_hol (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    (hT : Move_Times Q q (move_ctube S (2 * Q)⁻¹) (move_ctube S (4 * Q)⁻¹) G₀ W E T T') {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) (3 / 4 * q⁻¹)) :
    DifferentiableOn ℂ (move_logJac b T L y) (move_ctube S (4 * Q)⁻¹) ∧
      ∀ Z ∈ move_ctube S (4 * Q)⁻¹, ‖move_logJac b T L y Z‖ ≤ q * ‖y‖ ∧
        ‖fderiv ℂ (fun Z => T (y, Z)) Z (move_cfield b Z)‖ ≤ 1 / 2 := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, hQq, hQT, -, hQ3⟩ := move_size hQ hq
  obtain ⟨⟨hB, hBb⟩, -, -⟩ := move_data hF hQ hq
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have hτ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  have hOO : move_ctube S (4 * Q)⁻¹ ⊆ move_ctube S (2 * Q)⁻¹ :=
    fun z hz => move_sub (by linarith) hz
  have hOQ : move_ctube S (4 * Q)⁻¹ ⊆ move_ctube S Q⁻¹ := fun z hz => move_sub (by linarith) hz
  have hyn : ‖y‖ ≤ q⁻¹ := by rw [mem_ball_zero_iff] at hy; linarith
  have hsol := fun Z (hZ : Z ∈ move_ctube S (2 * Q)⁻¹) => hT.sol (y, Z) ⟨hy, hZ⟩
  have hTd : DifferentiableOn ℂ (fun Z => T (y, Z)) (move_ctube S (2 * Q)⁻¹) :=
    hT.hol.comp (f := fun Z : EuclideanSpace ℂ ι => (y, Z)) (by fun_prop) fun Z hZ => ⟨hy, hZ⟩
  have hTb : ∀ Z ∈ move_ctube S (2 * Q)⁻¹, T (y, Z) ∈ ball (0 : ℂ) (4 * q⁻¹) := fun Z hZ =>
    mem_ball_zero_iff.2 ((hsol Z hZ).1.trans_lt (by linarith))
  have hD : ∀ Z ∈ move_ctube S (4 * Q)⁻¹,
      ‖fderiv ℂ (fun Z => T (y, Z)) Z (move_cfield b Z)‖ ≤ ‖y‖ / 4 := by
    intro Z hZ
    have hs : ball Z (4 * Q)⁻¹ ⊆ move_ctube S (2 * Q)⁻¹ := fun z hz =>
      move_near (by linarith) hZ (mem_ball_iff_norm.1 hz)
    have h1 := move_cauchy (f := fun Z => T (y, Z) - y) (C := 5 * (4 * Q) * ‖y‖ ^ 2)
      (by positivity) ((hTd.mono hs).sub_const y) fun z hz => (hsol z (hs hz)).2.2.1
    rw [fderiv_sub_const] at h1
    refine (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans ?_
    have h2 := hBb Z (hOQ hZ)
    have h3 : 2 * (5 * (4 * Q) * ‖y‖ ^ 2) / (4 * Q)⁻¹ = 160 * Q ^ 2 * ‖y‖ ^ 2 := by
      rw [div_inv_eq_mul]; ring
    rw [h3]
    calc _ ≤ 160 * Q ^ 2 * ‖y‖ ^ 2 * Q := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 160 * Q ^ 3 * ‖y‖ * ‖y‖ := by ring
      _ ≤ 160 * Q ^ 3 * q⁻¹ * ‖y‖ := by gcongr
      _ ≤ 1 / 4 * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      _ = ‖y‖ / 4 := by ring
  have hy1 : ‖y‖ ≤ 1 := hyn.trans (inv_le_one_of_one_le₀ (by linarith))
  have hD1 : ∀ Z ∈ move_ctube S (4 * Q)⁻¹,
      ‖fderiv ℂ (fun Z => T (y, Z)) Z (move_cfield b Z)‖ ≤ 1 / 2 := fun Z hZ =>
    (hD Z hZ).trans (by linarith)
  refine ⟨?_, fun Z hZ => ⟨?_, hD1 Z hZ⟩⟩
  · have h1 : DifferentiableOn ℂ (fun Z => L (T (y, Z), Z)) (move_ctube S (4 * Q)⁻¹) :=
      h.hol_L.comp (f := fun Z => (T (y, Z), Z)) ((hTd.mono hOO).prodMk differentiableOn_id)
        fun Z hZ => ⟨hTb Z (hOO hZ), hOO hZ⟩
    have h2 := move_fderiv (move_tube_open' S (2 * Q)⁻¹) hTd fun Z hZ => (hsol Z hZ).1
    have h3 : DifferentiableOn ℂ (fun Z => fderiv ℂ (fun Z => T (y, Z)) Z (move_cfield b Z))
        (move_ctube S (4 * Q)⁻¹) :=
      h2.comp (f := fun Z => (Z, move_cfield b Z)) (differentiableOn_id.prodMk (hB.mono hOQ))
        fun Z hZ => ⟨hOO hZ, mem_univ _⟩
    refine h1.add ((h3.const_add 1).clog fun Z hZ => ?_)
    exact Complex.mem_slitPlane_of_norm_lt_one ((hD1 Z hZ).trans_lt (by norm_num))
  · have h1 := h.small_L Z (hOO hZ) _ (hTb Z (hOO hZ))
    have h2 := mul_le_mul_of_nonneg_left (hsol Z (hOO hZ)).2.2.2.1 hQ0.le
    have h3 := Complex.norm_log_one_add_half_le_self (hD1 Z hZ)
    have h4 := hD Z hZ
    have h5 : (2 * Q + 1) * ‖y‖ ≤ q * ‖y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
    refine (norm_add_le _ _).trans ?_
    simp only at h2
    linarith [norm_nonneg y]

/-- A given real time change is the complex solution at real points. -/
private lemma move_given (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    (hΦ : RealFlow q (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ)
    (hT : Move_Times Q q (move_ctube S (2 * Q)⁻¹) (move_ctube S (4 * Q)⁻¹) G₀ W E T T')
    (hτ : TimeMove q (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ)
    {X : ι → ℝ} (hX : X ∈ rePts (tube S (8 * Q)⁻¹)) {y : ℝ} (hy : |y| ≤ (2 * q)⁻¹) :
    (y : ℂ) ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) ∧ |τ y X| < q⁻¹ ∧
      T (y, move_ofReal ι X) = (τ y X : ℂ) := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hq0, -, -, -, -⟩ := move_size hQ hq
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have hτ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  have hy' : |y| ≤ q⁻¹ / 2 := by rw [mul_inv] at hy; linarith
  have hyb : (y : ℂ) ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h1 : |τ y X| ≤ 3 / 4 * q⁻¹ := by
    have h2 := hτ.time_close X hX y hy
    have h3 : q * y ^ 2 ≤ q⁻¹ / 4 := by
      rw [← sq_abs]
      calc q * |y| ^ 2 ≤ q * (q⁻¹ / 2) ^ 2 := by gcongr
        _ = q⁻¹ / 4 := by field_simp; ring
    have h4 := norm_le_norm_add_norm_sub' (τ y X) y
    simp only [Real.norm_eq_abs] at h4
    linarith
  have hlt : |τ y X| < q⁻¹ := by linarith
  refine ⟨hyb, hlt, ((hT.sol (y, move_ofReal ι X) ⟨hyb, ?_⟩).2.2.2.2.1 _ ?_ ?_).symm⟩
  · exact move_sub (r := (8 * Q)⁻¹) (by linarith) hX
  · rw [Complex.norm_real]; exact hlt.le
  · exact (move_eq_iff hF hQ hq h hΦ (move_sub (by linarith) hX) hlt.le y).1.2
      (hτ.time_eq X hX y hy).2

private lemma move_jac_real (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    (hΦ : RealFlow q (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ)
    (hT : Move_Times Q q (move_ctube S (2 * Q)⁻¹) (move_ctube S (4 * Q)⁻¹) G₀ W E T T')
    (hτ : TimeMove q (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ)
    {X : ι → ℝ} (hX : X ∈ rePts (tube S (8 * Q)⁻¹)) {y : ℝ} (hy : |y| ≤ (2 * q)⁻¹) :
    DifferentiableAt ℝ (τ y) X ∧ |fderiv ℝ (τ y) X (reField b X)| ≤ 1 / 2 ∧
      move_logJac b T L y (move_ofReal ι X) = (logJac (reField b) Φ τ y X : ℂ) := by
  have hQ0 : 0 < Q := by linarith
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  obtain ⟨hyb, hlt, hTτ⟩ := move_given hF hQ hq h hΦ hT hτ hX hy
  have hX4 : X ∈ rePts (tube S (4 * Q)⁻¹) := move_sub (by linarith) hX
  have hX4' : move_ofReal ι X ∈ move_ctube S (4 * Q)⁻¹ := hX4
  have hX2 : move_ofReal ι X ∈ move_ctube S (2 * Q)⁻¹ := move_sub (by linarith) hX4
  have hTd : DifferentiableOn ℂ (fun Z => T (y, Z)) (move_ctube S (2 * Q)⁻¹) :=
    hT.hol.comp (f := fun Z : EuclideanSpace ℂ ι => ((y : ℂ), Z)) (by fun_prop)
      fun Z hZ => ⟨hyb, hZ⟩
  have h1 := (hTd.differentiableAt ((move_tube_open' S _).mem_nhds hX2)).hasFDerivAt
  have h2 : HasFDerivAt (fun Y : ι → ℝ => T (y, move_ofReal ι Y))
      (((fderiv ℂ (fun Z => T (y, Z)) (move_ofReal ι X)).restrictScalars ℝ).comp
        (move_ofReal ι)) X :=
    (h1.restrictScalars ℝ).comp X (move_ofReal ι).hasFDerivAt
  have hev : ∀ᶠ Y in nhds X, T (y, move_ofReal ι Y) = (τ y Y : ℂ) := by
    filter_upwards [(move_rePts_open S _).mem_nhds hX] with Y hY using
      (move_given hF hQ hq h hΦ hT hτ hY hy).2.2
  have h3 : HasFDerivAt (τ y) (Complex.reCLM.comp (((fderiv ℂ (fun Z => T (y, Z))
      (move_ofReal ι X)).restrictScalars ℝ).comp (move_ofReal ι))) X := by
    refine (Complex.reCLM.hasFDerivAt.comp X h2).congr_of_eventuallyEq ?_
    filter_upwards [hev] with Y hY
    simp [hY]
  have h4 : HasFDerivAt (fun Y => (τ y Y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (τ y) X)) X :=
    Complex.ofRealCLM.hasFDerivAt.comp X h3.differentiableAt.hasFDerivAt
  have h5 := h2.unique (h4.congr_of_eventuallyEq hev)
  have hB := (move_at_real hF (X := X) (move_sub (by linarith) hX)).1
  have h6 : fderiv ℂ (fun Z => T (y, Z)) (move_ofReal ι X) (move_cfield b (move_ofReal ι X)) =
      ((fderiv ℝ (τ y) X (reField b X) : ℝ) : ℂ) := by
    rw [hB]
    exact congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (reField b X)) h5
  have h7 := ((move_jac_hol hF hQ hq h hT hyb).2 _ hX4').2
  rw [h6, Complex.norm_real, Real.norm_eq_abs] at h7
  refine ⟨h3.differentiableAt, h7, ?_⟩
  rw [move_logJac, h6, hTτ, (move_link hF hQ hq h hΦ hX4 hlt.le).2.2.2.1, logJac,
    Complex.ofReal_add, Complex.ofReal_log (by linarith [(abs_le.1 h7).1])]
  push_cast
  rfl

/-- The derivative of the map at the time of (29.7) [eq:P32], and its Gaussian Jacobian
(29.8) [eq:P33]. -/
private lemma move_deriv (hF : TubeField Q S b g) (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    (h : Move_Flow Q (4 * q⁻¹) (move_ctube S (2 * Q)⁻¹) (move_cfield b) G₀ l₀ W A E L)
    (hΦ : RealFlow q (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ)
    (hT : Move_Times Q q (move_ctube S (2 * Q)⁻¹) (move_ctube S (4 * Q)⁻¹) G₀ W E T T')
    (hτ : TimeMove q (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ)
    (hfl : ∀ t : ℝ, |t| ≤ q⁻¹ → ∀ X ∈ rePts (tube S (4 * Q)⁻¹),
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivAt (Φ t) D X ∧
        D.det = Real.exp (∫ s in (0 : ℝ)..t,
          ∑ i, fderiv ℝ (reField b) (Φ s X) (Pi.single i 1) i) ∧
        D (reField b X) = reField b (Φ t X))
    {X : ι → ℝ} (hX : X ∈ rePts (tube S (8 * Q)⁻¹)) {y : ℝ} (hy : |y| ≤ (2 * q)⁻¹) :
    ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivAt (fun X => Φ (τ y X) X) D X ∧
      |D.det| * Real.exp (((∑ i, X i ^ 2) - ∑ i, Φ (τ y X) X i ^ 2) / 2) =
        Real.exp (logJac (reField b) Φ τ y X) := by
  have hQ0 : 0 < Q := by linarith
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  obtain ⟨hq0, -, -, -, -⟩ := move_size hQ hq
  have hτ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  obtain ⟨hyb, hlt, hTτ⟩ := move_given hF hQ hq h hΦ hT hτ hX hy
  obtain ⟨hd, hd1, -⟩ := move_jac_real hF hQ hq h hΦ hT hτ hX hy
  have hX4 : X ∈ rePts (tube S (4 * Q)⁻¹) := move_sub (by linarith) hX
  have hX2 : move_ofReal ι X ∈ move_ctube S (2 * Q)⁻¹ := move_sub (by linarith) hX4
  set t := τ y X with ht
  obtain ⟨D, hD, hDdet, hDb⟩ := hfl t hlt.le X hX4
  -- the flow is differentiable in the time and the start together
  obtain ⟨R, hR, -⟩ := move_left_inv ι
  have hjoint : DifferentiableAt ℝ (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) (t, X) := by
    have h1 : DifferentiableAt ℂ W ((t : ℂ), move_ofReal ι X) :=
      h.hol.differentiableAt ((isOpen_ball.prod (move_tube_open' S _)).mem_nhds
        ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith, hX2⟩)
    let J : ℝ × (ι → ℝ) →L[ℝ] ℂ × EuclideanSpace ℂ ι :=
      Complex.ofRealCLM.prodMap (move_ofReal ι)
    have h2 : HasFDerivAt (fun p : ℝ × (ι → ℝ) => R (W (J p)))
        (R.comp (((fderiv ℂ W ((t : ℂ), move_ofReal ι X)).restrictScalars ℝ).comp J)) (t, X) :=
      R.hasFDerivAt.comp (t, X) ((h1.hasFDerivAt.restrictScalars ℝ).comp (t, X) J.hasFDerivAt)
    refine (h2.congr_of_eventuallyEq ?_).differentiableAt
    have h3 : IsOpen {p : ℝ × (ι → ℝ) | |p.1| < q⁻¹ ∧ p.2 ∈ rePts (tube S (4 * Q)⁻¹)} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((move_rePts_open S _).preimage continuous_snd)
    filter_upwards [h3.mem_nhds ⟨hlt, hX4⟩] with p hp
    have h4 : W (J p) = move_ofReal ι (Φ p.1 p.2) := (move_link hF hQ hq h hΦ hp.2 hp.1.le).1
    rw [h4, hR]
  set M := fderiv ℝ (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) (t, X) with hM
  have hMd : HasFDerivAt (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) M (t, X) := hjoint.hasFDerivAt
  have hM2 : ∀ v, M (0, v) = D v := by
    intro v
    have h1 : HasFDerivAt (Φ t) (M.comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))) X :=
      hMd.comp X (hasFDerivAt_prodMk_right t X)
    exact congrArg (fun D : (ι → ℝ) →L[ℝ] ι → ℝ => D v) (h1.unique hD)
  have hM1 : ∀ a : ℝ, M (a, 0) = a • reField b (Φ t X) := by
    intro a
    have h1 : HasFDerivAt (fun s => Φ s X) (M.comp (ContinuousLinearMap.inl ℝ ℝ (ι → ℝ))) t :=
      HasFDerivAt.comp (g := fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) (f := fun s => (s, X)) t hMd
        (hasFDerivAt_prodMk_left t X)
    have h2 := h1.unique (hΦ.deriv X hX4 t hlt.le).hasFDerivAt
    have h3 := congrArg (fun D : ℝ →L[ℝ] ι → ℝ => D a) h2
    simpa using h3
  let N : (ι → ℝ) →L[ℝ] ι → ℝ := ContinuousLinearMap.id ℝ _ +
    (fderiv ℝ (τ y) X).smulRight (reField b X)
  have hΘ : HasFDerivAt (fun X => Φ (τ y X) X) (D.comp N) X := by
    have h1 : HasFDerivAt (fun X => (τ y X, X))
        ((fderiv ℝ (τ y) X).prod (ContinuousLinearMap.id ℝ _)) X :=
      hd.hasFDerivAt.prodMk (hasFDerivAt_id X)
    have h2 : HasFDerivAt (fun X => Φ (τ y X) X)
        (M.comp ((fderiv ℝ (τ y) X).prod (ContinuousLinearMap.id ℝ _))) X :=
      HasFDerivAt.comp (g := fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) (f := fun X => (τ y X, X)) X hMd h1
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h3 : ((fderiv ℝ (τ y) X v, v) : ℝ × (ι → ℝ)) = (fderiv ℝ (τ y) X v, 0) + (0, v) := by simp
    change M (fderiv ℝ (τ y) X v, v) = D (v + fderiv ℝ (τ y) X v • reField b X)
    rw [h3, map_add, hM1, hM2, map_add, map_smul, hDb, add_comm]
  have hN : N.det = 1 + fderiv ℝ (τ y) X (reField b X) :=
    LinearMap.transvection.det (fderiv ℝ (τ y) X).toLinearMap (reField b X)
  have hdet : (D.comp N).det = D.det * (1 + fderiv ℝ (τ y) X (reField b X)) := by
    rw [← hN]; exact LinearMap.det_comp _ _
  have hpos : 0 < 1 + fderiv ℝ (τ y) X (reField b X) := by linarith [(abs_le.1 hd1).1]
  refine ⟨D.comp N, hΘ, ?_⟩
  -- the Gaussian weight
  have hst : ∀ s ∈ uIcc 0 t, |s| ≤ q⁻¹ := fun s hs =>
    (by simpa using abs_sub_left_of_mem_uIcc hs : |s| ≤ |t|).trans hlt.le
  have hcoord : ∀ s ∈ uIcc 0 t, ∀ i, HasDerivAt (fun s => Φ s X i) (reField b (Φ s X) i) s :=
    fun s hs i => hasDerivAt_pi.1 (hΦ.deriv X hX4 s (hst s hs)) i
  have hsq : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => ((∑ i, X i ^ 2) - ∑ i, Φ s X i ^ 2) / 2)
      (-∑ i, Φ s X i * reField b (Φ s X) i) s := by
    intro s hs
    have h1 := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hcoord s hs i).fun_pow 2).const_sub (∑ i, X i ^ 2)).div_const 2
    refine h1.congr_deriv ?_
    rw [neg_div, Finset.sum_div]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    push_cast; ring
  have hΦc : ContinuousOn (fun s => Φ s X) (uIcc 0 t) := fun s hs =>
    (hΦ.deriv X hX4 s (hst s hs)).continuousAt.continuousWithinAt
  have hbc : ContinuousOn (fun s => reField b (Φ s X)) (uIcc 0 t) := by
    intro s hs
    refine ContinuousAt.comp_continuousWithinAt (g := reField b) ?_ (hΦc s hs)
    exact (move_at_real hF (move_sub (by linarith)
      (move_link hF hQ hq h hΦ hX4 (hst s hs)).2.1)).2.2.1.continuousAt
  have hsqi : IntervalIntegrable (fun s => ∑ i, Φ s X i * reField b (Φ s X) i) volume 0 t :=
    (continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hΦc).mul
      ((continuous_apply i).comp_continuousOn hbc)).intervalIntegrable
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq hsqi.neg
  rw [hΦ.zero X hX4, sub_self, zero_div, sub_zero] at h1
  have h2 := (move_link hF hQ hq h hΦ hX4 hlt.le).2.2.2.2
  have h3 : ∫ s in (0 : ℝ)..t, ∑ i, fderiv ℝ (reField b) (Φ s X) (Pi.single i 1) i =
      (∫ s in (0 : ℝ)..t, gaussDiv (reField b) (Φ s X)) +
        ∫ s in (0 : ℝ)..t, ∑ i, Φ s X i * reField b (Φ s X) i := by
    rw [← intervalIntegral.integral_add h2 hsqi]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [gaussDiv, Finset.sum_sub_distrib, sub_add_cancel]
  rw [intervalIntegral.integral_neg] at h1
  rw [hdet, abs_mul, abs_of_pos hpos, hDdet, abs_of_pos (Real.exp_pos _), h3, ← h1, logJac,
    Real.exp_add (∫ s in (0 : ℝ)..τ y X, gaussDiv (reField b) (Φ s X)) (Real.log _),
    Real.exp_log hpos,
    mul_right_comm, ← Real.exp_add]
  congr 2
  ring

end Jacobian

/-! ### The holomorphic inverse -/

private lemma move_inverse_aux [DecidableEq ι] {Q q : ℝ} (hQ : 2 ≤ Q) (hq : 4096 * Q ^ 4 ≤ q)
    {S : Set (ι → ℂ)} {b : (ι → ℂ) → ι → ℂ} {g : (ι → ℂ) → ℂ} (hF : TubeField Q S b g)
    {Φ : ℝ → (ι → ℝ) → ι → ℝ}
    (hΦ : RealFlow q (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ) {τ : ℝ → (ι → ℝ) → ℝ}
    (hτ : TimeMove q (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ)
    {y : ℝ} (hy : |y| ≤ (2 * q)⁻¹) : ∃ (Ψ : (ι → ℂ) → ι → ℂ) (Λ : (ι → ℂ) → ℂ),
      DifferentiableOn ℂ Ψ (tube S (16 * Q)⁻¹) ∧ DifferentiableOn ℂ Λ (tube S (16 * Q)⁻¹) ∧
      (∀ Z ∈ tube S (16 * Q)⁻¹, vlen (Ψ Z - Z) ≤ q * |y| ∧ ‖Λ Z‖ ≤ q * |y|) ∧
      ∀ X ∈ rePts S, Ψ (cvec (Φ (τ y X) X)) = cvec X ∧
        Λ (cvec (Φ (τ y X) X)) = ((-logJac (reField b) Φ τ y X : ℝ) : ℂ) := by
  have hQ0 : 0 < Q := by linarith
  have hQi : 0 < Q⁻¹ := inv_pos.2 hQ0
  obtain ⟨hq0, hQq, hQT, -, -⟩ := move_size hQ hq
  have hτ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have e128 : (128 * Q)⁻¹ = Q⁻¹ / 128 := by rw [mul_inv]; ring
  have e64 : (64 * Q)⁻¹ = Q⁻¹ / 64 := by rw [mul_inv]; ring
  have e16 : (16 * Q)⁻¹ = Q⁻¹ / 16 := by rw [mul_inv]; ring
  have e8 : (8 * Q)⁻¹ = Q⁻¹ / 8 := by rw [mul_inv]; ring
  have e4 : (4 * Q)⁻¹ = Q⁻¹ / 4 := by rw [mul_inv]; ring
  have e2 : (2 * Q)⁻¹ = Q⁻¹ / 2 := by rw [mul_inv]; ring
  obtain ⟨W, A, E, L, T, T', h, hT⟩ := move_solution hF hQ hq
  have hyb : (y : ℂ) ∈ ball (0 : ℂ) (3 / 4 * q⁻¹) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_inv] at hy; linarith
  obtain ⟨hJ, hJb⟩ := move_jac_hol hF hQ hq h hT hyb
  let V := EuclideanSpace ℂ ι
  let e := EuclideanSpace.equiv ι ℂ
  let U : Set V := move_ctube S (16 * Q)⁻¹
  have hU4 : U ⊆ move_ctube S (4 * Q)⁻¹ := fun z hz => move_sub (by linarith) hz
  have hU2 : U ⊆ move_ctube S (2 * Q)⁻¹ := fun z hz => move_sub (by linarith) hz
  have hsol := fun z (hz : z ∈ U) => hT.sol' ((y : ℂ), z) ⟨hyb, hU4 hz⟩
  have hTb : ∀ z ∈ U, -T' (y, z) ∈ ball (0 : ℂ) (4 * q⁻¹) := fun z hz => by
    rw [mem_ball_zero_iff, norm_neg]; exact (hsol z hz).1.trans_lt (by linarith)
  let P : V → V := fun z => W (-T' (y, z), z)
  have hPd : DifferentiableOn ℂ P U := by
    refine h.hol.comp (f := fun z : V => (-T' ((y : ℂ), z), z)) ?_ fun z hz => ⟨hTb z hz, hU2 hz⟩
    exact ((hT.hol'.comp (f := fun z : V => ((y : ℂ), z)) (by fun_prop)
      fun z hz => ⟨hyb, hU4 hz⟩).neg).prodMk differentiableOn_id
  have hPs : ∀ z ∈ U, ‖P z - z‖ ≤ Q * (2 * |y|) := fun z hz => by
    have h1 := h.small z (hU2 hz) _ (hTb z hz)
    rw [norm_neg] at h1
    have h2 := (hsol z hz).2.2.1
    simp only [Complex.norm_real, Real.norm_eq_abs] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hQ0.le)
  have hPm : MapsTo P U (move_ctube S (4 * Q)⁻¹) := fun z hz => by
    have h1 := h.small z (hU2 hz) _ (hTb z hz)
    have h2 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 (hTb z hz)).le hQ0.le
    exact move_near (r := (16 * Q)⁻¹) (r' := (8 * Q)⁻¹) (by linarith) hz (by
      change ‖W (-T' (y, z), z) - z‖ < _
      linarith)
  have hes : MapsTo e.symm (tube S (16 * Q)⁻¹) U := fun Z hZ => hZ
  have hPd' := hPd.comp e.symm.differentiable.differentiableOn hes
  refine ⟨fun Z => e (P (e.symm Z)), fun Z => -move_logJac b T L y (P (e.symm Z)),
    e.differentiable.comp_differentiableOn hPd', (hJ.comp hPd' (hPm.comp hes)).neg,
    fun Z hZ => ⟨?_, ?_⟩, fun X hX => ?_⟩
  · have h1 := hPs _ (hes hZ)
    rw [← move_vlen] at h1
    refine h1.trans ?_
    have : 2 * Q * |y| ≤ q * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
    linarith
  · rw [norm_neg]
    simpa using (hJb _ (hPm (hes hZ))).1
  · have hX8 : X ∈ rePts (tube S (8 * Q)⁻¹) :=
      move_base (z := move_ofReal ι X) (by positivity) hX
    have hX32 : move_ofReal ι X ∈ move_ctube S (32 * Q)⁻¹ := move_base (by positivity) hX
    have e32 : (32 * Q)⁻¹ = Q⁻¹ / 32 := by rw [mul_inv]; ring
    obtain ⟨-, hlt, hTτ⟩ := move_given hF hQ hq h hΦ hT hτ hX8 hy
    have hz := (move_link hF hQ hq h hΦ (move_sub (by linarith) hX8) hlt.le).1
    obtain ⟨c1, c2⟩ := move_end hF hQ hq h (r := (32 * Q)⁻¹) (by linarith) hX32
      (by rw [Complex.norm_real]; exact hlt.le) hz
    have hzU : move_ofReal ι (Φ (τ y X) X) ∈ U := move_sub (by linarith) c1
    have hEq := (hT.sol ((y : ℂ), move_ofReal ι X) ⟨hyb, move_sub (by linarith) hX8⟩).2.1
    rw [hTτ] at hEq
    have h1 := (hsol _ hzU).2.2.2.1 (τ y X : ℂ) (by rw [Complex.norm_real]; exact hlt.le)
      (by simp only [c2]; exact hEq)
    have hP : P (move_ofReal ι (Φ (τ y X) X)) = move_ofReal ι X := by
      change W (-T' (y, _), _) = _
      rw [← h1, c2]
    have he : e.symm (cvec (Φ (τ y X) X)) = move_ofReal ι (Φ (τ y X) X) := rfl
    simp only [he, hP]
    refine ⟨rfl, ?_⟩
    rw [(move_jac_real hF hQ hq h hΦ hT hτ hX8 hy).2.2, Complex.ofReal_neg]

private lemma move_pow {Q : ℝ} {ℓ : ℕ} (hℓ : 16 ≤ ℓ) (hQ : 2 ≤ Q) : 4096 * Q ^ 4 ≤ Q ^ ℓ :=
  calc 4096 * Q ^ 4 = 2 ^ 12 * Q ^ 4 := by norm_num
    _ ≤ Q ^ 12 * Q ^ 4 := by gcongr
    _ = Q ^ 16 := by ring
    _ ≤ Q ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ

end Proofs

/-! ### The time change, its density and its inverse -/

/-- Existence of the time change, §29.3 [sub:map-3], jointly measurable in a parameter. -/
theorem move_exists : ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (ι Υ : Type) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Υ] [SecondCountableTopology Υ] [MeasurableSpace Υ] [BorelSpace Υ] (Q : ℝ),
    2 ≤ Q → ∀ (S : Υ → Set (ι → ℂ)) (b : Υ → (ι → ℂ) → ι → ℂ) (g : Υ → (ι → ℂ) → ℂ),
    (∀ Y, TubeField Q (S Y) (b Y) (g Y)) → IsOpen {p : (ι → ℂ) × Υ | p.1 ∈ S p.2} →
    (Measurable fun p : (ι → ℂ) × Υ => g p.2 p.1) →
    ∀ Φ : ℝ → (ι → ℝ) × Υ → ι → ℝ, (Measurable fun p : ℝ × ((ι → ℝ) × Υ) => Φ p.1 p.2) →
    (∀ Y, RealFlow (Q ^ ℓ) (rePts (S Y)) (rePts (tube (S Y) (4 * Q)⁻¹)) (reField (b Y))
      fun t X => Φ t (X, Y)) →
    ∃ τ : ℝ → (ι → ℝ) × Υ → ℝ, (Measurable fun p : ℝ × ((ι → ℝ) × Υ) => τ p.1 p.2) ∧
      ∀ Y, TimeMove (Q ^ ℓ) (rePts (S Y)) (rePts (tube (S Y) (8 * Q)⁻¹))
        (fun X => (g Y (cvec X)).re) (fun t X => Φ t (X, Y)) fun y X => τ y (X, Y) := by
  refine ⟨16, fun ℓ hℓ ι Υ _ _ _ _ _ _ Q hQ S b g hF hO hg Φ hΦm hΦ => ?_⟩
  exact move_exists_aux hQ (move_pow hℓ hQ) hF hO hg hΦm hΦ

/-- The change of the Gaussian law under `Θ_y`, (29.8) [eq:P33], with the bound of its
logarithm. -/
theorem move_density : ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (Q : ℝ), 2 ≤ Q → ∀ (S : Set (ι → ℂ)) (b : (ι → ℂ) → ι → ℂ) (g : (ι → ℂ) → ℂ),
    TubeField Q S b g →
    ∀ Φ, RealFlow (Q ^ ℓ) (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ →
    ∀ τ, TimeMove (Q ^ ℓ) (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ →
    ∀ y : ℝ, |y| ≤ (2 * Q ^ ℓ)⁻¹ → (∀ X ∈ rePts (tube S (8 * Q)⁻¹),
        DifferentiableAt ℝ (τ y) X ∧ |fderiv ℝ (τ y) X (reField b X)| ≤ 1 / 2 ∧
        |logJac (reField b) Φ τ y X| ≤ Q ^ ℓ * |y|) ∧
      ∀ A ⊆ rePts (tube S (8 * Q)⁻¹), MeasurableSet A →
        stdGauss ι ((fun X => Φ (τ y X) X) '' A) =
          ∫⁻ X in A, ENNReal.ofReal (Real.exp (logJac (reField b) Φ τ y X)) ∂stdGauss ι := by
  obtain ⟨ℓ₀, hfl⟩ := flow_derivative
  refine ⟨max ℓ₀ 16, fun ℓ hℓ ι _ _ Q hQ S b g hF Φ hΦ τ hτ y hy => ?_⟩
  have hq := move_pow ((le_max_right _ _).trans hℓ) hQ
  have hfl' := hfl ℓ ((le_max_left _ _).trans hℓ) ι Q hQ S b g hF Φ hΦ
  obtain ⟨W, A, E, L, T, T', h, hT⟩ := move_solution hF hQ hq
  refine ⟨fun X hX => ?_, fun M hM hMm => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := move_jac_real hF hQ hq h hΦ hT hτ hX hy
    refine ⟨h1, h2, ?_⟩
    have h4 := ((move_jac_hol hF hQ hq h hT (move_given hF hQ hq h hΦ hT hτ hX hy).1).2
      (move_ofReal ι X) (move_sub (r := (8 * Q)⁻¹) (inv_anti₀ (by positivity) (by linarith)) hX)).1
    rwa [h3, Complex.norm_real, Complex.norm_real] at h4
  · choose! D hD using fun X (hX : X ∈ M) =>
      move_deriv hF hQ hq h hΦ hT hτ hfl' (hM hX) hy
    rw [stdGauss_image hMm _ D (fun X hX => (hD X hX).1.hasFDerivWithinAt) ((hτ.inj y hy).mono hM)]
    refine setLIntegral_congr_fun hMm fun X hX => ?_
    simp only [(hD X hX).2]

/-- The inverse of `Θ_y` and its log Jacobian on a complex tube, §29.3 [sub:map-3]. -/
theorem move_inverse : ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (Q : ℝ), 2 ≤ Q → ∀ (S : Set (ι → ℂ)) (b : (ι → ℂ) → ι → ℂ) (g : (ι → ℂ) → ℂ),
    TubeField Q S b g →
    ∀ Φ, RealFlow (Q ^ ℓ) (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ →
    ∀ τ, TimeMove (Q ^ ℓ) (rePts S) (rePts (tube S (8 * Q)⁻¹)) (fun X => (g (cvec X)).re) Φ τ →
    ∀ y : ℝ, |y| ≤ (2 * Q ^ ℓ)⁻¹ → ∃ (Ψ : (ι → ℂ) → ι → ℂ) (Λ : (ι → ℂ) → ℂ),
      DifferentiableOn ℂ Ψ (tube S (16 * Q)⁻¹) ∧ DifferentiableOn ℂ Λ (tube S (16 * Q)⁻¹) ∧
      (∀ Z ∈ tube S (16 * Q)⁻¹, vlen (Ψ Z - Z) ≤ Q ^ ℓ * |y| ∧ ‖Λ Z‖ ≤ Q ^ ℓ * |y|) ∧
      ∀ X ∈ rePts S, Ψ (cvec (Φ (τ y X) X)) = cvec X ∧
        Λ (cvec (Φ (τ y X) X)) = ((-logJac (reField b) Φ τ y X : ℝ) : ℂ) := by
  refine ⟨16, fun ℓ hℓ ι _ _ Q hQ S b g hF Φ hΦ τ hτ y hy => ?_⟩
  exact move_inverse_aux hQ (move_pow hℓ hQ) hF hΦ hτ hy

end AndersonEdge.Chart
