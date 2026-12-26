module

public import AndersonEdge.Mesh.Cells
public import AndersonEdge.Shift.DiskSource
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The cut lattice logarithm on two meshes

The common annular profile of the sources `j_x` of §62.1 [ss:point-bridge:1], the value of the
middle term of (62.2) [disp:point-bridge:2], and the comparison of the sources of two meshes as step
functions on one square.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open Packet Readings

open MeasureTheory Filter
open scoped ContDiff Topology

/-- The profile `j` of §62.1 [ss:point-bridge:1] as a function of the radius `s`: the source
`δ + Δ(χ(s) (2π)⁻¹ log(1/s))` of the plane. It is smooth, supported in `1/3 ≤ s ≤ 2/3`, and its
integral over the plane is one. -/
def diskProfile (χ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(2 * Real.pi)⁻¹ * ((deriv (deriv χ) s + deriv χ s / s) * Real.log s + 2 * deriv χ s / s)

/-! ### The cutoff as a function of the squared radius, §62.1 [ss:point-bridge:1] -/

private lemma diskCompare_radial {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) :
    ∃ (θ θ₁ θ₂ θ₃ : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ t, θ t = χ (Real.sqrt t)) ∧
      ContDiff ℝ ∞ θ₁ ∧ ContDiff ℝ ∞ θ₂ ∧
      (∀ t, HasDerivAt θ (θ₁ t) t) ∧ (∀ t, HasDerivAt θ₁ (θ₂ t) t) ∧
      (∀ t, HasDerivAt θ₂ (θ₃ t) t) ∧
      (∀ t, |θ₁ t| ≤ M) ∧ (∀ t, |θ₂ t| ≤ M) ∧ (∀ t, |θ₃ t| ≤ M) ∧
      ∀ t, t ≤ 1 / 9 ∨ 4 / 9 ≤ t → θ₁ t = 0 ∧ θ₂ t = 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun t => χ (Real.sqrt t) := ⟨_, rfl⟩
  have hθ' : ∀ t, θ t = χ (Real.sqrt t) := fun t => by rw [hθ]
  have hone : ∀ s : ℝ, s < 1 / 9 → θ =ᶠ[𝓝 s] fun _ => 1 := by
    intro s hs
    filter_upwards [Iio_mem_nhds hs] with t ht
    rw [hθ']
    refine hχ.one _ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg t)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have : t < 1 / 9 := ht
    linarith
  have hzero : ∀ s : ℝ, 4 / 9 < s → θ =ᶠ[𝓝 s] fun _ => 0 := by
    intro s hs
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [hθ']
    refine hχ.zero _ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg t)]
    refine Real.le_sqrt_of_sq_le ?_
    have : 4 / 9 < t := ht
    linarith
  have hsm : ContDiff ℝ ∞ θ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_or_ge s (1 / 9) with hs | hs
    · exact contDiffAt_const.congr_of_eventuallyEq (hone s hs)
    · have h0 : s ≠ 0 := (lt_of_lt_of_le (by norm_num) hs).ne'
      rw [hθ]
      exact (hχ.smooth.contDiffAt).comp s (Real.contDiffAt_sqrt h0)
  have h1 := (contDiff_infty_iff_deriv.1 hsm).2
  have h2 := (contDiff_infty_iff_deriv.1 h1).2
  have h3 := (contDiff_infty_iff_deriv.1 h2).2
  have hd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun f hf t =>
    ((contDiff_infty_iff_deriv.1 hf).1 t).hasDerivAt
  have hout : ∀ s : ℝ, s < 1 / 9 ∨ 4 / 9 < s → deriv θ s = 0 ∧ deriv (deriv θ) s = 0 ∧
      deriv (deriv (deriv θ)) s = 0 := by
    intro s hs
    have h : ∃ c : ℝ, θ =ᶠ[𝓝 s] fun _ => c := by
      rcases hs with hs | hs
      · exact ⟨1, hone s hs⟩
      · exact ⟨0, hzero s hs⟩
    obtain ⟨c, hc⟩ := h
    have e1 : deriv θ =ᶠ[𝓝 s] fun _ => 0 := by
      have := hc.deriv
      rwa [deriv_const'] at this
    have e2 : deriv (deriv θ) =ᶠ[𝓝 s] fun _ => 0 := by
      have := e1.deriv
      rwa [deriv_const'] at this
    refine ⟨e1.eq_of_nhds, e2.eq_of_nhds, ?_⟩
    rw [e2.deriv_eq, deriv_const]
  have hbd : ∀ f : ℝ → ℝ, Continuous f → (∀ s, s < 1 / 9 ∨ 4 / 9 < s → f s = 0) →
      ∃ B : ℝ, ∀ t, |f t| ≤ B := by
    intro f hf h0
    have hcs : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_Icc (a := 1 / 9) (b := 4 / 9)) fun s hs => h0 s ?_
      rwa [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    exact hf.bounded_above_of_compact_support hcs
  obtain ⟨B₁, hB₁⟩ := hbd _ h1.continuous fun s hs => (hout s hs).1
  obtain ⟨B₂, hB₂⟩ := hbd _ h2.continuous fun s hs => (hout s hs).2.1
  obtain ⟨B₃, hB₃⟩ := hbd _ h3.continuous fun s hs => (hout s hs).2.2
  have hcl : ∀ f : ℝ → ℝ, Continuous f → (∀ s, s < 1 / 9 ∨ 4 / 9 < s → f s = 0) →
      ∀ t, t ≤ 1 / 9 ∨ 4 / 9 ≤ t → f t = 0 := by
    intro f hf h0 t ht
    rcases ht with ht | ht
    · have e : Set.EqOn f (fun _ => 0) (Set.Iio (1 / 9)) := fun s hs => h0 s (Or.inl hs)
      have := e.closure hf continuous_const
      rw [closure_Iio] at this
      exact this ht
    · have e : Set.EqOn f (fun _ => 0) (Set.Ioi (4 / 9)) := fun s hs => h0 s (Or.inr hs)
      have := e.closure hf continuous_const
      rw [closure_Ioi] at this
      exact this ht
  have hB0 : 0 ≤ max B₁ (max B₂ B₃) := le_max_of_le_left ((abs_nonneg _).trans (hB₁ 0))
  refine ⟨θ, deriv θ, deriv (deriv θ), deriv (deriv (deriv θ)), max B₁ (max B₂ B₃), hB0, hθ',
    h1, h2, hd θ hsm, hd _ h1, hd _ h2, fun t => (hB₁ t).trans (le_max_left _ _),
    fun t => (hB₂ t).trans (le_max_of_le_right (le_max_left _ _)),
    fun t => (hB₃ t).trans (le_max_of_le_right (le_max_right _ _)), fun t ht => ?_⟩
  exact ⟨hcl _ h1.continuous (fun s hs => (hout s hs).1) t ht,
    hcl _ h2.continuous (fun s hs => (hout s hs).2.1) t ht⟩

/-- The profile in the derivatives of the cutoff as a function of the squared radius. -/
private lemma diskCompare_profile_eq {χ θ θ₁ θ₂ : ℝ → ℝ} (hθ : ∀ t, θ t = χ (Real.sqrt t))
    (h1 : ∀ t, HasDerivAt θ (θ₁ t) t) (h2 : ∀ t, HasDerivAt θ₁ (θ₂ t) t) (h0 : θ₁ 0 = 0)
    (s : ℝ) (hs : 0 ≤ s) :
    diskProfile χ s = -(2 * Real.pi)⁻¹ *
      ((4 * θ₁ (s ^ 2) + 4 * s ^ 2 * θ₂ (s ^ 2)) * Real.log s + 4 * θ₁ (s ^ 2)) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp [diskProfile, h0]
  have e : χ =ᶠ[𝓝 s] fun u => θ (u ^ 2) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [hθ, Real.sqrt_sq hu'.le]
  have hd : deriv (fun u => θ (u ^ 2)) = fun u => θ₁ (u ^ 2) * (2 * u) := by
    funext u
    have h : HasDerivAt (fun u => θ (u ^ 2)) (θ₁ (u ^ 2) * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (h1 (u ^ 2)).comp u (hasDerivAt_pow 2 u)
    rw [h.deriv]
    norm_num
  have hd1 : deriv χ =ᶠ[𝓝 s] fun u => θ₁ (u ^ 2) * (2 * u) := by
    have := e.deriv
    rwa [hd] at this
  have e1 : deriv χ s = θ₁ (s ^ 2) * (2 * s) := hd1.eq_of_nhds
  have e2 : deriv (deriv χ) s = θ₂ (s ^ 2) * (2 * s) * (2 * s) + θ₁ (s ^ 2) * 2 := by
    have h : HasDerivAt (fun u => θ₁ (u ^ 2)) (θ₂ (s ^ 2) * ((2 : ℕ) * s ^ (2 - 1))) s :=
      (h2 (s ^ 2)).comp s (hasDerivAt_pow 2 s)
    have h' := h.fun_mul ((hasDerivAt_id' s).const_mul (2 : ℝ))
    rw [hd1.deriv_eq, h'.deriv]
    norm_num
  unfold diskProfile
  rw [e1, e2]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- The profile is the restriction of a smooth function supported in `1/3 ≤ |s| ≤ 2/3`. -/
private lemma diskCompare_profile_ext {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ s, |s| ≤ 1 / 3 ∨ 2 / 3 ≤ |s| → q s = 0) ∧
      ∀ s, 0 ≤ s → diskProfile χ s = q s := by
  obtain ⟨θ, θ₁, θ₂, θ₃, M, -, hθ, hs1, hs2, hd1, hd2, -, -, -, -, hz⟩ := diskCompare_radial hχ
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun s => -(2 * Real.pi)⁻¹ *
      ((4 * θ₁ (s ^ 2) + 4 * s ^ 2 * θ₂ (s ^ 2)) * (Real.log (s ^ 2) / 2) + 4 * θ₁ (s ^ 2)) :=
    ⟨_, rfl⟩
  have hq0 : ∀ s : ℝ, s ^ 2 ≤ 1 / 9 ∨ 4 / 9 ≤ s ^ 2 → q s = 0 := by
    intro s hs
    obtain ⟨a, b⟩ := hz _ hs
    simp [hq, a, b]
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_or_ge (s ^ 2) (1 / 9) with hs | hs
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hc : Continuous fun u : ℝ => u ^ 2 := continuous_pow 2
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds (show s ∈ (fun u : ℝ => u ^ 2) ⁻¹'
        Set.Iio (1 / 9) from hs)] with u hu
      exact hq0 u (Or.inl (le_of_lt hu))
    · have h0 : s ^ 2 ≠ 0 := (lt_of_lt_of_le (by norm_num) hs).ne'
      have hsq : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ 2) s := contDiffAt_id.pow 2
      have a : ContDiffAt ℝ ∞ (fun u => θ₁ (u ^ 2)) s := hs1.contDiffAt.comp s hsq
      have b : ContDiffAt ℝ ∞ (fun u => θ₂ (u ^ 2)) s := hs2.contDiffAt.comp s hsq
      have l : ContDiffAt ℝ ∞ (fun u => Real.log (u ^ 2)) s := hsq.log h0
      rw [hq]
      exact contDiffAt_const.mul
        ((((contDiffAt_const.mul a).add ((contDiffAt_const.mul hsq).mul b)).mul
          (l.div_const 2)).add (contDiffAt_const.mul a))
  · intro s hs
    refine hq0 s ?_
    rw [← sq_abs]
    rcases hs with hs | hs
    · have := pow_le_pow_left₀ (abs_nonneg s) hs 2
      left
      linarith
    · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hs 2
      right
      linarith
  · intro s hs
    rw [diskCompare_profile_eq hθ hd1 hd2 (hz 0 (Or.inl (by norm_num))).1 s hs, hq]
    simp only [Real.log_pow]
    push_cast
    ring

/-- A smooth function that vanishes beyond `2/3` is bounded and Lipschitz. -/
private lemma diskCompare_lip {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ s, 2 / 3 ≤ |s| → f s = 0) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ s, |f s| ≤ B) ∧ ∀ a b, |f a - f b| ≤ L * |a - b| := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun s hs => h0 s ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hcs hf (by simp)
  refine ⟨B, L, (norm_nonneg _).trans (hB 0), L.coe_nonneg, hB, fun a b => ?_⟩
  have := hL.dist_le_mul a b
  rwa [Real.dist_eq, Real.dist_eq] at this

/-! ### Lengths and the four steps, §62.1 [ss:point-bridge:1] -/

/-- The four unit steps of the plane. -/
local notation "τ" => (![(1, 0), (-1, 0), (0, 1), (0, -1)] : Fin 4 → ℤ × ℤ)

private lemma diskCompare_len_nonneg (w : Plane) : 0 ≤ latLen w := Real.sqrt_nonneg _

private lemma diskCompare_abs_fst (w : Plane) : |(w.1 : ℝ)| ≤ latLen w :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma diskCompare_abs_snd (w : Plane) : |(w.2 : ℝ)| ≤ latLen w :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma diskCompare_len_sq (w : Plane) : latLen w ^ 2 = (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma diskCompare_len_div (w : Plane) {t : ℝ} (ht : 0 ≤ t) :
    latLen w / t = Real.sqrt (((w.1 : ℝ) / t) ^ 2 + ((w.2 : ℝ) / t) ^ 2) := by
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht, latLen]

private lemma diskCompare_sqrt_dist (a b a' b' : ℝ) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (a' ^ 2 + b' ^ 2)| ≤
      |(|a| - |a'|)| + |(|b| - |b'|)| := by
  have e : ∀ x y : ℝ, Real.sqrt (x ^ 2 + y ^ 2) = ‖(⟨|x|, |y|⟩ : ℂ)‖ := fun x y => by
    rw [Complex.norm_def, Complex.normSq_mk, abs_mul_abs_self, abs_mul_abs_self, sq, sq]
  rw [e, e]
  refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_)
  simp

/-- The dot product of a unit step with a point, and the length after the step. -/
private lemma diskCompare_step (w : Plane) (i : Fin 4) :
    |(((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2)| ≤ latLen w ∧
      latLen (w + τ i) ^ 2 =
        latLen w ^ 2 + 2 * (((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2) + 1 := by
  have h1 := diskCompare_abs_fst w
  have h2 := diskCompare_abs_snd w
  rw [diskCompare_len_sq, diskCompare_len_sq]
  fin_cases i <;> constructor <;> simp [h1, h2] <;> ring

private lemma diskCompare_step_sum (w : Plane) :
    ∑ i : Fin 4, (((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2) = 0 ∧
      ∑ i : Fin 4, (((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2) ^ 2 = 2 * latLen w ^ 2 := by
  rw [diskCompare_len_sq]
  constructor
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]
    ring

private lemma diskCompare_lap_log {w : Plane} (hw : w ≠ 0) :
    ∑ i : Fin 4, (latLog (w + τ i) - latLog w) = 0 := by
  have h := (latLog_lap w).2.2
  have e1 : w - (1, 0) = w + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : w - (0, 1) = w + (0, -1) := by ext <;> simp [sub_eq_add_neg]
  rw [e1, e2, ite_eq_right hw] at h
  simp [Fin.sum_univ_four]
  linarith

/-! ### From the torus to the plane, §62.1 [ss:point-bridge:1] -/

private lemma diskCompare_coord {N : ℕ} [NeZero N] (s : ℤ) (h : 2 * |s| < N) :
    (s : ZMod N).valMinAbs = s :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by
    rw [Set.mem_Ioc]
    rcases abs_cases s with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

private lemma diskCompare_cen_cast {N : ℕ} [NeZero N] (w : Plane) (h : 2 * latLen w < N) :
    cen (((w.1 : ZMod N), (w.2 : ZMod N)) : Site N) = w := by
  have key : ∀ s : ℤ, |(s : ℝ)| ≤ latLen w → (s : ZMod N).valMinAbs = s := fun s hs => by
    refine diskCompare_coord s ?_
    have : (2 : ℝ) * |(s : ℝ)| < N := lt_of_le_of_lt (by linarith) h
    exact_mod_cast this
  exact Prod.ext (key _ (diskCompare_abs_fst w)) (key _ (diskCompare_abs_snd w))

private lemma diskCompare_latLap {N : ℕ} [NeZero N] (f : Site N → ℝ) (z : Site N) :
    latLap 1 f z =
      ∑ i : Fin 4, (f z - f (z + (((τ i).1 : ZMod N), ((τ i).2 : ZMod N)))) := by
  have e1 : z - (1, 0) = z + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : z - (0, 1) = z + (0, -1) := by ext <;> simp [sub_eq_add_neg]
  simp [latLap, Fin.sum_univ_four, e1, e2]

/-- Away from the far side of the torus the source is the source of the plane. -/
private lemma diskCompare_src (χ : ℝ → ℝ) {N : ℕ} [NeZero N] (ρ : ℝ) (x z : Site N)
    (h : 2 * (latLen (cen (z - x)) + 1) < N) :
    diskSrc χ ρ x z = (if cen (z - x) = 0 then 1 else 0) -
      ∑ i : Fin 4, (χ (latLen (cen (z - x)) / ρ) * diskLog ρ (cen (z - x)) -
        χ (latLen (cen (z - x) + τ i) / ρ) * diskLog ρ (cen (z - x) + τ i)) := by
  have h0 : z = x ↔ cen (z - x) = 0 := by
    rw [← sub_eq_zero]
    simp [cen, Prod.ext_iff]
  have hstep : ∀ i : Fin 4,
      cen (z + (((τ i).1 : ZMod N), ((τ i).2 : ZMod N)) - x) = cen (z - x) + τ i := by
    intro i
    have e : z + (((τ i).1 : ZMod N), ((τ i).2 : ZMod N)) - x =
        ((((cen (z - x) + τ i).1 : ℤ) : ZMod N), (((cen (z - x) + τ i).2 : ℤ) : ZMod N)) := by
      rw [add_sub_right_comm]
      ext <;> simp [cen]
    rw [e]
    refine diskCompare_cen_cast _ (lt_of_le_of_lt ?_ h)
    have h1 := (diskCompare_step (cen (z - x)) i).1
    have h2 := (diskCompare_step (cen (z - x)) i).2
    have h3 := diskCompare_len_nonneg (cen (z - x))
    have h4 : latLen (cen (z - x) + τ i) ≤ latLen (cen (z - x)) + 1 := by
      refine (sq_le_sq₀ (diskCompare_len_nonneg _) (by linarith)).1 ?_
      rw [h2]
      nlinarith [(abs_le.1 h1).2]
    linarith
  unfold diskSrc
  rw [diskCompare_latLap, if_congr h0 rfl rfl]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold diskFun
  rw [hstep i]

/-! ### Taylor remainders -/

private lemma diskCompare_mvt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (a h B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ t, |t - a| ≤ |h| → |f' t| ≤ B) : |f (a + h) - f a| ≤ B * |h| := by
  have hb : ∀ t ∈ Set.uIcc a (a + h), ‖deriv f t‖ ≤ B := by
    intro t ht
    rw [(hf t).deriv]
    refine hB t ?_
    have := Set.abs_sub_left_of_mem_uIcc ht
    rwa [add_sub_cancel_left] at this
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hf t).differentiableAt) hb
    (convex_uIcc a (a + h)) Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0 |>.symm,
    abs_of_nonneg hB0] at this

private lemma diskCompare_taylor2 {f f₁ f₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f₁ x) x)
    (h2 : ∀ x, HasDerivAt f₁ (f₂ x) x) {M : ℝ} (hM : ∀ t, |f₂ t| ≤ M) (a h : ℝ) :
    |f (a + h) - f a - f₁ a * h| ≤ M * h ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hF : ∀ x, HasDerivAt (fun x => f x - f₁ a * x) (f₁ x - f₁ a) x := fun x => by
    have := (h1 x).fun_sub ((hasDerivAt_id' x).const_mul (f₁ a))
    rwa [mul_one] at this
  have hb : ∀ t, |t - a| ≤ |h| → |f₁ t - f₁ a| ≤ M * |h| := fun t ht => by
    have := diskCompare_mvt h2 a (t - a) M hM0 fun u _ => hM u
    rw [add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left ht hM0)
  have := diskCompare_mvt hF a h (M * |h|) (by positivity) hb
  have e : f (a + h) - f₁ a * (a + h) - (f a - f₁ a * a) = f (a + h) - f a - f₁ a * h := by ring
  rwa [e, mul_assoc, abs_mul_abs_self, ← sq] at this

private lemma diskCompare_taylor3 {f f₁ f₂ f₃ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f₁ x) x)
    (h2 : ∀ x, HasDerivAt f₁ (f₂ x) x) (h3 : ∀ x, HasDerivAt f₂ (f₃ x) x) {M : ℝ}
    (hM : ∀ t, |f₃ t| ≤ M) (a h : ℝ) :
    |f (a + h) - f a - f₁ a * h - f₂ a * h ^ 2 / 2| ≤ M * |h| ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hF : ∀ x, HasDerivAt (fun x => f x - f₁ a * x - f₂ a * (x - a) ^ 2 / 2)
      (f₁ x - f₁ a - f₂ a * (x - a)) x := fun x => by
    have hp : HasDerivAt (fun x => (x - a) ^ 2) ((2 : ℕ) * (x - a) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id' x).sub_const a).fun_pow 2
    have := ((h1 x).fun_sub ((hasDerivAt_id' x).const_mul (f₁ a))).fun_sub
      ((hp.const_mul (f₂ a)).div_const 2)
    refine this.congr_deriv ?_
    norm_num
    ring
  have hb : ∀ t, |t - a| ≤ |h| → |f₁ t - f₁ a - f₂ a * (t - a)| ≤ M * h ^ 2 := fun t ht => by
    have := diskCompare_taylor2 h2 h3 hM a (t - a)
    rw [add_sub_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [← sq_abs h, ← sq_abs (t - a)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have := diskCompare_mvt hF a h (M * h ^ 2) (by positivity) hb
  have e : f (a + h) - f₁ a * (a + h) - f₂ a * (a + h - a) ^ 2 / 2 -
      (f a - f₁ a * a - f₂ a * (a - a) ^ 2 / 2) =
      f (a + h) - f a - f₁ a * h - f₂ a * h ^ 2 / 2 := by ring
  have e' : M * h ^ 2 * |h| = M * |h| ^ 3 := by
    rw [← sq_abs h]
    ring
  rwa [e, e'] at this

/-! ### The lattice logarithm at a distance, §62.1 [ss:point-bridge:1] -/

private lemma diskCompare_inv_two_pi : (2 * Real.pi)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

/-- `K(w) = -(2π)⁻¹ log(|w|/ρ) + O(1/|w|)`. -/
private lemma diskCompare_log : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : Plane, w ≠ 0 →
    |diskLog ρ w + (2 * Real.pi)⁻¹ * Real.log (latLen w / ρ)| ≤ C / latLen w := by
  obtain ⟨C, hC, h⟩ := logConst_spec
  refine ⟨C, hC.le, fun ρ hρ w hw => ?_⟩
  have h1 : 0 < latLen w := by
    refine Real.sqrt_pos.2 ?_
    have : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra h'
      rw [not_or, not_not, not_not] at h'
      exact hw (Prod.ext h'.1 h'.2)
    rcases this with h' | h'
    · have : (w.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h'
      positivity
    · have : (w.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h'
      positivity
  have e : diskLog ρ w + (2 * Real.pi)⁻¹ * Real.log (latLen w / ρ) =
      -(latLog w - ((2 * Real.pi)⁻¹ * Real.log (latLen w) + logConst)) := by
    rw [Real.log_div h1.ne' hρ.ne']
    unfold diskLog
    ring
  rw [e, abs_neg]
  exact h w hw

/-- A forward step of the logarithm, to the order `1/|x|²`. -/
private lemma diskCompare_log_fwd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x e : Plane, e = (1, 0) ∨ e = (0, 1) →
    6 ≤ latLen x →
    |latLog (x + e) - latLog x -
      (2 * Real.pi)⁻¹ * ((e.1 : ℝ) * x.1 + (e.2 : ℝ) * x.2) / latLen x ^ 2| ≤
      C / latLen x ^ 2 := by
  obtain ⟨C, hC, h⟩ := latLog_diff
  refine ⟨C + 10, by positivity, fun x e he hx => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (e.1 : ℝ) * x.1 + (e.2 : ℝ) * x.2 := ⟨_, rfl⟩
  have hdx : |d| ≤ latLen x := by
    rcases he with rfl | rfl <;> simp [hd, diskCompare_abs_fst, diskCompare_abs_snd]
  have hsq : latLen (x + e) ^ 2 = latLen x ^ 2 + 2 * d + 1 := by
    rw [diskCompare_len_sq, diskCompare_len_sq, hd]
    rcases he with rfl | rfl <;> simp <;> ring
  rw [← hd]
  have hx0 : 0 < latLen x := by linarith
  have hx2 : 0 < latLen x ^ 2 := pow_pos hx0 2
  have hd1 := abs_le.1 hdx
  have hy : 0 < latLen (x + e) ^ 2 := by
    rw [hsq]
    nlinarith [hd1.1]
  have hy0 : 0 < latLen (x + e) := by
    refine lt_of_le_of_ne (diskCompare_len_nonneg _) fun h0 => ?_
    have h0' : latLen (x + e) = 0 := h0.symm
    rw [h0', zero_pow two_ne_zero] at hy
    exact lt_irrefl _ hy
  have ne_of_len : ∀ w : Plane, 0 < latLen w → w ≠ 0 := fun w hw h0 => by
    rw [h0] at hw
    simp [latLen] at hw
  have h1 := h x e (ne_of_len _ hx0) (ne_of_len _ hy0) he
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 * d + 1) / latLen x ^ 2 := ⟨_, rfl⟩
  have huk : |u| ≤ 3 / latLen x := by
    have h2 : |2 * d + 1| ≤ 3 * latLen x := by
      rw [abs_le]
      constructor <;> linarith [hd1.1, hd1.2]
    rw [hu, abs_div, abs_of_pos hx2, div_le_div_iff₀ hx2 hx0]
    calc |2 * d + 1| * latLen x ≤ 3 * latLen x * latLen x :=
          mul_le_mul_of_nonneg_right h2 hx0.le
      _ = 3 * latLen x ^ 2 := by ring
  have hu2 : |u| ≤ 1 / 2 := by
    refine huk.trans ?_
    rw [div_le_div_iff₀ hx0 two_pos]
    linarith
  have hu3 := abs_le.1 hu2
  have h1u : 0 < 1 + u := by linarith [hu3.1]
  have hlog : Real.log (latLen (x + e)) - Real.log (latLen x) = Real.log (1 + u) / 2 := by
    have e1 : 1 + u = (latLen (x + e) / latLen x) ^ 2 := by
      rw [div_pow, hsq, hu]
      field_simp
      ring
    rw [e1, Real.log_pow, Real.log_div hy0.ne' hx0.ne']
    push_cast
    ring
  have hlu : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    have a := Real.log_le_sub_one_of_pos h1u
    have b := Real.one_sub_inv_le_log_of_pos h1u
    have c : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have e1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp
        ring
      rw [e1, le_div_iff₀ h1u]
      nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 1 + 2 * u by linarith [hu3.1])]
    rw [abs_le]
    constructor
    · linarith
    · nlinarith [sq_nonneg u]
  have hu4 : u ^ 2 ≤ 9 / latLen x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) huk 2
    rw [sq_abs, div_pow] at this
    norm_num at this
    exact this
  have hmain : |Real.log (latLen (x + e)) - Real.log (latLen x) - d / latLen x ^ 2| ≤
      10 / latLen x ^ 2 := by
    have e1 : Real.log (latLen (x + e)) - Real.log (latLen x) - d / latLen x ^ 2 =
        (Real.log (1 + u) - u) / 2 + 1 / 2 / latLen x ^ 2 := by
      rw [hlog, hu]
      field_simp
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 / latLen x ^ 2 by positivity)]
    have e2 : (10 : ℝ) / latLen x ^ 2 = 9 / latLen x ^ 2 + 1 / latLen x ^ 2 := by ring
    have e3 : (1 : ℝ) / 2 / latLen x ^ 2 ≤ 1 / latLen x ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) hx2.le
    rw [e2]
    linarith
  have hm : |(2 * Real.pi)⁻¹ *
      (Real.log (latLen (x + e)) - Real.log (latLen x) - d / latLen x ^ 2)| ≤
      10 / latLen x ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) diskCompare_inv_two_pi).trans hmain
  have e2 : latLog (x + e) - latLog x - (2 * Real.pi)⁻¹ * d / latLen x ^ 2 =
      (latLog (x + e) - latLog x -
        (2 * Real.pi)⁻¹ * (Real.log (latLen (x + e)) - Real.log (latLen x))) +
      (2 * Real.pi)⁻¹ *
        (Real.log (latLen (x + e)) - Real.log (latLen x) - d / latLen x ^ 2) := by ring
  rw [e2, add_div]
  exact (abs_add_le _ _).trans (add_le_add h1 hm)

/-- Each of the four steps of the logarithm, to the order `1/|w|²`. -/
private lemma diskCompare_log_step : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : Plane, 12 ≤ latLen w → ∀ i : Fin 4,
    |latLog (w + τ i) - latLog w -
      (2 * Real.pi)⁻¹ * (((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2) / latLen w ^ 2| ≤
      D / latLen w ^ 2 := by
  obtain ⟨C, hC, h⟩ := diskCompare_log_fwd
  refine ⟨4 * (C + 4), by positivity, fun w hw i => ?_⟩
  have hw0 : 0 < latLen w := by linarith
  have hw2 : 0 < latLen w ^ 2 := pow_pos hw0 2
  have hdir : ∃ e : Plane, (e = (1, 0) ∨ e = (0, 1)) ∧ (τ i = e ∨ τ i = -e) := by
    fin_cases i
    · exact ⟨(1, 0), Or.inl rfl, Or.inl rfl⟩
    · exact ⟨(1, 0), Or.inl rfl, Or.inr (by simp)⟩
    · exact ⟨(0, 1), Or.inr rfl, Or.inl rfl⟩
    · exact ⟨(0, 1), Or.inr rfl, Or.inr (by simp)⟩
  obtain ⟨e, he, h' | h'⟩ := hdir
  · rw [h']
    refine (h w e he (by linarith)).trans (div_le_div_of_nonneg_right (by linarith) hw2.le)
  rw [h']
  obtain ⟨y, hy⟩ : ∃ y : Plane, y = w + -e := ⟨_, rfl⟩
  have hwy : w = y + e := by rw [hy, neg_add_cancel_right]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (e.1 : ℝ) * w.1 + (e.2 : ℝ) * w.2 := ⟨_, rfl⟩
  have hdw : |d| ≤ latLen w := by
    rcases he with rfl | rfl <;> simp [hd, diskCompare_abs_fst, diskCompare_abs_snd]
  have hdy : (e.1 : ℝ) * y.1 + (e.2 : ℝ) * y.2 = d - 1 := by
    rw [hd, hy]
    rcases he with rfl | rfl <;> simp <;> ring
  have hsq : latLen y ^ 2 = latLen w ^ 2 - 2 * d + 1 := by
    rw [diskCompare_len_sq, diskCompare_len_sq, hd, hy]
    rcases he with rfl | rfl <;> simp <;> ring
  have hd1 := abs_le.1 hdw
  have hy4 : latLen w ^ 2 / 4 ≤ latLen y ^ 2 := by
    rw [hsq]
    nlinarith [hd1.2]
  have hy2 : 0 < latLen y ^ 2 := by linarith
  have hy6 : 6 ≤ latLen y := by
    refine (sq_le_sq₀ (by norm_num) (diskCompare_len_nonneg _)).1 ?_
    have : (12 : ℝ) ^ 2 ≤ latLen w ^ 2 := pow_le_pow_left₀ (by norm_num) hw 2
    linarith
  have h1 := h y e he hy6
  rw [← hwy, hdy] at h1
  have e1 : (((-e).1 : ℤ) : ℝ) * w.1 + (((-e).2 : ℤ) : ℝ) * w.2 = -d := by
    rw [hd]
    simp
    ring
  have hr : |d / latLen w ^ 2 - (d - 1) / latLen y ^ 2| ≤ 4 / latLen y ^ 2 := by
    have e2 : d / latLen w ^ 2 - (d - 1) / latLen y ^ 2 =
        (d * (1 - 2 * d) / latLen w ^ 2 + 1) / latLen y ^ 2 := by
      have hy' : latLen y ^ 2 ≠ 0 := hy2.ne'
      have hw' : latLen w ^ 2 ≠ 0 := hw2.ne'
      field_simp
      rw [hsq]
      ring
    have h3 : |d * (1 - 2 * d) / latLen w ^ 2| ≤ 3 := by
      rw [abs_div, abs_of_pos hw2, div_le_iff₀ hw2, abs_mul]
      have h4 : |1 - 2 * d| ≤ 3 * latLen w := by
        rw [abs_le]
        constructor <;> linarith [hd1.1, hd1.2]
      exact (mul_le_mul hdw h4 (abs_nonneg _) hw0.le).trans_eq (by ring)
    rw [e2, abs_div, abs_of_pos hy2]
    refine div_le_div_of_nonneg_right ?_ hy2.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith
  have hr' : |(2 * Real.pi)⁻¹ * (d / latLen w ^ 2 - (d - 1) / latLen y ^ 2)| ≤
      4 / latLen y ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) diskCompare_inv_two_pi).trans hr
  have e3 : latLog (w + -e) - latLog w - (2 * Real.pi)⁻¹ * -d / latLen w ^ 2 =
      -(latLog w - latLog y - (2 * Real.pi)⁻¹ * (d - 1) / latLen y ^ 2) +
        (2 * Real.pi)⁻¹ * (d / latLen w ^ 2 - (d - 1) / latLen y ^ 2) := by
    rw [← hy]
    ring
  rw [e1, e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add h1 hr').trans ?_
  rw [← add_div, div_le_div_iff₀ hy2 hw2]
  have := mul_le_mul_of_nonneg_left (show latLen w ^ 2 ≤ 4 * latLen y ^ 2 by linarith)
    (show 0 ≤ C + 4 by linarith)
  linarith

/-! ### The source on the annulus, §62.1 [ss:point-bridge:1] -/

private lemma diskCompare_annulus {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ : ℝ, 48 ≤ ρ → ∀ w : Plane, ρ / 4 ≤ latLen w → latLen w ≤ ρ →
      |((if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + τ i) / ρ) * diskLog ρ (w + τ i))) -
        (ρ ^ 2)⁻¹ * diskProfile χ (latLen w / ρ)| ≤ C / ρ ^ 3 := by
  obtain ⟨θ, θ₁, θ₂, θ₃, M, hM, hθ, -, -, hd1, hd2, hd3, hB1, hB2, hB3, hz⟩ :=
    diskCompare_radial hχ
  obtain ⟨CK, hCK, hK⟩ := diskCompare_log
  obtain ⟨D, hD, hstep⟩ := diskCompare_log_step
  refine ⟨(3 + 4 * CK) * (110 * M) + 32 * CK * M + 4 * (192 * M * D + 40 * M), by positivity,
    fun ρ hρ w h4 h1 => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hlw : 0 < latLen w := by linarith
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0] at hlw
    simp [latLen] at hlw
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = latLen w / ρ := ⟨_, rfl⟩
  have hs4 : 1 / 4 ≤ s := by
    rw [hs, le_div_iff₀ hρ0]
    linarith
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hρ0]
    exact h1
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → ℝ,
      p = fun i => ((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2 := ⟨_, rfl⟩
  have hp1 : ∀ i, |p i| ≤ latLen w := fun i => by
    rw [hp]
    exact (diskCompare_step w i).1
  have hps : ∑ i, p i = 0 := by
    rw [hp]
    exact (diskCompare_step_sum w).1
  have hpq : ∑ i, p i ^ 2 = 2 * latLen w ^ 2 := by
    rw [hp]
    exact (diskCompare_step_sum w).2
  obtain ⟨h, hh⟩ : ∃ h : Fin 4 → ℝ, h = fun i => (2 * p i + 1) / ρ ^ 2 := ⟨_, rfl⟩
  have hg : χ (latLen w / ρ) = θ (s ^ 2) := by rw [hθ, Real.sqrt_sq hs0.le, hs]
  have hgs : ∀ i, χ (latLen (w + τ i) / ρ) = θ (s ^ 2 + h i) := fun i => by
    have e : s ^ 2 + h i = (latLen (w + τ i) / ρ) ^ 2 := by
      have e' : latLen (w + τ i) ^ 2 = latLen w ^ 2 + 2 * p i + 1 := by
        rw [hp]
        exact (diskCompare_step w i).2
      rw [div_pow, e', hs, hh, div_pow]
      ring
    rw [hθ, e, Real.sqrt_sq (div_nonneg (diskCompare_len_nonneg _) hρ0.le)]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = diskLog ρ w := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 4 → ℝ, δ = fun i => θ (s ^ 2 + h i) - θ (s ^ 2) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 4 → ℝ, κ = fun i => latLog w - latLog (w + τ i) := ⟨_, rfl⟩
  have hsplit : (if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + τ i) / ρ) * diskLog ρ (w + τ i)) =
      K * (∑ i, δ i) + ∑ i, δ i * κ i := by
    have hκ0 : ∑ i, κ i = 0 := by
      rw [hκ]
      have := diskCompare_lap_log hw0
      rw [Finset.sum_sub_distrib] at this ⊢
      linarith
    have e : ∀ i : Fin 4, χ (latLen w / ρ) * diskLog ρ w -
          χ (latLen (w + τ i) / ρ) * diskLog ρ (w + τ i) =
        -(K * δ i + δ i * κ i + θ (s ^ 2) * κ i) := fun i => by
      have e' : diskLog ρ (w + τ i) = K + κ i := by
        rw [hKdef, hκ]
        unfold diskLog
        ring
      rw [hg, hgs, e', ← hKdef, hδ]
      ring
    rw [ite_eq_right hw0, Finset.sum_congr rfl fun i _ => e i, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hκ0]
    ring
  have hprof : diskProfile χ (latLen w / ρ) = -(2 * Real.pi)⁻¹ *
      ((4 * θ₁ (s ^ 2) + 4 * s ^ 2 * θ₂ (s ^ 2)) * Real.log s + 4 * θ₁ (s ^ 2)) := by
    rw [← hs]
    exact diskCompare_profile_eq hθ hd1 hd2 (hz 0 (Or.inl (by norm_num))).1 s hs0.le
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = θ₁ (s ^ 2) := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = θ₂ (s ^ 2) := ⟨_, rfl⟩
  have ht1M : |t1| ≤ M := ht1 ▸ hB1 _
  have ht2M : |t2| ≤ M := ht2 ▸ hB2 _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * t1 + 4 * s ^ 2 * t2 := ⟨_, rfl⟩
  have hAM : |A| ≤ 8 * M := by
    rw [hA]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
    have := mul_le_mul hs2 ht2M (abs_nonneg _) zero_le_one
    linarith
  have hhb : ∀ i, |h i| ≤ 3 / ρ := fun i => by
    have h2 : |2 * p i + 1| ≤ 3 * ρ := by
      have := abs_le.1 (hp1 i)
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    rw [hh]
    simp only
    rw [abs_div, abs_of_pos (pow_pos hρ0 2), show 3 / ρ = 3 * ρ / ρ ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right h2 (sq_nonneg ρ)
  have hh2 : ∀ i, h i ^ 2 ≤ 9 / ρ ^ 2 := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hhb i) 2
    rw [sq_abs, div_pow] at this
    norm_num at this
    exact this
  have hh3 : ∀ i, |h i| ^ 3 ≤ 27 / ρ ^ 3 := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hhb i) 3
    rw [div_pow] at this
    norm_num at this
    exact this
  have hr3 : 0 < ρ ^ 3 := pow_pos hρ0 3
  -- the sum of the differences of the cutoff
  have hsum : |(∑ i, δ i) - A / ρ ^ 2| ≤ 110 * M / ρ ^ 3 := by
    have hs1' : ∑ i, h i = 4 / ρ ^ 2 := by
      rw [hh, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hps]
      simp
    have hs2' : ∑ i, h i ^ 2 = (8 * latLen w ^ 2 + 4) / ρ ^ 4 := by
      have e : ∀ i, h i ^ 2 = (4 * p i ^ 2 + 4 * p i + 1) / ρ ^ 4 := fun i => by
        rw [hh]
        ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpq, hps]
      simp
      ring
    have hR : |∑ i, (δ i - t1 * h i - t2 * h i ^ 2 / 2)| ≤ 108 * M / ρ ^ 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => M * (27 / ρ ^ 3)) fun i _ => ?_).trans_eq
        (by simp; ring)
      rw [hδ, ht1, ht2]
      exact (diskCompare_taylor3 hd1 hd2 hd3 hB3 (s ^ 2) (h i)).trans
        (mul_le_mul_of_nonneg_left (hh3 i) hM)
    have e : (∑ i, δ i) - A / ρ ^ 2 =
        (∑ i, (δ i - t1 * h i - t2 * h i ^ 2 / 2)) + 2 * t2 / ρ ^ 4 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.mul_sum, hs1', hs2', hA, hs]
      field_simp
      ring
    have h5 : |2 * t2 / ρ ^ 4| ≤ 2 * M / ρ ^ 3 := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hρ0 4)]
      exact (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hρ0.le 4)).trans
        (div_le_div_of_nonneg_left (by positivity) hr3 (pow_le_pow_right₀ hρ1 (by norm_num)))
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add hR h5).trans_eq ?_)
    ring
  -- the value of the logarithm
  have hKs : |K + (2 * Real.pi)⁻¹ * Real.log s| ≤ 4 * CK / ρ := by
    rw [hKdef, hs]
    refine (hK ρ hρ0 w hw0).trans ?_
    rw [div_le_div_iff₀ hlw hρ0]
    have := mul_le_mul_of_nonneg_left (show ρ ≤ 4 * latLen w by linarith) hCK
    linarith
  have hKb : |K| ≤ 3 + 4 * CK := by
    have hl0 : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
    have hl : -Real.log s ≤ 3 := by
      have h2 := Real.one_sub_inv_le_log_of_pos hs0
      have h3 : s⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ hs0 (by norm_num)]
        linarith
      linarith
    have h2 : |(2 * Real.pi)⁻¹ * Real.log s| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), abs_of_nonpos hl0]
      exact (mul_le_of_le_one_left (by linarith) diskCompare_inv_two_pi).trans hl
    have h3 : 4 * CK / ρ ≤ 4 * CK := div_le_self (by positivity) hρ1
    have h4 := abs_sub_abs_le_abs_sub K (-((2 * Real.pi)⁻¹ * Real.log s))
    rw [abs_neg, sub_neg_eq_add] at h4
    linarith
  -- the cross term
  have hcross : |(∑ i, δ i * κ i) - -(2 * Real.pi)⁻¹ * (4 * t1) / ρ ^ 2| ≤
      4 * (192 * M * D + 40 * M) / ρ ^ 3 := by
    obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℝ, a = fun i => 2 * t1 * p i / ρ ^ 2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℝ,
        b = fun i => -((2 * Real.pi)⁻¹ * p i / latLen w ^ 2) := ⟨_, rfl⟩
    have hab : ∑ i, a i * b i = -(2 * Real.pi)⁻¹ * (4 * t1) / ρ ^ 2 := by
      have e : ∀ i, a i * b i =
          -(2 * Real.pi)⁻¹ * (2 * t1) / (ρ ^ 2 * latLen w ^ 2) * p i ^ 2 := fun i => by
        rw [ha, hb]
        ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, hpq]
      field_simp
      ring
    have hi : ∀ i, |δ i * κ i - a i * b i| ≤ (192 * M * D + 40 * M) / ρ ^ 3 := by
      intro i
      have haM : |a i| ≤ 2 * M / ρ := by
        rw [ha]
        simp only
        rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (pow_pos hρ0 2),
          div_le_div_iff₀ (pow_pos hρ0 2) hρ0]
        have := mul_le_mul ht1M ((hp1 i).trans h1) (abs_nonneg _) hM
        have := mul_le_mul_of_nonneg_right this hρ0.le
        nlinarith
      have hbM : |b i| ≤ 4 / ρ := by
        rw [hb]
        simp only
        rw [abs_neg, abs_div, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
          abs_of_pos (pow_pos hlw 2), div_le_div_iff₀ (pow_pos hlw 2) hρ0]
        have h5 : (2 * Real.pi)⁻¹ * |p i| ≤ latLen w :=
          (mul_le_of_le_one_left (abs_nonneg _) diskCompare_inv_two_pi).trans (hp1 i)
        have h6 := mul_le_mul_of_nonneg_right h5 hρ0.le
        have h7 := mul_le_mul_of_nonneg_left (show ρ ≤ 4 * latLen w by linarith) hlw.le
        nlinarith
      have he : |δ i - a i| ≤ 10 * M / ρ ^ 2 := by
        have e : δ i - a i = (δ i - t1 * h i) + t1 / ρ ^ 2 := by
          rw [ha, hh]
          ring
        have h5 : |δ i - t1 * h i| ≤ 9 * M / ρ ^ 2 := by
          rw [hδ, ht1]
          refine (diskCompare_taylor2 hd1 hd2 hB2 (s ^ 2) (h i)).trans ?_
          exact (mul_le_mul_of_nonneg_left (hh2 i) hM).trans_eq (by ring)
        have h6 : |t1 / ρ ^ 2| ≤ M / ρ ^ 2 := by
          rw [abs_div, abs_of_pos (pow_pos hρ0 2)]
          exact div_le_div_of_nonneg_right ht1M (sq_nonneg _)
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans_eq ?_)
        ring
      have hf : |κ i - b i| ≤ 16 * D / ρ ^ 2 := by
        have h12 : 12 ≤ latLen w := by linarith
        have h5 := hstep w h12 i
        have e : κ i - b i = -(latLog (w + τ i) - latLog w -
            (2 * Real.pi)⁻¹ * (((τ i).1 : ℝ) * w.1 + ((τ i).2 : ℝ) * w.2) /
              latLen w ^ 2) := by
          rw [hκ, hb, hp]
          ring
        rw [e, abs_neg]
        refine h5.trans ?_
        rw [div_le_div_iff₀ (pow_pos hlw 2) (pow_pos hρ0 2)]
        have h6 : ρ ^ 2 ≤ 16 * latLen w ^ 2 := by
          have := pow_le_pow_left₀ hρ0.le (show ρ ≤ 4 * latLen w by linarith) 2
          linarith
        have := mul_le_mul_of_nonneg_left h6 hD
        linarith
      have e : δ i * κ i - a i * b i =
          a i * (κ i - b i) + (δ i - a i) * b i + (δ i - a i) * (κ i - b i) := by ring
      have t1' : |a i * (κ i - b i)| ≤ 2 * M / ρ * (16 * D / ρ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul haM hf (abs_nonneg _) (by positivity)
      have t2' : |(δ i - a i) * b i| ≤ 10 * M / ρ ^ 2 * (4 / ρ) := by
        rw [abs_mul]
        exact mul_le_mul he hbM (abs_nonneg _) (by positivity)
      have t3' : |(δ i - a i) * (κ i - b i)| ≤ 10 * M / ρ ^ 2 * (16 * D / ρ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul he hf (abs_nonneg _) (by positivity)
      have t4 : 10 * M / ρ ^ 2 * (16 * D / ρ ^ 2) ≤ 160 * M * D / ρ ^ 3 := by
        have e4 : 10 * M / ρ ^ 2 * (16 * D / ρ ^ 2) = 160 * M * D / ρ ^ 4 := by ring
        rw [e4]
        exact div_le_div_of_nonneg_left (by positivity) hr3 (pow_le_pow_right₀ hρ1 (by norm_num))
      have e5 : (192 * M * D + 40 * M) / ρ ^ 3 =
          2 * M / ρ * (16 * D / ρ ^ 2) + 10 * M / ρ ^ 2 * (4 / ρ) + 160 * M * D / ρ ^ 3 := by
        ring
      rw [e, e5]
      refine (abs_add_le _ _).trans (add_le_add ?_ (t3'.trans t4))
      exact (abs_add_le _ _).trans (add_le_add t1' t2')
    rw [← hab, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (192 * M * D + 40 * M) / ρ ^ 3)
      fun i _ => hi i).trans_eq (by simp; ring)
  have e : K * (∑ i, δ i) + (∑ i, δ i * κ i) - (ρ ^ 2)⁻¹ * diskProfile χ (latLen w / ρ) =
      K * ((∑ i, δ i) - A / ρ ^ 2) + (K + (2 * Real.pi)⁻¹ * Real.log s) * (A / ρ ^ 2) +
        ((∑ i, δ i * κ i) - -(2 * Real.pi)⁻¹ * (4 * t1) / ρ ^ 2) := by
    rw [hprof, hA, ht1, ht2]
    ring
  have T1 : |K * ((∑ i, δ i) - A / ρ ^ 2)| ≤ (3 + 4 * CK) * (110 * M / ρ ^ 3) := by
    rw [abs_mul]
    exact mul_le_mul hKb hsum (abs_nonneg _) (by positivity)
  have T2 : |(K + (2 * Real.pi)⁻¹ * Real.log s) * (A / ρ ^ 2)| ≤
      4 * CK / ρ * (8 * M / ρ ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hρ0 2)]
    exact mul_le_mul hKs (div_le_div_of_nonneg_right hAM (sq_nonneg _))
      (div_nonneg (abs_nonneg _) (sq_nonneg _)) (by positivity)
  have e6 : ((3 + 4 * CK) * (110 * M) + 32 * CK * M + 4 * (192 * M * D + 40 * M)) / ρ ^ 3 =
      (3 + 4 * CK) * (110 * M / ρ ^ 3) + 4 * CK / ρ * (8 * M / ρ ^ 2) +
        4 * (192 * M * D + 40 * M) / ρ ^ 3 := by ring
  rw [hsplit, e, e6]
  refine (abs_add_le _ _).trans (add_le_add ?_ hcross)
  exact (abs_add_le _ _).trans (add_le_add T1 T2)

/-- The source `j_x` differs from the samples of the dilated profile by `O(ρ⁻³)`,
§62.1 [ss:point-bridge:1]. -/
theorem diskSrc_profile {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (ρ : ℝ), 3 ≤ ρ → 2 * ρ ≤ N → ∀ x z : Site N,
      |diskSrc χ ρ x z - (ρ ^ 2)⁻¹ * diskProfile χ (latLen (cen (z - x)) / ρ)| ≤ C / ρ ^ 3 := by
  obtain ⟨C₀, hC₀, h₀⟩ := diskSrc_le hχ
  obtain ⟨q, hq, hq0, hpq⟩ := diskCompare_profile_ext hχ
  obtain ⟨B, L, hB, -, hqB, -⟩ := diskCompare_lip hq fun s hs => hq0 s (Or.inr hs)
  obtain ⟨C₁, hC₁, h₁⟩ := diskCompare_annulus hχ
  refine ⟨C₁ + 48 * (C₀ + B), by positivity, fun N _ ρ hρ hN x z => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hr3 : 0 < ρ ^ 3 := pow_pos hρ0 3
  have hs : 0 ≤ latLen (cen (z - x)) / ρ := div_nonneg (diskCompare_len_nonneg _) hρ0.le
  by_cases hfar : latLen (cen (z - x)) + 1 ≤ ρ / 3 ∨ 2 * ρ / 3 + 1 ≤ latLen (cen (z - x))
  · have h2 : diskProfile χ (latLen (cen (z - x)) / ρ) = 0 := by
      rw [hpq _ hs]
      refine hq0 _ ?_
      rw [abs_of_nonneg hs]
      rcases hfar with h | h
      · exact Or.inl ((div_le_iff₀ hρ0).2 (by linarith))
      · exact Or.inr ((le_div_iff₀ hρ0).2 (by linarith))
    rw [diskSrc_supp hχ hρ hN x z hfar, h2, mul_zero, sub_zero, abs_zero]
    positivity
  rw [not_or, not_le, not_le] at hfar
  rcases lt_or_ge ρ 48 with h48 | h48
  · have h2 : |(ρ ^ 2)⁻¹ * diskProfile χ (latLen (cen (z - x)) / ρ)| ≤ B / ρ ^ 2 := by
      rw [abs_mul, abs_inv, abs_of_pos (pow_pos hρ0 2), inv_mul_eq_div, hpq _ hs]
      exact div_le_div_of_nonneg_right (hqB _) (sq_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add ((h₀ N ρ hρ hN x).1 z) h2).trans ?_)
    rw [← add_div, div_le_div_iff₀ (pow_pos hρ0 2) hr3]
    have h3 : (C₀ + B) * ρ ≤ C₁ + 48 * (C₀ + B) := by
      have := mul_le_mul_of_nonneg_left h48.le (show 0 ≤ C₀ + B by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ρ)
    linarith
  · have hwrap : 2 * (latLen (cen (z - x)) + 1) < N := by linarith
    rw [diskCompare_src χ ρ x z hwrap]
    refine (h₁ ρ h48 _ (by linarith) (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) hr3.le)

/-! ### The Riemann sum of a Lipschitz function, (62.2) [disp:point-bridge:2] -/

set_option quotPrecheck false in
/-- The sites of the square of side `2⌈ρ⌉` about the origin. -/
local notation (name := diskCompare_box) "𝔅" ρ:max =>
  (Finset.Ico (-(⌈ρ⌉₊ : ℤ)) ⌈ρ⌉₊ ×ˢ Finset.Ico (-(⌈ρ⌉₊ : ℤ)) ⌈ρ⌉₊)

private lemma diskCompare_card {ρ : ℝ} (hρ : 2 ≤ ρ) : (((𝔅 ρ).card : ℕ) : ℝ) ≤ 9 * ρ ^ 2 := by
  have hc : (Finset.Ico (-(⌈ρ⌉₊ : ℤ)) ⌈ρ⌉₊).card = 2 * ⌈ρ⌉₊ := by
    rw [Int.card_Ico]
    omega
  have h1 : (⌈ρ⌉₊ : ℝ) < ρ + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : (((2 * ⌈ρ⌉₊ : ℕ)) : ℝ) ≤ 3 * ρ := by
    push_cast
    linarith
  rw [Finset.card_product, hc, Nat.cast_mul]
  exact (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring)

private lemma diskCompare_mem_box {ρ : ℝ} {w : Plane}
    (h1 : |(w.1 : ℝ)| < ρ) (h2 : |(w.2 : ℝ)| < ρ) : w ∈ 𝔅 ρ := by
  have key : ∀ a : ℤ, |(a : ℝ)| < ρ → a ∈ Finset.Ico (-(⌈ρ⌉₊ : ℤ)) ⌈ρ⌉₊ := by
    intro a ha
    have h3 : |a| < (⌈ρ⌉₊ : ℤ) := by
      have : |(a : ℝ)| < ((⌈ρ⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le ha (Nat.le_ceil ρ)
      exact_mod_cast this
    rw [Finset.mem_Ico]
    rw [abs_lt] at h3
    exact ⟨h3.1.le, h3.2⟩
  exact Finset.mem_product.2 ⟨key _ h1, key _ h2⟩

/-- A sum over the torus of a function of the representative that vanishes from `2ρ/3` on is the
sum over a square of the plane. -/
private lemma diskCompare_sum {N : ℕ} [NeZero N] (x : Site N) (Ψ : Plane → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hN : 2 * ρ ≤ N) (hΨ : ∀ w, 2 * ρ / 3 ≤ latLen w → Ψ w = 0) :
    ∑ z : Site N, Ψ (cen (z - x)) = ∑ w ∈ 𝔅 ρ, Ψ w := by
  have hinj : Function.Injective fun z : Site N => cen (z - x) := fun a b hab => by
    have h1 := ZMod.injective_valMinAbs (congrArg Prod.fst hab)
    have h2 := ZMod.injective_valMinAbs (congrArg Prod.snd hab)
    exact sub_left_injective (Prod.ext h1 h2)
  rw [← Finset.sum_image (f := Ψ) (g := fun z : Site N => cen (z - x)) hinj.injOn]
  have hmem : ∀ w, Ψ w ≠ 0 → (w ∈ Finset.univ.image (fun z : Site N => cen (z - x)) ↔
      w ∈ 𝔅 ρ) := by
    intro w hw
    have hlt : latLen w < 2 * ρ / 3 := lt_of_not_ge fun h => hw (hΨ w h)
    have hbox : w ∈ 𝔅 ρ :=
      diskCompare_mem_box (lt_of_le_of_lt (diskCompare_abs_fst w) (by linarith))
        (lt_of_le_of_lt (diskCompare_abs_snd w) (by linarith))
    refine ⟨fun _ => hbox, fun _ => Finset.mem_image.2
      ⟨x + ((w.1 : ZMod N), (w.2 : ZMod N)), Finset.mem_univ _, ?_⟩⟩
    rw [add_sub_cancel_left]
    exact diskCompare_cen_cast w (by linarith)
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := 𝔅 ρ)]
  refine Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter]
  exact and_congr_left fun hw => hmem w hw

private lemma diskCompare_riemann (G : ℝ × ℝ → ℝ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y y' : ℝ × ℝ, |G y - G y'| ≤ L * (|y.1 - y'.1| + |y.2 - y'.2|))
    (hG : ∀ y : ℝ × ℝ, 2 / 3 < |y.1| ∨ 2 / 3 < |y.2| → G y = 0) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    |(∑ w ∈ 𝔅 ρ, (ρ ^ 2)⁻¹ * G ((w.1 : ℝ) / ρ, (w.2 : ℝ) / ρ)) - ∫ y, G y| ≤
      18 * L / ρ := by
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hcont : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * L)) fun y y' => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Prod.dist_eq]
    refine (hL y y').trans ?_
    have h1 : |y.1 - y'.1| ≤ max (dist y.1 y'.1) (dist y.2 y'.2) := le_max_left _ _
    have h2 : |y.2 - y'.2| ≤ max (dist y.1 y'.1) (dist y.2 y'.2) := le_max_right _ _
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL0).trans_eq (by ring)
  have hint : Integrable G := by
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))) fun y hy => hG y ?_)
    by_contra h
    rw [not_or, not_lt, not_lt, abs_le, abs_le] at h
    refine hy ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  obtain ⟨cell, hcell⟩ : ∃ cell : Plane → Set (ℝ × ℝ), cell = fun w =>
      Set.Ico ((w.1 : ℝ) / ρ) ((w.1 + 1) / ρ) ×ˢ Set.Ico ((w.2 : ℝ) / ρ) ((w.2 + 1) / ρ) :=
    ⟨_, rfl⟩
  have hmeas : ∀ w, MeasurableSet (cell w) := fun w => by
    rw [hcell]
    exact measurableSet_Ico.prod measurableSet_Ico
  have hfl : ∀ (a : ℤ) (t : ℝ), t ∈ Set.Ico ((a : ℝ) / ρ) ((a + 1) / ρ) ↔ ⌊ρ * t⌋ = a := by
    intro a t
    rw [Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hρ0, lt_div_iff₀ hρ0, mul_comm t]
  have hdisj : (↑(𝔅 ρ) : Set Plane).Pairwise (Function.onFun Disjoint cell) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun y ha hb => hab ?_
    rw [hcell] at ha hb
    exact Prod.ext (((hfl _ _).1 ha.1).symm.trans ((hfl _ _).1 hb.1))
      (((hfl _ _).1 ha.2).symm.trans ((hfl _ _).1 hb.2))
  have hcover : ∀ y ∉ ⋃ w ∈ 𝔅 ρ, cell w, G y = 0 := by
    intro y hy
    refine hG y ?_
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have key : ∀ t : ℝ, |t| ≤ 2 / 3 → ⌊ρ * t⌋ ∈ Finset.Ico (-(⌈ρ⌉₊ : ℤ)) ⌈ρ⌉₊ := by
      intro t ht
      have h1 : ρ ≤ (⌈ρ⌉₊ : ℝ) := Nat.le_ceil ρ
      have h3 := abs_le.1 ht
      have h4 := mul_le_mul_of_nonneg_left h3.1 hρ0.le
      have h5 := mul_le_mul_of_nonneg_left h3.2 hρ0.le
      rw [Finset.mem_Ico, Int.le_floor, Int.floor_lt]
      push_cast
      constructor <;> linarith
    refine hy (Set.mem_iUnion₂.2 ⟨(⌊ρ * y.1⌋, ⌊ρ * y.2⌋),
      Finset.mem_product.2 ⟨key _ h.1, key _ h.2⟩, ?_⟩)
    rw [hcell]
    exact ⟨(hfl _ _).2 rfl, (hfl _ _).2 rfl⟩
  have hsum : ∫ y, G y = ∑ w ∈ 𝔅 ρ, ∫ y in cell w, G y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcover,
      integral_biUnion_finset _ (fun w _ => hmeas w) hdisj fun w _ => hint.integrableOn]
  have hvol : ∀ w, volume (cell w) = ENNReal.ofReal ((ρ ^ 2)⁻¹) := fun w => by
    have e : ∀ a : ℝ, (a + 1) / ρ - a / ρ = ρ⁻¹ := fun a => by ring
    rw [hcell]
    simp only
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, e, e,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le), ← mul_inv, sq]
  have hone : ∀ w : Plane, |(ρ ^ 2)⁻¹ * G ((w.1 : ℝ) / ρ, (w.2 : ℝ) / ρ) - ∫ y in cell w, G y| ≤
      L * (2 / ρ) * (ρ ^ 2)⁻¹ := by
    intro w
    have hfin : volume (cell w) < ⊤ := by
      rw [hvol]
      exact ENNReal.ofReal_lt_top
    have hreal : volume.real (cell w) = (ρ ^ 2)⁻¹ := by
      rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
    have e : (ρ ^ 2)⁻¹ * G ((w.1 : ℝ) / ρ, (w.2 : ℝ) / ρ) - ∫ y in cell w, G y =
        ∫ y in cell w, (G ((w.1 : ℝ) / ρ, (w.2 : ℝ) / ρ) - G y) := by
      have hc : IntegrableOn (fun _ => G ((w.1 : ℝ) / ρ, (w.2 : ℝ) / ρ)) (cell w) :=
        integrableOn_const hfin.ne
      rw [integral_sub hc hint.integrableOn, setIntegral_const, hreal, smul_eq_mul]
    rw [e, ← hreal, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hfin fun y hy => ?_
    rw [Real.norm_eq_abs]
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    have key : ∀ (a : ℤ) (t : ℝ), t ∈ Set.Ico ((a : ℝ) / ρ) ((a + 1) / ρ) →
        |(a : ℝ) / ρ - t| ≤ ρ⁻¹ := by
      intro a t ht
      have h2 : ((a : ℝ) + 1) / ρ = a / ρ + ρ⁻¹ := by ring
      rw [h2] at ht
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    rw [hcell] at hy
    have e2 : (2 : ℝ) / ρ = ρ⁻¹ + ρ⁻¹ := by ring
    rw [e2]
    exact add_le_add (key _ _ hy.1) (key _ _ hy.2)
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hone w).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (diskCompare_card hρ) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The middle term of (62.2) [disp:point-bridge:2] is `(2π)⁻¹ log ρ` plus a constant that does not
depend on the mesh, up to `O(1/ρ)`. -/
theorem disk_middle {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ c C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (ρ : ℝ), 3 ≤ ρ → 2 * ρ ≤ N → ∀ x : Site N,
      |(diskFun χ ρ x x + ∑ z, diskFun χ ρ x z * diskSrc χ ρ x z) -
        ((2 * Real.pi)⁻¹ * Real.log ρ + c)| ≤ C / ρ := by
  obtain ⟨q, hq, hq0, hpq⟩ := diskCompare_profile_ext hχ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ, Φ = fun s =>
      χ s * (-(2 * Real.pi)⁻¹ * (Real.log (s ^ 2) / 2)) * q s := ⟨_, rfl⟩
  have hΦ : ∀ s, Φ s = χ s * (-(2 * Real.pi)⁻¹ * Real.log s) * q s := fun s => by
    rw [hΦdef]
    simp only [Real.log_pow]
    push_cast
    ring
  have hΦsm : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_or_ge (|s|) (1 / 3) with hs | hs
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds
        (show s ∈ (fun u : ℝ => |u|) ⁻¹' Set.Iio (1 / 3) from hs)] with u hu
      rw [hΦ, hq0 u (Or.inl (le_of_lt hu)), mul_zero]
    · have h0 : s ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (abs_pos.1 ?_)
        linarith
      have hsq : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ 2) s := contDiffAt_id.pow 2
      have l : ContDiffAt ℝ ∞ (fun u => Real.log (u ^ 2)) s := hsq.log h0
      rw [hΦdef]
      exact ((hχ.smooth.contDiffAt).mul (contDiffAt_const.mul (l.div_const 2))).mul hq.contDiffAt
  have hΦ0 : ∀ s, 2 / 3 ≤ |s| → Φ s = 0 := fun s hs => by rw [hΦ, hq0 s (Or.inr hs), mul_zero]
  obtain ⟨-, L, -, hL, -, hΦL⟩ := diskCompare_lip hΦsm hΦ0
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun y => Φ (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) := ⟨_, rfl⟩
  have hGL : ∀ y y' : ℝ × ℝ, |G y - G y'| ≤ L * (|y.1 - y'.1| + |y.2 - y'.2|) := by
    intro y y'
    rw [hG]
    refine (hΦL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact (diskCompare_sqrt_dist _ _ _ _).trans
      (add_le_add (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _))
  have hG0 : ∀ y : ℝ × ℝ, 2 / 3 < |y.1| ∨ 2 / 3 < |y.2| → G y = 0 := by
    intro y hy
    rw [hG]
    refine hΦ0 _ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases hy with h | h
    · exact h.le.trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    · exact h.le.trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  obtain ⟨Cj, hCj, hj⟩ := diskSrc_le hχ
  obtain ⟨Cf, hCf, hf⟩ := diskFun_le hχ
  obtain ⟨C₁, hC₁, hp⟩ := diskSrc_profile hχ
  obtain ⟨CK, hCK, hK⟩ := diskCompare_log
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y, G y := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * CK * Cj + 27 * C₁ + 18 * L := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 12 * Cf * Cj + |I| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨logConst + I, A + 12 * E + 1, by positivity, fun N _ ρ hρ hN x => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hcen : cen (x - x) = 0 := by rw [sub_self]; simp [cen]
  have hfxx : diskFun χ ρ x x = (2 * Real.pi)⁻¹ * Real.log ρ + logConst := by
    have h0 : latLen 0 = 0 := by simp [latLen]
    unfold diskFun diskLog
    rw [hcen, h0, zero_div, hχ.one 0 (by norm_num), one_mul, (latLog_lap 0).1, sub_zero]
  have e : diskFun χ ρ x x + (∑ z, diskFun χ ρ x z * diskSrc χ ρ x z) -
      ((2 * Real.pi)⁻¹ * Real.log ρ + (logConst + I)) =
      (∑ z, diskFun χ ρ x z * diskSrc χ ρ x z) - I := by
    rw [hfxx]
    ring
  rw [e]
  rcases lt_or_ge ρ 12 with h12 | h12
  · have h1 : |∑ z, diskFun χ ρ x z * diskSrc χ ρ x z| ≤ 12 * Cf * Cj := by
      have hl : Real.log ρ ≤ 11 :=
        (Real.log_le_sub_one_of_pos hρ0).trans (by linarith)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun z => 12 * Cf * |diskSrc χ ρ x z|) fun z _ => ?_).trans ?_
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_right (((hf N ρ hρ hN x).1 z).trans ?_) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_left (show 1 + Real.log ρ ≤ 12 by linarith) hCf.le
        linarith
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hj N ρ hρ hN x).2.1 (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [le_div_iff₀ hρ0]
    have h2 : |∑ z, diskFun χ ρ x z * diskSrc χ ρ x z| + |I| ≤ E := by rw [hE]; linarith
    have h3 := mul_le_mul h2 h12.le hρ0.le hE0
    linarith
  -- the three errors
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun s => -(2 * Real.pi)⁻¹ * Real.log s := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Site N → ℝ, s = fun z => latLen (cen (z - x)) / ρ := ⟨_, rfl⟩
  have hs0 : ∀ z, 0 ≤ s z := fun z => by
    rw [hs]
    exact div_nonneg (diskCompare_len_nonneg _) hρ0.le
  have hχ1 : ∀ t, |χ t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hχ.mem t).1], (hχ.mem t).2⟩
  have hfar : ∀ z, diskSrc χ ρ x z ≠ 0 → ρ / 4 ≤ latLen (cen (z - x)) := by
    intro z hz
    have : ¬ latLen (cen (z - x)) + 1 ≤ ρ / 3 := fun h =>
      hz (diskSrc_supp hχ hρ hN x z (Or.inl h))
    linarith
  have h1 : |∑ z, (diskFun χ ρ x z - χ (s z) * k (s z)) * diskSrc χ ρ x z| ≤
      4 * CK * Cj / ρ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun z => 4 * CK / ρ * |diskSrc χ ρ x z|)
      fun z _ => ?_).trans ?_
    · rw [abs_mul]
      by_cases hz : diskSrc χ ρ x z = 0
      · rw [hz, abs_zero, mul_zero, mul_zero]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h4 := hfar z hz
      have hlw : 0 < latLen (cen (z - x)) := by linarith
      have hw0 : cen (z - x) ≠ 0 := fun h0 => by
        rw [h0] at hlw
        simp [latLen] at hlw
      have e1 : diskFun χ ρ x z - χ (s z) * k (s z) =
          χ (s z) * (diskLog ρ (cen (z - x)) + (2 * Real.pi)⁻¹ * Real.log (s z)) := by
        rw [hk, hs]
        unfold diskFun
        ring
      rw [e1, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans ?_
      rw [hs]
      refine (hK ρ hρ0 _ hw0).trans ?_
      rw [div_le_div_iff₀ hlw hρ0]
      have := mul_le_mul_of_nonneg_left
        (show ρ ≤ 4 * latLen (cen (z - x)) by linarith) hCK
      linarith
    · rw [← Finset.mul_sum, show 4 * CK * Cj / ρ = 4 * CK / ρ * Cj by ring]
      exact mul_le_mul_of_nonneg_left (hj N ρ hρ hN x).2.1 (by positivity)
  have h2 : |∑ z, χ (s z) * k (s z) *
      (diskSrc χ ρ x z - (ρ ^ 2)⁻¹ * diskProfile χ (s z))| ≤ 27 * C₁ / ρ := by
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Plane → ℝ,
        Ψ = fun w => if latLen w < 2 * ρ / 3 then 3 * C₁ / ρ ^ 3 else 0 := ⟨_, rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ z, |χ (s z) * k (s z) *
        (diskSrc χ ρ x z - (ρ ^ 2)⁻¹ * diskProfile χ (s z))| ≤ Ψ (cen (z - x)) := by
      intro z
      have hΨ0 : 0 ≤ Ψ (cen (z - x)) := by
        rw [hΨ]
        dsimp only
        split_ifs
        · positivity
        · exact le_rfl
      by_cases h4 : 2 * ρ / 3 ≤ latLen (cen (z - x))
      · have : χ (s z) = 0 := by
          refine hχ.zero _ ?_
          rw [abs_of_nonneg (hs0 z), hs, le_div_iff₀ hρ0]
          linarith
        rw [this, zero_mul, zero_mul, abs_zero]
        exact hΨ0
      rw [not_le] at h4
      by_cases h5 : latLen (cen (z - x)) + 1 ≤ ρ / 3
      · have h6 : diskProfile χ (s z) = 0 := by
          rw [hpq _ (hs0 z)]
          refine hq0 _ (Or.inl ?_)
          rw [abs_of_nonneg (hs0 z), hs, div_le_iff₀ hρ0]
          linarith
        rw [diskSrc_supp hχ hρ hN x z (Or.inl h5), h6, mul_zero, sub_zero, mul_zero, abs_zero]
        exact hΨ0
      have hs4 : 1 / 4 ≤ s z := by
        rw [hs, le_div_iff₀ hρ0]
        linarith
      have hs1 : s z ≤ 1 := by
        rw [hs, div_le_one hρ0]
        linarith
      have hsp : 0 < s z := by linarith
      have hks : |k (s z)| ≤ 3 := by
        have hl0 : Real.log (s z) ≤ 0 := Real.log_nonpos hsp.le hs1
        have hl : -Real.log (s z) ≤ 3 := by
          have h7 := Real.one_sub_inv_le_log_of_pos hsp
          have h8 : (s z)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ hsp (by norm_num)]
            linarith
          linarith
        rw [hk]
        simp only
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
          abs_of_nonpos hl0]
        exact (mul_le_of_le_one_left (by linarith) diskCompare_inv_two_pi).trans hl
      have h9 : |diskSrc χ ρ x z - (ρ ^ 2)⁻¹ * diskProfile χ (s z)| ≤ C₁ / ρ ^ 3 := by
        rw [hs]
        exact hp N ρ hρ hN x z
      have e1 : Ψ (cen (z - x)) = 3 * (C₁ / ρ ^ 3) := by
        rw [hΨ]
        dsimp only
        rw [ite_eq_left h4, mul_div_assoc]
      rw [e1, abs_mul, abs_mul]
      refine mul_le_mul ?_ h9 (abs_nonneg _) (by norm_num)
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans hks
    refine (Finset.sum_le_sum fun z _ => hle z).trans ?_
    rw [diskCompare_sum x Ψ hρ0 hN fun w hw => by rw [hΨ]; exact ite_eq_right (not_lt.2 hw)]
    refine (Finset.sum_le_card_nsmul _ _ (3 * C₁ / ρ ^ 3) fun w _ => ?_).trans ?_
    · rw [hΨ]
      dsimp only
      split_ifs
      · exact le_rfl
      · positivity
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (diskCompare_card (by linarith))
      (by positivity)).trans_eq ?_
    field_simp
    ring
  have h3 : |(∑ z, χ (s z) * k (s z) * ((ρ ^ 2)⁻¹ * diskProfile χ (s z))) - I| ≤
      18 * L / ρ := by
    have e1 : ∑ z, χ (s z) * k (s z) * ((ρ ^ 2)⁻¹ * diskProfile χ (s z)) =
        ∑ w ∈ 𝔅 ρ, (ρ ^ 2)⁻¹ * G ((w.1 : ℝ) / ρ, (w.2 : ℝ) / ρ) := by
      have e2 : ∀ z, χ (s z) * k (s z) * ((ρ ^ 2)⁻¹ * diskProfile χ (s z)) =
          (fun w => (ρ ^ 2)⁻¹ * Φ (latLen w / ρ)) (cen (z - x)) := fun z => by
        have e3 : latLen (cen (z - x)) / ρ = s z := by rw [hs]
        dsimp only
        rw [e3, hΦ, hpq _ (hs0 z), hk]
        ring
      rw [Finset.sum_congr rfl fun z _ => e2 z]
      rw [diskCompare_sum x (fun w => (ρ ^ 2)⁻¹ * Φ (latLen w / ρ)) hρ0 hN fun w hw => ?_]
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [hG, diskCompare_len_div w hρ0.le]
      · have : Φ (latLen w / ρ) = 0 := by
          refine hΦ0 _ ?_
          rw [abs_of_nonneg (div_nonneg (diskCompare_len_nonneg _) hρ0.le), le_div_iff₀ hρ0]
          linarith
        rw [this, mul_zero]
    rw [e1, hI]
    exact diskCompare_riemann G hL hGL hG0 (by linarith)
  have esum : (∑ z, diskFun χ ρ x z * diskSrc χ ρ x z) - I =
      (∑ z, (diskFun χ ρ x z - χ (s z) * k (s z)) * diskSrc χ ρ x z) +
      (∑ z, χ (s z) * k (s z) * (diskSrc χ ρ x z - (ρ ^ 2)⁻¹ * diskProfile χ (s z))) +
      ((∑ z, χ (s z) * k (s z) * ((ρ ^ 2)⁻¹ * diskProfile χ (s z))) - I) := by
    rw [← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  have hfin : 4 * CK * Cj / ρ + 27 * C₁ / ρ + 18 * L / ρ = A / ρ := by
    rw [hA]
    ring
  rw [esum]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans
    ?_)
  rw [hfin]
  exact div_le_div_of_nonneg_right (by linarith) hρ0.le

/-! ### Two meshes, §62.1 [ss:point-bridge:1] -/

set_option quotPrecheck false in
/-- The periodic copies of the interval of half width `4r/3` about `X`. -/
local notation (name := diskCompare_copies) "𝔍" X:max r:max =>
  (Set.Icc (X - 1 - 4 * r / 3) (X - 1 + 4 * r / 3) ∪ Set.Icc (X - 4 * r / 3) (X + 4 * r / 3) ∪
    Set.Icc (X + 1 - 4 * r / 3) (X + 1 + 4 * r / 3))

private lemma diskCompare_volume (X r : ℝ) (hr : 0 ≤ r) :
    volume (𝔍 X r) ≤ ENNReal.ofReal (8 * r) := by
  have h : ∀ Y : ℝ, volume (Set.Icc (Y - 4 * r / 3) (Y + 4 * r / 3)) =
      ENNReal.ofReal (8 * r / 3) := fun Y => by
    rw [Real.volume_Icc]
    congr 1
    ring
  refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans_eq ?_)
  rw [h, h, h, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma diskCompare_mem_copies {t X r : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hX : X ∈ Set.Ico (0 : ℝ) 1) (hr : r ≤ 1 / 2) (k : ℤ) (h : |t - X - k| ≤ 4 * r / 3) :
    t ∈ 𝔍 X r := by
  have h' := abs_le.1 h
  have h1 : (-2 : ℝ) < k := by linarith [h'.2, ht.1, hX.2]
  have h2 : (k : ℝ) < 2 := by linarith [h'.1, ht.2, hX.1]
  have h3 : -2 < k := by exact_mod_cast h1
  have h4 : k < 2 := by exact_mod_cast h2
  have h5 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases h5 with rfl | rfl | rfl <;> push_cast at h'
  · exact Or.inl (Or.inl ⟨by linarith [h'.1], by linarith [h'.2]⟩)
  · exact Or.inl (Or.inr ⟨by linarith [h'.1], by linarith [h'.2]⟩)
  · exact Or.inr ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- The representative of a difference on the torus, in the unit square. -/
private lemma diskCompare_repr {N : ℕ} [NeZero N] (a b : ZMod N) : ∃ k : ℤ,
    (((a - b).valMinAbs : ℤ) : ℝ) / N = (a.val : ℝ) / N - (b.val : ℝ) / N - k ∧
      |(((a - b).valMinAbs : ℤ) : ℝ) / N| ≤ 1 / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (((a - b).valMinAbs : ℤ) : ZMod N) = (((a.val : ℤ) - b.val : ℤ) : ZMod N) := by
    rw [ZMod.coe_valMinAbs]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h2 : 2 * |(a - b).valMinAbs| ≤ N := by
    have := ZMod.natAbs_valMinAbs_le (a - b)
    rw [Int.abs_eq_natAbs]
    omega
  refine ⟨k, ?_, ?_⟩
  · have h3 : (((a - b).valMinAbs : ℤ) : ℝ) = (a.val : ℝ) - (b.val : ℝ) - N * k := by
      have : (a - b).valMinAbs = (a.val : ℤ) - b.val - N * k := by omega
      rw [this]
      push_cast
      ring
    rw [h3]
    field_simp
  · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have : 2 * |(((a - b).valMinAbs : ℤ) : ℝ)| ≤ N := by exact_mod_cast h2
    linarith

/-- The distances to the nearest integer translate differ by at most the difference. -/
private lemma diskCompare_dist {d d' δ δ' : ℝ} {k k' : ℤ} (hd : d = δ - k) (hd' : d' = δ' - k')
    (h : |d| ≤ 1 / 2) (h' : |d'| ≤ 1 / 2) : |(|d| - |d'|)| ≤ |δ - δ'| := by
  have key : ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ m : ℤ, |a| ≤ |a - m| := by
    intro a ha m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h2 := abs_sub_abs_le_abs_sub (m : ℝ) a
    rw [abs_sub_comm] at h2
    linarith
  have h1 : |d| ≤ |d'| + |δ - δ'| := by
    refine (key d h (k' - k)).trans ?_
    have e : d - ((k' - k : ℤ) : ℝ) = d' + (δ - δ') := by
      rw [hd, hd']
      push_cast
      ring
    rw [e]
    exact abs_add_le _ _
  have h2 : |d'| ≤ |d| + |δ - δ'| := by
    refine (key d' h' (k - k')).trans ?_
    have e : d' - ((k - k' : ℤ) : ℝ) = d + (δ' - δ) := by
      rw [hd, hd']
      push_cast
      ring
    rw [e, abs_sub_comm δ δ']
    exact abs_add_le _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma diskCompare_val_mem {N : ℕ} [NeZero N] (a : ZMod N) :
    (a.val : ℝ) / N ∈ Set.Ico (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact ⟨by positivity, (div_lt_one hN).2 (by exact_mod_cast ZMod.val_lt a)⟩

/-- The pieces on which a source does not vanish lie near the contact. -/
private lemma diskCompare_near {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {M : ℕ} [NeZero M] {r : ℝ}
    (hr : r ≤ 1 / 2) (hrM : 3 ≤ r * M) (x y : Site M) (h : diskSrc χ (r * M) x y ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ meshCell M y) (hp1 : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    p ∈ (𝔍 ((x.1.val : ℝ) / M) r) ×ˢ (𝔍 ((x.2.val : ℝ) / M) r) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h2 : 2 * (r * M) ≤ M := by
    have := mul_le_mul_of_nonneg_right hr hM.le
    linarith
  have hw : latLen (cen (y - x)) < 2 * (r * M) / 3 + 1 :=
    lt_of_not_ge fun hfar => h (diskSrc_supp hχ hrM h2 x y (Or.inr hfar))
  have h1M : (M : ℝ)⁻¹ ≤ r / 3 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hM (by norm_num)]
    linarith
  have key : ∀ (t : ℝ) (a b : ZMod M), t ∈ Set.Ico (0 : ℝ) 1 →
      t ∈ Set.Ico ((a.val : ℝ) / M) ((a.val + 1) / M) →
      |(((a - b).valMinAbs : ℤ) : ℝ)| ≤ latLen (cen (y - x)) → t ∈ 𝔍 ((b.val : ℝ) / M) r := by
    intro t a b ht hta hlen
    obtain ⟨k, hk, -⟩ := diskCompare_repr a b
    refine diskCompare_mem_copies ht (diskCompare_val_mem b) hr k ?_
    have e1 : ((a.val : ℝ) + 1) / M = (a.val : ℝ) / M + (M : ℝ)⁻¹ := by ring
    rw [e1] at hta
    have h3 : |t - (a.val : ℝ) / M| ≤ (M : ℝ)⁻¹ := by
      rw [abs_of_nonneg (by linarith [hta.1])]
      linarith [hta.2]
    have h4 : |(((a - b).valMinAbs : ℤ) : ℝ) / M| ≤ r := by
      rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
      linarith
    have e2 : t - (b.val : ℝ) / M - k =
        (t - (a.val : ℝ) / M) + (((a - b).valMinAbs : ℤ) : ℝ) / M := by
      rw [hk]
      ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    linarith
  exact ⟨key _ _ _ hp1.1 hp.1 (diskCompare_abs_fst (cen (y - x))),
    key _ _ _ hp1.2 hp.2 (diskCompare_abs_snd (cen (y - x)))⟩

/-- The sources of two meshes with the same centre and the same radius `r` in the unit square, as
densities on the pieces of a common refinement: their distance in `L²` is `O(r⁻² / N')`, with `N'`
the coarser side, §62.1 [ss:point-bridge:1]. -/
theorem disk_step {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 < C ∧
    ∀ (N N' : ℕ) [NeZero N] [NeZero N'] (r : ℝ), N' ≤ N → 0 < r → r ≤ 1 / 2 → 3 ≤ r * N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
      IsPieces S → IsRefined N S c → IsRefined N' S c' → ∀ (x : Site N) (x' : Site N'),
      (x.1.val : ℝ) / N = x'.1.val / N' → (x.2.val : ℝ) / N = x'.2.val / N' →
        ∑ i, pieceArea S i * ((N : ℝ) ^ 2 * diskSrc χ (r * N) x (c i) -
          (N' : ℝ) ^ 2 * diskSrc χ (r * N') x' (c' i)) ^ 2 ≤ C / (r ^ 2 * N') ^ 2 := by
  obtain ⟨C₁, hC₁, hp⟩ := diskSrc_profile hχ
  obtain ⟨q, hq, hq0, hpq⟩ := diskCompare_profile_ext hχ
  obtain ⟨-, L, -, hL, -, hqL⟩ := diskCompare_lip hq fun s hs => hq0 s (Or.inr hs)
  refine ⟨64 * (4 * L + 2 * C₁) ^ 2 + 1, by positivity, ?_⟩
  intro N N' _ _ r hNN hr hr2 hrN ι _ S c c' hS hc hc' x x' hx1 hx2
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN' : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N')
  have hle : (N' : ℝ) ≤ N := by exact_mod_cast hNN
  have hrN0 : 3 ≤ r * N := hrN.trans (mul_le_mul_of_nonneg_left hle hr.le)
  have h2N : 2 * (r * N) ≤ N := by
    have := mul_le_mul_of_nonneg_right hr2 hN.le
    linarith
  have h2N' : 2 * (r * N') ≤ N' := by
    have := mul_le_mul_of_nonneg_right hr2 hN'.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (4 * L + 2 * C₁) / (r ^ 3 * N') := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ι → ℝ, D = fun i => (N : ℝ) ^ 2 * diskSrc χ (r * N) x (c i) -
      (N' : ℝ) ^ 2 * diskSrc χ (r * N') x' (c' i) := ⟨_, rfl⟩
  -- the two sources differ by at most `K` on a nonempty piece
  have hdiff : ∀ i, (S i).Nonempty → |D i| ≤ K := by
    intro i hi
    have hcor := meshCell_corner_le hc hc' hi
    have hN1 : (1 : ℝ) / N ≤ 1 / N' := one_div_le_one_div_of_le hN' hle
    have coord : ∀ (a b : ZMod N) (a' b' : ZMod N'),
        (b.val : ℝ) / N = b'.val / N' → |(a.val : ℝ) / N - a'.val / N'| ≤ 1 / N + 1 / N' →
        |(|(((a - b).valMinAbs : ℤ) : ℝ) / N| - |(((a' - b').valMinAbs : ℤ) : ℝ) / N'|)| ≤
          2 / N' := by
      intro a b a' b' hb ha
      obtain ⟨k, hk, hk2⟩ := diskCompare_repr a b
      obtain ⟨k', hk', hk2'⟩ := diskCompare_repr a' b'
      refine (diskCompare_dist hk hk' hk2 hk2').trans ?_
      have e : (a.val : ℝ) / N - b.val / N - (a'.val / N' - b'.val / N') =
          (a.val : ℝ) / N - a'.val / N' := by
        rw [hb]
        ring
      have e2 : (2 : ℝ) / N' = 1 / N' + 1 / N' := by ring
      rw [e, e2]
      linarith
    have hlen : |latLen (cen (c i - x)) / N - latLen (cen (c' i - x')) / N'| ≤ 4 / N' := by
      rw [diskCompare_len_div _ hN.le, diskCompare_len_div _ hN'.le]
      refine (diskCompare_sqrt_dist _ _ _ _).trans ?_
      have e : (4 : ℝ) / N' = 2 / N' + 2 / N' := by ring
      rw [e]
      exact add_le_add (coord _ _ _ _ hx1 hcor.1) (coord _ _ _ _ hx2 hcor.2)
    have err : ∀ (M : ℕ) [NeZero M], 3 ≤ r * M → 2 * (r * M) ≤ M → (N' : ℝ) ≤ M →
        ∀ y z : Site M, |(M : ℝ) ^ 2 * diskSrc χ (r * M) y z -
          (r ^ 2)⁻¹ * q (latLen (cen (z - y)) / (r * M))| ≤ C₁ / (r ^ 3 * N') := by
      intro M _ h3 h2 hNM y z
      have hM : (0 : ℝ) < M := lt_of_lt_of_le hN' hNM
      have h := hp M (r * M) h3 h2 y z
      rw [hpq _ (div_nonneg (diskCompare_len_nonneg _) (by positivity))] at h
      have e : (M : ℝ) ^ 2 * diskSrc χ (r * M) y z -
          (r ^ 2)⁻¹ * q (latLen (cen (z - y)) / (r * M)) =
          (M : ℝ) ^ 2 * (diskSrc χ (r * M) y z -
            ((r * M) ^ 2)⁻¹ * q (latLen (cen (z - y)) / (r * M))) := by
        field_simp
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
      have e2 : (M : ℝ) ^ 2 * (C₁ / (r * M) ^ 3) = C₁ / (r ^ 3 * M) := by
        field_simp
      rw [e2]
      exact div_le_div_of_nonneg_left hC₁.le (by positivity)
        (mul_le_mul_of_nonneg_left hNM (pow_nonneg hr.le 3))
    have a := err N hrN0 h2N hle x (c i)
    have b := err N' hrN h2N' le_rfl x' (c' i)
    have m : |(r ^ 2)⁻¹ * q (latLen (cen (c i - x)) / (r * N)) -
        (r ^ 2)⁻¹ * q (latLen (cen (c' i - x')) / (r * N'))| ≤ 4 * L / (r ^ 3 * N') := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hr 2))]
      have h1 : |latLen (cen (c i - x)) / (r * N) - latLen (cen (c' i - x')) / (r * N')| ≤
          4 / N' / r := by
        have e : latLen (cen (c i - x)) / (r * N) - latLen (cen (c' i - x')) / (r * N') =
            (latLen (cen (c i - x)) / N - latLen (cen (c' i - x')) / N') / r := by
          field_simp
        rw [e, abs_div, abs_of_pos hr]
        exact div_le_div_of_nonneg_right hlen hr.le
      refine (mul_le_mul_of_nonneg_left ((hqL _ _).trans (mul_le_mul_of_nonneg_left h1 hL))
        (inv_nonneg.2 (pow_nonneg hr.le 2))).trans_eq ?_
      field_simp
    have e : D i = ((N : ℝ) ^ 2 * diskSrc χ (r * N) x (c i) -
          (r ^ 2)⁻¹ * q (latLen (cen (c i - x)) / (r * N))) -
        ((N' : ℝ) ^ 2 * diskSrc χ (r * N') x' (c' i) -
          (r ^ 2)⁻¹ * q (latLen (cen (c' i - x')) / (r * N'))) +
        ((r ^ 2)⁻¹ * q (latLen (cen (c i - x)) / (r * N)) -
          (r ^ 2)⁻¹ * q (latLen (cen (c' i - x')) / (r * N'))) := by
      rw [hD]
      ring
    have e2 : K = C₁ / (r ^ 3 * N') + C₁ / (r ^ 3 * N') + 4 * L / (r ^ 3 * N') := by
      rw [hK]
      ring
    rw [e, e2]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a b)) m)
  -- the pieces on which they differ have a total area of order `r²`
  obtain ⟨T, hT⟩ : ∃ T : Finset ι,
      T = Finset.univ.filter fun i => D i ≠ 0 ∧ (S i).Nonempty := ⟨_, rfl⟩
  have hsub : ∀ i ∈ T, S i ⊆
      (𝔍 ((x.1.val : ℝ) / N) r) ×ˢ (𝔍 ((x.2.val : ℝ) / N) r) := by
    intro i hi p hpi
    rw [hT, Finset.mem_filter] at hi
    have hsq : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
      hS.cover ▸ Set.mem_iUnion.2 ⟨i, hpi⟩
    by_cases h : diskSrc χ (r * N) x (c i) = 0
    · have h' : diskSrc χ (r * N') x' (c' i) ≠ 0 := fun h' => hi.2.1 (by
        rw [hD]
        simp only [h, h', mul_zero, sub_zero])
      have := diskCompare_near hχ hr2 hrN x' (c' i) h' (hc' i hpi) hsq
      rwa [← hx1, ← hx2] at this
    · exact diskCompare_near hχ hr2 hrN0 x (c i) h (hc i hpi) hsq
  have harea : ∑ i ∈ T, pieceArea S i ≤ 64 * r ^ 2 := by
    have hfin : ∀ i, volume (S i) ≠ ⊤ := fun i => by
      refine ne_top_of_le_ne_top ?_ (measure_mono (hS.cover ▸ Set.subset_iUnion S i))
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 : volume (⋃ i ∈ T, S i) ≤ ENNReal.ofReal (8 * r) * ENNReal.ofReal (8 * r) := by
      refine (measure_mono (Set.iUnion₂_subset hsub)).trans ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact mul_le_mul' (diskCompare_volume _ r hr.le) (diskCompare_volume _ r hr.le)
    rw [measure_biUnion_finset (hS.disj.set_pairwise _) fun i _ => hS.meas i] at h1
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_sum fun i _ => hfin i, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h2
    unfold pieceArea
    exact h2.trans_eq (by ring)
  have hD' : ∀ i, (N : ℝ) ^ 2 * diskSrc χ (r * N) x (c i) -
      (N' : ℝ) ^ 2 * diskSrc χ (r * N') x' (c' i) = D i := fun i => by rw [hD]
  simp only [hD']
  have hfilter : ∑ i ∈ T, pieceArea S i * D i ^ 2 = ∑ i, pieceArea S i * D i ^ 2 := by
    rw [hT]
    refine Finset.sum_filter_of_ne fun i _ h => ⟨fun h0 => h ?_, ?_⟩
    · rw [h0, zero_pow two_ne_zero, mul_zero]
    · by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      exact h (by rw [pieceArea, h0, measure_empty, ENNReal.toReal_zero, zero_mul])
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  rw [← hfilter]
  calc ∑ i ∈ T, pieceArea S i * D i ^ 2 ≤ ∑ i ∈ T, pieceArea S i * K ^ 2 := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [hT, Finset.mem_filter] at hi
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff i hi.2.2) 2
    _ = (∑ i ∈ T, pieceArea S i) * K ^ 2 := by rw [Finset.sum_mul]
    _ ≤ 64 * r ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right harea (sq_nonneg _)
    _ = 64 * (4 * L + 2 * C₁) ^ 2 / (r ^ 2 * N') ^ 2 := by
        rw [hK]
        field_simp
    _ ≤ (64 * (4 * L + 2 * C₁) ^ 2 + 1) / (r ^ 2 * N') ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end AndersonEdge
