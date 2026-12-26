module

public import AndersonEdge.Readings.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cut lattice logarithm at a contact

The function `f_x` and the source `j_x` of §62.1 [ss:point-bridge:1] on one periodic square, in the
unit of one site: `f_x` is the free lattice logarithm of radius `ρ` cut off between `ρ/3` and
`2ρ/3`, and `j_x = 1_x - L f_x` with `L = 4 - A`. In the unit `h⁻¹` of the text the radius is
`r = h ρ` and the source is `h⁻² j_x`.
-/

@[expose] public section

open scoped ContDiff
open Filter
open scoped Topology

noncomputable section

namespace AndersonEdge

open Packet Readings

/-- The additive constant `c₀` of the lattice logarithm: `latLog z = (2π)⁻¹ log |z| + c₀ + O(1/|z|)`
(§62.1 [ss:point-bridge:1]). -/
def logConst : ℝ :=
  limUnder atTop fun n : ℕ => latLog ((n : ℤ), 0) - (2 * Real.pi)⁻¹ * Real.log n

/-- `K_r` of §62.1 [ss:point-bridge:1] with `ρ = r/h`: `K(0) = (2π)⁻¹ log ρ + c₀` and
`K(z) = (2π)⁻¹ log (ρ/|z|) + O(1/|z|)` in site units. -/
def diskLog (ρ : ℝ) (z : Plane) : ℝ := (2 * Real.pi)⁻¹ * Real.log ρ + logConst - latLog z

/-- The radial cutoff `χ` of §62.1 [ss:point-bridge:1], as a function of the radius. -/
structure IsDiskCutoff (χ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- It is one through `1/3`. -/
  one : ∀ t, |t| ≤ 1 / 3 → χ t = 1
  /-- It is zero from `2/3` on. -/
  zero : ∀ t, 2 / 3 ≤ |t| → χ t = 0
  /-- Its values are in `[0, 1]`. -/
  mem : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1

section

variable {N : ℕ} [NeZero N]

/-- `f_x(z) = χ(|z - x|/ρ) K(z - x)`, §62.1 [ss:point-bridge:1]. -/
def diskFun (χ : ℝ → ℝ) (ρ : ℝ) (x z : Site N) : ℝ :=
  χ (latLen (cen (z - x)) / ρ) * diskLog ρ (cen (z - x))

/-- `j_x = 1_x - L f_x`, §62.1 [ss:point-bridge:1], in the unit of one site. -/
def diskSrc (χ : ℝ → ℝ) (ρ : ℝ) (x z : Site N) : ℝ :=
  (if z = x then 1 else 0) - latLap 1 (diskFun χ ρ x) z

end

/-- The constant of the lattice logarithm is `logConst`, §62.1 [ss:point-bridge:1]. -/
theorem logConst_spec : ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, x ≠ 0 →
    |latLog x - ((2 * Real.pi)⁻¹ * Real.log (latLen x) + logConst)| ≤ C / latLen x := by
  obtain ⟨c, C, hC, h⟩ := latLog_value
  have hlim : Tendsto (fun n : ℕ => latLog ((n : ℤ), 0) - (2 * Real.pi)⁻¹ * Real.log n)
      atTop (𝓝 c) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_const_div_atTop_nhds_zero_nat C))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : (((n : ℤ), 0) : Plane) ≠ 0 := fun h0 => by
      have : (n : ℤ) = 0 := congrArg Prod.fst h0
      omega
    have hlen : latLen ((n : ℤ), 0) = n := by simp [latLen, Real.sqrt_sq]
    have := h _ hx
    rw [hlen] at this
    rw [Real.norm_eq_abs, sub_sub]
    exact this
  have hc : logConst = c := hlim.limUnder_eq
  exact ⟨C, hC, by rw [hc]; exact h⟩

/-! ### Lengths and the four steps, §62.1 [ss:point-bridge:1] -/

/-- The four unit steps of the plane. -/
local notation "σ₄" => (![(1, 0), (-1, 0), (0, 1), (0, -1)] : Fin 4 → ℤ × ℤ)

private lemma diskSource_len_norm (w : Plane) :
    latLen w = ‖(⟨(w.1 : ℝ), (w.2 : ℝ)⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_mk]
  unfold latLen
  ring_nf

private lemma diskSource_len_zero : latLen 0 = 0 := by simp [latLen]

private lemma diskSource_len_nonneg (w : Plane) : 0 ≤ latLen w := Real.sqrt_nonneg _

private lemma diskSource_len_add (w e : Plane) : latLen (w + e) ≤ latLen w + latLen e := by
  have h : (⟨((w + e).1 : ℝ), ((w + e).2 : ℝ)⟩ : ℂ) =
      (⟨(w.1 : ℝ), (w.2 : ℝ)⟩ : ℂ) + ⟨(e.1 : ℝ), (e.2 : ℝ)⟩ := by
    apply Complex.ext <;> simp
  rw [diskSource_len_norm, diskSource_len_norm w, diskSource_len_norm e, h]
  exact norm_add_le _ _

private lemma diskSource_len_le (w e : Plane) : latLen w ≤ latLen (w + e) + latLen e := by
  have h := diskSource_len_add (w + e) (-e)
  have hn : latLen (-e) = latLen e := by simp [latLen]
  rwa [add_neg_cancel_right, hn] at h

private lemma diskSource_len_step (i : Fin 4) : latLen (σ₄ i) = 1 := by
  fin_cases i <;> simp [latLen]

private lemma diskSource_len_step_le (w : Plane) (i : Fin 4) : latLen (w + σ₄ i) ≤ latLen w + 1 :=
  (diskSource_len_add _ _).trans_eq (by rw [diskSource_len_step])

private lemma diskSource_le_len_step (w : Plane) (i : Fin 4) :
    latLen w ≤ latLen (w + σ₄ i) + 1 :=
  (diskSource_len_le w (σ₄ i)).trans_eq (by rw [diskSource_len_step])

private lemma diskSource_abs_fst (w : Plane) : |(w.1 : ℝ)| ≤ latLen w :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma diskSource_abs_snd (w : Plane) : |(w.2 : ℝ)| ≤ latLen w :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma diskSource_one_le_len {w : Plane} (hw : w ≠ 0) : 1 ≤ latLen w := by
  have h : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hw (Prod.ext h.1 h.2)
  rcases h with h | h
  · refine le_trans ?_ (diskSource_abs_fst w)
    exact_mod_cast Int.one_le_abs h
  · refine le_trans ?_ (diskSource_abs_snd w)
    exact_mod_cast Int.one_le_abs h

private lemma diskSource_ne_zero {w : Plane} (h : 0 < latLen w) : w ≠ 0 := by
  rintro rfl
  rw [diskSource_len_zero] at h
  exact lt_irrefl _ h

private lemma diskSource_inv_two_pi : (2 * Real.pi)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

private lemma diskSource_cut_one {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {ρ : ℝ} (hρ : 0 < ρ)
    {w : Plane} (h : latLen w ≤ ρ / 3) : χ (latLen w / ρ) = 1 := by
  refine hχ.one _ ?_
  rw [abs_of_nonneg (div_nonneg (diskSource_len_nonneg w) hρ.le), div_le_iff₀ hρ]
  linarith

private lemma diskSource_cut_zero {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {ρ : ℝ} (hρ : 0 < ρ)
    {w : Plane} (h : 2 * ρ / 3 ≤ latLen w) : χ (latLen w / ρ) = 0 := by
  refine hχ.zero _ ?_
  rw [abs_of_nonneg (div_nonneg (diskSource_len_nonneg w) hρ.le), le_div_iff₀ hρ]
  linarith

/-! ### From the torus to the plane, §62.1 [ss:point-bridge:1] -/

private lemma diskSource_coord {N : ℕ} [NeZero N] (a : ZMod N) (s : ℤ) (hs : |s| ≤ 1) :
    (a + (s : ZMod N)).valMinAbs = a.valMinAbs + s ∨
      ((N : ℤ) ≤ 2 * |a.valMinAbs + s| ∧
        (N : ℤ) - 2 ≤ 2 * |(a + (s : ZMod N)).valMinAbs|) := by
  by_cases h : (a.valMinAbs + s) * 2 ∈ Set.Ioc (-(N : ℤ)) N
  · exact Or.inl ((ZMod.valMinAbs_spec _ _).2 ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs], h⟩)
  · right
    have h1 : (N : ℤ) ≤ 2 * |a.valMinAbs + s| := by
      rw [Set.mem_Ioc, not_and_or] at h
      rcases abs_cases (a.valMinAbs + s) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    refine ⟨h1, ?_⟩
    have hmem := (a + (s : ZMod N)).valMinAbs_mem_Ioc
    have hdvd : (N : ℤ) ∣ (a + (s : ZMod N)).valMinAbs - (a.valMinAbs + s) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, ZMod.coe_valMinAbs,
        ZMod.coe_valMinAbs, sub_self]
    have hne : (a + (s : ZMod N)).valMinAbs - (a.valMinAbs + s) ≠ 0 := fun h0 => h (by
      rwa [← sub_eq_zero.1 h0])
    have h2 : (N : ℤ) ≤ |(a + (s : ZMod N)).valMinAbs - (a.valMinAbs + s)| :=
      Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hdvd)
    have h3 := a.valMinAbs_mem_Ioc
    rw [Set.mem_Ioc] at h3
    have h4 := abs_sub (a + (s : ZMod N)).valMinAbs (a.valMinAbs + s)
    have h5 : |a.valMinAbs + s| ≤ |a.valMinAbs| + 1 := (abs_add_le _ _).trans (by omega)
    have h6 : 2 * |a.valMinAbs| ≤ N := by
      rcases abs_cases a.valMinAbs with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    omega

/-- A step on the torus is the step of the representative in the plane, or both are far. -/
private lemma diskSource_cen_step {N : ℕ} [NeZero N] (v : Site N) (i : Fin 4) :
    cen (v + (((σ₄ i).1 : ZMod N), ((σ₄ i).2 : ZMod N))) = cen v + σ₄ i ∨
      ((N : ℝ) / 2 ≤ latLen (cen v + σ₄ i) ∧
        (N : ℝ) / 2 - 1 ≤ latLen (cen (v + (((σ₄ i).1 : ZMod N), ((σ₄ i).2 : ZMod N))))) := by
  have hs : |(σ₄ i).1| ≤ 1 ∧ |(σ₄ i).2| ≤ 1 := by fin_cases i <;> simp
  have key : ∀ (a m : ℤ) (w : Plane), m ≤ 2 * |a| → |(a : ℝ)| ≤ latLen w →
      (m : ℝ) / 2 ≤ latLen w := by
    intro a m w h1 h2
    have : (m : ℝ) ≤ 2 * |(a : ℝ)| := by exact_mod_cast h1
    linarith
  have e : (N : ℝ) / 2 - 1 = (((N : ℤ) - 2 : ℤ) : ℝ) / 2 := by
    push_cast
    ring
  have e' : (N : ℝ) / 2 = (((N : ℤ)) : ℝ) / 2 := by rw [Int.cast_natCast]
  rcases diskSource_coord v.1 _ hs.1 with h1 | ⟨h1, h1'⟩
  · rcases diskSource_coord v.2 _ hs.2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Prod.ext h1 h2)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [e']
        exact key _ _ _ h2 (diskSource_abs_snd (cen v + σ₄ i))
      · rw [e]
        exact key _ _ _ h2' (diskSource_abs_snd (cen (v + (((σ₄ i).1 : ZMod N),
          ((σ₄ i).2 : ZMod N)))))
  · refine Or.inr ⟨?_, ?_⟩
    · rw [e']
      exact key _ _ _ h1 (diskSource_abs_fst (cen v + σ₄ i))
    · rw [e]
      exact key _ _ _ h1' (diskSource_abs_fst (cen (v + (((σ₄ i).1 : ZMod N),
        ((σ₄ i).2 : ZMod N)))))

private lemma diskSource_fun_step {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {N : ℕ} [NeZero N] {ρ : ℝ}
    (hρ : 3 ≤ ρ) (hN : 2 * ρ ≤ N) (x z : Site N) (i : Fin 4) :
    diskFun χ ρ x (z + (((σ₄ i).1 : ZMod N), ((σ₄ i).2 : ZMod N))) =
      χ (latLen (cen (z - x) + σ₄ i) / ρ) * diskLog ρ (cen (z - x) + σ₄ i) := by
  have hρ0 : 0 < ρ := by linarith
  unfold diskFun
  rw [add_sub_right_comm]
  rcases diskSource_cen_step (z - x) i with h | ⟨h1, h2⟩
  · rw [h]
  · rw [diskSource_cut_zero hχ hρ0 (le_trans (by linarith) h2),
      diskSource_cut_zero hχ hρ0 (le_trans (by linarith) h1), zero_mul, zero_mul]

private lemma diskSource_latLap {N : ℕ} [NeZero N] (f : Site N → ℝ) (z : Site N) :
    latLap 1 f z =
      ∑ i : Fin 4, (f z - f (z + (((σ₄ i).1 : ZMod N), ((σ₄ i).2 : ZMod N)))) := by
  have e1 : z - (1, 0) = z + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : z - (0, 1) = z + (0, -1) := by ext <;> simp [sub_eq_add_neg]
  simp [latLap, Fin.sum_univ_four, e1, e2]

/-- The source on the torus is the source of the plane at the representative. -/
private lemma diskSource_src_eq {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {N : ℕ} [NeZero N] {ρ : ℝ}
    (hρ : 3 ≤ ρ) (hN : 2 * ρ ≤ N) (x z : Site N) :
    diskSrc χ ρ x z = (if cen (z - x) = 0 then 1 else 0) -
      ∑ i : Fin 4, (χ (latLen (cen (z - x)) / ρ) * diskLog ρ (cen (z - x)) -
        χ (latLen (cen (z - x) + σ₄ i) / ρ) * diskLog ρ (cen (z - x) + σ₄ i)) := by
  have h0 : z = x ↔ cen (z - x) = 0 := by
    rw [← sub_eq_zero]
    simp [cen, Prod.ext_iff]
  have h1 : ∀ i : Fin 4, diskFun χ ρ x z -
        diskFun χ ρ x (z + (((σ₄ i).1 : ZMod N), ((σ₄ i).2 : ZMod N))) =
      χ (latLen (cen (z - x)) / ρ) * diskLog ρ (cen (z - x)) -
        χ (latLen (cen (z - x) + σ₄ i) / ρ) * diskLog ρ (cen (z - x) + σ₄ i) := fun i => by
    rw [diskSource_fun_step hχ hρ hN x z i, diskFun]
  unfold diskSrc
  rw [diskSource_latLap, Finset.sum_congr rfl fun i _ => h1 i, if_congr h0 rfl rfl]

private lemma diskSource_lap_log (w : Plane) :
    ∑ i : Fin 4, (latLog (w + σ₄ i) - latLog w) = if w = 0 then 1 else 0 := by
  have h := (latLog_lap w).2.2
  have e1 : w - (1, 0) = w + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : w - (0, 1) = w + (0, -1) := by ext <;> simp [sub_eq_add_neg]
  rw [e1, e2] at h
  simp [Fin.sum_univ_four]
  split_ifs at h ⊢ <;> linarith

/-! ### The support of the source, §62.1 [ss:point-bridge:1] -/

private lemma diskSource_src_zero {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {ρ : ℝ} (hρ : 3 ≤ ρ)
    (w : Plane) (h : latLen w + 1 ≤ ρ / 3 ∨ 2 * ρ / 3 + 1 ≤ latLen w) :
    (if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
      χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i)) = 0 := by
  have hρ0 : 0 < ρ := by linarith
  rcases h with h | h
  · have hw : χ (latLen w / ρ) = 1 := diskSource_cut_one hχ hρ0 (by linarith)
    have hs : ∀ i : Fin 4, χ (latLen (w + σ₄ i) / ρ) = 1 := fun i =>
      diskSource_cut_one hχ hρ0 (by linarith [diskSource_len_step_le w i])
    have hsum : ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
          χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i)) =
        ∑ i : Fin 4, (latLog (w + σ₄ i) - latLog w) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hw, hs i]
        unfold diskLog
        ring
    rw [hsum, diskSource_lap_log, sub_self]
  · have hw : χ (latLen w / ρ) = 0 := diskSource_cut_zero hχ hρ0 (by linarith)
    have hs : ∀ i : Fin 4, χ (latLen (w + σ₄ i) / ρ) = 0 := fun i =>
      diskSource_cut_zero hχ hρ0 (by linarith [diskSource_le_len_step w i])
    have h0 : w ≠ 0 := diskSource_ne_zero (by linarith)
    rw [ite_eq_right h0, Finset.sum_eq_zero fun i _ => by rw [hw, hs i]; ring, sub_zero]

/-- The source `j_x` vanishes within `ρ/3 - 1` of the contact and from `2ρ/3 + 1` on,
§62.1 [ss:point-bridge:1]. -/
theorem diskSrc_supp {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {N : ℕ} [NeZero N] {ρ : ℝ} (hρ : 3 ≤ ρ)
    (hN : 2 * ρ ≤ N) (x z : Site N)
    (h : latLen (cen (z - x)) + 1 ≤ ρ / 3 ∨ 2 * ρ / 3 + 1 ≤ latLen (cen (z - x))) :
    diskSrc χ ρ x z = 0 := by
  rw [diskSource_src_eq hχ hρ hN]
  exact diskSource_src_zero hχ hρ _ h

/-! ### Differences of the cutoff and of the logarithm, §62.1 [ss:point-bridge:1] -/

/-- The cutoff as a function of the squared radius has two bounded derivatives. -/
private lemma diskSource_radial {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ M : ℝ, 0 ≤ M ∧
    (∀ a b : ℝ, |χ (Real.sqrt a) - χ (Real.sqrt b)| ≤ M * |a - b|) ∧
    (∀ s δ : ℝ, |χ (Real.sqrt (s + δ)) - χ (Real.sqrt s) -
      deriv (fun t => χ (Real.sqrt t)) s * δ| ≤ M * δ ^ 2) ∧
    ∀ s : ℝ, |deriv (fun t => χ (Real.sqrt t)) s| ≤ M := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun t => χ (Real.sqrt t) := ⟨_, rfl⟩
  have hθ' : ∀ t, χ (Real.sqrt t) = θ t := fun t => by rw [hθ]
  simp only [hθ']
  have hone : ∀ s : ℝ, s < 1 / 9 → θ =ᶠ[𝓝 s] fun _ => 1 := by
    intro s hs
    filter_upwards [Iio_mem_nhds hs] with t ht
    rw [← hθ']
    refine hχ.one _ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg t)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have : t < 1 / 9 := ht
    linarith
  have hzero : ∀ s : ℝ, 4 / 9 < s → θ =ᶠ[𝓝 s] fun _ => 0 := by
    intro s hs
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [← hθ']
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
  have hsm' := (contDiff_infty_iff_deriv.1 hsm).2
  have hsm'' := (contDiff_infty_iff_deriv.1 hsm').2
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hsm'.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hsm''.continuous.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl, zero_le_one⟩)
  have hout : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → deriv θ s = 0 ∧ deriv (deriv θ) s = 0 := by
    intro s hs
    have h : ∃ c : ℝ, θ =ᶠ[𝓝 s] fun _ => c := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · exact ⟨1, hone s (by linarith)⟩
      · exact ⟨0, hzero s (by linarith)⟩
    obtain ⟨c, hc⟩ := h
    have h1 : deriv θ =ᶠ[𝓝 s] fun _ => 0 := by
      have := hc.deriv
      rwa [deriv_const'] at this
    refine ⟨h1.eq_of_nhds, ?_⟩
    rw [h1.deriv_eq, deriv_const]
  have h1 : ∀ s : ℝ, |deriv θ s| ≤ max A B := fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact (hA s hs).trans (le_max_left _ _)
    · rw [(hout s hs).1, abs_zero]
      exact le_max_of_le_left hA0
  have h2 : ∀ s : ℝ, |deriv (deriv θ) s| ≤ max A B := fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact (hB s hs).trans (le_max_right _ _)
    · rw [(hout s hs).2, abs_zero]
      exact le_max_of_le_left hA0
  have hM : 0 ≤ max A B := le_max_of_le_left hA0
  have hd : Differentiable ℝ θ := hsm.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv θ) := hsm'.differentiable (by simp)
  refine ⟨max A B, hM, fun a b => ?_, fun s δ => ?_, h1⟩
  · exact Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hd x) (fun x _ => h1 x)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
  · have hφ : ∀ t, HasDerivAt (fun t => θ t - deriv θ s * t) (deriv θ t - deriv θ s) t :=
      fun t => by
        have h := (hd t).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv θ s))
        rw [mul_one] at h
        exact h
    have hb : ∀ t ∈ Set.uIcc s (s + δ), ‖deriv (fun t => θ t - deriv θ s * t) t‖ ≤
        max A B * |δ| := by
      intro t ht
      rw [(hφ t).deriv]
      have h3 : ‖deriv θ t - deriv θ s‖ ≤ max A B * ‖t - s‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hd' x) (fun x _ => h2 x)
          convex_univ (Set.mem_univ s) (Set.mem_univ t)
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hM)
      have h4 := Set.abs_sub_left_of_mem_uIcc ht
      rwa [add_sub_cancel_left] at h4
    have h5 := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hφ t).differentiableAt) hb
      (convex_uIcc s (s + δ)) Set.left_mem_uIcc Set.right_mem_uIcc
    have e : θ (s + δ) - θ s - deriv θ s * δ =
        (θ (s + δ) - deriv θ s * (s + δ)) - (θ s - deriv θ s * s) := by ring
    rw [e, show max A B * δ ^ 2 = max A B * |δ| * ‖s + δ - s‖ by
      rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, sq]]
    exact h5

/-- First differences of the cutoff are `O(1/ρ)` and its Laplacian is `O(1/ρ²)`. -/
private lemma diskSource_cut_diff {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ ρ : ℝ, 3 ≤ ρ → ∀ w : Plane, latLen w ≤ ρ →
      (∀ i : Fin 4, |χ (latLen (w + σ₄ i) / ρ) - χ (latLen w / ρ)| ≤ M / ρ) ∧
      |∑ i : Fin 4, (χ (latLen w / ρ) - χ (latLen (w + σ₄ i) / ρ))| ≤ M / ρ ^ 2 := by
  obtain ⟨M, hM, h1, h2, h3⟩ := diskSource_radial hχ
  refine ⟨40 * M, by positivity, fun ρ hρ w hw => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hg : ∀ v : Plane, χ (latLen v / ρ) =
      χ (Real.sqrt (((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) / ρ ^ 2)) := fun v => by
    rw [Real.sqrt_div' _ (sq_nonneg ρ), Real.sqrt_sq hρ0.le, latLen]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) / ρ ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 4 → ℝ, n = ![2 * (w.1 : ℝ) + 1, -2 * (w.1 : ℝ) + 1,
      2 * (w.2 : ℝ) + 1, -2 * (w.2 : ℝ) + 1] := ⟨_, rfl⟩
  have hstep : ∀ i : Fin 4, χ (latLen (w + σ₄ i) / ρ) = χ (Real.sqrt (s + n i / ρ ^ 2)) := by
    intro i
    have e : ((((w + σ₄ i).1 : ℤ) : ℝ) ^ 2 + (((w + σ₄ i).2 : ℤ) : ℝ) ^ 2) / ρ ^ 2 =
        s + n i / ρ ^ 2 := by
      rw [hs, hn, ← add_div]
      fin_cases i <;> simp <;> ring
    rw [hg, e]
  have hw0 : χ (latLen w / ρ) = χ (Real.sqrt s) := by rw [hg, hs]
  have hw1 := abs_le.1 ((diskSource_abs_fst w).trans hw)
  have hw2 := abs_le.1 ((diskSource_abs_snd w).trans hw)
  have hδ : ∀ i : Fin 4, |n i / ρ ^ 2| ≤ 3 / ρ := by
    intro i
    have hb : |n i| ≤ 3 * ρ := by
      rw [abs_le, hn]
      fin_cases i <;> simp <;> constructor <;> linarith [hw1.1, hw1.2, hw2.1, hw2.2]
    rw [abs_div, abs_of_pos (pow_pos hρ0 2), show 3 / ρ = 3 * ρ / ρ ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right hb (sq_nonneg ρ)
  have hsum : ∑ i : Fin 4, n i / ρ ^ 2 = 4 / ρ ^ 2 := by
    rw [hn, Fin.sum_univ_four]
    simp
    ring
  refine ⟨fun i => ?_, ?_⟩
  · rw [hstep i, hw0]
    refine (h1 _ _).trans ?_
    rw [add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (hδ i) hM).trans ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hρ0]
    linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℝ, d = deriv (fun t => χ (Real.sqrt t)) s := ⟨_, rfl⟩
    have hR : ∀ i : Fin 4, |χ (Real.sqrt (s + n i / ρ ^ 2)) - χ (Real.sqrt s) -
        d * (n i / ρ ^ 2)| ≤ M * (3 / ρ) ^ 2 := fun i => by
      rw [hd]
      refine (h2 s _).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
    have e : ∑ i : Fin 4, (χ (latLen w / ρ) - χ (latLen (w + σ₄ i) / ρ)) =
        -(d * ∑ i : Fin 4, n i / ρ ^ 2) - ∑ i : Fin 4, (χ (Real.sqrt (s + n i / ρ ^ 2)) -
          χ (Real.sqrt s) - d * (n i / ρ ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hstep i, hw0]
        ring
    have hd' : |d| ≤ M := hd ▸ h3 s
    have hsR : |∑ i : Fin 4, (χ (Real.sqrt (s + n i / ρ ^ 2)) - χ (Real.sqrt s) -
        d * (n i / ρ ^ 2))| ≤ 4 * (M * (3 / ρ) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hR i).trans_eq ?_)
      simp
    rw [e, hsum]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 / ρ ^ 2 by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_right hd' (by positivity)) hsR).trans_eq ?_
    ring

private lemma diskSource_log : ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : Plane, w ≠ 0 →
    |diskLog ρ w - (2 * Real.pi)⁻¹ * Real.log (ρ / latLen w)| ≤ A := by
  obtain ⟨C, hC, h⟩ := logConst_spec
  refine ⟨C, hC.le, fun ρ hρ w hw => ?_⟩
  have h1 := diskSource_one_le_len hw
  have e : diskLog ρ w - (2 * Real.pi)⁻¹ * Real.log (ρ / latLen w) =
      -(latLog w - ((2 * Real.pi)⁻¹ * Real.log (latLen w) + logConst)) := by
    rw [Real.log_div hρ.ne' (by linarith)]
    unfold diskLog
    ring
  rw [e, abs_neg]
  exact (h w hw).trans (div_le_self hC.le h1)

/-- First differences of the logarithm are `O(1/ρ)` at distance `ρ/4` and beyond. -/
private lemma diskSource_log_diff : ∃ D : ℝ, 0 ≤ D ∧ ∀ ρ : ℝ, 12 ≤ ρ → ∀ w : Plane,
    ρ / 4 ≤ latLen w → ∀ i : Fin 4, |diskLog ρ (w + σ₄ i) - diskLog ρ w| ≤ D / ρ := by
  obtain ⟨C, hC, h⟩ := latLog_diff
  refine ⟨8 + 8 * C, by positivity, fun ρ hρ w hw i => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have fwd : ∀ x e : Plane, e = (1, 0) ∨ e = (0, 1) → ρ / 8 ≤ latLen x →
      ρ / 8 ≤ latLen (x + e) → |latLog (x + e) - latLog x| ≤ (8 + 8 * C) / ρ := by
    intro x e he hx hxe
    have hx1 : 1 ≤ latLen x := by linarith
    have h1 := h x e (diskSource_ne_zero (by linarith)) (diskSource_ne_zero (by linarith)) he
    have he1 : latLen e = 1 := by rcases he with rfl | rfl <;> simp [latLen]
    have step : ∀ p q : ℝ, ρ / 8 ≤ p → ρ / 8 ≤ q → p - q ≤ 1 →
        Real.log p - Real.log q ≤ 8 / ρ := by
      intro p q hp hq hpq
      have hp0 : 0 < p := by linarith
      have hq0 : 0 < q := by linarith
      rw [← Real.log_div hp0.ne' hq0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)).trans ?_
      rw [div_sub_one hq0.ne', div_le_div_iff₀ hq0 hρ0]
      have := mul_le_mul_of_nonneg_right hpq hρ0.le
      linarith
    have hlog : |Real.log (latLen (x + e)) - Real.log (latLen x)| ≤ 8 / ρ :=
      abs_sub_le_iff.2 ⟨step _ _ hxe hx (by linarith [diskSource_len_add x e]),
        step _ _ hx hxe (by linarith [diskSource_len_le x e])⟩
    have hsq : C / latLen x ^ 2 ≤ 8 * C / ρ := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 2) hρ0]
      have h3 : ρ ≤ 8 * latLen x ^ 2 := by
        linarith [le_self_pow₀ hx1 two_ne_zero]
      have := mul_le_mul_of_nonneg_left h3 hC.le
      linarith
    have hmain : |(2 * Real.pi)⁻¹ *
        (Real.log (latLen (x + e)) - Real.log (latLen x))| ≤ 8 / ρ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
      exact (mul_le_of_le_one_left (abs_nonneg _) diskSource_inv_two_pi).trans hlog
    have h4 := abs_sub_abs_le_abs_sub (latLog (x + e) - latLog x)
      ((2 * Real.pi)⁻¹ * (Real.log (latLen (x + e)) - Real.log (latLen x)))
    have e2 : (8 + 8 * C) / ρ = 8 / ρ + 8 * C / ρ := by ring
    rw [e2]
    linarith
  have back : ∀ e : Plane, e = (1, 0) ∨ e = (0, 1) → ρ / 8 ≤ latLen (w + -e) →
      |latLog (w + -e) - latLog w| ≤ (8 + 8 * C) / ρ := by
    intro e he h'
    have := fwd (w + -e) e he h' (by rw [neg_add_cancel_right]; linarith)
    rwa [neg_add_cancel_right, abs_sub_comm] at this
  have hlen : ρ / 8 ≤ latLen (w + σ₄ i) := by linarith [diskSource_le_len_step w i]
  have e : diskLog ρ (w + σ₄ i) - diskLog ρ w = -(latLog (w + σ₄ i) - latLog w) := by
    unfold diskLog
    ring
  have hdir : ∃ e : Plane, (e = (1, 0) ∨ e = (0, 1)) ∧ (σ₄ i = e ∨ σ₄ i = -e) := by
    fin_cases i
    · exact ⟨(1, 0), Or.inl rfl, Or.inl rfl⟩
    · exact ⟨(1, 0), Or.inl rfl, Or.inr (by simp)⟩
    · exact ⟨(0, 1), Or.inr rfl, Or.inl rfl⟩
    · exact ⟨(0, 1), Or.inr rfl, Or.inr (by simp)⟩
  rw [e, abs_neg]
  obtain ⟨u, hu, h' | h'⟩ := hdir
  · rw [h'] at hlen ⊢
    exact fwd w u hu (by linarith) hlen
  · rw [h'] at hlen ⊢
    exact back u hu hlen

/-! ### The size of the source, §62.1 [ss:point-bridge:1] -/

/-- The product rule: the source is made of differences of the cutoff. -/
private lemma diskSource_src_split {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) (ρ : ℝ) (w : Plane) :
    (if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i)) =
      -(diskLog ρ w * ∑ i : Fin 4, (χ (latLen w / ρ) - χ (latLen (w + σ₄ i) / ρ))) -
        ∑ i : Fin 4, (χ (latLen w / ρ) - χ (latLen (w + σ₄ i) / ρ)) *
          (diskLog ρ (w + σ₄ i) - diskLog ρ w) := by
  have h0 : χ (latLen w / ρ) * (if w = 0 then 1 else 0) = if w = 0 then 1 else 0 := by
    split_ifs with h
    · rw [h, diskSource_len_zero, zero_div, hχ.one 0 (by norm_num), one_mul]
    · rw [mul_zero]
  have hsum : ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i)) =
      χ (latLen w / ρ) * (∑ i : Fin 4, (latLog (w + σ₄ i) - latLog w)) +
        diskLog ρ w * (∑ i : Fin 4, (χ (latLen w / ρ) - χ (latLen (w + σ₄ i) / ρ))) +
        ∑ i : Fin 4, (χ (latLen w / ρ) - χ (latLen (w + σ₄ i) / ρ)) *
          (diskLog ρ (w + σ₄ i) - diskLog ρ w) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      unfold diskLog
      ring
  rw [hsum, diskSource_lap_log, h0]
  ring

private lemma diskSource_src_annulus {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ : ℝ, 12 ≤ ρ → ∀ w : Plane, ρ / 4 ≤ latLen w → latLen w ≤ ρ →
      |(if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i))| ≤ C / ρ ^ 2 := by
  obtain ⟨M, hM, hg⟩ := diskSource_cut_diff hχ
  obtain ⟨A, hA, hK⟩ := diskSource_log
  obtain ⟨D, hD, hdiff⟩ := diskSource_log_diff
  refine ⟨(3 + A) * M + 4 * (M * D), by positivity, fun ρ hρ w h4 h1 => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hlw : 0 < latLen w := by linarith
  obtain ⟨hgi, hgs⟩ := hg ρ (by linarith) w h1
  have hKw : |diskLog ρ w| ≤ 3 + A := by
    have h := hK ρ hρ0 w (diskSource_ne_zero hlw)
    have hl : 0 ≤ Real.log (ρ / latLen w) := Real.log_nonneg ((one_le_div hlw).2 h1)
    have hu : Real.log (ρ / latLen w) ≤ 3 := by
      refine (Real.log_le_sub_one_of_pos (div_pos hρ0 hlw)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hlw]
      linarith
    have hm : |(2 * Real.pi)⁻¹ * Real.log (ρ / latLen w)| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), abs_of_nonneg hl]
      exact (mul_le_of_le_one_left hl diskSource_inv_two_pi).trans hu
    have h5 := abs_sub_abs_le_abs_sub (diskLog ρ w)
      ((2 * Real.pi)⁻¹ * Real.log (ρ / latLen w))
    linarith
  rw [diskSource_src_split hχ]
  refine (abs_sub _ _).trans ?_
  have e : ((3 + A) * M + 4 * (M * D)) / ρ ^ 2 =
      (3 + A) * (M / ρ ^ 2) + 4 * (M / ρ * (D / ρ)) := by ring
  rw [e, abs_neg, abs_mul]
  refine add_le_add (mul_le_mul hKw hgs (abs_nonneg _) (by positivity)) ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => M / ρ * (D / ρ)) fun i _ => ?_).trans_eq (by simp)
  rw [abs_mul]
  refine mul_le_mul ?_ (hdiff ρ hρ w h4 i) (abs_nonneg _) (by positivity)
  rw [abs_sub_comm]
  exact hgi i

/-- A point of length at most `ρ` is in the square of side `2⌊ρ⌋ + 1`. -/
private lemma diskSource_mem_box {ρ : ℝ} {w : Plane} (h : latLen w ≤ ρ) :
    w ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ := by
  have key : ∀ a : ℤ, |(a : ℝ)| ≤ latLen w → a.natAbs ≤ ⌊ρ⌋₊ := fun a ha => by
    refine Nat.le_floor ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact ha.trans h
  have h1 := key w.1 (diskSource_abs_fst w)
  have h2 := key w.2 (diskSource_abs_snd w)
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

private lemma diskSource_src_small {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ : ℝ, 3 ≤ ρ → ρ < 12 → ∀ w : Plane,
      |(if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i))| ≤ C := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ v ∈ Finset.Icc (-(⌊(10 : ℝ)⌋₊ : ℤ)) ⌊(10 : ℝ)⌋₊ ×ˢ
      Finset.Icc (-(⌊(10 : ℝ)⌋₊ : ℤ)) ⌊(10 : ℝ)⌋₊, |latLog v| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc0 := abs_nonneg logConst
  refine ⟨1 + 8 * (11 + |logConst| + S), by positivity, fun ρ hρ hρ12 w => ?_⟩
  by_cases hfar : 2 * ρ / 3 + 1 ≤ latLen w
  · rw [diskSource_src_zero hχ hρ w (Or.inr hfar), abs_zero]
    positivity
  have hF : ∀ v : Plane, latLen v ≤ 10 →
      |χ (latLen v / ρ) * diskLog ρ v| ≤ 11 + |logConst| + S := by
    intro v hv
    have ha : |latLog v| ≤ S := hS ▸ Finset.single_le_sum (f := fun v => |latLog v|)
      (fun _ _ => abs_nonneg _) (diskSource_mem_box hv)
    have hl0 : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
    have hl : Real.log ρ ≤ 11 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hc : |χ (latLen v / ρ)| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hχ.mem (latLen v / ρ)).1], (hχ.mem _).2⟩
    have hK : |diskLog ρ v| ≤ 11 + |logConst| + S := by
      unfold diskLog
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) ha)
      rw [abs_of_nonneg (mul_nonneg (by positivity) hl0)]
      exact (mul_le_of_le_one_left hl0 diskSource_inv_two_pi).trans hl
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hK
  have hw : latLen w ≤ 9 := by linarith
  refine (abs_sub _ _).trans (add_le_add (by split_ifs <;> simp) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 2 * (11 + |logConst| + S)) fun i _ => ?_).trans_eq
    (by simp; ring)
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (hF w (by linarith)) (hF _ (by linarith [diskSource_len_step_le w i]))

private lemma diskSource_src_sup {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ : ℝ, 3 ≤ ρ → ∀ w : Plane,
      |(if w = 0 then 1 else 0) - ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i))| ≤ C / ρ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := diskSource_src_annulus hχ
  obtain ⟨C₀, hC₀, h₀⟩ := diskSource_src_small hχ
  refine ⟨C₁ + 144 * C₀, by positivity, fun ρ hρ w => ?_⟩
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  rcases lt_or_ge ρ 12 with h12 | h12
  · refine (h₀ ρ hρ h12 w).trans ((le_div_iff₀ hρ2).2 ?_)
    have h144 : ρ ^ 2 ≤ 144 := by nlinarith
    have := mul_le_mul_of_nonneg_left h144 hC₀
    linarith
  · by_cases hn : latLen w + 1 ≤ ρ / 3 ∨ 2 * ρ / 3 + 1 ≤ latLen w
    · rw [diskSource_src_zero hχ hρ w hn, abs_zero]
      positivity
    · rw [not_or, not_le, not_le] at hn
      refine (h₁ ρ h12 w (by linarith) (by linarith)).trans
        (div_le_div_of_nonneg_right (by linarith) hρ2.le)

/-- A nonnegative sum over the torus is at most the sum over a square of the plane. -/
private lemma diskSource_sum_box {N : ℕ} [NeZero N] (x : Site N) (Φ : Plane → ℝ) (ρ : ℝ)
    (hΦ : ∀ w, 0 ≤ Φ w)
    (h : ∀ w, Φ w ≠ 0 → w ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊) :
    ∑ z : Site N, Φ (cen (z - x)) ≤
      ∑ w ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊, Φ w := by
  have hinj : Function.Injective fun z : Site N => cen (z - x) := fun a b hab => by
    have h1 := ZMod.injective_valMinAbs (congrArg Prod.fst hab)
    have h2 := ZMod.injective_valMinAbs (congrArg Prod.snd hab)
    exact sub_left_injective (Prod.ext h1 h2)
  rw [← Finset.sum_image (f := Φ) (g := fun z : Site N => cen (z - x)) hinj.injOn,
    ← Finset.sum_filter_ne_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun w hw => h w (Finset.mem_filter.1 hw).2) fun w _ _ => hΦ w

private lemma diskSource_card_box {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (((Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).card : ℕ) : ℝ) ≤
      9 * ρ ^ 2 := by
  have hc : (Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).card = 2 * ⌊ρ⌋₊ + 1 := by
    rw [Int.card_Icc]
    omega
  have hf : (⌊ρ⌋₊ : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  rw [Finset.card_product, hc]
  have h3 : (((2 * ⌊ρ⌋₊ + 1 : ℕ)) : ℝ) ≤ 3 * ρ := by
    push_cast
    linarith
  rw [Nat.cast_mul]
  exact (mul_le_mul h3 h3 (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring)

private lemma diskSource_sum_latLap {N : ℕ} [NeZero N] (f : Site N → ℝ) :
    ∑ z, latLap 1 f z = 0 := by
  rw [Finset.sum_congr rfl fun z _ => diskSource_latLap f z, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight _) f).symm

/-- The source `j_x` is `O(ρ⁻²)`, has bounded mass in absolute value and total mass one,
§62.1 [ss:point-bridge:1]. -/
theorem diskSrc_le {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (ρ : ℝ), 3 ≤ ρ → 2 * ρ ≤ N → ∀ x : Site N, (∀ z, |diskSrc χ ρ x z| ≤ C / ρ ^ 2) ∧
      ∑ z, |diskSrc χ ρ x z| ≤ C ∧ ∑ z, diskSrc χ ρ x z = 1 := by
  obtain ⟨A, hA, h⟩ := diskSource_src_sup hχ
  refine ⟨9 * A + 1, by positivity, fun N _ ρ hρ hN x => ⟨fun z => ?_, ?_, ?_⟩⟩
  · rw [diskSource_src_eq hχ hρ hN]
    exact (h ρ hρ _).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ρ))
  · have hρ0 : (0 : ℝ) < ρ := by linarith
    rw [Finset.sum_congr rfl fun z _ => by rw [diskSource_src_eq hχ hρ hN x z]]
    refine (diskSource_sum_box x (fun w => |(if w = 0 then 1 else 0) -
      ∑ i : Fin 4, (χ (latLen w / ρ) * diskLog ρ w -
        χ (latLen (w + σ₄ i) / ρ) * diskLog ρ (w + σ₄ i))|) ρ (fun _ => abs_nonneg _)
      fun w hw => ?_).trans ?_
    · refine diskSource_mem_box (le_of_not_gt fun hfar => hw ?_)
      rw [diskSource_src_zero hχ hρ w (Or.inr (by linarith)), abs_zero]
    · refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => h ρ hρ w).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (diskSource_card_box (by linarith))
        (div_nonneg hA (sq_nonneg ρ))).trans ?_
      have e : 9 * ρ ^ 2 * (A / ρ ^ 2) = 9 * A := by
        field_simp
      rw [e]
      linarith
  · unfold diskSrc
    rw [Finset.sum_sub_distrib, diskSource_sum_latLap, sub_zero, Finset.sum_ite_eq' Finset.univ x,
      ite_eq_left (Finset.mem_univ _)]

/-! ### The size of the function, §62.1 [ss:point-bridge:1] -/

private lemma diskSource_sum_sqrt (M : ℕ) :
    (∀ n : ℤ, Real.sqrt (1 + |(n : ℝ)|) ≠ 0) ∧
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (Real.sqrt (1 + |(n : ℝ)|))⁻¹ ≤
        4 * Real.sqrt (M + 1) - 3 := by
  refine ⟨fun n => (Real.sqrt_pos.2 (by positivity)).ne', ?_⟩
  induction M with
  | zero =>
    simp
    norm_num
  | succ M ih =>
    have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h1 : -((M + 1 : ℕ) : ℤ) ∉ insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2]
    have e1 : |(((-((M + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| = (M : ℝ) + 1 := by
      push_cast
      rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])]
      ring
    have e2 : |((((M + 1 : ℕ) : ℤ)) : ℝ)| = (M : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    have e3 : (((M + 1 : ℕ)) : ℝ) + 1 = (M : ℝ) + 2 := by
      push_cast
      ring
    have e4 : (1 : ℝ) + ((M : ℝ) + 1) = M + 2 := by ring
    rw [e1, e2, e3, e4]
    set a := Real.sqrt ((M : ℝ) + 2) with ha
    set b := Real.sqrt ((M : ℝ) + 1) with hb
    have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hsq : a ^ 2 = b ^ 2 + 1 := by
      rw [ha, hb, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have key : a⁻¹ + a⁻¹ ≤ 4 * a - 4 * b := by
      rw [← two_mul, ← div_eq_mul_inv, div_le_iff₀ ha0]
      nlinarith [sq_nonneg (a - b)]
    linarith

private lemma diskSource_inv_len {w : Plane} (hw : w ≠ 0) :
    (latLen w)⁻¹ ≤
      2 * ((Real.sqrt (1 + |(w.1 : ℝ)|))⁻¹ * (Real.sqrt (1 + |(w.2 : ℝ)|))⁻¹) := by
  have h1 := diskSource_one_le_len hw
  have hsq : latLen w ^ 2 = (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hz : 1 ≤ w.1 ^ 2 + w.2 ^ 2 := by
    have : (1 : ℝ) ≤ (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 := hsq ▸ one_le_pow₀ h1
    exact_mod_cast this
  have hint : (1 + |w.1|) * (1 + |w.2|) ≤ 4 * (w.1 ^ 2 + w.2 ^ 2) := by
    have h2 : |w.1| ≤ w.1 ^ 2 := (Int.le_self_sq _).trans_eq (sq_abs _)
    have h3 : |w.2| ≤ w.2 ^ 2 := (Int.le_self_sq _).trans_eq (sq_abs _)
    have h4 := two_mul_le_add_sq |w.1| |w.2|
    rw [sq_abs, sq_abs] at h4
    have h5 : 0 ≤ |w.1| * |w.2| := by positivity
    linarith
  have hint' : (1 + |(w.1 : ℝ)|) * (1 + |(w.2 : ℝ)|) ≤ (2 * latLen w) ^ 2 := by
    rw [mul_pow, hsq]
    have : (1 + |(w.1 : ℝ)|) * (1 + |(w.2 : ℝ)|) ≤
        4 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := by exact_mod_cast hint
    linarith
  have hr : Real.sqrt (1 + |(w.1 : ℝ)|) * Real.sqrt (1 + |(w.2 : ℝ)|) ≤ 2 * latLen w := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by linarith, hint'⟩
  have hs : 0 < Real.sqrt (1 + |(w.1 : ℝ)|) := Real.sqrt_pos.2 (by positivity)
  have ht : 0 < Real.sqrt (1 + |(w.2 : ℝ)|) := Real.sqrt_pos.2 (by positivity)
  rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by linarith) (mul_pos hs ht)]
  linarith

private lemma diskSource_sq {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ ρ : ℝ, 3 ≤ ρ → ∑ w ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊,
      (χ (latLen w / ρ) * diskLog ρ w) ^ 2 ≤ B * ρ ^ 2 := by
  obtain ⟨A, hA, hK⟩ := diskSource_log
  refine ⟨512 + 18 * A ^ 2 + 2 + 2 * logConst ^ 2, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℤ → ℝ, p = fun n : ℤ => (Real.sqrt (1 + |(n : ℝ)|))⁻¹ := ⟨_, rfl⟩
  have hp0 : ∀ n, 0 ≤ p n := fun n => by
    rw [hp]
    positivity
  have hpt : ∀ w : Plane, (χ (latLen w / ρ) * diskLog ρ w) ^ 2 ≤
      16 * ρ * (p w.1 * p w.2) + 2 * A ^ 2 + (if w = 0 then diskLog ρ 0 ^ 2 else 0) := by
    intro w
    have hR : 0 ≤ 16 * ρ * (p w.1 * p w.2) + 2 * A ^ 2 := by
      have := mul_nonneg (hp0 w.1) (hp0 w.2)
      positivity
    split_ifs with h0
    · rw [h0] at hR ⊢
      rw [diskSource_len_zero, zero_div, hχ.one 0 (by norm_num), one_mul]
      linarith
    rw [add_zero]
    by_cases hfar : 2 * ρ / 3 ≤ latLen w
    · rw [diskSource_cut_zero hχ hρ0 hfar, zero_mul, zero_pow two_ne_zero]
      exact hR
    have hwρ : latLen w ≤ ρ := by linarith
    have h1 := diskSource_one_le_len h0
    have hlw : 0 < latLen w := by linarith
    have hq : 0 < ρ / latLen w := div_pos hρ0 hlw
    have hL0 : 0 ≤ Real.log (ρ / latLen w) := Real.log_nonneg ((one_le_div hlw).2 hwρ)
    have hL4 : Real.log (ρ / latLen w) ^ 2 ≤ 4 * (ρ / latLen w) := by
      have h2 : Real.log (ρ / latLen w) / 2 ≤ Real.sqrt (ρ / latLen w) := by
        rw [← Real.log_sqrt hq.le]
        exact (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hq)).trans (by linarith)
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      rw [Real.sq_sqrt hq.le, div_pow] at h3
      linarith
    have hK2 : diskLog ρ w ^ 2 ≤ 2 * Real.log (ρ / latLen w) ^ 2 + 2 * A ^ 2 := by
      have h := hK ρ hρ0 w h0
      have hu0 : 0 ≤ (2 * Real.pi)⁻¹ * Real.log (ρ / latLen w) := mul_nonneg (by positivity) hL0
      have hu : ((2 * Real.pi)⁻¹ * Real.log (ρ / latLen w)) ^ 2 ≤
          Real.log (ρ / latLen w) ^ 2 :=
        pow_le_pow_left₀ hu0 (mul_le_of_le_one_left hL0 diskSource_inv_two_pi) 2
      have hv : (diskLog ρ w - (2 * Real.pi)⁻¹ * Real.log (ρ / latLen w)) ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have h4 := add_sq_le (a := (2 * Real.pi)⁻¹ * Real.log (ρ / latLen w))
        (b := diskLog ρ w - (2 * Real.pi)⁻¹ * Real.log (ρ / latLen w))
      rw [add_sub_cancel] at h4
      linarith
    have hg : (χ (latLen w / ρ) * diskLog ρ w) ^ 2 ≤ diskLog ρ w ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ.mem _).1 (hχ.mem _).2)
    have hinv : (latLen w)⁻¹ ≤ 2 * (p w.1 * p w.2) := by
      rw [hp]
      exact diskSource_inv_len h0
    have h8 : 8 * (ρ / latLen w) ≤ 16 * ρ * (p w.1 * p w.2) := by
      have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 8 * ρ by positivity)
      rw [div_eq_mul_inv]
      linarith
    linarith
  refine (Finset.sum_le_sum fun w _ => hpt w).trans ?_
  have h0mem : (0 : Plane) ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ
      Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ :=
    diskSource_mem_box (by rw [diskSource_len_zero]; exact hρ0.le)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_product (f := fun w : ℤ × ℤ => p w.1 * p w.2), ← Finset.sum_mul_sum,
    Finset.sum_const, Finset.sum_ite_eq', ite_eq_left h0mem]
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊, p n := Finset.sum_nonneg fun n _ => hp0 n
  have hS : (∑ n ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊, p n) ^ 2 ≤ 32 * ρ := by
    have h1 : ∑ n ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊, p n ≤
        4 * Real.sqrt ((⌊ρ⌋₊ : ℝ) + 1) := by
      rw [hp]
      exact (diskSource_sum_sqrt _).2.trans (by linarith)
    have h2 := pow_le_pow_left₀ hS0 h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    have hf : (⌊ρ⌋₊ : ℝ) ≤ ρ := Nat.floor_le hρ0.le
    linarith
  have h1 : 16 * ρ * ((∑ n ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊, p n) *
      ∑ n ∈ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊, p n) ≤ 512 * ρ ^ 2 := by
    rw [← sq]
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_right (diskSource_card_box (ρ := ρ) (by linarith))
    (show 0 ≤ 2 * A ^ 2 by positivity)
  have h3 : diskLog ρ 0 ^ 2 ≤ (2 + 2 * logConst ^ 2) * ρ ^ 2 := by
    have hl0 : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
    have hl : Real.log ρ ≤ ρ := Real.log_le_self hρ0.le
    have hu : ((2 * Real.pi)⁻¹ * Real.log ρ) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hl0)
        ((mul_le_of_le_one_left hl0 diskSource_inv_two_pi).trans hl) 2
    have hc : logConst ^ 2 ≤ logConst ^ 2 * ρ ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))
    unfold diskLog
    rw [(latLog_lap 0).1, sub_zero]
    exact add_sq_le.trans (by linarith)
  rw [nsmul_eq_mul]
  linarith

/-- The function `f_x` is `O(1 + log ρ)`, its `L²` norm is `O(ρ)`, and its energy is
`O(1 + log ρ)`, §62.1 [ss:point-bridge:1]. -/
theorem diskFun_le {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (ρ : ℝ), 3 ≤ ρ → 2 * ρ ≤ N → ∀ x : Site N,
      (∀ z, |diskFun χ ρ x z| ≤ C * (1 + Real.log ρ)) ∧ ∑ z, diskFun χ ρ x z ^ 2 ≤ C * ρ ^ 2 ∧
      latGrad (diskFun χ ρ x) ≤ C * (1 + Real.log ρ) := by
  obtain ⟨A, hA, hK⟩ := diskSource_log
  obtain ⟨Cj, hCj, hj⟩ := diskSrc_le hχ
  obtain ⟨B, hB, hsq⟩ := diskSource_sq hχ
  have hc0 := abs_nonneg logConst
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + A + |logConst| := ⟨_, rfl⟩
  have hS0 : 0 < S := by linarith
  refine ⟨S * (1 + Cj) + B, by positivity, fun N _ ρ hρ hN x => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hl : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
  have hF : ∀ w : Plane, |χ (latLen w / ρ) * diskLog ρ w| ≤ S * (1 + Real.log ρ) := by
    intro w
    by_cases hfar : 2 * ρ / 3 ≤ latLen w
    · rw [diskSource_cut_zero hχ hρ0 hfar, zero_mul, abs_zero]
      exact mul_nonneg hS0.le (by linarith)
    have hwρ : latLen w ≤ ρ := by linarith
    have hg : |χ (latLen w / ρ)| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hχ.mem (latLen w / ρ)).1], (hχ.mem _).2⟩
    have hKw : |diskLog ρ w| ≤ Real.log ρ + A + |logConst| := by
      by_cases h0 : w = 0
      · rw [h0]
        unfold diskLog
        rw [(latLog_lap 0).1, sub_zero]
        have h1 : |(2 * Real.pi)⁻¹ * Real.log ρ| ≤ Real.log ρ := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hl)]
          exact mul_le_of_le_one_left hl diskSource_inv_two_pi
        have h2 := abs_add_le ((2 * Real.pi)⁻¹ * Real.log ρ) logConst
        linarith
      · have h1 := diskSource_one_le_len h0
        have hlw : 0 < latLen w := by linarith
        have hL0 : 0 ≤ Real.log (ρ / latLen w) := Real.log_nonneg ((one_le_div hlw).2 hwρ)
        have hL : Real.log (ρ / latLen w) ≤ Real.log ρ :=
          Real.log_le_log (div_pos hρ0 hlw) (div_le_self hρ0.le h1)
        have hm : |(2 * Real.pi)⁻¹ * Real.log (ρ / latLen w)| ≤ Real.log ρ := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hL0)]
          exact (mul_le_of_le_one_left hL0 diskSource_inv_two_pi).trans hL
        have h2 := hK ρ hρ0 w h0
        have h3 := abs_sub_abs_le_abs_sub (diskLog ρ w)
          ((2 * Real.pi)⁻¹ * Real.log (ρ / latLen w))
        linarith
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hg).trans (hKw.trans ?_)
    rw [hS]
    nlinarith [mul_nonneg hA hl, mul_nonneg hc0 hl]
  have hf : ∀ z, |diskFun χ ρ x z| ≤ S * (1 + Real.log ρ) := fun z => hF (cen (z - x))
  have hC : S * (1 + Real.log ρ) * (1 + Cj) ≤ (S * (1 + Cj) + B) * (1 + Real.log ρ) := by
    have := mul_nonneg hB (show 0 ≤ 1 + Real.log ρ by linarith)
    linarith
  have hC1 : S * (1 + Real.log ρ) ≤ (S * (1 + Cj) + B) * (1 + Real.log ρ) :=
    (le_mul_of_one_le_right (mul_nonneg hS0.le (by linarith)) (by linarith)).trans hC
  refine ⟨fun z => (hf z).trans hC1, ?_, ?_⟩
  · refine (diskSource_sum_box x (fun w => (χ (latLen w / ρ) * diskLog ρ w) ^ 2) ρ
      (fun _ => sq_nonneg _) fun w hw => ?_).trans ((hsq ρ hρ).trans ?_)
    · refine diskSource_mem_box (le_of_not_gt fun hfar => hw ?_)
      rw [diskSource_cut_zero hχ hρ0 (by linarith : 2 * ρ / 3 ≤ latLen w), zero_mul,
        zero_pow two_ne_zero]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (mul_nonneg hS0.le (by linarith))) (sq_nonneg ρ)
  · have hlap : latGrad (diskFun χ ρ x) =
        diskFun χ ρ x x - ∑ z, diskFun χ ρ x z * diskSrc χ ρ x z := by
      have e : latGrad (diskFun χ ρ x) =
          latPair 1 (diskFun χ ρ x) (latLap 1 (diskFun χ ρ x)) := by
        rw [latPair_latLap (one_ne_zero (α := ℝ)), latGrad]
        exact Finset.sum_congr rfl fun z _ => by ring
      have hLf : ∀ z, latLap 1 (diskFun χ ρ x) z = (if z = x then 1 else 0) - diskSrc χ ρ x z :=
        fun z => by
          unfold diskSrc
          ring
      rw [e, latPair, one_pow, one_mul]
      simp only [hLf, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hj1 : ∑ z, |diskSrc χ ρ x z| ≤ Cj := (hj N ρ hρ hN x).2.1
    have h1 : |∑ z, diskFun χ ρ x z * diskSrc χ ρ x z| ≤ S * (1 + Real.log ρ) * Cj := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun z => S * (1 + Real.log ρ) * |diskSrc χ ρ x z|)
        fun z _ => ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hf z) (abs_nonneg _)
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hj1 (mul_nonneg hS0.le (by linarith))
    rw [hlap]
    have h2 := (abs_le.1 (hf x)).2
    have h3 := (abs_le.1 h1).1
    linarith

end AndersonEdge
