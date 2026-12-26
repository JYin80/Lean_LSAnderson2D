module

public import AndersonEdge.Action.Zero
public import AndersonEdge.Gs.Euler

/-!
# The trial vector of the lower bound

The cut minimizer of §5.3 [ext:4.3], transferred to the mesh `h`, with its potential and its
residual.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace AndersonEdge

/-- The data of §5.3 [ext:4.3] on the mesh `h` at the level `τ`: a normalized vector `f` in the ball
of radius `r`, a bounded potential `U ≥ 0` in the ball of radius `2r`, a residual of norm at most
`res`, and `h² Σ U² / 2 ≤ I`. -/
structure TrialData (h τ : ℝ) (r : ℕ) (B res I : ℝ) (f : Plane → ℂ) (U : Plane → ℝ) : Prop where
  /-- The vector is normalized. -/
  unit : IsUnitVec f
  /-- The support of the vector. -/
  supp : ∀ y, f y ≠ 0 → planeDist y 0 ≤ r
  /-- The support of the potential. -/
  supp_pot : ∀ y, U y ≠ 0 → planeDist y 0 ≤ 2 * r
  /-- The kinetic energy is bounded. -/
  kin_le : kinetic h f ≤ B
  /-- The potential is bounded. -/
  pot : ∀ y, 0 ≤ U y ∧ U y ≤ B
  /-- The residual `h⁻²(4 - A) f + τ f - U f`. -/
  residual : ∑' y, ‖(((h ^ 2)⁻¹ : ℝ) : ℂ) * (4 * f y -
      (f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)))) +
        ((τ - U y : ℝ) : ℂ) * f y‖ ^ 2 ≤ res ^ 2
  /-- The cost of the potential. -/
  cost : h ^ 2 * (∑' y, U y ^ 2) / 2 ≤ I

/-! ### Normalization -/

/-- The squared norm of a real multiple. -/
private lemma trial_norm_real_mul (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A vector of mass at least `1/3` with the bounds of the trial vector of §5.3 [ext:4.3], up to
the factor `3`, gives the data after division by its norm. -/
private lemma trial_normalize {h τ : ℝ} {r : ℕ} {B res I : ℝ} {G : Plane → ℂ} {U : Plane → ℝ}
    (hm : 1 / 3 ≤ mass G) (hs : ∀ y, G y ≠ 0 → planeDist y 0 ≤ r)
    (hsU : ∀ y, U y ≠ 0 → planeDist y 0 ≤ 2 * r) (hk : 3 * kinetic h G ≤ B)
    (hU : ∀ y, 0 ≤ U y ∧ U y ≤ B)
    (hr : 3 * ∑' y, ‖(((h ^ 2)⁻¹ : ℝ) : ℂ) * (4 * G y -
      (G (y + (1, 0)) + G (y - (1, 0)) + G (y + (0, 1)) + G (y - (0, 1)))) +
        ((τ - U y : ℝ) : ℂ) * G y‖ ^ 2 ≤ res ^ 2)
    (hc : h ^ 2 * (∑' y, U y ^ 2) / 2 ≤ I) : ∃ f, TrialData h τ r B res I f U := by
  have m0 : 0 < mass G := by linarith
  have sG : Summable fun y => ‖G y‖ ^ 2 := by
    by_contra hn
    exact m0.ne' (tsum_eq_zero_of_not_summable hn)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ^ 2 = (mass G)⁻¹ :=
    ⟨Real.sqrt (mass G)⁻¹, Real.sq_sqrt (inv_nonneg.2 m0.le)⟩
  have a3 : a ^ 2 ≤ 3 := by
    rw [ha]
    exact (inv_anti₀ (by norm_num) hm).trans (by norm_num)
  have na := trial_norm_real_mul a
  refine ⟨fun y => (a : ℂ) * G y, ⟨memℓp_gen ?_, ?_⟩, fun y hy => hs y (right_ne_zero_of_mul hy),
    hsU, ?_, hU, ?_, hc⟩
  · have s2 := sG.mul_left (a ^ 2)
    simp only [← na] at s2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using s2
  · simp only [na]
    rw [tsum_mul_left, ha]
    exact inv_mul_cancel₀ m0.ne'
  · have e : kinetic h (fun y => (a : ℂ) * G y) = a ^ 2 * kinetic h G := by
      simp only [kinetic, ← mul_sub, na, ← mul_add, tsum_mul_left]
      ring
    have k0 : 0 ≤ kinetic h G :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg h)) (tsum_nonneg fun _ => by positivity)
    rw [e]
    exact (mul_le_mul_of_nonneg_right a3 k0).trans hk
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right a3
      (tsum_nonneg fun _ => sq_nonneg _)).trans hr)
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [← na]
    congr 2
    ring

/-! ### The cut of a lattice minimizer -/

/-- The cutoff of §5.3 [ext:4.3] on the lattice: one on the half radius, zero off the radius `A`,
with slope at most `2 / A`. -/
private lemma trial_cutoff {A : ℕ} (hA : 1 ≤ A) : ∃ χ : Plane → ℝ, (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
    (∀ y, 2 * planeDist y 0 ≤ A → χ y = 1) ∧ (∀ y, χ y ≠ 0 → planeDist y 0 ≤ A) ∧
    ∀ y z, planeDist y 0 ≤ planeDist z 0 + 1 → planeDist z 0 ≤ planeDist y 0 + 1 →
      |χ y - χ z| ≤ 2 / A := by
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  refine ⟨fun y => max 0 (min 1 (2 - 2 * planeDist y 0 / A)), fun y => ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, fun y hy => ?_, fun y hy => ?_, fun y z h1 h2 => ?_⟩
  · have : 2 * (planeDist y 0 : ℝ) / A ≤ 1 := by
      rw [div_le_one A0]
      exact_mod_cast hy
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · by_contra hc
    refine hy (max_eq_left ((min_le_right _ _).trans ?_))
    have : (A : ℝ) ≤ planeDist y 0 := by exact_mod_cast (not_le.1 hc).le
    rw [sub_nonpos, le_div_iff₀ A0]
    linarith
  · have h1' : (planeDist y 0 : ℝ) ≤ planeDist z 0 + 1 := by exact_mod_cast h1
    have h2' : (planeDist z 0 : ℝ) ≤ planeDist y 0 + 1 := by exact_mod_cast h2
    have k : |max 0 (min 1 (2 - 2 * planeDist y 0 / A : ℝ)) -
        max 0 (min 1 (2 - 2 * planeDist z 0 / A : ℝ))| ≤
          |(2 - 2 * planeDist y 0 / A : ℝ) - (2 - 2 * planeDist z 0 / A)| := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
      have := abs_min_sub_min_le_max (1 : ℝ) (2 - 2 * planeDist y 0 / A) 1
        (2 - 2 * planeDist z 0 / A)
      rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
    · refine k.trans ?_
      rw [show (2 - 2 * planeDist y 0 / A : ℝ) - (2 - 2 * planeDist z 0 / A) =
        2 * (planeDist z 0 - planeDist y 0) / A by ring, abs_div, abs_of_pos A0]
      refine div_le_div_of_nonneg_right ?_ A0.le
      rw [abs_mul, abs_two]
      have : |(planeDist z 0 : ℝ) - planeDist y 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith

/-- The square of a sum of four terms. -/
private lemma trial_sq_four (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := norm_add₄_le
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- The square of a sum of two terms. -/
private lemma trial_sq_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The kinetic energy is at most `8 h⁻²` times the mass. -/
private lemma trial_kinetic_le (h : ℝ) {G : Plane → ℂ} (sG : Summable fun y => ‖G y‖ ^ 2) :
    kinetic h G ≤ (h ^ 2)⁻¹ * (8 * mass G) := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg h))
  have s : ∀ e : Plane, Summable fun y => ‖G (y + e)‖ ^ 2 := fun e =>
    sG.comp_injective (add_left_injective e)
  have t : ∀ e : Plane, ∑' y, ‖G (y + e)‖ ^ 2 = mass G := fun e =>
    (Equiv.addRight e).tsum_eq fun y => ‖G y‖ ^ 2
  have b : ∀ y, ‖G (y + (1, 0)) - G y‖ ^ 2 + ‖G (y + (0, 1)) - G y‖ ^ 2 ≤
      2 * ‖G (y + (1, 0))‖ ^ 2 + 2 * ‖G (y + (0, 1))‖ ^ 2 + 4 * ‖G y‖ ^ 2 := fun y => by
    have h1 := trial_sq_two (G (y + (1, 0))) (-G y)
    have h2 := trial_sq_two (G (y + (0, 1))) (-G y)
    rw [norm_neg, ← sub_eq_add_neg] at h1 h2
    linarith
  have S := (((s (1, 0)).mul_left 2).add ((s (0, 1)).mul_left 2)).add (sG.mul_left 4)
  refine ((Summable.of_nonneg_of_le (fun _ => by positivity) b S).tsum_le_tsum b S).trans
    (le_of_eq ?_)
  rw [Summable.tsum_add (((s (1, 0)).mul_left 2).add ((s (0, 1)).mul_left 2)) (sG.mul_left 4),
    ((s (1, 0)).mul_left 2).tsum_add ((s (0, 1)).mul_left 2), tsum_mul_left, tsum_mul_left,
    tsum_mul_left, t, t, mass]
  ring

/-- The commutator of the hopping with a cutoff, §5.3 [ext:4.3]: if the cutoff has slope `s` and is
constant next to the finite set `S`, only the mass of `q` off `S` enters. -/
private lemma trial_commutator {q : Plane → ℂ} (sq : Summable fun y => ‖q y‖ ^ 2) {χ : Plane → ℝ}
    {s ε : ℝ} (S : Finset Plane) (hS : ∑' y, (if y ∈ S then 0 else ‖q y‖ ^ 2) ≤ ε)
    (h1 : ∀ e ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Finset Plane), ∀ y,
      |χ y - χ (y + e)| ≤ s ∧ (y + e ∈ S → χ y = χ (y + e))) :
    (Summable fun y => ‖((χ y - χ (y + (1, 0)) : ℝ) : ℂ) * q (y + (1, 0)) +
        ((χ y - χ (y - (1, 0)) : ℝ) : ℂ) * q (y - (1, 0)) +
        ((χ y - χ (y + (0, 1)) : ℝ) : ℂ) * q (y + (0, 1)) +
        ((χ y - χ (y - (0, 1)) : ℝ) : ℂ) * q (y - (0, 1))‖ ^ 2) ∧
      ∑' y, ‖((χ y - χ (y + (1, 0)) : ℝ) : ℂ) * q (y + (1, 0)) +
        ((χ y - χ (y - (1, 0)) : ℝ) : ℂ) * q (y - (1, 0)) +
        ((χ y - χ (y + (0, 1)) : ℝ) : ℂ) * q (y + (0, 1)) +
        ((χ y - χ (y - (0, 1)) : ℝ) : ℂ) * q (y - (0, 1))‖ ^ 2 ≤ 16 * s ^ 2 * ε := by
  let T : Plane → ℝ := fun y => if y ∈ S then 0 else ‖q y‖ ^ 2
  have T0 : ∀ y, 0 ≤ T y := fun y => by
    simp only [T]
    split_ifs <;> positivity
  have sT : Summable T := sq.of_nonneg_of_le T0 fun y => by
    simp only [T]
    split_ifs
    · positivity
    · exact le_rfl
  have sh : ∀ e : Plane, Summable fun y => T (y + e) := fun e =>
    sT.comp_injective (add_left_injective e)
  have th : ∀ e : Plane, ∑' y, T (y + e) = ∑' y, T y := fun e => (Equiv.addRight e).tsum_eq T
  have one : ∀ e ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Finset Plane), ∀ y,
      ‖((χ y - χ (y + e) : ℝ) : ℂ) * q (y + e)‖ ^ 2 ≤ s ^ 2 * T (y + e) := fun e he y => by
    obtain ⟨a, b⟩ := h1 e he y
    by_cases hy : y + e ∈ S
    · rw [b hy, sub_self, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg s) (T0 _)
    · rw [trial_norm_real_mul, ← sq_abs,
        show T (y + e) = ‖q (y + e)‖ ^ 2 from ite_eq_right hy]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) a 2) (sq_nonneg _)
  have m1 : ∀ y : Plane, y - (1, 0) = y + (-1, 0) := fun y => by ext <;> simp [sub_eq_add_neg]
  have m2 : ∀ y : Plane, y - (0, 1) = y + (0, -1) := fun y => by ext <;> simp [sub_eq_add_neg]
  simp only [m1, m2]
  have b := fun y => (trial_sq_four (((χ y - χ (y + (1, 0)) : ℝ) : ℂ) * q (y + (1, 0)))
    (((χ y - χ (y + (-1, 0)) : ℝ) : ℂ) * q (y + (-1, 0)))
    (((χ y - χ (y + (0, 1)) : ℝ) : ℂ) * q (y + (0, 1)))
    (((χ y - χ (y + (0, -1)) : ℝ) : ℂ) * q (y + (0, -1)))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (one (1, 0) (by decide) y)
      (one (-1, 0) (by decide) y)) (one (0, 1) (by decide) y)) (one (0, -1) (by decide) y))
      zero_le_four)
  have s1 := ((sh (1, 0)).mul_left (s ^ 2)).add ((sh (-1, 0)).mul_left (s ^ 2))
  have s2 := s1.add ((sh (0, 1)).mul_left (s ^ 2))
  have s3 := s2.add ((sh (0, -1)).mul_left (s ^ 2))
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) b (s3.mul_left 4)
  refine ⟨hs, (hs.tsum_le_tsum b (s3.mul_left 4)).trans ?_⟩
  rw [tsum_mul_left, s2.tsum_add ((sh (0, -1)).mul_left (s ^ 2)),
    s1.tsum_add ((sh (0, 1)).mul_left (s ^ 2)),
    ((sh (1, 0)).mul_left (s ^ 2)).tsum_add ((sh (-1, 0)).mul_left (s ^ 2)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, th, th, th, th]
  have := mul_le_mul_of_nonneg_left hS (sq_nonneg s)
  change s ^ 2 * ∑' y, T y ≤ _ at this
  linarith

/-- The trial vector of §5.3 [ext:4.3] at a positive limit mesh, from a lattice minimizer. -/
theorem trial_pos {h₀ τ₀ : ℝ} (hh₀ : 0 < h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η → ∃ A : ℕ, 1 ≤ A ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h τ : ℝ, 0 < h → h ≤ 1 →
      |h - h₀| ≤ δ → |τ - τ₀| ≤ δ → ∃ (f : Plane → ℂ) (U : Plane → ℝ),
        TrialData h τ (A * formLen h) B (η / A) (meshRate h₀ τ₀ + η) f U := by
  have hδ₀ : 0 < h₀ ^ 2 * τ₀ := by positivity
  obtain ⟨q, hq, hmin⟩ := lattice_exists hδ₀
  obtain ⟨hE, hcost⟩ := lattice_euler hδ₀ hq hmin
  have hscale := (meshRate_scale hh₀ τ₀).1
  set δ₀ := h₀ ^ 2 * τ₀ with hδdef
  set b := δ₀ + latticeDirichlet q
  set Q := ∑' y, ‖q y‖ ^ 4
  set H₀ := (h₀ ^ 2)⁻¹ with hH₀
  set V : Plane → ℝ := fun x => b * ‖q x‖ ^ 2 / Q with hV
  have H0 : 0 < H₀ := by positivity
  have Hδ : H₀ * δ₀ = τ₀ := by
    rw [hH₀, hδdef, inv_mul_cancel_left₀ (by positivity)]
  have b0 : 0 ≤ b := add_nonneg hδ₀.le (tsum_nonneg fun _ => by positivity)
  have Q0 : 0 ≤ Q := tsum_nonneg fun _ => by positivity
  have sq : Summable fun y => ‖q y‖ ^ 2 := by
    simpa using (memℓp_gen_iff (p := 2) (by norm_num)).1 hq.1
  have q1 : ∀ y, ‖q y‖ ^ 2 ≤ 1 := fun y => by
    rw [← hq.2]
    exact sq.le_tsum y fun _ _ => sq_nonneg _
  have V0 : ∀ y, 0 ≤ V y := fun y => by positivity
  have VW : ∀ y, V y ≤ b / Q := fun y =>
    div_le_div_of_nonneg_right (mul_le_of_le_one_right b0 (q1 y)) Q0
  have W0 : 0 ≤ b / Q := by positivity
  have sV : Summable fun y => V y ^ 2 := by
    refine .of_nonneg_of_le (fun _ => sq_nonneg _) (fun y => ?_)
      (sq.mul_left (b / Q * (b / Q)))
    calc V y ^ 2 = V y * V y := pow_two _
      _ ≤ b / Q * V y := mul_le_mul_of_nonneg_right (VW y) (V0 y)
      _ = b / Q * (b / Q) * ‖q y‖ ^ 2 := by simp only [hV]; ring
  refine ⟨max 1 (max (48 * H₀) (H₀ * (b / Q))), le_max_left _ _, fun η hη => ?_⟩
  -- the mass outside a finite set
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 3072 * H₀ ^ 2 * ε ≤ η ^ 2 :=
    ⟨min (1 / 2) (η ^ 2 / (3072 * H₀ ^ 2)), by positivity, min_le_left _ _, by
      rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset Plane, 1 - ε ≤ ∑ y ∈ S, ‖q y‖ ^ 2 := by
    have h1 : 1 - ε < ∑' y, ‖q y‖ ^ 2 := by rw [hq.2]; linarith
    obtain ⟨S, hS⟩ := (sq.hasSum.eventually (lt_mem_nhds h1)).exists
    exact ⟨S, hS.le⟩
  have hS' : ∑' y, (if y ∈ S then 0 else ‖q y‖ ^ 2) ≤ ε := by
    have e := sq.sum_add_tsum_compl (s := S)
    have e2 : ∑' y, (if y ∈ S then 0 else ‖q y‖ ^ 2) = ∑' y : ↥(S : Set Plane)ᶜ, ‖q y‖ ^ 2 := by
      rw [tsum_subtype (S : Set Plane)ᶜ fun y => ‖q y‖ ^ 2]
      refine tsum_congr fun y => ?_
      by_cases hy : y ∈ S <;> simp [hy]
    rw [hq.2] at e
    rw [e2]
    linarith
  obtain ⟨A, hA, hAS⟩ : ∃ A : ℕ, 1 ≤ A ∧ ∀ y ∈ S, 2 * (planeDist y 0 + 1) ≤ A :=
    ⟨2 * (S.sup (fun y => planeDist y 0) + 1), by omega, fun y hy => by
      have := Finset.le_sup (f := fun y => planeDist y 0) hy
      omega⟩
  obtain ⟨χ, χ1, χin, χout, χlip⟩ := trial_cutoff hA
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  -- the neighbourhood of the limit
  let σ : ℝ × ℝ → ℝ := fun p => |(p.1 ^ 2)⁻¹ - H₀| * (b / Q + δ₀) + |p.2 - τ₀|
  have ci : ContinuousAt (fun p : ℝ × ℝ => (p.1 ^ 2)⁻¹) (h₀, τ₀) :=
    (continuousAt_fst.pow 2).inv₀ (pow_ne_zero 2 hh₀.ne')
  have cσ : ContinuousAt σ (h₀, τ₀) :=
    ((ci.sub continuousAt_const).abs.mul continuousAt_const).add
      (continuousAt_snd.sub continuousAt_const).abs
  have σ0 : σ (h₀, τ₀) = 0 := by simp [σ, hH₀]
  have I0 : 0 < meshRate h₀ τ₀ := by
    have := (meshRate_bounds hh₀.le hτ₀).1
    linarith
  have ev : ∀ᶠ p in 𝓝 (h₀, τ₀), 6 * σ p ^ 2 < η ^ 2 / (2 * A ^ 2) ∧ (p.1 ^ 2)⁻¹ < 2 * H₀ ∧
      p.1 ^ 2 * H₀ * meshRate h₀ τ₀ < meshRate h₀ τ₀ + η := by
    refine ((((cσ.pow 2).const_mul 6).eventually_lt_const ?_).and
      ((ci.eventually_lt_const ?_).and
        ((((continuousAt_fst.pow 2).mul_const H₀).mul_const _).eventually_lt_const ?_)))
    · change 6 * σ (h₀, τ₀) ^ 2 < _
      rw [σ0, zero_pow two_ne_zero, mul_zero]
      positivity
    · change H₀ < 2 * H₀
      linarith
    · change h₀ ^ 2 * H₀ * _ < _
      rw [hH₀, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨A, hA, δ / 2, by positivity, fun h τ hh hh1 hd1 hd2 => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hball (y := (h, τ)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le hd1 hd2).trans_lt (by linarith))
  simp only at c2 c3
  set H := (h ^ 2)⁻¹ with hH
  have Hp : 0 < H := by positivity
  have hAr : A ≤ A * formLen h := Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 (by positivity))
  let U : Plane → ℝ := fun y => if planeDist y 0 ≤ A then H₀ * V y else 0
  have U0 : ∀ y, 0 ≤ U y ∧ U y ≤ H₀ * V y := fun y => by
    have := mul_nonneg H0.le (V0 y)
    simp only [U]
    split_ifs
    · exact ⟨this, le_rfl⟩
    · exact ⟨le_rfl, this⟩
  let G : Plane → ℂ := fun y => ((χ y : ℝ) : ℂ) * q y
  have nG : ∀ y, ‖G y‖ ^ 2 = χ y ^ 2 * ‖q y‖ ^ 2 := fun y => trial_norm_real_mul _ _
  have Gq : ∀ y, ‖G y‖ ^ 2 ≤ ‖q y‖ ^ 2 := fun y => by
    rw [nG]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ1 y).1 (χ1 y).2)
  have sG : Summable fun y => ‖G y‖ ^ 2 := .of_nonneg_of_le (fun _ => sq_nonneg _) Gq sq
  have mG : mass G ≤ 1 := by
    rw [← hq.2]
    exact sG.tsum_le_tsum Gq sq
  suffices key : ∃ f, TrialData h τ (A * formLen h) (max 1 (max (48 * H₀) (H₀ * (b / Q)))) (η / A)
      (meshRate h₀ τ₀ + η) f U from key.imp fun f hf => ⟨U, hf⟩
  refine trial_normalize (G := G) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the mass after the cut
    have h1 : ∑ y ∈ S, ‖q y‖ ^ 2 ≤ mass G := by
      refine (Finset.sum_congr rfl fun y hy => ?_).trans_le
        (sG.sum_le_tsum S fun _ _ => sq_nonneg _)
      rw [nG, χin y (by have := hAS y hy; omega), one_pow, one_mul]
    linarith
  · exact fun y hy => (χout y fun h0 => hy (by simp [G, h0])).trans hAr
  · intro y hy
    by_cases hc : planeDist y 0 ≤ A
    · omega
    · exact absurd (ite_eq_right hc) hy
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have h1 := trial_kinetic_le h sG
    have h2 : (h ^ 2)⁻¹ * (8 * mass G) ≤ 2 * H₀ * 8 :=
      mul_le_mul c2.le (by linarith) (mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _))
        (by positivity)
    linarith
  · exact fun y => ⟨(U0 y).1, (U0 y).2.trans ((mul_le_mul_of_nonneg_left (VW y) H0.le).trans
      ((le_max_right _ _).trans (le_max_right _ _)))⟩
  · -- the residual
    have tri : ∀ y e : Plane, planeDist e 0 ≤ 1 → planeDist y 0 ≤ planeDist (y + e) 0 + 1 ∧
        planeDist (y + e) 0 ≤ planeDist y 0 + 1 := fun y e he => by
      simp only [planeDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at he ⊢
      omega
    obtain ⟨sK, tK⟩ := trial_commutator sq (χ := χ) (s := 2 / A) S hS' fun e he y => by
      have he1 : planeDist e 0 ≤ 1 := by
        revert e
        decide
      obtain ⟨t1, t2⟩ := tri y e he1
      refine ⟨χlip _ _ t1 t2, fun hy => ?_⟩
      have := hAS _ hy
      rw [χin y (by omega), χin (y + e) (by omega)]
    set K : Plane → ℂ := fun y => ((χ y - χ (y + (1, 0)) : ℝ) : ℂ) * q (y + (1, 0)) +
        ((χ y - χ (y - (1, 0)) : ℝ) : ℂ) * q (y - (1, 0)) +
        ((χ y - χ (y + (0, 1)) : ℝ) : ℂ) * q (y + (0, 1)) +
        ((χ y - χ (y - (0, 1)) : ℝ) : ℂ) * q (y - (0, 1)) with hK
    have eR : ∀ y, ((H : ℝ) : ℂ) * (4 * G y -
        (G (y + (1, 0)) + G (y - (1, 0)) + G (y + (0, 1)) + G (y - (0, 1)))) +
          ((τ - U y : ℝ) : ℂ) * G y =
        (((H - H₀) * (V y - δ₀) + (τ - τ₀) : ℝ) : ℂ) * G y + ((H : ℝ) : ℂ) * K y := by
      intro y
      have e1 : ((U y : ℝ) : ℂ) * G y = ((H₀ * V y : ℝ) : ℂ) * G y := by
        by_cases hc : planeDist y 0 ≤ A
        · rw [show U y = H₀ * V y from ite_eq_left hc]
        · have : χ y = 0 := by
            by_contra h0
            exact hc (χout y h0)
          simp [G, this]
      have e2 := hE y
      have e3 : (H₀ : ℂ) * δ₀ = τ₀ := by exact_mod_cast Hδ
      rw [Complex.ofReal_sub, sub_mul, e1]
      simp only [G, hK] at e2 ⊢
      push_cast at e2 ⊢
      linear_combination (H : ℂ) * (χ y : ℂ) * e2 - (χ y : ℂ) * q y * e3
    have σp : ∀ y, ((H - H₀) * (V y - δ₀) + (τ - τ₀)) ^ 2 ≤ σ (h, τ) ^ 2 := fun y => by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
      refine add_le_add ?_ le_rfl
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact abs_le.2 ⟨by linarith [V0 y], by linarith [VW y]⟩
    have bd : ∀ y, ‖((H : ℝ) : ℂ) * (4 * G y -
        (G (y + (1, 0)) + G (y - (1, 0)) + G (y + (0, 1)) + G (y - (0, 1)))) +
          ((τ - U y : ℝ) : ℂ) * G y‖ ^ 2 ≤
        2 * σ (h, τ) ^ 2 * ‖q y‖ ^ 2 + 2 * H ^ 2 * ‖K y‖ ^ 2 := fun y => by
      rw [eR]
      refine (trial_sq_two _ _).trans ?_
      rw [trial_norm_real_mul _ (G y), trial_norm_real_mul _ (K y)]
      have := mul_le_mul (σp y) (Gq y) (sq_nonneg _) (sq_nonneg _)
      linarith
    have sR := (sq.mul_left (2 * σ (h, τ) ^ 2)).add (sK.mul_left (2 * H ^ 2))
    have t := (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) bd sR).tsum_le_tsum bd sR
    rw [(sq.mul_left (2 * σ (h, τ) ^ 2)).tsum_add (sK.mul_left (2 * H ^ 2)), tsum_mul_left,
      tsum_mul_left, hq.2] at t
    have h4 : H ^ 2 ≤ (2 * H₀) ^ 2 := pow_le_pow_left₀ Hp.le c2.le 2
    have h5 : 2 * H ^ 2 * ∑' y, ‖K y‖ ^ 2 ≤ 2 * (2 * H₀) ^ 2 * (16 * (2 / A) ^ 2 * ε) :=
      mul_le_mul (by linarith) tK (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
    have h6 : 3 * (2 * (2 * H₀) ^ 2 * (16 * (2 / A) ^ 2 * ε)) ≤ η ^ 2 / (2 * A ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc _ = 3072 * H₀ ^ 2 * ε := by field_simp; ring
        _ ≤ η ^ 2 := ε2
    have h7 : (η / A) ^ 2 = η ^ 2 / (2 * A ^ 2) + η ^ 2 / (2 * A ^ 2) := by field_simp; ring
    rw [h7]
    linarith
  · -- the cost of the potential
    have b1 : ∀ y, U y ^ 2 ≤ H₀ ^ 2 * V y ^ 2 := fun y => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (U0 y).1 (U0 y).2 2
    have s1 := sV.mul_left (H₀ ^ 2)
    have t := (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) b1 s1).tsum_le_tsum b1 s1
    rw [tsum_mul_left] at t
    have t2 := mul_le_mul_of_nonneg_left t (sq_nonneg h)
    have e : h ^ 2 * (H₀ ^ 2 * ∑' y, V y ^ 2) / 2 = h ^ 2 * H₀ * meshRate h₀ τ₀ := by
      rw [hscale, ← hcost]
      ring
    linarith

/-! ### The dilated optimizer and its cutoff -/

/-- For a `C²` function the second derivative along `e` is the iterated directional derivative. -/
private lemma trial_dd_eq {Q : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 Q) (e x : ℝ × ℝ) :
    dd Q e x = pd e (pd e Q) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h2 : pd e Q = fun y => fderiv ℝ Q y e := rfl
  rw [h2, dd, iteratedFDeriv_two_apply, pd, fderiv_clm_apply h1 (differentiableAt_const e)]
  simp

/-- A directional derivative loses one order of differentiability. -/
private lemma trial_pd_contDiff {Q : ℝ × ℝ → ℝ} {n m : ℕ} (h : ContDiff ℝ n Q) (hm : m + 1 ≤ n)
    (e : ℝ × ℝ) : ContDiff ℝ m (pd e Q) :=
  (h.fderiv_right (m := m) (by exact_mod_cast hm)).clm_apply contDiff_const

/-- A directional derivative of a function of compact support has compact support. -/
private lemma trial_pd_compact {Q : ℝ × ℝ → ℝ} (h : HasCompactSupport Q) (e : ℝ × ℝ) :
    HasCompactSupport (pd e Q) :=
  (h.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ => L e) rfl

/-- A directional derivative vanishes where the function is locally constant. -/
private lemma trial_pd_locally {Q : ℝ × ℝ → ℝ} {c : ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (h : ∀ x ∈ s, Q x = c) (e : ℝ × ℝ) : ∀ x ∈ s, pd e Q x = 0 := fun x hx => by
  have h1 : Q =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [hs.mem_nhds hx] with y hy using h y hy
  rw [pd, h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]

/-- The optimizer at the level `τ` in classical form: a bounded `C²` function `g ≥ 0` of mass one
and kinetic energy `τ` that solves the Euler equation after Lemma 14 [pt:compact] at mesh zero. -/
private lemma trial_optimizer {τ : ℝ} (hτ : 0 < τ) : ∃ (g : ℝ × ℝ → ℝ) (M : ℝ), ContDiff ℝ 2 g ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ M) ∧ (Integrable fun x => g x ^ 2) ∧ ∫ x, g x ^ 2 = 1 ∧
    (Integrable fun x => pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) ∧
    ∫ x, (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) = τ ∧ (Integrable fun x => g x ^ 4) ∧
    ∫ x, g x ^ 4 = τ * gnConst ∧
    ∀ x, -(pd (1, 0) (pd (1, 0) g) x + pd (0, 1) (pd (0, 1) g) x) + τ * g x =
      2 / gnConst * g x ^ 3 := by
  obtain ⟨w, w₁, w₂, hw, w0⟩ := optimizer_exists
  obtain ⟨v, hvw, hv2, hv0, hvinf, hvE⟩ := optimizer_regular hw w0
  have hvO : IsOptimizer v w₁ w₂ := by
    obtain ⟨a, b, c, d⟩ := hw
    refine ⟨memH_congr a hvw.symm (EventuallyEq.refl _ _) (EventuallyEq.refl _ _), ?_, c, ?_⟩
    · rw [← b, cMass, cMass]
      exact integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    · rw [← d, cQuart, cQuart]
      exact integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
  obtain ⟨dH, dm, dk, dq⟩ := optimizer_dilate hτ hvO
  have dE := euler_dilate hτ hv2 hvE
  have g2 : ContDiff ℝ 2 fun x : ℝ × ℝ => √τ * v (√τ • x) :=
    contDiff_const.mul (hv2.comp (contDiff_const_smul _))
  set g : ℝ × ℝ → ℝ := fun x => √τ * v (√τ • x) with hg
  obtain ⟨d1, d2⟩ := memH_grad dH (g2.of_le (by norm_num))
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, v x ≤ C := by
    obtain ⟨C, hC⟩ := (hvinf.isCompact_insert_range_of_cocompact hv2.continuous).isBounded.bddAbove
    exact ⟨C, fun x => hC (Set.mem_insert_of_mem _ ⟨x, rfl⟩)⟩
  have gb : ∀ x, 0 ≤ g x ∧ g x ≤ √τ * C := fun x =>
    ⟨mul_nonneg (Real.sqrt_nonneg _) (hv0 _).le,
      mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _)⟩
  have ig : Integrable fun x => g x ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using dH.1.integrable_norm_pow two_ne_zero
  have i1 : Integrable fun x => pd (1, 0) g x ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (dH.2.1.ae_eq d1).integrable_norm_pow two_ne_zero
  have i2 : Integrable fun x => pd (0, 1) g x ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (dH.2.2.1.ae_eq d2).integrable_norm_pow two_ne_zero
  have i4 : Integrable fun x => g x ^ 4 := by
    refine (ig.const_mul ((√τ * C) ^ 2)).mono' (g2.continuous.pow 4).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), show g x ^ 4 = g x ^ 2 * g x ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gb x).1 (gb x).2 2) (sq_nonneg _)
  refine ⟨g, √τ * C, g2, gb, ig, ?_, i1.add i2, ?_, i4, ?_, fun x => ?_⟩
  · simpa only [cMass, Real.norm_eq_abs, sq_abs] using dm
  · rw [← dk, cKin]
    refine integral_congr_ae ?_
    filter_upwards [d1, d2] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h1, h2]
  · simpa only [cQuart, Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)] using dq
  · have := dE x
    rwa [trial_dd_eq g2, trial_dd_eq g2] at this

/-- The smooth cutoffs at the radius `A` of §5.3 [ext:4.3], with derivatives of size `1 / A` and
`1 / A²` that vanish in the half radius. -/
private lemma trial_bump : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : ℝ, 0 < A → ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 3 χ ∧
    HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ A / 2 → χ x = 1) ∧
    (∀ x, A ≤ ‖x‖ → χ x = 0) ∧ ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∀ x,
      |pd e χ x| ≤ K / A ∧ |pd e (pd e χ) x| ≤ K / A ^ 2 ∧
        (‖x‖ < A / 2 → pd e χ x = 0 ∧ pd e (pd e χ) x = 0) := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have b3 : ContDiff ℝ (3 : ℕ) b := b.contDiff
  have bc : HasCompactSupport b := b.hasCompactSupport
  have bd : ∀ e : ℝ × ℝ, ∃ K, 0 ≤ K ∧ ∀ x, |pd e b x| ≤ K ∧ |pd e (pd e b) x| ≤ K := fun e => by
    have h1 := trial_pd_contDiff (m := 2) b3 le_rfl e
    have h2 := trial_pd_contDiff (m := 1) h1 le_rfl e
    obtain ⟨K₁, hK₁⟩ := (trial_pd_compact bc e).exists_bound_of_continuous h1.continuous
    obtain ⟨K₂, hK₂⟩ :=
      (trial_pd_compact (trial_pd_compact bc e) e).exists_bound_of_continuous h2.continuous
    exact ⟨max K₁ K₂, ((norm_nonneg _).trans (hK₁ 0)).trans (le_max_left _ _), fun x =>
      ⟨(hK₁ x).trans (le_max_left _ _), (hK₂ x).trans (le_max_right _ _)⟩⟩
  obtain ⟨K₁, k1, hK₁⟩ := bd (1, 0)
  obtain ⟨K₂, k2, hK₂⟩ := bd (0, 1)
  refine ⟨max K₁ K₂, k1.trans (le_max_left _ _), fun A hA => ?_⟩
  have nA : ∀ x : ℝ × ℝ, ‖A⁻¹ • x‖ = ‖x‖ / A := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA.le), div_eq_inv_mul]
  let χ : ℝ × ℝ → ℝ := fun x => b (A⁻¹ • x)
  have e1 : ∀ (Q : ℝ × ℝ → ℝ) (e : ℝ × ℝ), pd e (fun x => Q (A⁻¹ • x)) =
      fun x => A⁻¹ * pd e Q (A⁻¹ • x) := fun Q e => by
    funext x
    rw [pd, fderiv_comp_smul, pd, smul_apply, smul_eq_mul]
  have e2 : ∀ e : ℝ × ℝ, pd e (pd e χ) = fun x => A⁻¹ * (A⁻¹ * pd e (pd e b) (A⁻¹ • x)) :=
    fun e => by
      have h1 : Differentiable ℝ (pd e b) :=
        (trial_pd_contDiff (m := 2) b3 le_rfl e).differentiable two_ne_zero
      funext x
      rw [e1 b e, pd, fderiv_const_mul (a := fun y => pd e b (A⁻¹ • y))
        ((h1 _).comp x (differentiableAt_id.const_smul A⁻¹)), smul_apply, smul_eq_mul]
      exact congrArg _ (congrFun (e1 (pd e b) e) x)
  have in1 : ∀ x : ℝ × ℝ, ‖x‖ ≤ A / 2 → χ x = 1 := fun x hx => by
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, nA, div_le_iff₀ hA]
    change ‖x‖ ≤ 1 / 2 * A
    linarith
  have oK : ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∀ x,
      |pd e b x| ≤ max K₁ K₂ ∧ |pd e (pd e b) x| ≤ max K₁ K₂ := by
    rintro e (rfl | rfl) x
    · exact ⟨(hK₁ x).1.trans (le_max_left _ _), (hK₁ x).2.trans (le_max_left _ _)⟩
    · exact ⟨(hK₂ x).1.trans (le_max_right _ _), (hK₂ x).2.trans (le_max_right _ _)⟩
  refine ⟨χ, b.contDiff.comp (contDiff_const_smul _),
    bc.comp_homeomorph (Homeomorph.smulOfNeZero A⁻¹ (inv_ne_zero hA.ne')),
    fun x => ⟨b.nonneg, b.le_one⟩, in1, fun x hx => ?_, fun e he x => ⟨?_, ?_, fun hx => ?_⟩⟩
  · refine b.zero_of_le_dist ?_
    rw [dist_zero_right, nA, le_div_iff₀ hA]
    change 1 * A ≤ ‖x‖
    linarith
  · rw [e1 b e, abs_mul, abs_of_pos (inv_pos.2 hA), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (oK e he _).1 (inv_nonneg.2 hA.le)
  · rw [e2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hA), ← mul_assoc, ← sq, inv_pow,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (oK e he _).2 (inv_nonneg.2 (sq_nonneg A))
  · have ho : IsOpen {x : ℝ × ℝ | ‖x‖ < A / 2} := isOpen_lt continuous_norm continuous_const
    have h1 := trial_pd_locally ho (fun y hy => in1 y (show ‖y‖ < A / 2 from hy).le) e
    exact ⟨h1 x hx, trial_pd_locally ho h1 e x hx⟩

/-- The tail of an integrable function `G ≥ 0`. -/
private lemma trial_tail {G : ℝ × ℝ → ℝ} (iG : Integrable G) (G0 : ∀ x, 0 ≤ G x) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∫ x, {x : ℝ × ℝ | (A : ℝ) / 2 ≤ ‖x‖}.indicator G x ≤ ε := by
  have ms : ∀ A : ℕ, MeasurableSet {x : ℝ × ℝ | (A : ℝ) / 2 ≤ ‖x‖} := fun A =>
    measurableSet_le measurable_const measurable_norm
  have t : Tendsto (fun A : ℕ => ∫ x, {x : ℝ × ℝ | (A : ℝ) / 2 ≤ ‖x‖}.indicator G x) atTop
      (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence G
      (fun A => (iG.indicator (ms A)).aestronglyMeasurable) iG
      (fun A => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ => G0 y) x)]
      exact Set.indicator_le_self' (fun y _ => G0 y) x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈2 * ‖x‖⌉₊] with A hA
      refine (Set.indicator_of_notMem (fun hx => ?_) G).symm
      have h1 : 2 * ‖x‖ < A := Nat.lt_of_ceil_lt hA
      change (A : ℝ) / 2 ≤ ‖x‖ at hx
      linarith
  rw [integral_zero] at t
  exact t.eventually (ge_mem_nhds hε)

/-- The product rule for the second directional derivative. -/
private lemma trial_product {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (e x : ℝ × ℝ) : pd e (fun y => a y * b y) x = a x * pd e b x + b x * pd e a x ∧
      pd e (pd e fun y => a y * b y) x =
        a x * pd e (pd e b) x + 2 * (pd e a x * pd e b x) + b x * pd e (pd e a) x := by
  have r : ∀ {u v : ℝ × ℝ → ℝ}, Differentiable ℝ u → Differentiable ℝ v → ∀ y,
      pd e (fun z => u z * v z) y = u y * pd e v y + v y * pd e u y := fun hu hv y => by
    rw [pd, fderiv_fun_mul (hu y) (hv y)]
    simp [pd]
  have a0 := ha.differentiable two_ne_zero
  have b0 := hb.differentiable two_ne_zero
  have a1 := (trial_pd_contDiff (m := 1) (n := 2) ha le_rfl e).differentiable one_ne_zero
  have b1 := (trial_pd_contDiff (m := 1) (n := 2) hb le_rfl e).differentiable one_ne_zero
  refine ⟨r a0 b0 x, ?_⟩
  have d1 : DifferentiableAt ℝ (fun y => a y * pd e b y) x := (a0.mul b1) x
  have d2 : DifferentiableAt ℝ (fun y => b y * pd e a y) x := (b0.mul a1) x
  rw [show pd e (fun y => a y * b y) = fun y => a y * pd e b y + b y * pd e a y from
    funext (r a0 b0), pd, fderiv_fun_add d1 d2, add_apply]
  have h1 := r a0 b1 x
  have h2 := r b0 a1 x
  rw [pd] at h1 h2
  rw [h1, h2]
  ring

/-! ### Samples on a fine mesh -/

/-- The samples of a function of compact support are summable. -/
private lemma trial_summable {φ : ℝ × ℝ → ℝ} (h0 : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    Summable fun y : Plane => φ (h * y.1, h * y.2) ^ 2 := by
  obtain ⟨R, -, hR⟩ := h0.exists_pos_le_norm
  refine summable_of_hasFiniteSupport ((Set.finite_Icc (-((⌈R / h⌉₊ : ℤ), (⌈R / h⌉₊ : ℤ)) : Plane)
    ((⌈R / h⌉₊ : ℤ), (⌈R / h⌉₊ : ℤ))).subset fun y hy => ?_)
  have h1 : ‖((h * y.1, h * y.2) : ℝ × ℝ)‖ < R := by
    by_contra hc
    exact hy (by simp only [hR _ (not_lt.1 hc), zero_pow two_ne_zero])
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos hh] at h1
  have k : ∀ n : ℤ, h * |(n : ℝ)| < R → |n| ≤ (⌈R / h⌉₊ : ℤ) := fun n hn => by
    have h2 : |(n : ℝ)| ≤ (⌈R / h⌉₊ : ℝ) :=
      ((lt_div_iff₀' hh).2 hn).le.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have k1 := abs_le.1 (k _ h1.1)
  have k2 := abs_le.1 (k _ h1.2)
  exact ⟨⟨k1.1, k2.1⟩, ⟨k1.2, k2.2⟩⟩

/-- The sum of the squared samples tends to the integral, a form of `step_sample`. -/
private lemma trial_sample {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (h0 : HasCompactSupport φ) :
    Tendsto (fun h : ℝ => h ^ 2 * ∑' y : Plane, φ (h * y.1, h * y.2) ^ 2) (𝓝[>] 0)
      (𝓝 (∫ x, φ x ^ 2)) := by
  have t := (step_sample h1 h0).1
  rw [show cMass φ = ∫ x, φ x ^ 2 by simp only [cMass, Real.norm_eq_abs, sq_abs]] at t
  refine t.congr fun h => ?_
  rw [mass, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

/-- The second differences of a `C²` function of compact support, uniformly in the point. -/
private lemma trial_second_diff {F : ℝ × ℝ → ℝ} (h2 : ContDiff ℝ 2 F) (h0 : HasCompactSupport F)
    {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ p,
      |F (p + h • e) + F (p - h • e) - 2 * F p - h ^ 2 * pd e (pd e F) p| ≤ 2 * ε * h ^ 2 := by
  have c1 : ContDiff ℝ 1 (pd e F) := trial_pd_contDiff (n := 2) h2 le_rfl e
  have c2 : Continuous (pd e (pd e F)) :=
    (trial_pd_contDiff (n := 1) (m := 0) (by exact_mod_cast c1) le_rfl e).continuous
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    ((trial_pd_compact (trial_pd_compact h0 e) e).uniformContinuous_of_continuous c2) ε hε
  refine ⟨δ / 2, by positivity, fun h hh hhδ p => ?_⟩
  have dline : ∀ (Q : ℝ × ℝ → ℝ), Differentiable ℝ Q → ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => Q (p + t • e)) (pd e Q (p + t • e)) t := fun Q hQ t => by
    have h1 : HasDerivAt (fun t : ℝ => p + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add p
    exact (hQ _).hasFDerivAt.comp_hasDerivAt t h1
  let D := pd e (pd e F) p
  have m0 : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, hh.le⟩
  have b1 : ∀ t ∈ Set.Icc (-h) h, |pd e F (p + t • e) - pd e F p - t * D| ≤ ε * h := by
    intro t ht
    have k := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
      (f := fun t : ℝ => pd e F (p + t • e) - t * D)
      (f' := fun t => pd e (pd e F) (p + t • e) - D)
      (fun s _ => ((dline _ (c1.differentiable one_ne_zero) s).sub
        (hasDerivAt_mul_const D)).hasDerivWithinAt) (fun s hs => ?_) m0 ht
    · have ha : |t| ≤ h := abs_le.2 ht
      simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at k
      rw [show pd e F (p + t • e) - pd e F p - t * D =
        pd e F (p + t • e) - t * D - pd e F p by ring]
      exact k.trans (mul_le_mul_of_nonneg_left ha hε.le)
    · rw [← dist_eq_norm]
      refine (hu ?_).le
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have ha : |s| ≤ h := abs_le.2 hs
      have := mul_le_mul ha he (norm_nonneg e) hh.le
      linarith
  have b2 : ∀ t ∈ Set.Icc (-h) h,
      |F (p + t • e) - F p - t * pd e F p - t ^ 2 / 2 * D| ≤ ε * h * h := by
    intro t ht
    have k := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε * h)
      (f := fun t : ℝ => F (p + t • e) - t * pd e F p - t ^ 2 / 2 * D)
      (f' := fun t => pd e F (p + t • e) - pd e F p - t * D)
      (fun s _ => ?_) (fun s hs => b1 s hs) m0 ht
    · have ha : |t| ≤ h := abs_le.2 ht
      simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs, ne_eq, two_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at k
      rw [show F (p + t • e) - F p - t * pd e F p - t ^ 2 / 2 * D =
        F (p + t • e) - t * pd e F p - t ^ 2 / 2 * D - F p by ring]
      exact k.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    · have d2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * D) (s * D) s := by
        have := (((hasDerivAt_id s).pow 2).div_const 2).mul_const D
        refine this.congr_deriv ?_
        simp
      exact (((dline _ (h2.differentiable two_ne_zero) s).sub
        (hasDerivAt_mul_const (pd e F p))).sub d2).hasDerivWithinAt
  have k1 := abs_le.1 (b2 h ⟨by linarith, le_rfl⟩)
  have k2 := abs_le.1 (b2 (-h) ⟨le_rfl, by linarith⟩)
  rw [neg_smul, ← sub_eq_add_neg] at k2
  change |F (p + h • e) + F (p - h • e) - 2 * F p - h ^ 2 * D| ≤ _
  exact abs_le.2 ⟨by linarith [k1.1, k2.1], by linarith [k1.2, k2.2]⟩

/-- The residual of the cut optimizer in the plane, §5.3 [ext:4.3], for a cutoff `χ` with
derivatives of size `s` that vanish off `T`: it is of class `C¹`, and its square is at most
`12 s² (|∇g|² + g²)` on `T` and zero off `T`. -/
private lemma trial_continuum {g χ θ : ℝ × ℝ → ℝ} {τ c s : ℝ} (hg : ContDiff ℝ 2 g)
    (hχ : ContDiff ℝ 3 χ) (hE : ∀ x, -(pd (1, 0) (pd (1, 0) g) x + pd (0, 1) (pd (0, 1) g) x) +
      τ * g x = c * g x ^ 3) (hθ : ∀ x, χ x ≠ 0 → θ x = 1) {T : Set (ℝ × ℝ)}
    (hs : ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∀ x, |pd e χ x| ≤ s ∧ |pd e (pd e χ) x| ≤ s ∧
      (x ∉ T → pd e χ x = 0 ∧ pd e (pd e χ) x = 0)) :
    ∃ ρ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ρ ∧ (HasCompactSupport χ → HasCompactSupport ρ) ∧
      (∀ x, -(pd (1, 0) (pd (1, 0) fun y => χ y * g y) x +
        pd (0, 1) (pd (0, 1) fun y => χ y * g y) x) + (τ - θ x * (c * g x ^ 2)) * (χ x * g x) =
          ρ x) ∧
      ∀ x, ρ x ^ 2 ≤ 12 * s ^ 2 *
        T.indicator (fun x => (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + g x ^ 2) x := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have g1 := fun e => trial_pd_contDiff (n := 2) (m := 1) hg le_rfl e
  have χ1 := fun e => (trial_pd_contDiff (n := 3) (m := 2) hχ le_rfl e)
  have χ2 := fun e => trial_pd_contDiff (n := 2) (m := 1) (χ1 e) le_rfl e
  have g0 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have χ1' : ∀ e, ContDiff ℝ 1 (pd e χ) := fun e => (χ1 e).of_le (by norm_num)
  refine ⟨fun x => -2 * (pd (1, 0) χ x * pd (1, 0) g x + pd (0, 1) χ x * pd (0, 1) g x) -
    g x * (pd (1, 0) (pd (1, 0) χ) x + pd (0, 1) (pd (0, 1) χ) x), ?_, fun h0 => ?_, fun x => ?_,
    fun x => ?_⟩
  · exact (contDiff_const.mul (((χ1' _).mul (g1 _)).add ((χ1' _).mul (g1 _)))).sub
      (g0.mul ((χ2 (1, 0)).add (χ2 (0, 1))))
  · have k := fun e => trial_pd_compact h0 e
    have a1 : HasCompactSupport fun x => pd (1, 0) χ x * pd (1, 0) g x := (k _).mul_right
    have a2 : HasCompactSupport fun x => pd (0, 1) χ x * pd (0, 1) g x := (k _).mul_right
    have a3 : HasCompactSupport fun x =>
        -2 * (pd (1, 0) χ x * pd (1, 0) g x + pd (0, 1) χ x * pd (0, 1) g x) :=
      (a1.add a2).mul_left
    have a4 : HasCompactSupport fun x =>
        g x * (pd (1, 0) (pd (1, 0) χ) x + pd (0, 1) (pd (0, 1) χ) x) :=
      ((trial_pd_compact (k _) _).add (trial_pd_compact (k _) _)).mul_left
    exact a3.sub a4
  · have h1 := (trial_product hχ2 hg (1, 0) x).2
    have h2 := (trial_product hχ2 hg (0, 1) x).2
    have h3 : θ x * χ x = χ x := by
      by_cases h : χ x = 0
      · rw [h, mul_zero]
      · rw [hθ x h, one_mul]
    rw [h1, h2]
    linear_combination χ x * hE x - c * g x ^ 3 * h3
  · by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]
      obtain ⟨p1, p2, -⟩ := hs (1, 0) (by simp) x
      obtain ⟨p3, p4, -⟩ := hs (0, 1) (by simp) x
      set a := pd (1, 0) χ x
      set a' := pd (0, 1) χ x
      set d := pd (1, 0) (pd (1, 0) χ) x
      set d' := pd (0, 1) (pd (0, 1) χ) x
      set u := pd (1, 0) g x
      set u' := pd (0, 1) g x
      have s0 : 0 ≤ s := (abs_nonneg _).trans p1
      have m1 : |a * u| ≤ s * |u| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right p1 (abs_nonneg _)
      have m2 : |a' * u'| ≤ s * |u'| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right p3 (abs_nonneg _)
      have m3 : |g x * (d + d')| ≤ |g x| * (2 * s) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        linarith
      have m : |-2 * (a * u + a' * u') - g x * (d + d')| ≤ 2 * s * (|u| + |u'| + |g x|) := by
        have m4 := abs_le.1 m1
        have m5 := abs_le.1 m2
        have m6 := abs_le.1 m3
        exact abs_le.2 ⟨by linarith [m4.2, m5.2, m6.2], by linarith [m4.1, m5.1, m6.1]⟩
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) m 2).trans ?_
      have q : (|u| + |u'| + |g x|) ^ 2 ≤ 3 * (u ^ 2 + u' ^ 2 + g x ^ 2) := by
        rw [← sq_abs u, ← sq_abs u', ← sq_abs (g x)]
        linarith [sq_nonneg (|u| - |u'|), sq_nonneg (|u| - |g x|), sq_nonneg (|u'| - |g x|)]
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left q (sq_nonneg (2 * s))).trans_eq ?_
      ring
    · obtain ⟨-, -, p1⟩ := hs (1, 0) (by simp) x
      obtain ⟨-, -, p2⟩ := hs (0, 1) (by simp) x
      simp only [(p1 hx).1, (p1 hx).2, (p2 hx).1, (p2 hx).2, Set.indicator_of_notMem hx]
      simp

/-- The norm of a mesh point is `h` times the distance of the site from the origin. -/
private lemma trial_norm_point {h : ℝ} (hh : 0 < h) (y : Plane) :
    ‖((h * y.1, h * y.2) : ℝ × ℝ)‖ = h * planeDist y 0 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hh,
    ← mul_max_of_nonneg _ _ hh.le, planeDist, Nat.cast_max, Prod.fst_zero, Prod.snd_zero,
    sub_zero, sub_zero, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- A mesh point of norm below `A` is the image of a site in the ball of radius `A ⌈1/h⌉`. -/
private lemma trial_radius {h : ℝ} (hh : 0 < h) {A : ℕ} {y : Plane}
    (hy : ‖((h * y.1, h * y.2) : ℝ × ℝ)‖ < A) : planeDist y 0 ≤ A * formLen h := by
  rw [trial_norm_point hh] at hy
  have h1 : (1 : ℝ) / h ≤ formLen h := Nat.le_ceil _
  have h2 : (planeDist y 0 : ℝ) ≤ A * formLen h :=
    calc (planeDist y 0 : ℝ) ≤ A / h := ((lt_div_iff₀' hh).2 hy).le
      _ = A * (1 / h) := by ring
      _ ≤ A * formLen h := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg A)
  exact_mod_cast h2

/-- The trial vector of §5.3 [ext:4.3] at the limit mesh zero, from a dilated optimizer. -/
theorem trial_zero {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η → ∃ A : ℕ, 1 ≤ A ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h τ : ℝ, 0 < h → h ≤ 1 →
      h ≤ δ → |τ - τ₀| ≤ δ → ∃ (f : Plane → ℂ) (U : Plane → ℝ),
        TrialData h τ (A * formLen h) B (η / A) (2 * τ₀ / gnConst + η) f U := by
  obtain ⟨g, M, hg, gb, ig, mg, iG, kG, i4, q4, hE⟩ := trial_optimizer hτ₀
  obtain ⟨K, K0, hbump⟩ := trial_bump
  have κ0 := gnConst_pos
  set c := 2 / gnConst with hc
  have c0 : 0 < c := div_pos two_pos κ0
  refine ⟨max 1 (max (3 * (2 * τ₀ + 2 * (2 * K ^ 2) + 1)) (c * M ^ 2)), le_max_left _ _,
    fun η hη => ?_⟩
  -- the radius
  have iT : Integrable fun x => (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + g x ^ 2 := iG.add ig
  have T0 : ∀ x, 0 ≤ (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + g x ^ 2 := fun x => by positivity
  obtain ⟨t₀, t0, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ 480 * K ^ 2 * t ≤ η ^ 2 := by
    refine ⟨min (1 / 2) (η ^ 2 / (480 * (K ^ 2 + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : 480 * K ^ 2 * min (1 / 2) (η ^ 2 / (480 * (K ^ 2 + 1))) ≤
        480 * (K ^ 2 + 1) * (η ^ 2 / (480 * (K ^ 2 + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  obtain ⟨A, hAt, hA⟩ := ((trial_tail iT T0 t0).and (eventually_ge_atTop 1)).exists
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have A0 : (0 : ℝ) < A := by linarith
  set T : Set (ℝ × ℝ) := {x : ℝ × ℝ | (A : ℝ) / 2 ≤ ‖x‖} with hT
  have mT : MeasurableSet T := measurableSet_le measurable_const measurable_norm
  -- the three cutoffs
  obtain ⟨χ, χ3, χc, χb, χin, χout, χd⟩ := hbump A A0
  obtain ⟨θ, θ3, θc, θb, θin, θout, -⟩ := hbump (2 * A) (by positivity)
  obtain ⟨ψ, ψ3, ψc, -, ψin, -, -⟩ := hbump (2 * (A + 1)) (by positivity)
  have KA : K / A ≤ K := div_le_self K0 A1
  have KA2 : K / (A : ℝ) ^ 2 ≤ K / A :=
    div_le_div_of_nonneg_left K0 A0 (by nlinarith)
  have χθ : ∀ x, χ x ≠ 0 → θ x = 1 := fun x hx => θin x (by
    have : ‖x‖ < A := by
      by_contra hc
      exact hx (χout x (not_lt.1 hc))
    linarith)
  obtain ⟨ρ, ρ1, ρc, hρ, ρb⟩ := trial_continuum (θ := θ) (s := K / A) (T := T) hg χ3 hE χθ
    fun e he x => ⟨(χd e he x).1, (χd e he x).2.1.trans KA2, fun hx =>
      (χd e he x).2.2 (not_le.1 fun h => hx h)⟩
  replace ρc := ρc χc
  set F : ℝ × ℝ → ℝ := fun x => χ x * g x with hF
  have χ2 : ContDiff ℝ 2 χ := χ3.of_le (by norm_num)
  have F2 : ContDiff ℝ 2 F := χ2.mul hg
  have F1 : ContDiff ℝ 1 F := F2.of_le (by norm_num)
  have Fc : HasCompactSupport F := χc.mul_right
  let W : ℝ × ℝ → ℝ := fun x => θ x * (c * g x ^ 2)
  have W1 : ContDiff ℝ 1 W :=
    (θ3.of_le (by norm_num)).mul (contDiff_const.mul ((hg.of_le (by norm_num)).pow 2))
  have Wc : HasCompactSupport W := θc.mul_right
  have Wb : ∀ x, 0 ≤ W x ∧ W x ≤ c * g x ^ 2 := fun x => by
    have : 0 ≤ c * g x ^ 2 := by positivity
    exact ⟨mul_nonneg (θb x).1 this, mul_le_of_le_one_left this (θb x).2⟩
  -- the integrals
  have Fg : ∀ x, F x ^ 2 ≤ g x ^ 2 := fun x => by
    simp only [hF]
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χb x).1 (χb x).2)
  have iF : Integrable fun x => F x ^ 2 := ig.mono' (F1.continuous.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (Fg x))
  have JF1 : ∫ x, F x ^ 2 ≤ 1 := mg ▸ integral_mono iF ig Fg
  have JF : 1 / 2 ≤ ∫ x, F x ^ 2 := by
    have h1 : ∀ x, g x ^ 2 ≤ F x ^ 2 +
        T.indicator (fun x => (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + g x ^ 2) x := fun x => by
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx]
        nlinarith [sq_nonneg (F x), sq_nonneg (pd (1, 0) g x), sq_nonneg (pd (0, 1) g x)]
      · rw [Set.indicator_of_notMem hx, add_zero]
        simp only [hF]
        rw [χin x (not_le.1 fun h => hx h).le, one_mul]
    have h2 := integral_mono ig (iF.add (iT.indicator mT)) h1
    have h3 := integral_add iF (iT.indicator mT)
    simp only [Pi.add_apply] at h2
    change ∫ x, (F x ^ 2 + T.indicator (fun x => (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) +
      g x ^ 2) x) = _ at h3
    rw [mg, h3] at h2
    change ∫ x, T.indicator (fun x => (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + g x ^ 2) x ≤ _
      at hAt
    linarith
  have Jρ : ∫ x, ρ x ^ 2 ≤ η ^ 2 / (40 * A ^ 2) := by
    have h1 : ∫ x, ρ x ^ 2 ≤ ∫ x, 12 * (K / A) ^ 2 *
        T.indicator (fun x => (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + g x ^ 2) x :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((iT.indicator mT).const_mul _) (Eventually.of_forall ρb)
    rw [integral_const_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hAt (by positivity)).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    calc 12 * (K / A) ^ 2 * t₀ * (40 * A ^ 2) = 480 * K ^ 2 * t₀ := by field_simp; ring
      _ ≤ η ^ 2 := t2
  have JK : cKin (pd (1, 0) F) (pd (0, 1) F) ≤ 2 * τ₀ + 2 * (2 * K ^ 2) := by
    have p : ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∀ x,
        ‖pd e F x‖ ^ 2 ≤ 2 * pd e g x ^ 2 + 2 * K ^ 2 * g x ^ 2 := fun e he x => by
      rw [Real.norm_eq_abs, sq_abs, (trial_product χ2 hg e x).1]
      have h1 : (χ x * pd e g x) ^ 2 ≤ pd e g x ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χb x).1 (χb x).2)
      have h2 : (g x * pd e χ x) ^ 2 ≤ K ^ 2 * g x ^ 2 := by
        rw [mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((χd e he x).1.trans KA) 2
      linarith [sq_nonneg (χ x * pd e g x - g x * pd e χ x)]
    have h1 : cKin (pd (1, 0) F) (pd (0, 1) F) ≤ ∫ x,
        (2 * (pd (1, 0) g x ^ 2 + pd (0, 1) g x ^ 2) + 2 * (2 * K ^ 2) * g x ^ 2) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
        ((iG.const_mul 2).add (ig.const_mul _)) (Eventually.of_forall fun x => by
          have := p (1, 0) (by simp) x
          have := p (0, 1) (by simp) x
          simp only
          linarith)
    rwa [integral_add (iG.const_mul 2) (ig.const_mul _), integral_const_mul, integral_const_mul,
      kG, mg, mul_one] at h1
  have JW : (∫ x, W x ^ 2) / 2 ≤ 2 * τ₀ / gnConst := by
    have h1 : ∫ x, W x ^ 2 ≤ ∫ x, c ^ 2 * g x ^ 4 :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (i4.const_mul _)
        (Eventually.of_forall fun x => (pow_le_pow_left₀ (Wb x).1 (Wb x).2 2).trans_eq (by ring))
    rw [integral_const_mul, q4] at h1
    have h2 : c ^ 2 * (τ₀ * gnConst) / 2 = 2 * τ₀ / gnConst := by
      rw [hc]
      field_simp
    linarith
  -- the mesh
  have ψ1 : ContDiff ℝ 1 ψ := ψ3.of_le (by norm_num)
  obtain ⟨P, P1, hP⟩ : ∃ P : ℝ, 1 ≤ P ∧ ∫ x, ψ x ^ 2 < P :=
    ⟨(∫ x, ψ x ^ 2) + 1, by
      have : 0 ≤ ∫ x, ψ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith, by linarith⟩
  set ε := η / (36 * A * P) with hεdef
  have ε0 : 0 < ε := by positivity
  obtain ⟨δ₁, d1, hd1⟩ := trial_second_diff F2 Fc (e := (1, 0)) (by simp [Prod.norm_def]) ε0
  obtain ⟨δ₂, d2, hd2⟩ := trial_second_diff F2 Fc (e := (0, 1)) (by simp [Prod.norm_def]) ε0
  have ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 / 3 < h ^ 2 * ∑' y : Plane, F (h * y.1, h * y.2) ^ 2 ∧
        h ^ 2 * ∑' y : Plane, F (h * y.1, h * y.2) ^ 2 < 2) ∧
      (h ^ 2 * ∑' y : Plane, ρ (h * y.1, h * y.2) ^ 2 < η ^ 2 / (36 * A ^ 2) ∧
        h ^ 2 * ∑' y : Plane, ψ (h * y.1, h * y.2) ^ 2 < P) ∧
      (h ^ 2 * ∑' y : Plane, W (h * y.1, h * y.2) ^ 2 < 2 * (2 * τ₀ / gnConst + η) ∧
        kinetic h (fun x : Plane => ((h * F (h * x.1, h * x.2) : ℝ) : ℂ)) <
          2 * τ₀ + 2 * (2 * K ^ 2) + 1) ∧ h ≤ δ₁ ∧ h ≤ δ₂ := by
    have l : ∀ {d : ℝ}, 0 < d → ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ d := fun hd =>
      (eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds
    have h36 : η ^ 2 / (40 * A ^ 2) < η ^ 2 / (36 * A ^ 2) :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_right (by norm_num) (by positivity))
    have tF := trial_sample F1 Fc
    exact ((tF.eventually_const_lt (by linarith)).and (tF.eventually_lt_const (by linarith))).and
      ((((trial_sample ρ1 ρc).eventually_lt_const (Jρ.trans_lt h36)).and
        ((trial_sample ψ1 ψc).eventually_lt_const hP)).and
      ((((trial_sample W1 Wc).eventually_lt_const (by linarith)).and
        ((step_sample F1 Fc).2.1.eventually_lt_const (by linarith))).and ((l d1).and (l d2))))
  obtain ⟨δ₃, d3, hd3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨A, hA, min δ₃ (η / (9 * A)), lt_min d3 (by positivity), fun h τ hh hh1 hhδ hτ => ?_⟩
  obtain ⟨⟨eF, eF2⟩, ⟨eρ, eψ⟩, ⟨eW, eK⟩, h1, h2⟩ := hd3 ⟨hh, hhδ.trans (min_le_left _ _)⟩
  replace hτ := hτ.trans (min_le_right _ _)
  let p : Plane → ℝ × ℝ := fun y => (h * y.1, h * y.2)
  let G : Plane → ℂ := fun x => ((h * F (p x) : ℝ) : ℂ)
  suffices key : ∃ f, TrialData h τ (A * formLen h)
      (max 1 (max (3 * (2 * τ₀ + 2 * (2 * K ^ 2) + 1)) (c * M ^ 2))) (η / A)
      (2 * τ₀ / gnConst + η) f (fun y => W (p y)) from key.imp fun f hf => ⟨_, hf⟩
  have small : ∀ {a : ℕ} {y : Plane}, ‖p y‖ < a → planeDist y 0 ≤ a * formLen h :=
    fun hy => trial_radius hh hy
  have F0 : ∀ x, (A : ℝ) ≤ ‖x‖ → F x = 0 := fun x hx => by
    simp only [hF]
    rw [χout x hx, zero_mul]
  refine trial_normalize (G := G) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine eF.le.trans_eq ?_
    rw [mass, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp only [G]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (mul_pow h (F (p y)) 2).symm
  · intro y hy
    refine small (not_le.1 fun hc => hy ?_)
    simp only [G]
    rw [F0 _ hc, mul_zero, Complex.ofReal_zero]
  · intro y hy
    refine (small (a := 2 * A) (not_le.1 fun hc => hy ?_)).trans_eq (mul_assoc _ _ _)
    push_cast at hc
    simp only [W]
    rw [θout _ hc, zero_mul]
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left eK.le zero_le_three
  · refine fun y => ⟨(Wb _).1, ((Wb _).2.trans ?_).trans ((le_max_right _ _).trans
      (le_max_right _ _))⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gb _).1 (gb _).2 2) c0.le
  · -- the residual
    set H := (h ^ 2)⁻¹ with hH
    have Hh : H * h ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have H0 : 0 < H := by positivity
    let L : ℝ × ℝ → ℝ := fun x => pd (1, 0) (pd (1, 0) F) x + pd (0, 1) (pd (0, 1) F) x
    let d : Plane → ℝ := fun y => H * (F (p (y + (1, 0))) + F (p (y - (1, 0))) +
      F (p (y + (0, 1))) + F (p (y - (0, 1))) - 4 * F (p y)) - L (p y)
    have p1 : ∀ y, p (y + (1, 0)) = p y + h • (1, 0) ∧ p (y - (1, 0)) = p y - h • (1, 0) ∧
        p (y + (0, 1)) = p y + h • (0, 1) ∧ p (y - (0, 1)) = p y - h • (0, 1) := fun y => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [p, mul_add, mul_sub]
    have hd : ∀ y, |d y| ≤ 4 * ε := fun y => by
      have k1 := hd1 h hh h1 (p y)
      have k2 := hd2 h hh h2 (p y)
      have e : d y = H * ((F (p y + h • (1, 0)) + F (p y - h • (1, 0)) - 2 * F (p y) -
          h ^ 2 * pd (1, 0) (pd (1, 0) F) (p y)) + (F (p y + h • (0, 1)) + F (p y - h • (0, 1)) -
          2 * F (p y) - h ^ 2 * pd (0, 1) (pd (0, 1) F) (p y))) := by
        obtain ⟨q1, q2, q3, q4⟩ := p1 y
        simp only [d, L]
        rw [q1, q2, q3, q4]
        linear_combination (pd (1, 0) (pd (1, 0) F) (p y) + pd (0, 1) (pd (0, 1) F) (p y)) * Hh
      rw [e, abs_mul, abs_of_pos H0]
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 k2)) H0.le).trans
        (le_of_eq ?_)
      linear_combination 4 * ε * Hh
    have hdψ : ∀ y, d y ^ 2 ≤ 16 * ε ^ 2 * ψ (p y) ^ 2 := fun y => by
      by_cases hy : ‖p y‖ ≤ A + 1
      · rw [ψin _ (by linarith), one_pow, mul_one, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hd y) 2).trans_eq (by ring)
      · have hy := not_lt.1 fun h => hy h.le
        have z : d y = 0 := by
          have ho : IsOpen {x : ℝ × ℝ | (A : ℝ) < ‖x‖} := isOpen_lt continuous_const continuous_norm
          have f0 : ∀ x ∈ {x : ℝ × ℝ | (A : ℝ) < ‖x‖}, F x = 0 := fun x hx =>
            F0 x (show (A : ℝ) < ‖x‖ from hx).le
          have in0 : p y ∈ {x : ℝ × ℝ | (A : ℝ) < ‖x‖} := show (A : ℝ) < ‖p y‖ by linarith
          have l0 : ∀ e, pd e (pd e F) (p y) = 0 := fun e =>
            trial_pd_locally ho (trial_pd_locally ho f0 e) e _ in0
          have n : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 → F (p y + h • e) = 0 ∧ F (p y - h • e) = 0 := by
            intro e he
            have he' : ‖h • e‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg hh.le]
              exact (mul_le_of_le_one_left (norm_nonneg _) hh1).trans he
            constructor <;> apply F0
            · have := norm_sub_le (p y + h • e) (h • e)
              rw [add_sub_cancel_right] at this
              linarith
            · have := norm_add_le (p y - h • e) (h • e)
              rw [sub_add_cancel] at this
              linarith
          obtain ⟨q1, q2, q3, q4⟩ := p1 y
          have n1 := n (1, 0) (by simp [Prod.norm_def])
          have n2 := n (0, 1) (by simp [Prod.norm_def])
          simp only [d, L]
          rw [q1, q2, q3, q4, n1.1, n1.2, n2.1, n2.2, l0, l0, f0 _ in0]
          simp
        rw [z, zero_pow two_ne_zero]
        positivity
    have eR : ∀ y, ((H : ℝ) : ℂ) * (4 * G y -
        (G (y + (1, 0)) + G (y - (1, 0)) + G (y + (0, 1)) + G (y - (0, 1)))) +
          ((τ - W (p y) : ℝ) : ℂ) * G y =
        ((h * (ρ (p y) - d y + (τ - τ₀) * F (p y)) : ℝ) : ℂ) := fun y => by
      simp only [G]
      norm_cast
      simp only [d, L]
      linear_combination h * hρ (p y)
    have bd : ∀ y, ‖((H : ℝ) : ℂ) * (4 * G y -
        (G (y + (1, 0)) + G (y - (1, 0)) + G (y + (0, 1)) + G (y - (0, 1)))) +
          ((τ - W (p y) : ℝ) : ℂ) * G y‖ ^ 2 ≤
        3 * h ^ 2 * ρ (p y) ^ 2 + 3 * h ^ 2 * (16 * ε ^ 2) * ψ (p y) ^ 2 +
          3 * h ^ 2 * (τ - τ₀) ^ 2 * F (p y) ^ 2 := fun y => by
      rw [eR, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have k1 : (ρ (p y) - d y + (τ - τ₀) * F (p y)) ^ 2 ≤
          3 * (ρ (p y) ^ 2 + d y ^ 2 + (τ - τ₀) ^ 2 * F (p y) ^ 2) := by
        linarith [sq_nonneg (ρ (p y) + d y), sq_nonneg (ρ (p y) - (τ - τ₀) * F (p y)),
          sq_nonneg (d y + (τ - τ₀) * F (p y))]
      have k2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg h)
      have k3 := mul_le_mul_of_nonneg_left (hdψ y) (sq_nonneg h)
      linarith
    have s1 := (trial_summable ρc hh).mul_left (3 * h ^ 2)
    have s2 := (trial_summable ψc hh).mul_left (3 * h ^ 2 * (16 * ε ^ 2))
    have s3 := (trial_summable Fc hh).mul_left (3 * h ^ 2 * (τ - τ₀) ^ 2)
    have sR := (s1.add s2).add s3
    have t := (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) bd sR).tsum_le_tsum bd sR
    rw [(s1.add s2).tsum_add s3, s1.tsum_add s2, tsum_mul_left, tsum_mul_left, tsum_mul_left] at t
    have u1 : (τ - τ₀) ^ 2 * (h ^ 2 * ∑' y : Plane, F (h * y.1, h * y.2) ^ 2) ≤
        (η / (9 * A)) ^ 2 * 2 := by
      refine mul_le_mul ?_ eF2.le (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
        (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
    have u2 : ε ^ 2 * (h ^ 2 * ∑' y : Plane, ψ (h * y.1, h * y.2) ^ 2) ≤ (η / (36 * A)) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left eψ.le (sq_nonneg ε)).trans ?_
      have : ε ^ 2 * P = (η / (36 * A)) ^ 2 * P⁻¹ := by rw [hεdef]; field_simp
      rw [this]
      exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ P1)
    have q1 : (η / (9 * A)) ^ 2 = η ^ 2 / A ^ 2 / 81 := by field_simp; norm_num
    have q2 : (η / (36 * A)) ^ 2 = η ^ 2 / A ^ 2 / 1296 := by field_simp; norm_num
    have q3 : η ^ 2 / (36 * A ^ 2) = η ^ 2 / A ^ 2 / 36 := by field_simp
    have q0 : 0 < η ^ 2 / A ^ 2 := by positivity
    rw [q1] at u1
    rw [q2] at u2
    rw [q3] at eρ
    rw [div_pow]
    simp only [p] at t ⊢
    linarith
  · linarith

/-- The trial vector of §5.3 [ext:4.3]: the residual is smaller than any multiple of the inverse of
the scaled radius `A`, and the bound `B` does not depend on `A`. -/
theorem trial_exists {h₀ τ₀ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η → ∃ A : ℕ, 1 ≤ A ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h τ : ℝ, 0 < h → h ≤ 1 →
      |h - h₀| ≤ δ → |τ - τ₀| ≤ δ → ∃ (f : Plane → ℂ) (U : Plane → ℝ),
        TrialData h τ (A * formLen h) B (η / A) (meshRate h₀ τ₀ + η) f U := by
  rcases hh₀.eq_or_lt with h0 | h0
  · subst h0
    have e : meshRate 0 τ₀ = 2 * τ₀ / gnConst := ite_eq_left rfl
    obtain ⟨B, hB, H⟩ := trial_zero hτ₀
    refine ⟨B, hB, fun η hη => ?_⟩
    obtain ⟨A, hA, δ, hδ, H⟩ := H η hη
    refine ⟨A, hA, δ, hδ, fun h τ hh hh1 hd => ?_⟩
    rw [sub_zero, abs_of_pos hh] at hd
    rw [e]
    exact H h τ hh hh1 hd
  · exact trial_pos h0 hh₀' hτ₀

end AndersonEdge
