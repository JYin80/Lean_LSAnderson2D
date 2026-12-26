module

public import AndersonEdge.Exposure.PinTile
public import AndersonEdge.Packet.Main

/-!
# From the compact witness to a column relation

The pinned inequality on `D₀` and the column relation (47.3) [eq:P53], §47.2 [sub:incident-2], in
the fine and in the literal regime.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Incident

open Packet

/-! ### The pinned inequality -/

/-- Functions supported in `D₀` that vanish on a net of pins of scale `ρ`, `h ≤ ρ`:
`‖f‖₂ ≤ C ρ √(1 + log (ρ/h)) ‖∇_h f‖₂` (§47.2). -/
theorem pinned_poincare : ∃ C : ℝ, 0 < C ∧ ∀ (M d ρ : ℝ) (Q : Set (Site (coreSide M))), 1 ≤ M →
    0 < packH M d → packH M d ≤ ρ → IsPinNet M d ρ Q → ∀ f : Site (coreSide M) → ℝ,
    SuppIn (innerSq M d 0) f → (∀ x ∈ Q, f x = 0) →
    latMass (packH M d) f ≤ C * ρ ^ 2 * (1 + Real.log (ρ / packH M d)) * latGrad f := by
  classical
  obtain ⟨C, hC, H⟩ := box_pinned_poincare
  refine ⟨8 * C, by positivity, fun M d ρ Q _ hh hρ hnet f hf hQ => ?_⟩
  obtain ⟨B, a, m₁, m₂, hcov, hdis, hside⟩ := hnet
  set h := packH M d with hhdef
  have hρ0 : 0 < ρ := hh.trans_le hρ
  have hq : 1 ≤ ρ / h := (one_le_div hh).2 hρ
  have hl0 : 0 ≤ Real.log (ρ / h) := Real.log_nonneg hq
  set F : Site (coreSide M) → ℝ := fun x =>
    (f (x + (1, 0)) - f x) ^ 2 + (f (x + (0, 1)) - f x) ^ 2 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by simp only [hF]; positivity
  have hdis' : (↑(Finset.univ : Finset (Fin B)) : Set (Fin B)).PairwiseDisjoint
      fun i => latBox (a i) (m₁ i) (m₂ i) := fun i _ j _ hij => hdis i j hij
  have hbox : ∀ i, h ^ 2 * ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), f x ^ 2 ≤
      8 * C * ρ ^ 2 * (1 + Real.log (ρ / h)) * ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), F x := by
    intro i
    obtain ⟨n1, n2, b1, b2, b3, b4, p, hp, hpQ⟩ := hside i
    have pos : ∀ m : ℕ, ρ / 4 ≤ h * m → 1 ≤ m := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero] at hm
        linarith
      · exact h0
    have cmp : ∀ m m' : ℕ, h * m ≤ 2 * ρ → ρ / 4 ≤ h * m' → m ≤ 8 * m' := by
      intro m m' h1 h2
      have h3 : h * (m : ℝ) ≤ h * (8 * m') := by linarith
      exact_mod_cast le_of_mul_le_mul_left h3 hh
    have h1 := H (coreSide M) (a i) (m₁ i) (m₂ i) (pos _ b1) (pos _ b3) n1 n2 (cmp _ _ b2 b3)
      (cmp _ _ b4 b1) f ⟨p, hp, hQ p hpQ⟩
    have hm1 : (0 : ℝ) < m₁ i := by exact_mod_cast pos _ b1
    have h2 : Real.log (m₁ i) ≤ 1 + Real.log (ρ / h) := by
      have e : (m₁ i : ℝ) ≤ 2 * (ρ / h) := by
        rw [mul_div_assoc', le_div_iff₀ hh]
        linarith
      have e1 := Real.log_le_log hm1 e
      rw [Real.log_mul two_ne_zero (by positivity)] at e1
      have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h3 : gradOn (latBox (a i) (m₁ i) (m₂ i)) f ≤ ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), F x := by
      refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;> split_ifs
      exacts [le_rfl, sq_nonneg _, le_rfl, sq_nonneg _]
    have h4 : 0 ≤ ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), F x := Finset.sum_nonneg fun x _ => hF0 x
    have h5 : (h * m₁ i) * (h * m₂ i) ≤ (2 * ρ) * (2 * ρ) :=
      mul_le_mul b2 b4 (by positivity) (by positivity)
    have h6 : 0 ≤ Real.log (m₁ i) := Real.log_natCast_nonneg _
    have h7 : 0 ≤ gradOn (latBox (a i) (m₁ i) (m₂ i)) f := by
      refine Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_ <;> split_ifs
      exacts [sq_nonneg _, le_rfl, sq_nonneg _, le_rfl]
    calc h ^ 2 * ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), f x ^ 2
        ≤ h ^ 2 * (C * (m₁ i * m₂ i) * (1 + Real.log (m₁ i)) *
            gradOn (latBox (a i) (m₁ i) (m₂ i)) f) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = C * ((h * m₁ i) * (h * m₂ i)) * (1 + Real.log (m₁ i)) *
            gradOn (latBox (a i) (m₁ i) (m₂ i)) f := by ring
      _ ≤ C * ((2 * ρ) * (2 * ρ)) * (1 + (1 + Real.log (ρ / h))) *
            ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), F x := by gcongr
      _ ≤ C * ((2 * ρ) * (2 * ρ)) * (2 * (1 + Real.log (ρ / h))) *
            ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), F x := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) h4
          linarith
      _ = _ := by ring
  have hsum : ∑ x, f x ^ 2 = ∑ i, ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), f x ^ 2 := by
    rw [← Finset.sum_biUnion hdis']
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [hf x fun h0 => hx ?_, zero_pow two_ne_zero]
    obtain ⟨i, hi⟩ := (hcov x).1 h0
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
  have hgrad : ∑ i, ∑ x ∈ latBox (a i) (m₁ i) (m₂ i), F x ≤ latGrad f := by
    rw [← Finset.sum_biUnion hdis']
    exact Finset.sum_le_univ_sum_of_nonneg hF0
  rw [latMass, hsum, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hbox i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hgrad (by positivity)

/-! ### The form of the packet operator -/

section Form

variable {N : ℕ} [NeZero N]

private lemma column_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma column_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma column_h1_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latH1 h f :=
  add_nonneg (column_mass_nonneg h f) (column_grad_nonneg f)

private lemma column_shift (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

private lemma column_shift' (F : Site N → ℝ) (v : Site N) : ∑ x, F (x - v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.subRight v) F

omit [NeZero N] in
/-- The operator is linear. -/
private lemma column_lin (M d r s : ℝ) (X f g : Site N → ℝ) (x : Site N) :
    packOp M d X (fun y => r * f y + s * g y) x =
      r * packOp M d X f x + s * packOp M d X g x := by
  unfold packOp latLap
  ring

/-- The form by the bonds and the diagonal. -/
private lemma column_form {M d : ℝ} (hh : packH M d ≠ 0) (X f g : Site N → ℝ) :
    latPair (packH M d) f (packOp M d X g) =
      (∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
        (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))) -
      packH M d ^ 2 * ∑ x, (d / packH M d ^ 2 +
        X x / (packH M d * Real.sqrt (edgeU M (4 - d)))) * (f x * g x) := by
  rw [← latPair_latLap hh, latPair, latPair, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold packOp
  ring

/-- One bond under a weight: `cosh t - 1 ≤ t²` for `|t| ≤ 1`. -/
private lemma column_bond {p q s t τ : ℝ} (hst : |s - t| ≤ τ) (hτ : τ ≤ 1) :
    (Real.exp s * p - Real.exp t * q) ^ 2 -
        τ ^ 2 * ((Real.exp s * p) ^ 2 + (Real.exp t * q) ^ 2) ≤
      (Real.exp (2 * s) * p - Real.exp (2 * t) * q) * (p - q) := by
  have e1 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add, two_mul]
  have e2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add, two_mul]
  have e3 : Real.exp s * Real.exp t * (2 * Real.cosh (s - t)) =
      Real.exp s * Real.exp s + Real.exp t * Real.exp t := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, neg_sub, mul_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have h0 : 1 ≤ Real.cosh (s - t) := Real.one_le_cosh _
  have h1 : Real.cosh (s - t) - 1 ≤ τ ^ 2 := by
    have h2 : (s - t) ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hst 2
    have h3 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hst.trans hτ))
    have h4 := (le_abs_self _).trans
      (Real.abs_exp_sub_one_sub_id_le ((abs_neg (s - t)).trans_le (hst.trans hτ)))
    rw [neg_sq] at h4
    rw [Real.cosh_eq]
    linarith
  set P := Real.exp s * p with hP
  set R := Real.exp t * q with hR
  set c := Real.cosh (s - t) - 1 with hc
  have key : (Real.exp (2 * s) * p - Real.exp (2 * t) * q) * (p - q) =
      (P - R) ^ 2 - 2 * c * (P * R) := by
    rw [e1, e2, hP, hR, hc]
    linear_combination (p * q) * e3
  rw [key]
  have h6 : 2 * (P * R) ≤ P ^ 2 + R ^ 2 := by nlinarith [sq_nonneg (P - R)]
  have h7 : c * (2 * (P * R)) ≤ c * (P ^ 2 + R ^ 2) := mul_le_mul_of_nonneg_left h6 (by linarith)
  have h8 : c * (P ^ 2 + R ^ 2) ≤ τ ^ 2 * (P ^ 2 + R ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

/-- The form tested with `e^{2φ} χ`, against the form of `e^φ χ`, for a weight whose change along
each bond is at most `τ ≤ 1`. -/
private lemma column_weight {M d τ : ℝ} (hh : packH M d ≠ 0) (X φ χ : Site N → ℝ) (hτ : τ ≤ 1)
    (h1 : ∀ x, |φ (x + (1, 0)) - φ x| ≤ τ) (h2 : ∀ x, |φ (x + (0, 1)) - φ x| ≤ τ) :
    latPair (packH M d) (fun x => Real.exp (φ x) * χ x)
        (packOp M d X fun x => Real.exp (φ x) * χ x) -
        4 * τ ^ 2 * ∑ x, (Real.exp (φ x) * χ x) ^ 2 ≤
      latPair (packH M d) (fun x => Real.exp (2 * φ x) * χ x) (packOp M d X χ) := by
  rw [column_form hh, column_form hh]
  have hd : ∀ x, Real.exp (2 * φ x) * χ x * χ x =
      Real.exp (φ x) * χ x * (Real.exp (φ x) * χ x) := fun x => by
    rw [two_mul, Real.exp_add]
    ring
  simp only [hd]
  have hs1 := column_shift (fun x => (Real.exp (φ x) * χ x) ^ 2) (1, 0)
  have hs2 := column_shift (fun x => (Real.exp (φ x) * χ x) ^ 2) (0, 1)
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    add_le_add (column_bond (p := χ (x + (1, 0))) (q := χ x) (h1 x) hτ)
      (column_bond (p := χ (x + (0, 1))) (q := χ x) (h2 x) hτ)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2] at h3
  simp only [Finset.sum_add_distrib, ← sq]
  linarith

/-- A solution of `𝒜 χ = F` on `S` that vanishes outside `S`, if the form is definite there. -/
private lemma column_solve (M d : ℝ) (X : Site N → ℝ) (S : Set (Site N))
    (hS : ∀ f, SuppIn S f → latPair (packH M d) f (packOp M d X f) = 0 → f = 0) (F : Site N → ℝ) :
    ∃ χ, SuppIn S χ ∧ ∀ x ∈ S, packOp M d X χ x = F x := by
  classical
  let T : (Site N → ℝ) →ₗ[ℝ] (Site N → ℝ) :=
    { toFun := fun f x => if x ∈ S then packOp M d X f x else f x
      map_add' := fun f g => by
        ext x
        have h : packOp M d X (f + g) x = packOp M d X f x + packOp M d X g x := by
          have h0 := column_lin M d 1 1 X f g x
          simp only [one_mul] at h0
          exact h0
        by_cases hx : x ∈ S
        · simpa only [Pi.add_apply, ite_eq_left hx] using h
        · simp only [Pi.add_apply, ite_eq_right hx]
      map_smul' := fun r f => by
        ext x
        have h : packOp M d X (r • f) x = r * packOp M d X f x := by
          have h0 := column_lin M d r 0 X f f x
          simp only [zero_mul, add_zero] at h0
          exact h0
        by_cases hx : x ∈ S
        · simpa only [Pi.smul_apply, smul_eq_mul, ite_eq_left hx, RingHom.id_apply] using h
        · simp only [Pi.smul_apply, smul_eq_mul, ite_eq_right hx, RingHom.id_apply] }
  have hT : ∀ f x, T f x = if x ∈ S then packOp M d X f x else f x := fun _ _ => rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf => ?_
    have h0 : ∀ x, (if x ∈ S then packOp M d X f x else f x) = 0 := fun x => by
      rw [← hT, hf, Pi.zero_apply]
    have h1 : SuppIn S f := fun x hx => by simpa only [ite_eq_right hx] using h0 x
    refine hS f h1 ?_
    rw [latPair, Finset.sum_eq_zero, mul_zero]
    intro x _
    by_cases hx : x ∈ S
    · have h2 := h0 x
      rw [ite_eq_left hx] at h2
      rw [h2, mul_zero]
    · rw [h1 x hx, zero_mul]
  obtain ⟨χ, hχ⟩ := LinearMap.injective_iff_surjective.1 hinj fun x => if x ∈ S then F x else 0
  have h0 : ∀ x, (if x ∈ S then packOp M d X χ x else χ x) = if x ∈ S then F x else 0 := fun x => by
    rw [← hT, hχ]
  refine ⟨χ, fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [ite_eq_right hx] using h0 x
  · simpa only [ite_eq_left hx] using h0 x

/-- The solution on the pinned space and its weighted mass. The form is coercive there by the pinned
inequality with constant `K`, and the weight vanishes where the residual does not. -/
private lemma column_core {M d b K κ ε : ℝ} (hh : 0 < packH M d) {X ψ φ : Site N → ℝ}
    {S : Set (Site N)} (hSD : S ⊆ innerSq M d 0) (hform : FormOK (1 / 2) b M d X)
    (hP : ∀ f, SuppIn S f → latMass (packH M d) f ≤ K * latGrad f) (hK : K ≤ 1)
    (hb : 0 ≤ b) (hbK : b * K ≤ 1 / 8) (hκK : 4 * κ ^ 2 * K ≤ 1 / 8) (hκ : packH M d * κ ≤ 1)
    (hε : 0 ≤ ε) (hdual : DualLe (packH M d) (innerSq M d 0) (packOp M d X ψ) ε)
    (hφ : ∀ x, packOp M d X ψ x ≠ 0 → φ x = 0)
    (h1 : ∀ x, |φ (x + (1, 0)) - φ x| ≤ packH M d * κ)
    (h2 : ∀ x, |φ (x + (0, 1)) - φ x| ≤ packH M d * κ) :
    ∃ χ, SuppIn S χ ∧ (∀ x ∈ S, packOp M d X χ x = packOp M d X ψ x) ∧
      latH1 (packH M d) χ ≤ (8 * ε) ^ 2 ∧
      latMass (packH M d) (fun x => Real.exp (φ x) * χ x) ≤ 32 * ε ^ 2 := by
  set h := packH M d with hhdef
  have hsup : ∀ f, SuppIn S f → SuppIn (innerSq M d 0) f := fun f hf x hx =>
    hf x fun h0 => hx (hSD h0)
  have hco : ∀ f, SuppIn S f → 3 / 8 * latGrad f ≤ latPair h f (packOp M d X f) := by
    intro f hf
    have a1 := (hform f f (hsup f hf) (hsup f hf)).1
    have a2 := mul_le_mul_of_nonneg_left (hP f hf) hb
    have a3 := mul_le_mul_of_nonneg_right hbK (column_grad_nonneg f)
    linarith
  obtain ⟨χ, hχ, hsol⟩ := column_solve M d X S (fun f hf h0 => by
    have a1 := hco f hf
    rw [← hhdef] at h0
    have a2 := column_grad_nonneg f
    have a3 := hP f hf
    have a4 : latGrad f = 0 := by linarith
    rw [a4, mul_zero, latMass] at a3
    have a5 : ∑ x, f x ^ 2 = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact le_of_mul_le_mul_left (by rwa [mul_zero]) (pow_pos hh 2)
    ext x
    have a6 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 a5 x (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.1 a6) (packOp M d X ψ)
  have hpair : ∀ v, SuppIn S v → latPair h v (packOp M d X χ) = latPair h v (packOp M d X ψ) := by
    intro v hv
    rw [latPair, latPair]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · rw [hsol x hx]
    · rw [hv x hx, zero_mul, zero_mul]
  have hR := (le_abs_self _).trans (hdual χ (hsup χ hχ))
  set t := Real.sqrt (latH1 h χ) with ht
  have ht2 : t ^ 2 = latH1 h χ := Real.sq_sqrt (column_h1_nonneg h χ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hKG : ∀ f, SuppIn S f → latMass h f ≤ latGrad f := fun f hf => (hP f hf).trans
    ((mul_le_mul_of_nonneg_right hK (column_grad_nonneg f)).trans_eq (one_mul _))
  have ht8 : t ≤ 8 * ε := by
    have a1 := hco χ hχ
    rw [hpair χ hχ] at a1
    have a2 : t ^ 2 ≤ 2 * latGrad χ := by
      rw [ht2, latH1]
      linarith [hKG χ hχ]
    have a3 : t * t ≤ 8 * ε * t := by
      have := mul_nonneg hε ht0
      nlinarith
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right a3 h0
  refine ⟨χ, hχ, hsol, ht2 ▸ pow_le_pow_left₀ ht0 ht8 2, ?_⟩
  set g : Site N → ℝ := fun x => Real.exp (φ x) * χ x with hg
  have hgS : SuppIn S g := fun x hx => by simp only [hg, hχ x hx, mul_zero]
  have hwS : SuppIn S fun x => Real.exp (2 * φ x) * χ x := fun x hx => by
    simp only [hχ x hx, mul_zero]
  have b1 := column_weight hh.ne' X φ χ hκ h1 h2
  rw [← hhdef, hpair _ hwS, ← hg] at b1
  have b2 : latPair h (fun x => Real.exp (2 * φ x) * χ x) (packOp M d X ψ) =
      latPair h χ (packOp M d X ψ) := by
    rw [latPair, latPair]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : packOp M d X ψ x = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [hφ x hx, mul_zero, Real.exp_zero, one_mul]
  rw [b2] at b1
  have b3 := hco g hgS
  have b4 : 4 * (h * κ) ^ 2 * ∑ x, g x ^ 2 = 4 * κ ^ 2 * latMass h g := by
    rw [latMass]
    ring
  have b5 := mul_le_mul_of_nonneg_left (hP g hgS) (show 0 ≤ 4 * κ ^ 2 by positivity)
  have b6 := mul_le_mul_of_nonneg_right hκK (column_grad_nonneg g)
  have b7 := mul_le_mul_of_nonneg_left ht8 hε
  have b8 := hKG g hgS
  change latPair h g (packOp M d X g) - 4 * (h * κ) ^ 2 * ∑ x, g x ^ 2 ≤ _ at b1
  rw [b4] at b1
  linarith

/-! ### One site and its neighbours -/

/-- The `H¹` norm of the indicator of a site. -/
private lemma column_single {h : ℝ} (hh1 : h ^ 2 ≤ 1) (x : Site N) :
    Real.sqrt (latH1 h (Pi.single x 1 : Site N → ℝ)) ≤ 3 := by
  classical
  have h1 : ∑ y, (Pi.single x 1 : Site N → ℝ) y ^ 2 = 1 := by
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_pow two_ne_zero])
      (fun h0 => absurd (Finset.mem_univ _) h0), Pi.single_eq_same, one_pow]
  have h2 : latGrad (Pi.single x 1 : Site N → ℝ) ≤ 8 := by
    set f : Site N → ℝ := Pi.single x 1 with hf
    have e1 := column_shift (fun y => f y ^ 2) (1, 0)
    have e2 := column_shift (fun y => f y ^ 2) (0, 1)
    have h3 : latGrad f ≤ ∑ y, ((2 * f (y + (1, 0)) ^ 2 + 2 * f y ^ 2) +
        (2 * f (y + (0, 1)) ^ 2 + 2 * f y ^ 2)) := by
      refine Finset.sum_le_sum fun y _ => add_le_add ?_ ?_
      · nlinarith [sq_nonneg (f (y + (1, 0)) + f y)]
      · nlinarith [sq_nonneg (f (y + (0, 1)) + f y)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2, h1] at h3
    linarith
  rw [Real.sqrt_le_left (by norm_num), latH1, latMass, h1]
  linarith

/-- The value at a site as a pairing. -/
private lemma column_pair_single (h : ℝ) (F : Site N → ℝ) (x : Site N) :
    latPair h (Pi.single x 1) F = h ^ 2 * F x := by
  classical
  rw [latPair, Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_mul])
    (fun h0 => absurd (Finset.mem_univ _) h0), Pi.single_eq_same, one_mul]

omit [NeZero N] in
private lemma column_single_supp {D : Set (Site N)} {x : Site N} (hx : x ∈ D) :
    SuppIn D (Pi.single x 1) := fun y hy => by
  classical
  exact Pi.single_eq_of_ne (fun h0 : y = x => hy (h0.symm ▸ hx)) 1

omit [NeZero N] in
/-- The operator at a zero of the function. -/
private lemma column_off {M d : ℝ} (hh : packH M d ≠ 0) (X f : Site N → ℝ) {x : Site N}
    (hx : f x = 0) : -(packH M d ^ 2 * packOp M d X f x) =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  unfold packOp latLap
  rw [hx]
  field_simp
  ring

/-- A step changes the absolute value of the centred coordinate by at most one. -/
private lemma column_abs_step (n : ZMod N) :
    |(|((n + 1).valMinAbs : ℝ)| - |(n.valMinAbs : ℝ)|)| ≤ 1 := by
  have h1 : ((1 : ZMod N).valMinAbs).natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    refine (min_le_left _ _).trans ?_
    have := ZMod.val_natCast N 1
    rw [Nat.cast_one] at this
    rw [this]
    exact Nat.mod_le _ _
  have h2 := ZMod.natAbs_valMinAbs_add_le n 1
  have h3 := ZMod.natAbs_valMinAbs_add_le (n + 1) (-1)
  rw [add_neg_cancel_right] at h3
  have h4 : ((-1 : ZMod N).valMinAbs).natAbs ≤ 1 := by
    rw [ZMod.natAbs_valMinAbs_neg]
    exact h1
  have h5 : |(|(n + 1).valMinAbs| - |n.valMinAbs|)| ≤ 1 := by
    rw [abs_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    omega
  exact_mod_cast h5

omit [NeZero N] in
private lemma column_max {a b a' : ℝ} (h : |a' - a| ≤ 1) : |max a' b - max a b| ≤ 1 :=
  (abs_max_sub_max_le_abs a' a b).trans h

/-- The larger of the two centred coordinates changes along a bond by at most one. -/
private lemma column_rad_step (x : Site N) :
    |(max |((cen (x + (1, 0))).1 : ℝ)| |((cen (x + (1, 0))).2 : ℝ)| -
        max |((cen x).1 : ℝ)| |((cen x).2 : ℝ)|)| ≤ 1 ∧
      |(max |((cen (x + (0, 1))).1 : ℝ)| |((cen (x + (0, 1))).2 : ℝ)| -
        max |((cen x).1 : ℝ)| |((cen x).2 : ℝ)|)| ≤ 1 := by
  have e1 : x + (1, 0) = (x.1 + 1, x.2) := Prod.ext rfl (add_zero _)
  have e2 : x + (0, 1) = (x.1, x.2 + 1) := Prod.ext (add_zero _) rfl
  rw [e1, e2]
  refine ⟨column_max (column_abs_step x.1), ?_⟩
  rw [max_comm, max_comm |((cen x).1 : ℝ)|]
  exact column_max (column_abs_step x.2)

/-- The larger of the two centred coordinates at the four neighbours. -/
private lemma column_rad (x : Site N) :
    let ν : Site N → ℝ := fun y => max |((cen y).1 : ℝ)| |((cen y).2 : ℝ)|
    |ν (x + (1, 0)) - ν x| ≤ 1 ∧ |ν (x - (1, 0)) - ν x| ≤ 1 ∧
      |ν (x + (0, 1)) - ν x| ≤ 1 ∧ |ν (x - (0, 1)) - ν x| ≤ 1 := by
  intro ν
  have a := column_rad_step x
  have b := (column_rad_step (x - (1, 0))).1
  have c := (column_rad_step (x - (0, 1))).2
  rw [sub_add_cancel, abs_sub_comm] at b c
  exact ⟨a.1, b, a.2, c⟩

omit [NeZero N] in
/-- Neighbours have distance at most one. -/
private lemma column_dist (x : Site N) : torusDist x (x + (1, 0)) ≤ 1 ∧
    torusDist x (x - (1, 0)) ≤ 1 ∧ torusDist x (x + (0, 1)) ≤ 1 ∧ torusDist x (x - (0, 1)) ≤ 1 := by
  have h1 : (1 : ZMod N).val ≤ 1 := by
    have := ZMod.val_natCast N 1
    rw [Nat.cast_one] at this
    rw [this]
    exact Nat.mod_le _ _
  have a : ∀ n : ZMod N, cyclicDist n (n + 1) ≤ 1 := fun n =>
    (min_le_right _ _).trans (by rwa [add_sub_cancel_left])
  have b : ∀ n : ZMod N, cyclicDist n (n - 1) ≤ 1 := fun n =>
    (min_le_left _ _).trans (by rwa [sub_sub_cancel])
  have c : ∀ n : ZMod N, cyclicDist n n ≤ 1 := fun n =>
    (min_le_left _ _).trans (by rw [sub_self, ZMod.val_zero]; exact zero_le_one)
  refine ⟨max_le (a _) ?_, max_le (b _) ?_, max_le ?_ (a _), max_le ?_ (b _)⟩
  · simpa only [Prod.snd_add, add_zero] using c x.2
  · simpa only [Prod.snd_sub, sub_zero] using c x.2
  · simpa only [Prod.fst_add, add_zero] using c x.1
  · simpa only [Prod.fst_sub, sub_zero] using c x.1

omit [NeZero N] in
/-- The squares by the larger of the two centred coordinates. -/
private lemma column_mem {M d r : ℝ} (hh : 0 < packH M d) (x : Site N) :
    x ∈ (innerSq M d r : Set (Site N)) ↔
      packH M d * max |((cen x).1 : ℝ)| |((cen x).2 : ℝ)| ≤
        4 * Real.sqrt (edgeU M (4 - d)) - r := by
  rw [mul_max_of_nonneg _ _ hh.le, max_le_iff]
  exact Iff.rfl

/-- The residual of a function lives on its support and the neighbours. -/
private lemma column_near {M d r : ℝ} (hh : 0 < packH M d) {X f : Site N → ℝ}
    (hf : SuppIn (innerSq M d r) f) {x : Site N} (hx : packOp M d X f x ≠ 0) :
    x ∈ (innerSq M d (r - packH M d) : Set (Site N)) := by
  by_contra hcon
  rw [column_mem hh, not_le] at hcon
  set ν : Site N → ℝ := fun y => max |((cen y).1 : ℝ)| |((cen y).2 : ℝ)| with hν
  have hz : ∀ y, |ν y - ν x| ≤ 1 → f y = 0 := by
    intro y hy
    refine hf y fun h0 => ?_
    rw [column_mem hh] at h0
    change packH M d * ν y ≤ _ at h0
    change _ < packH M d * ν x at hcon
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hy).1 hh.le
    linarith
  obtain ⟨a, b, a', c⟩ := column_rad x
  have h0 := hz x (by rw [sub_self, abs_zero]; exact zero_le_one)
  have h1 := column_off hh.ne' X f h0
  rw [hz _ a, hz _ b, hz _ a', hz _ c] at h1
  have h2 : packH M d ^ 2 * packOp M d X f x = 0 := by linarith
  exact hx ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hh.ne'))

end Form

/-! ### The column relation -/

/-- The scales of §45.1: the mesh, the side and the logarithm of the mesh. -/
private lemma column_scale {M d : ℝ} (hM : 1 ≤ M) (hu : 1 ≤ edgeU M (4 - d)) :
    0 < packH M d ∧ 1 ≤ packH M d * coreSide M ∧
      Real.log (1 / packH M d) ≤ Real.log M / 2 := by
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < edgeU M (4 - d) := by linarith
  have hh : 0 < packH M d := Real.sqrt_pos.2 (div_pos hu0 hM0)
  have hs : packH M d * Real.sqrt M = Real.sqrt (edgeU M (4 - d)) := by
    rw [packH, ← Real.sqrt_mul (div_nonneg hu0.le hM0.le), div_mul_cancel₀ _ hM0.ne']
  refine ⟨hh, ?_, ?_⟩
  · have h1 : Real.sqrt M ≤ coreSide M := by
      have h2 := Nat.le_ceil (8 * Real.sqrt M)
      have h3 := Real.sqrt_nonneg M
      unfold coreSide
      push_cast
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [hs] at h4
    exact (Real.one_le_sqrt.2 hu).trans h4
  · rw [one_div, Real.log_inv, packH, Real.log_sqrt (div_nonneg hu0.le hM0.le),
      Real.log_div hu0.ne' hM0.ne']
    linarith [Real.log_nonneg hu]

/-- The value of the operator at a site of `D₀` by the norm of the residual in the dual of `H¹`. -/
private lemma column_point {N : ℕ} [NeZero N] {M d t : ℝ} (hh1 : packH M d ^ 2 ≤ 1) (ht : 0 ≤ t)
    {F : Site N → ℝ} (hF : DualLe (packH M d) (innerSq M d 0) F t) {x : Site N}
    (hx : x ∈ (innerSq M d 0 : Set (Site N))) : |packH M d ^ 2 * F x| ≤ 3 * t := by
  have h1 := hF _ (column_single_supp hx)
  rw [column_pair_single] at h1
  linarith [mul_le_mul_of_nonneg_left (column_single hh1 x) ht]

/-- The residual outside `D₀` of a function supported in `D₀`, by its values next to the
boundary. -/
private lemma column_outer {N : ℕ} [NeZero N] {M d : ℝ} (hh : 0 < packH M d) (X : Site N → ℝ)
    {w F : Site N → ℝ} (hw : SuppIn (innerSq M d 0) w) (hF : ∀ y, 0 ≤ F y)
    (hwF : ∀ x ∉ (innerSq M d 0 : Set (Site N)), ∀ y,
      |(max |((cen y).1 : ℝ)| |((cen y).2 : ℝ)| - max |((cen x).1 : ℝ)| |((cen x).2 : ℝ)|)| ≤ 1 →
        w y ^ 2 ≤ F y) [DecidablePred (· ∈ (innerSq M d 0 : Set (Site N)))] :
    ∑ x, (if x ∈ (innerSq M d 0 : Set (Site N)) then 0
      else -(packH M d ^ 2 * packOp M d X w x)) ^ 2 ≤ 16 * ∑ y, F y := by
  have h1 : ∀ x, (if x ∈ (innerSq M d 0 : Set (Site N)) then 0
      else -(packH M d ^ 2 * packOp M d X w x)) ^ 2 ≤
        4 * (F (x + (1, 0)) + F (x - (1, 0)) + F (x + (0, 1)) + F (x - (0, 1))) := by
    intro x
    by_cases hx : x ∈ (innerSq M d 0 : Set (Site N))
    · rw [ite_eq_left hx, zero_pow two_ne_zero]
      linarith [hF (x + (1, 0)), hF (x - (1, 0)), hF (x + (0, 1)), hF (x - (0, 1))]
    · rw [ite_eq_right hx, column_off hh.ne' X w (hw x hx)]
      obtain ⟨a1, a2, a3, a4⟩ := column_rad x
      have b1 := hwF x hx _ a1
      have b2 := hwF x hx _ a2
      have b3 := hwF x hx _ a3
      have b4 := hwF x hx _ a4
      have key : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
        intro a b c d
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
          sq_nonneg (b - d), sq_nonneg (c - d)]
      refine (key _ _ _ _).trans ?_
      linarith
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [column_shift F, column_shift F, column_shift' F, column_shift' F]
  ring

/-- (47.3) [eq:P53] in the fine regime, for `|d| ≤ d₀` and `log M ≤ Λ u`. From the form bounds and a
dual witness with residual `ε` one gets a function `w₀` with `w₀(o) = 1` and `(H - E) w₀ = c + e`,
where `c` is supported on the pins of `D₀` and `e` on the neighbours of `D₀`, with the weight
`e^{-c₀ u^{19.5}}`. The left side is `-h² 𝒜_X w₀`. -/
theorem column_fine (Λ : ℝ) (hΛ : 0 < Λ) : ∃ d₀ c₀ : ℝ, 0 < d₀ ∧ 0 < c₀ ∧ ∀ Cn : ℝ,
    ∃ C' u₀ : ℝ, 0 < C' ∧ ∀ M d ε : ℝ, 1 ≤ M → |d| ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    let u := edgeU M (4 - d)
    Real.log M ≤ Λ * u → 0 < ε → ε ≤ u ^ (-C') →
      ∀ Q : Finset (Site (coreSide M)), (Q.card : ℝ) ≤ u ^ Cn → 0 ∉ Q →
      packH M d ≤ u ^ (-20 : ℝ) → IsPinNet M d (u ^ (-20 : ℝ)) {z | z ∈ Q} →
    ∀ X ψ : Site (coreSide M) → ℝ, FormOK (1 / 2) (u ^ 6) M d X → IsDualWitness ε M d X ψ →
    ∃ w₀ c e : Site (coreSide M) → ℝ, w₀ 0 = 1 ∧ SuppIn (innerSq M d 0) w₀ ∧
      (∀ x, |w₀ x| ≤ u ^ C') ∧ (∀ x, -(packH M d ^ 2 * packOp M d X w₀ x) = c x + e x) ∧
      (∀ x ∉ Q, c x = 0) ∧ ∑ x, |c x| ≤ u ^ C' * ε ∧
      (∀ x ∈ (innerSq M d 0 : Set (Site (coreSide M))), e x = 0) ∧
      (∀ x, e x ≠ 0 → ∃ y ∈ (innerSq M d 0 : Set (Site (coreSide M))), torusDist x y ≤ 1) ∧
      Real.sqrt (∑ x, e x ^ 2) ≤
        C' * (packH M d)⁻¹ * Real.exp (-(c₀ * u ^ (19.5 : ℝ))) * ε := by
  classical
  obtain ⟨Cp, hCp, HP⟩ := pinned_poincare
  obtain ⟨Cs, hCs, HS⟩ := lat_sup_le
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + Λ / 2 := ⟨_, rfl⟩
  have hl0 : 0 < l := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Cp * l := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ mul_pos hCp hl0
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 1 / (128 * L + 2) := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  have hcL : c₀ * (128 * L + 2) = 1 := by rw [hc₀]; field_simp
  have hc1 : c₀ ≤ 1 / 2 := by linarith [mul_pos hc0 hL0]
  have hcL2 : 128 * (c₀ ^ 2 * L) ≤ 1 := by
    have h1 : c₀ * (128 * L) ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith [show c₀ * (c₀ * (128 * L)) = 128 * (c₀ ^ 2 * L) by ring]
  refine ⟨1, c₀, one_pos, hc0, fun Cn => ⟨max 64 (Cn + 7),
    max 54 (max (8 * L) (256 * (Cs * l))), by positivity, ?_⟩⟩
  intro M d ε hM _ hu u hlog hε hεu Q hQ _ hhρ hnet X ψ hform ⟨hψ, hψ0, hψ1, hdual⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = max 64 (Cn + 7) := ⟨_, rfl⟩
  rw [← hC'] at hεu ⊢
  have hC1 : 64 ≤ C' := hC' ▸ le_max_left _ _
  have hC2 : Cn + 7 ≤ C' := hC' ▸ le_max_right _ _
  have hu54 : 54 ≤ u := (le_max_left _ _).trans hu
  have huL : 8 * L ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huC : 256 * (Cs * l) ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨hh, hN, hhlog⟩ := column_scale (d := d) hM hu1
  set h := packH M d with hhdef
  -- The powers of `u`.
  set ρ := u ^ (-20 : ℝ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hu0 _
  have hρe : ρ * u ^ 20 = 1 := by
    rw [hρ, ← Real.rpow_natCast u 20, ← Real.rpow_add hu0]
    norm_num
  have hρu : ρ * u ≤ 1 := by
    rw [← hρe]
    refine mul_le_mul_of_nonneg_left ?_ hρ0.le
    simpa only [pow_one] using pow_le_pow_right₀ hu1 (show 1 ≤ 20 by norm_num)
  have hρ1 : ρ ≤ 1 / 54 := by
    rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hu54 hρ0.le).trans hρu
  have hρ8 : u ^ 8 * ρ ^ 2 ≤ 1 := by
    have h1 : u ^ 40 * ρ ^ 2 = 1 := by
      rw [show u ^ 40 * ρ ^ 2 = (ρ * u ^ 20) ^ 2 by ring, hρe, one_pow]
    rw [← h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg _)
  have hh1 : h ≤ 1 / 4 := hhρ.trans (hρ1.trans (by norm_num))
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le (by linarith)
  set v := u ^ (19.5 : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hu0 _
  have hv2 : v ^ 2 = u ^ 39 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast]
    norm_num
  have hv1 : v ≤ u ^ 20 := by
    rw [hv, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hloglu : 1 + Real.log (1 / h) ≤ l * u := by
    rw [hl]
    nlinarith
  -- The constants of the coercive form.
  set K := L * u * ρ ^ 2 with hKdef
  have hK0 : 0 < K := by positivity
  have hbK : u ^ 6 * K ≤ 1 / 8 := by
    have h1 : 8 * L * (u ^ 7 * ρ ^ 2) ≤ u * (u ^ 7 * ρ ^ 2) :=
      mul_le_mul_of_nonneg_right huL (by positivity)
    have h2 : u * (u ^ 7 * ρ ^ 2) = u ^ 8 * ρ ^ 2 := by ring
    have h3 : 8 * L * (u ^ 7 * ρ ^ 2) = 8 * (u ^ 6 * K) := by rw [hKdef]; ring
    linarith
  have hK1 : K ≤ 1 := by
    have h1 : 1 * K ≤ u ^ 6 * K := mul_le_mul_of_nonneg_right (one_le_pow₀ hu1) hK0.le
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * c₀ * v := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκK : 4 * κ ^ 2 * K ≤ 1 / 8 := by
    have h1 : 4 * κ ^ 2 * K = 16 * (c₀ ^ 2 * L) * (ρ * u ^ 20) ^ 2 := by
      rw [hκ, mul_pow, hv2, hKdef]
      ring
    rw [h1, hρe]
    linarith
  have hκh : h * κ ≤ 1 := by
    have h1 : κ ≤ v := by
      rw [hκ]
      have := mul_le_mul_of_nonneg_right hc1 hv0.le
      linarith
    calc h * κ ≤ ρ * u ^ 20 := mul_le_mul hhρ (h1.trans hv1) hκ0.le hρ0.le
      _ = 1 := hρe
  -- The pinned space.
  set S : Set (Site (coreSide M)) := {x | x ∈ (innerSq M d 0 : Set (Site (coreSide M))) ∧ x ∉ Q}
    with hS
  have hSD : S ⊆ innerSq M d 0 := fun x hx => hx.1
  have hP : ∀ f, SuppIn S f → latMass h f ≤ K * latGrad f := by
    intro f hf
    have h1 := HP M d ρ {z | z ∈ Q} hM hh hhρ hnet f (fun x hx => hf x fun h0 => hx h0.1)
      (fun x hx => hf x fun h0 => h0.2 hx)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (column_grad_nonneg f))
    have h2 : 1 + Real.log (ρ / h) ≤ l * u := by
      refine le_trans ?_ hloglu
      have : ρ / h ≤ 1 / h := div_le_div_of_nonneg_right (by linarith) hh.le
      linarith [Real.log_le_log (by positivity) this]
    calc Cp * ρ ^ 2 * (1 + Real.log (ρ / h)) ≤ Cp * ρ ^ 2 * (l * u) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = K := by rw [hKdef, hL]; ring
  -- The weight.
  set ν : Site (coreSide M) → ℝ := fun y => max |((cen y).1 : ℝ)| |((cen y).2 : ℝ)| with hν
  set s := Real.sqrt u with hs
  have hmem : ∀ (r : ℝ) (x : Site (coreSide M)),
      x ∈ (innerSq M d r : Set (Site (coreSide M))) ↔ h * ν x ≤ 4 * s - r :=
    fun r x => column_mem hh x
  set φ : Site (coreSide M) → ℝ := fun x => κ * max (h * ν x - (4 * s - 1 + h)) 0 with hφ
  have hφstep : ∀ x y, |ν y - ν x| ≤ 1 → |φ y - φ x| ≤ h * κ := by
    intro x y hxy
    simp only [hφ]
    rw [← mul_sub, abs_mul, abs_of_pos hκ0, mul_comm h κ]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) hκ0.le
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le hxy
  have hφ0 : ∀ x, packOp M d X ψ x ≠ 0 → φ x = 0 := by
    intro x hx
    have h1 := (hmem _ x).1 (column_near hh hψ hx)
    simp only [hφ]
    rw [max_eq_right (by linarith), mul_zero]
  obtain ⟨χ, hχ, hsol, hχ1, hχw⟩ := column_core hh hSD hform hP hK1 (by positivity) hbK hκK hκh
    hε.le hdual hφ0 (fun x => hφstep _ _ (column_rad x).1) (fun x =>
      hφstep _ _ (column_rad x).2.2.1)
  rw [← hhdef] at hχ1 hχw
  -- The suprema.
  have hεu1 : ε * u ≤ 1 := by
    have h1 : u ^ (-C') ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    calc ε * u ≤ u⁻¹ * u := mul_le_mul_of_nonneg_right (hεu.trans h1) hu0.le
      _ = 1 := inv_mul_cancel₀ hu0.ne'
  have hsup : ∀ (f : Site (coreSide M) → ℝ) (B : ℝ), latH1 h f ≤ B → 0 ≤ B → ∀ x,
      f x ^ 2 ≤ Cs * l * u * B := by
    intro f B hB hB0 x
    refine (HS (coreSide M) h hh (by linarith) hN f x).trans ?_
    calc Cs * (1 + Real.log (1 / h)) * latH1 h f ≤ Cs * (l * u) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hloglu hCs.le) hB (column_h1_nonneg h f)
            (by positivity)
      _ = _ := by ring
  have hχs : ∀ x, |χ x| ≤ 1 / 2 := by
    intro x
    refine abs_le_of_sq_le_sq ((hsup χ _ hχ1 (sq_nonneg _) x).trans ?_) (by norm_num)
    have h1 : 256 * (Cs * l) * (ε * (ε * u)) ≤ u * (ε * 1) :=
      mul_le_mul huC (mul_le_mul_of_nonneg_left hεu1 hε.le) (by positivity) hu0.le
    linarith [show Cs * l * u * (8 * ε) ^ 2 = 256 * (Cs * l) * (ε * (ε * u)) / 4 by ring]
  have hψs : ∀ x, |ψ x| ≤ u ^ 7 := by
    intro x
    refine abs_le_of_sq_le_sq ((hsup ψ _ hψ1 (sq_nonneg _) x).trans ?_) (by positivity)
    have h1 : Cs * l ≤ u := by linarith [mul_pos hCs hl0]
    calc Cs * l * u * (u ^ 6) ^ 2 ≤ u * u * (u ^ 6) ^ 2 := by gcongr
      _ = (u ^ 7) ^ 2 := by ring
  -- The normalization.
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - χ 0)⁻¹ := ⟨_, rfl⟩
  have hχ0 := abs_le.1 (hχs 0)
  have hq0 : 0 < q := by rw [hq]; exact inv_pos.2 (by linarith)
  have hq2 : q ≤ 2 := by
    rw [hq, inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hq1 : q * (1 - χ 0) = 1 := by rw [hq]; exact inv_mul_cancel₀ (by linarith)
  set w : Site (coreSide M) → ℝ := fun y => q * ψ y + -q * χ y with hw
  have hwD : SuppIn (innerSq M d 0) w := by
    intro x hx
    have h1 : ψ x = 0 := hψ x fun h0 => hx ((hmem _ x).2 (by linarith [(hmem _ x).1 h0]))
    have h2 : χ x = 0 := hχ x fun h0 => hx (hSD h0)
    simp only [hw, h1, h2, mul_zero, add_zero]
  have hwA : ∀ x, packOp M d X w x = q * packOp M d X ψ x + -q * packOp M d X χ x :=
    fun x => column_lin M d q (-q) X ψ χ x
  -- The residual at the pins.
  have hcp : ∀ x ∈ (innerSq M d 0 : Set (Site (coreSide M))),
      |-(h ^ 2 * packOp M d X w x)| ≤ 54 * u ^ 6 * ε := by
    intro x hx
    have h1 := column_point hh2 hε.le hdual hx
    have h2 : |h ^ 2 * packOp M d X χ x| ≤ 3 * (u ^ 6 * (8 * ε)) := by
      refine column_point hh2 (by positivity) (fun f hf => ?_) hx
      refine (hform f χ hf fun y hy => hχ y fun h0 => hy (hSD h0)).2.trans ?_
      have h3 : Real.sqrt (latH1 h χ) ≤ 8 * ε := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hχ1
      have h4 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (pow_nonneg hu0.le 6) (Real.sqrt_nonneg (latH1 h f)))
      linarith
    rw [← hhdef] at h1
    have h3 : -(h ^ 2 * packOp M d X w x) =
        q * (h ^ 2 * packOp M d X χ x) - q * (h ^ 2 * packOp M d X ψ x) := by
      rw [hwA]
      ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul q, abs_mul q, abs_of_pos hq0]
    have h4 := mul_le_mul hq2 h1 (abs_nonneg _) two_pos.le
    have h5 := mul_le_mul hq2 h2 (abs_nonneg _) two_pos.le
    have h6 : ε ≤ u ^ 6 * ε := le_mul_of_one_le_left hε.le (one_le_pow₀ hu1)
    linarith
  -- The residual outside `D₀`.
  set g : Site (coreSide M) → ℝ := fun x => Real.exp (φ x) * χ x with hg
  set F : Site (coreSide M) → ℝ := fun y => 4 * Real.exp (-κ) * g y ^ 2 with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => by simp only [hF]; positivity
  have hout : ∀ x ∉ (innerSq M d 0 : Set (Site (coreSide M))), ∀ y, |ν y - ν x| ≤ 1 →
      w y ^ 2 ≤ F y := by
    intro x hx y hy
    rw [hmem, not_le] at hx
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hy).1 hh.le
    have h2 : ψ y = 0 := hψ y fun h0 => by
      have := (hmem _ y).1 h0
      linarith
    have h3 : κ / 2 ≤ φ y := by
      simp only [hφ]
      have h4 : 1 / 2 ≤ max (h * ν y - (4 * s - 1 + h)) 0 := le_max_of_le_left (by linarith)
      linarith [mul_le_mul_of_nonneg_left h4 hκ0.le]
    have h5 : χ y = Real.exp (-φ y) * g y := by
      simp only [hg]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h6 : Real.exp (-φ y) ^ 2 ≤ Real.exp (-κ) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h7 : q ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hq0.le hq2 2
    calc w y ^ 2 = q ^ 2 * (Real.exp (-φ y) ^ 2 * g y ^ 2) := by
          simp only [hw]
          rw [h2, h5]
          ring
      _ ≤ 2 ^ 2 * (Real.exp (-κ) * g y ^ 2) := by gcongr
      _ = F y := by simp only [hF]; ring
  set e : Site (coreSide M) → ℝ := fun x =>
    if x ∈ (innerSq M d 0 : Set (Site (coreSide M))) then 0 else -(h ^ 2 * packOp M d X w x) with he
  have hesum : ∑ x, e x ^ 2 ≤ (64 * h⁻¹ * Real.exp (-(c₀ * v)) * ε) ^ 2 := by
    have h1 := column_outer hh X hwD hF0 hout
    have h2 : ∑ y, F y = 4 * Real.exp (-κ) * ∑ y, g y ^ 2 := by
      simp only [hF, ← Finset.mul_sum]
    have h3 : ∑ y, g y ^ 2 = (h⁻¹) ^ 2 * latMass h g := by
      rw [latMass, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
    have h4 : Real.exp (-(c₀ * v)) ^ 2 = Real.exp (-κ) := by
      rw [← Real.exp_natCast_mul, hκ]
      congr 1
      push_cast
      ring
    have h5 := mul_le_mul_of_nonneg_left hχw
      (show 0 ≤ 64 * Real.exp (-κ) * (h⁻¹) ^ 2 by positivity)
    have h6 : 0 ≤ Real.exp (-κ) * (h⁻¹) ^ 2 * ε ^ 2 := by positivity
    calc ∑ x, e x ^ 2 ≤ 64 * Real.exp (-κ) * (h⁻¹) ^ 2 * latMass h g := by
          rw [h2, h3] at h1
          exact h1.trans_eq (by ring)
      _ ≤ 4096 * (Real.exp (-κ) * (h⁻¹) ^ 2 * ε ^ 2) := by linarith
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, h4]; ring
  -- The conclusion.
  refine ⟨w, fun x => if x ∈ (innerSq M d 0 : Set (Site (coreSide M))) then
    -(h ^ 2 * packOp M d X w x) else 0, e, ?_, hwD, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_,
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simp only [hw, hψ0]
    linarith
  · have h1 : |w x| ≤ 2 * u ^ 7 + 1 := by
      simp only [hw]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hq0]
      have h2 := mul_le_mul hq2 (hψs x) (abs_nonneg _) two_pos.le
      have h3 := mul_le_mul hq2 (hχs x) (abs_nonneg _) two_pos.le
      linarith
    have h4 : u ^ (8 : ℕ) ≤ u ^ C' := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have h5 : 1 ≤ u ^ 7 := one_le_pow₀ hu1
    have h6 : 54 * u ^ 7 ≤ u * u ^ 7 := mul_le_mul_of_nonneg_right hu54 (by positivity)
    linarith [show u * u ^ 7 = u ^ 8 by ring]
  · by_cases hx : x ∈ (innerSq M d 0 : Set (Site (coreSide M)))
    · simp only [he, ite_eq_left hx, add_zero]
    · simp only [he, ite_eq_right hx, zero_add]
  · by_cases hxD : x ∈ (innerSq M d 0 : Set (Site (coreSide M)))
    · simp only [ite_eq_left hxD]
      rw [hwA, hsol x ⟨hxD, hx⟩]
      ring
    · simp only [ite_eq_right hxD]
  · have h1 : ∀ x ∈ Q, |(if x ∈ (innerSq M d 0 : Set (Site (coreSide M))) then
        -(h ^ 2 * packOp M d X w x) else 0)| ≤ 54 * u ^ 6 * ε := by
      intro x _
      by_cases hxD : x ∈ (innerSq M d 0 : Set (Site (coreSide M)))
      · simpa only [ite_eq_left hxD] using hcp x hxD
      · simp only [ite_eq_right hxD, abs_zero]
        positivity
    have h2 : ∀ x ∈ Finset.univ, x ∉ Q → |(if x ∈ (innerSq M d 0 : Set (Site (coreSide M))) then
        -(h ^ 2 * packOp M d X w x) else 0)| = 0 := by
      intro x _ hx
      by_cases hxD : x ∈ (innerSq M d 0 : Set (Site (coreSide M)))
      · simp only [ite_eq_left hxD]
        rw [hwA, hsol x ⟨hxD, hx⟩, neg_mul, add_neg_cancel, mul_zero, neg_zero, abs_zero]
      · simp only [ite_eq_right hxD, abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ Q) h2]
    refine (Finset.sum_le_card_nsmul Q _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have h3 : 54 * u ^ 6 ≤ u ^ (7 : ℝ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [mul_le_mul_of_nonneg_right hu54 (pow_nonneg hu0.le 6),
        show u * u ^ 6 = u ^ 7 by ring]
    have h4 : u ^ Cn * u ^ (7 : ℝ) ≤ u ^ C' := by
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hC2
    calc (Q.card : ℝ) * (54 * u ^ 6 * ε) ≤ u ^ Cn * (u ^ (7 : ℝ) * ε) :=
          mul_le_mul hQ (mul_le_mul_of_nonneg_right h3 hε.le) (by positivity)
            (Real.rpow_nonneg hu0.le _)
      _ = u ^ Cn * u ^ (7 : ℝ) * ε := by ring
      _ ≤ u ^ C' * ε := mul_le_mul_of_nonneg_right h4 hε.le
  · simp only [he, ite_eq_left hx]
  · by_cases hxD : x ∈ (innerSq M d 0 : Set (Site (coreSide M)))
    · exact absurd (by simp only [he, ite_eq_left hxD]) hx
    · simp only [he, ite_eq_right hxD] at hx
      rw [hhdef, column_off hh.ne' X w (hwD x hxD)] at hx
      obtain ⟨a1, a2, a3, a4⟩ := column_dist x
      by_contra hcon
      have h1 : ∀ y, torusDist x y ≤ 1 → w y = 0 := fun y hy =>
        hwD y fun h0 => hcon ⟨y, h0, hy⟩
      rw [h1 _ a1, h1 _ a2, h1 _ a3, h1 _ a4] at hx
      norm_num at hx
  · have h1 := Real.sqrt_le_sqrt hesum
    rw [Real.sqrt_sq (by positivity)] at h1
    refine h1.trans ?_
    gcongr

/-- (47.3) [eq:P53] in the literal regime, with every core site a pin: `w₀ = ψ` and `e = 0`. -/
theorem column_literal : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ Cn : ℝ, ∃ C' u₀ : ℝ, 0 < C' ∧ ∀ M d ε : ℝ, 1 ≤ M →
    0 ≤ d → d ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    let u := edgeU M (4 - d)
    M ≤ u ^ Cn → 0 ≤ ε → ∀ X ψ : Site (coreSide M) → ℝ, IsDualWitness ε M d X ψ →
      (∀ x, |ψ x| ≤ u ^ C') ∧ ∑ x, |packH M d ^ 2 * packOp M d X ψ x| ≤ u ^ C' * ε := by
  obtain ⟨Cs, hCs, HS⟩ := lat_sup_le
  refine ⟨1 / 2, by norm_num, fun Cn => ⟨max 7 (Cn + 1), max 1083 (8 * Cs), by positivity, ?_⟩⟩
  intro M d ε hM hd hd' hu u hMu hε X ψ ⟨hψ, _, hψ1, hdual⟩
  have hu1083 : 1083 ≤ u := (le_max_left _ _).trans hu
  have huC : 8 * Cs ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨hh, hN, hhlog⟩ := column_scale (d := d) hM hu1
  have hue : u = M * d + Real.log M / (4 * Real.pi) := by
    change edgeU M (4 - d) = _
    rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
  have hpi := Real.pi_gt_three
  have hlM : Real.log M ≤ 13 * u := by
    have h1 : Real.log M / (4 * Real.pi) ≤ u := by linarith [mul_nonneg hM0.le hd]
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left (show 4 * Real.pi ≤ 13 by linarith [Real.pi_lt_d2]) hu0.le
    linarith
  have hh2 : packH M d ^ 2 ≤ 1 := by
    rw [packH, Real.sq_sqrt (div_nonneg hu0.le hM0.le), div_le_one hM0]
    change u ≤ M
    have h1 : Real.log M / (4 * Real.pi) ≤ M / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := Real.log_le_sub_one_of_pos hM0
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left hd' hM0.le
    linarith
  have hh1 : packH M d ≤ 1 := (pow_le_one_iff_of_nonneg hh.le two_ne_zero).1 hh2
  have hloglu : 1 + Real.log (1 / packH M d) ≤ 8 * u := by linarith
  refine ⟨fun x => ?_, ?_⟩
  · have h1 : |ψ x| ≤ u ^ 7 := by
      refine abs_le_of_sq_le_sq ((HS (coreSide M) _ hh hh1 hN ψ x).trans ?_) (by positivity)
      calc Cs * (1 + Real.log (1 / packH M d)) * latH1 (packH M d) ψ
          ≤ Cs * (8 * u) * (u ^ 6) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hloglu hCs.le) hψ1 (column_h1_nonneg _ ψ)
              (by positivity)
        _ = 8 * Cs * (u * (u ^ 6) ^ 2) := by ring
        _ ≤ u * (u * (u ^ 6) ^ 2) := by gcongr
        _ = (u ^ 7) ^ 2 := by ring
    refine h1.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; exact le_max_left _ _)
  · have h1 : ∀ x ∈ Finset.univ, |packH M d ^ 2 * packOp M d X ψ x| ≤ 3 * ε := by
      intro x _
      by_cases hx : packOp M d X ψ x = 0
      · rw [hx, mul_zero, abs_zero]
        positivity
      · refine column_point hh2 hε hdual ?_
        have h2 := (column_mem hh x).1 (column_near hh hψ hx)
        exact (column_mem hh x).2 (by linarith)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have h2 : (coreSide M : ℝ) ≤ 19 * Real.sqrt M := by
      have h3 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.sqrt M by positivity)).le
      have h4 := Real.one_le_sqrt.2 hM
      unfold coreSide
      push_cast
      linarith
    have h5 : (coreSide M : ℝ) * coreSide M ≤ 361 * M := by
      have h6 := mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)
      linarith [show 19 * Real.sqrt M * (19 * Real.sqrt M) =
        361 * (Real.sqrt M * Real.sqrt M) by ring, Real.mul_self_sqrt hM0.le]
    have h7 : u * u ^ Cn ≤ u ^ max 7 (Cn + 1) := by
      rw [mul_comm, ← Real.rpow_add_one hu0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
    have h8 : 0 ≤ u ^ Cn := Real.rpow_nonneg hu0.le _
    calc (coreSide M : ℝ) * coreSide M * (3 * ε) ≤ 361 * u ^ Cn * (3 * ε) := by
          refine mul_le_mul_of_nonneg_right (h5.trans ?_) (by positivity)
          linarith
      _ = 1083 * u ^ Cn * ε := by ring
      _ ≤ u * u ^ Cn * ε := by gcongr
      _ ≤ u ^ max 7 (Cn + 1) * ε := mul_le_mul_of_nonneg_right h7 hε

end AndersonEdge.Incident
