module

public import AndersonEdge.Annular.Local
public import AndersonEdge.Annular.Tilt

/-!
# The tilt and the dual norm of the cutoff remainder

The exponential weights, the commutator of the divergence form with a cutoff, and the dual norms of
§21.6 [sub:propagate-6]; the factors `√R e^ρ` are explicit.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-- The norm of `X*`, with weight `1/w`, `w = |p₁|` (§21.2 [sub:propagate-2]). -/
def dualNorm (h m : ℝ) (f : Site N → ℂ) : ℝ :=
  Real.sqrt (wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) f)

/-- The squared gradient `Σ |w(y) - w(x)|²` over the bonds inside a set. -/
def bondSq (S : Finset (Site N)) (w : Site N → ℂ) : ℝ :=
  ∑ x ∈ S, ((if x + (1, 0) ∈ S then ‖w (x + (1, 0)) - w x‖ ^ 2 else 0) +
    if x + (0, 1) ∈ S then ‖w (x + (0, 1)) - w x‖ ^ 2 else 0)

/-! ### The seam -/

/-- One step in the centred coordinate: across the seam both values are large. -/
private lemma cutoff_cen_step (hN : 4 ≤ N) (n : ZMod N) :
    ((n + 1).valMinAbs = n.valMinAbs + 1 ∨
      ((N : ℤ) ≤ 4 * |n.valMinAbs| ∧ (N : ℤ) ≤ 4 * |(n + 1).valMinAbs|)) ∧
    ((n - 1).valMinAbs = n.valMinAbs - 1 ∨
      ((N : ℤ) ≤ 4 * |n.valMinAbs| ∧ (N : ℤ) ≤ 4 * |(n - 1).valMinAbs|)) := by
  have hm := (Set.mem_Ioc.mp (ZMod.valMinAbs_mem_Ioc n))
  constructor
  · by_cases h : (n.valMinAbs + 1) * 2 ≤ N
    · left
      rw [ZMod.valMinAbs_spec]
      refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_, ?_⟩ <;> omega
    · right
      have h' : (n + 1).valMinAbs = n.valMinAbs + 1 - N := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨by push_cast [ZMod.coe_valMinAbs]; simp, ?_, ?_⟩ <;> omega
      rw [h']
      constructor
      · have := le_abs_self n.valMinAbs; omega
      · have := neg_abs_le (n.valMinAbs + 1 - (N : ℤ)); omega
  · by_cases h : -(N : ℤ) < (n.valMinAbs - 1) * 2
    · left
      rw [ZMod.valMinAbs_spec]
      refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_, ?_⟩ <;> omega
    · right
      have h' : (n - 1).valMinAbs = n.valMinAbs - 1 + N := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨by push_cast [ZMod.coe_valMinAbs]; simp, ?_, ?_⟩ <;> omega
      rw [h']
      constructor
      · have := neg_abs_le n.valMinAbs; omega
      · have := le_abs_self (n.valMinAbs - 1 + (N : ℤ)); omega

/-- A step from the quarter next to the centre does not cross the seam. -/
private lemma cutoff_succ {n : ZMod N} (hN : 2 ≤ N) (h1 : 4 * |n.valMinAbs| ≤ (N : ℤ)) :
    (n + 1).valMinAbs = n.valMinAbs + 1 := by
  have h2 := le_abs_self n.valMinAbs
  have h3 := neg_abs_le n.valMinAbs
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_, ?_⟩ <;> omega

/-- `𝓑_τ E_{τ,o} U = E_{τ,o} 𝓑₀ U` of §21.6 [sub:propagate-6] for a function that vanishes near the
seam opposite to `o`, stated for the pencil. -/
theorem tilt_shift {h m₀ : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) (hN : 4 ≤ N) (o : Site N) (Z : Site N → ℝ)
    {U : Site N → ℂ} (hU : ∀ x, (N : ℤ) ≤ 4 * |(Packet.cen (x - o)).1| → U x = 0) (x : Site N) :
    annPen h ζ m₀ Z (fun y => (shiftPow ζ o y)⁻¹ * U y) x =
      (shiftPow ζ o x)⁻¹ * annPen h 1 m₀ Z U x := by
  obtain ⟨h1, h2⟩ := cutoff_cen_step hN (x.1 - o.1)
  have a1 : ζ * ((shiftPow ζ o (x + (1, 0)))⁻¹ * U (x + (1, 0))) =
      (shiftPow ζ o x)⁻¹ * U (x + (1, 0)) := by
    have e : (x + (1, 0) - o).1 = x.1 - o.1 + 1 := by simp; ring
    rcases h1 with h1 | h1
    · simp only [shiftPow, Packet.cen, e, h1, Prod.fst_sub]
      rw [zpow_add_one₀ hζ]
      field_simp
    · rw [hU (x + (1, 0)) (by simp only [Packet.cen, e]; exact h1.2)]; ring
  have a2 : ζ⁻¹ * ((shiftPow ζ o (x - (1, 0)))⁻¹ * U (x - (1, 0))) =
      (shiftPow ζ o x)⁻¹ * U (x - (1, 0)) := by
    have e : (x - (1, 0) - o).1 = x.1 - o.1 - 1 := by simp; ring
    rcases h2 with h2 | h2
    · simp only [shiftPow, Packet.cen, e, h2, Prod.fst_sub]
      rw [zpow_sub_one₀ hζ]
      field_simp
    · rw [hU (x - (1, 0)) (by simp only [Packet.cen, e]; exact h2.2)]; ring
  have a3 : shiftPow ζ o (x + (0, 1)) = shiftPow ζ o x := by simp [shiftPow, Packet.cen]
  have a4 : shiftPow ζ o (x - (0, 1)) = shiftPow ζ o x := by simp [shiftPow, Packet.cen]
  simp only [annPen, annLap, inv_one, one_mul, a3, a4, a1, a2]
  ring

/-! ### The dual norm -/

omit [NeZero N] in
/-- The exponential weight is at most `e^ρ` where `|x₁ - o₁| ≤ ρ` (§21.6 [sub:propagate-6]). -/
private lemma cutoff_weight_le {h τ ρ : ℝ} (hh : 0 < h) (hτ : τ = 1 ∨ τ = -1) (o x : Site N)
    (hx : h * |((Packet.cen (x - o)).1 : ℝ)| ≤ ρ) :
    ‖(shiftPow (tiltZ N h τ) o x)⁻¹‖ ≤ Real.exp ρ := by
  have hz : ‖tiltZ N h τ‖ = Real.exp (-(τ * h)) := by
    rw [tiltZ, Complex.norm_exp]
    congr 1
    simp [Complex.div_natCast_re, Complex.div_natCast_im]
  rw [norm_inv, shiftPow, norm_zpow, hz, ← Real.exp_intCast_mul, ← Real.exp_neg, Real.exp_le_exp]
  refine le_trans ?_ hx
  have h1 := le_abs_self ((Packet.cen (x - o)).1 : ℝ)
  have h2 := neg_le_abs ((Packet.cen (x - o)).1 : ℝ)
  rcases hτ with rfl | rfl
  · nlinarith [mul_le_mul_of_nonneg_left h1 hh.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hh.le]

/-- The `H¹` form of the periodic weight in the sites (§21.3 [sub:propagate-3]). -/
private lemma cutoff_perW {h : ℝ} (hh : h ≠ 0) (f : Site N → ℂ) :
    wForm (h * N) (perW (h * N)) f = h ^ 2 * (∑ x, ‖f x‖ ^ 2) + gridEnergy f := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hR : h * N ≠ 0 := mul_ne_zero hh hN
  have e : ∀ k : Site N, (h * N) ^ 2 * (perW (h * N) k * ‖gridHat f k‖ ^ 2) =
      (h * N) ^ 2 * ‖gridHat f k‖ ^ 2 + gridSymbol k * ‖gridHat f k‖ ^ 2 := by
    intro k
    unfold perW
    field_simp
  unfold wForm
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib,
    ← Finset.mul_sum, gridHat_parseval, gridSymbol_energy, gridMass]
  congr 1
  field_simp

/-- The function which attains the dual norm: its form of weight `w` and its pairing with `F` are
the squared norm of `F` of weight `1/w` (§21.2 [sub:propagate-2]). -/
private lemma cutoff_extremal {h : ℝ} {w : Site N → ℝ} (hw : ∀ k, 0 < w k) (F : Site N → ℂ) :
    ∃ φ : Site N → ℂ, wForm (h * N) w φ = wForm (h * N) (fun k => (w k)⁻¹) F ∧
      (h : ℂ) ^ 2 * ∑ x, star (φ x) * F x = (wForm (h * N) (fun k => (w k)⁻¹) F : ℂ) := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  let T : (Site N → ℂ) →ₗ[ℂ] (Site N → ℂ) :=
    { toFun := gridHat
      map_add' := fun f g => by
        funext k
        simp only [gridHat, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext k
        simp only [gridHat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have hinj : Function.Injective T := by
    intro f g e
    funext x
    rw [← gridHat_inversion f x, ← gridHat_inversion g x]
    exact Finset.sum_congr rfl fun k _ => by rw [show gridHat f k = gridHat g k from congrFun e k]
  obtain ⟨φ, hφ⟩ :=
    (LinearMap.injective_iff_surjective.mp hinj) fun k => gridHat F k / (w k : ℂ)
  have hk : ∀ k, gridHat φ k = gridHat F k / (w k : ℂ) := fun k => congrFun hφ k
  refine ⟨φ, ?_, ?_⟩
  · unfold wForm
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 := (hw k).ne'
    rw [hk, norm_div, Complex.norm_real, Real.norm_of_nonneg (hw k).le]
    field_simp
  · have e1 : ∑ x, star (φ x) * F x =
        ∑ k, star (gridHat φ k) * ∑ x, star (Anderson2D.Fourier.phase N k x) * F x := by
      calc ∑ x, star (φ x) * F x = ∑ x, ∑ k, star (gridHat φ k) *
            (star (Anderson2D.Fourier.phase N k x) * F x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← gridHat_inversion φ x, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by rw [star_mul', mul_assoc]
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    have e2 : ∀ k, ∑ x, star (Anderson2D.Fourier.phase N k x) * F x =
        (N : ℂ) ^ 2 * gridHat F k := by
      intro k
      rw [gridHat, mul_inv_cancel_left₀ hN]
    have e3 : ∀ k, star (gridHat F k / (w k : ℂ)) * ((N : ℂ) ^ 2 * gridHat F k) =
        (N : ℂ) ^ 2 * (((w k)⁻¹ * ‖gridHat F k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      have h1 := Complex.conj_mul' (gridHat F k)
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      push_cast
      rw [← h1]
      ring
    rw [e1]
    simp only [e2, hk, e3]
    unfold wForm
    rw [← Finset.mul_sum]
    push_cast
    ring

/-- A bound of the pairing with every `H¹` function bounds the dual norm; the cost is `√R`, by the
last bound of (21.3) [eq:W27]. -/
private lemma cutoff_dual_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h m : ℝ), 0 < h →
    h ≤ 1 / 2 → 1 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 → ∀ (F : Site N → ℂ) (B : ℝ), 0 ≤ B →
    (∀ φ : Site N → ℂ, ‖(h : ℂ) ^ 2 * ∑ x, star (φ x) * F x‖ ≤
      B * Real.sqrt (h ^ 2 * (∑ x, ‖φ x‖ ^ 2) + gridEnergy φ)) →
    dualNorm h m F ≤ C * Real.sqrt (h * N) * B := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨Cs, hCs, HS⟩ := tilt_sobolev
  refine ⟨Real.sqrt Cs, Real.sqrt_pos.mpr hCs, fun N _ h m hh hh' hN hm1 hm F B hB hF => ?_⟩
  have hR : 0 < h * N := by linarith
  have hw : ∀ k : Site N, 0 < tiltW h 1 m k := fun k =>
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hA hR)) ((HA N h m hh hh' hN hm1 hm).lower k)
  obtain ⟨φ, hφ, hpair⟩ := cutoff_extremal (h := h) hw F
  unfold dualNorm
  set X := wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) F with hXdef
  have hX : 0 ≤ X := by
    rw [hXdef]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (inv_nonneg.mpr (hw k).le) (sq_nonneg _))
  have h1 := hF φ
  rw [hpair, Complex.norm_real, Real.norm_of_nonneg hX, ← cutoff_perW hh.ne'] at h1
  have h2 : Real.sqrt (wForm (h * N) (perW (h * N)) φ) ≤
      Real.sqrt Cs * Real.sqrt (h * N) * Real.sqrt X := by
    rw [← Real.sqrt_mul hCs.le, ← Real.sqrt_mul (mul_nonneg hCs.le hR.le)]
    refine Real.sqrt_le_sqrt (((HS N h m hh hh' hN hm1 hm).2 φ).trans (le_of_eq ?_))
    rw [hφ]
  have h3 : X ≤ B * (Real.sqrt Cs * Real.sqrt (h * N) * Real.sqrt X) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hB)
  rcases (Real.sqrt_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hB
  refine le_of_mul_le_mul_right ?_ h0
  rw [Real.mul_self_sqrt hX]
  exact h3.trans (le_of_eq (by ring))

/-! ### The commutator -/

omit [NeZero N] in
/-- The commutator of the divergence form with a cutoff: only first differences of the cutoff
occur, and the potential cancels (§21.6 [sub:propagate-6]). -/
private lemma cutoff_commutator {h : ℝ} (hh : h ≠ 0) (c₁ c₂ χ : Site N → ℝ) (w : Site N → ℂ)
    (x : Site N) :
    (h : ℂ) ^ 2 * (annDiv h 1 c₁ c₂ (fun y => (χ y : ℂ) * w y) x -
        (χ x : ℂ) * annDiv h 1 c₁ c₂ w x) =
      ((c₁ x : ℂ) * ((χ x : ℂ) - χ (x + (1, 0))) * w (x + (1, 0)) +
          (c₁ (x - (1, 0)) : ℂ) * ((χ x : ℂ) - χ (x - (1, 0))) * w (x - (1, 0))) +
        ((c₂ x : ℂ) * ((χ x : ℂ) - χ (x + (0, 1))) * w (x + (0, 1)) +
          (c₂ (x - (0, 1)) : ℂ) * ((χ x : ℂ) - χ (x - (0, 1))) * w (x - (0, 1))) := by
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  unfold annDiv
  rw [inv_one]
  field_simp
  ring

/-- Summation by parts on the bonds of one direction. -/
private lemma cutoff_parts (e : Site N) (c χ : Site N → ℝ) (ψ w : Site N → ℂ) :
    ∑ x, ψ x * ((c x : ℂ) * ((χ x : ℂ) - χ (x + e)) * w (x + e) +
        (c (x - e) : ℂ) * ((χ x : ℂ) - χ (x - e)) * w (x - e)) =
      ∑ x, (c x : ℂ) * ((χ x : ℂ) - χ (x + e)) * (ψ x * w (x + e) - ψ (x + e) * w x) := by
  have h1 : ∑ x, ψ x * ((c (x - e) : ℂ) * ((χ x : ℂ) - χ (x - e)) * w (x - e)) =
      ∑ x, ψ (x + e) * ((c x : ℂ) * ((χ (x + e) : ℂ) - χ x) * w x) :=
    (Fintype.sum_equiv (Equiv.addRight e) _ _ fun x => by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]).symm
  simp only [mul_add ((ψ _ : ℂ))]
  rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The bonds of one direction in the pairing of the commutator: the half sum of `w` meets the
difference of the test function, the half difference of `w` meets its sum
(§21.6 [sub:propagate-6]). -/
private lemma cutoff_dir {h E K Bq G : ℝ} (hh : 0 < h) (hE : 0 ≤ E) (hK : 0 ≤ K) (e : Site N)
    (c χ : Site N → ℝ) (a w φ : Site N → ℂ) (S : Finset (Site N)) (hc : ∀ x, |c x| ≤ K)
    (hχ : ∀ x, |χ (x + e) - χ x| ≤ h ∧ (χ (x + e) ≠ χ x → x ∈ S ∧ x + e ∈ S))
    (ha : ∀ x ∈ S, ‖a x‖ ≤ E) (hab : ∀ x ∈ S, x + e ∈ S → ‖a x - a (x + e)‖ ≤ 5 * h * E)
    (hΔw : ∑ x, (if x ∈ S ∧ x + e ∈ S then ‖w (x + e) - w x‖ ^ 2 else 0) ≤ Bq)
    (hΔφ : ∑ x, ‖φ (x + e) - φ x‖ ^ 2 ≤ G) :
    ‖∑ x, (c x : ℂ) * ((χ x : ℂ) - χ (x + e)) *
        (star (φ x) * a x * w (x + e) - star (φ (x + e)) * a (x + e) * w x)‖ ≤
      18 * K * E * Real.sqrt (h ^ 2 * (∑ x ∈ S, ‖w x‖ ^ 2) + Bq) *
        Real.sqrt (h ^ 2 * (∑ x, ‖φ x‖ ^ 2) + G) := by
  set A : ℝ := h ^ 2 * ∑ x ∈ S, ‖w x‖ ^ 2 with hAdef
  set M : ℝ := h ^ 2 * ∑ x, ‖φ x‖ ^ 2 with hMdef
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hBq : 0 ≤ Bq := by
    refine le_trans (Finset.sum_nonneg fun x _ => ?_) hΔw
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have hG : 0 ≤ G := le_trans (Finset.sum_nonneg fun x _ => sq_nonneg _) hΔφ
  set D := Real.sqrt (A + Bq) with hD
  set H := Real.sqrt (M + G) with hH
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = A + Bq := Real.sq_sqrt (add_nonneg hA hBq)
  have hH2 : H ^ 2 = M + G := Real.sq_sqrt (add_nonneg hM hG)
  set α : Site N → ℝ := fun x =>
    if x ∈ S ∧ x + e ∈ S then h * (‖w x‖ + ‖w (x + e)‖) else 0 with hα
  set β : Site N → ℝ := fun x => ‖φ (x + e) - φ x‖ + 5 * h * ‖φ (x + e)‖ with hβ
  set γ : Site N → ℝ := fun x => if x ∈ S ∧ x + e ∈ S then ‖w (x + e) - w x‖ else 0 with hγ
  set δ : Site N → ℝ := fun x => h * (‖φ x‖ + ‖φ (x + e)‖) with hδ
  have hterm : ∀ x, ‖(c x : ℂ) * ((χ x : ℂ) - χ (x + e)) *
      (star (φ x) * a x * w (x + e) - star (φ (x + e)) * a (x + e) * w x)‖ ≤
      K * E * (α x * β x + γ x * δ x) := by
    intro x
    by_cases hne : χ (x + e) = χ x
    · rw [hne, sub_self, mul_zero, zero_mul, norm_zero]
      have h1 : 0 ≤ α x := by
        simp only [hα]
        split_ifs
        exacts [by positivity, le_rfl]
      have h2 : 0 ≤ γ x := by
        simp only [hγ]
        split_ifs
        exacts [norm_nonneg _, le_rfl]
      have h3 : 0 ≤ β x := by simp only [hβ]; positivity
      have h4 : 0 ≤ δ x := by simp only [hδ]; positivity
      exact mul_nonneg (mul_nonneg hK hE) (add_nonneg (mul_nonneg h1 h3) (mul_nonneg h2 h4))
    obtain ⟨hx, hxe⟩ := (hχ x).2 hne
    have eα : α x = h * (‖w x‖ + ‖w (x + e)‖) := ite_eq_left ⟨hx, hxe⟩
    have eγ : γ x = ‖w (x + e) - w x‖ := ite_eq_left ⟨hx, hxe⟩
    set ψ := star (φ x) * a x with hψdef
    set ψ' := star (φ (x + e)) * a (x + e) with hψ'def
    have hψ : ‖ψ‖ ≤ E * ‖φ x‖ := by
      rw [hψdef, norm_mul, norm_star, mul_comm E]
      exact mul_le_mul_of_nonneg_left (ha x hx) (norm_nonneg _)
    have hψ' : ‖ψ'‖ ≤ E * ‖φ (x + e)‖ := by
      rw [hψ'def, norm_mul, norm_star, mul_comm E]
      exact mul_le_mul_of_nonneg_left (ha _ hxe) (norm_nonneg _)
    have hΔ : ‖ψ - ψ'‖ ≤ E * β x := by
      have e1 : ψ - ψ' = star (φ x - φ (x + e)) * a x + star (φ (x + e)) * (a x - a (x + e)) := by
        rw [hψdef, hψ'def, star_sub]
        ring
      have h1 : ‖star (φ x - φ (x + e)) * a x‖ ≤ ‖φ (x + e) - φ x‖ * E := by
        rw [norm_mul, norm_star, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (ha x hx) (norm_nonneg _)
      have h2 : ‖star (φ (x + e)) * (a x - a (x + e))‖ ≤ ‖φ (x + e)‖ * (5 * h * E) := by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hab x hx hxe) (norm_nonneg _)
      rw [e1]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      simp only [hβ]
      ring
    have hbr : ‖ψ * w (x + e) - ψ' * w x‖ ≤
        (‖w x‖ + ‖w (x + e)‖) * (E * β x) + γ x * (E * (‖φ x‖ + ‖φ (x + e)‖)) := by
      have e1 : ψ * w (x + e) - ψ' * w x =
          ((w x + w (x + e)) * (ψ - ψ') + (w (x + e) - w x) * (ψ + ψ')) / 2 := by ring
      have h1 : ‖(w x + w (x + e)) * (ψ - ψ')‖ ≤ (‖w x‖ + ‖w (x + e)‖) * (E * β x) := by
        rw [norm_mul]
        exact mul_le_mul (norm_add_le _ _) hΔ (norm_nonneg _) (by positivity)
      have h2 : ‖(w (x + e) - w x) * (ψ + ψ')‖ ≤ γ x * (E * (‖φ x‖ + ‖φ (x + e)‖)) := by
        rw [norm_mul, eγ]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
        rw [mul_add]
        exact add_le_add hψ hψ'
      rw [e1, norm_div, Complex.norm_two]
      have h3 := (norm_add_le ((w x + w (x + e)) * (ψ - ψ')) ((w (x + e) - w x) * (ψ + ψ'))).trans
        (add_le_add h1 h2)
      have h4 := norm_nonneg ((w x + w (x + e)) * (ψ - ψ') + (w (x + e) - w x) * (ψ + ψ'))
      linarith
    have hcx : ‖(c x : ℂ)‖ ≤ K := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hc x
    have hχx : ‖(χ x : ℂ) - χ (x + e)‖ ≤ h := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (hχ x).1
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul hcx hχx (norm_nonneg _) hK) hbr (norm_nonneg _)
      (mul_nonneg hK hh.le)).trans (le_of_eq ?_)
    rw [eα]
    simp only [hδ]
    ring
  have hshift : ∀ f : Site N → ℝ, ∑ x, f (x + e) = ∑ x, f x :=
    fun f => Equiv.sum_comp (Equiv.addRight e) f
  have hind : ∑ x, (if x ∈ S then ‖w x‖ ^ 2 else 0) = ∑ x ∈ S, ‖w x‖ ^ 2 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have sα : ∑ x, α x ^ 2 ≤ (2 * D) ^ 2 := by
    have h1 : ∀ x, α x ^ 2 ≤ 2 * h ^ 2 * (if x ∈ S then ‖w x‖ ^ 2 else 0) +
        2 * h ^ 2 * (if x + e ∈ S then ‖w (x + e)‖ ^ 2 else 0) := by
      intro x
      simp only [hα]
      by_cases hx : x ∈ S ∧ x + e ∈ S
      · rw [ite_eq_left hx, ite_eq_left hx.1, ite_eq_left hx.2, mul_pow]
        have := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖w x‖) (b := ‖w (x + e)‖)) (sq_nonneg h)
        linarith
      · rw [ite_eq_right hx, zero_pow two_ne_zero]
        have h2 : 0 ≤ if x ∈ S then ‖w x‖ ^ 2 else 0 := by
          split_ifs
          exacts [sq_nonneg _, le_rfl]
        have h3 : 0 ≤ if x + e ∈ S then ‖w (x + e)‖ ^ 2 else 0 := by
          split_ifs
          exacts [sq_nonneg _, le_rfl]
        positivity
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hshift (fun y => if y ∈ S then ‖w y‖ ^ 2 else 0), hind, mul_pow, hD2]
    have e1 : 2 * h ^ 2 * (∑ x ∈ S, ‖w x‖ ^ 2) = 2 * A := by rw [hAdef]; ring
    rw [e1]
    linarith
  have sβ : ∑ x, β x ^ 2 ≤ (8 * H) ^ 2 := by
    have h1 : ∀ x, β x ^ 2 ≤ 2 * ‖φ (x + e) - φ x‖ ^ 2 + 50 * h ^ 2 * ‖φ (x + e)‖ ^ 2 := by
      intro x
      simp only [hβ]
      refine add_sq_le.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hshift (fun y => ‖φ y‖ ^ 2), mul_pow, hH2]
    have e1 : 50 * h ^ 2 * (∑ x, ‖φ x‖ ^ 2) = 50 * M := by rw [hMdef]; ring
    rw [e1]
    linarith
  have sγ : ∑ x, γ x ^ 2 ≤ D ^ 2 := by
    have h1 : ∀ x, γ x ^ 2 = if x ∈ S ∧ x + e ∈ S then ‖w (x + e) - w x‖ ^ 2 else 0 := by
      intro x
      simp only [hγ]
      split_ifs
      exacts [rfl, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl fun x _ => h1 x, hD2]
    linarith
  have sδ : ∑ x, δ x ^ 2 ≤ (2 * H) ^ 2 := by
    have h1 : ∀ x, δ x ^ 2 ≤ 2 * h ^ 2 * ‖φ x‖ ^ 2 + 2 * h ^ 2 * ‖φ (x + e)‖ ^ 2 := by
      intro x
      simp only [hδ]
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖φ x‖) (b := ‖φ (x + e)‖)) (sq_nonneg h)
      linarith
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hshift (fun y => ‖φ y‖ ^ 2), mul_pow, hH2]
    have e1 : 2 * h ^ 2 * (∑ x, ‖φ x‖ ^ 2) = 2 * M := by rw [hMdef]; ring
    rw [e1]
    linarith
  have hcs : ∀ (f g : Site N → ℝ) (p q : ℝ), 0 ≤ p → 0 ≤ q → ∑ x, f x ^ 2 ≤ p ^ 2 →
      ∑ x, g x ^ 2 ≤ q ^ 2 → ∑ x, f x * g x ≤ p * q := by
    intro f g p q hp hq hf hg
    exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g).trans
      (mul_le_mul ((Real.sqrt_le_left hp).mpr hf) ((Real.sqrt_le_left hq).mpr hg)
        (Real.sqrt_nonneg _) hp)
  have h1 := hcs α β (2 * D) (8 * H) (by positivity) (by positivity) sα sβ
  have h2 := hcs γ δ D (2 * H) hD0 (by positivity) sγ sδ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hK hE)).trans (le_of_eq ?_)
  ring

/-- The commutator term in `‖E_{τ,o} F‖_{X*} ≤ C √R e^ρ D` of §21.6 [sub:propagate-6]: one
difference is moved to the test function. Only the first differences of the cutoff occur; `S`
contains every bond on which the cutoff is not constant. -/
theorem dual_commutator : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h m ρ τ : ℝ) (o : Site N)
    (Y χ : Site N → ℝ) (S : Finset (Site N)) (w : Site N → ℂ), 0 < h → h ≤ 1 / 2 → 1 ≤ h * N →
    1 / 3 ≤ m → m ≤ 3 → τ = 1 ∨ τ = -1 → (∀ x, |Y x| ≤ 1) → 4 * ρ ≤ h * N →
    (∀ x ∈ S, h * |((Packet.cen (x - o)).1 : ℝ)| ≤ ρ) →
    (∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) → |χ (x + e) - χ x| ≤ h ∧
      (χ (x + e) ≠ χ x → x ∈ S ∧ x + e ∈ S)) →
    dualNorm h m (fun x => (shiftPow (tiltZ N h τ) o x)⁻¹ *
        (annDiv h 1 (fun x => Real.exp (Y x + Y (x + (1, 0))))
            (fun x => Real.exp (Y x + Y (x + (0, 1)))) (fun y => (χ y : ℂ) * w y) x -
          (χ x : ℂ) * annDiv h 1 (fun x => Real.exp (Y x + Y (x + (1, 0))))
            (fun x => Real.exp (Y x + Y (x + (0, 1)))) w x)) ≤
      C * Real.sqrt (h * N) * Real.exp ρ *
        Real.sqrt (h ^ 2 * (∑ x ∈ S, ‖w x‖ ^ 2) + bondSq S w) := by
  obtain ⟨Cd, hCd, Hd⟩ := cutoff_dual_le
  refine ⟨36 * Real.exp 2 * Cd, mul_pos (mul_pos (by norm_num) (Real.exp_pos 2)) hCd,
    fun N _ h m ρ τ o Y χ S w hh hh' hN hm1 hm hτ hY h4ρ hS hχ => ?_⟩
  have hN2 : 2 ≤ N := by
    have h1 : (2 : ℝ) ≤ N := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h1
  have hcen : ∀ x ∈ S, 4 * |(Packet.cen (x - o)).1| ≤ (N : ℤ) := by
    intro x hx
    have h1 : h * (4 * |((Packet.cen (x - o)).1 : ℝ)|) ≤ h * N := by
      linarith [hS x hx]
    have h2 := le_of_mul_le_mul_left h1 hh
    exact_mod_cast h2
  set a : Site N → ℂ := fun x => (shiftPow (tiltZ N h τ) o x)⁻¹ with hadef
  have ha : ∀ x ∈ S, ‖a x‖ ≤ Real.exp ρ := fun x hx => cutoff_weight_le hh hτ o x (hS x hx)
  obtain ⟨hζ, -, hζ'⟩ := (tilt_basic (N := N) (m := m) hh hh' hN).2 τ hτ
  have hab1 : ∀ x ∈ S, x + (1, 0) ∈ S →
      ‖a x - a (x + (1, 0))‖ ≤ 5 * h * Real.exp ρ := by
    intro x hx _
    have e1 : (x + (1, 0) - o).1 = (x - o).1 + 1 := by simp; ring
    have e2 : a (x + (1, 0)) = a x * (tiltZ N h τ)⁻¹ := by
      have e3 : (Packet.cen (x + (1, 0) - o)).1 = (Packet.cen (x - o)).1 + 1 := by
        change (x + (1, 0) - o).1.valMinAbs = (x - o).1.valMinAbs + 1
        rw [e1]
        exact cutoff_succ hN2 (hcen x hx)
      simp only [hadef, shiftPow]
      rw [e3, zpow_add_one₀ hζ, mul_inv]
    have e4 : a x - a (x + (1, 0)) = a x * (1 - (tiltZ N h τ)⁻¹) := by rw [e2]; ring
    rw [e4, norm_mul, norm_sub_rev (1 : ℂ), mul_comm (5 * h)]
    exact mul_le_mul (ha x hx) hζ' (norm_nonneg _) (Real.exp_pos ρ).le
  have hab2 : ∀ x ∈ S, x + (0, 1) ∈ S →
      ‖a x - a (x + (0, 1))‖ ≤ 5 * h * Real.exp ρ := by
    intro x _ _
    have e2 : a (x + (0, 1)) = a x := by simp [hadef, shiftPow, Packet.cen]
    rw [e2, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hh.le) (Real.exp_pos ρ).le
  have hc : ∀ e x : Site N, |Real.exp (Y x + Y (x + e))| ≤ Real.exp 2 := by
    intro e x
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    linarith [(le_abs_self (Y x)).trans (hY x), (le_abs_self (Y (x + e))).trans (hY (x + e))]
  have hbond : bondSq S w = ∑ x, if x ∈ S then
      ((if x + (1, 0) ∈ S then ‖w (x + (1, 0)) - w x‖ ^ 2 else 0) +
        if x + (0, 1) ∈ S then ‖w (x + (0, 1)) - w x‖ ^ 2 else 0) else 0 := by
    rw [bondSq, Finset.sum_ite_mem, Finset.univ_inter]
  have hpos : ∀ e x : Site N, (0 : ℝ) ≤ if x + e ∈ S then ‖w (x + e) - w x‖ ^ 2 else 0 := by
    intro e x
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have hw1 : ∑ x, (if x ∈ S ∧ x + (1, 0) ∈ S then ‖w (x + (1, 0)) - w x‖ ^ 2 else 0) ≤
      bondSq S w := by
    rw [hbond]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ite_and]
    split_ifs with h1 h2 h3
    all_goals linarith [sq_nonneg ‖w (x + (1, 0)) - w x‖, sq_nonneg ‖w (x + (0, 1)) - w x‖]
  have hw2 : ∑ x, (if x ∈ S ∧ x + (0, 1) ∈ S then ‖w (x + (0, 1)) - w x‖ ^ 2 else 0) ≤
      bondSq S w := by
    rw [hbond]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ite_and]
    split_ifs with h1 h2 h3
    all_goals linarith [sq_nonneg ‖w (x + (1, 0)) - w x‖, sq_nonneg ‖w (x + (0, 1)) - w x‖]
  have hB : 0 ≤ bondSq S w := Finset.sum_nonneg fun x _ => add_nonneg (hpos _ x) (hpos _ x)
  set D := Real.sqrt (h ^ 2 * (∑ x ∈ S, ‖w x‖ ^ 2) + bondSq S w) with hD
  refine (Hd N h m hh hh' hN hm1 hm _ (36 * Real.exp 2 * Real.exp ρ * D) (by positivity)
    fun φ => ?_).trans (le_of_eq (by ring))
  have hφ1 : ∑ x, ‖φ (x + (1, 0)) - φ x‖ ^ 2 ≤ gridEnergy φ :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _)
  have hφ2 : ∑ x, ‖φ (x + (0, 1)) - φ x‖ ^ 2 ≤ gridEnergy φ :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg _)
  have S1 := cutoff_dir hh (Real.exp_pos ρ).le (Real.exp_pos 2).le (1, 0)
    (fun x => Real.exp (Y x + Y (x + (1, 0)))) χ a w φ S (hc (1, 0))
    (fun x => hχ x (1, 0) (Or.inl rfl)) ha hab1 hw1 hφ1
  have S2 := cutoff_dir hh (Real.exp_pos ρ).le (Real.exp_pos 2).le (0, 1)
    (fun x => Real.exp (Y x + Y (x + (0, 1)))) χ a w φ S (hc (0, 1))
    (fun x => hχ x (0, 1) (Or.inr rfl)) ha hab2 hw2 hφ2
  have key : ∀ c₁ c₂ : Site N → ℝ, (h : ℂ) ^ 2 * ∑ x, star (φ x) * (a x *
      (annDiv h 1 c₁ c₂ (fun y => (χ y : ℂ) * w y) x - (χ x : ℂ) * annDiv h 1 c₁ c₂ w x)) =
      (∑ x, (c₁ x : ℂ) * ((χ x : ℂ) - χ (x + (1, 0))) *
        (star (φ x) * a x * w (x + (1, 0)) - star (φ (x + (1, 0))) * a (x + (1, 0)) * w x)) +
      ∑ x, (c₂ x : ℂ) * ((χ x : ℂ) - χ (x + (0, 1))) *
        (star (φ x) * a x * w (x + (0, 1)) - star (φ (x + (0, 1))) * a (x + (0, 1)) * w x) := by
    intro c₁ c₂
    rw [← cutoff_parts (1, 0) c₁ χ (fun x => star (φ x) * a x) w,
      ← cutoff_parts (0, 1) c₂ χ (fun x => star (φ x) * a x) w, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← cutoff_commutator hh.ne' c₁ c₂ χ w x]
    ring
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add S1 S2).trans (le_of_eq ?_))
  ring

/-- The forcing term in `‖E_{τ,o} F‖_{X*} ≤ C √R e^ρ D` of §21.6 [sub:propagate-6], for a function
supported where `|x₁ - o₁| ≤ ρ`. -/
theorem dual_mass : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h m ρ τ : ℝ) (o : Site N)
    (f : Site N → ℂ), 0 < h → h ≤ 1 / 2 → 1 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 → τ = 1 ∨ τ = -1 →
    (∀ x, ρ < h * |((Packet.cen (x - o)).1 : ℝ)| → f x = 0) →
    dualNorm h m (fun x => (shiftPow (tiltZ N h τ) o x)⁻¹ * f x) ≤
      C * Real.sqrt (h * N) * Real.exp ρ * Real.sqrt (h ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA,
    fun N _ h m ρ τ o f hh hh' hN hm1 hm hτ hf => ?_⟩
  have hR : 0 < h * N := by linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hlow : ∀ k : Site N, (A * (h * N))⁻¹ ≤ tiltW h 1 m k :=
    (HA N h m hh hh' hN hm1 hm).lower
  set F : Site N → ℂ := fun x => (shiftPow (tiltZ N h τ) o x)⁻¹ * f x with hFdef
  have hF : ∀ x, ‖F x‖ ^ 2 ≤ Real.exp ρ ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases h0 : f x = 0
    · simp [hFdef, h0]
    rw [hFdef, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (cutoff_weight_le hh hτ o x (le_of_not_gt fun h1 => h0 (hf x h1))) (norm_nonneg _)
  have h1 : wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) F ≤
      (h * N) ^ 2 * ((A * (h * N)) * ∑ k : Site N, ‖gridHat F k‖ ^ 2) := by
    unfold wForm
    rw [Finset.mul_sum (a := A * (h * N))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (inv_le_of_inv_le₀ (mul_pos hA hR) (hlow k)) (sq_nonneg _)
  have h2 : (h * N) ^ 2 * ((A * (h * N)) * ∑ k : Site N, ‖gridHat F k‖ ^ 2) =
      A * (h * N) * (h ^ 2 * ∑ x, ‖F x‖ ^ 2) := by
    rw [gridHat_parseval, gridMass]
    field_simp
  have h3 : h ^ 2 * ∑ x, ‖F x‖ ^ 2 ≤ Real.exp ρ ^ 2 * (h ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
    rw [mul_left_comm, Finset.mul_sum (a := Real.exp ρ ^ 2)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hF x) (sq_nonneg _)
  have hf0 : 0 ≤ h ^ 2 * ∑ x, ‖f x‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  unfold dualNorm
  rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le,
    Real.sq_sqrt hR.le, Real.sq_sqrt hf0]
  refine h1.trans ((le_of_eq h2).trans ?_)
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hA.le hR.le)).trans (le_of_eq ?_)
  ring

/-- The point dual bound in (21.3) [eq:W27], for a source and for the evaluation at a site
(§21.6 [sub:propagate-6]). -/
theorem dual_point : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h m : ℝ), 0 < h → h ≤ 1 / 2 →
    1 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 → ∀ z : Site N,
    dualNorm h m (pointMass h z) ≤ C * Real.sqrt (1 + Real.log (1 / h)) ∧
      ∀ g : Site N → ℂ, ‖g z‖ ≤ C * Real.sqrt (1 + Real.log (1 / h)) *
        Real.sqrt (wForm (h * N) (tiltW h 1 m) g) := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨Cd, hCd, Hd⟩ := tilt_delta
  refine ⟨Real.sqrt Cd, Real.sqrt_pos.mpr hCd, fun N _ h m hh hh' hN hm1 hm z => ?_⟩
  have hR : 0 < h * N := by linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw : ∀ k : Site N, 0 < tiltW h 1 m k := fun k =>
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hA hR)) ((HA N h m hh hh' hN hm1 hm).lower k)
  have hhat : ∀ k : Site N, ‖gridHat (pointMass h z) k‖ = ((h * N) ^ 2)⁻¹ := by
    intro k
    have e : gridHat (pointMass h z) k = ((N : ℂ) ^ 2)⁻¹ *
        (star (Anderson2D.Fourier.phase N k z) * ((h : ℂ) ^ 2)⁻¹) := by
      simp only [gridHat, pointMass, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    have hp : ‖Anderson2D.Fourier.phase N k z‖ = 1 := by
      simp [Anderson2D.Fourier.phase, ZMod.stdAddChar_apply]
    rw [e, norm_mul, norm_mul, norm_star, hp, norm_inv, norm_inv, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hh.le]
    field_simp
  have hdelta : wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) (pointMass h z) =
      ((h * N) ^ 2)⁻¹ * ∑ k : Site N, (tiltW h 1 m k)⁻¹ := by
    have hR0 : (h * N) ≠ 0 := hR.ne'
    unfold wForm
    simp only [hhat]
    rw [← Finset.sum_mul]
    field_simp
  have h1 : dualNorm h m (pointMass h z) ≤ Real.sqrt Cd * Real.sqrt (1 + Real.log (1 / h)) := by
    unfold dualNorm
    rw [← Real.sqrt_mul hCd.le, hdelta]
    exact Real.sqrt_le_sqrt (Hd N h m hh hh' hN hm1 hm)
  refine ⟨h1, fun g => ?_⟩
  have h2 := wForm_duality hh hw g (pointMass h z)
  have e : (h : ℂ) ^ 2 * ∑ x, star (g x) * pointMass h z x = star (g z) := by
    have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    simp only [pointMass, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  rw [e, norm_star] at h2
  refine h2.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)

end AndersonEdge.Annular
