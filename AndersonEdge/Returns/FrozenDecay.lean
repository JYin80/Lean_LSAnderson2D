module

public import AndersonEdge.Returns.FormConj
public import AndersonEdge.Returns.Elapsed
public import Anderson2D.Return.RootCorrect

/-!
# Decay and global tests at the frozen field (§§25.5, 25.6, 42.2)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Constants -/

/-- The constant `C₀` and the inequalities between powers of `u` and `e^t` that it gives. -/
private lemma numbers {c C clo p : ℝ} (hc : 0 < c) (hC : 0 < C) (hclo : 0 < clo) (hp : 0 < p) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ u t : ℝ, 1 ≤ u → C₀ * (1 + Real.log u) ≤ t / 1000 →
      1000 ≤ t ∧ 1 ≤ u ^ p ∧ u ^ p ≤ Real.exp t ∧ 4 * (u ^ p) ^ 2 * u ≤ c * Real.exp (t / 16) ∧
      8 * C * u ^ p * u ≤ Real.exp (7 * t / 16) ∧
      4 + p * Real.log u + 1 / clo ≤ Real.exp (t / 2) := by
  have a1 := abs_nonneg (Real.log (4 / c))
  have a2 := abs_nonneg (Real.log (8 * C))
  have a3 : 0 < 1 / clo := by positivity
  refine ⟨1 + 2 * p + |Real.log (4 / c)| + |Real.log (8 * C)| + 1 / clo, by linarith, ?_⟩
  intro u t hu h
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : 1 + 2 * p + |Real.log (4 / c)| + |Real.log (8 * C)| + 1 / clo +
      (Real.log u + 2 * (p * Real.log u)) ≤ t / 1000 := by
    refine le_trans ?_ h
    nlinarith [mul_nonneg a1 hL, mul_nonneg a2 hL, mul_nonneg a3.le hL]
  have hpL : 0 ≤ p * Real.log u := by positivity
  have ht : 1000 ≤ t := by linarith
  have eK : u ^ p = Real.exp (p * Real.log u) := by rw [Real.rpow_def_of_pos hu0, mul_comm]
  have eu : u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
  refine ⟨ht, Real.one_le_rpow hu hp.le, ?_, ?_, ?_, ?_⟩
  · rw [eK]
    exact Real.exp_le_exp.2 (by linarith)
  · have e : 4 * (u ^ p) ^ 2 * u =
        c * Real.exp (Real.log (4 / c) + (2 * (p * Real.log u) + Real.log u)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hu0, eK,
        ← Real.exp_natCast_mul]
      push_cast
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
    linarith [le_abs_self (Real.log (4 / c))]
  · have e : 8 * C * u ^ p * u =
        Real.exp (Real.log (8 * C) + (p * Real.log u + Real.log u)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hu0, eK]
      ring
    rw [e]
    refine Real.exp_le_exp.2 ?_
    linarith [le_abs_self (Real.log (8 * C))]
  · linarith [Real.add_one_le_exp (t / 2)]

/-- `log(eu) = 1 + log u`, and the exponents of `TestExp` turn the premise into a lower bound for
`t`. -/
private lemma premise {k : ℕ} {b τ α C₀ u t : ℝ} (hT : TestExp k b τ α) (hC : 1 ≤ C₀)
    (hu : 1 ≤ u) (h : C₀ * Real.log (Real.exp 1 * u) ≤ α * t) :
    C₀ * (1 + Real.log u) ≤ t / 1000 ∧ 0 < t ∧ 7 * τ ≤ 1 / 16 ∧ α ≤ 1 / 1000 := by
  have hu0 : 0 < u := by linarith
  rw [Real.log_mul (Real.exp_pos 1).ne' hu0.ne', Real.log_exp] at h
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  obtain ⟨hτ, hτ2⟩ := hT.test
  obtain ⟨hα, hα2⟩ := hT.cap
  have h1 : τ ≤ 1 / 1000 := by
    refine hτ2.trans ((min_le_right _ _).trans ?_)
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h2 : 0 < C₀ * (1 + Real.log u) := by positivity
  have ht : 0 < t := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.1 h0)
    linarith
  refine ⟨h.trans ?_, ht, by linarith, by linarith⟩
  have := mul_le_mul_of_nonneg_right (show α ≤ 1 / 1000 by linarith) ht.le
  linarith

/-! ### Changes -/

section Sites

variable {l : ℕ} [NeZero l]

/-- A change is real symmetric. -/
private lemma change_real {Δ : Matrix (Site l) (Site l) ℂ} {K X : ℝ} (h : FormChange Δ K X) :
    RealSym Δ := by
  obtain ⟨Z, B, rfl, -, hB⟩ := h
  refine transferSquares_rs_add ⟨?_, fun x z => ?_⟩ hB.real
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x
    simp
  · rw [diagonal_apply]
    split_ifs <;> simp

/-- The entries of a change are at most `3K`. -/
private lemma change_entry {Δ : Matrix (Site l) (Site l) ℂ} {K X : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X)
    (h : FormChange Δ K X) (x z : Site l) : ‖Δ x z‖ ≤ 3 * K := by
  obtain ⟨Z, B, rfl, hZ, hB⟩ := h
  have hX1 : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hKX : K * Real.exp (-X) ≤ K := by nlinarith
  have h1 : ‖B x z‖ ≤ K := (rootCorrect_entry hB.norm_le (by positivity) x z).trans hKX
  have h2 : |Z x| ≤ 1 + K := by
    have h3 := hZ (Pi.single x 1)
    have e1 : ∑ y, Z y * ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = Z x := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have e2 : ∑ y, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have e3 : (star (Pi.single x (1 : ℂ) : Site l → ℂ) ⬝ᵥ
        (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ Pi.single x 1)).re ≤ 4 := by
      rw [mulVec_single_one, Pi.star_single, star_one, single_one_dotProduct]
      have : 0 ≤ (hopping l x x).re := by
        simp only [hopping, of_apply]
        split_ifs <;> norm_num
      simpa using this
    rw [e1, e2] at h3
    linarith
  rw [Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖(diagonal (fun x => ((Z x : ℝ) : ℂ)) : Matrix (Site l) (Site l) ℂ) x z‖ ≤ 1 + K := by
    rw [diagonal_apply]
    split_ifs
    · rw [Complex.norm_real]
      exact h2
    · rw [norm_zero]
      linarith
  linarith

/-- An entry of a product of three matrices with the bound `r` on each term. -/
private lemma triple_le (P D Q : Matrix (Site l) (Site l) ℂ) (x z : Site l) {r : ℝ}
    (h : ∀ w w', ‖P x w * D w w' * Q w' z‖ ≤ r) : ‖(P * D * Q) x z‖ ≤ ((l : ℝ) ^ 2) ^ 2 * r := by
  have hc : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
    rw [Finset.card_univ, show Fintype.card (Site l) = Fintype.card (ZMod l × ZMod l) from rfl,
      Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have e : (P * D * Q) x z = ∑ w', ∑ w, P x w * D w w' * Q w' z := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((l : ℝ) ^ 2 * r) fun w' _ => ?_).trans (le_of_eq ?_)
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ r fun w _ => h w w').trans (le_of_eq ?_)
    rw [nsmul_eq_mul, hc]
  · rw [nsmul_eq_mul, hc]
    ring

/-- The lower bound for the volume from the mass of one cell. -/
private lemma volume_lower {d : RespData l} (cg : CellGrid l) {clo t X α : ℝ} (hm : 0 < d.m)
    (hβ : d.β = Real.exp (-(t + X)) / d.m) (hν : ∀ x, ‖d.ν x‖ ≤ Real.exp (α * t))
    (hc : ∀ I, clo ≤ cg.cellMass d.mass I) :
    clo * d.m ^ 2 * Real.exp ((1 - 2 * α) * t + X) ≤ (l : ℝ) ^ 2 := by
  have hh : d.h = Real.exp (-(t + X)) / d.m ^ 2 := by
    rw [RespData.h, hβ, div_div, sq]
  have hh0 : 0 < d.h := by rw [hh]; positivity
  have h1 : ∀ a, d.mass a ≤ d.h * Real.exp (α * t) ^ 2 := fun a => by
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hν a)) 2
  have h2 : cg.cellMass d.mass (cg.cell 0) ≤ (l : ℝ) ^ 2 * (d.h * Real.exp (α * t) ^ 2) := by
    have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
      rw [Finset.card_univ, show Fintype.card (Site l) = Fintype.card (ZMod l × ZMod l) from rfl,
        Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [CellGrid.cellMass]
    refine (Finset.sum_le_card_nsmul _ _ (d.h * Real.exp (α * t) ^ 2) fun a _ => ?_).trans
      (le_of_eq ?_)
    · split_ifs
      · exact h1 a
      · positivity
    · rw [nsmul_eq_mul, hcard]
  have h3 := (hc (cg.cell 0)).trans h2
  rw [hh, ← Real.exp_natCast_mul] at h3
  have e : Real.exp (-(t + X)) * Real.exp (((2 : ℕ) : ℝ) * (α * t)) *
      Real.exp ((1 - 2 * α) * t + X) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  have h4 := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ d.m ^ 2 * Real.exp ((1 - 2 * α) * t + X) by positivity)
  calc _ = clo * (d.m ^ 2 * Real.exp ((1 - 2 * α) * t + X)) := by ring
    _ ≤ _ := h4
    _ = (l : ℝ) ^ 2 * (Real.exp (-(t + X)) * Real.exp (((2 : ℕ) : ℝ) * (α * t)) *
        Real.exp ((1 - 2 * α) * t + X)) := by field_simp
    _ = _ := by rw [e, mul_one]

/-! ### The kernel bound in elapsed time -/

/-- The norm of a sum of two signed parts. -/
private lemma norm_sum_le' {B₁ B₂ : Matrix (Site l) (Site l) ℂ} {s : ℝ} (h₁ : OpNormLe B₁ s)
    (h₂ : OpNormLe B₂ s) : OpNormLe (B₁ + B₂) (4 * s) := by
  intro v
  have h1 := h₁ v
  have h2 := h₂ v
  have h0 : 0 ≤ s ^ 2 * ∑ a, ‖v a‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  calc _ ≤ ∑ a, (2 * ‖(B₁ *ᵥ v) a‖ ^ 2 + 2 * ‖(B₂ *ᵥ v) a‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [add_mulVec, Pi.add_apply]
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((B₁ *ᵥ v) a) ((B₂ *ᵥ v) a)) 2
        nlinarith [sq_nonneg (‖(B₁ *ᵥ v) a‖ - ‖(B₂ *ᵥ v) a‖)]
    _ = 2 * (∑ a, ‖(B₁ *ᵥ v) a‖ ^ 2) + 2 * (∑ a, ‖(B₂ *ᵥ v) a‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 16 * (s ^ 2 * ∑ a, ‖v a‖ ^ 2) := by linarith
    _ = _ := by ring

/-- The pencil with a change restored, in the form of `formConj_kernel_sharp`. -/
private lemma pencil_form {M B₁ B₂ : Matrix (Site l) (Site l) ℂ} {Z₁ Z₂ : Site l → ℝ} {E β : ℝ}
    {ν : Site l → ℂ} (h : M - hopping l = diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + B₁) :
    fieldPencil (M + (diagonal (fun x => ((Z₂ x : ℝ) : ℂ)) + B₂)) E β ν =
      fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + (B₁ + B₂)) E 1 (fun x => (β : ℂ) * ν x) := by
  have e2 : M = hopping l + (diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + B₁) := by
    rw [← h]; abel
  have e3 : diagonal (fun x => ((Z₁ x + Z₂ x : ℝ) : ℂ)) =
      (diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + diagonal (fun x => ((Z₂ x : ℝ) : ℂ)) :
        Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_add]
    congr 1
    ext x
    push_cast
    ring
  have e4 : (β : ℂ) • diagonal ν = ((1 : ℝ) : ℂ) • diagonal (fun x => (β : ℂ) * ν x) := by
    rw [Complex.ofReal_one, one_smul, ← diagonal_smul]
    rfl
  rw [fieldPencil, fieldPencil, respHam, e3, e4, e2]
  abel

set_option maxHeartbeats 400000 in
-- about 25 side conditions of the kernel bound are proved in one context
/-- The kernel bound at `κ = 4Ke^{−X}`, `a = βe^{−7τt}`, `ϱ = Ke^{X/2}` with the slope
`e^{−9t/8}e^{−X/2}`. -/
private lemma decay_core {c C clo K u t X θ α p E β : ℝ} (hC : 0 < C) (hclo : 0 < clo)
    (H : ∀ (κ a q ϱ E : ℝ), 0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → 1 ≤ ϱ →
      q * Real.sqrt κ ≤ c * a → q * ϱ * κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
      ∀ (Z₁ Z₂ : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ), PotForm κ Z₁ → PotForm κ Z₂ →
      RealSym B → OpNormLe B κ → (∀ x z, ϱ < (torusDist x z : ℝ) → B x z = 0) →
      ∀ ζ : Site l → ℂ, (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) → ∀ x y : Site l,
        ‖(fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ)⁻¹ x y‖ ≤
          C * (κ / a) * (1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ)) *
            Real.exp (-(q * torusDist x y)))
    (hu : 1 ≤ u) (hKu : K = u ^ p) (hK : 1 ≤ K) (ht : 1000 ≤ t) (hX : 0 ≤ X)
    (hXt : X ≤ Real.exp (t / 2)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 16) (hα : α ≤ 1 / 1000)
    (n1 : 4 * K ^ 2 * u ≤ c * Real.exp (t / 16)) (n2 : 8 * C * K * u ≤ Real.exp (7 * t / 16))
    (n3 : 4 + p * Real.log u + 1 / clo ≤ Real.exp (t / 2)) (hβ : β = Real.exp (-(t + X)) / u)
    (hE : 4 - Real.exp (-X) ≤ E) (hE4 : E ≤ 4)
    (hl : clo * u ^ 2 * Real.exp ((1 - 2 * α) * t + X) ≤ (l : ℝ) ^ 2)
    {M Δ : Matrix (Site l) (Site l) ℂ} (hM : FormChange (M - hopping l) K X)
    (hΔ : FormChange Δ K X) (ν : Site l → ℂ) (hν : ∀ x, Real.exp (-(θ * t)) ≤ (ν x).im)
    (hν2 : ∀ x, ‖ν x‖ ≤ Real.exp (θ * t)) (x z : Site l) :
    ‖(fieldPencil (M + Δ) E β ν)⁻¹ x z‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist x z)) := by
  obtain ⟨Z₁, B₁, e1, hZ₁, hB₁⟩ := hM
  obtain ⟨Z₂, B₂, rfl, hZ₂, hB₂⟩ := hΔ
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < K := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  have hX1 : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hX0 := Real.exp_pos (-X)
  have hKX : Real.exp (-X) ≤ K * Real.exp (-X) := by nlinarith
  rw [pencil_form e1]
  set κ := 4 * K * Real.exp (-X) with hκ
  set a := β * Real.exp (-(θ * t)) with ha
  set q := Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) with hq
  have hκ0 : 0 < κ := by positivity
  have ha0 : 0 < a := by positivity
  have ht0 : 0 ≤ θ * t := mul_nonneg hθ0 (by linarith)
  have hθt : θ * t ≤ t / 16 := by nlinarith
  have hβle : β * Real.exp (θ * t) ≤ Real.exp (-X) := by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ hu0, ← Real.exp_add]
    calc _ ≤ Real.exp (-X) * 1 := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hX0.le
  have hκX : Real.exp (-X) ≤ κ := by rw [hκ]; nlinarith
  have haκ : a ≤ κ := by
    refine le_trans ?_ (hβle.trans hκX)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hβ0.le
  have hq1 : q ≤ 1 := by
    rw [hq, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hXX : Real.exp (-(X / 2)) * Real.exp (-(X / 2)) = Real.exp (-X) := by
    rw [← Real.exp_add]; congr 1; ring
  have hϱ : Real.exp (-(X / 2)) * Real.exp (X / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  -- the slope condition
  have slope : 4 * K ^ 2 * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) ≤ c * a := by
    have h1 : 4 * K ^ 2 ≤ c * Real.exp (t / 16) / u := by rwa [le_div_iff₀ hu0]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have hc : 0 < c := by
      by_contra h0
      have h2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (Real.exp_pos (t / 16)).le
      have : 0 < 4 * K ^ 2 * u := by positivity
      linarith
    have h3 : Real.exp (t / 16) * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) ≤
        Real.exp (-(t + X)) * Real.exp (-(θ * t)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [ha, hβ]
    calc _ = c / u * (Real.exp (t / 16) * (Real.exp (-(9 * t / 8)) * Real.exp (-X))) := by ring
      _ ≤ c / u * (Real.exp (-(t + X)) * Real.exp (-(θ * t))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hs : Real.sqrt κ ≤ 2 * K * Real.exp (-(X / 2)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc κ = 4 * K * Real.exp (-X) := hκ
      _ ≤ 4 * K ^ 2 * Real.exp (-X) := by
        refine mul_le_mul_of_nonneg_right ?_ hX0.le
        nlinarith
      _ = _ := by rw [← hXX]; ring
  have s1 : q * Real.sqrt κ ≤ c * a := by
    refine le_trans ?_ slope
    calc q * Real.sqrt κ ≤ q * (2 * K * Real.exp (-(X / 2))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * K * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) := by rw [← hXX, hq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have s2 : q * (K * Real.exp (X / 2)) * κ ≤ c * a := by
    refine le_trans (le_of_eq ?_) slope
    calc _ = 4 * K ^ 2 * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) *
          (Real.exp (-(X / 2)) * Real.exp (X / 2)) := by rw [hq, hκ]; ring
      _ = _ := by rw [hϱ, mul_one]
  have pot : ∀ Z : Site l → ℝ, PotForm (K * Real.exp (-X)) Z → PotForm κ Z := fun Z hZ f => by
    refine (hZ f).trans ?_
    have : K * Real.exp (-X) ≤ κ := by rw [hκ]; nlinarith
    have := mul_le_mul_of_nonneg_right this
      (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖f x‖)
    linarith
  have hBB : OpNormLe (B₁ + B₂) κ := by
    rw [hκ, mul_assoc]
    exact norm_sum_le' hB₁.norm_le hB₂.norm_le
  have key := H κ a q (K * Real.exp (X / 2)) E ha0 haκ (by positivity) hq1
    (one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by linarith))) s1 s2 (by linarith) hE4
    Z₁ Z₂ (B₁ + B₂) (pot _ hZ₁) (pot _ hZ₂) (transferSquares_rs_add hB₁.real hB₂.real) hBB
    (fun x z h => by rw [Matrix.add_apply, hB₁.range_le x z h, hB₂.range_le x z h, add_zero])
    (fun x => (β : ℂ) * ν x)
    (fun x => by
      rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hβ0]
      exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hν2 x)) hβ0.le).trans
        (hβle.trans hκX))
    (fun x => by
      rw [Complex.im_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (hν x) hβ0.le) x z
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  -- the prefactor
  have p1 : κ / a ≤ 4 * K * u * Real.exp (17 * t / 16) := by
    rw [div_le_iff₀ ha0, ha, hβ]
    have h1 : Real.exp (-X) ≤ Real.exp (17 * t / 16) * (Real.exp (-(t + X)) *
        Real.exp (-(θ * t))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc κ ≤ 4 * K * (Real.exp (17 * t / 16) * (Real.exp (-(t + X)) * Real.exp (-(θ * t)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have p2 : |Real.log κ| ≤ 3 + p * Real.log u + X := by
    have e : Real.log κ = Real.log 4 + p * Real.log u - X := by
      rw [hκ, Real.log_mul (by positivity) hX0.ne', Real.log_exp,
        Real.log_mul (by norm_num) hK0.ne', hKu, Real.log_rpow hu0]
      ring
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h5 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have h6 : 0 ≤ p * Real.log u := by
      rw [← Real.log_rpow hu0, ← hKu]
      exact Real.log_nonneg hK
    rw [e]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have p3 : 1 / ((l : ℝ) ^ 2 * κ) ≤ 1 / clo := by
    refine one_div_le_one_div_of_le hclo ?_
    have h1 : 1 ≤ Real.exp ((1 - 2 * α) * t + X) * Real.exp (-X) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 : 1 ≤ u ^ 2 * (4 * K) := by nlinarith
    calc clo = clo * (1 * 1) := by ring
      _ ≤ clo * ((u ^ 2 * (4 * K)) * (Real.exp ((1 - 2 * α) * t + X) * Real.exp (-X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 zero_le_one (by positivity)) hclo.le
      _ = clo * u ^ 2 * Real.exp ((1 - 2 * α) * t + X) * κ := by rw [hκ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hκ0.le
  have p4 : 1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ) ≤ 2 * Real.exp (t / 2) := by linarith
  calc C * (κ / a) * (1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ))
      ≤ C * (4 * K * u * Real.exp (17 * t / 16)) * (2 * Real.exp (t / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left p1 hC.le) p4 (by positivity) (by positivity)
    _ = 8 * C * K * u * (Real.exp (17 * t / 16) * Real.exp (t / 2)) := by ring
    _ ≤ Real.exp (7 * t / 16) * (Real.exp (17 * t / 16) * Real.exp (t / 2)) :=
        mul_le_mul_of_nonneg_right n2 (by positivity)
    _ = Real.exp (2 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-! ### Consequences of the hypotheses of a return -/

/-- The error of a far coupling: `l⁴` terms, the entries `6K`, two resolvents `e^{2t}`, and the
decay `e^{−R}`. -/
private lemma far_error {K t R : ℝ} (hK : 0 ≤ K) (hKt : K ≤ Real.exp t)
    (hl : Real.log ((l : ℝ) ^ 2) ≤ Real.exp (t / 2)) :
    ((l : ℝ) ^ 2) ^ 2 * (Real.exp (2 * t) * Real.exp (-R) * (6 * K) * Real.exp (2 * t)) ≤
      Real.exp (2 * Real.exp (t / 2) + 5 * t + 5 - R) := by
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have h1 : ((l : ℝ) ^ 2) ^ 2 ≤ Real.exp (2 * Real.exp (t / 2)) := by
    have := pow_le_pow_left₀ hl0.le ((Real.log_le_iff_le_exp hl0).1 hl) 2
    rwa [← Real.exp_natCast_mul] at this
  have h2 : 6 * K ≤ Real.exp (5 + t) := by
    rw [Real.exp_add]
    have := Real.add_one_le_exp (5 : ℝ)
    exact mul_le_mul (by linarith) hKt hK (Real.exp_pos _).le
  calc _ ≤ Real.exp (2 * Real.exp (t / 2)) *
        (Real.exp (2 * t) * Real.exp (-R) * Real.exp (5 + t) * Real.exp (2 * t)) := by gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Sites

/-- The facts of a return used below, with one constant `C₀` for all of them: the decay at every
field with `Im ν' ≥ e^{−7τt}` and `|ν'| ≤ e^{7τt}`, for every change. -/
private lemma return_facts {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      1000 ≤ t ∧ 7 * τ ≤ 1 / 16 ∧ 1 ≤ d.m ^ Cpol ∧ d.m ^ Cpol ≤ Real.exp t ∧
      (∀ Δ : Matrix (Site l) (Site l) ℂ, FormChange Δ (d.m ^ Cpol) X →
        ∀ ν' : Site l → ℂ, (∀ x, Real.exp (-(7 * τ * t)) ≤ (ν' x).im) →
        (∀ x, ‖ν' x‖ ≤ Real.exp (7 * τ * t)) → ∀ x z,
          ‖(fieldPencil (H + Δ) E d.β ν')⁻¹ x z‖ ≤ Real.exp (2 * t) *
            Real.exp (-(Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist x z))) := by
  obtain ⟨c, C, hc, hC, H0⟩ := formConj_kernel_sharp
  obtain ⟨C₀, h1, hn⟩ := numbers hc hC hF.mass.1 hF.pol
  refine ⟨C₀, h1, ?_⟩
  intro An b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp h
  obtain ⟨g1, g2, g3, g4⟩ := premise hT h1 hm hp
  obtain ⟨n0, nK, nKt, n1, n2, n3⟩ := hn d.m t hm g1
  refine ⟨n0, g3, nK, nKt, fun Δ hΔ ν' hν hν2 => ?_⟩
  have hy : ∀ x, 0 < d.y x := h.root.2.2
  have hcap : ∀ x, ‖d.ν x‖ ≤ Real.exp (α * t) := fun x => by
    have h2 := h.pre.2.1 x x x
    have h3 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
    linarith [norm_nonneg (d.G x x)]
  exact decay_core hC hF.mass.1 (H0 l) hm rfl nK n0 h.shift.1 h.shift.2
    (by have := hT.test.1; linarith) g3 g4 n1 n2 n3 h.width h.energy.1 h.energy.2
    (volume_lower cg h.size_pos h.width hcap fun I => (h.mass I).1) h.native hΔ ν' hν hν2

section Point

variable {l : ℕ} [NeZero l] {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
  {cg : CellGrid l} {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
  {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
  {q Hn An b τ α t X K κ : ℝ}

/-- The cap before the return: `|ν_x| ≤ e^{αt}`, `y_x ≥ e^{−αt}`, `|G_xz| ≤ e^{αt}` and
`G_xx = ν_x`. -/
private lemma cap_facts
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) :
    (∀ x, ‖d.ν x‖ ≤ Real.exp (α * t)) ∧ (∀ x, Real.exp (-(α * t)) ≤ (d.ν x).im) ∧
      (∀ x z, ‖d.G x z‖ ≤ Real.exp (α * t)) ∧ ∀ x, d.G x x = d.ν x := by
  have hy : ∀ x, 0 < d.y x := h.root.2.2
  have hc := h.pre.2.1
  refine ⟨fun x => ?_, fun x => ?_, fun x z => ?_, fun x => ?_⟩
  · have h3 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
    linarith [hc x x x, norm_nonneg (d.G x x)]
  · have h2 : 1 / d.y x ≤ Real.exp (α * t) := by
      linarith [hc x x x, norm_nonneg (d.G x x), norm_nonneg (d.ν x)]
    rw [Real.exp_neg]
    refine (inv_le_comm₀ (hy x) (Real.exp_pos _)).1 ?_
    rwa [← one_div]
  · have h3 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
    linarith [hc x x z, norm_nonneg (d.ν x)]
  · rw [h.resolvent, ← h.root.2.1 x]

/-- The frozen resolvent is the inverse of an invertible pencil. -/
private lemma gB_facts
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ)
    {Δ : Matrix (Site l) (Site l) ℂ} (hΔ : RealSym Δ) :
    IsUnit (fieldPencil (H + Δ) E d.β d.ν).det ∧
      gB d Δ = (fieldPencil (H + Δ) E d.β d.ν)⁻¹ := by
  have hβ : 0 < d.β := by rw [h.width]; exact div_pos (Real.exp_pos _) h.size_pos
  have hH : RealSym H := by
    have := transferSquares_rs_add (Probe.realSym_hopping (l := l)) (change_real h.native)
    rwa [add_sub_cancel] at this
  exact ⟨(pencil_inv_le (transferSquares_rs_add hH hΔ) hβ (Real.exp_pos _) (cap_facts h).2.1).1,
    rootCorrect_gB_eq h.root.1 h.resolvent Δ⟩

/-- The resolvent identity between two changes. -/
private lemma gB_diff
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ)
    {Δ Δ' : Matrix (Site l) (Site l) ℂ} (hΔ : RealSym Δ) (hΔ' : RealSym Δ') :
    gB d Δ - gB d Δ' = gB d Δ * (Δ' - Δ) * gB d Δ' := by
  obtain ⟨u1, e1⟩ := gB_facts h hΔ
  obtain ⟨u2, e2⟩ := gB_facts h hΔ'
  rw [e1, e2, transferSquares_resolvent _ _ u1 u2]
  congr 2
  simp only [fieldPencil]
  abel

/-- The change of one component is a change. -/
private lemma patch_form (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ)
    (I : Fin cg.k₁ × Fin cg.k₂) : FormChange (Δc I) K X := by
  obtain ⟨-, Z, B, e, h1, h2, -⟩ := h.change I
  exact ⟨Z, B, e, h1, h2⟩

/-- No change is a change, and its resolvent is `G`. -/
private lemma gB_zero (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) :
    gB d 0 = d.G := by
  rw [gB, add_zero, h.resolvent, nonsing_inv_nonsing_inv _ h.root.1]

omit [NeZero l] in
/-- The zero matrix is real symmetric. -/
private lemma zero_real : RealSym (0 : Matrix (Site l) (Site l) ℂ) :=
  ⟨isHermitian_zero, fun _ _ => by simp⟩

omit [NeZero l] in
/-- The decay of the frozen resolvent with the slope `e^{−5t/4}e^{−X/2}` and beyond a distance. -/
private lemma decay_far {G : Matrix (Site l) (Site l) ℂ} {R r : ℝ}
    (hG : ∀ x z, ‖G x z‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)))
    (hR : R = r * Real.exp (-(5 * t / 4))) {x z : Site l}
    (h : r * Real.exp (X / 2) ≤ (torusDist x z : ℝ)) :
    ‖G x z‖ ≤ Real.exp (2 * t) * Real.exp (-R) := by
  refine (hG x z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (Real.exp_pos _).le)
  have e : Real.exp (-(X / 2)) * Real.exp (X / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  calc R = Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * (r * Real.exp (X / 2)) := by
        rw [hR]
        linear_combination (-(r * Real.exp (-(5 * t / 4)))) * e
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The rows and columns of the cell `I`, from the decay. -/
private lemma agree_core
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) (ht : 1000 ≤ t)
    (hK : 1 ≤ K) (hKt : K ≤ Real.exp t)
    (hD : ∀ Δ : Matrix (Site l) (Site l) ℂ, FormChange Δ K X → ∀ x z,
      ‖gB d Δ x z‖ ≤ Real.exp (2 * t) *
        Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)))
    (I : Fin cg.k₁ × Fin cg.k₂) {x : Site l} (hx : x ∈ Probe.cellSet cg I) (z : Site l) :
    ‖gB d Δall x z - gB d (Δc I) x z‖ ≤ Real.exp (-Real.exp (2 * t)) ∧
      ‖gB d Δall z x - gB d (Δc I) z x‖ ≤ Real.exp (-Real.exp (2 * t)) := by
  have hI := patch_form h I
  have rI := change_real hI
  have rA := change_real h.change_all
  have hle : ∀ Δ : Matrix (Site l) (Site l) ℂ, FormChange Δ K X → ∀ x z,
      ‖gB d Δ x z‖ ≤ Real.exp (2 * t) := fun Δ hΔ x z => by
    refine (hD Δ hΔ x z).trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  set R := Real.exp (4 * t) * Real.exp (-(5 * t / 4)) with hR
  have hRt : 2 * Real.exp (t / 2) + 5 * t + 5 - R ≤ -Real.exp (2 * t) := by
    have e : R = Real.exp (2 * t) * Real.exp (3 * t / 4) := by
      rw [hR, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 : 10 ≤ Real.exp (3 * t / 4) := by linarith [Real.add_one_le_exp (3 * t / 4)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * t)).le
    have h3 : Real.exp (t / 2) ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.add_one_le_exp (2 * t)]
  have hzero : ∀ w w', (torusDist x w : ℝ) ≤ Real.exp (4 * t) * Real.exp (X / 2) →
      Δall w w' = Δc I w w' := fun w w' hw =>
    h.agree I w w' ⟨x, hx, by rwa [transferSquares_torusDist_comm]⟩
  have ent : ∀ w w', ‖Δall w w' - Δc I w w'‖ ≤ 6 * K := fun w w' => by
    refine (norm_sub_le _ _).trans ?_
    linarith [change_entry hK h.shift.1 h.change_all w w', change_entry hK h.shift.1 hI w w']
  have hK0 : 0 ≤ K := by linarith
  have fin : ((l : ℝ) ^ 2) ^ 2 * (Real.exp (2 * t) * Real.exp (-R) * (6 * K) * Real.exp (2 * t)) ≤
      Real.exp (-Real.exp (2 * t)) :=
    (far_error hK0 hKt h.volume).trans (Real.exp_le_exp.2 hRt)
  constructor
  · have e : gB d Δall x z - gB d (Δc I) x z =
        -((gB d (Δc I) * (Δall - Δc I) * gB d Δall) x z) := by
      rw [← gB_diff h rI rA, Matrix.sub_apply, neg_sub]
    rw [e, norm_neg]
    refine (triple_le _ _ _ x z fun w w' => ?_).trans fin
    rw [norm_mul, norm_mul, Matrix.sub_apply]
    by_cases hw : (torusDist x w : ℝ) ≤ Real.exp (4 * t) * Real.exp (X / 2)
    · rw [hzero w w' hw, sub_self, norm_zero, mul_zero, zero_mul]
      positivity
    · exact mul_le_mul (mul_le_mul (decay_far (hD _ hI) hR (not_le.1 hw).le) (ent w w')
        (norm_nonneg _) (by positivity)) (hle _ h.change_all _ _) (norm_nonneg _) (by positivity)
  · have e : gB d Δall z x - gB d (Δc I) z x =
        (gB d Δall * (Δc I - Δall) * gB d (Δc I)) z x := by
      rw [← gB_diff h rA rI, Matrix.sub_apply]
    rw [e]
    refine (triple_le _ _ _ z x fun w w' => ?_).trans fin
    rw [norm_mul, norm_mul, Matrix.sub_apply, norm_sub_rev, transferSquares_symm rA w w',
      transferSquares_symm rI w w']
    by_cases hw : (torusDist x w' : ℝ) ≤ Real.exp (4 * t) * Real.exp (X / 2)
    · rw [hzero w' w hw, sub_self, norm_zero, mul_zero, zero_mul]
      positivity
    · have h1 : ‖gB d (Δc I) w' x‖ ≤ Real.exp (2 * t) * Real.exp (-R) :=
        decay_far (hD _ hI) hR (by rw [transferSquares_torusDist_comm]; exact (not_le.1 hw).le)
      calc _ ≤ Real.exp (2 * t) * (6 * K) * (Real.exp (2 * t) * Real.exp (-R)) :=
            mul_le_mul (mul_le_mul (hle _ h.change_all _ _) (ent w' w) (norm_nonneg _)
              (Real.exp_pos _).le) h1 (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- Off the sites within `10e^{3t}` scaled units of the support of one component, its frozen
resolvent is `G` up to `e^{−2τt}/8`. -/
private lemma off_support
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) (ht : 1000 ≤ t)
    (hτ : 7 * τ ≤ 1 / 16) (hα : α ≤ 1) (hK : 1 ≤ K) (hKt : K ≤ Real.exp t)
    (hD : ∀ Δ : Matrix (Site l) (Site l) ℂ, FormChange Δ K X → ∀ x z,
      ‖gB d Δ x z‖ ≤ Real.exp (2 * t) *
        Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)))
    (I : Fin cg.k₁ × Fin cg.k₂) {x z : Site l}
    (hx : (¬∃ s ∈ Sc I, (torusDist x s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)) ∨
      ¬∃ s ∈ Sc I, (torusDist z s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)) :
    ‖gB d (Δc I) x z - d.G x z‖ ≤ Real.exp (-(2 * τ * t)) / 8 := by
  have hI := patch_form h I
  have rI := change_real hI
  have hsup := (h.change I).1
  have hK0 : 0 ≤ K := by linarith
  have hG : ∀ x z, ‖d.G x z‖ ≤ Real.exp (2 * t) := fun x z =>
    ((cap_facts h).2.2.1 x z).trans (Real.exp_le_exp.2 (by nlinarith))
  have ent : ∀ w w', ‖Δc I w w'‖ ≤ 6 * K := fun w w' => by
    linarith [change_entry hK h.shift.1 hI w w']
  set R := 10 * Real.exp (3 * t) * Real.exp (-(5 * t / 4)) with hR
  have hRt : 2 * Real.exp (t / 2) + 5 * t + 5 - R ≤ -(2 * τ * t) - 3 := by
    have e : R = 10 * Real.exp (7 * t / 4) := by
      rw [hR, mul_assoc, ← Real.exp_add]; congr 2; ring
    have h3 : Real.exp (t / 2) ≤ Real.exp (7 * t / 4) := Real.exp_le_exp.2 (by linarith)
    have h4 : 2 * τ * t ≤ t := by nlinarith
    linarith [Real.add_one_le_exp (7 * t / 4)]
  have fin : ((l : ℝ) ^ 2) ^ 2 * (Real.exp (2 * t) * Real.exp (-R) * (6 * K) * Real.exp (2 * t)) ≤
      Real.exp (-(2 * τ * t)) / 8 := by
    refine ((far_error hK0 hKt h.volume).trans (Real.exp_le_exp.2 hRt)).trans ?_
    rw [Real.exp_sub]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) ?_
    have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [e3]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  rcases hx with hx | hz
  · have e : gB d (Δc I) x z - d.G x z = (gB d (Δc I) * (0 - Δc I) * d.G) x z := by
      rw [← gB_zero h, ← gB_diff h rI zero_real, Matrix.sub_apply]
    rw [e]
    refine (triple_le _ _ _ x z fun w w' => ?_).trans fin
    rw [norm_mul, norm_mul, zero_sub, Matrix.neg_apply, norm_neg]
    by_cases hw : w ∈ Sc I
    · refine mul_le_mul (mul_le_mul (decay_far (hD _ hI) hR ?_) (ent w w')
        (norm_nonneg _) (by positivity)) (hG _ _) (norm_nonneg _) (by positivity)
      by_contra h0
      exact hx ⟨w, hw, (not_le.1 h0).le⟩
    · rw [hsup w w' (Or.inl hw), norm_zero, mul_zero, zero_mul]
      positivity
  · have e : gB d (Δc I) x z - d.G x z = -((d.G * (Δc I - 0) * gB d (Δc I)) x z) := by
      rw [← gB_zero h, ← gB_diff h zero_real rI, Matrix.sub_apply, neg_sub]
    rw [e, norm_neg]
    refine (triple_le _ _ _ x z fun w w' => ?_).trans fin
    rw [norm_mul, norm_mul, sub_zero]
    by_cases hw : w' ∈ Sc I
    · have h1 : ‖gB d (Δc I) w' z‖ ≤ Real.exp (2 * t) * Real.exp (-R) := by
        refine decay_far (hD _ hI) hR ?_
        rw [transferSquares_torusDist_comm]
        by_contra h0
        exact hz ⟨w', hw, (not_le.1 h0).le⟩
      calc _ ≤ Real.exp (2 * t) * (6 * K) * (Real.exp (2 * t) * Real.exp (-R)) :=
            mul_le_mul (mul_le_mul (hG _ _) (ent w w') (norm_nonneg _) (Real.exp_pos _).le) h1
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hsup w w' (Or.inr hw), norm_zero, mul_zero, zero_mul]
      positivity

/-- The tests for one component with the factors `7/8` and `9/8`. -/
private lemma tests_one
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ)
    (hT : TestExp k b τ α) (ht : 1000 ≤ t) (hτ : 7 * τ ≤ 1 / 16) (hK : 1 ≤ K)
    (hKt : K ≤ Real.exp t)
    (hD : ∀ Δ : Matrix (Site l) (Site l) ℂ, FormChange Δ K X → ∀ x z,
      ‖gB d Δ x z‖ ≤ Real.exp (2 * t) *
        Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)))
    (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l) :
    7 / 8 * Real.exp (-(2 * τ * t)) ≤ (gB d (Δc I) x x).im ∧
      ∀ z, ‖gB d (Δc I) x z‖ ≤ 9 / 8 * Real.exp (5 * τ * t) := by
  have hτ0 := hT.test.1
  have hατ := hT.cap.2
  obtain ⟨-, c2, c3, c4⟩ := cap_facts h
  have t0 : 0 < t := by linarith
  have hττ : 0 < τ * t := mul_pos hτ0 t0
  have hατt : α * t ≤ τ / 100 * t := mul_le_mul_of_nonneg_right hατ t0.le
  have b1 : Real.exp (α * t) ≤ Real.exp (5 * τ * t) := Real.exp_le_exp.2 (by nlinarith)
  have b2 : Real.exp (-(2 * τ * t)) ≤ Real.exp (-(α * t)) := Real.exp_le_exp.2 (by nlinarith)
  have b3 : Real.exp (-(2 * τ * t)) ≤ Real.exp (5 * τ * t) := Real.exp_le_exp.2 (by nlinarith)
  have b4 := Real.exp_pos (-(2 * τ * t))
  have off := fun {x z : Site l} => off_support h ht hτ (by linarith) hK hKt hD I (x := x) (z := z)
  by_cases hx : ∃ s ∈ Sc I, (torusDist x s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)
  · obtain ⟨s1, s2⟩ := h.success I x hx
    refine ⟨by linarith, fun z => ?_⟩
    by_cases hz : ∃ s ∈ Sc I, (torusDist z s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)
    · linarith [s2 z hz]
    · have h1 := norm_le_norm_add_norm_sub' (gB d (Δc I) x z) (d.G x z)
      linarith [off (x := x) (Or.inr hz), c3 x z]
  · constructor
    · have h1 := (Complex.abs_im_le_norm (gB d (Δc I) x x - d.G x x)).trans (off (Or.inl hx))
      rw [Complex.sub_im, c4 x] at h1
      linarith [(abs_le.1 h1).1, c2 x]
    · intro z
      have h1 := norm_le_norm_add_norm_sub' (gB d (Δc I) x z) (d.G x z)
      linarith [off (Or.inl hx) (z := z), c3 x z]

end Point

/-! ### The statements -/

/-- (25.6) [eq:G100] and (42.4) [eq:L38]: for every change `Δ` of the form `FormChange` restored at
the frozen field, `|G^b_xz| ≤ e^{2t}exp(−e^{−5t/4}e^{−X/2}|x−z|)`. -/
theorem frozen_decay {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ Δ : Matrix (Site l) (Site l) ℂ, FormChange Δ (d.m ^ Cpol) X → ∀ x z,
        ‖gB d Δ x z‖ ≤ Real.exp (2 * t) *
          Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)) := by
  obtain ⟨C₀, h1, hf⟩ := return_facts hF
  refine ⟨C₀, h1, ?_⟩
  intro An b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp h Δ hΔ x z
  obtain ⟨ht, -, -, -, hD⟩ := hf An b τ α hT l H Δall E d cg Δc Sc t X κ hm hp h
  obtain ⟨c1, c2, -, -⟩ := cap_facts h
  have hατ : α * t ≤ 7 * τ * t := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    linarith [hT.cap.2, hT.test.1]
  rw [(gB_facts h (change_real hΔ)).2]
  refine (hD Δ hΔ d.ν (fun x => (Real.exp_le_exp.2 (by linarith)).trans (c2 x))
    (fun x => (c1 x).trans (Real.exp_le_exp.2 hατ)) x z).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le)
  have : Real.exp (-(5 * t / 4)) ≤ Real.exp (-(9 * t / 8)) := Real.exp_le_exp.2 (by linarith)
  gcongr

/-- The decay on the segment to the new root, §25.6 after (25.11) [eq:G105] and §42.3: for every
field with `Im ν' ≥ e^{−7τt}` and `|ν'| ≤ e^{7τt}` the slope is `e^{−9t/8}e^{−X/2}`. -/
theorem segment_decay {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ ν' : Site l → ℂ, (∀ x, Real.exp (-(7 * τ * t)) ≤ (ν' x).im) →
      (∀ x, ‖ν' x‖ ≤ Real.exp (7 * τ * t)) → ∀ x z,
        ‖(fieldPencil (H + Δall) E d.β ν')⁻¹ x z‖ ≤ Real.exp (2 * t) *
          Real.exp (-(Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist x z)) := by
  obtain ⟨C₀, h1, hf⟩ := return_facts hF
  refine ⟨C₀, h1, ?_⟩
  intro An b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp h
  exact (hf An b τ α hT l H Δall E d cg Δc Sc t X κ hm hp h).2.2.2.2 Δall h.change_all

/-- The anchored rows of §25.6 before (25.10) [eq:G104]: on the rows of the cell `I` the inverse
with all changes restored differs from the one with the change of `I` by at most `exp(−e^{2t})`. -/
theorem frozen_agree {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ I, ∀ x ∈ Probe.cellSet cg I, ∀ z,
        ‖gB d Δall x z - gB d (Δc I) x z‖ ≤ Real.exp (-Real.exp (2 * t)) ∧
        ‖gB d Δall z x - gB d (Δc I) z x‖ ≤ Real.exp (-Real.exp (2 * t)) := by
  obtain ⟨C₁, g1, hf⟩ := return_facts hF
  obtain ⟨C₂, g2, hD⟩ := frozen_decay hF
  refine ⟨max C₁ C₂, le_max_of_le_left g1, ?_⟩
  intro An b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp h I x hx z
  have hL : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  obtain ⟨ht, -, hK, hKt, -⟩ := hf An b τ α hT l H Δall E d cg Δc Sc t X κ hm
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL).trans hp) h
  exact agree_core h ht hK hKt (hD An b τ α hT l H Δall E d cg Δc Sc t X κ hm
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hL).trans hp) h) I hx z

/-- The global tests at the start of §25.6: `|G^b| ≤ 2e^{5τt}` and `Im G^b_xx ≥ ½e^{−2τt}` at all
sites, for the change of one component and for the sum of all changes. -/
theorem frozen_tests {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      FrozenTests d Δall τ t ∧ ∀ I, FrozenTests d (Δc I) τ t := by
  obtain ⟨C₁, g1, hf⟩ := return_facts hF
  obtain ⟨C₂, g2, hD⟩ := frozen_decay hF
  refine ⟨max C₁ C₂, le_max_of_le_left g1, ?_⟩
  intro An b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp h
  have hL : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  obtain ⟨ht, hτ, hK, hKt, -⟩ := hf An b τ α hT l H Δall E d cg Δc Sc t X κ hm
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL).trans hp) h
  have hD' := hD An b τ α hT l H Δall E d cg Δc Sc t X κ hm
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hL).trans hp) h
  have one := tests_one h hT ht hτ hK hKt hD'
  have hτt : 0 < τ * t := mul_pos hT.test.1 (by linarith)
  have b3 : Real.exp (-(2 * τ * t)) ≤ Real.exp (5 * τ * t) := Real.exp_le_exp.2 (by nlinarith)
  have b4 := Real.exp_pos (-(2 * τ * t))
  refine ⟨fun x => ?_, fun I x => ?_⟩
  · obtain ⟨o1, o2⟩ := one (cg.cell x) x
    have hx : x ∈ Probe.cellSet cg (cg.cell x) := by simp [Probe.cellSet]
    have ag := fun z => (agree_core h ht hK hKt hD' (cg.cell x) hx z).1
    have small : Real.exp (-Real.exp (2 * t)) ≤ Real.exp (-(2 * τ * t)) / 8 := by
      have h1 : Real.exp (-Real.exp (2 * t)) ≤ Real.exp (-(2 * τ * t) - 3) := by
        refine Real.exp_le_exp.2 ?_
        have : 2 * τ * t ≤ t := by nlinarith
        linarith [Real.add_one_le_exp (2 * t)]
      refine h1.trans ?_
      rw [Real.exp_sub]
      refine div_le_div_of_nonneg_left b4.le (by norm_num) ?_
      have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e3]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
    constructor
    · have h1 := (Complex.abs_im_le_norm (gB d Δall x x - gB d (Δc (cg.cell x)) x x)).trans (ag x)
      rw [Complex.sub_im] at h1
      linarith [(abs_le.1 h1).1]
    · intro z
      have h1 := norm_le_norm_add_norm_sub' (gB d Δall x z) (gB d (Δc (cg.cell x)) x z)
      linarith [ag z, o2 z]
  · obtain ⟨o1, o2⟩ := one I x
    refine ⟨by linarith, fun z => (o2 z).trans ?_⟩
    linarith [Real.exp_pos (5 * τ * t)]

end AndersonEdge
