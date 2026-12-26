module

public import AndersonEdge.Discard.Family
public import AndersonEdge.Discard.Pairing

/-!
# The tested variables of the first exit

§37.2 [sub:discard-2]: the drift and the bracket of `S₀/B`, of `log B` and of the absolute diagonal
`Ψ`, and of a quotient by the comparison function of §37.3 [sub:discard-3].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

section Aux

open Anderson2D.Grid Filter Topology

variable {l : ℕ} [NeZero l]

/-! ### The weighted length of a gradient -/

/-- The bracket rate is `β_s|∇_ZΦ|²` with the gradient `gradAt`. -/
private theorem ratio_bracket (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ)
    (Z : Site l → ℝ) (s : ℝ) :
    bracketAt H0 E γ Φ Z s = remVar γ s * ∑ x, gradAt H0 E γ Φ Z s x ^ 2 := rfl

/-- The bracket rate is nonnegative for `γ > 0`. -/
private theorem ratio_bracket_nonneg {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (Φ : RespData l → ℝ) (Z : Site l → ℝ) (s : ℝ) : 0 ≤ bracketAt H0 E γ Φ Z s := by
  rw [ratio_bracket]
  exact mul_nonneg (mul_pos hγ (Real.exp_pos _)).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Cauchy-Schwarz for the weighted inner product of two gradients. -/
private theorem ratio_inner {β : ℝ} (hβ : 0 ≤ β) (v w : Site l → ℝ) :
    |β * ∑ x, v x * w x| ≤ √(β * ∑ x, v x ^ 2) * √(β * ∑ x, w x ^ 2) := by
  have hv : 0 ≤ β * ∑ x, v x ^ 2 := mul_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw : 0 ≤ β * ∑ x, w x ^ 2 := mul_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hw]
  calc _ ≤ β ^ 2 * ((∑ x, v x ^ 2) * ∑ x, w x ^ 2) := by gcongr
    _ = _ := by ring

/-- The triangle inequality for the weighted length of a gradient. -/
private theorem ratio_triangle {β : ℝ} (hβ : 0 ≤ β) (v w : Site l → ℝ) :
    √(β * ∑ x, (v x + w x) ^ 2) ≤ √(β * ∑ x, v x ^ 2) + √(β * ∑ x, w x ^ 2) := by
  have hv : 0 ≤ β * ∑ x, v x ^ 2 := mul_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw : 0 ≤ β * ∑ x, w x ^ 2 := mul_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have h1 := (abs_le.1 (ratio_inner hβ v w)).2
  have e : β * ∑ x, (v x + w x) ^ 2 =
      (β * (∑ x, v x ^ 2)) + (β * (∑ x, w x ^ 2)) + 2 * (β * (∑ x, v x * w x)) := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [e, add_sq, Real.sq_sqrt hv, Real.sq_sqrt hw]
  linarith

/-- The weighted length of a gradient is homogeneous. -/
private theorem ratio_homogeneous (β c : ℝ) (v : Site l → ℝ) :
    √(β * ∑ x, (c * v x) ^ 2) = |c| * √(β * ∑ x, v x ^ 2) := by
  have e : β * ∑ x, (c * v x) ^ 2 = c ^ 2 * (β * ∑ x, v x ^ 2) := by
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ### The chain rule for one and for two functionals -/

/-- The chain rule of `gen_chain` for one functional and a scalar function. -/
private theorem ratio_chain {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {Φ : RespData l → ℝ} (hΦ : SmoothAt H0 E γ Φ Z s) (f f' : ℝ → ℝ) (y q : ℝ)
    (hy : y = Φ (stateData' H0 E γ (Z, s))) (hf : ContDiffAt ℝ 3 f y)
    (h1 : ∀ᶠ t in 𝓝 y, HasDerivAt f (f' t) t) (h2 : HasDerivAt f' q y) :
    SmoothAt H0 E γ (fun d => f (Φ d)) Z s ∧
      genAt H0 E γ (fun d => f (Φ d)) Z s =
        f' y * genAt H0 E γ Φ Z s + q / 2 * bracketAt H0 E γ Φ Z s ∧
      bracketAt H0 E γ (fun d => f (Φ d)) Z s = f' y ^ 2 * bracketAt H0 E γ Φ Z s := by
  have hg : ContDiffAt ℝ 3 (fun v : Unit → ℝ => f (v ())) (fun _ => y) :=
    ContDiffAt.comp (fun _ : Unit => y) hf (by fun_prop)
  obtain ⟨c1, c2, c3⟩ := gen_chain (H0 := H0) (E := E) (γ := γ) (s := s) (Z := Z)
    (fun (_ : Unit) d => Φ d) (fun _ => hΦ) (fun v => f (v ())) (fun _ => y)
    (funext fun _ => hy) hg
  have hl : ∀ v : ℝ, (deriv fun t : ℝ => f (y + t * v)) =ᶠ[𝓝 0] fun t => f' (y + t * v) * v := by
    intro v
    have hc : Tendsto (fun t : ℝ => y + t * v) (𝓝 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => y + t * v := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually h1] with t ht
    have h3 : HasDerivAt (fun t : ℝ => y + t * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add y
    exact (ht.comp t h3).deriv
  have hd1 : ∀ v : ℝ, deriv (fun t : ℝ => f (y + t * v)) 0 = f' y * v := fun v => by
    have := (hl v).eq_of_nhds
    simpa using this
  have hd2 : ∀ v : ℝ, deriv (deriv fun t : ℝ => f (y + t * v)) 0 = q * v ^ 2 := fun v => by
    rw [(hl v).deriv_eq]
    have h3 : HasDerivAt (fun t : ℝ => y + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add y
    have h4 : HasDerivAt f' q (y + 0 * v) := by simpa using h2
    have h5 := (h4.comp (0 : ℝ) h3).mul_const v
    refine h5.deriv.trans ?_
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd1, hd2] at c2 c3
  refine ⟨c1, ?_, ?_⟩
  · rw [c3, ratio_bracket, ← Finset.mul_sum]
    ring
  · rw [ratio_bracket, ratio_bracket H0 E γ Φ]
    simp only [c2, mul_pow, ← Finset.mul_sum]
    ring

/-- The drift and the bracket of a quotient `A/B` with `B > 0` at the state, the cross term bounded
by Cauchy-Schwarz in the noise. -/
private theorem ratio_quot {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hγ : 0 < γ)
    {Z : Site l → ℝ} {A B : RespData l → ℝ} (hA : SmoothAt H0 E γ A Z s)
    (hB : SmoothAt H0 E γ B Z s) (a b : ℝ) (ha : a = A (stateData' H0 E γ (Z, s)))
    (hb : b = B (stateData' H0 E γ (Z, s))) (hb0 : 0 < b) :
    SmoothAt H0 E γ (fun d => A d / B d) Z s ∧
      genAt H0 E γ (fun d => A d / B d) Z s ≤ genAt H0 E γ A Z s / b -
        a * genAt H0 E γ B Z s / b ^ 2 + √(bracketAt H0 E γ A Z s) * √(bracketAt H0 E γ B Z s) /
          b ^ 2 + a * bracketAt H0 E γ B Z s / b ^ 3 ∧
      √(bracketAt H0 E γ (fun d => A d / B d) Z s) ≤ √(bracketAt H0 E γ A Z s) / b +
        |a| * √(bracketAt H0 E γ B Z s) / b ^ 2 ∧
      (bracketAt H0 E γ B Z s = 0 → bracketAt H0 E γ (fun d => A d / B d) Z s =
        bracketAt H0 E γ A Z s / b ^ 2) := by
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hg : ContDiffAt ℝ 3 (fun v : Bool → ℝ => v true / v false)
      (fun c : Bool => if c then a else b) :=
    ContDiffAt.div (by fun_prop) (by fun_prop) (by simpa using hb0.ne')
  obtain ⟨c1, c2, c3⟩ := gen_chain (H0 := H0) (E := E) (γ := γ) (s := s) (Z := Z)
    (fun (c : Bool) => if c then A else B) (fun c => by cases c <;> simpa)
    (fun v => v true / v false) (fun c => if c then a else b)
    (funext fun c => by cases c <;> simpa) hg
  have hD : ∀ v w t : ℝ, b + t * w ≠ 0 → HasDerivAt (fun t => (a + t * v) / (b + t * w))
      (v / (b + t * w) - (a + t * v) * w / (b + t * w) ^ 2) t := by
    intro v w t ht
    have h1 : HasDerivAt (fun t : ℝ => a + t * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add a
    have h2 : HasDerivAt (fun t : ℝ => b + t * w) w t := by
      simpa using ((hasDerivAt_id t).mul_const w).const_add b
    refine (h1.fun_div h2 ht).congr_deriv ?_
    field_simp
  have hev : ∀ w : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), b + t * w ≠ 0 := fun w => by
    have hc : Continuous fun t : ℝ => b + t * w := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hb0.ne')
  have hl : ∀ v w : ℝ, (deriv fun t : ℝ => (a + t * v) / (b + t * w)) =ᶠ[𝓝 0]
      fun t => v / (b + t * w) - (a + t * v) * w / (b + t * w) ^ 2 := fun v w =>
    (hev w).mono fun t ht => (hD v w t ht).deriv
  have hd1 : ∀ v w : ℝ, deriv (fun t : ℝ => (a + t * v) / (b + t * w)) 0 =
      v / b - a * w / b ^ 2 := fun v w => by simpa using (hl v w).eq_of_nhds
  have hd2 : ∀ v w : ℝ, deriv (deriv fun t : ℝ => (a + t * v) / (b + t * w)) 0 =
      -(2 * (v * w)) / b ^ 2 + 2 * a * w ^ 2 / b ^ 3 := fun v w => by
    rw [(hl v w).deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ => a + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a
    have h2 : HasDerivAt (fun t : ℝ => b + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add b
    have hb1 : b + 0 * w ≠ 0 := by simpa using hb0.ne'
    have h3 := ((hasDerivAt_const (0 : ℝ) v).fun_div h2 hb1).fun_sub
      ((h1.mul_const w).fun_div (h2.fun_pow 2) (pow_ne_zero 2 hb1))
    refine h3.deriv.trans ?_
    simp only [zero_mul, add_zero]
    field_simp
    norm_num
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd1, hd2, ite_true, Bool.false_eq_true,
    ite_false] at c1 c2 c3
  obtain ⟨v, hv⟩ : ∃ v, v = gradAt H0 E γ A Z s := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = gradAt H0 E γ B Z s := ⟨_, rfl⟩
  have hbA : bracketAt H0 E γ A Z s = remVar γ s * ∑ x, v x ^ 2 := by rw [hv, ratio_bracket]
  have hbB : bracketAt H0 E γ B Z s = remVar γ s * ∑ x, w x ^ 2 := by rw [hw, ratio_bracket]
  rw [← hv, ← hw] at c2 c3
  refine ⟨c1, ?_, ?_, fun h0 => ?_⟩
  · rw [c3]
    have h1 := (abs_le.1 (ratio_inner hβ.le v w)).1
    rw [← hbA, ← hbB] at h1
    have h4 : remVar γ s / 2 * ∑ x, (-(2 * (v x * w x)) / b ^ 2 + 2 * a * w x ^ 2 / b ^ 3) =
        -(remVar γ s * ∑ x, v x * w x) / b ^ 2 + a * bracketAt H0 E γ B Z s / b ^ 3 := by
      rw [hbB, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [h4]
    have h5 : -(remVar γ s * ∑ x, v x * w x) / b ^ 2 ≤
        √(bracketAt H0 E γ A Z s) * √(bracketAt H0 E γ B Z s) / b ^ 2 := by
      gcongr; linarith
    linarith
  · have h1 : gradAt H0 E γ (fun d => A d / B d) Z s =
        fun x => 1 / b * v x + -(a / b ^ 2) * w x := by
      funext x; rw [c2 x]; ring
    rw [ratio_bracket, h1, hbA, hbB]
    refine (ratio_triangle hβ.le (fun x => 1 / b * v x) fun x => -(a / b ^ 2) * w x).trans ?_
    have h2 : |-(a / b ^ 2)| = |a| / b ^ 2 := by
      rw [abs_neg, abs_div, abs_of_pos (pow_pos hb0 2)]
    rw [ratio_homogeneous, ratio_homogeneous, h2, abs_of_pos (one_div_pos.2 hb0)]
    exact le_of_eq (by ring)
  · have h1 : ∀ x, w x = 0 := by
      rw [hbB] at h0
      have h2 := (mul_eq_zero.1 h0).resolve_left hβ.ne'
      intro x
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 x (Finset.mem_univ x))
    rw [ratio_bracket]
    simp only [c2, h1, mul_zero, zero_div, sub_zero, div_pow]
    rw [hbA, ← Finset.sum_div]
    ring

/-! ### The comparison function of §37.3 -/

/-- The mass scale of the data of a state is `1/γ`. -/
private theorem ratio_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- The width of the data of a state is `β_s = γe^{−s}`. -/
private theorem ratio_state_beta (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).β = remVar γ p.2 := by
  simp only [stateData']

/-- `H = κ₀e^{−λs} + h` is a function of the time only: its drift is `−λκ₀e^{−λs}` and it has no
noise. -/
private theorem ratio_compH {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hγ : 0 < γ)
    (Z : Site l → ℝ) (κ₀ lam h : ℝ) : SmoothAt H0 E γ (compH κ₀ lam h) Z s ∧
      genAt H0 E γ (compH κ₀ lam h) Z s = -lam * regOf κ₀ lam (stateData' H0 E γ (Z, s)) ∧
      bracketAt H0 E γ (compH κ₀ lam h) Z s = 0 := by
  have hf : ∀ (Z' : Site l → ℝ) (t : ℝ), regOf κ₀ lam (stateData' H0 E γ (Z', t)) =
      κ₀ * Real.exp (-lam * t) := by
    intro Z' t
    have h1 : (stateData' H0 E γ (Z', t)).m * (stateData' H0 E γ (Z', t)).β = Real.exp (-t) := by
      rw [ratio_state_m, ratio_state_beta]
      unfold remVar
      field_simp
    unfold regOf
    rw [h1, ← Real.exp_mul]
    ring_nf
  have hF : ∀ t, fOf H0 E γ (compH κ₀ lam h) t = fun _ => κ₀ * Real.exp (-lam * t) + h := by
    intro t
    funext Z'
    simp only [fOf, compH, hf]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (fun p : (Site l → ℝ) × ℝ => compH κ₀ lam h (stateData' H0 E γ p)) =
        fun p => κ₀ * Real.exp (-lam * p.2) + h := by
      funext ⟨Z', t⟩
      simp only [compH, hf]
    unfold SmoothAt
    rw [h1]
    exact ContDiff.contDiffAt (by fun_prop)
  · unfold genAt laplacianAt
    simp only [hF]
    have h1 : HasDerivAt (fun t : ℝ => κ₀ * Real.exp (-lam * t) + h)
        (κ₀ * (Real.exp (-lam * s) * -lam)) s := by
      have := ((((hasDerivAt_id s).const_mul (-lam)).exp).const_mul κ₀).add_const h
      simpa using this
    rw [h1.deriv, hf]
    simp [iteratedFDeriv_const_of_ne two_ne_zero]
    ring
  · unfold bracketAt
    simp [hF]

/-! ### Columns, states and sums -/

/-- A constant functional is smooth, with drift `0` and bracket rate `0`. -/
private theorem ratio_const (H0 : Matrix (Site l) (Site l) ℂ) (E γ c : ℝ) (Z : Site l → ℝ)
    (s : ℝ) : SmoothAt H0 E γ (fun _ => c) Z s ∧ genAt H0 E γ (fun _ => c) Z s = 0 ∧
      bracketAt H0 E γ (fun _ => c) Z s = 0 := by
  have h1 : ∀ t, fOf H0 E γ (fun _ => c) t = fun _ : Site l → ℝ => c :=
    fun t => funext fun _ => by simp only [fOf]
  refine ⟨contDiffAt_const, ?_, ?_⟩
  · unfold genAt laplacianAt
    simp [h1, iteratedFDeriv_const_of_ne two_ne_zero]
  · unfold bracketAt
    simp [h1]

/-- The outputs and the pairing of the zero column vanish for every record. -/
private theorem ratio_out_zero (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    outN d φ j rev 0 = 0 ∧ outF d φ j rev 0 = 0 ∧ srcPair d φ j rev 0 0 = 0 := by
  have h : srcOut d φ j rev 0 = 0 := by
    unfold srcOut
    simp
  refine ⟨?_, ?_, ?_⟩
  · unfold outN
    rw [h]
    simp [l2sq]
  · unfold outF
    rw [h]
    simp [wNorm]
  · unfold srcPair
    simp

/-- A column is zero or has a positive first norm. -/
private theorem ratio_col_cases {ι : Type} (X : Matrix (Site l) ι ℝ) (i : ι) :
    (colC X i = 0 ∧ (∑ y, |X y i|) = 0) ∨ 0 < ∑ y, |X y i| := by
  rcases (Finset.sum_nonneg fun y _ => abs_nonneg (X y i)).eq_or_lt with h | h
  · left
    refine ⟨funext fun y => ?_, h.symm⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (X y i)).1 h.symm y
      (Finset.mem_univ y)
    simp only [colC, Pi.zero_apply, abs_eq_zero.1 this, Complex.ofReal_zero]
  · exact Or.inr h

/-- `N_j ≥ 0` for every record. -/
private theorem ratio_outN_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outN d φ j rev ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `f_j ≥ 0` for every record. -/
private theorem ratio_outF_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outF d φ j rev ξ := by
  unfold outF
  exact Even.pow_nonneg (by decide) _

/-- `b_j = √f_j` is the square of the weighted fourth norm. -/
private theorem ratio_sqrt_outF (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : √(outF d φ j rev ξ) = wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 2 := by
  unfold outF
  rw [show wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 4 = (wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 2) ^ 2
    by ring, Real.sqrt_sq (sq_nonneg _)]

/-- A state of `SrcNode` is a state for the frame estimates. -/
private theorem ratio_node_pt {gp : GuardPar} {sc : Schedule} {KV KJ : ℝ} {ν : ℕ}
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ} {G : Spatial.CellGrid l}
    (h : SrcNode gp sc KV KJ ν H0 E γ s Z G) :
    StatePt (respHam' H0 Z) E (stateData' H0 E γ (Z, s)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := commOps_root h.sym h.width.1 h.dom
  exact ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩

/-- `N_j(X)` and `S_j(X)` with floors are smooth at a state of `SrcNode`. -/
private theorem ratio_smooth_sums {gp : GuardPar} {sc : Schedule} {KV KJ : ℝ} {ν : ℕ}
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ} {G : Spatial.CellGrid l}
    (hN : SrcNode gp sc KV KJ ν H0 E γ s Z G) (φ : Site l → ℝ) (j : ℕ) {ι : Type} [Fintype ι]
    (X : Matrix (Site l) ι ℝ) {e : ℝ} (he : 0 < e) :
    SmoothAt H0 E γ (fun d => sumN d φ j X) Z s ∧
      SmoothAt H0 E γ (fun d => sumSe e d φ j X) Z s := by
  have hγ := hN.width.1
  refine ⟨(gen_sum hγ _ fun i =>
    (out_smooth hN.sym hγ hN.dom φ j false false 0 (colC X i) 1 1).1).1,
    (gen_sum hγ _ fun i => ?_).1⟩
  rcases ratio_col_cases X i with ⟨h1, h2⟩ | h1
  · simp only [h1, h2, (ratio_out_zero _ φ _ false).2.1]
    exact (ratio_const H0 E γ (√(0 + (e * 0 ^ 2) ^ 2)) Z s).1
  · exact (gen_root hγ (out_smooth hN.sym hγ hN.dom φ j false false 0 (colC X i) 1 1).2.1
        (fun d => ratio_outF_nonneg d φ j false _)
        (by positivity : 0 < e * (∑ y, |X y i|) ^ 2)).1

/-- `N_j ≥ 0` and `0 ≤ S_j ≤ S_j` with floors, for every record. -/
private theorem ratio_sums_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) {ι : Type}
    [Fintype ι] (X : Matrix (Site l) ι ℝ) (e : ℝ) :
    0 ≤ sumN d φ j X ∧ 0 ≤ sumS d φ j X ∧ 0 ≤ sumSe e d φ j X ∧ sumS d φ j X ≤ sumSe e d φ j X :=
  ⟨Finset.sum_nonneg fun _ _ => ratio_outN_nonneg _ _ _ _ _,
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    Finset.sum_le_sum fun _ _ => Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- A constant added to a functional changes neither the drift nor the bracket. -/
private theorem ratio_add_const {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {Φ : RespData l → ℝ} (hΦ : SmoothAt H0 E γ Φ Z s) (h : ℝ) :
    SmoothAt H0 E γ (fun d => Φ d + h) Z s ∧
      genAt H0 E γ (fun d => Φ d + h) Z s = genAt H0 E γ Φ Z s ∧
      bracketAt H0 E γ (fun d => Φ d + h) Z s = bracketAt H0 E γ Φ Z s := by
  have := ratio_chain hΦ (fun t => t + h) (fun _ => 1) _ 0 rfl (by fun_prop)
    (Eventually.of_forall fun t => (hasDerivAt_id t).add_const h) (hasDerivAt_const _ _)
  simpa using this

/-- A bound of the diffusion norm squares to a bound of the bracket rate. -/
private theorem ratio_sqrt_scale {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (h : √y ≤ C * √γ * x) : y ≤ C ^ 2 * γ * x ^ 2 := by
  have h1 := (Real.sqrt_le_left (by positivity)).1 h
  rwa [mul_pow, mul_pow, Real.sq_sqrt hγ] at h1

/-- The square of the distance of a functional to a constant. -/
private theorem ratio_sq {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {Φ : RespData l → ℝ} (hΦ : SmoothAt H0 E γ Φ Z s) (a : ℝ) (y : ℝ)
    (hy : y = Φ (stateData' H0 E γ (Z, s))) :
    SmoothAt H0 E γ (fun d => (Φ d - a) ^ 2) Z s ∧
      genAt H0 E γ (fun d => (Φ d - a) ^ 2) Z s =
        2 * (y - a) * genAt H0 E γ Φ Z s + bracketAt H0 E γ Φ Z s ∧
      bracketAt H0 E γ (fun d => (Φ d - a) ^ 2) Z s =
        (2 * (y - a)) ^ 2 * bracketAt H0 E γ Φ Z s := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (t - a)) t := fun t => by
    simpa using ((hasDerivAt_id t).sub_const a).fun_pow 2
  have hd2 : HasDerivAt (fun t : ℝ => 2 * (t - a)) 2 y := by
    simpa using ((hasDerivAt_id y).sub_const a).const_mul 2
  obtain ⟨c1, c2, c3⟩ := ratio_chain hΦ (fun t => (t - a) ^ 2) (fun t => 2 * (t - a)) y 2 hy
    (ContDiff.contDiffAt (by fun_prop)) (Filter.Eventually.of_forall hd) hd2
  exact ⟨c1, by rw [c2]; ring, c3⟩

end Aux

/-! ### The tested variables -/

set_option maxHeartbeats 1000000 in
-- many positivity and monotonicity goals
/-- `R = S₀/B` with `B = N₀ + h`, §37.2 [sub:discard-2]: the drift is at most
`−R/2 + C₀ + e∑‖x_i‖₁²/(2h) + C(1 + R)³/√u` and the bracket at most `C(R² + R⁴)/u`, including the
cross terms. `C₀` depends on `K_V`, `K_J` only. -/
theorem ratioS_rate (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (e h : ℝ), 0 < e → 0 < h →
      genAt H0 E γ (ratioS e h X) Z s ≤ -(1 / 2) * ratioS e h X d + C0 +
          e * firstSq X / (2 * h) + C * √γ * (1 + ratioS e h X d) ^ 3 ∧
        bracketAt H0 E γ (ratioS e h X) Z s ≤
          C * γ * (ratioS e h X d ^ 2 + ratioS e h X d ^ 4) := by
  obtain ⟨C1, hC1, HS⟩ := sumS_rate KV KJ 0 ν (by omega)
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 => ?_⟩
  obtain ⟨Ca, hCa, HN⟩ := sumN0_rate KV KJ ν hν gp sc δ Amin hsc ⟨hq0, hq1⟩
  obtain ⟨Cb, hCb, HS⟩ := HS gp sc δ Amin hsc hq0 hq1 (by have := hsc.1; omega)
  obtain ⟨C, hC⟩ : ∃ C, C = Ca + Cb := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C + 4 * C ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd ι _ X e h he hh
  have hγ := hN.width
  have hγ0 := hγ.1
  obtain ⟨g1, g2⟩ := HN l H0 E γ s Z G hN d hd (fun _ => 0) (fun x y => by simp) ι X
  obtain ⟨f1, f2⟩ := HS l H0 E γ s Z G hN d hd (fun _ => 0) (fun x y => by simp) ι X e he
  obtain ⟨hs1, hs2⟩ := ratio_smooth_sums hN (fun _ => 0) 0 X he
  obtain ⟨n1, n2, n3, n4⟩ := ratio_sums_nonneg d (fun _ => 0) 0 X e
  obtain ⟨w1, w2, w3⟩ := ratio_add_const hs1 h
  simp only [zero_add, Finset.sum_range_one, Nat.cast_zero] at f1 f2
  obtain ⟨N, hNe⟩ : ∃ N, N = sumN d (fun _ => 0) 0 X := ⟨_, rfl⟩
  obtain ⟨S, hSe⟩ : ∃ S, S = sumSe e d (fun _ => 0) 0 X := ⟨_, rfl⟩
  obtain ⟨T, hTe⟩ : ∃ T, T = sumS d (fun _ => 0) 0 X := ⟨_, rfl⟩
  obtain ⟨F, hFe⟩ : ∃ F, F = firstSq X := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hFe ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 < N + h := by rw [hNe]; linarith
  obtain ⟨-, c2, c3, -⟩ := ratio_quot hγ0 hs2 w1 S (N + h) (by rw [hSe, hd]) (by rw [hNe, hd]) hB
  rw [w2, w3] at c2
  rw [w3] at c3
  rw [← hNe] at g1 f1 n1
  rw [← hTe] at g2 f2 n2 n4
  rw [← hSe] at f1 n3 n4
  rw [← hFe] at f1
  have hR : ratioS e h X d = S / (N + h) := by simp only [ratioS, ← hSe, ← hNe]
  have hfun : ratioS e h X = fun d' => sumSe e d' (fun _ => 0) 0 X /
      (sumN d' (fun _ => 0) 0 X + h) := by
    funext d'
    simp only [ratioS]
  rw [hR, ← hFe]
  obtain ⟨B, hBe⟩ : ∃ B, B = N + h := ⟨_, rfl⟩
  rw [← hBe] at c2 c3 hB ⊢
  obtain ⟨R, hRe⟩ : ∃ R, R = S / B := ⟨_, rfl⟩
  have hSB : S = R * B := by rw [hRe, div_mul_cancel₀ _ hB.ne']
  have hR0 : 0 ≤ R := hRe ▸ by positivity
  have hsγ0 : 0 ≤ √γ := Real.sqrt_nonneg _
  have hsγ1 : √γ ≤ 1 := Real.sqrt_le_one.2 hγ.2
  have q1 : √(bracketAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s) ≤ C * √γ * S := by
    refine g2.trans ?_
    gcongr
    linarith
  have q2 : √(bracketAt H0 E γ (fun d' => sumSe e d' (fun _ => 0) 0 X) Z s) ≤ C * √γ * S := by
    refine f2.trans ?_
    gcongr
    linarith
  have hbr := ratio_bracket_nonneg (H0 := H0) (E := E) hγ0 (fun d' => sumN d' (fun _ => 0) 0 X) Z s
  have q3 := ratio_sqrt_scale hC0.le hγ0.le n3 q1
  rw [← hRe]
  rw [hfun]
  constructor
  · refine c2.trans ?_
    have hNB : N ≤ B := by rw [hBe]; linarith
    have hhB : h ≤ B := by rw [hBe]; linarith
    have t1 : genAt H0 E γ (fun d' => sumSe e d' (fun _ => 0) 0 X) Z s / B ≤
        -(1 / 2) * R + e * F / (2 * h) + C1 + C * √γ * (1 + R) := by
      rw [div_le_iff₀ hB]
      refine f1.trans ?_
      have a1 : e * F / 2 ≤ e * F / (2 * h) * B := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        have : 0 ≤ e * F := by positivity
        nlinarith
      have a2 : Cb * √γ * (N + S) ≤ C * √γ * (1 + R) * B := by
        rw [hSB]
        have : N + R * B ≤ (1 + R) * B := by linarith
        calc _ ≤ C * √γ * ((1 + R) * B) := by gcongr; linarith
          _ = _ := by ring
      have a3 : C1 * N ≤ C1 * B := by gcongr
      rw [hSB] at a2 ⊢
      linarith
    have t2 : -(S * genAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s / B ^ 2) ≤
        C * √γ * R := by
      rw [← neg_div, div_le_iff₀ (by positivity), hSB]
      have a1 := (abs_le.1 g1).1
      have a2 : Ca * √γ * N ≤ C * √γ * B := by gcongr; linarith
      calc _ = R * B * -genAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s := by ring
        _ ≤ R * B * (C * √γ * B) := by gcongr; linarith
        _ = _ := by ring
    have t3 : √(bracketAt H0 E γ (fun d' => sumSe e d' (fun _ => 0) 0 X) Z s) *
        √(bracketAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s) / B ^ 2 ≤
        C ^ 2 * √γ * R ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul q2 q1 (Real.sqrt_nonneg _) (by positivity)).trans ?_
      calc _ = C ^ 2 * √γ * √γ * S ^ 2 := by ring
        _ ≤ C ^ 2 * √γ * 1 * S ^ 2 := by gcongr
        _ = _ := by rw [hSB]; ring
    have t4 : S * bracketAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s / B ^ 3 ≤
        C ^ 2 * √γ * R ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ S * (C ^ 2 * γ * S ^ 2) := by gcongr
        _ = C ^ 2 * (√γ * √γ) * S ^ 3 := by rw [Real.mul_self_sqrt hγ0.le]; ring
        _ ≤ C ^ 2 * (√γ * 1) * S ^ 3 := by gcongr
        _ = _ := by rw [hSB]; ring
    have t5 : C * √γ * (1 + R) + C * √γ * R + C ^ 2 * √γ * R ^ 2 + C ^ 2 * √γ * R ^ 3 ≤
        (2 * C + 4 * C ^ 2) * √γ * (1 + R) ^ 3 := by
      have b0 : (1 + R) ^ 3 = 1 + 3 * R + 3 * R ^ 2 + R ^ 3 := by ring
      have p2 := pow_nonneg hR0 2
      have p3 := pow_nonneg hR0 3
      have b1 : 1 + 2 * R ≤ 2 * (1 + R) ^ 3 := by rw [b0]; linarith
      have b2 : R ^ 2 + R ^ 3 ≤ 4 * (1 + R) ^ 3 := by rw [b0]; linarith
      calc _ = C * √γ * (1 + 2 * R) + C ^ 2 * √γ * (R ^ 2 + R ^ 3) := by ring
        _ ≤ C * √γ * (2 * (1 + R) ^ 3) + C ^ 2 * √γ * (4 * (1 + R) ^ 3) := by gcongr
        _ = _ := by ring
    linarith
  · have hbr' := ratio_bracket_nonneg (H0 := H0) (E := E) hγ0 (fun d' =>
      sumSe e d' (fun _ => 0) 0 X / (sumN d' (fun _ => 0) 0 X + h)) Z s
    have t1 : √(bracketAt H0 E γ (fun d' => sumSe e d' (fun _ => 0) 0 X /
        (sumN d' (fun _ => 0) 0 X + h)) Z s) ≤ C * √γ * (R + R ^ 2) := by
      refine c3.trans ?_
      rw [abs_of_nonneg n3]
      calc _ ≤ C * √γ * S / B + S * (C * √γ * S) / B ^ 2 := by gcongr
        _ = _ := by rw [hSB]; field_simp
    refine (ratio_sqrt_scale hC0.le hγ0.le (by positivity) t1).trans ?_
    have b1 : (R + R ^ 2) ^ 2 ≤ 2 * (R ^ 2 + R ^ 4) := by nlinarith [sq_nonneg (R - R ^ 2)]
    calc _ ≤ C ^ 2 * γ * (2 * (R ^ 2 + R ^ 4)) := by gcongr
      _ = 2 * C ^ 2 * γ * (R ^ 2 + R ^ 4) := by ring
      _ ≤ _ := by gcongr; nlinarith

/-- `log B`, §37.2 [sub:discard-2]: the upper drift is at most `C/√u` and the bracket at most
`C(S₀/B)²/u`. -/
theorem logN_rate (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (e h : ℝ), 0 < e → 0 < h →
      genAt H0 E γ (logN h X) Z s ≤ C * √γ ∧
        bracketAt H0 E γ (logN h X) Z s ≤ C * γ * ratioS e h X d ^ 2 := by
  obtain ⟨C, hC, H⟩ := sumN0_rate KV KJ ν hν gp sc δ Amin hsc hq
  refine ⟨C + C ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd ι _ X e h he hh
  have hγ := hN.width.1
  obtain ⟨g1, g2⟩ := H l H0 E γ s Z G hN d hd (fun _ => 0) (fun x y => by simp) ι X
  have hs := (ratio_smooth_sums hN (fun _ => 0) 0 X he).1
  obtain ⟨n1, n2, n3, n4⟩ := ratio_sums_nonneg d (fun _ => 0) 0 X e
  obtain ⟨N, hNe⟩ : ∃ N, N = sumN d (fun _ => 0) 0 X := ⟨_, rfl⟩
  have hB : 0 < N + h := by rw [hNe]; linarith
  obtain ⟨c1, c2, c3⟩ := ratio_chain hs (fun t => Real.log (t + h)) (fun t => (t + h)⁻¹) N
    (-1 / (N + h) ^ 2) (by rw [hNe, hd])
    ((contDiffAt_id.add contDiffAt_const).log hB.ne')
    (((continuous_id.add continuous_const).tendsto N).eventually (lt_mem_nhds hB) |>.mono
      fun t ht => by simpa using ((hasDerivAt_id t).add_const h).log (ne_of_gt ht))
    (by simpa using ((hasDerivAt_id N).add_const h).fun_inv hB.ne')
  have hbr := ratio_bracket_nonneg (H0 := H0) (E := E) hγ (fun d' => sumN d' (fun _ => 0) 0 X) Z s
  have g3 := ratio_sqrt_scale hC.le hγ.le n2 g2
  rw [← hNe] at g1 n1
  have hfun : logN h X = fun d' => Real.log (sumN d' (fun _ => 0) 0 X + h) := by
    funext d'
    simp only [logN]
  have hR : ratioS e h X d = sumSe e d (fun _ => 0) 0 X / (N + h) := by
    simp only [ratioS, ← hNe]
  rw [hfun, hR]
  constructor
  · rw [c2]
    have h1 : -1 / (N + h) ^ 2 / 2 * bracketAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s ≤
        0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hbr
      rw [neg_div, neg_div]
      exact neg_nonpos.2 (by positivity)
    have h2 : (N + h)⁻¹ * genAt H0 E γ (fun d' => sumN d' (fun _ => 0) 0 X) Z s ≤ C * √γ := by
      rw [inv_mul_le_iff₀ hB]
      refine (abs_le.1 g1).2.trans ?_
      rw [mul_comm]
      have : 0 ≤ C * √γ := by positivity
      gcongr
      linarith
    have : 0 ≤ C ^ 2 * √γ := by positivity
    linarith
  · rw [c3]
    have h1 : sumS d (fun _ => 0) 0 X ^ 2 ≤ sumSe e d (fun _ => 0) 0 X ^ 2 := by gcongr
    calc _ ≤ (N + h)⁻¹ ^ 2 * (C ^ 2 * γ * sumSe e d (fun _ => 0) 0 X ^ 2) := by
          gcongr
          exact g3.trans (by gcongr)
      _ = C ^ 2 * γ * (sumSe e d (fun _ => 0) 0 X / (N + h)) ^ 2 := by
          rw [div_pow]; field_simp
      _ ≤ _ := by
          have : 0 ≤ C * γ * (sumSe e d (fun _ => 0) 0 X / (N + h)) ^ 2 := by positivity
          linarith

set_option maxHeartbeats 1000000 in
-- the three parts of each column
/-- The absolute diagonal `Ψ` of §37.2 [sub:discard-2] for a fixed matrix `A`: the upper drift is at
most `C(N₀ + S₀)` and the diffusion norm at most `CS₀/√u`; the divisions by `b_{0i}` cost
nothing. -/
theorem diagRoot_rate (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (gp : GuardPar) (sc : Schedule)
    (δ Amin : ℝ) (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (A : Matrix ι ι ℂ) (e : ℝ), 0 < e →
      genAt H0 E γ (diagRoot e X A) Z s ≤
          C * (sumN d (fun _ => 0) 0 X + sumSe e d (fun _ => 0) 0 X) ∧
        √(bracketAt H0 E γ (diagRoot e X A) Z s) ≤ C * √γ * sumSe e d (fun _ => 0) 0 X := by
  obtain ⟨Ca, hCa, HD⟩ := diag_rate KV KJ ν gp sc δ Amin hsc hq
  obtain ⟨C1, hC1, HF⟩ := srcF_rate KV KJ 0 ν (by omega)
  obtain ⟨Cb, hCb, HF⟩ := HF gp sc δ Amin hsc hq.1 hq.2 (by have := hsc.1; omega)
  refine ⟨2 * Ca + Ca ^ 2 + C1 + 2 * Cb + 1, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd ι _ X A e he
  have hγ := hN.width
  have hγ0 := hγ.1
  have hsγ0 : 0 ≤ √γ := Real.sqrt_nonneg _
  have hsγ1 : √γ ≤ 1 := Real.sqrt_le_one.2 hγ.2
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Ca + Ca ^ 2 + C1 + 2 * Cb + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  rw [← hK]
  -- one column: the root of the three squares and of the floor
  have one : ∀ i, SmoothAt H0 E γ (fun d' => √(‖gramMat d' X i i - A i i‖ ^ 2 +
        outF d' (fun _ => 0) 0 false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2)) Z s ∧
      genAt H0 E γ (fun d' => √(‖gramMat d' X i i - A i i‖ ^ 2 +
        outF d' (fun _ => 0) 0 false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2)) Z s ≤
        K * (outN d (fun _ => 0) 0 false (colC X i) +
          √(outF d (fun _ => 0) 0 false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2)) ∧
      √(bracketAt H0 E γ (fun d' => √(‖gramMat d' X i i - A i i‖ ^ 2 +
        outF d' (fun _ => 0) 0 false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2)) Z s) ≤
        K * √γ * √(outF d (fun _ => 0) 0 false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2) := by
    intro i
    have hn0 := ratio_outN_nonneg d (fun _ => 0) 0 false (colC X i)
    have hgm : ∀ d' : RespData l, gramMat d' X i i =
        srcPair d' (fun _ => 0) 0 false (colC X i) (colC X i) := fun d' => by
      simp only [gramMat, pairMat, Matrix.of_apply]
    rcases ratio_col_cases X i with ⟨h1, h2⟩ | h1
    · have hz : ∀ d' : RespData l, gramMat d' X i i = 0 := fun d' => by
        rw [hgm, h1]
        exact (ratio_out_zero d' _ 0 false).2.2
      simp only [hz, h1, h2, (ratio_out_zero _ (fun _ => 0) 0 false).1,
        (ratio_out_zero _ (fun _ => 0) 0 false).2.1]
      obtain ⟨c1, c2, c3⟩ := ratio_const H0 E γ
        (√(‖0 - A i i‖ ^ 2 + 0 + (e * 0 ^ 2) ^ 2)) Z s
      refine ⟨c1, ?_, ?_⟩
      · rw [c2]; positivity
      · rw [c3, Real.sqrt_zero]; positivity
    obtain ⟨g1, g2⟩ := HF l H0 E γ s Z G hN d hd (fun _ => 0) (fun x y => by simp) false (colC X i)
    obtain ⟨r1, r2⟩ := HD l H0 E γ s Z G hN d hd ι X i false
    obtain ⟨m1, m2⟩ := HD l H0 E γ s Z G hN d hd ι X i true
    obtain ⟨-, sF, sR, -⟩ := out_smooth hN.sym hγ0 hN.dom (fun _ => 0) 0 false false (colC X i)
      (colC X i) 1 1
    obtain ⟨-, -, sM, -⟩ := out_smooth hN.sym hγ0 hN.dom (fun _ => 0) 0 false true (colC X i)
      (colC X i) 1 1
    have sR' : SmoothAt H0 E γ (fun d' => partC false (gramMat d' X i i)) Z s := by
      simp only [hgm]
      exact sR
    have sM' : SmoothAt H0 E γ (fun d' => partC true (gramMat d' X i i)) Z s := by
      simp only [hgm]
      exact sM
    obtain ⟨p1, p2, p3⟩ := ratio_sq (Φ := fun d' => partC false (gramMat d' X i i)) sR'
      (partC false (A i i)) (partC false (gramMat d X i i)) (by rw [hd])
    obtain ⟨q1, q2, q3⟩ := ratio_sq (Φ := fun d' => partC true (gramMat d' X i i)) sM'
      (partC true (A i i)) (partC true (gramMat d X i i)) (by rw [hd])
    obtain ⟨xr, hxr⟩ : ∃ x, x = partC false (gramMat d X i i) - partC false (A i i) := ⟨_, rfl⟩
    obtain ⟨xm, hxm⟩ : ∃ x, x = partC true (gramMat d X i i) - partC true (A i i) := ⟨_, rfl⟩
    rw [← hxr] at p2 p3
    rw [← hxm] at q2 q3
    have hnorm : ∀ z a : ℂ, ‖z - a‖ ^ 2 = (partC false z - partC false a) ^ 2 +
        (partC true z - partC true a) ^ 2 := fun z a => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [partC]
      ring
    obtain ⟨S1, S2, S3⟩ := gen_sum hγ0 (fun (o : Fin 3) d' =>
      ![(partC false (gramMat d' X i i) - partC false (A i i)) ^ 2,
        (partC true (gramMat d' X i i) - partC true (A i i)) ^ 2,
        outF d' (fun _ => 0) 0 false (colC X i)] o) (fun o => by fin_cases o; exacts [p1, q1, sF])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at S1 S2 S3
    simp only [← hnorm] at S1 S2 S3
    have hf0 := ratio_outF_nonneg d (fun _ => 0) 0 false (colC X i)
    obtain ⟨R1, R2, R3⟩ := gen_root hγ0 S1 (fun d' => add_nonneg (sq_nonneg _)
      (ratio_outF_nonneg d' (fun _ => 0) 0 false (colC X i)))
      (show 0 < e * (∑ y, |X y i|) ^ 2 by positivity)
    obtain ⟨ε, hε⟩ : ∃ ε, ε = e * (∑ y, |X y i|) ^ 2 := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; positivity
    rw [← hε] at R1 R2 R3 ⊢
    rw [← hd] at R2 R3
    obtain ⟨w, hw⟩ : ∃ w, w = wNorm 4 d.mass (srcOut d (fun _ => 0) 0 false (colC X i)) := ⟨_, rfl⟩
    have hw2 : w ^ 2 = √(outF d (fun _ => 0) 0 false (colC X i)) := by rw [ratio_sqrt_outF, hw]
    have hw4 : outF d (fun _ => 0) 0 false (colC X i) = w ^ 4 := by simp only [hw, outF]
    have hw0 : 0 ≤ w := by
      have hp := ratio_node_pt hN
      rw [← hd] at hp
      have a1 := hp.2.1
      have a2 := hp.2.2.1
      have a3 : ∀ a, 0 ≤ d.mass a := fun a => by
        unfold RespData.mass RespData.h; positivity
      rw [hw]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (a3 a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    simp only [← hw, zero_add, Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero,
      ← hw2] at g1 g2 r2 m2
    obtain ⟨N, hNe⟩ : ∃ N, N = outN d (fun _ => 0) 0 false (colC X i) := ⟨_, rfl⟩
    rw [← hNe] at g1 r1 m1 hn0 ⊢
    rw [hnorm, ← hxr, ← hxm, hw4] at R2 R3
    rw [hw4]
    obtain ⟨b, hb⟩ : ∃ b, b = √(xr ^ 2 + xm ^ 2 + w ^ 4 + ε ^ 2) := ⟨_, rfl⟩
    have hb2 : b ^ 2 = xr ^ 2 + xm ^ 2 + w ^ 4 + ε ^ 2 := by rw [hb, Real.sq_sqrt (by positivity)]
    have hb0 : 0 < b := by rw [hb]; exact Real.sqrt_pos.2 (by positivity)
    have b1 : |xr| ≤ b := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg xm, pow_nonneg hw0 4]) hb0.le
    have b2 : |xm| ≤ b := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg xr, pow_nonneg hw0 4]) hb0.le
    have b3 : w ^ 2 ≤ b := by
      refine abs_le_of_sq_le_sq' ?_ hb0.le |>.2
      nlinarith [sq_nonneg xr, sq_nonneg xm]
    have b4 : w ^ 2 ≤ √(w ^ 4 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hw20 := pow_nonneg hw0 2
    -- the brackets
    have hbR := ratio_bracket_nonneg (H0 := H0) (E := E) hγ0
      (fun d' => partC false (gramMat d' X i i)) Z s
    have hbM := ratio_bracket_nonneg (H0 := H0) (E := E) hγ0
      (fun d' => partC true (gramMat d' X i i)) Z s
    have k1 := ratio_sqrt_scale hCa.le hγ0.le hw20 r2
    have k2 := ratio_sqrt_scale hCa.le hγ0.le hw20 m2
    rw [← hb] at R2
    rw [← hb2] at R3
    refine ⟨R1, ?_, ?_⟩
    · refine R2.trans ?_
      rw [div_le_iff₀ (by positivity), S2, p2, q2]
      have t1 : ∀ x g : ℝ, |x| ≤ b → |g| ≤ Ca * √γ * N → 2 * x * g ≤ 2 * b * (Ca * N) := by
        intro x g hx hg
        calc _ ≤ |2 * x * g| := le_abs_self _
          _ = 2 * |x| * |g| := by rw [abs_mul, abs_mul, abs_two]
          _ ≤ 2 * b * (Ca * √γ * N) := by gcongr
          _ ≤ 2 * b * (Ca * 1 * N) := by gcongr
          _ = _ := by ring
      have t2 := t1 _ _ b1 r1
      have t3 := t1 _ _ b2 m1
      have t4 : Ca ^ 2 * γ * (w ^ 2) ^ 2 ≤ Ca ^ 2 * b * w ^ 2 := by
        calc _ ≤ Ca ^ 2 * 1 * (w ^ 2 * w ^ 2) := by rw [sq (w ^ 2)]; gcongr; exact hγ.2
          _ ≤ Ca ^ 2 * 1 * (b * w ^ 2) := by gcongr
          _ = _ := by ring
      have t5 : C1 * w ^ 2 * N ≤ C1 * b * N := by gcongr
      have t6 : w * √N ≤ (w ^ 2 + N) / 2 := by
        nlinarith [sq_nonneg (w - √N), Real.sq_sqrt hn0]
      have t7 : Cb * √γ * (w ^ 2 * N + w ^ 3 * √N) ≤ Cb * b * (2 * N + w ^ 2) := by
        calc _ = Cb * √γ * (w ^ 2 * (N + w * √N)) := by ring
          _ ≤ Cb * 1 * (b * (N + (w ^ 2 + N) / 2)) := by gcongr
          _ = Cb * b * (N + (w ^ 2 + N) / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have t8 : 0 ≤ w ^ 4 := by positivity
      have t9 : N + w ^ 2 ≤ N + √(w ^ 4 + ε ^ 2) := by linarith
      have t10 : K * (N + w ^ 2) * (2 * b) ≤ K * (N + √(w ^ 4 + ε ^ 2)) * (2 * b) := by gcongr
      refine le_trans ?_ t10
      have t11 : 0 ≤ b * N := by positivity
      have t12 : 0 ≤ b * w ^ 2 := by positivity
      have t13 := g1
      calc _ ≤ 2 * (2 * b * (Ca * N)) + 2 * (Ca ^ 2 * b * w ^ 2) + C1 * b * N +
            Cb * b * (2 * N + w ^ 2) := by linarith
        _ = (4 * Ca + C1 + 2 * Cb) * (b * N) + (2 * Ca ^ 2 + Cb) * (b * w ^ 2) := by ring
        _ ≤ 2 * K * (b * N) + 2 * K * (b * w ^ 2) := by
            have := sq_nonneg Ca
            gcongr <;> rw [hK] <;> linarith
        _ = _ := by ring
    · rw [R3]
      have u1 : √(bracketAt H0 E γ (fun d' => (partC false (gramMat d' X i i) -
          partC false (A i i)) ^ 2) Z s) ≤ 2 * b * (Ca * √γ * w ^ 2) := by
        rw [p3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_two]
        gcongr
      have u2 : √(bracketAt H0 E γ (fun d' => (partC true (gramMat d' X i i) -
          partC true (A i i)) ^ 2) Z s) ≤ 2 * b * (Ca * √γ * w ^ 2) := by
        rw [q3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_two]
        gcongr
      have u3 : √(bracketAt H0 E γ (fun d' => outF d' (fun _ => 0) 0 false (colC X i)) Z s) ≤
          2 * b * ((Cb + 1) * √γ * w ^ 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        refine g2.trans ?_
        have v1 : Cb ≤ (Cb + 1) ^ 2 := by nlinarith
        have v2 : (w ^ 2) ^ 2 ≤ b ^ 2 := by gcongr
        calc Cb * γ * w ^ 6 * w ^ 2 = Cb * γ * ((w ^ 2) ^ 2 * w ^ 4) := by ring
          _ ≤ (Cb + 1) ^ 2 * γ * (b ^ 2 * w ^ 4) := by gcongr
          _ ≤ (Cb + 1) ^ 2 * γ * (4 * (b ^ 2 * w ^ 4)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : 0 ≤ b ^ 2 * w ^ 4 := by positivity
              linarith
          _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ0.le]; ring
      have u4 : √(4 * b ^ 2) = 2 * b := by
        rw [show 4 * b ^ 2 = (2 * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [Real.sqrt_div' _ (by positivity), u4, div_le_iff₀ (by positivity)]
      refine (S3.trans (add_le_add (add_le_add u1 u2) u3)).trans ?_
      calc _ = (2 * Ca + Cb + 1) * √γ * w ^ 2 * (2 * b) := by ring
        _ ≤ K * √γ * √(w ^ 4 + ε ^ 2) * (2 * b) := by
            have : 2 * Ca + Cb + 1 ≤ K := by rw [hK]; nlinarith [sq_nonneg Ca]
            gcongr
  have hfun : diagRoot e X A = fun d' => ∑ i, √(‖gramMat d' X i i - A i i‖ ^ 2 +
      outF d' (fun _ => 0) 0 false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2) := by
    funext d'
    simp only [diagRoot]
  obtain ⟨-, h2, h3⟩ := gen_sum hγ0 _ fun i => (one i).1
  rw [hfun]
  constructor
  · rw [h2]
    unfold sumN sumSe
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (one i).2.1
  · refine h3.trans ?_
    unfold sumSe
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (one i).2.2

/-- A quotient by the comparison function `H = κ₀(uβ_s)^λ + h` of §37.3 [sub:discard-3]: the
relative decay rate of `H` is at most `λ`, so the damping loses at most `λ`, and `2λ` for the
quotient by `H²`; the bracket is divided by `H²` or `H⁴`. -/
theorem quot_rate {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hγ : 0 < γ)
    {Z : Site l → ℝ} {Φ : RespData l → ℝ} (hΦ : SmoothAt H0 E γ Φ Z s) (h0 : ∀ d, 0 ≤ Φ d)
    {κ₀ lam h : ℝ} (hκ : 0 < κ₀) (hlam : 0 ≤ lam) (hh : 0 < h) (d : RespData l)
    (hd : d = stateData' H0 E γ (Z, s)) :
    genAt H0 E γ (fun d' => Φ d' / compH κ₀ lam h d') Z s ≤
        genAt H0 E γ Φ Z s / compH κ₀ lam h d + lam * (Φ d / compH κ₀ lam h d) ∧
      bracketAt H0 E γ (fun d' => Φ d' / compH κ₀ lam h d') Z s =
        bracketAt H0 E γ Φ Z s / compH κ₀ lam h d ^ 2 ∧
      genAt H0 E γ (fun d' => Φ d' / compH κ₀ lam h d' ^ 2) Z s ≤
        genAt H0 E γ Φ Z s / compH κ₀ lam h d ^ 2 + 2 * lam * (Φ d / compH κ₀ lam h d ^ 2) ∧
      bracketAt H0 E γ (fun d' => Φ d' / compH κ₀ lam h d' ^ 2) Z s =
        bracketAt H0 E γ Φ Z s / compH κ₀ lam h d ^ 4 := by
  obtain ⟨k1, k2, k3⟩ := ratio_compH (H0 := H0) (E := E) (s := s) hγ Z κ₀ lam h
  rw [← hd] at k2
  have hr : 0 ≤ regOf κ₀ lam d := by
    have a1 : 0 < d.m := by rw [hd, ratio_state_m]; exact one_div_pos.2 hγ
    have a2 : 0 < d.β := by rw [hd, ratio_state_beta]; exact mul_pos hγ (Real.exp_pos _)
    unfold regOf; positivity
  have hH : 0 < compH κ₀ lam h d := by unfold compH; linarith
  have hrH : regOf κ₀ lam d ≤ compH κ₀ lam h d := by unfold compH; linarith
  obtain ⟨c1, c2, -, c4⟩ := ratio_quot hγ hΦ k1 (Φ d) (compH κ₀ lam h d) (by rw [hd]) (by rw [hd])
    hH
  obtain ⟨-, e2, -, e4⟩ := ratio_quot hγ c1 k1 (Φ d / compH κ₀ lam h d) (compH κ₀ lam h d)
    (by rw [hd]) (by rw [hd]) hH
  have hP := h0 d
  have first : genAt H0 E γ (fun d' => Φ d' / compH κ₀ lam h d') Z s ≤
      genAt H0 E γ Φ Z s / compH κ₀ lam h d + lam * (Φ d / compH κ₀ lam h d) := by
    refine c2.trans ?_
    rw [k2, k3]
    simp only [Real.sqrt_zero, mul_zero, zero_div, add_zero]
    have : -(Φ d * (-lam * regOf κ₀ lam d) / compH κ₀ lam h d ^ 2) ≤
        lam * (Φ d / compH κ₀ lam h d) := by
      rw [show -(Φ d * (-lam * regOf κ₀ lam d) / compH κ₀ lam h d ^ 2) =
        lam * (Φ d / compH κ₀ lam h d) * (regOf κ₀ lam d / compH κ₀ lam h d) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hH).2 hrH)
    linarith
  have hsq : (fun d' => Φ d' / compH κ₀ lam h d' ^ 2) =
      fun d' => Φ d' / compH κ₀ lam h d' / compH κ₀ lam h d' := by
    funext d'; rw [div_div, sq]
  refine ⟨first, c4 k3, ?_, ?_⟩
  · rw [hsq]
    refine e2.trans ?_
    rw [k2, k3]
    simp only [Real.sqrt_zero, mul_zero, zero_div, add_zero]
    have h1 : -(Φ d / compH κ₀ lam h d * (-lam * regOf κ₀ lam d) / compH κ₀ lam h d ^ 2) ≤
        lam * (Φ d / compH κ₀ lam h d ^ 2) := by
      rw [show -(Φ d / compH κ₀ lam h d * (-lam * regOf κ₀ lam d) / compH κ₀ lam h d ^ 2) =
        lam * (Φ d / compH κ₀ lam h d ^ 2) * (regOf κ₀ lam d / compH κ₀ lam h d) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hH).2 hrH)
    have h2 : genAt H0 E γ (fun d' => Φ d' / compH κ₀ lam h d') Z s / compH κ₀ lam h d ≤
        genAt H0 E γ Φ Z s / compH κ₀ lam h d ^ 2 + lam * (Φ d / compH κ₀ lam h d ^ 2) := by
      rw [div_le_iff₀ hH]
      refine first.trans (le_of_eq ?_)
      field_simp
    linarith
  · rw [hsq, e4 k3, c4 k3, div_div]
    ring

end AndersonEdge
