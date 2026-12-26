module

public import AndersonEdge.Stage.StageNode
public import AndersonEdge.Stage.EdgeFrame
public import AndersonEdge.Stage.StartOrdinary
public import Anderson2D.PathWarm.TwScalarNode

/-!
# The nodes of the scalar lines of the warm stage (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The free reference `U_r` of §17.3 at the free root `m`. -/
def stepTestBound_Uref {l : ℕ} [NeZero l] (E 𝔪 γ : ℝ) (m : ℂ) (r : ℝ) :
    Matrix (Site l) (Site l) ℝ :=
  refU (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    ((clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).m) r

section

variable {l : ℕ} [NeZero l]

/-- The facts of the frame used at the nodes: sizes, the free root and its gap, the window of the
reference `U_s` of §17.3, and the node hypotheses at a positive root whose data has
field within `1/4` of `m/Y` and `‖Q‖ ≤ 1/4`. -/
structure Tw_ScalarEnv (l : ℕ) [NeZero l] (E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V : ℝ) (m : ℂ) : Prop where
  /-- The size `𝔪` is at least `2048`. -/
  h𝔪 : 2048 ≤ 𝔪
  /-- The variance is positive. -/
  hγ : 0 < γ
  /-- `γ𝔪 ≤ 1`. -/
  hγ𝔪 : γ * 𝔪 ≤ 1
  /-- `Y = Im m > 0`. -/
  hY0 : 0 < m.im
  /-- `Y ≤ 𝔪`. -/
  hYm : m.im ≤ 𝔪
  /-- The parameter `𝔟` exceeds one. -/
  h𝔟 : 1 < 𝔟
  /-- `𝔟 ≤ 𝔪²`. -/
  h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ 2
  /-- The analytic radius `𝔟^{−dExp/10⁴}` is at most `1/4`. -/
  hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4
  /-- `Δ ≥ 0`. -/
  hΔ0 : 0 ≤ Δ
  /-- `Δ ≤ 1/4`. -/
  hΔ : Δ ≤ 1 / 4
  /-- The lower constant of (17.4) [eq:W4] is positive. -/
  hcg : 0 < cg
  /-- `m` is the free root of §17.2. -/
  hm : FreeRoot l E γ m
  /-- The free multipliers (17.4) [eq:W4]. -/
  hsym : FrameSymbol l 𝔪 γ E m cg Cg
  /-- The exponent of the side bound is nonnegative. -/
  hB₀ : 0 ≤ B₀
  /-- The upper bound of the side `l`. -/
  hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)
  /-- `𝔪^{63} ≤ γl²`. -/
  hside : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2
  /-- `V⁻¹ ≤ 1/𝔪`. -/
  hVγ : V⁻¹ ≤ 1 / 𝔪
  /-- `1/𝔪 ≤ V`. -/
  hγV : 1 / 𝔪 ≤ V
  /-- `V⁻¹ ≤ Y`. -/
  hVY : V⁻¹ ≤ m.im
  /-- `Y ≤ V`. -/
  hYV : m.im ≤ V
  /-- `l² ≤ V`. -/
  hlV : (l : ℝ) ^ 2 ≤ V
  /-- `V ≤ l⁴`. -/
  hVl : V ≤ ((l : ℝ) ^ 2) ^ 2
  /-- The correction radius is positive. -/
  hρ : 0 < ρ
  /-- The correction radius is at most `(3/4000)V^{−18}`. -/
  hρV : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)
  /-- `Π₀ ≼ U₀` for the reference operator of §17.3. -/
  hU1 : LoewnerLe offConst (stepTestBound_Uref (l := l) E 𝔪 γ m 0)
  /-- `U₀ ≼ V`. -/
  hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 γ m 0) (V • 1)
  /-- `c₀⁻¹(e^s − 1) ≤ V` for `0 ≤ s ≤ 60 log 𝔪`. -/
  hcV : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
    (symScale 𝔪 γ m)⁻¹ * (Real.exp s - 1) ≤ V
  /-- For `0 ≤ s ≤ 60 log 𝔪`, `(γe^{−s})⁻¹ ≤ V` and `𝒦(U_s) ≽ W⁻¹Π₀` with `2W ≤ V`. -/
  hgap : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 → (remVar γ s)⁻¹ ≤ V ∧
    ∃ W : ℝ, 0 < W ∧ 2 * W ≤ V ∧
      LoewnerLe (W⁻¹ • offConst) (offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m s))
  /-- The node hypotheses at a positive root. -/
  hpt : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (P η s : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
    IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν₀ →
    (∀ x, ‖(baseData H0 E 𝔪 γ m.im (Z, s) ν₀).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) →
    OpNormLe (analyticQ (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).G
      (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).β) (1 / 4) →
    (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).J 0 ≤
      η * (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).m → η ≤ 1 → 1 ≤ P →
    PassiveDiagLine (baseData H0 E 𝔪 γ m.im (Z, s) ν₀) P →
    PassDiagNode_Pt H0 E (1 / 𝔪) m.im ρ ((l : ℝ) ^ 2) 𝔪 (1 * (2 * B₀ + 64)) P η
      (Z, s + Real.log (1 / (𝔪 * γ))) ν₀

/-! ### Characters and the form of a convolution -/

/-- The character is symmetric in the frequency and the site. -/
private theorem scalarNode_phase_comm (k x : Site l) :
    Anderson2D.Fourier.phase l k x = Anderson2D.Fourier.phase l x k := by
  simp only [Anderson2D.Fourier.phase, mul_comm]

/-- The character is multiplicative in the site. -/
private theorem scalarNode_phase_add (k x y : Site l) :
    Anderson2D.Fourier.phase l k (x + y) =
      Anderson2D.Fourier.phase l k x * Anderson2D.Fourier.phase l k y := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site. -/
private theorem scalarNode_phase_conj (k x : Site l) :
    (starRingEnd ℂ) (Anderson2D.Fourier.phase l k x) = Anderson2D.Fourier.phase l k (-x) := by
  simp only [Anderson2D.Fourier.phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- The character at the frequency zero is one. -/
private theorem scalarNode_phase_zero (x : Site l) : Anderson2D.Fourier.phase l 0 x = 1 := by
  simp [Anderson2D.Fourier.phase]

/-- Orthogonality of the characters in the frequency. -/
private theorem scalarNode_phase_sum (w : Site l) :
    ∑ k : Site l, Anderson2D.Fourier.phase l k w = if w = 0 then (l : ℂ) ^ 2 else 0 := by
  simp only [scalarNode_phase_comm _ w]
  exact Anderson2D.Fourier.phase_sum w

/-- The form of the convolution with a real kernel `p` in Fourier variables. -/
private theorem scalarNode_parseval (p f : Site l → ℝ) :
    ∑ x, ∑ y, f x * p (y - x) * f y = ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
      (∑ c, (p c : ℂ) * Anderson2D.Fourier.phase l k c).re *
        Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) := by
  have key : ∑ k : Site l, (∑ c, (p c : ℂ) * Anderson2D.Fourier.phase l k c) *
      (Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) : ℂ) =
      (l : ℂ) ^ 2 * ∑ x, ∑ y, (f x : ℂ) * (p (y - x) : ℂ) * (f y : ℂ) := by
    have hterm : ∀ k : Site l, (∑ c, (p c : ℂ) * Anderson2D.Fourier.phase l k c) *
        (Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) : ℂ) =
        ∑ x, ∑ y, ∑ c, (f x : ℂ) * (p c : ℂ) * (f y : ℂ) *
          Anderson2D.Fourier.phase l k (c + x - y) := by
      intro k
      rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, Complex.conj_ofReal, scalarNode_phase_conj, sub_eq_add_neg,
        scalarNode_phase_add, scalarNode_phase_add]
      ring
    simp only [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : ∀ c : Site l, c + x - y = 0 ↔ c = y - x := fun c => by
      rw [sub_eq_zero, eq_sub_iff_add_eq]
    have hk : ∀ c : Site l, ∑ k : Site l, (f x : ℂ) * (p c : ℂ) * (f y : ℂ) *
        Anderson2D.Fourier.phase l k (c + x - y) =
        if c = y - x then (f x : ℂ) * (p c : ℂ) * (f y : ℂ) * (l : ℂ) ^ 2 else 0 := fun c => by
      rw [← Finset.mul_sum, scalarNode_phase_sum]
      simp only [hc, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h := congrArg Complex.re key
  have hl : ((l : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne l))
  rw [Complex.re_sum] at h
  simp only [Complex.re_mul_ofReal] at h
  rw [show (l : ℂ) ^ 2 * ∑ x, ∑ y, (f x : ℂ) * (p (y - x) : ℂ) * (f y : ℂ) =
      (((l : ℝ) ^ 2 * ∑ x, ∑ y, f x * p (y - x) * f y : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h
  rw [h, inv_mul_cancel_left₀ hl]

/-- `Σ_x f_x²` in Fourier variables. -/
private theorem scalarNode_sq (f : Site l → ℝ) :
    ∑ x, f x * f x = ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
      Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) := by
  have h := scalarNode_parseval (fun c : Site l => if c = 0 then (1 : ℝ) else 0) f
  have h1 : ∑ x, ∑ y, f x * (if y - x = 0 then (1 : ℝ) else 0) * f y = ∑ x, f x * f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [sub_eq_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h2 : ∀ k : Site l, ∑ c : Site l, (((if c = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) *
      Anderson2D.Fourier.phase l k c = 1 := fun k => by
    rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [hc])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [Anderson2D.Fourier.phase]
  rw [h1] at h
  simp only [h2, Complex.one_re, one_mul] at h
  exact h

/-- The form of the projection on constants. -/
private theorem scalarNode_quad_const (f : Site l → ℝ) :
    f ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ((∑ x, f x) * (∑ x, f x)) := by
  have h : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f =
      fun _ => ((l : ℝ) ^ 2)⁻¹ * ∑ x, f x := by
    funext a
    simp only [constProj, Matrix.mulVec, dotProduct, Matrix.of_apply, stb_card, Finset.mul_sum]
  rw [h]
  simp only [dotProduct, ← Finset.sum_mul]
  ring

/-- The form of `Π₀` in Fourier variables: every frequency but zero. -/
private theorem scalarNode_quad_off (f : Site l → ℝ) :
    f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) = ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
      (if k = 0 then (0 : ℝ) else 1) *
        Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) := by
  have h0 : Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l 0 x) =
      (∑ x, f x) * (∑ x, f x) := by
    simp only [scalarNode_phase_zero, mul_one, ← Complex.ofReal_sum, Complex.normSq_ofReal]
  have hsplit : ∀ n : Site l → ℝ,
      ∑ k : Site l, (if k = 0 then (0 : ℝ) else 1) * n k = (∑ k, n k) - n 0 := fun n => by
    have h : n 0 = ∑ k : Site l, if k = 0 then n k else 0 := by
      rw [Finset.sum_ite_eq']
      simp
    rw [eq_sub_iff_add_eq, h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [offConst, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, scalarNode_quad_const,
    hsplit (fun k => Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x)), h0,
    mul_sub, ← scalarNode_sq]
  rfl

/-! ### The free Laplacian of §17.2 -/

/-- The free resolvent depends on the difference of the sites only. -/
private theorem scalarNode_kernel_shift (z : ℂ) (a b : Site l) :
    Anderson2D.Fourier.freeKernel l z a b = Anderson2D.Fourier.freeKernel l z 0 (b - a) := by
  simp only [Anderson2D.Fourier.freeKernel, Matrix.of_apply, zero_sub, neg_sub]

/-- The free resolvent is even. -/
private theorem scalarNode_kernel_even (z : ℂ) (c : Site l) :
    Anderson2D.Fourier.freeKernel l z 0 (-c) = Anderson2D.Fourier.freeKernel l z 0 c := by
  simp only [Anderson2D.Fourier.freeKernel, Matrix.of_apply, zero_sub, neg_neg]
  refine congrArg _ (Fintype.sum_equiv (Equiv.neg (Site l)) _ _ fun k => ?_)
  have h : Anderson2D.Fourier.phase l (-k) (-c) = Anderson2D.Fourier.phase l k c := by
    simp only [Anderson2D.Fourier.phase, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg, neg_neg]
  rw [Equiv.neg_apply, Anderson2D.Fourier.dispersion_neg, h]

/-- Ward's identity at a free root: the step kernel `γ|F_{0c}|²` has total mass one. -/
private theorem scalarNode_kernel_sum {E γ : ℝ} {m : ℂ} (hγ : 0 < γ) (hm : FreeRoot l E γ m) :
    ∑ c : Site l, γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 c‖ ^ 2 = 1 := by
  have hY := edgeDefs_root_im hγ hm
  have hw := Anderson2D.Fourier.freeKernel_ward (freeZ γ E m) (0 : Site l)
  have h1 : Anderson2D.Fourier.freeGreenAvg l (freeZ γ E m) = m := hm.2.symm
  have h2 : (freeZ γ E m).im = γ * m.im := by simp [freeZ]
  have h3 : ∑ x : Site l, ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) x 0‖ ^ 2 =
      ∑ c : Site l, ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 c‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => by
      rw [scalarNode_kernel_shift _ x 0, zero_sub, scalarNode_kernel_even]
  rw [Anderson2D.Fourier.freeKernel_diag, h1, h2, h3] at hw
  rw [← Finset.mul_sum]
  exact mul_right_cancel₀ hY.ne' (by rw [one_mul]; linear_combination hw)

/-- The Laplacian of the free data of §17.2 is `h₀(I − P)` with `P_{ab} = γ|F_{0,b−a}|²`. -/
private theorem scalarNode_lap {E 𝔪 γ : ℝ} {m : ℂ} (hγ : 0 < γ) (hm : FreeRoot l E γ m) :
    (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap = symScale 𝔪 γ m •
      (1 - Matrix.of fun a b : Site l =>
        γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (b - a)‖ ^ 2) := by
  have hY := edgeDefs_root_im hγ hm
  have hz : (freeZ γ E m).im ≠ 0 := by
    have h : 0 < (freeZ γ E m).im := hm.1
    exact h.ne'
  have hrv : remVar γ 0 = γ := by simp [remVar]
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) fun _ => m)⁻¹ =
      Anderson2D.Fourier.freeKernel l (freeZ γ E m) := by
    have e : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
        hopping l - freeZ γ E m • (1 : Matrix (Site l) (Site l) ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [fieldPencil, respHam, hrv, freeZ]
        ring
      · simp [fieldPencil, respHam, hab]
    rw [e]
    exact Matrix.inv_eq_right_inv (Anderson2D.Fourier.hopping_sub_smul_mul_freeKernel _ hz)
  have hG : (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).G =
      ((m.im⁻¹ : ℝ) : ℂ) • Anderson2D.Fourier.freeKernel l (freeZ γ E m) := by
    change ((m.im⁻¹ : ℝ) : ℂ) •
      (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) fun _ => m)⁻¹ = _
    rw [hinv]
  have hy : ∀ x : Site l, (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).y x = 1 :=
    fun x => by
      change (m / (m.im : ℂ)).im = 1
      rw [Complex.div_ofReal_im, div_self hY.ne']
  have hh : (clData (l := l) E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).h =
      symScale 𝔪 γ m := by
    change m.im ^ 2 * remVar γ 0 / (𝔪 / m.im) = m.im ^ 3 * γ / 𝔪
    rw [hrv, div_div_eq_mul_div]
    ring
  have hT : ∀ a b : Site l, (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).T0 a b =
      symScale 𝔪 γ m *
        (γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (b - a)‖ ^ 2) := fun a b => by
    have hC : (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).C a b =
        ((m.im * γ : ℝ) : ℂ) * Anderson2D.Fourier.freeKernel l (freeZ γ E m) a b := by
      change ((m.im ^ 2 * remVar γ 0 : ℝ) : ℂ) *
        (Real.sqrt ((clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).y a) : ℂ) *
        (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).G a b *
        (Real.sqrt ((clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).y b) : ℂ) = _
      rw [hy, hy, hG, hrv, Real.sqrt_one, Matrix.smul_apply, smul_eq_mul]
      have h0 : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
      push_cast
      field_simp
    rw [RespData.T0, hC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      scalarNode_kernel_shift]
    change (m.im * γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (b - a)‖) ^ 2 /
      (𝔪 / m.im) = m.im ^ 3 * γ / 𝔪 *
        (γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (b - a)‖ ^ 2)
    rw [div_div_eq_mul_div]
    ring
  ext a b
  rw [RespData.Lap, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.of_apply, hT, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · rw [RespData.mass, hh, hy]
    ring
  · ring

/-- The form of the free Laplacian in Fourier variables: the multiplier is `h₀(1 − P̂₀)`. -/
private theorem scalarNode_quad_lap {E 𝔪 γ : ℝ} {m : ℂ} (hγ : 0 < γ) (hm : FreeRoot l E γ m)
    (f : Site l → ℝ) :
    f ⬝ᵥ ((clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
        (symScale 𝔪 γ m * (1 - (freePhat l γ (freeZ γ E m) k).re)) *
          Complex.normSq (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) := by
  obtain ⟨p, hp⟩ : ∃ p : Site l → ℝ,
      p = fun c => γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 c‖ ^ 2 := ⟨_, rfl⟩
  have hpar := scalarNode_parseval p f
  have hPh : ∀ k : Site l, (∑ c, (p c : ℂ) * Anderson2D.Fourier.phase l k c) =
      freePhat l γ (freeZ γ E m) k := fun k => by
    rw [hp]
    rfl
  simp only [hPh] at hpar
  have hform : f ⬝ᵥ ((Matrix.of fun a b : Site l => p (b - a)) *ᵥ f) =
      ∑ x, ∑ y, f x * p (y - x) * f y := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have hL : (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap =
      symScale 𝔪 γ m • (1 - Matrix.of fun a b : Site l => p (b - a)) := by
    rw [scalarNode_lap hγ hm, hp]
  rw [hL, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub, hform, hpar,
    show f ⬝ᵥ f = ∑ x, f x * f x from rfl, scalarNode_sq, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The first nonzero frequencies have size at least `1/l`. -/
private theorem scalarNode_freqNorm {k : Site l} (hk : k ≠ 0) : (l : ℝ)⁻¹ ≤ freqNorm l k := by
  have hc : ∀ x : ZMod l, x ≠ 0 → 1 ≤ cyclicDist x 0 := fun x hx => by
    refine le_min ?_ ?_
    · rw [sub_zero]
      exact Nat.one_le_iff_ne_zero.2 fun h => hx ((ZMod.val_eq_zero x).1 h)
    · rw [zero_sub]
      exact Nat.one_le_iff_ne_zero.2 fun h => hx (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 h))
  have h1 : (1 : ℝ) ≤ (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 := by
    by_cases h : k.1 = 0
    · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h h2)
      have h3 : (1 : ℝ) ≤ cyclicDist k.2 0 := by exact_mod_cast hc _ h2
      nlinarith [sq_nonneg (cyclicDist k.1 0 : ℝ)]
    · have h3 : (1 : ℝ) ≤ cyclicDist k.1 0 := by exact_mod_cast hc _ h
      nlinarith [sq_nonneg (cyclicDist k.2 0 : ℝ)]
  have h2 : 1 ≤ Real.sqrt ((cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  unfold freqNorm
  rw [inv_eq_one_div]
  calc 1 / (l : ℝ) ≤ 2 * Real.pi / l * 1 := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (Nat.cast_nonneg l)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A matrix whose form vanishes only at zero is invertible. -/
private theorem scalarNode_det {M : Matrix (Site l) (Site l) ℝ}
    (h : ∀ v : Site l → ℝ, v ⬝ᵥ (M *ᵥ v) = 0 → v = 0) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (h v (by rw [hMv, dotProduct_zero]))

/-- The inverse off constants of a nonzero multiple of `Π₀`. -/
private theorem scalarNode_smul_off {t : ℝ} (ht : t ≠ 0) :
    IsUnit (t • offConst + constProj : Matrix (Site l) (Site l) ℝ).det ∧
      offConstInv (t • offConst : Matrix (Site l) (Site l) ℝ) = t⁻¹ • offConst := by
  obtain ⟨hPP, -, hOP, hPO, hOO, -⟩ := stb_proj (l := l)
  have h : (t • offConst + constProj) * (t⁻¹ • offConst + constProj) =
      (1 : Matrix (Site l) (Site l) ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, hOO, hOP, hPO, hPP,
      smul_smul, smul_zero, add_zero, zero_add]
    rw [inv_mul_cancel₀ ht, one_smul, offConst, sub_add_cancel]
  refine ⟨Matrix.isUnit_det_of_right_inverse h, ?_⟩
  rw [offConstInv, Matrix.inv_eq_right_inv h, add_sub_cancel_right]

/-- At a free root with the multipliers (17.4) [eq:W4] the free Laplacian is symmetric, kills
constants, is nonnegative, and `𝓛₀ + Π` is definite. -/
private theorem scalarNode_free {E 𝔪 γ cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (hcf : 0 < cf) (hsymb : FrameSymbol l 𝔪 γ E m cf Cf) :
    let L := (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    Lᵀ = L ∧ L * constProj = 0 ∧ LoewnerLe 0 L ∧
      ∀ v : Site l → ℝ, v ⬝ᵥ ((L + constProj) *ᵥ v) = 0 → v = 0 := by
  intro L
  have hY := edgeDefs_root_im hγ hm
  have hh : 0 < symScale 𝔪 γ m := by
    unfold symScale
    positivity
  have hL : L = symScale 𝔪 γ m • (1 - Matrix.of fun a b : Site l =>
      γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (b - a)‖ ^ 2) := scalarNode_lap hγ hm
  have he : ∀ a b : Site l,
      γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (a - b)‖ ^ 2 =
        γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (b - a)‖ ^ 2 := fun a b => by
    rw [← neg_sub b a, scalarNode_kernel_even]
  have hsymm : Lᵀ = L := by
    rw [hL]
    ext a b
    rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, he a b]
    by_cases h : a = b
    · subst h
      rfl
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  have hrow : ∀ a : Site l, ∑ c, L a c = 0 := fun a => by
    have h1 : ∑ c : Site l,
        γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 (c - a)‖ ^ 2 = 1 := by
      rw [← scalarNode_kernel_sum hγ hm]
      exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun c => rfl
    rw [hL]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, h1, sub_self, mul_zero]
  have hLP : L * constProj = 0 := by
    ext a b
    simp only [Matrix.mul_apply, constProj, Matrix.of_apply, Matrix.zero_apply,
      ← Finset.sum_mul, hrow, zero_mul]
  have hA0 : (freePhat l γ (freeZ γ E m) 0).re = 1 := by
    have h : freePhat l γ (freeZ γ E m) 0 = ((∑ c : Site l,
        γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [scalarNode_phase_zero, mul_one]
    rw [h, scalarNode_kernel_sum hγ hm, Complex.ofReal_one, Complex.one_re]
  have hA : ∀ k : Site l, k ≠ 0 → 0 < 1 - (freePhat l γ (freeZ γ E m) k).re := fun k hk => by
    obtain ⟨-, -, h3, -, -⟩ := hsymb.1 k
    have hν : 0 < freqNorm l k := lt_of_lt_of_le
      (inv_pos.2 (by exact_mod_cast NeZero.pos l)) (scalarNode_freqNorm hk)
    exact lt_of_lt_of_le
      (mul_pos hcf (lt_min (by positivity) (div_pos (pow_pos hν 2) hh))) h3
  have hterm : ∀ (v : Site l → ℝ) (k : Site l),
      0 ≤ (symScale 𝔪 γ m * (1 - (freePhat l γ (freeZ γ E m) k).re)) *
        Complex.normSq (∑ x, (v x : ℂ) * Anderson2D.Fourier.phase l k x) := fun v k => by
    refine mul_nonneg (mul_nonneg hh.le ?_) (Complex.normSq_nonneg _)
    by_cases hk : k = 0
    · rw [hk, hA0, sub_self]
    · exact (hA k hk).le
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos (by exact_mod_cast NeZero.pos l) 2
  have hquad : ∀ v : Site l → ℝ, 0 ≤ v ⬝ᵥ (L *ᵥ v) := fun v => by
    rw [show v ⬝ᵥ (L *ᵥ v) = _ from scalarNode_quad_lap hγ hm v]
    exact mul_nonneg (inv_nonneg.2 hl2.le) (Finset.sum_nonneg fun k _ => hterm v k)
  refine ⟨hsymm, hLP, fun v => ?_, fun v hv => ?_⟩
  · rw [Matrix.zero_mulVec, dotProduct_zero]
    exact hquad v
  have hc : v ⬝ᵥ (constProj *ᵥ v) = ((l : ℝ) ^ 2)⁻¹ * ((∑ x, v x) * (∑ x, v x)) :=
    scalarNode_quad_const v
  have hc0 : 0 ≤ v ⬝ᵥ (constProj *ᵥ v) := by
    rw [hc]
    exact mul_nonneg (inv_nonneg.2 hl2.le) (mul_self_nonneg _)
  rw [Matrix.add_mulVec, dotProduct_add] at hv
  have h1 : v ⬝ᵥ (L *ᵥ v) = 0 := by linarith [hquad v]
  have h2 : v ⬝ᵥ (constProj *ᵥ v) = 0 := by linarith [hquad v]
  have hs : (∑ x, v x) = 0 := by
    rw [hc] at h2
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (inv_ne_zero hl2.ne'))
  rw [show v ⬝ᵥ (L *ᵥ v) = _ from scalarNode_quad_lap hγ hm v] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm v k).1
    ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero hl2.ne'))
  have h4 : ∀ k : Site l,
      Complex.normSq (∑ x, (v x : ℂ) * Anderson2D.Fourier.phase l k x) = 0 := fun k => by
    by_cases hk : k = 0
    · subst hk
      simp only [scalarNode_phase_zero, mul_one, ← Complex.ofReal_sum, hs, Complex.ofReal_zero,
        map_zero]
    · exact (mul_eq_zero.1 (h3 k (Finset.mem_univ k))).resolve_left
        (mul_pos hh (hA k hk)).ne'
  have h5 : ∑ x, v x * v x = 0 := by
    rw [scalarNode_sq, Finset.sum_eq_zero (fun k _ => h4 k), mul_zero]
  funext x
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (v x)).1 h5 x
      (Finset.mem_univ x))

/-- `𝒦₀ = 𝓛₀⁻¹` off constants is symmetric, nonnegative and kills constants, and `𝓛₀ + Π` is
invertible. -/
private theorem scalarNode_inv {E 𝔪 γ cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (hcf : 0 < cf) (hsymb : FrameSymbol l 𝔪 γ E m cf Cf) :
    let L := (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    (offConstInv L)ᵀ = offConstInv L ∧ LoewnerLe 0 (offConstInv L) ∧
      offConstInv L * constProj = 0 ∧ IsUnit (L + constProj).det := by
  intro L
  obtain ⟨hLT, hLP, hL0, hpd⟩ := scalarNode_free h𝔪 hγ hm hcf hsymb
  have hdet : IsUnit (L + constProj).det := scalarNode_det hpd
  obtain ⟨hKP, -, hKL, hKT⟩ := stb_K hLT hLP hdet
  have hPK : (constProj : Matrix (Site l) (Site l) ℝ) * offConstInv L = 0 := by
    have h := congrArg Matrix.transpose hKP
    rwa [Matrix.transpose_mul, hKT, Matrix.transpose_zero, (stb_proj (l := l)).2.1] at h
  have hKLK : offConstInv L * L * offConstInv L = offConstInv L := by
    rw [hKL, offConst, Matrix.sub_mul, Matrix.one_mul, hPK, sub_zero]
  refine ⟨hKT, fun f => ?_, hKP, hdet⟩
  rw [Matrix.zero_mulVec, dotProduct_zero]
  have h := hL0 (offConstInv L *ᵥ f)
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  refine h.trans_eq ?_
  conv_rhs => rw [← hKLK]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec f,
    ← Matrix.mulVec_transpose, hKT]

/-- `c₀ = β₀/m₀ = Y³γ/𝔪 = h₀` for the free reference §17.3. -/
theorem tw_scalar_c0 {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im) :
    (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).m = symScale 𝔪 γ m := by
  simp only [clData, remVar, neg_zero, Real.exp_zero, symScale]
  field_simp

/-- `U_s = 𝒦₀ + h₀⁻¹(e^s − 1)Π₀`. -/
private theorem scalarNode_Uref {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im)
    (s : ℝ) :
    stepTestBound_Uref (l := l) E 𝔪 γ m s =
      offConstInv (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap +
        ((symScale 𝔪 γ m)⁻¹ * (Real.exp s - 1)) • offConst := by
  rw [← tw_scalar_c0 (l := l) (E := E) h𝔪 hγ hY]
  rfl

/-- For `s ≥ 0` the reference `U_s` is symmetric, nonnegative, kills constants, and `U_s + Π` is
invertible. -/
private theorem scalarNode_Uref_facts {E 𝔪 γ cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (hcf : 0 < cf) (hsymb : FrameSymbol l 𝔪 γ E m cf Cf) (s : ℝ)
    (hs : 0 ≤ s) :
    let U := stepTestBound_Uref (l := l) E 𝔪 γ m s
    Uᵀ = U ∧ LoewnerLe 0 U ∧ U * constProj = 0 ∧ IsUnit (U + constProj).det := by
  intro U
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨hLT, hLP, hL0, hpd⟩ := scalarNode_free h𝔪 hγ hm hcf hsymb
  obtain ⟨hKT, hK0, hKP, hdet⟩ := scalarNode_inv h𝔪 hγ hm hcf hsymb
  obtain ⟨-, -, hOP, -, -, hOT⟩ := stb_proj (l := l)
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Site l) (Site l) ℝ,
      L = (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap := ⟨_, rfl⟩
  rw [← hL] at hLT hLP hL0 hpd hKT hK0 hKP hdet
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (symScale 𝔪 γ m)⁻¹ * (Real.exp s - 1) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    refine mul_nonneg (inv_nonneg.2 ?_) (sub_nonneg.2 (Real.one_le_exp hs))
    unfold symScale
    positivity
  have hU : U = offConstInv L + a • offConst := by
    rw [hL, ha]
    exact scalarNode_Uref h𝔪 hγ hY s
  have hK : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (offConstInv L *ᵥ f) := fun f => by
    have h := hK0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at h
  have hform : ∀ f : Site l → ℝ, f ⬝ᵥ (U *ᵥ f) =
      f ⬝ᵥ (offConstInv L *ᵥ f) + a * (f ⬝ᵥ (offConst *ᵥ f)) := fun f => by
    rw [hU, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨?_, fun f => ?_, ?_, ?_⟩
  · rw [hU, Matrix.transpose_add, Matrix.transpose_smul, hKT, hOT]
  · rw [Matrix.zero_mulVec, dotProduct_zero, hform]
    exact add_nonneg (hK f) (mul_nonneg ha0 (stb_off_form f).1)
  · rw [hU, Matrix.add_mul, hKP, smul_mul_assoc, hOP, smul_zero, add_zero]
  refine scalarNode_det fun v hv => ?_
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = (L + constProj)⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hvw : v = (L + constProj) *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 : v ⬝ᵥ ((L + constProj)⁻¹ *ᵥ v) = w ⬝ᵥ ((L + constProj) *ᵥ w) := by
    rw [← hw, ← hvw, dotProduct_comm]
  have h2 : 0 ≤ w ⬝ᵥ ((L + constProj) *ᵥ w) := by
    have h3 := hL0 w
    rw [Matrix.zero_mulVec, dotProduct_zero] at h3
    rw [Matrix.add_mulVec, dotProduct_add, scalarNode_quad_const]
    exact add_nonneg h3 (mul_nonneg (by positivity) (mul_self_nonneg _))
  have h4 : U + constProj = (L + constProj)⁻¹ + a • offConst := by
    rw [hU, offConstInv]
    abel
  rw [h4, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    h1] at hv
  have h5 : w ⬝ᵥ ((L + constProj) *ᵥ w) = 0 := by
    have h6 := mul_nonneg ha0 (stb_off_form v).1
    linarith
  rw [hvw, hpd w h5, Matrix.mulVec_zero]

/-- `(c_f/l²)Π₀ ≼ 𝓛₀ ≼ Π₀` when `2Y³γ ≤ 𝔪` and `𝔪 ≤ Y²γl²`, from (17.4) [eq:W4]. -/
private theorem scalarNode_window {E 𝔪 γ cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (hcf : 0 < cf) (hsymb : FrameSymbol l 𝔪 γ E m cf Cf)
    (h1 : 2 * m.im ^ 3 * γ ≤ 𝔪) (h2 : 𝔪 ≤ m.im ^ 2 * γ * (l : ℝ) ^ 2) :
    let L := (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    LoewnerLe ((cf / (l : ℝ) ^ 2) • offConst) L ∧ LoewnerLe L offConst := by
  intro L
  have hY := edgeDefs_root_im hγ hm
  have hh : 0 < symScale 𝔪 γ m := by
    unfold symScale
    positivity
  have hh2 : 2 * symScale 𝔪 γ m ≤ 1 := by
    unfold symScale
    rw [mul_div_assoc', div_le_one h𝔪, ← mul_assoc]
    exact h1
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos (by exact_mod_cast NeZero.pos l) 2
  have hA0 : symScale 𝔪 γ m * (1 - (freePhat l γ (freeZ γ E m) 0).re) = 0 := by
    have h : freePhat l γ (freeZ γ E m) 0 = ((∑ c : Site l,
        γ * ‖Anderson2D.Fourier.freeKernel l (freeZ γ E m) 0 c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [scalarNode_phase_zero, mul_one]
    rw [h, scalarNode_kernel_sum hγ hm, Complex.ofReal_one, Complex.one_re, sub_self, mul_zero]
  have hA : ∀ k : Site l, k ≠ 0 →
      cf / (l : ℝ) ^ 2 ≤ symScale 𝔪 γ m * (1 - (freePhat l γ (freeZ γ E m) k).re) ∧
        symScale 𝔪 γ m * (1 - (freePhat l γ (freeZ γ E m) k).re) ≤ 1 := fun k hk => by
    obtain ⟨-, hP, h3, -, -⟩ := hsymb.1 k
    have hν := scalarNode_freqNorm hk
    have hν2 : ((l : ℝ) ^ 2)⁻¹ ≤ freqNorm l k ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg l)) hν 2
    have hY2 : ((l : ℝ) ^ 2)⁻¹ ≤ symScale 𝔪 γ m * (1 / m.im) := by
      have e : symScale 𝔪 γ m * (1 / m.im) = m.im ^ 2 * γ / 𝔪 := by
        unfold symScale
        field_simp
      rw [e, inv_eq_one_div, div_le_div_iff₀ hl2 h𝔪, one_mul]
      exact h2
    have e : symScale 𝔪 γ m * (cf * min (1 / m.im) (freqNorm l k ^ 2 / symScale 𝔪 γ m)) =
        cf * min (symScale 𝔪 γ m * (1 / m.im)) (freqNorm l k ^ 2) := by
      rw [mul_left_comm, mul_min_of_nonneg _ _ hh.le, mul_div_cancel₀ _ hh.ne']
    refine ⟨?_, ?_⟩
    · calc cf / (l : ℝ) ^ 2 = cf * ((l : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ cf * min (symScale 𝔪 γ m * (1 / m.im)) (freqNorm l k ^ 2) :=
            mul_le_mul_of_nonneg_left (le_min hY2 hν2) hcf.le
        _ ≤ _ := e ▸ mul_le_mul_of_nonneg_left h3 hh.le
    · have h4 : 1 - (freePhat l γ (freeZ γ E m) k).re ≤ 2 := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hh.le
      linarith
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, scalarNode_quad_off,
      show f ⬝ᵥ (L *ᵥ f) = _ from scalarNode_quad_lap hγ hm f, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.2 hl2.le)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    split_ifs with hk
    · rw [hk, mul_zero, hA0]
    · rw [mul_one]
      exact (hA k hk).1
  · rw [scalarNode_quad_off, show f ⬝ᵥ (L *ᵥ f) = _ from scalarNode_quad_lap hγ hm f]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.2 hl2.le)
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    split_ifs with hk
    · rw [hk, hA0]
    · exact (hA k hk).2

/-- `Π₀ ≼ 𝒦₀ ≼ (l²/c_f)Π₀` when `2Y³γ ≤ 𝔪` and `𝔪 ≤ Y²γl²`. -/
private theorem scalarNode_inv_window {E 𝔪 γ cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (hcf : 0 < cf) (hsymb : FrameSymbol l 𝔪 γ E m cf Cf)
    (h1 : 2 * m.im ^ 3 * γ ≤ 𝔪) (h2 : 𝔪 ≤ m.im ^ 2 * γ * (l : ℝ) ^ 2) :
    let L := (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    LoewnerLe offConst (offConstInv L) ∧
      LoewnerLe (offConstInv L) (((l : ℝ) ^ 2 / cf) • offConst) := by
  intro L
  obtain ⟨hLT, hLP, hL0, hpd⟩ := scalarNode_free h𝔪 hγ hm hcf hsymb
  obtain ⟨-, -, -, hdet⟩ := scalarNode_inv h𝔪 hγ hm hcf hsymb
  obtain ⟨hlo, hhi⟩ := scalarNode_window h𝔪 hγ hm hcf hsymb h1 h2
  obtain ⟨-, -, hOP, -, -, hOT⟩ := stb_proj (l := l)
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos (by exact_mod_cast NeZero.pos l) 2
  have ht : 0 < cf / (l : ℝ) ^ 2 := div_pos hcf hl2
  refine ⟨?_, ?_⟩
  · have h := loewner_offConstInv_anti hLT hOT hL0 hLP hOP hdet hhi
    have e := (scalarNode_smul_off (l := l) one_ne_zero).2
    rw [one_smul, inv_one, one_smul] at e
    rwa [e] at h
  · have h0 : LoewnerLe 0 ((cf / (l : ℝ) ^ 2) • (offConst : Matrix (Site l) (Site l) ℝ)) :=
      fun f => by
        rw [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg ht.le (stb_off_form f).1
    have h := loewner_offConstInv_anti
      (A := (cf / (l : ℝ) ^ 2) • (offConst : Matrix (Site l) (Site l) ℝ)) (B := L)
      (by rw [Matrix.transpose_smul, hOT]) hLT h0 (by rw [smul_mul_assoc, hOP, smul_zero]) hLP
      (scalarNode_smul_off ht.ne').1 hlo
    rwa [(scalarNode_smul_off ht.ne').2, inv_div] at h

/-- `U_t − U_s = c₀⁻¹(e^t − e^s)Π₀`. -/
theorem tw_scalar_U_sub {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im) (s t : ℝ)
    (f : Site l → ℝ) :
    f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m t *ᵥ f) -
        f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m s *ᵥ f) =
      (symScale 𝔪 γ m)⁻¹ * (Real.exp t - Real.exp s) * (f ⬝ᵥ (offConst *ᵥ f)) := by
  rw [scalarNode_Uref h𝔪 hγ hY t, scalarNode_Uref h𝔪 hγ hY s]
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The form of the reference increases with the time. -/
theorem tw_scalar_U_mono {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im) {s t : ℝ}
    (hst : s ≤ t) (f : Site l → ℝ) :
    f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m s *ᵥ f) ≤
      f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m t *ᵥ f) := by
  have h := tw_scalar_U_sub (l := l) (E := E) h𝔪 hγ hY s t f
  have h0 : 0 ≤ (symScale 𝔪 γ m)⁻¹ * (Real.exp t - Real.exp s) *
      (f ⬝ᵥ (offConst *ᵥ f)) := by
    refine mul_nonneg (mul_nonneg (inv_nonneg.2 ?_)
      (sub_nonneg.2 (Real.exp_le_exp.2 hst))) (stb_off_form f).1
    unfold symScale
    positivity
  linarith

/-- At a frame of the warm stage the facts `Tw_ScalarEnv` hold for large `𝔪`, with `ρ = l^{−2a_ρ}`,
`Δ = 𝔟^{−ϑ}` and `V = (2/c + 1)l²`. -/
theorem tw_scalar_env (c C Ab B₀ aρ ϑ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (haρ : 19 ≤ aρ) (hϑ : 0 < ϑ) :
    ∃ 𝔪₀ : ℝ, ∀ (L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₀ ≤ 𝔪 → EdgeFrame c C Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
      Tw_ScalarEnv l E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) (𝔟 ^ (-ϑ)) c C B₀
        ((2 / c + 1) * (l : ℝ) ^ 2) m ∧
      𝔪 ^ (1 / Ab) ≤ 𝔟 ∧ c ≤ m.im ∧ m.im ≤ C * (2 + Real.log 𝔪) := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (passDiagData_nodePt c C 1 B₀ hc hC le_rfl hB₀)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 / c + 1 := ⟨_, rfl⟩
  have hc2 : 0 < 2 / c := div_pos two_pos hc
  have hκ1 : 1 ≤ κ := by linarith
  refine ⟨max (max M₁ 2048) (max (max C (1 / c)) (max (max (4000 / 3 * κ ^ 18) κ)
    (max (max (2 / c ^ 3) (2 * C ^ 3))
      (max ((4 ^ (1 / (dExp / 10000))) ^ Ab) ((4 ^ (1 / ϑ)) ^ Ab))))), ?_⟩
  intro L₀ Ag 𝔪 γ 𝔟 l _ E m n g N k h𝔪 hF
  rw [← hκ]
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨hm1, h2048⟩, ⟨hC𝔪, hc𝔪⟩, ⟨h18, hκ𝔪⟩, ⟨hc3, hC3⟩, hQ𝔪, hΔ𝔪⟩ := h𝔪
  obtain ⟨-, hE, -, -⟩ := hF
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, hub, -, hl63, hlB, hfr⟩ := hE.base
  have hfree := hE.free
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc.trans_le hfree.im_ge
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos (by exact_mod_cast NeZero.pos l) 2
  -- the size of the torus
  have hl63' : 𝔪 ^ 63 / γ ≤ (l : ℝ) ^ 2 := by
    rw [div_le_iff₀ hγ, mul_comm]
    exact hl63
  have hl64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    refine le_trans ?_ hl63'
    rw [le_div_iff₀ hγ]
    calc 𝔪 ^ 64 * γ = 𝔪 ^ 63 * (γ * 𝔪) := by ring
      _ ≤ 𝔪 ^ 63 * 1 := mul_le_mul_of_nonneg_left hγ𝔪 (by positivity)
      _ = 𝔪 ^ 63 := mul_one _
  have h𝔪l : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl64
  have hl1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪l
  have hVl2 : (l : ℝ) ^ 2 ≤ κ * (l : ℝ) ^ 2 := le_mul_of_one_le_left hl2.le hκ1
  have h𝔪V : 𝔪 ≤ κ * (l : ℝ) ^ 2 := h𝔪l.trans hVl2
  have hV0 : 0 < κ * (l : ℝ) ^ 2 := h𝔪0.trans_le h𝔪V
  -- the parameter `𝔟`
  have hbig : ∀ M : ℝ, 0 ≤ M → M ^ Ab ≤ 𝔪 → M ≤ 𝔟 := fun M hM h =>
    (Real.rpow_le_rpow_iff hM h𝔟0.le (by linarith)).1 (h.trans hub)
  have hsmall : ∀ e : ℝ, 0 < e → 4 ^ (1 / e) ≤ 𝔟 → 𝔟 ^ (-e) ≤ 1 / 4 := fun e he h => by
    have h1 := Real.rpow_le_rpow (by positivity) h he.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) h1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have h1 := hub.trans (Real.rpow_le_one h𝔟0.le (not_lt.1 h) (by linarith))
    linarith
  have hQ4 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 :=
    hsmall _ (by norm_num [dExp]) (hbig _ (by positivity) hQ𝔪)
  have hΔ4 : 𝔟 ^ (-ϑ) ≤ 1 / 4 := hsmall _ hϑ (hbig _ (by positivity) hΔ𝔪)
  have h𝔟low : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    have h1 := Real.rpow_le_rpow h𝔪0.le hub (show 0 ≤ 1 / Ab by positivity)
    rwa [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel (by linarith : Ab ≠ 0),
      Real.rpow_one] at h1
  -- the window of the free reference
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪1) hγ𝔪
  have h1 : 2 * m.im ^ 3 * γ ≤ 𝔪 := by
    have h2 : m.im ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hY.le hfree.im_le 3
    calc 2 * m.im ^ 3 * γ ≤ 2 * C ^ 3 * 1 :=
          mul_le_mul (by linarith) hγ1 hγ.le (by positivity)
      _ ≤ 𝔪 := by rw [mul_one]; exact hC3
  have hc𝔪1 : 1 ≤ c * 𝔪 := by
    rw [div_le_iff₀ hc] at hc𝔪
    linarith
  have h2 : 𝔪 ≤ m.im ^ 2 * γ * (l : ℝ) ^ 2 := by
    have h3 : c ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hc.le hfree.im_ge 2
    calc 𝔪 ≤ (c * 𝔪) ^ 2 * 𝔪 ^ 61 := by
          have h4 : 1 ≤ (c * 𝔪) ^ 2 := one_le_pow₀ hc𝔪1
          have h5 : 𝔪 ≤ 𝔪 ^ 61 := le_self_pow₀ h𝔪1 (by norm_num)
          have h6 : 0 ≤ 𝔪 ^ 61 := by positivity
          nlinarith
      _ = c ^ 2 * 𝔪 ^ 63 := by ring
      _ ≤ m.im ^ 2 * (γ * (l : ℝ) ^ 2) := mul_le_mul h3 hl63 (by positivity) (by positivity)
      _ = m.im ^ 2 * γ * (l : ℝ) ^ 2 := by ring
  obtain ⟨hlo, hhi⟩ := scalarNode_inv_window h𝔪0 hγ hfr hc hfree.symbol h1 h2
  have hU0 : stepTestBound_Uref (l := l) E 𝔪 γ m 0 =
      offConstInv (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap := by
    rw [scalarNode_Uref h𝔪0 hγ hY, Real.exp_zero, sub_self, mul_zero, zero_smul, add_zero]
  -- the times of the stage
  have hexp : ∀ s : ℝ, s ≤ 60 * Real.log 𝔪 → Real.exp s ≤ 𝔪 ^ 60 := fun s hs => by
    refine (Real.exp_le_exp.2 hs).trans_eq ?_
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have ha : ∀ s : ℝ, s ≤ 60 * Real.log 𝔪 →
      (symScale 𝔪 γ m)⁻¹ * (Real.exp s - 1) ≤ (l : ℝ) ^ 2 / 2 := fun s hs => by
    have h3 : c ^ 3 * γ / 𝔪 ≤ symScale 𝔪 γ m :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hfree.im_ge 3) hγ.le) h𝔪0.le
    have h4 : (symScale 𝔪 γ m)⁻¹ ≤ 𝔪 / (c ^ 3 * γ) := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) h3
    have h5 : 2 ≤ c ^ 3 * 𝔪 ^ 2 := by
      have h6 : 2 ≤ c ^ 3 * 𝔪 := by
        rw [div_le_iff₀ (by positivity)] at hc3
        linarith
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_self_pow₀ h𝔪1 (by norm_num)
    have h7 : Real.exp s - 1 ≤ 𝔪 ^ 60 := by linarith [hexp s hs]
    have h8 : 0 ≤ (symScale 𝔪 γ m)⁻¹ := by
      refine inv_nonneg.2 ?_
      unfold symScale
      positivity
    calc (symScale 𝔪 γ m)⁻¹ * (Real.exp s - 1) ≤ (symScale 𝔪 γ m)⁻¹ * 𝔪 ^ 60 :=
          mul_le_mul_of_nonneg_left h7 h8
      _ ≤ 𝔪 / (c ^ 3 * γ) * 𝔪 ^ 60 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ 𝔪 ^ 63 / γ / 2 := by
          rw [show 𝔪 / (c ^ 3 * γ) * 𝔪 ^ 60 = 𝔪 ^ 61 / (c ^ 3 * γ) by ring, div_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h9 : 0 ≤ 𝔪 ^ 61 * γ := by positivity
          calc 𝔪 ^ 61 * (γ * 2) = 𝔪 ^ 61 * γ * 2 := by ring
            _ ≤ 𝔪 ^ 61 * γ * (c ^ 3 * 𝔪 ^ 2) := mul_le_mul_of_nonneg_left h5 h9
            _ = 𝔪 ^ 63 * (c ^ 3 * γ) := by ring
      _ ≤ (l : ℝ) ^ 2 / 2 := by linarith
  have hρV : ((l : ℝ) ^ 2) ^ (-aρ) ≤
      1 / (1000 * (4 / 3)) * (κ * (l : ℝ) ^ 2) ^ (-18 : ℝ) := by
    have e : ∀ (x : ℝ) (j : ℕ), 0 ≤ x → x ^ (-(j : ℝ)) = (x ^ j)⁻¹ := fun x j hx => by
      rw [Real.rpow_neg hx, Real.rpow_natCast]
    have h3 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-((19 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (by exact_mod_cast haρ))
    refine h3.trans ?_
    rw [show (-18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, e _ _ hl2.le, e _ _ hV0.le,
      one_div, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc 1000 * (4 / 3) * (κ * (l : ℝ) ^ 2) ^ 18
        = 4000 / 3 * κ ^ 18 * ((l : ℝ) ^ 2) ^ 18 := by ring
      _ ≤ (l : ℝ) ^ 2 * ((l : ℝ) ^ 2) ^ 18 :=
          mul_le_mul_of_nonneg_right (h18.trans h𝔪l) (by positivity)
      _ = ((l : ℝ) ^ 2) ^ 19 := by ring
  have hYm : m.im ≤ 𝔪 := hfree.im_le.trans hC𝔪
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  refine ⟨?_, h𝔟low, hfree.im_ge,
    hfree.im_le.trans (le_mul_of_one_le_right hC.le (by linarith))⟩
  refine
    { h𝔪 := h2048
      hγ := hγ
      hγ𝔪 := hγ𝔪
      hY0 := hY
      hYm := hYm
      h𝔟 := h𝔟1
      h𝔟𝔪 := h𝔟2.trans (by nlinarith)
      hQ := hQ4
      hΔ0 := Real.rpow_nonneg h𝔟0.le _
      hΔ := hΔ4
      hcg := hc
      hm := hfr
      hsym := hfree.symbol
      hB₀ := hB₀
      hlB := hlB
      hside := hl63
      hVγ := by
        rw [one_div]
        exact inv_anti₀ h𝔪0 h𝔪V
      hγV := by
        rw [div_le_iff₀ h𝔪0]
        have h3 : 1 ≤ κ * (l : ℝ) ^ 2 := h𝔪1.trans h𝔪V
        nlinarith
      hVY := by
        have h3 : (κ * (l : ℝ) ^ 2)⁻¹ ≤ c := by
          refine inv_le_of_inv_le₀ hc ?_
          rw [inv_eq_one_div]
          exact hc𝔪.trans h𝔪V
        exact h3.trans hfree.im_ge
      hYV := hYm.trans h𝔪V
      hlV := hVl2
      hVl := by
        rw [sq ((l : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_right (hκ𝔪.trans h𝔪l) hl2.le
      hρ := Real.rpow_pos_of_pos hl2 _
      hρV := hρV
      hU1 := by
        rw [hU0]
        exact hlo
      hUV := by
        rw [hU0]
        intro f
        refine (hhi f).trans ?_
        rw [tw_scalar_smul_form, tw_scalar_smul_form, Matrix.one_mulVec]
        refine mul_le_mul ?_ (stb_off_form f).2 (stb_off_form f).1 hV0.le
        rw [hκ, add_mul, one_mul, div_eq_mul_inv, div_eq_mul_inv, mul_comm ((l : ℝ) ^ 2)]
        have h3 : c⁻¹ * (l : ℝ) ^ 2 ≤ 2 * c⁻¹ * (l : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [inv_pos.2 hc]) hl2.le
        linarith
      hcV := fun s _ hs => by
        refine (ha s hs).trans (le_trans ?_ hVl2)
        linarith
      hgap := fun s hs0 hs => by
        refine ⟨?_, ?_⟩
        · have e : (remVar γ s)⁻¹ = Real.exp s / γ := by
            rw [remVar, mul_inv, Real.exp_neg, inv_inv, div_eq_inv_mul]
          rw [e]
          refine le_trans ?_ (hl63'.trans hVl2)
          refine div_le_div_of_nonneg_right ((hexp s hs).trans ?_) hγ.le
          exact pow_le_pow_right₀ h𝔪1 (by norm_num)
        obtain ⟨a, haa⟩ : ∃ a : ℝ, a = (symScale 𝔪 γ m)⁻¹ * (Real.exp s - 1) := ⟨_, rfl⟩
        have ha0 : 0 ≤ a := by
          rw [haa]
          refine mul_nonneg (inv_nonneg.2 ?_) (sub_nonneg.2 (Real.one_le_exp hs0))
          unfold symScale
          positivity
        have ha2 : a ≤ (l : ℝ) ^ 2 / 2 := haa ▸ ha s hs
        have hW : 0 < (l : ℝ) ^ 2 / c + a := add_pos_of_pos_of_nonneg (div_pos hl2 hc) ha0
        refine ⟨(l : ℝ) ^ 2 / c + a, hW, ?_, ?_⟩
        · have e : κ * (l : ℝ) ^ 2 = 2 * ((l : ℝ) ^ 2 / c) + (l : ℝ) ^ 2 := by
            rw [hκ]
            ring
          rw [e]
          linarith
        obtain ⟨hUT, hUp, hUP, hUdet⟩ :=
          scalarNode_Uref_facts h𝔪0 hγ hfr hc hfree.symbol s hs0
        obtain ⟨-, -, hOP, -, -, hOT⟩ := stb_proj (l := l)
        have hUW : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 γ m s)
            (((l : ℝ) ^ 2 / c + a) • offConst) := fun f => by
          have h3 := hhi f
          rw [tw_scalar_smul_form] at h3
          rw [scalarNode_Uref h𝔪0 hγ hY, ← haa, Matrix.add_mulVec, dotProduct_add,
            tw_scalar_smul_form, tw_scalar_smul_form, add_mul]
          linarith
        have h4 := loewner_offConstInv_anti (B := ((l : ℝ) ^ 2 / c + a) • offConst) hUT
          (by rw [Matrix.transpose_smul, hOT]) hUp hUP (by rw [smul_mul_assoc, hOP, smul_zero])
          hUdet hUW
        rwa [(scalarNode_smul_off hW.ne').2] at h4
      hpt := fun H0 P η s Z ν₀ hH hs0 hs hr hν hQ hJ hη hP hpass => by
        exact hM₁ 𝔪 hm1 γ 𝔪 hγ hγ𝔪 h𝔪0 (by linarith) (by rw [Real.rpow_one]) l hl63 hlB m
          hfree.im_ge (hfree.im_le.trans (le_mul_of_one_le_right hC.le (by linarith)))
          hfree.re_le H0 E aρ P η s Z ν₀ hH haρ hs0 hs hr hν hQ hJ hη hP hpass }

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The facts of a node of stage `r` at which the root exists, the scalar part of `Ordinary` holds
with `Δ ≤ 1/4` and `p_{k,x} ≤ C_p`: the node hypotheses with `V = l²`, the continuation branch with
its caps, both at the variance `1/𝔪` and the time `s + log(1/(𝔪γ))` of the same state, the positive
solution, `‖Q‖ ≤ 1/4`, `|y − 1| ≤ 1/4`, `J₀/K ≤ 𝔟^{−dExp/12}`, the gap of the Laplacian and `U_s/2 ≼
𝒦 ≼ 2U_s`. -/
theorem tw_scalar_node {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A)
    {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ} (h : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
    (hCp : 1 ≤ Cp) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i) :
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀
    let U := stepTestBound_U ((l : ℝ) ^ 2) ρ p
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    let Kd := offConstInv d.Lap
    (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome ∧
    PassDiagNode_Pt H0 E (1 / 𝔪) m.im ρ ((l : ℝ) ^ 2) 𝔪 (1 * (2 * B₀ + 64)) (2 * Cp)
      (𝔟 ^ (-(dExp / 12))) p ν₀ ∧
    BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E (1 / 𝔪) ρ q ν₀ = some (ν q)) ∧
      BaseExpand_Prim H0 E (1 / 𝔪) ν U ((l : ℝ) ^ 2) ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) ∧
      IsUnit (d.Lap + constProj).det ∧
      (∀ a b, |(d.Lap + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤
        4 * ((l : ℝ) ^ 2) ^ 2) ∧
      LoewnerLe 0 Kd ∧ LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 γ m (gridTime g i)) Kd ∧
      LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 γ m (gridTime g i)) := by
  intro H0 ν₀ p ν U d Kd
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hY := h.hY0
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hsome, hOrd, hpass⟩ := hord
  have hRE : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i :=
    stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hsome' : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome := by
    rw [hRE]
    exact hsome
  have hdE : d = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hRSd : RootState d :=
    rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk h.hγ h𝔪0 hY h.h𝔟 r i hji hij.le hsome'
  rw [← hdE] at hOrd hpass
  -- the state at the variance `1/𝔪` and the shifted time
  obtain ⟨d', hd'⟩ : ∃ d' : RespData l,
      d' = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ := ⟨_, rfl⟩
  have hdd : d = d' := by
    rw [hd']
    exact AndersonEdge.baseData_shift h𝔪0 h.hγ H0 E m.im (gridX g γ i ω) (gridTime g i) ν₀
  have hrv : remVar γ (gridTime g i) =
      remVar (1 / 𝔪) (gridTime g i + Real.log (1 / (𝔪 * γ))) :=
    (remVar_shift h𝔪0 h.hγ h.hγ𝔪 (gridTime g i)).2
  have hRS : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  have hroot : IsPositiveRoot (respHam' H0 (gridX g γ i ω)) E (remVar γ (gridTime g i)) ν₀ := by
    have h1 := passDiagData_posRoot (H0 := H0) (E := E) (γ := 1 / 𝔪) hY p ν₀
      (by rw [← hd', ← hdd]; exact hRSd)
    rw [hrv]
    exact h1
  have hline := passDiagNode_line_of_nat _ hRSd hpass
  have hη1 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le (by norm_num [dExp])
  obtain ⟨hν, hlo, hhi, hQ, -, hJ, -, -, -⟩ := hOrd
  have hQ' : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg h𝔟0.le _) h.hQ hQ
  have hdm : d.m = 𝔪 / m.im := rfl
  have hJ' : d.J 0 ≤ 𝔟 ^ (-(dExp / 12)) * d.m := by
    rw [hdm, mul_comm]
    exact hJ
  have hPt := h.hpt H0 (2 * Cp) (𝔟 ^ (-(dExp / 12))) (gridTime g i) (gridX g γ i ω) ν₀ hRS ht0
    ht hroot (fun x => (hν x).trans h.hΔ) hQ' hJ' hη1 (by linarith) hline
  have hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, h2] at h3
    have h4 := abs_le.1 (h3.trans ((hν x).trans h.hΔ))
    change 3 / 4 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 5 / 4
    constructor <;> linarith [h4.1, h4.2]
  have hm0 : 0 < d.m := hRSd.2.1
  -- the branch
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E (1 / 𝔪) ((l : ℝ) ^ 2) ρ p ν₀ hRS hγ
    le_rfl hPt.beta_le hPt.root hPt.inv hPt.cap h.hρ hPt.ρ_le
  have hV18 : ((l : ℝ) ^ 2) ^ (-18 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := hPt.ρ_le.trans (by linarith)
  have hρV : ρ ≤ ((l : ℝ) ^ 2)⁻¹ := by
    have h1 : ((l : ℝ) ^ 2) ^ (-18 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : 0 ≤ ((l : ℝ) ^ 2) ^ (-18 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith [hPt.ρ_le]
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ ≤
          1 / (1000 * (4 / 3)) * 1 * 1 := by
            have := h.hρ
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := 1 / 𝔪) (V := (l : ℝ) ^ 2) (ρ := ρ) (p := p)
    (ν₀ := ν₀) (ν := ν) (U := U) (Cd := Cd) (A := A) hRS hγ le_rfl hPt.beta_le hPt.root hPt.cap
    hρV hCd hA hbranch hds (fun q hq => (hstep q hq).2) hder).1
  have hbd' : Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d' := by
    rw [hd']
    unfold Anderson2D.Stage.baseBranch
    rw [show ν p = ν₀ from hνp]
  have hbd : Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d := hbd'.trans hdd.symm
  have hyp : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hh : 0 < d.h := div_pos hRSd.1 hRSd.2.1
  have hinvd : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hyp).mpr (stp_invCap hQ')
  have hst : BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p :=
    ⟨hRS, hγ, hY, by linarith [h.h𝔪], hbranch, hpU, by rw [hbd]; exact hinvd, by
      rw [hbd', hd']
      exact hPt.size⟩
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRSd).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  -- the Laplacian and its inverse
  have hfs := scalarNode_Uref_facts h𝔪0 h.hγ h.hm h.hcg h.hsym (gridTime g i) ht0
  have hf0 := scalarNode_Uref_facts h𝔪0 h.hγ h.hm h.hcg h.hsym 0 le_rfl
  have hUs : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i))
      ((2 * ((l : ℝ) ^ 2) ^ 2) • offConst) := by
    refine stb_refU_le hf0.1 hf0.2.2.1 (fun f => (h.hUV f).trans ?_) ?_
    · rw [tw_scalar_smul_form, tw_scalar_smul_form, Matrix.one_mulVec]
      exact mul_le_mul_of_nonneg_right h.hVl (Finset.sum_nonneg fun x _ => mul_self_nonneg _)
    · have h1 := (h.hcV _ ht0 ht).trans h.hVl
      rwa [← tw_scalar_c0 (l := l) (E := E) h𝔪0 h.hγ hY] at h1
  obtain ⟨hLT, hLP⟩ : d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
    rw [← hbd]
    exact stb_lap (Y := m.im) hRS hγ hY hbranch hpU
  obtain ⟨-, hdetp, hentp, hK0, hKlo, hKhi⟩ := stb_Kd hfs.1 hfs.2.1 hfs.2.2.1 hfs.2.2.2 hLT hLP
    h.hΔ0 (by linarith [h.hΔ]) (t := 2 * ((l : ℝ) ^ 2) ^ 2) (by nlinarith) hUs hlo hhi
  refine ⟨hsome', hPt, hst, hbd, fun q hq => (hstep q hq).1, hP, hRSd, hQ', hy, ?_,
    div_nonneg hJ0 hm0.le, fun f => ?_, hdetp, fun a b => (hentp a b).trans (le_of_eq (by ring)),
    hK0, hKlo, hKhi⟩
  · rw [div_le_iff₀ hm0]
    exact hJ'
  · obtain ⟨-, W, hW0, hW2, hgapW⟩ := h.hgap _ ht0 ht
    have h1 := hgapW f
    have h2 := hlo f
    have h3 := (stb_off_form f).1
    rw [tw_scalar_smul_form] at h1 h2
    have hV0 : 0 < V := by linarith
    have h4 : V⁻¹ ≤ 1 / 2 * W⁻¹ := by
      rw [show 1 / 2 * W⁻¹ = (2 * W)⁻¹ by rw [mul_inv]; norm_num]
      exact inv_anti₀ (by positivity) hW2
    have h5 : 0 ≤ W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) := by positivity
    calc V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ 1 / 2 * W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) :=
          mul_le_mul_of_nonneg_right h4 h3
      _ = 1 / 2 * (W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f))) := by ring
      _ ≤ (1 - Δ) * (W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f))) :=
          mul_le_mul_of_nonneg_right (by linarith [h.hΔ]) h5
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by linarith [h.hΔ])).trans h2

end

end AndersonEdge
