module

public import AndersonEdge.Assembly.Change
public import AndersonEdge.Assembly.ListLeg
public import AndersonEdge.Jump.Lists
public import AndersonEdge.Restoration.Level

/-!
# The lists through the change at `i`

§§35.5 [sub:compress-6] and 43.2 [sub:joint-2]: (43.1) [eq:L43] at `i` from its left limit.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero kt] [∀ k, MeasurableSpace (Ωs k)] in
/-- The kept part of a list of the rule is a list of §35.5 [sub:compress-6]. -/
theorem list_frame {h u c C : ℝ} {k r : ℕ} {S₀ : Matrix (Site l) (Fin k) ℝ}
    {V₀ : Matrix (Fin k) (Fin r) ℝ} (hS : PrimaryList h u c C S₀) (hV : V₀ᵀ * V₀ = 1) :
    ListFrame S₀ V₀ :=
  ⟨fun j => ((Finset.sum_congr rfl fun x _ => abs_of_nonneg (hS.1 x j)).trans (hS.2.1 j)).le, hV⟩

/-- The fourth norm of §35.5 [sub:compress-6] is the fourth norm of §43.2 [sub:joint-2]: for
positive masses `√F = W²`, with `W` the norm `‖RGSf‖_{4,c}`. -/
private theorem listInsert_norm (d : RespData l) (hm : ∀ a, 0 < d.mass a) {r : ℕ}
    (X : Matrix (Site l) (Fin r) ℝ) (f : Fin r → ℝ) :
    √(Fq d (colVec X f)) = wNorm 4 d.mass (srcU d X *ᵥ fun i => (f i : ℂ)) ^ 2 := by
  have hz : srcU d X *ᵥ (fun i => (f i : ℂ)) = (Rmat d * d.G) *ᵥ colVec X f := by
    have h1 : X.map Complex.ofReal *ᵥ (fun i => (f i : ℂ)) = colVec X f := by
      funext a
      simp [colVec, mulVec, dotProduct]
    rw [← h1, mulVec_mulVec]
    rfl
  rw [hz]
  have h0 : 0 ≤ ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) *
      ‖((Rmat d * d.G) *ᵥ colVec X f) a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hm a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h4 : wNorm 4 d.mass ((Rmat d * d.G) *ᵥ colVec X f) ^ 4 = Fq d (colVec X f) := by
    rw [wNorm, ← Real.rpow_natCast, ← Real.rpow_mul h0, show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by
      norm_num, Real.rpow_one, Fq, fourthC]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]
  rw [← h4, show wNorm 4 d.mass ((Rmat d * d.G) *ᵥ colVec X f) ^ 4 =
    (wNorm 4 d.mass ((Rmat d * d.G) *ᵥ colVec X f) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-- The sizes of §35.5 [sub:compress-6] for `u` large: at a time of the change and for a list of the
length of (31.4) [eq:R4], the loss of the stage and the change of the fourth norm are below
`L/32`. -/
private theorem listInsert_sizes {κ' CL CJ Cb : ℝ} (hκ : 0 ≤ κ') (hCL : 0 ≤ CL)
    (B : ℝ) : ∀ᶠ u : ℝ in Filter.atTop, 3 ≤ Real.log u ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ κ' * u * scaleD u ^ (-(4 / 100) : ℝ) → ∀ t : ℝ,
      insertTime u ≤ t → t ≤ insertTime u + 1 →
      4 ≤ 1 + Real.log u + √t + t / √u + t * k / u ∧
      Real.log k + CL * (3 / 2) * (1 + Real.log u + √t + t / √u + t * k / u) +
        2 * CJ * jumpLog Cb u + B ≤ listCost u / 32 := by
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + CL * (3 / 2) * (4 + 2 * κ') + 2 * CJ * Cb := ⟨_, rfl⟩
  obtain ⟨u₂, -, hsc⟩ := jump_scales (max 1 (|A| + |B|)) 1 (le_max_left _ _) le_rfl
  filter_upwards [listGram_growth hκ one_pos 0, Real.tendsto_log_atTop.eventually_ge_atTop 3,
    Filter.eventually_ge_atTop u₂] with u g1 g2 g3
  obtain ⟨-, g4, -, -, -, -, -, hu1⟩ := g1
  refine ⟨g2, fun k hk1 hk t ht1 ht2 => ?_⟩
  have hu0 : 0 < u := by linarith
  have hku : (k : ℝ) ≤ u := by
    refine le_trans ?_ (g4.trans_eq (one_mul u))
    exact_mod_cast Nat.le_floor hk
  have hk' : (k : ℝ) ≤ κ' * u * u ^ (-(4 / 1000000) : ℝ) := by
    have hs : scaleD u ^ (-(4 / 100) : ℝ) = u ^ (-(4 / 1000000) : ℝ) := by
      rw [scaleD, ← Real.rpow_mul hu0.le]; norm_num
    rwa [hs] at hk
  have hi0 : 0 ≤ insertTime u := Real.rpow_nonneg hu0.le _
  have ht0 : 0 ≤ t := hi0.trans ht1
  have e1 : √t ≤ √(insertTime u) + 1 := by
    refine (Real.sqrt_le_left (by positivity)).2 (ht2.trans ?_)
    nlinarith [Real.sq_sqrt hi0, Real.sqrt_nonneg (insertTime u)]
  have hsu : 1 ≤ √u := Real.one_le_sqrt.2 hu1
  have hiu : insertTime u ≤ √u := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num [fineExp])
  have e2 : t / √u ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsmall : insertTime u * u ^ (-(4 / 1000000) : ℝ) ≤ 1 := by
    have h1 : insertTime u ≤ u ^ (4 / 1000000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num [fineExp])
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le _)).trans_eq ?_
    rw [← Real.rpow_add hu0]; norm_num
  have hneg : u ^ (-(4 / 1000000) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have e3 : t * k / u ≤ 2 * κ' := by
    rw [div_le_iff₀ hu0]
    have h1 : t * u ^ (-(4 / 1000000) : ℝ) ≤ 2 := by
      have h2 := mul_le_mul_of_nonneg_right ht2 (Real.rpow_nonneg hu0.le (-(4 / 1000000) : ℝ))
      linarith
    refine (mul_le_mul_of_nonneg_left hk' ht0).trans ?_
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hu0.le)
    nlinarith only [h3]
  have hsi := Real.sqrt_nonneg (insertTime u)
  have hlu : 0 ≤ Real.log u := by linarith
  have hlow : 4 ≤ 1 + Real.log u + √t + t / √u + t * k / u := by
    have h1 : 0 ≤ t / √u := div_nonneg ht0 (Real.sqrt_nonneg _)
    have h2 : 0 ≤ t * k / u := div_nonneg (mul_nonneg ht0 (Nat.cast_nonneg _)) hu0.le
    linarith [Real.sqrt_nonneg t]
  refine ⟨hlow, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + √(insertTime u) + Real.log u := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hfX : 1 + Real.log u + √t + t / √u + t * k / u ≤ (4 + 2 * κ') * X := by
    have h1 := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ 3 + 2 * κ' by linarith)
    have h2 : √(insertTime u) + Real.log u + 1 = X := by rw [hX]; ring
    nlinarith only [e1, e2, e3, h1, h2]
  have hlk : Real.log k ≤ X := by
    have h1 : Real.log k ≤ Real.log u :=
      Real.log_le_log (by exact_mod_cast hk1) hku
    rw [hX]; linarith
  have hfin : A * X + B ≤ listCost u / 32 := by
    have h1 := (hsc u g3).1
    rw [one_mul, jumpLog, ← hX] at h1
    have h2 : A * X + B ≤ (|A| + |B|) * X := by
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self A) (show 0 ≤ X by linarith)
      have h4 := mul_le_mul_of_nonneg_left hX1 (abs_nonneg B)
      linarith [le_abs_self B]
    exact h2.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans h1)
  have h5 := mul_le_mul_of_nonneg_left hfX (show 0 ≤ CL * (3 / 2) by positivity)
  unfold jumpLog
  rw [← hX]
  rw [hA] at hfin
  linarith only [h5, hlk, hfin]

/-- **The lists after the change at `i`**, §35.5 [sub:compress-6]: from the left limit and
(35.5) [eq:I5] with the error `e^{−L/32}` every bound of (43.1) [eq:L43] holds after the change with
the constants of the stage. The logarithm of the pair and of the bound is `O(√i + log u)`, and
`L/32` is larger for `u` large. -/
theorem lists_of_pair {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore} (hA : 10 ≤ A₀) (hJ : 1 ≤ J) (ha : 0 < a) (hκ : 0 < κ)
    (hy : CoresOk up R J D y) (C : ℝ → ℝ) (hC : ∀ Cb, 3 ≤ C Cb) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ K H _ _ _ _ _ _ _ _ _ Q => ∀ ω,
      Q.LeftRec K H 0 ω → Q.StartRec K H 1 ω → Q.PairAt K H (C K.Cb) ω → Q.ListRec K H 1 ω := by
  obtain ⟨CJ, hCJ, hjf⟩ := jump_fourth (2 * (y 1).k + 20) (by omega)
  have hrule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok :=
    ⟨le_rfl, 0, fun H l _ _ => ⟨fun s hs => hs.elim, fun s hs => hs.elim, fun ρ _ x₀ k => by
      simp [Real.exp_nonneg], fun τ _ _ c => ⟨MeasurableSet.empty, by simp, fun X X' _ => Iff.rfl⟩⟩⟩
  refine ⟨1, one_pos, fun θ _ _ => ⟨0, fun Cb _ => ⟨1, one_pos, fun x hx =>
    ⟨_, hrule, fun 𝒲 h𝒲 _ cV _ => ⟨1, 1, fun _ => 1, fun CL C4 hCL _ hg =>
      ⟨1, one_pos, fun b _ _ => ⟨1, one_pos, fun ε _ _ => ⟨1, one_pos, fun cs _ _ =>
        ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨uW, hWat⟩ := h𝒲.2
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 (listInsert_sizes (κ' := 𝒲.κ) (CL := CL)
    (CJ := CJ) (Cb := C Cb) (zero_le_one.trans h𝒲.1) (zero_le_one.trans hCL)
    (Real.log (24 * CJ ^ 2)))
  refine ⟨1, max 1 (max u₁ uW), one_pos,
    fun H l kt n _ _ Ωs _ Q hu hH hQ ω hleft hstart hpair => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₀, g₁, g₂⟩ := hu
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hQ hleft hstart hpair ⊢
  have hKrule : K.rule = 𝒲 := by rw [hK]; rfl
  have hKCL : K.CL = CL := by rw [hK]; rfl
  have hKC4 : K.C4 = C4 := by rw [hK]; rfl
  have hKCb : K.Cb = Cb := by rw [hK]; rfl
  have hKk : K.k 1 = (y 1).k := by rw [hK, ← hx.2.1 1]; rfl
  have h41 : 1 ≤ C4 1 := hg 0
  have hWa : K.rule.At H l := by rw [hKrule]; exact hWat H l g₂
  obtain ⟨hlog3, hsizes⟩ := hu₁ H.u g₁
  have hu0 : 0 < H.u := by linarith only [g₀]
  unfold AsmPath.ListRec AsmPath.ListAt
  dsimp only
  intro s hs f
  -- a list protected after the change was protected before it
  have h1L : 1 ≤ lastLevel := by unfold lastLevel numLate; omega
  have hs0 : Q.Prot K H 0 ω s := by
    have e : Q.left K H ω 1 = Q.left K H ω 0 := by
      unfold AsmPath.left
      rw [ite_eq_left h1L, ite_eq_left (Nat.zero_le _)]
    obtain ⟨m1, a', ha', z, hz, hnear⟩ := hs
    exact ⟨m1, a', e ▸ ha', z, hz, hnear⟩
  have hfr : ListFrame s.2 (Q.V s ω) := list_frame (hWa.cols s hs.1) (hQ.frames.2.1 ω s hs.1)
  have hlen := hWa.len s hs.1
  obtain ⟨st0, hst0⟩ : ∃ st0, st0 = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω :=
    ⟨_, rfl⟩
  obtain ⟨st1, hst1⟩ : ∃ st1, st1 = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 1 ω) (Q.nd 1) ω :=
    ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = physTime Q.g H.h (Q.nd 1) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s.2 * Q.V s ω := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 1 + Real.log H.u + √t + t / √H.u + t * s.1 / H.u := ⟨_, rfl⟩
  rw [← hst1, ← ht, ← hX, ← hF]
  have h0 : ∀ f : Fin (Q.dm s.1) → ℝ,
      Real.exp (-(CL * (3 / 2) * F)) * ∑ j, f j ^ 2 ≤ f ⬝ᵥ (srcGram st0 X *ᵥ f) ∧
        √(Fq st0 (colVec X f)) ≤ C4 1 / 2 * Rq st0 (colVec X f) := by
    intro f
    have h := hleft.lists s hs0 f
    simp only [zero_add, Nat.cast_zero, hKCL, hKC4] at h
    rw [← hst0, ← ht, ← hX, ← hF] at h
    exact h
  have htimes := hQ.times.2.1
  change insertTime H.u ≤ physTime Q.g H.h (Q.nd 1) ∧
    physTime Q.g H.h (Q.nd 1) ≤ insertTime H.u + 1 at htimes
  rw [← ht] at htimes
  obtain ⟨hF4, hbig⟩ := hsizes s.1 hlen.1 (hKrule ▸ hlen.2) t htimes.1 htimes.2
  rw [← hF] at hF4 hbig
  have hJP : JumpPair (2 * (y 1).k + 20) (jumpLog (C Cb) H.u)
      (Real.exp (-(listCost H.u / 32))) st0 st1 := by
    rw [hst0, hst1, ← hKk, ← hKCb]; exact hpair
  have hk0 : (0 : ℝ) < s.1 := by exact_mod_cast hlen.1
  have hCJ0 : 0 < CJ := by linarith
  have hb0 : 0 ≤ jumpLog (C Cb) H.u := le_trans zero_le_one hJP.range.1
  have hB : Real.log (24 * CJ ^ 2) = Real.log 24 + 2 * Real.log CJ := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hCJ0.ne'), Real.log_pow]; norm_num
  have h824 : Real.log 8 ≤ Real.log 24 := Real.log_le_log (by norm_num) (by norm_num)
  have hlCJ : 0 ≤ Real.log CJ := Real.log_nonneg hCJ
  have hl24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ listCost H.u := Real.rpow_nonneg hu0.le _
  have hCJb : 0 ≤ CJ * jumpLog (C Cb) H.u := mul_nonneg hCJ0.le hb0
  -- the Gram matrix
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = f ⬝ᵥ (srcGram st0 X *ᵥ f) := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = f ⬝ᵥ (srcGram st1 X *ᵥ f) := ⟨_, rfl⟩
  have hsum : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlow : Real.exp (-(CL * (3 / 2) * F)) * ∑ j, f j ^ 2 ≤ Y0 := hY0 ▸ (h0 f).1
  have hY00 : 0 ≤ Y0 := (mul_nonneg (Real.exp_pos _).le hsum).trans hlow
  have hθ : (s.1 : ℝ) * Real.exp (-(listCost H.u / 32)) * Real.exp (CL * (3 / 2) * F) ≤ 1 / 8 := by
    have e : (s.1 : ℝ) * Real.exp (-(listCost H.u / 32)) * Real.exp (CL * (3 / 2) * F) =
        Real.exp (Real.log s.1 + -(listCost H.u / 32) + CL * (3 / 2) * F) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hk0]
    have h8 : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [e, h8]
    refine Real.exp_le_exp.2 ?_
    linarith only [hbig, hB, h824, hlCJ, hCJb]
  have hgram : 7 / 8 * Y0 ≤ Y1 := by
    have h := (jump_gram hJP hfr (b' := CL * (3 / 2) * F) (fun w => by
      rw [← hX]; exact (h0 w).1) f).2.1
    rw [← hX, ← hY0, ← hY1] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hY00) h
    linarith only [hθ]
  refine ⟨?_, ?_⟩
  · rw [← hY1, hKCL]
    refine le_trans ?_ hgram
    have e : Real.exp (-(CL * (((1 : ℕ) : ℝ) + 1) * F)) =
        Real.exp (-(CL * F / 2)) * Real.exp (-(CL * (3 / 2) * F)) := by
      rw [← Real.exp_add, Nat.cast_one]
      congr 1
      ring
    have h2 : Real.exp (-(CL * F / 2)) ≤ 7 / 8 := by
      have h3 : 2 ≤ CL * F / 2 := by
        have h4 := mul_le_mul hCL hF4 (by norm_num) (zero_le_one.trans hCL)
        linarith only [h4]
      have h5 : Real.exp (-(CL * F / 2)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (neg_le_neg h3)
      have h6 : Real.exp (-2) ≤ 7 / 8 := by
        rw [Real.exp_neg]
        have h7 := Real.add_one_le_exp (2 : ℝ)
        exact (inv_anti₀ (by norm_num) h7).trans (by norm_num)
      exact h5.trans h6
    rw [e, mul_assoc]
    exact mul_le_mul h2 hlow (mul_nonneg (Real.exp_pos _).le hsum) (by norm_num)
  -- the fourth norm
  · have hγ : 0 < 1 / H.u := one_div_pos.2 hu0
    have hsym0 := (Q.op_real K H hQ 0 ω).1
    have hsym1 := (Q.op_real K H hQ 1 ω).1
    have e0 : st0 = stateData' (Q.op K H 0 ω) (4 - H.d) (1 / H.u)
        ((nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1, gridTime Q.g (Q.nd 1)) := by
      rw [hst0, nodeSt, nodePt]
    have e1 : st1 = stateData' (Q.op K H 1 ω) (4 - H.d) (1 / H.u)
        ((nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1, gridTime Q.g (Q.nd 1)) := by
      rw [hst1, nodeSt, nodePt]
    have hroot0 : ((nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1, gridTime Q.g (Q.nd 1)) ∈
        rootDomain' (Q.op K H 0 ω) (4 - H.d) (1 / H.u) := hleft.state.root
    have hroot1 : ((nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1, gridTime Q.g (Q.nd 1)) ∈
        rootDomain' (Q.op K H 1 ω) (4 - H.d) (1 / H.u) := hstart.state.root
    have hm0 : ∀ a, 0 < st0.mass a := by rw [e0]; exact sourcesSteps_mass_pos hsym0 hγ hroot0
    have hm1 : ∀ a, 0 < st1.mass a := by rw [e1]; exact sourcesSteps_mass_pos hsym1 hγ hroot1
    have hW0 : Y0 = Rq st0 (colVec X f) := by
      rw [hY0, e0]; exact listGram_ward hsym0 hγ hroot0 X f
    have hW1 : Y1 = Rq st1 (colVec X f) := by
      rw [hY1, e1]; exact listGram_ward hsym1 hγ hroot1 X f
    have hsmall :
        CJ * Real.exp (-(listCost H.u / 32)) * Real.exp (CJ * jumpLog (C Cb) H.u) ≤ 1 := by
      have e : CJ * Real.exp (-(listCost H.u / 32)) * Real.exp (CJ * jumpLog (C Cb) H.u) =
          Real.exp (Real.log CJ + -(listCost H.u / 32) + CJ * jumpLog (C Cb) H.u) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hCJ0]
      rw [e]
      refine Real.exp_le_one_iff.2 ?_
      have h1 : 0 ≤ Real.log s.1 := Real.log_nonneg (by exact_mod_cast hlen.1)
      have h2 : 0 ≤ CL * (3 / 2) * F :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hCL) (by norm_num)) (by linarith only [hF4])
      linarith only [hbig, hB, hl24, hlCJ, hCJb, h1, h2]
    have hj := hjf l _ _ st0 st1 s.1 (Q.dm s.1) s.2 (Q.V s ω) hJP hsmall hfr f
    rw [← hX] at hj
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = CJ * Real.exp (-(listCost H.u / 32)) *
      Real.exp (CJ * jumpLog (C Cb) H.u) := ⟨_, rfl⟩
    rw [← hδ] at hj
    obtain ⟨W0, hW0d⟩ : ∃ W, W = wNorm 4 st0.mass (srcU st0 X *ᵥ fun i => (f i : ℂ)) := ⟨_, rfl⟩
    obtain ⟨W1, hW1d⟩ : ∃ W, W = wNorm 4 st1.mass (srcU st1 X *ᵥ fun i => (f i : ℂ)) := ⟨_, rfl⟩
    rw [← hW0d, ← hW1d] at hj
    have hn0 := listInsert_norm st0 hm0 X f
    have hn1 := listInsert_norm st1 hm1 X f
    rw [← hW0d] at hn0
    rw [← hW1d] at hn1
    have hfour : W0 ^ 2 ≤ C4 1 / 2 * Y0 := by
      rw [← hn0, hW0]; exact (h0 f).2
    rw [hn1, ← hW1, hKC4]
    have hW10 : 0 ≤ W1 := by
      rw [hW1d]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hm1 a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    have hsq : W1 ^ 2 ≤ 3 / 2 * W0 ^ 2 + 3 * (√s.1 * δ * √(∑ j, f j ^ 2)) ^ 2 := by
      have h1 : W1 ≤ W0 + √s.1 * δ * √(∑ j, f j ^ 2) := by
        linarith only [(le_abs_self (W1 - W0)).trans hj]
      have h2 := pow_le_pow_left₀ hW10 h1 2
      nlinarith only [h2, sq_nonneg (W0 - 2 * (√s.1 * δ * √(∑ j, f j ^ 2)))]
    have hΔ : (√s.1 * δ * √(∑ j, f j ^ 2)) ^ 2 = s.1 * δ ^ 2 * ∑ j, f j ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hsum]
    have hinv : ∑ j, f j ^ 2 ≤ Real.exp (CL * (3 / 2) * F) * Y0 := by
      have h1 := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (CL * (3 / 2) * F)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    have hδ24 : (s.1 : ℝ) * δ ^ 2 * Real.exp (CL * (3 / 2) * F) ≤ 1 / 24 := by
      have e : (s.1 : ℝ) * δ ^ 2 * Real.exp (CL * (3 / 2) * F) =
          Real.exp (Real.log s.1 + (Real.log CJ + -(listCost H.u / 32) +
            CJ * jumpLog (C Cb) H.u) + (Real.log CJ + -(listCost H.u / 32) +
            CJ * jumpLog (C Cb) H.u) + CL * (3 / 2) * F) := by
        rw [hδ]
        simp only [Real.exp_add, Real.exp_log hk0, Real.exp_log hCJ0]
        ring
      have h24 : (1 / 24 : ℝ) = Real.exp (-Real.log 24) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [e, h24]
      refine Real.exp_le_exp.2 ?_
      linarith only [hbig, hB, hL0]
    have hΔY : (√s.1 * δ * √(∑ j, f j ^ 2)) ^ 2 ≤ 1 / 24 * Y0 := by
      rw [hΔ]
      refine (mul_le_mul_of_nonneg_left hinv
        (mul_nonneg hk0.le (sq_nonneg _))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ24 hY00
    have h78 := mul_le_mul_of_nonneg_left hgram (show 0 ≤ C4 1 by linarith only [h41])
    have h1Y := mul_le_mul_of_nonneg_right h41 hY00
    linarith only [hsq, hfour, hΔY, h78, h1Y]

/-- **(43.1) [eq:L43] through the change at `i`**: one unit at the power `A₀ + 1`. -/
theorem list_insert (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ K H _ _ _ _ _ _ _ _ _ Q =>
      gridMeasure Q.P (Q.Reach K H 0 ∩ {ω | Q.LeftRec K H 0 ω ∧ Q.StartRec K H 1 ω ∧
        ¬ Q.ListRec K H 1 ω}) ≤ failUnit (A₀ + 1) H := by
  refine (change_pair A₀ J).use 0 ?_
  rintro hA hJ a κ 𝒞 w D up R CG y ha hκ - - - - - hy ⟨C, hC, h⟩
  refine (h.and (lists_of_pair hA hJ ha hκ hy C hC)).imp_late 0 fun Cb _ => ⟨1, one_pos,
    fun x _ b _ => ⟨1, one_pos, fun cs _ _ => ⟨0, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF
      _ _ _ _ hT _ _ _ hw => ?_⟩⟩⟩
  obtain ⟨g1, g2⟩ := hw
  refine (measure_mono ?_).trans (g1.trans ((two_parts A₀ hT).trans (le_of_eq ?_)))
  · rintro ω ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2.state, fun h5 => h4 (g2 ω h2 h3 h5.2)⟩
  · unfold failUnit
    ring_nf

end AndersonEdge
