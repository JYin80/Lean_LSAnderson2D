module

public import AndersonEdge.Stage.ScalarNode
public import Anderson2D.PathWarm.TwRowTests
public import AndersonEdge.Stage.LocalPoincare

/-!
# The nodes of the row and smoothing lines of the warm stage (§17.4)

The state of the warm stage at a grid node where the node condition of §17.4 holds: the gap of the
Laplacian (17.4) [eq:W4], the numerical facts of the frame, the data of the node with the
continuation branch of the root, the path of the stages up to a node and the measurability of the
node condition. The variance of the potential is `γ`; a node of time `s` is read at the variance
`1/𝔪` at the time `s + log(1/(𝔪γ))`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-! ### The frozen reference -/

/-- Parseval on the torus: `Σ_k |f̂_k|² = l² Σ_x f_x²`. -/
private theorem rowNode_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have h := Anderson2D.Fourier.sum_norm_sq_fourier (L := l)
    (fun k => ∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) 0
  have hinv : ∀ b : Site l, ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, Anderson2D.Fourier.phase l k (0 - b) *
      (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) = f b := by
    intro b
    have hmul : ∀ k x : Site l, Anderson2D.Fourier.phase l k (0 - b) *
        Anderson2D.Fourier.phase l k x = Anderson2D.Fourier.phase l (x - b) k := by
      intro k x
      unfold Anderson2D.Fourier.phase
      have e1 : (x - b).1 * k.1 = k.1 * (0 - b).1 + k.1 * x.1 := by
        simp only [Prod.fst_sub, Prod.fst_zero]
        ring
      have e2 : (x - b).2 * k.2 = k.2 * (0 - b).2 + k.2 * x.2 := by
        simp only [Prod.snd_sub, Prod.snd_zero]
        ring
      rw [e1, e2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    have hsum : ∑ k : Site l, Anderson2D.Fourier.phase l k (0 - b) *
        (∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x) =
        ∑ x, (f x : ℂ) * ∑ k, Anderson2D.Fourier.phase l (x - b) k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← hmul k x]
      ring
    rw [hsum]
    simp only [Anderson2D.Fourier.phase_sum, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    field_simp
  simp only [hinv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [h]
  field_simp

/-- The lowest nonzero frequency: `|ξ_k| ≥ 1/l` for `k ≠ 0`. -/
private theorem rowNode_freqNorm_ge (k : Site l) (hk : k ≠ 0) : (l : ℝ)⁻¹ ≤ freqNorm l k := by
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

/-- `f·Π₀f = Σ_x f_x² − (Σ_x f_x)²/l²`. -/
private theorem rowNode_off (f : Site l → ℝ) :
    f ⬝ᵥ (offConst *ᵥ f) = (∑ x, f x ^ 2) - ((l : ℝ) ^ 2)⁻¹ * (∑ x, f x) ^ 2 := by
  have hP : ∀ x, (constProj *ᵥ f) x = ((l : ℝ) ^ 2)⁻¹ * ∑ y, f y := by
    intro x
    simp only [constProj, mulVec, dotProduct, of_apply, stb_card, ← Finset.mul_sum]
  rw [offConst, sub_mulVec, one_mulVec, dotProduct_sub]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => (sq _).symm
  · simp only [dotProduct, hP, ← Finset.sum_mul]
    ring

/-- The constant of the cap against the constant of the lower form line. -/
private theorem rowNode_gapConst {c : ℝ} (hc : 0 < c) : (TwRowNode_K c)⁻¹ ≤ c / (1 + c) / 2 := by
  have h1 : 0 < 1 + c := by linarith
  unfold TwRowNode_K
  rcases le_total c 1 with h | h
  · rw [min_eq_right h, show 4 / c + 1 = (4 + c) / c by field_simp, inv_div, div_div]
    exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  · rw [min_eq_left h, div_div, show (4 / 1 + 1 : ℝ) = 5 by norm_num,
      le_div_iff₀ (by positivity)]
    linarith

/-- The gap of the Laplacian from the lower form line, under (17.4) [eq:W4]: if
`(1/2)𝓛̄_s ≼ 𝓛`, `0 ≤ s`, `Y ≤ e^s` and `l²h₀e^{−s} ≥ 1`, then `(K_c l²)⁻¹ Π₀ ≼ 𝓛`. -/
theorem TwRowNode_gap {c C E 𝔪 γ : ℝ} {m : ℂ} (hc : 0 < c) (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hY : 0 < m.im)
    (hm : FreeRoot l E γ m) (hgap : FrameSymbol l 𝔪 γ E m c C) (s : ℝ) (hs : 0 ≤ s)
    (hYs : m.im ≤ Real.exp s)
    (hlow : 1 ≤ (l : ℝ) ^ 2 * (symScale 𝔪 γ m * Real.exp (-s)))
    (Lap : Matrix (Site l) (Site l) ℝ)
    (hLoew : LoewnerLe ((1 / 2 : ℝ) • refL (clData E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap
      (symScale 𝔪 γ m) s) Lap) (f : Site l → ℝ) :
    (TwRowNode_K c * (l : ℝ) ^ 2)⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (Lap *ᵥ f) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos hl 2
  have hsym : _ := refL_symbol_ge (l := l) h𝔪 hγ hY hc hm hgap hs hYs f
  dsimp only at hsym
  rw [tw_scalar_c0 h𝔪 hγ hY] at hsym
  set F : Site l → ℝ := fun k => ‖∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l k x‖ ^ 2 with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => sq_nonneg _
  have h0 : F 0 = (∑ x, f x) ^ 2 := by
    have : ∑ x, (f x : ℂ) * Anderson2D.Fourier.phase l 0 x = ((∑ x, f x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [Anderson2D.Fourier.phase]
    simp only [hF, this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set S : ℝ := ∑ k ∈ Finset.univ.erase 0, F k with hS
  have hSsum : S = (l : ℝ) ^ 2 * (∑ x, f x ^ 2) - (∑ x, f x) ^ 2 := by
    have h1 := Finset.sum_erase_add Finset.univ F (Finset.mem_univ (0 : Site l))
    have h3 : ∑ k, F k = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := rowNode_parseval f
    linarith
  have hoff : f ⬝ᵥ (offConst *ᵥ f) = ((l : ℝ) ^ 2)⁻¹ * S := by
    rw [rowNode_off, hSsum]
    field_simp
  have hhl : (l : ℝ)⁻¹ ^ 2 ≤ symScale 𝔪 γ m * Real.exp (-s) := by
    rw [inv_pow, inv_le_iff_one_le_mul₀' hl2]
    exact hlow
  have hh0 : 0 ≤ symScale 𝔪 γ m * Real.exp (-s) := (sq_nonneg _).trans hhl
  have hmin : (l : ℝ)⁻¹ ^ 2 * S ≤
      ∑ k, min (symScale 𝔪 γ m * Real.exp (-s)) (freqNorm l k ^ 2) * F k := by
    rw [hS, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
        fun k _ _ => mul_nonneg (le_min hh0 (sq_nonneg _)) (hF0 k))
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    refine mul_le_mul_of_nonneg_right (le_min hhl ?_) (hF0 k)
    exact pow_le_pow_left₀ (inv_nonneg.2 hl.le) (rowNode_freqNorm_ge k hk0) 2
  have hsum2 : f ⬝ᵥ (offConst *ᵥ f) ≤
      ∑ k, min (symScale 𝔪 γ m * Real.exp (-s)) (freqNorm l k ^ 2) * F k := by
    rw [hoff, ← inv_pow]
    exact hmin
  have h3 := hLoew f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h3
  have hoff0 : 0 ≤ f ⬝ᵥ (offConst *ᵥ f) := (stb_off_form f).1
  calc (TwRowNode_K c * (l : ℝ) ^ 2)⁻¹ * (f ⬝ᵥ (offConst *ᵥ f))
      = (TwRowNode_K c)⁻¹ * (((l : ℝ) ^ 2)⁻¹ * (f ⬝ᵥ (offConst *ᵥ f))) := by
        rw [mul_inv, mul_assoc]
    _ ≤ c / (1 + c) / 2 * (((l : ℝ) ^ 2)⁻¹ *
          ∑ k, min (symScale 𝔪 γ m * Real.exp (-s)) (freqNorm l k ^ 2) * F k) :=
        mul_le_mul (rowNode_gapConst hc) (mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.2 hl2.le))
          (mul_nonneg (inv_nonneg.2 hl2.le) hoff0) (by positivity)
    _ = 1 / 2 * (c / (1 + c) * (((l : ℝ) ^ 2)⁻¹ *
          ∑ k, min (symScale 𝔪 γ m * Real.exp (-s)) (freqNorm l k ^ 2) * F k)) := by ring
    _ ≤ 1 / 2 * (f ⬝ᵥ (refL (clData E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap (symScale 𝔪 γ m) s *ᵥ f)) :=
        mul_le_mul_of_nonneg_left hsym (by norm_num)
    _ ≤ f ⬝ᵥ (Lap *ᵥ f) := h3

/-! ### The facts of the frame -/

/-- The numerical facts of the frame of the warm stage at the nodes: the free root `m` with the free
multipliers (17.4) [eq:W4], the sizes of `𝔟` against `𝔪`, the error `Δ` and the side
`l`. -/
structure TwRowNode_Env (l : ℕ) [NeZero l] (E 𝔪 γ 𝔟 c C Δ Ab B₀ : ℝ) (m : ℂ) : Prop where
  /-- `𝔪 ≥ 2`. -/
  h𝔪 : 2 ≤ 𝔪
  /-- The constant `c` is positive. -/
  hc : 0 < c
  /-- `c ≤ Y`. -/
  hcY : c ≤ m.im
  /-- `𝔟 > 1`. -/
  h𝔟 : 1 < 𝔟
  /-- `𝔪 ≤ 𝔟^{A_b}`. -/
  h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab
  /-- The variance is positive. -/
  hγ : 0 < γ
  /-- `γ𝔪 ≤ 1`. -/
  hγ𝔪 : γ * 𝔪 ≤ 1
  /-- The free root at the variance `γ`. -/
  hm : FreeRoot l E γ m
  /-- The free multipliers (17.4) [eq:W4]. -/
  hgap : FrameSymbol l 𝔪 γ E m c C
  /-- `𝔟^{−dExp/10⁴} ≤ 1/4`. -/
  hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4
  /-- `Δ > 0`. -/
  hΔ0 : 0 < Δ
  /-- `Δ ≤ 1/4`. -/
  hΔ : Δ ≤ 1 / 4
  /-- `Y ≤ e^{dExp log 𝔟}`. -/
  hYs : m.im ≤ Real.exp (dExp * Real.log 𝔟)
  /-- `‖m‖ + Y + 2/Y ≤ 𝔪`. -/
  hnorm : ‖m‖ + m.im + 2 / m.im ≤ 𝔪
  /-- `2Y^{−3} ≤ 𝔪`. -/
  hY2 : 2 * (1 / m.im) ^ 3 ≤ 𝔪
  /-- `2Y³ ≤ 𝔪`. -/
  hY3 : 2 * m.im ^ 3 ≤ 𝔪
  /-- `c³𝔪² ≥ 1`. -/
  hc𝔪 : 1 ≤ c ^ 3 * 𝔪 ^ 2
  /-- `B₀ ≥ 0`. -/
  hB₀ : 0 ≤ B₀
  /-- `l ≤ 𝔪^{B₀+1}`. -/
  hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)
  /-- `𝔪^{63} ≤ γl²`. -/
  hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2

/-- `𝔪^{64} ≤ l²` from `γ𝔪 ≤ 1` and `𝔪^{63} ≤ γl²`. -/
private theorem rowNode_side {𝔪 γ L : ℝ} (h𝔪 : 0 < 𝔪) (hγ𝔪 : γ * 𝔪 ≤ 1) (hL : 0 ≤ L)
    (h : 𝔪 ^ 63 ≤ γ * L) : 𝔪 ^ 64 ≤ L := by
  have h1 : 𝔪 ^ 63 * 𝔪 ≤ γ * L * 𝔪 := mul_le_mul_of_nonneg_right h h𝔪.le
  have h2 : γ * 𝔪 * L ≤ 1 * L := mul_le_mul_of_nonneg_right hγ𝔪 hL
  calc 𝔪 ^ 64 = 𝔪 ^ 63 * 𝔪 := by ring
    _ ≤ γ * L * 𝔪 := h1
    _ = γ * 𝔪 * L := by ring
    _ ≤ L := by rwa [one_mul] at h2

/-- A negative power of a large `𝔟` is at most `1/4`. -/
private theorem rowNode_quarter {a 𝔟 : ℝ} (ha : 0 < a) (h : (4 : ℝ) ^ (1 / a) ≤ 𝔟) :
    𝔟 ^ (-a) ≤ 1 / 4 := by
  have h1 : (0 : ℝ) < (4 : ℝ) ^ (1 / a) := Real.rpow_pos_of_pos (by norm_num) _
  refine (Real.rpow_le_rpow_of_nonpos h1 h (by linarith)).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), show 1 / a * -a = -1 by field_simp,
    Real.rpow_neg_one, one_div]

/-- The facts of the nodes hold in every frame of the warm stage with `𝔪` large, with `Δ =
𝔟^{−ϑ}`. -/
theorem TwRowNode_env (c C Ab ϑ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hϑ : 0 < ϑ) : ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 →
      EdgeFrame c C Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
      TwRowNode_Env l E 𝔪 γ 𝔟 c C (𝔟 ^ (-ϑ)) Ab B₀ m := by
  have hlog : ∀ᶠ 𝔪 : ℝ in atTop, C * (2 + Real.log 𝔪) + 2 * C + 2 / c ≤ 𝔪 := by
    have h1 := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (2 * C) by positivity)
    filter_upwards [h1, eventually_ge_atTop (8 * C + 4 / c), eventually_ge_atTop (1 : ℝ)]
      with 𝔪 h2 h3 h4
    rw [Real.norm_of_nonneg (Real.log_nonneg h4), id, Real.norm_of_nonneg (by linarith)] at h2
    have h5 : C * Real.log 𝔪 ≤ 𝔪 / 2 := by
      refine (mul_le_mul_of_nonneg_left h2 hC.le).trans_eq ?_
      field_simp
    have h6 : 4 / c = 2 * (2 / c) := by ring
    linarith
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 2 ≤ 𝔪 ∧ ((4 : ℝ) ^ (1 / ϑ)) ^ Ab ≤ 𝔪 ∧
      ((4 : ℝ) ^ (1 / (dExp / 10000))) ^ Ab ≤ 𝔪 ∧ (C ^ (1 / dExp)) ^ Ab ≤ 𝔪 ∧
      2 / c ^ 3 ≤ 𝔪 ∧ 2 * C ^ 3 ≤ 𝔪 ∧ (c ^ 3)⁻¹ ≤ 𝔪 ∧ C * (2 + Real.log 𝔪) + 2 * C + 2 / c ≤ 𝔪 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (((4 : ℝ) ^ (1 / ϑ)) ^ Ab),
      eventually_ge_atTop (((4 : ℝ) ^ (1 / (dExp / 10000))) ^ Ab),
      eventually_ge_atTop ((C ^ (1 / dExp)) ^ Ab),
      eventually_ge_atTop (2 / c ^ 3), eventually_ge_atTop (2 * C ^ 3),
      eventually_ge_atTop (c ^ 3)⁻¹, hlog] with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨𝔪₁, h₁⟩ := eventually_atTop.1 hev
  refine ⟨𝔪₁, fun B₀ L₀ Ag 𝔪 γ 𝔟 l _ E m n g N k h𝔪 hF => ?_⟩
  obtain ⟨h2, hϑA, hQA, hCA, hc3, hC3, hc3', hlogu⟩ := h₁ 𝔪 h𝔪
  obtain ⟨-, hEC, -, -⟩ := hF
  obtain ⟨hγ, hγ𝔪, h𝔟0, -, h𝔪𝔟, -, hl63, hlB, hfr⟩ := hEC.base
  have hfree := hEC.free
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 < 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have h3 := h𝔪𝔟.trans (Real.rpow_le_one h𝔟0.le (not_lt.1 h) (by linarith))
    linarith
  have hbig : ∀ x : ℝ, 0 ≤ x → x ^ Ab ≤ 𝔪 → x ≤ 𝔟 := fun x hx h =>
    (Real.rpow_le_rpow_iff hx h𝔟0.le (by linarith)).1 (h.trans h𝔪𝔟)
  have hY : 0 < m.im := hc.trans_le hfree.im_ge
  have hd : (0 : ℝ) < dExp / 10000 := by norm_num [dExp]
  have hd0 : 0 < dExp := by norm_num [dExp]
  have hC𝔟 : C ^ (1 / dExp) ≤ 𝔟 := hbig _ (by positivity) hCA
  have hYs : m.im ≤ Real.exp (dExp * Real.log 𝔟) := by
    have h3 := Real.rpow_le_rpow (by positivity) hC𝔟 hd0.le
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hd0.ne', Real.rpow_one,
      Real.rpow_def_of_pos h𝔟0, mul_comm] at h3
    exact hfree.im_le.trans h3
  have hnm : ‖m‖ ≤ C * (2 + Real.log 𝔪) + C := by
    refine (Complex.norm_le_abs_re_add_abs_im m).trans (add_le_add hfree.re_le ?_)
    rw [abs_of_pos hY]
    exact hfree.im_le
  have h2Y : 2 / m.im ≤ 2 / c := div_le_div_of_nonneg_left (by norm_num) hc hfree.im_ge
  have hY2 : 2 * (1 / m.im) ^ 3 ≤ 𝔪 := by
    refine le_trans ?_ hc3
    rw [show 2 / c ^ 3 = 2 * (1 / c) ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_one hc hfree.im_ge) 3) (by norm_num)
  have hY3 : 2 * m.im ^ 3 ≤ 𝔪 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le hfree.im_le 3) (by norm_num)).trans hC3
  have hcm : 1 ≤ c ^ 3 * 𝔪 ^ 2 := by
    have h3 : 1 ≤ c ^ 3 * 𝔪 := by
      have h4 := mul_le_mul_of_nonneg_left hc3' (pow_pos hc 3).le
      rwa [mul_inv_cancel₀ (pow_pos hc 3).ne'] at h4
    refine h3.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h𝔪1.le two_ne_zero) (pow_pos hc 3).le)
  have hB₀ : 0 ≤ B₀ := by
    have h64 := rowNode_side h𝔪0 hγ𝔪 (sq_nonneg _) hl63
    have h3 : 𝔪 ^ 64 ≤ (𝔪 ^ (B₀ + 1)) ^ 2 := h64.trans (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (𝔪 ^ (B₀ + 1)), ← Real.rpow_mul h𝔪0.le,
      Real.rpow_le_rpow_left_iff h𝔪1] at h3
    push_cast at h3
    linarith
  exact
    { h𝔪 := h2
      hc := hc
      hcY := hfree.im_ge
      h𝔟 := h𝔟1
      h𝔪𝔟 := h𝔪𝔟
      hγ := hγ
      hγ𝔪 := hγ𝔪
      hm := hfr
      hgap := hfree.symbol
      hQ := rowNode_quarter hd (hbig _ (by positivity) hQA)
      hΔ0 := Real.rpow_pos_of_pos h𝔟0 _
      hΔ := rowNode_quarter hϑ (hbig _ (by positivity) hϑA)
      hYs := hYs
      hnorm := by linarith [hfree.im_le]
      hY2 := hY2
      hY3 := hY3
      hc𝔪 := hcm
      hB₀ := hB₀
      hlB := hlB
      hl := hl63 }

/-- The scalar part of `Ordinary` at a state `d` of time `s`, against the frozen
reference at `γ`, with the allowance `B(s)`, the constants `C_P`, `C` and the error `Δ`. -/
def TwRowNode_Ord (E 𝔪 γ 𝔟 CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (d : RespData l) (s : ℝ) : Prop :=
  OrdScalar d (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
    ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
    s m 𝔟 (Real.log 𝔪) (B s) CP Cv Δ

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stages: the root at the grid node exists and
`TwRowNode_Ord` holds there. -/
def TwRowNode_OK (E 𝔪 γ 𝔟 ρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).isSome ∧
    TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)

/-! ### Sizes at the nodes -/

/-- `e^s ≤ 𝔪^{60}` for `s ≤ 60 log 𝔪`. -/
private theorem rowNode_exp {𝔪 s : ℝ} (h𝔪 : 0 < 𝔪) (hs : s ≤ 60 * Real.log 𝔪) :
    Real.exp s ≤ 𝔪 ^ 60 := by
  refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
  rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪]

/-- `l²h₀e^{−s} ≥ 1` up to the time `60 log 𝔪`. -/
private theorem rowNode_low {E 𝔪 γ 𝔟 c C Δ Ab B₀ s : ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (hs : s ≤ 60 * Real.log 𝔪) :
    1 ≤ (l : ℝ) ^ 2 * (symScale 𝔪 γ m * Real.exp (-s)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have h1 : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (rowNode_exp h𝔪0 hs)
  have h2 : c ^ 3 ≤ m.im ^ 3 := pow_le_pow_left₀ h.hc.le h.hcY 3
  have hc3 := pow_nonneg h.hc.le 3
  calc (1 : ℝ) ≤ c ^ 3 * 𝔪 ^ 2 := h.hc𝔪
    _ = 𝔪 ^ 63 * (c ^ 3 / 𝔪 * (𝔪 ^ 60)⁻¹) := by
        have := h𝔪0.ne'
        field_simp
    _ ≤ γ * (l : ℝ) ^ 2 * (m.im ^ 3 / 𝔪 * Real.exp (-s)) := by
        refine mul_le_mul h.hl ?_ (by positivity) (mul_nonneg h.hγ.le (sq_nonneg _))
        exact mul_le_mul (div_le_div_of_nonneg_right h2 h𝔪0.le) h1 (by positivity)
          (div_nonneg (pow_nonneg hY.le 3) h𝔪0.le)
    _ = (l : ℝ) ^ 2 * (symScale 𝔪 γ m * Real.exp (-s)) := by
        unfold symScale
        ring

omit [NeZero l] in
/-- The analytic matrix is invariant under the scaling `(G, β) ↦ (Y⁻¹G, Y²β)` of the state. -/
private theorem rowNode_analyticQ_scale {Y : ℝ} (hY : Y ≠ 0)
    (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The polynomial size of the data of a node with `y ∈ [3/4, 5/4]`, `M = 𝔪` (§18.2). -/
private theorem rowNode_size {𝔪 γ Y B₀ s : ℝ} (d : RespData l) (h𝔪 : 2 ≤ 𝔪)
    (hY : 0 < Y) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB₀ : 0 ≤ B₀)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hY1 : Y ≤ 𝔪)
    (hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪) (hY3 : 2 * Y ^ 3 ≤ 𝔪) (hY4 : 1 / Y ≤ 𝔪) (hs0 : 0 ≤ s)
    (hs : s ≤ 60 * Real.log 𝔪) (hm : d.m = 𝔪 / Y)
    (hmass : ∀ x, d.mass x = Y ^ 3 * γ / 𝔪 * Real.exp (-s) * d.y x ^ 2)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) : PolySize d 𝔪 (1 * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set a := 1 * (2 * B₀ + 64) with ha
  have hpow : 𝔪 ^ (2 * B₀ + 64) ≤ 𝔪 ^ a := by rw [ha, one_mul]
  have hpow64 : 𝔪 ^ (64 : ℕ) ≤ 𝔪 ^ a := by
    refine le_trans ?_ hpow
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have h𝔟a : 0 < 𝔪 ^ a := Real.rpow_pos_of_pos h𝔪0 _
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔟a1 : 1 ≤ 𝔪 ^ a := (one_le_pow₀ h𝔪1).trans hpow64
  have hexp : Real.exp s ≤ 𝔪 ^ 60 := rowNode_exp h𝔪0 hs
  have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ a := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_trans ?_ hpow)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · rw [stb_card]
    exact hl2
  · have hy1 : d.y x ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (by linarith [(hy x).1]) (hy x).2 2
      exact this.trans (by norm_num)
    have hy2 : 1 / 2 ≤ d.y x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (hy x).1 2
      exact le_trans (by norm_num) this
    have hy0 : 0 < d.y x ^ 2 := by linarith
    have hmpos : 0 < d.mass x := by
      rw [hmass x]
      positivity
    constructor
    · rw [Real.rpow_neg h𝔪0.le]
      refine inv_le_of_inv_le₀ hmpos (le_trans ?_ hl2)
      have e : (d.mass x)⁻¹ = 𝔪 * Real.exp s * γ⁻¹ * (1 / Y) ^ 3 * (1 / d.y x ^ 2) := by
        rw [hmass x, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        have : d.y x ≠ 0 := fun h => by simp [h] at hy0
        field_simp
      have h2 : 1 / d.y x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ hy0]
        linarith
      rw [e]
      calc 𝔪 * Real.exp s * γ⁻¹ * (1 / Y) ^ 3 * (1 / d.y x ^ 2)
          ≤ 𝔪 * 𝔪 ^ 60 * γ⁻¹ * (1 / Y) ^ 3 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp h𝔪0.le) (by positivity)) (by positivity)) h2
              (by positivity) (by positivity)
        _ = 2 * (1 / Y) ^ 3 * (𝔪 ^ 61 * γ⁻¹) := by ring
        _ ≤ 𝔪 * (𝔪 ^ 61 * γ⁻¹) := mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = 𝔪 ^ 62 / γ := by ring
        _ ≤ (l : ℝ) ^ 2 := by
            rw [div_le_iff₀ hγ, mul_comm ((l : ℝ) ^ 2)]
            exact (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
    · refine le_trans ?_ (h𝔪64.trans hpow64)
      have h1 : Y ^ 3 * γ / 𝔪 * Real.exp (-s) ≤ Y ^ 3 := by
        have h2 : Real.exp (-s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have h3 : γ / 𝔪 ≤ 1 := by
          rw [div_le_one h𝔪0]
          exact hγ1.trans h𝔪1
        calc Y ^ 3 * γ / 𝔪 * Real.exp (-s) = Y ^ 3 * (γ / 𝔪 * Real.exp (-s)) := by ring
          _ ≤ Y ^ 3 * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (Real.exp_pos _).le zero_le_one)
                (by positivity)
          _ = Y ^ 3 := by ring
      rw [hmass x]
      refine (mul_le_mul h1 hy1 (sq_nonneg _) (by positivity)).trans ?_
      linarith
  · rw [Real.rpow_neg h𝔪0.le, hm]
    refine le_trans (inv_le_one_of_one_le₀ h𝔟a1) ?_
    rw [one_le_div hY]
    exact hY1
  · rw [hm, show 𝔪 / Y = 𝔪 * (1 / Y) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left hY4 h𝔪0.le) (le_trans ?_ hpow64)
    rw [← sq]
    exact pow_le_pow_right₀ h𝔪1 (by norm_num)

/-- The size conditions of the cap `V = K_c l²` against `𝔪`, `γ` and `Y`, from the facts of the
frame. -/
private theorem rowNode_capFacts {E 𝔪 γ 𝔟 c C Δ Ab B₀ : ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) :
    let V := TwRowNode_K c * (l : ℝ) ^ 2
    𝔪 ≤ V ∧ V⁻¹ ≤ γ ∧ γ ≤ V ∧ V⁻¹ ≤ m.im ∧ m.im ≤ V ∧ (l : ℝ) ^ 2 ≤ V := by
  intro V
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hL := rowNode_side h𝔪0 h.hγ𝔪 (sq_nonneg (l : ℝ)) h.hl
  have hlV : (l : ℝ) ^ 2 ≤ V := le_mul_of_one_le_left (sq_nonneg _) (TwRowNode_one_le_K h.hc)
  have h𝔪V : 𝔪 ≤ V := ((le_self_pow₀ h𝔪1 (by norm_num : 64 ≠ 0)).trans hL).trans hlV
  have hV0 : 0 < V := h𝔪0.trans_le h𝔪V
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right h.hγ.le h𝔪1) h.hγ𝔪
  have hY𝔪 : m.im ≤ 𝔪 := by
    have h1 : 0 ≤ 2 / m.im := by positivity
    linarith [h.hnorm, norm_nonneg m]
  refine ⟨h𝔪V, ?_, hγ1.trans (h𝔪1.trans h𝔪V), ?_, hY𝔪.trans h𝔪V, hlV⟩
  · rw [inv_le_iff_one_le_mul₀ hV0]
    calc (1 : ℝ) ≤ 𝔪 ^ 63 := one_le_pow₀ h𝔪1
      _ ≤ γ * (l : ℝ) ^ 2 := h.hl
      _ ≤ γ * V := mul_le_mul_of_nonneg_left hlV h.hγ.le
  · have hmin : 0 < min 1 c := lt_min one_pos h.hc
    have hK : 1 ≤ c * TwRowNode_K c := by
      have h1 : 1 ≤ c * (4 / min 1 c) := by
        rw [mul_div_assoc', le_div_iff₀ hmin]
        linarith [min_le_right 1 c, h.hc]
      unfold TwRowNode_K
      rw [mul_add, mul_one]
      linarith [h.hc]
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := (one_le_pow₀ h𝔪1).trans hL
    have h1 : 1 ≤ c * V := by
      calc (1 : ℝ) ≤ c * TwRowNode_K c * (l : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hK hl1
        _ = c * V := mul_assoc _ _ _
    rw [inv_le_iff_one_le_mul₀ hV0]
    exact h1.trans (mul_le_mul_of_nonneg_right h.hcY hV0.le)

/-- The data of a node of the run of stage `r` at which the node condition holds, the branch at the
variance `1/𝔪` and the time `s + log(1/(𝔪γ))` of the same state, for
`dExp log 𝔟 ≤ s ≤ 60Λ` and `V = K_c l²`: the step ball of the continuation, the node premises of
the step expansion, the positive solution, `‖Q‖ ≤ 1/4`, `|y − 1| ≤ Δ`, `J₀/K ≤ 𝔟^{−dExp/12}`, the
polynomial size, the masses and `(1/2)𝓛̄_s ≼ 𝓛`. -/
theorem TwRowNode_node {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1))
    (hslo : dExp * Real.log 𝔟 ≤ gridTime g i) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) :
    let V := TwRowNode_K c * (l : ℝ) ^ 2
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    (∀ q ∈ stepTestBound_U V ρ p,
      baseStep H0 E (1 / 𝔪) ρ q ν₀ = some (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q) ∧
        ∀ x, ‖stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2) ∧
      (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome ∧ (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
      InvBound (branchData' H0 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ (d.Lap *ᵥ f)) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, |d.y x - 1| ≤ Δ) ∧
      d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧ 0 ≤ d.J 0 / d.m ∧
      PolySize d 𝔪 (1 * (2 * B₀ + 64)) ∧
      (∀ x, d.mass x = symScale 𝔪 γ m * Real.exp (-gridTime g i) * d.y x ^ 2) ∧
      LoewnerLe ((1 / 2 : ℝ) • refL (clData E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap
        (symScale 𝔪 γ m) (gridTime g i)) d.Lap := by
  intro V H0 ν₀ p d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ := h.hγ
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have h𝔟0 : 0 < 𝔟 := one_pos.trans h.h𝔟
  have hs0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨h𝔪V, -, -, -, -, hlV⟩ := rowNode_capFacts h
  have hV0 : 0 < V := h𝔪0.trans_le h𝔪V
  have hrv : remVar γ (gridTime g i) = remVar (1 / 𝔪) p.2 :=
    (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g i)).2
  have hβV : (remVar γ (gridTime g i))⁻¹ ≤ V := by
    have e : (remVar γ (gridTime g i))⁻¹ = Real.exp (gridTime g i) / γ := by
      rw [remVar, mul_inv, Real.exp_neg, inv_inv, div_eq_inv_mul]
    rw [e, div_le_iff₀ hγ]
    calc Real.exp (gridTime g i) ≤ 𝔪 ^ 60 := rowNode_exp h𝔪0 ht
      _ ≤ 𝔪 ^ 63 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      _ ≤ γ * (l : ℝ) ^ 2 := h.hl
      _ ≤ V * γ := by
          rw [mul_comm V]
          exact mul_le_mul_of_nonneg_left hlV hγ.le
  have hRE := stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hsome : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome := by
    rw [hRE]
    exact hord.1
  have hdE : d = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hO : OrdScalar d (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
      (gridTime g i) m 𝔟 (Real.log 𝔪) (B (gridTime g i)) CP Cv Δ := by
    rw [hdE]
    exact hord.2
  have hc0 : (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m = symScale 𝔪 γ m :=
    tw_scalar_c0 h𝔪0 hγ hY
  rw [hc0] at hO
  obtain ⟨hfield, hlow, hup, hQx, -, hJB, hBm, -, -⟩ := hO
  have hRS : RootState d :=
    rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY h.h𝔟 r i hji hij.le hsome
  have hdd : d = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ :=
    baseData_shift h𝔪0 hγ H0 E m.im (gridX g γ i ω) (gridTime g i) ν₀
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ :=
    passDiagData_posRoot hY p ν₀ (by rw [← hdd]; exact hRS)
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg h𝔟0.le _) h.hQ hQx
  set P := fieldPencil (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ with hP
  have hGd : d.G = ((m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := by
    rw [hdd]
    simp only [Anderson2D.Stage.baseData, hP]
  have hβd : d.β = m.im ^ 2 * remVar (1 / 𝔪) p.2 := by
    rw [hdd]
    simp only [Anderson2D.Stage.baseData]
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar (1 / 𝔪) p.2)) (1 / 4) := by
    have h3 := hQ4
    rwa [hGd, hβd, rowNode_analyticQ_scale hY.ne'] at h3
  obtain ⟨hdet, hop⟩ := stp_invCap hQ'
  have hinv : InvBound (branchData' H0 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) := by
    refine (invBound_iff_opNormLe _ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · exact div_pos (mul_pos hγ' (Real.exp_pos _)) h𝔪0
    · intro x
      exact hroot.2.2 x
  have hfield' : ∀ x, ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ Δ := by
    intro x
    have h1 := hfield x
    rw [hdd] at h1
    exact h1
  have hcap : FieldCap (branchData' H0 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) V := by
    intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V
    have h1 := hfield' x
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν₀ x - m‖ ≤ m.im / 4 := by
      have := mul_le_mul_of_nonneg_right h.hΔ hY.le
      linarith
    have h3 : ‖ν₀ x‖ ≤ ‖m‖ + m.im / 4 := by
      have := norm_le_norm_add_norm_sub' (ν₀ x) m
      linarith
    have h4 : 3 * m.im / 4 ≤ (ν₀ x).im := by
      have h5 : |(ν₀ x - m).im| ≤ ‖ν₀ x - m‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h5
      have := (abs_le.1 (h5.trans h2)).1
      linarith
    have h6 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    have h7 := h.hnorm
    linarith
  have hr : LoewnerLe ((1 / 2 : ℝ) • refL (clData E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap
      (symScale 𝔪 γ m) (gridTime g i)) d.Lap := by
    intro f
    have h1 := hlow f
    have h2 := hup f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    set q := f ⬝ᵥ (refL (clData E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap
      (symScale 𝔪 γ m) (gridTime g i) *ᵥ f) with hq
    have hq0 : 0 ≤ q := by
      have h3 : 0 ≤ (2 * Δ) * q := by
        linarith [show (2 * Δ) * q = (1 + Δ) * q - (1 - Δ) * q by ring]
      exact nonneg_of_mul_nonneg_right h3 (by linarith [h.hΔ0])
    have h4 : 1 / 2 * q ≤ (1 - Δ) * q :=
      mul_le_mul_of_nonneg_right (by linarith [h.hΔ]) hq0
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← hq]
    linarith
  have hYs : m.im ≤ Real.exp (gridTime g i) := h.hYs.trans (Real.exp_le_exp.2 hslo)
  have hlap : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (d.Lap *ᵥ f) := fun f =>
    TwRowNode_gap h.hc h𝔪0 hγ hY h.hm h.hgap (gridTime g i) hs0 hYs (rowNode_low h ht) d.Lap hr f
  have hRSH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  have hball : ∀ q ∈ stepTestBound_U V ρ p,
      baseStep H0 E (1 / 𝔪) ρ q ν₀ = some (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q) ∧
        ∀ x, ‖stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2 := by
    obtain ⟨Cd, A, -, -, hbr⟩ := stb_branch_ex
    have hinv' : InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) := by
      rw [one_div_one_div]
      exact hinv
    have hcap' : FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V := by
      rw [one_div_one_div]
      exact hcap
    exact (hbr l H0 E (1 / 𝔪) V ρ p ν₀ hRSH hγ' hlV (by rw [← hrv]; exact hβV) hroot hinv' hcap'
      hρ hρV).2.2.2.1
  have hy : ∀ x, |d.y x - 1| ≤ Δ := fun x => smoothWindow_y hY hfield x
  have hy34 : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    have h1 := abs_le.1 ((hy x).trans h.hΔ)
    constructor <;> linarith [h1.1, h1.2]
  have hm0 : 0 < d.m := hRS.2.1
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRS).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hJB.trans hBm
    linarith
  have hdm : d.m = 𝔪 / m.im := by
    rw [hdd]
    simp only [Anderson2D.Stage.baseData]
    field_simp
  have hmass : ∀ x, d.mass x = symScale 𝔪 γ m * Real.exp (-gridTime g i) * d.y x ^ 2 := by
    intro x
    have hβs : d.β = m.im ^ 2 * remVar γ (gridTime g i) := by rw [hβd, hrv]
    unfold RespData.mass RespData.h
    rw [hβs, hdm]
    unfold remVar symScale
    field_simp
  have hY1 : m.im ≤ 𝔪 := by
    have h1 : 0 ≤ 2 / m.im := by positivity
    linarith [h.hnorm, norm_nonneg m]
  have hY4 : 1 / m.im ≤ 𝔪 := by
    have h1 : 1 / m.im ≤ 2 / m.im := div_le_div_of_nonneg_right (by norm_num) hY.le
    linarith [h.hnorm, norm_nonneg m]
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪1) h.hγ𝔪
  have hPS : PolySize d 𝔪 (1 * (2 * B₀ + 64)) :=
    rowNode_size d h.h𝔪 hY hγ hγ1 h.hB₀ h.hl h.hlB hY1 h.hY2 h.hY3 hY4 hs0 ht hdm
      (fun x => by
        rw [hmass x]
        rfl) hy34
  exact ⟨hball, hsome, hβV, hroot, hinv, hcap, hlap, hRS, hQ4, hy, hε, div_nonneg hJ0 hm0.le,
    hPS, hmass, hr⟩

/-! ### The path of the stages up to a node -/

/-- The stopping index of a stage is at least `m` if the node condition holds at the first `m`
nodes of the stage. -/
private theorem rowNode_leStop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ}
    (hm : m ≤ k (j + 1) - k j) (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

/-- On the draw bounds of the stages and the joins, with the ordinary condition at the nodes
before `i'`: every run of a stage up to the stage of `i'` succeeds up to `i'`, the node condition
holds before `i'` and the stopping index of each of these stages lies beyond `i'`. -/
theorem TwRowNode_path {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (N j s i' : ℕ) (hjN : j < N) (hkN : k N ≤ n)
    (hs0 : gridTime g (k 0) = dExp * Real.log 𝔟)
    (hsw : gridTime g (k N) = 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hstart : (rootPath E γ ρ m g ω (k 0)).isSome)
    (hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)))
    (hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ)
    (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1)) (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  refine ⟨hi'N.trans hkN, htime, ?_⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome →
        TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i := by
      intro i hi hlt hsome
      refine ⟨?_, hOrd i ((hk.monotone (Nat.zero_le r)).trans hi) (by omega)⟩
      rwa [← stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hi (by omega)]
    have key : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        ∀ i₁, k r ≤ i₁ → i₁ ≤ i → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₁).isSome := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ i₁ h1 h2
        rw [le_antisymm h2 h1]
        exact h0
      | succ i hi ih =>
        intro hle i₁ h1 h2
        have ih' := ih (by omega)
        rcases h2.lt_or_eq with h2 | h2
        · exact ih' i₁ h1 (by omega)
        subst h2
        have hir : i < k (r + 1) := by omega
        have hii : i < i' := by omega
        have hrj : r ≤ j := by
          by_contra hrj
          have hrs : r = s := by omega
          have := hlast (by omega)
          rw [← hrs] at this
          omega
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i →
            TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r :=
          rowNode_leStop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hslo : dExp * Real.log 𝔟 ≤ gridTime g i :=
          hs0 ▸ stb_time_mono g ((hk.monotone (Nat.zero_le r)).trans hi)
        have hbs := (TwRowNode_node h g ℰ k ω hs hk r i hi hir hslo (htime i hii.le)
          hρ hρV (hord i hi le_rfl)).1
        have hmem : (gridX g γ (i + 1) ω, gridTime g (i + 1) + Real.log (1 / (𝔪 * γ))) ∈
            stepTestBound_U (TwRowNode_K c * (l : ℝ) ^ 2) ρ
              (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) := by
          change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
            |gridTime g (i + 1) + Real.log (1 / (𝔪 * γ)) -
              (gridTime g i + Real.log (1 / (𝔪 * γ)))| < _
          rw [add_sub_add_right_eq_sub,
            abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          exact hstep i hin hd
        have h5 := (hbs _ hmem).1
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some,
          (baseStep_shift h𝔪0 h.hγ (stageBaseE m.im ℰ ω (r + 1)) E m.im ρ (fun _ => 0) ν₀
            (gridX g γ (i + 1) ω) (gridTime g (i + 1))).1, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine rowNode_leStop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

end

section

variable {l : ℕ} [NeZero l]

/-- The size conditions of the cap `V = K_c l²` against `𝔪`, `γ` and `Y`. -/
theorem TwRowNode_caps {E 𝔪 γ 𝔟 c C Δ Ab B₀ : ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) :
    let V := TwRowNode_K c * (l : ℝ) ^ 2
    𝔪 ≤ V ∧ V⁻¹ ≤ γ ∧ γ ≤ V ∧ V⁻¹ ≤ m.im ∧ m.im ≤ V ∧ (l : ℝ) ^ 2 ≤ V :=
  rowNode_capFacts h

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-! ### The branch bundle of a node -/

/-- A vector is the sum of its parts in the ranges of `Π` and `Π₀`. -/
private theorem rowNode_split (f : Site l → ℝ) : constProj *ᵥ f + offConst *ᵥ f = f := by
  rw [← add_mulVec, offConst, add_sub_cancel, one_mulVec]

/-- The form of a symmetric idempotent is the square of its range. -/
private theorem rowNode_proj_form {P : Matrix (Site l) (Site l) ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (f : Site l → ℝ) : f ⬝ᵥ (P *ᵥ f) = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
  calc f ⬝ᵥ (P *ᵥ f) = f ⬝ᵥ (P *ᵥ (P *ᵥ f)) := by rw [mulVec_mulVec, hI]
    _ = (f ᵥ* P) ⬝ᵥ (P *ᵥ f) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by rw [← mulVec_transpose, hT]

/-- A gap `cΠ₀ ≼ L` with `c > 0` makes `L + Π` invertible. -/
private theorem rowNode_gap_unit {L : Matrix (Site l) (Site l) ℝ} {c : ℝ} (hc : 0 < c)
    (h : LoewnerLe (c • offConst) L) : IsUnit (L + constProj).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨hPP, hPT, -, -, hOO, hOT⟩ := stb_proj (l := l)
  have h1 : v ⬝ᵥ (L *ᵥ v) + v ⬝ᵥ (constProj *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hv, dotProduct_zero]
  have h2 := h v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  rw [rowNode_proj_form hPT hPP] at h1
  rw [rowNode_proj_form hOT hOO] at h2
  have h3 : 0 ≤ (constProj *ᵥ v) ⬝ᵥ (constProj *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h4 : 0 ≤ (offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h5 : c * ((offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v)) ≤ 0 := by linarith
  have h6 : (offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h5 hc) h4
  have h7 : (constProj *ᵥ v) ⬝ᵥ (constProj *ᵥ v) = 0 := by
    have := mul_nonneg hc.le h4
    linarith
  rw [dotProduct_self_eq_zero] at h6 h7
  exact hv0 (by rw [← rowNode_split v, h6, h7, add_zero])

/-- The continuation branch of a node with its step ball: `ν` is a `C³` branch of positive roots,
the base step from the root of the node returns it, and the primitive caps hold. -/
private theorem rowNode_branch {H0 : Matrix (Site l) (Site l) ℂ} {E γ V ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (hRS : RealSym H0) (hγ : 0 < γ)
    (hV : (l : ℝ) ^ 2 ≤ V) (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3))
    (hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U V ρ p
    IsBranch' H0 E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      ∃ T : ℝ, BaseExpand_Prim H0 E γ ν U V T := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have H := hbr l H0 E γ V ρ p ν₀ hRS hγ hV hβV hroot hinv hcap hρ hρle
  intro ν U
  have hbranch : IsBranch' H0 E γ ν U := H.1
  have hpU : p ∈ U := H.2.1
  have hνp : ν p = ν₀ := H.2.2.1
  have hstep : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := fun q hq => (H.2.2.2.1 q hq).2
  have hder : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ j
        (fun q' => (branchData' H0 (1 / γ) E γ ν q').G a b) q‖ ≤ Cd * V ^ A := H.2.2.2.2.2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := γ) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (ν := ν) (U := U) (Cd := Cd) (A := A)
    hRS hγ hV hβV hroot hcap hρV hCd hA hbranch hds hstep hder).1
  exact ⟨hbranch, hpU, hνp, fun q hq => (H.2.2.2.1 q hq).1, _, hP⟩

/-- The data of a node of the run of stage `r` at which the node condition holds: the branch bundle
at the variance `1/𝔪` and the time `s + log(1/(𝔪γ))` of the same state, the node step, the positive
solution, the bounds `‖Q‖ ≤ 1/4`, `1/2 ≤ y ≤ 3/2`, `J₀/K ≤ 𝔟^{−dExp/12}` and the gap of the
Laplacian. -/
theorem TwRowNode_bundle {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1))
    (hslo : dExp * Real.log 𝔟 ≤ gridTime g i) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) :
    let V := TwRowNode_K c * (l : ℝ) ^ 2
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀
    let U := stepTestBound_U V ρ p
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E (1 / 𝔪) ρ q ν₀ = some (ν q)) ∧
      (∃ T : ℝ, BaseExpand_Prim H0 E (1 / 𝔪) ν U V T) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧ IsUnit (d.Lap + constProj).det := by
  intro V H0 ν₀ p ν U d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ := h.hγ
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  obtain ⟨h𝔪V, -, -, -, -, hlV⟩ := TwRowNode_caps h
  have hV0 : 0 < V := h𝔪0.trans_le h𝔪V
  obtain ⟨-, -, hβV, hroot, hinv, hcap, hlap, hRSd, hQ, hyΔ, hε, hε0, hPS, -, -⟩ :=
    TwRowNode_node h g ℰ k ω hs hk r i hji hij hslo ht hρ hρV hord
  have hRS : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  have hrv : remVar γ (gridTime g i) = remVar (1 / 𝔪) p.2 :=
    (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g i)).2
  have hinv' : InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) := by
    rw [one_div_one_div]
    exact hinv
  have hcap' : FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V := by
    rw [one_div_one_div]
    exact hcap
  obtain ⟨hbranch, hpU, hνp, hstep, hT⟩ := rowNode_branch (H0 := H0) (E := E) (γ := 1 / 𝔪) (V := V)
    (ρ := ρ) (p := p) (ν₀ := ν₀) hRS hγ' hlV (by rw [← hrv]; exact hβV) hroot hinv' hcap' hρ hρV
  have hdd : d = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ :=
    baseData_shift h𝔪0 hγ H0 E m.im (gridX g γ i ω) (gridTime g i) ν₀
  have hbd : Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d := by
    unfold Anderson2D.Stage.baseBranch
    rw [show ν p = ν₀ from hνp, hdd]
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => by
    have := abs_le.1 ((hyΔ x).trans h.hΔ)
    constructor <;> linarith [this.1, this.2]
  have hyp : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hh : 0 < d.h := div_pos hRSd.1 hRSd.2.1
  have hinvd : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hyp).mpr (stp_invCap hQ)
  have hst : BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p :=
    ⟨hRS, hγ', hY, by linarith [h.h𝔪], hbranch, hpU, by rw [hbd]; exact hinvd,
      by rw [hbd]; exact hPS⟩
  have hunit : IsUnit (d.Lap + constProj).det := by
    refine rowNode_gap_unit (inv_pos.2 hV0) fun f => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hlap f
  exact ⟨hst, hbd, hstep, hT, hRSd, hQ, hy, hε, hε0, hunit⟩

/-! ### Measurability of the node condition -/

/-- A state with given mass scale and width. -/
private theorem rowNode_eta (d : RespData l) {a b : ℝ} (ha : d.m = a) (hb : d.β = b) :
    d = ⟨a, b, d.G, d.ν⟩ := by
  subst ha hb
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node do not depend on the sample. -/
private theorem rowNode_dataFields (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  unfold stageDataE
  split_ifs
  · exact ⟨by simp only [clData], by simp only [clData]⟩
  · exact ⟨by simp only [baseData], by simp only [baseData]⟩

/-- The node condition is measurable for the past at the node, for symmetric adapted
corrections. -/
theorem TwRowTests_OK_measurable (E 𝔪 γ 𝔟 ρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (hk : Monotone k)
    (hℰ : CorrAdapted k ℰ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i} := by
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  let d₀ := clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)
  have hO := stepTestProb_ordScalar_measurableSet (l := l) (𝔪 / m.im)
    (m.im ^ 2 * remVar γ (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟
    (Real.log 𝔪) (B (gridTime g i)) CP Cv Δ
  have e : {ω : GridSpace (Site l) n Ωs | TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i} =
      {ω | (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
            OrdScalar ⟨𝔪 / m.im, m.im ^ 2 * remVar γ (gridTime g i), q.1, q.2⟩
              d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪) (B (gridTime g i)) CP Cv Δ} := by
    ext ω
    have hR : stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    have hD := stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω i
    have hf := rowNode_dataFields E 𝔪 γ 𝔟 ρ m g ℰ k ω i
    have hc := rowNode_eta _ hf.1 hf.2
    simp only [TwRowNode_OK, TwRowNode_Ord, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, hR, ← hD, d₀]
    rw [← hc]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

end

end AndersonEdge
