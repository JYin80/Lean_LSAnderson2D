module

public import AndersonEdge.Warm.CleanDrift

/-!
# One step of `Q` and `𝒫^♮` along the run (§17.4)

The smoothing part of §17.4 [sub:warm-4] uses the two observables `Q` and `𝒫^♮` along the clean
evolution of §17.3 [sub:warm-3]. This file gives their generators at a node (`edgeHeat_drift`), one
grid step of each (`edgeHeat_expand`), and the two brackets of the first-order coefficients
(`edgeHeat_brackets`). Here `ε = J₀/K`.

The local estimates of the library are for the data with the mass scale `1/(γY)`; the data of
§17.2 have the mass scale `u/Y`. The observables `Q`, `𝒫^♮` and the ratio `J₀/K` are the same for
the two.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The data of §17.2 against the data of the library -/

/-- The edge data and the library data have the same `β`, `G` and `ν`; only the mass differs. -/
private theorem cleanHeatStep_data (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    ∃ (β : ℝ) (G : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ),
      clData E u γ Y p ν = ⟨u / Y, β, G, w⟩ ∧
        Anderson2D.Evol.clData E γ Y p ν = ⟨1 / (γ * Y), β, G, w⟩ :=
  ⟨Y ^ 2 * remVar γ p.2, ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹,
    fun x => ν x / (Y : ℂ), by simp only [clData], by simp only [Anderson2D.Evol.clData]⟩

/-- `J₀` is linear in the mass scale: `J₀ = K·q` with `q` free of `K`. -/
private theorem cleanHeatStep_J (β : ℝ) (G : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) :
    ∃ q : ℝ, ∀ M : ℝ, 0 < M → (⟨M, β, G, w⟩ : RespData l).J 0 = M * q := by
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : RespData l, d₁ = ⟨1, β, G, w⟩ := ⟨_, rfl⟩
  refine ⟨⨆ a, ∑ b, β * d₁.y b ^ 2 *
    (‖d₁.C a b‖ ^ 2 / (β * d₁.y a ^ 2 * (β * d₁.y b ^ 2))) ^ 2, fun M hM => ?_⟩
  have hy : ∀ a, (⟨M, β, G, w⟩ : RespData l).y a = d₁.y a := fun a => by
    simp only [hd₁, RespData.y]
  have hC : ∀ a b, (⟨M, β, G, w⟩ : RespData l).C a b = d₁.C a b := fun a b => by
    simp only [hd₁, RespData.C, RespData.y, of_apply]
  have hmass : ∀ a, (⟨M, β, G, w⟩ : RespData l).mass a = β * d₁.y a ^ 2 / M := fun a => by
    simp only [RespData.mass, RespData.h, hy]
    ring
  have hD : ∀ a b, (⟨M, β, G, w⟩ : RespData l).D a b =
      M * (‖d₁.C a b‖ ^ 2 / (β * d₁.y a ^ 2 * (β * d₁.y b ^ 2))) := fun a b => by
    have e : M * (β * d₁.y a ^ 2 / M) * (β * d₁.y b ^ 2 / M) =
        β * d₁.y a ^ 2 * (β * d₁.y b ^ 2) / M := by
      field_simp
    simp only [RespData.D, hC, hmass, e]
    rw [div_div_eq_mul_div]
    ring
  rw [Real.mul_iSup_of_nonneg hM.le]
  unfold RespData.J
  refine iSup_congr fun a => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hmass, hD, mul_zero, pow_zero, mul_one]
  field_simp

/-- `J₀/K` is the same for the two data. -/
private theorem cleanHeatStep_ratio {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).J 0 / (clData E u γ Y p ν).m =
      (Anderson2D.Evol.clData E γ Y p ν).J 0 / (Anderson2D.Evol.clData E γ Y p ν).m := by
  obtain ⟨β, G, w, e₁, e₂⟩ := cleanHeatStep_data E u γ Y p ν
  obtain ⟨q, hq⟩ := cleanHeatStep_J β G w
  have h₁ : 0 < u / Y := div_pos hu hY
  have h₂ : 0 < 1 / (γ * Y) := div_pos one_pos (mul_pos hγ hY)
  have hm₁ : (clData E u γ Y p ν).m = u / Y := by rw [e₁]
  have hm₂ : (Anderson2D.Evol.clData E γ Y p ν).m = 1 / (γ * Y) := by rw [e₂]
  have hJ₁ : (clData E u γ Y p ν).J 0 = u / Y * q := by rw [e₁, hq _ h₁]
  have hJ₂ : (Anderson2D.Evol.clData E γ Y p ν).J 0 = 1 / (γ * Y) * q := by rw [e₂, hq _ h₂]
  rw [hm₁, hm₂, hJ₁, hJ₂, mul_div_cancel_left₀ q h₁.ne', mul_div_cancel_left₀ q h₂.ne']

/-- `0 ≤ J₀/K`. -/
private theorem cleanHeatStep_ratio_nonneg {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    0 ≤ (clData E u γ Y p ν).J 0 / (clData E u γ Y p ν).m := by
  obtain ⟨d, hd⟩ : ∃ d : RespData l, d = clData E u γ Y p ν := ⟨_, rfl⟩
  rw [← hd]
  have hm : 0 < d.m := by
    rw [hd]
    simp only [clData]
    exact div_pos hu hY
  have hβ : 0 ≤ d.β := by
    rw [hd]
    simp only [clData]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  have hmass : ∀ b, 0 ≤ d.mass b := fun b => by
    simp only [RespData.mass, RespData.h]
    exact mul_nonneg (div_nonneg hβ hm.le) (sq_nonneg _)
  refine div_nonneg ?_ hm.le
  unfold RespData.J
  refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
  rw [mul_zero, pow_zero, mul_one]
  exact mul_nonneg (hmass b) (sq_nonneg _)

/-- `Q` and `𝒫^♮` depend only on `β` and `G`, so they agree on the two data. -/
private theorem cleanHeatStep_fn (E u γ Y : ℝ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (hX : X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    X (clData E u γ Y p ν) = X (Anderson2D.Evol.clData E γ Y p ν) := by
  obtain ⟨β, G, w, e₁, e₂⟩ := cleanHeatStep_data E u γ Y p ν
  have key : ∃ V : Matrix (Site l) (Site l) ℂ, ∀ M : ℝ, X ⟨M, β, G, w⟩ = V := by
    rcases hX with h | h
    · exact ⟨analyticQ G β, fun M => by rw [h]⟩
    · exact ⟨of fun a b => ((β * ‖G a b‖ ^ 2 : ℝ) : ℂ), fun M => by simp only [h, pNat]⟩
  obtain ⟨V, hV⟩ := key
  rw [e₁, e₂, hV, hV]

/-! ### Brackets and derivatives -/

/-- `∑_y ‖N_y w‖² ≤ t‖w‖²` when `‖∑_y N_y^*N_y‖ ≤ t`. -/
private theorem cleanHeatStep_bracket {ι : Type*} [Fintype ι]
    (N : ι → Matrix (Site l) (Site l) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe (∑ y, (N y)ᴴ * N y) t) (w : Site l → ℂ) :
    ∑ y, ∑ q, ‖(N y *ᵥ w) q‖ ^ 2 ≤ t * ∑ q, ‖w q‖ ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ y, (N y)ᴴ * N y := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ y, ∑ q, ‖(N y *ᵥ w) q‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS]
  rw [← hM] at h
  have e : star w ⬝ᵥ (M *ᵥ w) = (S : ℂ) := by
    rw [hM, sum_mulVec, dotProduct_sum, hS]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  have hS0 : 0 ≤ S := by
    rw [hS]
    positivity
  have h1 : S ≤ Real.sqrt (∑ q, ‖w q‖ ^ 2) * Real.sqrt (∑ q, ‖(M *ᵥ w) q‖ ^ 2) := by
    have h2 : ‖star w ⬝ᵥ (M *ᵥ w)‖ ≤ ∑ q, ‖w q‖ * ‖(M *ᵥ w) q‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul, Pi.star_apply, norm_star]
    rw [e, Complex.norm_real, Real.norm_of_nonneg hS0] at h2
    exact h2.trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have hW : 0 ≤ ∑ q, ‖w q‖ ^ 2 := by positivity
  have h3 : Real.sqrt (∑ q, ‖(M *ᵥ w) q‖ ^ 2) ≤ t * Real.sqrt (∑ q, ‖w q‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (h w)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  calc S ≤ Real.sqrt (∑ q, ‖w q‖ ^ 2) * (t * Real.sqrt (∑ q, ‖w q‖ ^ 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
    _ = t * ∑ q, ‖w q‖ ^ 2 := by rw [mul_left_comm, Real.mul_self_sqrt hW]

/-- The bracket of the coefficients `B_y` over a step of variance `v ≤ βΔs`, from the bound of the
noise matrices `√β B_y`. -/
private theorem cleanHeatStep_rate {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Site l) (Site l) ℂ) {β v Δs t : ℝ} (hβ : 0 ≤ β) (hvΔ : v ≤ β * Δs)
    (hΔs : 0 ≤ Δs) (ht : 0 ≤ t)
    (h : OpNormLe (∑ y, ((Real.sqrt β : ℂ) • B y)ᴴ * ((Real.sqrt β : ℂ) • B y)) t)
    (w : Site l → ℂ) :
    v * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 ≤ t * Δs * ∑ q, ‖w q‖ ^ 2 := by
  have h1 := cleanHeatStep_bracket (fun y => (Real.sqrt β : ℂ) • B y) ht h w
  have e : ∑ y, ∑ q, ‖(((Real.sqrt β : ℂ) • B y) *ᵥ w) q‖ ^ 2 =
      β * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ]
  rw [e] at h1
  have hS : 0 ≤ ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 := by positivity
  calc v * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 ≤ β * Δs * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hvΔ hS
    _ = Δs * (β * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2) := by ring
    _ ≤ Δs * (t * ∑ q, ‖w q‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hΔs
    _ = t * Δs * ∑ q, ‖w q‖ ^ 2 := by ring

omit [NeZero l] in
/-- A real scalar passes through the conjugate transpose. -/
private theorem cleanHeatStep_star (s : ℝ) (A : Matrix (Site l) (Site l) ℂ) :
    ((s : ℂ) • A)ᴴ = (s : ℂ) • Aᴴ := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

/-- The first derivative in the field through the coordinates `∂_y`. -/
private theorem cleanHeatStep_lin (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (Z : Site l → ℝ) (a b : Site l) :
    fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 Z = ∑ y, (Z y : ℂ) * comparisonStep_lin F p y a b := by
  conv_lhs => rw [← Finset.univ_sum_single Z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show Pi.single y (Z y) = Z y • (Pi.single y 1 : Site l → ℝ) by
    ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
  simp only [comparisonStep_lin, of_apply]

/-- The second derivative in the field as the quadratic form of `(∂²_{yy'})`. -/
private theorem cleanHeatStep_quad (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (Z : Site l → ℝ) (a b : Site l) :
    iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => Z) =
      (fun y => (Z y : ℂ)) ⬝ᵥ (comparisonStep_quad F p a b *ᵥ fun y => (Z y : ℂ)) := by
  rw [iteratedFDeriv_two_apply, tsEvent_bilin]
  simp only [dotProduct, mulVec, Finset.mul_sum, comparisonStep_quad, of_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The trace of `(∂²_{yy'})` is the sum of the second derivatives in the coordinates. -/
private theorem cleanHeatStep_trace (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (comparisonStep_quad F p a b).trace =
      ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1) := by
  simp only [Matrix.trace, Matrix.diag, comparisonStep_quad, of_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### The three statements of §17.4 -/

/-- The generators of `Q` and `𝒫^♮` at a node (§17.4): with `ε = J₀/K ≤ 1`,
`‖𝒢X − (−X + X²)‖ ≤ C₃(1 + log u)√ε`. -/
theorem edgeHeat_drift (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₃ u₁ : ℝ, 0 < C₃ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E u γ m.im p ν₀
    let ε := d.J 0 / d.m
    ε ≤ 1 →
    ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      let F := comparisonNode_fn E u γ m.im ρ X ν₀
      OpNormLe (genM γ F p - (-F p + F p * F p)) (C₃ * (1 + Real.log u) * Real.sqrt ε) := by
  have hc0 : (0 : ℝ) < min 1 c := lt_min one_pos hc
  have hCa : (1 : ℝ) ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]
    linarith [min_le_left (1 : ℝ) c]
  have ha : (0 : ℝ) < 4 * B₀ + 10 := by linarith
  obtain ⟨ub, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Can, hCan, han⟩ := cl_analytic (4 / min 1 c) (4 * B₀ + 10) hCa ha
  obtain ⟨Cb, hCb, hbq⟩ := bQty_le (4 / min 1 c) (4 * B₀ + 10) hCa ha
  refine ⟨Can * (Cb + 2), max ub 1, by positivity, ?_⟩
  intro u γ 𝔟 hu L _ E m hEC p ν₀ hs0 hsT hmarg ρ d ε hε X hX F
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := hEC.base.1
  have hY : 0 < m.im := edgeDefs_root_im hγ hEC.base.2.2.2.2.2.2.2.2
  obtain ⟨hst, hνp, -⟩ :=
    hbr u γ 𝔟 ((le_max_left _ _).trans hu) L E m hEC p ν₀ hs0 hsT hmarg
  let ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
  have hFq : ∀ q, F q = X (branchCl E γ m.im ν q) := fun q => by
    simp only [F, comparisonNode_fn, branchCl, ν]
    exact cleanHeatStep_fn E u γ m.im X hX q _
  have hXF : (F = fun q => analyticQ (branchCl E γ m.im ν q).G (branchCl E γ m.im ν q).β) ∨
      F = fun q => pNat (branchCl E γ m.im ν q) := by
    rcases hX with h | h
    · left
      funext q
      rw [hFq q, h]
    · right
      funext q
      rw [hFq q, h]
  have hε' : (branchCl E γ m.im ν p).J 0 / (branchCl E γ m.im ν p).m = ε := by
    have e : branchCl E γ m.im ν p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
      simp only [branchCl]
      rw [show ν p = ν₀ from hνp]
    rw [e]
    exact (cleanHeatStep_ratio hu0 hγ hY p ν₀).symm
  have h1 : OpNormLe (genM γ F p - (-F p + F p * F p))
      (Can * (supNorm (branchCl E γ m.im ν p).v + Real.sqrt ε + ε)) := by
    have h := (han L E γ m.im u ν _ p hst F hXF).1
    rwa [hε'] at h
  have hbq' : bQty (branchCl E γ m.im ν p) ≤ Cb * (1 + Real.log u) * Real.sqrt ε := by
    have h := hbq L E γ m.im u ν _ p hst
    rwa [hε'] at h
  have hε0 : 0 ≤ ε := cleanHeatStep_ratio_nonneg hu0 hγ hY p ν₀
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hsq : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hεsq : ε ≤ Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0).symm
      _ ≤ Real.sqrt ε * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hε) hsq
      _ = Real.sqrt ε := mul_one _
  have hv : supNorm (branchCl E γ m.im ν p).v ≤ Cb * (1 + Real.log u) * Real.sqrt ε := by
    refine le_trans ?_ hbq'
    unfold bQty
    have : 0 ≤ Anderson2D.Evol.opNorm (branchCl E γ m.im ν p).Vc :=
      Real.sInf_nonneg fun _ h => h.1
    linarith [Real.sqrt_nonneg ((branchCl E γ m.im ν p).J 0 / (branchCl E γ m.im ν p).m)]
  have hv0 : 0 ≤ supNorm (branchCl E γ m.im ν p).v := Real.iSup_nonneg fun _ => norm_nonneg _
  refine tsEvent_op_mono (by positivity) ?_ h1
  calc Can * (supNorm (branchCl E γ m.im ν p).v + Real.sqrt ε + ε)
      ≤ Can * (Cb * (1 + Real.log u) * Real.sqrt ε + (1 + Real.log u) * Real.sqrt ε +
          (1 + Real.log u) * Real.sqrt ε) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv ?_) ?_) hCan.le
        · exact le_mul_of_one_le_left hsq (by linarith)
        · exact hεsq.trans (le_mul_of_one_le_left hsq (by linarith))
    _ = Can * (Cb + 2) * (1 + Real.log u) * Real.sqrt ε := by ring

/-- One grid step of `Q` and of `𝒫^♮` from a good node (§17.4): if the step lies in the ball of
radius `V^{−A₁}/C₁`, `V = L²`, the solution continues and each entry moves by the drift, the
first-order term, the centred second-order term and a remainder at most
`C₁V^{A₁}(‖ΔZ‖_∞³ + Δs^{3/2})`. -/
theorem edgeHeat_expand (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ u₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log u →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (ω : GridSpace (Site L) n Ωs) (k : ℕ), k < n → comparisonStep_good E u γ c ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let p : (Site L → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
    let Δs := gridTime g (k + 1) - gridTime g k
    let w : Site L → ℂ := fun y => (drawAt ω k y : ℂ)
    ‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) → (rootPath E γ ρ m g ω (k + 1)).isSome ∧
      ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      let F := comparisonNode_fn E u γ m.im ρ X ν₀
      ∀ a b : Site L, ‖X (edgeDk E u γ ρ m g ω (k + 1)) a b - X (edgeDk E u γ ρ m g ω k) a b -
        (Δs : ℂ) * genM γ F p a b - (∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b) -
        ((g.stepVarN γ k / 2 : ℝ) : ℂ) * (w ⬝ᵥ (comparisonStep_quad F p a b *ᵥ w) -
          (comparisonStep_quad F p a b).trace)‖ ≤
        C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, A₁, uc, hC1, hA1, hcaps⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨ub, hbranch⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  refine ⟨3 * C₁, A₁ + 1, max (max uc ub) 1, by linarith, by linarith, ?_⟩
  intro u γ 𝔟 hu L _ E m hEC n Ωs _ g hT V ρ ω k hk hgood ν₀ p ΔZ Δs w hball
  have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
  have huc : uc ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hub : ub ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hγ0 : 0 < γ := hEC.base.1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ0.le hu1).trans hEC.base.2.1
  have hs0 : 0 ≤ p.2 := (typicalImproveSteps_time g k).1
  have hsT : p.2 ≤ Real.log u := (typicalImproveSteps_time g k).2.1.trans hT
  have hmarg : comparisonNode_margin E u γ c m p ν₀ := hgood.2
  obtain ⟨hsome, hcap⟩ := hcaps u γ 𝔟 huc L E m hEC p ν₀ hs0 hsT hmarg
  obtain ⟨-, hνp, -⟩ := hbranch u γ 𝔟 hub L E m hEC p ν₀ hs0 hsT hmarg
  have hνp' : (contStep E γ ρ p ν₀).getD 0 = ν₀ := hνp
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L))
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hr0 : 0 < 1 / C₁ * V ^ (-A₁) := mul_pos (by positivity) (Real.rpow_pos_of_pos hV0 _)
  have hrad : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ 1 / C₁ * V ^ (-A₁) := by
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
      (Real.rpow_nonneg hV0.le _) (by positivity)
    rw [div_le_div_iff₀ (by positivity) hC0]
    linarith
  have hsmall : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ 1 := by
    have h1 : 1 / (3 * C₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : V ^ (-(A₁ + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg hV0.le _) zero_le_one
      _ = 1 := one_mul 1
  have hΔs0 : 0 ≤ Δs := (typicalImproveSteps_time g k).2.2.1
  have hball' : ‖ΔZ‖ + Δs < 1 / (3 * C₁) * V ^ (-(A₁ + 1)) := hball
  obtain ⟨q, hq⟩ : ∃ q : (Site L → ℝ) × ℝ, q = (gridX g γ (k + 1) ω, gridTime g (k + 1)) :=
    ⟨_, rfl⟩
  have hq1 : q.1 - p.1 = ΔZ := by
    subst hq
    rfl
  have hq2 : q.2 - p.2 = Δs := by
    subst hq
    rfl
  obtain ⟨hWo, hWc⟩ := tsEvent_W p (1 / C₁ * V ^ (-A₁))
  have hpW : p ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < 1 / C₁ * V ^ (-A₁)
    rw [sub_self, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} := by
    change ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)
    rw [hq1, hq2, abs_of_nonneg hΔs0]
    exact lt_of_lt_of_le hball' hrad
  have hroot : rootPath E γ ρ m g ω k = some ν₀ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hgood.1
    have e : ν₀ = v := by simp only [ν₀, hv, Option.getD_some]
    rw [e, hv]
  have hstep := hsome q hqW
  have hsucc : rootPath E γ ρ m g ω (k + 1) = some ((contStep E γ ρ q ν₀).getD 0) := by
    rw [hq] at hstep ⊢
    exact rootPath_succ_eq E γ ρ m g ω k ν₀ hroot hstep
  refine ⟨by rw [hsucc, Option.isSome_some], ?_⟩
  intro X hX F a b
  have hXm : X ∈ comparisonNode_obs (l := L) ∨ X = fun d => pNat d := by
    rcases hX with h | h
    · left
      rw [h]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Or.inr h
  obtain ⟨hFd, hFb⟩ := hcap X hXm a b
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    rw [hq2]
    have := norm_nonneg ΔZ
    linarith
  obtain ⟨hv0, hvle, hvsub⟩ := typicalImproveSteps_stepVar g hγ0.le k
  have hvle' : g.stepVarN γ k ≤ remVar γ p.2 * Δs := hvle
  have hvsub' : remVar γ p.2 * Δs - g.stepVarN γ k ≤ remVar γ p.2 * Δs ^ 2 / 2 := hvsub
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [hq2, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub'
  have ht := branch_step_taylor (X := fun q => F q a b)
    (W := {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)})
    (p := p) (q := q) (γ := γ) (K := C₁ * V ^ A₁) (v := g.stepVarN γ k) hWo hWc hFd hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0.le
    (by rw [hq2]; exact hΔs0) hΔs1 hv
  have e1 : X (edgeDk E u γ ρ m g ω (k + 1)) a b = F q a b := by
    have h : edgeDk E u γ ρ m g ω (k + 1) =
        clData E u γ m.im q ((contStep E γ ρ q ν₀).getD 0) := by
      unfold edgeDk
      rw [hsucc, Option.getD_some, hq]
    rw [h]
    rfl
  have e2 : X (edgeDk E u γ ρ m g ω k) a b = F p a b := by
    have h1 : edgeDk E u γ ρ m g ω k = clData E u γ m.im p ν₀ := by
      unfold edgeDk
      rfl
    have h2 : F p = X (clData E u γ m.im p ν₀) := by
      change X (clData E u γ m.im p ((contStep E γ ρ p ν₀).getD 0)) = _
      rw [hνp']
    rw [h1, h2]
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := by simp only [genM, of_apply]
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b := by
    rw [hq1]
    exact cleanHeatStep_lin F p ΔZ a b
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => q.1 - p.1) =
      (g.stepVarN γ k : ℂ) * (w ⬝ᵥ (comparisonStep_quad F p a b *ᵥ w)) := by
    rw [hq1, cleanHeatStep_quad]
    have hw : (fun y => (ΔZ y : ℂ)) = (Real.sqrt (g.stepVarN γ k) : ℂ) • w := by
      funext y
      rw [congrFun hZ y, Complex.ofReal_mul]
      rfl
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    rw [hw, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hs]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0.le (Real.exp_pos _).le
  have hβ1 : remVar γ p.2 ≤ 1 := by
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 := mul_le_mul hγ1 h2 (Real.exp_pos _).le zero_le_one
    rwa [one_mul] at h3
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) :=
    add_nonneg (pow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hΔs0 _)
  have hK : (2 + (Fintype.card (Site L) : ℝ) * remVar γ p.2) * (C₁ * V ^ A₁) ≤
      3 * C₁ * V ^ (A₁ + 1) := by
    rw [typicalImproveSteps_card (l := L), Real.rpow_add_one hV0.ne']
    have hVA : 0 ≤ C₁ * V ^ A₁ := mul_nonneg hC0.le (Real.rpow_nonneg hV0.le _)
    have h3 : 2 + V * remVar γ p.2 ≤ 3 * V := by nlinarith
    calc (2 + (L : ℝ) ^ 2 * remVar γ p.2) * (C₁ * V ^ A₁) ≤ 3 * V * (C₁ * V ^ A₁) :=
          mul_le_mul_of_nonneg_right h3 hVA
      _ = 3 * C₁ * (V ^ A₁ * V) := by ring
  rw [e4, e5, hq2, hq1] at ht
  rw [e1, e2, e3, cleanHeatStep_trace]
  refine le_trans (le_of_eq ?_) (ht.trans (mul_le_mul_of_nonneg_right hK hR))
  refine congrArg norm ?_
  push_cast
  ring

/-- The stopped coefficients of `Q` and `𝒫^♮` (§17.4): the second-order ones are at most `C₁V^{A₁}`,
and both brackets of the first-order ones at node `j` are at most `C₂Δs_j(ε^{2/3} + ε)`. -/
theorem edgeHeat_brackets (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ C₂ u₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₂ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log u →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (ω : GridSpace (Site L) n Ωs) (j : ℕ),
    let d := edgeDk E u γ ρ m g ω j
    let ε := d.J 0 / d.m
    let b₂ := ε ^ (2 / 3 : ℝ) + ε
    let Δs := gridTime g (j + 1) - gridTime g j
    ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      let B := comparisonStep_linProc E u γ c ρ m g X j
      (∀ a b y y' : Site L,
        ‖comparisonStep_quadProc E u γ c ρ m g X j a b ω y y'‖ ≤ C₁ * V ^ A₁) ∧
      (∀ w : Site L → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖(B y ω *ᵥ w) q‖ ^ 2 ≤
        C₂ * Δs * b₂ * ∑ q, ‖w q‖ ^ 2) ∧
      ∀ w : Site L → ℂ, g.stepVarN γ j * ∑ y, ∑ q, ‖((B y ω)ᴴ *ᵥ w) q‖ ^ 2 ≤
        C₂ * Δs * b₂ * ∑ q, ‖w q‖ ^ 2 := by
  have hc0 : (0 : ℝ) < min 1 c := lt_min one_pos hc
  have hCa : (1 : ℝ) ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]
    linarith [min_le_left (1 : ℝ) c]
  have ha : (0 : ℝ) < 4 * B₀ + 10 := by linarith
  obtain ⟨C₁, A₁, uc, hC1, hA1, hcaps⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨ub, hbranch⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Can, hCan, han⟩ := cl_analytic (4 / min 1 c) (4 * B₀ + 10) hCa ha
  refine ⟨C₁, A₁, Can, max (max uc ub) 1, hC1, hA1, hCan, ?_⟩
  intro u γ 𝔟 hu L _ E m hEC n Ωs _ g hT V ρ ω j d ε b₂ Δs X hX B
  have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
  have huc : uc ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hub : ub ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu0 : 0 < u := by linarith
  have hγ0 : 0 < γ := hEC.base.1
  have hY : 0 < m.im := edgeDefs_root_im hγ0 hEC.base.2.2.2.2.2.2.2.2
  have hV0 : 0 < V := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))) _
  have hΔs0 : 0 ≤ Δs := (typicalImproveSteps_time g j).2.2.1
  have hε0 : 0 ≤ ε := cleanHeatStep_ratio_nonneg hu0 hγ0 hY (gridX g γ j ω, gridTime g j)
    ((rootPath E γ ρ m g ω j).getD 0)
  have hb₂ : 0 ≤ b₂ := add_nonneg (Real.rpow_nonneg hε0 _) hε0
  by_cases hgood : comparisonStep_good E u γ c ρ m g ω j
  swap
  · have hB : ∀ y, B y ω = 0 := fun y => by
      change comparisonStep_linProc E u γ c ρ m g X j y ω = 0
      unfold comparisonStep_linProc
      rw [ite_eq_right hgood]
    have hR : ∀ w : Site L → ℂ, 0 ≤ Can * Δs * b₂ * ∑ q, ‖w q‖ ^ 2 := fun w =>
      mul_nonneg (mul_nonneg (mul_nonneg hCan.le hΔs0) hb₂)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨fun a b y y' => ?_, fun w => ?_, fun w => ?_⟩
    · have h : comparisonStep_quadProc E u γ c ρ m g X j a b ω = 0 := by
        unfold comparisonStep_quadProc
        rw [ite_eq_right hgood]
      rw [h, Matrix.zero_apply, norm_zero]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)
    · have e : ∑ y, ∑ q, ‖(B y ω *ᵥ w) q‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun q _ => ?_
        rw [hB y, zero_mulVec, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      rw [e, mul_zero]
      exact hR w
    · have e : ∑ y, ∑ q, ‖((B y ω)ᴴ *ᵥ w) q‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun q _ => ?_
        rw [hB y, conjTranspose_zero, zero_mulVec, Pi.zero_apply, norm_zero,
          zero_pow two_ne_zero]
      rw [e, mul_zero]
      exact hR w
  · obtain ⟨p, hp⟩ : ∃ p : (Site L → ℝ) × ℝ, p = (gridX g γ j ω, gridTime g j) := ⟨_, rfl⟩
    obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Site L → ℂ, ν₀ = (rootPath E γ ρ m g ω j).getD 0 := ⟨_, rfl⟩
    have hp2 : p.2 = gridTime g j := by rw [hp]
    have hmarg : comparisonNode_margin E u γ c m p ν₀ := by
      rw [hp, hν₀]
      exact hgood.2
    have hs0 : 0 ≤ p.2 := by
      rw [hp2]
      exact (typicalImproveSteps_time g j).1
    have hsT : p.2 ≤ Real.log u := by
      rw [hp2]
      exact (typicalImproveSteps_time g j).2.1.trans hT
    obtain ⟨-, hcap⟩ := hcaps u γ 𝔟 huc L E m hEC p ν₀ hs0 hsT hmarg
    obtain ⟨hst, hνp, -⟩ := hbranch u γ 𝔟 hub L E m hEC p ν₀ hs0 hsT hmarg
    obtain ⟨F, hF⟩ : ∃ F, F = comparisonNode_fn E u γ m.im ρ X ν₀ := ⟨_, rfl⟩
    have hB : ∀ y, B y ω = comparisonStep_lin F p y := fun y => by
      change comparisonStep_linProc E u γ c ρ m g X j y ω = _
      unfold comparisonStep_linProc
      rw [ite_eq_left hgood, hF, hp, hν₀]
    have hQ : ∀ a b,
        comparisonStep_quadProc E u γ c ρ m g X j a b ω = comparisonStep_quad F p a b :=
      fun a b => by
        unfold comparisonStep_quadProc
        rw [ite_eq_left hgood, hF, hp, hν₀]
    have hN : ∀ y, noiseM γ F p y = (Real.sqrt (remVar γ p.2) : ℂ) • B y ω := fun y => by
      rw [hB y]
      ext a b
      simp only [noiseM, noiseCoef, comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
    let ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
    have hFq : ∀ q, F q = X (branchCl E γ m.im ν q) := fun q => by
      simp only [hF, comparisonNode_fn, branchCl, ν]
      exact cleanHeatStep_fn E u γ m.im X hX q _
    have hXF : (F = fun q => analyticQ (branchCl E γ m.im ν q).G (branchCl E γ m.im ν q).β) ∨
        F = fun q => pNat (branchCl E γ m.im ν q) := by
      rcases hX with h | h
      · left
        funext q
        rw [hFq q, h]
      · right
        funext q
        rw [hFq q, h]
    have hε' : (branchCl E γ m.im ν p).J 0 / (branchCl E γ m.im ν p).m = ε := by
      have e : branchCl E γ m.im ν p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
        simp only [branchCl]
        rw [show ν p = ν₀ from hνp]
      have e' : d = clData E u γ m.im p ν₀ := by
        subst hp
        subst hν₀
        rfl
      rw [e]
      change _ = d.J 0 / d.m
      rw [e']
      exact (cleanHeatStep_ratio hu0 hγ0 hY p ν₀).symm
    have h2 : OpNormLe (∑ y, (noiseM γ F p y)ᴴ * noiseM γ F p y) (Can * b₂) := by
      have h := (han L E γ m.im u ν _ p hst F hXF).2.1
      rwa [hε'] at h
    have h3 : OpNormLe (∑ y, noiseM γ F p y * (noiseM γ F p y)ᴴ) (Can * b₂) := by
      have h := (han L E γ m.im u ν _ p hst F hXF).2.2
      rwa [hε'] at h
    have hvΔ : g.stepVarN γ j ≤ remVar γ p.2 * Δs := by
      rw [hp2]
      exact (typicalImproveSteps_stepVar g hγ0.le j).2.1
    have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0.le (Real.exp_pos _).le
    have ht : 0 ≤ Can * b₂ := mul_nonneg hCan.le hb₂
    refine ⟨fun a b y y' => ?_, fun w => ?_, fun w => ?_⟩
    · have hXm : X ∈ comparisonNode_obs (l := L) ∨ X = fun d => pNat d := by
        rcases hX with h | h
        · left
          rw [h]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Or.inr h
      obtain ⟨hFd, hFb⟩ := hcap X hXm a b
      rw [← hF] at hFd hFb
      obtain ⟨hWo, -⟩ := tsEvent_W p (1 / C₁ * V ^ (-A₁))
      have hpW : p ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} := by
        change ‖p.1 - p.1‖ + |p.2 - p.2| < 1 / C₁ * V ^ (-A₁)
        rw [sub_self, sub_self, norm_zero, abs_zero, add_zero]
        exact mul_pos (div_pos one_pos (by linarith)) (Real.rpow_pos_of_pos hV0 _)
      rw [hQ a b]
      exact (typicalImproveSteps_quad_le (F := fun q => F q a b) hWo hFd hpW y y').trans
        (hFb p hpW 2 (by simp))
    · have h2' : OpNormLe (∑ y, ((Real.sqrt (remVar γ p.2) : ℂ) • B y ω)ᴴ *
          ((Real.sqrt (remVar γ p.2) : ℂ) • B y ω)) (Can * b₂) := by
        simp only [← hN]
        exact h2
      refine (cleanHeatStep_rate (fun y => B y ω) hβ0 hvΔ hΔs0 ht h2' w).trans_eq ?_
      ring
    · have h3' : OpNormLe (∑ y, ((Real.sqrt (remVar γ p.2) : ℂ) • (B y ω)ᴴ)ᴴ *
          ((Real.sqrt (remVar γ p.2) : ℂ) • (B y ω)ᴴ)) (Can * b₂) := by
        have e : ∑ y, ((Real.sqrt (remVar γ p.2) : ℂ) • (B y ω)ᴴ)ᴴ *
              ((Real.sqrt (remVar γ p.2) : ℂ) • (B y ω)ᴴ) =
            ∑ y, noiseM γ F p y * (noiseM γ F p y)ᴴ := Finset.sum_congr rfl fun y _ => by
          simp only [hN y, cleanHeatStep_star, conjTranspose_conjTranspose]
        rw [e]
        exact h3
      refine (cleanHeatStep_rate (fun y => (B y ω)ᴴ) hβ0 hvΔ hΔs0 ht h3' w).trans_eq ?_
      ring

end AndersonEdge
