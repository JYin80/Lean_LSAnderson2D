module

public import Anderson2D.Evol.Passive

/-!
# Proposition 7 on the grid under the statement of §13.8

The successful history of Proposition 7 on the grid and its probability under the statement of
§13.8 in the low ratio.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

section Prop7

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The successful history of Proposition 7 on the grid with `γ = 1/𝔪`, `d₀ = 10⁻¹⁰`:
the successful history of §13.9 (the positive solution continues, (13.3) and
(13.4) at every node, the two integrals of `b`), the decomposition (13.5)
at every node with `s_k ≥ d₀ log 𝔟/2`, the three primitive tests of §13.9 at
tolerance `𝔟^{−d₀/100}` on every window starting at `s_{k₁} ≥ d₀ log 𝔟/2`, and the bounds (13.6)
at the last node, all with the constant `C_a`. -/
def ClGood' (E 𝔪 𝔟 ρ Ca Cs Bs : ℝ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  LateGood E 𝔪 𝔟 ρ Ca Cs Bs m g ∩
    {ω |
      let dk : ℕ → RespData l := fun k => clData E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) k ω, gridTime g k) ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
      (∀ k : ℕ, k ≤ n → (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g k →
        SmoothSplit (dk k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))) ∧
      (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
        LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂) ∧
      PassiveBound (dk n) Ca}

end Prop7

/-! ### Assembly of Proposition 7 -/

/-- The mesh condition is monotone in the exponent for `V ≥ 1`. -/
private theorem p7_mesh_mono {n : ℕ} {g : GridNodes n} {V A A' : ℝ} (h : g.MeshCond V A)
    (hV : 1 ≤ V) (hA : A' ≤ A) : g.MeshCond V A' :=
  h.trans (Real.rpow_le_rpow_of_exponent_le hV (by linarith))

/-- A set outside four sets of probability at most `ε` each has probability at most `4ε`. -/
private theorem p7_union4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A S₁ S₂ S₃ S₄ : Set Ω) (ε : ℝ)
    (h : ∀ ω, ω ∉ S₁ → ω ∉ S₂ → ω ∉ S₃ → ω ∉ S₄ → ω ∉ A) (h₁ : μ.real S₁ ≤ ε)
    (h₂ : μ.real S₂ ≤ ε) (h₃ : μ.real S₃ ≤ ε) (h₄ : μ.real S₄ ≤ ε) : μ.real A ≤ 4 * ε := by
  have hsub : A ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    exact h ω hn.1.1.1 hn.1.1.2 hn.1.2 hn.2 hω
  have u1 := measureReal_union_le (μ := μ) (S₁ ∪ S₂ ∪ S₃) S₄
  have u2 := measureReal_union_le (μ := μ) (S₁ ∪ S₂) S₃
  have u3 := measureReal_union_le (μ := μ) S₁ S₂
  have hm := measureReal_mono (μ := μ) hsub
  linarith

/-- For a probability measure, `μ(Aᶜ) ≤ ε` gives `1 − ε ≤ μ(A)`. -/
private theorem p7_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (ε : ℝ) (h : μ.real Aᶜ ≤ ε) : 1 - ε ≤ μ.real A := by
  have h1 := measureReal_union_le (μ := μ) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  linarith

/-- A free root at size `𝔪 > 0` has `Im m > 0`. -/
private theorem p7_im_pos {E 𝔪 : ℝ} {m : ℂ} (hm : FreeRoot l E (1 / 𝔪) m) (h𝔪 : 0 < 𝔪) :
    0 < m.im := by
  have h := hm.1
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (one_div_pos.mpr h𝔪)) (not_lt.mp hn)
  linarith

/-- The data of §13 at `γ = 1/𝔪` with `𝔪, Y > 0` have `K ≥ 0` and nonnegative masses. -/
private theorem p7_clData_nonneg {E 𝔪 Y : ℝ} (h𝔪 : 0 < 𝔪) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    0 ≤ (clData E (1 / 𝔪) Y p ν).m ∧ ∀ x, 0 ≤ (clData E (1 / 𝔪) Y p ν).mass x := by
  refine ⟨?_, fun x => ?_⟩
  · simp only [clData]
    positivity
  · simp only [clData, RespData.mass, RespData.h, remVar]
    positivity

/-- The successful history of §13.9 is monotone in `C_a ≥ 0`. -/
private theorem p7_lateGood_mono {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    (E 𝔪 𝔟 ρ Cs Bs : ℝ) (m : ℂ) (g : GridNodes n) {Ca Ca' : ℝ} (h0 : 0 ≤ Ca) (h : Ca ≤ Ca') :
    LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g ⊆ LateGood E 𝔪 𝔟 ρ Ca' Cs Bs m g := by
  intro ω hω
  obtain ⟨h1, h2, h3⟩ := hω
  refine ⟨fun k hk => ?_, h2, h3⟩
  obtain ⟨a, b, c, d, e, f, i, j⟩ := h1 k hk
  refine ⟨a, b, c, fun x => (d x).trans ?_, e, f, fun hs => ⟨((i hs).1).trans ?_, (i hs).2⟩, j⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2)
      (Finset.sum_nonneg fun _ _ => by positivity)
  · gcongr

/-- The decomposition (13.5) is monotone in its constant. -/
private theorem p7_smooth_mono {d : RespData l} {Ct Ca t : ℝ} (h : SmoothSplit d Ct t)
    (hC : Ct ≤ Ca) : SmoothSplit d Ca t := by
  obtain ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨T, R, e, h1, h2, h3, h4,
    fun f a => (h5 f a).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)), h6, h7, h8⟩

/-- The bounds (13.6) are monotone in their constant when `K ≥ 0` and the masses are
nonnegative. -/
private theorem p7_passive_mono {d : RespData l} {C C' : ℝ} (h : PassiveBound d C)
    (hC : C ≤ C') (hm : 0 ≤ d.m) (hmass : ∀ x, 0 ≤ d.mass x) : PassiveBound d C' := by
  intro w hw x
  obtain ⟨a, b, c⟩ := h w hw x
  refine ⟨a.trans hC, fun v => (b v).trans ?_, c.trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) ?_
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hmass a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hm) (hmass x)

/-- On the successful history of §13.9 the node conditions of §13.9 hold at every node, with
`Δ = C_*Y^{−.15}`. -/
private theorem p7_lateNode {n : ℕ} {Ωs : Fin (n + 1) → Type*} {E 𝔪 𝔟 ρ Ca Cs Bs : ℝ} {m : ℂ}
    {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g) :
    ∀ k : ℕ, k ≤ n → LateNode E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω k := by
  intro k hk
  obtain ⟨a, b, -, -, c, d, -, e⟩ := hω.1 k hk
  exact ⟨a, b, c, d, fun hs => (e hs).1⟩

/-- Proposition 7 on the grid under the statement of §13.8 in the low ratio: for the
window exponent and the free gap constants there are absolute `C_a`, `B_*`; for every `C_L ≥ 4`,
`D_* > 0`, base exponent `A_b ≥ 1` and `a_ρ ≥ 19` there are `C_*`, `A_g`, `𝔪₀` such that for
`𝔪 ≥ 𝔪₀`, a base `0 < 𝔟 ≤ 2𝔪` with `𝔪 ≤ 𝔟^{A_b}`, the window, the free root, the free gap data
at every size in `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, and every grid with final time at most `d₀ log 𝔟` and mesh
`≤ V^{−A_g}`, the successful history has probability at least `1 − 𝔪^{−D_*}`. -/
theorem cl_out_of_lowRatio (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (hlo : LowRatioOut aE cg Cg) :
    ∃ Ca Bs : ℝ, 0 < Ca ∧ 0 < Bs ∧
    ∀ CL DS Ab aρ : ℝ, 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real
      (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g) := by
  obtain ⟨Ca₁, Bs, hCa₁, hBs, hL⟩ := cl_late aE cg Cg haE hcg hCg hlo
  obtain ⟨Ct, hCt, hS⟩ := cl_lateSmooth aE cg Cg haE hcg hCg
  obtain ⟨Cp, hCp, hP⟩ := cl_passive aE cg Cg haE hcg hCg hlo
  obtain ⟨Ca, hCadef⟩ : ∃ Ca : ℝ, Ca = max (max Ca₁ Ct) Cp := ⟨_, rfl⟩
  have hCa₁' : Ca₁ ≤ Ca := hCadef ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hCt' : Ct ≤ Ca := hCadef ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hCp' : Cp ≤ Ca := hCadef ▸ le_max_right _ _
  refine ⟨Ca, Bs, lt_of_lt_of_le hCa₁ hCa₁', hBs, ?_⟩
  intro CL DS Ab aρ hCL hDS hAb haρ
  have hDS1 : 0 < DS + 1 := by linarith
  obtain ⟨Cs, Ag₁, 𝔪₁, hCs, hL'⟩ := hL CL (DS + 1) Ab aρ hCL hDS1 hAb haρ
  obtain ⟨Ag₂, 𝔪₂, hS'⟩ := hS Cs Bs CL (DS + 1) Ab aρ hCs hBs hCL hDS1 hAb haρ
  obtain ⟨Ag₃, 𝔪₃, hR'⟩ := cl_latePrimitive aE cg Cg haE hcg hCg Cs Bs CL (DS + 1) Ab aρ
    hCs hBs hCL hDS1 hAb haρ
  obtain ⟨Ag₄, 𝔪₄, hP'⟩ := hP Cs Bs CL (DS + 1) aρ hCs hBs hCL hDS1 haρ
  refine ⟨Cs, max (max Ag₁ Ag₂) (max Ag₃ Ag₄), max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄)) 4, hCs, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hAb' l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh
  have h𝔪4 : 4 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪' : max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄) ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪'
  have h𝔪₂ : 𝔪₂ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪'
  have h𝔪₃ : 𝔪₃ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪'
  have h𝔪₄ : 𝔪₄ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪'
  have h𝔪pos : 0 < 𝔪 := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hm1 := p7_mesh_mono hmesh hV1 (le_trans (le_max_left Ag₁ Ag₂) (le_max_left _ _))
  have hm2 := p7_mesh_mono hmesh hV1 (le_trans (le_max_right Ag₁ Ag₂) (le_max_left _ _))
  have hm3 := p7_mesh_mono hmesh hV1 (le_trans (le_max_left Ag₃ Ag₄) (le_max_right _ _))
  have hm4 := p7_mesh_mono hmesh hV1 (le_trans (le_max_right Ag₃ Ag₄) (le_max_right _ _))
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans
      (Real.rpow_one 𝔪).le
  have hgap0 : FreeGapHyp l 𝔪 E m cg Cg := hgap 𝔪 h13 le_rfl m hm
  have hY : 0 < m.im := p7_im_pos hm h𝔪pos
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hτ : IsStopIdx (ι := Site l) (Ωs := Ωs) (n := n) 0 (fun _ => n + 1) :=
    fun j => MeasurableSet.const _
  have e1 := hL' 𝔪 𝔟 h𝔪₁ h𝔟 h𝔟2 hAb' l hl hlC E hE m hm hgap0 n Ωs P g hT hm1
  have e2 := hS' 𝔪 𝔟 h𝔪₂ h𝔟 h𝔟2 hAb' l hl hlC E hE m hm hgap0 n Ωs P g hT hm2
    (fun _ => n + 1) hτ
  have e3 := hR' 𝔪 𝔟 h𝔪₃ h𝔟 h𝔟2 hAb' l hl hlC E hE m hm hgap0 n Ωs P g hT hm3
    (fun _ => n + 1) hτ
  have e4 := hP' 𝔪 𝔟 h𝔪₄ h𝔟 h𝔟2 l hl hlC E hE m hm hgap n Ωs P g hT hm4 (fun _ => n + 1) hτ
  have hA := p7_union4 (gridMeasure P)
    (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g)ᶜ _ _ _ _
    (𝔪 ^ (-(DS + 1))) ?_ e1 e2 e3 e4
  · have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + -1 by ring, Real.rpow_add h𝔪pos, Real.rpow_neg_one]
    have hp : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪pos _
    have h4 : 4 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one h𝔪pos).mpr h𝔪4
    refine p7_compl _ _ _ (hA.trans ?_)
    rw [e]
    nlinarith
  · intro ω h1 h2 h3 h4 hω
    apply hω
    have hLG := not_not.mp h1
    have hstop := ((lateNodeStop_isStopIdx (Ωs := Ωs) E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ))
      (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g).2 ω).2 (p7_lateNode hLG)
    have hlt : ∀ k : ℕ, k ≤ n → k < min (n + 1)
        (lateNodeStop E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω) := by
      intro k hk
      rw [hstop, min_self]
      omega
    have hnn := p7_clData_nonneg (l := l) (E := E) h𝔪pos hY
    refine ⟨p7_lateGood_mono E 𝔪 𝔟 _ Cs Bs m g hCa₁.le hCa₁' hLG, ?_, ?_, ?_⟩
    · intro k hk hs
      refine p7_smooth_mono ?_ hCt'
      by_contra hns
      exact h2 ⟨k, hk, hlt k hk, hs, hns⟩
    · intro k₁ k₂ hk hk₂ hs
      by_contra hns
      exact h3 ⟨k₁, k₂, hk, hk₂, (hlt k₂ hk₂).le, hs, hns⟩
    · refine p7_passive_mono ?_ hCp' (hnn _ _).1 (hnn _ _).2
      by_contra hns
      exact h4 ⟨hlt n le_rfl, hns⟩

end Anderson2D.Evol
