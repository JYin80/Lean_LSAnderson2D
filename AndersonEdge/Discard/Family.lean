module

public import AndersonEdge.Discard.Column

/-!
# The rates of the sums over the columns

(37.1) [eq:L22]: the drifts and the diffusion norms of `N_j(X)` and `S_j(X)` with constants that do
not depend on the number of columns. The number of columns and the map come after all constants.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-! ### One column -/

/-- `N_j ≥ 0` for every record. -/
private theorem family_outN_nonneg {l : ℕ} [NeZero l] (d : RespData l) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) : 0 ≤ outN d φ j rev ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `f_j ≥ 0` for every record. -/
private theorem family_outF_nonneg {l : ℕ} [NeZero l] (d : RespData l) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) : 0 ≤ outF d φ j rev ξ := by
  unfold outF
  exact Even.pow_nonneg (by decide) _

/-- The outputs `N_j` and `f_j` of the zero column vanish for every record. -/
private theorem family_out_zero {l : ℕ} [NeZero l] (d : RespData l) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) : outN d φ j rev 0 = 0 ∧ outF d φ j rev 0 = 0 := by
  have h : srcOut d φ j rev 0 = 0 := by
    unfold srcOut
    simp
  refine ⟨?_, ?_⟩
  · unfold outN
    rw [h]
    simp [l2sq]
  · unfold outF
    rw [h]
    simp [wNorm]

/-- A column is zero or has a positive first norm. -/
private theorem family_col_cases {l : ℕ} [NeZero l] {ι : Type} (X : Matrix (Site l) ι ℝ)
    (i : ι) : (colC X i = 0 ∧ (∑ y, |X y i|) = 0) ∨ 0 < ∑ y, |X y i| := by
  rcases (Finset.sum_nonneg fun y _ => abs_nonneg (X y i)).eq_or_lt with h | h
  · left
    refine ⟨funext fun y => ?_, h.symm⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (X y i)).1 h.symm y
      (Finset.mem_univ y)
    simp only [colC, Pi.zero_apply, abs_eq_zero.1 this, Complex.ofReal_zero]
  · exact Or.inr h

/-- A constant functional is smooth, with drift `0` and bracket rate `0`. -/
private theorem family_const {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ c : ℝ)
    (Z : Site l → ℝ) (s : ℝ) :
    SmoothAt H0 E γ (fun _ => c) Z s ∧ genAt H0 E γ (fun _ => c) Z s = 0 ∧
      bracketAt H0 E γ (fun _ => c) Z s = 0 := by
  have h1 : ∀ t, fOf H0 E γ (fun _ => c) t = fun _ : Site l → ℝ => c :=
    fun t => funext fun _ => by simp only [fOf]
  refine ⟨contDiffAt_const, ?_, ?_⟩
  · unfold genAt Anderson2D.Grid.laplacianAt
    simp [h1, iteratedFDeriv_const_of_ne two_ne_zero]
  · unfold bracketAt
    simp [h1]

/-! ### The sums over the columns -/

/-- (37.1) [eq:L22], first line: `|𝔇N₀| ≤ CN₀/√u` and `σ(N₀) ≤ CS₀/√u`. -/
theorem sumN0_rate (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ),
      |genAt H0 E γ (fun d' => sumN d' φ 0 X) Z s| ≤ C * √γ * sumN d φ 0 X ∧
        √(bracketAt H0 E γ (fun d' => sumN d' φ 0 X) Z s) ≤ C * √γ * sumS d φ 0 X := by
  obtain ⟨C, hC, H⟩ := srcN0_rate KV KJ ν gp sc δ Amin hsc hq
  obtain ⟨C', hC', H'⟩ := outN_noise KV KJ 0 ν (by omega) gp sc δ Amin hsc hq
    (by have := hsc.1; omega)
  refine ⟨C + C', by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ ι _ X
  have hγ := hN.width.1
  obtain ⟨-, h2, h3⟩ := gen_sum hγ (fun (i : ι) d' => outN d' φ 0 false (colC X i))
    fun i => (out_smooth hN.sym hγ hN.dom φ 0 false false 0 (colC X i) 1 1).1
  simp only [sumN, sumS]
  constructor
  · rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      ((H l H0 E γ s Z G hN d hd φ hφ false (colC X i)).1).trans ?_
    have := family_outN_nonneg d φ 0 false (colC X i)
    gcongr
    linarith
  · refine h3.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have g : √(bracketAt H0 E γ (fun d' => outN d' φ 0 false (colC X i)) Z s) ≤
        C' * √γ * √(outF d φ 0 false (colC X i)) :=
      (H' l H0 E γ s Z G hN d hd φ hφ fun y => X y i).1
    refine g.trans ?_
    gcongr
    linarith

/-- (37.1) [eq:L22], second and fourth lines: `𝔇N_j ≤ −jN_j/2 + C_jN_{<j} + CN_{≤j}/√u` and
`σ(N_j) ≤ C(N_j + S_{≤j})/√u` for `j ≥ 1`. `C_j` depends on `K_V`, `K_J`, `j` only, and no constant
depends on the number of columns. -/
theorem sumN_rate (KV KJ : ℝ) (j ν : ℕ) (hj : 1 ≤ j) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ),
      genAt H0 E γ (fun d' => sumN d' φ j X) Z s ≤
          -((j : ℝ) / 2) * sumN d φ j X + C1 * (∑ a ∈ Finset.range j, sumN d φ a X) +
            C * √γ * ∑ a ∈ Finset.range (j + 1), sumN d φ a X ∧
        √(bracketAt H0 E γ (fun d' => sumN d' φ j X) Z s) ≤
          C * √γ * (sumN d φ j X + ∑ a ∈ Finset.range (j + 1), sumS d φ a X) := by
  obtain ⟨C1, hC1, H⟩ := srcN_rate KV KJ j ν hj hν
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 hk => ?_⟩
  obtain ⟨C, hC, H⟩ := H gp sc δ Amin hsc hq0 hq1 hk
  obtain ⟨C', hC', H'⟩ := outN_noise KV KJ j ν hν gp sc δ Amin hsc ⟨hq0, hq1⟩ hk
  refine ⟨C + C', by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ ι _ X
  have hγ := hN.width.1
  obtain ⟨-, h2, h3⟩ := gen_sum hγ (fun (i : ι) d' => outN d' φ j false (colC X i))
    fun i => (out_smooth hN.sym hγ hN.dom φ j false false 0 (colC X i) 1 1).1
  simp only [sumN, sumS]
  constructor
  · rw [h2, Finset.sum_comm, Finset.sum_comm (s := Finset.range (j + 1)), Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ =>
      ((H l H0 E γ s Z G hN d hd φ hφ false (colC X i)).1).trans ?_
    have : 0 ≤ ∑ a ∈ Finset.range (j + 1), outN d φ a false (colC X i) :=
      Finset.sum_nonneg fun a _ => family_outN_nonneg _ _ _ _ _
    gcongr
    linarith
  · refine h3.trans ?_
    rw [Finset.sum_comm (s := Finset.range (j + 1)), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have g : √(bracketAt H0 E γ (fun d' => outN d' φ j false (colC X i)) Z s) ≤
        C' * √γ * (outN d φ j false (colC X i) +
          ∑ a ∈ Finset.range (j + 1), √(outF d φ a false (colC X i))) :=
      (H' l H0 E γ s Z G hN d hd φ hφ fun y => X y i).2
    refine g.trans ?_
    have := family_outN_nonneg d φ j false (colC X i)
    have : 0 ≤ ∑ a ∈ Finset.range (j + 1), √(outF d φ a false (colC X i)) :=
      Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
    gcongr
    linarith

/-- (37.1) [eq:L22], third and fourth lines, with floors of the total `e∑_i‖x_i‖₁²`:
`𝔇S_j ≤ −(j + 1/2)S_j + (j + 1/2)e∑‖x_i‖₁² + C_jN_{≤j} + C(N_{≤j} + S_j)/√u` and
`σ(S_j) ≤ CS_{≤j}/√u`, `j ≥ 0`. `C_j` depends on `K_V`, `K_J`, `j` only, and no constant depends on
the number of columns or on `e`. -/
theorem sumS_rate (KV KJ : ℝ) (j ν : ℕ) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (e : ℝ),
      0 < e →
      genAt H0 E γ (fun d' => sumSe e d' φ j X) Z s ≤
          -((j : ℝ) + 1 / 2) * sumSe e d φ j X + ((j : ℝ) + 1 / 2) * (e * firstSq X) +
            C1 * (∑ a ∈ Finset.range (j + 1), sumN d φ a X) +
            C * √γ * ((∑ a ∈ Finset.range (j + 1), sumN d φ a X) + sumSe e d φ j X) ∧
        √(bracketAt H0 E γ (fun d' => sumSe e d' φ j X) Z s) ≤
          C * √γ * ∑ a ∈ Finset.range (j + 1), sumS d φ a X := by
  obtain ⟨C1, hC1, H⟩ := root_rate KV KJ j ν hν
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 hk => ?_⟩
  obtain ⟨C, hC, H⟩ := H gp sc δ Amin hsc hq0 hq1 hk
  refine ⟨C, hC, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ ι _ X e he
  have hγ := hN.width.1
  have one : ∀ i, SmoothAt H0 E γ (fun d' => √(outF d' φ j false (colC X i) +
        (e * (∑ y, |X y i|) ^ 2) ^ 2)) Z s ∧
      genAt H0 E γ (fun d' => √(outF d' φ j false (colC X i) +
        (e * (∑ y, |X y i|) ^ 2) ^ 2)) Z s ≤
          -((j : ℝ) + 1 / 2) * √(outF d φ j false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2) +
          ((j : ℝ) + 1 / 2) * (e * (∑ y, |X y i|) ^ 2) +
            C1 * (∑ a ∈ Finset.range (j + 1), outN d φ a false (colC X i)) +
            C * √γ * ((∑ a ∈ Finset.range (j + 1), outN d φ a false (colC X i)) +
              √(outF d φ j false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2)) ∧
        √(bracketAt H0 E γ (fun d' => √(outF d' φ j false (colC X i) +
          (e * (∑ y, |X y i|) ^ 2) ^ 2)) Z s) ≤
          C * √γ * ∑ a ∈ Finset.range (j + 1), √(outF d φ a false (colC X i)) := by
    intro i
    rcases family_col_cases X i with ⟨h1, h2⟩ | h1
    · simp only [h1, h2, (family_out_zero _ φ _ false).1, (family_out_zero _ φ _ false).2]
      obtain ⟨c1, c2, c3⟩ := family_const H0 E γ (√(0 + (e * 0 ^ 2) ^ 2)) Z s
      refine ⟨c1, ?_, ?_⟩
      · rw [c2]
        simp
      · rw [c3]
        simp
    · have he' : 0 < e * (∑ y, |X y i|) ^ 2 := by positivity
      exact ⟨(gen_root hγ
          (out_smooth hN.sym hγ hN.dom φ j false false 0 (colC X i) 1 1).2.1
          (fun d => family_outF_nonneg d φ j false _) he').1,
        H l H0 E γ s Z G hN d hd φ hφ (colC X i) _ he'⟩
  obtain ⟨-, h2, h3⟩ := gen_sum hγ _ fun i => (one i).1
  simp only [sumN, sumS, sumSe, firstSq]
  constructor
  · rw [h2, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (one i).2.1
  · refine h3.trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (one i).2.2

end AndersonEdge
