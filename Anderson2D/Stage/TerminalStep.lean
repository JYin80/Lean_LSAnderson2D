module

public import Anderson2D.Stage.TerminalCells
public import Anderson2D.Stage.Scalar

/-!
# The last grid step and the last join of the terminal mixed bounds

The transfer of the weighted mixed bounds of (14.3) [wa:spatial] and (14.4) [wa:terminal] from one
state to the next one (§14.9, end): the comparison of the masses, the rectangles that are
admissible only at the later state, and one grid step of the base flow, whose change of the
resolvent is a conjugated Neumann series.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Rectangles that are admissible at the later state -/

/-- A mixed bound on two sets gives one on every subset of their union. -/
theorem terminalStep_cover {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {M : Matrix (Site l) (Site l) ℂ}
    {I I₁ I₂ : Finset (Site l)} {t₁ t₂ : ℝ} (hI : I ⊆ I₁ ∪ I₂) (h₁ : MixLe c (M * restr I₁) t₁)
    (h₂ : MixLe c (M * restr I₂) t₂) : MixLe c (M * restr I) (t₁ + t₂) := by
  have e : M * restr I = M * restr I₁ * diagonal (fun x => if x ∈ I then (1 : ℂ) else 0) +
      M * restr I₂ * diagonal (fun x => if x ∈ I ∧ x ∉ I₁ then (1 : ℂ) else 0) := by
    simp only [restr, Matrix.mul_assoc, diagonal_mul_diagonal, ← Matrix.mul_add, diagonal_add]
    congr 2
    funext x
    by_cases hx : x ∈ I
    · have h := Finset.mem_union.1 (hI hx)
      by_cases hx1 : x ∈ I₁
      · simp [hx, hx1]
      · simp [hx, hx1, h.resolve_left hx1]
    · simp [hx]
  rw [e]
  have h3 := terminalCells_mix_right hc zero_le_one
    (fun x => if x ∈ I then (1 : ℂ) else 0) (fun a => by split_ifs <;> simp) h₁
  have h4 := terminalCells_mix_right hc zero_le_one
    (fun x => if x ∈ I ∧ x ∉ I₁ then (1 : ℂ) else 0) (fun a => by split_ifs <;> simp) h₂
  rw [one_mul] at h3 h4
  exact terminalCells_mix_add hc h3 h4

omit [NeZero l] in
/-- A rectangle is the union of two along the first axis. -/
private theorem ts_split_fst (x₀ : Site l) (a₁ a₂ b : ℕ) :
    rect x₀ (a₁ + a₂) b ⊆ rect x₀ a₁ b ∪ rect (x₀ + ((a₁ : ZMod l), 0)) a₂ b := by
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
  rcases lt_or_ge i a₁ with h | h
  · exact Finset.mem_union_left _ (terminalCells_mem_rect.2 ⟨i, h, j, hj, rfl⟩)
  · refine Finset.mem_union_right _ (terminalCells_mem_rect.2 ⟨i - a₁, by omega, j, hj, ?_⟩)
    rw [add_assoc]
    congr 1
    ext <;> simp [Nat.cast_sub h]

omit [NeZero l] in
/-- A rectangle is the union of two along the second axis. -/
private theorem ts_split_snd (x₀ : Site l) (a b₁ b₂ : ℕ) :
    rect x₀ a (b₁ + b₂) ⊆ rect x₀ a b₁ ∪ rect (x₀ + (0, (b₁ : ZMod l))) a b₂ := by
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
  rcases lt_or_ge j b₁ with h | h
  · exact Finset.mem_union_left _ (terminalCells_mem_rect.2 ⟨i, hi, j, h, rfl⟩)
  · refine Finset.mem_union_right _ (terminalCells_mem_rect.2 ⟨i, hi, j - b₁, by omega, ?_⟩)
    rw [add_assoc]
    congr 1
    ext <;> simp [Nat.cast_sub h]

omit [NeZero l] in
/-- The first piece along the first axis lies in the rectangle. -/
private theorem ts_sub_fst (x₀ : Site l) (a₁ a₂ b : ℕ) :
    rect x₀ a₁ b ⊆ rect x₀ (a₁ + a₂) b ∧ rect (x₀ + ((a₁ : ZMod l), 0)) a₂ b ⊆
      rect x₀ (a₁ + a₂) b := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
    exact terminalCells_mem_rect.2 ⟨i, by omega, j, hj, rfl⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
    refine terminalCells_mem_rect.2 ⟨a₁ + i, by omega, j, hj, ?_⟩
    rw [add_assoc]
    congr 1
    ext <;> simp

omit [NeZero l] in
/-- The pieces along the second axis lie in the rectangle. -/
private theorem ts_sub_snd (x₀ : Site l) (a b₁ b₂ : ℕ) :
    rect x₀ a b₁ ⊆ rect x₀ a (b₁ + b₂) ∧ rect (x₀ + (0, (b₁ : ZMod l))) a b₂ ⊆
      rect x₀ a (b₁ + b₂) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
    exact terminalCells_mem_rect.2 ⟨i, hi, j, by omega, rfl⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
    refine terminalCells_mem_rect.2 ⟨i, hi, b₁ + j, by omega, ?_⟩
    rw [add_assoc]
    congr 1
    ext <;> simp

/-- A side at most `(3/2)ℓ` is the sum of two sides at most `ℓ`, for `ℓ ≥ 1`. -/
private theorem ts_side {ell : ℝ} (hell : 1 ≤ ell) (a : ℕ) (ha : (a : ℝ) ≤ 3 / 2 * ell) :
    ∃ a₁ a₂ : ℕ, a = a₁ + a₂ ∧ (a₁ : ℝ) ≤ ell ∧ (a₂ : ℝ) ≤ ell := by
  set L := ⌊ell⌋₊ with hL
  have hL1 : (L : ℝ) ≤ ell := Nat.floor_le (by linarith)
  have hL2 := Nat.lt_floor_add_one ell
  have hL3 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.le_floor (by exact_mod_cast hell)
  rcases le_or_gt a L with h | h
  · exact ⟨a, 0, by simp, le_trans (by exact_mod_cast h) hL1, by simpa using by linarith⟩
  · refine ⟨L, a - L, by omega, hL1, ?_⟩
    rw [Nat.cast_sub h.le]
    linarith

/-- The weighted mixed bound for the rectangles of the later state: if it holds at `d` for the
sides at most `ℓ`, then it holds with `4S` and the smaller distances of `d'` (`h' ≤ h`) for the
sides at most `(3/2)ℓ`. -/
theorem terminalStep_enlarge {d d' : RespData l} (hc : ∀ x, 0 < d.mass x)
    (hh1 : 1 ≤ 1 / Real.sqrt d.h) (hh' : d'.h ≤ d.h) (W : ℝ → ℝ) (hW0 : ∀ r, 0 ≤ r → 0 ≤ W r)
    (hWm : ∀ r s, 0 ≤ r → r ≤ s → W r ≤ W s) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => ((W (rhoSet d x (rect x₀ a b)) : ℝ) : ℂ)) * d.C *
        restr (rect x₀ a b)) S)
    (x₀ : Site l) (a b : ℕ) (ha : (a : ℝ) ≤ 3 / 2 * (1 / Real.sqrt d.h))
    (hb : (b : ℝ) ≤ 3 / 2 * (1 / Real.sqrt d.h)) :
    MixLe d.mass (diagonal (fun x => ((W (rhoSet d' x (rect x₀ a b)) : ℝ) : ℂ)) * d.C *
      restr (rect x₀ a b)) (4 * S) := by
  set I := rect x₀ a b with hI
  -- one piece
  have hpiece : ∀ (y₀ : Site l) (a' b' : ℕ), (a' : ℝ) ≤ 1 / Real.sqrt d.h →
      (b' : ℝ) ≤ 1 / Real.sqrt d.h → rect y₀ a' b' ⊆ I →
      MixLe d.mass (diagonal (fun x => ((W (rhoSet d' x I) : ℝ) : ℂ)) * d.C *
        restr (rect y₀ a' b')) S := by
    intro y₀ a' b' ha' hb' hsub
    rcases (rect y₀ a' b').eq_empty_or_nonempty with he | hne
    · have : restr (rect y₀ a' b') = 0 := by simp [restr, he]
      rw [this, Matrix.mul_zero]
      exact terminalCells_mix_zero hc hS
    · have h1 := terminalCells_mix_dom hc (K := 1) zero_le_one
        (M := diagonal (fun x => ((W (rhoSet d' x I) : ℝ) : ℂ)) * d.C * restr (rect y₀ a' b'))
        (fun f x => ?_) (h y₀ a' b' ha' hb')
      · rwa [one_mul] at h1
      · rw [terminalCells_apply, terminalCells_apply, norm_mul, norm_mul, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hW0 _ (terminalCells_rhoSet_nonneg _ _ _)),
          abs_of_nonneg (hW0 _ (terminalCells_rhoSet_nonneg _ _ _))]
        refine mul_le_mul_of_nonneg_right (hWm _ _ (terminalCells_rhoSet_nonneg _ _ _) ?_)
          (norm_nonneg _)
        obtain ⟨z, hz, hz2⟩ := terminalCells_rhoSet_att d x hne
        rw [hz2]
        refine (terminalCells_rhoSet_le d' x (hsub hz)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh') (Nat.cast_nonneg _)
  obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := ts_side hh1 a ha
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := ts_side hh1 b hb
  have hfst := ts_sub_fst x₀ a₁ a₂ (b₁ + b₂)
  have hs1 := ts_sub_snd x₀ a₁ b₁ b₂
  have hs2 := ts_sub_snd (x₀ + ((a₁ : ZMod l), 0)) a₂ b₁ b₂
  have h1 := terminalStep_cover hc (ts_split_snd x₀ a₁ b₁ b₂)
    (hpiece _ _ _ ha₁ hb₁ (hs1.1.trans hfst.1)) (hpiece _ _ _ ha₁ hb₂ (hs1.2.trans hfst.1))
  have h2 := terminalStep_cover hc (ts_split_snd (x₀ + ((a₁ : ZMod l), 0)) a₂ b₁ b₂)
    (hpiece _ _ _ ha₂ hb₁ (hs2.1.trans hfst.2)) (hpiece _ _ _ ha₂ hb₂ (hs2.2.trans hfst.2))
  have h3 := terminalStep_cover hc (ts_split_fst x₀ a₁ a₂ (b₁ + b₂)) h1 h2
  exact terminalCells_mix_mono hc h3 (le_of_eq (by ring))

/-! ### The change of the masses and of the normalization -/

/-- A mixed bound for the masses `c` gives one for the masses `c'` with `c ≤ 4c'`, at the
cost of a factor `2`. -/
theorem terminalStep_measure {c c' : Site l → ℝ} (hc : ∀ x, 0 < c x) (hc' : ∀ x, 0 < c' x)
    (h1 : ∀ x, c x ≤ 4 * c' x) {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) :
    MixLe c' M (2 * t) := by
  intro f
  have ht := terminalCells_mix_nonneg hc h
  have hF := Unif.dynGenF_wNorm43_nonneg c hc f
  have hF' := Unif.dynGenF_wNorm43_nonneg c' hc' f
  have e1 : wNorm 4 c' (M *ᵥ f) ^ 4 ≤ 4 * wNorm 4 c (M *ᵥ f) ^ 4 := by
    rw [Unif.dynGenF_wNorm4_pow c' hc', Unif.dynGenF_wNorm4_pow c hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := hc a
    have := hc' a
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hc' a) (hc a)]
    linarith [h1 a]
  have e2 : wNorm (4 / 3) c f ^ 4 ≤ 4 * wNorm (4 / 3) c' f ^ 4 := by
    rw [Unif.dynGenF_wNorm43_pow c hc, Unif.dynGenF_wNorm43_pow c' hc']
    have h3 : ∑ a, c a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) ≤
        4 ^ (1 / 3 : ℝ) * ∑ a, c' a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (hc' a).le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hc a).le (h1 a) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h4 : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
    refine (pow_le_pow_left₀ h4 h3 3).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (4 ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  calc wNorm 4 c' (M *ᵥ f) ^ 4 ≤ 4 * wNorm 4 c (M *ᵥ f) ^ 4 := e1
    _ ≤ 4 * (t * wNorm (4 / 3) c f) ^ 4 := by
        have := pow_le_pow_left₀ (Unif.dynGenF_wNorm4_nonneg c hc _) (h f) 4
        linarith
    _ = 4 * t ^ 4 * wNorm (4 / 3) c f ^ 4 := by ring
    _ ≤ 4 * t ^ 4 * (4 * wNorm (4 / 3) c' f ^ 4) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = (2 * t * wNorm (4 / 3) c' f) ^ 4 := by ring

/-- The transfer of a weighted mixed bound from the state `d` to the state `d'`: here
`C' = D_τ X D_τ`, `D_τ = diag(τ)`, with `0 ≤ τ ≤ 2`, the masses satisfy `c ≤ 4c'`, and `X − C` is
small in the weighted mixed norm. -/
theorem terminalStep_transfer {d d' : RespData l} (hc : ∀ x, 0 < d.mass x)
    (hc' : ∀ x, 0 < d'.mass x) (h1 : ∀ x, d.mass x ≤ 4 * d'.mass x)
    {X : Matrix (Site l) (Site l) ℂ} (τ : Site l → ℝ)
    (hτ0 : ∀ x, 0 ≤ τ x) (hτ : ∀ x, τ x ≤ 2)
    (hC : d'.C = diagonal (fun x => ((τ x : ℝ) : ℂ)) * X * diagonal (fun x => ((τ x : ℝ) : ℂ)))
    (w : Site l → ℂ) (I : Finset (Site l)) {S t : ℝ}
    (hb : MixLe d.mass (diagonal w * d.C * restr I) S)
    (hd : MixLe d.mass (diagonal w * (X - d.C) * restr I) t) :
    MixLe d'.mass (diagonal w * d'.C * restr I) (8 * (S + t)) := by
  have h3 := terminalCells_mix_add hc hb hd
  have e : diagonal w * d.C * restr I + diagonal w * (X - d.C) * restr I =
      diagonal w * X * restr I := by
    rw [Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
  rw [e] at h3
  have hn : ∀ x, ‖((τ x : ℝ) : ℂ)‖ ≤ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hτ0 x)]
    exact hτ x
  have h4 := terminalCells_mix_right hc zero_le_two (fun x => ((τ x : ℝ) : ℂ)) hn h3
  have h5 := terminalCells_mix_dom hc (K := 2) zero_le_two
    (M := diagonal w * d'.C * restr I) (fun f x => ?_) h4
  · exact terminalCells_mix_mono hc' (terminalStep_measure hc hc' h1 h5) (le_of_eq (by ring))
  · have e2 : diagonal w * d'.C * restr I = diagonal (fun x => ((τ x : ℝ) : ℂ)) *
        (diagonal w * X * restr I * diagonal (fun x => ((τ x : ℝ) : ℂ))) := by
      have c1 : diagonal w * diagonal (fun x => ((τ x : ℝ) : ℂ)) =
          diagonal (fun x => ((τ x : ℝ) : ℂ)) * diagonal w := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext x
        exact mul_comm _ _
      have c2 : diagonal (fun x => ((τ x : ℝ) : ℂ)) * restr I =
          restr I * diagonal (fun x => ((τ x : ℝ) : ℂ)) := by
        rw [restr, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext x
        exact mul_comm _ _
      rw [hC]
      calc diagonal w * (diagonal (fun x => ((τ x : ℝ) : ℂ)) * X *
            diagonal (fun x => ((τ x : ℝ) : ℂ))) * restr I =
          (diagonal w * diagonal (fun x => ((τ x : ℝ) : ℂ))) * X *
            (diagonal (fun x => ((τ x : ℝ) : ℂ)) * restr I) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [c1, c2]; simp only [Matrix.mul_assoc]
    rw [e2, ← mulVec_mulVec, mulVec_diagonal, norm_mul]
    exact mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _)

/-! ### The conjugated Neumann series of one step -/

section Neumann

open scoped Matrix.Norms.L2Operator

/-- One step of the resolvent in a conjugation: if `X = C − C[e]X`, `‖[w]C[w]⁻¹‖ ≤ K` and
`|e| ≤ ε` with `Kε ≤ 1/2`, then `‖[w](X − C)[w]⁻¹‖ ≤ 2K²ε`. -/
theorem terminalStep_resolvent {C X : Matrix (Site l) (Site l) ℂ} (e : Site l → ℂ)
    (w : Site l → ℝ) (hw : ∀ x, 0 < w x) (hX : X = C - C * diagonal e * X) {K ε : ℝ} (hK : 0 ≤ K)
    (hC : OpNormLe (diagonal (fun x => ((w x : ℝ) : ℂ)) * C *
      diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ))) K)
    (he : ∀ x, ‖e x‖ ≤ ε) (hKε : K * ε ≤ 1 / 2) :
    OpNormLe (diagonal (fun x => ((w x : ℝ) : ℂ)) * (X - C) *
      diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ))) (2 * K ^ 2 * ε) := by
  set P : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((w x : ℝ) : ℂ)) with hP
  set P' : Matrix (Site l) (Site l) ℂ := diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ)) with hP'
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0)
  have hPP : P' * P = 1 := by
    rw [hP, hP', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hw x).ne', Complex.ofReal_one]
  have hcomm : diagonal e * P' = P' * diagonal e := by
    rw [hP', diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    exact mul_comm _ _
  set A := P * C * P' with hA
  set U := P * X * P' with hU
  have hUA : P * (X - C) * P' = -(A * diagonal e * U) := by
    have h1 : X - C = -(C * diagonal e * X) := by
      nth_rewrite 1 [hX]
      abel
    rw [h1, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    calc P * (C * diagonal e * X) * P' = P * C * diagonal e * 1 * X * P' := by
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = P * C * diagonal e * (P' * P) * X * P' := by rw [hPP]
      _ = P * C * (diagonal e * P') * P * X * P' := by simp only [Matrix.mul_assoc]
      _ = A * diagonal e * U := by rw [hcomm]; simp only [hA, hU, Matrix.mul_assoc]
  have hAK : ‖A‖ ≤ K := (lateSmoothSteps_opNormLe_iff hK).1 hC
  have heε : ‖(diagonal e : Matrix (Site l) (Site l) ℂ)‖ ≤ ε := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hε).2 he
  have h3 : ‖A * diagonal e * U‖ ≤ K * ε * ‖U‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul hAK heε (norm_nonneg _) hK)
  have h4 : U - A = P * (X - C) * P' := by
    rw [hU, hA, Matrix.mul_sub, Matrix.sub_mul]
  have h5 : ‖U‖ ≤ 2 * K := by
    have h6 : U = A + -(A * diagonal e * U) := by rw [← hUA, ← h4]; abel
    have h7 : ‖U‖ ≤ ‖A‖ + ‖A * diagonal e * U‖ := by
      calc ‖U‖ = ‖A + -(A * diagonal e * U)‖ := by rw [← h6]
        _ ≤ ‖A‖ + ‖-(A * diagonal e * U)‖ := norm_add_le _ _
        _ = ‖A‖ + ‖A * diagonal e * U‖ := by rw [norm_neg]
    have h8 : K * ε * ‖U‖ ≤ 1 / 2 * ‖U‖ := mul_le_mul_of_nonneg_right hKε (norm_nonneg _)
    linarith
  rw [lateSmoothSteps_opNormLe_iff (by positivity), hUA, norm_neg]
  calc ‖A * diagonal e * U‖ ≤ K * ε * ‖U‖ := h3
    _ ≤ K * ε * (2 * K) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 * K ^ 2 * ε := by ring

end Neumann

/-- From a conjugated operator bound to a weighted mixed bound: `‖[w]N[w]⁻¹‖ ≤ η`, a weight
`w_I ≤ w` with `w ≤ B` on `I`, and `c⁻¹ ≤ q²` give `‖[w_I]N1_I‖_mix ≤ ηBq`. -/
theorem terminalStep_mix {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {N : Matrix (Site l) (Site l) ℂ}
    (w wI : Site l → ℝ) (hw : ∀ x, 0 < w x) (hwI0 : ∀ x, 0 ≤ wI x) (hwI : ∀ x, wI x ≤ w x)
    (I : Finset (Site l)) {η B q : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) (hq : 0 < q)
    (hwB : ∀ x ∈ I, w x ≤ B) (hcq : ∀ x, (c x)⁻¹ ≤ q ^ 2)
    (hN : OpNormLe (diagonal (fun x => ((w x : ℝ) : ℂ)) * N *
      diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ))) η) :
    MixLe c (diagonal (fun x => ((wI x : ℝ) : ℂ)) * N * restr I) (η * B * q) := by
  have key : ∀ g : Site l → ℂ, wNorm 4 c g ^ 2 ≤ q * ∑ x, ‖g x‖ ^ 2 := by
    intro g
    have h0 : 0 ≤ ∑ x, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc (wNorm 4 c g ^ 2) ^ 2 = wNorm 4 c g ^ 4 := by ring
      _ = ∑ a, (c a)⁻¹ * ‖g a‖ ^ 4 := Unif.dynGenF_wNorm4_pow c hc g
      _ ≤ ∑ a, q ^ 2 * (‖g a‖ ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hcq a) (by positivity)
      _ = q ^ 2 * ∑ a, (‖g a‖ ^ 2) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ q ^ 2 * (∑ a, ‖g a‖ ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _
      _ = (q * ∑ a, ‖g a‖ ^ 2) ^ 2 := by ring
  intro f
  set F := wNorm (4 / 3) c f with hF
  have hF0 : 0 ≤ F := Unif.dynGenF_wNorm43_nonneg c hc f
  set Φ := ∑ x, ‖f x‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the input
  have hin : Φ ≤ q * F ^ 2 := by
    have h1 : Φ ≤ F * wNorm 4 c f := by
      have := Unif.dynGenF_holder c hc f f
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) this
      ring
    have h2 := key f
    have h4 : Φ ^ 2 ≤ F ^ 2 * (q * Φ) := by
      calc Φ ^ 2 ≤ (F * wNorm 4 c f) ^ 2 := pow_le_pow_left₀ hΦ0 h1 2
        _ = F ^ 2 * wNorm 4 c f ^ 2 := by ring
        _ ≤ F ^ 2 * (q * Φ) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    rcases hΦ0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      calc Φ * Φ = Φ ^ 2 := by ring
        _ ≤ F ^ 2 * (q * Φ) := h4
        _ = q * F ^ 2 * Φ := by ring
  -- the operator
  set g : Site l → ℂ := fun x => ((w x : ℝ) : ℂ) * (if x ∈ I then f x else 0) with hg
  have hg2 : ∑ x, ‖g x‖ ^ 2 ≤ B ^ 2 * Φ := by
    rw [hΦ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hg]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw x)]
    split_ifs with hx
    · exact mul_le_mul_of_nonneg_right (hwB x hx) (norm_nonneg _)
    · simpa using mul_nonneg hB (norm_nonneg _)
  have hval : ∀ x, ‖((diagonal (fun x => ((wI x : ℝ) : ℂ)) * N * restr I) *ᵥ f) x‖ ≤
      ‖((diagonal (fun x => ((w x : ℝ) : ℂ)) * N *
        diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ))) *ᵥ g) x‖ := by
    intro x
    have e1 : (diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ)) *ᵥ g) = restr I *ᵥ f := by
      funext z
      rw [mulVec_diagonal, restr, mulVec_diagonal, hg]
      dsimp only
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hw z).ne', Complex.ofReal_one,
        one_mul]
      split_ifs <;> simp
    have e2 : ((diagonal (fun x => ((w x : ℝ) : ℂ)) * N *
        diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ))) *ᵥ g) x =
        ((w x : ℝ) : ℂ) * ((N * restr I) *ᵥ f) x := by
      rw [← mulVec_mulVec, e1, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, mulVec_diagonal]
    rw [terminalCells_apply, e2, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hwI0 x),
      abs_of_pos (hw x)]
    exact mul_le_mul_of_nonneg_right (hwI x) (norm_nonneg _)
  have hout : ∑ x, ‖((diagonal (fun x => ((wI x : ℝ) : ℂ)) * N * restr I) *ᵥ f) x‖ ^ 2 ≤
      η ^ 2 * (B ^ 2 * Φ) :=
    (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hval x) 2).trans
      ((hN g).trans (mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)))
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  calc _ ≤ q * ∑ x, ‖((diagonal (fun x => ((wI x : ℝ) : ℂ)) * N * restr I) *ᵥ f) x‖ ^ 2 := key _
    _ ≤ q * (η ^ 2 * (B ^ 2 * (q * F ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (hout.trans ?_) hq.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin (sq_nonneg _))
          (sq_nonneg _)
    _ = (η * B * q * F) ^ 2 := by ring

/-! ### One step of the base flow -/

/-- The normalized resolvents of two positive solutions of the base flow with the same base matrix
`H₀` (one grid step): with `τ = √(β'y'/(βy))` and `C' = D_τ X D_τ`, `D_τ = diag(τ)`,
`X = C − C[e]X` for `e = (Z' − Z − β̂'ν' + β̂ν)/(β̂ Im ν)`, `β̂ = γe^{−s}`. -/
theorem terminalStep_base {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y s s' : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) {Z Z' : Site l → ℝ} {ν ν' : Site l → ℂ}
    (hu : IsUnit (fieldPencil (respHam' H0 Z) E (remVar γ s) ν).det)
    (hu' : IsUnit (fieldPencil (respHam' H0 Z') E (remVar γ s') ν').det)
    (hy : ∀ x, 0 < (ν x).im) (hy' : ∀ x, 0 < (ν' x).im) :
    let d := baseData H0 E γ Y (Z, s) ν
    let d' := baseData H0 E γ Y (Z', s') ν'
    let τ : Site l → ℝ := fun x => Real.sqrt (d'.β * d'.y x) / Real.sqrt (d.β * d.y x)
    let e : Site l → ℂ := fun x => ((((Z' x - Z x : ℝ) : ℂ) - (remVar γ s' : ℂ) * ν' x) +
      (remVar γ s : ℂ) * ν x) / ((remVar γ s * (ν x).im : ℝ) : ℂ)
    ∃ X : Matrix (Site l) (Site l) ℂ, X = d.C - d.C * diagonal e * X ∧
      d'.C = diagonal (fun x => ((τ x : ℝ) : ℂ)) * X * diagonal (fun x => ((τ x : ℝ) : ℂ)) := by
  intro d d' τ e
  have hb : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hb' : 0 < remVar γ s' := mul_pos hγ (Real.exp_pos _)
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hβ : d.β = Y ^ 2 * remVar γ s := rfl
  have hβ' : d'.β = Y ^ 2 * remVar γ s' := rfl
  have hdy : ∀ x, d.y x = (ν x).im / Y := fun x => Complex.div_ofReal_im _ _
  have hdy' : ∀ x, d'.y x = (ν' x).im / Y := fun x => Complex.div_ofReal_im _ _
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hβ0' : 0 < d'.β := by rw [hβ']; positivity
  have hy0 : ∀ x, 0 < d.y x := fun x => by rw [hdy]; exact div_pos (hy x) hY
  have hy0' : ∀ x, 0 < d'.y x := fun x => by rw [hdy']; exact div_pos (hy' x) hY
  set r : Site l → ℝ := fun x => Real.sqrt (d.β * d.y x) with hr
  set r' : Site l → ℝ := fun x => Real.sqrt (d'.β * d'.y x) with hr'
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (mul_pos hβ0 (hy0 x))
  have hCform : ∀ (c : RespData l), 0 < c.β → c.C =
      diagonal (fun x => ((Real.sqrt (c.β * c.y x) : ℝ) : ℂ)) * c.G *
        diagonal (fun x => ((Real.sqrt (c.β * c.y x) : ℝ) : ℂ)) := by
    intro c hc
    ext a b
    rw [mul_diagonal, diagonal_mul]
    simp only [RespData.C, of_apply]
    rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
    have : (c.β : ℂ) = ((Real.sqrt c.β : ℝ) : ℂ) * ((Real.sqrt c.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    rw [this]
    push_cast
    ring
  set R : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((r x : ℝ) : ℂ)) with hR
  have hC : d.C = R * d.G * R := hCform d hβ0
  have hC' := hCform d' hβ0'
  set δ : Site l → ℂ := fun x => (((Z' x - Z x : ℝ) : ℂ) - (remVar γ s' : ℂ) * ν' x) +
      (remVar γ s : ℂ) * ν x with hδ
  set M := fieldPencil (respHam' H0 Z) E (remVar γ s) ν with hM
  set M' := fieldPencil (respHam' H0 Z') E (remVar γ s') ν' with hM'
  have hMM : M' = M + diagonal δ := by
    rw [hM, hM']
    ext a b
    simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, smul_eq_mul, hδ]
    split_ifs <;> push_cast <;> ring
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • M⁻¹ := rfl
  have hG' : d'.G = ((Y⁻¹ : ℝ) : ℂ) • M'⁻¹ := rfl
  have hres : d'.G = d.G - d.G * ((Y : ℂ) • diagonal δ) * d'.G := by
    have h1 : M⁻¹ * diagonal δ * M'⁻¹ = M⁻¹ - M'⁻¹ := by
      have : diagonal δ = M' - M := by rw [hMM]; abel
      rw [this, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hu, Matrix.mul_assoc,
        mul_nonsing_inv _ hu', Matrix.mul_one, Matrix.one_mul]
    rw [hG, hG']
    simp only [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hYc, mul_one, smul_sub]
    abel
  refine ⟨R * d'.G * R, ?_, ?_⟩
  · have hRe : R * diagonal e * R = (Y : ℂ) • diagonal δ := by
      rw [hR, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_smul]
      congr 1
      funext x
      have h1 : ((r x : ℝ) : ℂ) * ((r x : ℝ) : ℂ) = ((Y * (remVar γ s * (ν x).im) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [hr]
        dsimp only
        rw [Real.mul_self_sqrt (mul_pos hβ0 (hy0 x)).le, hβ, hdy]
        field_simp
      have h2 : ((remVar γ s * (ν x).im : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_pos hb (hy x)).ne'
      change ((r x : ℝ) : ℂ) * (δ x / ((remVar γ s * (ν x).im : ℝ) : ℂ)) * ((r x : ℝ) : ℂ) =
        (Y : ℂ) * δ x
      calc _ = (((r x : ℝ) : ℂ) * ((r x : ℝ) : ℂ)) * δ x / ((remVar γ s * (ν x).im : ℝ) : ℂ) := by
            ring
        _ = _ := by
            rw [h1, Complex.ofReal_mul Y]
            field_simp
    nth_rewrite 1 [hres]
    rw [hC, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc R * (d.G * ((Y : ℂ) • diagonal δ) * d'.G) * R =
        R * (d.G * (R * diagonal e * R) * d'.G) * R := by rw [hRe]
      _ = R * d.G * R * diagonal e * (R * d'.G * R) := by simp only [Matrix.mul_assoc]
  · rw [hC']
    have hτ : diagonal (fun x => ((τ x : ℝ) : ℂ)) * R =
        diagonal (fun x => ((Real.sqrt (d'.β * d'.y x) : ℝ) : ℂ)) := by
      rw [hR, diagonal_mul_diagonal]
      congr 1
      funext x
      rw [← Complex.ofReal_mul]
      congr 1
      exact div_mul_cancel₀ _ (hr0 x).ne'
    have hτ' : R * diagonal (fun x => ((τ x : ℝ) : ℂ)) =
        diagonal (fun x => ((Real.sqrt (d'.β * d'.y x) : ℝ) : ℂ)) := by
      rw [← hτ, hR, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext x
      exact mul_comm _ _
    calc _ = (diagonal (fun x => ((τ x : ℝ) : ℂ)) * R) * d'.G *
          (R * diagonal (fun x => ((τ x : ℝ) : ℂ))) := by rw [hτ, hτ']
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The two terminal lines at the state `d'` from the bounds at the state `d` before it: the third
line of (14.3) [wa:spatial] at `R = 1` and the second line of (14.4) [wa:terminal] for `v' ≤ M_o`.
The state `d'` is one grid step or one join after `d`, with
`C' = D_τ X D_τ`, `D_τ = diag(τ)`, and `X − C` small in the exponentially weighted mixed norm. -/
theorem terminalStep_finish {d d' : RespData l} (hc : ∀ x, 0 < d.mass x)
    (hc' : ∀ x, 0 < d'.mass x) (h1 : ∀ x, d.mass x ≤ 4 * d'.mass x)
    {X : Matrix (Site l) (Site l) ℂ} (τ : Site l → ℝ) (hτ0 : ∀ x, 0 ≤ τ x) (hτ : ∀ x, τ x ≤ 2)
    (hC : d'.C = diagonal (fun x => ((τ x : ℝ) : ℂ)) * X * diagonal (fun x => ((τ x : ℝ) : ℂ)))
    (hh1 : 1 ≤ 1 / Real.sqrt d.h) (hh' : d'.h ≤ d.h)
    (hell : 1 / Real.sqrt d'.h ≤ 3 / 2 * (1 / Real.sqrt d.h))
    {aS bS SE t Cp : ℝ} {Mo : ℕ} {SP : ℕ → ℝ} (haS : 0 ≤ aS) (hbS : 0 < bS) (hSE : 0 ≤ SE)
    (hE : ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => ((Real.exp (aS * rhoSet d x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        d.C * restr (rect x₀ a b)) SE)
    (hP : ∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h →
      (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => (((1 + rhoSet d x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        d.C * restr (rect x₀ a b)) (SP v))
    (hM : ∀ v ≤ Mo, MixLe d.mass d.C (SP v)) (hdiff : MixLe d.mass (X - d.C) 1)
    (hdiffE : ∀ (x₀ : Site l) (a b : ℕ), (rect x₀ a b).Nonempty →
      (a : ℝ) ≤ 3 / 2 * (1 / Real.sqrt d.h) → (b : ℝ) ≤ 3 / 2 * (1 / Real.sqrt d.h) →
      MixLe d.mass (diagonal (fun x => ((Real.exp (aS * rhoSet d' x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        (X - d.C) * restr (rect x₀ a b)) t)
    (hCp0 : 0 ≤ Cp) (hCp : ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (aS * r ^ bS))
    (ht : t ≤ 1) (hCt : Cp * t ≤ 1) :
    SpatialEnd d' aS bS 1 (8 * (4 * SE + 1)) ∧
      ∀ v ≤ Mo, TerminalEnd d' v (8 * (4 * SP v + 1)) := by
  have hSP : ∀ v ≤ Mo, 0 ≤ SP v := fun v hv => terminalCells_mix_nonneg hc (hM v hv)
  refine ⟨fun x₀ a b ha hb => ?_, fun v hv => ⟨?_, fun x₀ a b ha hb => ?_⟩⟩
  · simp only [div_one]
    rcases (rect x₀ a b).eq_empty_or_nonempty with he | hne
    · have : restr (rect x₀ a b) = 0 := by simp [restr, he]
      rw [this, Matrix.mul_zero]
      exact terminalCells_mix_zero hc' (by positivity)
    have h2 := terminalStep_enlarge hc hh1 hh' (fun r => Real.exp (aS * r ^ bS))
      (fun r _ => (Real.exp_pos _).le) (fun r s hr hrs => Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hrs hbS.le) haS)) hSE hE x₀ a b
      (ha.trans hell) (hb.trans hell)
    exact terminalStep_transfer hc hc' h1 τ hτ0 hτ hC _ _ h2
      (terminalCells_mix_mono hc (hdiffE x₀ a b hne (ha.trans hell) (hb.trans hell)) ht)
  · have h2 : MixLe d.mass (diagonal (fun _ => (1 : ℂ)) * d.C * restr Finset.univ) (4 * SP v) := by
      refine terminalCells_mix_mono hc (s := SP v) ?_ (by linarith [hSP v hv])
      simpa [restr] using hM v hv
    have h3 : MixLe d.mass (diagonal (fun _ => (1 : ℂ)) * (X - d.C) * restr Finset.univ) 1 := by
      simpa [restr] using hdiff
    have h4 := terminalStep_transfer hc hc' h1 τ hτ0 hτ hC _ _ h2 h3
    simpa [restr] using h4
  · rcases (rect x₀ a b).eq_empty_or_nonempty with he | hne
    · have : restr (rect x₀ a b) = 0 := by simp [restr, he]
      rw [this, Matrix.mul_zero]
      exact terminalCells_mix_zero hc' (by have := hSP v hv; positivity)
    have h2 := terminalStep_enlarge hc hh1 hh' (fun r => (1 + r) ^ v)
      (fun r hr => by positivity) (fun r s hr hrs => by gcongr) (hSP v hv) (hP v hv) x₀ a b
      (ha.trans hell) (hb.trans hell)
    refine terminalStep_transfer hc hc' h1 τ hτ0 hτ hC _ _ h2 ?_
    refine terminalCells_mix_mono hc (terminalCells_mix_dom hc hCp0 (fun f x => ?_)
      (hdiffE x₀ a b hne (ha.trans hell) (hb.trans hell))) hCt
    have hr := terminalCells_rhoSet_nonneg d' x (rect x₀ a b)
    rw [terminalCells_apply, terminalCells_apply, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCp v hv _ hr) (norm_nonneg _)

/-- The polynomial weights are dominated by the exponential weight at any rate `a > 0`. -/
theorem terminalStep_polyExp {aS bS : ℝ} (haS : 0 < aS) (hbS : 0 < bS) (Mo : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (aS * r ^ bS) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((Mo : ℝ) / bS)
  have hN' : (Mo : ℝ) ≤ bS * N := by rwa [div_le_iff₀' hbS] at hN
  refine ⟨2 ^ Mo * (1 + Nat.factorial N / aS ^ N), by positivity, fun v hv r hr => ?_⟩
  have h1 : (1 + r) ^ v ≤ (1 + r) ^ Mo := pow_le_pow_right₀ (by linarith) hv
  have hE1 : 1 ≤ Real.exp (aS * r ^ bS) := Real.one_le_exp (by positivity)
  have hf : 0 ≤ (Nat.factorial N : ℝ) / aS ^ N := by positivity
  refine h1.trans ?_
  rcases le_or_gt r 1 with h2 | h2
  · calc (1 + r) ^ Mo ≤ 2 ^ Mo := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 2 ^ Mo * 1 * 1 := by ring
      _ ≤ 2 ^ Mo * (1 + Nat.factorial N / aS ^ N) * Real.exp (aS * r ^ bS) := by
          gcongr
          linarith
  · have hr0 : 0 < r := by linarith
    have h3 : r ^ Mo ≤ (r ^ bS) ^ N := by
      rw [← Real.rpow_natCast r Mo, ← Real.rpow_natCast (r ^ bS) N, ← Real.rpow_mul hr]
      exact Real.rpow_le_rpow_of_exponent_le h2.le hN'
    have h4 : (aS * r ^ bS) ^ N / Nat.factorial N ≤ Real.exp (aS * r ^ bS) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    calc (1 + r) ^ Mo ≤ (2 * r) ^ Mo := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 2 ^ Mo * r ^ Mo := mul_pow _ _ _
      _ ≤ 2 ^ Mo * (r ^ bS) ^ N := by gcongr
      _ = 2 ^ Mo * (Nat.factorial N / aS ^ N) * ((aS * r ^ bS) ^ N / Nat.factorial N) := by
          rw [mul_pow]
          field_simp
      _ ≤ 2 ^ Mo * (1 + Nat.factorial N / aS ^ N) * Real.exp (aS * r ^ bS) := by
          gcongr
          linarith

/-- The change of the normalized resolvent in one grid step, in the weighted mixed norms: from
`X = C − C[e]X`, the first line of (14.3) [wa:spatial] at the rate `a_*`, width one and the
distances to the sites, the contraction `‖C‖ ≤ 1` and `c⁻¹ ≤ q²`. -/
theorem terminalStep_diff {d d' : RespData l} (hc : ∀ x, 0 < d.mass x) (hh : 0 < d.h)
    (hh' : d'.h ≤ d.h) (hu : IsUnit d.C.det) (h1 : OpNormLe d.C 1)
    {X : Matrix (Site l) (Site l) ℂ} (e : Site l → ℂ) (hX : X = d.C - d.C * diagonal e * X)
    {aS bS K ε q : ℝ} (haS : 0 ≤ aS) (hbS : 0 < bS) (hb1 : bS ≤ 1) (hK : 1 ≤ K)
    (hS : SpatialFirst d distFam aS bS 1 K) (he : ∀ x, ‖e x‖ ≤ ε) (hKε : K * ε ≤ 1 / 2)
    (hq : 0 < q) (hcq : ∀ x, (d.mass x)⁻¹ ≤ q ^ 2) :
    MixLe d.mass (X - d.C) (2 * K ^ 2 * ε * Real.exp (2 * aS) * q) ∧
    ∀ (x₀ : Site l) (a b : ℕ), (rect x₀ a b).Nonempty →
      (a : ℝ) ≤ 3 / 2 * (1 / Real.sqrt d.h) → (b : ℝ) ≤ 3 / 2 * (1 / Real.sqrt d.h) →
      MixLe d.mass (diagonal (fun x => ((Real.exp (aS * rhoSet d' x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        (X - d.C) * restr (rect x₀ a b)) (2 * K ^ 2 * ε * Real.exp (2 * aS) * q) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0)
  have hE1 : 1 ≤ Real.exp (2 * aS) := Real.one_le_exp (by linarith)
  constructor
  · have h2 := terminalStep_resolvent (K := 1) e (fun _ => 1) (fun _ => one_pos) hX zero_le_one
      (by simpa using h1) he (by nlinarith)
    have h3 := terminalStep_mix hc (fun _ => 1) (fun _ => 1) (fun _ => one_pos)
      (fun _ => zero_le_one) (fun _ => le_rfl) Finset.univ (by positivity) zero_le_one hq
      (fun _ _ => le_rfl) hcq h2
    refine terminalCells_mix_mono hc (s := 2 * 1 ^ 2 * ε * 1 * q) ?_ ?_
    · simpa [restr] using h3
    · have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have : (1 : ℝ) ^ 2 ≤ K ^ 2 := by rwa [one_pow]
      gcongr
  · intro x₀ a b hne ha hb
    have hx₀ : x₀ ∈ rect x₀ a b := terminalCells_corner hne
    have h2 := hS.2 1 le_rfl (fun z => (torusDist x₀ z : ℝ)) ⟨x₀, rfl⟩ 1 (Or.inl rfl)
    have hP1 : passiveC d.C 1 = d.C := by
      unfold passiveC
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
      exact nonsing_inv_nonsing_inv _ hu
    rw [hP1, Complex.ofReal_one, one_smul] at h2
    set w : Site l → ℝ := fun x => Real.exp (aS * d.rho x₀ x ^ bS) with hw
    have hw0 : ∀ x, 0 < w x := fun x => Real.exp_pos _
    have e1 : expWeight d aS bS 1 1 (fun z => (torusDist x₀ z : ℝ)) =
        diagonal (fun x => ((w x : ℝ) : ℂ)) := by
      unfold expWeight
      simp only [one_mul, div_one]
      rfl
    have e2 : expWeight d aS bS 1 (-1) (fun z => (torusDist x₀ z : ℝ)) =
        diagonal (fun x => (((w x)⁻¹ : ℝ) : ℂ)) := by
      unfold expWeight
      congr 1
      funext x
      congr 1
      rw [hw]
      dsimp only
      rw [← Real.exp_neg, div_one]
      congr 1
      unfold RespData.rho
      ring
    rw [e1, e2] at h2
    have h3 := terminalStep_resolvent e w hw0 hX (by linarith) h2 he hKε
    refine terminalStep_mix hc w _ hw0 (fun x => (Real.exp_pos _).le) (fun x => ?_) _
      (by positivity) (by positivity) hq (fun x hx => ?_) hcq h3
    · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (terminalCells_rhoSet_nonneg _ _ _) ?_ hbS.le) haS)
      refine (terminalCells_rhoSet_le d' x hx₀).trans ?_
      rw [terminalCells_rho_comm d x₀ x]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh') (Nat.cast_nonneg _)
    · refine Real.exp_le_exp.2 ?_
      have h4 : d.rho x₀ x ≤ 3 / 2 := terminalCells_rect_diam d hh
        (by simpa [div_eq_mul_inv] using ha) (by simpa [div_eq_mul_inv] using hb) hx₀ hx
      have h5 : d.rho x₀ x ^ bS ≤ 2 := by
        calc d.rho x₀ x ^ bS ≤ 2 ^ bS := Real.rpow_le_rpow (terminalCells_rho_nonneg _ _ _)
              (by linarith) hbS.le
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
          _ = 2 := Real.rpow_one 2
      nlinarith

/-- The size of the relative diagonal change `e` of one grid step: with `‖Z' − Z‖_∞ ≤ z`,
`|ν' − ν| ≤ r`, `|ν| ≤ n`, `Im ν ≥ Y/2`, `|e| ≤ (2/Y)(z/β̂ + r + (s' − s)(n + r))`. -/
theorem terminalStep_size {γ Y s s' z r n : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (hs : s ≤ s')
    {Z Z' : ℝ} {ν ν' : ℂ} (hZ : |Z' - Z| ≤ z) (hν : ‖ν' - ν‖ ≤ r) (hn : ‖ν‖ ≤ n)
    (hy : Y / 2 ≤ ν.im) :
    ‖((((Z' - Z : ℝ) : ℂ) - (remVar γ s' : ℂ) * ν') + (remVar γ s : ℂ) * ν) /
      ((remVar γ s * ν.im : ℝ) : ℂ)‖ ≤ 2 / Y * (z / remVar γ s + r + (s' - s) * (n + r)) := by
  have hb : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hν
  have hn0 : 0 ≤ n := (norm_nonneg _).trans hn
  have hz0 : 0 ≤ z := (abs_nonneg _).trans hZ
  have hbb : remVar γ s - remVar γ s' ≤ remVar γ s * (s' - s) := by
    have e : remVar γ s' = remVar γ s * Real.exp (-(s' - s)) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    nlinarith [Real.add_one_le_exp (-(s' - s))]
  have hbb0 : 0 ≤ remVar γ s - remVar γ s' := by
    unfold remVar
    have := Real.exp_le_exp.2 (neg_le_neg hs)
    nlinarith
  have hν' : ‖ν'‖ ≤ n + r := by
    calc ‖ν'‖ = ‖ν + (ν' - ν)‖ := by rw [add_sub_cancel]
      _ ≤ n + r := (norm_add_le _ _).trans (add_le_add hn hν)
  have hnum : ‖(((Z' - Z : ℝ) : ℂ) - (remVar γ s' : ℂ) * ν') + (remVar γ s : ℂ) * ν‖ ≤
      z + remVar γ s * r + remVar γ s * (s' - s) * (n + r) := by
    have e : (((Z' - Z : ℝ) : ℂ) - (remVar γ s' : ℂ) * ν') + (remVar γ s : ℂ) * ν =
        ((Z' - Z : ℝ) : ℂ) + -((remVar γ s : ℂ) * (ν' - ν)) +
          ((remVar γ s - remVar γ s' : ℝ) : ℂ) * ν' := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rwa [Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left hν hb.le
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbb0]
      exact mul_le_mul hbb hν' (norm_nonneg _) (mul_nonneg hb.le (by linarith))
  have hden : remVar γ s * (Y / 2) ≤ remVar γ s * ν.im := mul_le_mul_of_nonneg_left hy hb.le
  have hden0 : 0 < remVar γ s * (Y / 2) := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hden0.trans_le hden)]
  have hss : 0 ≤ s' - s := by linarith
  calc _ ≤ (z + remVar γ s * r + remVar γ s * (s' - s) * (n + r)) / (remVar γ s * (Y / 2)) :=
        div_le_div₀ (by positivity) hnum hden0 hden
    _ = _ := by field_simp

/-- One grid step of the base flow for the two terminal lines: from the weighted mixed bounds, the
first line of (14.3) [wa:spatial] and `|y − 1| ≤ 1/2` at the node before, to the third line of
(14.3) and the second line of (14.4) [wa:terminal] at the next node. -/
theorem terminalStep_grid {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y s s' : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) {Z Z' : Site l → ℝ} {ν ν' : Site l → ℂ}
    (hRS : RootState (baseData H0 E γ Y (Z, s) ν))
    (hu' : IsUnit (fieldPencil (respHam' H0 Z') E (remVar γ s') ν').det)
    (hy : ∀ x, |(baseData H0 E γ Y (Z, s) ν).y x - 1| ≤ 1 / 2)
    (hν : ∀ x, ‖ν' x - ν x‖ ≤ Y / 8) (hs : s ≤ s') (hs' : s' - s ≤ 1 / 4)
    (hh1 : (baseData H0 E γ Y (Z, s) ν).h ≤ 1)
    {aS bS SE K ε q Cp : ℝ} {Mo : ℕ} {SP : ℕ → ℝ} (haS : 0 ≤ aS) (hbS : 0 < bS) (hb1 : bS ≤ 1)
    (hSE : 0 ≤ SE)
    (he : ∀ x, ‖((((Z' x - Z x : ℝ) : ℂ) - (remVar γ s' : ℂ) * ν' x) + (remVar γ s : ℂ) * ν x) /
      ((remVar γ s * (ν x).im : ℝ) : ℂ)‖ ≤ ε)
    (hE : ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt (baseData H0 E γ Y (Z, s) ν).h →
      (b : ℝ) ≤ 1 / Real.sqrt (baseData H0 E γ Y (Z, s) ν).h →
      MixLe (baseData H0 E γ Y (Z, s) ν).mass (diagonal (fun x => ((Real.exp (aS *
        rhoSet (baseData H0 E γ Y (Z, s) ν) x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        (baseData H0 E γ Y (Z, s) ν).C * restr (rect x₀ a b)) SE)
    (hP : ∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (baseData H0 E γ Y (Z, s) ν).h →
      (b : ℝ) ≤ 1 / Real.sqrt (baseData H0 E γ Y (Z, s) ν).h →
      MixLe (baseData H0 E γ Y (Z, s) ν).mass (diagonal (fun x =>
        (((1 + rhoSet (baseData H0 E γ Y (Z, s) ν) x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        (baseData H0 E γ Y (Z, s) ν).C * restr (rect x₀ a b)) (SP v))
    (hM : ∀ v ≤ Mo, MixLe (baseData H0 E γ Y (Z, s) ν).mass (baseData H0 E γ Y (Z, s) ν).C (SP v))
    (hK : 1 ≤ K) (hS : SpatialFirst (baseData H0 E γ Y (Z, s) ν) distFam aS bS 1 K)
    (hKε : K * ε ≤ 1 / 2) (hq : 0 < q)
    (hcq : ∀ x, ((baseData H0 E γ Y (Z, s) ν).mass x)⁻¹ ≤ q ^ 2)
    (hCp0 : 0 ≤ Cp) (hCp : ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (aS * r ^ bS))
    (hsmall : (1 + Cp) * (2 * K ^ 2 * ε * Real.exp (2 * aS) * q) ≤ 1) :
    SpatialEnd (baseData H0 E γ Y (Z', s') ν') aS bS 1 (8 * (4 * SE + 1)) ∧
      ∀ v ≤ Mo, TerminalEnd (baseData H0 E γ Y (Z', s') ν') v (8 * (4 * SP v + 1)) := by
  set d := baseData H0 E γ Y (Z, s) ν with hd
  set d' := baseData H0 E γ Y (Z', s') ν' with hd'
  have hb : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hb' : 0 < remVar γ s' := mul_pos hγ (Real.exp_pos _)
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hdy : ∀ x, d.y x = (ν x).im / Y := fun x => Complex.div_ofReal_im _ _
  have hdy' : ∀ x, d'.y x = (ν' x).im / Y := fun x => Complex.div_ofReal_im _ _
  have hy1 : ∀ x, 1 / 2 ≤ d.y x := fun x => by linarith [(abs_le.1 (hy x)).1]
  have hyy : ∀ x, |d'.y x - d.y x| ≤ 1 / 8 := fun x => by
    rw [hdy, hdy', ← sub_div, ← Complex.sub_im, abs_div, abs_of_pos hY, div_le_iff₀ hY]
    have := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hν x)
    linarith
  have hlo : ∀ x, 3 / 4 * d.y x ≤ d'.y x := fun x => by
    linarith [(abs_le.1 (hyy x)).1, hy1 x]
  have hhi : ∀ x, d'.y x ≤ 2 * d.y x := fun x => by
    linarith [(abs_le.1 (hyy x)).2, hy1 x]
  -- the scales
  have hβ : d.β = Y ^ 2 * remVar γ s := rfl
  have hβ' : d'.β = Y ^ 2 * remVar γ s' := rfl
  have hmm : d'.m = d.m := Eq.trans (b := 1 / (γ * Y)) rfl rfl
  have hbb1 : remVar γ s' ≤ remVar γ s := by
    unfold remVar
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hs)) hγ.le
  have hbb2 : 3 / 4 * remVar γ s ≤ remVar γ s' := by
    have e : remVar γ s' = remVar γ s * Real.exp (-(s' - s)) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    nlinarith [Real.add_one_le_exp (-(s' - s))]
  have hβ0 : 0 < d.β := hRS.1
  have hm0 : 0 < d.m := hRS.2.1
  have hββ : d'.β ≤ d.β := by rw [hβ, hβ']; gcongr
  have hββ2 : 3 / 4 * d.β ≤ d'.β := by rw [hβ, hβ']; nlinarith [sq_nonneg Y]
  have hβ0' : 0 < d'.β := by linarith
  have hh : 0 < d.h := div_pos hβ0 hm0
  have hhh : d'.h ≤ d.h := by unfold RespData.h; rw [hmm]; gcongr
  have hhh2 : 3 / 4 * d.h ≤ d'.h := by
    unfold RespData.h
    rw [hmm, ← mul_div_assoc]
    gcongr
  have hh0' : 0 < d'.h := by linarith
  have hsq : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hsq' : 0 < Real.sqrt d'.h := Real.sqrt_pos.2 hh0'
  have hell : 1 / Real.sqrt d'.h ≤ 3 / 2 * (1 / Real.sqrt d.h) := by
    have h1 : Real.sqrt d.h ≤ 3 / 2 * Real.sqrt d'.h := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hh0'.le]
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hsq' hsq]
    linarith
  have hell1 : 1 ≤ 1 / Real.sqrt d.h := by
    rw [le_div_iff₀ hsq, one_mul]
    exact Real.sqrt_le_one.2 hh1
  obtain ⟨-, -, -, -, hc, -, hcon⟩ := field_markov d hRS
  have hc' : ∀ x, 0 < d'.mass x := fun x =>
    mul_pos hh0' (pow_pos (by linarith [hlo x, hy1 x]) 2)
  have hcc : ∀ x, d.mass x ≤ 4 * d'.mass x := fun x => by
    unfold RespData.mass
    have h1 := hy1 x
    have h2 : (3 / 4 * d.y x) ^ 2 ≤ d'.y x ^ 2 := pow_le_pow_left₀ (by linarith) (hlo x) 2
    have h3 : 3 / 4 * d.h * (3 / 4 * d.y x) ^ 2 ≤ d'.h * d'.y x ^ 2 :=
      mul_le_mul hhh2 h2 (by positivity) hh0'.le
    have h4 : 0 ≤ d.h * d.y x ^ 2 := by positivity
    linarith
  -- the pencil and the unit
  obtain ⟨hdet, hGdet⟩ : IsUnit d.C.det ∧ IsUnit (fieldPencil (respHam' H0 Z) E (remVar γ s) ν).det
      := by
    obtain ⟨-, -, H, E', -, hroot, hG⟩ := hRS
    have hGu : IsUnit d.G.det := by
      rw [hG]
      exact (Matrix.isUnit_nonsing_inv_det_iff).2 hroot.1
    refine ⟨?_, ?_⟩
    · have e : d.C = (d.β : ℂ) • (diagonal (fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ)) * d.G *
          diagonal (fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ))) := by
        ext a b
        rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
        simp only [RespData.C, of_apply]
        ring
      have hD : IsUnit (diagonal (fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ))).det := by
        rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
        exact fun x _ => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith [hy1 x])).ne'
      rw [e, det_smul, det_mul, det_mul]
      refine IsUnit.mul ?_ ((hD.mul hGu).mul hD)
      exact (isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 hβ0.ne')).pow _
    · by_contra hn
      have h1 : d.G = 0 := by
        have : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 Z) E (remVar γ s) ν)⁻¹ := rfl
        rw [this, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
      rw [h1, det_zero] at hGu
      exact not_isUnit_zero hGu
  have hν0 : ∀ x, 0 < (ν x).im := fun x => by
    have h1 := hy1 x
    rw [hdy, le_div_iff₀ hY] at h1
    linarith
  have hν0' : ∀ x, 0 < (ν' x).im := fun x => by
    have h1 : 3 / 8 ≤ d'.y x := by linarith [hlo x, hy1 x]
    rw [hdy', le_div_iff₀ hY] at h1
    linarith
  obtain ⟨X, hX, hC⟩ := terminalStep_base (H0 := H0) (E := E) hγ hY (Z := Z) (Z' := Z')
    hGdet hu' hν0 hν0'
  rw [← hd] at hX
  rw [← hd'] at hC
  have hcon1 : OpNormLe d.C 1 := by
    have h1 := hcon 1 le_rfl
    have hP1 : passiveC d.C 1 = d.C := by
      unfold passiveC
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
      exact nonsing_inv_nonsing_inv _ hdet
    rwa [hP1, div_one] at h1
  obtain ⟨hdf, hdfE⟩ := terminalStep_diff hc hh hhh hdet hcon1 _ hX haS hbS hb1 hK hS he hKε hq hcq
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0)
  have ht0 : 0 ≤ 2 * K ^ 2 * ε * Real.exp (2 * aS) * q := by positivity
  have ht1 : 2 * K ^ 2 * ε * Real.exp (2 * aS) * q ≤ 1 := by nlinarith
  have hτ0 : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hβ0 (by linarith [hy1 x])
  exact terminalStep_finish hc hc' hcc _ (fun x => by positivity) (fun x => by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (hτ0 x)),
        Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (hτ0 x).le]
      have h1 := hy1 x
      have h2 : d'.β * d'.y x ≤ d.β * (2 * d.y x) :=
        mul_le_mul hββ (hhi x) (by linarith [hlo x]) hβ0.le
      have := (hτ0 x).le
      linarith) hC hell1 hhh hell haS hbS hSE hE hP hM
    (terminalCells_mix_mono hc hdf ht1) hdfE hCp0 hCp ht1 (by nlinarith)

end Anderson2D.Stage
