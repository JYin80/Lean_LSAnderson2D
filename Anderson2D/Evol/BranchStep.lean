module

public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.RootBranch
public import Anderson2D.Evol.RootShift
public import Anderson2D.Grid.Tools
public import Anderson2D.Grid.Dilation
public import Anderson2D.Model.Finite

/-!
# One grid step along a branch without gap

The second-order expansion of one grid step of a `C³` function of the state, the derivative
caps of the data of §13 along the branch on the step ball, and the node step of the continued
positive solution.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Third-order Taylor bound on a convex open set -/

section Taylor

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem branchStep_iFD_affine (L : F →L[ℝ] G) (c : G) {X : G → H} {W : Set G}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

/-- `‖D²X‖ = ‖D(DX)‖`. -/
private theorem branchStep_norm_two (X : G → H) (r : G) :
    ‖fderiv ℝ (fderiv ℝ X) r‖ = ‖iteratedFDeriv ℝ 2 X r‖ := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

/-- Second-order Taylor expansion with third-order remainder along a segment in a convex open
set: `‖X(p + Δ) − X(p) − DX(p)Δ − ½D²X(p)[Δ, Δ]‖ ≤ K‖Δ‖³/6` when `‖D³X‖ ≤ K` on the set. -/
private theorem branchStep_taylor_core {X : G → H} {W : Set G} {p Δ : G} {K : ℝ}
    (hW : IsOpen W) (hWc : Convex ℝ W) (hX : ContDiffOn ℝ 3 X W) (hp : p ∈ W)
    (hq : p + Δ ∈ W) (hK : ∀ r ∈ W, ‖iteratedFDeriv ℝ 3 X r‖ ≤ K) :
    ‖X (p + Δ) - X p - fderiv ℝ X p Δ - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ X) p Δ Δ‖ ≤
      K * ‖Δ‖ ^ 3 / 6 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • Δ ∈ W := fun t ht => hWc.add_smul_mem hp hq ht
  have hD1 : ContDiffOn ℝ 2 (fderiv ℝ X) W := hX.fderiv_of_isOpen hW (by norm_num)
  have hD2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ X)) W := hD1.fderiv_of_isOpen hW (by norm_num)
  have dX : ∀ r ∈ W, DifferentiableAt ℝ X r := fun r hr =>
    (hX.contDiffAt (hW.mem_nhds hr)).differentiableAt (by norm_num)
  have dD1 : ∀ r ∈ W, DifferentiableAt ℝ (fderiv ℝ X) r := fun r hr =>
    (hD1.contDiffAt (hW.mem_nhds hr)).differentiableAt (by norm_num)
  have dD2 : ∀ r ∈ W, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ X)) r := fun r hr =>
    (hD2.contDiffAt (hW.mem_nhds hr)).differentiableAt (by norm_num)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p hp)
  set D1 := fderiv ℝ X with hD1def
  set D2 := fderiv ℝ D1 with hD2def
  -- Lipschitz bound of `D²X` along the segment
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D2 (p + t • Δ) - D2 p‖ ≤ K * (t * ‖Δ‖) := by
    intro t ht
    have h := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) dD2
      (fun r hr => by
        have h3 := hK r hr
        rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
          ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h3
        exact h3) hp (hseg t ht)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
    exact h
  -- the line `t ↦ p + tΔ`
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • Δ) Δ t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const Δ).const_add p
  -- first derivative of the remainder
  set h : ℝ → H := fun t => D1 (p + t • Δ) Δ - D1 p Δ - t • D2 p Δ Δ with hhdef
  have hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (D2 (p + t • Δ) Δ Δ - D2 p Δ Δ) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => D1 (p + t • Δ)) (D2 (p + t • Δ) Δ) t :=
      (dD1 _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (ContinuousLinearMap.apply ℝ H Δ).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => t • D2 p Δ Δ) ((1 : ℝ) • D2 p Δ Δ) t :=
      (hasDerivAt_id t).smul_const _
    have h4 := (h2.sub_const (D1 p Δ)).sub h3
    rw [one_smul] at h4
    exact h4
  -- second derivative of the remainder
  set g : ℝ → H := fun t => X (p + t • Δ) - X p - t • D1 p Δ - (t ^ 2 / 2) • D2 p Δ Δ
    with hgdef
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (h t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => X (p + t • Δ)) (D1 (p + t • Δ) Δ) t :=
      (dX _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun t : ℝ => t • D1 p Δ) ((1 : ℝ) • D1 p Δ) t :=
      (hasDerivAt_id t).smul_const _
    have h3 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • D2 p Δ Δ)
        (((2 : ℕ) * t ^ (2 - 1) / 2) • D2 p Δ Δ) t :=
      ((hasDerivAt_pow 2 t).div_const 2).smul_const _
    have h4 := ((h1.sub_const (X p)).sub h2).sub h3
    convert h4 using 1
    simp only [hhdef, one_smul]
    congr 1
    norm_num
  -- the bounds
  have hbh : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h t‖ ≤ K * ‖Δ‖ ^ 3 * (t ^ 2 / 2) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun t => D2 (p + t • Δ) Δ Δ - D2 p Δ Δ) (B' := fun t => K * ‖Δ‖ ^ 3 * t)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ ?_ ?_
    · simp [hhdef]
    · intro t
      have := ((hasDerivAt_pow 2 t).div_const 2).const_mul (K * ‖Δ‖ ^ 3)
      convert this using 1
      push_cast
      ring
    · intro t ht
      have ht' := Set.Ico_subset_Icc_self ht
      have e : D2 (p + t • Δ) Δ Δ - D2 p Δ Δ = (D2 (p + t • Δ) - D2 p) Δ Δ := by simp
      rw [e]
      calc ‖(D2 (p + t • Δ) - D2 p) Δ Δ‖ ≤ ‖D2 (p + t • Δ) - D2 p‖ * ‖Δ‖ * ‖Δ‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ K * (t * ‖Δ‖) * ‖Δ‖ * ‖Δ‖ := by
            gcongr
            exact hlip t ht'
        _ = K * ‖Δ‖ ^ 3 * t := by ring
  have hbg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ≤ K * ‖Δ‖ ^ 3 * (t ^ 3 / 6) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := h)
      (B' := fun t => K * ‖Δ‖ ^ 3 * (t ^ 2 / 2))
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ ?_ ?_
    · simp [hgdef]
    · intro t
      have := ((hasDerivAt_pow 3 t).div_const 6).const_mul (K * ‖Δ‖ ^ 3)
      convert this using 1
      push_cast
      ring
    · intro t ht
      exact hbh t (Set.Ico_subset_Icc_self ht)
  have h1 := hbg 1 ⟨zero_le_one, le_rfl⟩
  simp only [hgdef, one_smul, one_pow] at h1
  exact h1.trans (le_of_eq (by ring))

end Taylor

/-- Second-order expansion of one step `p → q` of a `C³` function of the state `(Z, s)`:
`X(q) − X(p) = Δs·𝓛X(p) + DX(p)[ΔZ] + ½(D²X(p)[ΔZ, ΔZ] − v∑_y∂²_yX(p)) + R` with
`‖R‖ ≤ (2 + Nβ)K(‖ΔZ‖_∞³ + Δs^{3/2})`, for `0 ≤ Δs ≤ 1`, `|v − βΔs| ≤ βΔs²/2`,
`β = γe^{−s}`, `N` the number of sites, and `‖D²X‖, ‖D³X‖ ≤ K` on a convex open set
containing `p` and `q`. -/
theorem branch_step_taylor {X : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    {p q : (Site l → ℝ) × ℝ} {γ K v : ℝ} (hW : IsOpen W) (hWc : Convex ℝ W)
    (hX : ContDiffOn ℝ 3 X W) (hp : p ∈ W) (hq : q ∈ W)
    (hK : ∀ r ∈ W, ‖iteratedFDeriv ℝ 2 X r‖ ≤ K ∧ ‖iteratedFDeriv ℝ 3 X r‖ ≤ K)
    (hγ : 0 ≤ γ) (hs : 0 ≤ q.2 - p.2) (hs1 : q.2 - p.2 ≤ 1)
    (hv : |v - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2) :
    ‖X q - X p - ((q.2 - p.2 : ℝ) : ℂ) * gen γ X p -
        fderiv ℝ (fun Z => X (Z, p.2)) p.1 (q.1 - p.1) -
        (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => q.1 - p.1) -
          (v : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1
            (fun _ => Pi.single y 1))‖ ≤
      (2 + Fintype.card (Site l) * remVar γ p.2) * K *
        (‖q.1 - p.1‖ ^ 3 + (q.2 - p.2) ^ (3 / 2 : ℝ)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p hp).1
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ (Real.exp_pos _).le
  have hpq : p + (q - p) = q := add_sub_cancel p q
  have core := branchStep_taylor_core hW hWc hX hp (hpq.symm ▸ hq) (fun r hr => (hK r hr).2)
  rw [hpq] at core
  have dXp : HasFDerivAt X (fderiv ℝ X p) p :=
    ((hX.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hZ1 : fderiv ℝ (fun Z => X (Z, p.2)) p.1 =
      (fderiv ℝ X p).comp (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) :=
    (dXp.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have hs1' : deriv (fun s => X (p.1, s)) p.2 = fderiv ℝ X p ((0 : Site l → ℝ), (1 : ℝ)) :=
    (dXp.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  set D2 := fderiv ℝ (fderiv ℝ X) p with hD2
  have hZ2 : ∀ m : Fin 2 → (Site l → ℝ),
      iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 m = D2 (m 0, 0) (m 1, 0) := by
    intro m
    have e : (fun Z => X (Z, p.2)) =
        fun Z => X (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z + ((0 : Site l → ℝ), p.2)) := by
      funext Z
      simp
    have hx : ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ p.1 + ((0 : Site l → ℝ), p.2) ∈ W := by
      simpa using hp
    rw [e, branchStep_iFD_affine _ _ hW hX hx (by norm_num),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
    simp [hD2]
  have hD2n : ‖D2‖ ≤ K := (branchStep_norm_two X p).trans_le (hK p hp).1
  have hD2b : ∀ x y : (Site l → ℝ) × ℝ, ‖D2 x y‖ ≤ K * ‖x‖ * ‖y‖ := fun x y =>
    (ContinuousLinearMap.le_opNorm₂ D2 x y).trans (by gcongr)
  set ds := q.2 - p.2 with hds
  set dZ := q.1 - p.1 with hdZ
  set a : (Site l → ℝ) × ℝ := (dZ, 0) with ha
  set b : (Site l → ℝ) × ℝ := (0, ds) with hb
  have hab : q - p = a + b := Prod.ext (by simp [a, b, hdZ]) (by simp [a, b, hds])
  have hb1 : b = ds • ((0 : Site l → ℝ), (1 : ℝ)) := Prod.ext (by simp [b]) (by simp [b])
  have hD1Δ : fderiv ℝ X p (q - p) =
      fderiv ℝ (fun Z => X (Z, p.2)) p.1 dZ + (ds : ℂ) * deriv (fun s => X (p.1, s)) p.2 := by
    rw [hab, map_add, hZ1, hs1', hb1, map_smul, Complex.real_smul]
    rfl
  have hQ : iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => dZ) = D2 a a := hZ2 _
  have hD2Δ : D2 (q - p) (q - p) = D2 a a + D2 a b + D2 b a + D2 b b := by
    rw [hab]
    simp only [map_add, FunLike.coe_add, Pi.add_apply]
    ring
  set S := ∑ y, iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => Pi.single y 1) with hS
  have key : X q - X p - ((ds : ℝ) : ℂ) * gen γ X p -
        fderiv ℝ (fun Z => X (Z, p.2)) p.1 dZ -
        (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => dZ) - (v : ℂ) * S) =
      (X q - X p - fderiv ℝ X p (q - p) - (1 / 2 : ℝ) • D2 (q - p) (q - p)) +
        (1 / 2 : ℂ) * (D2 a b + D2 b a + D2 b b) +
        (((v - remVar γ p.2 * ds) / 2 : ℝ) : ℂ) * S := by
    rw [hD1Δ, hD2Δ, hQ, gen, ← hS, Complex.real_smul]
    push_cast
    ring
  rw [key]
  -- the norms of the pieces
  have hna : ‖a‖ = ‖dZ‖ := by simp [a, Prod.norm_def]
  have hnb : ‖b‖ = ds := by simp [b, Prod.norm_def, abs_of_nonneg hs, hs]
  have hnΔ : ‖q - p‖ ^ 3 ≤ ‖dZ‖ ^ 3 + ds ^ 3 := by
    rw [hab, Prod.norm_def]
    simp only [Prod.fst_add, Prod.snd_add, a, b, add_zero, zero_add, Real.norm_eq_abs,
      abs_of_nonneg hs]
    rcases le_total ‖dZ‖ ds with h | h
    · rw [max_eq_right h]
      have := pow_nonneg (norm_nonneg dZ) 3
      linarith
    · rw [max_eq_left h]
      have := pow_nonneg hs 3
      linarith
  have hSn : ‖S‖ ≤ Fintype.card (Site l) * K := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y ∈ Finset.univ,
        ‖iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => Pi.single y 1)‖ ≤ K := by
      intro y _
      rw [hZ2]
      refine (hD2b _ _).trans (le_of_eq ?_)
      simp [Prod.norm_def, Pi.norm_single]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvS : ‖(((v - remVar γ p.2 * ds) / 2 : ℝ) : ℂ) * S‖ ≤
      remVar γ p.2 * ds ^ 2 / 4 * (Fintype.card (Site l) * K) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have h2 : |v - remVar γ p.2 * ds| / 2 ≤ remVar γ p.2 * ds ^ 2 / 4 := by linarith
    exact mul_le_mul h2 hSn (norm_nonneg _) (by positivity)
  have hmix : ‖(1 / 2 : ℂ) * (D2 a b + D2 b a + D2 b b)‖ ≤
      K * ‖dZ‖ * ds + K * ds ^ 2 / 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h1 := hD2b a b
    have h2 := hD2b b a
    have h3 := hD2b b b
    simp only [hna, hnb] at h1 h2 h3
    have h4 := norm_add₃_le (a := D2 a b) (b := D2 b a) (c := D2 b b)
    linarith
  have hcore : ‖X q - X p - fderiv ℝ X p (q - p) - (1 / 2 : ℝ) • D2 (q - p) (q - p)‖ ≤
      K * (‖dZ‖ ^ 3 + ds ^ 3) / 6 := by
    refine core.trans ?_
    have := mul_le_mul_of_nonneg_left hnΔ hK0
    linarith
  -- the final normalization, with `t = √Δs`
  set t := Real.sqrt ds with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hdst : ds = t ^ 2 := (Real.sq_sqrt hs).symm
  have ht1 : t ≤ 1 := by
    rw [ht]
    calc Real.sqrt ds ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs1
      _ = 1 := Real.sqrt_one
  have h32 : ds ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  rw [h32]
  set A := ‖dZ‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set β := remVar γ p.2 with hβ
  have e6 : ds ^ 3 ≤ t ^ 3 := by
    rw [hdst, ← pow_mul]
    exact pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have e4 : ds ^ 2 ≤ t ^ 3 := by
    rw [hdst, ← pow_mul]
    exact pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have eam : A * ds ≤ (A ^ 3 + 2 * t ^ 3) / 3 := by
    rw [hdst]
    nlinarith [mul_nonneg (sq_nonneg (A - t)) (by positivity : 0 ≤ A + 2 * t)]
  have f1 : K * (A ^ 3 + ds ^ 3) / 6 ≤ K * (A ^ 3 + t ^ 3) / 6 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left e6 (A ^ 3)) hK0
    linarith
  have f2 : K * A * ds ≤ K * ((A ^ 3 + 2 * t ^ 3) / 3) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left eam hK0
  have f3 : K * ds ^ 2 / 2 ≤ K * t ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left e4 hK0
    linarith
  have f4 : β * ds ^ 2 / 4 * (N * K) ≤ β * t ^ 3 / 4 * (N * K) := by
    have h1 : β * ds ^ 2 / 4 ≤ β * t ^ 3 / 4 := by
      have := mul_le_mul_of_nonneg_left e4 hβ0
      linarith
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hN0 hK0)
  have P1 : 0 ≤ K * A ^ 3 := mul_nonneg hK0 (pow_nonneg hA0 3)
  have P2 : 0 ≤ K * t ^ 3 := mul_nonneg hK0 (pow_nonneg ht0 3)
  have P3 : 0 ≤ N * β * K * A ^ 3 := by positivity
  have P4 : 0 ≤ N * β * K * t ^ 3 := by positivity
  have hR : (2 + N * β) * K * (A ^ 3 + t ^ 3) =
      2 * (K * A ^ 3) + 2 * (K * t ^ 3) + N * β * K * A ^ 3 + N * β * K * t ^ 3 := by ring
  have hf4 : β * t ^ 3 / 4 * (N * K) = N * β * K * t ^ 3 / 4 := by ring
  calc _ ≤ ‖X q - X p - fderiv ℝ X p (q - p) - (1 / 2 : ℝ) • D2 (q - p) (q - p)‖ +
        ‖(1 / 2 : ℂ) * (D2 a b + D2 b a + D2 b b)‖ +
        ‖(((v - β * ds) / 2 : ℝ) : ℂ) * S‖ := norm_add₃_le
    _ ≤ (2 + N * β) * K * (A ^ 3 + t ^ 3) := by
      rw [hR]
      linarith

/-! ### Caps of the derivatives of order `0` to `3` on an open set -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- `f` is `C³` on `U` and its derivatives of order `0` to `3` are at most `T ≥ 0` on `U`. -/
def branchStep_cap (U : Set E') (f : E' → F') (T : ℝ) : Prop :=
  0 ≤ T ∧ ContDiffOn ℝ 3 f U ∧ ∀ q ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f q‖ ≤ T

/-- A cap from the value bound and the bounds of the derivatives of order `1` to `3`. -/
private theorem branchStep_cap_of {U : Set E'} {f : E' → F'} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiffOn ℝ 3 f U) (h0 : ∀ q ∈ U, ‖f q‖ ≤ T)
    (h1 : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ T) :
    branchStep_cap U f T := by
  refine ⟨hT, hf, fun q hq j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h0 q hq
  · exact h1 q hq j (Finset.mem_Icc.mpr ⟨hj0, hj⟩)

/-- Functions equal on the open set have the same caps. -/
private theorem branchStep_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `c` multiplies the cap by `c`. -/
private theorem branchStep_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- The cap of a sum. -/
private theorem branchStep_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a difference. -/
private theorem branchStep_cap_sub {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q - g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.sub hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q - g q) = f - g from rfl, iteratedFDeriv_sub_apply h1 h2]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a product (Leibniz rule: `∑_i C(j, i) = 2^j ≤ 8`). -/
private theorem branchStep_cap_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {U : Set E'} (hU : IsOpen U) {f g : E' → 𝔸} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q * g q) (8 * T₁ * T₂) := by
  obtain ⟨h1, hfc, hfb⟩ := hf
  obtain ⟨h2, hgc, hgb⟩ := hg
  refine ⟨by positivity, hfc.mul hgc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  refine (norm_iteratedFDerivWithin_mul_le hfc hgc hU.uniqueDiffOn hq
    (by exact_mod_cast hj)).trans ?_
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f U q‖ * ‖iteratedFDerivWithin ℝ (j - i) g U q‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (T₁ * T₂) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ 3 := by
      have := Finset.mem_range.mp hi
      omega
    rw [iteratedFDerivWithin_of_isOpen i hU hq, iteratedFDerivWithin_of_isOpen (j - i) hU hq,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hfb q hq i hi') (hgb q hq (j - i) (by omega))
      (norm_nonneg _) h1) (Nat.cast_nonneg _)
  refine hsum.trans ?_
  rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
    exact_mod_cast Nat.sum_range_choose j]
  have h8 : (2 : ℝ) ^ j ≤ 8 :=
    calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
      _ = 8 := by norm_num
  have := mul_nonneg h1 h2
  nlinarith

/-- The cap of a real multiple of a real function. -/
private theorem branchStep_cap_smul {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T : ℝ}
    (hf : branchStep_cap U f T) (c : ℝ) : branchStep_cap U (fun q => c * f q) (|c| * T) := by
  have hL : ‖c • ContinuousLinearMap.id ℝ ℝ‖ ≤ |c| :=
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x => by
      simp
  refine branchStep_cap_congr hU (branchStep_cap_clm hU hf _ (abs_nonneg c) hL) fun q _ => ?_
  simp

end Caps

/-! ### The data of §13 along the branch -/

/-- The derivatives of `β = γe^{−s}` as a function of the state are at most `β`. -/
private theorem branchStep_iFD_remVar {γ : ℝ} (hγ : 0 ≤ γ) (j : ℕ) (q : (Site l → ℝ) × ℝ) :
    ‖iteratedFDeriv ℝ j (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) q‖ ≤ remVar γ q.2 := by
  set f : ℝ → ℝ := fun s => γ * Real.exp ((-1) * s) with hf
  have e : (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) =
      f ∘ (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := by
    funext q'
    simp [hf, remVar]
  have hfc : ContDiff ℝ j f := contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hfc q le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => by rw [one_mul]; exact norm_snd_le x)
  have hD : ‖iteratedFDeriv ℝ j f q.2‖ = remVar γ q.2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf, iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_exp_const_mul j (-1)) q.2]
    simp [remVar, abs_of_nonneg hγ]
  rw [ContinuousLinearMap.coe_snd', hD]
  exact mul_le_of_le_one_right (mul_nonneg hγ (Real.exp_pos _).le) hprod

/-- The Ward identity bound `βy_b|G_ab|² ≤ y_a` at a positive root of (4.2). -/
private theorem branchStep_ward {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hr : IsPositiveRoot (respHam Z) E β ν) (a b : Site l) :
    β * (ν b).im * ‖(fieldPencil (respHam Z) E β ν)⁻¹ a b‖ ^ 2 ≤ (ν a).im := by
  set P := fieldPencil (respHam Z) E β ν with hPdef
  have hH : (respHam Z).IsHermitian := by
    refine (hopping_isHermitian (l := l)).add (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    funext x
    simp
  have hP : P = respHam Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x) := by
    ext i k
    simp only [hPdef, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hPG : (respHam Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x)) * P⁻¹ = 1 := by
    rw [← hP]
    exact Matrix.mul_nonsing_inv P hr.1
  have hw := Anderson2D.Ward.weighted_row hH hPG a
  rw [← hr.2.1 a] at hw
  rw [hw]
  have hterm : ∀ z ∈ (Finset.univ : Finset (Site l)), 0 ≤
      ((E : ℂ) + (β : ℂ) * ν z).im * ‖P⁻¹ a z‖ ^ 2 := fun z _ => by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg hβ.le (hr.2.2 z).le) (sq_nonneg _)
  have h1 := Finset.single_le_sum hterm (Finset.mem_univ b)
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero] at h1 ⊢
  exact h1

section Smooth

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

/-- The entries of `(H − E − β[ν])⁻¹` as functions of the state are `C³` at a state where `ν` is
`C³` and the pencil is invertible. -/
private theorem branchStep_G_contDiffAt {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {q : (Site l → ℝ) × ℝ} (hν : ContDiffAt ℝ 3 ν q)
    (hr : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)).det) (a b : Site l) :
    ContDiffAt ℝ 3 (fun q' => (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))⁻¹ a b) q := by
  have hU : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr
  have hb : ContDiff ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have e : (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
      (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
          remVar γ q'.2 • ν q') := by
    have hdg : ∀ v : Site l → ℂ, rootBranch_dg (l := l) v = diagonal v := fun _ => rfl
    have hincl : ∀ (k : Site l → ℝ) (z : Site l), rootBranch_incl (l := l) k z = (k z : ℂ) :=
      fun _ _ => rfl
    funext q'
    rw [hdg]
    ext i k
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply]
    split_ifs with hik
    · subst hik
      simp [hincl, Complex.real_smul]
      ring
    · simp
  have hP : ContDiffAt ℝ 3 (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) q := by
    rw [e]
    have h1 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2 • ν q') q :=
      hb.contDiffAt.smul hν
    have h3 := ((rootBranch_dg (l := l)).contDiff (n := 3)).contDiffAt.comp q (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ 3 (fun q' => Ring.inverse
      (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := 3) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine ((rootBranch_entry a b).contDiff.contDiffAt.comp q hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' => ?_)
  exact congrArg (fun M : Matrix (Site l) (Site l) ℂ => M a b)
    (Matrix.nonsing_inv_eq_ringInverse (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')))

end Smooth

/-- `𝓛_ab = γY(δ_ab βy_a² − β²y_ay_b|G_ab|²)` for the data `clData` at a field with `y > 0`
at `a` and `b`, `y = Im ν`, `G = (H − E − β[ν])⁻¹`. -/
private theorem branchStep_lap_eq {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (a b : Site l) (ha : 0 < (w a).im)
    (hb : 0 < (w b).im) :
    (clData E γ Y q w).Lap a b = γ * Y * ((if a = b then 1 else 0) *
      (remVar γ q.2 * ((w a).im * (w a).im)) - (remVar γ q.2 * remVar γ q.2) *
        ((w a).im * (w b).im) *
        (((fieldPencil (respHam q.1) E (remVar γ q.2) w)⁻¹ a b).re *
            ((fieldPencil (respHam q.1) E (remVar γ q.2) w)⁻¹ a b).re +
          ((fieldPencil (respHam q.1) E (remVar γ q.2) w)⁻¹ a b).im *
            ((fieldPencil (respHam q.1) E (remVar γ q.2) w)⁻¹ a b).im)) := by
  set G := (fieldPencil (respHam q.1) E (remVar γ q.2) w)⁻¹ with hG
  set β := remVar γ q.2 with hβ
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hya : (w a / (Y : ℂ)).im = (w a).im / Y := Complex.div_ofReal_im _ _
  have hyb : (w b / (Y : ℂ)).im = (w b).im / Y := Complex.div_ofReal_im _ _
  have ha' : 0 ≤ (w a).im / Y := (div_pos ha hY).le
  have hb' : 0 ≤ (w b).im / Y := (div_pos hb hY).le
  have hC : ‖(clData E γ Y q w).C a b‖ ^ 2 =
      (Y ^ 2 * β) ^ 2 * ((w a).im / Y) * ((w b).im / Y) * (Y⁻¹ ^ 2 * (G a b).re * (G a b).re +
        Y⁻¹ ^ 2 * (G a b).im * (G a b).im) := by
    have e1 : (clData E γ Y q w).C a b = ((Y ^ 2 * β : ℝ) : ℂ) *
        ((Real.sqrt ((w a / (Y : ℂ)).im) : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) * G a b) *
        ((Real.sqrt ((w b / (Y : ℂ)).im) : ℝ) : ℂ) := rfl
    rw [e1, hya, hyb, Complex.sq_norm]
    simp only [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt ha', Real.mul_self_sqrt hb']
    rw [Complex.normSq_apply]
    ring
  simp only [RespData.Lap, RespData.T0, RespData.mass, RespData.h, RespData.y, Matrix.sub_apply,
    diagonal_apply, Matrix.of_apply, hC]
  simp only [clData, hya, ← hβ]
  split_ifs with hab
  · subst hab
    field_simp
  · field_simp
    ring

/-- `e^d ∈ [1/3, 3]` for `|d| < 1/2`. -/
private theorem branchStep_exp_bounds {d : ℝ} (hd : |d| < 1 / 2) :
    1 / 3 ≤ Real.exp d ∧ Real.exp d ≤ 3 := by
  obtain ⟨hd1, hd2⟩ := abs_lt.mp hd
  have h1 := Real.add_one_le_exp d
  have h2 := Real.add_one_le_exp (-d)
  have h3 : Real.exp d * Real.exp (-d) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos d).le
  constructor <;> nlinarith

/-- `g ≤ 4V²` from `g²/(6V²) ≤ 2V` and `V ≥ 1`. -/
private theorem branchStep_G_arith {V g : ℝ} (hV1 : 1 ≤ V) (hg : 0 ≤ g)
    (h : (6 * V ^ 2)⁻¹ * g ^ 2 ≤ 2 * V) : g ≤ 4 * V ^ 2 := by
  have hV0 : 0 < V := by linarith
  have h6 : 0 < 6 * V ^ 2 := by positivity
  rw [inv_mul_le_iff₀ h6] at h
  have h3 : 0 < V ^ 3 := by positivity
  have h2 : g ^ 2 ≤ (4 * V ^ 2) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hg (by positivity) two_ne_zero).mp h2

/-- The final normalization of the caps: `64T³` and `c(δ·64T³ + 2¹⁶T⁶)` are at most
`65600V²T⁶` for `T, V ≥ 1`, `c ≤ V²` and `0 ≤ δ ≤ 1`. -/
private theorem branchStep_final {T V c δ : ℝ} (hT1 : 1 ≤ T) (hV1 : 1 ≤ V)
    (hc : c ≤ V ^ 2) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) :
    8 * T * (8 * T * T) ≤ 65600 * V ^ 2 * T ^ 6 ∧
      c * (δ * (8 * T * (8 * T * T)) +
        8 * (8 * (8 * T * T) * (8 * T * T)) * (8 * T * T + 8 * T * T)) ≤
        65600 * V ^ 2 * T ^ 6 := by
  have e1 : 8 * T * (8 * T * T) = 64 * T ^ 3 := by ring
  have e2 : 8 * (8 * (8 * T * T) * (8 * T * T)) * (8 * T * T + 8 * T * T) = 65536 * T ^ 6 := by
    ring
  rw [e1, e2]
  have hT36 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT3 : 0 ≤ T ^ 3 := by positivity
  have h6 : 0 ≤ T ^ 6 := by positivity
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hVT : T ^ 6 ≤ V ^ 2 * T ^ 6 := le_mul_of_one_le_left h6 hV2
  have hδT : δ * (64 * T ^ 3) ≤ 64 * T ^ 6 := by
    have := mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 64 * T ^ 3)
    linarith
  refine ⟨by linarith, ?_⟩
  have hin : δ * (64 * T ^ 3) + 65536 * T ^ 6 ≤ 65600 * T ^ 6 := by linarith
  have hin0 : 0 ≤ δ * (64 * T ^ 3) + 65536 * T ^ 6 := by positivity
  calc _ ≤ V ^ 2 * (65600 * T ^ 6) := mul_le_mul hc hin hin0 (by positivity)
    _ = 65600 * V ^ 2 * T ^ 6 := by ring

/-- A continuous real-linear map with `‖Lv‖ ≤ ‖v‖` has operator norm at most `1`. -/
private theorem branchStep_clm_le_one {F'' G'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [NormedAddCommGroup G''] [NormedSpace ℝ G''] (L : F'' →L[ℝ] G'')
    (h : ∀ v, ‖L v‖ ≤ ‖v‖) : ‖L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact h v

/-- On the step ball of the continuation step from a positive root `ν₀` at `p` (inverse cap
`C₀`, field cap `V`), the entries of `Q = βG∘G` and of `𝓛` of the data of §13 along the
branch are `C³`, with derivatives of order `1` to `3` at most `C_dV^A`, for `γ, Y, β ≤ V`. -/
theorem branch_caps (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y V ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    0 < γ → (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V → γ ≤ V → remVar γ p.2 ≤ V →
    0 < Y → Y ≤ V →
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) →
    let U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
    ∀ a b : Site l,
      ContDiffOn ℝ 3
        (fun q => analyticQ (branchCl E γ Y ν q).G (branchCl E γ Y ν q).β a b) U ∧
      ContDiffOn ℝ 3 (fun q => (branchCl E γ Y ν q).Lap a b) U ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j
            (fun q' => analyticQ (branchCl E γ Y ν q').G (branchCl E γ Y ν q').β a b) q‖ ≤
          Cd * V ^ A ∧
        ‖iteratedFDeriv ℝ j (fun q' => (branchCl E γ Y ν q').Lap a b) q‖ ≤ Cd * V ^ A := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch C₀ hC₀
  refine ⟨65600 * (Cd + 16) ^ 6, 6 * A + 14, by positivity, by linarith, ?_⟩
  intro l _ E γ Y V ρ p ν₀ hγ hV hβV hγV hβV' hY hYV hroot hinv hcap hρ hρle U ν a b
  obtain ⟨⟨hUo, hνc, hνr⟩, -, -, hstep, -, hder⟩ :=
    hbr l E γ V ρ p ν₀ hγ hV hβV hroot hinv hcap hρ hρle
  -- normalization of the parameters
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hβp : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβp1 : V⁻¹ ≤ remVar γ p.2 := (inv_le_comm₀ hβp hV0).mp hβV
  have hC1 : 1 / (1000 * C₀) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hV18 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one V]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρV : ρ ≤ V⁻¹ := hρle.trans ((mul_le_of_le_one_left hV18' hC1).trans hV18)
  have hC2 : 1 / (1000 * C₀) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrad : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
    have h1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 / 2 * 1 :=
      mul_le_mul hC2 (hV18.trans hVi) hV18' (by norm_num)
    calc _ ≤ 1 / 2 * 1 * 1 := mul_le_mul h1 (hρV.trans hVi) hρ.le (by norm_num)
      _ = 1 / 2 := by norm_num
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    have := norm_nonneg (q.1 - p.1)
    linarith
  -- order-zero bounds on the step ball
  have hβq : ∀ q ∈ U, (3 * V)⁻¹ ≤ remVar γ q.2 ∧ remVar γ q.2 ≤ 3 * V := by
    intro q hq
    have hd : |p.2 - q.2| < 1 / 2 := by
      rw [abs_sub_comm]
      exact hds q hq
    obtain ⟨he2, he1⟩ := branchStep_exp_bounds hd
    have e : remVar γ q.2 = remVar γ p.2 * Real.exp (p.2 - q.2) := by
      simp only [remVar]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    constructor
    · rw [mul_inv]
      have := mul_le_mul hβp1 he2 (by norm_num) hβp.le
      linarith
    · have := mul_le_mul hβV' he1 (Real.exp_pos _).le hV0.le
      linarith
  have hν0 : ∀ x, ‖ν₀ x‖ ≤ V ∧ V⁻¹ ≤ (ν₀ x).im := by
    intro x
    have hc : ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := hcap x
    have hy : 0 < (ν₀ x).im := hroot.2.2 x
    have h1 : 0 < 1 / (ν₀ x).im := by positivity
    have h0 := norm_nonneg (ν₀ x)
    refine ⟨by linarith, (inv_le_comm₀ hy hV0).mp ?_⟩
    rw [inv_eq_one_div]
    linarith
  have hνq : ∀ q ∈ U, ∀ x, ‖ν q x‖ ≤ 2 * V ∧ (2 * V)⁻¹ ≤ (ν q x).im := by
    intro q hq x
    have hd : ‖ν q x - ν₀ x‖ ≤ ρ / 2 := (hstep q hq).2 x
    obtain ⟨h1, h2⟩ := hν0 x
    refine ⟨?_, ?_⟩
    · calc ‖ν q x‖ = ‖ν₀ x + (ν q x - ν₀ x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ν₀ x‖ + ‖ν q x - ν₀ x‖ := norm_add_le _ _
        _ ≤ 2 * V := by linarith
    · have h3 := Complex.abs_im_le_norm (ν q x - ν₀ x)
      rw [Complex.sub_im] at h3
      have h4 := (abs_le.mp h3).1
      rw [mul_inv]
      linarith
  have hGq : ∀ q ∈ U, ‖(branchData (1 / γ) E γ ν q).G a b‖ ≤ 4 * V ^ 2 := by
    intro q hq
    obtain ⟨hβ1, -⟩ := hβq q hq
    have hβ0 : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
    have hw := branchStep_ward hβ0 (hνr q hq) a b
    obtain ⟨-, hb1⟩ := hνq q hq b
    obtain ⟨ha1, -⟩ := hνq q hq a
    have hia : (ν q a).im ≤ 2 * V := (Complex.im_le_norm _).trans ha1
    set g := ‖(branchData (1 / γ) E γ ν q).G a b‖ with hg
    change remVar γ q.2 * (ν q b).im * g ^ 2 ≤ (ν q a).im at hw
    have hprod : (3 * V)⁻¹ * (2 * V)⁻¹ ≤ remVar γ q.2 * (ν q b).im :=
      mul_le_mul hβ1 hb1 (by positivity) hβ0.le
    have e : (3 * V)⁻¹ * (2 * V)⁻¹ = (6 * V ^ 2)⁻¹ := by
      field_simp
      ring
    have h1 : (6 * V ^ 2)⁻¹ * g ^ 2 ≤ 2 * V := by
      rw [← e]
      have := mul_le_mul_of_nonneg_right hprod (sq_nonneg g)
      linarith
    exact branchStep_G_arith hV1 (norm_nonneg _) h1
  -- the cap `T`
  set W := V ^ (A + 2) with hW
  have hVA1 : 1 ≤ V ^ A := Real.one_le_rpow hV1 hA
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hWeq : W = V ^ A * V ^ 2 := by rw [hW, Real.rpow_add hV0, Real.rpow_two]
  have hW1 : V ^ A ≤ W := by
    rw [hWeq]
    exact le_mul_of_one_le_right (by linarith) hV2
  have hW2 : V ^ 2 ≤ W := by
    rw [hWeq]
    exact le_mul_of_one_le_left (by linarith) hVA1
  set T := (Cd + 16) * W with hT
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by linarith) (hV2.trans hW2)
  have hTCd : Cd * V ^ A ≤ T := mul_le_mul (by linarith) hW1 (by linarith) (by linarith)
  have hT16 : 16 * V ^ 2 ≤ T := mul_le_mul (by linarith) hW2 (by positivity) (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have hVV : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
  -- caps of the entries
  have cβ : branchStep_cap U (fun q : (Site l → ℝ) × ℝ => remVar γ q.2) T := by
    refine ⟨hT0, (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).contDiffOn,
      fun q hq j _ => (branchStep_iFD_remVar hγ.le j q).trans ?_⟩
    have := (hβq q hq).2
    linarith
  have cν : branchStep_cap U ν T := by
    refine branchStep_cap_of hT0 hνc (fun q hq => ?_)
      (fun q hq j hj => ((hder q hq j hj).1).trans hTCd)
    refine (pi_norm_le_iff_of_nonneg hT0).mpr fun x => ?_
    have := (hνq q hq x).1
    linarith
  have him : ∀ x : Site l,
      ‖Complex.imCLM.comp (ContinuousLinearMap.proj x : (Site l → ℂ) →L[ℝ] ℂ)‖ ≤ 1 := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
        ContinuousLinearMap.proj_apply, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v x)
  have cy : ∀ x, branchStep_cap U (fun q => (ν q x).im) T := fun x => by
    have h := branchStep_cap_clm hUo cν _ zero_le_one (him x)
    rw [one_mul] at h
    exact h
  set Gab : (Site l → ℝ) × ℝ → ℂ := fun q => (branchData (1 / γ) E γ ν q).G a b with hGab
  have cG : branchStep_cap U Gab T := by
    refine branchStep_cap_of hT0 (fun q hq => ?_) (fun q hq => ?_) (fun q hq j hj => ?_)
    · exact (branchStep_G_contDiffAt (hνc.contDiffAt (hUo.mem_nhds hq)) (hνr q hq).1
        a b).contDiffWithinAt
    · exact (hGq q hq).trans (by linarith)
    · exact ((hder q hq j hj).2 a b).trans hTCd
  have cGr : branchStep_cap U (fun q => (Gab q).re) T := by
    have h := branchStep_cap_clm hUo cG Complex.reCLM zero_le_one
      (branchStep_clm_le_one _ fun z => by
        rw [Complex.reCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm z)
    rw [one_mul] at h
    exact h
  have cGi : branchStep_cap U (fun q => (Gab q).im) T := by
    have h := branchStep_cap_clm hUo cG Complex.imCLM zero_le_one
      (branchStep_clm_le_one _ fun z => by
        rw [Complex.imCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_im_le_norm z)
    rw [one_mul] at h
    exact h
  have cβC : branchStep_cap U (fun q : (Site l → ℝ) × ℝ => ((remVar γ q.2 : ℝ) : ℂ)) T := by
    have h := branchStep_cap_clm hUo cβ Complex.ofRealCLM zero_le_one
      (branchStep_clm_le_one _ fun z => by
        rw [Complex.ofRealCLM_apply, Complex.norm_real])
    rw [one_mul] at h
    exact h
  -- `Q = βG∘G`
  have hQeq : ∀ q ∈ U, ((remVar γ q.2 : ℝ) : ℂ) * (Gab q * Gab q) =
      analyticQ (branchCl E γ Y ν q).G (branchCl E γ Y ν q).β a b := by
    intro q _
    have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    simp only [analyticQ, branchCl, clData, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hGab, branchData]
    push_cast
    field_simp
  have cQ := branchStep_cap_congr hUo
    (branchStep_cap_mul hUo cβC (branchStep_cap_mul hUo cG cG)) hQeq
  -- `𝓛`
  have hLeq : ∀ q ∈ U, γ * Y * ((if a = b then 1 else 0) *
      (remVar γ q.2 * ((ν q a).im * (ν q a).im)) - (remVar γ q.2 * remVar γ q.2) *
        ((ν q a).im * (ν q b).im) * ((Gab q).re * (Gab q).re + (Gab q).im * (Gab q).im)) =
      (branchCl E γ Y ν q).Lap a b := fun q hq =>
    (branchStep_lap_eq hγ hY q (ν q) a b ((hνr q hq).2.2 a) ((hνr q hq).2.2 b)).symm
  have cmass := branchStep_cap_mul hUo cβ (branchStep_cap_mul hUo (cy a) (cy a))
  have cδ := branchStep_cap_smul hUo cmass (if a = b then 1 else 0)
  have cT0 := branchStep_cap_mul hUo
    (branchStep_cap_mul hUo (branchStep_cap_mul hUo cβ cβ) (branchStep_cap_mul hUo (cy a) (cy b)))
    (branchStep_cap_add hUo (branchStep_cap_mul hUo cGr cGr) (branchStep_cap_mul hUo cGi cGi))
  have cF := branchStep_cap_smul hUo (branchStep_cap_sub hUo cδ cT0) (γ * Y)
  have cLap := branchStep_cap_congr hUo cF hLeq
  -- the final constants
  have hpow : V ^ (6 * A + 14) = V ^ 2 * W ^ 6 := by
    rw [hW, ← Real.rpow_mul_natCast hV0.le, ← Real.rpow_two, ← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have hCdA : 65600 * (Cd + 16) ^ 6 * V ^ (6 * A + 14) = 65600 * V ^ 2 * T ^ 6 := by
    rw [hpow, hT]
    ring
  have hγY : |γ * Y| ≤ V ^ 2 := by
    rw [abs_of_pos (mul_pos hγ hY), sq]
    exact mul_le_mul hγV hYV hY.le hV0.le
  have hδ : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> simp
  obtain ⟨hBQ, hBL⟩ := branchStep_final hT1 hV1 hγY (abs_nonneg _) hδ
  refine ⟨cQ.2.1, cLap.2.1, fun q hq j hj => ⟨?_, ?_⟩⟩
  · exact (cQ.2.2 q hq j (Finset.mem_Icc.mp hj).2).trans (hBQ.trans_eq hCdA.symm)
  · exact (cLap.2.2 q hq j (Finset.mem_Icc.mp hj).2).trans (hBL.trans_eq hCdA.symm)

/-- The node time increment of a step `k < n` is `s_{k+1} − s_k`. -/
theorem gridTime_succ_sub {n : ℕ} (g : GridNodes n) (k : Fin n) :
    gridTime g ((k : ℕ) + 1) - gridTime g k = g.time k.succ - g.time k.castSucc := by
  simp only [gridTime]
  congr 2 <;> ext <;> simp

/-- One node of the continued positive solution: if it is `ν₀` at node `k` and the
continuation step from `ν₀` succeeds at node `k + 1`, then at node `k + 1` it is that root. -/
theorem rootPath_succ_eq {n : ℕ} {Ωs : Fin (n + 1) → Type*} (E γ ρ : ℝ) (m : ℂ)
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ) (ν₀ : Site l → ℂ)
    (hk : rootPath E γ ρ m g ω k = some ν₀)
    (hstep : (contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).isSome) :
    rootPath E γ ρ m g ω (k + 1) =
      some ((contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).getD 0) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hstep
  rw [rootPath, hk, Option.bind_some, hν, Option.getD_some]

end Anderson2D.Evol
