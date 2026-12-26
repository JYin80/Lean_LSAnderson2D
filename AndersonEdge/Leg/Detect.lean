module

public import Anderson2D.SiteTest.Detect
public import AndersonEdge.Leg.Record
public import Anderson2D.Stage.BorelJoinStep

/-!
# Detection on a family of rectangles

§15.5 [sub:continuation-5]: the family of admitted rectangles is closed under intersection, and a
violation of a local test on one of them is detected by the probe of the restart.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- §15.2 [sub:continuation-2]: an intersection of two rectangles of the fixed cut is a rectangle of
the fixed cut. -/
theorem cutRects_inter (cut : Finset ℕ) {R R' : Finset (Site l)} (hR : R ∈ cutRects cut)
    (hR' : R' ∈ cutRects cut) : R ∩ R' ∈ cutRects cut := by
  unfold cutRects at hR hR' ⊢
  obtain ⟨⟨⟨a, b⟩, c, d⟩, h1, rfl⟩ := Finset.mem_image.1 hR
  obtain ⟨⟨⟨a', b'⟩, c', d'⟩, h2, rfl⟩ := Finset.mem_image.1 hR'
  simp only [Finset.mem_product] at h1 h2
  refine Finset.mem_image.2 ⟨((max a a', min b b'), max c c', min d d'), ?_, ?_⟩
  · simp only [Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rcases max_choice a a' with h | h <;> rw [h]
      exacts [h1.1.1, h2.1.1]
    · rcases min_choice b b' with h | h <;> rw [h]
      exacts [h1.1.2, h2.1.2]
    · rcases max_choice c c' with h | h <;> rw [h]
      exacts [h1.2.1, h2.2.1]
    · rcases min_choice d d' with h | h <;> rw [h]
      exacts [h1.2.2, h2.2.2]
  · ext x
    simp only [rectSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- §15.5 [sub:continuation-5]: a vector supported on a rectangle of the family is the sum of its
restrictions to the cells at the restart, and each piece is a rectangle of the family inside one
cell. -/
theorem cutRects_pieces (cut : Finset ℕ) (G : Spatial.CellGrid l)
    (hG : ∀ I, cellSet G I ∈ cutRects (l := l) cut) {R : Finset (Site l)}
    (hR : R ∈ cutRects cut) (x : Site l → ℂ) (hx : ∀ a ∉ R, x a = 0) :
    (∀ I, R ∩ cellSet G I ∈ cutRects cut ∧ R ∩ cellSet G I ⊆ cellSet G I) ∧
      x = fun a => ∑ I, restrictTo (R ∩ cellSet G I) x a := by
  refine ⟨fun I => ⟨cutRects_inter cut hR (hG I), Finset.inter_subset_right⟩, funext fun a => ?_⟩
  have hmem : ∀ I, a ∈ cellSet G I ↔ G.cell a = I := fun I => by simp [cellSet]
  rw [Finset.sum_eq_single (G.cell a)]
  · by_cases ha : a ∈ R
    · simp [restrictTo, ha, hmem]
    · simp [restrictTo, ha, hx a ha]
  · intro I _ hI
    have : a ∉ cellSet G I := fun h => hI ((hmem I).1 h).symm
    simp [restrictTo, this]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- §15.5 [sub:continuation-5]: on members of a family of rectangles inside `B`, of scaled
diameter at most `C₀` at `a`, whose restrictions add up to `x′`, the local tests (15.5)
[eq:F37] on the family give weighted bounds for the outputs at `a`, with the number of pieces
as a factor. -/
private theorem detect_far_fam (sc : Schedule) (da : RespData l) (a C₀ δ α Λ : ℝ) (k : ℕ)
    (hk : 30 ≤ k) (hko : k ∈ sc.orders) (hδ : 0 < δ) (hdk : sc.dw k a = δ)
    (hdm : ∀ m ∈ sc.orders, 0 ≤ sc.dw m a) (hc' : ∀ y, 0 < da.mass y) (hA : 0 < sc.A a)
    (fam : Finset (Finset (Site l))) (hLT : LocalTestsOn fam sc da a C₀ 1)
    (B : Finset (Site l)) {κ : Type*} (ι : Finset κ)
    (P : κ → Finset (Site l)) (hPB : ∀ q ∈ ι, P q ⊆ B)
    (hPR : ∀ q ∈ ι, P q ∈ fam)
    (hPd : ∀ q ∈ ι, ∀ u ∈ P q, ∀ w ∈ P q, da.rho u w ≤ C₀) (x' : Site l → ℂ)
    (hx' : x' = fun b => ∑ q ∈ ι, restrictTo (P q) x' b) (S : Matrix (Site l) (Site l) ℂ)
    (hS : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) (hα0 : 0 ≤ α)
    (hΛ : sc.Lam da.mass a x' ≤ Λ) (hL : 0 ≤ sc.Lfun a) :
    wNorm 4 da.mass (fun y => (((α * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤
        ι.card * ((δ ^ 30)⁻¹ * α ^ 30 * (2 * (sc.Lfun a * Λ))) ∧
      ∀ m ∈ sc.orders, wNorm 4 da.mass (fun y =>
        (((sc.dw m a * α * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          ι.card * (α ^ m * (sc.Lfun a * Λ)) := by
  have hLam0 : ∀ z : Site l → ℂ, 0 ≤ sc.Lam da.mass a z := fun z => by
    unfold Schedule.Lam
    have := detect_wNorm_nonneg bStar da.mass hc' z
    have := detect_wNorm_nonneg (4 / 3) da.mass hc' z
    have := Real.rpow_nonneg hA.le (-dExp)
    positivity
  have hΛ0 : 0 ≤ Λ := (hLam0 x').trans hΛ
  -- the local tests on one piece
  have piece : ∀ q ∈ ι,
      wNorm 4 da.mass (S *ᵥ restrictTo (P q) x') ≤ sc.Lfun a * Λ ∧
      ∀ m ∈ sc.orders, wNorm 4 da.mass (fun y =>
        (((sc.dw m a * rhoSet da (P q) y) ^ m : ℝ) : ℂ) * (S *ᵥ restrictTo (P q) x') y) ≤
          sc.Lfun a * Λ := by
    intro q hq
    have hsupp : ∀ b ∉ P q, restrictTo (P q) x' b = 0 := fun b hb => by simp [restrictTo, hb]
    obtain ⟨h0, hm⟩ := hLT (P q) (hPR q hq) (hPd q hq) _ hsupp S hS
    have hlam := detect_lam_restrict sc da.mass hc' a hA (P q) x'
    have hb : sc.Lfun a * sc.Lam da.mass a (restrictTo (P q) x') ≤ sc.Lfun a * Λ :=
      mul_le_mul_of_nonneg_left (hlam.trans hΛ) hL
    rw [one_mul] at h0
    refine ⟨h0.trans hb, fun m hm' => ?_⟩
    have := hm m hm'
    rw [one_mul] at this
    exact this.trans hb
  have hK0 : 0 ≤ sc.Lfun a * Λ := mul_nonneg hL hΛ0
  constructor
  · refine detect_sum_bound ι P da.mass hc' S _ x' hx' _ fun q hq => ?_
    rcases (P q).eq_empty_or_nonempty with he | hne
    · rw [he, detect_restrict_empty, detect_wNorm_zero_vec]
      positivity
    · obtain ⟨h0, hm⟩ := piece q hq
      have hk' := hm k hko
      rw [hdk] at hk'
      set u := S *ᵥ restrictTo (P q) x'
      refine (detect_wNorm_comb da.mass hc' _ u
        (fun y => (((δ * rhoSet da (P q) y) ^ k : ℝ) : ℂ) * u y) ((δ ^ 30)⁻¹ * α ^ 30)
        ((δ ^ 30)⁻¹ * α ^ 30) (by positivity) (by positivity) fun y => ?_).trans ?_
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hρ0 := detect_rhoSet_nonneg da B y
        have hρP := detect_rhoSet_mono da B (P q) hne (hPB q hq) y
        have hρq0 := detect_rhoSet_nonneg da (P q) y
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have h30 := detect_pow30 (rhoSet da (P q) y) δ k hρq0 hδ hk
        have hm1 : (α * rhoSet da B y) ^ 30 ≤ α ^ 30 * rhoSet da (P q) y ^ 30 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρP 30) (by positivity)
        have hu := norm_nonneg (u y)
        have hi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
        calc (α * rhoSet da B y) ^ 30 * ‖u y‖
            ≤ α ^ 30 * ((δ ^ 30)⁻¹ * (1 + (δ * rhoSet da (P q) y) ^ k)) * ‖u y‖ := by
              refine mul_le_mul_of_nonneg_right (hm1.trans ?_) hu
              exact mul_le_mul_of_nonneg_left h30 (by positivity)
          _ = (δ ^ 30)⁻¹ * α ^ 30 * ‖u y‖ +
              (δ ^ 30)⁻¹ * α ^ 30 * ((δ * rhoSet da (P q) y) ^ k * ‖u y‖) := by ring
      · have : 0 ≤ (δ ^ 30)⁻¹ * α ^ 30 := by positivity
        nlinarith
  · intro m hm
    refine detect_sum_bound ι P da.mass hc' S _ x' hx' _ fun q hq => ?_
    rcases (P q).eq_empty_or_nonempty with he | hne
    · rw [he, detect_restrict_empty, detect_wNorm_zero_vec]
      positivity
    · obtain ⟨_, hmm⟩ := piece q hq
      have hb := hmm m hm
      set u := S *ᵥ restrictTo (P q) x'
      refine (detect_wNorm_comb da.mass hc' _
        (fun y => (((sc.dw m a * rhoSet da (P q) y) ^ m : ℝ) : ℂ) * u y) u (α ^ m) 0
        (by positivity) le_rfl fun y => ?_).trans ?_
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero]
        have hρ0 := detect_rhoSet_nonneg da B y
        have hρP := detect_rhoSet_mono da B (P q) hne (hPB q hq) y
        have hd := hdm m hm
        have hρq0 := detect_rhoSet_nonneg da (P q) y
        rw [abs_of_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hd hα0) hρ0) m),
          abs_of_nonneg (pow_nonneg (mul_nonneg hd hρq0) m)]
        have : (sc.dw m a * α * rhoSet da B y) ^ m ≤
            α ^ m * (sc.dw m a * rhoSet da (P q) y) ^ m := by
          rw [show sc.dw m a * α * rhoSet da B y = α * (sc.dw m a * rhoSet da B y) by ring,
            mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hρP hd) m) (by positivity)
        calc (sc.dw m a * α * rhoSet da B y) ^ m * ‖u y‖
            ≤ α ^ m * (sc.dw m a * rhoSet da (P q) y) ^ m * ‖u y‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = _ := by ring
      · have := detect_wNorm_nonneg 4 da.mass hc' u
        nlinarith [pow_nonneg hα0 m]
/-- §15.5 [sub:continuation-5]: the restart bounds at `a` after the start, from the local tests
(15.5) [eq:F37] on the intersections of `B` with the cells at the restart; the number of cells
meeting `B` is at most `C_q e^{s−a}`. -/
private theorem detect_restart_far_fam (sc : Schedule) (k : ℕ) (δ : ℝ) (da ds : RespData l)
    (B : Finset (Site l)) (a s f σ : ℝ) (x' : Site l → ℂ) (hk : 600 ≤ k) (hko : k ∈ sc.orders)
    (hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k) (hδ : 0 < δ) (hdk : ∀ t, sc.dw k t = δ)
    (hdm : ∀ m ∈ sc.orders, m ≠ k → ∀ t, 0 < sc.dw m t ∧ sc.dw m t ≤ 1)
    (hanti : Antitone sc.A) (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp) (hσ : 0 < σ)
    (has : a ≤ s) (hsf : s ≤ f) (hAaf : sc.A a ≤ 2 * sc.A f)
    (hc' : ∀ y, 0 < da.mass y) (hha : 0 < da.h)
    (hhrel : Real.sqrt da.h = Real.exp ((s - a) / 2) * Real.sqrt ds.h)
    (hsupp : ∀ j ∉ B, x' j = 0)
    (hW43 : wNorm (4 / 3) da.mass x' ≤ Real.exp (-((s - a) / 4)) * sc.A s ^ dExp)
    (C₀ : ℝ) (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (hWb : wNorm bStar da.mass x' ≤ 2) (hC₀ : 2 ≤ C₀)
    (cut : Finset ℕ) (Ga : Spatial.CellGrid l) (Cq : ℝ) (hCq : 0 < Cq)
    (hGc : Ga.Comparable (1 / 2) 2 (1 / Real.sqrt da.h))
    (hcells : ∀ I, cellSet Ga I ∈ cutRects (l := l) cut) (hBf : B ∈ cutRects cut)
    (hcnt : ∀ α : ℝ, 0 < α → α ≤ 1 → (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Ga.k₁ × Fin Ga.k₂ => ∃ b ∈ B, Ga.cell b = I).card : ℕ) :
        ℝ) ≤ Cq * α ^ (-4 : ℤ))
    (hglob : ∀ S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 da.mass (S *ᵥ x) ≤ sc.A a ^ 2 * wNorm (4 / 3) da.mass x)
    (hLTa : LocalTestsOn (cutRects cut) sc da a C₀ 1)
    (hEf : Real.exp (-((s - a) / 4)) * σ *
      (8 / sc.lamOp + 48 * Cq * (δ ^ 30)⁻¹ + 24 * Cq) ≤ 1 / 40)
    (S : Matrix (Site l) (Site l) ℂ)
    (hS : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) :
    σ / sc.Lfun f * wNorm 4 da.mass (S *ᵥ x') ≤ 1 / 40 ∧
      σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((Real.exp ((a - f) / 4) * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤ 1 / 40 ∧
      ∀ m ∈ sc.orders, σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((sc.dw m a * Real.exp ((a - f) / 4) * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          1 / 40 := by
  -- amplitudes
  have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
  have hd1 : dExp ≤ 1 := by norm_num [dExp]
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hAa : 0 < sc.A a := lt_of_lt_of_le one_pos (hA1 a)
  have hAs : 0 < sc.A s := lt_of_lt_of_le one_pos (hA1 s)
  have hAsa : sc.A s ≤ sc.A a := hanti has
  have hAfp := Real.rpow_pos_of_pos hAf (2 + dExp)
  have hLf : 0 < sc.Lfun f := mul_pos hlam hAfp
  have hθ : 0 < σ / sc.Lfun f := div_pos hσ hLf
  set θ := σ / sc.Lfun f with hθdef
  set Δ := s - a with hΔ
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  set α := Real.exp ((a - f) / 4) with hαdef
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hAsd : sc.A s ^ dExp ≤ sc.A a ^ dExp := Real.rpow_le_rpow hAs.le hAsa hd0
  have hE1 : Real.exp (-(Δ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hEp : 0 < Real.exp (-(Δ / 4)) := Real.exp_pos _
  have hord5 : ∀ m ∈ sc.orders, 5 ≤ m := fun m hm => by rcases hord m hm with h | h <;> omega
  have hδi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
  -- `θ L(a) ≤ 8σ`
  have hLa : 0 ≤ sc.Lfun a := mul_nonneg hlam.le (Real.rpow_nonneg hAa.le _)
  have hθL : θ * sc.Lfun a ≤ 8 * σ := by
    have h := detect_rpow_two (sc.A a) (sc.A f) (2 + dExp) hAa hAaf (by positivity)
      (by linarith)
    rw [hθdef, Schedule.Lfun, Schedule.Lfun, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc σ * (sc.lamOp * sc.A a ^ (2 + dExp)) ≤ σ * (sc.lamOp * (8 * sc.A f ^ (2 + dExp))) := by
          gcongr
      _ = 8 * σ * (sc.lamOp * sc.A f ^ (2 + dExp)) := by ring
  have hθL0 : 0 ≤ θ * sc.Lfun a := mul_nonneg hθ.le hLa
  have hdma : ∀ m ∈ sc.orders, 0 ≤ sc.dw m a := fun m hm => by
    by_cases h : m = k
    · rw [h, hdk]; exact hδ.le
    · exact (hdm m hm h a).1.le
  -- the unweighted output through the global bound
  have hglob' : θ * wNorm 4 da.mass (S *ᵥ x') ≤ 8 * σ / sc.lamOp * Real.exp (-(Δ / 4)) := by
    have h1 := hglob S hS x'
    have h2 : sc.A a ^ 2 * wNorm (4 / 3) da.mass x' ≤
        sc.A a ^ 2 * (Real.exp (-(Δ / 4)) * sc.A a ^ dExp) :=
      mul_le_mul_of_nonneg_left (hW43.trans (mul_le_mul_of_nonneg_left hAsd
        (Real.exp_pos _).le)) (by positivity)
    have h3 : sc.A a ^ 2 * sc.A a ^ dExp ≤ 8 * sc.A f ^ (2 + dExp) := by
      have h := detect_rpow_two _ _ _ hAa hAaf (by positivity : (0 : ℝ) ≤ 2 + dExp)
        (by linarith)
      rwa [Real.rpow_add hAa, Real.rpow_two] at h
    rw [hθdef, Schedule.Lfun]
    calc σ / (sc.lamOp * sc.A f ^ (2 + dExp)) * wNorm 4 da.mass (S *ᵥ x')
        ≤ σ / (sc.lamOp * sc.A f ^ (2 + dExp)) *
          (Real.exp (-(Δ / 4)) * (sc.A a ^ 2 * sc.A a ^ dExp)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (h2.trans (le_of_eq (by ring)))) ?_
          positivity
      _ ≤ σ / (sc.lamOp * sc.A f ^ (2 + dExp)) *
          (Real.exp (-(Δ / 4)) * (8 * sc.A f ^ (2 + dExp))) := by
          gcongr
      _ = 8 * σ / sc.lamOp * Real.exp (-(Δ / 4)) := by
          field_simp
  have hTfin : ∀ X, X ≤ Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp) ∨
      X ≤ Real.exp (-(Δ / 4)) * σ * (48 * Cq * (δ ^ 30)⁻¹) ∨
      X ≤ Real.exp (-(Δ / 4)) * σ * (24 * Cq) → X ≤ 1 / 40 := by
    intro X hX
    have h8 : 0 ≤ Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp) := by positivity
    have h48 : 0 ≤ Real.exp (-(Δ / 4)) * σ * (48 * Cq * (δ ^ 30)⁻¹) := by positivity
    have h24 : 0 ≤ Real.exp (-(Δ / 4)) * σ * (24 * Cq) := by positivity
    have e : Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp + 48 * Cq * (δ ^ 30)⁻¹ + 24 * Cq) =
        Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp) +
          Real.exp (-(Δ / 4)) * σ * (48 * Cq * (δ ^ 30)⁻¹) +
          Real.exp (-(Δ / 4)) * σ * (24 * Cq) := by
      ring
    rcases hX with h | h | h <;> linarith
  -- the subdivision of `B` by the cells of the restart
  obtain ⟨hmem, hdec⟩ := cutRects_pieces cut Ga hcells hBf x' hsupp
  set ι := Finset.univ.filter fun I : Fin Ga.k₁ × Fin Ga.k₂ => ∃ b ∈ B, Ga.cell b = I with hι
  have hdecι : x' = fun b => ∑ I ∈ ι, restrictTo (B ∩ cellSet Ga I) x' b := by
    refine hdec.trans (funext fun b => ?_)
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_
    have h0 : B ∩ cellSet Ga I = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => hI ?_
      obtain ⟨hcB, hcI⟩ := Finset.mem_inter.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcB, by simpa [cellSet] using hcI⟩
    rw [h0, detect_restrict_empty]
    rfl
  have hPd : ∀ I ∈ ι, ∀ u ∈ B ∩ cellSet Ga I, ∀ v ∈ B ∩ cellSet Ga I, da.rho u v ≤ C₀ := by
    intro I _ u hu v hv
    have hu' := (Finset.mem_inter.1 hu).2
    have hv' := (Finset.mem_inter.1 hv).2
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
    exact (detect_cell_diam da Ga (1 / 2) 2 hGc hha u v (hu'.trans hv'.symm)).trans hC₀
  -- the number of pieces
  have hdaB : ∀ u ∈ B, ∀ v ∈ B, da.rho u v ≤ C₀ * Real.exp (-(Δ / 4)) ^ (-2 : ℤ) := by
    intro u hu v hv
    have h := hBd u hu v hv
    have e : Real.exp (-(Δ / 4)) ^ (-2 : ℤ) = Real.exp (Δ / 2) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, detect_exp_zpow]
      congr 1; push_cast; ring
    rw [e]
    unfold RespData.rho at h ⊢
    rw [hhrel]
    calc (torusDist u v : ℝ) * (Real.exp (Δ / 2) * Real.sqrt ds.h)
        = Real.exp (Δ / 2) * ((torusDist u v : ℝ) * Real.sqrt ds.h) := by ring
      _ ≤ Real.exp (Δ / 2) * C₀ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = C₀ * Real.exp (Δ / 2) := mul_comm _ _
  have hcard : (ι.card : ℝ) ≤ Cq * Real.exp Δ := by
    have h := hcnt (Real.exp (-(Δ / 4))) (Real.exp_pos _) hE1 hdaB
    have e : Real.exp (-(Δ / 4)) ^ (-4 : ℤ) = Real.exp Δ := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, detect_exp_zpow]
      congr 1; push_cast; ring
    rwa [e] at h
  have hcard0 : (0 : ℝ) ≤ ι.card := Nat.cast_nonneg _
  -- `Λ_a(x′) ≤ 3`
  have hΛ : sc.Lam da.mass a x' ≤ 3 := by
    unfold Schedule.Lam
    have e : sc.A a ^ (-dExp) * sc.A a ^ dExp = 1 := by
      rw [← Real.rpow_add hAa]; simp
    have h0 : 0 ≤ sc.A a ^ (-dExp) := Real.rpow_nonneg hAa.le _
    have h1 : wNorm (4 / 3) da.mass x' ≤ sc.A a ^ dExp := by
      refine hW43.trans ?_
      have := mul_le_mul hE1 hAsd (Real.rpow_nonneg hAs.le dExp) zero_le_one
      rwa [one_mul] at this
    have h2 : sc.A a ^ (-dExp) * wNorm (4 / 3) da.mass x' ≤ 1 := by
      rw [← e]; exact mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hFar := detect_far_fam sc da a C₀ δ α 3 k (by omega) hko hδ (hdk a) hdma hc' hAa
    (cutRects cut) hLTa B ι (fun I => B ∩ cellSet Ga I) (fun _ _ => Finset.inter_subset_left)
    (fun I _ => (hmem I).1) hPd x' hdecι S hS hα0.le hΛ hLa
  obtain ⟨f30, fm⟩ := hFar
  have haf : a - f ≤ -Δ := by rw [hΔ]; linarith
  refine ⟨hTfin _ (Or.inl (hglob'.trans (le_of_eq (by ring)))), ?_, fun m hm => ?_⟩
  · refine hTfin _ (Or.inr (Or.inl ?_))
    have hd := detect_exp_decay a f Δ hΔ0 haf 30 (by norm_num)
    calc θ * wNorm 4 da.mass _ ≤ θ * (ι.card *
          ((δ ^ 30)⁻¹ * α ^ 30 * (2 * (sc.Lfun a * 3)))) :=
          mul_le_mul_of_nonneg_left f30 hθ.le
      _ = (θ * sc.Lfun a) * ι.card * α ^ 30 * (6 * (δ ^ 30)⁻¹) := by ring
      _ ≤ (8 * σ) * (Cq * Real.exp Δ) * α ^ 30 * (6 * (δ ^ 30)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact detect_mul3 _ _ _ _ _ _ hθL0 hcard0 (by positivity) hθL hcard le_rfl
      _ = 48 * Cq * σ * (δ ^ 30)⁻¹ * (Real.exp Δ * α ^ 30) := by ring
      _ ≤ 48 * Cq * σ * (δ ^ 30)⁻¹ * Real.exp (-(Δ / 4)) := by gcongr
      _ = _ := by ring
  · refine hTfin _ (Or.inr (Or.inr ?_))
    have hd := detect_exp_decay a f Δ hΔ0 haf m (hord5 m hm)
    calc θ * wNorm 4 da.mass _ ≤ θ * (ι.card * (α ^ m * (sc.Lfun a * 3))) :=
          mul_le_mul_of_nonneg_left (fm m hm) hθ.le
      _ = (θ * sc.Lfun a) * ι.card * α ^ m * 3 := by ring
      _ ≤ (8 * σ) * (Cq * Real.exp Δ) * α ^ m * 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact detect_mul3 _ _ _ _ _ _ hθL0 hcard0 (by positivity) hθL hcard le_rfl
      _ = 24 * Cq * σ * (Real.exp Δ * α ^ m) := by ring
      _ ≤ 24 * Cq * σ * Real.exp (-(Δ / 4)) := by gcongr
      _ = _ := by ring
section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

/-- §15.5 [sub:continuation-5]: the good start in one orientation at the restart `a`, for the
tilted law of the violation at `s`, with the local tests at `a` on the family of rectangles. -/
private theorem detect_side_a_fam (sc : Schedule) (k : ℕ) (δ : ℝ) (hk : 600 ≤ k)
    (hko : k ∈ sc.orders)
    (hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k) (hcard : sc.orders.card ≤ 2) (hδ : 0 < δ)
    (hdk : ∀ t, sc.dw k t = δ)
    (hdm : ∀ m ∈ sc.orders, m ≠ k → ∀ t, 0 < sc.dw m t ∧ sc.dw m t ≤ 1)
    (hanti : Antitone sc.A) (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp)
    (da ds : RespData l) (B : Finset (Site l)) (Gi : Spatial.CellGrid l)
    (i a s f H KJ K60 : ℝ) (hH : 10 ^ 14 * (1 + KJ + 2 * K60) ≤ H)
    (C₀ κm κp Cin Cp D1 : ℝ) (hC₀ : 2 ≤ C₀) (hκ : 0 < κm ∧ κm ≤ κp)
    (hCpl : ∀ (α : ℝ), 0 < α → α ≤ 1 → Gi.Comparable κm κp (1 / Real.sqrt da.h) →
      (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Gi.k₁ × Fin Gi.k₂ => ∃ b ∈ B, Gi.cell b = I).card : ℕ) :
        ℝ) ≤ Cp * α ^ (-4 : ℤ))
    (cut : Finset ℕ) (Ga : Spatial.CellGrid l) (Cq : ℝ) (hCq : 0 < Cq)
    (hGc : Ga.Comparable (1 / 2) 2 (1 / Real.sqrt da.h))
    (hcells : ∀ I, cellSet Ga I ∈ cutRects (l := l) cut) (hBf : B ∈ cutRects cut)
    (hcnt : ∀ α : ℝ, 0 < α → α ≤ 1 → (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Ga.k₁ × Fin Ga.k₂ => ∃ b ∈ B, Ga.cell b = I).card : ℕ) :
        ℝ) ≤ Cq * α ^ (-4 : ℤ))
    (hfar : D1 - 1 ≤ s - a → Real.exp (-((s - a) / 4)) * (512 * H ^ (1 / 4 : ℝ)) *
      (8 / sc.lamOp + 48 * Cq * (δ ^ 30)⁻¹ + 24 * Cq) ≤ 1 / 40)
    (hinitc : a = i → 320 * (512 * H ^ (1 / 4 : ℝ)) * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        sc.lamOp * sc.A i ^ 2)
    (hD1 : s - a ≤ D1) (hD1b : 100 ≤ D1) (hrest : a = i ∨ D1 - 1 ≤ s - a)
    (hLT : i < a → LocalTestsOn (cutRects cut) sc da a C₀ 1)
    (hinit : a = i → (∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
      Gi.Comparable κm κp (1 / Real.sqrt da.h) ∧ InitCells sc da i Gi Cin)
    (hia : i ≤ a) (has : a ≤ s) (hsf : s ≤ f) (hAaf : sc.A a ≤ 2 * sc.A f)
    (hma : 0 < da.m) (hβa : 0 < da.β) (hya : ∀ x, 0 < da.y x) (hys : ∀ x, 0 < ds.y x)
    (hhs : 0 < ds.h) (hGs : ∀ x j, da.G j x = da.G x j)
    (hward : ∀ j, ∑ x, da.mass x * da.D j x = 1)
    (hJ0 : da.J 0 ≤ KJ) (hJ60 : da.J 60 ≤ K60)
    (hceil : ∀ m ∈ sc.orders, sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4)
    (hglob : ∀ S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 da.mass (S *ᵥ x) ≤ sc.A a ^ 2 * wNorm (4 / 3) da.mass x)
    (hsqrt : Real.sqrt (ds.h / da.h) = Real.exp (-((s - a) / 2)))
    (hhrel : Real.sqrt da.h = Real.exp ((s - a) / 2) * Real.sqrt ds.h)
    (hcc' : ∀ j, da.mass j = Real.exp (s - a) * (da.y j / ds.y j) ^ 2 * ds.mass j)
    (hr : ∀ j, 1 / 2 ≤ ds.y j / da.y j ∧ ds.y j / da.y j ≤ 2)
    (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) (x : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hπB : ∀ j ∉ B, π j = 0) (hπx : ∀ j, π j = 0 → x j = 0)
    (hμ : ∀ j, ‖μ j‖ ≤ 1)
    (hμdef : ∀ j, μ j = if π j = 0 then 0 else
      ((Real.sqrt (da.m / N) * ((512 * H ^ (1 / 4 : ℝ)) / sc.Lfun f) *
        Real.sqrt (ds.h * ds.y j ^ 2) / (Real.sqrt (ds.y j / da.y j) * π j) : ℝ) : ℂ) * x j)
    (hN : 6080 ≤ N) (hsupp : ∀ j ∉ B, x j = 0)
    (hW43x : wNorm (4 / 3) ds.mass x ≤ sc.A s ^ dExp) (hWbx : wNorm bStar ds.mass x ≤ 1)
    (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (M S : Matrix (Site l) (Site l) ℂ) (hMn : ∀ x j, ‖M x j‖ = ‖da.G x j‖)
    (hSe : ∀ x j, S x j = ((da.β * Real.sqrt (da.y x) * Real.sqrt (da.y j) : ℝ) : ℂ) * M x j)
    (hSm : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) :
    probeLaw1 π μ N {w | ¬ RatiosLe sc da H a f B
      (fun x => detect_Z (detect_K da M N da.m da.y) w x) (1 / 8)} ≤
      ENNReal.ofReal (0.165 + 1 / 10 ^ 5 + 1 / 10 ^ 5 + 2 / 10 ^ 4) := by
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  have hJ60n := detect_J_nonneg da (fun x => mul_pos (div_pos hβa hma) (pow_pos (hya x) 2)) 60
  have hJ0n := detect_J_nonneg da (fun x => mul_pos (div_pos hβa hma) (pow_pos (hya x) 2)) 0
  have hK60 : 0 ≤ K60 := hJ60n.trans hJ60
  have hKJ : 0 ≤ KJ := hJ0n.trans hJ0
  have hH1 : 1 ≤ H := by nlinarith
  have hσ0 : 0 < σ := by positivity
  have hha : 0 < da.h := div_pos hβa hma
  have hca : ∀ x, 0 < da.mass x := fun x => mul_pos hha (pow_pos (hya x) 2)
  have hcs : ∀ x, 0 < ds.mass x := fun x => mul_pos hhs (pow_pos (hys x) 2)
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hLf : 0 < sc.Lfun f := mul_pos hlam (Real.rpow_pos_of_pos hAf _)
  have hθ : 0 < σ / sc.Lfun f := div_pos hσ0 hLf
  have hN0 : 0 < N := by omega
  -- the mean at the restart
  have hmean := detect_mean_eq π μ (σ / sc.Lfun f) da.m ds.h N ds.y da.y x da M S hπx hμdef
    hSe hma hN0 hθ hhs rfl hβa hys hya hya
  rw [hsqrt] at hmean
  set x' : Site l → ℂ := fun j =>
    ((Real.exp (-((s - a) / 2)) * Real.sqrt (ds.y j / da.y j) : ℝ) : ℂ) * x j with hx'
  have hm' : ∀ x0, detect_mean π μ N (detect_K da M N da.m da.y) x0 =
      ((σ / sc.Lfun f : ℝ) : ℂ) * (S *ᵥ x') x0 := fun x0 => congrFun hmean x0
  obtain ⟨hx43, hxb⟩ := detect_xprime (s - a) (by linarith) ds.mass da.mass ds.y da.y x hcs hys
    hya hcc' hr
  have hsupp' : ∀ j ∉ B, x' j = 0 := fun j hj => by simp [hx', hsupp j hj]
  have hW43' : wNorm (4 / 3) da.mass x' ≤ Real.exp (-((s - a) / 4)) * sc.A s ^ dExp := by
    rw [hx43]
    exact mul_le_mul_of_nonneg_left hW43x (Real.exp_pos _).le
  -- the restart bounds
  have hR : σ / sc.Lfun f * wNorm 4 da.mass (S *ᵥ x') ≤ 1 / 40 ∧
      σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((Real.exp ((a - f) / 4) * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤ 1 / 40 ∧
      ∀ m ∈ sc.orders, σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((sc.dw m a * Real.exp ((a - f) / 4) * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          1 / 40 := by
    by_cases hai : a = i
    · subst hai
      obtain ⟨_, hcomp, hIC⟩ := hinit rfl
      exact detect_restart_init sc k δ da ds B a s f σ x' hk hko hord hδ hdk hdm hanti hA1 hlam
        hσ0 has hsf hAaf hca hha hhrel hsupp' hW43' C₀ hBd Gi κm κp Cin Cp D1 hD1 hcomp hIC hκ
        hCpl (hinitc rfl) S hSm
    · have hia' : i < a := lt_of_le_of_ne hia (Ne.symm hai)
      exact detect_restart_far_fam sc k δ da ds B a s f σ x' hk hko hord hδ hdk hdm hanti hA1
        hlam hσ0 has hsf hAaf hca hha hhrel hsupp' hW43' C₀ hBd (by linarith) hC₀ cut Ga Cq hCq
        hGc hcells hBf hcnt hglob (hLT hia') (hfar (hrest.resolve_left hai)) S hSm
  obtain ⟨hR1, hR30, hRm⟩ := hR
  -- the kernel
  have hK : ∀ x j, ‖detect_K da M N da.m da.y x j‖ ^ 2 = da.mass x * da.D j x * 1 / N := by
    intro x j
    rw [detect_K_sq da M N da.m da.y hMn hGs hma hβa hya hya hN0 rfl x j, div_self (hya j).ne']
  -- the rows
  have hα0 : 0 ≤ Real.exp ((a - f) / 4) := (Real.exp_pos _).le
  have hα1 : Real.exp ((a - f) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hjB : ∀ j, π j ≠ 0 → j ∈ B := fun j hj => by
    by_contra h; exact hj (hπB j h)
  have hHK : KJ ≤ H / 10 ^ 14 ∧ K60 ≤ H / 10 ^ 14 := by
    constructor <;> rw [le_div_iff₀ (by norm_num)] <;> nlinarith
  refine detect_orient_a sc hcard da hca H a f hH1 B π μ hπ hs hμ N hN _ hK hward ?_ ?_ ?_ ?_ ?_
    ?_
  · intro j hj
    have := detect_W da hca (fun _ => 1) j 1 zero_le_one 0 (fun x => by simp)
    refine le_trans (le_trans this ?_) (hJ0.trans hHK.1)
    simp
  · intro j hj
    have := detect_W da hca _ j _ (by positivity) 30
      (fun x => detect_v4 da B j (hjB j hj) _ hα0 30 x)
    have h1 : Real.exp ((a - f) / 4) ^ (4 * 30) ≤ 1 := pow_le_one₀ hα0 hα1
    have h2 : Real.exp ((a - f) / 4) ^ (4 * 30) * da.J (2 * 30) ≤ da.J 60 := by
      have := mul_le_mul_of_nonneg_right h1 hJ60n
      simpa using this
    linarith [hHK.2]
  · intro m hm j hj
    have hd0 : 0 ≤ sc.dw m a := by
      by_cases h : m = k
      · rw [h, hdk]; exact hδ.le
      · exact (hdm m hm h a).1.le
    have := detect_W da hca _ j _ (by positivity) m
      (fun x => detect_v4 da B j (hjB j hj) _ (mul_nonneg hd0 hα0) m x)
    refine this.trans ?_
    rw [mul_pow, mul_comm (sc.dw m a ^ (4 * m)), mul_assoc]
    have hJm := detect_J_nonneg da hca (2 * m)
    have hpa : 0 ≤ Real.exp ((a - f) / 4) ^ (4 * m) := by positivity
    by_cases hai : a = i
    · subst hai
      have h1 := (hinit rfl).1 m hm
      have h2 : Real.exp ((a - f) / 4) ^ (4 * m) ≤ 1 := pow_le_one₀ hα0 hα1
      have : (10 : ℝ) ^ (-12 : ℤ) = 1 / 10 ^ 12 := by norm_num
      rw [this] at h1
      have h3 : 0 ≤ sc.dw m a ^ (4 * m) * da.J (2 * m) := by positivity
      nlinarith
    · have hΔ : 99 ≤ s - a := by
        have := hrest.resolve_left hai
        linarith
      have h1 := hceil m hm
      have hm1 : 1 ≤ m := by rcases hord m hm with h | h <;> omega
      have h2 : Real.exp ((a - f) / 4) ^ (4 * m) ≤ Real.exp (-99) := by
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        push_cast
        nlinarith
      have h3 : 0 ≤ sc.dw m a ^ (4 * m) * da.J (2 * m) := by positivity
      calc Real.exp ((a - f) / 4) ^ (4 * m) * (sc.dw m a ^ (4 * m) * da.J (2 * m))
          ≤ Real.exp (-99) * 4 := mul_le_mul h2 h1 h3 (Real.exp_pos _).le
        _ ≤ 1 / 10 ^ 12 := by linarith [detect_exp99]
  · refine detect_mean_bound da.mass hca _ _ hθ.le _ _ hm' _ ?_
    rw [detect_one_w]
    exact hR1
  · exact detect_mean_bound da.mass hca _ _ hθ.le _ _ hm' _ hR30
  · exact fun m hm => detect_mean_bound da.mass hca _ _ hθ.le _ _ hm' _ (hRm m hm)
/-- §15.5 [sub:continuation-5]: the detection bound at fixed values of the constants `D₁`, `A_min`
and `A_i`. -/
private theorem detect_state_fam (q₀ KJ K60 CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1) (hKJ : 1 ≤ KJ)
    (hCB : 1 ≤ CB) (hC₀ : 5 < C₀) (hκ : 0 < κm ∧ κm ≤ κp) (Cp : ℝ)
    (hCpl : ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (B : Finset (Site l)) (α : ℝ), 0 < d.h → B.Nonempty → 0 < α → α ≤ 1 →
      G.Comparable κm κp (1 / Real.sqrt d.h) →
      (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I).card : ℕ) : ℝ)
        ≤ Cp * α ^ (-4 : ℤ))
    (Cq : ℝ) (hCq : 0 < Cq)
    (hCql : ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (B : Finset (Site l)) (α : ℝ), 0 < d.h → B.Nonempty → 0 < α → α ≤ 1 →
      G.Comparable (1 / 2) 2 (1 / Real.sqrt d.h) →
      (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I).card : ℕ) : ℝ)
        ≤ Cq * α ^ (-4 : ℤ))
    (H : ℝ) (hH : 10 ^ 14 * (1 + KJ + 2 * K60) ≤ H) (k : ℕ) (δ lamOp : ℝ) (D1 : ℝ)
    (hD1b : 100 ≤ D1)
    (hfarc : ∀ t, D1 - 1 ≤ t → Real.exp (-(t / 4)) * (512 * H ^ (1 / 4 : ℝ)) *
      (8 / lamOp + 48 * Cq * (δ ^ 30)⁻¹ + 24 * Cq) ≤ 1 / 40)
    (Amin₀ : ℝ) (hAmin₀ : 8 * (512 * H ^ (1 / 4 : ℝ)) / lamOp ≤ Amin₀) (Cin Ai₀ : ℝ)
    (hAi₀ : 320 * (512 * H ^ (1 / 4 : ℝ)) * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        lamOp * Ai₀) (hAi₀1 : 1 ≤ Ai₀)
    (sc : Schedule) (Amin : ℝ) (hV : sc.Valid δ Amin) (hsk : sc.k = k) (hsl : sc.lamOp = lamOp)
    (hAmin : Amin₀ ≤ Amin) (l : ℕ) [NeZero l] (Ha Hs : Matrix (Site l) (Site l) ℂ)
    (E i a s f : ℝ) (da ds : RespData l) (B : Finset (Site l)) (Gi Ga : Spatial.CellGrid l)
    (cut : Finset ℕ)
    (hAi : Ai₀ ≤ sc.A i) (hHa : Ha.IsHermitian) (hHs : Hs.IsHermitian)
    (hHar : ∀ x z, (Ha x z).im = 0) (hHsr : ∀ x z, (Hs x z).im = 0) (hβa : 0 < da.β)
    (hβs : ds.β = da.β * Real.exp (-(s - a))) (hma : 0 < da.m) (hms : ds.m = da.m)
    (hLm : sc.Lfun f ^ 2 ≤ da.m)
    (hνa : IsPositiveRoot Ha E da.β da.ν) (hGa : da.G = (fieldPencil Ha E da.β da.ν)⁻¹)
    (hνs : IsPositiveRoot Hs E ds.β ds.ν) (hGs : ds.G = (fieldPencil Hs E ds.β ds.ν)⁻¹)
    (hgapa : AnalyticGap (analyticQ da.G da.β) q₀) (hgaps : AnalyticGap (analyticQ ds.G ds.β) q₀)
    (hJa0 : da.J 0 ≤ KJ) (hJs0 : ds.J 0 ≤ KJ) (hJa60 : da.J 60 ≤ K60)
    (hceila : ∀ m ∈ sc.orders, sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4)
    (hceils : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4)
    (hia : i ≤ a) (has : a ≤ s) (hD1 : s - a ≤ D1) (hrest : a = i ∨ D1 - 1 / k ≤ s - a)
    (hfs : f - Real.log 2 / (2 * ((sc.orders.sup id : ℕ) : ℝ)) ≤ s) (hsf : s ≤ f)
    (hAaf : sc.A a ≤ 2 * sc.A f) (hWC : WindowComp sc da ds a s) (hBR : IsRect B)
    (hBf : B ∈ cutRects cut)
    (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (hcap : ∀ B' : Finset (Site l), IsRect B' → (∀ b ∈ B', ∀ b' ∈ B', ds.rho b b' ≤ C₀) →
      ∑ b ∈ B', ds.mass b ≤ CB)
    (hGc : Ga.Comparable (1 / 2) 2 (ellOf da))
    (hcells : ∀ I, cellSet Ga I ∈ cutRects (l := l) cut)
    (hLT : i < a → LocalTestsOn (cutRects cut) sc da a C₀ 1)
    (hgloba : GlobalNorm da (sc.A a ^ 2)) (hglobs : GlobalNorm ds (sc.A s ^ 2))
    (hinit : a = i → (∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
      Gi.Comparable κm κp (1 / Real.sqrt da.h) ∧ InitCells sc da i Gi Cin)
    (hviol : ∃ x : Site l → ℂ, (∀ b ∉ B, x b = 0) ∧ sc.Lam ds.mass s x = 1 ∧
      ∃ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S *ᵥ x) ∨
        ∃ m ∈ sc.orders, sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
          ((sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S *ᵥ x) y)) :
    ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * da.m / sc.Lfun f ^ 2))) ≤
      probeLaw0 da.mass B ⌈16 * CB ^ 2 * da.m * (512 * H ^ (1 / 4 : ℝ) / sc.Lfun f) ^ 2⌉₊
        {w | GoodStart sc da H a f B (probeXi da.m da.y w) ∧
          Hit sc ds H s f B (probeXi da.m da.y w)} := by
  -- the schedule
  obtain ⟨hk', hordv, hδ, hdk, hdm, -, -, hanti, -, hAmin1, hAminA, hlam, -⟩ := hV
  rw [hsk] at hk' hordv hdk hdm
  have hko : k ∈ sc.orders := by rcases hordv with h | h <;> simp [h]
  have hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k := by
    intro m hm; rcases hordv with h | h <;> simp [h] at hm <;> omega
  have hcard : sc.orders.card ≤ 2 := by
    rcases hordv with h | h <;> rw [h]
    · simp
    · exact Finset.card_le_two
  have hA1 : ∀ t, 1 ≤ sc.A t := fun t => hAmin1.trans (hAminA t)
  have hdm0 : ∀ m ∈ sc.orders, ∀ t, 0 ≤ sc.dw m t := fun m hm t => by
    by_cases h : m = k
    · rw [h, hdk]; exact hδ.le
    · exact (hdm m hm h t).1.le
  -- the two states
  have hya : ∀ x, 0 < da.y x := fun x => hνa.2.2 x
  have hys : ∀ x, 0 < ds.y x := fun x => hνs.2.2 x
  have hβs0 : 0 < ds.β := by rw [hβs]; exact mul_pos hβa (Real.exp_pos _)
  have hms0 : 0 < ds.m := by rw [hms]; exact hma
  obtain ⟨hsymA, -, -, -, -, hwardA, hmassA, -⟩ := resp_markov hHa hHar da hma hβa hνa hGa hq hgapa
  obtain ⟨hsymS, hWS, hNS, -, -, hwardS, hmassS, -⟩ :=
    resp_markov hHs hHsr ds hms0 hβs0 hνs hGs hq hgaps
  have hca : ∀ x, 0 < da.mass x := fun x => (hmassA x).1
  have hcs : ∀ x, 0 < ds.mass x := fun x => (hmassS x).1
  have hGsA := detect_G_symm da hβa hya hsymA
  have hGsS := detect_G_symm ds hβs0 hys hsymS
  obtain ⟨-, hsqrt, hhrel, hcc'⟩ := detect_rel da ds a s hβa hma hβs hms hys
  have hhs : 0 < ds.h := div_pos hβs0 hms0
  have hr := hWC.2
  have hAsf : sc.A s ≤ 2 * sc.A f := (hanti has).trans hAaf
  have hK60 : 0 ≤ K60 := (detect_J_nonneg da hca 60).trans hJa60
  -- the violation
  obtain ⟨x, hsupp, hΛ, S, hSm, hviol'⟩ := hviol
  have hΛ' : wNorm bStar ds.mass x + sc.A s ^ (-dExp) * wNorm (4 / 3) ds.mass x = 1 := hΛ
  have hb0 := detect_wNorm_nonneg bStar ds.mass hcs x
  have h430 := detect_wNorm_nonneg (4 / 3) ds.mass hcs x
  have hAs : 0 < sc.A s := lt_of_lt_of_le one_pos (hA1 s)
  have hAd0 : 0 < sc.A s ^ (-dExp) := Real.rpow_pos_of_pos hAs _
  have hWbx : wNorm bStar ds.mass x ≤ 1 := by
    have := mul_nonneg hAd0.le h430; linarith only [hΛ', this]
  have hW43x : wNorm (4 / 3) ds.mass x ≤ sc.A s ^ dExp := by
    have h1 : sc.A s ^ (-dExp) * wNorm (4 / 3) ds.mass x ≤ 1 := by linarith only [hΛ', hb0]
    have e : sc.A s ^ dExp * sc.A s ^ (-dExp) = 1 := by rw [← Real.rpow_add hAs]; simp
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hAs.le dExp)
    rw [← mul_assoc, e, one_mul, mul_one] at h2
    exact h2
  have hBne : B.Nonempty := by
    obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, rfl⟩ := hBR
    refine ⟨((x₀ : ZMod l), (y₀ : ZMod l)), ?_⟩
    simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
    omega
  have hcap' := hcap B hBR hBd
  -- the tilted law
  have hH0 : 0 < H := by
    have h1 : (0 : ℝ) < 1 + KJ + 2 * K60 := by linarith only [hKJ, hK60]
    have := mul_pos (by norm_num : (0 : ℝ) < 10 ^ 14) h1
    linarith only [this, hH]
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  have hσ1 : 512 ≤ σ := by
    have : 1 ≤ H ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hH, hKJ, hK60]) (by norm_num)
    rw [hσ]; linarith only [this]
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hLf : 0 < sc.Lfun f := mul_pos hlam (Real.rpow_pos_of_pos hAf _)
  set θ := σ / sc.Lfun f with hθ
  have hθ0 : 0 < θ := div_pos (by positivity) hLf
  have hX : σ ^ 2 ≤ da.m * θ ^ 2 := by
    rw [hθ, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm da.m]
    exact mul_le_mul_of_nonneg_left hLm (sq_nonneg σ)
  set N : ℕ := ⌈16 * CB ^ 2 * da.m * θ ^ 2⌉₊ with hNdef
  set Z : ℝ := ∑ j, ds.mass j * (‖x j‖ / Real.sqrt (ds.mass j)) with hZ
  set π : Site l → ℝ := fun j =>
    ds.mass j * (‖x j‖ / Real.sqrt (ds.mass j)) / (2 * CB) + (1 - Z / (2 * CB)) *
      pi0 da.mass B j with hπdef
  set μ : Site l → ℂ := fun j => if π j = 0 then 0 else
    ((Real.sqrt (da.m / N) * θ * Real.sqrt (ds.mass j) / (Real.sqrt (ds.y j / da.y j) * π j) :
      ℝ) : ℂ) * x j with hμdef
  have hE : (∀ j, ‖μ j‖ ≤ 1) ∧
      InformationTheory.klDiv (probeLaw1 π μ N) (probeLaw0 da.mass B N) ≤
        ENNReal.ofReal (C3 * N) :=
    probe_entropy CB da.m θ (sc.A s) s a hCB hma hθ0 (hA1 s) has ds.mass da.mass ds.y da.y B x
      hcs hys hya hcc' hr hBne hcap' hsupp hΛ'
  obtain ⟨hμ, hKL⟩ := hE
  have hP : (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ (∀ j ∉ B, π j = 0) ∧ (∀ j, π j = 0 → x j = 0) :=
    detect_pi CB (sc.A s) ds.mass da.mass B x hCB (hA1 s) hcs hca hBne hcap' hsupp hΛ'
  obtain ⟨hπ, hs1, hπB, hπx⟩ := hP
  have hX1 : 1 ≤ da.m * θ ^ 2 := le_trans (by nlinarith only [hσ1]) hX
  have hNge : 16 * CB ^ 2 * da.m * θ ^ 2 ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 16 * CB ^ 2 * (da.m * θ ^ 2) + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 16 * CB ^ 2 * da.m * θ ^ 2)
    rw [← hNdef] at this
    have e : 16 * CB ^ 2 * da.m * θ ^ 2 = 16 * CB ^ 2 * (da.m * θ ^ 2) := by ring
    rw [e] at this
    exact this.le
  have hN : 6080 ≤ N := by
    have h1 : (6080 : ℝ) ≤ N := by
      have : 16 * σ ^ 2 ≤ 16 * CB ^ 2 * da.m * θ ^ 2 := by
        have hc2 : 1 ≤ CB ^ 2 := by nlinarith only [hCB]
        have hm0 : 0 ≤ da.m * θ ^ 2 := by positivity
        have e : 16 * CB ^ 2 * da.m * θ ^ 2 = 16 * (CB ^ 2 * (da.m * θ ^ 2)) := by ring
        rw [e]
        nlinarith only [hX, hc2, hm0]
      nlinarith only [hσ1, this, hNge]
    exact_mod_cast h1
  have hμdef' : ∀ j, μ j = if π j = 0 then 0 else
      ((Real.sqrt (da.m / N) * (σ / sc.Lfun f) *
        Real.sqrt (ds.h * ds.y j ^ 2) / (Real.sqrt (ds.y j / da.y j) * π j) : ℝ) : ℂ) * x j :=
    fun j => rfl
  -- the three failure events
  have hfar : D1 - 1 ≤ s - a → Real.exp (-((s - a) / 4)) * σ *
      (8 / sc.lamOp + 48 * Cq * (δ ^ 30)⁻¹ + 24 * Cq) ≤ 1 / 40 := fun h => by
    rw [hsl]; exact hfarc _ h
  have hinitc : a = i → 320 * σ * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        sc.lamOp * sc.A i ^ 2 := fun _ => by
    rw [hsl]
    have h1 : Ai₀ ≤ sc.A i ^ 2 := by nlinarith only [hAi, hAi₀1]
    exact hAi₀.trans (mul_le_mul_of_nonneg_left h1 (hsl ▸ hlam).le)
  have hrest' : a = i ∨ D1 - 1 ≤ s - a := by
    rcases hrest with h | h
    · exact Or.inl h
    · right
      have : (1 : ℝ) / k ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast (by omega : 1 ≤ k)
      linarith only [h, this]
  have hCpl' := hCpl l da Gi B
  have hCpl'' : ∀ (α : ℝ), 0 < α → α ≤ 1 → Gi.Comparable κm κp (1 / Real.sqrt da.h) →
      (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Gi.k₁ × Fin Gi.k₂ => ∃ b ∈ B, Gi.cell b = I).card :
        ℕ) : ℝ) ≤ Cp * α ^ (-4 : ℤ) :=
    fun α h0 h1 hc hr => hCpl' α (div_pos hβa hma) hBne h0 h1 hc hr
  have hGc' : Ga.Comparable (1 / 2) 2 (1 / Real.sqrt da.h) := hGc
  have hcnt : ∀ (α : ℝ), 0 < α → α ≤ 1 →
      (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Ga.k₁ × Fin Ga.k₂ => ∃ b ∈ B, Ga.cell b = I).card :
        ℕ) : ℝ) ≤ Cq * α ^ (-4 : ℤ) :=
    fun α h0 h1 hr => hCql l da Ga B α (div_pos hβa hma) hBne h0 h1 hGc' hr
  have hEa := detect_side_a_fam sc k δ (by omega) hko hord hcard hδ hdk hdm hanti hA1 hlam
    da ds B Gi
    i a s f H KJ K60 hH C₀ κm κp Cin Cp D1 (by linarith only [hC₀]) hκ hCpl'' cut Ga Cq hCq hGc'
    hcells hBf hcnt hfar hinitc hD1 hD1b hrest'
    hLT hinit hia has hsf hAaf hma hβa hya hys hhs hGsA hwardA hJa0 hJa60 hceila hgloba hsqrt
    hhrel hcc' hr π μ N x hπ hs1 hπB hπx hμ hμdef' hN hsupp hW43x hWbx hBd da.G da.C
    (fun _ _ => rfl) (fun x j => (detect_C_entry da x j).1) (Set.mem_insert _ _)
  have hEa' := detect_side_a_fam sc k δ (by omega) hko hord hcard hδ hdk hdm hanti hA1 hlam da ds B
    Gi i a s f H KJ K60 hH C₀ κm κp Cin Cp D1 (by linarith only [hC₀]) hκ hCpl'' cut Ga Cq hCq
    hGc' hcells hBf hcnt hfar hinitc hD1 hD1b hrest' hLT hinit hia has hsf hAaf hma hβa hya hys
    hhs hGsA hwardA hJa0 hJa60 hceila hgloba hsqrt
    hhrel hcc' hr π μ N x hπ hs1 hπB hπx hμ hμdef' hN hsupp hW43x hWbx hBd da.Gᴴ da.Cᴴ
    (detect_GH_norm da hGsA) (fun x j => (detect_C_entry da x j).2)
    (Set.mem_insert_of_mem _ rfl)
  have hEs := detect_side_s sc k (by omega) hko hdm0 hanti hA1 hlam da ds B s f H KJ
    (by linarith only [hH, hK60]) hJs0 hfs hsf hma hβs0 hms hya hys hGsS hwardS hceils hWS hNS
    hglobs hAsf
    (by rw [hsl]; exact hAmin₀.trans (hAmin.trans (hAminA f))) hr π μ N x hπ hs1 hπB hπx hμ
    hμdef' hN hW43x S hSm hviol'
  -- `ℙ₁(ℋᶜ) ≤ 1/2`
  have hsub : {w : Fin N → Site l × ℂ | GoodStart sc da H a f B (probeXi da.m da.y w) ∧
      Hit sc ds H s f B (probeXi da.m da.y w)}ᶜ ⊆
      ({w | ¬ RatiosLe sc da H a f B
        (fun x => detect_Z (detect_K da da.G N da.m da.y) w x) (1 / 8)} ∪
      {w | ¬ RatiosLe sc da H a f B
        (fun x => detect_Z (detect_K da da.Gᴴ N da.m da.y) w x) (1 / 8)}) ∪
      {w | ¬ Hit sc ds H s f B (probeXi da.m da.y w)} := by
    intro w hw
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hw
    rw [Set.mem_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hn
    rw [not_or, not_or, not_not, not_not, not_not] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine hw ⟨⟨?_, ?_⟩, h3⟩
    · rw [detect_probeZ_eq]; exact h1
    · rw [detect_probeZhat_eq]; exact h2
  have hhalf : probeLaw1 π μ N {w : Fin N → Site l × ℂ |
      GoodStart sc da H a f B (probeXi da.m da.y w) ∧
        Hit sc ds H s f B (probeXi da.m da.y w)}ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_mono hsub).trans ?_
    refine ((detect_union2 _ _ _ _ _ (by norm_num) (by norm_num)
      (detect_union2 _ _ _ _ _ (by norm_num) (by norm_num) hEa hEa') hEs)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  -- the entropy step
  have hP1 : IsProbabilityMeasure (probeLaw1 π μ N) := by
    have := detect_drawLaw_prob π μ hπ hs1
    unfold probeLaw1; infer_instance
  have hP0 := detect_law0_prob da.mass hca B hBne N
  have hfin := detect_finish (probeLaw1 π μ N) (probeLaw0 da.mass B N) _
    (detect_meas_event sc da ds H a s f da.m B da.y N) N CB (da.m * θ ^ 2) hCB hX1 hNle hKL hhalf
  have e : C4 CB * σ ^ 2 * da.m / sc.Lfun f ^ 2 = C4 CB * (da.m * θ ^ 2) := by
    rw [hθ, div_pow]; ring
  rw [e]
  exact hfin
end

/-- §15.5 [sub:continuation-5]: the detection of one violated local test, with the local tests at
the restart only on the family of rectangles that contains the cells at the restart. -/
theorem detect_rects (q₀ KJ K60 KV CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1) (hKJ : 1 ≤ KJ)
    (hCB : 1 ≤ CB) (hC₀ : 5 < C₀) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ D1 : ℝ, 2 < D1 ∧ ∃ Amin₀ : ℝ, ∀ Cin : ℝ, ∃ Ai₀ : ℝ,
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin → ∀ (l : ℕ) [NeZero l] (Ha Hs : Matrix (Site l) (Site l) ℂ) (E i a s f : ℝ)
      (da ds : RespData l) (B : Finset (Site l)) (Gi Ga : Spatial.CellGrid l) (cut : Finset ℕ),
      Ai₀ ≤ sc.A i →
      Ha.IsHermitian → Hs.IsHermitian → (∀ x z, (Ha x z).im = 0) → (∀ x z, (Hs x z).im = 0) →
      0 < da.β → ds.β = da.β * Real.exp (-(s - a)) → 0 < da.m → ds.m = da.m →
      sc.Lfun f ^ 2 ≤ da.m →
      IsPositiveRoot Ha E da.β da.ν → da.G = (fieldPencil Ha E da.β da.ν)⁻¹ →
      IsPositiveRoot Hs E ds.β ds.ν → ds.G = (fieldPencil Hs E ds.β ds.ν)⁻¹ →
      AnalyticGap (analyticQ da.G da.β) q₀ → AnalyticGap (analyticQ ds.G ds.β) q₀ →
      da.J 0 ≤ KJ → ds.J 0 ≤ KJ → da.J 60 ≤ K60 → ds.J 60 ≤ K60 →
      (∀ m ∈ sc.orders, sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4) →
      (∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4) →
      i ≤ a → a ≤ s → s - a ≤ D1 → (a = i ∨ D1 - 1 / k ≤ s - a) →
      f - Real.log 2 / (2 * ((sc.orders.sup id : ℕ) : ℝ)) ≤ s → s ≤ f →
      sc.A a ≤ 2 * sc.A f → WindowComp sc da ds a s → IsRect B → B ∈ cutRects cut →
      (∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀) →
      (∀ B' : Finset (Site l), IsRect B' → (∀ b ∈ B', ∀ b' ∈ B', ds.rho b b' ≤ C₀) →
        ∑ b ∈ B', ds.mass b ≤ CB) →
      Ga.Comparable (1 / 2) 2 (ellOf da) → (∀ I, cellSet Ga I ∈ cutRects (l := l) cut) →
      (i < a → LocalTestsOn (cutRects cut) sc da a C₀ 1) →
      GlobalNorm da (sc.A a ^ 2) → GlobalNorm ds (sc.A s ^ 2) →
      (a = i → (∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        Gi.Comparable κm κp (1 / Real.sqrt da.h) ∧ InitCells sc da i Gi Cin) →
      (∃ x : Site l → ℂ, (∀ b ∉ B, x b = 0) ∧ sc.Lam ds.mass s x = 1 ∧
        ∃ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S *ᵥ x) ∨
          ∃ m ∈ sc.orders, sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
            ((sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S *ᵥ x) y)) →
      ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * da.m / sc.Lfun f ^ 2))) ≤
        probeLaw0 da.mass B ⌈16 * CB ^ 2 * da.m * (512 * H ^ (1 / 4 : ℝ) / sc.Lfun f) ^ 2⌉₊
          {w | GoodStart sc da H a f B (probeXi da.m da.y w) ∧
            Hit sc ds H s f B (probeXi da.m da.y w)} := by
  obtain ⟨Cp, -, hCpl⟩ := detect_cell_count κm κp C₀ hκ
  obtain ⟨Cq, hCq, hCql⟩ := detect_cell_count (1 / 2) 2 C₀ ⟨by norm_num, by norm_num⟩
  refine ⟨1, one_pos, fun H hH k δ lamOp hk hδ hlam _ => ?_⟩
  have hH' : 10 ^ 14 * (1 + KJ + 2 * K60) ≤ H := by norm_num at hH ⊢; linarith only [hH]
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  set X0 : ℝ := 8 / lamOp + 48 * Cq * (δ ^ 30)⁻¹ + 24 * Cq with hX0
  set D1 : ℝ := 100 + 4 * Real.log (1 + 40 * |σ * X0|) with hD1
  have hlog : 0 ≤ Real.log (1 + 40 * |σ * X0|) :=
    Real.log_nonneg (by have := abs_nonneg (σ * X0); linarith)
  refine ⟨D1, by linarith only [hlog], 8 * σ / lamOp, fun Cin => ?_⟩
  set K : ℝ := (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))
  refine ⟨max 1 (320 * σ * Cp * Real.exp D1 * K * max Cin 0 / lamOp), ?_⟩
  intro sc Amin hV hsk hsl hAmin l _ Ha Hs E i a s f da ds B Gi Ga cut hAi hHa hHs hHar hHsr hβa
    hβs hma hms hLm hνa hGa hνs hGs hgapa hgaps hJa0 hJs0 hJa60 _ hceila hceils hia has hD1s
    hrest hfs hsf hAaf hWC hBR hBf hBd hcap hGc hcells hLT hgloba hglobs hinit hviol
  have hfarc : ∀ t, D1 - 1 ≤ t → Real.exp (-(t / 4)) * σ * X0 ≤ 1 / 40 := fun t ht => by
    rw [mul_assoc]
    exact detect_D1 (σ * X0) t ht
  have hAi₀ : 320 * σ * Cp * Real.exp D1 * K * max Cin 0 ≤
      lamOp * max 1 (320 * σ * Cp * Real.exp D1 * K * max Cin 0 / lamOp) := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1
      (320 * σ * Cp * Real.exp D1 * K * max Cin 0 / lamOp)) hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at this
  exact detect_state_fam q₀ KJ K60 CB C₀ κm κp hq hKJ hCB hC₀ hκ Cp hCpl Cq hCq hCql H hH' k δ
    lamOp D1 (by linarith only [hlog]) hfarc (8 * σ / lamOp) le_rfl Cin _ hAi₀ (le_max_left _ _)
    sc Amin hV hsk hsl hAmin l Ha Hs E i a s f da ds B Gi Ga cut hAi hHa hHs hHar hHsr hβa hβs
    hma hms hLm hνa hGa hνs hGs hgapa hgaps hJa0 hJs0 hJa60 hceila hceils hia has hD1s hrest hfs
    hsf hAaf hWC hBR hBf hBd hcap hGc hcells hLT hgloba hglobs hinit hviol

/-- §15.5 [sub:continuation-5], the union over the rectangles: the family has at most `e^{4C_lab p}`
rectangles, and for `p/u` small the exponential `e^{−u/L²}` pays them and `e^{−Dp}`. -/
theorem rects_union {Clab D Λ : ℝ} (hC : 0 ≤ Clab) (hD : 0 < D) (hΛ : 0 < Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℕ) [NeZero l] (cut : Finset ℕ) (p u : ℝ), 1 ≤ p → p ≤ ε * u →
      (cut.card : ℝ) ≤ Real.exp (Clab * p) →
      ((cutRects (l := l) cut).card : ℝ) ≤ Real.exp (4 * Clab * p) ∧
        ((cutRects (l := l) cut).card : ℝ) * ((1 + p) ^ 2 * Real.exp (-(u / Λ))) ≤
          Real.exp (-(D * p)) := by
  have hK : 0 < 4 * Clab + D + 3 := by linarith
  refine ⟨1 / (Λ * (4 * Clab + D + 3)), by positivity, fun l _ cut p u hp hpu hcut => ?_⟩
  have hcard : ((cutRects (l := l) cut).card : ℝ) ≤ Real.exp (4 * Clab * p) := by
    have h1 : (cutRects (l := l) cut).card ≤ cut.card ^ 4 := by
      unfold cutRects
      refine Finset.card_image_le.trans (le_of_eq ?_)
      simp only [Finset.card_product]
      ring
    have h2 : ((cutRects (l := l) cut).card : ℝ) ≤ (cut.card : ℝ) ^ 4 := by exact_mod_cast h1
    refine h2.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcut 4).trans (le_of_eq ?_))
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast; ring
  refine ⟨hcard, ?_⟩
  have h3 : (1 + p) ^ 2 ≤ Real.exp (2 * p) := by
    have h := Real.add_one_le_exp p
    have e : Real.exp (2 * p) = Real.exp p ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : (4 * Clab + D + 3) * p ≤ u / Λ := by
    rw [le_div_iff₀ hΛ]
    have h := mul_le_mul_of_nonneg_left hpu (mul_pos hΛ hK).le
    have e : Λ * (4 * Clab + D + 3) * (1 / (Λ * (4 * Clab + D + 3)) * u) = u := by
      field_simp
    rw [e] at h
    linarith
  have h5 : Real.exp (-(u / Λ)) ≤ Real.exp (-((4 * Clab + D + 3) * p)) :=
    Real.exp_le_exp.2 (by linarith)
  calc ((cutRects (l := l) cut).card : ℝ) * ((1 + p) ^ 2 * Real.exp (-(u / Λ)))
      ≤ Real.exp (4 * Clab * p) *
          (Real.exp (2 * p) * Real.exp (-((4 * Clab + D + 3) * p))) :=
        mul_le_mul hcard (mul_le_mul h3 h5 (Real.exp_pos _).le (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-(D * p) - p) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-(D * p)) := Real.exp_le_exp.2 (by linarith)

end AndersonEdge
