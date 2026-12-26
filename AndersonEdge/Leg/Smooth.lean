module

public import Anderson2D.Flow.HighImprove
public import AndersonEdge.Leg.Record

/-!
# From the local tests to the global bound and to the cells

§15.5 [sub:continuation-5]: the consequences of the tests of (15.5) [eq:F37] on the family of
admitted rectangles, for the global mixed norm, for the current cells and at the entrance.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Cells, masses and norms at one state -/

/-- The cells of a comparable grid are nonempty. -/
private theorem smooth_cell_nonempty {G : Spatial.CellGrid l} {κm κp ℓ : ℝ}
    (h : G.Comparable κm κp ℓ) (I : Fin G.k₁ × Fin G.k₂) : (cellSet G I).Nonempty := by
  obtain ⟨a₁, len₁, h₁, -, hm₁, -⟩ := h.1 I.1
  obtain ⟨a₂, len₂, h₂, -, hm₂, -⟩ := h.2 I.2
  exact ⟨(a₁, a₂), Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Prod.ext ((hm₁ a₁).2 (by simpa using h₁)) ((hm₂ a₂).2 (by simpa using h₂))⟩⟩

/-- Two sites of one cell of a grid comparable to `ℓ` have scaled distance at most `κ₊`. -/
private theorem smooth_cell_diam (d : RespData l) (hh : 0 < d.h) {G : Spatial.CellGrid l}
    {κm κp : ℝ} (hG : G.Comparable κm κp (ellOf d)) (I : Fin G.k₁ × Fin G.k₂) :
    ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ κp := fun a ha b hb =>
  detect_cell_diam d G κm κp hG hh a b
    ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

omit [NeZero l] in
/-- The restriction to a set is zero off the set. -/
private theorem smooth_restrict_supp (B : Finset (Site l)) (x : Site l → ℂ) :
    ∀ a ∉ B, restrictTo B x a = 0 := fun a ha => by simp [restrictTo, ha]

/-- The masses `c = hy²` are nonnegative when `h > 0`. -/
private theorem smooth_mass_nonneg (d : RespData l) (hh : 0 < d.h) (a : Site l) : 0 ≤ d.mass a :=
  mul_nonneg hh.le (sq_nonneg _)

/-- `‖·‖_{p,c}` is nonnegative for nonnegative masses. -/
private theorem smooth_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (p : ℝ)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖0‖_{p,c} = 0` for `p > 0`. -/
private theorem smooth_wNorm_zero {p : ℝ} (hp : 0 < p) (c : Site l → ℝ) :
    wNorm p c (0 : Site l → ℂ) = 0 := by
  unfold wNorm
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- `b_* > 0`. -/
private theorem smooth_bStar_pos : 0 < bStar := by norm_num [bStar, dExp]

/-- `LΛ ≥ 0` for `λ_op > 0`, `A ≥ 1` and nonnegative masses. -/
private theorem smooth_LLam_nonneg (S : LegStop) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (s : ℝ)
    (hl : 0 < S.lam) (hA : 1 ≤ S.Amp) (x : Site l → ℂ) :
    0 ≤ S.sc.Lfun s * S.sc.Lam c s x := by
  have hA0 : 0 < S.Amp := by linarith
  exact mul_nonneg (mul_nonneg hl.le (Real.rpow_nonneg hA0.le _)) (add_nonneg
    (smooth_wNorm_nonneg hc _ _) (mul_nonneg (Real.rpow_nonneg hA0.le _)
      (smooth_wNorm_nonneg hc _ _)))

/-- `Im ν > 0` on the root domain of `H₀ + diag Z`. -/
private theorem smooth_y_pos {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ∀ a, 0 < (stateData' H0 E γ p).y a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  intro a
  have h : 0 < (rootField' H0 E γ p a).im := by
    rw [hrf]
    exact hν.1.2.2 a
  exact h

/-- `h = γ²e^{−s} > 0` at a state with `γ > 0`. -/
private theorem smooth_h_pos (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) : 0 < (stateData' H0 E γ p).h := by
  have h : 0 < remVar γ p.2 / (1 / γ) := by
    unfold remVar
    positivity
  exact h

/-- Hölder on a support of mass `K`: `‖x‖_{b_*,c} ≤ K^{σ/4}‖x‖_{4/3,c}`, `1/b_* − 3/4 = σ/4`. -/
private theorem smooth_holder_bstar {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (Q : Finset (Site l))
    (x : Site l → ℂ) (hx : ∀ a ∉ Q, x a = 0) :
    wNorm bStar c x ≤ (∑ a ∈ Q, c a) ^ (dExp / 4) * wNorm (4 / 3) c x := by
  have hb : bStar = 80 / 61 := by norm_num [bStar, dExp]
  have hd : dExp / 4 = 1 / 80 := by norm_num [dExp]
  rw [hb, hd]
  set g : Site l → ℝ := fun a => c a ^ (-(1 / 2 : ℝ)) * ‖x a‖ with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have hterm : ∀ (p : ℝ), 0 < p → ∀ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = c a * g a ^ p := by
    intro p hp a
    rw [hg, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le, ← mul_assoc,
      show (1 - p / 2) = 1 + (-(1 / 2 : ℝ) * p) by ring, Real.rpow_add (hc a), Real.rpow_one]
  have hsum : ∀ (p : ℝ), 0 < p → ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = ∑ a ∈ Q, c a * g a ^ p := by
    intro p hp
    rw [Finset.sum_congr rfl fun a _ => hterm p hp a]
    refine (Finset.sum_subset (Finset.subset_univ Q) fun a _ ha => ?_).symm
    simp only [hg, hx a ha, norm_zero, mul_zero, Real.zero_rpow hp.ne']
  have hP : (1 : ℝ) ≤ 61 / 60 := by norm_num
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg Q hP c (fun a => g a ^ (80 / 61 : ℝ))
    (fun a => (hc a).le) (fun a => Real.rpow_nonneg (hg0 a) _)
  have hpow : ∀ a, (g a ^ (80 / 61 : ℝ)) ^ (61 / 60 : ℝ) = g a ^ (4 / 3 : ℝ) := fun a => by
    rw [← Real.rpow_mul (hg0 a)]
    norm_num
  simp only [hpow] at hH
  have hK0 : 0 ≤ ∑ a ∈ Q, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have hT0 : 0 ≤ ∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hg0 a) _)
  have hS0 : 0 ≤ ∑ a ∈ Q, c a * g a ^ (80 / 61 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hg0 a) _)
  unfold wNorm
  rw [hsum _ (by norm_num), hsum _ (by norm_num)]
  calc (∑ a ∈ Q, c a * g a ^ (80 / 61 : ℝ)) ^ (1 / (80 / 61 : ℝ))
      ≤ ((∑ a ∈ Q, c a) ^ (1 - (61 / 60 : ℝ)⁻¹) *
          (∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ)) ^ (61 / 60 : ℝ)⁻¹) ^ (1 / (80 / 61 : ℝ)) :=
        Real.rpow_le_rpow hS0 hH (by norm_num)
    _ = (∑ a ∈ Q, c a) ^ (1 / 80 : ℝ) * (∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hT0 _),
          ← Real.rpow_mul hK0, ← Real.rpow_mul hT0]
        norm_num

/-- The mass of a set within `ρ`-distance `R ≥ 1` of a point `q` is at most `K_V R²`. -/
private theorem smooth_mass_le (d : RespData l) {KV R : ℝ} (hV : MassCap d KV) (hR : 1 ≤ R)
    (hc : ∀ a, 0 ≤ d.mass a) {Q : Finset (Site l)} (q : Site l)
    (hQ : ∀ b ∈ Q, d.rho q b ≤ R) : ∑ b ∈ Q, d.mass b ≤ KV * R ^ 2 := by
  have h := hV q R hR
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q)
    fun b _ _ => by split_ifs <;> simp [hc b]).trans h)
  exact Finset.sum_congr rfl fun b hb => (ite_eq_left_iff.2 fun h => absurd (hQ b hb) h).symm

/-- `L(s)Λ_s(x) ≤ λ⁺max(A_c,1)^{2+σ}(K_V^{+σ/4} + 1)‖x‖_{4/3,c}` for `x` supported on a set of mass
at most `K_V` and `1 ≤ A(s) ≤ A_c`. -/
private theorem smooth_LLam_le (sc : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (s : ℝ)
    {KV Ac : ℝ} (hA1 : 1 ≤ sc.A s) (hAc : sc.A s ≤ Ac) (Q : Finset (Site l))
    (hQ : ∑ a ∈ Q, c a ≤ KV) (x : Site l → ℂ) (hx : ∀ a ∉ Q, x a = 0) :
    sc.Lfun s * sc.Lam c s x ≤ max sc.lamOp 0 * max Ac 1 ^ (2 + dExp) *
      (max KV 0 ^ (dExp / 4) + 1) * wNorm (4 / 3) c x := by
  have hA0 : 0 < sc.A s := by linarith
  have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
  have hw0 := detect_wNorm_nonneg (4 / 3) c hc x
  have hb0 := detect_wNorm_nonneg bStar c hc x
  have hL : sc.Lfun s ≤ max sc.lamOp 0 * max Ac 1 ^ (2 + dExp) := by
    unfold Schedule.Lfun
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow hA0.le (hAc.trans (le_max_left _ _))
      (by linarith)) (Real.rpow_nonneg hA0.le _) (le_max_right _ _)
  have hQ0 : 0 ≤ ∑ a ∈ Q, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have hM : (∑ a ∈ Q, c a) ^ (dExp / 4) ≤ max KV 0 ^ (dExp / 4) :=
    Real.rpow_le_rpow hQ0 (hQ.trans (le_max_left _ _)) (by linarith)
  have hAd : sc.A s ^ (-dExp) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)
  have hΛ : sc.Lam c s x ≤ (max KV 0 ^ (dExp / 4) + 1) * wNorm (4 / 3) c x := by
    unfold Schedule.Lam
    have h1 := (smooth_holder_bstar hc Q x hx).trans (mul_le_mul_of_nonneg_right hM hw0)
    have h2 : sc.A s ^ (-dExp) * wNorm (4 / 3) c x ≤ wNorm (4 / 3) c x := by
      nlinarith
    linarith
  have hΛ0 : 0 ≤ sc.Lam c s x := by
    unfold Schedule.Lam
    have := Real.rpow_nonneg hA0.le (-dExp)
    positivity
  calc sc.Lfun s * sc.Lam c s x
      ≤ (max sc.lamOp 0 * max Ac 1 ^ (2 + dExp)) * ((max KV 0 ^ (dExp / 4) + 1) *
          wNorm (4 / 3) c x) := mul_le_mul hL hΛ hΛ0 (by
            have := Real.rpow_nonneg (show (0 : ℝ) ≤ max Ac 1 by positivity) (2 + dExp)
            have := le_max_right sc.lamOp 0
            positivity)
    _ = _ := by ring

omit [NeZero l] in
/-- `(3 + r)^k ≤ 6^k(1 + r^k)` for `r ≥ 0`. -/
private theorem smooth_three_add_pow {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (3 + r) ^ k ≤ 6 ^ k * (1 + r ^ k) := by
  have h1 : (3 + r) ^ k ≤ (2 * max 3 r) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left 3 r, le_max_right 3 r]) k
  have h2 : max 3 r ^ k ≤ 3 ^ k + r ^ k := by
    rcases le_total 3 r with h | h
    · rw [max_eq_right h]
      linarith [pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) k]
    · rw [max_eq_left h]
      linarith [pow_nonneg hr k]
  have h3 : (2 : ℝ) ^ k * r ^ k ≤ 6 ^ k * r ^ k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (pow_nonneg hr k)
  have e : (6 : ℝ) ^ k = 2 ^ k * 3 ^ k := by rw [← mul_pow]; norm_num
  calc (3 + r) ^ k ≤ (2 * max 3 r) ^ k := h1
    _ = 2 ^ k * max 3 r ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (3 ^ k + r ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 6 ^ k * (1 + r ^ k) := by
        rw [mul_add, ← e]
        linarith

/-! ### The family of rectangles -/

/-- A nonempty rectangle with corners among the cut points is a rectangle of the cut torus. -/
private theorem smooth_isRect {cut : Finset ℕ} {R : Finset (Site l)}
    (hR : R ∈ cutRects (l := l) cut) (hne : R.Nonempty) : IsRect R := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hR
  obtain ⟨a, ha⟩ := hne
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have h1 := ZMod.val_lt a.1
  have h2 := ZMod.val_lt a.2
  refine ⟨q.1.1, q.2.1, min q.1.2 l - q.1.1, min q.2.2 l - q.2.1, by omega, by omega, by omega,
    by omega, ?_⟩
  ext b
  have h3 := ZMod.val_lt b.1
  have h4 := ZMod.val_lt b.2
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The local tests on all rectangles of the cut torus contain the tests on the family. -/
private theorem smooth_of_localTests {sc : Schedule} {d : RespData l} {s C₀ θ : ℝ}
    (cut : Finset ℕ) (h : LocalTests sc d s C₀ θ) :
    LocalTestsOn (cutRects cut) sc d s C₀ θ := by
  intro R hR hadm x hx M hM
  rcases R.eq_empty_or_nonempty with rfl | hne
  · have e : x = 0 := funext fun a => hx a (Finset.notMem_empty a)
    subst e
    have h0 : sc.Lam d.mass s (0 : Site l → ℂ) = 0 := by
      unfold Schedule.Lam
      rw [smooth_wNorm_zero smooth_bStar_pos, smooth_wNorm_zero (by norm_num), mul_zero, add_zero]
    rw [h0, mul_zero]
    refine ⟨?_, fun m _ => ?_⟩
    · rw [Matrix.mulVec_zero, smooth_wNorm_zero (by norm_num)]
    · exact (detect_wNorm_zero_vec d.mass M _).le
  · exact h R (smooth_isRect hR hne) hadm x hx M hM

/-! ### The consequences of the tests -/

/-- §15.5 [sub:continuation-5]: the local tests improve the global bound `A²` to
`(ε₀^{1/3} + Cλ_op(1 + ε₀^{−σ/3}))A²`, `σ = 1/20`, with `C` from `k` and `δ`. -/
theorem smooth_global (δ : ℝ) (k : ℕ) (hk : 600 ≤ k) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ) (S : LegStop) (cut : Finset ℕ) (G : Spatial.CellGrid l) (C₀ ε₀ : ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → S.k = k → S.δ = δ → 0 < S.lam → 1 ≤ S.Amp →
      5 ≤ C₀ → 0 < ε₀ → ε₀ < 1 → G.Comparable (1 / 2) 2 (ellOf (stateData' H0 E γ p)) →
      (∀ I, cellSet G I ∈ cutRects (l := l) cut) →
      LocalTestsOn (cutRects cut) S.sc (stateData' H0 E γ p) p.2 C₀ 1 →
      GlobalNorm (stateData' H0 E γ p) (S.Amp ^ 2) →
      GlobalNorm (stateData' H0 E γ p)
        ((ε₀ ^ (1 / 3 : ℝ) + C * S.lam * (1 + ε₀ ^ (-dExp / 3))) * S.Amp ^ 2) := by
  obtain ⟨B₀, hB₀, hgs⟩ := probe_globalSmoothing (1 / 2) 2 δ k ⟨by norm_num, by norm_num⟩
    (by omega) hδ
  refine ⟨B₀, hB₀, fun l _ H0 E γ p S cut G C₀ ε₀ hH hγ hp hSk hSδ hl hA hC₀ hε hε1 hG hR hT hN =>
    ?_⟩
  set d := stateData' H0 E γ p with hd
  have hh : 0 < d.h := smooth_h_pos H0 E hγ p
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (smooth_y_pos hH hγ hp a) 2)
  have hward := globalSmoothing_ward' hH hγ hp S.Amp (by linarith) (hN d.C (Set.mem_insert _ _))
  intro M hM x
  refine hgs l d G M S.Amp S.lam ε₀ hh hmass hG hA hl hε hε1 (hward M hM) (fun I J y => ?_) x
  set B := cellSet G I with hBdef
  set x' := restrictTo B y with hx'
  have hadm : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ := fun a ha b hb =>
    (smooth_cell_diam d hh hG I a ha b hb).trans (by linarith)
  obtain ⟨h1, h2⟩ := hT B (hR I) hadm x' (smooth_restrict_supp _ y) M hM
  rw [one_mul] at h1
  have h2k : wNorm 4 d.mass (fun z => (((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (M *ᵥ x') z) ≤
      S.sc.Lfun p.2 * S.sc.Lam d.mass p.2 x' := by
    have h := h2 k (Finset.mem_singleton.2 hSk.symm)
    have e : S.sc.dw k p.2 = δ := hSδ
    rwa [e, one_mul] at h
  have hL : 0 ≤ S.sc.Lfun p.2 * S.sc.Lam d.mass p.2 x' :=
    smooth_LLam_nonneg S (fun a => (hmass a).le) p.2 hl hA x'
  set Dd := ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b with hDd
  have hmain : wNorm 4 d.mass (restrictTo (cellSet G J) (M *ᵥ x')) ≤
      S.sc.Lfun p.2 * (1 / max 1 ((δ * Dd) ^ k)) * S.sc.Lam d.mass p.2 x' := by
    have hDd0 : 0 ≤ Dd :=
      Real.iInf_nonneg fun a => Real.iInf_nonneg fun b => detect_rho_nonneg d _ _
    have hw0 : 0 ≤ (δ * Dd) ^ k := pow_nonneg (mul_nonneg hδ.le hDd0) k
    rcases le_or_gt ((δ * Dd) ^ k) 1 with hw | hw
    · rw [max_eq_left hw, div_one, mul_one]
      exact (detect_wNorm_restrict 4 (by norm_num) _ hmass _ _).trans h1
    · rw [max_eq_right hw.le]
      have hBne : B.Nonempty := smooth_cell_nonempty hG I
      have hρB : ∀ z, G.cell z = J → Dd ≤ rhoSet d B z := by
        intro z hz
        rw [rhoSet, dite_eq_left hBne]
        refine Finset.le_inf' _ _ fun b hb => ?_
        have hbI : G.cell b = I := (Finset.mem_filter.1 hb).2
        rw [detect_rho_comm]
        exact (ciInf_le (Set.finite_range _).bddBelow (⟨b, hbI⟩ : {a // G.cell a = I})).trans
          (ciInf_le (Set.finite_range _).bddBelow (⟨z, hz⟩ : {b // G.cell b = J}))
      have hw' : 0 < (δ * Dd) ^ k := by linarith
      have hpt : ∀ z, ‖restrictTo (cellSet G J) (M *ᵥ x') z‖ ≤
          ‖(((1 / (δ * Dd) ^ k : ℝ)) : ℂ) *
            ((((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (M *ᵥ x') z)‖ := by
        intro z
        unfold restrictTo
        split_ifs with hz
        · have hzJ : G.cell z = J := (Finset.mem_filter.1 hz).2
          have h3 : (δ * Dd) ^ k ≤ (δ * rhoSet d B z) ^ k :=
            pow_le_pow_left₀ (mul_nonneg hδ.le hDd0)
              (mul_le_mul_of_nonneg_left (hρB z hzJ) hδ.le) k
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hw'), abs_of_nonneg (hw0.trans h3),
            ← mul_assoc]
          refine le_mul_of_one_le_left (norm_nonneg _) ?_
          rw [one_div, le_inv_mul_iff₀ hw', mul_one]
          exact h3
        · rw [norm_zero]
          exact norm_nonneg _
      calc wNorm 4 d.mass (restrictTo (cellSet G J) (M *ᵥ x'))
          ≤ wNorm 4 d.mass (fun z => (((1 / (δ * Dd) ^ k : ℝ)) : ℂ) *
              ((((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (M *ᵥ x') z)) :=
            detect_wNorm_mono 4 (by norm_num) _ hmass _ _ hpt
        _ = 1 / (δ * Dd) ^ k * wNorm 4 d.mass (fun z =>
              (((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (M *ᵥ x') z) := by
            rw [detect_wNorm_smul 4 (by norm_num) _ hmass, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (one_div_pos.2 hw')]
        _ ≤ 1 / (δ * Dd) ^ k * (S.sc.Lfun p.2 * S.sc.Lam d.mass p.2 x') :=
            mul_le_mul_of_nonneg_left h2k (one_div_pos.2 hw').le
        _ = _ := by ring
  exact hmain

/-- §15.5 [sub:continuation-5]: the local tests on the family give the weighted bound of (15.1)
[eq:F35] on every comparable partition, by splitting the input over the cells of the family. -/
theorem smooth_cells (κm κp KV C₀ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hC₀ : 5 ≤ C₀) (k : ℕ)
    (δ lam Ac : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (S : LegStop) (d : RespData l) (s : ℝ)
      (cut : Finset ℕ) (G G' : Spatial.CellGrid l), S.k = k → S.δ = δ → S.lam = lam →
      1 ≤ S.Amp → S.Amp ≤ Ac → 0 < d.h → (∀ a, 0 < d.mass a) →
      G.Comparable (1 / 2) 2 (ellOf d) → (∀ I, cellSet G I ∈ cutRects (l := l) cut) →
      G'.Comparable κm κp (ellOf d) → MassCap d KV →
      LocalTestsOn (cutRects cut) S.sc d s C₀ (1 / 2) → CellWeighted d k C G' := by
  obtain ⟨Cp, hCp, hcount⟩ := detect_cell_count (1 / 2) 2 κp ⟨by norm_num, by norm_num⟩
  set M₀ : ℝ := max lam 0 * max Ac 1 ^ (2 + dExp) * (max (KV * 2 ^ 2) 0 ^ (dExp / 4) + 1)
    with hM₀
  have hM0 : 0 ≤ M₀ := by
    have h1 : 0 ≤ max Ac 1 ^ (2 + dExp) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ max (KV * 2 ^ 2) 0 ^ (dExp / 4) := Real.rpow_nonneg (le_max_right _ _) _
    have h3 : 0 ≤ max lam 0 := le_max_right _ _
    positivity
  set K : ℝ := 6 ^ k * (1 + (δ ^ k)⁻¹) / 2 * M₀ with hK
  have hδk : 0 < δ ^ k := pow_pos hδ k
  have hK0 : 0 ≤ K := by
    have := inv_nonneg.2 hδk.le
    positivity
  refine ⟨Cp * K + 1, by positivity, ?_⟩
  intro l _ S d s cut G G' hSk hSδ hSlam hA1 hAc hh hmass hG hR hG' hV hT M hM U x
  set V := cellSet G' U with hVdef
  set xV := restrictTo V x with hxV
  have hVne : V.Nonempty := smooth_cell_nonempty hG' U
  have hVd : ∀ a ∈ V, ∀ b ∈ V, d.rho a b ≤ κp := smooth_cell_diam d hh hG' U
  set T := Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ V, G.cell b = I with hTdef
  have hTcard : (T.card : ℝ) ≤ Cp := by
    have h := hcount l d G V 1 hh hVne one_pos le_rfl hG fun a ha b hb => by
      rw [_root_.one_zpow, mul_one]
      exact hVd a ha b hb
    rwa [_root_.one_zpow, mul_one] at h
  have hdec : xV = ∑ I ∈ T, restrictTo (cellSet G I) xV := by
    funext a
    have e : ∀ I, restrictTo (cellSet G I) xV a = if G.cell a = I then xV a else 0 := fun I => by
      simp [restrictTo, cellSet]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun I _ => e I, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have ha : a ∉ V := fun ha => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, rfl⟩)
      exact smooth_restrict_supp V x a ha
  have hfun : (fun y => (((1 + rhoSet d V y) ^ k : ℝ) : ℂ) * (M *ᵥ xV) y) =
      fun y => ∑ I ∈ T, (((1 + rhoSet d V y) ^ k : ℝ) : ℂ) *
        (M *ᵥ restrictTo (cellSet G I) xV) y := by
    funext y
    conv_lhs => rw [hdec]
    rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  have hterm : ∀ I ∈ T, wNorm 4 d.mass (fun y => (((1 + rhoSet d V y) ^ k : ℝ) : ℂ) *
      (M *ᵥ restrictTo (cellSet G I) xV) y) ≤ K * wNorm (4 / 3) d.mass xV := by
    intro I hI
    obtain ⟨q, hqV, hqI⟩ := (Finset.mem_filter.1 hI).2
    set B := cellSet G I with hBdef
    set xI := restrictTo B xV with hxI
    have hqB : q ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hqI⟩
    have hBd : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ 2 := smooth_cell_diam d hh hG I
    have hadm : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ := fun a ha b hb =>
      (hBd a ha b hb).trans (by linarith)
    have hsupp : ∀ a ∉ B, xI a = 0 := smooth_restrict_supp B xV
    obtain ⟨h1, h2⟩ := hT B (hR I) hadm xI hsupp M hM
    have h2k : wNorm 4 d.mass (fun y => (((δ * rhoSet d B y) ^ k : ℝ) : ℂ) * (M *ᵥ xI) y) ≤
        1 / 2 * S.sc.Lfun s * S.sc.Lam d.mass s xI := by
      have h := h2 k (Finset.mem_singleton.2 hSk.symm)
      have e : S.sc.dw k s = δ := hSδ
      rwa [e] at h
    have h6 : (0 : ℝ) ≤ 6 ^ k := by positivity
    have h6δ : (0 : ℝ) ≤ 6 ^ k * (δ ^ k)⁻¹ := mul_nonneg h6 (inv_nonneg.2 hδk.le)
    have hpt : ∀ y, ‖(((1 + rhoSet d V y) ^ k : ℝ) : ℂ) * (M *ᵥ xI) y‖ ≤
        6 ^ k * ‖(M *ᵥ xI) y‖ + 6 ^ k * (δ ^ k)⁻¹ *
          ‖(((δ * rhoSet d B y) ^ k : ℝ) : ℂ) * (M *ᵥ xI) y‖ := by
      intro y
      have hr0 := detect_rhoSet_nonneg d B y
      have hV0 := detect_rhoSet_nonneg d V y
      have hρ : 1 + rhoSet d V y ≤ 3 + rhoSet d B y := by
        have := detect_rhoSet_cell d V B 2 q hqV hqB hBd y
        linarith
      have hp := (pow_le_pow_left₀ (by linarith) hρ k).trans (smooth_three_add_pow hr0 k)
      have e : (δ ^ k)⁻¹ * (δ * rhoSet d B y) ^ k = rhoSet d B y ^ k := by
        rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ hδk.ne', one_mul]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) k),
        abs_of_nonneg (pow_nonneg (mul_nonneg hδ.le hr0) k)]
      have hn := norm_nonneg ((M *ᵥ xI) y)
      calc (1 + rhoSet d V y) ^ k * ‖(M *ᵥ xI) y‖
          ≤ 6 ^ k * (1 + rhoSet d B y ^ k) * ‖(M *ᵥ xI) y‖ := mul_le_mul_of_nonneg_right hp hn
        _ = _ := by rw [← e]; ring
    have hc := detect_wNorm_comb d.mass hmass _ _ _ _ _ h6 h6δ hpt
    have hsum : wNorm 4 d.mass (fun y => (((1 + rhoSet d V y) ^ k : ℝ) : ℂ) * (M *ᵥ xI) y) ≤
        6 ^ k * (1 + (δ ^ k)⁻¹) * (1 / 2 * S.sc.Lfun s * S.sc.Lam d.mass s xI) := by
      calc _ ≤ _ := hc
        _ ≤ 6 ^ k * (1 / 2 * S.sc.Lfun s * S.sc.Lam d.mass s xI) +
              6 ^ k * (δ ^ k)⁻¹ * (1 / 2 * S.sc.Lfun s * S.sc.Lam d.mass s xI) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 h6) (mul_le_mul_of_nonneg_left h2k h6δ)
        _ = _ := by ring
    have hmassB : ∑ a ∈ B, d.mass a ≤ KV * 2 ^ 2 :=
      smooth_mass_le d hV one_le_two (fun a => (hmass a).le) q fun b hb => hBd q hqB b hb
    have hLL : S.sc.Lfun s * S.sc.Lam d.mass s xI ≤ M₀ * wNorm (4 / 3) d.mass xI := by
      have h := smooth_LLam_le S.sc hmass s (Ac := Ac) hA1 hAc B hmassB xI hsupp
      have e : S.sc.lamOp = lam := hSlam
      rwa [e] at h
    have h43 : wNorm (4 / 3) d.mass xI ≤ wNorm (4 / 3) d.mass xV :=
      detect_wNorm_restrict (4 / 3) (by norm_num) d.mass hmass B xV
    calc _ ≤ _ := hsum
      _ = 6 ^ k * (1 + (δ ^ k)⁻¹) / 2 * (S.sc.Lfun s * S.sc.Lam d.mass s xI) := by ring
      _ ≤ 6 ^ k * (1 + (δ ^ k)⁻¹) / 2 * (M₀ * wNorm (4 / 3) d.mass xV) :=
          mul_le_mul_of_nonneg_left (hLL.trans (mul_le_mul_of_nonneg_left h43 hM0))
            (div_nonneg (mul_nonneg h6 (add_nonneg zero_le_one (inv_nonneg.2 hδk.le)))
              zero_le_two)
      _ = K * wNorm (4 / 3) d.mass xV := by rw [hK]; ring
  have hx0 := detect_wNorm_nonneg (4 / 3) d.mass hmass xV
  rw [hfun]
  calc _ ≤ ∑ I ∈ T, wNorm 4 d.mass (fun y => (((1 + rhoSet d V y) ^ k : ℝ) : ℂ) *
        (M *ᵥ restrictTo (cellSet G I) xV) y) :=
        detect_wNorm_sum T 4 (by norm_num) d.mass hmass _
    _ ≤ ∑ _I ∈ T, K * wNorm (4 / 3) d.mass xV := Finset.sum_le_sum hterm
    _ = T.card * (K * wNorm (4 / 3) d.mass xV) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Cp * (K * wNorm (4 / 3) d.mass xV) :=
        mul_le_mul_of_nonneg_right hTcard (mul_nonneg hK0 hx0)
    _ ≤ (Cp * K + 1) * wNorm (4 / 3) d.mass xV := by nlinarith

/-- §15.2 [sub:continuation-2]: the tests on the current cells are among the tests on the admitted
rectangles, also at an overshoot. -/
theorem smooth_matrix (S : LegStop) (d : RespData l) (s C₀ θ : ℝ) (cut : Finset ℕ)
    (G : Spatial.CellGrid l) (hθ : θ ≤ 1) (hC₀ : 5 ≤ C₀) (hlam : 0 < S.lam) (hA : 1 ≤ S.Amp)
    (hh : 0 < d.h) (hG : G.Comparable (1 / 2) 2 (ellOf d))
    (hR : ∀ I, cellSet G I ∈ cutRects (l := l) cut)
    (hT : LocalTestsOn (cutRects cut) S.sc d s C₀ θ) (hJ : S.δ ^ (4 * S.k) * d.J (2 * S.k) ≤ 4)
    (hN : GlobalNorm d (S.Amp ^ 2)) : MatrixBounds S.sc d s G := by
  refine ⟨fun m hm => ?_, fun M hM => ⟨hN M hM, fun I x m hm => ?_⟩⟩
  · obtain rfl : m = S.k := Finset.mem_singleton.1 hm
    exact hJ
  · have hadm : ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ C₀ := fun a ha b hb =>
      (smooth_cell_diam d hh hG I a ha b hb).trans (by linarith)
    have h := (hT (cellSet G I) (hR I) hadm (restrictTo (cellSet G I) x)
      (smooth_restrict_supp _ x) M hM).2 m hm
    have hL := smooth_LLam_nonneg S (smooth_mass_nonneg d hh) s hlam hA
      (restrictTo (cellSet G I) x)
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left hL hθ

/-- §15.2 [sub:continuation-2]: at the entrance (15.1) [eq:F35] gives the incoming cell bounds, the
global bound `A²` and the local tests with half of their bound, for `A` large. -/
theorem smooth_start (κm κp C₀ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ) (hk : 600 ≤ k)
    (δ lam Ck : ℝ) (hδ : 0 < δ) (hlam : 0 < lam) :
    ∃ Cin As : ℝ, 0 ≤ Cin ∧ ∀ (l : ℕ) [NeZero l] (S : LegStop) (d : RespData l) (s : ℝ)
      (cut : Finset ℕ) (G G' : Spatial.CellGrid l), S.k = k → S.δ = δ → S.lam = lam →
      As ≤ S.Amp → 0 < d.h → (∀ a, 0 < d.mass a) → G.Comparable κm κp (ellOf d) →
      G'.Comparable (1 / 2) 2 (ellOf d) → EntranceHigh d k Ck G →
      InitCells S.sc d s G' Cin ∧ GlobalNorm d (S.Amp ^ 2) ∧
        LocalTestsOn (cutRects cut) S.sc d s C₀ (1 / 2) := by
  obtain ⟨Cin, As, hCin, H⟩ := highImprove_start κm κp C₀ hκ k hk δ lam Ck hδ hlam
  refine ⟨Cin, As, hCin, fun l _ S d s cut G G' hSk hSδ hSlam hAs hh hmass hG hG' hEH => ?_⟩
  have hord : S.sc.orders = {k} := congrArg (fun n : ℕ => ({n} : Finset ℕ)) hSk
  obtain ⟨h1, h2, h3⟩ := H l S.sc d s S.Amp G G' hSk hord (fun _ => hSδ) hSlam (fun _ => rfl)
    hAs hh hmass hG hG' hEH
  exact ⟨h1, h2, smooth_of_localTests cut h3⟩

end AndersonEdge
