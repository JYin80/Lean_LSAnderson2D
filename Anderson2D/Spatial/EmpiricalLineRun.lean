module

public import Anderson2D.Spatial.EmpiricalRun
public import Anderson2D.Spatial.EmpiricalStep
public import Anderson2D.Flow.RunHyp

/-!
# Line 1 of (6.23) on the run

The empirical bound of line 1 of (6.23) on the frozen process of a guard family along a random
base matrix, up to a stopping index, from the generic line and the rates of the root field.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

/-! ### Conversions -/

section Conv

variable {l : ℕ} [NeZero l]

/-- The torus has `L²` sites. -/
theorem empiricalLineRun_card : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- `‖1_U(ν − ν')‖₂²` in real and imaginary parts. -/
theorem empiricalLineRun_normsq (H0 : Matrix (Site l) (Site l) ℂ) (E γ s s' : ℝ)
    (Z Z' : Site l → ℝ) (U : Finset (Site l)) :
    ∑ b ∈ U, ‖rootField' H0 E γ (Z, s) b - rootField' H0 E γ (Z', s') b‖ ^ 2 =
      ∑ i ∈ U ×ˢ (Finset.univ : Finset Bool),
        (empiricalStep_F H0 E γ s i Z - empiricalStep_F H0 E γ s' i Z') ^ 2 := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_bool, empiricalStep_F, ite_true, Bool.false_eq_true, ite_false]
  have h := Complex.sq_norm_sub_sq_re (rootField' H0 E γ (Z, s) b - rootField' H0 E γ (Z', s') b)
  rw [Complex.sub_re, Complex.sub_im] at h
  linarith

/-- `ℓ = h^{−1/2} = 𝔪 e^{s/2}` at a state, `𝔪 = 1/γ`. -/
theorem empiricalLineRun_ellOf (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) : ellOf (stateData' H0 E γ p) = ellAt (1 / γ) p.2 := by
  unfold ellOf
  rw [empiricalStep_sqrt_h H0 E hγ p, one_div_one_div]

/-- On the guard with field cap `V`, the parts of `ν` are at most `V`. -/
theorem empiricalLineRun_capF {H0 : Matrix (Site l) (Site l) ℂ} {E γ q J Ac KV KI V : ℝ} {kI : ℕ}
    {n : ℕ} {g : GridNodes n} {k : ℕ} {Z : Site l → ℝ}
    (hZ : Z ∈ respGuardSet' H0 E γ q J Ac KV KI V kI g k) (i : Site l × Bool) :
    |empiricalStep_F H0 E γ (gridTime g k) i Z| ≤ V := by
  obtain ⟨hdom, -, hcap⟩ := hZ
  have hy : 0 < (rootField' H0 E γ (Z, gridTime g k) i.1).im := by
    obtain ⟨q', hq'⟩ := hdom.choose_spec
    unfold rootField'
    rw [dite_eq_left_of_eq_true (eq_true hdom)]
    exact hq'.1.2.2 i.1
  have h1 := hcap i.1
  change ‖rootField' H0 E γ (Z, gridTime g k) i.1‖ +
    1 / (rootField' H0 E γ (Z, gridTime g k) i.1).im ≤ V at h1
  have h2 : 0 < 1 / (rootField' H0 E γ (Z, gridTime g k) i.1).im := by positivity
  unfold empiricalStep_F
  split_ifs
  · linarith [Complex.abs_re_le_norm (rootField' H0 E γ (Z, gridTime g k) i.1)]
  · linarith [Complex.abs_im_le_norm (rootField' H0 E γ (Z, gridTime g k) i.1)]

/-- The mesh `N_g^{−(4A_F+41)}` times `N_g^{41}(N_g^{A_F})⁴` is `1`. -/
theorem empiricalLineRun_mesh {Ng AF : ℝ} (hN : 0 < Ng) :
    Ng ^ (-(4 * AF + 41)) * (Ng ^ 41 * (Ng ^ AF) ^ 4) = 1 := by
  have e : (Ng ^ AF) ^ 4 = Ng ^ (4 * AF) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    push_cast
    ring_nf
  have e2 : (Ng : ℝ) ^ (41 : ℕ) = Ng ^ (41 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e, e2, ← Real.rpow_add hN, ← Real.rpow_add hN]
  ring_nf
  exact Real.rpow_zero Ng

/-- The truncation level `x ≥ truncCap(d, n, N_g, 2A_F + 19)` gives
`e^{−x²/2} · 2nd N_g^{21}(N_g^{A_F})² ≤ 1`. -/
theorem empiricalLineRun_tail {d n : ℕ} {Ng AF x : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hN : 1 ≤ Ng)
    (hAF : 0 ≤ AF) (hx : truncCap d n Ng (2 * AF + 19) ≤ x) :
    Real.exp (-x ^ 2 / 2) * (2 * n * d * Ng ^ 21 * (Ng ^ AF) ^ 2) ≤ 1 := by
  have hN0 : 0 < Ng := by linarith
  have h2nd : (1 : ℝ) ≤ 2 * n * d := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hl1 := Real.log_nonneg h2nd
  have hl2 := Real.log_nonneg hN
  set T := 2 * Real.log (2 * n * d) + 2 * (2 * AF + 19 + 2) * Real.log Ng with hT
  have hT0 : 0 ≤ T := by positivity
  have hx2 : T ≤ x ^ 2 := by
    have h0 : 0 ≤ truncCap d n Ng (2 * AF + 19) := Real.sqrt_nonneg _
    have h1 := pow_le_pow_left₀ h0 hx 2
    unfold truncCap at h1
    rwa [Real.sq_sqrt hT0] at h1
  have e1 : (Ng ^ AF) ^ 2 = Ng ^ (2 * AF) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have e2 : (Ng : ℝ) ^ (21 : ℕ) = Ng ^ (21 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e3 : Real.exp ((2 * AF + 21) * Real.log Ng) = Ng ^ (21 : ℝ) * Ng ^ (2 * AF) := by
    rw [← Real.rpow_add hN0, Real.rpow_def_of_pos hN0]; ring_nf
  have e : 2 * n * d * Ng ^ 21 * (Ng ^ AF) ^ 2 =
      Real.exp (Real.log (2 * n * d) + (2 * AF + 21) * Real.log Ng) := by
    rw [Real.exp_add, Real.exp_log (by linarith), e3, e1, e2]
    ring
  rw [e, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  rw [hT] at hx2
  linarith

end Conv

/-! ### The pieces of a step along the run -/

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The real coordinates `(Re, Im)(ν_j − ν_0)` of the field increment along the run. -/
def empiricalLineRun_Xr (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : Site l × Bool) : ℝ :=
  empiricalStep_F (H0 ω) E γ (gridTime g (k₀ + j)) i (famSt g γ G x k₀ z₀ H0 ω j).2 -
    empiricalStep_F (H0 ω) E γ (gridTime g k₀) i (z₀ ω)

/-- The square sum `Z_j = Σ_{i ∈ U × {Re, Im}} X_i²` on the square `U = sqrW o R`. -/
def empiricalLineRun_Z (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (o : Site l) (R j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ∑ i ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool),
    empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω i ^ 2

/-- The coefficients `A_y = Σ_{i ∈ U × {Re, Im}} 2 X_i ∂_y F_i(Z_j)` of the linear term. -/
def empiricalLineRun_Apd (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (o : Site l) (R j : ℕ)
    (ω : GridSpace (Site l) n Ωs) (y : Site l) : ℝ :=
  ∑ i ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool),
    2 * empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω i *
      empiricalStep_pd (empiricalStep_F (H0 ω) E γ (gridTime g (k₀ + j + 1)) i)
        (famSt g γ G x k₀ z₀ H0 ω j).2 y

/-- The window of a step: `k₀ + j < n` and `ρ₀ ℓ_{k₀+j+1} ≤ R`. -/
def empiricalLineRun_win (γ ρ₀ : ℝ) (g : GridNodes n) (k₀ R j : ℕ) : Prop :=
  k₀ + j < n ∧ ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + j + 1)) ≤ R

/-- The coefficients of the linear term, kept on the active steps of the window where the
variance bound holds and set to `0` elsewhere. -/
def empiricalLineRun_a (Cs ρ₀ E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (o : Site l) (R j : ℕ)
    (ω : GridSpace (Site l) n Ωs) (y : Site l) : ℝ := by
  classical
  exact
    if empiricalLineRun_win γ ρ₀ g k₀ R j ∧ frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω ∧
      g.stepVarN γ (k₀ + j) * ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
        Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
          ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
    then empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y else 0

/-- The `ℱ_{k₀+j}`-measurable input `((H₀, Z_j, X_j), 1_{active})` of the centered step. -/
def empiricalLineRun_Y (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × (Site l × Bool → ℝ)) × ℝ :=
  by
  classical
  exact ((⟨H0 ω, hsym ω⟩, (famSt g γ G x k₀ z₀ H0 ω j).2,
    empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω),
    if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then 1 else 0)

/-- The Itô remainder `W(w)` of one step of the square sum, times the active indicator. -/
def empiricalLineRun_fW (E γ : ℝ) (g : GridNodes n) (x : ℝ) (k₀ : ℕ) (o : Site l) (R j : ℕ)
    (Y : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l × Bool → ℝ)) × ℝ) (w : Site l → ℝ) : ℝ :=
  Y.2 * empiricalStep_W (sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool))
    (empiricalStep_F Y.1.1.val E γ (gridTime g (k₀ + j + 1))) Y.1.2.1 Y.1.2.2
    (fun y => ∑ i ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool), 2 * Y.1.2.2 i *
      empiricalStep_pd (empiricalStep_F Y.1.1.val E γ (gridTime g (k₀ + j + 1)) i) Y.1.2.1 y)
    (g.stepVarN γ (k₀ + j)) x w

/-- The centered step `W(ξ_{k₀+j}) − 𝔼 W` on the window, `0` elsewhere. -/
def empiricalLineRun_dd (ρ₀ E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact
    if empiricalLineRun_win γ ρ₀ g k₀ R j then
      empiricalLineRun_fW E γ g x k₀ o R j (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω)
          (drawAt ω (k₀ + j)) -
        ∫ w, empiricalLineRun_fW E γ g x k₀ o R j
          (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w ∂stdGauss (Site l)
    else 0

/-- The rest `Z_{j+1} − Z_j − (linear term) − (centered step)` of one step. -/
def empiricalLineRun_Q (Cs ρ₀ E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R (j + 1) ω -
    empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω -
    boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
      (∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y * drawAt ω (k₀ + j) y) -
    empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω

/-- The drift rate `max(−r, min(r, Q/Δ))`, `r = C_s(R² + √Z_j R)/𝔪`, on the window. -/
def empiricalLineRun_dr (Cs ρ₀ E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact
    if empiricalLineRun_win γ ρ₀ g k₀ R j then
      max (-(Cs * ((R : ℝ) ^ 2 + Real.sqrt (empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω) * R) /
          (1 / γ)))
        (min (Cs * ((R : ℝ) ^ 2 + Real.sqrt (empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω) * R) /
          (1 / γ))
          (empiricalLineRun_Q Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω /
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))))
    else 0

/-- The error `Q − Δ · (drift rate)` of one step, on the window. -/
def empiricalLineRun_ee (Cs ρ₀ E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact
    if empiricalLineRun_win γ ρ₀ g k₀ R j then
      empiricalLineRun_Q Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω -
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
          empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω
    else 0

end Run

/-! ### Measurability along the run -/

section RunMeas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E γ : ℝ} {g : GridNodes n} {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ}
  {k₀ : ℕ} {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
  {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}

/-- The base matrix, the run state, the start and the active event are `ℱ_{k₀+j}`-measurable. -/
theorem empiricalLineRun_state_meas (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (j : ℕ) :
    Measurable[gridPast (k₀ + j)]
        (fun ω => (⟨H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H})) ∧
      Measurable[gridPast (k₀ + j)] (fun ω => (famSt g γ G x k₀ z₀ H0 ω j).2) ∧
      Measurable[gridPast (k₀ + j)] z₀ ∧
      MeasurableSet[gridPast (k₀ + j)] {ω | frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω} := by
  have hmono : gridPast (ι := Site l) (n := n) (Ωs := Ωs) k₀ ≤ gridPast (k₀ + j) :=
    gridPast_mono (Nat.le_add_right k₀ j)
  have hθ : Measurable[gridPast k₀]
      (fun ω => (⟨H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H})) :=
    hH0.subtype_mk
  obtain ⟨h1, h2⟩ := empiricalStep_adapted g γ
    (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) k => G t.val k) hGm x k₀ _ hθ z₀ hz₀ j
  exact ⟨hθ.mono hmono le_rfl, h1, hz₀.mono hmono le_rfl, h2⟩

/-- The coordinates `X_j` are `ℱ_{k₀+j}`-measurable. -/
theorem empiricalLineRun_Xr_meas (hγ : 0 < γ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (j : ℕ) (i : Site l × Bool) :
    Measurable[gridPast (k₀ + j)] fun ω => empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω i := by
  obtain ⟨hθ, hζ, hz, -⟩ := empiricalLineRun_state_meas (g := g) (γ := γ) (x := x) hsym hH0 hz₀
    hGm j
  have h1 := (empiricalStep_F_meas (E := E) hγ (gridTime g (k₀ + j)) i).comp (hθ.prodMk hζ)
  have h2 := (empiricalStep_F_meas (E := E) hγ (gridTime g k₀) i).comp (hθ.prodMk hz)
  have h3 := h1.sub h2
  unfold empiricalLineRun_Xr
  exact h3

/-- The square sums `Z_j` are `ℱ_{k₀+j}`-measurable. -/
theorem empiricalLineRun_Z_meas (hγ : 0 < γ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (o : Site l) (R j : ℕ) :
    Measurable[gridPast (k₀ + j)] fun ω => empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω := by
  have h : ∀ i, Measurable[gridPast (k₀ + j)]
      fun ω => empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω i ^ 2 := fun i =>
    (empiricalLineRun_Xr_meas hγ hsym hH0 hz₀ hGm j i).pow_const 2
  unfold empiricalLineRun_Z
  exact Finset.measurable_sum _ fun i _ => h i

/-- The coefficients `A_y` are `ℱ_{k₀+j}`-measurable. -/
theorem empiricalLineRun_Apd_meas (hγ : 0 < γ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (o : Site l) (R j : ℕ) (y : Site l) :
    Measurable[gridPast (k₀ + j)] fun ω => empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y := by
  obtain ⟨hθ, hζ, -, -⟩ := empiricalLineRun_state_meas (g := g) (γ := γ) (x := x) hsym hH0 hz₀
    hGm j
  have h : ∀ i, Measurable[gridPast (k₀ + j)] fun ω =>
      2 * empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω i *
        empiricalStep_pd (empiricalStep_F (H0 ω) E γ (gridTime g (k₀ + j + 1)) i)
          (famSt g γ G x k₀ z₀ H0 ω j).2 y := fun i => by
    have h2 := (empiricalStep_pd_meas (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) Z =>
      empiricalStep_F t.val E γ (gridTime g (k₀ + j + 1)) i Z)
      (empiricalStep_F_meas (E := E) hγ (gridTime g (k₀ + j + 1)) i) y).comp
      (hθ.prodMk hζ)
    have h1 := empiricalLineRun_Xr_meas (E := E) (g := g) (x := x) hγ hsym hH0 hz₀ hGm j i
    exact (h1.const_mul 2).mul h2
  unfold empiricalLineRun_Apd
  exact Finset.measurable_sum _ fun i _ => h i

/-- The kept coefficients are `ℱ_{k₀+j}`-measurable. -/
theorem empiricalLineRun_a_meas (Cs ρ₀ : ℝ) (hγ : 0 < γ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (o : Site l) (R j : ℕ) (y : Site l) :
    Measurable[gridPast (k₀ + j)]
      fun ω => empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y := by
  classical
  obtain ⟨-, -, -, hact⟩ := empiricalLineRun_state_meas (g := g) (γ := γ) (x := x) hsym hH0 hz₀
    hGm j
  have hA2 : Measurable[gridPast (k₀ + j)] fun ω => g.stepVarN γ (k₀ + j) *
      ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 := by
    have h : ∀ y', Measurable[gridPast (k₀ + j)]
        fun ω => empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 := fun y' =>
      (empiricalLineRun_Apd_meas hγ hsym hH0 hz₀ hGm o R j y').pow_const 2
    exact (Finset.measurable_sum _ fun y' _ => h y').const_mul _
  have hZ := empiricalLineRun_Z_meas (E := E) (g := g) (x := x) hγ hsym hH0 hz₀ hGm o R j
  have hB : Measurable[gridPast (k₀ + j)] fun ω =>
      Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
        ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) :=
    (((hZ.const_mul Cs).mul_const _).div_const _).mul_const _
  have hset : MeasurableSet[gridPast (k₀ + j)] {ω | empiricalLineRun_win γ ρ₀ g k₀ R j ∧
      frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω ∧
      g.stepVarN γ (k₀ + j) * ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
        Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
          ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))} :=
    (MeasurableSet.const _).inter (hact.inter (measurableSet_le hA2 hB))
  have hApd := empiricalLineRun_Apd_meas (E := E) (g := g) (x := x) hγ hsym hH0 hz₀ hGm o R j y
  unfold empiricalLineRun_a
  exact Measurable.ite hset hApd measurable_const

/-- The input `Y_j` of the centered step is `ℱ_{k₀+j}`-measurable. -/
theorem empiricalLineRun_Y_meas (hγ : 0 < γ) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (j : ℕ) :
    Measurable[gridPast (k₀ + j)] (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j) := by
  classical
  obtain ⟨hθ, hζ, -, hact⟩ := empiricalLineRun_state_meas (g := g) (γ := γ) (x := x) hsym hH0
    hz₀ hGm j
  have hX : Measurable[gridPast (k₀ + j)]
      (fun ω => empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω) :=
    (@measurable_pi_iff _ _ _ (gridPast (k₀ + j)) _ _).2 fun i =>
      empiricalLineRun_Xr_meas hγ hsym hH0 hz₀ hGm j i
  have hI : Measurable[gridPast (k₀ + j)]
      (fun ω => if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then (1 : ℝ) else 0) :=
    Measurable.ite hact measurable_const measurable_const
  unfold empiricalLineRun_Y
  exact (hθ.prodMk (hζ.prodMk hX)).prodMk hI

/-- The integrand of the centered step is jointly Borel in its input and the draw. -/
theorem empiricalLineRun_fW_meas (hγ : 0 < γ) (o : Site l) (R j : ℕ) :
    Measurable (Function.uncurry (empiricalLineRun_fW (n := n) E γ g x k₀ o R j)) := by
  have hA : ∀ y, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) × (Site l × Bool → ℝ) =>
      ∑ i ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool), 2 * p.2.2 i *
        empiricalStep_pd (empiricalStep_F p.1.val E γ (gridTime g (k₀ + j + 1)) i) p.2.1 y := by
    intro y
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) × (Site l × Bool → ℝ) => p.2.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    have h4 : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) × (Site l × Bool → ℝ) => (p.1, p.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2 := (empiricalStep_pd_meas (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) Z =>
      empiricalStep_F t.val E γ (gridTime g (k₀ + j + 1)) i Z)
      (empiricalStep_F_meas (E := E) hγ (gridTime g (k₀ + j + 1)) i) y).comp h4
    exact (h1.const_mul 2).mul h2
  have hW := empiricalStep_W_meas (sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool))
    (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) i Z =>
      empiricalStep_F t.val E γ (gridTime g (k₀ + j + 1)) i Z)
    (fun i => empiricalStep_F_meas (E := E) hγ (gridTime g (k₀ + j + 1)) i) _ hA
    (g.stepVarN γ (k₀ + j)) x
  have h3 : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) × (Site l × Bool → ℝ)) × ℝ) × (Site l → ℝ) => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h5 : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) × (Site l × Bool → ℝ)) × ℝ) × (Site l → ℝ) => q.1.2 :=
    measurable_snd.comp measurable_fst
  have h6 := h5.mul (hW.comp h3)
  convert h6 using 1
  funext q
  rcases q with ⟨Y, w⟩
  rfl

end RunMeas

/-! ### The run on its active steps -/

section RunActive

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
  {E γ : ℝ} {g : GridNodes n} {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ}
  {k₀ : ℕ} {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
  {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}

/-- From an active node the run takes the frozen step `Z_{j+1} = Z_j + 1_{|ξ| ≤ x} √v ξ`. -/
theorem empiricalLineRun_next {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω) :
    (famSt g γ G x k₀ z₀ H0 ω (j + 1)).2 = empiricalStep_st (g.stepVarN γ (k₀ + j)) x
      (famSt g γ G x k₀ z₀ H0 ω j).2 (drawAt ω (k₀ + j)) := by
  classical
  unfold famSt empiricalStep_st
  by_cases hb : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
  · rw [empiricalStep_move g γ _ x k₀ z₀ ω j hact hb]
    exact (ite_eq_left (show drawAt ω (k₀ + j) ∈ gaussFreezeSet x from hb)).symm
  · rw [empiricalStep_stay g γ _ x k₀ z₀ ω j (fun h => hb h.2)]
    exact (ite_eq_right (show drawAt ω (k₀ + j) ∉ gaussFreezeSet x from hb)).symm

/-- At an active node the start lies in the guard family at `k₀`. -/
theorem empiricalLineRun_start {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω) : z₀ ω ∈ G (H0 ω) k₀ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hact.2
  · exact (empiricalStep_alive g γ _ x k₀ z₀ ω j hact.1 0 hj).1.2

/-- At an active node the coordinates obey `|X_i| ≤ 2L²`. -/
theorem empiricalLineRun_Xr_le {q J Ac KV C8 : ℝ} {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hG : ∀ k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k)
    (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω) (i : Site l × Bool) :
    |empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω i| ≤ 2 * (l : ℝ) ^ 2 := by
  have h1 := empiricalLineRun_capF (hG _ hact.2) i
  have h2 := empiricalLineRun_capF (hG _ (empiricalLineRun_start hact)) i
  unfold empiricalLineRun_Xr
  calc _ ≤ |empiricalStep_F (H0 ω) E γ (gridTime g (k₀ + j)) i (famSt g γ G x k₀ z₀ H0 ω j).2| +
        |empiricalStep_F (H0 ω) E γ (gridTime g k₀) i (z₀ ω)| := abs_sub _ _
    _ ≤ (l : ℝ) ^ 2 + (l : ℝ) ^ 2 := add_le_add h1 h2
    _ = 2 * (l : ℝ) ^ 2 := by ring

/-- The caps on `Re ν_b`, `Im ν_b` give the caps on the parts `F_i`, `i ∈ Site × {Re, Im}`. -/
theorem empiricalLineRun_caps {Ng AF : ℝ}
    (hRe : ∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).re)
    (hIm : ∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).im)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) {Z : Site l → ℝ} (hZ : Z ∈ G (H0 ω) k)
    (i : Site l × Bool) :
    (∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (empiricalStep_F (H0 ω) E γ (gridTime g (k + 1)) i) Z' ∧
        ∀ j ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ j (empiricalStep_F (H0 ω) E γ (gridTime g (k + 1)) i) Z'‖ ≤
            Ng ^ AF) ∧
    |empiricalStep_F (H0 ω) E γ (gridTime g (k + 1)) i Z -
        empiricalStep_F (H0 ω) E γ (gridTime g k) i Z - (gridTime g (k + 1) - gridTime g k) *
          deriv (fun s => empiricalStep_F (H0 ω) E γ s i Z) (gridTime g k)| ≤
      Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
    |laplacianAt (empiricalStep_F (H0 ω) E γ (gridTime g (k + 1)) i) Z -
        laplacianAt (empiricalStep_F (H0 ω) E γ (gridTime g k) i) Z| ≤
      Ng ^ AF * (gridTime g (k + 1) - gridTime g k) := by
  rcases i with ⟨b, _ | _⟩
  · have e : ∀ s, empiricalStep_F (H0 ω) E γ s (b, false) =
        fun Z => (rootField' (H0 ω) E γ (Z, s) b).im := fun s => rfl
    simp only [e]
    exact hIm b ω k Z hZ
  · have e : ∀ s, empiricalStep_F (H0 ω) E γ s (b, true) =
        fun Z => (rootField' (H0 ω) E γ (Z, s) b).re := fun s => rfl
    simp only [e]
    exact hRe b ω k Z hZ

end RunActive

/-- In the guard at `k`, `ℓ_{k} ≤ L`, hence `ρ₀ ℓ_{k+1} ≤ L` when `Δ_k ≤ 1/2` and `ρ₀ ≤ 1/2`. -/
theorem empiricalLineRun_win_le {l : ℕ} [NeZero l] {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ}
    {E γ q J Ac KV KI V ρ₀ : ℝ} {kI : ℕ} {g : GridNodes n} {k : ℕ} {Z : Site l → ℝ}
    (hZ : Z ∈ respGuardSet' H0 E γ q J Ac KV KI V kI g k) (hγ : 0 < γ)
    (hΔ : gridTime g (k + 1) - gridTime g k ≤ 1 / 2) (hρ₁ : ρ₀ ≤ 1 / 2) :
    ellAt (1 / γ) (gridTime g k) ≤ l ∧ ρ₀ * ellAt (1 / γ) (gridTime g (k + 1)) ≤ l := by
  have hg := hZ.2.1.2.2.2.2.2
  have hs := empiricalStep_sqrt_h H0 E hγ (Z, gridTime g k)
  set h := (stateData' H0 E γ (Z, gridTime g k)).h with hh
  have hel : 0 < ellAt (1 / γ) (gridTime g k) := by
    unfold ellAt; positivity
  have hsq : 0 < Real.sqrt h := by rw [hs]; positivity
  have hh0 : 0 < h := Real.sqrt_pos.1 hsq
  have hinv : 1 / h = ellAt (1 / γ) (gridTime g k) ^ 2 := by
    have : h = Real.sqrt h ^ 2 := (Real.sq_sqrt hh0.le).symm
    rw [this, hs]
    field_simp
  have h1 : ellAt (1 / γ) (gridTime g k) ≤ l := by
    have h2 : ellAt (1 / γ) (gridTime g k) ^ 2 ≤ (l : ℝ) ^ 2 := by
      rw [← hinv]; exact hg
    exact (pow_le_pow_iff_left₀ hel.le (Nat.cast_nonneg l) (by norm_num)).1 h2
  refine ⟨h1, ?_⟩
  have he : ellAt (1 / γ) (gridTime g (k + 1)) =
      ellAt (1 / γ) (gridTime g k) * Real.exp ((gridTime g (k + 1) - gridTime g k) / 2) := by
    unfold ellAt
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hx2 : Real.exp ((gridTime g (k + 1) - gridTime g k) / 2) ≤ 2 :=
    empiricalStep_exp_le_two (by linarith [empiricalStep_time_mono g (Nat.le_succ k)])
  rw [he]
  calc ρ₀ * (ellAt (1 / γ) (gridTime g k) * Real.exp ((gridTime g (k + 1) - gridTime g k) / 2))
      ≤ (1 / 2) * (ellAt (1 / γ) (gridTime g k) * 2) :=
        mul_le_mul hρ₁ (mul_le_mul_of_nonneg_left hx2 hel.le) (by positivity) (by norm_num)
    _ = ellAt (1 / γ) (gridTime g k) := by ring
    _ ≤ l := h1

set_option maxHeartbeats 1000000 in
-- one proof term expands a step and closes all bounds of the step in a single context
/-- One step of the run at an active node of the window (§6.2.11): the centered integrand is
bounded, and the error `Q − Δ · (drift rate)` of the step is within the budget of the step, from
the expansion of one step of (6.23) and the rates (5.32),
(5.36); the extra `9/N_g^{17}` is dropped when the next state is in the family. -/
theorem empiricalLineRun_step (q J Ac KV C8 ρ₀ : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) :
    ∃ Cs C₁ : ℝ, 0 < Cs ∧ 0 < C₁ ∧ ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (Ng x AF : ℝ)
      (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (o : Site l) (R j : ℕ)
      (ω : GridSpace (Site l) n Ωs),
      0 < γ → γ ≤ 1 → 0 ≤ AF → 34 ≤ Ng → 2 * C₁ ^ 2 ≤ Ng → 4 * C₁ ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (4 * AF + 41) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ x → x ^ 2 ≤ Ng →
      (∀ k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).re) →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).im) →
      empiricalLineRun_win γ ρ₀ g k₀ R j → frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω →
      (∀ w, |empiricalLineRun_fW E γ g x k₀ o R j
          (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w| ≤
        2 * ((Fintype.card (Site l) : ℕ) : ℝ) * (2 * (2 * Ng) * Ng ^ AF + (Ng ^ AF) ^ 2) *
          (g.stepVarN γ (k₀ + j) * x ^ 2)) ∧
      |empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤
        14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 +
          11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 + 1 / (n * Ng ^ 17) + 9 / Ng ^ 17 ∧
      ((famSt g γ G x k₀ z₀ H0 ω (j + 1)).2 ∈ G (H0 ω) (k₀ + j + 1) →
        |empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤
          14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 +
            11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 + 1 / (n * Ng ^ 17)) := by
  obtain ⟨Cs, C₁, hCs, hC₁, hone⟩ := empiricalStep_one q J Ac KV C8 ρ₀ hq hJ hA hρ₀ (by linarith)
  refine ⟨Cs, C₁, hCs, hC₁, ?_⟩
  intro l _ E γ n Ωs _ g Ng x AF k₀ z₀ H0 hsym G o R j ω hγ hγ1 hAF hN34 hC1 hC2 hlN hmesh hx
    hxt hxN hG hRe hIm hwin hact
  classical
  have hkn : k₀ + j < n := hwin.1
  -- sizes
  have hN1 : 1 ≤ Ng := by linarith
  have hNpos : 0 < Ng := by linarith
  set d : ℝ := ((Fintype.card (Site l) : ℕ) : ℝ) with hd
  have hdl : d = (l : ℝ) ^ 2 := empiricalLineRun_card
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hd1 : 1 ≤ d := by rw [hdl]; exact one_le_pow₀ hl1
  have hdN : d ≤ Ng := by rw [hdl]; exact hlN
  set Pw : ℝ := Ng ^ AF with hPw
  have hP : 1 ≤ Pw := Real.one_le_rpow hN1 hAF
  set Δ := gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) with hΔ
  set v := g.stepVarN γ (k₀ + j) with hv
  have hΔpos : 0 < Δ := sub_pos.2 (empiricalStep_time_lt g (Nat.lt_succ_self _) hkn)
  have hmesh' : Δ * (Ng ^ 41 * Pw ^ 4) ≤ 1 := by
    have h1 := empiricalStep_step_le_mesh g (k₀ + j)
    have h2 : g.mesh ≤ Ng ^ (-(4 * AF + 41)) := hmesh
    calc Δ * (Ng ^ 41 * Pw ^ 4) ≤ Ng ^ (-(4 * AF + 41)) * (Ng ^ 41 * Pw ^ 4) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 := empiricalLineRun_mesh hNpos
  have hvΔ : 0 ≤ v ∧ v ≤ Δ := by
    obtain ⟨h1, h2⟩ := empiricalStep_stepVar_le g hγ.le (k₀ + j)
    exact ⟨h1, h2.trans (mul_le_of_le_one_left hΔpos.le hγ1)⟩
  obtain ⟨hΔ12, hs1, hs2, hs3⟩ := empiricalStep_small hN34 hP hd1 hdN hx hxN hvΔ.1 hvΔ.2 hmesh'
    hC₁ hC1 hC2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hcard1 : 1 ≤ Fintype.card (Site l) := Nat.one_le_cast.1 hd1
  have htail := empiricalLineRun_tail (show 1 ≤ n by omega) hcard1 hN1 hAF hxt
  obtain ⟨herr1, herr2⟩ := empiricalStep_err hN34 hP hd1 hdN hx hxN hvΔ.1 hvΔ.2 hmesh' hn1 htail
  -- the state and its caps
  set ζ := (famSt g γ G x k₀ z₀ H0 ω j).2 with hζ
  set w := drawAt ω (k₀ + j) with hw
  set S := sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool) with hS
  set X := empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω with hX
  set F1 := empiricalStep_F (H0 ω) E γ (gridTime g (k₀ + j + 1)) with hF1
  set F0 := empiricalStep_F (H0 ω) E γ (gridTime g (k₀ + j)) with hF0
  have hcapall := empiricalLineRun_caps hRe hIm ω (k₀ + j) hact.2
  have hXb : ∀ i ∈ S, |X i| ≤ 2 * Ng := fun i _ =>
    (empiricalLineRun_Xr_le hG hact i).trans (by linarith)
  have hζg := hG (k₀ + j) hact.2
  have H := hone l (H0 ω) (hsym ω) E γ n g (k₀ + j) x Pw (2 * Ng) ((l : ℝ) ^ 2) ((l : ℝ) ^ 2)
    o R ζ w X hγ hγ1 hkn hΔ12 hx (by linarith) hs1 hs2 hs3 hζg hXb (fun i => (hcapall i).1)
    (fun i => (hcapall i).2.1) (fun i => (hcapall i).2.2) hwin.2
  obtain ⟨hWb, hLin, hQ⟩ := H
  dsimp only at hQ
  obtain ⟨hQ1, hQ2⟩ := hQ
  -- the coefficients and the centered step
  have hdiff : ∀ i, DifferentiableAt ℝ (F1 i) ζ := fun i =>
    (((hcapall i).1 ζ (Metric.mem_closedBall_self (by positivity))).1).differentiableAt
      (by norm_num)
  have hApdA : ∀ y, empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y =
      empiricalStep_A S F1 ζ X y := fun y => by
    unfold empiricalLineRun_Apd empiricalStep_A
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [empiricalStep_pd_eq (hdiff i)]
  have hY : empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω = ((⟨H0 ω, hsym ω⟩, ζ, X), 1) := by
    simp only [empiricalLineRun_Y, hact, ite_true]
    rfl
  have hfW : ∀ w', empiricalLineRun_fW E γ g x k₀ o R j
      (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w' =
      empiricalStep_W S F1 ζ X (empiricalStep_A S F1 ζ X) v x w' := fun w' => by
    rw [hY]
    have e : (fun y => empiricalStep_A S F1 ζ X y) = empiricalStep_A S F1 ζ X := rfl
    rw [← e]
    simp only [← hApdA]
    simp only [empiricalLineRun_fW, one_mul]
    rfl
  refine ⟨fun w' => by rw [hfW]; exact hWb w', ?_⟩
  -- the rest of the step
  set ζ' := empiricalStep_st v x ζ w with hζ'
  have hnext : (famSt g γ G x k₀ z₀ H0 ω (j + 1)).2 = ζ' := empiricalLineRun_next hact
  set Zc := ∑ i ∈ S, X i ^ 2 with hZc
  set Wf := fun w' => empiricalStep_W S F1 ζ X (empiricalStep_A S F1 ζ X) v x w' with hWf
  set LA := boxInd x w * Real.sqrt v * ∑ y, empiricalStep_A S F1 ζ X y * w y with hLA
  set La := boxInd x w * Real.sqrt v *
    ∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y * w y with hLa
  set Qr := (∑ i ∈ S, (X i + (F1 i ζ' - F0 i ζ)) ^ 2) - Zc - LA -
    (Wf w - ∫ w', Wf w' ∂stdGauss (Site l)) with hQr
  set rr := Cs * ((R : ℝ) ^ 2 + Real.sqrt Zc * R) / (1 / γ) with hrr
  set errG := 4 * d * (2 * Ng) * (Pw * taylorErr d v x + (d + 2) * Pw * Δ ^ 2) +
    4 * d * (d + 2) ^ 2 * Pw ^ 2 * Δ ^ 2 + 4 * d * Pw ^ 2 * Real.sqrt v * x * (d + 2) * Δ +
    8 * d ^ 2 * Pw ^ 2 * v ^ 2 * x ^ 2 + 4 * d * Pw ^ 2 * (v * x ^ 2) ^ 2 with herrG
  set e := 14 * Δ / Ng ^ 18 + 11 * v / Ng ^ 17 + 1 / (n * Ng ^ 17) with he
  have hQ1' : |Qr| ≤ Δ * rr + errG + 4 * d ^ 2 * Pw ^ 2 * v := hQ1
  have hLin' : |LA| ≤ 4 * d ^ 2 * (2 * Ng) * Pw * Real.sqrt v * x := hLin
  have hZ1 : empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R (j + 1) ω =
      ∑ i ∈ S, (X i + (F1 i ζ' - F0 i ζ)) ^ 2 := by
    unfold empiricalLineRun_Z
    refine Finset.sum_congr rfl fun i _ => ?_
    have e0 : X i = F0 i ζ - empiricalStep_F (H0 ω) E γ (gridTime g k₀) i (z₀ ω) := rfl
    have e1 : empiricalLineRun_Xr E γ g G x k₀ z₀ H0 (j + 1) ω i =
        F1 i ζ' - empiricalStep_F (H0 ω) E γ (gridTime g k₀) i (z₀ ω) := by
      unfold empiricalLineRun_Xr
      rw [hnext]
      rfl
    rw [e1, e0]
    ring
  have hdd : empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω =
      Wf w - ∫ w', Wf w' ∂stdGauss (Site l) := by
    simp only [empiricalLineRun_dd, hwin, ite_true, hfW]
    rfl
  have hQeq : empiricalLineRun_Q Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω = Qr + LA - La := by
    have hZ0 : empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω = Zc := rfl
    unfold empiricalLineRun_Q
    rw [hZ1, hdd, hZ0]
    ring
  have hee : empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω =
      empiricalLineRun_Q Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω - Δ * max (-rr)
        (min rr (empiricalLineRun_Q Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω / Δ)) := by
    simp only [empiricalLineRun_ee, empiricalLineRun_dr, hwin, ite_true]
    rfl
  have hrr : 0 ≤ rr := by positivity
  have he0 : 0 ≤ e := by
    have h1 : 0 ≤ 14 * Δ / Ng ^ 18 := div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ 11 * v / Ng ^ 17 := div_nonneg (by linarith [hvΔ.1]) (by positivity)
    have h3 : 0 ≤ 1 / ((n : ℝ) * Ng ^ 17) := by positivity
    linarith
  have hok_a : (g.stepVarN γ (k₀ + j) *
      ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
      Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
        ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) → La = LA := fun hok => by
    have ha : ∀ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y =
        empiricalStep_A S F1 ζ X y := fun y => by
      unfold empiricalLineRun_a
      rw [ite_eq_left ⟨hwin, hact, hok⟩]
      exact hApdA y
    simp only [hLa, hLA, ha]
  have hnok_a : ¬ (g.stepVarN γ (k₀ + j) *
      ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
      Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
        ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) → La = 0 := fun hok => by
    have ha : ∀ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y = 0 := fun y => by
      unfold empiricalLineRun_a
      exact ite_eq_right fun h => hok h.2.2
    simp only [hLa, ha, zero_mul, Finset.sum_const_zero, mul_zero]
  have h9a : 0 ≤ 4 * d ^ 2 * (2 * Ng) * Pw * Real.sqrt v * x := by positivity
  have h9b : 0 ≤ 4 * d ^ 2 * Pw ^ 2 * v := by have := hvΔ.1; positivity
  refine ⟨?_, fun hng => ?_⟩
  · rw [hee]
    refine empiricalStep_clip hΔpos hrr (by positivity) ?_
    rw [hQeq]
    by_cases hok : g.stepVarN γ (k₀ + j) *
        ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
        Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
          ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
    · rw [hok_a hok, add_sub_cancel_right]
      linarith
    · rw [hnok_a hok, sub_zero]
      calc |Qr + LA| ≤ |Qr| + |LA| := abs_add_le _ _
        _ ≤ _ := by linarith
  · have hg' : ζ' ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g (k₀ + j + 1) := by
      rw [← hnext]; exact hG _ hng
    obtain ⟨hok, hQ3⟩ := hQ2 hg'
    have hok' : g.stepVarN γ (k₀ + j) *
        ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
        Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
          ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) := by
      simp only [hApdA]
      exact hok
    have hQ3' : |Qr| ≤ Δ * rr + errG := hQ3
    rw [hee]
    refine empiricalStep_clip hΔpos hrr he0 ?_
    rw [hQeq, hok_a hok', add_sub_cancel_right]
    linarith

/-- The kept coefficients obey the variance bound of the generic line:
`v Σ_y a_y² ≤ C_s Z_j ℓ_j²/𝔪 · Δ`. -/
theorem empiricalLineRun_a_ok {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {Cs ρ₀ E γ : ℝ} {g : GridNodes n} {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)}
    {x : ℝ} {k₀ : ℕ} {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hCs : 0 ≤ Cs) (hγ : 0 < γ)
    (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    g.stepVarN γ (k₀ + j) * ∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y ^ 2 ≤
      Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
        ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) := by
  classical
  by_cases hC : empiricalLineRun_win γ ρ₀ g k₀ R j ∧ frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω ∧
      g.stepVarN γ (k₀ + j) * ∑ y', empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y' ^ 2 ≤
        Cs * empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω *
          ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
  · have ha : ∀ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y =
        empiricalLineRun_Apd E γ g G x k₀ z₀ H0 o R j ω y := fun y => by
      unfold empiricalLineRun_a
      exact ite_eq_left hC
    simp only [ha]
    exact hC.2.2
  · have ha : ∀ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y = 0 := fun y => by
      unfold empiricalLineRun_a
      exact ite_eq_right hC
    simp only [ha, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    have hZ : 0 ≤ empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hΔ := sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ (k₀ + j)))
    have : 0 ≤ ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 := sq_nonneg _
    have : 0 ≤ 1 / γ := by positivity
    positivity

/-- The budget of the errors along a run of `t ≤ n` steps: with step errors at most
`e_j = 14Δ_j/N^{18} + 11v_j/N^{17} + 1/(nN^{17})`, plus `9/N^{17}` at the last step,
`Σ Δ_j ≤ N`, `Σ v_j ≤ 1` and `N ≥ 35`, the total is at most `N^{−16}`. -/
theorem empiricalLineRun_budget {N : ℝ} {n t : ℕ} (hN : 35 ≤ N) (ht : t ≤ n) (Δ v u : ℕ → ℝ)
    (hsΔ : ∑ j ∈ Finset.range t, Δ j ≤ N)
    (hsv : ∑ j ∈ Finset.range t, v j ≤ 1)
    (hu : ∀ j, j + 1 < t → u j ≤ 14 * Δ j / N ^ 18 + 11 * v j / N ^ 17 + 1 / (n * N ^ 17))
    (hlast : ∀ j, j < t →
      u j ≤ 14 * Δ j / N ^ 18 + 11 * v j / N ^ 17 + 1 / (n * N ^ 17) + 9 / N ^ 17) :
    ∑ j ∈ Finset.range t, u j ≤ N ^ (-16 : ℝ) := by
  have hN0 : 0 < N := by linarith
  set e : ℕ → ℝ := fun j => 14 * Δ j / N ^ 18 + 11 * v j / N ^ 17 + 1 / (n * N ^ 17) with he
  have hsum : ∑ j ∈ Finset.range t, u j ≤ (∑ j ∈ Finset.range t, e j) + 9 / N ^ 17 := by
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      positivity
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : ∑ j ∈ Finset.range s, u j ≤ ∑ j ∈ Finset.range s, e j :=
        Finset.sum_le_sum fun j hj => hu j (by simp at hj; omega)
      have h2 := hlast s (by omega)
      simp only [he]
      linarith
  have he_sum : ∑ j ∈ Finset.range t, e j ≤ 26 / N ^ 17 := by
    have e1 : ∑ j ∈ Finset.range t, e j = 14 / N ^ 18 * (∑ j ∈ Finset.range t, Δ j) +
        11 / N ^ 17 * (∑ j ∈ Finset.range t, v j) + t * (1 / (n * N ^ 17)) := by
      simp only [he, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      congr 1
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have h1 : 14 / N ^ 18 * ∑ j ∈ Finset.range t, Δ j ≤ 14 / N ^ 18 * N :=
      mul_le_mul_of_nonneg_left hsΔ (by positivity)
    have h2 : 11 / N ^ 17 * ∑ j ∈ Finset.range t, v j ≤ 11 / N ^ 17 * 1 :=
      mul_le_mul_of_nonneg_left hsv (by positivity)
    have h3 : (t : ℝ) * (1 / (n * N ^ 17)) ≤ 1 / N ^ 17 := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, Nat.cast_zero, zero_mul]; positivity
      · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have htn : (t : ℝ) ≤ n := by exact_mod_cast ht
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact mul_le_mul_of_nonneg_right htn (by positivity)
    have h4 : 14 / N ^ 18 * N = 14 / N ^ 17 := by field_simp
    have h5 : 14 / N ^ 17 + 11 / N ^ 17 * 1 + 1 / N ^ 17 = 26 / N ^ 17 := by ring
    linarith
  have hpow : N ^ (-16 : ℝ) = 1 / N ^ 16 := by
    rw [Real.rpow_neg hN0.le, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have hfin : 26 / N ^ 17 + 9 / N ^ 17 ≤ 1 / N ^ 16 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : N ^ 17 = N * N ^ 16 := by ring
    rw [this]
    have : (0 : ℝ) < N ^ 16 := by positivity
    nlinarith
  rw [hpow]
  linarith

set_option maxHeartbeats 1000000 in
-- one proof term assembles all hypotheses of the generic line in a single context
/-- `spatial_empiricalLine_resp` with the root-domain hypothesis at alive nodes `≤ τ` asked on the
entrance event `A` only: line 1 of (6.23) for the increment `ν_t − ν_0`, outside
conditional probability `V^{−D₀}`. -/
theorem spatial_empiricalLine_resp' (q J Ac KV C8 ρ₀ D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) (hD0 : 0 < D0) :
    ∃ CD cvol : ℝ, 0 < CD ∧ 0 < cvol ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (4 * AF + 41) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ x → x ^ 2 ≤ Ng →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        p.2 ∈ G p.1.1 k}) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      1 + Real.log ((l : ℝ) ^ 2) ≤ cvol * (1 / γ) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      (∀ ω ∈ A, ∀ j ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω j).1 = true →
        ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ) →
      MeasurableSet[gridPast k₀] A →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).re) →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).im) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω t).1 = true ∧
        ∃ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf (famDat E γ g G x k₀ z₀ H0 ω t) ≤ R ∧
          CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) * R <
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ R,
              ‖(famDat E γ g G x k₀ z₀ H0 ω t).ν a - (famDat E γ g G x k₀ z₀ H0 ω 0).ν a‖ ^ 2)}
        D0 := by
  obtain ⟨Cs, C₁, hCs, hC₁, hstep⟩ := empiricalLineRun_step q J Ac KV C8 ρ₀ hq hJ hA hρ₀ hρ₁
  obtain ⟨CD, cvol, N0g, hCD, hcvol, hgen⟩ :=
    spatial_empiricalLine Cs ρ₀ D0 hCs hρ₀ (by linarith) hD0
  refine ⟨CD, cvol, hCD, hcvol, fun AF hAF => ⟨max N0g (max 35 (max (2 * C₁ ^ 2) (4 * C₁))), ?_⟩⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN0 hlN hmesh hx hxt hxN hz₀ hH0
    hsym hGm hGsub hcv hspan hτ hτn hrun _ hA hcapRe hcapIm
  classical
  -- sizes
  have hN35 : 35 ≤ Ng := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hN34 : 34 ≤ Ng := by linarith
  have hN1 : 1 ≤ Ng := by linarith
  have hNpos : 0 < Ng := by linarith
  have hC1 : 2 * C₁ ^ 2 ≤ Ng :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hC2 : 4 * C₁ ≤ Ng :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hN0g : N0g ≤ Ng := (le_max_left _ _).trans hN0
  set d : ℝ := ((Fintype.card (Site l) : ℕ) : ℝ) with hd
  have hdl : d = (l : ℝ) ^ 2 := empiricalLineRun_card
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hd1 : 1 ≤ d := by rw [hdl]; exact one_le_pow₀ hl1
  have hdN : d ≤ Ng := by rw [hdl]; exact hlN
  set Pw : ℝ := Ng ^ AF with hPw
  have hP : 1 ≤ Pw := Real.one_le_rpow hN1 hAF
  have hmesh' : ∀ k, (gridTime g (k + 1) - gridTime g k) * (Ng ^ 41 * Pw ^ 4) ≤ 1 := fun k => by
    have h1 := empiricalStep_step_le_mesh g k
    have h2 : g.mesh ≤ Ng ^ (-(4 * AF + 41)) := hmesh
    calc (gridTime g (k + 1) - gridTime g k) * (Ng ^ 41 * Pw ^ 4)
        ≤ Ng ^ (-(4 * AF + 41)) * (Ng ^ 41 * Pw ^ 4) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 := empiricalLineRun_mesh hNpos
  have hvΔ : ∀ k, 0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := fun k => by
    obtain ⟨h1, h2⟩ := empiricalStep_stepVar_le g hγ.le k
    refine ⟨h1, h2.trans (mul_le_of_le_one_left ?_ hγ1)⟩
    exact sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ k))
  have hΔ12 : ∀ k, gridTime g (k + 1) - gridTime g k ≤ 1 / 2 := fun k =>
    (empiricalStep_small hN34 hP hd1 hdN hx hxN (hvΔ k).1 (hvΔ k).2 (hmesh' k) hC₁ hC1 hC2).1
  have hstep' := fun (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) =>
    hstep l E γ n Ωs g Ng x AF k₀ z₀ H0 hsym G o R j ω hγ hγ1 hAF hN34 hC1 hC2 hlN hmesh hx hxt
      hxN (hGsub ω) hcapRe hcapIm
  -- the field increment
  set X : GridSpace (Site l) n Ωs → ℕ → Site l → ℂ := fun ω j b =>
    (famDat E γ g G x k₀ z₀ H0 ω j).ν b - (famDat E γ g G x k₀ z₀ H0 ω 0).ν b with hXdef
  have hXeq : ∀ ω j b, X ω j b =
      (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, true) : ℂ) +
        (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, false) : ℂ) * Complex.I := by
    intro ω j b
    apply Complex.ext <;> simp [hXdef, empiricalLineRun_Xr, empiricalStep_F, famDat, famSt,
      stateData', frozenSeq]
  have hZX : ∀ ω j (o : Site l) (R : ℕ), ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
      empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω := fun ω j o R => by
    have h := empiricalLineRun_normsq (H0 ω) E γ (gridTime g (k₀ + j)) (gridTime g k₀)
      (famSt g γ G x k₀ z₀ H0 ω j).2 (z₀ ω) (sqrW o.1 o.2 R)
    exact h
  -- the bound of the centered integrand
  set B : ℕ → ℝ := fun j =>
    2 * d * (2 * (2 * Ng) * Pw + Pw ^ 2) * (g.stepVarN γ (k₀ + j) * x ^ 2) with hB
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    have := (hvΔ (k₀ + j)).1
    have : 0 ≤ d := by linarith
    simp only [hB]
    positivity
  have hfWb : ∀ (o : Site l) (R j : ℕ) ω w, empiricalLineRun_win γ ρ₀ g k₀ R j →
      |empiricalLineRun_fW E γ g x k₀ o R j (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w| ≤
        B j := by
    intro o R j ω w hw
    by_cases hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω
    · exact (hstep' o R j ω hw hact).1 w
    · have h0 : (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω).2 = 0 := by
        simp [empiricalLineRun_Y, hact]
      simp only [empiricalLineRun_fW, h0, zero_mul, abs_zero]
      exact hB0 j
  have hcent := fun (o : Site l) (R j : ℕ) (hw : empiricalLineRun_win γ ρ₀ g k₀ R j) =>
    empiricalStep_center P hw.1 (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j)
      (empiricalLineRun_Y_meas hγ hsym hH0 hz₀ hGm j) (empiricalLineRun_fW E γ g x k₀ o R j)
      (empiricalLineRun_fW_meas hγ o R j) (fun ω w => hfWb o R j ω w hw)
  have hddw : ∀ (o : Site l) (R j : ℕ), empiricalLineRun_win γ ρ₀ g k₀ R j →
      empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j = fun ω =>
        empiricalLineRun_fW E γ g x k₀ o R j (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω)
          (drawAt ω (k₀ + j)) - ∫ w, empiricalLineRun_fW E γ g x k₀ o R j
            (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w ∂stdGauss (Site l) := by
    intro o R j hw
    funext ω
    simp only [empiricalLineRun_dd, hw, ite_true]
  have hddn : ∀ (o : Site l) (R j : ℕ), ¬ empiricalLineRun_win γ ρ₀ g k₀ R j →
      empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j = fun _ => 0 := by
    intro o R j hw
    funext ω
    simp only [empiricalLineRun_dd, hw, ite_false]
  -- the error budget of the run
  set e : ℕ → ℝ := fun j => 14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 +
    11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 + 1 / (n * Ng ^ 17) with he
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    have h0 := (hvΔ (k₀ + j)).1
    have h1 : 0 ≤ 14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 :=
      div_nonneg (by linarith [(hvΔ (k₀ + j)).2]) (by positivity)
    have h2 : 0 ≤ 11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 := div_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ 1 / ((n : ℝ) * Ng ^ 17) := by positivity
    simp only [he]
    linarith
  have hee : ∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∑ j ∈ Finset.range (τ ω),
      |empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤ Ng ^ (-16 : ℝ) := by
    intro ω _ o R
    have hτn' := hτn ω
    refine empiricalLineRun_budget (n := n) (t := τ ω) hN35 (by omega)
      (fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
      (fun j => g.stepVarN γ (k₀ + j)) _ ?_ ?_ ?_ ?_
    · have h1 := Finset.sum_range_sub (fun j => gridTime g (k₀ + j)) (τ ω)
      simp only [← add_assoc] at h1
      rw [h1]
      have h2 := empiricalStep_time_mono g (show k₀ + τ ω ≤ n by omega)
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)
      simp only [add_zero]
      linarith
    · have h1 := empiricalStep_sum_stepVar g hγ.le (Nat.le_add_right k₀ (τ ω))
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
      linarith
    · intro j hj
      by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
      · have hact := hrun ω j (by omega)
        have hnext := (hrun ω (j + 1) hj).2
        exact (hstep' o R j ω hw hact).2.2 hnext
      · have h0 : empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω = 0 := by
          simp only [empiricalLineRun_ee, hw, ite_false]
        rw [h0, abs_zero]
        exact he0 j
    · intro j hj
      by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
      · exact (hstep' o R j ω hw (hrun ω j hj)).2.1
      · have h0 : empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω = 0 := by
          simp only [empiricalLineRun_ee, hw, ite_false]
        rw [h0, abs_zero]
        have h1 : 0 ≤ e j := he0 j
        simp only [he] at h1
        have : (0 : ℝ) ≤ 9 / Ng ^ 17 := by positivity
        linarith
  -- the hypotheses of the generic line
  have hwin : ∀ ω ∈ A, ∀ j < τ ω, ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + j + 1)) ≤ l := by
    intro ω _ j hj
    exact (empiricalLineRun_win_le (hGsub ω _ (hrun ω j hj).2) hγ (hΔ12 _) hρ₁).2
  have hX0 : ∀ ω, X ω 0 = 0 := fun ω => by funext b; simp [hXdef]
  have hXm : ∀ j b, Measurable[gridPast (k₀ + j)] fun ω => X ω j b := by
    intro j b
    have e : (fun ω => X ω j b) = fun ω =>
        (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, true) : ℂ) +
          (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, false) : ℂ) * Complex.I :=
      funext fun ω => hXeq ω j b
    rw [e]
    exact (Complex.measurable_ofReal.comp (empiricalLineRun_Xr_meas hγ hsym hH0 hz₀ hGm j _)).add
      ((Complex.measurable_ofReal.comp
        (empiricalLineRun_Xr_meas hγ hsym hH0 hz₀ hGm j _)).mul_const _)
  have ham := fun (o : Site l) (R j : ℕ) (y : Site l) =>
    empiricalLineRun_a_meas (E := E) (g := g) (G := G) (x := x) (k₀ := k₀) (z₀ := z₀) Cs ρ₀ hγ
      hsym hH0 hz₀ hGm o R j y
  have hddm : ∀ (o : Site l) (R j : ℕ), Measurable[gridPast (k₀ + j + 1)]
      (empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j) := by
    intro o R j
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]; exact (hcent o R j hw).2.2.1
    · rw [hddn o R j hw]; exact measurable_const
  have hdd0 : ∀ (o : Site l) (R j : ℕ),
      (gridMeasure P)[empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0 := by
    intro o R j
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]; exact (hcent o R j hw).2.2.2
    · rw [hddn o R j hw]
      rw [show (fun _ => (0 : ℝ)) = (0 : GridSpace (Site l) n Ωs → ℝ) from rfl, condExp_zero]
  have hddc : ∀ (o : Site l) (R j : ℕ) ω,
      |empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤ 2 * B j := by
    intro o R j ω
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]
      have h1 := hfWb o R j ω (drawAt ω (k₀ + j)) hw
      have h2 := (hcent o R j hw).2.1 ω
      calc _ ≤ _ := abs_sub _ _
        _ ≤ B j + B j := add_le_add h1 h2
        _ = 2 * B j := by ring
    · rw [hddn o R j hw, abs_zero]
      linarith [hB0 j]
  have hsumv : ∑ j ∈ Finset.range n, g.stepVarN γ (k₀ + j) ≤ 1 := by
    have h1 := empiricalStep_sum_stepVar g hγ.le (Nat.le_add_right k₀ n)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
    linarith
  have hddsum : ∑ j ∈ Finset.range n, (2 * B j) ^ 2 ≤ Ng ^ (-16 : ℝ) :=
    empiricalStep_ddc hN34 hP hd1 hdN hx hxN (fun j => g.stepVarN γ (k₀ + j)) n
      (fun j => (hvΔ _).1)
      (fun j => (mul_le_mul_of_nonneg_right (hvΔ _).2 (by positivity)).trans (hmesh' _)) hsumv
  have hstepg : ∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∀ j < τ ω,
      ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + j + 1)) ≤ R →
      (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
              empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω +
            boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
              (∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y *
                drawAt ω (k₀ + j) y) +
            empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω +
            empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω ∧
        |empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤
          Cs * ((R : ℝ) ^ 2 + Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R) / (1 / γ) ∧
        g.stepVarN γ (k₀ + j) * ∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y ^ 2 ≤
          Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) *
            ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) := by
    intro ω _ o R j hj hR
    have hw : empiricalLineRun_win γ ρ₀ g k₀ R j := ⟨by have := hτn ω; omega, hR⟩
    simp only [hZX]
    refine ⟨?_, ?_, empiricalLineRun_a_ok hCs.le hγ o R j ω⟩
    · simp only [empiricalLineRun_ee, hw, ite_true, empiricalLineRun_Q]
      ring
    · simp only [empiricalLineRun_dr, hw, ite_true]
      have hr : 0 ≤ Cs * ((R : ℝ) ^ 2 +
          Real.sqrt (empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω) * R) / (1 / γ) := by
        positivity
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have key := hgen l n Ωs P g γ (1 / γ) x Ng k₀ X τ
    (empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym)
    (empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym)
    (empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym)
    (empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0) (fun j => 2 * B j) A hγ hγ1 rfl
    (hγl.trans hlN) hN0g hlN hx hcv hspan hwin hτ hτn hA hX0 hXm ham hddm hdd0 hddc hddsum
    hstepg hee
  -- the event of the statement lies in the event of the generic line
  unfold CondFail at key ⊢
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ ?_)) key
  rintro ω ⟨t, ht, -, x₀, y₀, R, hR, hlt⟩
  refine ⟨t, ht, (x₀, y₀), R, ?_, ?_⟩
  · have e := empiricalLineRun_ellOf (H0 ω) E hγ
      ((famSt g γ G x k₀ z₀ H0 ω t).2, gridTime g (k₀ + t))
    unfold famDat at hR
    rw [e] at hR
    exact hR
  · have e1 : (1 + Real.log ((l : ℝ) ^ 2)) / (1 / γ) = (1 + Real.log ((l : ℝ) ^ 2)) * γ := by
      field_simp
    rw [e1]
    exact hlt

/-- The statement of line 1 of (6.23) on the run (§6.2.11), proved from the generic line
`spatial_empiricalLine` and the one-step bounds. -/
theorem empiricalLineRun_core (q J Ac KV C8 ρ₀ D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) (hD0 : 0 < D0) :
    ∃ CD cvol : ℝ, 0 < CD ∧ 0 < cvol ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (4 * AF + 41) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ x → x ^ 2 ≤ Ng →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        p.2 ∈ G p.1.1 k}) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      1 + Real.log ((l : ℝ) ^ 2) ≤ cvol * (1 / γ) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      (∀ ω j, j ≤ τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true →
        ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ) →
      MeasurableSet[gridPast k₀] A →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).re) →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).im) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω t).1 = true ∧
        ∃ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf (famDat E γ g G x k₀ z₀ H0 ω t) ≤ R ∧
          CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) * R <
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ R,
              ‖(famDat E γ g G x k₀ z₀ H0 ω t).ν a - (famDat E γ g G x k₀ z₀ H0 ω 0).ν a‖ ^ 2)}
        D0 := by
  obtain ⟨CD, cvol, hCD, hcvol, hmax⟩ :=
    spatial_empiricalLine_resp' q J Ac KV C8 ρ₀ D0 hq hJ hA hρ₀ hρ₁ hD0
  refine ⟨CD, cvol, hCD, hcvol, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hmax AF hAF
  refine ⟨N0, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx hxt hxN hz₀ hH0 hsym
    hGm hGsub hcv hspan hτ hτn hrun hdom hAm hcapRe hcapIm
  exact hN0 l E γ n Ωs P g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx hxt hxN hz₀ hH0 hsym
    hGm hGsub hcv hspan hτ hτn hrun (fun ω _ => hdom ω) hAm hcapRe hcapIm

/-- Line 1 of (6.23) on the frozen process of a guard family inside the order-8
guard, without returns (§6.2.11): given an entrance event `A` of the past at `k₀`,
outside conditional probability `V^{−D₀}`, at every alive node `t ≤ τ` and every square `U` of
side `R ≥ ρ₀ℓ_t`, `‖1_U(ν_t − ν_0)‖₂ ≤ C_{*,D₀}√(p/𝔪) R`; caps `N_g^{A_F}` on `Re ν_a`, `Im ν_a`. -/
theorem spatial_empiricalLine_resp (q J Ac KV C8 ρ₀ D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) (hD0 : 0 < D0) :
    ∃ CD cvol : ℝ, 0 < CD ∧ 0 < cvol ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (4 * AF + 41) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ x → x ^ 2 ≤ Ng →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        p.2 ∈ G p.1.1 k}) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      1 + Real.log ((l : ℝ) ^ 2) ≤ cvol * (1 / γ) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      (∀ ω j, j ≤ τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true →
        ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ) →
      MeasurableSet[gridPast k₀] A →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).re) →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).im) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω t).1 = true ∧
        ∃ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf (famDat E γ g G x k₀ z₀ H0 ω t) ≤ R ∧
          CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) * R <
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ R,
              ‖(famDat E γ g G x k₀ z₀ H0 ω t).ν a - (famDat E γ g G x k₀ z₀ H0 ω 0).ν a‖ ^ 2)}
        D0 :=
  empiricalLineRun_core q J Ac KV C8 ρ₀ D0 hq hJ hA hρ₀ hρ₁ hD0

end Anderson2D.Spatial
