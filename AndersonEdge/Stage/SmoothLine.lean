module

public import AndersonEdge.Stage.SmoothTests
public import AndersonEdge.Stage.StartTransfer
public import AndersonEdge.Stage.StartOrdinary
public import AndersonEdge.Warm.CleanHeat
public import AndersonEdge.Warm.CleanHeatStep
public import Anderson2D.PathWarm.TwSmooth

/-!
# The smoothing line of the warm stage (§17.4)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The first-order and the centred second-order increment of an observable at the node `i` of the
clean run (§17.4). -/
def smooth_inc (E u γ ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  let F := comparisonNode_fn E u γ m.im ρ X ((rootPath E γ ρ m g ω i).getD 0)
  let p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i)
  let w : Site l → ℂ := fun y => (drawAt ω i y : ℂ)
  of fun a b => (∑ y, (((gridX g γ (i + 1) ω - gridX g γ i ω) y : ℝ) : ℂ) *
      comparisonStep_lin F p y a b) +
    ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w ⬝ᵥ (comparisonStep_quad F p a b *ᵥ w) - (comparisonStep_quad F p a b).trace)

/-! ### The nodes of the clean run -/

/-- The bounds of the clean event at one state give the node conditions of §17.3. -/
private theorem smoothLine_margin {E u γ 𝔟 c Ca s bInt : ℝ} {m : ℂ} {Z : Site l → ℝ}
    {ν : Site l → ℂ} (hu : 0 < u) (h45 : u ^ (-(0.45 : ℝ)) ≤ 1 / 8)
    (h29 : u ^ (-(0.29 : ℝ)) ≤ min 1 c / 8) (h19 : u ^ (-(0.19 : ℝ)) ≤ 1 / 8)
    (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν)
    (hflow : TsFlowAt (clData E u γ m.im (Z, s) ν) (clData E u γ m.im (0, 0) (fun _ => m)) m s
      u 𝔟 Ca bInt) (hb : 0 ≤ bInt) : comparisonNode_margin E u γ c m (Z, s) ν := by
  obtain ⟨-, -, h3, -, -, h6, h7, h8⟩ := hflow
  have hη : 0 < u ^ (-(0.19 : ℝ)) := Real.rpow_pos_of_pos hu _
  have hR : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (refL (clData E u γ m.im (0, 0) (fun _ => m)).Lap
      ((clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m) s *ᵥ f) := by
    intro f
    have a := h7 f
    have b := h8 f
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at a b
    nlinarith
  refine ⟨hroot, ?_, (tsEvent_opNorm_le_iff _ ((Real.rpow_nonneg hu.le _).trans h29)).1
    (h6.trans h29), fun f => ?_, fun f => ?_⟩
  · have := tsEvent_bQty_nonneg (clData E u γ m.im (Z, s) ν)
    linarith
  · refine le_trans ?_ (h7 f)
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR f)
  · refine (h8 f).trans ?_
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR f)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A node with the bounds of the clean event is a good node. -/
private theorem smoothLine_good {E u γ 𝔟 ρ Ca c : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hu : 0 < u) (h45 : u ^ (-(0.45 : ℝ)) ≤ 1 / 8)
    (h29 : u ^ (-(0.29 : ℝ)) ≤ min 1 c / 8) (h19 : u ^ (-(0.19 : ℝ)) ≤ 1 / 8)
    (h : EdgeCleanAt E u γ 𝔟 ρ Ca m g ω k) : comparisonStep_good E u γ c ρ m g ω k := by
  obtain ⟨hsome, hflow, -⟩ := h
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
  have hd : edgeDk E u γ ρ m g ω k = clData E u γ m.im (gridX g γ k ω, gridTime g k) ν := by
    rw [edgeDk, hν, Option.getD_some]
  rw [hd] at hflow
  have hroot := typicalImproveSteps_rootPath_root E γ ρ m g ω k hν
  have hm := smoothLine_margin hu h45 h29 h19 hroot hflow (tsEvent_bSum_nonneg _ _ _)
  refine ⟨hsome, ?_⟩
  rw [hν, Option.getD_some]
  exact hm

/-- The side length against `u`: `u^64 ≤ L` from `γu ≤ 1` and `u^63 ≤ γL`. -/
private theorem smoothLine_size {u γ L : ℝ} (hu : 1 ≤ u) (hγu : γ * u ≤ 1) (h63 : u ^ 63 ≤ γ * L)
    (hL : 0 ≤ L) : u ^ 64 ≤ L := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  calc u ^ 64 = u ^ 63 * u := pow_succ u 63
    _ ≤ γ * L * u := mul_le_mul_of_nonneg_right h63 hu0
    _ = (γ * u) * L := by ring
    _ ≤ 1 * L := mul_le_mul_of_nonneg_right hγu hL
    _ = L := one_mul L

/-! ### One step of the clean run -/

open scoped Matrix.Norms.L2Operator in
/-- An entry bound of the expansion and a bound of the drift give the operator norm of the step
error. -/
private theorem smoothLine_expand_norm {W0 W1 G I : Matrix (Site l) (Site l) ℂ} {Δs R D : ℝ}
    (hΔs : 0 ≤ Δs) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hent : ∀ a b, ‖W1 a b - W0 a b - (Δs : ℂ) * G a b - I a b‖ ≤ R)
    (hdr : OpNormLe (G - (-W0 + W0 * W0)) D) :
    opNorm (W1 - W0 - (Δs : ℂ) • (-W0 + W0 * W0) - I) ≤
      Fintype.card (Site l) * R + Δs * D := by
  have key : W1 - W0 - (Δs : ℂ) • (-W0 + W0 * W0) - I =
      (W1 - W0 - (Δs : ℂ) • G - I) + (Δs : ℂ) • (G - (-W0 + W0 * W0)) := by
    rw [smul_sub (Δs : ℂ) G]
    abel
  rw [lateSmoothSteps_opNorm_eq, key]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact lateSmoothSteps_norm_le_entries hR fun a b => by
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hent a b
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔs]
    exact mul_le_mul_of_nonneg_left (lateSmoothSteps_norm_le hD hdr) hΔs

/-- One step of the clean run before `s₀` on the clean event (§17.4): on a mesh of large exponent
the step of `X ∈ {Q, 𝒫^♮}` is `Δs(−X + X²)` plus the increment `smooth_inc`, up to `Δs(l^{−4} + C₃(1
+ log u)u^{−.4})`. -/
theorem edgeSmooth_cleanStep (c C Ab B₀ aρ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (hCa : 0 < Ca) :
    ∃ Ag C₃ u₁ : ℝ, 0 < C₃ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (ϑ aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site l → ℝ)),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ω ∈ EdgeGood (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ aS bS Csp jmax m g Fam, ∀ i < n,
    ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
    (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
    let D : ℕ → RespData l := edgeDk E u γ ρ m g ω
    let Δs := gridTime g (i + 1) - gridTime g i
    opNorm (X (D (i + 1)) - X (D i) - (Δs : ℂ) • (-X (D i) + X (D i) * X (D i)) -
        smooth_inc E u γ ρ m g X ω i) ≤
      Δs * (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log u) * u ^ (-(0.4 : ℝ))) := by
  obtain ⟨C₁, A₁, ue, hC₁, hA₁, hexp⟩ := edgeHeat_expand c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₃, ud, hC₃, hdr⟩ := edgeHeat_drift c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨ub, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨M, -, hM⟩ := tsEvent_small (min (1 / 20) (min 1 c / 8))
    (lt_min (by norm_num) (div_pos (lt_min one_pos hc) (by norm_num)))
  refine ⟨4 * (A₁ + aρ + 40), C₃, max (max (max ue ud) (max ub M)) (max 8000 (2 * C₁ + 2)),
    hC₃, ?_⟩
  intro u γ 𝔟 hu l _ E m hEC n Ωs _ g hlast hmesh ϑ aS bS Csp jmax Fam ρ ω hω i hi X hX D Δs
  have eρ : ρ = ((l : ℝ) ^ 2) ^ (-aρ) := rfl
  have eD : D = edgeDk E u γ ρ m g ω := rfl
  have eΔ : Δs = gridTime g (i + 1) - gridTime g i := rfl
  clear_value ρ D Δs
  subst eρ eD eΔ
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨hue, hud⟩, hub, hMu⟩, h8000, hCu⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hγ0 : 0 < γ := hEC.base.1
  have hγu : γ * u ≤ 1 := hEC.base.2.1
  have h𝔟0 : 0 < 𝔟 := hEC.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * u := hEC.base.2.2.2.1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := one_pos.trans_le hL1
  have huL : u ≤ (l : ℝ) ^ 2 := (le_self_pow₀ hu1 (by norm_num)).trans
    (smoothLine_size hu1 hγu hEC.base.2.2.2.2.2.2.1 hL0.le)
  have hsmall : ∀ a : ℝ, 0.19 ≤ a → u ^ (-a) ≤ min (1 / 20) (min 1 c / 8) := hM u hMu
  have h45 : u ^ (-(0.45 : ℝ)) ≤ 1 / 8 :=
    (hsmall 0.45 (by norm_num)).trans ((min_le_left _ _).trans (by norm_num))
  have h29 : u ^ (-(0.29 : ℝ)) ≤ min 1 c / 8 := (hsmall 0.29 (by norm_num)).trans (min_le_right _ _)
  have h19 : u ^ (-(0.19 : ℝ)) ≤ 1 / 8 :=
    (hsmall 0.19 le_rfl).trans ((min_le_left _ _).trans (by norm_num))
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog𝔟 : Real.log 𝔟 ≤ 2 * Real.log u := by
    have h1 : Real.log 𝔟 ≤ Real.log (2 * u) := Real.log_le_log h𝔟0 h𝔟2
    rw [Real.log_mul two_ne_zero hu0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos (by linarith)
    linarith
  have hT : g.time (Fin.last n) ≤ Real.log u := by
    rw [hlast]
    have h0 : (0 : ℝ) ≤ dExp := by unfold dExp; norm_num
    have h1 : dExp ≤ 1 / 2 := by unfold dExp; norm_num
    calc dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log u) := mul_le_mul_of_nonneg_left hlog𝔟 h0
      _ = (2 * dExp) * Real.log u := by ring
      _ ≤ 1 * Real.log u := mul_le_mul_of_nonneg_right (by linarith) hlog0
      _ = Real.log u := one_mul _
  have hcl := hω.2.1 i hi.le
  have hgood := smoothLine_good (c := c) hu0 h45 h29 h19 hcl
  have hdraw := hω.1.2.1 i hi
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  have hstep := rowNode_steps g ω (𝔪 := u) (γ := γ) (L := (l : ℝ) ^ 2) (K := 1) (C₁ := C₁)
    (A₁ := A₁) (aρ := aρ) hu1 hγ0 hγu hL1 one_pos hC₁0 hA₁ haρ
    (by rw [one_pow, mul_one]; linarith) (by rw [Real.one_rpow, mul_one]; linarith) hmesh i hi hdraw
  simp only [one_mul] at hstep
  obtain ⟨-, hball, hrem⟩ := hstep
  have hρ1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hrad := hball.trans_le (mul_le_of_le_one_right
    (mul_nonneg (one_div_nonneg.2 hC₁0.le) (Real.rpow_nonneg hL0.le _)) hρ1)
  have hex := hexp u γ 𝔟 hue l E m hEC n Ωs g hT ω i hi hgood
  obtain ⟨-, hent⟩ := hex hrad
  have hent := hent X hX
  have hs0 : 0 ≤ gridTime g i := tsEvent_time_nonneg g i
  have hsT : gridTime g i ≤ Real.log u := (tsEvent_time_le g i).trans hT
  have hΔ0 : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ i))
  have hbranch := hbr u γ 𝔟 hub l E m hEC (gridX g γ i ω, gridTime g i)
    ((rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0) hs0 hsT hgood.2
  have hνp : (contStep E γ (((l : ℝ) ^ 2) ^ (-aρ)) (gridX g γ i ω, gridTime g i)
      ((rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0)).getD 0 =
      (rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0 := hbranch.2.1
  have hF : comparisonNode_fn E u γ m.im (((l : ℝ) ^ 2) ^ (-aρ)) X
      ((rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0) (gridX g γ i ω, gridTime g i) =
      X (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) := by
    rw [comparisonNode_fn, hνp, edgeDk]
  have hJ : (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).J 0 /
      (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).m ≤ u ^ (-(0.99 : ℝ)) := hcl.2.1.2.1
  have hJ1 : (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).J 0 /
      (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).m ≤ 1 :=
    hJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num))
  have hdrift := hdr u γ 𝔟 hud l E m hEC (gridX g γ i ω, gridTime g i)
    ((rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0) hs0 hsT hgood.2 hJ1 X hX
  simp only [hF] at hdrift
  have hsq : Real.sqrt ((edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).J 0 /
      (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).m) ≤ u ^ (-(0.4 : ℝ)) := by
    refine (Real.sqrt_le_sqrt hJ).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hlog1 : 0 ≤ C₃ * (1 + Real.log u) := mul_nonneg hC₃.le (by linarith)
  refine (smoothLine_expand_norm (R := C₁ * ((l : ℝ) ^ 2) ^ A₁ *
      (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ))) hΔ0
    (mul_nonneg (mul_nonneg hC₁0.le (Real.rpow_nonneg hL0.le _))
      (add_nonneg (pow_nonneg (norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)) 3)
        (Real.rpow_nonneg hΔ0 _)))
    (mul_nonneg hlog1 (Real.sqrt_nonneg _)) (fun a b => ?_) hdrift).trans ?_
  · simpa only [smooth_inc, of_apply, sub_add_eq_sub_sub, edgeDk] using hent a b
  · have e2 : ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) = (l : ℝ) ^ 2 * ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) := by
      rw [show (-(2 : ℝ)) = 1 + -(3 : ℝ) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [typicalImproveSteps_card, e2]
    refine (add_le_add (mul_le_mul_of_nonneg_left hrem hL0.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hlog1) hΔ0)).trans (le_of_eq ?_)
    ring

/-! ### The increments of the clean run over a window -/

/-- The quantity `X(clData)` along the continuation step is the observable of the primitive tests of
§17.3 for `X = Q` and `X = 𝒫^♮`: neither depends on `Y`. -/
private theorem smoothLine_prim (E u γ ρ s : ℝ) (m : ℂ) (ν₀ : Site l → ℂ) (hY : 0 < m.im)
    (Z : Site l → ℝ) :
    comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) ν₀ (Z, s) =
        analyticQ (fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹
          (remVar γ s) ∧
      comparisonNode_fn E u γ m.im ρ (fun d => pNat d) ν₀ (Z, s) =
        of fun a b => ((remVar γ s *
          ‖(fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 :
            ℝ) : ℂ) := by
  have hY0 : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  constructor
  · ext a b
    simp only [comparisonNode_fn, clData, analyticQ, of_apply, localRoot, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    field_simp
  · ext a b
    simp only [comparisonNode_fn, clData, pNat, of_apply, localRoot, Matrix.smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    rw [abs_of_pos hY]
    congr 1
    field_simp

omit [∀ k, MeasurableSpace (Ωs k)] in
open scoped Matrix.Norms.L2Operator in
/-- The increments of `Q` and `𝒫^♮` over a window of good nodes are the primitive of the tests plus
the centred second-order sum (§17.3). -/
private theorem smoothLine_cleanSum {E u γ c ρ t τ : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {a b : ℕ} (hY : 0 < m.im) (hbn : b ≤ n)
    (hgood : ∀ i, a ≤ i → i < b → comparisonStep_good E u γ c ρ m g ω i)
    (hprim : LatePrimTests E γ ρ t m g ω a b)
    {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d)
    (hch : ∀ a' b' : Site l, ‖∑ i ∈ Finset.Ico a b, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E u γ c ρ m g X i a' b' ω *ᵥ fun y => (drawAt ω i y : ℂ)) -
        (comparisonStep_quadProc E u γ c ρ m g X i a' b' ω).trace)‖ ≤ τ) (hτ : 0 ≤ τ) :
    ‖∑ i ∈ Finset.Ico a b, smooth_inc E u γ ρ m g X ω i‖ ≤
      t + (Fintype.card (Site l) : ℝ) * τ := by
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → Site l → ℂ, ν = fun k => (rootPath E γ ρ m g ω k).getD 0 :=
    ⟨_, rfl⟩
  obtain ⟨Fp, hFp⟩ : ∃ Fp : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ, Fp = fun i Z =>
      comparisonNode_fn E u γ m.im ρ X (ν i) (Z, gridTime g i) := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ Ch : Matrix (Site l) (Site l) ℂ, Ch = of fun a' b' =>
      ∑ i ∈ Finset.Ico a b, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ
            (comparisonStep_quadProc E u γ c ρ m g X i a' b' ω *ᵥ fun y => (drawAt ω i y : ℂ)) -
          (comparisonStep_quadProc E u γ c ρ m g X i a' b' ω).trace) := ⟨_, rfl⟩
  have hsplit : ∑ i ∈ Finset.Ico a b, smooth_inc E u γ ρ m g X ω i =
      gridPrimitive g γ Fp ω a b + Ch := by
    ext a' b'
    simp only [gridPrimitive, hCh, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      of_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.1 hi
    have hin : i < n := lt_of_lt_of_le hib hbn
    have hg := hgood i hai hib
    simp only [hFp, hν, smooth_inc, of_apply, comparisonStep_quadProc, hg, ↓reduceIte,
      gridX_succ_sub g γ i hin ω, comparisonStep_lin]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← lateSmoothSteps_opNorm_eq]
    obtain ⟨-, hQ, hP⟩ := hprim
    rcases hX with rfl | rfl
    · convert hQ using 3
      rw [hFp]
      funext i Z
      rw [hν]
      exact (smoothLine_prim E u γ ρ (gridTime g i) m _ hY Z).1
    · convert hP using 3
      rw [hFp]
      funext i Z
      rw [hν]
      exact (smoothLine_prim E u γ ρ (gridTime g i) m _ hY Z).2
  · exact lateSmoothSteps_norm_le_entries hτ fun a' b' => by
      simp only [hCh, of_apply]
      exact hch a' b'

/-- `l^2 · l^{−8} ≤ 𝔟^{−δ}` for `0 < 𝔟 ≤ l^4` and `δ ≤ 1`, in the variable `L = l^2`. -/
private theorem smoothLine_pow3 {𝔟 L δ : ℝ} (h𝔟 : 0 < 𝔟) (h𝔟L : 𝔟 ≤ L ^ 2) (hL : 1 ≤ L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : L * L ^ (-(4 : ℝ)) ≤ 𝔟 ^ (-δ) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have e : L * L ^ (-(4 : ℝ)) = L ^ (-(3 : ℝ)) := by
    rw [show (-(3 : ℝ)) = 1 + -(4 : ℝ) by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have h1 : 𝔟 ^ δ ≤ L ^ (3 : ℝ) := by
    refine (Real.rpow_le_rpow h𝔟.le h𝔟L hδ0).trans ?_
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
  rw [e, Real.rpow_neg hL0.le, Real.rpow_neg h𝔟.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h𝔟 _) h1

/-- The increments of the clean run on `[s₀/2, s₀]` on the clean event (§17.4): the sums of
`smooth_inc` for `Q` and `𝒫^♮` over every window of nodes there are at most `2𝔟^{−dExp/100}` in
operator norm. -/
theorem edgeSmooth_cleanWindow (c C Ab B₀ aρ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (hCa : 0 < Ca) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 →
    ∀ (ϑ aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site l → ℝ)),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ω ∈ EdgeGood (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ aS bS Csp jmax m g Fam,
    ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
    (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
    ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
      opNorm (∑ i ∈ Finset.Ico k₁ k₂, smooth_inc E u γ ρ m g X ω i) ≤
        2 * 𝔟 ^ (-(dExp / 100)) := by
  obtain ⟨M, -, hM⟩ := tsEvent_small (min (1 / 20) (min 1 c / 8))
    (lt_min (by norm_num) (div_pos (lt_min one_pos hc) (by norm_num)))
  refine ⟨max M 8000, ?_⟩
  intro u γ 𝔟 hu l _ E m hEC n Ωs _ g _ ϑ aS bS Csp jmax Fam ρ ω hω X hX k₁ k₂ h12 h2n hs
  have eρ : ρ = ((l : ℝ) ^ 2) ^ (-aρ) := rfl
  clear_value ρ
  subst eρ
  simp only [max_le_iff] at hu
  obtain ⟨hMu, h8000⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hγu : γ * u ≤ 1 := hEC.base.2.1
  have h𝔟0 : 0 < 𝔟 := hEC.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * u := hEC.base.2.2.2.1
  have hY : 0 < m.im := hc.trans_le hEC.free.im_ge
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := one_pos.trans_le hL1
  have huL : u ≤ (l : ℝ) ^ 2 := (le_self_pow₀ hu1 (by norm_num)).trans
    (smoothLine_size hu1 hγu hEC.base.2.2.2.2.2.2.1 hL0.le)
  have hsmall : ∀ a : ℝ, 0.19 ≤ a → u ^ (-a) ≤ min (1 / 20) (min 1 c / 8) := hM u hMu
  have h45 : u ^ (-(0.45 : ℝ)) ≤ 1 / 8 :=
    (hsmall 0.45 (by norm_num)).trans ((min_le_left _ _).trans (by norm_num))
  have h29 : u ^ (-(0.29 : ℝ)) ≤ min 1 c / 8 := (hsmall 0.29 (by norm_num)).trans (min_le_right _ _)
  have h19 : u ^ (-(0.19 : ℝ)) ≤ 1 / 8 :=
    (hsmall 0.19 le_rfl).trans ((min_le_left _ _).trans (by norm_num))
  have hgood : ∀ i, k₁ ≤ i → i < k₂ → comparisonStep_good E u γ c (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i :=
    fun i _ hi => smoothLine_good hu0 h45 h29 h19 (hω.2.1 i (hi.le.trans h2n))
  have hXmem : X ∈ cleanObs (l := l) jmax := by
    rcases hX with rfl | rfl <;> simp [cleanObs]
  have hmain := smoothLine_cleanSum hY h2n hgood (hω.2.2.2.1 k₁ k₂ h12 h2n hs) hX
    (fun a a' => hω.1.2.2 X hXmem k₁ k₂ h12 h2n hs a a') (Real.rpow_nonneg hL0.le _)
  rw [← lateSmoothSteps_opNorm_eq, typicalImproveSteps_card] at hmain
  have h𝔟L : 𝔟 ≤ ((l : ℝ) ^ 2) ^ 2 := by
    have h2 : 2 ≤ (l : ℝ) ^ 2 := le_trans (by linarith) huL
    calc 𝔟 ≤ 2 * u := h𝔟2
      _ ≤ (l : ℝ) ^ 2 * (l : ℝ) ^ 2 := mul_le_mul h2 huL hu0.le hL0.le
      _ = ((l : ℝ) ^ 2) ^ 2 := (sq _).symm
  have hsmall2 := smoothLine_pow3 (δ := dExp / 100) h𝔟0 h𝔟L hL1
    (by unfold dExp; norm_num) (by unfold dExp; norm_num)
  linarith

/-! ### Indices and windows -/

/-- The last join of a node of stage `j` is `j`. -/
private theorem smoothLine_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- A node `i ≥ k₀` lies in the stage of its last join. -/
private theorem smoothLine_lastJoin_mem {k : ℕ → ℕ} (hk : StrictMono k) {i : ℕ} (hi : k 0 ≤ i) :
    k (lastJoin k i) ≤ i ∧ i < k (lastJoin k i + 1) := by
  have h1 : k (lastJoin k i) ≤ i := by
    unfold lastJoin
    exact Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  have h2 : lastJoin k i + 1 ≤ i := (hk.le_apply).trans h
  have h3 : lastJoin k i + 1 ≤ lastJoin k i := by
    unfold lastJoin at h2 h ⊢
    exact Nat.le_findGreatest h2 h
  omega

/-- The last join of a node `i ≤ k_{j+1}` is at most `j + 1`. -/
private theorem smoothLine_lastJoin_le {k : ℕ → ℕ} (hk : StrictMono k) {i j : ℕ} (hi0 : k 0 ≤ i)
    (hi : i ≤ k (j + 1)) : lastJoin k i ≤ j + 1 := by
  have h := (smoothLine_lastJoin_mem hk hi0).1
  by_contra h'
  push Not at h'
  have := hk h'
  omega

/-- The first node of a window of length `w`. -/
private theorem smoothLine_pickR (s : ℕ → ℝ) (h0 : s 0 = 0) (hμ : ∀ i, s (i + 1) - s i ≤ 1)
    {w : ℝ} (hw : 0 < w) {I : ℕ} (hI : w ≤ s I) :
    ∃ r < I, w ≤ s I - s r ∧ s I - s r ≤ w + 1 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.findGreatest (fun i => s i ≤ s I - w) I := ⟨_, rfl⟩
  have hP : s r ≤ s I - w := by
    rw [hr]
    exact Nat.findGreatest_spec (P := fun i => s i ≤ s I - w) (Nat.zero_le I) (by rw [h0]; linarith)
  have hrI : r ≤ I := hr ▸ Nat.findGreatest_le I
  have hrI' : r < I := by
    rcases hrI.lt_or_eq with h | h
    · exact h
    · rw [h] at hP; linarith
  have hnot : ¬ s (r + 1) ≤ s I - w :=
    Nat.findGreatest_is_greatest (P := fun i => s i ≤ s I - w)
      (show Nat.findGreatest (fun i => s i ≤ s I - w) I < r + 1 by rw [← hr]; omega) hrI'
  push Not at hnot
  refine ⟨r, hrI', by linarith, ?_⟩
  have := hμ r
  linarith

/-- The index of the run at the node after `i`: `q` or `q + 1`, the latter only at the join
`k_{q+1}`. -/
private theorem smoothLine_sigNext {k : ℕ → ℕ} (hk : StrictMono k) {sI I i : ℕ} (hlo : k sI ≤ I)
    (hhi : I ≤ k (sI + 1)) (hi0 : k 0 ≤ i) (hiI : i < I) :
    (if i + 1 < I then lastJoin k (i + 1) else sI) = lastJoin k i ∨
      ((if i + 1 < I then lastJoin k (i + 1) else sI) = lastJoin k i + 1 ∧
        i + 1 = k (lastJoin k i + 1)) := by
  obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0
  obtain ⟨q, hq⟩ : ∃ q, q = lastJoin k i := ⟨_, rfl⟩
  rw [← hq] at h1 h2 ⊢
  have hk2 : k (q + 1) < k (q + 1 + 1) := hk (by omega)
  have hk3 : k (q + 1 + 1) = k (q + 2) := rfl
  split_ifs with hI
  · rcases (show i + 1 ≤ k (q + 1) by omega).lt_or_eq with h3 | h3
    · exact Or.inl (smoothLine_lastJoin hk (by omega) h3)
    · exact Or.inr ⟨smoothLine_lastJoin (j := q + 1) hk h3.ge (by omega), h3⟩
  · have hiI' : i + 1 = I := by omega
    have hsq : q ≤ sI := by
      by_contra h
      have := hk.monotone (show sI + 1 ≤ q by omega)
      omega
    have hsq' : sI ≤ q + 1 := by
      by_contra h
      have := hk.monotone (show q + 2 ≤ sI by omega)
      omega
    rcases (show sI = q ∨ sI = q + 1 by omega) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have := hk.monotone (show q + 1 ≤ sI by omega)
      omega

open scoped Matrix.Norms.L2Operator in
/-- A step followed by a jump. -/
private theorem smoothLine_jumpStep (A P W' I : Matrix (Site l) (Site l) ℂ) (Δs : ℝ) {a b : ℝ}
    (h1 : ‖P - A - (Δs : ℂ) • (-A + A * A) - I‖ ≤ a) (h2 : ‖W' - P‖ ≤ b) :
    ‖W' - A - (Δs : ℂ) • (-A + A * A) - I‖ ≤ a + b := by
  have e : W' - A - (Δs : ℂ) • (-A + A * A) - I =
      (P - A - (Δs : ℂ) • (-A + A * A) - I) + (W' - P) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### The scalar facts of the window -/

/-- A step of `y` from `|y − 1| ≤ 1/20` by at most `3/8000`. -/
private theorem smoothLine_ystep {y y' e : ℝ} (h1 : |y - 1| ≤ 1 / 20) (h2 : |y' - y| ≤ e)
    (h3 : e ≤ 3 / 8000) : |y' - 1| ≤ 1 / 20 + 3 / 8000 := by
  have := abs_sub_le y' y 1
  linarith

/-- After a jump of relative size at most `1/100`, `y ≥ 9/16`. -/
private theorem smoothLine_yjump {yP yD T : ℝ} (hP : |yP - 1| ≤ 1 / 20 + 3 / 8000)
    (hD : |yD - yP| ≤ T * yP) (hT : T ≤ 1 / 100) : 9 / 16 ≤ yD := by
  have h1 := abs_le.1 hP
  have h2 := abs_le.1 hD
  have h3 : T * yP ≤ 1 / 100 * (1 + 1 / 20 + 3 / 8000) :=
    mul_le_mul hT (by linarith) (by linarith) (by norm_num)
  linarith

/-- `y ≥ 9/16` from `|y − 1| ≤ 1/20 + 3/8000`. -/
private theorem smoothLine_ylow {y : ℝ} (h : |y - 1| ≤ 1 / 20 + 3 / 8000) : 9 / 16 ≤ y := by
  have := abs_le.1 h
  linarith

/-- `A/2 ≤ Ay² ≤ 2A` for `A ≥ 0` and `|y − 1| ≤ 1/20`. -/
private theorem smoothLine_massBounds {A y : ℝ} (hA : 0 ≤ A) (hy : |y - 1| ≤ 1 / 20) :
    A / 2 ≤ A * y ^ 2 ∧ A * y ^ 2 ≤ 2 * A := by
  have h := abs_le.1 hy
  have h1 : 1 / 2 ≤ y ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ 2 := by nlinarith
  constructor <;> nlinarith

/-- The length `ℓ = (h₀e^{−s})^{−1/2}` with `h₀ = Y³γ/u`: `ℓ√u ≤ l` for `s ≤ 60 log u`, `c ≤ Y`,
`c³u ≥ 1` and `u^{63} ≤ γl²`. -/
private theorem smoothLine_ell {u γ Y s c L : ℝ} (hu : 1 ≤ u) (hγ : 0 < γ) (hc : 0 < c)
    (hcY : c ≤ Y) (hcu : 1 ≤ c ^ 3 * u) (hs : s ≤ 60 * Real.log u) (hl : u ^ 63 ≤ γ * L ^ 2)
    (hL : 0 < L) :
    0 ≤ (Y ^ 3 * γ / u * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ∧
      (Y ^ 3 * γ / u * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) * Real.sqrt u ≤ L := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hY : 0 < Y := hc.trans_le hcY
  obtain ⟨A, hA⟩ : ∃ A, A = Y ^ 3 * γ / u * Real.exp (-s) := ⟨_, rfl⟩
  rw [← hA]
  have hA0 : 0 < A := by rw [hA]; positivity
  have hexp : (u ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    calc Real.exp s ≤ Real.exp (60 * Real.log u) := Real.exp_le_exp.2 hs
      _ = u ^ 60 := by
        rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
  have hkey : u ≤ A * L ^ 2 := by
    have h1 : c ^ 3 * u ^ 63 ≤ Y ^ 3 * (γ * L ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ hc.le hcY 3) hl (by positivity) (by positivity)
    have h2 : Y ^ 3 * (γ * L ^ 2) / u * (u ^ 60)⁻¹ ≤ A * L ^ 2 := by
      have e : A * L ^ 2 = Y ^ 3 * (γ * L ^ 2) / u * Real.exp (-s) := by rw [hA]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have e2 : c ^ 3 * u ^ 63 / u * (u ^ 60)⁻¹ = (c ^ 3 * u) * u := by
      field_simp
    have h3 : u ≤ (c ^ 3 * u) * u := le_mul_of_one_le_left hu0.le hcu
    refine h3.trans (le_trans ?_ h2)
    rw [← e2]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hu0.le) (by positivity)
  have hℓ : A ^ (-(1 / 2 : ℝ)) = (Real.sqrt A)⁻¹ := by
    rw [Real.rpow_neg hA0.le, Real.sqrt_eq_rpow]
  refine ⟨Real.rpow_nonneg hA0.le _, ?_⟩
  rw [hℓ, inv_mul_le_iff₀ (Real.sqrt_pos.2 hA0), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt hA0.le]
  exact hkey

/-! ### The states of the runs -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass of a state of a run is `h₀e^{−s}y²`. -/
private theorem smoothLine_massRun (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hu : 0 < u) (hY : 0 < m.im) (a : Site l) :
    (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).mass a =
      symScale u γ m * Real.exp (-gridTime g i) *
        (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).y a ^ 2 := by
  have e1 : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).mass a =
      (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).β / (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).m *
        (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).y a ^ 2 := by
    simp only [RespData.mass, RespData.h]
  have e2 : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).β =
      m.im ^ 2 * (γ * Real.exp (-gridTime g i)) := by
    simp only [stageRunDataE, baseData, remVar]
  have e3 : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).m = u / m.im := by
    simp only [stageRunDataE, baseData]
  rw [e1, e2, e3, symScale]
  field_simp

open scoped Matrix.Norms.L2Operator in
/-- The facts of the window at a node of the clean run: a positive reversible stochastic `𝒫`,
`|y − 1| ≤ 1/20`, `c = h₀e^{−s}y²`, `‖Q‖, ‖𝒫^♮‖ ≤ 1`, `‖Q‖ ≤ 1/2` once
`e^{−s}/min(1, c) ≤ 1/4`, and `𝓛̄_s/2 ≼ 𝓛`. -/
private theorem smoothLine_cleanNode {E u γ 𝔟 c C Ab B₀ Ca s bInt : ℝ} {m : ℂ} {Z : Site l → ℝ}
    {ν : Site l → ℂ} (hc : 0 < c) (hEC : EdgeClean Ab B₀ c C u γ 𝔟 l E m) (hu : 0 < u)
    (h45 : u ^ (-(0.45 : ℝ)) ≤ 1 / 20) (h29 : u ^ (-(0.29 : ℝ)) ≤ min 1 c / 8)
    (h19 : u ^ (-(0.19 : ℝ)) ≤ 1 / 8) (hs : 0 ≤ s)
    (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν)
    (hflow : TsFlowAt (clData E u γ m.im (Z, s) ν) (clData E u γ m.im (0, 0) (fun _ => m)) m s
      u 𝔟 Ca bInt) (hb : 0 ≤ bInt) :
    let d := clData E u γ m.im (Z, s) ν
    0 < d.m ∧ 0 < d.β ∧ (∀ a, 0 < d.y a) ∧ (∀ a b, 0 ≤ d.P a b) ∧
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) ∧ (∀ a, ∑ b, d.P a b = 1) ∧
      (∀ a, |d.y a - 1| ≤ 1 / 20) ∧
      (∀ a, d.mass a = symScale u γ m * Real.exp (-s) * d.y a ^ 2) ∧
      ‖analyticQ d.G d.β‖ ≤ 1 ∧ ‖pNat d‖ ≤ 1 ∧
      (Real.exp (-s) / min 1 c ≤ 1 / 4 → ‖analyticQ d.G d.β‖ ≤ 1 / 2) ∧
      LoewnerLe ((1 / 2 : ℝ) • refL (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap
        (symScale u γ m) s) d.Lap := by
  intro d
  have hγ : 0 < γ := hEC.base.1
  have hY : 0 < m.im := hc.trans_le hEC.free.im_ge
  have hmarg := smoothLine_margin hu (h45.trans (by norm_num)) h29 h19 hroot hflow hb
  have hRS : RootState d := edgeNode_rootState hu hγ hY (Z, s) ν hmarg
  obtain ⟨hP, hrow, hrev, -, -, -, -⟩ := field_markov d hRS
  obtain ⟨hpn, hQ1⟩ := smoothWindow_rootNorms d hRS
  have hy : ∀ a, 0 < d.y a := by
    obtain ⟨-, -, -, -, -, ⟨-, -, hy'⟩, -⟩ := id hRS
    exact hy'
  obtain ⟨-, -, h3, -⟩ := hflow
  have hsup : supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 20 := by
    have h4 := tsEvent_bQty_nonneg d
    change bQty d + bInt + supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ u ^ (-(0.45 : ℝ)) at h3
    linarith
  obtain ⟨-, -, hQ8, hL1, hL2⟩ := hmarg
  refine ⟨hRS.2.1, hRS.1, hy, hP, hrev, hrow, fun a => ?_, fun a => ?_, hQ1, hpn, fun hq => ?_,
    fun f => ?_⟩
  · refine smoothWindow_y hY (fun x => ?_) a
    exact (le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Set.finite_range _).bddAbove x).trans
      hsup
  · have e1 : d.mass a = d.β / d.m * d.y a ^ 2 := by simp only [RespData.mass, RespData.h]
    have e2 : d.β = m.im ^ 2 * (γ * Real.exp (-s)) := by simp only [d, clData, remVar]
    have e3 : d.m = u / m.im := by simp only [d, clData]
    rw [e1, e2, e3, symScale]
    field_simp
  · have hQR := lateSmoothSteps_norm_le (div_nonneg (lt_min one_pos hc).le (by norm_num)) hQ8
    have hR := lateSmoothSteps_norm_le (div_nonneg (Real.exp_pos _).le (lt_min one_pos hc).le)
      (edgeRefQ_le hc hEC s hs)
    have htri := norm_le_norm_sub_add (analyticQ d.G d.β)
      (refQ (analyticQ (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).G
        (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β) s)
    have h8 : min 1 c / 8 ≤ 1 / 8 := by
      have := min_le_left 1 c
      linarith
    change ‖analyticQ d.G d.β - refQ (analyticQ (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).G
      (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β) s‖ ≤ min 1 c / 8 at hQR
    linarith
  · have h1 := hL1 f
    have h2 := hL2 f
    rw [tw_scalar_c0 hu hγ hY] at h1 h2
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    change 7 / 8 * _ ≤ f ⬝ᵥ (d.Lap *ᵥ f) at h1
    change f ⬝ᵥ (d.Lap *ᵥ f) ≤ 9 / 8 * _ at h2
    linarith

/-! ### The steps and the joins of the runs -/

/-- A node of a run with its step ball: the next node has a root and `y` moves by at most
`ρ/(2Y)`. -/
private theorem smoothLine_stepY {E u γ 𝔟 ρ V : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {j i : ℕ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < m.im)
    (hji : k j ≤ i) (hsome : (stageRunE E u γ 𝔟 ρ m g ℰ k ω j i).isSome)
    (hball : ∀ q ∈ stepTestBound_U V ρ (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))),
      baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) ρ q
          ((stageRunE E u γ 𝔟 ρ m g ℰ k ω j i).getD 0) =
        some (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) ρ
          ((stageRunE E u γ 𝔟 ρ m g ℰ k ω j i).getD 0) q) ∧
      ∀ x, ‖stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) ρ
          ((stageRunE E u γ 𝔟 ρ m g ℰ k ω j i).getD 0) q x -
        (stageRunE E u γ 𝔟 ρ m g ℰ k ω j i).getD 0 x‖ ≤ ρ / 2)
    (hq : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
      (gridTime g (i + 1) - gridTime g i) < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ) :
    (stageRunE E u γ 𝔟 ρ m g ℰ k ω j (i + 1)).isSome ∧
      ∀ x, |(stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (i + 1)).y x -
        (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).y x| ≤ ρ / 2 / m.im := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
  have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ i))
  have hmem : (gridX g γ (i + 1) ω, gridTime g (i + 1) + Real.log (1 / (u * γ))) ∈
      stepTestBound_U V ρ (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) := by
    change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
      |gridTime g (i + 1) + Real.log (1 / (u * γ)) -
        (gridTime g i + Real.log (1 / (u * γ)))| < _
    rwa [add_sub_add_right_eq_sub, abs_of_nonneg hΔ]
  obtain ⟨hstep, hmove⟩ := hball _ hmem
  rw [hν, Option.getD_some] at hstep hmove
  have hrun : stageRunE E u γ 𝔟 ρ m g ℰ k ω j (i + 1) =
      some (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) ρ ν
        (gridX g γ (i + 1) ω, gridTime g (i + 1) + Real.log (1 / (u * γ)))) := by
    rw [stageRunE_succ E u γ 𝔟 ρ m g ℰ k ω j i hji, hν, Option.bind_some,
      (baseStep_shift hu hγ (stageBaseE m.im ℰ ω (j + 1)) E m.im ρ (fun d => pNat d) ν
        (gridX g γ (i + 1) ω) (gridTime g (i + 1))).1]
    exact hstep
  refine ⟨by rw [hrun, Option.isSome_some], fun x => ?_⟩
  have e : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (i + 1)).y x -
      (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).y x =
      (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) ρ ν
        (gridX g γ (i + 1) ω, gridTime g (i + 1) + Real.log (1 / (u * γ))) x - ν x).im / m.im := by
    simp only [stageRunDataE, baseData, RespData.y, hrun, hν, Option.getD_some, Complex.sub_im,
      Complex.div_ofReal_im]
    ring
  rw [e, abs_div, abs_of_pos hY]
  exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans (hmove x)) hY.le

open scoped Matrix.Norms.L2Operator in
/-- The join at `k_r`: the state after the jump has `|y' − y| ≤ t_*y`, and `Q` and `𝒫^♮` move by
at most `3ξ + 4t_*`. -/
private theorem smoothLine_join {E u γ 𝔟 ρ ξ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r : ℕ} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (hT : tStar 𝔟 ≤ 1 / 2)
    (hroot : (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω r).isSome)
    (hJ : JumpOk (stagePreE E u γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hA : JumpActive' (stagePreE E u γ 𝔟 ρ m g ℰ k ω r)
      (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k r)) ξ) :
    (∀ x, |(stageDataE E u γ 𝔟 ρ m g ℰ k ω (k r)).y x -
        (stagePreE E u γ 𝔟 ρ m g ℰ k ω r).y x| ≤
        tStar 𝔟 * (stagePreE E u γ 𝔟 ρ m g ℰ k ω r).y x) ∧
      ‖analyticQ (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k r)).G
          (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k r)).β -
        analyticQ (stagePreE E u γ 𝔟 ρ m g ℰ k ω r).G (stagePreE E u γ 𝔟 ρ m g ℰ k ω r).β‖ ≤
        3 * ξ + 4 * tStar 𝔟 ∧
      ‖pNat (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k r)) - pNat (stagePreE E u γ 𝔟 ρ m g ℰ k ω r)‖ ≤
        3 * ξ + 4 * tStar 𝔟 := by
  have hT0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg (one_pos.trans h𝔟).le _
  have hRS := rowBarrier_preRS hs hk hγ hu hY h𝔟 r hroot
  have hpost := rowNode_post E u γ 𝔟 ρ m g ℰ k ω r hroot hJ
  have hdd : stageDataE E u γ 𝔟 ρ m g ℰ k ω (k r) =
      stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r) :=
    (stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_succ_self r))).symm
  rw [hdd] at hA ⊢
  have hY0 : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hν : ∀ x, (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r)).ν x =
      (jumpState (stagePreE E u γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := fun x => by
    simp only [stageRunDataE, baseData, hpost, Option.getD_some]
    rw [mul_div_cancel_left₀ _ hY0]
  have hm' : 0 < (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r)).m := by
    have e : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r)).m = u / m.im := by
      simp only [stageRunDataE, baseData]
    rw [e]
    positivity
  have hβ' : 0 < (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r)).β := by
    have e : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r)).β =
        m.im ^ 2 * (γ * Real.exp (-gridTime g (k r))) := by
      simp only [stageRunDataE, baseData, remVar]
    rw [e]
    positivity
  generalize stageRunDataE E u γ 𝔟 ρ m g ℰ k ω r (k r) = d' at hA hν hm' hβ' ⊢
  generalize stagePreE E u γ 𝔟 ρ m g ℰ k ω r = d at hA hν hRS hJ ⊢
  have hyd : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, -, -, -, ⟨-, -, hy'⟩, -⟩ := id hRS
    exact hy'
  have hjump : ∀ x, ‖d'.ν x - d.ν x‖ ≤ |d.y x| * tStar 𝔟 := fun x => by
    rw [hν]
    simp only [jumpState, dite_eq_left hJ, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hJ.exists.choose_spec.1 x) (abs_nonneg _)
  have hyT : ∀ x, |d'.y x - d.y x| ≤ tStar 𝔟 * d.y x := fun x => by
    have h1 := hjump x
    rw [abs_of_pos (hyd x), mul_comm] at h1
    refine le_trans ?_ h1
    have h2 := Complex.abs_im_le_norm (d'.ν x - d.ν x)
    rw [Complex.sub_im] at h2
    exact h2
  obtain ⟨⟨⟨t₁, t₂, hsum, ht₂, hG, hQ⟩, -⟩, -⟩ := id hA
  have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hG 0 0)
  obtain ⟨-, hrow, hrev, -⟩ := field_markov d hRS
  refine ⟨hyT, ?_, ?_⟩
  · have h := lateSmoothSteps_norm_le ht₂ hQ
    linarith
  · refine lateSmoothSteps_norm_le (by linarith) ?_
    exact pNat_jump_le d d' ξ (tStar 𝔟) hRS.2.1 hRS.1 hm' hβ' hyd hT0 hT hyT hrev hrow
      (jumpActive'_jumpActive hA)

open scoped Matrix.Norms.L2Operator in
/-- The stage martingale sums of `Q` and `𝒫^♮` over a window of a stage before its stop are at
most `t + |Λ|τ`. -/
private theorem smoothLine_stageSigma {E u γ 𝔟 ρ t τ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {OK : GridSpace (Site l) n Ωs → ℕ → Prop} {ω : GridSpace (Site l) n Ωs} {j a b : ℕ}
    (htest : StageTestOKE E u γ 𝔟 ρ m g ℰ k OK smObs smObs t τ ω j)
    (ha : k j ≤ a) (hab : a ≤ b) (hb : b ≤ k j + stageStop (OK ω) k j)
    {O : RespData l → Matrix (Site l) (Site l) ℂ}
    (hO : O = (fun d => analyticQ d.G d.β) ∨ O = pNat) (hτ : 0 ≤ τ) :
    ‖∑ i ∈ Finset.Ico a b, smStepN E u γ 𝔟 ρ m g ℰ k ω j O i‖ ≤
      t + (Fintype.card (Site l) : ℝ) * τ := by
  obtain ⟨-, hprim, hchi⟩ := htest
  have hmem : (fun (_ : RespData l) (d : RespData l) => O d) ∈ (smObs (l := l)) := by
    rcases hO with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hsum : ∑ i ∈ Finset.Ico a b, smStepN E u γ 𝔟 ρ m g ℰ k ω j O i =
      gridPrimitive g γ (stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j (fun _ d => O d)) ω a b +
        of fun a' b' => ∑ i ∈ Finset.Ico a b, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
              (stageHess (stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j (fun _ d => O d) i)
                (gridX g γ i ω) a' b' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j (fun _ d => O d) i)
              (gridX g γ i ω) a' b').trace) := by
    simp only [smStepN, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold gridPrimitive
      exact Finset.sum_congr rfl fun i _ => by
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    · ext a' b'
      simp only [Matrix.sum_apply, of_apply]
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← lateSmoothSteps_opNorm_eq]
    exact hprim _ hmem a b ha hab hb
  · exact lateSmoothSteps_norm_le_entries hτ fun a' b' => by
      simp only [of_apply]
      exact hchi _ hmem a b ha hab hb a' b'

/-! ### The window at a node -/

open scoped Matrix.Norms.L2Operator in
/-- The smoothing line at the state of the run of stage `s_I` at the node `I`, from the comparison
on the window of length `(dExp/5000) log 𝔟` before `I`, with the nodes before `s₀` taken from the
clean run. -/
private theorem smoothLine_target {E u γ 𝔟 ρ c C Δ Ab B₀ CP Cv L₀ Ch C'' κs κc : ℝ}
    {B : ℝ → ℝ} {m : ℂ} {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {j sI I : ℕ}
    {incC : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Matrix (Site l) (Site l) ℂ}
    (hEnv : TwRowNode_Env l E u γ 𝔟 c C Δ Ab B₀ m)
    (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k) (hL₀ : 1 ≤ L₀)
    (hmesh : g.mesh ≤ 1) (hcu : 1 ≤ c ^ 3 * u)
    (hΔ20 : Δ ≤ 1 / 20) (hT : tStar 𝔟 ≤ 1 / 100)
    (hw : dExp / 5000 * Real.log 𝔟 + 1 ≤ dExp * Real.log 𝔟 / 2)
    (hQcl : Real.exp (-(dExp * Real.log 𝔟 / 2)) / min 1 c ≤ 1 / 4)
    (hlv : (l : ℝ) ^ 2 * ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) ≤ 𝔟 ^ (-(dExp / 100)))
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hρY : ρ / 2 / m.im ≤ 3 / 8000)
    (hroot0 : (rootPath E γ ρ m g ω (k 0)).isSome)
    (hcN : ∀ i ≤ k 0,
      let d := edgeDk E u γ ρ m g ω i
      0 < d.m ∧ 0 < d.β ∧ (∀ a, 0 < d.y a) ∧ (∀ a b, 0 ≤ d.P a b) ∧
        (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) ∧ (∀ a, ∑ b, d.P a b = 1) ∧
        (∀ a, |d.y a - 1| ≤ 1 / 20) ∧
        (∀ a, d.mass a = symScale u γ m * Real.exp (-gridTime g i) * d.y a ^ 2) ∧
        ‖analyticQ d.G d.β‖ ≤ 1 ∧ ‖pNat d‖ ≤ 1 ∧
        (Real.exp (-gridTime g i) / min 1 c ≤ 1 / 4 → ‖analyticQ d.G d.β‖ ≤ 1 / 2) ∧
        LoewnerLe ((1 / 2 : ℝ) • refL (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap
          (symScale u γ m) (gridTime g i)) d.Lap)
    (hClP : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ a b, a ≤ b → b ≤ k 0 →
      dExp * Real.log 𝔟 / 2 ≤ gridTime g a →
      ‖∑ i ∈ Finset.Ico a b, incC O i‖ ≤ 2 * 𝔟 ^ (-(dExp / 100)))
    (hClW : ∀ (i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ), i < k 0 →
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
      ‖O (edgeDk E u γ ρ m g ω (i + 1)) - O (edgeDk E u γ ρ m g ω i) -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
            (-O (edgeDk E u γ ρ m g ω i) +
              O (edgeDk E u γ ρ m g ω i) * O (edgeDk E u γ ρ m g ω i)) - incC O i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * κc)
    (hStW : ∀ (q i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ), k q ≤ i → i < k (q + 1) →
      i < n → dExp * Real.log 𝔟 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log u →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      TwRowNode_OK E u γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i →
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
      ‖O (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω q (i + 1)) -
          O (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω q i) -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
            (-O (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω q i) +
              O (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω q i) *
                O (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω q i)) -
          smStepN E u γ 𝔟 ρ m g ℰ k ω q O i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * κs)
    (hsteps : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ)
    (hheat : ∀ (r : ℝ) (d : RespData l),
      let d0 := clData (l := l) E u γ m.im (0, 0) (fun _ => m)
      let c₀ := d0.β / d0.m
      let ℓ := (c₀ * Real.exp (-r)) ^ (-(1 / 2 : ℝ))
      (∀ x, c₀ * Real.exp (-r) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-r)) →
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
      (∀ a, ∑ b, d.P a b = 1) →
      LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ r) d.Lap → 0 ≤ r → ℓ ≤ l →
      ℓ ≤ u ^ (B₀ + 1) →
      ∀ j : ℕ, C'' * Real.log u ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
          (Ch * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + Ch * ℓ / l)) ^ 2 * (∑ x, d.mass x * |f x|) ^ 2)
    (hCh : 0 < Ch)
    (hChm : Ch / Real.sqrt u ≤ Real.sqrt (Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1))))
    (hCP : 16 * Ch ≤ CP) (hκs : 0 ≤ κs) (hκc : 0 ≤ κc)
    (hη : ∀ t : ℝ, dExp / 5000 * Real.log 𝔟 ≤ t → t ≤ dExp / 5000 * Real.log 𝔟 + 1 →
      2 * ((t + 2) * (2 * 𝔟 ^ (-(dExp / 100))) +
        (3 * ((t + 2) * (2 * 𝔟 ^ (-(dExp / 100)))) * t + (κs + κc) * t +
          (3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟) * (t + 1) +
          6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh * t) * Real.exp (3 * t)) +
        Real.exp (-t) * (4 + 2 * (⌈C'' * Real.log u⌉₊ : ℝ)) ≤ 𝔟 ^ (-(dExp / 10000)))
    (htests : ∀ j' ≤ j, StageTestOKE E u γ 𝔟 ρ m g ℰ k (TwRowNode_OK E u γ 𝔟 ρ CP Cv Δ B m g ℰ k)
      smObs smObs (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j')
    (hjoin : ∀ j' ≤ j + 1,
      JumpOk (stagePreE E u γ 𝔟 ρ m g ℰ k ω j') (ℰ j' ω) (tStar 𝔟) ∧
        JumpActive' (stagePreE E u γ 𝔟 ρ m g ℰ k ω j')
          (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j')) (𝔟 ^ (-bjExp)))
    (hj : j < N) (hsI : sI ≤ j + 1) (hlo : k sI ≤ I) (hhi : I ≤ k (sI + 1))
    (hlast : sI = j + 1 → I = k sI)
    (hOrd : ∀ i', k 0 ≤ i' → i' < I →
      TwRowNode_Ord E u γ 𝔟 CP Cv Δ B m (stageDataE E u γ 𝔟 ρ m g ℰ k ω i') (gridTime g i')) :
    SmoothLine (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω sI I) 𝔟 CP := by
  obtain ⟨hk, hkN, hs0, hsN, hlenD⟩ := hdiv
  have h2u : 2 ≤ u := hEnv.h𝔪
  have hu0 : 0 < u := by linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hγ : 0 < γ := hEnv.hγ
  have hY0 : 0 < m.im := hEnv.hc.trans_le hEnv.hcY
  have h𝔟1 : 1 < 𝔟 := hEnv.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hk0I : k 0 ≤ I := (hk.monotone (Nat.zero_le sI)).trans hlo
  have hIj : I ≤ k (j + 1) := by
    rcases hsI.lt_or_eq with h | h
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h, h]
  have hT2 : tStar 𝔟 ≤ 1 / 2 := by linarith
  have hT0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟0.le _
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : ℝ, ξ' = 3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟 := ⟨_, rfl⟩
  have hξ'0 : 0 ≤ ξ' := by
    have := Real.rpow_nonneg h𝔟0.le (-bjExp)
    rw [hξ']
    positivity
  have hd0 : (0 : ℝ) < dExp := by norm_num [dExp]
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟1
  obtain ⟨hIn, htime, hrun⟩ := TwRowNode_path (CP := CP) (Cv := Cv) (B := B) hEnv g ℰ k ω hs
    hk N j sI I hj hkN hs0 hsN hρ hρV hroot0
    (fun r hr i h1 h2 h3 => (htests r hr).1 i h1 h2 h3) (fun r hr => (hjoin r hr).1) hsteps
    hsI hlo hhi hlast hOrd
  have hsge : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi =>
    hs0 ▸ tsEvent_time_mono g hi
  -- the window `[r, I]` of length `t ∈ [w, w + 1]`
  have hgt0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  have hsI0 : dExp * Real.log 𝔟 ≤ gridTime g I := hsge I hk0I
  have hw0 : 0 < dExp / 5000 * Real.log 𝔟 := by positivity
  obtain ⟨r, hrI, hw1, hw2⟩ := smoothLine_pickR (gridTime g) hgt0
    (fun i => (stb_step_le_mesh g i).trans hmesh) hw0 (w := dExp / 5000 * Real.log 𝔟)
    (I := I) (by nlinarith)
  have hsr : dExp * Real.log 𝔟 / 2 ≤ gridTime g r := by linarith
  have hs0r : 0 ≤ dExp * Real.log 𝔟 / 2 := by positivity
  obtain ⟨K, rfl⟩ : ∃ K, I = r + K := ⟨I - r, by omega⟩
  -- the run index of the window states
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ i, σ i = if i < r + K then lastJoin k i else sI :=
    ⟨_, fun _ => rfl⟩
  have hσrange : ∀ i, k 0 ≤ i → i ≤ r + K →
      σ i ≤ sI ∧ k (σ i) ≤ i ∧ i ≤ k (σ i + 1) ∧ (i < r + K → σ i = lastJoin k i) := by
    intro i hi0 hiI
    rcases hiI.lt_or_eq with h | h
    · have e : σ i = lastJoin k i := by simp only [hσ, h, ite_true]
      obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0
      refine ⟨?_, e ▸ h1, e ▸ h2.le, fun _ => e⟩
      rw [e]
      by_contra hcon
      have := hk.monotone (show sI + 1 ≤ lastJoin k i by omega)
      omega
    · have e : σ i = sI := by simp only [hσ, h, lt_irrefl, ite_false]
      rw [e, h]
      exact ⟨le_rfl, hlo, hhi, fun h' => absurd h' (lt_irrefl _)⟩
  have hσj : ∀ i, k 0 ≤ i → i < r + K → lastJoin k i ≤ j := by
    intro i hi0 hiI
    obtain ⟨h1, h2, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at h1 h2
    by_contra hcon
    have hq : lastJoin k i = j + 1 := by omega
    have := hlast (by omega)
    rw [hq] at h2
    omega
  have hsome : ∀ i, k 0 ≤ i → i ≤ r + K →
      (stageRunE E u γ 𝔟 ρ m g ℰ k ω (σ i) i).isSome := by
    intro i hi0 hiI
    obtain ⟨h1, h2, h3, -⟩ := hσrange i hi0 hiI
    exact (hrun (σ i) h1).1 i h2 (le_min h3 hiI)
  have hRS : ∀ i, k 0 ≤ i → i ≤ r + K →
      RootState (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω (σ i) i) := by
    intro i hi0 hiI
    obtain ⟨-, h2, h3, -⟩ := hσrange i hi0 hiI
    exact rowNode_rootState E u γ 𝔟 ρ m g ℰ k ω hs hk hγ hu0 hY0 h𝔟1 (σ i) i h2 h3
      (hsome i hi0 hiI)
  have hordS : ∀ i, k 0 ≤ i → i < r + K →
      TwRowNode_OK E u γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i := by
    intro i hi0 hiI
    obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0
    obtain ⟨hq, -, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at hq
    exact (hrun (lastJoin k i) hq).2.1 i h1 (lt_min h2 hiI)
  have hdrawS : ∀ i, k 0 ≤ i → i < r + K →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) := by
    intro i hi0 hiI
    obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0
    obtain ⟨hq, -, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at hq
    have hst := (hrun (lastJoin k i) hq).2.2
    have hmn : i < min (k (lastJoin k i + 1)) (r + K) := lt_min h2 hiI
    have hlt : i < k (lastJoin k i) +
        stageStop (TwRowNode_OK E u γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k (lastJoin k i) := by omega
    exact (htests (lastJoin k i) (hσj i hi0 hiI)).1 i h1 hlt (by omega)
  -- the window sequence
  obtain ⟨W, hWc, hWs⟩ : ∃ W : ℕ → RespData l,
      (∀ i, i < k 0 → W i = edgeDk E u γ ρ m g ω i) ∧
      (∀ i, k 0 ≤ i → W i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω (σ i) i) :=
    ⟨fun i => if i < k 0 then edgeDk E u γ ρ m g ω i
      else stageRunDataE E u γ 𝔟 ρ m g ℰ k ω (σ i) i,
      fun i h => by simp only [h, ite_true], fun i h => by simp only [not_lt.2 h, ite_false]⟩
  have hnode : ∀ i, r ≤ i → i < r + K →
      0 < (W i).m ∧ 0 < (W i).β ∧ (∀ a, 0 < (W i).y a) ∧ (∀ a b, 0 ≤ (W i).P a b) ∧
      (∀ a b, (W i).mass a * (W i).P a b = (W i).mass b * (W i).P b a) ∧
      (∀ a, ∑ b, (W i).P a b = 1) ∧ (∀ a, |(W i).y a - 1| ≤ 1 / 20) ∧
      (∀ a, (W i).mass a = symScale u γ m * Real.exp (-gridTime g i) * (W i).y a ^ 2) ∧
      ‖analyticQ (W i).G (W i).β‖ ≤ 1 / 2 ∧
      LoewnerLe ((1 / 2 : ℝ) • refL (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap
        (symScale u γ m) (gridTime g i)) (W i).Lap := by
    intro i hri hiI
    by_cases hi0 : i < k 0
    · rw [hWc i hi0]
      obtain ⟨hm1, hb1, hy1, hP1, hrev1, hrow1, hy2, hmass1, -, -, hQ1, hL1⟩ := hcN i hi0.le
      have hmc : 0 < min 1 c := lt_min one_pos hEnv.hc
      have hsi : dExp * Real.log 𝔟 / 2 ≤ gridTime g i := hsr.trans (tsEvent_time_mono g hri)
      have hqcl : Real.exp (-gridTime g i) / min 1 c ≤ 1 / 4 :=
        (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hmc.le).trans hQcl
      exact ⟨hm1, hb1, hy1, hP1, hrev1, hrow1, hy2, hmass1, hQ1 hqcl, hL1⟩
    · have hi0' : k 0 ≤ i := not_lt.1 hi0
      obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0'
      have hσi : σ i = lastJoin k i := (hσrange i hi0' hiI.le).2.2.2 hiI
      rw [hWs i hi0', hσi]
      have hNd := TwRowNode_node hEnv g ℰ k ω hs hk (lastJoin k i) i h1 h2 (hsge i hi0')
        (htime i hiI.le) hρ hρV (hordS i hi0' hiI)
      dsimp only at hNd
      obtain ⟨-, -, -, -, -, -, -, hRSd, hQ4, hy, -, -, -, hmass, hLo⟩ := hNd
      obtain ⟨hP, hrow, hrev, -, -, -, -⟩ := field_markov _ hRSd
      have hy0 : ∀ a, 0 < (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i) i).y a := by
        obtain ⟨-, -, -, -, -, ⟨-, -, hy'⟩, -⟩ := id hRSd
        exact hy'
      have hQn := lateSmoothSteps_norm_le (by norm_num) hQ4
      exact ⟨hRSd.2.1, hRSd.1, hy0, hP, hrev, hrow, fun a => (hy a).trans hΔ20, hmass,
        by linarith, hLo⟩
  -- the norms along the window
  have hnorm : ∀ i, i ≤ r + K →
      ‖analyticQ (W i).G (W i).β‖ ≤ 1 ∧ ‖pNat (W i)‖ ≤ 1 := by
    intro i hiI
    by_cases hi0 : i < k 0
    · rw [hWc i hi0]
      obtain ⟨-, -, -, -, -, -, -, -, hQ1, hpn, -, -⟩ := hcN i hi0.le
      exact ⟨hQ1, hpn⟩
    · rw [hWs i (not_lt.1 hi0)]
      exact (smoothWindow_rootNorms _ (hRS i (not_lt.1 hi0) hiI)).symm
  -- the joins
  have hjoinF : ∀ j', j' ≤ j + 1 → (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j').isSome →
      (∀ x, |(stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j')).y x -
          (stagePreE E u γ 𝔟 ρ m g ℰ k ω j').y x| ≤
        tStar 𝔟 * (stagePreE E u γ 𝔟 ρ m g ℰ k ω j').y x) ∧
      ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
        (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
        ‖O (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j')) - O (stagePreE E u γ 𝔟 ρ m g ℰ k ω j')‖ ≤
          ξ' := by
    intro j' hj' hroot
    have h := smoothLine_join hs hk hu0 hγ hY0 h𝔟1 hT2 hroot (hjoin j' hj').1 (hjoin j' hj').2
    rw [← hξ'] at h
    refine ⟨h.1, fun O hO => ?_⟩
    rcases hO with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  have hD0 : stageRunDataE E u γ 𝔟 ρ m g ℰ k ω 0 (k 0) =
      stageDataE E u γ 𝔟 ρ m g ℰ k ω (k 0) :=
    stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω 0 (k 0) le_rfl (hk (Nat.lt_succ_self 0))
  have hpre0 : stagePreE E u γ 𝔟 ρ m g ℰ k ω 0 = edgeDk E u γ ρ m g ω (k 0) :=
    (edgeStart_pre E u γ 𝔟 ρ m g ℰ k ω).1
  -- the state at the end of the window
  have hσI : σ (r + K) = sI := by simp only [hσ, lt_irrefl, ite_false]
  have hyI : ∀ a, 9 / 16 ≤ (W (r + K)).y a := by
    obtain ⟨p, hp⟩ : ∃ p, r + K = p + 1 := ⟨r + K - 1, by omega⟩
    by_cases hp0 : p < k 0
    · have hI0 : r + K = k 0 := by omega
      have hsI0' : sI = 0 := by
        by_contra h
        have := hk (show 0 < sI by omega)
        omega
      rw [hWs _ hk0I, hσI, hsI0', hI0, hD0]
      intro a
      have hj0 := hjoinF 0 (Nat.zero_le _)
        (by rw [(edgeStart_pre E u γ 𝔟 ρ m g ℰ k ω).2]; exact hroot0)
      have h3 : |(stagePreE E u γ 𝔟 ρ m g ℰ k ω 0).y a - 1| ≤ 1 / 20 + 3 / 8000 := by
        rw [hpre0]
        obtain ⟨-, -, -, -, -, -, hy2, -⟩ := hcN (k 0) le_rfl
        have := hy2 a
        linarith only [this]
      exact smoothLine_yjump h3 (hj0.1 a) hT
    · have hp0' : k 0 ≤ p := not_lt.1 hp0
      have hpI : p < r + K := by omega
      have hrp : r ≤ p := by omega
      obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hp0'
      obtain ⟨q, hq⟩ : ∃ q, q = lastJoin k p := ⟨_, rfl⟩
      rw [← hq] at h1 h2
      have hσp : σ p = q := by rw [hq]; exact (hσrange p hp0' hpI.le).2.2.2 hpI
      have hnp := hnode p hrp hpI
      rw [hWs p hp0', hσp] at hnp
      obtain ⟨-, -, -, -, -, -, hy1p, -⟩ := hnp
      have hNp := TwRowNode_node hEnv g ℰ k ω hs hk q p h1 h2 (hsge p hp0') (htime p hpI.le)
        hρ hρV (hordS p hp0' hpI)
      dsimp only at hNp
      have hsp : (stageRunE E u γ 𝔟 ρ m g ℰ k ω q p).isSome := by
        have := hsome p hp0' hpI.le
        rwa [hσp] at this
      obtain ⟨hsp1, hyst⟩ := smoothLine_stepY hu0 hγ hY0 h1 hsp hNp.1
        (hsteps p (by omega) (hdrawS p hp0' hpI))
      have hnext := smoothLine_sigNext hk hlo hhi hp0' hpI
      rw [← hp, ← hq] at hnext
      simp only [lt_irrefl, ite_false] at hnext
      rw [hWs _ hk0I, hσI]
      rcases hnext with h | ⟨h, hk1⟩
      · rw [h, hp]
        exact fun a => smoothLine_ylow (smoothLine_ystep (hy1p a) (hyst a) hρY)
      · rw [h, hk1, stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω (q + 1) (k (q + 1)) le_rfl
          (hk (Nat.lt_succ_self _))]
        have hqj : q + 1 ≤ j + 1 := by have := hσj p hp0' hpI; omega
        rw [← hp, hk1] at hsp1 hyst
        rw [stageRunE_eq_pre] at hsp1
        rw [stageRunDataE_eq_pre] at hyst
        have hj1 := hjoinF (q + 1) hqj hsp1
        exact fun a => smoothLine_yjump (smoothLine_ystep (hy1p a) (hyst a) hρY) (hj1.1 a) hT
  -- the increments
  obtain ⟨inc, hIc, hIs⟩ : ∃ inc : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ →
      Matrix (Site l) (Site l) ℂ,
      (∀ O i, i < k 0 → inc O i = incC O i) ∧
      (∀ O i, k 0 ≤ i → inc O i = smStepN E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i) O i) :=
    ⟨fun O i => if i < k 0 then incC O i else smStepN E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i) O i,
      fun O i h => by simp only [h, ite_true], fun O i h => by simp only [not_lt.2 h, ite_false]⟩
  -- the steps of the window
  have hstepW : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ i, r ≤ i → i < r + K →
      ‖O (W (i + 1)) - O (W i) - ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-O (W i) + O (W i) * O (W i)) - inc O i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * (κs + κc) +
          (if i + 1 ∈ (Finset.range (N + 1)).image k then ξ' else 0) := by
    intro O hO i hri hiI
    have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ i))
    have hite : 0 ≤ (if i + 1 ∈ (Finset.range (N + 1)).image k then ξ' else 0) := by
      split_ifs
      · exact hξ'0
      · exact le_rfl
    have hκs' : (gridTime g (i + 1) - gridTime g i) * κs ≤
        (gridTime g (i + 1) - gridTime g i) * (κs + κc) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκc]) hΔs
    have hκc' : (gridTime g (i + 1) - gridTime g i) * κc ≤
        (gridTime g (i + 1) - gridTime g i) * (κs + κc) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκs]) hΔs
    by_cases hcl1 : i + 1 < k 0
    · rw [hWc i (by omega), hWc (i + 1) hcl1, hIc O i (by omega)]
      exact (hClW i O (by omega) hO).trans (by linarith only [hκc', hite])
    by_cases hcl2 : i + 1 = k 0
    · have hσ0 : σ (k 0) = 0 := by
        have h := (hσrange (k 0) le_rfl hk0I).2.1
        exact Nat.le_zero.1 (hk.le_iff_le.1 (h.trans (hk.monotone (Nat.zero_le 0))))
      have hb := hClW i O (by omega) hO
      rw [hWc i (by omega), hIc O i (by omega)]
      rw [hcl2] at hb hκc' ⊢
      rw [hWs (k 0) le_rfl, hσ0, hD0]
      rw [← hpre0] at hb
      have hj := (hjoinF 0 (Nat.zero_le _)
        (by rw [(edgeStart_pre E u γ 𝔟 ρ m g ℰ k ω).2]; exact hroot0)).2 O hO
      have h3 := smoothLine_jumpStep _ _ _ _ _ hb hj
      have hmem : k 0 ∈ (Finset.range (N + 1)).image k :=
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos N), rfl⟩
      simp only [hmem, ite_true]
      exact h3.trans (by linarith only [hκc'])
    have hi0 : k 0 ≤ i := by omega
    obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0
    have hσi : σ i = lastJoin k i := (hσrange i hi0 hiI.le).2.2.2 hiI
    have hqsI : lastJoin k i ≤ sI := by have := (hσrange i hi0 hiI.le).1; rwa [hσi] at this
    have hqj := hσj i hi0 hiI
    rw [hWs i hi0, hWs (i + 1) (by omega), hσi, hIs O i hi0]
    have hb := hStW (lastJoin k i) i O h1 h2 (by omega) (hsge i hi0) (htime i hiI.le)
      (hdrawS i hi0 hiI) (hordS i hi0 hiI) hO
    have hnext := smoothLine_sigNext hk hlo hhi hi0 hiI
    rw [hσ (i + 1)]
    rcases hnext with h | ⟨h, hk1⟩
    · rw [h]
      exact hb.trans (by linarith only [hκs', hite])
    · rw [h]
      have hP : stageRunDataE E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i) (i + 1) =
          stagePreE E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i + 1) := by
        rw [hk1]; exact stageRunDataE_eq_pre E u γ 𝔟 ρ m g ℰ k ω _
      have hD : stageRunDataE E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i + 1) (i + 1) =
          stageDataE E u γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i + 1)) := by
        rw [hk1]
        exact stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω _ _ le_rfl (hk (Nat.lt_succ_self _))
      rw [hP] at hb
      rw [hD]
      have hroot : (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω (lastJoin k i + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact (hrun _ hqsI).1 _ (hk.monotone (Nat.le_succ _)) (le_min le_rfl (by omega))
      have hj := (hjoinF _ (by omega) hroot).2 O hO
      have h3 := smoothLine_jumpStep _ _ _ _ _ hb hj
      have hmem : i + 1 ∈ (Finset.range (N + 1)).image k :=
        Finset.mem_image.2 ⟨lastJoin k i + 1, Finset.mem_range.2 (by omega), hk1.symm⟩
      simp only [hmem, ite_true]
      exact h3.trans (by linarith only [hκs'])
  -- the martingale pieces between joins
  have hτ4 : (0 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hx0 : 0 ≤ 𝔟 ^ (-(dExp / 100)) := Real.rpow_nonneg h𝔟0.le _
  have hpiece : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ a b, r ≤ a → a ≤ b → b ≤ r + K →
      (∀ j' ≤ N, ¬ (a < k j' ∧ k j' < b)) →
      ‖∑ i ∈ Finset.Ico a b, inc O i‖ ≤ 2 * 𝔟 ^ (-(dExp / 100)) := by
    intro O hO a b hra hab hbI hnj
    by_cases hb0 : b ≤ k 0
    · rw [Finset.sum_congr rfl fun i hi => hIc O i (by have := Finset.mem_Ico.1 hi; omega)]
      exact hClP O hO a b hab hb0 (hsr.trans (tsEvent_time_mono g hra))
    by_cases ha0 : k 0 ≤ a
    · rcases hab.lt_or_eq with hab' | hab'
      · obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk ha0
        have haI : a < r + K := by omega
        have hσa : σ a = lastJoin k a := (hσrange a ha0 haI.le).2.2.2 haI
        have hqsI : lastJoin k a ≤ sI := by have := (hσrange a ha0 haI.le).1; rwa [hσa] at this
        have hqj := hσj a ha0 haI
        have hbq : b ≤ k (lastJoin k a + 1) := by
          by_contra hcon
          exact hnj (lastJoin k a + 1) (by omega) ⟨h2, by omega⟩
        rw [Finset.sum_congr rfl fun i hi => by
          have := Finset.mem_Ico.1 hi
          rw [hIs O i (by omega), smoothLine_lastJoin hk (by omega : k (lastJoin k a) ≤ i)
            (by omega : i < k (lastJoin k a + 1))]]
        have hst := (hrun _ hqsI).2.2
        have hmn : b ≤ min (k (lastJoin k a + 1)) (r + K) := le_min hbq hbI
        have hb' : b ≤ k (lastJoin k a) +
            stageStop (TwRowNode_OK E u γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k (lastJoin k a) := by omega
        have h := smoothLine_stageSigma (htests _ hqj) h1 hab hb' hO hτ4
        rw [typicalImproveSteps_card] at h
        linarith
      · subst hab'
        simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
        linarith
    · exact absurd ⟨by omega, by omega⟩ (hnj 0 (Nat.zero_le N))
  -- the facts at the first node `r` and the heat bound there
  obtain ⟨hmr, hβr, hyr, hPr, hrevr, hrowr, hy1r, hmassr, hQr, hLr⟩ := hnode r le_rfl hrI
  have hc0e : (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m = symScale u γ m :=
    tw_scalar_c0 hu0 hγ hY0
  have hh0 : 0 < symScale u γ m := by
    unfold symScale
    positivity
  have hlpos : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  obtain ⟨hℓ0, hℓl⟩ := smoothLine_ell (u := u) (γ := γ) (Y := m.im) (s := gridTime g r)
    (L := (l : ℝ)) hu1 hγ hEnv.hc hEnv.hcY hcu (htime r hrI.le) hEnv.hl hlpos
  rw [show m.im ^ 3 * γ / u = symScale u γ m from rfl] at hℓ0 hℓl
  have hsq𝔪 : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hsq1 : 1 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by norm_num) hu0.le]
    linarith
  have hℓl' : (symScale u γ m * Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) ≤ (l : ℝ) :=
    (le_mul_of_one_le_right hℓ0 hsq1).trans hℓl
  have hmassB : ∀ x, symScale u γ m * Real.exp (-gridTime g r) / 2 ≤ (W r).mass x ∧
      (W r).mass x ≤ 2 * symScale u γ m * Real.exp (-gridTime g r) := by
    intro x
    rw [hmassr x, mul_assoc 2]
    exact smoothLine_massBounds (mul_nonneg hh0.le (Real.exp_pos _).le) (hy1r x)
  have hheatr := hheat (gridTime g r) (W r)
  dsimp only at hheatr
  rw [hc0e] at hheatr
  have hheatr' := hheatr hmassB hrevr hPr hrowr hLr (tsEvent_time_nonneg g r) hℓl'
    (hℓl'.trans hEnv.hlB)
  -- the state at the end of the window
  have hRSI := hRS (r + K) hk0I le_rfl
  rw [← hWs (r + K) hk0I] at hRSI
  obtain ⟨-, -, hrevI, -, -, -, -⟩ := field_markov _ hRSI
  have hmassI : ∀ a, (W (r + K)).mass a =
      symScale u γ m * Real.exp (-gridTime g (r + K)) * (W (r + K)).y a ^ 2 := by
    rw [hWs (r + K) hk0I]
    exact smoothLine_massRun E u γ 𝔟 ρ m g ℰ k ω _ _ hu0 hY0
  -- the error of the window
  have hL0t : Ch * (symScale u γ m * Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) / l ≤
      Real.sqrt (Real.exp (-(gridTime g (r + K) - gridTime g r))) := by
    refine le_trans ?_ (hChm.trans (Real.sqrt_le_sqrt (Real.exp_le_exp.2 (by linarith))))
    rw [div_le_div_iff₀ hlpos hsq𝔪, mul_assoc]
    exact mul_le_mul_of_nonneg_left hℓl hCh.le
  have hline := smoothWindow_line (W := W) (s := gridTime g) (k := k) (N := N) (r := r) (K := K)
    (incQ := inc fun d => analyticQ d.G d.β) (incP := inc pNat) (κ := κs + κc) (ξ := ξ')
    (μ := g.mesh) (C'' := C'') (CP := CP) (𝔟 := 𝔟) (𝔪 := u)
    hk (fun i => tsEvent_time_mono g (Nat.le_succ i)) (fun i => stb_step_le_mesh g i)
    (fun j' hj' => hL₀.trans (hlenD j' hj').1)
    (fun i hi => (hnorm (r + i) (by omega)).1)
    (fun i hi => (hnorm (r + i) (by omega)).2)
    (fun a b h1 h2 h3 h4 => hpiece _ (Or.inl rfl) a b h1 h2 h3 h4)
    (fun a b h1 h2 h3 h4 => hpiece _ (Or.inr rfl) a b h1 h2 h3 h4)
    (fun i hi => hstepW _ (Or.inl rfl) (r + i) (by omega) (by omega))
    (fun i hi => hstepW _ (Or.inr rfl) (r + i) (by omega) (by omega))
    (by positivity) hξ'0 hh0.le hmr hβr hyr
    hrevr (fun a => by have := abs_le.1 (hy1r a); linarith only [this.2]) hmassr hQr
    hRSI.2.1 hRSI.1 hyI hrevI hmassI hheatr' hCh (by positivity) hL0t hCP
    (by rw [hξ']; exact hη _ (by linarith) (by linarith))
  rwa [hWs (r + K) hk0I, hσI] at hline

/-! ### The constants -/

/-- The drift rate of the window: `κ_s + κ_c ≤ K(1 + log 𝔟)²𝔟^{−dExp/100}` with the stage rate
`κ_s = L^{−2} + C₂(1 + log l)√(𝔟^{−dExp/12})` and the clean rate
`κ_c = L^{−2} + C₃(1 + log u)u^{−.4}`, `L = l²`. -/
private theorem smoothLine_kappa {𝔟 u L ll lm C₂ C₃ B₀ Ab : ℝ} (h𝔟 : 1 ≤ 𝔟) (h𝔟u : 𝔟 ≤ 2 * u)
    (hu : 1 ≤ u) (hL : 𝔟 ≤ L) (hll0 : 0 ≤ ll) (hll : ll ≤ (B₀ + 1) * Ab * Real.log 𝔟)
    (hlm : lm ≤ Ab * Real.log 𝔟) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB₀ : 0 ≤ B₀)
    (hAb : 1 ≤ Ab) :
    L ^ (-(2 : ℝ)) + C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) +
        (L ^ (-(2 : ℝ)) + C₃ * (1 + lm) * u ^ (-(0.4 : ℝ))) ≤
      (2 + C₂ * (1 + (B₀ + 1) * Ab) + C₃ * (1 + Ab) * 5) * (1 + Real.log 𝔟) ^ 2 *
        𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hu0 : 0 < u := by linarith
  have hlb : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + Real.log 𝔟 := ⟨_, rfl⟩
  rw [← hP]
  have hP1 : 1 ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = 𝔟 ^ (-(dExp / 100)) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg h𝔟0.le _
  have hL2 : L ^ (-(2 : ℝ)) ≤ x := by
    rw [hx]
    calc L ^ (-(2 : ℝ)) ≤ 𝔟 ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔟0 hL (by norm_num)
      _ ≤ 𝔟 ^ (-(dExp / 100)) := Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
  have hs1 : Real.sqrt (𝔟 ^ (-(dExp / 12))) ≤ x := by
    rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
  have hs2 : u ^ (-(0.4 : ℝ)) ≤ 5 * x := by
    have h1 : 𝔟 ^ (dExp / 100) ≤ 5 * u ^ (0.4 : ℝ) := by
      refine (Real.rpow_le_rpow h𝔟0.le h𝔟u (by norm_num [dExp])).trans ?_
      rw [Real.mul_rpow (by norm_num) hu0.le]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hu (by norm_num [dExp]))
        (Real.rpow_nonneg hu0.le _) (by norm_num)
      exact ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num [dExp] : dExp / 100 ≤ 1)).trans (Real.rpow_one 2).le).trans (by norm_num)
    have hp : 0 < 𝔟 ^ (dExp / 100) := Real.rpow_pos_of_pos h𝔟0 _
    have hq : 0 < u ^ (0.4 : ℝ) := Real.rpow_pos_of_pos hu0 _
    rw [hx, Real.rpow_neg hu0.le, Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, le_div_iff₀ hp,
      inv_mul_le_iff₀ hq, mul_comm (u ^ (0.4 : ℝ))]
    exact h1
  have hll' : 1 + ll ≤ (1 + (B₀ + 1) * Ab) * P := by
    have : (B₀ + 1) * Ab * Real.log 𝔟 ≤ (1 + (B₀ + 1) * Ab) * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by linarith) hlb
    have h1 : 1 ≤ 1 + (B₀ + 1) * Ab := by nlinarith
    nlinarith
  have hlm' : 1 + lm ≤ (1 + Ab) * P := by nlinarith
  have hA : C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) ≤
      C₂ * (1 + (B₀ + 1) * Ab) * P ^ 2 * x := by
    have h1 : (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) ≤ ((1 + (B₀ + 1) * Ab) * P ^ 2) * x := by
      refine mul_le_mul ?_ hs1 (Real.sqrt_nonneg _) (by positivity)
      have : 0 ≤ 1 + (B₀ + 1) * Ab := by positivity
      nlinarith
    calc C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12)))
        = C₂ * ((1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by ring
      _ ≤ C₂ * (((1 + (B₀ + 1) * Ab) * P ^ 2) * x) := mul_le_mul_of_nonneg_left h1 hC₂
      _ = _ := by ring
  have hB : C₃ * (1 + lm) * u ^ (-(0.4 : ℝ)) ≤ C₃ * (1 + Ab) * 5 * P ^ 2 * x := by
    have h1 : (1 + lm) * u ^ (-(0.4 : ℝ)) ≤ ((1 + Ab) * P ^ 2) * (5 * x) := by
      refine mul_le_mul ?_ hs2 (Real.rpow_nonneg hu0.le _) (by positivity)
      nlinarith
    calc C₃ * (1 + lm) * u ^ (-(0.4 : ℝ))
        = C₃ * ((1 + lm) * u ^ (-(0.4 : ℝ))) := by ring
      _ ≤ C₃ * (((1 + Ab) * P ^ 2) * (5 * x)) := mul_le_mul_of_nonneg_left h1 hC₃
      _ = _ := by ring
  have hCx : 2 * x ≤ 2 * P ^ 2 * x := by nlinarith
  nlinarith

/-- `⌈C'' log u⌉ ≤ max(C'', 0)A_b log 𝔟 + 1` for `log u ≤ A_b log 𝔟`. -/
private theorem smoothLine_ceil {C'' lm lb Ab : ℝ} (hlm0 : 0 ≤ lm) (hlm : lm ≤ Ab * lb) :
    (⌈C'' * lm⌉₊ : ℝ) ≤ max C'' 0 * Ab * lb + 1 := by
  have h1 : C'' * lm ≤ max C'' 0 * Ab * lb := by
    calc C'' * lm ≤ max C'' 0 * lm := mul_le_mul_of_nonneg_right (le_max_left _ _) hlm0
      _ ≤ max C'' 0 * (Ab * lb) := mul_le_mul_of_nonneg_left hlm (le_max_right _ _)
      _ = _ := by ring
  have h2 : 0 ≤ max C'' 0 * Ab * lb := by
    have : 0 ≤ max C'' 0 * lm := mul_nonneg (le_max_right _ _) hlm0
    calc (0 : ℝ) ≤ max C'' 0 * lm := this
      _ ≤ max C'' 0 * (Ab * lb) := mul_le_mul_of_nonneg_left hlm (le_max_right _ _)
      _ = _ := by ring
  have h3 : (⌈C'' * lm⌉₊ : ℝ) ≤ ⌈max C'' 0 * Ab * lb⌉₊ := by exact_mod_cast Nat.ceil_mono h1
  have h4 := Nat.ceil_lt_add_one h2
  linarith

/-- The jump `3𝔟^{−b_j} + 4t_* ≤ 𝔟^{−dExp/100}`, the chaos level `L · L^{−4} ≤ 𝔟^{−dExp/100}` and
the mesh term `6L²μ ≤ 𝔟^{−dExp/100}` for `μ ≤ L^{−A}`, `A ≥ 4`, `6 ≤ 𝔟 ≤ L`. -/
private theorem smoothLine_levels {𝔟 L μ A : ℝ} (h𝔟 : 6 ≤ 𝔟) (hL : 𝔟 ≤ L) (hA : 4 ≤ A)
    (hμ : μ ≤ L ^ (-A)) (h7 : 7 * 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 100))) :
    L * L ^ (-(4 : ℝ)) ≤ 𝔟 ^ (-(dExp / 100)) ∧
      3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟 ≤ 𝔟 ^ (-(dExp / 100)) ∧
      6 * L ^ 2 * μ ≤ 𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hb1 : 𝔟 ^ (-(1 : ℝ)) ≤ 𝔟 ^ (-(dExp / 100)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [dExp])
  have hLb : L ^ (-(1 : ℝ)) ≤ 𝔟 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔟0 hL (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have e : L * L ^ (-(4 : ℝ)) = L ^ (-(3 : ℝ)) := by
      rw [show (-(3 : ℝ)) = 1 + -(4 : ℝ) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [e]
    have : L ^ (-(3 : ℝ)) ≤ L ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  · have hT : tStar 𝔟 ≤ 𝔟 ^ (-bjExp) := by
      unfold tStar
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bcExp, kwExp, bjExp])
    linarith
  · have h1 : μ ≤ L ^ (-(4 : ℝ)) :=
      hμ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have e : L ^ 2 * L ^ (-(4 : ℝ)) = L ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
      norm_num
    have h2 : 6 * L ^ (-(2 : ℝ)) ≤ L ^ (-(1 : ℝ)) := by
      have e2 : L ^ (-(2 : ℝ)) = L ^ (-(1 : ℝ)) * L ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hL0]; norm_num
      have h3 : L ^ (-(1 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg_one, inv_le_comm₀ hL0 (by norm_num)]
        linarith
      have h4 : 0 ≤ L ^ (-(1 : ℝ)) := Real.rpow_nonneg hL0.le _
      rw [e2]
      nlinarith
    calc 6 * L ^ 2 * μ ≤ 6 * L ^ 2 * L ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 6 * L ^ (-(2 : ℝ)) := by rw [mul_assoc, e]
      _ ≤ _ := by linarith

/-- A constant and a constant times `log x` are below `x^e` for large `x`. -/
private theorem smoothLine_big (K e : ℝ) (hK : 0 ≤ K) (he : 0 < e) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → K ≤ x ^ e := by
  obtain ⟨M, hM1, hM⟩ := smoothWindow_poly K e he
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hl : 0 ≤ Real.log x := Real.log_nonneg (hM1.trans hx)
  have h1 : 1 ≤ (1 + Real.log x) ^ 3 := one_le_pow₀ (by linarith)
  exact le_trans (le_mul_of_one_le_right hK h1) (hM x hx)

/-- `x^{−e} ≤ c` once `c⁻¹ ≤ x^e`. -/
private theorem smoothLine_negpow {x e c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c⁻¹ ≤ x ^ e) :
    x ^ (-e) ≤ c := by
  rw [Real.rpow_neg hx.le]
  have h0 : 0 < c⁻¹ := inv_pos.2 hc
  calc (x ^ e)⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ h0 h
    _ = c := inv_inv c

/-- The numerical facts of the window in `u` and `𝔟` alone, for `u` large and
`u^{1/A_b} ≤ 𝔟 ≤ 2u`. -/
private theorem smoothLine_numbers (Ab ϑ Ch c M : ℝ) (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ)
    (hCh : 0 < Ch) (hc : 0 < c) :
    ∃ u₁ : ℝ, 2 ≤ u₁ ∧ ∀ u 𝔟 : ℝ, u₁ ≤ u → u ^ (1 / Ab) ≤ 𝔟 → 𝔟 ≤ 2 * u →
    M ≤ 𝔟 ∧ 6 ≤ 𝔟 ∧ 𝔟 ^ (-ϑ) ≤ 1 / 40 ∧ tStar 𝔟 ≤ 1 / 100 ∧
      7 * 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 100)) ∧
      dExp / 5000 * Real.log 𝔟 + 1 ≤ dExp * Real.log 𝔟 / 2 ∧
      2 * Ch / Real.sqrt u ≤ 𝔟 ^ (-(dExp / 10000)) ∧ 𝔟 ^ (-(dExp / 2)) ≤ min 1 c / 4 ∧
      1 ≤ c ^ 3 * u ∧ 4000 / (3 * c) ≤ u := by
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨M₁, hM₁, h₁⟩ := smoothLine_big 40 ϑ (by norm_num) hϑ
  obtain ⟨M₂, hM₂, h₂⟩ := smoothLine_big 100 (bcExp - 50 * kwExp) (by norm_num)
    (by norm_num [bcExp, kwExp])
  obtain ⟨M₃, hM₃, h₃⟩ := smoothLine_big 7 (bjExp - dExp / 100) (by norm_num)
    (by norm_num [bjExp, dExp])
  obtain ⟨M₆, hM₆, h₆⟩ := smoothLine_big (4 / min 1 c) (dExp / 2) (by positivity) (by positivity)
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = max (max (max M (max M₁ M₂)) (max M₃ M₆))
      (max 6 (Real.exp (1 / (dExp / 2 - dExp / 5000)))) := ⟨_, rfl⟩
  have hMb6 : 6 ≤ Mb := by
    rw [hMb]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨max (max (Mb ^ Ab) ((2 * Ch) ^ 4)) (max (max (1 / c ^ 3) (4000 / (3 * c))) 2),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro u 𝔟 hu h𝔟l h𝔟u
  have hu2 : 2 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu0 : 0 < u := by linarith
  have hMb𝔟 : Mb ≤ 𝔟 := by
    calc Mb = (Mb ^ Ab) ^ (1 / Ab) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hAb0.ne', Real.rpow_one]
      _ ≤ u ^ (1 / Ab) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
          (((le_max_left _ _).trans (le_max_left _ _)).trans hu) (by positivity)
      _ ≤ 𝔟 := h𝔟l
  have hge : ∀ y, y ≤ Mb → y ≤ 𝔟 := fun y hy => hy.trans hMb𝔟
  have hM𝔟 : M ≤ 𝔟 := hge _ (hMb ▸ (((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)))
  have hM₁𝔟 : M₁ ≤ 𝔟 := hge _ (hMb ▸ (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans (le_max_left _ _))
  have hM₂𝔟 : M₂ ≤ 𝔟 := hge _ (hMb ▸ (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans (le_max_left _ _))
  have hM₃𝔟 : M₃ ≤ 𝔟 := hge _ (hMb ▸ (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)))
  have hM₆𝔟 : M₆ ≤ 𝔟 := hge _ (hMb ▸ (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)))
  have h6𝔟 : 6 ≤ 𝔟 := hge _ hMb6
  have hexp𝔟 : Real.exp (1 / (dExp / 2 - dExp / 5000)) ≤ 𝔟 :=
    hge _ (hMb ▸ (le_max_right _ _).trans (le_max_right _ _))
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have h𝔟sq : 𝔟 ≤ u ^ 2 := by nlinarith
  refine ⟨hM𝔟, h6𝔟, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact smoothLine_negpow h𝔟0 (by norm_num) (by norm_num; exact h₁ 𝔟 hM₁𝔟)
  · unfold tStar
    exact smoothLine_negpow h𝔟0 (by norm_num) (by norm_num; exact h₂ 𝔟 hM₂𝔟)
  · have h7 := h₃ 𝔟 hM₃𝔟
    have e : 𝔟 ^ (-bjExp) = 𝔟 ^ (-(dExp / 100)) * (𝔟 ^ (bjExp - dExp / 100))⁻¹ := by
      rw [← Real.rpow_neg h𝔟0.le, ← Real.rpow_add h𝔟0]
      ring_nf
    rw [e]
    have hp : 0 < 𝔟 ^ (bjExp - dExp / 100) := Real.rpow_pos_of_pos h𝔟0 _
    have hq : 0 ≤ 𝔟 ^ (-(dExp / 100)) := Real.rpow_nonneg h𝔟0.le _
    calc 7 * (𝔟 ^ (-(dExp / 100)) * (𝔟 ^ (bjExp - dExp / 100))⁻¹)
        = 𝔟 ^ (-(dExp / 100)) * (7 / 𝔟 ^ (bjExp - dExp / 100)) := by ring
      _ ≤ 𝔟 ^ (-(dExp / 100)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hq
          rw [div_le_one hp]
          exact h7
      _ = _ := mul_one _
  · have hlog : 1 / (dExp / 2 - dExp / 5000) ≤ Real.log 𝔟 := by
      rw [← Real.log_exp (1 / (dExp / 2 - dExp / 5000))]
      exact Real.log_le_log (Real.exp_pos _) hexp𝔟
    have hpos : 0 < dExp / 2 - dExp / 5000 := by norm_num [dExp]
    rw [div_le_iff₀ hpos] at hlog
    linarith
  · have h1 : 2 * Ch ≤ u ^ (1 / 4 : ℝ) := by
      have h4 : (2 * Ch) ^ 4 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
      have h5 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hu0.le _)
        (by norm_num : (4 : ℕ) ≠ 0)).1 (h4.trans_eq h5.symm)
    have h2 : 𝔟 ^ (dExp / 10000) ≤ u ^ (1 / 4 : ℝ) := by
      calc 𝔟 ^ (dExp / 10000) ≤ (u ^ 2) ^ (dExp / 10000) :=
            Real.rpow_le_rpow h𝔟0.le h𝔟sq (by positivity)
        _ = u ^ (2 * (dExp / 10000)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
            norm_num
        _ ≤ u ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])
    have hp : 0 < 𝔟 ^ (dExp / 10000) := Real.rpow_pos_of_pos h𝔟0 _
    have hsq : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
    have h3 : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
      rw [← Real.rpow_add hu0, Real.sqrt_eq_rpow]
      norm_num
    rw [Real.rpow_neg h𝔟0.le, div_le_iff₀ hsq, ← div_eq_inv_mul, le_div_iff₀ hp, ← h3]
    exact mul_le_mul h1 h2 hp.le (Real.rpow_nonneg hu0.le _)
  · exact smoothLine_negpow h𝔟0 (by positivity) (by rw [inv_div]; exact h₆ 𝔟 hM₆𝔟)
  · have h1 : 1 / c ^ 3 ≤ u :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hu
    rw [div_le_iff₀ (pow_pos hc 3)] at h1
    linarith
  · exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hu

/-! ### The line -/

set_option maxHeartbeats 1000000 in
-- the window estimate is instantiated with all the facts of the runs
open scoped Matrix.Norms.L2Operator in
/-- The smoothing (17.8) [eq:W8] holds on `[s₀, 60 log u]` at the frame of the warm stage, with a
constant `C_P^{(1)}` that depends on `c, C` and the side exponent `B₀`. -/
theorem edgeLines_smooth (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) : EdgeSmLine c C ϑ₁ CspF := by
  intro B₀ hB₀
  have hB₀1 : (0 : ℝ) < B₀ + 1 := by linarith
  obtain ⟨Ch, C'', uh, hCh, -, hheat⟩ := edgeHeat_heat c C (B₀ + 1) hc hC hB₀1
  refine ⟨16 * Ch, by positivity, fun t2 ht2 hCP Ab hAb t4 _ Mo DS aρ CF Cc h5 t6 ht6 => ?_⟩
  obtain ⟨-, hDS, haρ, -, -⟩ := h5
  have hCa : 0 < t2.Ca := ht2.1
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ h8 => ?_⟩⟩
  obtain ⟨-, -, -, hϑ, -⟩ := h8
  intro t8
  have hL₀1 : 1 ≤ L₀ := by
    have h16 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  have hB₀0 : 0 ≤ B₀ := by linarith
  obtain ⟨Ag₀, 𝔪t, htst⟩ := TwSmoothTests_steps c C Ab ϑ B₀ DS aρ L₀ hc hC hAb hϑ hB₀0
    hDS.le haρ (by linarith)
  obtain ⟨𝔪e, henv⟩ := TwRowNode_env c C Ab ϑ hc hC hAb hϑ
  obtain ⟨C₁, A₁, hC₁, hA₁, hstw⟩ := TwSmoothNode_stageStep
  obtain ⟨C₂, hC₂, hstw2⟩ := hstw Ab B₀ (by linarith) hB₀0
  obtain ⟨Ag1, C₃, u1, hC₃, hclw⟩ :=
    edgeSmooth_cleanStep c C Ab B₀ aρ t2.Ca hc hC hAb hB₀ haρ hCa
  obtain ⟨u2, hwin⟩ := edgeSmooth_cleanWindow c C Ab B₀ aρ t2.Ca hc hC hAb hB₀ haρ hCa
  obtain ⟨Mf, -, hfin⟩ := smoothWindow_final
    (2 + C₂ * (1 + (B₀ + 1) * Ab) + C₃ * (1 + Ab) * 5) (max C'' 0 * Ab)
    (by have : 0 ≤ (B₀ + 1) * Ab := by positivity
        positivity)
    (mul_nonneg (le_max_right _ _) (by linarith))
  obtain ⟨𝔪u, -, hnum⟩ := smoothLine_numbers Ab ϑ Ch c Mf hAb hϑ hCh hc
  obtain ⟨M45, -, h45⟩ := tsEvent_small (min (1 / 20) (min 1 c / 8))
    (lt_min (by norm_num) (div_pos (lt_min one_pos hc) (by norm_num)))
  have hK1 := TwRowNode_one_le_K hc
  have hK0 : 0 < TwRowNode_K c := lt_of_lt_of_le one_pos hK1
  obtain ⟨Kside, hKside⟩ : ∃ Kside : ℝ,
      Kside = 8000 / 3 * TwRowNode_K c ^ 18 + 2 * C₁ * TwRowNode_K c ^ A₁ + 3000 := ⟨_, rfl⟩
  refine ⟨max (max Ag₀ Ag1) (max (4 * (A₁ + aρ + 40)) 4),
    max (max (max 𝔪t 𝔪e) (max u1 u2)) (max (max 𝔪u M45) (max uh (max (Real.exp 1) Kside))), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hF Fam _
  dsimp only
  have h𝔪t : 𝔪t ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪e : 𝔪e ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪c1 : u1 ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪c2 : u2 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪u : 𝔪u ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪45 : M45 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪h : uh ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪K : Kside ≤ 𝔪 :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans h𝔪
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = dExp * Real.log 𝔟 := ⟨_, rfl⟩
  rw [← hs₀]
  have hAg₀ : Ag₀ ≤ max (max Ag₀ Ag1) (max (4 * (A₁ + aρ + 40)) 4) :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨TwSmoothTests_set E 𝔪 γ 𝔟 aρ t2.CP C' (𝔟 ^ (-ϑ)) (twBflat t2.Bs 𝔪 𝔟 s₀) m g k,
    htst _ 𝔪 γ 𝔟 hAg₀ h𝔪t l E m n Ωs P g N k hF t2.CP C' Cc (twBflat t2.Bs 𝔪 𝔟 s₀),
    fun ℰ hℰ => ?_⟩
  have hEnv := henv B₀ L₀ _ 𝔪 γ 𝔟 l E m n g N k h𝔪e hF
  obtain ⟨-, hEC, hmeshg, hdiv⟩ := hF
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hdiv' := hdiv
  obtain ⟨hk, hkN, hs0, hsN, -⟩ := hdiv
  have h𝔪2 : 2 ≤ 𝔪 := hEnv.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < γ := hEnv.hγ
  have hγ𝔪 : γ * 𝔪 ≤ 1 := hEnv.hγ𝔪
  have hY0 : 0 < m.im := hc.trans_le hEnv.hcY
  have h𝔟0 : 0 < 𝔟 := hEC.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * 𝔪 := hEC.base.2.2.2.1
  have h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab := hEC.base.2.2.2.2.1
  have hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) := hEC.base.2.2.2.2.2.2.2.1
  have h𝔪b : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    calc 𝔪 ^ (1 / Ab) ≤ (𝔟 ^ Ab) ^ (1 / Ab) :=
          Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by positivity)
      _ = 𝔟 := by
          rw [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel (by linarith : Ab ≠ 0), Real.rpow_one]
  obtain ⟨hM𝔟, h6𝔟, hϑ40, hT, h7ξ, hw, hChm', hQd, hc𝔪, hc4⟩ := hnum 𝔪 𝔟 h𝔪u h𝔪b h𝔟2
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hlogm0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlogb0 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hlog𝔪 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟0] at this
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlogl0 : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hlogl : Real.log l ≤ (B₀ + 1) * Ab * Real.log 𝔟 := by
    have h1 := Real.log_le_log (by linarith) hlB
    rw [Real.log_rpow h𝔪0] at h1
    calc Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := h1
      _ ≤ (B₀ + 1) * (Ab * Real.log 𝔟) := mul_le_mul_of_nonneg_left hlog𝔪 (by linarith)
      _ = _ := by ring
  -- the side
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := one_pos.trans_le hL1
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans
    (smoothLine_size h𝔪1 hγ𝔪 hEC.base.2.2.2.2.2.2.1 hL0.le)
  have hKL : Kside ≤ (l : ℝ) ^ 2 := h𝔪K.trans h𝔪L
  have hKA : 0 ≤ 2 * C₁ * TwRowNode_K c ^ A₁ := by
    have := Real.rpow_nonneg hK0.le A₁
    have : (0 : ℝ) ≤ 2 * C₁ := by linarith only [hC₁]
    positivity
  have hK18 : 0 ≤ 8000 / 3 * TwRowNode_K c ^ 18 := by positivity
  have hKs1 : 8000 / 3 * TwRowNode_K c ^ 18 < (l : ℝ) ^ 2 := by linarith only [hKL, hKside, hKA]
  have hKs2 : 2 * C₁ * TwRowNode_K c ^ A₁ < (l : ℝ) ^ 2 := by linarith only [hKL, hKside, hK18]
  -- the mesh
  have hAg : 4 * (A₁ + aρ + 40) ≤ max (max Ag₀ Ag1) (max (4 * (A₁ + aρ + 40)) 4) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hAg1 : Ag1 ≤ max (max Ag₀ Ag1) (max (4 * (A₁ + aρ + 40)) 4) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hAg4 : 4 ≤ max (max Ag₀ Ag1) (max (4 * (A₁ + aρ + 40)) 4) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hmeshS : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) :=
    hmeshg.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hAg))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshg.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hAg4]))
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hmeshC : (truncNodes g (k 0)).MeshCond ((l : ℝ) ^ 2) Ag1 := by
    have htm : (truncNodes g (k 0)).mesh ≤ g.mesh := by
      rcases isEmpty_or_nonempty (Fin (min (k 0) n)) with hK | hK
      · rw [GridNodes.mesh, Real.iSup_of_isEmpty]
        exact hmesh0
      · refine ciSup_le fun i => ?_
        exact le_ciSup (f := fun i : Fin n => g.time i.succ - g.time i.castSucc)
          (Set.finite_range _).bddAbove (Fin.castLE (Nat.min_le_right (k 0) n) i)
    exact htm.trans (hmeshg.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hAg1)))
  -- the clean grid
  have hk0n : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkN
  have hmin : min (k 0) n = k 0 := min_eq_left hk0n
  have hlastC : (truncNodes g (k 0)).time (Fin.last (min (k 0) n)) = dExp * Real.log 𝔟 := by
    have e : (truncNodes g (k 0)).time (Fin.last (min (k 0) n)) =
        gridTime (truncNodes g (k 0)) (min (k 0) n) := by
      simp only [gridTime]
      congr 1
      ext
      simp
    rw [e, trunc_time g (k 0) _ le_rfl, hmin, hs0]
  have hρ := TwRowNode_rho (l := l) hc haρ hKs1
  have hρ32 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 𝔪⁻¹ := by
    have h1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact h1.trans (inv_anti₀ h𝔪0 h𝔪L)
  have hρY : ((l : ℝ) ^ 2) ^ (-aρ) / 2 / m.im ≤ 3 / 8000 := by
    have h1 : 𝔪⁻¹ ≤ 3 * c / 4000 := by
      rw [inv_le_comm₀ h𝔪0 (by positivity), inv_div]
      exact hc4
    have h2 := hρ32.trans h1
    have h3 := hEnv.hcY
    rw [div_le_iff₀ hY0]
    linarith
  -- the start event and the tests
  intro ω j hj hω htests hjoin
  have hω' : truncSpace (k 0) ω ∈
      EdgeGood (Ωs := truncΩ Ωs (k 0)) E 𝔪 γ 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) t2.Ca ϑ₁ t6.aS t6.bS
        (CspF Ab B₀ DS aρ t6.aS t6.bS CF t8.jmax) t8.jmax m (truncNodes g (k 0)) ↑Fam := hω
  have htn : ∀ i ≤ k 0, gridTime (truncNodes g (k 0)) i = gridTime g i ∧
      edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) (truncSpace (k 0) ω) i =
        edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i := fun i hi =>
    have h := trunc_node E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω hk0n i hi
    ⟨h.1, h.2.2.2.1⟩
  have hcl : ∀ i ≤ k 0, (rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).isSome ∧
      TsFlowAt (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i)
        (clData E 𝔪 γ m.im (0, 0) (fun _ => m)) m (gridTime g i) 𝔪 𝔟 t2.Ca
        (bSum g (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω) i) := by
    intro i hi
    have h := hω'.2.1 i (by rw [hmin]; exact hi)
    obtain ⟨e1, -, e3, e4, e5⟩ := trunc_node E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω hk0n i hi
    obtain ⟨h1, h2, -⟩ := h
    rw [e3] at h1
    rw [e4, e1, e5] at h2
    exact ⟨h1, h2⟩
  have h45' : ∀ a : ℝ, 0.19 ≤ a → 𝔪 ^ (-a) ≤ min (1 / 20) (min 1 c / 8) := h45 𝔪 h𝔪45
  have hcN : ∀ i ≤ k 0,
      let d := edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i
      0 < d.m ∧ 0 < d.β ∧ (∀ a, 0 < d.y a) ∧ (∀ a b, 0 ≤ d.P a b) ∧
        (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) ∧ (∀ a, ∑ b, d.P a b = 1) ∧
        (∀ a, |d.y a - 1| ≤ 1 / 20) ∧
        (∀ a, d.mass a = symScale 𝔪 γ m * Real.exp (-gridTime g i) * d.y a ^ 2) ∧
        ‖analyticQ d.G d.β‖ ≤ 1 ∧ ‖pNat d‖ ≤ 1 ∧
        (Real.exp (-gridTime g i) / min 1 c ≤ 1 / 4 → ‖analyticQ d.G d.β‖ ≤ 1 / 2) ∧
        LoewnerLe ((1 / 2 : ℝ) • refL (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap
          (symScale 𝔪 γ m) (gridTime g i)) d.Lap := by
    intro i hi d
    obtain ⟨hsome, hfl⟩ := hcl i hi
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
    have hd : d = clData E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν := by
      simp only [d, edgeDk, hν, Option.getD_some]
    change TsFlowAt d _ _ _ _ _ _ _ at hfl
    rw [hd] at hfl ⊢
    exact smoothLine_cleanNode hc hEC h𝔪0 ((h45' 0.45 (by norm_num)).trans (min_le_left _ _))
      ((h45' 0.29 (by norm_num)).trans (min_le_right _ _))
      ((h45' 0.19 le_rfl).trans ((min_le_left _ _).trans (by norm_num)))
      (tsEvent_time_nonneg g i)
      (typicalImproveSteps_rootPath_root E γ _ m g ω i hν) hfl (tsEvent_bSum_nonneg _ _ _)
  have hroot0 : (rootPath E γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).isSome := (hcl (k 0) le_rfl).1
  -- the clean steps and windows
  have hClW : ∀ (i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ), i < k 0 →
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
      ‖O (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (i + 1)) -
          O (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
            (-O (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) +
              O (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) *
                O (edgeDk E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i)) -
          smooth_inc E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) O
            (truncSpace (k 0) ω) i‖ ≤
        (gridTime g (i + 1) - gridTime g i) *
          (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log 𝔪) * 𝔪 ^ (-(0.4 : ℝ))) := by
    intro i O hi hO
    have h := hclw 𝔪 γ 𝔟 h𝔪c1 l E m hEC (min (k 0) n) (truncΩ Ωs (k 0)) (truncNodes g (k 0))
      hlastC hmeshC ϑ₁ t6.aS t6.bS (CspF Ab B₀ DS aρ t6.aS t6.bS CF t8.jmax) t8.jmax ↑Fam
      (truncSpace (k 0) ω) hω' i (by rw [hmin]; exact hi) O hO
    have n1 := htn i hi.le
    have n2 := htn (i + 1) hi
    simp only [n1.1, n2.1, n1.2, n2.2, lateSmoothSteps_opNorm_eq] at h
    exact h
  have hClP : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ a b, a ≤ b → b ≤ k 0 →
      dExp * Real.log 𝔟 / 2 ≤ gridTime g a →
      ‖∑ i ∈ Finset.Ico a b, smooth_inc E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) O
          (truncSpace (k 0) ω) i‖ ≤ 2 * 𝔟 ^ (-(dExp / 100)) := by
    intro O hO a b hab hb hsa
    rw [← lateSmoothSteps_opNorm_eq]
    exact hwin 𝔪 γ 𝔟 h𝔪c2 l E m hEC (min (k 0) n) (truncΩ Ωs (k 0)) (truncNodes g (k 0))
      hlastC ϑ₁ t6.aS t6.bS (CspF Ab B₀ DS aρ t6.aS t6.bS CF t8.jmax) t8.jmax ↑Fam
      (truncSpace (k 0) ω) hω' O hO a b hab (by rw [hmin]; exact hb)
      (by rw [(htn a (hab.trans hb)).1]; exact hsa)
  have hτ4 : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := typicalImproveSteps_card
  have h6L : 𝔟 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔟 ≤ 𝔪 ^ 64 := h𝔟2.trans ((mul_le_mul_of_nonneg_right h𝔪2 h𝔪0.le).trans
      (by rw [← pow_two]; exact pow_le_pow_right₀ h𝔪1 (by norm_num)))
    exact h1.trans (smoothLine_size h𝔪1 hγ𝔪 hEC.base.2.2.2.2.2.2.1 hL0.le)
  obtain ⟨hlv1, hlv2, hlv3⟩ := smoothLine_levels h6𝔟 h6L hAg4 hmeshg h7ξ
  -- the heat bound
  have hChm : Ch / Real.sqrt 𝔪 ≤
      Real.sqrt (Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1))) := by
    have he : Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1)) =
        Real.exp (-1) * (𝔟 ^ (-(dExp / 10000))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le, Real.rpow_def_of_pos h𝔟0,
        ← Real.exp_add]
      congr 1
      push_cast
      ring
    have he1 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hsq : 0 < Real.sqrt 𝔪 := Real.sqrt_pos.2 h𝔪0
    rw [he, Real.le_sqrt (by positivity) (by positivity)]
    have h1 : Ch / Real.sqrt 𝔪 ≤ 𝔟 ^ (-(dExp / 10000)) / 2 := by
      have : 2 * Ch / Real.sqrt 𝔪 = 2 * (Ch / Real.sqrt 𝔪) := by ring
      linarith only [this, hChm']
    have h2 : 0 ≤ Ch / Real.sqrt 𝔪 := by positivity
    have h3 : (Ch / Real.sqrt 𝔪) ^ 2 ≤ (𝔟 ^ (-(dExp / 10000)) / 2) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : 0 ≤ (𝔟 ^ (-(dExp / 10000))) ^ 2 := sq_nonneg _
    have h5 : (𝔟 ^ (-(dExp / 10000)) / 2) ^ 2 = 1 / 4 * (𝔟 ^ (-(dExp / 10000))) ^ 2 := by ring
    have h6 := mul_le_mul_of_nonneg_right he1 h4
    linarith only [h3, h5, h6]
  have hQcl : Real.exp (-(dExp * Real.log 𝔟 / 2)) / min 1 c ≤ 1 / 4 := by
    have he2 : Real.exp (-(dExp * Real.log 𝔟 / 2)) = 𝔟 ^ (-(dExp / 2)) := by
      rw [Real.rpow_def_of_pos h𝔟0]
      congr 1
      ring
    rw [he2, div_le_iff₀ (lt_min one_pos hc)]
    linarith
  have hsqrt0 := Real.sqrt_nonneg (𝔟 ^ (-(dExp / 12)))
  have hrpow2 := Real.rpow_nonneg (sq_nonneg (l : ℝ)) (-(2 : ℝ))
  have hpow04 := Real.rpow_nonneg h𝔪0.le (-(0.4 : ℝ))
  have hκs : 0 ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) *
      Real.sqrt (𝔟 ^ (-(dExp / 12))) := by positivity
  have hκc : 0 ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log 𝔪) * 𝔪 ^ (-(0.4 : ℝ)) := by
    positivity
  have hkey : ∀ (sI I : ℕ), sI ≤ j + 1 → k sI ≤ I → I ≤ k (sI + 1) →
      (sI = j + 1 → I = k sI) → (∀ i', k 0 ≤ i' → i' < I →
        TwRowNode_Ord E 𝔪 γ 𝔟 t2.CP C' (𝔟 ^ (-ϑ)) (twBflat t2.Bs 𝔪 𝔟 s₀) m
          (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i') (gridTime g i')) →
      SmoothLine (stageRunDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω sI I) 𝔟 t2.CP := by
    intro sI I h1 h2 h3 h4 hO
    exact smoothLine_target (κs := ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) *
          Real.sqrt (𝔟 ^ (-(dExp / 12))))
      (κc := ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log 𝔪) * 𝔪 ^ (-(0.4 : ℝ)))
      (incC := fun O i => smooth_inc E 𝔪 γ (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) O
        (truncSpace (k 0) ω) i)
      (Ch := Ch) (C'' := C'')
      hEnv hs hdiv' hL₀1 hmesh1 hc𝔪 (by linarith) hT hw hQcl (by rw [← hτ4] at hlv1 ⊢; exact hlv1)
      hρ.1 hρ.2 hρY hroot0 hcN hClP hClW
      (fun q i O e1 e2 e3 e4 e5 e6 e7 eO => by
        have h := hstw2 l E 𝔪 γ 𝔟 c C (𝔟 ^ (-ϑ)) t2.CP C' aρ (twBflat t2.Bs 𝔪 𝔟 s₀) m g ℰ k ω q i
          O hEnv haρ hKs1 hKs2 hmeshS hs hk e1 e2 e3 e4 e5 e6 e7 eO
        simp only [lateSmoothSteps_opNorm_eq] at h
        exact h)
      (fun i hi hd => by
        have h := (rowNode_steps g ω (𝔪 := 𝔪) (γ := γ) (L := (l : ℝ) ^ 2) (K := TwRowNode_K c)
          (C₁ := C₁) (A₁ := A₁) (aρ := aρ) h𝔪1 hγ hγ𝔪 hL1 hK0 (one_pos.trans_le hC₁) hA₁ haρ
          hKs1 hKs2 hmeshS i hi hd).1
        exact h)
      (fun r d => hheat Ab B₀ 𝔪 γ 𝔟 h𝔪h l E m hEC r d)
      hCh hChm hCP hκs hκc
      (fun t ht1 ht2 => by
        have hκ' := smoothLine_kappa (C₂ := C₂) (C₃ := C₃) h𝔟1 h𝔟2 h𝔪1 h6L hlogl0 hlogl
          hlog𝔪 hC₂.le hC₃.le hB₀0 hAb
        have hμ : 6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh ≤ 𝔟 ^ (-(dExp / 100)) := by
          rw [hτ4]; exact hlv3
        have hx0 := Real.rpow_nonneg h𝔟0.le (-(dExp / 100))
        have hξ0 : 0 ≤ 3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟 := by
          have := Real.rpow_nonneg h𝔟0.le (-bjExp)
          have := Real.rpow_nonneg h𝔟0.le (-(bcExp - 50 * kwExp))
          unfold tStar
          positivity
        have hμ0 : 0 ≤ 6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh := by positivity
        exact hfin 𝔟 hM𝔟 t (2 * 𝔟 ^ (-(dExp / 100))) _ _ _ _ ht1 ht2 (by positivity) le_rfl
          (add_nonneg hκs hκc) hκ' hξ0 hlv2 hμ0 hμ (by positivity) (smoothLine_ceil hlogm0 hlog𝔪))
      (fun j' hj' => htests j' hj')
      (fun j' hj' => ⟨(hjoin j' hj').1.1, (hjoin j' hj').1.2.1⟩)
      hj h1 h2 h3 h4 hO
  refine ⟨fun i hi0 hij hOrd' _ => ?_, fun j' hj'1 hj'j hOrd' _ => ?_⟩
  · obtain ⟨h1, h2⟩ := smoothLine_lastJoin_mem hk hi0
    have h := hkey (lastJoin k i) i (smoothLine_lastJoin_le hk hi0 hij) h1 h2.le
      (fun hq => by rw [hq] at h1 ⊢; omega)
      (fun i' hi'0 hi' => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 (hOrd' i' hi'0 hi').1).1)
    rwa [stageRunDataE_eq_data E 𝔪 γ 𝔟 _ m g ℰ k hk ω _ i h1 h2] at h
  · obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    have h := hkey j'' (k (j'' + 1)) (by omega) (hk.monotone (Nat.le_succ _)) le_rfl
      (fun h => by omega)
      (fun i' hi'0 hi' => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 (hOrd' i' hi'0 hi').1).1)
    rwa [stageRunDataE_eq_pre] at h

end AndersonEdge
