module

public import AndersonEdge.Sources.Interval
public import AndersonEdge.Sources.Basis
public import AndersonEdge.Sources.Start

/-!
# Proposition 18 and the forms of its consumers

Proposition 18 [pr:sources] for norms of the coefficients, from the initial estimate of the
kernel; the form (34.3) [eq:L16] with an amplitude and a start condition; and the bounds (24.6)
[eq:G62] and (42.3) [eq:L37] for the maps `(z, a) ↦ Wz + ae_x`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-! ### Constants, sizes and maps -/

/-- The sizes of an interval are monotone in the smallness `ε`. -/
private theorem forms_adm {c : LegLow} {ε ε' N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (h : ε ≤ ε') : L.Adm c ε' N0 AF Dt := by
  have hp : 0 ≤ L.p := zero_le_one.trans hL.one_le_p
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  have h1 : ε * L.p ≤ ε' * L.p := mul_le_mul_of_nonneg_right h hp
  exact { hL with
    p_small := hL.p_small.trans (mul_le_mul_of_nonneg_right h hu)
    log_small := hL.log_small.trans h1
    bi_small := ⟨hL.bi_small.1, hL.bi_small.2.trans h1⟩
    bs_small := ⟨hL.bs_small.1, hL.bs_small.2.trans h1⟩
    ei_small := ⟨hL.ei_small.1, hL.ei_small.2.trans h⟩ }

/-- The number of spaces, their dimensions and the factor `C_n(1+p)` of (34.3) [eq:L16] against
`e^{−b₀u}`, with `a₀ = b₀/(4(C_n+1))` and `p ≤ a₀u`. -/
private theorem forms_count {N : ℕ} {dim : Fin N → ℕ} {b Cn u p : ℝ} (hb : 0 < b) (hC : 0 < Cn)
    (hu : 0 ≤ u) (hp : 1 ≤ p) (hpu : p ≤ b / (4 * (Cn + 1)) * u)
    (hN : (N : ℝ) ≤ Real.exp (b / (4 * (Cn + 1)) * u))
    (hdim : ∀ v, (dim v : ℝ) ≤ b / (4 * (Cn + 1)) * u) :
    Cn * (1 + p) * ∑ v, Real.exp (Cn * dim v - b * u) ≤ Real.exp (-(b / 4 * u)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = b / (4 * (Cn + 1)) * u := ⟨_, rfl⟩
  have h4 : (Cn + 1) * a = b / 4 * u := by
    rw [ha]
    field_simp
  rw [← ha] at hpu hN hdim
  have hbu : 0 ≤ b * u := mul_nonneg hb.le hu
  have h1 : ∑ v, Real.exp (Cn * dim v - b * u) ≤ Real.exp a * Real.exp (Cn * a - b * u) := by
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (Cn * a - b * u)) fun v _ => ?_).trans ?_
    · exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (hdim v) hC.le])
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
  have h2 : Cn * (1 + p) ≤ Real.exp Cn * Real.exp p :=
    mul_le_mul (by linarith [Real.add_one_le_exp Cn]) (by linarith [Real.add_one_le_exp p])
      (by linarith) (Real.exp_pos _).le
  have h3 : Cn + p ≤ (Cn + 1) * a := by
    nlinarith [mul_le_mul_of_nonneg_left (hp.trans hpu) hC.le]
  refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The size condition of a family on an interval for a map with `‖Df‖₁ ≤ 2u^{e+1}|f|` and an
amplitude `K₀ ≥ 1`, if `ε ≤ 1/(100(e+1))`: `4u^{2e+2}e^{p/100} ≤ L²`. -/
private theorem forms_size {c : LegLow} {ε N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) {e : ℕ} (hε : 0 < ε) (he : ε ≤ 1 / (100 * (e + 1))) {K : ℝ}
    (hK : 1 ≤ K) {k : ℕ} (D : Matrix (Site l) (Fin k) ℂ)
    (hD : ∀ f, ∑ y, ‖(D *ᵥ f) y‖ ≤ 2 * L.uSize ^ (e + 1) * Real.sqrt (∑ i, ‖f i‖ ^ 2))
    (f : Fin k → ℂ) :
    Real.exp (L.p / 100) * l2sq (D *ᵥ f) ≤ K * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
  have hu : 0 < L.uSize := one_div_pos.2 hL.grid.1
  have hF : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he0 : (0 : ℝ) < e + 1 := by positivity
  have hp0 : 0 ≤ L.p := zero_le_one.trans hL.one_le_p
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  obtain ⟨h1, h2, -⟩ := L.sizes hε hL
  -- the side is at least `100`
  have h3 : 100 ≤ L.uSize := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ hε]
    calc 100 * ε ≤ 100 * (1 / (100 * (e + 1))) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = 1 / (e + 1) := by field_simp
      _ ≤ 1 := (div_le_one he0).2 (by linarith [Nat.cast_nonneg (α := ℝ) e])
  have h4 : 3 ≤ Real.log ((l : ℝ) ^ 2) := by
    rw [Real.le_log_iff_exp_le hV0]
    have h5 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have h6 : Real.exp 1 ^ 3 ≤ 3 ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 3
    rw [h5]
    nlinarith
  -- the powers of `u`
  have h5 : (L.uSize ^ (e + 1)) ^ 2 ≤ Real.exp (L.p / 50) := by
    rw [← pow_mul, ← Real.exp_log (pow_pos hu ((e + 1) * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h6 : Real.log L.uSize ≤ 1 / (100 * (e + 1)) * L.p :=
      hL.log_small.trans (mul_le_mul_of_nonneg_right he hp0)
    calc ((e : ℝ) + 1) * 2 * Real.log L.uSize
        ≤ ((e : ℝ) + 1) * 2 * (1 / (100 * (e + 1)) * L.p) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = L.p / 50 := by field_simp; ring
  have h6 : Real.exp (L.p / 100) * (4 * (L.uSize ^ (e + 1)) ^ 2) ≤ (l : ℝ) ^ 2 := by
    have h7 := hL.p_le
    unfold pVol at h7
    calc Real.exp (L.p / 100) * (4 * (L.uSize ^ (e + 1)) ^ 2)
        ≤ Real.exp (L.p / 100) * (Real.exp 2 * Real.exp (L.p / 50)) := by
          have h8 : (4 : ℝ) ≤ Real.exp 2 := by
            have h9 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [h9]
            nlinarith [Real.exp_one_gt_d9]
          gcongr
      _ = Real.exp (L.p / 100 + (2 + L.p / 50)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (Real.log ((l : ℝ) ^ 2)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log hV0
  -- the second norm is at most the first
  have h7 : l2sq (D *ᵥ f) ≤ 4 * (L.uSize ^ (e + 1)) ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
    have h8 : l2sq (D *ᵥ f) ≤ (∑ y, ‖(D *ᵥ f) y‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine h8.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hD f) 2).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hF]
    norm_num
  calc Real.exp (L.p / 100) * l2sq (D *ᵥ f)
      ≤ Real.exp (L.p / 100) * (4 * (L.uSize ^ (e + 1)) ^ 2 * ∑ i, ‖f i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = Real.exp (L.p / 100) * (4 * (L.uSize ^ (e + 1)) ^ 2) * ∑ i, ‖f i‖ ^ 2 := by ring
    _ ≤ (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 := mul_le_mul_of_nonneg_right h6 hF
    _ ≤ K * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hV0.le hK) hF

/-! ### The start -/

/-- `Im⟨ξ, Gξ⟩ ≥ 0` at a state with a positive field: such a state lies in the root domain, since
the root field is `0` off it, and there Ward's identity holds. -/
private theorem forms_form {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ)
    (hy : 0 < (stateData' H0 E γ p).y 0) (ξ : Site l → ℂ) :
    0 ≤ (star ξ ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ ξ)).im := by
  classical
  have hp : p ∈ rootDomain' H0 E γ := by
    by_contra hp
    have h0 : rootField' H0 E γ p = 0 := by
      unfold rootField'
      exact dite_eq_right hp
    have h1 : (stateData' H0 E γ p).y 0 = 0 := by
      simp only [RespData.y, stateData', h0, Pi.zero_apply, Complex.zero_im]
    exact hy.ne' h1
  obtain ⟨Z, s⟩ := p
  have hm : 0 < (stateData' H0 E γ (Z, s)).m := one_div_pos.2 hγ
  have h1 := (srcR_ward hH hγ hp 0 0 false
    (((Real.sqrt (stateData' H0 E γ (Z, s)).m)⁻¹ : ℂ) • ξ) 1 zero_le_one).2.1
  rwa [(srcOut_dictionary (stateData' H0 E γ (Z, s)) hm 0 0 false ξ ξ).2.2] at h1

/-- The size and the width of the state at a node of an interval. -/
private theorem forms_dat {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize ∧ (L.dat ω j).β = remVar L.γ (L.t j) := by
  simp only [Run.dat, stateData', Leg.uSize, and_self]

/-- The start condition at a node of an interval from the initial estimate of the kernel at the
physical time `r = s_{js} − X`, §16.3 [sub:sources-3], for maps with `‖Df‖₁ ≤ 2u^{e+1}|f|`. -/
private theorem forms_start (CG : ℝ) (hCG : 0 ≤ CG) (m e : ℕ) : ∃ Cκ : ℝ, 0 < Cκ ∧
    ∀ {c : LegLow} {ε N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs), L.Adm c ε N0 AF Dt →
    ∀ {φ : Site l → ℝ}, IsLip φ → ∀ {k : ℕ} (D : Matrix (Site l) (Fin k) ℂ) {r X : ℝ}
    {ω : GridSpace (Site l) n Ωs} {js : ℕ}, 0 ≤ X → L.t js = r + X →
    60 * Real.log L.uSize ≤ r → KernelStart (L.dat ω js) CG r X →
    (∀ f, ∑ y, ‖(D *ᵥ f) y‖ ≤ 2 * L.uSize ^ (e + 1) * Real.sqrt (∑ i, ‖f i‖ ^ 2)) →
    StartBounds (L.dat ω js) (Real.exp (Cκ * (1 + r))) φ m D := by
  obtain ⟨Cκ, hCκ, h⟩ := start_edge CG hCG m (e + 1)
  refine ⟨Cκ, hCκ, ?_⟩
  intro c ε N0 AF Dt l _ n Ωs _ L hL φ hφ k D r X ω js hX hr hlog hK hD
  have hγ : 0 < L.γ := hL.grid.1
  obtain ⟨h1, h2⟩ := forms_dat L ω js
  refine h l (L.dat ω js) φ hφ k D r X ?_ hX (by rwa [h1]) ?_
    (forms_form (hL.base.2 ω) hγ _ (hK.2 0).1) hK (by rwa [h1])
  · rw [h1]
    exact (one_le_div hγ).2 hL.grid.2.1
  · rw [h1, h2, hr]
    unfold remVar Leg.uSize
    rw [div_div_eq_mul_div, div_one, mul_comm]

/-- `60 log u ≤ r` gives `r ≥ 0`, and then `e^{C_κ(1+r)} ≥ 1`. -/
private theorem forms_amp {c : LegLow} {ε N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) {Cκ r : ℝ} (hC : 0 < Cκ) (hr : 60 * Real.log L.uSize ≤ r) :
    1 ≤ Real.exp (Cκ * (1 + r)) := by
  have h1 : 0 ≤ Real.log L.uSize := Real.log_nonneg ((one_le_div hL.grid.1).2 hL.grid.2.1)
  exact Real.one_le_exp (mul_nonneg hC.le (by linarith))

/-! ### Failure probabilities -/

/-- The failure of the sources as a power of the scale `p`: if `P(A ∩ bad) ≤ e^{−c_*u}P(A)` and
`Dp ≤ c_*u`, then `P(A ∩ bad) ≤ e^{−Dp}P(A)`. -/
theorem condFailP_of_size {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A bad : Set Ω}
    {cs u p D : ℝ} (h : μ (A ∩ bad) ≤ ENNReal.ofReal (Real.exp (-(cs * u))) * μ A)
    (hD : D * p ≤ cs * u) : CondFailP μ p A bad D := by
  have h1 : Real.exp (-(cs * u)) ≤ Real.exp (-(D * p)) := Real.exp_le_exp.2 (by linarith)
  exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _)

/-- (34.3) [eq:L16] for a family: at most `e^{a₀u}` coefficient spaces of dimension at most
`a₀u`, with their own amplitudes and the start condition inside the event, fail (34.2) [eq:restr]
with probability at most `e^{−c_*u}`, conditionally on the past of the interval. -/
theorem leg_sources_small (KV KJ : ℝ) (j₀ ν : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (F : SrcFam l n Ωs), L.Adm c ε N0 AF Dt →
        SrcStop S KV KJ ν L τ → F.Ok L → (F.card : ℝ) ≤ Real.exp (a₀ * L.uSize) →
        (∀ v, (F.dim v : ℝ) ≤ a₀ * L.uSize) → ∀ φ : Site l → ℝ, IsLip φ →
      gridMeasure P (L.A ∩ {ω | ∃ v, StartBounds (L.dat ω (F.js v)) (F.K₀ v) φ m (F.map v ω) ∧
          ∃ j ≤ τ ω, F.js v ≤ j ∧ (L.st ω j).1 = true ∧
            ¬ OutBounds (L.dat ω j) φ m C (F.map v ω)
              (mapForm (L.dat ω j) (F.kap L v j) (F.map v ω))}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := leg_sources KV KJ j₀ ν hν
  refine ⟨Clow, hClow, fun m k hm hk δ hδ => ?_⟩
  obtain ⟨C, hC, hCl, h⟩ := h m k hm hk δ hδ
  refine ⟨C, hC, hCl, fun S low hS hSk hSδ => ?_⟩
  obtain ⟨b₀, Cn, ε, hb, hCn, hε, h⟩ := h S low hS hSk hSδ
  have ha : 0 < b₀ / (4 * (Cn + 1)) := by positivity
  refine ⟨b₀ / (4 * (Cn + 1)), b₀ / 4, min ε (b₀ / (4 * (Cn + 1))), ha, by positivity,
    lt_min hε ha, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ F hL hτ hF hcard hdim φ hφ
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  refine (h l n Ωs P L τ F (forms_adm hL (min_le_left _ _)) hτ hF φ hφ).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact forms_count hb hCn hu hL.one_le_p
    (hL.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu)) hcard hdim

/-! ### Proposition 18 -/

section Maps

variable {l : ℕ} [NeZero l] {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

omit [NeZero l] in
/-- A map in the basis of `firstBasis_exists` is measurable in the parameters of the map. -/
private theorem forms_basis_meas {T : Matrix (Site l) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ}
    (hT : Measurable T) {D : Ω → Matrix (Site l) (Fin k) ℂ} (hD : Measurable D) :
    Measurable fun ω => D ω * T (D ω) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun y _ => hD.eval_matrix.mul (hT.comp hD).eval_matrix

omit [NeZero l] in
/-- A real matrix is measurable as a complex matrix. -/
private theorem forms_toC_meas {W : Ω → Matrix (Site l) (Fin k) ℝ} (hW : Measurable W) :
    Measurable fun ω => toC (W ω) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z => ?_
  simp only [toC, Matrix.map_apply]
  exact Complex.measurable_ofReal.comp hW.eval_matrix

omit [NeZero l] in
/-- The map `(z, a) ↦ Dz + ae_x` is measurable in the parameters of `D`. -/
private theorem forms_join_meas {D : Ω → Matrix (Site l) (Fin k) ℂ} (hD : Measurable D)
    (x : Site l) : Measurable fun ω => joinCol (D ω) x := by
  refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [joinCol, Fin.snoc_last]
    exact measurable_const
  | cast i =>
    simp only [joinCol, Fin.snoc_castSucc]
    exact hD.eval_matrix

/-- `‖Dz + ae_x‖₁ ≤ (R + 1)|(z, a)|` if `‖Dz‖₁ ≤ R|z|`. -/
private theorem forms_join_l1 {D : Matrix (Site l) (Fin k) ℂ} {R U : ℝ} (hR0 : 0 ≤ R)
    (hR : R + 1 ≤ 2 * U) (hD : ∀ z, ∑ y, ‖(D *ᵥ z) y‖ ≤ R * Real.sqrt (∑ i, ‖z i‖ ^ 2))
    (x : Site l) (f : Fin (k + 1) → ℂ) :
    ∑ y, ‖(joinCol D x *ᵥ f) y‖ ≤ 2 * U * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
  have h1 : ∀ y, (joinCol D x *ᵥ f) y =
      (D *ᵥ fun i => f i.castSucc) y + (Pi.single x (f (Fin.last k)) : Site l → ℂ) y := fun y => by
    simp only [joinCol, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.single_apply, ite_mul, one_mul, zero_mul]
  have h2 : ∑ y, ‖(Pi.single x (f (Fin.last k)) : Site l → ℂ) y‖ = ‖f (Fin.last k)‖ := by
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, norm_zero])
      (fun h => absurd (Finset.mem_univ x) h), Pi.single_eq_same]
  have h3 : Real.sqrt (∑ i : Fin k, ‖f i.castSucc‖ ^ 2) ≤ Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h4 : ‖f (Fin.last k)‖ ≤ Real.sqrt (∑ i, ‖f i‖ ^ 2) := Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i => ‖f i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _))
  calc ∑ y, ‖(joinCol D x *ᵥ f) y‖
      ≤ (∑ y, ‖(D *ᵥ fun i => f i.castSucc) y‖) + ‖f (Fin.last k)‖ := by
        rw [← h2, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun y _ => by rw [h1]; exact norm_add_le _ _
    _ ≤ R * Real.sqrt (∑ i, ‖f i‖ ^ 2) + Real.sqrt (∑ i, ‖f i‖ ^ 2) :=
        add_le_add ((hD _).trans (mul_le_mul_of_nonneg_left h3 hR0)) h4
    _ = (R + 1) * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)

/-- The truncation of the real matrices at `∑_j‖We_j‖₁² ≤ U`, `U ≥ 1`: a Borel map which is the
identity below this bound, and `‖Wz‖₁ ≤ U|z|` for all its values. -/
private theorem forms_cut {U : ℝ} (hU : 1 ≤ U) :
    ∃ cut : Matrix (Site l) (Fin k) ℝ → Matrix (Site l) (Fin k) ℝ, Measurable cut ∧
      (∀ W, ∑ i, (∑ y, |W y i|) ^ 2 ≤ U → cut W = W) ∧
      ∀ W z, ∑ y, ‖(toC (cut W) *ᵥ z) y‖ ≤ U * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
  classical
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hl1 : ∀ W : Matrix (Site l) (Fin k) ℝ, ∑ i, (∑ y, |W y i|) ^ 2 ≤ U → ∀ z : Fin k → ℂ,
      ∑ y, ‖(toC W *ᵥ z) y‖ ≤ U * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
    intro W hW z
    calc ∑ y, ‖(toC W *ᵥ z) y‖ ≤ ∑ y, ∑ i, |W y i| * ‖z i‖ := by
          refine Finset.sum_le_sum fun y _ => ?_
          simp only [toC, mulVec, dotProduct, Matrix.map_apply]
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ i, (∑ y, |W y i|) * ‖z i‖ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ Real.sqrt (∑ i, (∑ y, |W y i|) ^ 2) * Real.sqrt (∑ i, ‖z i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ U * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact (Real.sqrt_le_sqrt hW).trans (Real.sqrt_le_iff.2 ⟨hU0, by nlinarith⟩)
  refine ⟨fun W => if ∑ i, (∑ y, |W y i|) ^ 2 ≤ U then W else 0, ?_, fun W hW => ite_eq_left hW,
    fun W z => ?_⟩
  · refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_id measurable_const
    refine Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun y _ => ?_).pow_const 2
    exact continuous_abs.measurable.comp measurable_id.eval_matrix
  · dsimp only
    split_ifs with hW
    · exact hl1 W hW z
    · refine hl1 0 ?_ z
      simpa using hU0

end Maps

/-- The bounds (24.6) [eq:G62] for the maps `(z, a) ↦ Wz + ae_x` with the size `‖Wz‖₁ + |a|`, and
(42.3) [eq:L37] for the same maps with the Euclidean form when `∑_j‖We_j‖₁² ≤ u^e`: at most
`e^{a₀u}` pairs of a real matrix with at most `a₀u` columns, measurable at the start, and a site,
along the four chords and in both orientations. Pairs of sites are the case of one column. -/
theorem leg_sources_join (KV KJ CG : ℝ) (hCG : 0 ≤ CG) (j₀ ν e : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∃ Cκ : ℝ, 0 < Cκ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js card : ℕ) (dim : Fin card → ℕ)
        (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ)
        (o : Fin card → Site l) (r X : ℝ),
        L.Adm c ε N0 AF Dt → SrcStop S KV KJ ν L τ → js ≤ L.nT → 0 ≤ X → L.t js = r + X →
        60 * Real.log L.uSize ≤ r → (card : ℝ) ≤ Real.exp (a₀ * L.uSize) →
        (∀ v, (dim v : ℝ) + 1 ≤ a₀ * L.uSize) → (∀ v, Measurable[gridPast (L.k₀ + js)] (W v)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω js) CG r X ∧
          ∃ v, ∃ j ≤ τ ω, js ≤ j ∧ (L.st ω j).1 = true ∧
            ¬ (SourceFirst (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t js) (L.t j)) m C
                (W v ω) (o v) ∧
              (∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e →
                SourceCoeff (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t js) (L.t j)) m C
                  (W v ω) (o v)))}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := leg_sources_small KV KJ j₀ ν hν
  refine ⟨Clow, hClow, fun m k hm hk => ?_⟩
  obtain ⟨Cκ, hCκ, hstart⟩ := forms_start CG hCG m e
  refine ⟨Cκ, hCκ, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCl, h⟩ := h m k hm hk δ hδ
  refine ⟨C, hC, hCl, fun S low hS hSk hSδ => ?_⟩
  obtain ⟨a₁, c₁, ε, ha, hc₁, hε, h⟩ := h S low hS hSk hSδ
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (min (c₁ / 5) (1 / (100 * ((e : ℝ) + 1)))) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by
    rw [hε']
    exact lt_min hε (lt_min (by positivity) (by positivity))
  obtain ⟨hε1, hε2, hε3⟩ : ε' ≤ ε ∧ ε' ≤ c₁ / 5 ∧ ε' ≤ 1 / (100 * ((e : ℝ) + 1)) := by
    simpa only [le_min_iff] using hε'.le
  refine ⟨min a₁ 1, c₁ / 2, ε', lt_min ha one_pos, by positivity, hε0, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ js card dim W o r X hL hτ hjs hX hr hlog hcard hdim hW
  have hu1 : 1 ≤ L.uSize := (one_le_div hL.grid.1).2 hL.grid.2.1
  have hu : 0 ≤ L.uSize := zero_le_one.trans hu1
  have ha1 : min a₁ 1 * L.uSize ≤ a₁ * L.uSize := mul_le_mul_of_nonneg_right (min_le_left _ _) hu
  have ha2 : min a₁ 1 * L.uSize ≤ L.uSize :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans_eq (one_mul _)
  have hK := forms_amp hL hCκ hlog
  -- the two families: the normalized maps and the truncated maps
  choose T hT hTb using fun v : Fin card => firstBasis_exists (l := l) (dim v)
  choose cut hcut hcut1 hcut2 using fun v : Fin card =>
    forms_cut (l := l) (k := dim v) (one_le_pow₀ (n := e) hu1)
  obtain ⟨M, hM⟩ : ∃ M : Bool → ∀ v : Fin card, GridSpace (Site l) n Ωs →
      Matrix (Site l) (Fin (dim v)) ℂ, M = fun b v ω =>
        if b then toC (cut v (W v ω)) else toC (W v ω) * T v (toC (W v ω)) :=
    ⟨_, rfl⟩
  have hMt : ∀ v ω, M true v ω = toC (cut v (W v ω)) := fun v ω => by
    rw [hM]
    exact ite_eq_left rfl
  have hMf : ∀ v ω, M false v ω = toC (W v ω) * T v (toC (W v ω)) := fun v ω => by
    rw [hM]
    exact ite_eq_right Bool.false_ne_true
  have hMm : ∀ b v, Measurable[gridPast (L.k₀ + js)] (M b v) := by
    intro b v
    cases b
    · simp only [funext (hMf v)]
      exact forms_basis_meas (hT v) (forms_toC_meas (hW v))
    · simp only [funext (hMt v)]
      exact forms_toC_meas ((hcut v).comp (hW v))
  have hnorm : ∀ b v ω f, ∑ y, ‖(joinCol (M b v ω) (o v) *ᵥ f) y‖ ≤
      2 * L.uSize ^ (e + 1) * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
    intro b v ω
    cases b
    · have h1 : (dim v : ℝ) + 1 ≤ L.uSize ^ (e + 1) :=
        ((hdim v).trans ha2).trans (le_self_pow₀ hu1 (Nat.succ_ne_zero e))
      refine forms_join_l1 (R := 2 * dim v) (by positivity) (by linarith) (fun z => ?_) (o v)
      rw [hMf]
      exact (hTb v (toC (W v ω))).1 z
    · refine forms_join_l1 (R := L.uSize ^ e) (pow_nonneg hu e) ?_ (fun z => ?_) (o v)
      · linarith [pow_le_pow_right₀ hu1 (Nat.le_add_right e 1), one_le_pow₀ (n := e + 1) hu1]
      · rw [hMt]
        exact hcut2 v (W v ω) z
  obtain ⟨F, hFd⟩ : ∃ F : Bool → SrcFam l n Ωs, F = fun b => ⟨card, fun v => dim v + 1,
      fun _ => js, fun v ω => joinCol (M b v ω) (o v), fun _ => Real.exp (Cκ * (1 + r))⟩ :=
    ⟨_, rfl⟩
  have hF : ∀ b, (F b).Ok L := by
    intro b
    rw [hFd]
    exact ⟨fun _ => hjs, fun v => forms_join_meas (hMm b v) (o v), fun _ => Real.exp_pos _,
      fun v ω f => forms_size L hL hε0 hε3 hK _ (hnorm b v ω) f⟩
  -- the eight events: two families and four chords
  obtain ⟨EV, hEV⟩ : ∃ EV : Bool × Fin 4 → Set (GridSpace (Site l) n Ωs), EV = fun q =>
      L.A ∩ {ω | ∃ v, StartBounds (L.dat ω ((F q.1).js v)) ((F q.1).K₀ v) (chord 1 q.2) m
        ((F q.1).map v ω) ∧ ∃ j ≤ τ ω, (F q.1).js v ≤ j ∧ (L.st ω j).1 = true ∧
          ¬ OutBounds (L.dat ω j) (chord 1 q.2) m C ((F q.1).map v ω)
            (mapForm (L.dat ω j) ((F q.1).kap L v j) ((F q.1).map v ω))} := ⟨_, rfl⟩
  have hP : ∀ q, gridMeasure P (EV q) ≤
      ENNReal.ofReal (Real.exp (-(c₁ * L.uSize))) * gridMeasure P L.A := by
    intro q
    rw [hEV]
    refine h l n Ωs P L τ (F q.1) (forms_adm hL hε1) hτ (hF q.1) ?_ ?_ _
      (srcChord ⟨1, 1, 0, 0⟩ q.2).2
    · rw [hFd]
      exact hcard.trans (Real.exp_le_exp.2 ha1)
    · rw [hFd]
      intro v
      push_cast
      exact (hdim v).trans ha1
  have hsub : L.A ∩ {ω | KernelStart (L.dat ω js) CG r X ∧
      ∃ v, ∃ j ≤ τ ω, js ≤ j ∧ (L.st ω j).1 = true ∧
        ¬ (SourceFirst (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t js) (L.t j)) m C
            (W v ω) (o v) ∧
          (∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e →
            SourceCoeff (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t js) (L.t j)) m C
              (W v ω) (o v)))} ⊆ ⋃ q, EV q := by
    rintro ω ⟨hA, hker, v, j, hjτ, hjs', halive, hbad⟩
    by_contra hout
    simp only [Set.mem_iUnion, not_exists] at hout
    have hgood : ∀ b i, OutBounds (L.dat ω j) (chord 1 i) m C (joinCol (M b v ω) (o v))
        (mapForm (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t js) (L.t j))
          (joinCol (M b v ω) (o v))) := by
      intro b i
      by_contra hcon
      refine hout (b, i) ?_
      rw [hEV, hFd]
      exact ⟨hA, v, hstart L hL (srcChord (L.dat ω js) i).2 _ hX hr hlog hker (hnorm b v ω), j,
        hjτ, hjs', halive, hcon⟩
    refine hbad ⟨sourceFirst_of_out fun i => ?_, fun hcol => sourceCoeff_of_out fun i => ?_⟩
    · have h1 := hgood false i
      rw [hMf] at h1
      exact OutBounds.first_join (fun i => zero_le_one.trans (hC i))
        (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (hTb v (toC (W v ω))).2 h1
    · have h1 := hgood true i
      rwa [hMt, hcut1 v _ hcol] at h1
  refine (measure_mono hsub).trans ((sourcesSteps_union (gridMeasure P) EV L.A _ 8
    (Real.exp_pos _).le ?_ hP).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    norm_num
  · -- `8 ≤ e^{c₁u/2}`, as `u ≥ 5/c₁`
    have h1 := (L.sizes hε0 hL).1
    rw [div_le_iff₀ hε0] at h1
    have h2 : 1 ≤ L.uSize * (c₁ / 5) := h1.trans (mul_le_mul_of_nonneg_left hε2 hu)
    have h3 : (8 : ℝ) ≤ Real.exp (c₁ / 2 * L.uSize) := by
      rw [← Real.log_le_iff_le_exp (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    calc 8 * Real.exp (-(c₁ * L.uSize))
        ≤ Real.exp (c₁ / 2 * L.uSize) * Real.exp (-(c₁ * L.uSize)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(c₁ / 2 * L.uSize)) := by
          rw [← Real.exp_add]
          ring_nf

end AndersonEdge
