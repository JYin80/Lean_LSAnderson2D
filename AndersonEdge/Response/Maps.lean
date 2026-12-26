module

public import AndersonEdge.Response.Objects
public import AndersonEdge.Response.Kernel
public import AndersonEdge.Sources.Forms

/-!
# The source bounds of a leg for families of real maps

(34.2) [eq:restr] with the failure of (34.3) [eq:L16], started from (34.4) [eq:L17]: any family of
real maps of dimension at most `a₀u`, all pairs of sites, and a retained space with one site.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The regularizer `κ_s = e^{C_κ(1+r) − λ(s−r)}` of (34.2) [eq:restr], `s − r` the elapsed time of
the leg. -/
def respKap (Cκ lam r t : ℝ) : ℝ := Real.exp (Cκ * (1 + r) - lam * t)

/-! ### Sizes, maps and the state at a node -/

/-- The sizes of an interval are monotone in the smallness `ε`. -/
private theorem resp_adm {c : LegLow} {ε ε' N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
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

/-- `Im⟨ξ, Gξ⟩ ≥ 0` at a state with a positive field: such a state lies in the root domain, since
the root field is `0` off it, and there Ward's identity holds. -/
private theorem resp_form {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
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

/-- The size `𝔪 = u` and the width `β` of the state at a node of an interval. -/
private theorem resp_dat {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize ∧ (L.dat ω j).β = remVar L.γ (L.t j) := by
  simp only [Run.dat, stateData', Leg.uSize, and_self]

/-- A real matrix which depends measurably on a parameter is measurable as a complex matrix. -/
private theorem resp_toC_meas {l k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : Ω → Matrix (Site l) (Fin k) ℝ} (hW : Measurable W) : Measurable fun ω => toC (W ω) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z => ?_
  simp only [toC, Matrix.map_apply]
  exact Complex.measurable_ofReal.comp hW.eval_matrix

/-- The truncation of the real matrices at `∑_j‖We_j‖₁² ≤ U`: a Borel map which is the identity
below this bound and whose values all satisfy it. -/
private theorem resp_cut {l k : ℕ} [NeZero l] {U : ℝ} (hU : 0 ≤ U) :
    ∃ cut : Matrix (Site l) (Fin k) ℝ → Matrix (Site l) (Fin k) ℝ, Measurable cut ∧
      (∀ W, ∑ i, (∑ y, |W y i|) ^ 2 ≤ U → cut W = W) ∧
      ∀ W, ∑ i, (∑ y, |cut W y i|) ^ 2 ≤ U := by
  classical
  refine ⟨fun W => if ∑ i, (∑ y, |W y i|) ^ 2 ≤ U then W else 0, ?_,
    fun W hW => ite_eq_left hW, fun W => ?_⟩
  · refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_id measurable_const
    refine Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun y _ => ?_).pow_const 2
    exact continuous_abs.measurable.comp measurable_id.eval_matrix
  · dsimp only
    split_ifs with hW
    · exact hW
    · simpa using hU

/-- `‖Wz‖₁ ≤ 2U|z|` if `∑_j‖We_j‖₁² ≤ U` and `U ≥ 1`. -/
private theorem resp_first {l k : ℕ} [NeZero l] {U : ℝ} (hU : 1 ≤ U)
    {W : Matrix (Site l) (Fin k) ℝ} (hW : ∑ i, (∑ y, |W y i|) ^ 2 ≤ U) (f : Fin k → ℂ) :
    ∑ y, ‖(toC W *ᵥ f) y‖ ≤ 2 * U * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
  refine (map_first W f).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt hW).trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)

/-- The size condition of a family on an interval for a map with `‖Df‖₁ ≤ 2u^e|f|` and an
amplitude `K ≥ 1`, if `ε ≤ 1/(100(e+1))`: `4u^{2e}e^{p/100} ≤ L²`. -/
private theorem resp_size {c : LegLow} {ε N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) {e : ℕ} (hε : 0 < ε) (he : ε ≤ 1 / (100 * (e + 1))) {K : ℝ}
    (hK : 1 ≤ K) {k : ℕ} (D : Matrix (Site l) (Fin k) ℂ)
    (hD : ∀ f, ∑ y, ‖(D *ᵥ f) y‖ ≤ 2 * L.uSize ^ e * Real.sqrt (∑ i, ‖f i‖ ^ 2))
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
  -- `u ≥ 100`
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
  have h5 : (L.uSize ^ e) ^ 2 ≤ Real.exp (L.p / 50) := by
    rw [← pow_mul, ← Real.exp_log (pow_pos hu (e * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h6 : Real.log L.uSize ≤ 1 / (100 * (e + 1)) * L.p :=
      hL.log_small.trans (mul_le_mul_of_nonneg_right he hp0)
    calc (e : ℝ) * 2 * Real.log L.uSize ≤ (e : ℝ) * 2 * (1 / (100 * (e + 1)) * L.p) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = e / (e + 1) * (L.p / 50) := by field_simp; ring
      _ ≤ 1 * (L.p / 50) :=
          mul_le_mul_of_nonneg_right ((div_le_one he0).2 (by linarith)) (by positivity)
      _ = L.p / 50 := one_mul _
  have h6 : Real.exp (L.p / 100) * (4 * (L.uSize ^ e) ^ 2) ≤ (l : ℝ) ^ 2 := by
    have h7 := hL.p_le
    unfold pVol at h7
    have h8 : (4 : ℝ) ≤ Real.exp 2 := by
      have h9 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h9]
      nlinarith [Real.exp_one_gt_d9]
    calc Real.exp (L.p / 100) * (4 * (L.uSize ^ e) ^ 2)
        ≤ Real.exp (L.p / 100) * (Real.exp 2 * Real.exp (L.p / 50)) := by gcongr
      _ = Real.exp (L.p / 100 + (2 + L.p / 50)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (Real.log ((l : ℝ) ^ 2)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log hV0
  -- the second norm is at most the first
  have h7 : l2sq (D *ᵥ f) ≤ 4 * (L.uSize ^ e) ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
    have h8 : l2sq (D *ᵥ f) ≤ (∑ y, ‖(D *ᵥ f) y‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine h8.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hD f) 2).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hF]
    norm_num
  calc Real.exp (L.p / 100) * l2sq (D *ᵥ f)
      ≤ Real.exp (L.p / 100) * (4 * (L.uSize ^ e) ^ 2 * ∑ i, ‖f i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = Real.exp (L.p / 100) * (4 * (L.uSize ^ e) ^ 2) * ∑ i, ‖f i‖ ^ 2 := by ring
    _ ≤ (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 := mul_le_mul_of_nonneg_right h6 hF
    _ ≤ K * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hV0.le hK) hF

/-- The torus has `L² = e^{p−1}` sites, `p = 1 + log L²`. -/
private theorem resp_card (l : ℕ) [NeZero l] :
    (Fintype.card (Site l) : ℝ) = Real.exp (pVol l - 1) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [show Fintype.card (Site l) = l * l by rw [Fintype.card_prod, ZMod.card]]
    push_cast
    ring
  rw [h, pVol, add_sub_cancel_left, Real.exp_log (by positivity)]

/-- The regularizer `κ_s` of Proposition 18 [pr:sources] with the constant `C_κ₀` in the clock of
the state is at most the one with the rate `λ ≤ 1/100` and the constant `C_κ`. -/
private theorem resp_kap {Cκ₀ Cκ lam r t X : ℝ} (hC : Cκ₀ * (1 + r) ≤ Cκ * (1 + r))
    (hlam : lam ≤ 1 / 100) (ht : 0 ≤ t) :
    srcKap (Real.exp (Cκ₀ * (1 + r))) (r + X) (r + t + X) ≤ respKap Cκ lam r t := by
  unfold srcKap respKap
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_right hlam ht
  have h2 : -(r + t + X - (r + X)) / 100 = -(1 / 100 * t) := by ring
  rw [h2]
  linarith

/-! ### Families of real maps with a bound of the first norm -/

/-- (34.2) [eq:restr] and (34.3) [eq:L16] for a family of real maps measurable at the start with
`‖Wz‖₁ ≤ 2u^e|z|` everywhere, from the initial estimate of the kernel. -/
private theorem resp_bounded (KV KJ CG : ℝ) (hCG : 0 ≤ CG) (j₀ ν e : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∃ Cκ₀ : ℝ, 0 < Cκ₀ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (card : ℕ) (dim : Fin card → ℕ)
        (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r X Cκ lam : ℝ),
        L.Adm c ε N0 AF Dt → SrcStop S KV KJ ν L τ → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → Cκ₀ ≤ Cκ → lam ≤ 1 / 100 →
        (card : ℝ) ≤ Real.exp (a₀ * L.uSize) → (∀ v, (dim v : ℝ) ≤ a₀ * L.uSize) →
        (∀ v, Measurable[gridPast L.k₀] (W v)) →
        (∀ v ω f, ∑ y, ‖(toC (W v ω) *ᵥ f) y‖ ≤
          2 * L.uSize ^ e * Real.sqrt (∑ i, ‖f i‖ ^ 2)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ v, ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (respKap Cκ lam r (L.el j)) m C (W v ω)}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := leg_sources_small KV KJ j₀ ν hν
  refine ⟨Clow, hClow, fun m k hm hk => ?_⟩
  obtain ⟨Cκ₀, hCκ, hstart⟩ := start_edge CG hCG m e
  refine ⟨Cκ₀, hCκ, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCl, h⟩ := h m k hm hk δ hδ
  refine ⟨C, hC, hCl, fun S low hS hSk hSδ => ?_⟩
  obtain ⟨a₁, c₁, ε, ha, hc₁, hε, h⟩ := h S low hS hSk hSδ
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (min (c₁ / 5) (1 / (100 * ((e : ℝ) + 1)))) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by
    rw [hε']
    exact lt_min hε (lt_min (by positivity) (by positivity))
  obtain ⟨hε1, hε2, hε3⟩ : ε' ≤ ε ∧ ε' ≤ c₁ / 5 ∧ ε' ≤ 1 / (100 * ((e : ℝ) + 1)) := by
    simpa only [le_min_iff] using hε'.le
  refine ⟨a₁, c₁ / 2, ε', ha, by positivity, hε0, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ card dim W r X Cκ lam hL hτ hX ht hlog hCκ' hlam hcard hdim hW hnorm
  have hu1 : 1 ≤ L.uSize := (one_le_div hL.grid.1).2 hL.grid.2.1
  have hu : 0 ≤ L.uSize := zero_le_one.trans hu1
  have hγ : 0 < L.γ := hL.grid.1
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hu1)) hlog
  have hK : 1 ≤ Real.exp (Cκ₀ * (1 + r)) := Real.one_le_exp (mul_nonneg hCκ.le (by linarith))
  obtain ⟨F, hFd⟩ : ∃ F : SrcFam l n Ωs, F = ⟨card, dim, fun _ => 0,
      fun v ω => toC (W v ω), fun _ => Real.exp (Cκ₀ * (1 + r))⟩ := ⟨_, rfl⟩
  have hF : F.Ok L := by
    rw [hFd]
    exact ⟨fun _ => Nat.zero_le _, fun v => resp_toC_meas (hW v), fun _ => Real.exp_pos _,
      fun v ω f => resp_size L hL hε0 hε3 hK _ (hnorm v ω) f⟩
  -- the four chords
  obtain ⟨EV, hEV⟩ : ∃ EV : Fin 4 → Set (GridSpace (Site l) n Ωs), EV = fun i =>
      L.A ∩ {ω | ∃ v, StartBounds (L.dat ω (F.js v)) (F.K₀ v) (Anderson2D.Return.chord 1 i) m
          (F.map v ω) ∧ ∃ j ≤ τ ω, F.js v ≤ j ∧ (L.st ω j).1 = true ∧
          ¬ OutBounds (L.dat ω j) (Anderson2D.Return.chord 1 i) m C (F.map v ω)
            (mapForm (L.dat ω j) (F.kap L v j) (F.map v ω))} := ⟨_, rfl⟩
  have hP : ∀ i, gridMeasure P (EV i) ≤
      ENNReal.ofReal (Real.exp (-(c₁ * L.uSize))) * gridMeasure P L.A := by
    intro i
    rw [hEV]
    refine h l n Ωs P L τ F (resp_adm hL hε1) hτ hF ?_ ?_ _ (srcChord ⟨1, 1, 0, 0⟩ i).2
    · rw [hFd]
      exact hcard
    · rw [hFd]
      exact hdim
  have hsub : L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧ ∃ v, ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
      ¬ RestrAt (L.dat ω j) (respKap Cκ lam r (L.el j)) m C (W v ω)} ⊆ ⋃ i, EV i := by
    rintro ω ⟨hA, hker, v, j, hjτ, halive, hbad⟩
    by_contra hout
    simp only [Set.mem_iUnion, not_exists] at hout
    have hstart' : ∀ i, StartBounds (L.dat ω 0) (Real.exp (Cκ₀ * (1 + r)))
        (Anderson2D.Return.chord 1 i) m (toC (W v ω)) := by
      intro i
      obtain ⟨h1, h2⟩ := resp_dat L ω 0
      refine hstart l (L.dat ω 0) _ (srcChord (L.dat ω 0) i).2 _ (toC (W v ω)) r X (by rwa [h1])
        hX (by rwa [h1]) ?_ (resp_form (hL.base.2 ω) hγ _ (hker.2 0).1) hker
        (by rw [h1]; exact hnorm v ω)
      rw [h1, h2, ht]
      unfold remVar Leg.uSize
      rw [div_div_eq_mul_div, div_one, mul_comm]
    have hgood : RestrAt (L.dat ω j)
        (srcKap (Real.exp (Cκ₀ * (1 + r))) (L.t 0) (L.t j)) m C (W v ω) := by
      intro i
      by_contra hcon
      refine hout i ?_
      rw [hEV, hFd]
      exact ⟨hA, v, hstart' i, j, hjτ, Nat.zero_le _, halive, hcon⟩
    have hj : j ≤ L.nT := hjτ.trans (hτ.le_nT ω)
    have hel : 0 ≤ L.el j := ((L.sizes hε0 hL).2.2 j j le_rfl hj).1
    have htj : L.t j = r + L.el j + X := by
      unfold Leg.el
      linarith
    refine hbad (restr_mono ?_ (fun i _ => ⟨zero_le_one.trans (hC i), le_rfl⟩) hgood)
    rw [ht, htj]
    exact resp_kap (mul_le_mul_of_nonneg_right hCκ' (by linarith)) hlam hel
  -- `4 ≤ e^{c₁u/2}`, as `u ≥ 5/c₁`
  have h4 : (4 : ℝ) ≤ Real.exp (c₁ / 2 * L.uSize) := by
    have h1 := (L.sizes hε0 hL).1
    rw [div_le_iff₀ hε0] at h1
    have h2 : 1 ≤ L.uSize * (c₁ / 5) := h1.trans (mul_le_mul_of_nonneg_left hε2 hu)
    have h3 : Real.exp 1 * Real.exp 1 ≤ Real.exp (c₁ / 2 * L.uSize) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hP i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [show ((4 : ℕ) : ENNReal) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (4 : ℝ) * Real.exp (-(c₁ * L.uSize))
      ≤ Real.exp (c₁ / 2 * L.uSize) * Real.exp (-(c₁ * L.uSize)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp (-(c₁ / 2 * L.uSize)) := by
        rw [← Real.exp_add]
        ring_nf

/-! ### The statements -/

/-- (34.2) [eq:restr] and (34.3) [eq:L16] for a family of real maps measurable at the start, with
`∑_j‖x_j‖₁² ≤ u^e`. The constants `C_j`, `j ≤ j₀`, depend on `K_V, K_J, j₀, ν` and on `C_G` and `e`,
and not on the order `m`; `C_κ` depends also on `m` and `k`. The dimension bound `a₀u` and the rate
`c` are fixed after the constants of the stop and do not depend on `λ ∈ (0, 1/100]`. The initial
estimate is part of the event. -/
theorem resp_sources (KV KJ CG : ℝ) (hCG : 0 ≤ CG) (j₀ ν e : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∃ Cκ₀ : ℝ, 0 < Cκ₀ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (card : ℕ) (dim : Fin card → ℕ)
        (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r X Cκ lam : ℝ),
        L.Adm c ε N0 AF Dt → SrcStop S KV KJ ν L τ → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → Cκ₀ ≤ Cκ → 0 < lam → lam ≤ 1 / 100 →
        (card : ℝ) ≤ Real.exp (a₀ * L.uSize) → (∀ v, (dim v : ℝ) ≤ a₀ * L.uSize) →
        (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e ∧ ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (respKap Cκ lam r (L.el j)) m C (W v ω)}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := resp_bounded KV KJ CG hCG j₀ ν e hν
  refine ⟨Clow, hClow, fun m k hm hk => ?_⟩
  obtain ⟨Cκ₀, hCκ, h⟩ := h m k hm hk
  refine ⟨Cκ₀, hCκ, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCl, h⟩ := h δ hδ
  refine ⟨C, hC, hCl, fun S low hS hSk hSδ => ?_⟩
  obtain ⟨a₀, cs, ε, ha, hcs, hε, h⟩ := h S low hS hSk hSδ
  refine ⟨a₀, cs, ε, ha, hcs, hε, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ card dim W r X Cκ lam hL hτ hX ht hlog hCκ' _ hlam hcard hdim hW
  have hu1 : 1 ≤ L.uSize ^ e := one_le_pow₀ ((one_le_div hL.grid.1).2 hL.grid.2.1)
  -- the maps truncated to the bound of the first norms
  choose cut hcut hcut1 hcut2 using fun v : Fin card =>
    resp_cut (l := l) (k := dim v) (zero_le_one.trans hu1)
  refine (measure_mono ?_).trans (h l n Ωs P L τ card dim (fun v ω => cut v (W v ω)) r X Cκ lam
    hL hτ hX ht hlog hCκ' hlam hcard hdim (fun v => (hcut v).comp (hW v))
    (fun v ω f => resp_first hu1 (hcut2 v (W v ω)) f))
  rintro ω ⟨hA, hker, v, hcol, j, hjτ, halive, hbad⟩
  exact ⟨hA, hker, v, j, hjτ, halive, by rw [hcut1 v _ hcol]; exact hbad⟩

/-- (34.2) [eq:restr] for all maps `(z, w) ↦ ze_x + we_{x'}` of pairs of sites at once, in
particular for all single sites; the union over the pairs is part of the failure. -/
theorem resp_pairs (KV KJ CG : ℝ) (hCG : 0 ≤ CG) (j₀ ν : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∃ Cκ₀ : ℝ, 0 < Cκ₀ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ cs ε : ℝ, 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (r X Cκ lam : ℝ),
        L.Adm c ε N0 AF Dt → L.p = pVol l → SrcStop S KV KJ ν L τ → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → Cκ₀ ≤ Cκ → 0 < lam → lam ≤ 1 / 100 →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ x x' : Site l, x ≠ x' ∧ ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (respKap Cκ lam r (L.el j)) m C
              (Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0)}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := resp_bounded KV KJ CG hCG j₀ ν 0 hν
  refine ⟨Clow, hClow, fun m k hm hk => ?_⟩
  obtain ⟨Cκ₀, hCκ, h⟩ := h m k hm hk
  refine ⟨Cκ₀, hCκ, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCl, h⟩ := h δ hδ
  refine ⟨C, hC, hCl, fun S low hS hSk hSδ => ?_⟩
  obtain ⟨a₀, cs, ε, ha, hcs, hε, h⟩ := h S low hS hSk hSδ
  refine ⟨cs, min ε (a₀ / 2), hcs, lt_min hε (by positivity), fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ r X Cκ lam hL hp hτ hX ht hlog hCκ' _ hlam
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  have hp1 : 1 ≤ L.p := hL.one_le_p
  have hpa : L.p ≤ a₀ / 2 * L.uSize :=
    hL.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu)
  -- the pairs of sites as a family
  obtain ⟨q⟩ : Nonempty (Fin (Fintype.card (Site l × Site l)) ≃ Site l × Site l) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin (Fintype.card (Site l × Site l)) → Matrix (Site l) (Fin 2) ℝ,
      M = fun v => Matrix.of fun y (i : Fin 2) =>
        if y = ![(q v).1, (q v).2] i then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hcard : (Fintype.card (Site l × Site l) : ℝ) ≤ Real.exp (a₀ * L.uSize) := by
    have h1 : (Fintype.card (Site l × Site l) : ℝ) = Real.exp (L.p - 1) * Real.exp (L.p - 1) := by
      rw [Fintype.card_prod, Nat.cast_mul, resp_card, hp]
    rw [h1, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hdim : ((2 : ℕ) : ℝ) ≤ a₀ * L.uSize := by
    push_cast
    linarith
  -- each column of a pair map has first norm `1`
  have hnorm : ∀ v f, ∑ y, ‖(toC (M v) *ᵥ f) y‖ ≤
      2 * L.uSize ^ 0 * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
    intro v f
    have h1 : ∀ i : Fin 2, ∑ y, |M v y i| = 1 := fun i => by
      simp [hM, apply_ite abs]
    refine (map_first (M v) f).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    simp only [h1, pow_zero, mul_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine (measure_mono ?_).trans (h l n Ωs P L τ _ (fun _ => 2) (fun v _ => M v) r X Cκ lam
    (resp_adm hL (min_le_left _ _)) hτ hX ht hlog hCκ' hlam hcard (fun _ => hdim)
    (fun _ => measurable_const) (fun v _ f => hnorm v f))
  rintro ω ⟨hA, hker, x, x', -, j, hjτ, halive, hbad⟩
  refine ⟨hA, hker, q.symm (x, x'), j, hjτ, halive, ?_⟩
  have h1 : M (q.symm (x, x')) =
      Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0 := by
    simp only [hM, Equiv.apply_symm_apply]
  rw [h1]
  exact hbad

/-- (34.2) [eq:restr] for the retained spaces of §42 with one additional site: the maps
`(z, a) ↦ Wz + ae_x` for every member of a family of real matrices and every site `x` at once. -/
theorem resp_retained (KV KJ CG : ℝ) (hCG : 0 ≤ CG) (j₀ ν e : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∃ Cκ₀ : ℝ, 0 < Cκ₀ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (card : ℕ) (dim : Fin card → ℕ)
        (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r X : ℝ),
        L.Adm c ε N0 AF Dt → L.p = pVol l → SrcStop S KV KJ ν L τ → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → (card : ℝ) ≤ Real.exp (a₀ * L.uSize) →
        (∀ v, (dim v : ℝ) + 1 ≤ a₀ * L.uSize) → (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e ∧ ∃ x : Site l, ∃ j ≤ τ ω,
            (L.st ω j).1 = true ∧ ¬ SourceCoeff (L.dat ω j)
              (srcKap (Real.exp (Cκ₀ * (1 + r))) (L.t 0) (L.t j)) m C (W v ω) x}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨Clow, hClow, h⟩ := leg_sources_join KV KJ CG hCG j₀ ν e hν
  refine ⟨Clow, hClow, fun m k hm hk => ?_⟩
  obtain ⟨Cκ₀, hCκ, h⟩ := h m k hm hk
  refine ⟨Cκ₀, hCκ, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCl, h⟩ := h δ hδ
  refine ⟨C, hC, hCl, fun S low hS hSk hSδ => ?_⟩
  obtain ⟨a₁, cs, ε, ha, hcs, hε, h⟩ := h S low hS hSk hSδ
  refine ⟨a₁ / 2, cs, min ε (a₁ / 2), by positivity, hcs, lt_min hε (by positivity),
    fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ card dim W r X hL hp hτ hX ht hlog hcard hdim hW
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  have hpa : L.p ≤ a₁ / 2 * L.uSize :=
    hL.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu)
  -- the pairs of a member and a site as a family
  obtain ⟨q⟩ : Nonempty (Fin (card * Fintype.card (Site l)) ≃ Fin card × Site l) :=
    ⟨finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _).symm)⟩
  have hcard' : ((card * Fintype.card (Site l) : ℕ) : ℝ) ≤ Real.exp (a₁ * L.uSize) := by
    rw [Nat.cast_mul, resp_card, ← hp]
    refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hdim' : ∀ i, (dim (q i).1 : ℝ) + 1 ≤ a₁ * L.uSize := fun i =>
    (hdim (q i).1).trans (mul_le_mul_of_nonneg_right (by linarith) hu)
  refine (measure_mono ?_).trans (h l n Ωs P L τ 0 _ (fun i => dim (q i).1)
    (fun i => W (q i).1) (fun i => (q i).2) r X (resp_adm hL (min_le_left _ _)) hτ
    (Nat.zero_le _) hX ht hlog hcard' hdim' (fun i => hW (q i).1))
  rintro ω ⟨hA, hker, v, hcol, x, j, hjτ, halive, hbad⟩
  refine ⟨hA, hker, q.symm (v, x), j, hjτ, Nat.zero_le _, halive, fun hall => hbad ?_⟩
  -- the member and the site of the index of `(v, x)`
  have key : ∀ p : Fin card × Site l, p = (v, x) →
      (∑ i, (∑ y, |W p.1 ω y i|) ^ 2 ≤ L.uSize ^ e → SourceCoeff (L.dat ω j)
        (srcKap (Real.exp (Cκ₀ * (1 + r))) (L.t 0) (L.t j)) m C (W p.1 ω) p.2) →
      SourceCoeff (L.dat ω j) (srcKap (Real.exp (Cκ₀ * (1 + r))) (L.t 0) (L.t j)) m C
        (W v ω) x := by
    rintro _ rfl hh
    exact hh hcol
  exact key _ (q.apply_symm_apply (v, x)) hall.2

/-- The regularizer with a rate `λ ≤ 1/100` is at least the one of Proposition 18 [pr:sources], and
in the clock of the state it is `κ₀(uβ_s)^λ` with `κ₀ = e^{C_κ(1+r) + λ(r+X)}`. -/
theorem respKap_eq {Cκ lam r t X : ℝ} (hlam : lam ≤ 1 / 100) (ht : 0 ≤ t) :
    srcKap (Real.exp (Cκ * (1 + r))) (r + X) (r + t + X) ≤ respKap Cκ lam r t ∧
      ∀ (l : ℕ) [NeZero l] (d : RespData l), d.m * d.β = Real.exp (-(r + t + X)) →
        Resp.regOf (Real.exp (Cκ * (1 + r) + lam * (r + X))) lam d = respKap Cκ lam r t := by
  refine ⟨resp_kap le_rfl hlam ht, fun l _ d hd => ?_⟩
  unfold Resp.regOf respKap
  rw [hd, ← Real.exp_mul, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

end AndersonEdge
