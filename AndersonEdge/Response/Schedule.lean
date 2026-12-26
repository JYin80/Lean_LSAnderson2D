module

public import AndersonEdge.Response.Const
public import AndersonEdge.Response.Least
public import AndersonEdge.Lower.TestRows

/-!
# The use of the time scales

§34.3 [sub:response-3]: (34.5) [eq:L18] for the late observations of the schedule and for the growth
at a fixed small slope, and the forms of Lemma 25 [lem:rank] for several parts and for several
components.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The late scale `t_s` of (30.3) [eq:D4] is a power of `u`. -/
private theorem schedule_lateScale_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    Lower.lateScale u s = u ^ (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ)) := by
  have h : u * u ^ (1 / 10000 * -(4 / 100) : ℝ) = u ^ (1 + 1 / 10000 * -(4 / 100) : ℝ) := by
    rw [Real.rpow_add hu, Real.rpow_one]
  unfold Lower.lateScale
  rw [(Lower.schedule_exponents hu).2.2.1]
  unfold Lower.scaleD
  rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le, h, ← Real.rpow_add hu]
  congr 1
  ring

/-- The slope factor `a_s` of (30.3) [eq:D4] is a power of `u`. -/
private theorem schedule_lateSlope_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    Lower.lateSlope u s = u ^ (-(4 / 10 ^ 9 * (s : ℝ))) := by
  unfold Lower.lateSlope Lower.scaleD
  rw [← Real.rpow_mul hu.le]
  congr 1
  ring

/-- (34.5) [eq:L18] at the late observation `s`: start `t_{s−1}`, end `δt_s`, slope `a_s`, and the
entry scale `C(1 + L_{s−1})` that the previous success leaves (`L_{s−1} = θa_{s−1}t_{s−1}` for
`s ≥ 2`, and `t₀` for `s = 1`); both times up to a rounding of at most one unit. -/
theorem late_ratios {θ δ Cb a₀ ε₁ : ℝ} (hθ : 0 < θ ∧ θ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (hCb : 0 ≤ Cb)
    (ha : 0 < a₀) (hε : 0 < ε₁) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ s : ℕ, 1 ≤ s → s ≤ Lower.numLate →
      ∀ r v b : ℝ, Lower.lateScale u (s - 1) ≤ r → r ≤ Lower.lateScale u (s - 1) + 1 →
        δ * Lower.lateScale u s ≤ v → v ≤ δ * Lower.lateScale u s + 1 →
        b ≤ Cb * (1 + Lower.lateDepth u θ (s - 1)) →
        RankRatios ε₁ a₀ (Lower.lateSlope u s) r v u b := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hCb2 : 0 < Cb + 2 := by linarith
  have hη : 0 < 1000 * ε₁ * δ / (θ * (Cb + 2)) := by positivity
  obtain ⟨u₁, h₁⟩ := Lower.testRatios_eventually hθ0 hθ1
  obtain ⟨u₂, h₂⟩ := Lower.testCosts_eventually (θ := θ) 1 hθ0 hθ1 hη
  obtain ⟨u₃, h₃⟩ := Lower.scaleOrder_eventually 0 (η := ε₁ * δ / 2) (by positivity)
  have hlog : ∀ᶠ u : ℝ in Filter.atTop, 60 * Real.log u ≤ u ^ (1 / 2 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / 60 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with u hu h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ u) _)] at hu
    linarith [le_abs_self (Real.log u)]
  have hslope : ∀ᶠ u : ℝ in Filter.atTop, u ^ (-(4 / 10 ^ 9) : ℝ) ≤ a₀ :=
    (tendsto_rpow_neg_atTop (by norm_num)).eventually_le_const ha
  have hrate : ∀ᶠ u : ℝ in Filter.atTop, 1 / (ε₁ * δ) ≤ u ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  apply Filter.eventually_atTop.1
  filter_upwards [Filter.eventually_ge_atTop u₁, Filter.eventually_ge_atTop u₂,
    Filter.eventually_ge_atTop u₃, Filter.eventually_ge_atTop (Real.exp 1), hlog, hslope, hrate]
    with u a1 a2 a3 a4 a5 a6 a7 s s1 s2 r v b r1 r2 v1 v2 hb
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le a4
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans a4
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have half : ∀ n : ℕ, u ^ (1 / 2 : ℝ) ≤ Lower.lateScale u n := fun n => by
    rw [schedule_lateScale_eq hu0]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have one : ∀ n : ℕ, 1 ≤ Lower.lateScale u n := fun n =>
    (Real.one_le_rpow hu1 (by norm_num)).trans (half n)
  have ht := one s
  have hts := one (s - 1)
  have hapos : 0 < Lower.lateSlope u s := by
    rw [schedule_lateSlope_eq hu0]; exact Real.rpow_pos_of_pos hu0 _
  have hale : Lower.lateSlope u s ≤ a₀ := by
    rw [schedule_lateSlope_eq hu0]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hu1 ?_) a6
    have : (1 : ℝ) ≤ s := by exact_mod_cast s1
    linarith
  have hδt : δ * Lower.lateScale u s ≤ Lower.lateScale u s :=
    mul_le_of_le_one_left (by linarith) hδ1
  have hv2 : v ≤ 2 * Lower.lateScale u s := by linarith
  have hv0 : 0 ≤ v := (mul_nonneg hδ0.le (by linarith)).trans v1
  have hav : Lower.lateSlope u s * (δ * Lower.lateScale u s) ≤ Lower.lateSlope u s * v :=
    mul_le_mul_of_nonneg_left v1 hapos.le
  have hL : 0 ≤ Lower.lateDepth u θ (s - 1) := by
    unfold Lower.lateDepth
    split_ifs
    · linarith [one 0]
    · have h1 : 0 < Lower.lateSlope u (s - 1) := by
        rw [schedule_lateSlope_eq hu0]; exact Real.rpow_pos_of_pos hu0 _
      exact mul_nonneg (mul_nonneg hθ0.le h1.le) (by linarith)
  refine ⟨⟨hapos, hale⟩, ?_, ?_, a5.trans ((half _).trans r1), ?_⟩
  · have hcost := (h₂ u a2).legs s s1 s2
    have hrhs : 1000 * ε₁ * δ / (θ * (Cb + 2)) * Lower.testRate u θ s =
        ε₁ * (Lower.lateSlope u s * (δ * Lower.lateScale u s)) / (Cb + 2) := by
      unfold Lower.testRate
      field_simp
    rw [hrhs, pow_one, le_div_iff₀ hCb2] at hcost
    have hJ : 1 ≤ Lower.varCost u :=
      Real.one_le_rpow hu1 (by norm_num [Lower.fineExp])
    set X : ℝ := 1 + Lower.lateDepth u θ (s - 1) + Real.log u + √(Lower.lateScale u s) +
      Lower.lateScale u s / √u with hX
    set Y : ℝ := Lower.lateScale u s * √(Lower.listCut u / u)
    have hq : 0 ≤ Lower.lateScale u s / √u := div_nonneg (by linarith) (Real.sqrt_nonneg u)
    have hY : 0 ≤ Y := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hX0 : 0 ≤ X := by
      have := Real.sqrt_nonneg (Lower.lateScale u s)
      linarith
    have hXY : X ≤ Real.log u * (Lower.varCost u * (X + Y)) :=
      (le_add_of_nonneg_right hY).trans ((le_mul_of_one_le_left (by linarith) hJ).trans
        (le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hl))
    have hsv : √v ≤ 2 * √(Lower.lateScale u s) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    have hvu : v / √u ≤ 2 * (Lower.lateScale u s / √u) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hv2 (Real.sqrt_nonneg u)
    have hmain : 1 + b + Real.log u + √v + v / √u ≤ (Cb + 2) * X := by
      have h1 : (Cb + 2) * X = (Cb + 2) + (Cb + 2) * Lower.lateDepth u θ (s - 1) +
          (Cb + 2) * Real.log u + (Cb + 2) * √(Lower.lateScale u s) +
          (Cb + 2) * (Lower.lateScale u s / √u) := by rw [hX]; ring
      have h2 := mul_nonneg hCb (Real.sqrt_nonneg (Lower.lateScale u s))
      have h3 := mul_nonneg hCb hq
      have h4 := mul_nonneg hCb (show 0 ≤ Real.log u by linarith)
      linarith
    calc 1 + b + Real.log u + √v + v / √u ≤ (Cb + 2) * X := hmain
      _ ≤ (Cb + 2) * (Real.log u * (Lower.varCost u * (X + Y))) :=
          mul_le_mul_of_nonneg_left hXY hCb2.le
      _ ≤ ε₁ * (Lower.lateSlope u s * (δ * Lower.lateScale u s)) := by
          rw [mul_comm]; exact hcost
      _ ≤ ε₁ * (Lower.lateSlope u s * v) := mul_le_mul_of_nonneg_left hav hε.le
  · have h := (h₃ u a3).late_step (s - 1) (by omega)
    rw [pow_zero, one_mul, Nat.sub_add_cancel s1] at h
    have := mul_le_mul_of_nonneg_left v1 hε.le
    linarith
  · have h := (h₁ u a1).slope_time s s1 s2
    have hcut : u ^ (1 / 2 : ℝ) ≤ u * Lower.scaleD u ^ (-(5 / 100) : ℝ) := by
      have h5 : u * u ^ (1 / 10000 * -(5 / 100) : ℝ) = u ^ (1 + 1 / 10000 * -(5 / 100) : ℝ) := by
        rw [Real.rpow_add hu0, Real.rpow_one]
      unfold Lower.scaleD
      rw [← Real.rpow_mul hu0.le, h5]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have h6 := a7.trans (hcut.trans h)
    rw [div_le_iff₀ (mul_pos hε hδ0)] at h6
    rw [div_le_iff₀ hε]
    have h7 := mul_le_mul_of_nonneg_left v1 (sq_nonneg (Lower.lateSlope u s))
    have h8 := mul_le_mul_of_nonneg_right h7 hε.le
    linarith

/-- (34.5) [eq:L18] for the growth of §38: a fixed slope `a`, consecutive observations with `v ≥ R
r` and `v ≥ C₀ log u`, and the entry scale `C(1 + r)`; `R` and `C₀` are chosen after the slope and
`ε₁`. -/
theorem growth_ratios {a a₀ ε₁ Cb : ℝ} (ha : 0 < a ∧ a ≤ a₀) (hε : 0 < ε₁) (hCb : 0 ≤ Cb) :
    ∃ R C₀ u₀ : ℝ, ∀ u r v b : ℝ, u₀ ≤ u → 60 * Real.log u ≤ r → R * r ≤ v →
      C₀ * Real.log u ≤ v → v ≤ u → b ≤ Cb * (1 + r) → RankRatios ε₁ a₀ a r v u b := by
  have ha0 := ha.1
  have hK : 0 < ε₁ * a := mul_pos hε ha0
  refine ⟨max (1 / ε₁) (4 * Cb / (ε₁ * a)),
    max 1 (max (4 * (2 + Cb) / (ε₁ * a)) (max (16 / (ε₁ * a) ^ 2) (1 / (ε₁ * a ^ 2)))),
    max (Real.exp 1) (16 / (ε₁ * a) ^ 2), fun u r v b hu hr hR hC _ hb => ?_⟩
  obtain ⟨hue, huK⟩ := max_le_iff.1 hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hue
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have hr0 : 0 ≤ r := by linarith
  have hv : max 1 (max (4 * (2 + Cb) / (ε₁ * a)) (max (16 / (ε₁ * a) ^ 2) (1 / (ε₁ * a ^ 2)))) *
      Real.log u ≤ v := hC
  have hC1 := le_max_left (1 : ℝ)
    (max (4 * (2 + Cb) / (ε₁ * a)) (max (16 / (ε₁ * a) ^ 2) (1 / (ε₁ * a ^ 2))))
  have hCv := (le_mul_of_one_le_right (le_trans zero_le_one hC1) hl).trans hv
  obtain ⟨-, hC'⟩ := max_le_iff.1 hCv
  obtain ⟨-, hC''⟩ := max_le_iff.1 hC'
  obtain ⟨hv16, hva⟩ := max_le_iff.1 hC''
  have hv0 : 0 ≤ v := (div_nonneg (by norm_num) (sq_nonneg _)).trans hv16
  have h1 : (2 + Cb) * Real.log u ≤ ε₁ * a * v / 4 := by
    have h2 : 4 * (2 + Cb) / (ε₁ * a) * Real.log u ≤ v :=
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (by linarith)).trans hv
    rw [div_mul_eq_mul_div, div_le_iff₀ hK] at h2
    linarith
  have h2 : Cb * r ≤ ε₁ * a * v / 4 := by
    have h3 : 4 * Cb / (ε₁ * a) * r ≤ v :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0).trans hR
    rw [div_mul_eq_mul_div, div_le_iff₀ hK] at h3
    linarith
  have root : ∀ x : ℝ, 16 / (ε₁ * a) ^ 2 ≤ x → 4 ≤ ε₁ * a * √x := fun x hx => by
    have h3 : 4 / (ε₁ * a) ≤ √x := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow]; norm_num; exact hx
    rw [div_le_iff₀ hK] at h3
    linarith
  have h3 : √v ≤ ε₁ * a * v / 4 := by
    have h4 := mul_le_mul_of_nonneg_right (root v hv16) (Real.sqrt_nonneg v)
    rw [mul_assoc, Real.mul_self_sqrt hv0] at h4
    linarith
  have h4 : v / √u ≤ ε₁ * a * v / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hu0)]
    have h5 := mul_le_mul_of_nonneg_left (root u huK) hv0
    linarith
  refine ⟨ha, ?_, ?_, hr, ?_⟩
  · have h5 := le_mul_of_one_le_right (show 0 ≤ 1 + Cb by linarith) hl
    linarith
  · have h5 : 1 / ε₁ * r ≤ v :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0).trans hR
    rw [one_div_mul_eq_div, div_le_iff₀ hε] at h5
    linarith
  · rw [div_le_iff₀ (mul_pos hε (pow_pos ha0 2))] at hva
    rw [div_le_iff₀ hε]
    linarith

/-- For a real idempotent matrix the rank is the trace. -/
private theorem schedule_rank_eq_trace {κ : Type*} [Fintype κ]
    (P : Matrix κ κ ℝ) (h : P * P = P) : (P.rank : ℝ) = P.trace := by
  classical
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace,
    Matrix.rank_eq_finrank_range_toLin P (Pi.basisFun ℝ κ) (Pi.basisFun ℝ κ),
    Matrix.toLin_eq_toLin']

/-- The direct sum over the `m₀` parts of a cover, read in §§38 and 42: the projections of the parts
have together rank at most `m₀k`, and the discarded sum of squares is at most `m₀η`. -/
theorem parts_proj {l : ℕ} [NeZero l] {m₀ n k : ℕ} (A : Fin m₀ → Matrix (Site l) (Fin n) ℂ)
    (Pr : Fin m₀ → Matrix (Fin n) (Fin n) ℝ) {η : ℝ}
    (h : ∀ α, (Pr α)ᵀ = Pr α ∧ Pr α * Pr α = Pr α ∧ (Pr α).rank ≤ k ∧
      hsSq (A α * toC (1 - Pr α)) ≤ η) :
    (blockDiagonal Pr)ᵀ = blockDiagonal Pr ∧
      blockDiagonal Pr * blockDiagonal Pr = blockDiagonal Pr ∧
      (blockDiagonal Pr).rank ≤ m₀ * k ∧
      hsSq ((Matrix.of fun x (p : Fin n × Fin m₀) => A p.2 x p.1) *
        toC (1 - blockDiagonal Pr)) ≤ m₀ * η := by
  have hidem : blockDiagonal Pr * blockDiagonal Pr = blockDiagonal Pr := by
    rw [← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun α => (h α).2.1)
  refine ⟨?_, hidem, ?_, ?_⟩
  · rw [blockDiagonal_transpose]
    exact congrArg blockDiagonal (funext fun α => (h α).1)
  · have h1 : ((blockDiagonal Pr).rank : ℝ) ≤ (m₀ : ℝ) * k := by
      rw [schedule_rank_eq_trace _ hidem, trace_blockDiagonal]
      calc ∑ α, (Pr α).trace ≤ ∑ _α : Fin m₀, (k : ℝ) := Finset.sum_le_sum fun α _ => by
            rw [← schedule_rank_eq_trace _ (h α).2.1]
            exact_mod_cast (h α).2.2.1
        _ = (m₀ : ℝ) * k := by simp
    exact_mod_cast h1
  · have hsub : 1 - blockDiagonal Pr = blockDiagonal (1 - Pr) := by
      rw [blockDiagonal_sub, blockDiagonal_one]
    have hC : toC (1 - blockDiagonal Pr) = blockDiagonal fun α => toC (1 - Pr α) := by
      rw [hsub]
      exact blockDiagonal_map (1 - Pr) Complex.ofReal Complex.ofReal_zero
    have hentry : ∀ x (j : Fin n) (β : Fin m₀),
        ((Matrix.of fun x (p : Fin n × Fin m₀) => A p.2 x p.1) *
          toC (1 - blockDiagonal Pr) : Matrix (Site l) (Fin n × Fin m₀) ℂ) x (j, β) =
            (A β * toC (1 - Pr β) : Matrix (Site l) (Fin n) ℂ) x j := by
      intro x j β
      rw [hC, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single β
        (fun α _ hα => by rw [blockDiagonal_apply_ne _ _ _ hα, mul_zero]) (by simp),
        blockDiagonal_apply_eq, Matrix.of_apply]
    have hsum : hsSq ((Matrix.of fun x (p : Fin n × Fin m₀) => A p.2 x p.1) *
        toC (1 - blockDiagonal Pr)) = ∑ β, hsSq (A β * toC (1 - Pr β)) := by
      unfold hsSq
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m₀)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by rw [hentry]
    rw [hsum]
    calc ∑ β, hsSq (A β * toC (1 - Pr β)) ≤ ∑ _β : Fin m₀, η :=
          Finset.sum_le_sum fun β _ => (h β).2.2.2
      _ = m₀ * η := by simp

end AndersonEdge
