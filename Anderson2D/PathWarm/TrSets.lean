module

public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive

/-!
# The set seminorms of Proposition 17

The cutoff mass `ρ`, the kernels `Γ_c`, the set seminorms of (21.2) [tr:sets], the caps (21.5)
[tr:caps], the inputs (21.4) [tr:inputs] and the integrated drift of §21, with their algebra.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- `ρ(h) = min{1, max{𝔪^{.0035}h, 𝔪^{−.003}}}` of §21.1. -/
def trRho (𝔪 h : ℝ) : ℝ := min 1 (max (𝔪 ^ (0.0035 : ℝ) * h) (𝔪 ^ (-(0.003 : ℝ))))

/-- `Γ_c(W)_{xz} = |W_{xz}|²/(K√(c_xc_z))` of §21.1. -/
def gammaC (d : RespData l) (W : Matrix (Site l) (Site l) ℂ) : Matrix (Site l) (Site l) ℂ :=
  of fun x z => ((‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) : ℝ) : ℂ)

/-- The squared set seminorm `𝒩_{F,S}(W)² = ‖1_FΓ_c(W)1_S‖` of §21.1. -/
def setSemiSq (d : RespData l) (F S : Finset (Site l)) (W : Matrix (Site l) (Site l) ℂ) : ℝ :=
  opNorm (restr F * gammaC d W * restr S)

/-- (21.2) [tr:sets] at one state with constant `C₁`:
`𝒩_S(N_ω)² ≤ C₁ω^{−.08}ρ(c(S))^{.14}` for every set `S` and width `ω ≥ 1`. -/
def TrSets (d : RespData l) (𝔪 C₁ : ℝ) : Prop :=
  ∀ (S : Finset (Site l)) (w : ℝ), 1 ≤ w →
    setSemiSq d S S (passiveN d.C w) ≤
      C₁ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)

/-- The state hypotheses of Proposition 17 [tr:rank] on one incident copy at the common `K, β`
("at each reached successful incoming state", §21.1): a positive solution `C = (L − i)⁻¹` with
`L` real symmetric and `ν = diag G` (§15.1); the cell geometry of §15.1 with constant `C_c`;
(21.2) [tr:sets] with constant `C₁`; the consequences (21.4) [tr:inputs] of (20.2) [tw:bounds]:
`|y − 1| ≤ 𝔟^{−ϑ}`, `ε = J/K ≤ 𝔪^{−.069}`, `p_{ω,x} ≤ C_P`, `‖N_ω‖_mix ≤ 𝔪^{.461}` and
`‖𝒫f‖_{L²(c)} ≤ C_P‖f‖_{L¹(c)} + ‖f‖_{L²(c)}/8`; the analytic inverse bound
`‖(I − Q)⁻¹‖ ≤ C_I`; and (13.9) [cl:basic] with constant `C_b`:
`sup_x Σ_j|u(j)_x|² ≤ C_bε`, `‖g‖_∞, ‖B‖ ≤ C_b√ε`, `‖v‖_∞ ≤ C_b(1 + log 𝔪)√ε`. -/
def TrCopy {κc : Type} (d : RespData l) (cell : Site l → κc) (𝔪 𝔟 K β C₁ CP CI Cb Cc ϑ : ℝ) :
    Prop :=
  let ε := d.J 0 / K
  d.m = K ∧ d.β = β ∧
  d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
  (realL d).IsSymm ∧ (∀ x, d.ν x = d.G x x) ∧ CellGeom d cell Cc ∧ TrSets d 𝔪 C₁ ∧
  (∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) ∧ ε ≤ 𝔪 ^ (-(0.069 : ℝ)) ∧
  (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (K * d.mass x) ≤ CP) ∧
  (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (𝔪 ^ (0.461 : ℝ))) ∧
  (∀ f : Site l → ℝ,
    fieldNorm 2 d.mass (pKer d *ᵥ f) ≤ CP * fieldNorm 1 d.mass f + fieldNorm 2 d.mass f / 8) ∧
  IsUnit (1 - analyticQ d.G d.β).det ∧ OpNormLe (1 - analyticQ d.G d.β)⁻¹ CI ∧
  (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ Cb * ε) ∧ (∀ x, ‖d.gd x‖ ≤ Cb * Real.sqrt ε) ∧
  OpNormLe d.B (Cb * Real.sqrt ε) ∧ ∀ x, ‖d.v x‖ ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ε

/-- (21.5) [tr:caps] at one state with ratio `q` to the constants `H₀, H₁, H₂` and the extra
widths `v'` of the dyadic grid from `v_lo` to `1`. -/
def TrCaps (d : RespData l) (𝔪 H₀ H₁ H₂ q vlo : ℝ) : Prop :=
  ∀ S : Finset (Site l),
    let h := trRho 𝔪 (∑ x ∈ S, d.mass x)
    setSemiSq d Finset.univ S d.C ≤ q * H₀ * h ^ (0.07 : ℝ) ∧
    setSemiSq d S S d.C ≤ q * H₁ * h ^ (0.14 : ℝ) ∧
    ∀ v ∈ dyadGrid vlo 1, setSemiSq d S S (passiveC d.C (passiveWidth d.β v)) ≤
      q * H₂ * passiveWidth d.β v ^ (-(0.08 : ℝ)) * h ^ (0.14 : ℝ)

/-- The inputs of §21 at one state: a positive solution with `C⁻¹ = L − i`, `L` symmetric and
`ν = diag G`, the consequences (21.4) [tr:inputs] of (20.2) [tw:bounds], the analytic inverse
bound (13.13) [cl:inverse] and (13.9) [cl:basic]. -/
def TrInputs (d : RespData l) (𝔪 𝔟 CP CI Cb ϑ : ℝ) : Prop :=
  let ε := d.J 0 / d.m
  0 < d.m ∧ 0 < d.β ∧
  d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
  (realL d).IsSymm ∧ (∀ x, d.ν x = d.G x x) ∧
  (∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) ∧ ε ≤ 𝔪 ^ (-(0.069 : ℝ)) ∧
  (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) ∧
  (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (𝔪 ^ (0.461 : ℝ))) ∧
  (∀ f : Site l → ℝ,
    fieldNorm 2 d.mass (pKer d *ᵥ f) ≤ CP * fieldNorm 1 d.mass f + fieldNorm 2 d.mass f / 8) ∧
  IsUnit (1 - analyticQ d.G d.β).det ∧ OpNormLe (1 - analyticQ d.G d.β)⁻¹ CI ∧
  (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ Cb * ε) ∧ (∀ x, ‖d.gd x‖ ≤ Cb * Real.sqrt ε) ∧
  OpNormLe d.B (Cb * Real.sqrt ε) ∧ ∀ x, ‖d.v x‖ ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ε

/-- The integrated form of (21.8) [tr:drift] on the nodes `a ≤ i` of one stage for the extra width
`v` with the constant `C_E`: for every set `S`, `X_ω(S)` and `Y_ω(S)` at node `i` are at most the
damped initial value plus the damped sum of `𝒦_ω²` and of the errors (21.7) [tr:insert], plus
`C_E𝔪^{−.01}` for the primitive. -/
def TrDrift (D : ℕ → RespData l) (t : ℕ → ℝ) (a i : ℕ) (𝔪 CE v : ℝ) : Prop :=
  let w : ℕ → ℝ := fun r => passiveWidth (D r).β v
  let W : ℕ → Matrix (Site l) (Site l) ℂ := fun r => passiveC (D r).C (w r)
  let Kr : ℕ → Matrix (Site l) (Site l) ℂ := fun r => gammaC (D r) (W r)
  let e : ℕ → ℝ := fun r => Real.sqrt ((D r).J 0 / (D r).m)
  let V : ℕ → ℝ := fun r =>
    CE * ((1 + Real.log 𝔪) * e r + if 0 < v then w r ^ (-(1 / 2 : ℝ)) else 0)
  ∀ S : Finset (Site l),
    setSemiSq (D i) Finset.univ S (W i) ≤
      Real.exp (-(t i - t a)) * setSemiSq (D a) Finset.univ S (W a) +
        (∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
          (opNorm (Kr r * Kr r * restr S) + V r)) + CE * 𝔪 ^ (-(0.01 : ℝ)) ∧
    setSemiSq (D i) S S (W i) ≤
      Real.exp (-(t i - t a)) * setSemiSq (D a) S S (W a) +
        (∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
          (opNorm (restr S * (Kr r * Kr r) * restr S) + V r * setSemiSq (D r) S S (W r) +
            CE * e r)) + CE * 𝔪 ^ (-(0.01 : ℝ))

/-- The lower end of the grid of extra widths of §21.1, just below `β_{s_w}`. -/
def trVlo (𝔪 Y : ℝ) : ℝ := Y ^ 2 * remVar (1 / 𝔪) (60 * Real.log 𝔪) / 2

/-- `ρ` of §21.1 is monotone in the mass. -/
theorem trRho_mono {𝔪 h h' : ℝ} (h𝔪 : 0 ≤ 𝔪) (hh : h ≤ h') : trRho 𝔪 h ≤ trRho 𝔪 h' := by
  unfold trRho; gcongr

/-- `ρ(qh) ≤ qρ(h)` for `q ≥ 1` (§21.3, before (21.9) [tr:ratios]). -/
theorem trRho_mul_le {𝔪 h q : ℝ} (h𝔪 : 0 < 𝔪) (hq : 1 ≤ q) :
    trRho 𝔪 (q * h) ≤ q * trRho 𝔪 h := by
  have hf : 0 < 𝔪 ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos h𝔪 _
  unfold trRho
  rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ q), mul_max_of_nonneg _ _ (by linarith)]
  refine min_le_min (by linarith) (max_le_max (le_of_eq (by ring)) ?_)
  nlinarith

/-- The floor `𝔪^{−.003} ≤ ρ ≤ 1` of §21.1. -/
theorem trRho_floor {𝔪 h : ℝ} (h𝔪 : 1 ≤ 𝔪) : 𝔪 ^ (-(0.003 : ℝ)) ≤ trRho 𝔪 h ∧ trRho 𝔪 h ≤ 1 := by
  exact ⟨le_min (Real.rpow_le_one_of_one_le_of_nonpos h𝔪 (by norm_num)) (le_max_right _ _),
    min_le_left _ _⟩

/-! ### The set seminorm as a supremum -/

/-- The Hilbert operator norm is nonnegative. -/
private theorem trSets_op_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

/-- Cauchy–Schwarz for real sums over the sites. -/
private theorem trSets_cs (f g : Site l → ℝ) :
    ∑ a, f a * g a ≤ Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- An operator norm is at most `t` when the entries are dominated by a real kernel whose form on
nonnegative vectors of the unit ball is at most `t`. -/
private theorem trSets_opNorm_le {M : Matrix (Site l) (Site l) ℂ} {m : Site l → Site l → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hM : ∀ x z, ‖M x z‖ ≤ m x z)
    (h : ∀ φ ψ : Site l → ℝ, (∀ x, 0 ≤ φ x) → (∀ x, 0 ≤ ψ x) → ∑ x, φ x ^ 2 ≤ 1 →
      ∑ x, ψ x ^ 2 ≤ 1 → ∑ x, ∑ z, φ x * ψ z * m x z ≤ t) : opNorm M ≤ t := by
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, fun v => ?_⟩
  have hP0 : 0 ≤ ∑ a, ‖(M *ᵥ v) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hV0 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  set p := Real.sqrt (∑ a, ‖(M *ᵥ v) a‖ ^ 2) with hp
  set q := Real.sqrt (∑ a, ‖v a‖ ^ 2) with hq
  have hp2 : p ^ 2 = ∑ a, ‖(M *ᵥ v) a‖ ^ 2 := Real.sq_sqrt hP0
  have hq2 : q ^ 2 = ∑ a, ‖v a‖ ^ 2 := Real.sq_sqrt hV0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have key : p ≤ t * q := by
    rcases hp0.eq_or_lt with h0 | hp1
    · rw [← h0]; exact mul_nonneg ht hq0
    rcases hq0.eq_or_lt with h0 | hq1
    · exfalso
      have hv : v = 0 := by
        funext a
        have h1 : ∑ a, ‖v a‖ ^ 2 = 0 := by rw [← hq2, ← h0]; norm_num
        have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1 h1 a
          (Finset.mem_univ a)
        simpa using this
      have : p ^ 2 = 0 := by rw [hp2, hv]; simp
      nlinarith
    have h1 := h (fun x => ‖(M *ᵥ v) x‖ / p) (fun z => ‖v z‖ / q)
      (fun x => by positivity) (fun z => by positivity)
      (by simp only [div_pow]; rw [← Finset.sum_div, ← hp2, div_self (by positivity)])
      (by simp only [div_pow]; rw [← Finset.sum_div, ← hq2, div_self (by positivity)])
    have h2 : p ^ 2 ≤ p * q * ∑ x, ∑ z, ‖(M *ᵥ v) x‖ / p * (‖v z‖ / q) * m x z := by
      rw [hp2, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 : ‖(M *ᵥ v) x‖ ≤ ∑ z, m x z * ‖v z‖ := by
        rw [mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x z) (norm_nonneg _)
      rw [sq]
      refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      field_simp
    have h4 : p ^ 2 ≤ p * q * t := h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    nlinarith
  calc ∑ a, ‖(M *ᵥ v) a‖ ^ 2 = p ^ 2 := hp2.symm
    _ ≤ (t * q) ^ 2 := pow_le_pow_left₀ hp0 key 2
    _ = t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by rw [mul_pow, hq2]

/-- The entries of `1_FΓ_c(W)1_S`. -/
private theorem trSets_entry (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    (restr F * gammaC d W * restr S) x z =
      (((if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) : ℝ) : ℂ) := by
  rw [restr, restr, mul_diagonal, diagonal_mul, gammaC, of_apply]
  split_ifs <;> simp

/-- `𝒩² ≥ 0`. -/
private theorem trSets_nonneg (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) : 0 ≤ setSemiSq d F S W :=
  trSets_op_nonneg _

/-- Upper bound of `𝒩_{F,S}(W)²` by the form on nonnegative vectors of the unit ball supported on
`F` and `S`. -/
private theorem trSets_le (d : RespData l) (hm : 0 < d.m) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ φ ψ : Site l → ℝ, (∀ x, 0 ≤ φ x) → (∀ x, 0 ≤ ψ x) → (∀ x, x ∉ F → φ x = 0) →
      (∀ x, x ∉ S → ψ x = 0) → ∑ x, φ x ^ 2 ≤ 1 → ∑ x, ψ x ^ 2 ≤ 1 →
      ∑ x, ∑ z, φ x * ψ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ≤ t) :
    setSemiSq d F S W ≤ t := by
  refine trSets_opNorm_le (m := fun x z => (if x ∈ F then 1 else 0) *
    (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) * (if z ∈ S then 1 else 0)) ht
    (fun x z => le_of_eq ?_) fun φ ψ hφ hψ hφ1 hψ1 => ?_
  · rw [trSets_entry, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) := by positivity
    split_ifs <;> simp [this]
  · have hsq : ∀ (T : Finset (Site l)) (f : Site l → ℝ), ∑ x, f x ^ 2 ≤ 1 →
        ∑ x, (if x ∈ T then f x else 0) ^ 2 ≤ 1 := fun T f hf => by
      refine (Finset.sum_le_sum fun x _ => ?_).trans hf
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (f x)
    have h1 := h (fun x => if x ∈ F then φ x else 0) (fun z => if z ∈ S then ψ z else 0)
      (fun x => by split_ifs; exacts [hφ x, le_rfl])
      (fun x => by split_ifs; exacts [hψ x, le_rfl])
      (fun x hx => by simp [hx]) (fun x hx => by simp [hx]) (hsq F φ hφ1) (hsq S ψ hψ1)
    refine (le_of_eq ?_).trans h1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring

/-- Lower bound of `𝒩_{F,S}(W)²` by the form on real vectors supported on `F` and `S`. -/
private theorem trSets_ge (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (φ ψ : Site l → ℝ) (hφ : ∀ x, x ∉ F → φ x = 0)
    (hψ : ∀ x, x ∉ S → ψ x = 0) :
    ∑ x, ∑ z, φ x * ψ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ≤
      setSemiSq d F S W * (Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ x, ψ x ^ 2)) := by
  set r : Site l → ℝ := fun x => ∑ z, (if x ∈ F then 1 else 0) *
    (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) * (if z ∈ S then 1 else 0) * ψ z
    with hr
  have hN := trSets_nonneg d F S W
  have h1 := opNormLe_opNorm (restr F * gammaC d W * restr S) (fun z => (ψ z : ℂ))
  have e1 : ∀ x, ((restr F * gammaC d W * restr S) *ᵥ fun z => (ψ z : ℂ)) x = ((r x : ℝ) : ℂ) :=
    fun x => by
      rw [mulVec, dotProduct, hr, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [trSets_entry, ← Complex.ofReal_mul]
  simp only [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 : ∑ x, ∑ z, φ x * ψ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) =
      ∑ x, φ x * r x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hx : x ∈ F <;> by_cases hz : z ∈ S <;> simp [hx, hz, hφ, hψ]
    ring
  rw [h2]
  refine (trSets_cs φ r).trans ?_
  have h3 : Real.sqrt (∑ x, r x ^ 2) ≤ setSemiSq d F S W * Real.sqrt (∑ x, ψ x ^ 2) := by
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (trSets_op_nonneg _)]
    rfl
  calc _ ≤ Real.sqrt (∑ x, φ x ^ 2) * (setSemiSq d F S W * Real.sqrt (∑ x, ψ x ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The lower bound on the unit ball. -/
private theorem trSets_ge_one (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (φ ψ : Site l → ℝ) (hφ : ∀ x, x ∉ F → φ x = 0)
    (hψ : ∀ x, x ∉ S → ψ x = 0) (hφ1 : ∑ x, φ x ^ 2 ≤ 1) (hψ1 : ∑ x, ψ x ^ 2 ≤ 1) :
    ∑ x, ∑ z, φ x * ψ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ≤
      setSemiSq d F S W := by
  refine (trSets_ge d F S W φ ψ hφ hψ).trans (mul_le_of_le_one_right (trSets_nonneg d F S W) ?_)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hφ1)).trans
    (Real.sqrt_le_one.2 hψ1)

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem trSets_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-! ### Hilbert–Schmidt sums -/

/-- The Hilbert–Schmidt sum is invariant under the adjoint. -/
private theorem trSets_hs_conj (M : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖Mᴴ x z‖ ^ 2 = ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [conjTranspose_apply, norm_star]

/-- `‖M‖²_HS = tr(MM*)`. -/
private theorem trSets_hs_trace (M : Matrix (Site l) (Site l) ℂ) :
    ((∑ x, ∑ z, ‖M x z‖ ^ 2 : ℝ) : ℂ) = (M * Mᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.star_def, Complex.mul_conj']

/-- `‖TN‖_HS ≤ ‖T‖‖N‖_HS`. -/
private theorem trSets_hs_mul {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hT : OpNormLe T t)
    (N : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(T * N) x z‖ ^ 2 ≤ t ^ 2 * ∑ x, ∑ z, ‖N x z‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z => ‖N x z‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => hT fun x => N x z

/-- `‖TNT*‖²_HS ≤ ‖T‖⁴‖N‖²_HS`. -/
private theorem trSets_hs_conj_mul {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hT : OpNormLe T t)
    (N : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(T * N * Tᴴ) x z‖ ^ 2 ≤ t ^ 2 * (t ^ 2 * ∑ x, ∑ z, ‖N x z‖ ^ 2) := by
  have e : T * N * Tᴴ = (T * (T * N)ᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, trSets_hs_conj]
  refine (trSets_hs_mul hT _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [trSets_hs_conj]
  exact trSets_hs_mul hT N

/-- `|tr(PR)| ≤ ‖P‖_HS‖R‖_HS`. -/
private theorem trSets_trace_cs (P R : Matrix (Site l) (Site l) ℂ) :
    ‖(P * R).trace‖ ≤ Real.sqrt (∑ x, ∑ z, ‖P x z‖ ^ 2) * Real.sqrt (∑ x, ∑ z, ‖R x z‖ ^ 2) := by
  have e : (P * R).trace = ∑ p : Site l × Site l, P p.1 p.2 * R p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [e, Finset.sum_comm (f := fun x z => ‖R x z‖ ^ 2), ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun x z => ‖R z x‖ ^ 2)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `‖U*U‖_HS = ‖UU*‖_HS`. -/
private theorem trSets_hs_gram (U : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(Uᴴ * U) x z‖ ^ 2 = ∑ x, ∑ z, ‖(U * Uᴴ) x z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [trSets_hs_trace, trSets_hs_trace]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `‖UTV‖²_HS ≤ t²‖UU*‖_HS‖V*V‖_HS` for `‖T‖ ≤ t`. -/
private theorem trSets_hs_sand {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hT : OpNormLe T t)
    (U V : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(U * T * V) x z‖ ^ 2 ≤
      t ^ 2 * (Real.sqrt (∑ x, ∑ z, ‖(U * Uᴴ) x z‖ ^ 2) *
        Real.sqrt (∑ x, ∑ z, ‖(Vᴴ * V) x z‖ ^ 2)) := by
  have e : ((∑ x, ∑ z, ‖(U * T * V) x z‖ ^ 2 : ℝ) : ℂ) =
      ((Uᴴ * U) * (T * (V * Vᴴ) * Tᴴ)).trace := by
    rw [trSets_hs_trace]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Uᴴ]
    simp only [Matrix.mul_assoc]
  have h0 : 0 ≤ ∑ x, ∑ z, ‖(U * T * V) x z‖ ^ 2 := by positivity
  have h1 : ∑ x, ∑ z, ‖(U * T * V) x z‖ ^ 2 = ‖((Uᴴ * U) * (T * (V * Vᴴ) * Tᴴ)).trace‖ := by
    rw [← e, Complex.norm_real, Real.norm_of_nonneg h0]
  rw [h1]
  refine (trSets_trace_cs _ _).trans ?_
  rw [trSets_hs_gram U, trSets_hs_gram V]
  have h2 : Real.sqrt (∑ x, ∑ z, ‖(T * (V * Vᴴ) * Tᴴ) x z‖ ^ 2) ≤
      t ^ 2 * Real.sqrt (∑ x, ∑ z, ‖(V * Vᴴ) x z‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (trSets_hs_conj_mul hT _)).trans (le_of_eq ?_)
    rw [← mul_assoc, Real.sqrt_mul (by positivity), ← sq, Real.sqrt_sq (sq_nonneg _)]
  calc _ ≤ Real.sqrt (∑ x, ∑ z, ‖(U * Uᴴ) x z‖ ^ 2) *
        (t ^ 2 * Real.sqrt (∑ x, ∑ z, ‖(V * Vᴴ) x z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The form of `Γ_c(W)` at `φ, ψ ≥ 0` as the Hilbert–Schmidt sum
`K⁻¹‖[√f]W[√g]‖²_HS`, `f = φ/√c`, `g = ψ/√c`. -/
private theorem trSets_form (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (φ ψ : Site l → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hψ : ∀ x, 0 ≤ ψ x) :
    ∑ x, ∑ z, φ x * ψ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) =
      d.m⁻¹ * ∑ x, ∑ z, ‖(diagonal (fun x => ((Real.sqrt (φ x / Real.sqrt (d.mass x)) : ℝ) : ℂ)) *
        W * diagonal (fun x => ((Real.sqrt (ψ x / Real.sqrt (d.mass x)) : ℝ) : ℂ))) x z‖ ^ 2 := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have hx := Real.sqrt_pos.2 (hc x)
  have hz := Real.sqrt_pos.2 (hc z)
  rw [mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (hφ x) hx.le), Real.sq_sqrt (div_nonneg (hψ z) hz.le),
    Real.sqrt_mul (hc x).le]
  field_simp

omit [NeZero l] in
/-- A real diagonal matrix is Hermitian. -/
private theorem trSets_diag_herm (u : Site l → ℝ) :
    (diagonal (fun x => ((u x : ℝ) : ℂ)))ᴴ = diagonal (fun x => ((u x : ℝ) : ℂ)) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- (21.3) [tr:sand] with `D^{1/2} = X`: `𝒩_{F,S}(XTX)² ≤ ‖T‖² 𝒩_F(X²) 𝒩_S(X²)`. -/
theorem tr_sand (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (F S : Finset (Site l)) (X T : Matrix (Site l) (Site l) ℂ) (hX : X.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) (hT : OpNormLe T t) :
    setSemiSq d F S (X * T * X) ≤
      t ^ 2 * (Real.sqrt (setSemiSq d F F (X * X)) * Real.sqrt (setSemiSq d S S (X * X))) := by
  have hc := trSets_mass d hm hβ hy
  have hF := trSets_nonneg d F F (X * X)
  have hS := trSets_nonneg d S S (X * X)
  refine trSets_le d hm F S _ (by positivity) fun φ ψ hφ hψ hφF hψS hφ1 hψ1 => ?_
  -- `‖[√f]X²[√f]‖²_HS ≤ K𝒩(X²)²`
  have hsq : ∀ (T : Finset (Site l)) (f : Site l → ℝ), (∀ x, 0 ≤ f x) → (∀ x, x ∉ T → f x = 0) →
      ∑ x, f x ^ 2 ≤ 1 →
      ∑ x, ∑ z, ‖(diagonal (fun x => ((Real.sqrt (f x / Real.sqrt (d.mass x)) : ℝ) : ℂ)) *
        (X * X) * diagonal (fun x => ((Real.sqrt (f x / Real.sqrt (d.mass x)) : ℝ) : ℂ))) x z‖ ^ 2
        ≤ d.m * setSemiSq d T T (X * X) := fun T f hf hfT hf1 => by
    have h := trSets_ge_one d T T (X * X) f f hfT hfT hf1 hf1
    rw [trSets_form d hm hc _ f f hf hf] at h
    exact (inv_mul_le_iff₀ hm).1 h
  have h1 := hsq F φ hφ hφF hφ1
  have h2 := hsq S ψ hψ hψS hψ1
  rw [trSets_form d hm hc _ φ ψ hφ hψ]
  set Dφ := diagonal (fun x => ((Real.sqrt (φ x / Real.sqrt (d.mass x)) : ℝ) : ℂ)) with hDφ
  set Dψ := diagonal (fun x => ((Real.sqrt (ψ x / Real.sqrt (d.mass x)) : ℝ) : ℂ)) with hDψ
  have hφh : Dφᴴ = Dφ := trSets_diag_herm _
  have hψh : Dψᴴ = Dψ := trSets_diag_herm _
  have h3 := trSets_hs_sand hT (Dφ * X) (X * Dψ)
  have e1 : (Dφ * X) * (Dφ * X)ᴴ = Dφ * (X * X) * Dφ := by
    rw [conjTranspose_mul, hφh, hX.eq]
    simp only [Matrix.mul_assoc]
  have e2 : (X * Dψ)ᴴ * (X * Dψ) = Dψ * (X * X) * Dψ := by
    rw [conjTranspose_mul, hψh, hX.eq]
    simp only [Matrix.mul_assoc]
  have e3 : Dφ * X * T * (X * Dψ) = Dφ * (X * T * X) * Dψ := by
    simp only [Matrix.mul_assoc]
  rw [e1, e2, e3] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (sq_nonneg t))
  refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hm.le)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hm.le, Real.sqrt_mul hm.le]
  have hs := Real.mul_self_sqrt hm.le
  calc _ = d.m⁻¹ * (Real.sqrt d.m * Real.sqrt d.m) * (t ^ 2 *
        (Real.sqrt (setSemiSq d F F (X * X)) * Real.sqrt (setSemiSq d S S (X * X)))) := by ring
    _ = _ := by rw [hs, inv_mul_cancel₀ hm.ne', one_mul]


open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- `Re tr(PQ) ≥ 0` for positive semidefinite `P, Q`. -/
private theorem trSets_trace_nonneg {P Q : Matrix (Site l) (Site l) ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.le_def.1 (hQ.mul_mul_conjTranspose_same B).trace_nonneg).1

open scoped ComplexOrder in
/-- `‖P‖_HS ≤ ‖Q‖_HS` for `0 ⪯ P ⪯ Q`. -/
private theorem trSets_hs_mono {P Q : Matrix (Site l) (Site l) ℂ} (hP : P.PosSemidef)
    (hPQ : (Q - P).PosSemidef) : ∑ x, ∑ z, ‖P x z‖ ^ 2 ≤ ∑ x, ∑ z, ‖Q x z‖ ^ 2 := by
  have hQ : Q.PosSemidef := by simpa using hPQ.add hP
  have e : ∀ {M : Matrix (Site l) (Site l) ℂ}, M.PosSemidef →
      ∑ x, ∑ z, ‖M x z‖ ^ 2 = (M * M).trace.re := fun {M} hM => by
    have h := trSets_hs_trace M
    rw [hM.isHermitian.eq] at h
    rw [← h, Complex.ofReal_re]
  have h1 := trSets_trace_nonneg hQ hPQ
  have h2 := trSets_trace_nonneg hPQ hP
  rw [e hP, e hQ]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h1 h2
  linarith

/-- For a symmetric nonnegative kernel the form at nonnegative `φ, ψ` of the unit ball is
controlled by its diagonal values. -/
private theorem trSets_polar (m : Site l → Site l → ℝ) (hm0 : ∀ x z, 0 ≤ m x z)
    (hsym : ∀ x z, m x z = m z x) (S : Finset (Site l)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ f : Site l → ℝ, (∀ x, 0 ≤ f x) → (∀ x, x ∉ S → f x = 0) →
      ∑ x, ∑ z, f x * f z * m x z ≤ t * ∑ x, f x ^ 2)
    (φ ψ : Site l → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (hφS : ∀ x, x ∉ S → φ x = 0)
    (hψS : ∀ x, x ∉ S → ψ x = 0) (hφ1 : ∑ x, φ x ^ 2 ≤ 1) (hψ1 : ∑ x, ψ x ^ 2 ≤ 1) :
    ∑ x, ∑ z, φ x * ψ z * m x z ≤ t := by
  have h1 := h (fun x => φ x + ψ x) (fun x => add_nonneg (hφ x) (hψ x))
    (fun x hx => by simp [hφS x hx, hψS x hx])
  have h2 := h (fun x => |φ x - ψ x|) (fun x => abs_nonneg _)
    (fun x hx => by simp [hφS x hx, hψS x hx])
  have h3 : -∑ x, ∑ z, (φ x - ψ x) * (φ z - ψ z) * m x z ≤
      ∑ x, ∑ z, |φ x - ψ x| * |φ z - ψ z| * m x z := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    rw [← abs_mul, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (hm0 x z)
  have h4 : ∑ x, ∑ z, φ x * ψ z * m x z = ∑ x, ∑ z, ψ x * φ z * m x z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym z x]
    ring
  have h5 : (∑ x, ∑ z, (φ x + ψ x) * (φ z + ψ z) * m x z) -
      (∑ x, ∑ z, (φ x - ψ x) * (φ z - ψ z) * m x z) =
      (2 * ∑ x, ∑ z, φ x * ψ z * m x z) + 2 * ∑ x, ∑ z, ψ x * φ z * m x z := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h6 : (∑ x, (φ x + ψ x) ^ 2) + (∑ x, |φ x - ψ x| ^ 2) =
      (2 * ∑ x, φ x ^ 2) + 2 * ∑ x, ψ x ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, sq_abs]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h7 : t * ((∑ x, (φ x + ψ x) ^ 2) + ∑ x, |φ x - ψ x| ^ 2) ≤ t * 4 :=
    mul_le_mul_of_nonneg_left (by rw [h6]; linarith) ht
  rw [mul_add] at h7
  linarith

open scoped ComplexOrder in
/-- `𝒩_S` is monotone in positive order on positive matrices (§21.1). -/
theorem setSemiSq_mono_pos (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (S : Finset (Site l)) {A B : Matrix (Site l) (Site l) ℂ} (hA : A.PosSemidef)
    (hAB : (B - A).PosSemidef) : setSemiSq d S S A ≤ setSemiSq d S S B := by
  have hc := trSets_mass d hm hβ hy
  refine trSets_le d hm S S A (trSets_nonneg d S S B) fun φ ψ hφ hψ hφS hψS hφ1 hψ1 => ?_
  refine trSets_polar (fun x z => ‖A x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)))
    (fun x z => by positivity) (fun x z => ?_) S (trSets_nonneg d S S B) (fun f hf hfS => ?_)
    φ ψ hφ hψ hφS hψS hφ1 hψ1
  · rw [← hA.isHermitian.apply x z, norm_star, mul_comm (d.mass x)]
  · have h1 := trSets_ge d S S B f f hfS hfS
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)] at h1
    refine le_trans ?_ h1
    rw [trSets_form d hm hc A f f hf hf, trSets_form d hm hc B f f hf hf]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm.le)
    set D := diagonal (fun x => ((Real.sqrt (f x / Real.sqrt (d.mass x)) : ℝ) : ℂ)) with hD
    have hDh : Dᴴ = D := trSets_diag_herm _
    have hcon : ∀ {M : Matrix (Site l) (Site l) ℂ}, M.PosSemidef → (D * M * D).PosSemidef :=
      fun {M} hM => by
        have := hM.mul_mul_conjTranspose_same D
        rwa [hDh] at this
    refine trSets_hs_mono (hcon hA) ?_
    have := hcon hAB
    rwa [Matrix.mul_sub, Matrix.sub_mul] at this


/-- `𝒩_{F,S}` is monotone in the entries. -/
theorem setSemiSq_mono_entry (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (F S : Finset (Site l)) {A B : Matrix (Site l) (Site l) ℂ}
    (hAB : ∀ x z, ‖A x z‖ ≤ ‖B x z‖) : setSemiSq d F S A ≤ setSemiSq d F S B := by
  refine trSets_le d hm F S A (trSets_nonneg d F S B) fun φ ψ hφ hψ hφF hψS hφ1 hψ1 => ?_
  refine le_trans ?_ (trSets_ge_one d F S B φ ψ hφF hψS hφ1 hψ1)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hφ x) (hψ z))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hAB x z) 2) (by positivity)


/-- Minkowski's inequality for a weighted sum of squares. -/
private theorem trSets_minkowski {ι : Type*} [Fintype ι] (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, p i * (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i, p i * a i ^ 2) + Real.sqrt (∑ i, p i * b i ^ 2)) ^ 2 := by
  have ha : 0 ≤ ∑ i, p i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hb : 0 ≤ ∑ i, p i * b i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h1 : ∑ i, p i * (a i * b i) ≤
      Real.sqrt (∑ i, p i * a i ^ 2) * Real.sqrt (∑ i, p i * b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i) * a i)
      (fun i => Real.sqrt (p i) * b i)
    simp only [mul_pow, Real.sq_sqrt (hp _)] at h
    refine (le_of_eq ?_).trans h
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(a i * b i)) * Real.mul_self_sqrt (hp i)
  have h2 : ∑ i, p i * (a i + b i) ^ 2 =
      (∑ i, p i * a i ^ 2) + (2 * ∑ i, p i * (a i * b i)) + ∑ i, p i * b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- The triangle inequality for `𝒩_{F,S}` (§21.1). -/
theorem setSemiSq_add (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (F S : Finset (Site l)) (A B : Matrix (Site l) (Site l) ℂ) :
    Real.sqrt (setSemiSq d F S (A + B)) ≤
      Real.sqrt (setSemiSq d F S A) + Real.sqrt (setSemiSq d F S B) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine trSets_le d hm F S _ (sq_nonneg _) fun φ ψ hφ hψ hφF hψS hφ1 hψ1 => ?_
  have hA := trSets_ge_one d F S A φ ψ hφF hψS hφ1 hψ1
  have hB := trSets_ge_one d F S B φ ψ hφF hψS hφ1 hψ1
  set p : Site l × Site l → ℝ := fun i =>
    φ i.1 * ψ i.2 / (d.m * Real.sqrt (d.mass i.1 * d.mass i.2)) with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i =>
    div_nonneg (mul_nonneg (hφ _) (hψ _)) (by positivity)
  have e : ∀ W : Matrix (Site l) (Site l) ℂ,
      ∑ x, ∑ z, φ x * ψ z * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) =
        ∑ i, p i * ‖W i.1 i.2‖ ^ 2 := fun W => by
    refine Eq.trans ?_ (Fintype.sum_prod_type fun i : Site l × Site l =>
      p i * ‖W i.1 i.2‖ ^ 2).symm
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e] at hA hB ⊢
  calc _ ≤ ∑ i, p i * (‖A i.1 i.2‖ + ‖B i.1 i.2‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (hp0 i)
    _ ≤ _ := trSets_minkowski p _ _ hp0
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)) 2



/-- The caps are monotone in the ratio. -/
theorem TrCaps.mono {d : RespData l} {𝔪 H₀ H₁ H₂ q q' vlo : ℝ} (h𝔪 : 1 ≤ 𝔪) (hH₀ : 0 ≤ H₀)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hβ : 0 < d.β) (hvlo : 0 < vlo) (hq : q ≤ q')
    (h : TrCaps d 𝔪 H₀ H₁ H₂ q vlo) : TrCaps d 𝔪 H₀ H₁ H₂ q' vlo := by
  intro S
  obtain ⟨h1, h2, h3⟩ := h S
  have hr : 0 ≤ trRho 𝔪 (∑ x ∈ S, d.mass x) :=
    (Real.rpow_nonneg (by linarith) _).trans (trRho_floor h𝔪).1
  refine ⟨h1.trans (by gcongr), h2.trans (by gcongr), fun v hv => (h3 v hv).trans ?_⟩
  have hv0 : 0 < v := by obtain ⟨-, -, hv1, -⟩ := hv; linarith
  have hw : 0 ≤ passiveWidth d.β v := by unfold passiveWidth; positivity
  gcongr

/-! ### The rows of the inputs at a positive solution -/

/-- `C⁻¹ = L − i` with `L` real symmetric at a positive solution. -/
private theorem trSets_root (d : RespData l) (hd : RootState d)
    (hsym : d.Cᵀ = d.C) (hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ)) :
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
      (realL d).IsSymm := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hdet : IsUnit d.C.det := by
    have hGd : IsUnit d.G.det := by
      rw [hG]
      exact isUnit_nonsing_inv_det _ hν.1
    have hR : d.C = diagonal (fun a => ((d.β * Real.sqrt (d.y a) : ℝ) : ℂ)) * d.G *
        diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
      push_cast
      ring
    rw [hR, det_mul, det_mul, det_diagonal, det_diagonal]
    refine ((IsUnit.mk0 _ ?_).mul hGd).mul (IsUnit.mk0 _ ?_)
    · exact Finset.prod_ne_zero_iff.2 fun a _ =>
        Complex.ofReal_ne_zero.mpr (mul_pos hβ (Real.sqrt_pos.mpr (hy a))).ne'
    · exact Finset.prod_ne_zero_iff.2 fun a _ =>
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy a)).ne'
  have hXs : ∀ a b, d.C⁻¹ b a = d.C⁻¹ a b := fun a b => by
    have h : (d.C⁻¹)ᵀ = d.C⁻¹ := by rw [transpose_nonsing_inv, hsym]
    exact congrFun (congrFun h a) b
  have hXC : d.C⁻¹ * d.C = 1 := nonsing_inv_mul _ hdet
  have h1 : (d.C⁻¹)ᴴ - d.C⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have hCX : d.Cᴴ * (d.C⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hXC, conjTranspose_one]
    have e := congrArg (fun M => d.C⁻¹ * M * (d.C⁻¹)ᴴ) hskew
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc d.C⁻¹ d.C, hXC, Matrix.one_mul, Matrix.mul_assoc d.C⁻¹ d.Cᴴ] at e
    rw [hCX, Matrix.mul_one] at e
    simpa only [Matrix.mul_assoc, hCX, Matrix.mul_one, Matrix.one_mul] using e
  refine ⟨?_, ?_⟩
  · ext a b
    have e := congrArg Complex.im (congrFun (congrFun h1 a) b)
    rw [Matrix.sub_apply, conjTranspose_apply, hXs a b, Matrix.smul_apply] at e
    have hre : ((realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) a b =
        (((d.C⁻¹ a b).re : ℝ) : ℂ) - Complex.I * (1 : Matrix (Site l) (Site l) ℂ) a b := by
      simp [realL]
    rw [hre]
    by_cases hab : a = b
    · subst hab
      simp at e
      apply Complex.ext <;> simp
      linarith
    · simp [hab] at e
      apply Complex.ext <;> simp [hab]
      linarith
  · ext a b
    simp only [transpose_apply, realL, of_apply, hXs a b]

/-- `Σ_j|u(j)_x|² ≤ 2J₀/K` at a positive solution, for `‖(1 − Q)⁻¹‖ ≤ 4/3`. -/
private theorem trSets_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hsym : d.Cᵀ = d.C) (hdet : IsUnit (1 - d.Qd).det)
    (hdet' : IsUnit (1 - analyticQ d.G d.β).det)
    (hinv : OpNormLe (1 - analyticQ d.G d.β)⁻¹ (4 / 3)) (x : Site l) :
    ∑ j, ‖d.u j x‖ ^ 2 ≤ 2 * (d.J 0 / d.m) := by
  have hc := trSets_mass d hm hβ hy
  have hh : 0 < d.h := div_pos hβ hm
  have hyC : ∀ a, ((d.y a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hy a).ne'
  have hGsym : ∀ a b, d.G b a = d.G a b := fun a b => by
    have h := congrFun (congrFun hsym a) b
    simp only [transpose_apply, RespData.C, of_apply] at h
    have h1 : (Real.sqrt (d.y a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
    have h2 : (Real.sqrt (d.y b) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy b)).ne'
    have h3 : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    have h4 : ((d.β : ℂ) * Real.sqrt (d.y a) * Real.sqrt (d.y b)) * d.G b a =
        ((d.β : ℂ) * Real.sqrt (d.y a) * Real.sqrt (d.y b)) * d.G a b := by
      linear_combination h
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h3 h1) h2) h4
  set Q := analyticQ d.G d.β with hQ
  set R := (1 - Q)⁻¹ with hR
  have hQs : Qᵀ = Q := by
    ext a b
    simp only [transpose_apply, hQ, analyticQ, of_apply, hGsym a b]
  have hRs : Rᵀ = R := by
    rw [hR, transpose_nonsing_inv, transpose_sub, transpose_one, hQs]
  have hRl : (1 - Q) * R = 1 := mul_nonsing_inv _ hdet'
  have hRr : R * (1 - Q) = 1 := nonsing_inv_mul _ hdet'
  have hcomm : R * Q = Q * R := by
    rw [Matrix.sub_mul, Matrix.one_mul] at hRl
    rw [Matrix.mul_sub, Matrix.mul_one] at hRr
    have h := hRr.trans hRl.symm
    exact sub_right_injective h
  -- `𝒮𝒬 = diag(1/y) (1 − Q)⁻¹Q diag(y)`
  set Dy : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.y a : ℝ) : ℂ) with hDy
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.y a : ℝ) : ℂ)⁻¹ with hDi
  have hyi : Dy * Di = 1 := by
    rw [hDy, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hyC a)
  have hQd : d.Qd = Di * Q * Dy := by
    ext a b
    rw [hDi, hDy, mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, hQ, analyticQ, of_apply]
    push_cast
    ring
  have hSQ : d.S * d.Qd = Di * (R * Q) * Dy := by
    have h1 : (1 - d.Qd) * (Di * (R * Q) * Dy) = d.Qd := by
      calc (1 - d.Qd) * (Di * (R * Q) * Dy) =
          Di * (R * Q) * Dy - Di * (Q * (Dy * Di) * (R * Q)) * Dy := by
            rw [hQd, Matrix.sub_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = Di * ((1 - Q) * R * Q) * Dy := by
            rw [hyi, Matrix.mul_one, ← Matrix.sub_mul, ← Matrix.mul_sub]
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = d.Qd := by rw [hRl, Matrix.one_mul, hQd]
    calc d.S * d.Qd = d.S * ((1 - d.Qd) * (Di * (R * Q) * Dy)) := by rw [h1]
      _ = _ := by rw [← Matrix.mul_assoc, RespData.S, nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hent : ∀ j, d.u j x = -(((d.y x : ℝ) : ℂ)⁻¹ * (R *ᵥ fun t => Q t x) j *
      ((d.y j : ℝ) : ℂ) * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ)) := fun j => by
    have h1 : (R * Q) x j = (R *ᵥ fun t => Q t x) j := by
      have h2 : (R * Q) x j = (R * Q) j x := by
        have h3 : (R * Q)ᵀ = R * Q := by rw [transpose_mul, hQs, hRs, hcomm]
        exact (congrFun (congrFun h3 j) x)
      rw [h2]
      rfl
    have h4 : (Di * (R * Q) * Dy) x j =
        ((d.y x : ℝ) : ℂ)⁻¹ * (R * Q) x j * ((d.y j : ℝ) : ℂ) := by
      rw [hDi, hDy, mul_diagonal, diagonal_mul]
    simp only [RespData.u, Pi.neg_apply, mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hSQ, h4, h1]
    rfl
  have hsq : ∀ j, ‖d.u j x‖ ^ 2 =
      (d.m * d.mass x)⁻¹ * ‖(R *ᵥ fun t => Q t x) j‖ ^ 2 := fun j => by
    have h0 : d.m * d.mass j = d.β * d.y j ^ 2 := by
      simp only [RespData.mass, RespData.h]; field_simp
    have h0' : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]; field_simp
    have hj := hy j
    have hx := hy x
    have h1 : 0 < d.m * d.mass j := mul_pos hm (hc j)
    rw [hent, norm_neg, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, inv_pow, sq_abs, sq_abs, sq_abs, div_pow, Real.sq_sqrt h1.le,
      h0, h0']
    field_simp
  have hJ : ∑ t, ‖Q t x‖ ^ 2 ≤ d.mass x * d.J 0 := by
    have hle : ∑ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 ≤ d.J 0 :=
      le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
        (Set.finite_range _).bddAbove x
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (hc x).le)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht := hy t
    have hx := hy x
    have h1 : ‖Q t x‖ = d.β * ‖d.G x t‖ ^ 2 := by
      simp only [hQ, analyticQ, of_apply, hGsym x t, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hβ]
    have h2 : ‖d.C x t‖ ^ 2 = d.β ^ 2 * d.y x * d.y t * ‖d.G x t‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt hx.le, Real.sq_sqrt ht.le]
      ring
    rw [h1, RespData.D, h2, mul_zero, pow_zero]
    simp only [RespData.mass, RespData.h]
    field_simp
  simp only [hsq]
  rw [← Finset.mul_sum]
  have h1 := (hinv fun t => Q t x).trans (mul_le_mul_of_nonneg_left hJ (sq_nonneg _))
  have h2 : 0 ≤ d.J 0 := by
    have := (Finset.sum_nonneg fun t _ => sq_nonneg ‖Q t x‖).trans hJ
    exact nonneg_of_mul_nonneg_right this (hc x)
  have hcx := hc x
  calc _ ≤ (d.m * d.mass x)⁻¹ * ((4 / 3) ^ 2 * (d.mass x * d.J 0)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 16 / 9 * (d.J 0 / d.m) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg h2 hm.le)

/-- `|g_z| ≤ ‖B₁‖` at a positive solution: `(CB₁C)_zz` is the form of `B₁` at the column `Ce_z`, of
squared length `Kc_z`. -/
private theorem trSets_g (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : d.Cᵀ = d.C) (hrow : ∀ a, ∑ b, d.mass b * d.D a b = 1) {s : ℝ} (hs : 0 ≤ s)
    (hB : OpNormLe d.B s) (z : Site l) : ‖d.gd z‖ ≤ s := by
  have hCsym : ∀ x z, d.C z x = d.C x z := fun x z => congrFun (congrFun hsym x) z
  have hpos : 0 < d.m * d.mass z := mul_pos hm (hc z)
  set col : Site l → ℂ := fun y => d.C y z with hcol
  have e : (d.C * d.B * d.C) z z = ∑ y, d.C z y * (d.B *ᵥ col) y := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hcol2 : ∑ y, ‖col y‖ ^ 2 = d.m * d.mass z := by
    rw [← mul_one (d.m * d.mass z), ← hrow z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := hc y
    have := hc z
    change ‖d.C y z‖ ^ 2 = _
    rw [RespData.D, hCsym z y]
    field_simp
  have h1 : ‖(d.C * d.B * d.C) z z‖ ≤ d.m * d.mass z * s := by
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (trSets_cs _ _).trans ?_
    have h2 : ∑ y, ‖d.C z y‖ ^ 2 = d.m * d.mass z := by
      rw [← hcol2]
      exact Finset.sum_congr rfl fun y _ => congrArg (fun w => ‖w‖ ^ 2) (hCsym y z)
    have h3 := hB col
    rw [hcol2] at h3
    rw [h2]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)).trans
      (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
    linear_combination s * Real.mul_self_sqrt hpos.le
  rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos]
  linarith

/-- `‖(1 − A)⁻¹‖ ≤ 4/3` for `‖A‖ ≤ 1/4`. -/
private theorem trSets_neumann {A : Matrix (Site l) (Site l) ℂ} (hA : OpNormLe A (1 / 4)) :
    IsUnit (1 - A).det ∧ OpNormLe (1 - A)⁻¹ (4 / 3) := by
  have key : ∀ v : Site l → ℂ, ∑ a, ‖v a‖ ^ 2 ≤ (4 / 3) ^ 2 * ∑ a, ‖((1 - A) *ᵥ v) a‖ ^ 2 :=
    fun v => by
      have h1 : ∑ a, ‖v a‖ ^ 2 ≤ ∑ a, 1 * (‖((1 - A) *ᵥ v) a‖ + ‖(A *ᵥ v) a‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [one_mul]
        refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_of_eq ?_) (norm_add_le _ _)) 2
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_add_cancel]
      have h2 := h1.trans (trSets_minkowski (fun _ => 1) _ _ fun _ => zero_le_one)
      simp only [one_mul] at h2
      have hV : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hU : 0 ≤ ∑ a, ‖((1 - A) *ᵥ v) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have h3 : Real.sqrt (∑ a, ‖(A *ᵥ v) a‖ ^ 2) ≤ 1 / 4 * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
        refine (Real.sqrt_le_sqrt (hA v)).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      have h4 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity)] at h4
      have h5 : Real.sqrt (∑ a, ‖v a‖ ^ 2) ≤
          4 / 3 * Real.sqrt (∑ a, ‖((1 - A) *ᵥ v) a‖ ^ 2) := by linarith
      have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      rwa [mul_pow, Real.sq_sqrt hV, Real.sq_sqrt hU] at h6
  have hdet : IsUnit (1 - A).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := key v
    rw [hv] at h1
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h1
    apply hv0
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1
      (le_antisymm h1 (Finset.sum_nonneg fun b _ => sq_nonneg _)) a (Finset.mem_univ a)
    simpa using this
  refine ⟨hdet, fun x => ?_⟩
  have h := key ((1 - A)⁻¹ *ᵥ x)
  rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h

/-- An operator bound can be raised. -/
private theorem trSets_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `𝔟^{−e} ≤ 1/N` when `N^{A/e} ≤ 𝔪 ≤ 𝔟^A`. -/
private theorem trSets_small {N A e 𝔪 𝔟 : ℝ} (hN : 0 < N) (hA : 0 < A) (he : 0 < e)
    (h𝔟 : 0 < 𝔟) (h1 : N ^ (A / e) ≤ 𝔪) (h2 : 𝔪 ≤ 𝔟 ^ A) : 𝔟 ^ (-e) ≤ 1 / N := by
  have h3 : (N ^ (1 / e)) ^ A ≤ 𝔟 ^ A := by
    rw [← Real.rpow_mul hN.le, one_div_mul_eq_div]
    exact h1.trans h2
  have h4 : N ^ (1 / e) ≤ 𝔟 := (Real.rpow_le_rpow_iff (by positivity) h𝔟.le hA).1 h3
  have h5 : N ≤ 𝔟 ^ e := by
    have := Real.rpow_le_rpow (by positivity) h4 he.le
    rwa [← Real.rpow_mul hN.le, one_div_mul_cancel he.ne', Real.rpow_one] at this
  rw [Real.rpow_neg h𝔟.le, ← one_div]
  exact one_div_le_one_div_of_le hN h5

/-- The weighted norms are nonnegative. -/
private theorem trSets_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The constant of a mixed bound is nonnegative. -/
private theorem trSets_mix_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  have h1 := (trSets_wNorm_nonneg 4 hc _).trans (h fun _ => 1)
  have h2 : 0 < wNorm (4 / 3) c fun _ : Site l => (1 : ℂ) := by
    refine Real.rpow_pos_of_pos (Finset.sum_pos (fun a _ => ?_) Finset.univ_nonempty) _
    have := Real.rpow_pos_of_pos (hc a) (1 - 4 / 3 / 2)
    simpa using this
  exact nonneg_of_mul_nonneg_left h1 h2

/-- (21.4) [tr:inputs] with the inverse bound and (13.9) [cl:basic], from (14.2) [wa:ordinary] and
(20.2) [tw:bounds] at a positive solution on a torus of side at most `𝔪^{B₀+1}`; `C_I, C_b`
depend on `C_P, B₀` only. -/
theorem tr_inputs (CP B₀ : ℝ) (hCP : 0 < CP) (hB₀ : 0 ≤ B₀) :
    ∃ CI Cb : ℝ, 0 < CI ∧ 0 < Cb ∧ ∀ Ab ϑ : ℝ, 1 ≤ Ab → 0 < ϑ → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (A B B' C : ℝ), RootState d →
    Ordinary d d₀ c₀ s m 𝔟 (Real.log 𝔪) A B CP C (𝔟 ^ (-ϑ)) →
    TwBounds d 𝔪 B' (𝔟 ^ (-ϑ)) → B ≤ B' → TrInputs d 𝔪 𝔟 CP CI Cb ϑ := by
  obtain ⟨C₀, hC₀, hbas⟩ := ord_basic
  refine ⟨4 / 3, max 4 (C₀ * (B₀ + 1)), by norm_num, lt_max_of_lt_left (by norm_num),
    fun Ab ϑ hAb hϑ => ⟨max (8 ^ (Ab / (dExp / 10000))) (2 ^ (Ab / ϑ)), ?_⟩⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 l _ hl d d₀ c₀ s m A B B' C hd hO hT hBB
  have hAb0 : 0 < Ab := by linarith
  have hdE : 0 < dExp / 10000 := by norm_num [dExp]
  have h𝔪1 : 1 ≤ 𝔪 :=
    (Real.one_le_rpow (by norm_num) (div_nonneg hAb0.le hϑ.le)).trans ((le_max_right _ _).trans h𝔪)
  have hE1 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 8 :=
    trSets_small (by norm_num) hAb0 hdE h𝔟 ((le_max_left _ _).trans h𝔪) h𝔪𝔟
  have hE2 : 𝔟 ^ (-ϑ) ≤ 1 / 2 :=
    trSets_small (by norm_num) hAb0 hϑ h𝔟 ((le_max_right _ _).trans h𝔪) h𝔪𝔟
  obtain ⟨-, -, -, hQ, -, hJB, -, -, -, hp, -, hP⟩ := hO
  obtain ⟨hy1, hε, t₁, t₂, ht12, hm1, hm2⟩ := hT
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  have hy : ∀ x, 0 < d.y x := fun x => hν.2.2 x
  have hc := trSets_mass d hm hβ hy
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    trSets_op_mono (Real.rpow_nonneg h𝔟.le _) (hE1.trans (by norm_num)) hQ
  obtain ⟨hsym, hskew, -, -, -, hrow, -, -, hdetQ, -⟩ :=
    resp_markov hH.1 hH.2 d hm hβ hν hG (q := 1 / 4) ⟨by norm_num, by norm_num⟩ hQ4
  obtain ⟨-, -, hB4⟩ := resp_drift hH.1 hH.2 (q := 1 / 4) (J := d.J 0) d hm hβ hν hG
    ⟨by norm_num, by norm_num⟩ hQ4 le_rfl
  have h4 : (2 + 1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 = 4 := by norm_num
  rw [h4] at hB4
  obtain ⟨hL1, hL2⟩ := trSets_root d hd hsym hskew
  obtain ⟨hdet, hinv⟩ := trSets_neumann hQ4
  have hsq0 : 0 ≤ Real.sqrt (d.J 0 / d.m) := Real.sqrt_nonneg _
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hCb4 : (4 : ℝ) ≤ max 4 (C₀ * (B₀ + 1)) := le_max_left _ _
  refine ⟨hm, hβ, hL1, hL2, fun x => ?_, hy1, ?_, hp, fun w hw x => ?_, fun f => ?_, hdet, hinv,
    fun x => ?_, fun x => ?_, ?_, fun x => ?_⟩
  · rw [hG]; exact hν.2.1 x
  · exact (div_le_div_of_nonneg_right (hJB.trans hBB) hm.le).trans hε
  · refine (hm2 w hw x).trans (mul_le_mul_of_nonneg_right ?_ (trSets_wNorm_nonneg _ hc _))
    linarith [trSets_mix_nonneg hc hm1]
  · refine (hP f).trans (add_le_add le_rfl ?_)
    have h0 : 0 ≤ fieldNorm 2 d.mass f := Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x).le (Real.rpow_nonneg (abs_nonneg _) _)) _
    calc _ ≤ 1 / 8 * fieldNorm 2 d.mass f := mul_le_mul_of_nonneg_right hE1 h0
      _ = _ := by ring
  · refine (trSets_u d hm hβ hy hsym hdetQ hdet hinv x).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hJ0 hm.le)
  · refine (trSets_g d hm hc hsym hrow (by positivity) hB4 x).trans ?_
    exact mul_le_mul_of_nonneg_right hCb4 hsq0
  · exact trSets_op_mono (by positivity) (mul_le_mul_of_nonneg_right hCb4 hsq0) hB4
  · have h1 := (hbas l d hd hQ4 (𝔟 ^ (-ϑ)) hE2 fun x => by
      have := abs_le.1 (hy1 x)
      exact ⟨by linarith, by linarith⟩).1 x
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hsq0)
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h2 : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by linarith) hl
    have h3 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    calc C₀ * (1 + Real.log l) ≤ C₀ * ((B₀ + 1) * (1 + Real.log 𝔪)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC₀.le
      _ = C₀ * (B₀ + 1) * (1 + Real.log 𝔪) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)



end Anderson2D.PathWarm
