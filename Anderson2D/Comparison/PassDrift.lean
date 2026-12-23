module

public import Anderson2D.Comparison.HaarClose
public import Anderson2D.Comparison.AngularTorus
public import Anderson2D.Comparison.Geometry
public import Anderson2D.Sampling.Density

/-!
# The drift of one pass, §46.1.5

The closure of one open ordinary copy on samples and the generator of a pass; the block energy
`A_R = |R| - ‖S_RR‖²`; the copy-level drift (46.11) for general data and for block energies;
the commutation of a copy closure with the port transform; the Haar drift hypothesis of the
terminal closure for `min(V, A_R(z))`; the generator of a pass applied to the clipped probed
energies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Objects

variable {N : ℕ} [NeZero N]

/-- The closure of one open ordinary copy of the marked root `c` with shift `y` (§46.1.5):
at a sample with `w.2 c > 0` the root potential gains `y` and the strength loses
`σβ = σ(1 - τ)/n`; any other sample is unchanged. -/
def copyClose (M τ : ℝ) (n : ℕ) (c : Site N) (y : ℝ) (w : Sample N) : Sample N :=
  if 0 < w.2 c then
    (Function.update w.1 c (w.1 c + y),
      Function.update w.2 c (w.2 c - markProb M * ((1 - τ) / n)))
  else w

/-- The generator of a pass on the cells of `B` (§46.1.5, the sum of (46.11)
over the active copies): each of the `k_c ≤ n` open ordinary copies of a marked root
`c ∈ B` closes at rate one with a fresh shift of law `ν_{σβ}`. -/
def passGen (χ : ℝ → ℝ) (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) (F : Sample N → ℝ)
    (w : Sample N) : ℝ :=
  ∑ c ∈ B, if 0 < w.2 c then
    ((min (passOpen τ n (w.2 c / markProb M)) n : ℕ) : ℝ) *
      ∫ y, (F (copyClose M τ n c y w) - F w) ∂copyLaw χ (shiftCut M) (markProb M) τ n 0
  else 0

end Objects

/-! ### The block energy and one copy closure -/

/-- `A_R = |R| - ‖S_RR‖²_HS` for a unitary matrix (§46.1.5). -/
theorem blockEnergy_eq_card_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (R : Finset ι) :
    blockEnergy S R = R.card - ∑ u ∈ R, ∑ v ∈ R, ‖S u v‖ ^ 2 := by
  unfold blockEnergy
  rw [dataEnergy_eq_form hS]
  have h1 : ∑ i, (if i ∈ R then (1 : ℝ) else 0) ^ 2 = R.card := by
    simp [ite_pow]
  have h2 : dataForm S (fun x => if x ∈ R then (1 : ℝ) else 0) =
      ∑ u ∈ R, ∑ v ∈ R, ‖S u v‖ ^ 2 := by
    unfold dataForm
    have e : ∀ u v, (if u ∈ R then (1 : ℝ) else 0) * (if v ∈ R then 1 else 0) * ‖S u v‖ ^ 2 =
        if u ∈ R then (if v ∈ R then ‖S u v‖ ^ 2 else 0) else 0 := by
      intro u v
      split_ifs <;> simp
    simp only [e]
    calc _ = ∑ u, if u ∈ R then ∑ v ∈ R, ‖S u v‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs with hu
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
          · simp
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, h2]
  ring

/-- `A_{{j}}(z) = h_z(S_jj)` for a unitary matrix and `|z| < 1` (§46.1.4, (46.9)). -/
theorem blockEnergy_redheffer_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) {z : ℂ} (hz : ‖z‖ < 1) :
    blockEnergy (redheffer S j z) {j} = transFun z (S j j) := by
  rw [blockEnergy_eq_card_sub (redheffer_mem_unitaryGroup hS j hz)]
  rw [← one_sub_normSq_reflect (redheffer_denom_ne_zero hS j hz)]
  simp [redheffer, Complex.sq_norm]

/-- The port transform at `z = 0` is the identity (46.9). -/
theorem redheffer_zero {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℂ) (j : ι) :
    redheffer S j 0 = S := by
  ext a b
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp [redheffer, portTrans, ha, hb]

/-- (46.11) at copy level for general real data: closing the open copy `(c, k₀)` of
the copy matrix with a phase drawn from `ν` raises the energy of data constant on copies in mean
by at most `4 |μ| p_c d_c(x)`. -/
theorem copy_dataDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hncp : 0 < ncp) {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (hsym : Sᵀ = S) {A : Finset (ι × Fin ncp)} {c : ι} {k₀ : Fin ncp} (ha : (c, k₀) ∉ A)
    (x : ι → ℝ) {β : ℝ} (hβ : 0 < β) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ y, dataEnergy (redheffer (copyMatrix τ A S) (c, some k₀) (closePhase β y))
        (fun a => x a.1) ∂ν - dataEnergy S x ≤
      4 * ‖closeMean ν β (copyMatrix τ A S (c, some k₀) (c, some k₀))‖ * copyP τ A c *
        ∑ u, ‖S c u‖ ^ 2 * (x c - x u) ^ 2 := by
  have hScu : copyMatrix τ A S ∈ unitaryGroup (CopyIdx ι ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hScs : (copyMatrix τ A S)ᵀ = copyMatrix τ A S := copyMatrix_transpose τ A hsym
  have h := trace_drift_le hScu hScs (fun a => x a.1 - x c) (c, some k₀) (by simp) hβ ν
  have e1 : ∀ T : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ,
      dataEnergy T (fun a => x a.1 - x c) = dataEnergy T (fun a => x a.1) := fun T =>
    dataEnergy_sub_const T (fun a => x a.1) (x c)
  simp only [e1] at h
  rw [dataEnergy_copyMatrix hτ0 hτ1.le hncp] at h
  have hsy : ∀ k l, copyMatrix τ A S k l = copyMatrix τ A S l k := fun k l => by
    simpa using congrFun (congrFun hScs l) k
  have hsum : ∑ i : CopyIdx ι ncp, (x i.1 - x c) ^ 2 * ‖copyMatrix τ A S i (c, some k₀)‖ ^ 2 =
      copyP τ A c * ∑ u, ‖S c u‖ ^ 2 * (x c - x u) ^ 2 := by
    calc _ = ∑ i : CopyIdx ι ncp, ‖copyMatrix τ A S (c, some k₀) i‖ ^ 2 * (x i.1 - x c) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hsy i]; ring
      _ = copyP τ A c * ∑ j, ‖(S - 1) c j‖ ^ 2 * (x j - x c) ^ 2 :=
          copy_rowEnergy hτ0 hτ1.le hncp ha S x
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : c = u
          · rw [hu]; simp
          · rw [Matrix.sub_apply, Matrix.one_apply_ne hu, sub_zero]; ring
  rw [hsum] at h
  linarith

/-! ### Commuting a closure with the port transform -/

section Port

open scoped ComplexConjugate

section Star

variable {ι : Type*} [DecidableEq ι]

/-- The star product of `S` at the label `a` with the two-port of entries `α` (inner
reflection), `l` (transmission) and `r` (outer reflection). -/
def passDrift_star (S : Matrix ι ι ℂ) (a : ι) (α l r : ℂ) : Matrix ι ι ℂ := fun k m =>
  if k = a then
    if m = a then r + l * l * S a a / (1 - α * S a a) else l * S a m / (1 - α * S a a)
  else
    if m = a then l * S k a / (1 - α * S a a) else S k m + α * S k a * S a m / (1 - α * S a a)

/-- The diagonal entry at `b ≠ a` after the star product at `a`, in the denominator of the
second star product. -/
private theorem passDrift_star_denom (S : Matrix ι ι ℂ) {a b : ι} (hab : a ≠ b) (α l r β : ℂ)
    (ha : 1 - α * S a a ≠ 0) :
    1 - β * passDrift_star S a α l r b b =
      ((1 - α * S a a) * (1 - β * S b b) - α * β * S a b * S b a) / (1 - α * S a a) := by
  simp only [passDrift_star, Ne.symm hab, ite_false]
  field_simp
  ring

/-- Two star products at distinct labels commute. -/
private theorem passDrift_star_comm (S : Matrix ι ι ℂ) {a b : ι} (hab : a ≠ b) (α l r β l' r' : ℂ)
    (ha : 1 - α * S a a ≠ 0) (hb : 1 - β * S b b ≠ 0)
    (hΔ : (1 - α * S a a) * (1 - β * S b b) - α * β * S a b * S b a ≠ 0) :
    passDrift_star (passDrift_star S a α l r) b β l' r' =
      passDrift_star (passDrift_star S b β l' r') a α l r := by
  have h1 := passDrift_star_denom S hab α l r β ha
  have h2 : 1 - α * passDrift_star S b β l' r' a a =
      ((1 - α * S a a) * (1 - β * S b b) - α * β * S a b * S b a) / (1 - β * S b b) := by
    rw [passDrift_star_denom S (Ne.symm hab) β l' r' α hb]
    congr 1
    ring
  simp only [passDrift_star, Ne.symm hab, hab, ite_false] at h1 h2
  set Da := 1 - α * S a a with hDa
  set Db := 1 - β * S b b with hDb
  set Δ := Da * Db - α * β * S a b * S b a with hΔdef
  ext k m
  by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hma : m = a <;>
    by_cases hmb : m = b <;>
    simp only [passDrift_star, hka, hkb, hma, hmb, hab, Ne.symm hab, ↓reduceIte] <;>
    simp only [← hDa, ← hDb, h1, h2] <;> field_simp <;>
    simp only [hΔdef, hDa, hDb] <;> ring

end Star

/-- `t² = 1 - |z|²` for the transmission `t = √(1 - |z|²)` on the closed disk. -/
private theorem pd_portTrans_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    portTrans z * portTrans z = 1 - z * conj z := by
  have h0 : 0 ≤ 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [portTrans, ← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.mul_conj]
  push_cast; ring

/-- The Redheffer step (46.9) is the star product with the two-port `(z, t, -z̄)`. -/
private theorem pd_redheffer_star {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℂ) (j : ι)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hd : 1 - z * S j j ≠ 0) :
    redheffer S j z = passDrift_star S j z (portTrans z) (-conj z) := by
  have ht := pd_portTrans_sq hz
  ext a b
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
    simp only [redheffer, passDrift_star, ↓reduceIte]
    rw [ht]
    set D := 1 - z * S j j with hD
    field_simp
    rw [hD]
    ring
  · rw [ha]
    simp only [redheffer, passDrift_star, hb, ↓reduceIte]
  · rw [hb]
    simp only [redheffer, passDrift_star, ha, ↓reduceIte]
  · simp only [redheffer, passDrift_star, ha, hb, ↓reduceIte]

/-- The aggregate update (37.4) with copy fraction `p` and phase `ζ` is the star product at `c`
with the two-port `(pζ/u, √(1 - p)(1 - ζ)/u, p/u)`, `u = 1 - ζ + pζ`. -/
private theorem pd_close_star {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℂ) (c : ι) {p : ℝ}
    (hp1 : p ≤ 1) {ζ : ℂ} (hu : 1 - ζ + (p : ℂ) * ζ ≠ 0)
    (hd : 1 - (1 + (p : ℂ) * (S c c - 1)) * ζ ≠ 0) :
    1 + closeAggregate S p c (closeGamma (1 + (p : ℂ) * (S c c - 1)) ζ) =
      passDrift_star S c ((p : ℂ) * ζ / (1 - ζ + (p : ℂ) * ζ))
        (((Real.sqrt (1 - p) : ℝ) : ℂ) * (1 - ζ) / (1 - ζ + (p : ℂ) * ζ))
        ((p : ℂ) / (1 - ζ + (p : ℂ) * ζ)) := by
  have hE : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 - (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  set e : ℂ := ((Real.sqrt (1 - p) : ℝ) : ℂ) with he
  set u : ℂ := 1 - ζ + (p : ℂ) * ζ with hudef
  set Q : ℂ := 1 - (1 + (p : ℂ) * (S c c - 1)) * ζ with hQdef
  have hden : 1 - (p : ℂ) * ζ / u * S c c = Q / u := by
    field_simp
    rw [hQdef, hudef]
    ring
  have hl : e * (1 - ζ) / u * (e * (1 - ζ) / u) = (1 - (p : ℂ)) * (1 - ζ) ^ 2 / u ^ 2 := by
    rw [← hE]
    field_simp
  ext k m
  by_cases hk : k = c <;> by_cases hm : m = c
  · rw [hk, hm]
    simp only [closeAggregate, passDrift_star, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      closeGamma, ↓reduceIte]
    rw [← he, hE, hl, hden, ← hQdef]
    field_simp
    rw [hQdef, hudef]
    ring
  · rw [hk]
    simp only [closeAggregate, passDrift_star, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      closeGamma, hm, Ne.symm hm, ↓reduceIte, Complex.ofReal_one]
    rw [← he, hden, ← hQdef]
    field_simp
    rw [hQdef]
    ring
  · rw [hm]
    simp only [closeAggregate, passDrift_star, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      closeGamma, hk, ↓reduceIte, Complex.ofReal_one]
    rw [← he, hden, ← hQdef]
    field_simp
    rw [hQdef]
    ring
  · simp only [closeAggregate, passDrift_star, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      closeGamma, hk, hm, Ne.symm hm, ↓reduceIte, Complex.ofReal_one]
    rw [hden, ← hQdef]
    field_simp
    rw [hQdef]
    split_ifs <;> ring

/-- Each row of a unitary matrix has `Σ_m |S_km|² = 1`. -/
private theorem pd_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (k : ι) : ∑ m, ‖S k m‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ m, S k m * star (S k m) = ((‖S k m‖ ^ 2 : ℝ) : ℂ) := fun m => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- Two Redheffer steps at distinct labels commute (§46.1.5): a phase `ζ` with
`|ζ| = 1` at `c` and the port transform `z`, `|z| < 1`, at `j`. -/
theorem redheffer_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) {c j : ι} (hcj : c ≠ j) {ζ z : ℂ} (hζ : ‖ζ‖ = 1)
    (hd : 1 - ζ * S c c ≠ 0) (hz : ‖z‖ < 1) :
    redheffer (redheffer S c ζ) j z = redheffer (redheffer S j z) c ζ := by
  have hdj : 1 - z * S j j ≠ 0 := redheffer_denom_ne_zero hS j hz
  have hS'u : redheffer S c ζ ∈ unitaryGroup ι ℂ := redheffer_mem_unitaryGroup' hS c hζ.le hd
  have hd' : 1 - z * redheffer S c ζ j j ≠ 0 := redheffer_denom_ne_zero hS'u j hz
  have hstar := pd_redheffer_star S c hζ.le hd
  have hU := pd_redheffer_star S j hz.le hdj
  have hΔ : (1 - ζ * S c c) * (1 - z * S j j) - ζ * z * S c j * S j c ≠ 0 := by
    have h := passDrift_star_denom S hcj ζ (portTrans ζ) (-conj ζ) z hd
    rw [← hstar] at h
    intro h0
    rw [h0, zero_div] at h
    exact hd' h
  have hdU : 1 - ζ * redheffer S j z c c ≠ 0 := by
    rw [hU, passDrift_star_denom S (Ne.symm hcj) z _ _ ζ hdj]
    refine div_ne_zero (fun h0 => hΔ ?_) hdj
    linear_combination h0
  rw [pd_redheffer_star _ j hz.le hd', pd_redheffer_star _ c hζ.le hdU, hstar, hU,
    passDrift_star_comm S hcj ζ _ _ z _ _ hd hdj hΔ]

/-- The closure of one copy at `c` commutes with the port transform at `j ≠ c` (§46.1.5):
the aggregate update (37.4) of `S` with copy fraction `p` and phase `ζ`,
followed by `S ↦ S(z)`, is the aggregate update of `S(z)` with the same `p` and `ζ`. -/
theorem aggClose_port {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) {c j : ι} (hcj : c ≠ j) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hd : 1 - (1 + (p : ℂ) * (S c c - 1)) * ζ ≠ 0) (hz : ‖z‖ < 1) :
    redheffer (1 + closeAggregate S p c (closeGamma (1 + (p : ℂ) * (S c c - 1)) ζ)) j z =
      1 + closeAggregate (redheffer S j z) p c
        (closeGamma (1 + (p : ℂ) * (redheffer S j z c c - 1)) ζ) := by
  have hdj : 1 - z * S j j ≠ 0 := redheffer_denom_ne_zero hS j hz
  have hU := pd_redheffer_star S j hz.le hdj
  have hUu : redheffer S j z ∈ unitaryGroup ι ℂ := redheffer_mem_unitaryGroup hS j hz
  -- `u = 1 - ζ + pζ = 1 - (1 - p)ζ` has norm at least `p`
  have hu : 1 - ζ + (p : ℂ) * ζ ≠ 0 := by
    intro h0
    have e : 1 - ζ + (p : ℂ) * ζ = 1 - ((1 - p : ℝ) : ℂ) * ζ := by push_cast; ring
    have h1 : ‖(1 : ℂ)‖ - ‖((1 - p : ℝ) : ℂ) * ζ‖ ≤ ‖1 - ((1 - p : ℝ) : ℂ) * ζ‖ :=
      norm_sub_norm_le _ _
    rw [← e, h0, norm_zero, norm_one, norm_mul, hζ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h1
    linarith
  -- the denominator of the update of `S(z)`
  have hQz : 1 - (1 + (p : ℂ) * (redheffer S j z c c - 1)) * ζ ≠ 0 := by
    intro h0
    set r := redheffer S j z c c with hr
    have hr1 : ‖r‖ ≤ 1 := entry_norm_bound_of_unitary hUu c c
    have hn : ‖1 + (p : ℂ) * (r - 1)‖ = 1 := by
      have h2 : (1 + (p : ℂ) * (r - 1)) * ζ = 1 := by linear_combination -h0
      have h3 := congrArg norm h2
      rw [norm_mul, hζ, mul_one, norm_one] at h3
      exact h3
    have hsq : Complex.normSq (1 + (p : ℂ) * (r - 1)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn, one_pow]
    have hr2 : Complex.normSq r ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg r]
    rw [Complex.normSq_apply] at hsq hr2
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.sub_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero,
      Complex.add_im, Complex.mul_im, zero_add] at hsq
    have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have key : p * (1 - p) * (1 - r.re) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg p)]
    have hx1 : 1 ≤ r.re := by
      by_contra h
      nlinarith [mul_pos hpp (sub_pos.2 (not_le.1 h))]
    have hx : r.re = 1 := le_antisymm (by nlinarith [mul_self_nonneg r.im]) hx1
    have hy : r.im = 0 := by
      rw [hx] at hr2
      nlinarith [mul_self_nonneg r.im]
    have hr1' : r = 1 := Complex.ext (by simpa using hx) (by simpa using hy)
    have hζ1 : ζ = 1 := by rw [hr1'] at h0; linear_combination -h0
    -- the row `c` of the unitary `S(z)` is the unit row, so `S_cj = 0` and `S_cc = 1`
    have hrow := pd_row_sum hUu c
    have hcj0 : ‖redheffer S j z c j‖ ^ 2 = 0 := by
      have hsub : ({c, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have h4 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun m => ‖redheffer S j z c m‖ ^ 2) (fun _ _ _ => by positivity)
      rw [Finset.sum_pair hcj, hrow, ← hr, hr1', norm_one] at h4
      have := sq_nonneg ‖redheffer S j z c j‖
      linarith
    have ht : portTrans z ≠ 0 := by
      have h5 : 0 < 1 - Complex.normSq z := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      simp only [portTrans, ne_eq, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 h5).ne'
    have hScj : S c j = 0 := by
      have h6 : redheffer S j z c j = 0 := by
        have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hcj0
        exact norm_eq_zero.1 this
      simp only [redheffer, hcj, ↓reduceIte] at h6
      rcases div_eq_zero_iff.1 h6 with h7 | h7
      · exact (mul_eq_zero.1 h7).resolve_left ht
      · exact absurd h7 hdj
    have hScc : S c c = 1 := by
      have h8 : r = S c c := by
        rw [hr]
        simp only [redheffer, hcj, ↓reduceIte, hScj]
        ring
      rw [← h8, hr1']
    apply hd
    rw [hScc, hζ1]
    ring
  set u := 1 - ζ + (p : ℂ) * ζ with hudef
  set α := (p : ℂ) * ζ / u with hα
  have hT := pd_close_star S c hp1.le hu hd
  have hTz := pd_close_star (redheffer S j z) c hp1.le hu hQz
  have hdc : 1 - α * S c c ≠ 0 := by
    have e : 1 - α * S c c = (1 - (1 + (p : ℂ) * (S c c - 1)) * ζ) / u := by
      rw [hα]; field_simp; rw [hudef]; ring
    rw [e]; exact div_ne_zero hd hu
  have hdUc : 1 - α * redheffer S j z c c ≠ 0 := by
    have e : 1 - α * redheffer S j z c c =
        (1 - (1 + (p : ℂ) * (redheffer S j z c c - 1)) * ζ) / u := by
      rw [hα]; field_simp; rw [hudef]; ring
    rw [e]; exact div_ne_zero hQz hu
  have hΔ : (1 - α * S c c) * (1 - z * S j j) - α * z * S c j * S j c ≠ 0 := by
    have h := passDrift_star_denom S (Ne.symm hcj) z (portTrans z) (-conj z) α hdj
    rw [← hU] at h
    intro h0
    apply hdUc
    rw [h]
    have h9 : (1 - z * S j j) * (1 - α * S c c) - z * α * S j c * S c j = 0 := by
      linear_combination h0
    rw [h9, zero_div]
  have hdT : 1 - z * passDrift_star S c α (((Real.sqrt (1 - p) : ℝ) : ℂ) * (1 - ζ) / u)
      ((p : ℂ) / u) j j ≠ 0 := by
    rw [passDrift_star_denom S hcj α _ _ z hdc]
    exact div_ne_zero hΔ hdc
  rw [hTz, hT, pd_redheffer_star _ j hz.le hdT,
    passDrift_star_comm S hcj α _ _ z _ _ hdc hdj hΔ, ← hU]


end Port

/-! ### Samples under the stage law -/

section Chains

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase `(y + iβ)/(y - iβ)` is injective in `y` for `β > 0`. -/
private theorem pd_closePhase_inj {β : ℝ} (hβ : 0 < β) : Function.Injective (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  intro y y' h
  unfold closePhase at h
  rw [div_eq_div_iff (hne y) (hne y')] at h
  have h2 := congrArg Complex.im h
  simp only [mul_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, zero_sub, mul_neg, add_im, zero_add, sub_re, sub_zero] at h2
  have h3 : β * (y - y') = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

/-- The phase `(y + iβ)/(y - iβ)` is measurable in `y`. -/
private theorem pd_closePhase_meas (β : ℝ) : Measurable (closePhase β) := by
  unfold closePhase
  fun_prop

/-- For `β > 0` and any `c`, almost surely under `C_β` the feedback `1 - ζ c` is nonzero. -/
private theorem pd_ae_feedback {β : ℝ} (hβ : 0 < β) (c : ℂ) :
    ∀ᵐ u ∂cauchyMeasure 0 β.toNNReal, 1 - closePhase β u * c ≠ 0 := by
  rw [ae_iff]
  by_cases hex : ∃ u₀, ¬(1 - closePhase β u₀ * c ≠ 0)
  · obtain ⟨u₀, hu₀⟩ := hex
    have hsub : {u | ¬(1 - closePhase β u * c ≠ 0)} ⊆ {u₀} := fun u hu => by
      simp only [Set.mem_ofPred_eq, not_not] at hu hu₀
      have hc0 : c ≠ 0 := fun h => by simp [h] at hu
      exact pd_closePhase_inj hβ (mul_right_cancel₀ hc0 (by linear_combination hu₀ - hu))
    refine measure_mono_null hsub ?_
    have hb : β.toNNReal ≠ 0 := by simpa using hβ
    rw [cauchyMeasure_of_scale_ne_zero 0 hb, withDensity_apply _ (measurableSet_singleton u₀)]
    simp
  · have : {u | ¬(1 - closePhase β u * c ≠ 0)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hex ⟨u, hu⟩
    rw [this, measure_empty]

/-- The energy of real data under a unitary matrix is at most `Σ_{ij} (x_i - x_j)²`. -/
private theorem pd_dataEnergy_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    dataEnergy S x ≤ ∑ i, ∑ j, (x i - x j) ^ 2 := by
  unfold dataEnergy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := entry_norm_bound_of_unitary hS i j
  have h1 : ‖S i j‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (S i j)
    nlinarith
  nlinarith [sq_nonneg (x i - x j)]

omit [DecidableEq ι] in
/-- The data energy is nonnegative. -/
private theorem pd_dataEnergy_nonneg (S : Matrix ι ι ℂ) (x : ι → ℝ) : 0 ≤ dataEnergy S x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq ι] in
/-- The data energy is measurable in a matrix with measurable entries. -/
private theorem pd_dataEnergy_meas {α : Type*} [MeasurableSpace α] {S : α → Matrix ι ι ℂ}
    (hS : ∀ i j, Measurable fun w => S w i j) (x : ι → ℝ) :
    Measurable fun w => dataEnergy (S w) x := by
  unfold dataEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (((hS i j).norm).pow_const 2).mul measurable_const

omit [Fintype ι] in
/-- The Redheffer step of a measurable matrix with a measurable phase has measurable
entries. -/
private theorem pd_redheffer_meas {α : Type*} [MeasurableSpace α] {S : α → Matrix ι ι ℂ}
    (hS : ∀ i j, Measurable fun w => S w i j) (a : ι) {z : α → ℂ} (hz : Measurable z) (i j : ι) :
    Measurable fun w => redheffer (S w) a (z w) i j := by
  have hp : Measurable fun w => portTrans (z w) := by
    unfold portTrans
    exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (Complex.continuous_normSq.measurable.comp hz)))
  simp only [redheffer]
  split_ifs
  · exact ((hS a a).sub (Complex.continuous_conj.measurable.comp hz)).div
      (measurable_const.sub (hz.mul (hS a a)))
  · exact (hp.mul (hS a j)).div (measurable_const.sub (hz.mul (hS a a)))
  · exact (hp.mul (hS i a)).div (measurable_const.sub (hz.mul (hS a a)))
  · exact (hS i j).add (((hz.mul (hS i a)).mul (hS a j)).div
      (measurable_const.sub (hz.mul (hS a a))))

end Chains

section Stage

variable {N : ℕ} [NeZero N]

/-- A shift cutoff of (37.3) takes values in `[0, 1]`. -/
private theorem pd_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem pd_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) with cutoff `A > 0` is a probability measure. -/
private theorem pd_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact pd_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pd_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- Entrywise domination of the energy terms gives domination of the energy. -/
private theorem pd_dataEnergy_mono {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} (x : ι → ℝ)
    (h : ∀ u v, ‖A u v‖ ^ 2 * (x u - x v) ^ 2 ≤ ‖B u v‖ ^ 2 * (x u - x v) ^ 2) :
    dataEnergy A x ≤ dataEnergy B x :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v

/-- One Haar closure does not raise the energy in mean, in lower-integral form. -/
private theorem pd_haar_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Matrix ι ι ℂ}
    (hs : s ∈ unitaryGroup ι ℂ) (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer s a (closePhase β y)) x)
        ∂cauchyMeasure 0 β.toNNReal ≤ ENNReal.ofReal (dataEnergy s x) := by
  have hfm : Measurable fun u => dataEnergy (redheffer s a (closePhase β u)) x :=
    pd_dataEnergy_meas (pd_redheffer_meas (S := fun _ => s) (fun _ _ => measurable_const) a
      (pd_closePhase_meas β)) x
  have hfi : Integrable (fun u => dataEnergy (redheffer s a (closePhase β u)) x)
      (cauchyMeasure 0 β.toNNReal) := by
    refine (integrable_const (∑ i, ∑ j, (x i - x j) ^ 2)).mono' hfm.aestronglyMeasurable ?_
    filter_upwards [pd_ae_feedback hβ (s a a)] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (pd_dataEnergy_nonneg _ _)]
    exact pd_dataEnergy_le (redheffer_mem_unitaryGroup' hs a (norm_closePhase hβ u).le hu) x
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun u => pd_dataEnergy_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (haar_drift hs hsym x a hβ)

/-- The row of a closed ordinary copy of the copy matrix is the unit row. -/
private theorem pd_copyMatrix_closed_row {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
    (τ : ℝ) {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (h : (i, k) ∈ A)
    (S : Matrix ι ι ℂ) (w : CopyIdx ι ncp) :
    copyMatrix τ A S (i, some k) w = if (i, some k) = w then 1 else 0 := by
  have hJ : ∀ x, copyIso τ A (i, some k) x = 0 := fun x => by
    unfold copyIso
    split_ifs with hx
    · subst hx
      simp [h]
    · rfl
  simp [copyMatrix, Matrix.mul_apply, hJ, Matrix.one_apply]

/-- The column of a closed ordinary copy of the copy matrix is the unit column. -/
private theorem pd_copyMatrix_closed_col {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
    (τ : ℝ) {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (h : (i, k) ∈ A)
    (S : Matrix ι ι ℂ) (w : CopyIdx ι ncp) :
    copyMatrix τ A S w (i, some k) = if w = (i, some k) then 1 else 0 := by
  have hJ : ∀ x, copyIso τ A (i, some k) x = 0 := fun x => by
    unfold copyIso
    split_ifs with hx
    · subst hx
      simp [h]
    · rfl
  simp [copyMatrix, Matrix.mul_apply, hJ, Matrix.one_apply]

/-- The entries `S_{uv} = δ_{uv} + 2i √a_u G_{uv} √a_v` of the scattering matrix. -/
private theorem pd_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (u v : Site N) :
    scatMatrix H a E 0 u v = (if u = v then 1 else 0) +
      2 * Complex.I * (((Real.sqrt (a u) : ℝ) : ℂ) * (scatArg H a E 0)⁻¹ u v *
        ((Real.sqrt (a v) : ℝ) : ℂ)) := by
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply, smul_eq_mul]

/-- The torus Hamiltonian is symmetric. -/
private theorem pd_torusHam_transpose (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  have hop : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  simp only [torusHam, Matrix.transpose_add, hop, Matrix.diagonal_transpose]

/-- Shifting the potential at `c` adds a diagonal entry to the torus Hamiltonian. -/
private theorem pd_torusHam_single (v : Site N → ℝ) (c : Site N) (y : ℝ) :
    torusHam N (v + (Pi.single c y : Site N → ℝ)) =
      torusHam N v + Matrix.diagonal (Pi.single c y) := by
  rw [torusHam, torusHam, add_assoc, Matrix.diagonal_add]
  rfl

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem pd_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem pd_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (pd_meas_det hA).inv.mul (pd_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- `passOpen` recovers the number `n - a` of open copies at the status with `a` closed
copies. -/
private theorem pd_passOpen_grid {τ : ℝ} (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {a : ℕ}
    (ha : a ≤ n) : passOpen τ n (τ + (1 - τ) / n * ((n : ℝ) - a)) = n - a := by
  unfold passOpen
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 1 - τ := by linarith
  have e : (τ + (1 - τ) / n * ((n : ℝ) - a) - τ) * n / (1 - τ) = ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]
    field_simp
    ring
  rw [e, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- A product law is the law of one coordinate drawn afresh and written into an independent
product in which that coordinate has any probability law. -/
private theorem pd_pi_update' {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (a : ι) (ν : Measure α)
    [IsProbabilityMeasure ν] :
    ((μ a).prod (Measure.pi (Function.update μ a ν))).map
      (fun p => Function.update p.2 a p.1) = Measure.pi μ := by
  have : ∀ i, IsProbabilityMeasure (Function.update μ a ν i) := fun i => by
    by_cases hi : i = a
    · subst hi; simp only [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hi]; infer_instance
  have hm : Measurable fun p : α × (ι → α) => Function.update p.2 a p.1 :=
    measurable_update'.comp measurable_swap
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : α × (ι → α) => Function.update p.2 a p.1) ⁻¹' Set.univ.pi s =
      s a ×ˢ Set.univ.pi (Function.update s a Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h a, fun i => ?_⟩
      by_cases hi : i = a
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = a
      · subst hi; simpa using h1
      · simpa [Function.update_of_ne hi] using h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update μ a ν i (Function.update s a Set.univ i)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ a)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- A property of one coordinate holding almost surely holds almost surely under the product. -/
private theorem pd_pi_ae_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {p : α → Prop} (h : ∀ᵐ x ∂μ i, p x) :
    ∀ᵐ u ∂Measure.pi μ, p (u i) :=
  ae_of_ae_map (measurable_pi_apply i).aemeasurable
    (by rw [(measurePreserving_eval μ i).map_eq]; exact h)

/-- Almost surely under a Dirac law the value is the atom. -/
private theorem pd_ae_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) : ∀ᵐ x ∂Measure.dirac a, x = a := by
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-! ### Absolute continuity of the stage law -/

section StageLaw

variable {X : Type*} [MeasurableSpace X] {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- Absolute continuity of products indexed by `Fin n`, coordinatewise. -/
private theorem pd_pi_ac_fin {α : Type*} [MeasurableSpace α] : ∀ (n : ℕ)
    (μ ν : Fin n → Measure α), (∀ i, SigmaFinite (μ i)) → (∀ i, SigmaFinite (ν i)) →
    (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, hμ, hν, h => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
    exact ((h 0).prod (pd_pi_ac_fin n _ _ (fun i => hμ _) (fun i => hν _) fun i => h _)).map
      (MeasurableEquiv.measurable _)

/-- Absolute continuity of finite products, coordinatewise. -/
private theorem pd_pi_ac {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ ν : ι → Measure α}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  classical
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e μ, ← Measure.pi_map_piCongrLeft e ν]
  exact (pd_pi_ac_fin _ _ _ (fun i => inferInstance) (fun i => inferInstance)
    fun i => h (e i)).map (MeasurableEquiv.measurable _)

/-- The restriction of a branch law `δ_b ⊗ m` to the branch `b'`. -/
private theorem pd_restrict_mk (m : Measure X) (b b' : Bool) :
    (m.map (Prod.mk b)).restrict {p : Bool × X | p.1 = b'} =
      if b = b' then m.map (Prod.mk b) else 0 := by
  have hs : MeasurableSet {p : Bool × X | p.1 = b'} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [Measure.restrict_map measurable_prodMk_left hs]
  by_cases h : b = b'
  · subst h
    have : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b} = Set.univ := by ext; simp
    rw [this, Measure.restrict_univ]; simp
  · have : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b'} = ∅ := by ext; simp [h]
    rw [this, Measure.restrict_empty, Measure.map_zero]; simp [h]

/-- The law of a cell with its status, for a cell law with branch subdensities `m₁, m₂`. -/
private theorem pd_cellState_eq (m₁ m₂ : Measure (CellCoord Lc)) (st : Measure (ℝ × ℝ)) :
    cellStateLaw (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st =
      (m₁.map (Prod.mk true)).prod st + (m₂.map (Prod.mk false)).prod (Measure.dirac (0, 0)) := by
  rw [cellStateLaw, Measure.restrict_add, Measure.restrict_add, pd_restrict_mk, pd_restrict_mk,
    pd_restrict_mk, pd_restrict_mk]
  simp

/-- `(δ_b ⊗ X) ⊗ G` rearranged is `(δ_b ⊗ G) ⊗ X`. -/
private theorem pd_mk_prod_swap {Y : Type*} [MeasurableSpace Y] (X' : Measure Y) [SFinite X']
    (G : Measure (CellCoord Lc)) [SFinite G] (b : Bool) :
    ((X'.map (Prod.mk b)).prod G).map (fun p => ((p.1.1, p.2), p.1.2)) =
      (G.map (Prod.mk b)).prod X' := by
  have e1 : (X'.map (Prod.mk b)).prod G = (X'.prod G).map (Prod.map (Prod.mk b) id) := by
    conv_lhs => rw [← Measure.map_id (μ := G)]
    exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_id
  have e2 : (G.map (Prod.mk b)).prod X' = (G.prod X').map (Prod.map (Prod.mk b) id) := by
    conv_lhs => rw [← Measure.map_id (μ := X')]
    exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_id
  have hm : Measurable fun p : (Bool × Y) × CellCoord Lc => ((p.1.1, p.2), p.1.2) := by fun_prop
  rw [e1, e2, ← Measure.prod_swap, Measure.map_map hm (by fun_prop),
    Measure.map_map (by fun_prop) measurable_swap]
  rfl

/-- The dominating cell law is the image of (branch and status) ⊗ `G`. -/
private theorem pd_Kc_eq (G : Measure (CellCoord Lc)) [SFinite G] (st : Measure (ℝ × ℝ))
    [SFinite st] :
    (G.map (Prod.mk true)).prod st + (G.map (Prod.mk false)).prod (Measure.dirac (0, 0)) =
      ((st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        G).map (fun p => ((p.1.1, p.2), p.1.2)) := by
  rw [Measure.add_prod, Measure.map_add _ _ (by fun_prop), pd_mk_prod_swap, pd_mk_prod_swap]

/-- The exposed placement of cells assembled from (branch, status) data `ξ` and Gaussian cell
coordinates `Y` is the selected potential plus the used shifts, with the strengths of `ξ`. -/
private theorem pd_exposedMap_rep (σ : ℝ) (ξ : candSet L P c₀ → Bool × (ℝ × ℝ))
    (Y : candSet L P c₀ → CellCoord Lc) (W : Site L → ℝ) :
    exposedMap L Lc P c₀ σ (fun c => (((ξ c).1, Y c), (ξ c).2), W) =
      (specAvg_sel L Lc P c₀ (Y, W) + specAvg_shift L Lc P c₀ ξ,
        specAvg_strength L P c₀ σ ξ) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · simp only [exposedMap, specAvg_sel, specAvg_shift, Pi.add_apply]
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    · rw [dite_eq_right hz, dite_eq_right hz, dite_eq_right hz, add_zero]
  · simp only [exposedMap, specAvg_strength]

/-- The selection map is measurable. -/
private theorem pd_sel_meas : Measurable (specAvg_sel L Lc P c₀) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_sel]
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z
  · simp only [dite_eq_left hz]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dite_eq_right hz]
    exact (measurable_pi_apply z).comp measurable_snd

/-- The shift map is measurable. -/
private theorem pd_shift_meas : Measurable (specAvg_shift L Lc P c₀) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_shift]
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z
  · simp only [dite_eq_left hz]
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  · simp only [dite_eq_right hz]
    exact measurable_const

/-- The strength map is measurable. -/
private theorem pd_strength_meas (σ : ℝ) : Measurable (specAvg_strength L P c₀ σ) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_strength]
  by_cases hz : z ∈ candSet L P c₀
  · simp only [dite_eq_left hz]
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop)
      measurable_const
  · simp only [dite_eq_right hz]
    exact measurable_const

/-- Independent Gaussian cell coordinates and streets, read off by the selection map, give
independent Gaussian coordinates at the sites: distinct sites read distinct coordinates. -/
private theorem pd_sel_map (g : Measure ℝ) [IsProbabilityMeasure g] :
    ((Measure.pi fun _ : candSet L P c₀ => Measure.pi fun _ : CellSlot Lc => g).prod
        (Measure.pi fun _ : Site L => g)).map (specAvg_sel L Lc P c₀) =
      Measure.pi fun _ : Site L => g := by
  classical
  refine (Measure.pi_eq (μ := fun _ : Site L => g) fun s hs => ?_).symm
  rw [Measure.map_apply pd_sel_meas (MeasurableSet.univ_pi hs)]
  -- the sets read by each cell coordinate and each street value
  set S : candSet L P c₀ → CellSlot Lc → Set ℝ := fun c t =>
    {r | ∀ z (h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z), h.choose = (c, t) → r ∈ s z} with hS
  set S' : Site L → Set ℝ := fun z =>
    {r | (¬∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z) → r ∈ s z} with hS'
  have hpre : specAvg_sel L Lc P c₀ ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun c => Set.univ.pi fun t => S c t) ×ˢ Set.univ.pi S' := by
    ext ⟨Y, W⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hS, hS',
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun c t z hz hch => ?_, fun z hz => ?_⟩
      · have := h z
        simp only [specAvg_sel, dite_eq_left hz, hch] at this
        exact this
      · have := h z
        simp only [specAvg_sel, dite_eq_right hz] at this
        exact this
    · rintro ⟨h1, h2⟩ z
      by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z
      · simp only [specAvg_sel, dite_eq_left hz]
        exact h1 hz.choose.1 hz.choose.2 z hz rfl
      · simp only [specAvg_sel, dite_eq_right hz]
        exact h2 z hz
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  -- the street factor
  have hst : ∀ z, g (S' z) = if (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z) then 1 else g (s z) := by
    intro z
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [ite_eq_left hz]
      have : S' z = Set.univ := by
        ext r
        simp only [hS', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h
        exact absurd hz h
      rw [this, measure_univ]
    · rw [ite_eq_right hz]
      have : S' z = s z := by
        ext r
        simp only [hS', Set.mem_ofPred_eq]
        exact ⟨fun h => h hz, fun h _ => h⟩
      rw [this]
  -- the cell factor
  have hcell : ∀ c t, g (S c t) =
      if (∃ h : (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = cellEmb L (c : Site L) (slotPlane Lc t)), h.choose = (c, t)) then
        g (s (cellEmb L (c : Site L) (slotPlane Lc t))) else 1 := by
    intro c t
    have key : ∀ z (h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z), h.choose = (c, t) → z = cellEmb L (c : Site L) (slotPlane Lc t) :=
      fun z h hch => by rw [← h.choose_spec, hch]
    by_cases hc : ∃ h : (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = cellEmb L (c : Site L) (slotPlane Lc t)), h.choose = (c, t)
    · rw [ite_eq_left hc]
      congr 1
      ext r
      simp only [hS, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨h0, hch⟩ := hc
        exact h _ h0 hch
      · intro hr z h hch
        have := key z h hch
        subst this
        exact hr
    · rw [ite_eq_right hc]
      have : S c t = Set.univ := by
        ext r
        simp only [hS, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro z h hch
        have := key z h hch
        subst this
        exact absurd ⟨h, hch⟩ hc
      rw [this, measure_univ]
  simp only [hst, hcell]
  rw [← Fintype.prod_prod_type (f := fun p : candSet L P c₀ × CellSlot Lc =>
    if (∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
        (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p) then
      g (s (cellEmb L (p.1 : Site L) (slotPlane Lc p.2))) else 1)]
  have hreindex : (∏ p : candSet L P c₀ × CellSlot Lc,
      if (∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
        (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p) then
        g (s (cellEmb L (p.1 : Site L) (slotPlane Lc p.2))) else 1) =
      ∏ z : Site L, if (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z) then g (s z) else 1 := by
    refine Finset.prod_bij_ne_one (fun p _ _ => cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ hp₁ p₂ _ hp₂ heq
      have h₁ : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p₁.1 : Site L) (slotPlane Lc p₁.2)), h.choose = p₁ := by
        by_contra hn; exact hp₁ (ite_eq_right hn)
      have h₂ : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p₂.1 : Site L) (slotPlane Lc p₂.2)), h.choose = p₂ := by
        by_contra hn; exact hp₂ (ite_eq_right hn)
      obtain ⟨e₁, hc₁⟩ := h₁
      obtain ⟨e₂, hc₂⟩ := h₂
      rw [← hc₁, ← hc₂]
      congr 1
      rw [heq]
    · intro z _ hz
      have hz' : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z := by by_contra hn; exact hz (ite_eq_right hn)
      refine ⟨hz'.choose, Finset.mem_univ _, ?_, hz'.choose_spec⟩
      have hc : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (hz'.choose.1 : Site L) (slotPlane Lc hz'.choose.2)),
          h.choose = hz'.choose := by
        rw [hz'.choose_spec]; exact ⟨hz', rfl⟩
      rw [ite_eq_left hc, hz'.choose_spec]
      rw [ite_eq_left hz'] at hz
      exact hz
    · intro p _ hp
      have hc : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p := by
        by_contra hn; exact hp (ite_eq_right hn)
      rw [ite_eq_left hc, ite_eq_left hc.1]
  rw [hreindex, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- The cell law with its status, for branch subdensities absolutely continuous with respect to
`G`, is absolutely continuous with respect to (branch and status) ⊗ `G`. -/
private theorem pd_cellState_ac {m₁ m₂ G : Measure (CellCoord Lc)} [SFinite G]
    (h₁ : m₁ ≪ G) (h₂ : m₂ ≪ G) (st : Measure (ℝ × ℝ)) [SFinite st] :
    cellStateLaw (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st ≪
      ((st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        G).map (fun p => ((p.1.1, p.2), p.1.2)) := by
  rw [pd_cellState_eq, ← pd_Kc_eq]
  exact Measure.AbsolutelyContinuous.add_left
    (((h₁.map measurable_prodMk_left).prod Measure.AbsolutelyContinuous.rfl).add_right _)
    (((h₂.map measurable_prodMk_left).prod Measure.AbsolutelyContinuous.rfl).add_right' _)

/-- A translate of an absolutely continuous law is absolutely continuous. -/
private theorem pd_translate_ac {ν : Measure (Site L → ℝ)} (hν : ν ≪ volume) (a : Site L → ℝ) :
    ν.map (fun v => v + a) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (measurable_add_const a) hs]
  refine hν ?_
  rw [measure_preimage_add_right]
  exact h0

end StageLaw

/-- The stage law is absolutely continuous with respect to the image of (branch and status data)
⊗ (independent Gaussian cell coordinates and streets) under (selected potential plus used shifts,
strengths). -/
private theorem pd_stage_ac {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ}
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hτ0 : 0 < τ) (hT : 0 ≤ T) (A B : Finset (Site N))
    {s : ℝ} (hs : 0 ≤ s) :
    stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≪
      ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          (stageStatus χ M τ T n A B s c).map (Prod.mk true) +
            (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        ((Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
          Measure.pi fun _ : CellSlot (cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
          (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)))).map
        (fun p => (specAvg_sel N (cellSide M) (candPeriod M) c₀ p.2 +
          specAvg_shift N (cellSide M) (candPeriod M) c₀ p.1,
          specAvg_strength N (candPeriod M) c₀ (markProb M) p.1)) := by
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simpa using inv_pos.2 hM
  set G := Measure.pi fun _ : CellSlot (cellSide M) => g with hG
  set m₁ := (volume : Measure (CellCoord (cellSide M))).withDensity (fun y => ENNReal.ofReal
    (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) with hm₁
  set m₂ := (volume : Measure (CellCoord (cellSide M))).withDensity (fun y => ENNReal.ofReal
    (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) with hm₂
  have hcell : stdCellLaw χ M D₁ D₂ Db cc = m₁.map (Prod.mk true) + m₂.map (Prod.mk false) := by
    simp only [stdCellLaw, cellLaw, Measure.dirac_prod, hm₁, hm₂]
  have hvolG : (volume : Measure (CellCoord (cellSide M))) ≪ G := by
    rw [volume_pi]
    exact pd_pi_ac fun _ => gaussianReal_absolutelyContinuous' 0 hv
  have h₁ : m₁ ≪ G := (withDensity_absolutelyContinuous _ _).trans hvolG
  have h₂ : m₂ ≪ G := (withDensity_absolutelyContinuous _ _).trans hvolG
  set D : candSet N (candPeriod M) c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (stageStatus χ M τ T n A B s c).map (Prod.mk true) +
      (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c => by
    simp only [hD]; infer_instance
  set ζ : (Bool × (ℝ × ℝ)) × CellCoord (cellSide M) →
      (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) := fun p => ((p.1.1, p.2), p.1.2) with hζ
  have hζm : Measurable ζ := by fun_prop
  have hKfin : ∀ c, SigmaFinite (((D c).prod G).map ζ) := fun c => by
    have : IsFiniteMeasure (((D c).prod G).map ζ) := inferInstance
    infer_instance
  have hκfin : ∀ c : candSet N (candPeriod M) c₀, SigmaFinite
      (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)) := fun c => by
    have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
      unfold stdCellLaw cellLaw
      infer_instance
    unfold cellStateLaw
    infer_instance
  have hκK : ∀ c : candSet N (candPeriod M) c₀,
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c) ≪
        ((D c).prod G).map ζ := fun c => by
    rw [hcell]
    exact pd_cellState_ac h₁ h₂ _
  have heq : (Measure.pi fun c => ((D c).prod G).map ζ) =
      ((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
        fun q c => (((q.1 c).1, q.2 c), (q.1 c).2) := by
    rw [← Measure.pi_map_pi (fun c => hζm.aemeasurable),
      ← (measurePreserving_arrowProdEquivProdArrow _ _ _ D (fun _ => G)).symm.map_eq,
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl
  have hpi : (Measure.pi fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)) ≪
      ((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
        fun q c => (((q.1 c).1, q.2 c), (q.1 c).2) := heq ▸ pd_pi_ac hκK
  have hR : Measurable fun q : (candSet N (candPeriod M) c₀ → Bool × (ℝ × ℝ)) ×
      (candSet N (candPeriod M) c₀ → CellCoord (cellSide M)) =>
        fun c => (((q.1 c).1, q.2 c), (q.1 c).2) := by
    fun_prop
  set Gs := Measure.pi fun _ : Site N => g with hGs
  have hE := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  calc stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s =
      ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)).prod Gs).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) := rfl
    _ ≪ ((((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
          fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)).prod Gs).map
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) :=
        (hpi.prod Measure.AbsolutelyContinuous.rfl).map hE
    _ = _ := by
        have e1 : (((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
            fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)).prod Gs =
            (((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).prod
              Gs).map (Prod.map (fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)) id) := by
          conv_lhs => rw [← Measure.map_id (μ := Gs)]
          exact Measure.map_prod_map _ _ hR measurable_id
        rw [e1, ← (measurePreserving_prodAssoc (Measure.pi D)
          (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G) Gs).symm.map_eq,
          Measure.map_map (hR.prodMap measurable_id) (MeasurableEquiv.measurable _),
          Measure.map_map hE ((hR.prodMap measurable_id).comp (MeasurableEquiv.measurable _))]
        congr 1
        funext p
        exact pd_exposedMap_rep (markProb M) p.1 p.2.1 p.2.2

/-- Almost surely under the stage law the strengths are nonnegative, a positive strength lies on
the grid `σ(τ + (1 - τ)(n - a)/n)`, and the argument with extra strengths `P` is invertible. -/
theorem stage_good {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {s : ℝ}
    (hs : 0 ≤ s) (E : ℝ) (P : Site N → ℝ) :
    ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s, (∀ x, 0 ≤ w.2 x) ∧
      (∀ c, 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) ∧
      IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det := by
  classical
  have hσ : 0 < markProb M := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simpa using inv_pos.2 hM
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  -- the grid of relative strengths
  set Gr : Set ℝ := {t | t = 0 ∨ ∃ a : ℕ, a ≤ n ∧ t = τ + (1 - τ) / n * ((n : ℝ) - a)} with hGr
  have hGrfin : Gr.Finite := by
    refine (Finset.finite_toSet (insert (0 : ℝ) ((Finset.range (n + 1)).image
      fun a : ℕ => τ + (1 - τ) / n * ((n : ℝ) - a)))).subset ?_
    rintro t (h | ⟨a, ha, rfl⟩)
    · simp [h]
    · simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
        Set.mem_image, Set.mem_Iio]
      exact Or.inr ⟨a, by omega, rfl⟩
  have hGrm : MeasurableSet Gr := hGrfin.measurableSet
  have hGr0 : ∀ t ∈ Gr, 0 ≤ t := by
    rintro t (h | ⟨a, ha, rfl⟩)
    · rw [h]
    · have : (a : ℝ) ≤ n := by exact_mod_cast ha
      exact add_nonneg hτ0.le (mul_nonneg (div_nonneg (by linarith) hn'.le) (by linarith))
  -- the statuses lie on the grid
  have hS : MeasurableSet {p : ℝ × ℝ | ¬ p.1 ∈ Gr} := (hGrm.preimage measurable_fst).compl
  have hclock : ∀ u, ∀ᵐ p ∂clockStatus χ (shiftCut M) (markProb M) τ n u, p.1 ∈ Gr := fun u => by
    rw [ae_iff]
    unfold clockStatus
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun A' _ => ?_
    rw [smul_apply, Measure.map_apply (by fun_prop) hS, smul_eq_mul]
    have hA' : A'.card ≤ n := by simpa using Finset.card_le_univ A'
    have hpre : (fun y : Fin n → ℝ => (τ + (1 - τ) / n * ((n : ℝ) - A'.card), ∑ k, y k)) ⁻¹'
        {p : ℝ × ℝ | ¬ p.1 ∈ Gr} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Or.inr ⟨A'.card, hA', rfl⟩
    rw [hpre, measure_empty, mul_zero]
  have hcomp : ∀ᵐ p ∂completeStatus χ (shiftCut M) (markProb M) τ n, p.1 ∈ Gr := by
    rw [ae_iff]
    unfold completeStatus
    rw [Measure.map_apply (by fun_prop) hS]
    have hpre : (fun y : Fin (n + 1) → ℝ => ((0 : ℝ), ∑ k, y k)) ⁻¹'
        {p : ℝ × ℝ | ¬ p.1 ∈ Gr} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Or.inl rfl
    rw [hpre, measure_empty]
  have hstat : ∀ c, ∀ᵐ p ∂stageStatus χ M τ T n A B s c, p.1 ∈ Gr := fun c => by
    unfold stageStatus
    split_ifs
    · exact hclock T
    · exact hclock (T + s)
    · exact hcomp
  set D : candSet N (candPeriod M) c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (stageStatus χ M τ T n A B s c).map (Prod.mk true) +
      (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c => by
    simp only [hD]; infer_instance
  have hset : MeasurableSet {x : Bool × (ℝ × ℝ) | x.2.1 ∈ Gr} :=
    hGrm.preimage (measurable_fst.comp measurable_snd)
  have hDc : ∀ c, ∀ᵐ x ∂D c, x.2.1 ∈ Gr := fun c => by
    rw [ae_add_measure_iff]
    constructor
    · rw [ae_map_iff measurable_prodMk_left.aemeasurable hset]
      exact hstat c
    · rw [ae_map_iff measurable_prodMk_left.aemeasurable hset]
      exact (pd_ae_dirac _).mono fun x hx => by rw [hx]; exact Or.inl rfl
  have hd : ∀ᵐ d ∂Measure.pi D, ∀ c, (d c).2.1 ∈ Gr :=
    ae_all_iff.2 fun c => (Measure.quasiMeasurePreserving_eval D c).ae (hDc c)
  -- the good set is measurable
  have hA : ∀ k l, Measurable fun w : Sample N =>
      scatArg (torusHam N w.1) (w.2 + P) E 0 k l := by
    intro k l
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> fun_prop
  have hTfin : ∀ c : Site N, MeasurableSet {w : Sample N | 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
      w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} := fun c => by
    have hT : MeasurableSet {r : ℝ | ∃ a : ℕ, a ≤ n ∧
        r = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} := by
      refine Set.Finite.measurableSet ((Finset.finite_toSet ((Finset.range (n + 1)).image
        fun a : ℕ => markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a)))).subset ?_)
      rintro r ⟨a, ha, rfl⟩
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨a, by omega, rfl⟩
    have hm : Measurable fun w : Sample N => w.2 c := (measurable_pi_apply c).comp measurable_snd
    have : {w : Sample N | 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} =
        {w : Sample N | 0 < w.2 c}ᶜ ∪ (fun w : Sample N => w.2 c) ⁻¹'
          {r : ℝ | ∃ a : ℕ, a ≤ n ∧ r = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]
      tauto
    rw [this]
    exact (measurableSet_lt measurable_const hm).compl.union (hm hT)
  have hQm : MeasurableSet {w : Sample N | (∀ x, 0 ≤ w.2 x) ∧
      (∀ c, 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) ∧
      IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det} := by
    rw [Set.ofPred_and, Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x =>
        measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter hTfin
    · simp only [isUnit_iff_ne_zero]
      exact pd_meas_det hA (measurableSet_singleton 0).compl
  -- transfer through the representation
  have hac := pd_stage_ac hχ hM D₁ D₂ Db cc c₀ hτ1 hn hτ0 hT A B hs
  have hΛ : Measurable fun p : (candSet N (candPeriod M) c₀ → Bool × (ℝ × ℝ)) ×
      ((candSet N (candPeriod M) c₀ → CellCoord (cellSide M)) × (Site N → ℝ)) =>
      (specAvg_sel N (cellSide M) (candPeriod M) c₀ p.2 +
        specAvg_shift N (cellSide M) (candPeriod M) c₀ p.1,
        specAvg_strength N (candPeriod M) c₀ (markProb M) p.1) :=
    ((pd_sel_meas.comp measurable_snd).add (pd_shift_meas.comp measurable_fst)).prodMk
      ((pd_strength_meas _).comp measurable_fst)
  refine Filter.Eventually.filter_mono hac.ae_le ?_
  rw [ae_map_iff hΛ.aemeasurable hQm]
  refine (Measure.ae_prod_iff_ae_ae (hΛ hQm)).2 ?_
  filter_upwards [hd] with d hd
  -- the strengths of the branch and status data
  have hstr0 : ∀ x, 0 ≤ specAvg_strength N (candPeriod M) c₀ (markProb M) d x := fun x => by
    simp only [specAvg_strength]
    split_ifs with h1 h2
    · exact mul_nonneg hσ.le (hGr0 _ (hd _))
    · exact le_rfl
    · exact le_rfl
  have hstrg : ∀ c, 0 < specAvg_strength N (candPeriod M) c₀ (markProb M) d c →
      ∃ a : ℕ, a ≤ n ∧ specAvg_strength N (candPeriod M) c₀ (markProb M) d c =
        markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a)) := fun c hc => by
    simp only [specAvg_strength] at hc ⊢
    split_ifs at hc ⊢ with h1 h2
    · rcases hd ⟨c, h1⟩ with h | ⟨a, ha, he⟩
      · rw [h, mul_zero] at hc
        exact absurd hc (lt_irrefl 0)
      · exact ⟨a, ha, by rw [he]⟩
    · exact absurd hc (lt_irrefl 0)
    · exact absurd hc (lt_irrefl 0)
  -- the argument is invertible for almost every Gaussian potential
  have hsel := pd_sel_map (L := N) (Lc := cellSide M) (P := candPeriod M) (c₀ := c₀) g
  have hgv : (Measure.pi fun _ : Site N => g) ≪ volume := by
    rw [volume_pi]
    exact pd_pi_ac fun _ => gaussianReal_absolutelyContinuous 0 hv
  have hac2 : ((((Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
      Measure.pi fun _ : CellSlot (cellSide M) => g).prod
        (Measure.pi fun _ : Site N => g)).map (specAvg_sel N (cellSide M) (candPeriod M) c₀)).map
      fun v => v + specAvg_shift N (cellSide M) (candPeriod M) c₀ d) ≪ volume := by
    rw [hsel]
    exact pd_translate_ac hgv _
  have hU := scatArg_ae_isUnit ((hopping N).map Complex.re)
    (specAvg_strength N (candPeriod M) c₀ (markProb M) d + P) E hac2
  have hU' := ae_of_ae_map pd_sel_meas.aemeasurable
    (ae_of_ae_map (measurable_add_const _).aemeasurable hU)
  filter_upwards [hU'] with q hq
  exact ⟨hstr0, fun c hc => hstrg c hc, hq⟩

/-- The data energy depends only on the entries off the diagonal. -/
private theorem pd_dataEnergy_congr {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} (x : ι → ℝ)
    (h : ∀ u v, u ≠ v → A u v = B u v) : dataEnergy A x = dataEnergy B x := by
  unfold dataEnergy
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv
    simp
  · rw [h u v huv]

/-- Matrices that agree off the entry `(c, c)` have port transforms at `j ≠ c` that agree off
`(c, c)`. -/
private theorem pd_redheffer_congr {ι : Type*} [DecidableEq ι] {A B : Matrix ι ι ℂ} {c j : ι}
    (hcj : c ≠ j) (z : ℂ) (h : ∀ u v, ¬(u = c ∧ v = c) → A u v = B u v) (u v : ι)
    (huv : ¬(u = c ∧ v = c)) : redheffer A j z u v = redheffer B j z u v := by
  have hjv : ∀ v, A j v = B j v := fun v => h j v fun h' => hcj h'.1.symm
  have huj : ∀ u, A u j = B u j := fun u => h u j fun h' => hcj h'.2.symm
  simp only [redheffer, hjv, huj, h u v huv]

/-- The energy of data `x` after the port transform at `j` of the scattering matrix of a sample
with extra strengths `P`. -/
def passDrift_energy (E : ℝ) (P : Site N → ℝ) (j : Site N) (z : ℂ) (x : Site N → ℝ)
    (w : Sample N) : ℝ≥0∞ :=
  ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z) x)

/-- The entries of the scattering matrix of a sample with extra strengths `P` are measurable. -/
private theorem pd_scat_meas (E : ℝ) (P : Site N → ℝ) (u v : Site N) :
    Measurable fun w : Sample N => scatMatrix (torusHam N w.1) (w.2 + P) E 0 u v := by
  simp_rw [pd_scat_apply]
  have hA : ∀ k l, Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + P) E 0 k l := by
    intro k l
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> fun_prop
  have hG := pd_meas_inv hA u v
  have hsq : ∀ x, Measurable fun w : Sample N => (((Real.sqrt ((w.2 + P) x)) : ℝ) : ℂ) :=
    fun x => Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
  exact measurable_const.add (measurable_const.mul (((hsq u).mul hG).mul (hsq v)))

/-- The energy after the port transform is measurable in the sample. -/
private theorem pd_energy_meas (E : ℝ) (P : Site N → ℝ) (j : Site N) (z : ℂ) (x : Site N → ℝ) :
    Measurable fun w : Sample N =>
      dataEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z) x :=
  pd_dataEnergy_meas (pd_redheffer_meas (pd_scat_meas E P) j (z := fun _ => z) measurable_const) x

/-- The clipped energies `min(V, d(S(z), f))` and `min(V, A_R(S(z)))` of the probed matrix after
the port transform at `j` are measurable in the sample. -/
theorem probedPort_measurable (E γ : ℝ) (i j : Site N) (z : ℂ) (f : Site N → ℝ)
    (R : Finset (Site N)) :
    Measurable (fun v : Sample N => min ((N : ℝ) ^ 2)
      (dataEnergy (redheffer (probedScat N E γ i j v) j z) f)) ∧
    Measurable (fun v : Sample N => min ((N : ℝ) ^ 2)
      (blockEnergy (redheffer (probedScat N E γ i j v) j z) R)) := by
  exact ⟨measurable_const.min (pd_energy_meas E (probeVec i j γ) j z f),
    measurable_const.min ((pd_energy_meas E (probeVec i j γ) j z
      (fun x => if x ∈ R then 1 else 0)).div_const 2)⟩

/-- The closure of the last piece of strength `a_c` at a root `c ≠ j` with a Haar shift, after
the port transform at `j`: almost surely the new argument is invertible, and the energy does not
rise in mean. -/
private theorem pd_step_full (v s : Site N → ℝ) (hs : ∀ x, 0 ≤ s x) (E : ℝ)
    (hinv : IsUnit (scatArg (torusHam N v) s E 0).det) (c : Site N) (hc : 0 < s c) {j : Site N}
    (hjc : j ≠ c) {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ) :
    (∀ᵐ y ∂cauchyMeasure 0 (s c).toNNReal,
      IsUnit (scatArg (torusHam N (v + (Pi.single c y : Site N → ℝ)))
        (Function.update s c 0) E 0).det) ∧
      ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N
          (v + (Pi.single c y : Site N → ℝ))) (Function.update s c 0) E 0) j z) f)
          ∂cauchyMeasure 0 (s c).toNNReal ≤
        ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N v) s E 0) j z) f) := by
  have hH := pd_torusHam_transpose v
  have hS := scatMatrix_mem_unitaryGroup hH hs E hinv
  have hsym := scatMatrix_transpose hH s E 0
  have hU := redheffer_mem_unitaryGroup hS j hz
  have hUs := redheffer_transpose hsym j z
  have key : ∀ᵐ y ∂cauchyMeasure 0 (s c).toNNReal, IsUnit (scatArg (torusHam N
      (v + (Pi.single c y : Site N → ℝ))) (Function.update s c 0) E 0).det ∧
      dataEnergy (redheffer (scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ)))
          (Function.update s c 0) E 0) j z) f =
        dataEnergy (redheffer (redheffer (scatMatrix (torusHam N v) s E 0) j z) c
          (closePhase (s c) y)) f := by
    filter_upwards [pd_ae_feedback hc (scatMatrix (torusHam N v) s E 0 c c)] with y hy
    obtain ⟨h1, h2, -⟩ := closeLast_scat (torusHam N v) hH s hs E c hc y hinv hy
    rw [pd_torusHam_single]
    refine ⟨h1, ?_⟩
    rw [← redheffer_comm hS (Ne.symm hjc) (norm_closePhase hc y) hy hz]
    exact pd_dataEnergy_congr f fun u w huw =>
      pd_redheffer_congr (Ne.symm hjc) z h2 u w fun h' => huw (h'.1.trans h'.2.symm)
  refine ⟨key.mono fun y hy => hy.1, ?_⟩
  calc _ = ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer (redheffer (scatMatrix (torusHam N v) s
          E 0) j z) c (closePhase (s c) y)) f) ∂cauchyMeasure 0 (s c).toNNReal :=
        lintegral_congr_ae (key.mono fun y hy => by rw [hy.2])
    _ ≤ _ := pd_haar_lintegral hU hUs f c hc

/-- The closure of a piece of strength `b < a_c` at a root `c ≠ j` (the rank-one identity (37.4)
on one ordinary copy), after the port transform at `j`: almost surely in the shift the new
argument is invertible and the energy is at most the energy after the copy-level closure of the
copy matrix of `S(z)` with copy fraction `b/a_c`. -/
private theorem pd_part_key (v s : Site N → ℝ) (hs : ∀ x, 0 ≤ s x) (E : ℝ)
    (hinv : IsUnit (scatArg (torusHam N v) s E 0).det) (c : Site N) {b : ℝ} (hb : 0 < b)
    (hbc : b < s c) {j : Site N} (hjc : j ≠ c) {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ) :
    ∀ᵐ y ∂cauchyMeasure 0 b.toNNReal,
      IsUnit (scatArg (torusHam N (v + (Pi.single c y : Site N → ℝ)))
        (Function.update s c (s c - b)) E 0).det ∧
      dataEnergy (redheffer (scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ)))
          (Function.update s c (s c - b)) E 0) j z) f ≤
        dataEnergy (redheffer (copyMatrix (1 - b / s c)
          (Finset.univ.filter fun p : Site N × Fin 1 => p.1 ≠ c)
          (redheffer (scatMatrix (torusHam N v) s E 0) j z)) (c, some 0) (closePhase b y))
          (fun p => f p.1) := by
  classical
  have hr0 : 0 < s c := hb.trans hbc
  set τ' : ℝ := 1 - b / s c with hτ'
  have hbr : b / s c < 1 := (div_lt_one hr0).2 hbc
  have hbr0 : 0 < b / s c := div_pos hb hr0
  have hτ0 : 0 < τ' := by rw [hτ']; linarith
  have hτ1 : τ' < 1 := by rw [hτ']; linarith
  set A₀ : Finset (Site N × Fin 1) := Finset.univ.filter fun p => p.1 ≠ c with hA₀
  set σ' : Site N → ℝ := fun x => if x = c then s c else s x / τ' with hσ'
  set ycp : ℝ → Site N × Fin 1 → ℝ := fun y p => if p.1 = c then y / s c else 0 with hycp
  have hnot : ((c, (0 : Fin 1)) : Site N × Fin 1) ∉ A₀ := by simp [hA₀]
  have hopen : ∀ x, openCount A₀ x = if x = c then 1 else 0 := fun x => by
    unfold openCount
    by_cases hx : x = c <;> simp [hx, hA₀]
  have hopen' : ∀ x, openCount (insert (c, (0 : Fin 1)) A₀) x = 0 := fun x => by
    unfold openCount
    by_cases hx : x = c
    · subst hx
      simp [hA₀, Subsingleton.elim _ (0 : Fin 1)]
    · simp [hx, hA₀]
  have hbeta : copyBeta τ' 1 = b / s c := by simp [copyBeta, hτ']
  have hdiag0 : ∀ y, (fun x => ∑ k : Fin 1, if (x, k) ∈ A₀ then σ' x * ycp y (x, k) else 0) =
      0 := fun y => by
    funext x
    by_cases hx : x = c <;> simp [hx, hA₀, hycp]
  have hdiag1 : ∀ y, (fun x => ∑ k : Fin 1, if (x, k) ∈ insert (c, (0 : Fin 1)) A₀ then
      σ' x * ycp y (x, k) else 0) = (Pi.single c y : Site N → ℝ) := fun y => by
    funext x
    by_cases hx : x = c
    · subst hx
      simp [hA₀, hycp, hσ', Subsingleton.elim _ (0 : Fin 1)]
      field_simp
    · simp [hx, hA₀, hycp]
  have hHam : ∀ y, physHam (torusHam N v) σ' A₀ (ycp y) = torusHam N v := fun y => by
    rw [physHam, hdiag0]
    exact add_eq_left.2 (Matrix.diagonal_eq_zero.2 rfl)
  have hHam' : ∀ y, physHam (torusHam N v) σ' (insert (c, (0 : Fin 1)) A₀) (ycp y) =
      torusHam N (v + (Pi.single c y : Site N → ℝ)) := fun y => by
    rw [physHam, hdiag1, pd_torusHam_single]
  have hAbs : physAbsorb σ' τ' A₀ = s := by
    funext x
    simp only [physAbsorb, copyT, hopen, hbeta, hσ']
    by_cases hx : x = c
    · subst hx
      simp only [ite_true, Nat.cast_one, mul_one]
      rw [hτ']
      field_simp
      ring
    · simp only [hx, ite_false, Nat.cast_zero, mul_zero, add_zero]
      field_simp
  have hAbs' : physAbsorb σ' τ' (insert (c, (0 : Fin 1)) A₀) =
      Function.update s c (s c - b) := by
    funext x
    simp only [physAbsorb, copyT, hopen', Nat.cast_zero, mul_zero, add_zero, hσ']
    by_cases hx : x = c
    · subst hx
      simp only [ite_true, Function.update_self]
      rw [hτ']
      field_simp
    · simp only [hx, ite_false, Function.update_of_ne hx]
      field_simp
  have hphase : ∀ y, closePhase (copyBeta τ' 1) (ycp y (c, 0)) = closePhase b y := fun y => by
    have hr' : (s c : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp only [closePhase, hbeta, hycp, ite_true]
    push_cast
    have hden : (y : ℂ) - b * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [div_eq_div_iff (fun h => hden (by
      have : ((y : ℂ) / s c - b / s c * Complex.I) * s c = 0 := by rw [h, zero_mul]
      rw [← this]; field_simp)) hden]
    field_simp
  have hH := pd_torusHam_transpose v
  set S := scatMatrix (torusHam N v) s E 0 with hSdef
  have hS : S ∈ unitaryGroup (Site N) ℂ := scatMatrix_mem_unitaryGroup hH hs E hinv
  set Sc := copyMatrix τ' A₀ S with hSc
  have hself := copyMatrix_self hτ0 hτ1.le one_pos hnot S
  have hphys : ∀ y, physCopyState (torusHam N v) σ' τ' A₀ (ycp y) E = S := fun y => by
    unfold physCopyState
    rw [hHam, hAbs]
  have hnew : ∀ y, physCopyState (torusHam N v) σ' τ' (insert (c, (0 : Fin 1)) A₀) (ycp y) E =
      scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ))) (Function.update s c (s c - b))
        E 0 := fun y => by
    unfold physCopyState
    rw [hHam', hAbs']
  have hσc : 0 < σ' c := by simp [hσ', hr0]
  have hmem : ((c, (0 : Fin 1)) : Site N × Fin 1) ∈ insert (c, (0 : Fin 1)) A₀ :=
    Finset.mem_insert_self _ _
  have hT : copyT τ' A₀ c = 1 := by
    simp only [copyT, hopen, ite_true, Nat.cast_one, mul_one, hbeta]
    rw [hτ']
    ring
  have hp : copyP τ' A₀ c = b / s c := by
    rw [copyP, hT, hbeta, div_one]
  have hp0 : 0 < copyP τ' A₀ c := by rw [hp]; exact hbr0
  have hp1 : copyP τ' A₀ c < 1 := by rw [hp]; exact hbr
  set U := redheffer S j z with hUdef
  have hselfU := copyMatrix_self hτ0 hτ1.le one_pos hnot U
  have hsub : ∀ T : Matrix (Site N) (Site N) ℂ, (T - 1) c c = T c c - 1 := fun T => by
    simp [Matrix.sub_apply]
  filter_upwards [pd_ae_feedback hb (Sc (c, some 0) (c, some 0))] with y hy
  have hinv' : IsUnit (scatArg (physHam (torusHam N v) σ' A₀ (ycp y))
      (physAbsorb σ' τ' A₀) E 0).det := by
    rw [hHam, hAbs]; exact hinv
  have hd : 1 - closePhase (copyBeta τ' 1) (ycp y (c, 0)) *
      (1 + (copyP τ' A₀ c : ℂ) * (physCopyState (torusHam N v) σ' τ' A₀ (ycp y) E - 1) c c) ≠
        0 := by
    rw [hphase, hphys, ← hself]
    exact hy
  obtain ⟨h1, h2⟩ := physCopyState_insert hτ0 hτ1 one_pos hσc hnot (ycp y) E hinv' hd
  rw [hHam', hAbs'] at h1
  refine ⟨h1, ?_⟩
  rw [hphys, hphase] at h2
  rw [← hnew y, h2, hsub]
  have hdd : 1 - (1 + (copyP τ' A₀ c : ℂ) * (S c c - 1)) * closePhase b y ≠ 0 := by
    rw [mul_comm (1 + (copyP τ' A₀ c : ℂ) * (S c c - 1)), ← hsub, ← hself]
    exact hy
  rw [aggClose_port hS (Ne.symm hjc) hp0 hp1 (norm_closePhase hb y) hdd hz,
    ← dataEnergy_copyMatrix hτ0 hτ1.le one_pos (insert (c, (0 : Fin 1)) A₀)]
  refine pd_dataEnergy_mono _ fun u w => ?_
  by_cases hu : u = (c, some 0)
  · have h0 : ‖copyMatrix τ' (insert (c, (0 : Fin 1)) A₀) (1 + closeAggregate U (copyP τ' A₀ c) c
        (closeGamma (1 + (copyP τ' A₀ c : ℂ) * (U c c - 1)) (closePhase b y))) u w‖ ^ 2 *
        (f u.1 - f w.1) ^ 2 = 0 := by
      rw [hu, pd_copyMatrix_closed_row τ' hmem]
      split_ifs with h
      · rw [← h]; simp
      · simp
    rw [h0]
    positivity
  by_cases hw : w = (c, some 0)
  · have h0 : ‖copyMatrix τ' (insert (c, (0 : Fin 1)) A₀) (1 + closeAggregate U (copyP τ' A₀ c) c
        (closeGamma (1 + (copyP τ' A₀ c : ℂ) * (U c c - 1)) (closePhase b y))) u w‖ ^ 2 *
        (f u.1 - f w.1) ^ 2 = 0 := by
      rw [hw, pd_copyMatrix_closed_col τ' hmem]
      split_ifs with h
      · rw [h]; simp
      · simp
    rw [h0]
    positivity
  rw [← hsub, ← hselfU, copyMatrix_close hτ0 hτ1 one_pos hnot U (closePhase b y) hu hw]

/-- The closure of a piece of strength `b < a_c` at a root `c ≠ j` with a Haar shift, after the
port transform at `j`: almost surely the new argument is invertible, and the energy does not rise
in mean. -/
private theorem pd_step_part (v s : Site N → ℝ) (hs : ∀ x, 0 ≤ s x) (E : ℝ)
    (hinv : IsUnit (scatArg (torusHam N v) s E 0).det) (c : Site N) {b : ℝ} (hb : 0 < b)
    (hbc : b < s c) {j : Site N} (hjc : j ≠ c) {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ) :
    (∀ᵐ y ∂cauchyMeasure 0 b.toNNReal,
      IsUnit (scatArg (torusHam N (v + (Pi.single c y : Site N → ℝ)))
        (Function.update s c (s c - b)) E 0).det) ∧
      ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N
          (v + (Pi.single c y : Site N → ℝ))) (Function.update s c (s c - b)) E 0) j z) f)
          ∂cauchyMeasure 0 b.toNNReal ≤
        ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N v) s E 0) j z) f) := by
  have key := pd_part_key v s hs E hinv c hb hbc hjc hz f
  have hr0 : 0 < s c := hb.trans hbc
  have hτ0 : 0 < 1 - b / s c := by have := (div_lt_one hr0).2 hbc; linarith
  have hτ1 : 1 - b / s c < 1 := by have := div_pos hb hr0; linarith
  have hH := pd_torusHam_transpose v
  have hS := scatMatrix_mem_unitaryGroup hH hs E hinv
  have hsym := scatMatrix_transpose hH s E 0
  have hU := redheffer_mem_unitaryGroup hS j hz
  have hUs := redheffer_transpose hsym j z
  have hScu := copyMatrix_mem_unitaryGroup hτ0 hτ1.le one_pos
    (Finset.univ.filter fun p : Site N × Fin 1 => p.1 ≠ c) hU
  have hScs := copyMatrix_transpose (1 - b / s c)
    (Finset.univ.filter fun p : Site N × Fin 1 => p.1 ≠ c) hUs
  refine ⟨key.mono fun y hy => hy.1, ?_⟩
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer (copyMatrix (1 - b / s c)
          (Finset.univ.filter fun p : Site N × Fin 1 => p.1 ≠ c)
          (redheffer (scatMatrix (torusHam N v) s E 0) j z)) (c, some 0) (closePhase b y))
          (fun p => f p.1)) ∂cauchyMeasure 0 b.toNNReal :=
        lintegral_mono_ae (key.mono fun y hy => ENNReal.ofReal_le_ofReal hy.2)
    _ ≤ _ := pd_haar_lintegral hScu hScs _ _ hb
    _ = _ := by rw [dataEnergy_copyMatrix hτ0 hτ1.le one_pos]

/-- The closure of all pieces of a root `c ≠ j` of strength `a_c = kb₀ + b₁` with independent
Haar shifts, after the port transform at `j`: for a measurable `Φ` of the total shift bounded by
the energy after the closure whenever the argument is invertible there, the mean of `Φ` is at
most the energy before. -/
private theorem pd_block (E : ℝ) {j : Site N} {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ)
    (c : Site N) (hjc : j ≠ c) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    ∀ (k : ℕ) (v s : Site N → ℝ), (∀ x, 0 ≤ s x) →
    IsUnit (scatArg (torusHam N v) s E 0).det → s c = k * b₀ + b₁ →
    ∀ Φ : ℝ → ℝ≥0∞, Measurable Φ →
    (∀ Y, IsUnit (scatArg (torusHam N (v + (Pi.single c Y : Site N → ℝ)))
        (Function.update s c 0) E 0).det →
      Φ Y ≤ ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N
        (v + (Pi.single c Y : Site N → ℝ))) (Function.update s c 0) E 0) j z) f)) →
    ∫⁻ y, Φ ((∑ i, y.1 i) + y.2) ∂((Measure.pi fun _ : Fin k => cauchyMeasure 0 b₀.toNNReal).prod
        (cauchyMeasure 0 b₁.toNNReal)) ≤
      ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N v) s E 0) j z) f)
  | 0, v, s, hs, hinv, hsc, Φ, hΦ, hbd => by
    have hsc' : s c = b₁ := by simpa using hsc
    rw [Measure.pi_of_empty, lintegral_prod (fun y : (Fin 0 → ℝ) × ℝ => Φ ((∑ i, y.1 i) + y.2))
      (hΦ.comp (by fun_prop)).aemeasurable, lintegral_dirac]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    obtain ⟨h1, h2⟩ := pd_step_full v s hs E hinv c (hsc' ▸ hb₁) hjc hz f
    rw [hsc'] at h1 h2
    exact (lintegral_mono_ae (h1.mono fun Y hY => hbd Y hY)).trans h2
  | k + 1, v, s, hs, hinv, hsc, Φ, hΦ, hbd => by
    have hbc : b₀ < s c := by
      rw [hsc]; push_cast
      have : 0 ≤ (k : ℝ) * b₀ := mul_nonneg (Nat.cast_nonneg _) hb₀.le
      nlinarith
    set Z := cauchyMeasure 0 b₁.toNNReal
    set C := cauchyMeasure 0 b₀.toNNReal
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hF : Measurable fun y : (Fin (k + 1) → ℝ) × ℝ => Φ ((∑ i, y.1 i) + y.2) :=
      hΦ.comp (by fun_prop)
    have hI : Measurable fun y1 : Fin (k + 1) → ℝ => ∫⁻ y2, Φ ((∑ i, y1 i) + y2) ∂Z :=
      hF.lintegral_prod_right'
    have hLHS : ∫⁻ y, Φ ((∑ i, y.1 i) + y.2)
        ∂((Measure.pi fun _ : Fin (k + 1) => C).prod Z) =
        ∫⁻ y0, ∫⁻ y, Φ (y0 + ((∑ i, y.1 i) + y.2))
          ∂((Measure.pi fun _ : Fin k => C).prod Z) ∂C := by
      rw [lintegral_prod _ hF.aemeasurable,
        ← (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => C) 0).symm.map_eq,
        lintegral_map hI e.symm.measurable,
        lintegral_prod (fun q : ℝ × (Fin k → ℝ) => ∫⁻ y2, Φ ((∑ i, e.symm q i) + y2) ∂Z)
          (hI.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun y0 => ?_
      rw [lintegral_prod (fun y : (Fin k → ℝ) × ℝ => Φ (y0 + ((∑ i, y.1 i) + y.2)))
        ((hΦ.comp (by fun_prop :
        Measurable fun y : (Fin k → ℝ) × ℝ => y0 + ((∑ i, y.1 i) + y.2)))).aemeasurable]
      refine lintegral_congr fun y' => lintegral_congr fun y2 => ?_
      congr 1
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero', Fin.sum_cons]
      ring
    rw [hLHS]
    obtain ⟨h1, h2⟩ := pd_step_part v s hs E hinv c hb₀ hbc hjc hz f
    refine (lintegral_mono_ae (h1.mono fun y0 hy0 => ?_)).trans h2
    have hs₁ : ∀ x, 0 ≤ Function.update s c (s c - b₀) x := fun x => by
      by_cases hx : x = c
      · subst hx; simp only [Function.update_self]; linarith
      · rw [Function.update_of_ne hx]; exact hs x
    refine pd_block E hz f c hjc hb₀ hb₁ k (v + (Pi.single c y0 : Site N → ℝ))
      (Function.update s c (s c - b₀)) hs₁ hy0
      (by simp only [Function.update_self, hsc]; push_cast; ring)
      (fun Y => Φ (y0 + Y)) (hΦ.comp (measurable_const.add measurable_id)) fun Y hY => ?_
    have hv : v + (Pi.single c y0 : Site N → ℝ) + (Pi.single c Y : Site N → ℝ) =
        v + (Pi.single c (y0 + Y) : Site N → ℝ) := by
      rw [add_assoc, ← Pi.single_add]
    rw [hv, Function.update_idem] at hY ⊢
    exact hbd (y0 + Y) hY

/-- The closure kernel with probability piece laws is a probability kernel. -/
private theorem pd_closeKernel_prob (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (σ τ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    IsProbabilityMeasure (closeKernel piece σ τ n p) := by
  unfold closeKernel
  infer_instance

/-- The Haar closure of the roots of `B` listed in `L` does not raise the energy after the port
transform at `j ∉ B` in mean, at a sample with nonnegative strengths and invertible argument whose
roots to close have strengths on the grid `σ(τ + (1 - τ)(n - a)/n)` of the pieces. -/
private theorem pd_sites {M τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n)
    (B : Finset (Site N)) (E : ℝ) {P : Site N → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (hPB : ∀ c ∈ B, P c = 0) {j : Site N} (hj : j ∉ B) {z : ℂ} (hz : ‖z‖ < 1)
    (f : Site N → ℝ) :
    ∀ (L : List (Site N)), L.Nodup → ∀ w : Sample N, (∀ x, 0 ≤ w.2 x) →
    IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det →
    (∀ c ∈ L, c ∈ B → 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
      w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) →
    ∫⁻ u, passDrift_energy E P j z f (haar_map (markProb M) w u)
        ∂Measure.pi (haar_ker M τ n B L w) ≤
      passDrift_energy E P j z f w
  | [], _, w, _, _, _ => by
    have hσ : 0 < markProb M := Real.exp_pos _
    have hk : ∀ c, haar_ker M τ n B [] w c = Measure.dirac (w.2 c / markProb M, 0) := fun c => by
      simp [haar_ker]
    have : ∀ c, IsProbabilityMeasure (haar_ker M τ n B [] w c) := fun c => by
      rw [hk]; infer_instance
    have hae : ∀ᵐ u ∂Measure.pi (haar_ker M τ n B [] w),
        u = fun c => (w.2 c / markProb M, (0 : ℝ)) := by
      have h1 : ∀ c, ∀ᵐ u ∂Measure.pi (haar_ker M τ n B [] w),
          u c = (w.2 c / markProb M, (0 : ℝ)) := fun c =>
        pd_pi_ae_eval (haar_ker M τ n B [] w) c (p := fun x => x = (w.2 c / markProb M, (0 : ℝ)))
          (by rw [hk]; exact pd_ae_dirac _)
      filter_upwards [ae_all_iff.2 h1] with u hu
      exact funext hu
    have hmap : haar_map (markProb M) w (fun c => (w.2 c / markProb M, (0 : ℝ))) = w := by
      refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
      · simp [haar_map]
      · simp only [haar_map]
        field_simp
    rw [lintegral_congr_ae (g := fun _ => passDrift_energy E P j z f (haar_map (markProb M) w
      (fun c => (w.2 c / markProb M, (0 : ℝ))))) (hae.mono fun u hu => by rw [hu]),
      lintegral_const, measure_univ, mul_one, hmap]
  | a :: L, hL, w, hw, hinv, hgrid => by
    have hσ : 0 < markProb M := Real.exp_pos _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨haL, hL'⟩ := List.nodup_cons.1 hL
    have hpc : ∀ b, IsProbabilityMeasure (pieceCauchy b) := fun b => by
      unfold pieceCauchy; infer_instance
    have hkp : ∀ (L' : List (Site N)) (w' : Sample N) c,
        IsProbabilityMeasure (haar_ker M τ n B L' w' c) := fun L' w' c => by
      unfold haar_ker
      split_ifs
      · exact pd_closeKernel_prob pieceCauchy _ _ _ _
      · infer_instance
    have hFm : ∀ w' : Sample N, Measurable fun u : Site N → ℝ × ℝ =>
        passDrift_energy E P j z f (haar_map (markProb M) w' u) := fun w' =>
      ENNReal.measurable_ofReal.comp ((pd_energy_meas E P j z f).comp
        (by unfold haar_map; fun_prop))
    by_cases hact : a ∈ B ∧ 0 < w.2 a
    swap
    · have hker : haar_ker M τ n B (a :: L) w = haar_ker M τ n B L w := by
        funext c
        unfold haar_ker
        by_cases hc : c = a
        · subst hc
          simp [hact, haL]
        · simp [List.mem_cons, hc]
      rw [hker]
      exact pd_sites hτ0 hτ1 hn B E hP0 hPB hj hz f L hL' w hw hinv
        fun c hc => hgrid c (List.mem_cons_of_mem a hc)
    obtain ⟨haB, hapos⟩ := hact
    obtain ⟨a', ha'n, ha'eq⟩ := hgrid a List.mem_cons_self haB hapos
    set κ := haar_ker M τ n B (a :: L) w with hκ
    have hκa : κ a = closeKernel pieceCauchy (markProb M) τ n (w.2 a / markProb M, 0) := by
      simp [κ, haar_ker, haB, hapos]
    have hupd : Measurable fun p : (ℝ × ℝ) × (Site N → ℝ × ℝ) => Function.update p.2 a p.1 :=
      measurable_update'.comp measurable_swap
    have hF2 : Measurable fun p : (ℝ × ℝ) × (Site N → ℝ × ℝ) =>
        passDrift_energy E P j z f (haar_map (markProb M) w (Function.update p.2 a p.1)) :=
      (hFm w).comp hupd
    set κ'' := Function.update κ a (Measure.dirac ((0 : ℝ), (0 : ℝ))) with hκ''
    have : ∀ c, IsProbabilityMeasure (κ'' c) := fun c => by
      by_cases hc : c = a
      · subst hc; simp only [κ'', Function.update_self]; infer_instance
      · simp only [κ'', Function.update_of_ne hc]; exact hkp _ _ _
    set Ψ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ u', passDrift_energy E P j z f
      (haar_map (markProb M) w (Function.update u' a q)) ∂Measure.pi κ'' with hΨ
    have hΨm : Measurable Ψ := hF2.lintegral_prod_right'
    rw [← pd_pi_update' κ a (Measure.dirac ((0 : ℝ), (0 : ℝ))), lintegral_map (hFm w) hupd,
      lintegral_prod _ hF2.aemeasurable, hκa]
    change ∫⁻ q, Ψ q ∂closeKernel pieceCauchy (markProb M) τ n (w.2 a / markProb M, 0) ≤ _
    unfold closeKernel
    rw [lintegral_map hΨm (by fun_prop)]
    -- the block of pieces at `a`
    have hb0 : 0 < copyStrengths (markProb M) τ n 0 := by
      unfold copyStrengths
      rw [ite_eq_left (by omega)]
      exact div_pos (mul_pos hσ (by linarith)) hn'
    have hb1 : 0 < copyStrengths (markProb M) τ n n := by
      unfold copyStrengths
      rw [ite_eq_right (lt_irrefl n)]
      exact mul_pos hσ hτ0
    have hPa : P a = 0 := hPB a haB
    have hk : passOpen τ n (w.2 a / markProb M) = n - a' := by
      rw [ha'eq, mul_div_cancel_left₀ _ hσ.ne', pd_passOpen_grid hτ1 hn ha'n]
    have hsa : (w.2 + P) a = ((passOpen τ n (w.2 a / markProb M) : ℕ) : ℝ) *
        copyStrengths (markProb M) τ n 0 + copyStrengths (markProb M) τ n n := by
      rw [Pi.add_apply, hPa, add_zero, hk, Nat.cast_sub ha'n]
      unfold copyStrengths
      rw [ite_eq_left (by omega), ite_eq_right (lt_irrefl n), ha'eq]
      field_simp
      ring
    have hs : ∀ x, 0 ≤ (w.2 + P) x := fun x => add_nonneg (hw x) (hP0 x)
    have hja : j ≠ a := fun h => hj (h ▸ haB)
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (pd_block E hz f a hja hb0 hb1
      (passOpen τ n (w.2 a / markProb M)) w.1 (w.2 + P) hs hinv hsa (fun Y => Ψ ((0 : ℝ), Y))
      (hΨm.comp (measurable_const.prodMk measurable_id)) fun Y hY => ?_)
    · simp only [zero_add]
    -- the remaining roots, by induction
    set w'' : Sample N := (w.1 + (Pi.single a Y : Site N → ℝ), Function.update w.2 a 0) with hw''
    have hupdP : Function.update (w.2 + P) a 0 = w''.2 + P := by
      funext x
      by_cases hx : x = a
      · subst hx; simp [hw'', hPa]
      · simp [hw'', Function.update_of_ne hx]
    have hker : κ'' = haar_ker M τ n B L w'' := by
      funext c
      by_cases hc : c = a
      · subst hc
        simp [κ'', haar_ker, haL, hw'']
      · simp only [κ'', Function.update_of_ne hc, κ, haar_ker, List.mem_cons, hc, false_or, hw'']
    have hae : ∀ᵐ u' ∂Measure.pi (haar_ker M τ n B L w''), u' a = ((0 : ℝ), (0 : ℝ)) := by
      have hka : haar_ker M τ n B L w'' a = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
        simp [haar_ker, haL, hw'']
      have := hkp L w''
      exact pd_pi_ae_eval (haar_ker M τ n B L w'') a (p := fun x => x = ((0 : ℝ), (0 : ℝ)))
        (by rw [hka]; exact pd_ae_dirac _)
    have hΨY : Ψ ((0 : ℝ), Y) = ∫⁻ u', passDrift_energy E P j z f (haar_map (markProb M) w'' u')
        ∂Measure.pi (haar_ker M τ n B L w'') := by
      rw [hΨ, hker]
      dsimp only
      apply lintegral_congr_ae
      filter_upwards [hae] with u' hu'
      congr 1
      refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
      · by_cases hc : c = a
        · subst hc; simp [haar_map, hw'', hu']
        · simp [haar_map, hw'', Pi.single_apply, hc]
      · by_cases hc : c = a
        · subst hc; simp [haar_map, hu']
        · simp [haar_map, Function.update_of_ne hc]
    rw [hΨY]
    have hw''0 : ∀ x, 0 ≤ w''.2 x := fun x => by
      by_cases hx : x = a
      · subst hx; simp [hw'']
      · simp [hw'', Function.update_of_ne hx, hw x]
    rw [hupdP] at hY ⊢
    exact pd_sites hτ0 hτ1 hn B E hP0 hPB hj hz f L hL' w'' hw''0 hY fun c hc hcB hcpos => by
      have hca : c ≠ a := fun h => haL (h ▸ hc)
      have hw2 : w''.2 c = w.2 c := by simp [hw'', Function.update_of_ne hca]
      rw [hw2] at hcpos ⊢
      exact hgrid c (List.mem_cons_of_mem a hc) hcB hcpos

/-- The Haar drift hypothesis of `terminal_cost` for `F = min(V, A_R(z))` (§46.1.5):
probes and port off `B`, `|z| < 1`, any `R`. -/
theorem terminal_haar_block {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {s : ℝ}
    (hs : 0 ≤ s) (E γ : ℝ) (hγ : 0 ≤ γ) (i j : Site N) (hi : i ∉ B) (hj : j ∉ B) {z : ℂ}
    (hz : ‖z‖ < 1) (R : Finset (Site N)) :
    ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s,
      ∫ v, min ((N : ℝ) ^ 2) (blockEnergy (redheffer (probedScat N E γ i j v) j z) R)
          ∂closeSample pieceCauchy M τ n B w ≤
        min ((N : ℝ) ^ 2) (blockEnergy (redheffer (probedScat N E γ i j w) j z) R) := by
  set P := probeVec i j γ with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by
    simp only [hP, probeVec]
    split_ifs <;> linarith
  have hPB : ∀ c ∈ B, P c = 0 := fun c hc => by
    have h1 : c ≠ i := fun h => hi (h ▸ hc)
    have h2 : c ≠ j := fun h => hj (h ▸ hc)
    simp [hP, probeVec, h1, h2]
  filter_upwards [stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hs E P]
    with w ⟨hw0, hgrid, hinv⟩
  have hpc : ∀ b, IsProbabilityMeasure (pieceCauchy b) := fun b => by
    unfold pieceCauchy; infer_instance
  have hkp : ∀ c, IsProbabilityMeasure (haar_ker M τ n B B.toList w c) := fun c => by
    unfold haar_ker
    split_ifs
    · exact pd_closeKernel_prob pieceCauchy _ _ _ _
    · infer_instance
  have hmap : Measurable (haar_map (markProb M) w) := by unfold haar_map; fun_prop
  have hcs : closeSample pieceCauchy M τ n B w =
      (Measure.pi (haar_ker M τ n B B.toList w)).map (haar_map (markProb M) w) := by
    unfold closeSample haar_map
    congr 2
    funext c
    simp [haar_ker, Finset.mem_toList]
  have hprob : IsProbabilityMeasure (closeSample pieceCauchy M τ n B w) := by
    rw [hcs]
    exact ⟨by rw [Measure.map_apply hmap MeasurableSet.univ]; simp⟩
  have hV : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  set x : Site N → ℝ := fun u => if u ∈ R then 1 else 0 with hx
  have hDm := pd_energy_meas E P j z x
  have hPm : Measurable (passDrift_energy E P j z x) := by
    unfold passDrift_energy
    exact ENNReal.measurable_ofReal.comp hDm
  have hbe : ∀ v : Sample N, blockEnergy (redheffer (probedScat N E γ i j v) j z) R =
      dataEnergy (redheffer (scatMatrix (torusHam N v.1) (v.2 + P) E 0) j z) x / 2 :=
    fun v => rfl
  simp only [hbe]
  have hnn : ∀ v : Sample N,
      0 ≤ dataEnergy (redheffer (scatMatrix (torusHam N v.1) (v.2 + P) E 0) j z) x / 2 :=
    fun v => div_nonneg (pd_dataEnergy_nonneg _ _) two_pos.le
  have hmin : Measurable fun v : Sample N => min ((N : ℝ) ^ 2)
      (dataEnergy (redheffer (scatMatrix (torusHam N v.1) (v.2 + P) E 0) j z) x / 2) :=
    measurable_const.min (hDm.div_const 2)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => le_min hV (hnn v))
    hmin.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (le_min hV (hnn w)) ?_
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · calc _ ≤ ∫⁻ _, ENNReal.ofReal ((N : ℝ) ^ 2) ∂closeSample pieceCauchy M τ n B w :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  · have hhalf : ∀ v : Sample N, ENNReal.ofReal
        (dataEnergy (redheffer (scatMatrix (torusHam N v.1) (v.2 + P) E 0) j z) x / 2) =
        passDrift_energy E P j z x v * ENNReal.ofReal (1 / 2) := fun v => by
      rw [passDrift_energy, ← ENNReal.ofReal_mul (pd_dataEnergy_nonneg _ _)]
      congr 1
      ring
    calc _ ≤ ∫⁻ v, passDrift_energy E P j z x v * ENNReal.ofReal (1 / 2)
            ∂closeSample pieceCauchy M τ n B w :=
          lintegral_mono fun v => by
            rw [← hhalf]
            exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = (∫⁻ v, passDrift_energy E P j z x v ∂closeSample pieceCauchy M τ n B w) *
            ENNReal.ofReal (1 / 2) :=
          lintegral_mul_const _ hPm
      _ = (∫⁻ u, passDrift_energy E P j z x (haar_map (markProb M) w u)
            ∂Measure.pi (haar_ker M τ n B B.toList w)) * ENNReal.ofReal (1 / 2) := by
          rw [hcs, lintegral_map hPm hmap]
      _ ≤ passDrift_energy E P j z x w * ENNReal.ofReal (1 / 2) := by
          gcongr
          exact pd_sites hτ0 hτ1 hn B E hP0 hPB hj hz x B.toList (Finset.nodup_toList B) w hw0
            hinv fun c _ _ hcpos => hgrid c hcpos
      _ = _ := (hhalf w).symm

/-- The clip at `V`: if the mean of `G' ≥ 0` exceeds `G` by at most `Bd ≥ 0`, then the mean of
`min(V, G')` exceeds `min(V, G)` by at most `Bd`. -/
private theorem pd_clip {ν : Measure ℝ} [IsProbabilityMeasure ν] {G' : ℝ → ℝ}
    (hm : Measurable G') (hi : Integrable G' ν) {G V Bd : ℝ} (hV : 0 ≤ V) (hBd : 0 ≤ Bd)
    (h0 : ∀ y, 0 ≤ G' y) (h : ∫ y, G' y ∂ν - G ≤ Bd) :
    ∫ y, (min V (G' y) - min V G) ∂ν ≤ Bd := by
  have hmi : Integrable (fun y => min V (G' y)) ν :=
    Integrable.of_bound (measurable_const.min hm).aestronglyMeasurable V
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hV (h0 y))]
        exact min_le_left _ _)
  rw [integral_sub hmi (integrable_const _), integral_const, probReal_univ, one_smul]
  by_cases hG : G ≤ V
  · rw [min_eq_right hG]
    have := integral_mono hmi hi fun y => min_le_right V (G' y)
    linarith
  · rw [min_eq_left (le_of_not_ge hG)]
    have h1 : ∫ y, min V (G' y) ∂ν ≤ ∫ _, V ∂ν :=
      integral_mono hmi (integrable_const _) fun y => min_le_left _ _
    rw [integral_const, probReal_univ, one_smul] at h1
    linarith

/-- One active root `c` in the generator: its `k_c ≤ n` open ordinary copies, each closing with
a shift of law `ν_{σβ}`, raise `min(V, κ d(S(z), x))` in mean by at most
`κ · 4 ω_c |μ_c| d_c(S(z), x)`, at a sample with nonnegative strengths on the grid and invertible
argument (§46.1.5, (46.11)). -/
private theorem pd_gen_term {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (E : ℝ) {P : Site N → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) {j : Site N} {z : ℂ} (hz : ‖z‖ < 1) (x : Site N → ℝ) {κ : ℝ}
    (hκ : 0 < κ) (w : Sample N) (hw0 : ∀ y, 0 ≤ w.2 y)
    (hinv : IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det) (c : Site N) (hjc : j ≠ c)
    (hPc : P c = 0) (hpos : 0 < w.2 c)
    (hgr : ∃ a : ℕ, a ≤ n ∧ w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) :
    ((min (passOpen τ n (w.2 c / markProb M)) n : ℕ) : ℝ) *
        ∫ y, (min ((N : ℝ) ^ 2) (κ * dataEnergy (redheffer (scatMatrix
            (torusHam N (copyClose M τ n c y w).1) ((copyClose M τ n c y w).2 + P) E 0) j z) x) -
          min ((N : ℝ) ^ 2) (κ * dataEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0)
            j z) x)) ∂copyLaw χ (shiftCut M) (markProb M) τ n 0 ≤
      κ * (4 * (max 0 (1 - markProb M * τ / w.2 c) *
        ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c)
          (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z c c)‖ *
        rowEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z) x c)) := by
  obtain ⟨a, ha, hwa⟩ := hgr
  have hσ : 0 < markProb M := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : passOpen τ n (w.2 c / markProb M) = n - a := by
    rw [hwa, mul_div_cancel_left₀ _ hσ.ne', pd_passOpen_grid hτ1 hn ha]
  have hkmin : min (passOpen τ n (w.2 c / markProb M)) n = n - a := by
    rw [hk]; exact min_eq_left (Nat.sub_le n a)
  have hrow0 : 0 ≤ rowEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z) x c :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hRHS : 0 ≤ κ * (4 * (max 0 (1 - markProb M * τ / w.2 c) *
      ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c)
        (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z c c)‖ *
      rowEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + P) E 0) j z) x c)) := by
    have := le_max_left 0 (1 - markProb M * τ / w.2 c)
    positivity
  rw [hkmin]
  rcases Nat.lt_or_ge a n with han | han
  swap
  · rw [show n - a = 0 by omega, Nat.cast_zero, zero_mul]
    exact hRHS
  -- at least one open ordinary copy: the piece strength `b` is below `a_c`
  set b := copyStrengths (markProb M) τ n 0 with hbdef
  have hb : b = markProb M * ((1 - τ) / n) := by
    have h0 : 0 < n := by omega
    simp only [hbdef, copyStrengths, h0, ↓reduceIte]
    ring
  have hb0 : 0 < b := by rw [hb]; exact mul_pos hσ (div_pos (by linarith) hn')
  have hsc : (w.2 + P) c = w.2 c := by simp [hPc]
  have hna : (1 : ℝ) ≤ (n : ℝ) - a := by
    have : (a : ℝ) + 1 ≤ n := by exact_mod_cast han
    linarith
  have hbc : b < (w.2 + P) c := by
    rw [hsc, hwa, hb]
    refine mul_lt_mul_of_pos_left ?_ hσ
    have h1 : (1 - τ) / n ≤ (1 - τ) / n * ((n : ℝ) - a) :=
      le_mul_of_one_le_right (div_nonneg (by linarith) hn'.le) hna
    linarith
  have hs : ∀ y, 0 ≤ (w.2 + P) y := fun y => add_nonneg (hw0 y) (hP0 y)
  -- the sample after one copy closure
  have hcl1 : ∀ y, (copyClose M τ n c y w).1 = w.1 + (Pi.single c y : Site N → ℝ) := fun y => by
    funext u
    by_cases hu : u = c
    · subst hu; simp [copyClose, hpos]
    · simp [copyClose, hpos, hu]
  have hcl2 : ∀ y, (copyClose M τ n c y w).2 + P =
      Function.update (w.2 + P) c ((w.2 + P) c - b) := fun y => by
    funext u
    by_cases hu : u = c
    · subst hu; simp [copyClose, hpos, hPc, hb]
    · simp [copyClose, hpos, Function.update_of_ne hu]
  set D : Sample N → ℝ := fun v =>
    dataEnergy (redheffer (scatMatrix (torusHam N v.1) (v.2 + P) E 0) j z) x with hD
  have hDm : Measurable D := pd_energy_meas E P j z x
  have hclm : Measurable fun y => copyClose M τ n c y w := by
    have e : (fun y => copyClose M τ n c y w) = fun y =>
        (Function.update w.1 c (w.1 c + y),
          Function.update w.2 c (w.2 c - markProb M * ((1 - τ) / n))) := by
      funext y; simp [copyClose, hpos]
    rw [e]
    exact (measurable_update' (a := c)).comp (measurable_const.prodMk
      (measurable_const.add measurable_id)) |>.prodMk measurable_const
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hν : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pd_shiftLaw_prob hχ hA _
  have hνac : copyLaw χ (shiftCut M) (markProb M) τ n 0 ≪ cauchyMeasure 0 b.toNNReal := by
    unfold copyLaw shiftLaw
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have key : ∀ᵐ y ∂copyLaw χ (shiftCut M) (markProb M) τ n 0, _ :=
    hνac.ae_le (pd_part_key w.1 (w.2 + P) hs E hinv c hb0 hbc hjc hz x)
  set S := scatMatrix (torusHam N w.1) (w.2 + P) E 0 with hSdef
  have hH := pd_torusHam_transpose w.1
  have hS : S ∈ unitaryGroup (Site N) ℂ := scatMatrix_mem_unitaryGroup hH hs E hinv
  have hsym : Sᵀ = S := scatMatrix_transpose hH (w.2 + P) E 0
  have hU := redheffer_mem_unitaryGroup hS j hz
  have hUs := redheffer_transpose hsym j z
  set U := redheffer S j z with hUdef
  have hr0 : 0 < (w.2 + P) c := hb0.trans hbc
  have hτ0' : 0 < 1 - b / (w.2 + P) c := by have := (div_lt_one hr0).2 hbc; linarith
  have hτ1' : 1 - b / (w.2 + P) c < 1 := by have := div_pos hb0 hr0; linarith
  set A₀ : Finset (Site N × Fin 1) := Finset.univ.filter fun p => p.1 ≠ c with hA₀
  have hnot : ((c, (0 : Fin 1)) : Site N × Fin 1) ∉ A₀ := by simp [hA₀]
  have hScu := copyMatrix_mem_unitaryGroup hτ0' hτ1'.le one_pos A₀ hU
  -- integrability of both energies
  have hDi : Integrable (fun y => D (copyClose M τ n c y w))
      (copyLaw χ (shiftCut M) (markProb M) τ n 0) := by
    refine (integrable_const (∑ u, ∑ v, (x u - x v) ^ 2)).mono'
      (hDm.comp hclm).aestronglyMeasurable ?_
    filter_upwards [key] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (pd_dataEnergy_nonneg _ _)]
    have hs' : ∀ u, 0 ≤ Function.update (w.2 + P) c ((w.2 + P) c - b) u := fun u => by
      by_cases hu : u = c
      · subst hu; simp only [Function.update_self]; linarith
      · rw [Function.update_of_ne hu]; exact hs u
    simp only [hcl1, hcl2]
    exact pd_dataEnergy_le (redheffer_mem_unitaryGroup (scatMatrix_mem_unitaryGroup
      (pd_torusHam_transpose _) hs' E hy.1) j hz) x
  have hDcm : Measurable fun y => dataEnergy (redheffer (copyMatrix (1 - b / (w.2 + P) c) A₀ U)
      (c, some 0) (closePhase b y)) (fun p => x p.1) :=
    pd_dataEnergy_meas (pd_redheffer_meas (S := fun _ => copyMatrix (1 - b / (w.2 + P) c) A₀ U)
      (fun _ _ => measurable_const) _ (pd_closePhase_meas b)) _
  have hDci : Integrable (fun y => dataEnergy (redheffer (copyMatrix (1 - b / (w.2 + P) c) A₀ U)
      (c, some 0) (closePhase b y)) (fun p => x p.1))
      (copyLaw χ (shiftCut M) (markProb M) τ n 0) := by
    refine (integrable_const (∑ u : CopyIdx (Site N) 1, ∑ v : CopyIdx (Site N) 1,
      (x u.1 - x v.1) ^ 2)).mono' hDcm.aestronglyMeasurable ?_
    filter_upwards [hνac.ae_le (pd_ae_feedback hb0
      (copyMatrix (1 - b / (w.2 + P) c) A₀ U (c, some 0) (c, some 0)))] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (pd_dataEnergy_nonneg _ _)]
    exact pd_dataEnergy_le (redheffer_mem_unitaryGroup' hScu _ (norm_closePhase hb0 y).le hy) _
  have hmono : ∫ y, D (copyClose M τ n c y w) ∂copyLaw χ (shiftCut M) (markProb M) τ n 0 ≤
      ∫ y, dataEnergy (redheffer (copyMatrix (1 - b / (w.2 + P) c) A₀ U) (c, some 0)
        (closePhase b y)) (fun p => x p.1) ∂copyLaw χ (shiftCut M) (markProb M) τ n 0 :=
    integral_mono_ae hDi hDci (key.mono fun y hy => by
      change D (copyClose M τ n c y w) ≤ _
      simp only [hD, hcl1, hcl2]
      exact hy.2)
  have hdrift := copy_dataDrift hτ0' hτ1' one_pos hU hUs hnot x hb0
    (copyLaw χ (shiftCut M) (markProb M) τ n 0)
  have hp : copyP (1 - b / (w.2 + P) c) A₀ c = b / w.2 c := by
    have hopen : openCount A₀ c = 1 := by
      unfold openCount
      simp [hA₀]
    simp only [copyP, copyT, copyBeta, hopen, Nat.cast_one, mul_one, hsc]
    have h1 : w.2 c ≠ 0 := hpos.ne'
    field_simp
    rw [sub_sub_cancel, sub_add_cancel, mul_div_cancel_left₀ b h1]
  have hμ : closeMean (copyLaw χ (shiftCut M) (markProb M) τ n 0) b
      (copyMatrix (1 - b / (w.2 + P) c) A₀ U (c, some 0) (c, some 0)) =
      aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c) (U c c) := by
    rw [copyMatrix_self hτ0' hτ1'.le one_pos hnot U, hp, aggCopyMean, Matrix.sub_apply,
      Matrix.one_apply_eq]
  rw [hμ, hp] at hdrift
  set Bd := 4 * ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c) (U c c)‖ * (b / w.2 c) *
    rowEnergy U x c with hBd
  have hBd0 : 0 ≤ Bd := by
    have : 0 ≤ b / w.2 c := div_nonneg hb0.le hpos.le
    positivity
  have hdiff : ∫ y, D (copyClose M τ n c y w) ∂copyLaw χ (shiftCut M) (markProb M) τ n 0 -
      D w ≤ Bd := by
    have e : D w = dataEnergy U x := rfl
    rw [e, hBd]
    unfold rowEnergy
    linarith
  have hclip := pd_clip (ν := copyLaw χ (shiftCut M) (markProb M) τ n 0)
    (G' := fun y => κ * D (copyClose M τ n c y w)) ((hDm.comp hclm).const_mul κ)
    (hDi.const_mul κ) (G := κ * D w) (V := (N : ℝ) ^ 2) (by positivity)
    (mul_nonneg hκ.le hBd0) (fun y => mul_nonneg hκ.le (pd_dataEnergy_nonneg _ _))
    (by
      rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left hdiff hκ.le
      linarith)
  have hcount : ((n - a : ℕ) : ℝ) * (b / w.2 c) = max 0 (1 - markProb M * τ / w.2 c) := by
    have hwc : markProb M * τ ≤ w.2 c := by
      rw [hwa]
      have : 0 ≤ (1 - τ) / n * ((n : ℝ) - a) :=
        mul_nonneg (div_nonneg (by linarith) hn'.le) (by linarith)
      nlinarith
    rw [max_eq_right (by rw [sub_nonneg, div_le_one hpos]; exact hwc), Nat.cast_sub ha, hb, hwa]
    have hden : τ + (1 - τ) / n * ((n : ℝ) - a) ≠ 0 := by
      have : 0 ≤ (1 - τ) / n * ((n : ℝ) - a) :=
        mul_nonneg (div_nonneg (by linarith) hn'.le) (by linarith)
      linarith
    field_simp
    ring
  calc _ ≤ ((n - a : ℕ) : ℝ) * (κ * Bd) :=
        mul_le_mul_of_nonneg_left hclip (Nat.cast_nonneg _)
    _ = _ := by
        rw [← hcount, hBd]
        ring

/-- The sum of (46.11) over the active copies for the data energy (§46.1.5):
almost surely under the stage law the generator of the pass applied to
`min(V, d(S(z), f))` is at most `4 Σ_{c ∈ B} ω_c |μ_c| d_c(f)`, in the form of
`torus_incident`. -/
theorem passGen_energy_le {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {s : ℝ}
    (hs : 0 ≤ s) (E γ : ℝ) (hγ : 0 ≤ γ) (i j : Site N) (hi : i ∉ B) (hj : j ∉ B) {z : ℂ}
    (hz : ‖z‖ < 1) (f : Site N → ℝ) :
    ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s,
      passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2)
          (dataEnergy (redheffer (probedScat N E γ i j v) j z) f)) w ≤
        4 * ∑ c ∈ B, max 0 (1 - markProb M * τ / w.2 c) *
          ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c)
            (redheffer (probedScat N E γ i j w) j z c c)‖ *
          rowEnergy (redheffer (probedScat N E γ i j w) j z) f c := by
  set P := probeVec i j γ with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by
    simp only [hP, probeVec]
    split_ifs <;> linarith
  have hPB : ∀ c ∈ B, P c = 0 := fun c hc => by
    have h1 : c ≠ i := fun h => hi (h ▸ hc)
    have h2 : c ≠ j := fun h => hj (h ▸ hc)
    simp [hP, probeVec, h1, h2]
  filter_upwards [stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hs E P]
    with w ⟨hw0, hgrid, hinv⟩
  unfold passGen
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hjc : j ≠ c := fun h => hj (h ▸ hc)
  split_ifs with hpos
  · have h := pd_gen_term hχ hM hτ0 hτ1 hn E hP0 hz f one_pos w hw0 hinv c hjc (hPB c hc) hpos
      (hgrid c hpos)
    simp only [one_mul] at h
    exact h
  · have h1 : 0 ≤ rowEnergy (redheffer (probedScat N E γ i j w) j z) f c :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 := le_max_left 0 (1 - markProb M * τ / w.2 c)
    positivity

/-- The sum of (46.11) over the active copies for the block energy of `R` disjoint
from `B`: almost surely the generator applied to `min(V, A_R(z))` is at most
`2 Σ_{c ∈ B} ω_c |μ_c| d_c(1_R)`. -/
theorem passGen_block_le {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {s : ℝ}
    (hs : 0 ≤ s) (E γ : ℝ) (hγ : 0 ≤ γ) (i j : Site N) (hi : i ∉ B) (hj : j ∉ B) {z : ℂ}
    (hz : ‖z‖ < 1) (R : Finset (Site N)) (hRB : Disjoint R B) :
    ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s,
      passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2)
          (blockEnergy (redheffer (probedScat N E γ i j v) j z) R)) w ≤
        2 * ∑ c ∈ B, max 0 (1 - markProb M * τ / w.2 c) *
          ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c)
            (redheffer (probedScat N E γ i j w) j z c c)‖ *
          rowEnergy (redheffer (probedScat N E γ i j w) j z)
            (fun x => if x ∈ R then 1 else 0) c := by
  set P := probeVec i j γ with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by
    simp only [hP, probeVec]
    split_ifs <;> linarith
  have hPB : ∀ c ∈ B, P c = 0 := fun c hc => by
    have h1 : c ≠ i := fun h => hi (h ▸ hc)
    have h2 : c ≠ j := fun h => hj (h ▸ hc)
    simp [hP, probeVec, h1, h2]
  filter_upwards [stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hs E P]
    with w ⟨hw0, hgrid, hinv⟩
  have e : ∀ v : Sample N, blockEnergy (redheffer (probedScat N E γ i j v) j z) R =
      1 / 2 * dataEnergy (redheffer (scatMatrix (torusHam N v.1) (v.2 + P) E 0) j z)
        (fun x => if x ∈ R then 1 else 0) := fun v => by
    unfold blockEnergy probedScat
    ring
  unfold passGen
  simp only [e]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hjc : j ≠ c := fun h => hj (h ▸ hc)
  split_ifs with hpos
  · have h := pd_gen_term hχ hM hτ0 hτ1 hn E hP0 hz (fun x => if x ∈ R then 1 else 0)
      (by norm_num : (0 : ℝ) < 1 / 2) w hw0 hinv c hjc (hPB c hc) hpos (hgrid c hpos)
    calc _ ≤ _ := h
      _ = _ := by
        simp only [probedScat]
        rw [← hP]
        ring
  · have h1 : 0 ≤ rowEnergy (redheffer (probedScat N E γ i j w) j z)
        (fun x => if x ∈ R then 1 else 0) c :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 := le_max_left 0 (1 - markProb M * τ / w.2 c)
    positivity

end Stage


end Anderson2D.Comparison
