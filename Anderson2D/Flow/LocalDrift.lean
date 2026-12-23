module

public import Anderson2D.Flow.White

/-!
# Local and global bounds of the drift of the root field

The local `L²(c)` bound of the drift `v` on unit balls and the global bound of `v` and `𝒱` at large
`𝔪` (5.18), the sup-norm bounds of `𝒮`, `v` and `𝒱` without a size condition (5.33), and the local
drift on a square of side `R` (5.36).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-! ### Distances on the torus -/

private theorem localDrift_cyc_add (u v : ZMod l) :
    min (u + v).val (-(u + v)).val ≤ min u.val (-u).val + min v.val (-v).val := by
  rcases le_total u.val (-u).val with hu | hu <;> rcases le_total v.val (-v).val with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
    exact (min_le_left _ _).trans (ZMod.val_add_le u v)
  · rw [min_eq_left hu, min_eq_right hv]
    rcases le_total (-v).val u.val with h | h
    · have : (u + v).val = u.val - (-v).val := by rw [← ZMod.val_sub h, sub_neg_eq_add]
      exact (min_le_left _ _).trans (by omega)
    · have : (-(u + v)).val = (-v).val - u.val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_right _ _).trans (by omega)
  · rw [min_eq_right hu, min_eq_left hv]
    rcases le_total v.val (-u).val with h | h
    · have : (-(u + v)).val = (-u).val - v.val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_right _ _).trans (by omega)
    · have : (u + v).val = v.val - (-u).val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right hu, min_eq_right hv]
    have : -(u + v) = -u + -v := by ring
    rw [this]
    exact (min_le_right _ _).trans (ZMod.val_add_le _ _)

private theorem localDrift_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have e : ∀ u w : ZMod l, cyclicDist u w = min (u - w).val (-(u - w)).val := fun u w => by
    rw [cyclicDist, neg_sub]
  rw [e, e, e]
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact localDrift_cyc_add _ _

private theorem localDrift_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  have h1 := localDrift_cyclicDist_triangle x.1 y.1 z.1
  have h2 := localDrift_cyclicDist_triangle x.2 y.2 z.2
  exact max_le (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero l] in
private theorem localDrift_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private theorem localDrift_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private theorem localDrift_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  simp only [RespData.rho]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast localDrift_dist_triangle x y z)
    (Real.sqrt_nonneg _)

private theorem localDrift_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  simp only [RespData.rho, localDrift_dist_comm x y]

/-! ### The weights `(1 + ερ_{o·})^{−2}` -/

/-- `|t²/s² − 1| ≤ 2δ + δ²` for `s, t ≥ 1` with `|t − s| ≤ δ`. -/
private theorem localDrift_ratio {s t δ : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hδ : |t - s| ≤ δ) :
    |t ^ 2 / s ^ 2 - 1| ≤ 2 * δ + δ ^ 2 := by
  have hs0 : 0 < s ^ 2 := by positivity
  have e : t ^ 2 / s ^ 2 - 1 = (t ^ 2 - s ^ 2) / s ^ 2 := by field_simp
  rw [abs_le] at hδ
  obtain ⟨h1, h2⟩ := hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hss : s ≤ s ^ 2 := by nlinarith
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left hss hδ0, mul_nonneg hδ0 hδ0,
      mul_le_mul_of_nonneg_left (show 1 ≤ s ^ 2 by nlinarith) (mul_nonneg hδ0 hδ0)]
  · rw [div_le_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left hss hδ0, mul_nonneg hδ0 hδ0,
      mul_le_mul_of_nonneg_left (show 1 ≤ s ^ 2 by nlinarith) (mul_nonneg hδ0 hδ0)]

/-- The ratio of the weights `w = (1 + ερ_{o·})^{−2}` at `x` and `y` is within `3εR_xy²` of one,
the bound behind (5.18). -/
private theorem localDrift_weight_ratio (d : RespData l) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (o x y : Site l) :
    |1 / (1 + ε * d.rho o x) ^ 2 / (1 / (1 + ε * d.rho o y) ^ 2) - 1| ≤
      3 * ε * (1 + d.rho x y) ^ 2 := by
  have hx := localDrift_rho_nonneg d o x
  have hy := localDrift_rho_nonneg d o y
  have hxy := localDrift_rho_nonneg d x y
  have hs : 1 ≤ 1 + ε * d.rho o x := by nlinarith
  have ht : 1 ≤ 1 + ε * d.rho o y := by nlinarith
  have e : 1 / (1 + ε * d.rho o x) ^ 2 / (1 / (1 + ε * d.rho o y) ^ 2) =
      (1 + ε * d.rho o y) ^ 2 / (1 + ε * d.rho o x) ^ 2 := by
    have : (1 + ε * d.rho o x) ^ 2 ≠ 0 := by positivity
    have : (1 + ε * d.rho o y) ^ 2 ≠ 0 := by positivity
    field_simp
  have hd : |(1 + ε * d.rho o y) - (1 + ε * d.rho o x)| ≤ ε * d.rho x y := by
    have t1 := localDrift_rho_triangle d o x y
    have t2 := localDrift_rho_triangle d o y x
    rw [localDrift_rho_comm d y x] at t2
    rw [abs_le]
    constructor <;> nlinarith
  rw [e]
  refine (localDrift_ratio hs ht hd).trans ?_
  nlinarith [mul_nonneg hε hxy, mul_nonneg (mul_nonneg hε hε) (mul_nonneg hxy hxy),
    mul_le_mul_of_nonneg_right hε1 (mul_nonneg hε (mul_nonneg hxy hxy))]

/-! ### Schur's test and the weighted conjugation in `L²(c)` -/

/-- The triangle inequality in `L²(c)`. -/
private theorem localDrift_sqrt_add {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (f g : Site l → ℂ) :
    Real.sqrt (∑ a, c a * ‖(f + g) a‖ ^ 2) ≤
      Real.sqrt (∑ a, c a * ‖f a‖ ^ 2) + Real.sqrt (∑ a, c a * ‖g a‖ ^ 2) := by
  have e : ∀ v : Site l → ℂ, Real.sqrt (∑ a, c a * ‖v a‖ ^ 2) =
      ‖WithLp.toLp 2 (fun a => (Real.sqrt (c a) : ℂ) * v a)‖ := fun v => by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [PiLp.toLp_apply, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hc a)]
  have hadd : (fun a => (Real.sqrt (c a) : ℂ) * (f + g) a) =
      (fun a => (Real.sqrt (c a) : ℂ) * f a) + fun a => (Real.sqrt (c a) : ℂ) * g a := by
    funext a
    simp [mul_add]
  rw [e, e, e, hadd, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Schur's test in `L²(c)` for a kernel dominated by a `c`-reversible kernel `e`. -/
private theorem localDrift_schur {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {E : Matrix (Site l) (Site l) ℂ} {e : Site l → Site l → ℝ} {k : ℝ}
    (hE : ∀ x y, ‖E x y‖ ≤ e x y) (hsym : ∀ x y, c x * e x y = c y * e y x)
    (hrow : ∀ x, ∑ y, e x y ≤ k) (h : Site l → ℂ) :
    ∑ x, c x * ‖(E *ᵥ h) x‖ ^ 2 ≤ k ^ 2 * ∑ x, c x * ‖h x‖ ^ 2 := by
  have he0 : ∀ x y, 0 ≤ e x y := fun x y => (norm_nonneg _).trans (hE x y)
  have hk0 : 0 ≤ k := (Finset.sum_nonneg fun y _ => he0 0 y).trans (hrow 0)
  have h1 : ∀ x, ‖(E *ᵥ h) x‖ ^ 2 ≤ k * ∑ y, e x y * ‖h y‖ ^ 2 := fun x => by
    have hle : ‖(E *ᵥ h) x‖ ≤ ∑ y, e x y * ‖h y‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hE x y) (norm_nonneg _)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y => e x y * ‖h y‖) (f := fun y => e x y) (g := fun y => e x y * ‖h y‖ ^ 2)
      (fun y _ => he0 x y) (fun y _ => mul_nonneg (he0 x y) (sq_nonneg _))
      (fun y _ => le_of_eq (by ring))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (hcs.trans
      (mul_le_mul_of_nonneg_right (hrow x)
        (Finset.sum_nonneg fun y _ => mul_nonneg (he0 x y) (sq_nonneg _))))
  calc ∑ x, c x * ‖(E *ᵥ h) x‖ ^ 2
      ≤ ∑ x, c x * (k * ∑ y, e x y * ‖h y‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hc x)
    _ = k * ∑ y, c y * ‖h y‖ ^ 2 * ∑ x, e y x := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        have := hsym x y
        linear_combination (k * ‖h y‖ ^ 2) * this
    _ ≤ k * ∑ y, c y * ‖h y‖ ^ 2 * k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hrow y) (mul_nonneg (hc y) (sq_nonneg _))) hk0
    _ = k ^ 2 * ∑ x, c x * ‖h x‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- The weighted conjugation of `𝒬` behind (5.18): for `w = (1 + ερ_{o·})^{−2}` with
`ε ≤ 1` and `g = f + 𝒬g`, one has `(1 − q − 3εK)‖wg‖_{2,c} ≤ ‖wf‖_{2,c}` when the second moments
`∫_b R_ab² D_ab` are at most `K`. -/
private theorem localDrift_conj (d : RespData l) {q K ε : ℝ} (hmass : ∀ a, 0 < d.mass a)
    (hD : ∀ a b, 0 ≤ d.D a b) (hDs : ∀ a b, d.D a b = d.D b a)
    (hQn : ∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b)
    (hQ : ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
      q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2) (hq0 : 0 ≤ q)
    (hmom : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ 2 * d.D a b ≤ K)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (o : Site l) (f g : Site l → ℂ) (hg : g = f + d.Qd *ᵥ g) :
    (1 - q - 3 * ε * K) *
        Real.sqrt (∑ a, d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖g a‖) ^ 2) ≤
      Real.sqrt (∑ a, d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖f a‖) ^ 2) := by
  set W : Site l → ℝ := fun a => 1 / (1 + ε * d.rho o a) ^ 2 with hW
  have hW0 : ∀ a, 0 < W a := fun a => by
    have := localDrift_rho_nonneg d o a
    have : 0 < 1 + ε * d.rho o a := by nlinarith
    positivity
  have hc : ∀ a, 0 ≤ d.mass a := fun a => (hmass a).le
  set h : Site l → ℂ := fun a => (W a : ℂ) * g a with hh
  set Wf : Site l → ℂ := fun a => (W a : ℂ) * f a with hWf
  set E : Matrix (Site l) (Site l) ℂ := of fun x y => d.Qd x y * ((W x / W y - 1 : ℝ) : ℂ) with hE
  have hnorm : ∀ (u : Site l → ℂ), (∑ a, d.mass a * (W a * ‖u a‖) ^ 2) =
      ∑ a, d.mass a * ‖(fun a => (W a : ℂ) * u a) a‖ ^ 2 := fun u => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW0 a)]
  have hsplit : h = (Wf + d.Qd *ᵥ h) + E *ᵥ h := by
    funext x
    have hgx := congrFun hg x
    simp only [hh, hWf, hE, Pi.add_apply, mulVec, dotProduct, of_apply]
    rw [hgx, Pi.add_apply, mul_add, add_assoc, ← Finset.sum_add_distrib, mulVec, dotProduct,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : (W y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW0 y).ne'
    push_cast
    field_simp
    ring
  have hQh : Real.sqrt (∑ a, d.mass a * ‖(d.Qd *ᵥ h) a‖ ^ 2) ≤
      q * Real.sqrt (∑ a, d.mass a * ‖h a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hQ h)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq0]
  have hEh : Real.sqrt (∑ a, d.mass a * ‖(E *ᵥ h) a‖ ^ 2) ≤
      3 * ε * K * Real.sqrt (∑ a, d.mass a * ‖h a‖ ^ 2) := by
    have hS := localDrift_schur hc (E := E)
      (e := fun x y => d.mass y * d.D x y * (3 * ε * (1 + d.rho x y) ^ 2)) (k := 3 * ε * K)
      (fun x y => by
        simp only [hE, of_apply]
        rw [norm_mul, hQn, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (localDrift_weight_ratio d hε hε1 o x y)
          (mul_nonneg (hc y) (hD x y)))
      (fun x y => by rw [hDs x y, localDrift_rho_comm d x y]; ring)
      (fun x => by
        rw [show (∑ y, d.mass y * d.D x y * (3 * ε * (1 + d.rho x y) ^ 2)) =
          3 * ε * ∑ y, d.mass y * (1 + d.rho x y) ^ 2 * d.D x y by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring]
        exact mul_le_mul_of_nonneg_left (hmom x) (by positivity)) h
    have hK0 : 0 ≤ 3 * ε * K := by
      have := (Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hc b) (sq_nonneg (1 + d.rho o b))) (hD o b)).trans (hmom o)
      exact mul_nonneg (by positivity) this
    refine (Real.sqrt_le_sqrt hS).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  have htri := (localDrift_sqrt_add hc (Wf + d.Qd *ᵥ h) (E *ᵥ h)).trans
    (add_le_add (localDrift_sqrt_add hc Wf (d.Qd *ᵥ h)) le_rfl)
  rw [← hsplit] at htri
  rw [hnorm g, hnorm f]
  change (1 - q - 3 * ε * K) * Real.sqrt (∑ a, d.mass a * ‖h a‖ ^ 2) ≤
    Real.sqrt (∑ a, d.mass a * ‖Wf a‖ ^ 2)
  linarith

/-! ### The volume of the weights -/

/-- The layer bound `(1 + x)^{−4} ≤ ∑_{k ≤ N} 16^{1−k} 1[x ≤ 2^k]` for `0 ≤ x ≤ 2^N`. -/
private theorem localDrift_layer {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : x ≤ 2 ^ N) :
    1 / (1 + x) ^ 4 ≤
      ∑ k ∈ Finset.range (N + 1), 16 * (1 / 16 : ℝ) ^ k * (if x ≤ 2 ^ k then 1 else 0) := by
  induction N with
  | zero =>
    have h1 : 1 / (1 + x) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    rw [Finset.sum_range_one, pow_zero]
    simp only [hN, ↓reduceIte]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1),
        16 * (1 / 16 : ℝ) ^ k * (if x ≤ 2 ^ k then 1 else 0) :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    by_cases h : x ≤ 2 ^ n
    · have hlast : 0 ≤ 16 * (1 / 16 : ℝ) ^ (n + 1) * (if x ≤ 2 ^ (n + 1) then 1 else 0) := by
        simp only [hN, ↓reduceIte]
        positivity
      linarith [ih h]
    · push Not at h
      simp only [hN, ↓reduceIte]
      have h16 : ((2 : ℝ) ^ n) ^ 4 = 16 ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have e : 16 * (1 / 16 : ℝ) ^ (n + 1) * 1 = 1 / ((2 : ℝ) ^ n) ^ 4 := by
        rw [h16, pow_succ, _root_.one_div_pow]
        field_simp
      have : 1 / (1 + x) ^ 4 ≤ 16 * (1 / 16 : ℝ) ^ (n + 1) * 1 := by
        rw [e]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      linarith

/-- `∫_b (1 + ερ_ob)^{−4} ≤ 22K_V/ε²` from the volume bound `c(B_{Rℓ}(o)) ≤ K_V R²`, `R ≥ 1`. -/
private theorem localDrift_volume (d : RespData l) {KV ε : ℝ} (hc : ∀ a, 0 ≤ d.mass a)
    (o : Site l)
    (hV : ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho o b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∑ b, d.mass b * (1 / (1 + ε * d.rho o b) ^ 2) ^ 2 ≤ 22 * KV / ε ^ 2 := by
  have hKV : 0 ≤ KV := by
    have := hV 1 le_rfl
    have h0 : 0 ≤ ∑ b, (if d.rho o b ≤ 1 then d.mass b else 0) :=
      Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact hc b
        · exact le_rfl
    nlinarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ b, ε * d.rho o b) (by norm_num : (1 : ℝ) < 2)
  have hxN : ∀ b, ε * d.rho o b ≤ 2 ^ N := fun b =>
    (Finset.single_le_sum (f := fun b => ε * d.rho o b)
      (fun b _ => mul_nonneg hε.le (localDrift_rho_nonneg d o b)) (Finset.mem_univ b)).trans hN.le
  have hpt : ∀ b, d.mass b * (1 / (1 + ε * d.rho o b) ^ 2) ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1),
        16 * (1 / 16 : ℝ) ^ k * (if d.rho o b ≤ 2 ^ k / ε then d.mass b else 0) := fun b => by
    have hx0 := mul_nonneg hε.le (localDrift_rho_nonneg d o b)
    have e : (1 / (1 + ε * d.rho o b) ^ 2) ^ 2 = 1 / (1 + ε * d.rho o b) ^ 4 := by
      rw [div_pow, one_pow, ← pow_mul]
    rw [e]
    refine (mul_le_mul_of_nonneg_left (localDrift_layer hx0 N (hxN b)) (hc b)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : ε * d.rho o b ≤ 2 ^ k ↔ d.rho o b ≤ 2 ^ k / ε := by
      rw [le_div_iff₀ hε, mul_comm]
    by_cases hk : d.rho o b ≤ 2 ^ k / ε
    · simp only [hk, hiff.mpr hk, ↓reduceIte]
      ring
    · have hk' : ¬ ε * d.rho o b ≤ 2 ^ k := fun h => hk (hiff.mp h)
      simp only [hk, hk', ↓reduceIte]
      ring
  have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 4) ^ (N + 1) := by positivity
    linarith
  calc ∑ b, d.mass b * (1 / (1 + ε * d.rho o b) ^ 2) ^ 2
      ≤ ∑ b, ∑ k ∈ Finset.range (N + 1),
          16 * (1 / 16 : ℝ) ^ k * (if d.rho o b ≤ 2 ^ k / ε then d.mass b else 0) :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = ∑ k ∈ Finset.range (N + 1),
          16 * (1 / 16 : ℝ) ^ k * ∑ b, (if d.rho o b ≤ 2 ^ k / ε then d.mass b else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), 16 * (1 / 16 : ℝ) ^ k * (KV * (2 ^ k / ε) ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hV _ (by
          rw [le_div_iff₀ hε, one_mul]
          exact hε1.trans (one_le_pow₀ (by norm_num)))) (by positivity)
    _ = 16 * KV / ε ^ 2 * ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h4 : (1 / 16 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 = (1 / 4) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
          norm_num
        rw [← h4, div_pow]
        ring
    _ ≤ 16 * KV / ε ^ 2 * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 22 * KV / ε ^ 2 := by
        rw [show 16 * KV / ε ^ 2 * (4 / 3) = (64 / 3) * KV / ε ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-! ### The response under the gap -/

/-- Consequences of (5.11) used below: positive mass, `D ≥ 0` symmetric, `C`
symmetric with `∑_b |C_ab|² = 𝔪c_a`, `|𝒬_ab| = c_bD_ab`, `‖𝒬‖_{L²(c)} ≤ q` and `𝒮 = I + 𝒬𝒮`. -/
private theorem localDrift_setup {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, 0 ≤ d.D a b) ∧ (∀ a b, d.D a b = d.D b a) ∧
      (∀ a b, d.C a b = d.C b a) ∧ (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧
      (∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b) ∧
      (∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
        q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2) ∧
      ∀ f : Site l → ℂ, d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f) := by
  obtain ⟨hsym, -, -, -, -, hsum, hmass, -, hdet, hQ⟩ :=
    resp_markov hH hHr d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCs : ∀ a b, d.C a b = d.C b a := fun a b => by
    have := congrFun (congrFun hsym b) a
    rwa [transpose_apply] at this
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
  have hDs : ∀ a b, d.D a b = d.D b a := fun a b => by
    simp only [RespData.D, hCs a b]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : ∀ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * (d.mass b * d.D a b) := fun b => by
      have := (hc a).ne'
      have := (hc b).ne'
      have := hm.ne'
      rw [RespData.D]
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, hsum a, mul_one]
  have hQn : ∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b := fun a b => by
    have hya := hy a
    have hyb := hy b
    simp only [RespData.Qd, RespData.D, RespData.C, RespData.mass, RespData.h, of_apply,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hβ, abs_of_pos (div_pos hyb hya), abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le,
      Real.sq_sqrt hyb.le]
    field_simp
  have hS : ∀ f : Site l → ℂ, d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f) := fun f => by
    have h2 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
    have h3 : d.S = 1 + d.Qd * d.S := by
      rw [Matrix.sub_mul, Matrix.one_mul] at h2
      rw [← h2]
      abel
    conv_lhs => rw [h3]
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
  exact ⟨hc, hD0, hDs, hCs, hrow, hQn, hQ, hS⟩

/-- `∫_b R_ab^j D_ab ≤ I_k` for `j ≤ k`, from (5.10). -/
private theorem localDrift_moment (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a)
    (hD : ∀ a b, 0 ≤ d.D a b) {j k : ℕ} (hjk : j ≤ k) (a : Site l) :
    ∑ b, d.mass b * (1 + d.rho a b) ^ j * d.D a b ≤ d.I k := by
  refine le_trans (Finset.sum_le_sum fun b _ => ?_)
    (le_ciSup (Finite.bddAbove_range
      (fun a => ∑ b, d.mass b * (1 + d.rho a b) ^ k * d.D a b)) a)
  have h1 : 1 ≤ 1 + d.rho a b := by linarith [localDrift_rho_nonneg d a b]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hjk) (hc b)) (hD a b)

/-- `∫_b D_ab² ≤ J₀`. -/
private theorem localDrift_J (d : RespData l) (a : Site l) :
    ∑ b, d.mass b * d.D a b ^ 2 ≤ d.J 0 := by
  refine le_ciSup_of_le (Finite.bddAbove_range _) a (le_of_eq ?_)
  simp

/-! ### The sup-norm of `𝒮` -/

/-- The sup-norm bound of (5.33) for `𝒮f` with `‖f‖_∞ ≤ 1`: the weighted
conjugation gives `‖w𝒮f‖_{2,c} ≤ M` around each center, and splitting `∫_x D_ax|(𝒮f)_x|` at
`ρ_ax = 2K` closes with the moment of order `8`. -/
private theorem localDrift_sup (d : RespData l) {q J KV K : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hK : 1 ≤ K) (hmass : ∀ a, 0 < d.mass a) (hD : ∀ a b, 0 ≤ d.D a b)
    (hDs : ∀ a b, d.D a b = d.D b a) (hQn : ∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b)
    (hQ : ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
      q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2)
    (hS : ∀ f : Site l → ℂ, d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f))
    (hJ : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J)
    (hm2 : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ 2 * d.D a b ≤ K)
    (hm8 : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ 8 * d.D a b ≤ K)
    (hV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (f : Site l → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : Site l) :
    ‖(d.S *ᵥ f) a‖ ≤ 2 + 2 * ((1 + 2 * K) ^ 2 *
      (2 / (1 - q) * (Real.sqrt (22 * KV) / ((1 - q) / (6 * K))))) * Real.sqrt J := by
  set g := d.S *ᵥ f with hgdef
  have hg : g = f + d.Qd *ᵥ g := hS f
  set ε := (1 - q) / (6 * K) with hεdef
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hK0 : 0 < K := by linarith
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    linarith [hq.1]
  have h3 : 3 * ε * K = (1 - q) / 2 := by
    rw [hεdef]
    field_simp
    ring
  set M := 2 / (1 - q) * (Real.sqrt (22 * KV) / ε) with hM
  set T := 2 * K with hT
  have hT0 : 0 ≤ T := by positivity
  have hρ := localDrift_rho_nonneg d
  have hW0 : ∀ o x, 0 < 1 / (1 + ε * d.rho o x) ^ 2 := fun o x => by
    have := mul_nonneg hε0.le (hρ o x)
    positivity
  -- the weighted bound around each center
  have hN : ∀ o, Real.sqrt (∑ x, d.mass x * (1 / (1 + ε * d.rho o x) ^ 2 * ‖g x‖) ^ 2) ≤ M :=
    fun o => by
    have hc := localDrift_conj d hmass hD hDs hQn hQ hq.1 hm2 hε0.le hε1 o f g hg
    rw [h3] at hc
    have hf2 : Real.sqrt (∑ x, d.mass x * (1 / (1 + ε * d.rho o x) ^ 2 * ‖f x‖) ^ 2) ≤
        Real.sqrt (22 * KV) / ε := by
      have hvol := localDrift_volume d (fun a => (hmass a).le) o (hV o) hε0 hε1
      have hle : ∑ x, d.mass x * (1 / (1 + ε * d.rho o x) ^ 2 * ‖f x‖) ^ 2 ≤
          ∑ x, d.mass x * (1 / (1 + ε * d.rho o x) ^ 2) ^ 2 :=
        Finset.sum_le_sum fun x _ => by
          have hw := (hW0 o x).le
          refine mul_le_mul_of_nonneg_left ?_ (hmass x).le
          exact pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _))
            (mul_le_of_le_one_right hw (hf x)) 2
      refine (Real.sqrt_le_sqrt (hle.trans hvol)).trans_eq ?_
      rw [Real.sqrt_div' _ (sq_nonneg ε), Real.sqrt_sq hε0.le]
    set X := Real.sqrt (∑ x, d.mass x * (1 / (1 + ε * d.rho o x) ^ 2 * ‖g x‖) ^ 2)
    have hX : (1 - q) / 2 * X ≤ Real.sqrt (22 * KV) / ε := by
      have e : 1 - q - (1 - q) / 2 = (1 - q) / 2 := by ring
      rw [e] at hc
      exact hc.trans hf2
    calc X = 2 / (1 - q) * ((1 - q) / 2 * X) := by
          field_simp
      _ ≤ M := mul_le_mul_of_nonneg_left hX (by positivity)
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => ‖g x‖)
  set G := ‖g x₀‖ with hGdef
  have hG0 : 0 ≤ G := norm_nonneg _
  have hpt : ∀ a, ‖g a‖ ≤ 1 + (1 + T) ^ 2 * M * Real.sqrt J + G / 2 := fun a => by
    have hga : ‖g a‖ ≤ ‖f a‖ + ∑ x, d.mass x * d.D a x * ‖g x‖ := by
      conv_lhs => rw [hg]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, hQn]
    have hsplit : ∀ x, ‖g x‖ ≤ (1 + T) ^ 2 * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖) +
        G * (1 + d.rho a x) ^ 8 / (1 + T) ^ 8 := fun x => by
      have hgx := norm_nonneg (g x)
      have hfar : 0 ≤ G * (1 + d.rho a x) ^ 8 / (1 + T) ^ 8 := by
        have := hρ a x
        positivity
      by_cases hx : d.rho a x ≤ T
      · have hone : 1 ≤ (1 + T) ^ 2 * (1 / (1 + ε * d.rho a x) ^ 2) := by
          have hpos : 0 < (1 + ε * d.rho a x) ^ 2 := by
            have := mul_nonneg hε0.le (hρ a x)
            positivity
          rw [mul_one_div, one_le_div hpos]
          refine pow_le_pow_left₀ (by nlinarith [hρ a x]) ?_ 2
          nlinarith [hρ a x]
        nlinarith
      · push Not at hx
        have hone : 1 ≤ (1 + d.rho a x) ^ 8 / (1 + T) ^ 8 := by
          rw [one_le_div (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (by linarith) 8
        have hnear : 0 ≤ (1 + T) ^ 2 * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖) := by
          have := (hW0 a x).le
          positivity
        have : ‖g x‖ ≤ G * (1 + d.rho a x) ^ 8 / (1 + T) ^ 8 := by
          rw [mul_div_assoc]
          exact (hx₀ x).trans (le_mul_of_one_le_right hG0 hone)
        linarith
    have hsum : ∑ x, d.mass x * d.D a x * ‖g x‖ ≤
        (1 + T) ^ 2 * (∑ x, (d.mass x * d.D a x) * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖)) +
          G / (1 + T) ^ 8 * ∑ x, d.mass x * (1 + d.rho a x) ^ 8 * d.D a x := by
      calc ∑ x, d.mass x * d.D a x * ‖g x‖
          ≤ ∑ x, d.mass x * d.D a x * ((1 + T) ^ 2 * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖) +
              G * (1 + d.rho a x) ^ 8 / (1 + T) ^ 8) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hsplit x) (mul_nonneg (hmass x).le (hD a x))
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
    have hCS : ∑ x, (d.mass x * d.D a x) * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖) ≤
        Real.sqrt J * M := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun x => Real.sqrt (d.mass x) * d.D a x)
        (fun x => Real.sqrt (d.mass x) * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖))
      have e1 : ∀ x, Real.sqrt (d.mass x) * d.D a x *
          (Real.sqrt (d.mass x) * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖)) =
          (d.mass x * d.D a x) * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖) := fun x => by
        have := Real.mul_self_sqrt (hmass x).le
        linear_combination (d.D a x * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖)) * this
      have e2 : ∀ x, (Real.sqrt (d.mass x) * d.D a x) ^ 2 = d.mass x * d.D a x ^ 2 := fun x => by
        rw [mul_pow, Real.sq_sqrt (hmass x).le]
      have e3 : ∀ x, (Real.sqrt (d.mass x) * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖)) ^ 2 =
          d.mass x * (1 / (1 + ε * d.rho a x) ^ 2 * ‖g x‖) ^ 2 := fun x => by
        rw [mul_pow, Real.sq_sqrt (hmass x).le]
      simp only [e1, e2, e3] at h
      exact h.trans (mul_le_mul (Real.sqrt_le_sqrt (hJ a)) (hN a) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    have hfar : G / (1 + T) ^ 8 * ∑ x, d.mass x * (1 + d.rho a x) ^ 8 * d.D a x ≤ G / 2 := by
      have hT8 : 2 * K ≤ (1 + T) ^ 8 := by
        have := le_self_pow₀ (show 1 ≤ 1 + T by linarith) (show 8 ≠ 0 by norm_num)
        linarith
      calc G / (1 + T) ^ 8 * ∑ x, d.mass x * (1 + d.rho a x) ^ 8 * d.D a x
          ≤ G / (1 + T) ^ 8 * K := mul_le_mul_of_nonneg_left (hm8 a) (by positivity)
        _ ≤ G / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hmid := mul_le_mul_of_nonneg_left hCS (show 0 ≤ (1 + T) ^ 2 by positivity)
    have := hf a
    nlinarith
  have h0 := hpt x₀
  have hGb : G ≤ 2 + 2 * ((1 + T) ^ 2 * M) * Real.sqrt J := by
    rw [← hGdef] at h0
    nlinarith
  exact (hx₀ a).trans hGb

/-! ### The drift `g`, `v` and `𝒱` -/

/-- `|g_a| ≤ ‖B‖` from the Euclidean norms of the row and column of `C` at `a`, as in the proof
of (5.18). -/
private theorem localDrift_gd_le (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C a b = d.C b a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    {t : ℝ} (ht : 0 ≤ t) (hB : OpNormLe d.B t) (a : Site l) : ‖d.gd a‖ ≤ t := by
  set r : Site l → ℂ := fun y => d.C a y with hr
  have hCBC : (d.C * d.B * d.C) a a = ∑ y, r y * (d.B *ᵥ r) y := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply]
    simp only [hr, mulVec, dotProduct, hCs _ a]
  have hr2 : ∑ y, ‖r y‖ ^ 2 = d.m * d.mass a := hrow a
  have hpos : 0 < d.m * d.mass a := mul_pos hm (hmass a)
  have hnorm : ‖(d.C * d.B * d.C) a a‖ ≤ t * (d.m * d.mass a) := by
    rw [hCBC]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have hBr : Real.sqrt (∑ y, ‖(d.B *ᵥ r) y‖ ^ 2) ≤ t * Real.sqrt (∑ y, ‖r y‖ ^ 2) := by
      refine (Real.sqrt_le_sqrt (hB r)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    refine (mul_le_mul_of_nonneg_left hBr (Real.sqrt_nonneg _)).trans_eq ?_
    rw [hr2, mul_left_comm, Real.mul_self_sqrt hpos.le]
  rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos]
  exact hnorm

/-- `‖M + N‖ ≤ s + t` from `‖M‖ ≤ s` and `‖N‖ ≤ t`. -/
private theorem localDrift_opNorm_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  intro x
  have h1 : ∀ v : Site l → ℂ, Real.sqrt (∑ a, (fun _ => (1 : ℝ)) a * ‖v a‖ ^ 2) =
      Real.sqrt (∑ a, ‖v a‖ ^ 2) := fun v => by simp
  have htri := localDrift_sqrt_add (c := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (M *ᵥ x) (N *ᵥ x)
  rw [h1, h1, h1, ← add_mulVec] at htri
  have hM' : Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ s * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hM x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  have hN' : Real.sqrt (∑ a, ‖(N *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hN x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hX := Real.sqrt_nonneg (∑ a, ‖x a‖ ^ 2)
  have hfin : Real.sqrt (∑ a, ‖((M + N) *ᵥ x) a‖ ^ 2) ≤
      (s + t) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by linarith
  have h0 : 0 ≤ ∑ a, ‖((M + N) *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h0' : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
  rwa [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt h0'] at this

/-- `‖diag(v)‖ ≤ t` when `|v_a| ≤ t` for all `a`. -/
private theorem localDrift_opNorm_diag {v : Site l → ℂ} {t : ℝ} (hv : ∀ a, ‖v a‖ ≤ t) :
    OpNormLe (diagonal v) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

/-- The row sum `∑_b |𝒮_ab|` is the value at `a` of `𝒮f` for a test vector `‖f‖_∞ ≤ 1`. -/
private theorem localDrift_row (S : Matrix (Site l) (Site l) ℂ) (a : Site l) :
    ∃ f : Site l → ℂ, (∀ b, ‖f b‖ ≤ 1) ∧ ∑ b, ‖S a b‖ = ‖(S *ᵥ f) a‖ := by
  refine ⟨fun b => starRingEnd ℂ (S a b) / (‖S a b‖ : ℂ), fun b => ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  · have e : (S *ᵥ fun b => starRingEnd ℂ (S a b) / (‖S a b‖ : ℂ)) a =
        ((∑ b, ‖S a b‖ : ℝ) : ℂ) := by
      rw [mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_div_assoc, Complex.mul_conj']
      by_cases h : ‖S a b‖ = 0
      · simp [h]
      · have : (‖S a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
        field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun b _ => norm_nonneg _)]

/-- `|v_a| ≤ (∑_b |𝒮_ab|) max_b |g_b|`. -/
private theorem localDrift_v_le (d : RespData l) {s t : ℝ} (hS : ∀ a, ∑ b, ‖d.S a b‖ ≤ s)
    (hg : ∀ a, ‖d.gd a‖ ≤ t) (ht : 0 ≤ t) (a : Site l) : ‖d.v a‖ ≤ s * t := by
  rw [RespData.v, mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b, ‖d.S a b * d.gd b‖ ≤ ∑ b, ‖d.S a b‖ * t :=
        Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hg b) (norm_nonneg _)
    _ = (∑ b, ‖d.S a b‖) * t := by rw [Finset.sum_mul]
    _ ≤ s * t := mul_le_mul_of_nonneg_right (hS a) ht

/-! ### The trace pairing -/

/-- The trace pairing (5.19) with the `L²(c)` bound on the rows of `ℋ` and the
smoothing bound of `C`: `|∫_a f_a g_a| ≤ (C_q J^{3/4}𝒜/𝔪) ∫_y (∫_a D_ya|f_a|²)^{1/2}`. -/
private theorem localDrift_pair (d : RespData l) {Cq J Ac : ℝ} (hm : 0 < d.m)
    (hmass : ∀ a, 0 < d.mass a) (hD : ∀ a b, 0 ≤ d.D a b) (hDs : ∀ a b, d.D a b = d.D b a)
    (hBe : ∀ a b, d.B a b = d.C a b * d.Hk a b / (d.m : ℂ))
    (hH : ∀ a, ∑ b, d.mass b * ‖d.Hk a b‖ ^ 2 ≤ Cq ^ 2 * J) (hCq : 0 ≤ Cq)
    (hsm : ∀ a x, ∑ b, d.D a b * ‖(d.C *ᵥ x) b‖ ^ 2 ≤ Real.sqrt J * Ac ^ 2 * ∑ b, ‖x b‖ ^ 2)
    (hA : 0 ≤ Ac) (f : Site l → ℂ) :
    ‖∑ a, (d.mass a : ℂ) * f a * d.gd a‖ ≤
      Cq * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m *
        ∑ y, d.mass y * Real.sqrt (∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2) := by
  set z : Site l → Site l → ℂ := fun y a => f a * d.C a y with hz
  set K0 := Cq * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac with hK0
  have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hid : ∑ a, (d.mass a : ℂ) * f a * d.gd a =
      (∑ y, ∑ x, d.B y x * (d.C *ᵥ z y) x) / (d.m : ℂ) := by
    have e1 : ∑ a, f a * (d.C * d.B * d.C) a a = ∑ y, ∑ x, d.B y x * (d.C *ᵥ z y) x := by
      simp only [hz, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [← e1, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass a).ne'
    rw [RespData.gd]
    push_cast
    field_simp
  have hCn : ∀ y x, ‖d.C y x‖ ^ 2 = d.m * d.mass y * d.mass x * d.D y x := fun y x => by
    have := (hmass y).ne'
    have := (hmass x).ne'
    have := hm.ne'
    rw [RespData.D]
    field_simp
  have hBn : ∀ y x, ‖d.B y x‖ = Real.sqrt (d.mass y) / Real.sqrt d.m *
      (Real.sqrt (d.mass x) * ‖d.Hk y x‖ * Real.sqrt (d.D y x)) := fun y x => by
    have hC : ‖d.C y x‖ = Real.sqrt d.m * Real.sqrt (d.mass y) * Real.sqrt (d.mass x) *
        Real.sqrt (d.D y x) := by
      rw [← Real.sqrt_sq (norm_nonneg (d.C y x)), hCn,
        Real.sqrt_mul (mul_nonneg (mul_nonneg hm.le (hmass y).le) (hmass x).le),
        Real.sqrt_mul (mul_nonneg hm.le (hmass y).le), Real.sqrt_mul hm.le]
    have hsm0 : 0 < Real.sqrt d.m := Real.sqrt_pos.mpr hm
    rw [hBe, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, hC]
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  have hzn : ∀ y, ∑ a, ‖z y a‖ ^ 2 = d.m * d.mass y * ∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2 :=
    fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hz]
    rw [norm_mul, mul_pow, hCn, hDs a y]
    ring
  have hrow : ∀ y, ∑ x, ‖d.B y x‖ * ‖(d.C *ᵥ z y) x‖ ≤
      K0 * (d.mass y * Real.sqrt (∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2)) := fun y => by
    set Y := ∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2 with hY
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (hmass a).le (hD y a)) (sq_nonneg _)
    have e : ∀ x, ‖d.B y x‖ * ‖(d.C *ᵥ z y) x‖ = Real.sqrt (d.mass y) / Real.sqrt d.m *
        ((Real.sqrt (d.mass x) * ‖d.Hk y x‖) * (Real.sqrt (d.D y x) * ‖(d.C *ᵥ z y) x‖)) :=
      fun x => by rw [hBn]; ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun x => Real.sqrt (d.mass x) * ‖d.Hk y x‖)
      (fun x => Real.sqrt (d.D y x) * ‖(d.C *ᵥ z y) x‖)
    have e2 : ∀ x, (Real.sqrt (d.mass x) * ‖d.Hk y x‖) ^ 2 = d.mass x * ‖d.Hk y x‖ ^ 2 :=
      fun x => by rw [mul_pow, Real.sq_sqrt (hmass x).le]
    have e3 : ∀ x, (Real.sqrt (d.D y x) * ‖(d.C *ᵥ z y) x‖) ^ 2 =
        d.D y x * ‖(d.C *ᵥ z y) x‖ ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt (hD y x)]
    simp only [e2, e3] at hcs
    have h1 : Real.sqrt (∑ x, d.mass x * ‖d.Hk y x‖ ^ 2) ≤ Cq * Real.sqrt J := by
      refine (Real.sqrt_le_sqrt (hH y)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCq]
    have h2 : Real.sqrt (∑ x, d.D y x * ‖(d.C *ᵥ z y) x‖ ^ 2) ≤
        Real.sqrt (Real.sqrt J) * Ac * (Real.sqrt d.m * Real.sqrt (d.mass y) * Real.sqrt Y) := by
      refine (Real.sqrt_le_sqrt (hsm y (z y))).trans_eq ?_
      rw [hzn, Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)),
        Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq hA,
        Real.sqrt_mul (mul_nonneg hm.le (hmass y).le), Real.sqrt_mul hm.le]
    have hfin := hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _)
      (mul_nonneg hCq (Real.sqrt_nonneg _)))
    have hpre : 0 ≤ Real.sqrt (d.mass y) / Real.sqrt d.m :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left hfin hpre).trans_eq ?_
    have hsm0 : 0 < Real.sqrt d.m := Real.sqrt_pos.mpr hm
    rw [hK0]
    field_simp
    rw [Real.sq_sqrt (hmass y).le]
    ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  have hb : ‖∑ y, ∑ x, d.B y x * (d.C *ᵥ z y) x‖ ≤
      ∑ y, K0 * (d.mass y * Real.sqrt (∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans (hrow y))
    rw [norm_mul]
  rw [div_le_iff₀ hm]
  refine hb.trans_eq ?_
  rw [← Finset.mul_sum]
  field_simp

/-- The weighted bound on `g` in the proof of (5.18): for `w = (1 + ερ_{o·})^{−2}`,
`‖wg‖_{2,c} ≤ (C_q J^{3/4}𝒜/𝔪)√(22K_V K)/ε`, testing the pairing (5.19) against
`f = w²ḡ`. -/
private theorem localDrift_wg (d : RespData l) {Cq J Ac KV K ε : ℝ} (hm : 0 < d.m)
    (hmass : ∀ a, 0 < d.mass a) (hD : ∀ a b, 0 ≤ d.D a b) (hDs : ∀ a b, d.D a b = d.D b a)
    (hBe : ∀ a b, d.B a b = d.C a b * d.Hk a b / (d.m : ℂ))
    (hH : ∀ a, ∑ b, d.mass b * ‖d.Hk a b‖ ^ 2 ≤ Cq ^ 2 * J) (hCq : 0 ≤ Cq)
    (hsm : ∀ a x, ∑ b, d.D a b * ‖(d.C *ᵥ x) b‖ ^ 2 ≤ Real.sqrt J * Ac ^ 2 * ∑ b, ‖x b‖ ^ 2)
    (hA : 0 ≤ Ac) (hm4 : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ 4 * d.D a b ≤ K)
    (o : Site l)
    (hV : ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho o b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.sqrt (∑ a, d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖d.gd a‖) ^ 2) ≤
      Cq * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m * (Real.sqrt (22 * KV * K) / ε) := by
  set W : Site l → ℝ := fun a => 1 / (1 + ε * d.rho o a) ^ 2 with hW
  set U : Site l → ℝ := fun a => (1 + ε * d.rho o a) ^ 2 with hU
  have hρ := localDrift_rho_nonneg d
  have hU1 : ∀ a, 1 ≤ U a := fun a => by
    have := mul_nonneg hε.le (hρ o a)
    exact one_le_pow₀ (by linarith)
  have hWU : ∀ a, W a * U a = 1 := fun a => by
    have : U a ≠ 0 := by linarith [hU1 a]
    simp only [hW, hU] at this ⊢
    rw [one_div, inv_mul_cancel₀ this]
  have hW0 : ∀ a, 0 < W a := fun a => by
    have := hU1 a
    simp only [hW, hU] at this ⊢
    positivity
  set L := Cq * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m with hL
  have hL0 : 0 ≤ L := by positivity
  set X2 := ∑ a, d.mass a * (W a * ‖d.gd a‖) ^ 2 with hX2
  have hX20 : 0 ≤ X2 := Finset.sum_nonneg fun a _ => mul_nonneg (hmass a).le (sq_nonneg _)
  set f : Site l → ℂ := fun a => ((W a ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (d.gd a) with hf
  have hfn : ∀ a, ‖f a‖ ^ 2 = W a ^ 4 * ‖d.gd a‖ ^ 2 := fun a => by
    simp only [hf]
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    ring
  -- the pairing of `f` with `g` is `‖wg‖²`
  have hpair : ∑ a, (d.mass a : ℂ) * f a * d.gd a = (X2 : ℂ) := by
    rw [hX2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hf]
    rw [mul_assoc, mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have hX2le : X2 ≤ L * ∑ y, d.mass y * Real.sqrt (∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2) := by
    have := localDrift_pair d hm hmass hD hDs hBe hH hCq hsm hA f
    rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX20] at this
    exact this
  -- Cauchy–Schwarz with the weights `w` and `w⁻¹`
  set Y : Site l → ℝ := fun y => ∑ a, d.mass a * d.D y a * ‖f a‖ ^ 2 with hY
  have hY0 : ∀ y, 0 ≤ Y y := fun y => Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (hmass a).le (hD y a)) (sq_nonneg _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => Real.sqrt (d.mass y) * W y)
    (fun y => Real.sqrt (d.mass y) * Real.sqrt (Y y) * U y)
  have e1 : ∀ y, Real.sqrt (d.mass y) * W y * (Real.sqrt (d.mass y) * Real.sqrt (Y y) * U y) =
      d.mass y * Real.sqrt (Y y) := fun y => by
    have h1 := Real.mul_self_sqrt (hmass y).le
    have h2 := hWU y
    linear_combination (W y * U y * Real.sqrt (Y y)) * h1 + d.mass y * Real.sqrt (Y y) * h2
  have e2 : ∀ y, (Real.sqrt (d.mass y) * W y) ^ 2 = d.mass y * (1 / (1 + ε * d.rho o y) ^ 2) ^ 2 :=
    fun y => by rw [mul_pow, Real.sq_sqrt (hmass y).le]
  have e3 : ∀ y, (Real.sqrt (d.mass y) * Real.sqrt (Y y) * U y) ^ 2 =
      d.mass y * Y y * U y ^ 2 := fun y => by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hmass y).le, Real.sq_sqrt (hY0 y)]
  simp only [e1, e2, e3] at hcs
  have hvol := localDrift_volume d (fun a => (hmass a).le) o hV hε hε1
  -- `∫_y c_y Y_y w_y^{−2} ≤ K‖wg‖²`
  have hback : ∑ y, d.mass y * Y y * U y ^ 2 ≤ K * X2 := by
    have hshift : ∀ a y, U y ^ 2 ≤ U a ^ 2 * (1 + d.rho a y) ^ 4 := fun a y => by
      have t := localDrift_rho_triangle d o a y
      have h0 := mul_nonneg hε.le (hρ o a)
      have h1 := hρ a y
      have hle : 1 + ε * d.rho o y ≤ (1 + ε * d.rho o a) * (1 + d.rho a y) := by
        nlinarith [mul_le_mul_of_nonneg_right hε1 h1, mul_nonneg h0 h1]
      have h0' : 0 ≤ 1 + ε * d.rho o y := by nlinarith [hρ o y]
      have := pow_le_pow_left₀ h0' hle 4
      simp only [hU]
      calc ((1 + ε * d.rho o y) ^ 2) ^ 2 = (1 + ε * d.rho o y) ^ 4 := by ring
        _ ≤ ((1 + ε * d.rho o a) * (1 + d.rho a y)) ^ 4 := this
        _ = ((1 + ε * d.rho o a) ^ 2) ^ 2 * (1 + d.rho a y) ^ 4 := by ring
    calc ∑ y, d.mass y * Y y * U y ^ 2
        = ∑ a, d.mass a * ‖f a‖ ^ 2 * ∑ y, d.mass y * d.D a y * U y ^ 2 := by
          simp only [hY, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hDs y a]
          ring
      _ ≤ ∑ a, d.mass a * ‖f a‖ ^ 2 * (U a ^ 2 * K) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hmass a).le (sq_nonneg _))
          calc ∑ y, d.mass y * d.D a y * U y ^ 2
              ≤ ∑ y, U a ^ 2 * (d.mass y * (1 + d.rho a y) ^ 4 * d.D a y) :=
                Finset.sum_le_sum fun y _ => by
                  have := mul_le_mul_of_nonneg_left (hshift a y)
                    (mul_nonneg (hmass y).le (hD a y))
                  linarith
            _ ≤ U a ^ 2 * K := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (hm4 a) (sq_nonneg _)
      _ = K * X2 := by
          rw [hX2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hfn]
          have h := hWU a
          linear_combination (K * d.mass a * ‖d.gd a‖ ^ 2 * W a ^ 2 * (W a * U a + 1)) * h
  set X := Real.sqrt X2 with hX
  have hXX : X2 = X * X := (Real.mul_self_sqrt hX20).symm
  have hK0 : 0 ≤ K := by
    have := (Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hmass b).le (pow_nonneg (by linarith [hρ o b]) 4)) (hD o b)).trans
        (hm4 o)
    exact this
  have hmain : X * X ≤ L * (Real.sqrt (22 * KV * K) / ε) * X := by
    rw [← hXX]
    refine hX2le.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hL0
    have hs1 : Real.sqrt (∑ y, d.mass y * (1 / (1 + ε * d.rho o y) ^ 2) ^ 2) ≤
        Real.sqrt (22 * KV) / ε := by
      refine (Real.sqrt_le_sqrt hvol).trans_eq ?_
      rw [Real.sqrt_div' _ (sq_nonneg ε), Real.sqrt_sq hε.le]
    have hs2 : Real.sqrt (∑ y, d.mass y * Y y * U y ^ 2) ≤ Real.sqrt K * X := by
      refine (Real.sqrt_le_sqrt hback).trans_eq ?_
      rw [Real.sqrt_mul hK0]
    refine (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    have hKV : 0 ≤ 22 * KV := by
      have := hV 1 le_rfl
      have h0 : 0 ≤ ∑ b, (if d.rho o b ≤ 1 then d.mass b else 0) :=
        Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact (hmass b).le
          · exact le_rfl
      nlinarith
    rw [Real.sqrt_mul hKV]
    ring
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right (by linarith) h0

/-! ### Local and global bounds -/

/-- `√J · J^{1/4} = J^{3/4}`. -/
private theorem localDrift_rpow {J : ℝ} (hJ : 0 ≤ J) :
    Real.sqrt J * Real.sqrt (Real.sqrt J) = J ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hJ, ← Real.rpow_add' hJ (by norm_num)]
  norm_num

/-- The local bound behind (5.18) and (5.36): for
`0 < ε ≤ (1 − q)/(6K)` and `εr ≤ 1`, `∫_{ρ_oa ≤ r} c_a|v_a|² ≤ (8/(1 − q) · (C_q J^{3/4}𝒜/𝔪) ·
√(22K_V K)/ε)²`, with `C_q = (2 + q)/(1 − q)²`. -/
private theorem localDrift_ball {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q J Ac KV KI K ε r : ℝ} (d : RespData l) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) {k : ℕ} (hk : 4 ≤ k) (hguard : RespGuard d q J Ac KV KI k)
    (hA : 0 ≤ Ac) (hK : 1 ≤ K) (hKI : KI ≤ K) (o : Site l) (hε : 0 < ε)
    (hεK : ε ≤ (1 - q) / (6 * K)) (hεr : ε * r ≤ 1) :
    ∑ a, (if d.rho o a ≤ r then d.mass a * ‖d.v a‖ ^ 2 else 0) ≤
      (8 / (1 - q) * ((2 + q) / (1 - q) ^ 2 * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m *
        (Real.sqrt (22 * KV * K) / ε))) ^ 2 := by
  obtain ⟨hgap, hJ0, hsmo, hI, hV, -⟩ := hguard
  obtain ⟨hmass, hD, hDs, -, -, hQn, hQ, hS⟩ := localDrift_setup hH hHr d hm hβ hν hG hq hgap
  obtain ⟨hBe, hH2, -⟩ := resp_drift hH hHr d hm hβ hν hG hq hgap hJ0
  have hsm := (resp_smoothing hH hHr d hm hβ hν hG hJ0 hA hsmo d.C (Set.mem_insert _ _)).2
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hCq : 0 ≤ (2 + q) / (1 - q) ^ 2 := div_nonneg (by linarith [hq.1]) (sq_nonneg _)
  have hε1 : ε ≤ 1 := hεK.trans (by
    rw [div_le_one (by positivity)]
    linarith [hq.1])
  have hmom : ∀ j, j ≤ k → ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ j * d.D a b ≤ K :=
    fun j hj a => ((localDrift_moment d (fun a => (hmass a).le) hD hj a).trans hI).trans hKI
  have hwg := localDrift_wg d hm hmass hD hDs hBe hH2 hCq hsm hA (hmom 4 hk) o (hV o) hε hε1
  have hconj := localDrift_conj d hmass hD hDs hQn hQ hq.1 (hmom 2 (by omega)) hε.le hε1 o
    d.gd d.v (hS d.gd)
  set Bg := (2 + q) / (1 - q) ^ 2 * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m *
    (Real.sqrt (22 * KV * K) / ε) with hBg
  set Xv := Real.sqrt (∑ a, d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖d.v a‖) ^ 2) with hXv
  have hXv0 : 0 ≤ Xv := Real.sqrt_nonneg _
  have h3 : 3 * ε * K ≤ (1 - q) / 2 := by
    have := mul_le_mul_of_nonneg_left hεK (show (0 : ℝ) ≤ 3 * K by linarith)
    have e : 3 * K * ((1 - q) / (6 * K)) = (1 - q) / 2 := by
      field_simp
      ring
    linarith
  have hXvB : Xv ≤ 2 / (1 - q) * Bg := by
    have h1 : (1 - q) / 2 * Xv ≤ Bg := by
      have := mul_le_mul_of_nonneg_right (show (1 - q) / 2 ≤ 1 - q - 3 * ε * K by linarith) hXv0
      exact this.trans (hconj.trans hwg)
    calc Xv = 2 / (1 - q) * ((1 - q) / 2 * Xv) := by field_simp
      _ ≤ 2 / (1 - q) * Bg := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hball : ∀ a, (if d.rho o a ≤ r then d.mass a * ‖d.v a‖ ^ 2 else 0) ≤
      16 * (d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖d.v a‖) ^ 2) := fun a => by
    have hρ := localDrift_rho_nonneg d o a
    have hn : 0 ≤ 16 * (d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖d.v a‖) ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg (hmass a).le (sq_nonneg _))
    split_ifs with h
    · have hpos : 0 < 1 + ε * d.rho o a := by nlinarith
      have hle : (1 + ε * d.rho o a) ^ 2 ≤ 4 := by
        have : ε * d.rho o a ≤ 1 := (mul_le_mul_of_nonneg_left h hε.le).trans hεr
        nlinarith
      have e : 16 * (d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖d.v a‖) ^ 2) =
          d.mass a * ‖d.v a‖ ^ 2 * (16 / ((1 + ε * d.rho o a) ^ 2) ^ 2) := by
        field_simp
      rw [e]
      refine le_mul_of_one_le_right (mul_nonneg (hmass a).le (sq_nonneg _)) ?_
      rw [one_le_div (by positivity)]
      nlinarith
    · exact hn
  calc ∑ a, (if d.rho o a ≤ r then d.mass a * ‖d.v a‖ ^ 2 else 0)
      ≤ ∑ a, 16 * (d.mass a * (1 / (1 + ε * d.rho o a) ^ 2 * ‖d.v a‖) ^ 2) :=
        Finset.sum_le_sum fun a _ => hball a
    _ = (4 * Xv) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, hXv, Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hmass a).le (sq_nonneg _))]
        norm_num
    _ ≤ (8 / (1 - q) * Bg) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have := mul_le_mul_of_nonneg_left hXvB (show (0 : ℝ) ≤ 4 by norm_num)
        linarith [show 4 * (2 / (1 - q) * Bg) = 8 / (1 - q) * Bg by ring]

/-- The global half of (5.18) and (5.33): from `∑_b |𝒮_ab| ≤ s` and
`‖B‖ ≤ t`, `‖v‖_∞ ≤ st` and `‖𝒱‖ ≤ st + t`. -/
private theorem localDrift_global (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C a b = d.C b a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    {s t : ℝ} (hs : ∀ a, ∑ b, ‖d.S a b‖ ≤ s) (ht : 0 ≤ t) (hB : OpNormLe d.B t) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₂ ∧ t₁ + t₂ = 2 * s * t + t ∧ (∀ a, ‖d.v a‖ ≤ t₁) ∧
      OpNormLe d.Vc t₂ := by
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun b _ => norm_nonneg _).trans (hs 0)
  have hg := localDrift_gd_le d hm hmass hCs hrow ht hB
  have hv := localDrift_v_le d hs hg ht
  refine ⟨s * t, s * t + t, by positivity, by ring, hv, ?_⟩
  exact localDrift_opNorm_add (mul_nonneg hs0 ht) ht (localDrift_opNorm_diag hv) hB

/-- `2s√J · C√(J/𝔪) + C√(J/𝔪) ≤ (2s + 1)CJ/√𝔪` for `J ≥ 1`. -/
private theorem localDrift_arith {s Cq J m : ℝ} (hs : 0 ≤ s) (hCq : 0 ≤ Cq) (hJ : 1 ≤ J)
    (hm : 0 < m) :
    2 * (s * Real.sqrt J) * (Cq * Real.sqrt (J / m)) + Cq * Real.sqrt (J / m) ≤
      (2 * s + 1) * Cq * J / Real.sqrt m := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hJJ : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hsJ : Real.sqrt J ≤ J := by
    have : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr hJ
    nlinarith
  rw [Real.sqrt_div' _ hm.le, le_div_iff₀ hsm]
  have e : (2 * (s * Real.sqrt J) * (Cq * (Real.sqrt J / Real.sqrt m)) +
      Cq * (Real.sqrt J / Real.sqrt m)) * Real.sqrt m =
      2 * s * Cq * (Real.sqrt J * Real.sqrt J) + Cq * Real.sqrt J := by
    field_simp
  rw [e, hJJ]
  nlinarith [mul_le_mul_of_nonneg_left hsJ hCq]

/-- The row sums `∑_b |𝒮_ab| ≤ (2 + 2A)√J` of (5.33) under the guard of order
`k ≥ 8`. -/
private theorem localDrift_rowS {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q J Ac KV KI K : ℝ} (d : RespData l) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) {k : ℕ} (hk : 8 ≤ k)
    (hguard : RespGuard d q J Ac KV KI k) (hK : 1 ≤ K) (hKI : KI ≤ K) (a : Site l) :
    ∑ b, ‖d.S a b‖ ≤ (2 + 2 * ((1 + 2 * K) ^ 2 *
      (2 / (1 - q) * (Real.sqrt (22 * KV) / ((1 - q) / (6 * K)))))) * Real.sqrt J := by
  obtain ⟨hgap, hJ0, -, hI, hV, -⟩ := hguard
  obtain ⟨hmass, hD, hDs, -, -, hQn, hQ, hS⟩ := localDrift_setup hH hHr d hm hβ hν hG hq hgap
  have hmom : ∀ j, j ≤ k → ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ j * d.D a b ≤ K :=
    fun j hj a => ((localDrift_moment d (fun a => (hmass a).le) hD hj a).trans hI).trans hKI
  have hJa : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := fun a => (localDrift_J d a).trans hJ0
  obtain ⟨f, hf, hfa⟩ := localDrift_row d.S a
  rw [hfa]
  refine (localDrift_sup d hq hK hmass hD hDs hQn hQ hS hJa (hmom 2 (by omega)) (hmom 8 hk) hV
    f hf a).trans ?_
  have h1 : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr hJ
  have hA0 : 0 ≤ (1 + 2 * K) ^ 2 * (2 / (1 - q) * (Real.sqrt (22 * KV) / ((1 - q) / (6 * K)))) := by
    have : 0 < 1 - q := by linarith [hq.2]
    have : 0 < K := by linarith
    positivity
  nlinarith

/-! ### The bounds (5.18), (5.33) and (5.36) -/

/-- (5.18): local and global bounds on the drift `v` and on `𝒱`. -/
theorem resp_localDrift (q J Ac KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ m₀ : ℝ, ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → m₀ ≤ d.m →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      RespGuard d q J Ac KV KI 40 →
      (∀ o, ∑ a, (if d.rho o a ≤ 1 then d.mass a * ‖d.v a‖ ^ 2 else 0) ≤
        (Cs * J ^ (3 / 4 : ℝ) * Ac / d.m) ^ 2) ∧
      ∃ t₁ t₂ : ℝ, 0 ≤ t₂ ∧ t₁ + t₂ ≤ Cs * Real.sqrt (J / d.m) ∧ (∀ a, ‖d.v a‖ ≤ t₁) ∧
        OpNormLe d.Vc t₂ := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set K := max KI 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set ε₀ := (1 - q) / (6 * K) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ ≤ 1 := by
    rw [hε₀, div_le_one (by positivity)]
    linarith [hq.1]
  set Cq := (2 + q) / (1 - q) ^ 2 with hCq
  have hCq0 : 0 < Cq := div_pos (by linarith [hq.1]) (by positivity)
  set Cs₁ := 8 / (1 - q) * Cq * Real.sqrt (22 * KV * K) / ε₀ with hCs₁
  have hCs₁0 : 0 ≤ Cs₁ := by positivity
  set A := (1 + 2 * K) ^ 2 * (2 / (1 - q) * (Real.sqrt (22 * KV) / ((1 - q) / (6 * K)))) with hA'
  have hA0 : 0 ≤ A := by positivity
  set Csr := 2 + 2 * A with hCsr
  have hCsr0 : 0 ≤ Csr := by positivity
  set Cs₂ := (2 * Csr + 1) * Cq * Real.sqrt J with hCs₂
  have hJ0 : 0 ≤ J := by linarith
  have hsJ : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr hJ
  have hCs₂0 : 0 < Cs₂ := by positivity
  refine ⟨Cs₁ + Cs₂, by linarith, 1, ?_⟩
  intro l _ H E d hH hHr hβ hm1 hν hG hguard
  have hm : 0 < d.m := lt_of_lt_of_le one_pos hm1
  have hKI : KI ≤ K := le_max_left _ _
  refine ⟨fun o => ?_, ?_⟩
  · have hb := localDrift_ball hH hHr d hm hβ hν hG hq (by norm_num) hguard (by linarith) hK
      hKI o hε₀0 le_rfl (by rw [mul_one]; exact hε₀1)
    refine hb.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [← localDrift_rpow hJ0]
    have e : 8 / (1 - q) * (Cq * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m *
        (Real.sqrt (22 * KV * K) / ε₀)) =
        Cs₁ * (Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m) := by
      rw [hCs₁]
      ring
    have e2 : (Cs₁ + Cs₂) * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac / d.m =
        (Cs₁ + Cs₂) * (Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m) := by ring
    rw [e, e2]
    have hpos : 0 ≤ Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m := by
      have : 0 ≤ Ac := by linarith
      positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hpos
  · have hgap := hguard.1
    have hJg := hguard.2.1
    obtain ⟨hmass, -, -, hCs, hrow, -⟩ := localDrift_setup hH hHr d hm hβ hν hG hq hgap
    obtain ⟨-, -, hB⟩ := resp_drift hH hHr d hm hβ hν hG hq hgap hJg
    have hrowS := fun a => localDrift_rowS hH hHr d hm hβ hν hG hq hJ (by norm_num) hguard hK
      hKI a
    obtain ⟨t₁, t₂, h0, hsum, hv, hV⟩ :=
      localDrift_global d hm hmass hCs hrow hrowS (by positivity) hB
    refine ⟨t₁, t₂, h0, ?_, hv, hV⟩
    rw [hsum]
    refine (localDrift_arith hCsr0 hCq0.le hJ hm).trans ?_
    have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.mpr hm
    have e : (2 * Csr + 1) * Cq * J / Real.sqrt d.m = Cs₂ * Real.sqrt (J / d.m) := by
      rw [hCs₂, Real.sqrt_div' _ hm.le]
      field_simp
      rw [Real.sq_sqrt hJ0]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- (5.33): `‖𝒮‖_{∞→∞} ≤ C√J` and `‖v‖_∞ + ‖𝒱‖ ≤ CJ/√𝔪`, no size condition. -/
theorem resp_supNorm (q KV C8 : ℝ) (hq : 0 ≤ q ∧ q < 1) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E J Ac : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m → 1 ≤ J →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      RespGuard d q J Ac KV C8 8 →
      (∀ a, ∑ b, ‖d.S a b‖ ≤ Cs * Real.sqrt J) ∧
      ∃ t₁ t₂ : ℝ, 0 ≤ t₂ ∧ t₁ + t₂ ≤ Cs * J / Real.sqrt d.m ∧ (∀ a, ‖d.v a‖ ≤ t₁) ∧
        OpNormLe d.Vc t₂ := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set K := max C8 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set A := (1 + 2 * K) ^ 2 * (2 / (1 - q) * (Real.sqrt (22 * KV) / ((1 - q) / (6 * K)))) with hA'
  have hA0 : 0 ≤ A := by positivity
  set Csr := 2 + 2 * A with hCsr
  have hCsr0 : 0 ≤ Csr := by positivity
  set Cq := (2 + q) / (1 - q) ^ 2 with hCq
  have hCq0 : 0 < Cq := div_pos (by linarith [hq.1]) (by positivity)
  refine ⟨(2 * Csr + 1) * Cq + Csr, by positivity, ?_⟩
  intro l _ H E J Ac d hH hHr hβ hm hJ hν hG hguard
  have hrowS := fun a => localDrift_rowS hH hHr d hm hβ hν hG hq hJ le_rfl hguard hK
    (le_max_left _ _) a
  refine ⟨fun a => (hrowS a).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)), ?_⟩
  · have : 0 ≤ (2 * Csr + 1) * Cq := by positivity
    linarith
  · have hgap := hguard.1
    have hJg := hguard.2.1
    obtain ⟨hmass, -, -, hCs, hrow, -⟩ := localDrift_setup hH hHr d hm hβ hν hG hq hgap
    obtain ⟨-, -, hB⟩ := resp_drift hH hHr d hm hβ hν hG hq hgap hJg
    obtain ⟨t₁, t₂, h0, hsum, hv, hV⟩ :=
      localDrift_global d hm hmass hCs hrow hrowS (by positivity) hB
    refine ⟨t₁, t₂, h0, ?_, hv, hV⟩
    rw [hsum]
    refine (localDrift_arith hCsr0 hCq0.le hJ hm).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have : 0 ≤ Csr * J := mul_nonneg hCsr0 (by linarith)
    nlinarith

/-- (5.36): the local drift on a square of side `R ≥ ρ₀ℓ`. -/
theorem resp_squareDrift (q J Ac KV C8 ρ₀ : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac)
    (hρ₀ : 0 < ρ₀) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      RespGuard d q J Ac KV C8 8 → ∀ (o : Site l) (R : ℝ), ρ₀ ≤ R * Real.sqrt d.h →
      ∑ a, (if (torusDist o a : ℝ) ≤ R / 2 then d.mass a * ‖d.v a‖ ^ 2 else 0) ≤
        (Cs * Real.sqrt d.h * R * J ^ (3 / 4 : ℝ) * Ac / d.m) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set K := max C8 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set ε₀ := (1 - q) / (6 * K) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ ≤ 1 := by
    rw [hε₀, div_le_one (by positivity)]
    linarith [hq.1]
  set Cq := (2 + q) / (1 - q) ^ 2 with hCq
  have hCq0 : 0 < Cq := div_pos (by linarith [hq.1]) (by positivity)
  set m₁ := max 1 (2 / ρ₀) with hm₁
  have hm₁1 : 1 ≤ m₁ := le_max_left _ _
  set X := 8 / (1 - q) * Cq * Real.sqrt (22 * KV * K) / ε₀ * (m₁ / 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have hJ0 : 0 ≤ J := by linarith
  refine ⟨X + 1, by linarith, ?_⟩
  intro l _ H E d hH hHr hβ hm hν hG hguard o R hR
  have hh0 : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh0
  set S := R * Real.sqrt d.h / 2 with hS
  have hS0 : ρ₀ / 2 ≤ S := by rw [hS]; linarith
  have hSpos : 0 < S := by linarith
  set σ := max S 1 with hσ
  have hσ1 : 1 ≤ σ := le_max_right _ _
  have hσS : σ ≤ S * m₁ := by
    rcases le_total 1 S with h | h
    · rw [hσ, max_eq_left h]
      exact le_mul_of_one_le_right hSpos.le hm₁1
    · rw [hσ, max_eq_right h]
      have : 1 ≤ S * (2 / ρ₀) := by
        rw [mul_div_assoc', le_div_iff₀ hρ₀]
        linarith
      exact this.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hSpos.le)
  set ε := ε₀ / σ with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε ≤ ε₀ := div_le_self hε₀0.le hσ1
  have hεS : ε * S ≤ 1 := by
    rw [hε, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left (le_max_left S 1) hε₀0.le).trans
      (by nlinarith [le_max_left S 1])
  have hb := localDrift_ball hH hHr d hm hβ hν hG hq (by norm_num) hguard (by linarith) hK
    (le_max_left _ _) o hε0 hεK hεS
  have hsub : ∑ a, (if (torusDist o a : ℝ) ≤ R / 2 then d.mass a * ‖d.v a‖ ^ 2 else 0) ≤
      ∑ a, (if d.rho o a ≤ S then d.mass a * ‖d.v a‖ ^ 2 else 0) := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : (torusDist o a : ℝ) ≤ R / 2
    · have h' : d.rho o a ≤ S := by
        rw [RespData.rho, hS]
        have := mul_le_mul_of_nonneg_right h hsh.le
        linarith
      simp only [h, h', ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]
      split_ifs
      · exact mul_nonneg ((localDrift_setup hH hHr d hm hβ hν hG hq hguard.1).1 a).le
          (sq_nonneg _)
      · exact le_rfl
  refine hsub.trans (hb.trans (pow_le_pow_left₀ (by positivity) ?_ 2))
  rw [← localDrift_rpow hJ0]
  set P := 8 / (1 - q) * Cq * Real.sqrt (22 * KV * K) / ε₀ *
    (Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m) with hP
  have hP0 : 0 ≤ P := by positivity
  calc 8 / (1 - q) * (Cq * Real.sqrt J * Real.sqrt (Real.sqrt J) * Ac / d.m *
        (Real.sqrt (22 * KV * K) / ε))
      = P * σ := by
        rw [hP, hε]
        field_simp
    _ ≤ P * (S * m₁) := mul_le_mul_of_nonneg_left hσS hP0
    _ = X * Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac / d.m := by
        rw [hP, hX, hS]
        ring
    _ ≤ (X + 1) * Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac / d.m := by
        have hR0 : 0 ≤ R := by
          by_contra hR'
          push Not at hR'
          nlinarith
        have : 0 ≤ Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac / d.m := by
          have : 0 ≤ Ac := by linarith
          positivity
        have e1 : X * Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac / d.m =
            X * (Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac / d.m) := by ring
        have e2 : (X + 1) * Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac /
            d.m = (X + 1) * (Real.sqrt d.h * R * (Real.sqrt J * Real.sqrt (Real.sqrt J)) * Ac /
              d.m) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by linarith) this

end Anderson2D.Flow
