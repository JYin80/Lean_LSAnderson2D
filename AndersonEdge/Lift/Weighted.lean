module

public import AndersonEdge.Lift.WeightOut

/-!
# Weighted sums, masses and moments on the physical grid

§23.3 [sub:warm-lift-3], current tests: (23.15) [eq:G54] at every order, the pointwise comparison of
the masses with `ĉ_x = c'_{a(x)}/N_{a(x)}`, and the transfer of the moments `J_j`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

namespace LiftData

variable {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')

/-- The error `E_{xy} = G_{xy} − G'_{a(x)a(y)}` of (23.15) [eq:G54]. -/
def err (x y : Site l) : ℂ := P.dat.G x y - P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y)

/-- The mass `ĉ_x = c'_{a(x)}/N_{a(x)}` before (23.15) [eq:G54]. -/
def chat (x : Site l) : ℝ := P.dat'.mass (fibreSite P.a₀ x) / fibreCard P.a₀ (fibreSite P.a₀ x)

end LiftData

/-! ### The distance and the sums over the torus -/

section Torus

variable {l : ℕ} [NeZero l]

/-- The scaled distance `ρ` of a state in the torus distance. -/
private lemma weighted_rho_def (d : RespData l) (x y : Site l) :
    d.rho x y = (torusDist x y : ℝ) * Real.sqrt d.h := by
  have e : Anderson2D.torusDist x y = torusDist x y := rfl
  unfold RespData.rho
  rw [e]

/-- `ρ ≥ 0`. -/
private lemma weighted_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y := by
  rw [weighted_rho_def]
  positivity

/-- `∑_{n < N} (1 + n/ℓ)^{−2} ≤ 1 + ℓ`, with nonzero denominators. -/
private lemma weighted_line {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (N : ℕ) :
    (∀ n : ℕ, 1 + (n : ℝ) / ℓ ≠ 0) ∧
      ∑ n ∈ Finset.range N, ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤ 1 + ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun n => by positivity, ?_⟩
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤
      1 + ℓ - ℓ ^ 2 / (ℓ + N) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      have : ℓ ^ 2 / (ℓ + ((0 : ℕ) : ℝ)) = ℓ := by
        rw [Nat.cast_zero, add_zero]
        field_simp
      rw [this]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a0 : 0 < ℓ + n := by positivity
      have e : ((1 + ((n + 1 : ℕ) : ℝ) / ℓ) ^ 2)⁻¹ = ℓ ^ 2 / (ℓ + n + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      have s : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) ≤ ℓ ^ 2 / (ℓ + n) := by
        have e2 : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) =
            ℓ ^ 2 * (ℓ + n + 2) / (ℓ + n + 1) ^ 2 := by
          field_simp
          ring
        rw [e2, div_le_div_iff₀ (by positivity) a0]
        nlinarith [sq_nonneg ℓ]
      have e3 : ℓ + ((n + 1 : ℕ) : ℝ) = ℓ + n + 1 := by
        push_cast
        ring
      rw [e, e3]
      linarith
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith
  | succ n =>
    refine (key n).trans (sub_le_self _ ?_)
    positivity

/-- The sum of `(1 + dist/ℓ)^{−2}` over a circle is at most `4ℓ`, with nonzero denominators. -/
private lemma weighted_cycle {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : ZMod l) :
    (∀ t : ZMod l, 1 + (cyclicDist x t : ℝ) / ℓ ≠ 0) ∧
      ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ ≤ 4 * ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun t => by positivity, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    exact inv_nonneg.2 (sq_nonneg _)
  have line : ∑ t : ZMod l, f t.val ≤ 1 + ℓ := by
    have h1 : ∑ t : ZMod l, f t.val = ∑ n ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), f n := by
      rw [Finset.sum_image fun a _ b _ h => ZMod.val_injective l h]
    have h2 : Finset.univ.image (ZMod.val : ZMod l → ℕ) ⊆ Finset.range l := fun n hn => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (ZMod.val_lt t)
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun n _ _ => f0 n).trans ?_
    rw [hf]
    exact (weighted_line hℓ l).2
  have split : ∀ t : ZMod l, f (cyclicDist x t) ≤ f (x - t).val + f (t - x).val := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (f0 _)
    · exact le_add_of_nonneg_left (f0 _)
  have h2 := (Equiv.subLeft x).sum_comp fun t : ZMod l => f t.val
  have h3 := (Equiv.subRight x).sum_comp fun t : ZMod l => f t.val
  simp only [Equiv.subLeft_apply, Equiv.subRight_apply] at h2 h3
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun t _ => split t
  rw [Finset.sum_add_distrib, h2, h3] at h4
  have e : ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ = ∑ t, f (cyclicDist x t) := by
    rw [hf]
  rw [e]
  linarith

/-- The sum of `(1 + dist/ℓ)^{−4}` over the torus is at most `16ℓ²`, with nonzero
denominators. -/
private lemma weighted_torus {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : Site l) :
    (∀ z : Site l, 1 + (torusDist x z : ℝ) / ℓ ≠ 0) ∧
      ∑ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤ 16 * ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun z => by positivity, ?_⟩
  have h1 : ∀ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist x.1 z.1 : ℝ) / ℓ) ^ 2)⁻¹ *
        ((1 + (cyclicDist x.2 z.2 : ℝ) / ℓ) ^ 2)⁻¹ := fun z => by
    have a1 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
    have a2 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
    have e : (1 + (torusDist x z : ℝ) / ℓ) ^ 4 =
        (1 + (torusDist x z : ℝ) / ℓ) ^ 2 * (1 + (torusDist x z : ℝ) / ℓ) ^ 2 := by ring
    rw [← mul_inv, e]
    refine inv_anti₀ (by positivity) (mul_le_mul
      (pow_le_pow_left₀ (by positivity) ?_ 2) (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by positivity) (by positivity))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a1 hℓ0.le)
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a2 hℓ0.le)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul (weighted_cycle hℓ x.1).2 (weighted_cycle hℓ x.2).2
    (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (sq_nonneg _)) (by linarith)).trans_eq (by ring)

/-- The area of the strip `r ≤ σ` around a site, in the normalization `h²#`. -/
private lemma weighted_area {h σ : ℝ} (hh : 0 < h) (hσ : h ≤ σ) (x : Site l) :
    h ^ 2 * ∑ y, (if h * torusDist x y ≤ σ then (1 : ℝ) else 0) ≤ 256 * σ ^ 2 := by
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = σ / h := ⟨_, rfl⟩
  have hℓ : 1 ≤ ℓ := by rw [hℓd, le_div_iff₀ hh, one_mul]; exact hσ
  have hℓ0 : 0 < ℓ := by linarith
  have term : ∀ y : Site l, (if h * torusDist x y ≤ σ then (1 : ℝ) else 0) ≤
      16 * ((1 + (torusDist x y : ℝ) / ℓ) ^ 4)⁻¹ := fun y => by
    have p : 0 < (1 + (torusDist x y : ℝ) / ℓ) ^ 4 := by positivity
    split_ifs with hy
    · have h1 : (torusDist x y : ℝ) / ℓ ≤ 1 := by
        rw [div_le_one hℓ0, hℓd, le_div_iff₀ hh, mul_comm]
        exact hy
      have h2 : (1 + (torusDist x y : ℝ) / ℓ) ^ 4 ≤ 16 := by
        refine (pow_le_pow_left₀ (by positivity) (by linarith : 1 + (torusDist x y : ℝ) / ℓ ≤ 2)
          4).trans_eq (by norm_num)
      rw [← div_eq_mul_inv, le_div_iff₀ p, one_mul]
      exact h2
    · exact mul_nonneg (by norm_num) (inv_nonneg.2 p.le)
  have hs := (Finset.sum_le_sum (s := Finset.univ) fun y _ => term y)
  rw [← Finset.mul_sum] at hs
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (weighted_torus hℓ x).2
    (by norm_num))) (sq_nonneg h)).trans_eq ?_
  rw [hℓd]
  field_simp
  ring

end Torus

/-! ### The states -/

/-- A state of size `u` with the width `β_w` of §23 [sec:warm-lift] has `ℓ = u^{31}/h`. -/
private lemma weighted_state {l : ℕ} [NeZero l] {u h : ℝ} (hu : 0 < u) (hh : 0 < h)
    {d : RespData l} (hm : d.m = u) (hβ : d.β = warmBeta u h) :
    d.h = (h / u ^ 31) ^ 2 ∧ ∀ x y, d.rho x y = h * (torusDist x y : ℝ) / u ^ 31 := by
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu]
  have h1 : d.h = (h / u ^ 31) ^ 2 := by
    unfold RespData.h
    rw [hβ, hm]
    unfold warmBeta
    rw [hexp]
    field_simp
  refine ⟨h1, fun x y => ?_⟩
  rw [weighted_rho_def, h1, Real.sqrt_sq (by positivity)]
  ring

/-- The facts of the two states of §23.3 [sub:warm-lift-3] at one point: the size, the width, the
imaginary parts of the fields, and their distance. -/
private lemma weighted_point {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B C₀ D₆ : ℝ} (hg : P.Grid c b B) (hH : P.Host c) (hX : LiftOut P C₀ D₆)
    (hu : 1 ≤ P.u) (hy : 4 / c.ym ≤ P.u) (hD : 1 ≤ D₆) :
    P.dat.m = P.u ∧ P.dat.β = warmBeta P.u P.h ∧ P.dat'.m = P.u ∧ P.dat'.β = warmBeta P.u P.h' ∧
      (∀ b, c.ym / 2 ≤ P.dat'.y b ∧ P.dat'.y b ≤ 3 * c.Yp / 2) ∧
      (∀ x, |P.dat.y x - P.dat'.y (fibreSite P.a₀ x)| ≤ P.u ^ (-D₆)) ∧
      P.u ^ (-D₆) ≤ c.ym / 4 := by
  have y0 := hc.center.1
  have hu0 : 0 < P.u := by linarith
  have hh := hg.scale.mesh.1
  obtain ⟨-, -, hν, -, hm', hβ'⟩ := point_host hc hu hg hH
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu hh).2.1.symm
  refine ⟨hm, hβ, hm', hβ', fun a => ?_, fun x => ?_, ?_⟩
  · have e : P.dat'.y a = (P.ν a).im := by
      unfold RespData.y
      rw [hν]
    have h := (Complex.abs_im_le_norm _).trans (hH.near.2.2 a)
    rw [Complex.sub_im] at h
    have h1 := abs_le.1 h
    have := hc.center.2
    rw [e]
    exact ⟨by linarith [hH.near.2.1, hH.center.1, h1.1],
      by linarith [hH.near.2.1, hH.center.2.1, h1.2]⟩
  · have e1 : P.dat.y x = (P.dat.ν x).im := by
      unfold RespData.y
      rfl
    have e2 : P.dat'.y (fibreSite P.a₀ x) = (P.ν₀ x).im := by
      unfold RespData.y LiftData.ν₀
      rw [hν, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [e1, e2, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hX.field x)
  · have h1 : P.u ^ (-D₆) ≤ P.u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 := inv_anti₀ (div_pos (by norm_num) y0) hy
    rw [inv_div] at h2
    exact h1.trans h2

/-- The entries of the density `D` of (23.15) [eq:G54]: the summand of `J_k` is
`(h u²/y_a²) ρ^{2k} |G_{ab}|⁴`. -/
private lemma weighted_term {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (k : ℕ) (a b : Site l) (ha : 0 < d.y a) (hb : 0 < d.y b) :
    d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 =
      d.h * d.m ^ 2 / d.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) := by
  have hh : 0 < d.h := div_pos hβ hm
  have eβ : d.β = d.h * d.m := by
    unfold RespData.h
    field_simp
  have eC : ‖d.C a b‖ = d.β * Real.sqrt (d.y a) * ‖d.G a b‖ * Real.sqrt (d.y b) := by
    unfold RespData.C
    rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have eD : d.D a b = d.m * ‖d.G a b‖ ^ 2 / (d.y a * d.y b) := by
    unfold RespData.D RespData.mass
    rw [eC, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, eβ]
    field_simp
  rw [eD]
  unfold RespData.mass
  field_simp

/-! ### Powers of `u`, and the order of choices -/

/-- A constant below `u` costs one power of `u`. -/
private lemma weighted_pow {u K s t : ℝ} (hu : 1 ≤ u) (hK : K ≤ u) (h : s + 1 ≤ t) :
    K * u ^ s ≤ u ^ t := by
  have hu0 : 0 < u := by linarith
  refine (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hu0.le s)).trans ?_
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le hu h)
  rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]

/-- A consequence at each point, for `u` large after the order, keeps the order of choices of §23.4
[sub:warm-lift-4]. -/
private lemma weighted_imp {c : LiftPar}
    {S T : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (hST : ∀ j, ∃ u₁ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l') (b B D : ℝ),
      u₁ ≤ P.u → P.Ok c b B D → S j l l' P → T j l l' P) : LiftFor c T := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₀, h⟩ := h B hB j
  obtain ⟨u₁, hST⟩ := hST j
  exact ⟨max u₀ u₁, fun l l' _ _ P hu hP => hST l l' P b B D ((le_max_right _ _).trans hu) hP
    (h l l' P ((le_max_left _ _).trans hu) hP)⟩

/-- A statement at every order holds at the shifted orders. -/
private lemma weighted_shift {c : LiftPar}
    {S : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (n : ℕ) : LiftFor c fun j => S (j + n) := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  exact ⟨B₀, fun B hB j => h B hB (j + n)⟩

/-- The weighted entries of `E` after (23.19) [eq:G58]: at every order `j` they are at most
`2u^{C₂}`, and off the strip `r ≤ 10δ^{1/8}` at most `3u^{−D}`; `C₂` does not depend on `j` or
`D`. -/
private lemma weighted_max (c : LiftPar) (hc : c.Ok) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ D : ℝ, 1 ≤ D →
    LiftFor c fun j l _ _ _ P => P.MomIn' c (j + 21) →
      (∀ x y : Site l, (1 + P.dat.rho x y) ^ (j + 4) * ‖P.err x y‖ ≤ 2 * P.u ^ C₂) ∧
      ∀ x y : Site l, 10 * P.δ ^ (1 / 8 : ℝ) < P.h * torusDist x y →
        (1 + P.dat.rho x y) ^ (j + 4) * ‖P.err x y‖ ≤ 3 * P.u ^ (-D) := by
  obtain ⟨C₂, hC₂, HE⟩ := weight_error c hc
  refine ⟨C₂, hC₂, fun D hD => ?_⟩
  have D0 : 0 < D := by linarith
  refine weighted_imp (liftFor_and (weighted_shift (HE D D0) 8)
    (liftFor_and (weighted_shift (weight_trial c hc D D0) 8)
      (weighted_shift (weight_exact c hc D D0) 4)))
    fun j => ⟨2, fun l l' _ _ P b B D' hu hP hS hmom => ?_⟩
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hE, hW, hX⟩ := hS
  have hmom8 : P.MomIn' c (j + 8 + 13) := hmom
  have hmom4 : P.MomIn' c (j + 4 + 17) := hmom
  obtain ⟨hmax, hoff, -⟩ := hE hmom8
  have hW := (hW hmom8).2
  have hX := hX hmom4
  have hG' : P.dat'.G = P.pen'⁻¹ := (point_host hc hu1 hP.grid hP.host).2.2.2.1
  have split : ∀ x y : Site l, P.err x y =
      (P.dat.G - P.G₀) x y + (P.G₀ - P.Gbar - P.Dm) x y + P.Dm x y := fun x y => by
    have hb : P.Gbar x y = P.pen'⁻¹ (fibreSite P.a₀ x) (fibreSite P.a₀ y) := by
      unfold LiftData.Gbar
      simp only [Matrix.mul_apply, Matrix.transpose_apply, liftP, Matrix.of_apply, ite_mul,
        one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    unfold LiftData.err
    rw [hG']
    simp only [Matrix.sub_apply, hb]
    ring
  have w1 : ∀ (x y : Site l), 1 ≤ 1 + P.dat.rho x y := fun x y => by
    linarith [weighted_rho_nonneg P.dat x y]
  have mono : ∀ (x y : Site l) (k : ℕ) (z : ℂ), j + 4 ≤ k →
      (1 + P.dat.rho x y) ^ (j + 4) * ‖z‖ ≤ (1 + P.dat.rho x y) ^ k * ‖z‖ := fun x y k z hk =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (w1 x y) hk) (norm_nonneg _)
  have three : ∀ x y : Site l, (1 + P.dat.rho x y) ^ (j + 4) * ‖P.err x y‖ ≤
      2 * P.u ^ (-D) + (1 + P.dat.rho x y) ^ (j + 4) * ‖P.Dm x y‖ := fun x y => by
    have w0 : 0 ≤ (1 + P.dat.rho x y) ^ (j + 4) :=
      pow_nonneg (le_trans zero_le_one (w1 x y)) _
    have h1 := mono x y (j + 4) ((P.dat.G - P.G₀) x y) le_rfl
    have h2 := (mono x y (j + 8) ((P.G₀ - P.Gbar - P.Dm) x y) (by omega)).trans (hW x y)
    have h3 := h1.trans (hX x y)
    rw [split x y]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) w0).trans ?_
    rw [mul_add, mul_add]
    linarith
  have small : 2 * P.u ^ (-D) ≤ 1 := by
    have h1 := weighted_pow (t := 0) hu1 hu (by linarith : -D + 1 ≤ 0)
    rwa [Real.rpow_zero] at h1
  refine ⟨fun x y => ?_, fun x y hxy => ?_⟩
  · have h1 := (mono x y (j + 8 + 4) (P.Dm x y) (by omega)).trans (hmax x y)
    have h2 : (1 : ℝ) ≤ P.u ^ C₂ := Real.one_le_rpow hu1 hC₂.le
    linarith [three x y]
  · have h1 := (mono x y (j + 8 + 4) (P.Dm x y) (by omega)).trans (hoff x y hxy)
    linarith [three x y]

/-! ### (23.15) -/

/-- The strip `r ≤ 10δ^{1/8}` contains the mesh, and its squared side is at most `400u^{−b/4}`,
§23.3 [sub:warm-lift-3]. -/
private lemma weighted_strip {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B : ℝ} (hg : P.Grid c b B) (hu : 1 ≤ P.u) (hB : b / 8 ≤ B) :
    P.h ≤ 10 * P.δ ^ (1 / 8 : ℝ) ∧ (10 * P.δ ^ (1 / 8 : ℝ)) ^ 2 ≤ 400 * P.u ^ (-(b / 4)) := by
  have hu0 : 0 < P.u := by linarith
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  have δ0 : 0 ≤ P.δ := le_trans (div_nonneg (pow0 _) two_pos.le) hg.square.1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = P.u ^ (-(b / 8)) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := hσ ▸ pow0 _
  have σ8 : σ ^ 8 = P.u ^ (-b) := by
    rw [hσ, ← Real.rpow_mul_natCast hu0.le]
    refine congrArg (fun s : ℝ => P.u ^ s) ?_
    push_cast
    ring
  have σ2 : σ ^ 2 = P.u ^ (-(b / 4)) := by
    rw [hσ, ← Real.rpow_mul_natCast hu0.le]
    refine congrArg (fun s : ℝ => P.u ^ s) ?_
    push_cast
    ring
  obtain ⟨d, hd⟩ : ∃ d, d = P.δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Real.rpow_nonneg δ0 _
  have d8 : d ^ 8 = P.δ := by
    rw [hd, one_div, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow δ0 (by norm_num)]
  have low : σ / 2 ≤ d := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) d0 ?_
    rw [d8, div_pow, σ8]
    refine le_trans ?_ hg.square.1
    exact div_le_div_of_nonneg_left (pow0 _) (by norm_num) (by norm_num)
  have high : d ≤ 2 * σ := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by linarith) ?_
    rw [d8, mul_pow, σ8]
    exact hg.square.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow0 _))
  have mesh : P.h ≤ 2 * σ := by
    refine (hg.map.mesh.2.1.trans hg.mesh).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rw [hσ]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  rw [← hd, ← σ2]
  refine ⟨by linarith, ?_⟩
  have h1 := pow_le_pow_left₀ d0 high 2
  linear_combination 100 * h1

/-- (23.15) [eq:G54] for `j = 1, 2, 4` and every order `m` of the weight; `b, B` are chosen before
`m`, as in §23.4 [sub:warm-lift-4]. -/
theorem lift_weighted (c : LiftPar) (hc : c.Ok) (D₇ : ℝ) (hD : 0 < D₇) :
    LiftFor c fun m l _ _ _ P => P.MomIn' c (m + 21) →
      ∀ j ∈ ({1, 2, 4} : Finset ℕ), ∀ x : Site l,
        P.h ^ 2 * ∑ y, (1 + P.dat.rho x y) ^ m * ‖P.err x y‖ ^ j ≤ P.u ^ (-D₇) := by
  obtain ⟨C₂, hC₂, H⟩ := weighted_max c hc
  obtain ⟨D, b₀, H⟩ := H (D₇ + 64) (by linarith)
  refine ⟨D, max b₀ (16 * C₂ + 4 * D₇ + 8), fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b ((le_max_left _ _).trans hb)
  have hb' : 16 * C₂ + 4 * D₇ + 8 ≤ b := (le_max_right _ _).trans hb
  refine ⟨max B₀ (b / 8), fun B hB m => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) m
  have hB' : b / 8 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ 1638400, fun l l' _ _ P hu hP hmom j hj x => ?_⟩
  have hbig : 1638400 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  obtain ⟨hmax, hoff⟩ := H l l' P ((le_max_left _ _).trans hu) hP hmom
  have hj14 : 1 ≤ j ∧ j ≤ 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  have hh := hP.grid.scale.mesh.1
  have hh1 := hP.grid.scale.mesh.2
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu1 hh).2.1.symm
  have hρ := (weighted_state hu0 hh hm hβ).2
  obtain ⟨hsig, hsig2⟩ := weighted_strip hP.grid hu1 hB'
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = 10 * P.δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  rw [← hσd] at hsig hsig2
  have term : ∀ y : Site l, (1 + P.dat.rho x y) ^ m * ‖P.err x y‖ ^ j ≤
      16 * (P.u ^ C₂) ^ 4 * (if P.h * torusDist x y ≤ σ then (1 : ℝ) else 0) +
        3 * P.u ^ (-(D₇ + 64)) * ((1 + P.dat.rho x y) ^ 4)⁻¹ := fun y => by
    have w1 : 1 ≤ 1 + P.dat.rho x y := by linarith [weighted_rho_nonneg P.dat x y]
    have w0 : 0 ≤ 1 + P.dat.rho x y := by linarith
    have e0 : 0 ≤ ‖P.err x y‖ := norm_nonneg _
    have U1 : 1 ≤ P.u ^ C₂ := Real.one_le_rpow hu1 hC₂.le
    have t2 : 0 ≤ 3 * P.u ^ (-(D₇ + 64)) * ((1 + P.dat.rho x y) ^ 4)⁻¹ :=
      mul_nonneg (mul_nonneg (by norm_num) (pow0 _)) (inv_nonneg.2 (pow_nonneg w0 _))
    split_ifs with hs
    · rw [mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right t2)
      have h1 : (1 + P.dat.rho x y) ^ m ≤ ((1 + P.dat.rho x y) ^ (m + 4)) ^ j := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ w1
          ((Nat.le_add_right m 4).trans (Nat.le_mul_of_pos_right _ hj14.1))
      refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg e0 _)).trans ?_
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (mul_nonneg (pow_nonneg w0 _) e0) (hmax x y) _).trans ?_
      refine (pow_le_pow_right₀ (by linarith) hj14.2).trans_eq ?_
      ring
    · rw [mul_zero, zero_add]
      have h1 := hoff x y (hσd ▸ not_le.1 hs)
      have h2 : 3 * P.u ^ (-(D₇ + 64)) ≤ 1 := by
        have h3 := weighted_pow (t := 0) hu1 (by linarith : (3 : ℝ) ≤ P.u)
          (by linarith : -(D₇ + 64) + 1 ≤ 0)
        rwa [Real.rpow_zero] at h3
      have h4 : ‖P.err x y‖ ≤ 1 :=
        (le_mul_of_one_le_left e0 (one_le_pow₀ w1)).trans (h1.trans h2)
      refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one e0 h4 (by omega))
        (pow_nonneg w0 _)).trans ?_
      have p4 : 0 < (1 + P.dat.rho x y) ^ 4 := pow_pos (by linarith) 4
      rw [← div_eq_mul_inv, le_div_iff₀ p4]
      refine le_trans (le_of_eq ?_) h1
      rw [pow_add]
      ring
  have area := weighted_area hh hsig x
  have tail : P.h ^ 2 * ∑ y, ((1 + P.dat.rho x y) ^ 4)⁻¹ ≤ 16 * (P.u ^ 31) ^ 2 := by
    have hs := (weighted_torus (ℓ := P.u ^ 31 / P.h)
      (by rw [le_div_iff₀ hh, one_mul]; exact hh1.trans (one_le_pow₀ hu1)) x).2
    have e : ∀ y : Site l, ((1 + P.dat.rho x y) ^ 4)⁻¹ =
        ((1 + (torusDist x y : ℝ) / (P.u ^ 31 / P.h)) ^ 4)⁻¹ := fun y => by
      rw [hρ, div_div_eq_mul_div, mul_comm P.h]
    rw [Finset.sum_congr rfl fun y _ => e y]
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
    field_simp
  have total := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun y _ => term y)
    (sq_nonneg P.h)
  refine total.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_left_comm (P.h ^ 2), mul_left_comm (P.h ^ 2)]
  have U4 : (P.u ^ C₂) ^ 4 = P.u ^ (4 * C₂) := by
    rw [← Real.rpow_mul_natCast hu0.le]
    refine congrArg (fun s : ℝ => P.u ^ s) ?_
    push_cast
    ring
  have first : 16 * (P.u ^ C₂) ^ 4 * (P.h ^ 2 * ∑ y,
      (if P.h * torusDist x y ≤ σ then (1 : ℝ) else 0)) ≤ P.u ^ (-(D₇ + 1)) := by
    refine (mul_le_mul_of_nonneg_left (area.trans (mul_le_mul_of_nonneg_left hsig2 (by norm_num)))
      (mul_nonneg (by norm_num) (pow_nonneg (pow0 _) _))).trans ?_
    have e : 16 * (P.u ^ C₂) ^ 4 * (256 * (400 * P.u ^ (-(b / 4)))) =
        1638400 * P.u ^ (4 * C₂ + -(b / 4)) := by
      rw [U4, Real.rpow_add hu0]
      ring
    rw [e]
    exact weighted_pow hu1 hbig (by linarith)
  have second : 3 * P.u ^ (-(D₇ + 64)) * (P.h ^ 2 * ∑ y, ((1 + P.dat.rho x y) ^ 4)⁻¹) ≤
      P.u ^ (-(D₇ + 1)) := by
    refine (mul_le_mul_of_nonneg_left tail (mul_nonneg (by norm_num) (pow0 _))).trans ?_
    have e : 3 * P.u ^ (-(D₇ + 64)) * (16 * (P.u ^ 31) ^ 2) =
        48 * P.u ^ (-(D₇ + 64) + 62) := by
      rw [Real.rpow_add hu0, show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e]
    exact weighted_pow hu1 (by linarith) (by linarith)
  have last := weighted_pow (t := -D₇) hu1 (by linarith : (2 : ℝ) ≤ P.u)
    (by linarith : -(D₇ + 1) + 1 ≤ -D₇)
  linarith

/-! ### The masses -/

/-- `c_x/ĉ_x = 1 + O(u^{−D₇})` pointwise, before (23.15) [eq:G54], and `y_x` lies in
`[y₋/4, 2Y_p]`. -/
theorem lift_mass (c : LiftPar) (hc : c.Ok) (D₇ : ℝ) (hD : 0 < D₇) :
    LiftFor c fun _ l _ _ _ P => ∀ x : Site l, 0 < P.chat x ∧
      |P.dat.mass x - P.chat x| ≤ P.u ^ (-D₇) * P.chat x ∧
      c.ym / 4 ≤ P.dat.y x ∧ P.dat.y x ≤ 2 * c.Yp := by
  obtain ⟨C₀, -, H⟩ := lift_exact c hc
  have y0 := hc.center.1
  have yY := hc.center.2
  obtain ⟨D, b₀, H⟩ := H (D₇ + 1) (by linarith)
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ (D₇ + 1), fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have hB' : D₇ + 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (32 + 6 / c.ym + 4 / c.ym), fun l l' _ _ P hu hP x => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have y6 : 0 < 6 / c.ym := by positivity
  have y4 : 0 < 4 / c.ym := by positivity
  have hu32 : 32 + 6 / c.ym ≤ P.u := by linarith
  have huy : 4 / c.ym ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hX := H l l' P ((le_max_left _ _).trans hu) hP
  obtain ⟨hm, hβ, hm', hβ', hy', hdiff, he⟩ :=
    weighted_point hc hP.grid hP.host hX hu1 huy (by linarith : 1 ≤ D₇ + 1)
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  have hH := (weighted_state hu0 hh hm hβ).1
  have hH' := (weighted_state hu0 hh' hm' hβ').1
  obtain ⟨e, hed⟩ : ∃ e, e = P.u ^ (-(D₇ + 1)) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := hed ▸ Real.rpow_nonneg hu0.le _
  rw [← hed] at he hdiff
  obtain ⟨y', hy'd⟩ : ∃ y', y' = P.dat'.y (fibreSite P.a₀ x) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = P.dat.y x := ⟨_, rfl⟩
  have hy1 := hy' (fibreSite P.a₀ x)
  have hd := hdiff x
  rw [← hy'd] at hy1 hd
  rw [← hyd] at hd
  rw [← hyd]
  have hd1 := (abs_le.1 hd).1
  have hd2 := (abs_le.1 hd).2
  have y'0 : 0 < y' := by linarith [hy1.1]
  have y0' : 0 ≤ y := by linarith [hy1.1]
  have hN : 0 < (fibreCard P.a₀ (fibreSite P.a₀ x) : ℝ) := by
    have : 0 < fibreCard P.a₀ (fibreSite P.a₀ x) := by
      unfold fibreCard
      exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hcount := (hP.grid.map.count (fibreSite P.a₀ x)).trans
    (mul_le_mul_of_nonneg_right hP.grid.tol (sq_nonneg P.h'))
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = (fibreCard P.a₀ (fibreSite P.a₀ x) : ℝ) := ⟨_, rfl⟩
  rw [← hNd] at hN hcount
  have echat : P.chat x = (P.h' / P.u ^ 31) ^ 2 * y' ^ 2 / N := by
    unfold LiftData.chat RespData.mass
    rw [hH', ← hy'd, ← hNd]
  have emass : P.dat.mass x = (P.h / P.u ^ 31) ^ 2 * y ^ 2 := by
    unfold RespData.mass
    rw [hH, ← hyd]
  have cpos : 0 < P.chat x := by
    rw [echat]
    positivity
  refine ⟨cpos, ?_, by linarith [hy1.1], by linarith [hy1.2]⟩
  have key : |P.h ^ 2 * N * y ^ 2 - P.h' ^ 2 * y' ^ 2| ≤
      P.u ^ (-D₇) * (P.h' ^ 2 * y' ^ 2) := by
    have ey : y ≤ 2 * y' := by linarith [hy1.1]
    have h1 : |P.h ^ 2 * N - P.h' ^ 2| * y ^ 2 ≤ 8 * P.u ^ (-B) * P.h' ^ 2 * (4 * y' ^ 2) :=
      mul_le_mul hcount ((pow_le_pow_left₀ y0' ey 2).trans_eq (by ring)) (sq_nonneg _)
        ((abs_nonneg _).trans hcount)
    have h2 : |y ^ 2 - y' ^ 2| ≤ 6 / c.ym * e * y' ^ 2 := by
      rw [show y ^ 2 - y' ^ 2 = (y - y') * (y + y') by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ y + y')]
      refine (mul_le_mul hd (by linarith [hy1.1] : y + y' ≤ 3 * y') (by linarith) e0).trans ?_
      have h3 : 1 ≤ 2 / c.ym * y' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ y0]
        linarith [hy1.1]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg e0 y'0.le)
        (by norm_num : (0 : ℝ) ≤ 3))
      refine le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
    have h3 : P.u ^ (-B) ≤ e := hed ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h4 : (32 + 6 / c.ym) * e ≤ P.u ^ (-D₇) :=
      hed ▸ weighted_pow hu1 hu32 (by linarith)
    have split : P.h ^ 2 * N * y ^ 2 - P.h' ^ 2 * y' ^ 2 =
        (P.h ^ 2 * N - P.h' ^ 2) * y ^ 2 + P.h' ^ 2 * (y ^ 2 - y' ^ 2) := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (sq_nonneg P.h')]
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg P.h')
    have h6 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg P.h') (sq_nonneg y'))
    have h7 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg P.h') (sq_nonneg y'))
    linear_combination h1 + h5 + 32 * h6 + h7
  have e1 : P.dat.mass x - P.chat x =
      (P.h ^ 2 * N * y ^ 2 - P.h' ^ 2 * y' ^ 2) / ((P.u ^ 31) ^ 2 * N) := by
    rw [emass, echat]
    field_simp
  have e2 : P.u ^ (-D₇) * P.chat x =
      P.u ^ (-D₇) * (P.h' ^ 2 * y' ^ 2) / ((P.u ^ 31) ^ 2 * N) := by
    rw [echat]
    field_simp
  have den : 0 < (P.u ^ 31) ^ 2 * N := mul_pos (pow_pos (pow_pos hu0 _) _) hN
  rw [e1, e2, abs_div, abs_of_pos den]
  exact div_le_div_of_nonneg_right key den.le

/-! ### The moments -/

/-- The fourth power of a sum with a small weight on the second term. -/
private lemma weighted_four {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    (a + b) ^ 4 ≤ (1 + t) ^ 3 * a ^ 4 + (1 + 1 / t) ^ 3 * b ^ 4 := by
  have two : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := fun x y => by
    have e : (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 - (x + y) ^ 2 = (t * x - y) ^ 2 / t := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (t * x - y)) ht.le
    linarith
  have h1 := pow_le_pow_left₀ (sq_nonneg (a + b)) (two a b) 2
  have h2 := two ((1 + t) * a ^ 2) ((1 + 1 / t) * b ^ 2)
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

/-- The rounding of the distances in the transfer after (23.15) [eq:G54], for an even power. -/
private lemma weighted_round {ρ ρ' s : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ρ ≤ ρ' + s ^ 2) (j : ℕ) :
    ρ ^ (2 * j) ≤ (1 + s) ^ (2 * j) * ρ' ^ (2 * j) + (if j = 0 then 0 else (2 * s) ^ (2 * j)) := by
  split_ifs with hj
  · subst hj
    simp
  rw [← mul_pow]
  rcases le_total s ρ' with hc | hc
  · have h1 : ρ ≤ (1 + s) * ρ' := by nlinarith
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hρ h1 _) (pow_nonneg (by linarith) _)
  · have h1 : ρ ≤ 2 * s := by nlinarith
    exact le_add_of_nonneg_of_le (pow_nonneg (mul_nonneg (by linarith) hρ') _)
      (pow_le_pow_left₀ hρ h1 _)

/-- The product of the four factors close to one in the transfer of `J_j` after (23.15)
[eq:G54]. -/
private lemma weighted_factor {w p q r s : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hp : p ≤ 1 + 2 * w / 5) (hq : q ≤ 1 + w / 8)
    (hr : r ≤ 1 + w / 8) (hs : s ≤ 1 + w / 8) : p * q * r * s ≤ 1 + w := by
  have h1 : p * q * r * s ≤ (1 + 2 * w / 5) * (1 + w / 8) * (1 + w / 8) * (1 + w / 8) :=
    mul_le_mul (mul_le_mul (mul_le_mul hp hq hq0 (by linarith)) hr hr0
      (mul_nonneg (by linarith) (by linarith))) hs hs0
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have h2 : (1 + w / 8) * (1 + w / 8) * (1 + w / 8) ≤ 1 + w / 2 := by
    have h3 : w ^ 2 ≤ w := by nlinarith
    have h4 : w ^ 3 ≤ w := by nlinarith [mul_le_mul_of_nonneg_left h3 hw]
    linear_combination (3 / 64 : ℝ) * h3 + (1 / 512 : ℝ) * h4 + (39 / 512 : ℝ) * hw
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + 2 * w / 5)
  have h6 : w ^ 2 ≤ w / 2 := by nlinarith
  refine h1.trans (le_trans (le_of_eq (by ring)) (h5.trans ?_))
  linear_combination (1 / 5 : ℝ) * h6

/-- A sum over the fine sites of a function of the image is paid by the primed sum, since
`h²N_a ≤ (1 + η)(h')²`, before (23.3) [eq:G42]. -/
private lemma weighted_fibre {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀) {F : Site l' → ℝ} (hF : ∀ b, 0 ≤ F b) :
    h ^ 2 * ∑ z : Site l, F (fibreSite a₀ z) ≤ (1 + η) * h' ^ 2 * ∑ b, F b := by
  have e : ∑ z : Site l, F (fibreSite a₀ z) = ∑ b, (fibreCard a₀ b : ℝ) * F b := by
    rw [← Finset.sum_fiberwise' Finset.univ (fibreSite a₀) F]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold fibreCard
    rfl
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 := (abs_le.1 (hm.count b)).2
  have h2 := mul_le_mul_of_nonneg_right
    (show h ^ 2 * (fibreCard a₀ b : ℝ) ≤ (1 + η) * h' ^ 2 by linarith) (hF b)
  linarith

/-- The factor of the rounding of the distances, `(1 + s)^{2j} ≤ 1 + 1/(8u)` for `s ≤ u^{−3}` and
`u ≥ 32j`. -/
private lemma weighted_fs {u w s : ℝ} {j : ℕ} (hu : 1 ≤ u) (hw : w = 1 / u) (hs : 0 ≤ s)
    (hsu : s * u ^ 3 ≤ 1) (huj : 32 * (j : ℝ) ≤ u) : (1 + s) ^ (2 * j) ≤ 1 + w / 8 := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h2 : (1 + s) ^ (2 * j) ≤ Real.exp (((2 * j : ℕ) : ℝ) * s) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) h1 _
  have h3 : ((2 * j : ℕ) : ℝ) * s * (16 * u) ≤ 1 := by
    push_cast
    have h4 := mul_le_mul_of_nonneg_right huj (mul_nonneg hs hu0.le)
    have h5 : u * (s * u) ≤ s * u ^ 3 := by
      have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by norm_num : 2 ≤ 3)) hs
      linear_combination h6
    linear_combination h4 + h5 + hsu
  have h7 : ((2 * j : ℕ) : ℝ) * s ≤ w / 16 := by
    rw [hw, div_div, le_div_iff₀ (by positivity), mul_comm u]
    exact h3
  have h8 : 0 ≤ ((2 * j : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs
  have w16 : w ≤ 1 := by
    rw [hw, div_le_one hu0]
    exact hu
  have h9 := Real.abs_exp_sub_one_le (x := ((2 * j : ℕ) : ℝ) * s)
    (by rw [abs_of_nonneg h8]; linarith)
  rw [abs_of_nonneg h8] at h9
  have h10 := (le_abs_self _).trans h9
  linarith

/-- The factor of the two local masses, `(y'/y)² ≤ 1 + 1/(8u)`. -/
private lemma weighted_fy {w ym y y' : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 64) (hym : w * 96 ≤ ym)
    (hy : 0 < y) (hylow : ym / 4 ≤ y) (hy' : 0 ≤ y') (hd : y' ≤ y + w ^ 2) :
    (y' / y) ^ 2 ≤ 1 + w / 8 := by
  have h5 : y' / y ≤ 1 + w / 24 := by
    rw [div_le_iff₀ hy]
    have h6 := mul_le_mul_of_nonneg_left hym hw0
    have h7 := mul_le_mul_of_nonneg_left hylow (by linarith : 0 ≤ w / 24)
    linear_combination hd + (1 / 96 : ℝ) * h6 + h7
  have h8 := pow_le_pow_left₀ (div_nonneg hy' hy.le) h5 2
  have h9 := mul_le_mul_of_nonneg_left hw hw0
  refine h8.trans ?_
  linear_combination (1 / 576 : ℝ) * h9 + (1 / 24 - 1 / 36864 : ℝ) * hw0

/-- The factor of the split of the fourth power, `(1 + 1/(10u))³ ≤ 1 + 2/(5u)`. -/
private lemma weighted_ft {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) :
    (1 + w / 10) ^ 3 ≤ 1 + 2 * w / 5 := by
  have h1 : w ^ 2 ≤ w := by nlinarith
  have h2 : w ^ 3 ≤ w := by nlinarith [mul_le_mul_of_nonneg_left h1 hw0]
  linear_combination (3 / 100 : ℝ) * h1 + (1 / 1000 : ℝ) * h2 + (69 / 1000 : ℝ) * hw0

/-- The factor of the counts of the fibers, `1 + η ≤ 1 + 1/(8u)` for `η ≤ 8u^{−B}`. -/
private lemma weighted_feta {u w η B : ℝ} (hu : 64 ≤ u) (hw : w = 1 / u) (hη : η ≤ 8 * u ^ (-B))
    (hB : 2 ≤ B) : 1 + η ≤ 1 + w / 8 := by
  have hu0 : 0 < u := by linarith
  have h1 : u ^ (-B) ≤ u ^ (-((2 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [Real.rpow_neg hu0.le ((2 : ℕ) : ℝ), Real.rpow_natCast] at h1
  have h2 : 8 * (u ^ 2)⁻¹ ≤ w / 8 := by
    rw [hw, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hu hu0.le
    linear_combination this
  linarith

/-- The additive part of the rounding against `J'_0 ≤ u^κ`: `A u^κ ≤ 4u^{−5}`. -/
private lemma weighted_add {u κ s A : ℝ} (hu : 1 ≤ u) (hκ : 1 ≤ κ) (hs : s = u ^ (-(κ + 2)))
    (hA : A ≤ 4 * s ^ 2) : A * u ^ κ ≤ 4 * (u ^ 5)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have h5 : s ^ 2 * u ^ κ ≤ (u ^ 5)⁻¹ := by
    have h6 : s ^ 2 * u ^ κ = u ^ (-(κ + 4)) := by
      rw [hs, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
      refine congrArg (fun t : ℝ => u ^ t) ?_
      push_cast
      ring
    have h7 : u ^ (-(κ + 4)) ≤ u ^ (-((5 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu (by push_cast; linarith)
    rw [Real.rpow_neg hu0.le ((5 : ℕ) : ℝ), Real.rpow_natCast] at h7
    rwa [h6]
  have h8 := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hu0.le κ)
  linarith

/-- One term of the fourth row in the transfer of `J_j` after (23.15) [eq:G54]: the main part with
the primed kernel `g` and the error part with `e = |E_{xy}|`. -/
private lemma weighted_pointwise {u w s A U r r' n g e : ℝ} {j : ℕ} (hu : 1 ≤ u) (hw : w = 1 / u)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : r ≤ r' + s ^ 2)
    (hA : A = if j = 0 then 0 else (2 * s) ^ (2 * j)) (hn : 0 ≤ n) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hsplit : n ≤ g + e) (hmax : (1 + r) ^ j * e ≤ 2 * U) :
    r ^ (2 * j) * n ^ 4 ≤
      (1 + w / 10) ^ 3 * ((1 + s) ^ (2 * j) * (r' ^ (2 * j) * g ^ 4) + A * g ^ 4) +
        (11 * u) ^ 3 * (4 * U ^ 2) * ((1 + r) ^ j * e ^ 2) := by
  have hu0 : 0 < u := by linarith
  have w0 : 0 < w := hw ▸ by positivity
  have four : n ^ 4 ≤ (1 + w / 10) ^ 3 * g ^ 4 + (11 * u) ^ 3 * e ^ 4 := by
    refine (pow_le_pow_left₀ hn hsplit 4).trans ?_
    refine (weighted_four (t := w / 10) (by positivity) _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ?_ 3) (pow_nonneg he _)))
    have e1 : 1 / (w / 10) = 10 * u := by
      rw [hw]
      field_simp
    rw [e1]
    linarith
  have main := weighted_round hr hr' hs hs1 hd j
  rw [← hA] at main
  have errt : r ^ (2 * j) * e ^ 4 ≤ 4 * U ^ 2 * ((1 + r) ^ j * e ^ 2) := by
    have w1 : 1 ≤ 1 + r := by linarith
    have h2 : r ^ (2 * j) ≤ ((1 + r) ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm j]
      exact pow_le_pow_left₀ hr (by linarith) _
    have h3 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (zero_le_one.trans w1) _) he) hmax 2
    have h4 : e ^ 2 ≤ (1 + r) ^ j * e ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ w1)
    calc r ^ (2 * j) * e ^ 4 ≤ ((1 + r) ^ j) ^ 2 * e ^ 4 :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg he _)
      _ = ((1 + r) ^ j * e) ^ 2 * e ^ 2 := by ring
      _ ≤ (2 * U) ^ 2 * ((1 + r) ^ j * e ^ 2) := mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
      _ = 4 * U ^ 2 * ((1 + r) ^ j * e ^ 2) := by ring
  refine (mul_le_mul_of_nonneg_left four (pow_nonneg hr _)).trans ?_
  have h5 := mul_le_mul_of_nonneg_right main
    (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 + w / 10) 3) (pow_nonneg hg 4))
  have h6 := mul_le_mul_of_nonneg_left errt
    (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11) hu0.le) 3)
  linear_combination h5 + h6

/-- The error part of the transfer of `J_j` after (23.15) [eq:G54] is at most `1/(2u)`. -/
private lemma weighted_errsum {u w C₂ U ym y E : ℝ} (hu : 1 ≤ u) (hw : w = 1 / u)
    (hU : U = u ^ C₂) (hym : 0 < ym) (hy : ym / 4 ≤ y) (hbig : 170368 / ym ^ 2 ≤ u)
    (hE : E ≤ u ^ 2 / (u ^ 31) ^ 2 / y ^ 2 * u ^ (-(2 * C₂ + 5))) :
    (11 * u) ^ 3 * (4 * U ^ 2) * E ≤ w / 2 := by
  have hu0 : 0 < u := by linarith
  have y0 : 0 < y := lt_of_lt_of_le (by linarith) hy
  have h2 := mul_le_mul_of_nonneg_left hE (mul_nonneg
    (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11) hu0.le) 3)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg U)))
  have eU : U ^ 2 * u ^ (-(2 * C₂ + 5)) = (u ^ 5)⁻¹ := by
    rw [hU, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0, ← Real.rpow_natCast u 5,
      ← Real.rpow_neg hu0.le]
    refine congrArg (fun t : ℝ => u ^ t) ?_
    push_cast
    ring
  have e : (11 * u) ^ 3 * (4 * U ^ 2) * (u ^ 2 / (u ^ 31) ^ 2 / y ^ 2 * u ^ (-(2 * C₂ + 5))) =
      5324 / (u ^ 62 * y ^ 2) := by
    have e1 : (11 * u) ^ 3 * (4 * U ^ 2) * (u ^ 2 / (u ^ 31) ^ 2 / y ^ 2 * u ^ (-(2 * C₂ + 5))) =
        5324 * u ^ 5 / (u ^ 62 * y ^ 2) * (U ^ 2 * u ^ (-(2 * C₂ + 5))) := by
      field_simp
      ring
    rw [e1, eU]
    field_simp
  rw [e] at h2
  refine h2.trans ?_
  have h3 : ym ^ 2 / 16 ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ ym / 4) hy 2
    linear_combination this
  have h4 : 170368 ≤ u * ym ^ 2 := (div_le_iff₀ (pow_pos hym 2)).1 hbig
  have h5 : u ^ 2 ≤ u ^ 62 := pow_le_pow_right₀ hu (by norm_num)
  rw [hw, div_div, div_le_div_iff₀ (mul_pos (pow_pos hu0 _) (pow_pos y0 2))
    (by positivity : 0 < u * 2), one_mul]
  have h6 := mul_le_mul h5 h3 (by positivity) (pow_nonneg hu0.le 62)
  have h7 := mul_le_mul_of_nonneg_left h4 hu0.le
  linear_combination (1 / 16 : ℝ) * h7 + h6

/-- The sum of the three parts of the transfer of `J_j` after (23.15) [eq:G54]. -/
private lemma weighted_total {w T Q S A V J F F₀ R : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 64)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hA : 0 ≤ A) (hV : 0 ≤ V) (hJ : 0 ≤ J) (hF : F ≤ Q * J)
    (hF₀ : F₀ ≤ Q * V) (hprod : T * Q * S ≤ 1 + w) (hprod' : T * Q ≤ 1 + w)
    (hAV : A * V ≤ 4 * w ^ 5) (hR : R ≤ w / 2) :
    T * (S * F + A * F₀) + R ≤ (1 + w) * J + w := by
  have h1 := mul_le_mul_of_nonneg_left hF (mul_nonneg hT hS)
  have h2 := mul_le_mul_of_nonneg_right hprod hJ
  have h3 := mul_le_mul_of_nonneg_left hF₀ (mul_nonneg hT hA)
  have h4 := mul_le_mul_of_nonneg_right hprod' (mul_nonneg hA hV)
  have h5 := mul_le_mul_of_nonneg_left hAV (by linarith : 0 ≤ 1 + w)
  have h6 : (1 + w) * (4 * w ^ 5) ≤ w / 2 := by
    have h10 : w ^ 4 ≤ (1 / 64) ^ 4 := pow_le_pow_left₀ hw0 hw 4
    have h11 := mul_le_mul_of_nonneg_left h10 hw0
    have h12 : (1 + w) * (4 * w ^ 5) ≤ 2 * (4 * w ^ 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linear_combination h12 + 8 * h11 + (1 / 2 - 8 / 64 ^ 4 : ℝ) * hw0
  linear_combination h1 + h2 + h3 + h4 + h5 + h6 + hR

/-- The transfer of the moments after (23.15) [eq:G54]: `J_j ≤ (1 + 1/u)J'_j + 1/u` at every order,
with the rounding of the distances included. -/
theorem lift_moment (c : LiftPar) (hc : c.Ok) :
    LiftFor c fun j _ _ _ _ P => P.MomIn' c (j + 21) →
      P.dat.J j ≤ (1 + 1 / P.u) * P.dat'.J j + 1 / P.u := by
  obtain ⟨C₂, hC₂, HM⟩ := weighted_max c hc
  obtain ⟨C₀, -, HX⟩ := lift_exact c hc
  have y0 := hc.center.1
  have κ1 := hc.power
  obtain ⟨D, b₀, H⟩ := liftFor_and (HM 1 le_rfl)
    (liftFor_and (lift_weighted c hc (2 * C₂ + 5) (by linarith)) (HX 2 two_pos))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ (2 * c.κ + 2), fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have hB' : 2 * c.κ + 2 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (64 + 32 * j + 96 / c.ym + 170368 / c.ym ^ 2), fun l l' _ _ P hu hP hmom => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have y96 : 0 < 96 / c.ym := by positivity
  have y2 : 0 < 170368 / c.ym ^ 2 := by positivity
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hu64 : 64 ≤ P.u := by linarith
  have huj : 32 * (j : ℝ) ≤ P.u := by linarith
  have huy96 : 96 / c.ym ≤ P.u := by linarith
  have huy2 : 170368 / c.ym ^ 2 ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have huy : 4 / c.ym ≤ P.u :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) y0.le) huy96
  obtain ⟨hM, hW, hX⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hmax := (hM hmom).1
  have hsum2 := hW hmom 2 (by simp)
  obtain ⟨hm, hβ, hm', hβ', hy', hdiff, -⟩ :=
    weighted_point hc hP.grid hP.host hX hu1 huy one_le_two
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hH, hρ⟩ := weighted_state hu0 hh hm hβ
  obtain ⟨hH', hρ'⟩ := weighted_state hu0 hh' hm' hβ'
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  have β0 : ∀ k : ℝ, 0 < k → 0 < warmBeta P.u k := fun k hk => by
    unfold warmBeta
    positivity
  have m0 : 0 < P.dat.m := hm.symm ▸ hu0
  have m0' : 0 < P.dat'.m := hm'.symm ▸ hu0
  have b0 : 0 < P.dat.β := hβ.symm ▸ β0 _ hh
  have b0' : 0 < P.dat'.β := hβ'.symm ▸ β0 _ hh'
  have ylow : ∀ x, c.ym / 4 ≤ P.dat.y x := fun x => by
    have h1 := (abs_le.1 (hdiff x)).1
    have h2 := (hy' (fibreSite P.a₀ x)).1
    have h3 : P.u ^ (-2 : ℝ) ≤ c.ym / 4 :=
      (weighted_point hc hP.grid hP.host hX hu1 huy one_le_two).2.2.2.2.2.2
    linarith
  have ypos : ∀ x, 0 < P.dat.y x := fun x => lt_of_lt_of_le (by linarith) (ylow x)
  have ypos' : ∀ a, 0 < P.dat'.y a := fun a => lt_of_lt_of_le (by linarith) (hy' a).1
  -- the rows of the primed moments
  have row' : ∀ (k : ℕ) (a : Site l'), ∑ b, P.dat'.h * P.dat'.m ^ 2 / P.dat'.y a ^ 2 *
      (P.dat'.rho a b ^ (2 * k) * ‖P.dat'.G a b‖ ^ 4) ≤ P.dat'.J k := fun k a => by
    have h1 : ∑ b, P.dat'.mass b * P.dat'.rho a b ^ (2 * k) * P.dat'.D a b ^ 2 ≤ P.dat'.J k := by
      unfold RespData.J
      exact le_ciSup (f := fun a => ∑ b, P.dat'.mass b * P.dat'.rho a b ^ (2 * k) *
        P.dat'.D a b ^ 2) (Finite.bddAbove_range _) a
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) h1
    exact (weighted_term P.dat' m0' b0' k a b (ypos' a) (ypos' b)).symm
  have J'0 : ∀ k : ℕ, 0 ≤ P.dat'.J k := fun k => by
    refine le_trans (Finset.sum_nonneg fun b _ => ?_) (row' k 0)
    refine mul_nonneg (div_nonneg (mul_nonneg (div_nonneg b0'.le m0'.le) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg (pow_nonneg (weighted_rho_nonneg _ _ _) _)
      (pow_nonneg (norm_nonneg _) _))
  -- the constants
  obtain ⟨w, hwd⟩ : ∃ w, w = 1 / P.u := ⟨_, rfl⟩
  have w0 : 0 ≤ w := hwd ▸ by positivity
  have w64 : w ≤ 1 / 64 := hwd ▸ one_div_le_one_div_of_le (by norm_num) hu64
  obtain ⟨s, hsd⟩ : ∃ s, s = P.u ^ (-(c.κ + 2)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hsd ▸ pow0 _
  have su : s * P.u ^ 3 ≤ 1 := by
    have h1 : s ≤ P.u ^ (-((3 : ℕ) : ℝ)) :=
      hsd ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    rw [Real.rpow_neg hu0.le ((3 : ℕ) : ℝ), Real.rpow_natCast] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hu0 3).le
    rwa [inv_mul_cancel₀ (pow_pos hu0 3).ne'] at h2
  have s4 : s ≤ 1 / 4 := by
    have h1 : P.u ≤ P.u ^ 3 := le_self_pow₀ hu1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 4 ≤ P.u ^ 3) s0
    linarith
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = if j = 0 then 0 else (2 * s) ^ (2 * j) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hAd]
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (by linarith) _
  have A4 : A ≤ 4 * s ^ 2 := by
    rw [hAd]
    split_ifs with h
    · positivity
    · rw [pow_mul, show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
      refine pow_le_of_le_one (by positivity) ?_ h
      have := pow_le_pow_left₀ s0 s4 2
      linarith
  have eta : P.η ≤ s ^ 2 * P.u ^ 31 := by
    have h1 : P.u ^ (-B) ≤ P.u ^ (-(2 * c.κ + 2)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h2 := weighted_pow (s := -(2 * c.κ + 2)) (t := -(2 * c.κ + 4) + ((31 : ℕ) : ℝ)) hu1
      (by linarith : (8 : ℝ) ≤ P.u) (by push_cast; linarith)
    have h3 : s ^ 2 * P.u ^ 31 = P.u ^ (-(2 * c.κ + 4) + ((31 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hu0, Real.rpow_natCast, hsd, ← Real.rpow_mul_natCast hu0.le]
      refine congrArg (fun t : ℝ => P.u ^ t * P.u ^ 31) ?_
      push_cast
      ring
    rw [h3]
    exact hP.grid.tol.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2)
  refine ciSup_le fun x => ?_
  obtain ⟨a, had⟩ : ∃ a, a = fibreSite P.a₀ x := ⟨_, rfl⟩
  have dist : ∀ z, P.dat.rho x z ≤ P.dat'.rho a (fibreSite P.a₀ z) + s ^ 2 := fun z => by
    have h1 := (abs_le.1 (hP.grid.map.dist x z)).1
    rw [hρ, hρ', had, div_le_iff₀ (pow_pos hu0 31), add_mul,
      div_mul_cancel₀ _ (pow_pos hu0 31).ne']
    linarith
  -- the factors
  have eta0 : 0 ≤ P.η := (abs_nonneg _).trans (hP.grid.map.dist x x)
  have fy : (P.dat'.y a / P.dat.y x) ^ 2 ≤ 1 + w / 8 := by
    have h1 := (abs_le.1 (hdiff x)).1
    rw [← had] at h1
    have h2 : P.u ^ (-2 : ℝ) = w ^ 2 := by
      rw [hwd, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hu0.le ((2 : ℕ) : ℝ), Real.rpow_natCast, div_pow, one_pow, one_div]
    rw [h2] at h1
    have h3 : w * 96 ≤ c.ym := by
      have h4 : 96 ≤ P.u * c.ym := (div_le_iff₀ y0).1 huy96
      rw [hwd, div_mul_eq_mul_div, one_mul, div_le_iff₀ hu0]
      linarith
    exact weighted_fy w0 w64 h3 (ypos x) (ylow x) (ypos' a).le (by linarith)
  have prod : (1 + w / 10) ^ 3 * ((1 + P.η) * (P.dat'.y a / P.dat.y x) ^ 2) *
      (1 + s) ^ (2 * j) ≤ 1 + w := by
    rw [← mul_assoc]
    exact weighted_factor w0 (by linarith) (by linarith) (sq_nonneg _)
      (pow_nonneg (by linarith) _) (weighted_ft w0 (by linarith))
      (weighted_feta hu64 hwd hP.grid.tol (by linarith)) fy (weighted_fs hu1 hwd s0 su huj)
  have prod' : (1 + w / 10) ^ 3 * ((1 + P.η) * (P.dat'.y a / P.dat.y x) ^ 2) ≤ 1 + w := by
    refine le_trans (le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg (by linarith) (sq_nonneg _))) (one_le_pow₀ ?_)) prod
    linarith
  -- the rows
  obtain ⟨K, hKd⟩ : ∃ K, K = P.dat.h * P.dat.m ^ 2 / P.dat.y x ^ 2 := ⟨_, rfl⟩
  have eK : K = P.u ^ 2 / (P.u ^ 31) ^ 2 / P.dat.y x ^ 2 * P.h ^ 2 := by
    rw [hKd, hH, hm]
    ring
  have K0 : 0 ≤ K := by
    rw [eK]
    positivity
  have fib : ∀ F : Site l' → ℝ, (∀ b, 0 ≤ F b) → K * ∑ z, F (fibreSite P.a₀ z) ≤
      (1 + P.η) * (P.dat'.y a / P.dat.y x) ^ 2 *
        ∑ b, P.dat'.h * P.dat'.m ^ 2 / P.dat'.y a ^ 2 * F b := fun F hF => by
    have h1 := weighted_fibre hP.grid.map hF
    have h2 : 0 ≤ P.u ^ 2 / (P.u ^ 31) ^ 2 / P.dat.y x ^ 2 := by positivity
    rw [← Finset.mul_sum, eK, mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 h2).trans_eq ?_
    rw [hH', hm']
    have y1 := (ypos x).ne'
    have y2 := (ypos' a).ne'
    field_simp
  obtain ⟨f, hfd⟩ : ∃ f : Site l' → ℝ, f = fun b => P.dat'.rho a b ^ (2 * j) * ‖P.dat'.G a b‖ ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : Site l' → ℝ, g = fun b => ‖P.dat'.G a b‖ ^ 4 := ⟨_, rfl⟩
  have f0 : ∀ b, 0 ≤ f b := fun b => by
    rw [hfd]
    exact mul_nonneg (pow_nonneg (weighted_rho_nonneg _ _ _) _) (pow_nonneg (norm_nonneg _) _)
  have g0 : ∀ b, 0 ≤ g b := fun b => by
    rw [hgd]
    exact pow_nonneg (norm_nonneg _) _
  have rowf : ∑ b, P.dat'.h * P.dat'.m ^ 2 / P.dat'.y a ^ 2 * f b ≤ P.dat'.J j := by
    rw [hfd]
    exact row' j a
  have rowg : ∑ b, P.dat'.h * P.dat'.m ^ 2 / P.dat'.y a ^ 2 * g b ≤ P.u ^ c.κ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) ((row' 0 a).trans hmom.1.1)
    rw [hgd, mul_zero, pow_zero, one_mul]
  have term : ∀ z, P.dat.rho x z ^ (2 * j) * ‖P.dat.G x z‖ ^ 4 ≤
      (1 + w / 10) ^ 3 * ((1 + s) ^ (2 * j) * f (fibreSite P.a₀ z) + A * g (fibreSite P.a₀ z)) +
        (11 * P.u) ^ 3 * (4 * (P.u ^ C₂) ^ 2) *
          ((1 + P.dat.rho x z) ^ j * ‖P.err x z‖ ^ 2) := fun z => by
    have hsplit : ‖P.dat.G x z‖ ≤ ‖P.dat'.G a (fibreSite P.a₀ z)‖ + ‖P.err x z‖ := by
      have e : P.dat.G x z = P.dat'.G a (fibreSite P.a₀ z) + P.err x z := by
        unfold LiftData.err
        rw [had, add_sub_cancel]
      rw [e]
      exact norm_add_le _ _
    have w1 : 1 ≤ 1 + P.dat.rho x z := by linarith [weighted_rho_nonneg P.dat x z]
    have h1 : (1 + P.dat.rho x z) ^ j * ‖P.err x z‖ ≤ 2 * P.u ^ C₂ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w1 (by omega : j ≤ j + 4))
        (norm_nonneg _)).trans (hmax x z)
    rw [hfd, hgd]
    exact weighted_pointwise hu1 hwd (weighted_rho_nonneg _ _ _) (weighted_rho_nonneg _ _ _) s0
      (by linarith) (dist z) hAd (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hsplit h1
  -- the sum of the rows
  have total : ∑ z, P.dat.mass z * P.dat.rho x z ^ (2 * j) * P.dat.D x z ^ 2 =
      K * ∑ z, P.dat.rho x z ^ (2 * j) * ‖P.dat.G x z‖ ^ 4 := by
    rw [Finset.mul_sum, hKd]
    exact Finset.sum_congr rfl fun z _ => weighted_term P.dat m0 b0 j x z (ypos x) (ypos z)
  rw [total]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => term z) K0).trans ?_
  have split : K * ∑ z, ((1 + w / 10) ^ 3 * ((1 + s) ^ (2 * j) * f (fibreSite P.a₀ z) +
        A * g (fibreSite P.a₀ z)) +
        (11 * P.u) ^ 3 * (4 * (P.u ^ C₂) ^ 2) *
          ((1 + P.dat.rho x z) ^ j * ‖P.err x z‖ ^ 2)) =
      (1 + w / 10) ^ 3 * ((1 + s) ^ (2 * j) * (K * ∑ z, f (fibreSite P.a₀ z)) +
        A * (K * ∑ z, g (fibreSite P.a₀ z))) +
        (11 * P.u) ^ 3 * (4 * (P.u ^ C₂) ^ 2) *
          (K * ∑ z, (1 + P.dat.rho x z) ^ j * ‖P.err x z‖ ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [split, ← hwd]
  have Q0 : 0 ≤ (1 + P.η) * (P.dat'.y a / P.dat.y x) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have F := (fib f f0).trans (mul_le_mul_of_nonneg_left rowf Q0)
  have F₀ := (fib g g0).trans (mul_le_mul_of_nonneg_left rowg Q0)
  have AV : A * P.u ^ c.κ ≤ 4 * w ^ 5 := by
    have e : w ^ 5 = (P.u ^ 5)⁻¹ := by rw [hwd, div_pow, one_pow, one_div]
    rw [e]
    exact weighted_add hu1 κ1 hsd A4
  have E : K * ∑ z, (1 + P.dat.rho x z) ^ j * ‖P.err x z‖ ^ 2 ≤
      P.u ^ 2 / (P.u ^ 31) ^ 2 / P.dat.y x ^ 2 * P.u ^ (-(2 * C₂ + 5)) := by
    rw [eK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum2 x) (by positivity)
  have R := weighted_errsum (U := P.u ^ C₂) hu1 hwd rfl y0 (ylow x) huy2 E
  exact weighted_total w0 w64 (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _) A0
    (pow0 _) (J'0 j) F F₀ prod prod' AV R

end AndersonEdge
