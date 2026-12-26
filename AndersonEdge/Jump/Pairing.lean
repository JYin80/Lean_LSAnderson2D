module

public import AndersonEdge.Jump.Cells
public import AndersonEdge.Jump.State
public import AndersonEdge.Jump.Holder

/-!
# Pairing consecutive insertions

(35.11) [eq:I12] and (35.12) [eq:I13], §35.3 [sub:compress-4], with the explicit logarithm `C₀b` in
place of `o(L)`. The cost `L` is a free parameter.
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Grid AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The weight under a short shift -/

/-- The distance on the torus is symmetric. -/
private lemma pairing_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The weight `w_m` of §35.2 [sub:compress-3] is symmetric. -/
private lemma pairing_w_comm {l : ℕ} (ℓ : ℝ) (m : ℕ) (x y : Site l) :
    jumpW ℓ m x y = jumpW ℓ m y x := by
  unfold jumpW
  rw [pairing_dist_comm]

/-- The weight is positive. -/
private lemma pairing_w_pos {l : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) :
    0 < jumpW ℓ m x y := by
  unfold jumpW
  positivity

/-- The weight is at most one. -/
private lemma pairing_w_le_one {l : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) :
    jumpW ℓ m x y ≤ 1 := by
  unfold jumpW
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
  linarith

/-- `w_{2m} = w_m²`. -/
private lemma pairing_w_double {l : ℕ} (ℓ : ℝ) (m : ℕ) (x y : Site l) :
    jumpW ℓ (2 * m) x y = jumpW ℓ m x y ^ 2 := by
  unfold jumpW
  rw [mul_comm 2 m, pow_mul, inv_pow]

/-- `w_{2m} ≤ w_m`. -/
private lemma pairing_w_double_le {l : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) :
    jumpW ℓ (2 * m) x y ≤ jumpW ℓ m x y := by
  rw [pairing_w_double, sq]
  exact mul_le_of_le_one_left (pairing_w_pos hℓ m x y).le (pairing_w_le_one hℓ m x y)

/-- A scaled distance at most one is at most one unit of `ρ`, when `hℓ ≥ 1`. -/
private lemma pairing_near {l : ℕ} {h ℓ s : ℝ} (hh : 0 < h) (hℓ : 1 ≤ h * ℓ) (hs : s ≤ 1)
    {z z' : Site l} (hz : h * (torusDist z z' : ℝ) ≤ s) : (torusDist z z' : ℝ) ≤ 1 * ℓ := by
  rw [one_mul]
  exact le_of_mul_le_mul_left (hz.trans (hs.trans hℓ)) hh

/-- A shift by at most one unit of `ρ` costs the factor `2^m` in the weight. -/
private lemma pairing_w_shift {l : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x : Site l) {z z' : Site l}
    (hz : (torusDist z z' : ℝ) ≤ 1 * ℓ) : jumpW ℓ m x z' ≤ 2 ^ m * jumpW ℓ m x z :=
  (jumpW_shift hℓ m hz).trans_eq (by rw [one_add_one_eq_two])

/-! ### Constants -/

/-- A constant is absorbed in the exponential when `b ≥ 1`. -/
private lemma pairing_absorb {A b : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ b) : A ≤ Real.exp (A * b) := by
  have h1 : A ≤ A * b := le_mul_of_one_le_right hA hb
  have h2 := Real.add_one_le_exp (A * b)
  linarith

/-- `u^κ ≤ e^{κb}` when `log u ≤ b`. -/
private lemma pairing_rpow_le {u κ b : ℝ} (hu : 0 < u) (hκ : 0 ≤ κ) (h : Real.log u ≤ b) :
    u ^ κ ≤ Real.exp (κ * b) := by
  rw [Real.rpow_def_of_pos hu, mul_comm κ]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h hκ)

/-- `e^{−3} ≤ 1/16`. -/
private lemma pairing_exp_three : Real.exp (-3) ≤ 1 / 16 := by
  have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h2 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
  have h3 : (16 : ℝ) ≤ Real.exp 3 := by
    rw [h1]
    exact le_trans (by norm_num) h2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `e^{−3/2} ≤ 1/4`. -/
private lemma pairing_exp_half : Real.exp (-(3 / 2)) ≤ 1 / 4 := by
  have h1 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  have h2 := Real.add_one_le_exp (1 / 2 : ℝ)
  have h3 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
    rw [h1]
    exact le_trans (by norm_num) (mul_le_mul Real.exp_one_gt_d9.le h2 (by norm_num)
      (Real.exp_pos _).le)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-! ### The masses -/

/-- The absolute masses of `d`, of `Pd` and of `U = d − Pd` have `J_m ≤ e^{C₀b}`, §35.3
[sub:compress-4], when the mass of `d` on every ball of radius `ℓ` is at most `u^κ`. -/
theorem moved_mass (κ : ℝ) (m : ℕ) (hκ : 0 ≤ κ) (hm : 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h ℓ b Lc : ℝ) (e Pe : Site l → ℝ), 2 ≤ u → 1 ≤ b → Real.log u ≤ b →
    0 < h → h ≤ 1 → 1 ≤ h * ℓ → 2 ≤ Lc → JumpMoved h Lc e Pe →
    (∀ x, ∑ z with (torusDist x z : ℝ) ≤ ℓ, |e z| ≤ u ^ κ) →
      WMass ℓ m (fun z => |e z|) (Real.exp (C₀ * b)) ∧
      WMass ℓ m (fun z => |Pe z|) (Real.exp (C₀ * b)) ∧
      WMass ℓ m (fun z => |e z - Pe z|) (Real.exp (C₀ * b)) := by
  obtain ⟨C, hC, H⟩ := wMass_of_balls m hm
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hA : 1 ≤ (1 + 2 ^ m) * C := one_le_mul_of_one_le_of_one_le (by linarith) hC
  refine ⟨(1 + 2 ^ m) * C + κ, by linarith, ?_⟩
  intro l _ u h ℓ b Lc e Pe hu hb hlu hh hh1 hℓ hL hM hball
  have hℓ0 : 0 < ℓ := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hc)
    linarith
  have hℓ1 : 1 ≤ ℓ := hℓ.trans (mul_le_of_le_one_left hℓ0.le hh1)
  have huκ : 0 ≤ u ^ κ := Real.rpow_nonneg (by linarith) κ
  have htot : (1 + 2 ^ m) * C * u ^ κ ≤ Real.exp (((1 + 2 ^ m) * C + κ) * b) := by
    have e0 : Real.exp (((1 + 2 ^ m) * C + κ) * b) =
        Real.exp ((1 + 2 ^ m) * C * b) * Real.exp (κ * b) := by
      rw [← Real.exp_add]
      exact congrArg _ (by ring)
    rw [e0]
    exact mul_le_mul (pairing_absorb (by linarith) hb) (pairing_rpow_le (by linarith) hκ hlu)
      huκ (Real.exp_pos _).le
  have hw : ∀ x z : Site l, 0 ≤ jumpW ℓ m x z := fun x z => (pairing_w_pos hℓ0 m x z).le
  have hE : ∀ x, ∑ z, jumpW ℓ m x z * |e z| ≤ C * u ^ κ :=
    H l ℓ (u ^ κ) (fun z => |e z|) hℓ1 (fun _ => abs_nonneg _) hball
  have hexp : 2 * Real.exp (-Lc) ≤ 1 := by
    have h1 : Real.exp (-Lc) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  obtain ⟨π, hπ, hPe⟩ := hM.map
  have hP : ∀ x, ∑ a, jumpW ℓ m x a * |Pe a| ≤ 2 ^ m * (C * u ^ κ) := fun x => by
    calc ∑ a, jumpW ℓ m x a * |Pe a|
        ≤ ∑ a, ∑ z with π z = a, jumpW ℓ m x (π z) * |e z| := by
          refine sum_le_sum fun a _ => ?_
          rw [hPe a]
          refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw x a)).trans_eq ?_
          rw [mul_sum]
          exact sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
      _ = ∑ z, jumpW ℓ m x (π z) * |e z| := sum_fiberwise _ _ _
      _ ≤ ∑ z, 2 ^ m * (jumpW ℓ m x z * |e z|) := by
          refine sum_le_sum fun z _ => ?_
          by_cases hz : e z = 0
          · simp [hz]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (pairing_w_shift hℓ0 m x (pairing_near hh hℓ hexp (hπ z hz))) (abs_nonneg _)
      _ ≤ 2 ^ m * (C * u ^ κ) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hE x) (by positivity)
  have hCu : 0 ≤ C * u ^ κ := mul_nonneg (by linarith) huκ
  have h2Cu : 0 ≤ 2 ^ m * (C * u ^ κ) := mul_nonneg (by positivity) hCu
  have hsum : (1 + 2 ^ m) * C * u ^ κ = C * u ^ κ + 2 ^ m * (C * u ^ κ) := by ring
  refine ⟨fun x => (hE x).trans (le_trans (by linarith) htot),
    fun x => (hP x).trans (le_trans (by linarith) htot), fun x => ?_⟩
  refine le_trans ?_ htot
  calc ∑ z, jumpW ℓ m x z * |e z - Pe z|
      ≤ ∑ z, (jumpW ℓ m x z * |e z| + jumpW ℓ m x z * |Pe z|) := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw x z)
    _ ≤ (1 + 2 ^ m) * C * u ^ κ := by
        rw [sum_add_distrib, hsum]
        exact add_le_add (hE x) (hP x)

/-! ### One shift -/

/-- (35.11) [eq:I12] for any shift of a site by a scaled distance at most `2e^{−L}`, in either
variable: the difference is at most
`e^{C₀b}w_m(x, z)(e^{−L/16} + 1_{r(x, z) ≤ e^{−L/2}})`. -/
theorem jump_shift (κ : ℝ) (m : ℕ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l]
    (u h E r b Lc : ℝ) (Z₁ Z₂ : Site l → ℝ) (nl : ℕ) (cg : Fin nl → Spatial.CellGrid l)
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l),
    JumpIn κ (2 * m) u h E r b Z₁ Z₂ cg B d → 3 ≤ Lc →
    ∀ x z z' : Site l, h * (torusDist z z' : ℝ) ≤ 2 * Real.exp (-Lc) →
      ‖d.G x z - d.G x z'‖ ≤ Real.exp (C₀ * b) * jumpW (ellOf d) m x z *
          (Real.exp (-(Lc / 16)) +
            if h * (torusDist x z : ℝ) ≤ Real.exp (-(Lc / 2)) then 1 else 0) ∧
        ‖d.G z x - d.G z' x‖ ≤ Real.exp (C₀ * b) * jumpW (ellOf d) m x z *
          (Real.exp (-(Lc / 16)) +
            if h * (torusDist x z : ℝ) ≤ Real.exp (-(Lc / 2)) then 1 else 0) := by
  obtain ⟨Ch, hCh, HH⟩ := jump_holder κ hκ
  obtain ⟨Cf, hCf, HF⟩ := freeMass_bounds
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 + 2 * Cf) * (1 + 4 ^ m) := ⟨_, rfl⟩
  have h4m : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  have hM2 : 2 + 4 ^ m ≤ M := by
    have h1 : 2 * (1 + (4 : ℝ) ^ m) ≤ M := by
      rw [hM]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hM1 : 1 ≤ M := by linarith
  refine ⟨M + Ch + 2, by linarith, ?_⟩
  intro l _ u h E r b Lc Z₁ Z₂ nl cg B d HI hL x z z' hz
  have hsym := (jumpIn_basic HI).2.2.2.2.2.2.1
  suffices key : ‖d.G x z - d.G x z'‖ ≤ Real.exp ((M + Ch + 2) * b) * jumpW (ellOf d) m x z *
      (Real.exp (-(Lc / 16)) +
        if h * (torusDist x z : ℝ) ≤ Real.exp (-(Lc / 2)) then 1 else 0) by
    refine ⟨key, ?_⟩
    rw [hsym z x, hsym z' x]
    exact key
  have hh := HI.scale.mesh.1
  obtain ⟨hu, hr, hb, -⟩ := HI.range
  have hlen : 1 ≤ h * ellOf d := by
    rw [(jumpIn_basic HI).2.2.1]
    have h1 := Real.one_le_exp (show 0 ≤ r / 2 by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  have hℓ0 : 0 < ellOf d := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hc)
    linarith
  have he3 : Real.exp (-Lc) ≤ 1 / 16 :=
    (Real.exp_le_exp.2 (by linarith)).trans pairing_exp_three
  have hw0 := (pairing_w_pos hℓ0 m x z).le
  have hb0 : 0 ≤ b := by linarith
  have hB : ‖d.G x z - d.G x z'‖ ≤ (1 + 4 ^ m) * Real.exp b * jumpW (ellOf d) (2 * m) x z := by
    have h1 := HI.weight x z
    have h2 := HI.weight x z'
    have h3 := pairing_w_shift hℓ0 (2 * m) x
      (pairing_near hh hlen (show 2 * Real.exp (-Lc) ≤ 1 by linarith) hz)
    have h4 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by
      rw [pow_mul]
      norm_num
    rw [h4] at h3
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos b).le
    refine (norm_sub_le _ _).trans ((add_le_add h1 (h2.trans h5)).trans_eq ?_)
    ring
  by_cases hnear : h * (torusDist x z : ℝ) ≤ Real.exp (-(Lc / 2))
  · rw [ite_eq_left hnear]
    have h1 : (1 + 4 ^ m) * Real.exp b ≤ Real.exp ((M + Ch + 2) * b) := by
      refine (mul_le_mul_of_nonneg_right
        (pairing_absorb (A := 1 + 4 ^ m) (by positivity) hb) (Real.exp_pos b).le).trans ?_
      rw [← Real.exp_add]
      have h2 : (1 + 4 ^ m + 1) * b ≤ (M + Ch + 2) * b :=
        mul_le_mul_of_nonneg_right (by linarith) hb0
      exact Real.exp_le_exp.2 (le_trans (le_of_eq (by ring)) h2)
    refine hB.trans ((mul_le_mul h1 (pairing_w_double_le hℓ0 m x z)
      (pairing_w_pos hℓ0 (2 * m) x z).le (Real.exp_pos _).le).trans ?_)
    exact le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hw0)
      (by linarith [Real.exp_pos (-(Lc / 16))])
  rw [ite_eq_right hnear, add_zero]
  have hfar : Real.exp (-(Lc / 2)) < h * (torusDist x z : ℝ) := not_le.1 hnear
  have hG8 : h * (torusDist z z' : ℝ) ≤ 1 / 8 := by linarith
  -- (35.8) [eq:I9] for `G + K_h` between `z` and `z'`
  have h1 := (HH l (2 * m) u h E r b Z₁ Z₂ nl cg B d HI z z' x hG8).2
  have h2 : (h * (torusDist z z' : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * Real.exp (-(Lc / 4)) := by
    calc (h * (torusDist z z' : ℝ)) ^ (1 / 4 : ℝ) ≤ (2 * Real.exp (-Lc)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hz (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(Lc / 4)) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
          exact congrArg _ (congrArg _ (by ring))
      _ ≤ 2 * Real.exp (-(Lc / 4)) := by
          have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at this
          gcongr
  -- the first difference of the free kernel away from the source
  have hsplit : Real.exp (-Lc) = Real.exp (-(Lc / 2)) * Real.exp (-(Lc / 2)) := by
    rw [← Real.exp_add]
    exact congrArg _ (by ring)
  have hhalf : Real.exp (-(Lc / 2)) ≤ 1 / 4 :=
    (Real.exp_le_exp.2 (by linarith)).trans pairing_exp_half
  have hzx : torusDist z x = torusDist x z := pairing_dist_comm z x
  have hne : z ≠ x := by
    intro hc
    have h0 : torusDist x z = 0 := by
      rw [hc]
      simp [torusDist, cyclicDist]
    rw [h0, Nat.cast_zero, mul_zero] at hfar
    exact (Real.exp_pos _).not_ge hfar.le
  have h2d : 2 * torusDist z z' ≤ torusDist z x := by
    have h3 : 4 * Real.exp (-Lc) ≤ Real.exp (-(Lc / 2)) := by
      have := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (-(Lc / 2))).le
      rw [hsplit]
      linarith
    have h4 : h * (2 * (torusDist z z' : ℝ)) ≤ h * (torusDist z x : ℝ) := by
      rw [hzx]
      linarith
    exact_mod_cast le_of_mul_le_mul_left h4 hh
  have h5 := (HF l u h E HI.scale z z' x).2.2 hne h2d
  have hK := (freeMass_kernel (l := l) hh).2.2.2
  rw [hK z x, hK z' x] at h5
  have h6 : Cf * (torusDist z z' : ℝ) / (torusDist z x : ℝ) ≤ 2 * Cf * Real.exp (-(Lc / 2)) := by
    have hd : (0 : ℝ) < torusDist z x := by
      rw [hzx]
      exact pos_of_mul_pos_right ((Real.exp_pos _).trans hfar) hh.le
    rw [div_le_iff₀ hd]
    refine le_of_mul_le_mul_left ?_ hh
    have h7 : Real.exp (-Lc) ≤ Real.exp (-(Lc / 2)) * (h * (torusDist z x : ℝ)) := by
      rw [hsplit, hzx]
      exact mul_le_mul_of_nonneg_left hfar.le (Real.exp_pos _).le
    have h8 := mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left h7 zero_le_two))
      hCf.le
    calc h * (Cf * (torusDist z z' : ℝ)) = Cf * (h * (torusDist z z' : ℝ)) := by ring
      _ ≤ Cf * (2 * (Real.exp (-(Lc / 2)) * (h * (torusDist z x : ℝ)))) := h8
      _ = h * (2 * Cf * Real.exp (-(Lc / 2)) * (torusDist z x : ℝ)) := by ring
  have hA : ‖d.G x z - d.G x z'‖ ≤
      (2 + 2 * Cf) * Real.exp (Ch * b) * Real.exp (-(Lc / 4)) := by
    have e : d.G x z - d.G x z' =
        ((d.G + freeMass l h) x z - (d.G + freeMass l h) x z') -
          (freeMass l h x z - freeMass l h x z') := by
      rw [Matrix.add_apply, Matrix.add_apply]
      ring
    have h7 : Real.exp (-(Lc / 2)) ≤ Real.exp (Ch * b) * Real.exp (-(Lc / 4)) := by
      refine le_trans (Real.exp_le_exp.2 (show -(Lc / 2) ≤ -(Lc / 4) by linarith)) ?_
      exact le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg (by linarith) hb0))
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (h1.trans
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)) (h5.trans h6)).trans ?_)
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * Cf by linarith)
    linarith
  -- interpolation with the weight of order `2m`
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = M * Real.exp ((Ch + 1) * b) * Real.exp (-(Lc / 8)) * jumpW (ellOf d) m x z := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (by positivity) hw0
  have h8 : Real.exp (-(Lc / 4)) = Real.exp (-(Lc / 8)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    exact congrArg _ (by ring)
  have h9 : Real.exp (Ch * b) * Real.exp b = Real.exp ((Ch + 1) * b) := by
    rw [← Real.exp_add]
    exact congrArg _ (by ring)
  have hsq : ‖d.G x z - d.G x z'‖ ^ 2 ≤ T ^ 2 := by
    have h10 : 1 ≤ Real.exp ((Ch + 1) * b) := Real.one_le_exp (mul_nonneg (by linarith) hb0)
    have h11 : M * Real.exp ((Ch + 1) * b) ≤ (M * Real.exp ((Ch + 1) * b)) ^ 2 :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le hM1 h10) two_ne_zero
    rw [sq]
    refine (mul_le_mul hA hB (norm_nonneg _) (by positivity)).trans ?_
    calc (2 + 2 * Cf) * Real.exp (Ch * b) * Real.exp (-(Lc / 4)) *
          ((1 + 4 ^ m) * Real.exp b * jumpW (ellOf d) (2 * m) x z)
        = M * Real.exp ((Ch + 1) * b) *
            (Real.exp (-(Lc / 8)) * jumpW (ellOf d) m x z) ^ 2 := by
          rw [pairing_w_double, h8, hM, ← h9]
          ring
      _ ≤ (M * Real.exp ((Ch + 1) * b)) ^ 2 *
            (Real.exp (-(Lc / 8)) * jumpW (ellOf d) m x z) ^ 2 :=
          mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
      _ = T ^ 2 := by
          rw [hT]
          ring
  refine ((pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).1 hsq).trans ?_
  have h12 : M * Real.exp ((Ch + 1) * b) ≤ Real.exp ((M + Ch + 2) * b) := by
    refine (mul_le_mul_of_nonneg_right (pairing_absorb (by linarith) hb)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h13 : (M + Ch + 1) * b ≤ (M + Ch + 2) * b :=
      mul_le_mul_of_nonneg_right (by linarith) hb0
    exact Real.exp_le_exp.2 (le_trans (le_of_eq (by ring)) h13)
  have h14 : Real.exp (-(Lc / 8)) ≤ Real.exp (-(Lc / 16)) := Real.exp_le_exp.2 (by linarith)
  rw [hT, mul_right_comm (Real.exp ((M + Ch + 2) * b))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h12 h14 (Real.exp_pos _).le (Real.exp_pos _).le) hw0

/-! ### The paired insertions -/

/-- (35.10) [eq:I11] with the weights: the part of `∑_z|d_z|w_m(x, z)w_m(y, z)` near `x` keeps the
weight `w_m(x, y)`. -/
private lemma pairing_near_sum {l : ℕ} [NeZero l] {h ℓ s N : ℝ} (hh : 0 < h) (hℓ0 : 0 < ℓ)
    (hℓ : 1 ≤ h * ℓ) (hs : s ≤ 1) (m : ℕ) {e : Site l → ℝ} (x y : Site l)
    (hN : ∑ z with h * (torusDist x z : ℝ) ≤ s, |e z| ≤ N) :
    ∑ z, |e z| * (jumpW ℓ m x z * jumpW ℓ m y z) *
        (if h * (torusDist x z : ℝ) ≤ s then 1 else 0) ≤ 2 ^ m * jumpW ℓ m x y * N := by
  have hw : 0 ≤ 2 ^ m * jumpW ℓ m x y := mul_nonneg (by positivity) (pairing_w_pos hℓ0 m x y).le
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine le_trans (sum_le_sum (g := fun z => 2 ^ m * jumpW ℓ m x y * |e z|) fun z hz => ?_) ?_
  · have h1 : jumpW ℓ m y z ≤ 2 ^ m * jumpW ℓ m x y := by
      rw [pairing_w_comm ℓ m x y]
      exact pairing_w_shift hℓ0 m y (pairing_near hh hℓ hs (mem_filter.1 hz).2)
    rw [mul_comm (2 ^ m * jumpW ℓ m x y)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (mul_le_of_le_one_left (pairing_w_pos hℓ0 m y z).le
      (pairing_w_le_one hℓ0 m x z)).trans h1
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hN hw

/-- The kernel of `G diag(d − Pd) G` as a sum over the sites of `d` of two differences, §35.3
[sub:compress-4], before (35.12) [eq:I13]. -/
private lemma pairing_expand {l : ℕ} [NeZero l] (G : Matrix (Site l) (Site l) ℂ) (e Pe : Site l → ℝ)
    (π : Site l → Site l) (hPe : ∀ a, Pe a = ∑ z with π z = a, e z) (x y : Site l) :
    (G * (diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) * G) x y =
      ∑ z, ((e z : ℝ) : ℂ) * ((G x z - G x (π z)) * G z y + G x (π z) * (G z y - G (π z) y)) := by
  have h1 : ∑ a, G x a * ((Pe a : ℝ) : ℂ) * G a y =
      ∑ z, ((e z : ℝ) : ℂ) * (G x (π z) * G (π z) y) := by
    rw [← sum_fiberwise univ π fun z => ((e z : ℝ) : ℂ) * (G x (π z) * G (π z) y)]
    refine sum_congr rfl fun a _ => ?_
    rw [hPe a, Complex.ofReal_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.1 hz).2]
    ring
  have h2 : (G * (diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) * G) x y =
      ∑ a, (((e a : ℝ) : ℂ) * (G x a * G a y) - G x a * ((Pe a : ℝ) : ℂ) * G a y) := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Complex.ofReal_sub]
    ring
  rw [h2, sum_sub_distrib, h1, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

/-- (35.12) [eq:I13]: `‖G diag(U) G‖_(m) ≤ e^{−L/16 + C₀b}` for `U = d − Pd`, where the matrix
contains
`−diag(d)`. In the literal case both sides vanish. -/
theorem jump_quad (κ : ℝ) (m : ℕ) (hκ : 0 ≤ κ) (hm : 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h E r b Lc : ℝ) (Z₁ e Pe : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l),
    JumpIn κ (2 * m) u h E r b Z₁ (fun x => -e x) cg B d → 3 ≤ Lc → JumpMoved h Lc e Pe →
    (∀ x, ∑ z with (torusDist x z : ℝ) ≤ ellOf d, |e z| ≤ u ^ κ) →
      WBound (ellOf d) m (d.G * (diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) * d.G)
        (Real.exp (-(Lc / 16) + C₀ * b)) := by
  obtain ⟨Cs, hCs, HS⟩ := jump_shift κ m hκ
  obtain ⟨Cm, hCm, HM⟩ := moved_mass κ m hκ hm
  obtain ⟨Cn, hCn, HN⟩ := near_mass
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + 2 ^ m) * 2 ^ (m + 1) + (2 ^ m + 4 ^ m) * (6 * Cn) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ Cn := by linarith
    rw [hQ]
    positivity
  refine ⟨Cs + 1 + Cm + κ + Q, by linarith, ?_⟩
  intro l _ u h E r b Lc Z₁ e Pe nl cg B d HI hL hM hball x y
  have hh := HI.scale.mesh.1
  have hh1 := HI.scale.mesh.2
  obtain ⟨hu, hr, hb, hlu⟩ := HI.range
  have hb0 : 0 ≤ b := by linarith
  have hlen : 1 ≤ h * ellOf d := by
    rw [(jumpIn_basic HI).2.2.1]
    have h1 := Real.one_le_exp (show 0 ≤ r / 2 by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  have hℓ0 : 0 < ellOf d := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hc)
    linarith
  have hw : ∀ x z : Site l, 0 ≤ jumpW (ellOf d) m x z := fun x z => (pairing_w_pos hℓ0 m x z).le
  rcases hM.fine with hfine | hfine
  swap
  · have h0 : (fun x => ((e x - Pe x : ℝ) : ℂ)) = fun _ => 0 := by
      funext z
      rw [hfine, sub_self, Complex.ofReal_zero]
    rw [h0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (hw x y)
  obtain ⟨π, hπ, hPe⟩ := hM.map
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp (-(Lc / 16)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.exp (-(Lc / 2)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.exp_pos _
  have hs0 : 0 < s := hs ▸ Real.exp_pos _
  have hs1 : s ≤ 1 := hs ▸ Real.exp_le_one_iff.2 (by linarith)
  have hst : s ≤ t := by
    rw [hs, ht]
    exact Real.exp_le_exp.2 (by linarith)
  have hhs : h ≤ s := by
    rw [hs]
    exact hfine.trans (Real.exp_le_exp.2 (by linarith))
  -- one term of the sum, by (35.11) [eq:I12] in both variables
  have hterm : ∀ z, ‖((e z : ℝ) : ℂ) * ((d.G x z - d.G x (π z)) * d.G z y +
        d.G x (π z) * (d.G z y - d.G (π z) y))‖ ≤
      Real.exp ((Cs + 1) * b) * (|e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) *
        ((t + if h * (torusDist x z : ℝ) ≤ s then 1 else 0) +
          2 ^ m * (t + if h * (torusDist y z : ℝ) ≤ s then 1 else 0))) := by
    intro z
    by_cases hz : e z = 0
    · simp [hz]
    have hmove := hπ z hz
    have s1 := (HS l u h E r b Lc Z₁ _ nl cg B d HI hL x z (π z) hmove).1
    have s2 := (HS l u h E r b Lc Z₁ _ nl cg B d HI hL y z (π z) hmove).2
    rw [← ht, ← hs] at s1 s2
    have g1 : ‖d.G z y‖ ≤ Real.exp b * jumpW (ellOf d) m y z := by
      rw [pairing_w_comm (ellOf d) m y z]
      exact (HI.weight z y).trans
        (mul_le_mul_of_nonneg_left (pairing_w_double_le hℓ0 m z y) (Real.exp_pos _).le)
    have g2 : ‖d.G x (π z)‖ ≤ Real.exp b * (2 ^ m * jumpW (ellOf d) m x z) := by
      have hexp : 2 * Real.exp (-Lc) ≤ 1 := by
        have h1 : Real.exp (-Lc) ≤ 1 / 16 :=
          (Real.exp_le_exp.2 (by linarith)).trans pairing_exp_three
        linarith
      refine (HI.weight x (π z)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      exact (pairing_w_double_le hℓ0 m x (π z)).trans
        (pairing_w_shift hℓ0 m x (pairing_near hh hlen hexp hmove))
    have hexp2 : Real.exp ((Cs + 1) * b) = Real.exp (Cs * b) * Real.exp b := by
      rw [← Real.exp_add]
      exact congrArg _ (by ring)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp2]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
    rw [norm_mul, norm_mul]
    have p1 := mul_le_mul s1 g1 (norm_nonneg _) (le_trans (norm_nonneg _) s1)
    have p2 := mul_le_mul g2 s2 (norm_nonneg _) (le_trans (norm_nonneg _) g2)
    refine (mul_le_mul_of_nonneg_left (add_le_add p1 p2) (abs_nonneg _)).trans_eq ?_
    ring
  -- the far parts, by (35.9) [eq:I10] and the masses
  have hmass := (HM l u h (ellOf d) b Lc e Pe hu hb hlu hh hh1 hlen (by linarith) hM hball).1
  have hfar : ∑ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) ≤
      2 ^ (m + 1) * jumpW (ellOf d) m x y * Real.exp (Cm * b) := by
    have h1 : ∀ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) ≤
        2 ^ m * jumpW (ellOf d) m x y *
          (jumpW (ellOf d) m x z * |e z| + jumpW (ellOf d) m y z * |e z|) := fun z => by
      have h2 := jumpW_mul hℓ0 m x y z
      rw [pairing_w_comm (ellOf d) m z y] at h2
      refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq ?_
      ring
    refine (sum_le_sum fun z _ => h1 z).trans ?_
    rw [← mul_sum, sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hmass x) (hmass y))
      (mul_nonneg (by positivity) (hw x y))).trans_eq ?_
    rw [pow_succ]
    ring
  -- the near parts, by (35.10) [eq:I11]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 6 * Cn * Real.exp (κ * b) * s := ⟨_, rfl⟩
  have hnear : ∀ v : Site l, ∑ z with h * (torusDist v z : ℝ) ≤ s, |e z| ≤ N := by
    intro v
    have hD : LocalDiag h (u ^ κ) e := fun w n h1 h2 h3 => by
      simpa only [neg_sq] using HI.marked w n h1 h2 h3
    have hu0 : 0 ≤ u := by linarith
    have hSq := localSq_of_diag HI.scale.mesh HI.scale.side (Real.rpow_nonneg hu0 κ) hD
    refine (HN l h (3 * √(u ^ κ)) s e hh hh1 (by positivity) hs0.le hs1 hSq v).trans ?_
    have h1 : 1 ≤ u ^ κ := Real.one_le_rpow (by linarith) hκ
    have h2 : √(u ^ κ) ≤ u ^ κ :=
      Real.sqrt_le_iff.2 ⟨by linarith, le_self_pow₀ h1 two_ne_zero⟩
    have h3 := pairing_rpow_le (show 0 < u by linarith) hκ hlu
    have hCn0 : 0 ≤ Cn := by linarith
    rw [hN]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (show s + h ≤ 2 * s by linarith) hCn0)
      (mul_le_mul_of_nonneg_left (h2.trans h3) (show (0 : ℝ) ≤ 3 by norm_num))
      (by positivity) (mul_nonneg hCn0 (by linarith))).trans_eq ?_
    ring
  have hnx := pairing_near_sum hh hℓ0 hlen hs1 m x y (hnear x)
  have hny := pairing_near_sum hh hℓ0 hlen hs1 m y x (hnear y)
  rw [pairing_w_comm (ellOf d) m y x] at hny
  simp only [mul_comm (jumpW (ellOf d) m y _) (jumpW (ellOf d) m x _)] at hny
  -- the sum of the three parts
  have hsum : ∑ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) *
        ((t + if h * (torusDist x z : ℝ) ≤ s then 1 else 0) +
          2 ^ m * (t + if h * (torusDist y z : ℝ) ≤ s then 1 else 0)) ≤
      jumpW (ellOf d) m x y * (t * Real.exp ((Cm + κ) * b) * Q) := by
    have e1 : ∑ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) *
          ((t + if h * (torusDist x z : ℝ) ≤ s then 1 else 0) +
            2 ^ m * (t + if h * (torusDist y z : ℝ) ≤ s then 1 else 0)) =
        (1 + 2 ^ m) * t * (∑ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z)) +
          (∑ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) *
            (if h * (torusDist x z : ℝ) ≤ s then 1 else 0)) +
          2 ^ m * (∑ z, |e z| * (jumpW (ellOf d) m x z * jumpW (ellOf d) m y z) *
            (if h * (torusDist y z : ℝ) ≤ s then 1 else 0)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [e1]
    have h4 : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by
      rw [← mul_pow]
      norm_num
    have c1 : Real.exp (Cm * b) ≤ Real.exp ((Cm + κ) * b) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hb0)
    have c2 : Real.exp (κ * b) ≤ Real.exp ((Cm + κ) * b) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hb0)
    have c3 : N ≤ 6 * Cn * Real.exp ((Cm + κ) * b) * t := by
      have hCn0 : 0 ≤ Cn := by linarith
      rw [hN]
      exact mul_le_mul (mul_le_mul_of_nonneg_left c2 (by positivity)) hst hs0.le (by positivity)
    have d1 := mul_le_mul_of_nonneg_left (hfar.trans (mul_le_mul_of_nonneg_left c1
      (mul_nonneg (by positivity) (hw x y)))) (show 0 ≤ (1 + 2 ^ m) * t by positivity)
    have d2 := hnx.trans (mul_le_mul_of_nonneg_left c3 (mul_nonneg (by positivity) (hw x y)))
    have d3 := mul_le_mul_of_nonneg_left
      (hny.trans (mul_le_mul_of_nonneg_left c3 (mul_nonneg (by positivity) (hw x y))))
      (show (0 : ℝ) ≤ 2 ^ m by positivity)
    refine (add_le_add (add_le_add d1 d2) d3).trans_eq ?_
    rw [hQ, ← h4]
    ring
  rw [pairing_expand d.G e Pe π hPe x y]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => hterm z).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_
  have hexp : Real.exp (-(Lc / 16) + (Cs + 1 + Cm + κ + Q) * b) =
      t * (Real.exp ((Cs + 1) * b) * Real.exp ((Cm + κ) * b) * Real.exp (Q * b)) := by
    rw [ht, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact congrArg _ (by ring)
  rw [hexp]
  have hfin := pairing_absorb hQ0 hb
  have h0 : 0 ≤ t * (Real.exp ((Cs + 1) * b) * Real.exp ((Cm + κ) * b)) *
      jumpW (ellOf d) m x y := mul_nonneg (by positivity) (hw x y)
  calc Real.exp ((Cs + 1) * b) * (jumpW (ellOf d) m x y * (t * Real.exp ((Cm + κ) * b) * Q))
      = t * (Real.exp ((Cs + 1) * b) * Real.exp ((Cm + κ) * b)) * jumpW (ellOf d) m x y * Q := by
        ring
    _ ≤ t * (Real.exp ((Cs + 1) * b) * Real.exp ((Cm + κ) * b)) * jumpW (ellOf d) m x y *
          Real.exp (Q * b) := mul_le_mul_of_nonneg_left hfin h0
    _ = t * (Real.exp ((Cs + 1) * b) * Real.exp ((Cm + κ) * b) * Real.exp (Q * b)) *
          jumpW (ellOf d) m x y := by ring

end AndersonEdge
