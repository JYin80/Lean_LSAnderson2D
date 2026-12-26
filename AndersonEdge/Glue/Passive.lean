module

public import AndersonEdge.Glue.Patch

/-!
# The passive diagonal of the host at every width

§25.3 [sub:common-path-3], "additional widths", and §33.4 [sub:hybrid-4]: the primary bound of the
passive diagonals `N_{ω,xx}/(uc_x)` passes to the host at every width `ω ≥ 1`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-! ### The resolvent with a field in the upper half plane -/

/-- Ward's identity as an inequality: for Hermitian `H`, `β > 0` and `Im u > 0`,
`β Im u_x |G_xx|² ≤ Im G_xx` for `G = (H − β[u])⁻¹`. -/
private theorem passive_ward {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {u : Site l → ℂ} (hu : ∀ z, 0 < (u z).im)
    (x : Site l) :
    β * (u x).im * ‖Host.green H β u x x‖ ^ 2 ≤ (Host.green H β u x x).im := by
  have hdet : IsUnit (fieldPencil H 0 β u).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hH hβ hu)
  have hPG : fieldPencil H 0 β u * Host.green H β u = 1 := Matrix.mul_nonsing_inv _ hdet
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun z => Host.green H β u z x := ⟨_, rfl⟩
  have hPv : fieldPencil H 0 β u *ᵥ v = Pi.single x 1 := by
    funext z
    have h := congrFun (congrFun hPG z) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Pi.single_apply, hv]
    exact h
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have h1 : (star v ⬝ᵥ (fieldPencil H 0 β u *ᵥ v)).im = -(β * ∑ z, (u z).im * ‖v z‖ ^ 2) := by
    rw [root_pencil_eq, sub_mulVec, dotProduct_sub, Complex.sub_im, h0, zero_sub, dotProduct,
      Complex.im_sum, Finset.mul_sum, neg_inj]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.ofReal_zero, zero_add, mul_zero, Complex.im_ofReal_mul]
    ring
  rw [hPv, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_im,
    neg_inj] at h1
  have h2 : (u x).im * ‖v x‖ ^ 2 ≤ ∑ z, (u z).im * ‖v z‖ ^ 2 :=
    Finset.single_le_sum (f := fun z => (u z).im * ‖v z‖ ^ 2)
      (fun z _ => mul_nonneg (hu z).le (sq_nonneg _)) (Finset.mem_univ x)
  have h3 : v x = Host.green H β u x x := by rw [hv]
  rw [← h3, h1, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hβ.le

/-- At a field with `Im u_x = ωy`: `0 ≤ βy Im G_xx ≤ 1/ω`. -/
private theorem passive_diag_bound {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) {u : Site l → ℂ} (hu : ∀ z, 0 < (u z).im)
    (x : Site l) {y ω : ℝ} (hy : 0 < y) (hω : 0 < ω) (hux : (u x).im = ω * y) :
    0 ≤ β * y * (Host.green H β u x x).im ∧ β * y * (Host.green H β u x x).im ≤ 1 / ω := by
  have h := passive_ward hH hβ hu x
  rw [hux] at h
  generalize Host.green H β u x x = g at h ⊢
  have h2 : g.im ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have h3 : β * (ω * y) * g.im ^ 2 ≤ g.im :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h
  have h4 : 0 ≤ g.im := le_trans (by positivity) h3
  refine ⟨by positivity, ?_⟩
  rw [le_div_iff₀ hω]
  rcases h4.eq_or_lt with h5 | h5
  · rw [← h5]
    simp
  · exact le_of_mul_le_mul_right (by linear_combination h3) h5

/-! ### The passive matrices of a root state -/

/-- The imaginary part of the field `ν + i(ω − 1)y`, `y = Im ν`, is `ωy`. -/
private theorem passive_field_im (v : ℂ) (ω : ℝ) :
    (v + ((((ω - 1) * v.im : ℝ) : ℂ)) * Complex.I).im = ω * v.im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero]
  ring

/-- The difference of two fields `ν + i(ω − 1) Im ν` is at most `ω` times that of the fields. -/
private theorem passive_field_sub (a b : ℂ) {ω : ℝ} (hω : 1 ≤ ω) :
    ‖(a + ((((ω - 1) * a.im : ℝ) : ℂ)) * Complex.I) -
      (b + ((((ω - 1) * b.im : ℝ) : ℂ)) * Complex.I)‖ ≤ ω * ‖a - b‖ := by
  have h : (a + ((((ω - 1) * a.im : ℝ) : ℂ)) * Complex.I) -
      (b + ((((ω - 1) * b.im : ℝ) : ℂ)) * Complex.I) =
        (a - b) + ((((ω - 1) * (a - b).im : ℝ) : ℂ)) * Complex.I := by
    rw [Complex.sub_im]
    push_cast
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ ω - 1)]
  have h1 := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (a - b))
    (by linarith : (0 : ℝ) ≤ ω - 1)
  linear_combination h1

/-- The matrix `C = β diag(√y) G diag(√y)` of the response data of a field. -/
private theorem passive_resp_C {l : ℕ} [NeZero l] (K β : ℝ) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    (Host.resp K β H ν).C = (β : ℂ) •
      (diagonal (fun z => (Real.sqrt (ν z).im : ℂ)) * Host.green H β ν *
        diagonal (fun z => (Real.sqrt (ν z).im : ℂ))) := by
  ext a b
  simp only [RespData.C, Host.resp, RespData.y, of_apply, Matrix.smul_apply, mul_diagonal,
    diagonal_mul, smul_eq_mul]
  ring

/-- For a root state `C_ω = (C⁻¹ − i(ω − 1))⁻¹` is `β diag(√y) G_ω diag(√y)`, where `G_ω` is the
resolvent at the field `ν + i(ω − 1)y`. -/
private theorem passive_resolvent {l : ℕ} [NeZero l] {K β : ℝ} (hβ : 0 < β)
    {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H 0 β ν) {ω : ℝ} (hω : 1 ≤ ω) :
    passiveC (Host.resp K β H ν).C ω = (β : ℂ) •
      (diagonal (fun z => (Real.sqrt (ν z).im : ℂ)) *
        Host.green H β (fun z => ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I) *
        diagonal (fun z => (Real.sqrt (ν z).im : ℂ))) := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Site l) (Site l) ℂ,
      S = diagonal fun z => (Real.sqrt (ν z).im : ℂ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Site l) (Site l) ℂ,
      T = diagonal fun z => ((Real.sqrt (ν z).im : ℂ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨νω, hνω⟩ : ∃ νω : Site l → ℂ,
      νω = fun z => ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I := ⟨_, rfl⟩
  rw [← hS, ← hνω]
  have hr : ∀ z, (Real.sqrt (ν z).im : ℂ) ≠ 0 := fun z => by
    exact_mod_cast (Real.sqrt_pos.2 (hν.2.2 z)).ne'
  have hST : S * T = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun z => mul_inv_cancel₀ (hr z))
  have hTS : T * S = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun z => inv_mul_cancel₀ (hr z))
  have hSS : S * S = diagonal fun z => ((ν z).im : ℂ) := by
    rw [hS, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun z => ?_)
    exact_mod_cast Real.mul_self_sqrt (hν.2.2 z).le
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hdetω : IsUnit (fieldPencil H 0 β νω).det := by
    refine isUnit_iff_ne_zero.2 (root_det_ne_zero hH.1 hβ fun z => ?_)
    rw [hνω, passive_field_im]
    exact mul_pos (by linarith) (hν.2.2 z)
  have hPG : fieldPencil H 0 β ν * Host.green H β ν = 1 := Matrix.mul_nonsing_inv _ hν.1
  have hGP : Host.green H β ν * fieldPencil H 0 β ν = 1 := Matrix.nonsing_inv_mul _ hν.1
  have hQG : fieldPencil H 0 β νω * Host.green H β νω = 1 := Matrix.mul_nonsing_inv _ hdetω
  have hQP : fieldPencil H 0 β νω = fieldPencil H 0 β ν -
      ((β : ℂ) * (Complex.I * ((ω - 1 : ℝ) : ℂ))) • (S * S) := by
    rw [hSS, hνω]
    ext a b
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hCinv : ((Host.resp K β H ν).C)⁻¹ =
      (β : ℂ)⁻¹ • (T * fieldPencil H 0 β ν * T) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [passive_resp_C, ← hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ0,
      one_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S T, hST, Matrix.one_mul, ← Matrix.mul_assoc (Host.green H β ν), hGP,
      Matrix.one_mul, hST]
  have hTSST : T * (S * S) * T = 1 := by
    simp only [Matrix.mul_assoc]
    rw [hST, Matrix.mul_one, hTS]
  have hsub : ((Host.resp K β H ν).C)⁻¹ -
      (Complex.I * ((ω - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        (β : ℂ)⁻¹ • (T * fieldPencil H 0 β νω * T) := by
    rw [hCinv, hQP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hTSST,
      smul_sub, smul_smul, inv_mul_cancel_left₀ hβ0]
  unfold passiveC
  rw [hsub]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T S, hTS, Matrix.one_mul,
    ← Matrix.mul_assoc (fieldPencil H 0 β νω), hQG, Matrix.one_mul, hTS]

/-- The passive diagonal through the resolvent with the absorption `ωβy`: for a root state the
kernel `(C⁻¹ − i(ω − 1))⁻¹` is `β√y_x G_ω(x, z)√y_z` with the field `ν + i(ω − 1)y`. -/
theorem passive_green {l : ℕ} [NeZero l] {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H 0 β ν) {ω : ℝ} (hω : 1 ≤ ω) (x : Site l) :
    (passiveN (Host.resp K β H ν).C ω x x).re = β * (ν x).im *
      (Host.green H β (fun z => ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I) x x).im := by
  have hN : (passiveN (Host.resp K β H ν).C ω x x).re =
      (passiveC (Host.resp K β H ν).C ω x x).im := by
    rw [passiveN, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      Complex.star_def, Complex.sub_conj]
    have h : ∀ t : ℝ, (2 * Complex.I)⁻¹ * (((2 * t : ℝ) : ℂ) * Complex.I) = (t : ℂ) := fun t => by
      push_cast
      field_simp
    rw [h, Complex.ofReal_re]
  rw [hN, passive_resolvent hβ hH hν hω, Matrix.smul_apply, mul_diagonal, diagonal_mul,
    smul_eq_mul]
  generalize Host.green H β (fun z => ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I) x x = g
  have hs : (Real.sqrt (ν x).im : ℂ) * (Real.sqrt (ν x).im : ℂ) = ((ν x).im : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hν.2.2 x).le
  have h : (β : ℂ) * ((Real.sqrt (ν x).im : ℂ) * g * (Real.sqrt (ν x).im : ℂ)) =
      ((β * (ν x).im : ℝ) : ℂ) * g := by
    rw [Complex.ofReal_mul]
    linear_combination ((β : ℂ) * g) * hs
  rw [h, Complex.im_ofReal_mul]

/-- Widths above `1/(Kc_x)`: the passive diagonal is at most `1/ω`. -/
theorem passive_large {l : ℕ} [NeZero l] {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H 0 β ν) {ω : ℝ} (hω : 1 ≤ ω) (x : Site l) :
    0 ≤ (passiveN (Host.resp K β H ν).C ω x x).re ∧
      (passiveN (Host.resp K β H ν).C ω x x).re ≤ 1 / ω := by
  rw [passive_green hK hβ hH hν hω x]
  refine passive_diag_bound hH.1 hβ (fun z => ?_) x (hν.2.2 x) (by linarith)
    (passive_field_im _ _)
  rw [passive_field_im]
  exact mul_pos (by linarith) (hν.2.2 z)

/-! ### The comparison of host and primary squares -/

/-- The torus distance is symmetric. -/
private theorem passive_dist_comm {l : ℕ} (x z : Site l) :
    Anderson2D.torusDist x z = Anderson2D.torusDist z x := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, min_comm]

/-- The torus distance from a site to itself vanishes. -/
private theorem passive_dist_self {l : ℕ} (x : Site l) : Anderson2D.torusDist x x = 0 := by
  simp [Anderson2D.torusDist, Anderson2D.cyclicDist]

/-- The size `Z = M₁^{100}` of §25.3 [sub:common-path-3] is at least `u`, and a tile has side at
least `Z^{50}`. -/
private theorem passive_size {u B : ℝ} (hu : 1 ≤ u) (hB : 0 ≤ B) {L k : ℕ}
    (hk : k = glueCount u B L) (hk4 : 4 ≤ k) :
    u ≤ glueM u B ^ 100 ∧ (glueM u B ^ 100) ^ 50 ≤ (Host.tileLen L k : ℝ) ∧ k ≤ L := by
  have hM : u ≤ glueM u B :=
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ glueM u B := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hM1 : 1 ≤ glueM u B := hu.trans hM
  have hN₀ : 1 ≤ Host.tileTarget (glueM u B) 5003 :=
    Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨h1, -, h3, -⟩ := Host.tileLen_bounds hN₀ hk hk4
  refine ⟨hM.trans (le_self_pow₀ hM1 (by norm_num)), ?_, h3⟩
  have h2 : glueM u B ^ (5003 : ℝ) = glueM u B ^ (5003 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  calc (glueM u B ^ 100) ^ 50 = glueM u B ^ (5000 : ℕ) := by rw [← pow_mul]
    _ ≤ glueM u B ^ (5003 : ℕ) := pow_le_pow_right₀ hM1 (by norm_num)
    _ = glueM u B ^ (5003 : ℝ) := h2.symm
    _ ≤ (Host.tileTarget (glueM u B) 5003 : ℝ) := Nat.le_ceil _
    _ ≤ (Host.tileLen L k : ℝ) := by exact_mod_cast h1

/-- The sum of the errors of the comparison is below `e^{−Z⁴}`. -/
private theorem passive_error {Z : ℝ} (hZ : 10000 ≤ Z) :
    3278 * Z ^ 19 * Real.exp (-Z ^ 5) ≤ Real.exp (-Z ^ 4) := by
  have hZ0 : 0 < Z := by linarith
  have h1 : 3278 * Z ^ 19 ≤ Real.exp (20 * Z) :=
    calc 3278 * Z ^ 19 ≤ Z * Z ^ 19 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Z ^ 20 := by ring
      _ ≤ Real.exp Z ^ 20 :=
          pow_le_pow_left₀ hZ0.le (by linarith [Real.add_one_le_exp Z]) 20
      _ = Real.exp (20 * Z) := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have h2 : 20 * Z ≤ Z ^ 5 - Z ^ 4 := by
    have h3 : Z ≤ Z ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h4 := mul_le_mul h3 (show (20 : ℝ) ≤ Z - 1 by linarith) (by norm_num) (by positivity)
    linear_combination h4
  calc 3278 * Z ^ 19 * Real.exp (-Z ^ 5) ≤ Real.exp (20 * Z) * Real.exp (-Z ^ 5) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (20 * Z + -Z ^ 5) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-Z ^ 4) := Real.exp_le_exp.2 (by linarith)

/-- The comparison of the passive diagonals of two matrices that agree on a chart, for the widths
`1 ≤ ω ≤ Z²`: the potentials differ by `O(ωβ‖δν‖)` between inverses of norm `O(1/(ωβ))`, §25.3
[sub:common-path-3]. -/
theorem passive_compare (B : ℝ) (hB : 0 < B) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (L k np : ℕ) [NeZero L] [NeZero np], k = glueCount u B L → 4 ≤ k →
    np = 6 * Host.tileLen L k → ∀ (K β : ℝ) (w : ℂ) (𝔟 : ℝ) (c : PrimCst) (Mo : ℕ) (am ap : ℝ)
      (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ) (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
      (H : Matrix (Site L) (Site L) ℂ) (Hp : Tl k → Matrix (Site np) (Site np) ℂ)
      (νp : Tl k → Site np → ℂ) (ν : Site L → ℂ), 𝔟 ^ (-c.ϑ) ≤ 1 / 16 →
    HostIn L k np (glueM u B ^ 100) K β w 𝔟 c Mo am ap S₀ H Hp νp →
    HostRoot L k np (glueM u B ^ 100) β w (1 / 4) H νp ν →
    ∀ (a : Tl k) (x : Site L), InTile L k a x → ∀ ω : ℝ, 1 ≤ ω → ω ≤ (glueM u B ^ 100) ^ 2 →
      |(passiveN (Host.resp K β H ν).C ω x x).re -
          (passiveN (Host.resp K β (Hp a) (νp a)).C ω (Host.primEmb L k np (ix a) x)
            (Host.primEmb L k np (ix a) x)).re| ≤ Real.exp (-(glueM u B ^ 100) ^ 4) := by
  refine ⟨10000, by norm_num, fun u hu L k np _ _ hk hk4 hnp K β w 𝔟 c Mo am ap ι kk S₀ H Hp
    νp ν h𝔟 hin hroot a x hx ω hω hωZ => ?_⟩
  obtain ⟨hZu, hN, hkL⟩ := passive_size (by linarith : (1 : ℝ) ≤ u) hB.le hk hk4
  generalize glueM u B ^ 100 = Z at hZu hN hin hroot hωZ ⊢
  have hZ : 10000 ≤ Z := hu.trans hZu
  have hZ0 : 0 < Z := by linarith
  have hβ : 0 < β := hin.scale.1
  have hK : 0 < K := by
    have h := hin.scale.2.2.1
    rw [le_div_iff₀ hβ] at h
    linarith
  have hω0 : 0 < ω := by linarith
  -- the fields of the host and of the primary square
  have hy : ∀ z, 3 / 4 ≤ (ν z).im := fun z => by
    have h := (Complex.abs_im_le_norm _).trans (hroot.near z)
    rw [Complex.sub_im, hin.center, abs_le] at h
    linarith [h.1]
  have hy' : ∀ z, 15 / 16 ≤ (νp a z).im := fun z => by
    have h := (Complex.abs_im_le_norm _).trans (((hin.prim a).near z).trans h𝔟)
    rw [Complex.sub_im, hin.center, abs_le] at h
    linarith [h.1]
  have him₁ : ∀ z, (ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I).im = ω * (ν z).im :=
    fun z => passive_field_im _ _
  have him₂ : ∀ z, (νp a z + ((((ω - 1) * (νp a z).im : ℝ) : ℂ)) * Complex.I).im =
      ω * (νp a z).im := fun z => passive_field_im _ _
  have hhalf₁ : ∀ z, 1 / 2 ≤ (ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I).im := by
    intro z
    rw [him₁]
    have h := mul_le_mul hω (hy z) (by norm_num) hω0.le
    linarith
  have hhalf₂ : ∀ z, 1 / 2 ≤ (νp a z + ((((ω - 1) * (νp a z).im : ℝ) : ℂ)) * Complex.I).im := by
    intro z
    rw [him₂]
    have h := mul_le_mul hω (hy' z) (by norm_num) hω0.le
    linarith
  -- the region of the chart pair
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = Host.tileLen L k := ⟨_, rfl⟩
  rw [← hNdef] at hN
  obtain ⟨U, hU⟩ : ∃ U : Set (Site L), U = {z | Host.NearTile L k (ix a) (N / 3) z} :=
    ⟨_, rfl⟩
  have hwin : ∀ z ∈ U, Host.inWindow L k (ix a) z := by
    intro z hz
    rw [hU] at hz
    exact Host.window_depth hk4 (ρ := 0) hz (by omega) z (passive_dist_self z).le
  have hnear : ∀ z, Anderson2D.torusDist x z ≤ N / 3 → z ∈ U := by
    intro z hz
    rw [hU]
    exact ⟨x, hx.1, hx.2, by rwa [passive_dist_comm]⟩
  have hclose : ∀ z ∈ U,
      ‖ν z - νp a (Host.primEmb L k np (ix a) z)‖ ≤ Real.exp (-Z ^ 5) := by
    intro z hz
    rw [hU, hNdef] at hz
    exact hroot.close a z hz
  have hC : Host.ChartPair U id (Host.primEmb L k np (ix a)) H (Hp a) :=
    { inj₁ := Set.injOn_id U
      inj₂ := (Host.primEmb_injOn hk4 hkL hnp (ix a)).mono
        (show U ⊆ {z | Host.inWindow L k (ix a) z} from hwin)
      ball₁ := fun y ρ _ => ⟨fun y' _ => by simp only [id], fun v hv => ⟨v, hv, by simp only [id]⟩⟩
      ball₂ := fun y ρ h =>
        Host.primEmb_ball hk4 hkL hnp (ix a) y ρ fun y' h' => hwin y' (h y' h')
      agree := fun y h y' h' => (hin.agree a y y' (hwin y h) (hwin y' h')).symm }
  have hdiff : ∀ z ∈ U,
      ‖(ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I) -
        (νp a (Host.primEmb L k np (ix a) z) +
          ((((ω - 1) * (νp a (Host.primEmb L k np (ix a) z)).im : ℝ) : ℂ)) * Complex.I)‖ ≤
        Z ^ 2 * Real.exp (-Z ^ 5) := fun z hz =>
    (passive_field_sub _ _ hω).trans
      (mul_le_mul hωZ (hclose z hz) (norm_nonneg _) (by positivity))
  have hsmall : Z ^ 2 * Real.exp (-Z ^ 5) ≤ 1 := by
    have h1 : Z ^ 2 ≤ Real.exp (Z ^ 5) := by
      have h2 : Z ^ 2 ≤ Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith [Real.add_one_le_exp (Z ^ 5)]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1
  have hxU : x ∈ U := hnear x (by rw [passive_dist_self]; exact Nat.zero_le _)
  -- the comparison of the two resolvents at the site
  have hG := Host.green_compare (Z := Z) hin.host.1 (hin.prim a).root.1 (by linarith)
    hin.host.2.1 hin.host.2.2 (hin.range a).1 (hin.range a).2 hβ hin.scale.2.1 hhalf₁ hhalf₂ hC
    (x := x) (r := N / 3) hnear (η := Z ^ 2 * Real.exp (-Z ^ 5))
    (fun z hz => hdiff z (hnear z hz)) (fun z hz => (hdiff z hz).trans hsmall) (z := x) hxU
  simp only [id] at hG
  have hdecay : Real.exp (-(Z ^ 8)⁻¹ * ((N / 3 : ℕ) : ℝ) / 2) ≤ Real.exp (-Z ^ 5) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show N ≤ 3 * (N / 3) + 2 by omega)
    have h2 : 2 * Z ^ 13 ≤ ((N / 3 : ℕ) : ℝ) := by
      have h3 : 10000 * Z ^ 13 ≤ Z ^ 50 :=
        calc 10000 * Z ^ 13 ≤ Z * Z ^ 13 := mul_le_mul_of_nonneg_right hZ (by positivity)
          _ = Z ^ 14 := by ring
          _ ≤ Z ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 : (1 : ℝ) ≤ Z ^ 13 := one_le_pow₀ (by linarith)
      linarith
    have h5 : Z ^ 5 * 2 ≤ (Z ^ 8)⁻¹ * ((N / 3 : ℕ) : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      calc Z ^ 5 * 2 * Z ^ 8 = 2 * Z ^ 13 := by ring
        _ ≤ _ := h2
    linear_combination h5 / 2
  have hG' : ‖Host.green H β (fun z => ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I) x x -
      Host.green (Hp a) β (fun z => νp a z + ((((ω - 1) * (νp a z).im : ℝ) : ℂ)) * Complex.I)
        (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) x)‖ ≤
        2457 * Z ^ 19 * Real.exp (-Z ^ 5) := by
    refine hG.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hdecay (show (0 : ℝ) ≤ 2200 * Z ^ 19 by positivity)
    have h2 : 257 * Z ^ 17 * (Z ^ 2 * Real.exp (-Z ^ 5)) =
        257 * Z ^ 19 * Real.exp (-Z ^ 5) := by ring
    rw [h2]
    linear_combination h1
  -- the two passive diagonals
  rw [passive_green hK hβ hin.host.1 hroot.root hω x,
    passive_green hK hβ (hin.prim a).root.1 (hin.prim a).root.2 hω
      (Host.primEmb L k np (ix a) x)]
  have hb := passive_diag_bound (hin.prim a).root.1.1 hβ
    (u := fun z => νp a z + ((((ω - 1) * (νp a z).im : ℝ) : ℂ)) * Complex.I)
    (fun z => lt_of_lt_of_le (by norm_num) (hhalf₂ z)) (Host.primEmb L k np (ix a) x)
    (y := (νp a (Host.primEmb L k np (ix a) x)).im) (ω := ω)
    (lt_of_lt_of_le (by norm_num) (hy' _)) hω0 (him₂ _)
  generalize Host.green H β (fun z => ν z + ((((ω - 1) * (ν z).im : ℝ) : ℂ)) * Complex.I) x x = g
    at hG' ⊢
  generalize Host.green (Hp a) β
    (fun z => νp a z + ((((ω - 1) * (νp a z).im : ℝ) : ℂ)) * Complex.I)
    (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) x) = g' at hG' hb ⊢
  have hyx := hy x
  have hyx' := hy' (Host.primEmb L k np (ix a) x)
  have hcx := hclose x hxU
  -- the coupling is bounded through the passive diagonal at width one
  have hβy : β * (ν x).im ≤ 4 / 3 := by
    have h := passive_ward hin.host.1.1 hβ (u := ν) (fun z => by linarith [hy z]) x
    have h2 : Host.green H β ν x x = ν x := (hroot.root.2.1 x).symm
    rw [h2] at h
    have h3 : (ν x).im ^ 2 ≤ ‖ν x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have h4 : β * (ν x).im * (ν x).im ^ 2 ≤ (ν x).im :=
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hβ.le (by linarith))).trans h
    have h5 : β * (ν x).im * (ν x).im ≤ 1 :=
      le_of_mul_le_mul_right (by linear_combination h4) (show 0 < (ν x).im by linarith)
    have h6 := mul_le_mul_of_nonneg_left hyx (mul_nonneg hβ.le (by linarith : 0 ≤ (ν x).im))
    linarith
  have hδy : |(ν x).im - (νp a (Host.primEmb L k np (ix a) x)).im| ≤ Real.exp (-Z ^ 5) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hcx
  have hgg : |g.im - g'.im| ≤ 2457 * Z ^ 19 * Real.exp (-Z ^ 5) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hG'
  generalize (ν x).im = y at hyx hβy hδy ⊢
  generalize (νp a (Host.primEmb L k np (ix a) x)).im = y' at hyx' hb hδy ⊢
  have hy'0 : 0 < y' := by linarith
  have hg'0 : 0 ≤ β * g'.im := by
    refine nonneg_of_mul_nonneg_left ?_ hy'0
    linear_combination hb.1
  have hg'1 : β * g'.im ≤ 16 / 15 := by
    have h1 : β * y' * g'.im ≤ 1 := hb.2.trans (by rw [div_le_one hω0]; exact hω)
    have h2 := mul_le_mul_of_nonneg_right hyx' hg'0
    have h3 : y' * (β * g'.im) = β * y' * g'.im := by ring
    linarith
  have hsplit : β * y * g.im - β * y' * g'.im =
      β * y * (g.im - g'.im) + (y - y') * (β * g'.im) := by ring
  have hβy0 : 0 ≤ β * y := mul_nonneg hβ.le (by linarith)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (β * y), abs_mul (y - y'), abs_of_nonneg hβy0, abs_of_nonneg hg'0]
  have h1 := mul_le_mul hβy hgg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have h2 := mul_le_mul hδy hg'1 hg'0 (Real.exp_pos (-Z ^ 5)).le
  have h3 : Real.exp (-Z ^ 5) ≤ Z ^ 19 * Real.exp (-Z ^ 5) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith))
  have h4 := passive_error hZ
  have h5 := Real.exp_pos (-Z ^ 5)
  linarith

/-! ### The passive diagonal of the host -/

/-- The mass of the response data times `K` is `β(Im ν_x)²`. -/
private theorem passive_mass {l : ℕ} [NeZero l] {K β : ℝ} (hK : K ≠ 0)
    (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ) (x : Site l) :
    (Host.resp K β H ν).m * (Host.resp K β H ν).mass x = β * (ν x).im ^ 2 := by
  simp only [Host.resp, RespData.mass, RespData.h, RespData.y]
  field_simp

/-- The field error `𝔟^{−ϑ}` of the primary squares is at most `1/16` for large `u`. -/
private theorem passive_base {ϑ u : ℝ} (hϑ : 0 < ϑ) (hu : (16 : ℝ) ^ (10000 / ϑ) ≤ u) :
    glueBase u ^ (-ϑ) ≤ 1 / 16 := by
  have h16 : (0 : ℝ) < 16 ^ (10000 / ϑ) := Real.rpow_pos_of_pos (by norm_num) _
  have hu0 : 0 < u := h16.trans_le hu
  unfold glueBase
  rw [← Real.rpow_mul hu0.le]
  have he : (1 / 10000 : ℝ) * -ϑ = -(ϑ / 10000) := by ring
  rw [he]
  refine (Real.rpow_le_rpow_of_nonpos h16 hu (neg_nonpos.2 (by positivity))).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num)]
  have h1 : 10000 / ϑ * -(ϑ / 10000) = -1 := by field_simp
  rw [h1, Real.rpow_neg_one]
  norm_num

/-- The passive diagonal of the host at every width `ω ≥ 1` with the constant `C_P + 1`, the input
of §33.4 [sub:hybrid-4] and §33.5 [sub:hybrid-5]. -/
theorem passive_host (B : ℝ) (hB : 0 < B) (c : PrimCst) (hc : c.Ok) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (L k np : ℕ) [NeZero L] [NeZero np], k = glueCount u B L → 4 ≤ k →
    np = 6 * Host.tileLen L k → ∀ (K β : ℝ) (w : ℂ) (Mo : ℕ) (am ap : ℝ) (ι : Tl k → Type)
      (kk : ∀ a, ι a → ℕ) (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
      (H : Matrix (Site L) (Site L) ℂ) (Hp : Tl k → Matrix (Site np) (Site np) ℂ)
      (νp : Tl k → Site np → ℂ) (ν : Site L → ℂ),
    1 ≤ K → HostIn L k np (glueM u B ^ 100) K β w (glueBase u) c Mo am ap S₀ H Hp νp →
    HostRoot L k np (glueM u B ^ 100) β w (1 / 4) H νp ν →
      PassiveDiagLine (Host.resp K β H ν) (c.CP + 1) := by
  obtain ⟨u₁, hu₁, hcmp⟩ := passive_compare B hB
  refine ⟨max (max u₁ 10000) (max (6 * c.CP) ((16 : ℝ) ^ (10000 / c.ϑ))),
    hu₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun u hu L k np _ _ hk hk4 hnp K β w Mo am ap ι kk S₀ H Hp νp ν hK1 hin hroot ω hω x => ?_⟩
  have h1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have h2 : 10000 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have h3 : 6 * c.CP ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have h4 : (16 : ℝ) ^ (10000 / c.ϑ) ≤ u :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have h𝔟 : glueBase u ^ (-c.ϑ) ≤ 1 / 16 := passive_base hc.last.1 h4
  have hβ : 0 < β := hin.scale.1
  have hK : 0 < K := by linarith
  have hω0 : 0 < ω := by linarith
  have hZu := (passive_size (by linarith : (1 : ℝ) ≤ u) hB.le hk hk4).1
  -- the lower bound of the mass
  have hy : 3 / 4 ≤ (ν x).im := by
    have h := (Complex.abs_im_le_norm _).trans (hroot.near x)
    rw [Complex.sub_im, hin.center, abs_le] at h
    linarith [h.1]
  have hmass : 9 / 16 / glueM u B ^ 100 ≤ β * (ν x).im ^ 2 := by
    have h5 : 1 / glueM u B ^ 100 ≤ β := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hβ hin.scale.2.1
    have h6 : 9 / 16 ≤ (ν x).im ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hy 2
      linarith
    calc 9 / 16 / glueM u B ^ 100 = 1 / glueM u B ^ 100 * (9 / 16) := by ring
      _ ≤ β * (ν x).im ^ 2 := mul_le_mul h5 h6 (by norm_num) hβ.le
  have hm0 : 0 < β * (ν x).im ^ 2 := mul_pos hβ (pow_pos (by linarith) 2)
  rw [passive_mass hK.ne', div_le_iff₀ hm0]
  have hCP : 0 < c.CP := hc.first.2.1
  rcases le_or_gt ω ((glueM u B ^ 100) ^ 2) with hle | hgt
  · -- widths up to `Z²`: the comparison with the primary square of the tile of `x`
    obtain ⟨a, ha⟩ : ∃ a : Tl k, InTile L k a x :=
      ⟨(⟨_, (Host.tileOf_spec (by omega) x.1).1⟩, ⟨_, (Host.tileOf_spec (by omega) x.2).1⟩),
        rfl, rfl⟩
    have hc1 := hcmp u h1 L k np hk hk4 hnp K β w (glueBase u) c Mo am ap ι kk S₀ H Hp νp ν h𝔟
      hin hroot a x ha ω hω hle
    have hp := (hin.prim a).passive ω hω (Host.primEmb L k np (ix a) x)
    have hy' : 15 / 16 ≤ (νp a (Host.primEmb L k np (ix a) x)).im := by
      have h := (Complex.abs_im_le_norm _).trans
        (((hin.prim a).near (Host.primEmb L k np (ix a) x)).trans h𝔟)
      rw [Complex.sub_im, hin.center, abs_le] at h
      linarith [h.1]
    rw [passive_mass hK.ne', div_le_iff₀ (mul_pos hβ (pow_pos (by linarith) 2))] at hp
    have hcx := hroot.close a x ⟨x, ha.1, ha.2, by rw [passive_dist_self]; exact Nat.zero_le _⟩
    generalize glueM u B ^ 100 = Z at hZu hmass hc1 hcx
    have hZ : 10000 ≤ Z := h2.trans hZu
    have hZ0 : 0 < Z := by linarith
    have hδy : (νp a (Host.primEmb L k np (ix a) x)).im ≤ (ν x).im + Real.exp (-Z ^ 5) := by
      have h := (Complex.abs_im_le_norm _).trans hcx
      rw [Complex.sub_im, abs_le] at h
      linarith [h.1]
    have hδZ : Real.exp (-Z ^ 5) ≤ 1 / Z := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ hZ0 ?_
      have h : Z ≤ Z ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [Real.add_one_le_exp (Z ^ 5)]
    have hδ1 : Real.exp (-Z ^ 5) ≤ 1 / 10000 :=
      hδZ.trans (one_div_le_one_div_of_le (by norm_num) hZ)
    have hCPδ : 6 * c.CP * Real.exp (-Z ^ 5) ≤ 1 := by
      have h := mul_le_mul (h3.trans hZu) hδZ (Real.exp_pos _).le hZ0.le
      rwa [mul_one_div_cancel hZ0.ne'] at h
    have hε : Real.exp (-Z ^ 4) ≤ 9 / 32 / Z := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos (by norm_num) hZ0), inv_div]
      have h3Z : (32 / 9 : ℝ) ≤ Z ^ 3 := by
        have h : Z ≤ Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      have h : Z / (9 / 32) ≤ Z ^ 4 := by
        have h' := mul_le_mul_of_nonneg_left h3Z hZ0.le
        have e : Z * Z ^ 3 = Z ^ 4 := by ring
        linarith
      linarith [Real.add_one_le_exp (Z ^ 4)]
    have hsq : (νp a (Host.primEmb L k np (ix a) x)).im ^ 2 ≤
        (ν x).im ^ 2 * (1 + 3 * Real.exp (-Z ^ 5)) := by
      refine (pow_le_pow_left₀ (by linarith) hδy 2).trans ?_
      have hδ0 := (Real.exp_pos (-Z ^ 5)).le
      generalize Real.exp (-Z ^ 5) = δ at hδ0 hδ1 ⊢
      generalize (ν x).im = y at hy ⊢
      have h5 : 2 * y + δ ≤ 3 * y ^ 2 := by
        have h6 := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h5 hδ0
      linear_combination h7
    have hN' := hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hβ.le) hCP.le)
    have h5 := (abs_le.1 hc1).2
    have h6 : 3 * c.CP * Real.exp (-Z ^ 5) * (β * (ν x).im ^ 2) ≤
        1 / 2 * (β * (ν x).im ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hm0.le
    have h7 : 9 / 32 / Z = 1 / 2 * (9 / 16 / Z) := by ring
    linarith
  · -- widths above `Z²`
    have h5 := (passive_large hK hβ hin.host.1 hroot.root hω x).2
    refine h5.trans ?_
    generalize glueM u B ^ 100 = Z at hZu hmass hgt
    have hZ : 10000 ≤ Z := h2.trans hZu
    have hZ0 : 0 < Z := by linarith
    have h6 : 1 / ω ≤ 9 / 16 / Z := by
      refine (one_div_le_one_div_of_le (pow_pos hZ0 2) hgt.le).trans ?_
      rw [div_le_div_iff₀ (pow_pos hZ0 2) hZ0]
      have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Z by linarith) hZ0.le
      have e : Z * Z = Z ^ 2 := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ c.CP + 1 by linarith) hm0.le
    linarith

end AndersonEdge
