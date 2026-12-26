module

public import AndersonEdge.Jump.Weight
public import AndersonEdge.Restart.Root
public import Anderson2D.Flow.BaseContinuation

/-!
# The root after the change

§35.3 [sub:compress-4], the fixed point: from the frozen inverse of (35.13) [eq:I14] to the positive
root of `H + diag(U)` at the same variance, with (35.5) [eq:I5] and (35.14) [eq:I15].
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- Two states of §35 [sec:compress] with the same size and variance: the first has the weighted
bound (35.7) [eq:I8] of order `m` with the logarithm `b`, and the fields and the kernels differ by
at most `ε`, the kernels in the norm of order `m`, (35.5) [eq:I5] and (35.14) [eq:I15]. -/
structure JumpPair (m : ℕ) (b ε : ℝ) (d d' : RespData l) : Prop where
  /-- The same size. -/
  size_eq : d'.m = d.m
  /-- The same variance. -/
  var_eq : d'.β = d.β
  /-- `b ≥ 1` and `ε ≥ 0`. -/
  range : 1 ≤ b ∧ 0 ≤ ε
  /-- `1 ≤ 𝔪 ≤ e^b`. -/
  size : 1 ≤ d.m ∧ Real.log d.m ≤ b
  /-- `β > 0` and `ℓ ≥ 1`. -/
  var : 0 < d.β ∧ 1 ≤ ellOf d
  /-- `y ≥ e^{−b}`. -/
  low : ∀ x, Real.exp (-b) ≤ d.y x
  /-- The fields are the diagonals of the kernels. -/
  diag : ∀ x, d.ν x = d.G x x ∧ d'.ν x = d'.G x x
  /-- The weighted bound of the first kernel. -/
  weight : WBound (ellOf d) m d.G (Real.exp b)
  /-- (35.5) [eq:I5]. -/
  near : WBound (ellOf d) m (d'.G - d.G) ε

/-! ### The weight, the size and the sums -/

omit [NeZero l] in
private theorem jroot_w {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) :
    0 < jumpW ℓ m x y ∧ jumpW ℓ m x y ≤ 1 := by
  have h : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
  unfold jumpW
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩

omit [NeZero l] in
private theorem jroot_w_self (ℓ : ℝ) (m : ℕ) (x : Site l) : jumpW ℓ m x x = 1 := by
  have h : torusDist x x = 0 := by simp [torusDist, cyclicDist]
  unfold jumpW
  rw [h, Nat.cast_zero, zero_div, add_zero, one_pow, inv_one]

omit [NeZero l] in
private theorem jroot_w_comm (ℓ : ℝ) (m : ℕ) (x y : Site l) : jumpW ℓ m x y = jumpW ℓ m y x := by
  have h : torusDist x y = torusDist y x := by
    unfold torusDist cyclicDist
    rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]
  unfold jumpW
  rw [h]

/-- A constant `K ≥ 1` and a power of `e^b` in one exponential. -/
private theorem jroot_absorb {K b : ℝ} (hK : 1 ≤ K) (hb : 1 ≤ b) (i : ℕ) :
    K * Real.exp b ^ i ≤ Real.exp ((i + Real.log K) * b) := by
  have h1 : Real.log K ≤ Real.log K * b := le_mul_of_one_le_right (Real.log_nonneg hK) hb
  calc K * Real.exp b ^ i = Real.exp (Real.log K + i * b) := by
        rw [Real.exp_add, Real.exp_log (by linarith), ← Real.exp_natCast_mul]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- `βℓ² = 𝔪`. -/
private theorem jroot_size {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β) :
    d.β * ellOf d ^ 2 = d.m := by
  have h1 : 0 < d.h := by unfold RespData.h; positivity
  unfold ellOf
  rw [div_pow, one_pow, Real.sq_sqrt h1.le]
  unfold RespData.h
  field_simp

/-- The sum of the weight against `β` is at most `Ce^b`. -/
private theorem jroot_row {m : ℕ} {C b : ℝ} (hC : 0 ≤ C) {d : RespData l}
    (H : WMass (l := l) (ellOf d) m (fun _ => 1) (C * ellOf d ^ 2)) (hm : 1 ≤ d.m)
    (hmb : Real.log d.m ≤ b) (hβ : 0 < d.β) (x : Site l) :
    d.β * ∑ z, jumpW (ellOf d) m x z ≤ C * Real.exp b := by
  have h1 := H x
  simp only [mul_one] at h1
  have h2 : d.m ≤ Real.exp b := (Real.log_le_iff_le_exp (by linarith)).1 hmb
  calc _ ≤ d.β * (C * ellOf d ^ 2) := by gcongr
    _ = C * (d.β * ellOf d ^ 2) := by ring
    _ ≤ _ := by rw [jroot_size (by linarith) hβ]; gcongr

/-- A sum against a kernel bounded by the weight. -/
private theorem jroot_sum {ℓ β a δ M : ℝ} {m : ℕ} {x : Site l} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hM : β * ∑ z, jumpW ℓ m x z ≤ M) {K u : Site l → ℂ}
    (hK : ∀ z, ‖K z‖ ≤ a * jumpW ℓ m x z) (hu : ∀ z, ‖u z‖ ≤ δ) :
    ‖∑ z, (β : ℂ) * K z * u z‖ ≤ a * δ * M := by
  calc _ ≤ ∑ z, β * (a * jumpW ℓ m x z) * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
        have h1 := hK z
        have h2 := (norm_nonneg _).trans h1
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) (hu z) (norm_nonneg _)
          (mul_nonneg hβ h2)
    _ = a * δ * (β * ∑ z, jumpW ℓ m x z) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := by gcongr

/-- The product of two entries close to `g` is close to `g²`. -/
private theorem jroot_prod {a b g : ℂ} {X η w : ℝ} (hη : 0 ≤ η) (hηX : η ≤ X) (hw : 0 < w ∧ w ≤ 1)
    (ha : ‖a - g‖ ≤ η * w) (hb : ‖b - g‖ ≤ η * w) (hg : ‖g‖ ≤ X * w) :
    ‖a * b - g ^ 2‖ ≤ 3 * X * η * w := by
  have hX : 0 ≤ X := hη.trans hηX
  have h1 : ‖g‖ ≤ X := hg.trans (mul_le_of_le_one_right hX hw.2)
  have h2 : ‖b‖ ≤ 2 * X := by
    calc ‖b‖ = ‖(b - g) + g‖ := by rw [sub_add_cancel]
      _ ≤ η * w + X * w := (norm_add_le _ _).trans (add_le_add hb hg)
      _ ≤ X * 1 + X * 1 := by
          have h3 := hw.1.le
          have h4 := hw.2
          gcongr
      _ = 2 * X := by ring
  have h5 : a * b - g ^ 2 = (a - g) * b + g * (b - g) := by ring
  have h6 := hw.1.le
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ η * w * (2 * X) + X * (η * w) := by gcongr
    _ = _ := by ring

/-- The inverse of a symmetric matrix is symmetric. -/
private theorem jroot_symm_inv {M : Matrix (Site l) (Site l) ℂ} (h : ∀ x z, M x z = M z x)
    (x z : Site l) : M⁻¹ x z = M⁻¹ z x := by
  have h1 : Mᵀ = M := Matrix.ext fun a b => h b a
  have h2 : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, h1]
  exact congrFun (congrFun h2 z) x

omit [NeZero l] in
private theorem jroot_diag_symm (w : Site l → ℂ) (x z : Site l) :
    diagonal w x z = diagonal w z x := by
  by_cases h : x = z
  · rw [h]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

/-! ### The series in a diagonal -/

/-- The inverse of `G_b⁻¹ − diag(a)` for a small density `a`: it exists, it solves the resolvent
equation, and its weighted norm is at most twice that of `G_b`. -/
private theorem jroot_neumann {ℓ s J : ℝ} (hℓ : 0 < ℓ) {m : ℕ} {Gb : Matrix (Site l) (Site l) ℂ}
    {a : Site l → ℂ} (hG : IsUnit Gb.det) (hs : WBound ℓ m Gb s)
    (ha : WMass ℓ m (fun z => ‖a z‖) J) (hq : 2 ^ (m + 1) * J * s ≤ 1 / 2) :
    IsUnit (Gb⁻¹ - diagonal a).det ∧
      (Gb⁻¹ - diagonal a)⁻¹ = Gb + Gb * diagonal a * (Gb⁻¹ - diagonal a)⁻¹ ∧
      WBound ℓ m (Gb⁻¹ - diagonal a)⁻¹ (2 * s) := by
  have w0 := fun x y : Site l => (jroot_w hℓ m x y).1
  have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hs 0 0)) (w0 0 0)
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (w0 0 z).le (norm_nonneg (a z))).trans (ha 0)
  have hJs : s * J ≤ 1 / 2 := by
    have h1 : 1 * (J * s) ≤ 2 ^ (m + 1) * (J * s) :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  have hGP : Gb * Gb⁻¹ = 1 := mul_nonsing_inv _ hG
  have hunit : IsUnit (Gb⁻¹ - diagonal a).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h2 : v = Gb *ᵥ (diagonal a *ᵥ v) := by
      have h3 := congrArg (fun u => Gb *ᵥ u) h1
      simp only [sub_mulVec, mulVec_sub, mulVec_zero] at h3
      rw [mulVec_mulVec, hGP, one_mulVec] at h3
      exact sub_eq_zero.1 h3
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x => ‖v x‖) univ_nonempty
    have h4 : ‖v x₀‖ ≤ 1 / 2 * ‖v x₀‖ := by
      calc ‖v x₀‖ = ‖∑ z, Gb x₀ z * (diagonal a *ᵥ v) z‖ := congrArg norm (congrFun h2 x₀)
        _ ≤ ∑ z, s * (jumpW ℓ m x₀ z * ‖a z‖) * ‖v x₀‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
            rw [mulVec_diagonal, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
            have h5 := mul_le_mul_of_nonneg_right (hs x₀ z) (norm_nonneg (a z))
            exact mul_le_mul h5 (hx₀ z (mem_univ z)) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hs0 (w0 x₀ z).le) (norm_nonneg _))
        _ = s * (∑ z, jumpW ℓ m x₀ z * ‖a z‖) * ‖v x₀‖ := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ s * J * ‖v x₀‖ := by
            have := ha x₀
            gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right hJs (norm_nonneg _)
    refine hv (funext fun x => norm_le_zero_iff.1 ?_)
    have h6 := hx₀ x (mem_univ x)
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = (Gb⁻¹ - diagonal a)⁻¹ := ⟨_, rfl⟩
  have hBe : B = Gb + Gb * diagonal a * B := by
    have h1 : (Gb⁻¹ - diagonal a) * B = 1 := hB ▸ mul_nonsing_inv _ hunit
    have h2 := congrArg (fun N => Gb * N) h1
    simp only [sub_mul, mul_sub, mul_one, ← mul_assoc] at h2
    rw [hGP, one_mul] at h2
    exact eq_add_of_sub_eq h2
  rw [← hB]
  refine ⟨hunit, hBe, ?_⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Site l × Site l => ‖B p.1 p.2‖ / jumpW ℓ m p.1 p.2) univ_nonempty
  obtain ⟨T, hT⟩ : ∃ T, T = ‖B p.1 p.2‖ / jumpW ℓ m p.1 p.2 := ⟨_, rfl⟩
  have hBT : WBound ℓ m B T := fun x y => by
    have h1 := hp (x, y) (mem_univ _)
    rw [← hT] at h1
    exact (div_le_iff₀ (w0 x y)).1 h1
  have hT0 : 0 ≤ T := by rw [hT]; exact div_nonneg (norm_nonneg _) (w0 _ _).le
  have hTe : T * jumpW ℓ m p.1 p.2 = ‖B p.1 p.2‖ := by
    rw [hT, div_mul_cancel₀ _ (w0 _ _).ne']
  have h1 := wBound_mul hℓ hs hBT ha p.1 p.2
  have h2 : ‖B p.1 p.2‖ ≤ ‖Gb p.1 p.2‖ + ‖(Gb * diagonal a * B) p.1 p.2‖ := by
    conv_lhs => rw [hBe, Matrix.add_apply]
    exact norm_add_le _ _
  have h3 : T * jumpW ℓ m p.1 p.2 ≤ (s + 1 / 2 * T) * jumpW ℓ m p.1 p.2 := by
    rw [hTe]
    refine h2.trans ((add_le_add (hs p.1 p.2) h1).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq hT0)) (w0 _ _).le
  have h4 := le_of_mul_le_mul_right h3 (w0 _ _)
  exact fun x y => (hBT x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (w0 x y).le)

omit [NeZero l] in
private theorem jroot_smul_diag (β : ℝ) (v : Site l → ℂ) :
    (β : ℂ) • diagonal v = diagonal fun z => (β : ℂ) * v z := by
  ext x z
  by_cases h : x = z
  · subst h; simp
  · simp [diagonal_apply_ne _ h]

private theorem jroot_Q_apply (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) (v : Site l → ℂ)
    (x : Site l) : (analyticQ G β *ᵥ v) x = ∑ z, (β : ℂ) * G x z ^ 2 * v z := by
  simp only [Matrix.mulVec, dotProduct, analyticQ, Matrix.of_apply]

/-- The density `β|v|` has mass at most `Ce^bt`. -/
private theorem jroot_density {m : ℕ} {ℓ β t M : ℝ} {v : Site l → ℂ} (hℓ : 0 < ℓ) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) (hv : ∀ x, ‖v x‖ ≤ t) (hM : ∀ x : Site l, β * ∑ z, jumpW ℓ m x z ≤ M) :
    WMass ℓ m (fun z => ‖(β : ℂ) * v z‖) (M * t) := fun x => by
  calc _ ≤ ∑ z, jumpW ℓ m x z * (β * t) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (jroot_w hℓ m x z).1.le
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (hv z) hβ
    _ = β * (∑ z, jumpW ℓ m x z) * t := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM x) ht

/-! ### The nonlinear step -/

/-- The nonlinear step of §35.3 [sub:compress-4]: from a symmetric kernel `G_b` with
`‖G_b − G‖_(m) ≤ ε`, a field `v` with `|v| ≤ e^{−b₁}`, `C₀b ≤ b₁`, gives an invertible pencil and
`‖G_v − G‖_(m) ≤ C₀ε + e^{C₀b}‖v‖_∞`, and the remainder `𝓕(v) − Qv` is
`e^{C₀b}(ε + ‖v‖_∞²)`. The symmetry gives the linear term `β∑_zG_b(x, z)²v_z`. -/
theorem jump_step (m : ℕ) (hm : 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
    (Gb : Matrix (Site l) (Site l) ℂ) (b ε t : ℝ) (v : Site l → ℂ), 1 ≤ b → 0 ≤ ε →
    1 ≤ d.m → Real.log d.m ≤ b → 0 < d.β → 1 ≤ ellOf d → WBound (ellOf d) m d.G (Real.exp b) →
    IsUnit Gb.det → (∀ x z, Gb x z = Gb z x) → WBound (ellOf d) m (Gb - d.G) ε →
    ε ≤ Real.exp (-(C₀ * b)) →
    (∀ x, ‖v x‖ ≤ t) → t ≤ Real.exp (-(C₀ * b)) →
      IsUnit (Gb⁻¹ - (d.β : ℂ) • diagonal v).det ∧
      WBound (ellOf d) m ((Gb⁻¹ - (d.β : ℂ) • diagonal v)⁻¹ - d.G)
        (C₀ * ε + Real.exp (C₀ * b) * t) ∧
      ∀ x, ‖(Gb⁻¹ - (d.β : ℂ) • diagonal v)⁻¹ x x - d.G x x - (analyticQ d.G d.β *ᵥ v) x‖ ≤
        Real.exp (C₀ * b) * (ε + t ^ 2) := by
  obtain ⟨C, hC, HC⟩ := wMass_one m hm
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ (m + 1) := ⟨_, rfl⟩
  have hD16 : 16 ≤ D := by
    rw [hD]
    calc (16 : ℝ) = 2 ^ (3 + 1) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * D ^ 2 * C ^ 2 := ⟨_, rfl⟩
  have hDC : 16 ≤ D * C := by nlinarith
  have hDC' : 0 < D * C := by linarith
  have hKe : K = 16 * (D * C) * (D * C) := by rw [hK]; ring
  have hKD : 256 * (D * C) ≤ K := by rw [hKe]; nlinarith
  have hCDC : C ≤ D * C := le_mul_of_one_le_left (by linarith) (by linarith)
  have hK1 : 1 ≤ K := by linarith
  refine ⟨(5 : ℕ) + Real.log K, by push_cast; linarith [Real.log_nonneg hK1], ?_⟩
  intro l _ d Gb b ε t v hb hε hm1 hmb hβ hℓ hW hu hs hG hεs hv hts
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = Real.exp (((5 : ℕ) + Real.log K) * b) := ⟨_, rfl⟩
  have hKW : K * X ^ 5 ≤ W := by rw [hX, hWd]; exact jroot_absorb hK1 hb 5
  have hrow := jroot_row (by linarith) (HC l (ellOf d) hℓ) hm1 hmb hβ
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have hW0 : 0 < W := hWd ▸ Real.exp_pos _
  rw [Real.exp_neg, ← hWd] at hεs hts
  rw [← hWd]
  rw [← hX] at hW hrow
  have hℓ0 : 0 < ellOf d := by linarith
  have ht : 0 ≤ t := (norm_nonneg _).trans (hv 0)
  have hWt : t * W ≤ 1 := by rwa [← one_div, le_div_iff₀ hW0] at hts
  have hpow : ∀ i : ℕ, i ≤ 5 → X ^ i ≤ X ^ 5 := fun i hi => pow_le_pow_right₀ hX1 hi
  have hX5 : 0 < X ^ 5 := by positivity
  have hW1 : 1 ≤ W := by nlinarith [one_le_pow₀ (n := 5) hX1]
  have hε1 : ε ≤ 1 := hεs.trans (inv_le_one_of_one_le₀ hW1)
  have w0 := fun x y : Site l => jroot_w hℓ0 m x y
  -- the size of `G_b`
  have hGb : WBound (ellOf d) m Gb (2 * X) := fun x y => by
    calc ‖Gb x y‖ = ‖(Gb - d.G) x y + d.G x y‖ := by rw [Matrix.sub_apply, sub_add_cancel]
      _ ≤ ε * jumpW (ellOf d) m x y + X * jumpW (ellOf d) m x y :=
          (norm_add_le _ _).trans (add_le_add (hG x y) (hW x y))
      _ = (ε + X) * jumpW (ellOf d) m x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (w0 x y).1.le
  obtain ⟨a, ha⟩ : ∃ a : Site l → ℂ, a = fun z => (d.β : ℂ) * v z := ⟨_, rfl⟩
  have hJ : WMass (ellOf d) m (fun z => ‖a z‖) (C * X * t) := by
    rw [ha]; exact jroot_density hℓ0 hβ.le ht hv hrow
  have hq : 2 ^ (m + 1) * (C * X * t) * (2 * X) ≤ 1 / 2 := by
    rw [← hD]
    have h1 : 4 * (D * C) * X ^ 2 ≤ W := by
      refine le_trans ?_ hKW
      exact mul_le_mul (by linarith) (hpow 2 (by norm_num)) (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 ht
    calc D * (C * X * t) * (2 * X) = t * (4 * (D * C) * X ^ 2) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  obtain ⟨u1, e1, b1⟩ := jroot_neumann hℓ0 hu hGb hJ hq
  rw [jroot_smul_diag, ← ha]
  obtain ⟨A, hA⟩ : ∃ A, A = (Gb⁻¹ - diagonal a)⁻¹ := ⟨_, rfl⟩
  rw [← hA] at e1 b1 ⊢
  -- the first order
  have b2 : WBound (ellOf d) m (A - Gb) (8 * (D * C) * X ^ 3 * t) := fun x y => by
    have h1 : A - Gb = Gb * diagonal a * A := sub_eq_iff_eq_add'.2 e1
    rw [h1]
    refine (wBound_mul hℓ0 hGb b1 hJ x y).trans_eq ?_
    rw [← hD]; ring
  -- the second order
  have b3 : WBound (ellOf d) m (Gb * diagonal a * (A - Gb)) (K * X ^ 5 * t ^ 2) := fun x y => by
    refine (wBound_mul hℓ0 hGb b2 hJ x y).trans_eq ?_
    rw [← hD, hKe]; ring
  have hc1 : (5 : ℝ) ≤ (5 : ℕ) + Real.log K := by push_cast; linarith [Real.log_nonneg hK1]
  refine ⟨u1, fun x y => ?_, fun x => ?_⟩
  · have h1 : (A - d.G) x y = (Gb - d.G) x y + (A - Gb) x y := by
      simp only [Matrix.sub_apply]; ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add (hG x y) (b2 x y)).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (w0 x y).1.le
    · exact le_mul_of_one_le_left hε (by linarith)
    · refine mul_le_mul_of_nonneg_right (le_trans ?_ hKW) ht
      exact mul_le_mul (by linarith) (hpow 3 (by norm_num)) (by positivity) (by linarith)
  · have h2 : A x x - d.G x x - (analyticQ d.G d.β *ᵥ v) x =
        (Gb - d.G) x x + (Gb * diagonal a * (A - Gb)) x x +
          ∑ z, (d.β : ℂ) * (Gb x z * Gb x z - d.G x z ^ 2) * v z := by
      have h3 : A x x = Gb x x + (Gb * diagonal a * (A - Gb)) x x +
          (Gb * diagonal a * Gb) x x := by
        conv_lhs => rw [e1]
        rw [mul_sub, Matrix.add_apply, Matrix.sub_apply]
        ring
      have h4 : (Gb * diagonal a * Gb) x x = ∑ z, (d.β : ℂ) * (Gb x z * Gb x z) * v z := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_diagonal, hs z x, ha]
        ring
      rw [h3, h4, jroot_Q_apply, Matrix.sub_apply]
      have h5 : ∑ z, (d.β : ℂ) * (Gb x z * Gb x z - d.G x z ^ 2) * v z =
          (∑ z, (d.β : ℂ) * (Gb x z * Gb x z) * v z) -
            ∑ z, (d.β : ℂ) * d.G x z ^ 2 * v z := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [h5]; ring
    have h6 := jroot_sum (x := x) hβ.le (a := 3 * X * ε) (by positivity) ht (hrow x)
      (fun z => jroot_prod (a := Gb x z) (b := Gb x z) hε (by linarith) (w0 x z) (hG x z) (hG x z)
        (hW x z)) hv
    have h7 := hG x x
    have h8 := b3 x x
    rw [jroot_w_self, mul_one] at h7 h8
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h7 h8))
      h6).trans ?_)
    have h9 : t ≤ 1 := hts.trans (inv_le_one_of_one_le₀ hW1)
    have h10 : 1 + 3 * C * X ^ 2 ≤ K * X ^ 5 := by
      have h11 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
      calc 1 + 3 * C * X ^ 2 ≤ 4 * C * X ^ 2 := by nlinarith
        _ ≤ K * X ^ 5 :=
          mul_le_mul (by linarith) (hpow 2 (by norm_num)) (by positivity) (by linarith)
    have h12 : 3 * X * ε * t * (C * X) ≤ 3 * C * X ^ 2 * ε := by
      calc 3 * X * ε * t * (C * X) = 3 * C * X ^ 2 * ε * t := by ring
        _ ≤ 3 * C * X ^ 2 * ε * 1 := by gcongr
        _ = _ := by ring
    have h13 := mul_le_mul_of_nonneg_right (h10.trans hKW) hε
    have h14 := mul_le_mul_of_nonneg_right hKW (sq_nonneg t)
    linarith

/-! ### The contraction -/

/-- The remainder `𝓕(v) − Qv` has the Lipschitz constant `e^{C₀b}(ε + t)` on the ball of radius
`t`, §35.3 [sub:compress-4]. -/
private theorem jroot_contract (m : ℕ) (hm : 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l]
    (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (b ε t δ : ℝ) (v v' : Site l → ℂ), 1 ≤ b →
    0 ≤ ε → 1 ≤ d.m → Real.log d.m ≤ b → 0 < d.β → 1 ≤ ellOf d →
    WBound (ellOf d) m d.G (Real.exp b) →
    IsUnit Gb.det → (∀ x z, Gb x z = Gb z x) → WBound (ellOf d) m (Gb - d.G) ε →
    ε ≤ Real.exp (-(C₀ * b)) → (∀ x, ‖v x‖ ≤ t) → (∀ x, ‖v' x‖ ≤ t) → t ≤ Real.exp (-(C₀ * b)) →
    (∀ x, ‖v x - v' x‖ ≤ δ) →
      ∀ x, ‖((Gb⁻¹ - (d.β : ℂ) • diagonal v)⁻¹ x x - d.G x x - (analyticQ d.G d.β *ᵥ v) x) -
          ((Gb⁻¹ - (d.β : ℂ) • diagonal v')⁻¹ x x - d.G x x - (analyticQ d.G d.β *ᵥ v') x)‖ ≤
        Real.exp (C₀ * b) * (ε + t) * δ := by
  obtain ⟨C₁, h1, H1⟩ := jump_step m hm
  obtain ⟨C, hC, HC⟩ := wMass_one m hm
  have hK : 1 ≤ 3 * C := by linarith
  have hlK := Real.log_nonneg hK
  refine ⟨C₁ + ((2 : ℕ) + Real.log (3 * C)), by push_cast; linarith, ?_⟩
  intro l _ d Gb b ε t δ v v' hb hε hm1 hmb hβ hℓ hW hu hs hG hεs hv hv' hts hδ x
  have ht : 0 ≤ t := (norm_nonneg _).trans (hv 0)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.exp (C₁ * b) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Real.exp (((2 : ℕ) + Real.log (3 * C)) * b) := ⟨_, rfl⟩
  have hSV : Real.exp ((C₁ + ((2 : ℕ) + Real.log (3 * C))) * b) = S * V := by
    rw [hS, hV, ← Real.exp_add, ← add_mul]
  have hKV : 3 * C * X ^ 2 ≤ V := by rw [hX, hV]; exact jroot_absorb hK hb 2
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hS0 : 0 < S := hS ▸ Real.exp_pos _
  have hV3 : 3 ≤ V := by nlinarith [one_le_pow₀ (n := 2) hX1]
  have hrow := jroot_row (by linarith) (HC l (ellOf d) hℓ) hm1 hmb hβ x
  have hV0 : 0 < V := by linarith
  have hsm : ∀ s : ℝ, s ≤ Real.exp (-((C₁ + ((2 : ℕ) + Real.log (3 * C))) * b)) →
      s ≤ Real.exp (-(C₁ * b)) ∧ S * s ≤ 1 / 3 := fun s h => by
    rw [Real.exp_neg, hSV, ← one_div, le_div_iff₀ (mul_pos hS0 hV0)] at h
    have h3 : S * s ≤ 1 / 3 := by
      rcases le_or_gt s 0 with h0 | h0
      · linarith [mul_nonpos_of_nonneg_of_nonpos hS0.le h0]
      · have h4 := mul_le_mul_of_nonneg_left hV3 (mul_pos hS0 h0).le
        linarith
    refine ⟨?_, h3⟩
    rw [Real.exp_neg, ← hS, ← one_div, le_div_iff₀ hS0]
    linarith
  obtain ⟨g1, g1'⟩ := hsm ε hεs
  obtain ⟨g2, g2'⟩ := hsm t hts
  obtain ⟨u1, w1, -⟩ := H1 l d Gb b ε t v hb hε hm1 hmb hβ hℓ hW hu hs hG g1 hv g2
  obtain ⟨u2, w2, -⟩ := H1 l d Gb b ε t v' hb hε hm1 hmb hβ hℓ hW hu hs hG g1 hv' g2
  obtain ⟨η, hη⟩ : ∃ η, η = C₁ * ε + Real.exp (C₁ * b) * t := ⟨_, rfl⟩
  rw [← hη] at w1 w2
  rw [← hX] at hrow hW
  rw [← hS] at hη
  have hsG : ∀ x z, (Gb⁻¹ - (d.β : ℂ) • diagonal v')⁻¹ x z =
      (Gb⁻¹ - (d.β : ℂ) • diagonal v')⁻¹ z x := jroot_symm_inv fun x z => by
    rw [Matrix.sub_apply, Matrix.sub_apply, jroot_symm_inv hs x z, Matrix.smul_apply,
      Matrix.smul_apply, jroot_diag_symm v' x z]
  obtain ⟨A, hA⟩ : ∃ A, A = (Gb⁻¹ - (d.β : ℂ) • diagonal v)⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (Gb⁻¹ - (d.β : ℂ) • diagonal v')⁻¹ := ⟨_, rfl⟩
  have hAB : A - B = A * diagonal (fun z => (d.β : ℂ) * (v z - v' z)) * B := by
    have a1 : A * (Gb⁻¹ - (d.β : ℂ) • diagonal v) = 1 := by rw [hA]; exact nonsing_inv_mul _ u1
    have a2 : (Gb⁻¹ - (d.β : ℂ) • diagonal v') * B = 1 := by rw [hB]; exact mul_nonsing_inv _ u2
    have a3 : diagonal (fun z => (d.β : ℂ) * (v z - v' z)) =
        (Gb⁻¹ - (d.β : ℂ) • diagonal v') - (Gb⁻¹ - (d.β : ℂ) • diagonal v) := by
      rw [sub_sub_sub_cancel_left, jroot_smul_diag, jroot_smul_diag, diagonal_sub]
      exact congrArg diagonal (funext fun z => by ring)
    rw [a3, mul_sub, sub_mul, a1, one_mul, mul_assoc, a2, mul_one]
  rw [← hA] at w1
  rw [← hB] at w2 hsG
  rw [← hA, ← hB, hSV]
  have hC₁S : C₁ ≤ S := by
    have h2 := Real.add_one_le_exp (C₁ * b)
    have h3 : C₁ * 1 ≤ C₁ * b := mul_le_mul_of_nonneg_left hb (by linarith)
    rw [hS]; linarith
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη1 : η ≤ S * (ε + t) := by
    rw [hη, mul_add]
    gcongr
  have hηX : η ≤ X := by linarith
  -- the difference as one sum
  have e3 : (A x x - d.G x x - (analyticQ d.G d.β *ᵥ v) x) -
      (B x x - d.G x x - (analyticQ d.G d.β *ᵥ v') x) =
      ∑ z, (d.β : ℂ) * (A x z * B x z - d.G x z ^ 2) * (v z - v' z) := by
    have a1 : A x x - B x x = ∑ z, A x z * ((d.β : ℂ) * (v z - v' z)) * B x z := by
      rw [← Matrix.sub_apply, hAB, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_diagonal, hsG z x]
    have a2 : (analyticQ d.G d.β *ᵥ v) x - (analyticQ d.G d.β *ᵥ v') x =
        ∑ z, (d.β : ℂ) * d.G x z ^ 2 * (v z - v' z) := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub, jroot_Q_apply]
      exact Finset.sum_congr rfl fun z _ => by rw [Pi.sub_apply]
    calc _ = (A x x - B x x) -
          ((analyticQ d.G d.β *ᵥ v) x - (analyticQ d.G d.β *ᵥ v') x) := by ring
      _ = _ := by
          rw [a1, a2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
  rw [e3]
  refine (jroot_sum hβ.le (a := 3 * X * η) (by positivity) hδ0 hrow
    (fun z => jroot_prod hη0 hηX (jroot_w (by linarith) m x z) (w1 x z) (w2 x z) (hW x z))
    hδ).trans ?_
  calc 3 * X * η * δ * (C * X) = 3 * C * X ^ 2 * (η * δ) := by ring
    _ ≤ V * (S * (ε + t) * δ) := by gcongr
    _ = _ := by ring

/-- A map `v ↦ (1 − Q)⁻¹F(v)` that keeps a ball and contracts on it has a fixed point there. -/
private theorem jroot_fixed {Q : Matrix (Site l) (Site l) ℂ} {R ϱ s L : ℝ} (hϱ : 0 ≤ ϱ)
    (hinv : ∀ (f : Site l → ℂ) (t : ℝ), (∀ x, ‖f x - (Q *ᵥ f) x‖ ≤ t) → ∀ x, ‖f x‖ ≤ R * t)
    {F : (Site l → ℂ) → Site l → ℂ} (h1 : ∀ b, (∀ x, ‖b x‖ ≤ ϱ) → ∀ x, ‖F b x‖ ≤ s)
    (hs : R * s ≤ ϱ)
    (h2 : ∀ b b', (∀ x, ‖b x‖ ≤ ϱ) → (∀ x, ‖b' x‖ ≤ ϱ) → ∀ δ : ℝ, (∀ x, ‖b x - b' x‖ ≤ δ) →
      ∀ x, ‖F b x - F b' x‖ ≤ L * δ) (hL : R * L ≤ 1 / 2) :
    ∃ b : Site l → ℂ, (∀ x, ‖b x‖ ≤ ϱ) ∧ ∀ x, b x - (Q *ᵥ b) x = F b x := by
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, h3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext fun x => norm_le_zero_iff.1 ?_)
    have h4 := hinv v 0 (fun x => by
      have h5 := congrFun h3 x
      rw [sub_mulVec, one_mulVec, Pi.sub_apply] at h5
      rw [h5, Pi.zero_apply, norm_zero]) x
    linarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Site l → ℂ) → Site l → ℂ, Φ = fun b => (1 - Q)⁻¹ *ᵥ F b := ⟨_, rfl⟩
  have hΦe : ∀ b x, Φ b x - (Q *ᵥ Φ b) x = F b x := fun b x => by
    have h3 : (1 - Q) *ᵥ Φ b = F b := by
      rw [hΦ, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [← h3, sub_mulVec, one_mulVec, Pi.sub_apply]
  have hball : ∀ b : Site l → ℂ, b ∈ Metric.closedBall (0 : Site l → ℂ) ϱ ↔ ∀ x, ‖b x‖ ≤ ϱ :=
    fun b => by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hϱ]
  have hmaps : Set.MapsTo Φ (Metric.closedBall 0 ϱ) (Metric.closedBall 0 ϱ) := fun b hb =>
    (hball _).2 fun x => (hinv (Φ b) s (fun x => by
      rw [hΦe]; exact h1 b ((hball b).1 hb) x) x).trans hs
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun b b' => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, dist_pi_le_iff (by positivity)]
    intro x
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist (b : Site l → ℂ) b' := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := hδ ▸ dist_nonneg
    have h3 := hinv (Φ b - Φ b') (L * δ) (fun x => by
      have h4 : (Φ b - Φ b') x - (Q *ᵥ (Φ b - Φ b')) x = F b x - F b' x := by
        rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, ← hΦe b x, ← hΦe b' x]
        ring
      rw [h4]
      exact h2 b b' ((hball _).1 b.property) ((hball _).1 b'.property) δ
        (fun x => by rw [← dist_eq_norm, hδ]; exact dist_le_pi_dist _ _ x) x) x
    rw [dist_eq_norm, ← hδ, ← Pi.sub_apply]
    refine h3.trans ?_
    calc R * (L * δ) = R * L * δ := by ring
      _ ≤ 1 / 2 * δ := mul_le_mul_of_nonneg_right hL hδ0
      _ = _ := by norm_num
  obtain ⟨b, hb, hbfix, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontr (Metric.mem_closedBall_self hϱ)
    (edist_ne_top _ _)
  refine ⟨b, (hball b).1 hb, fun x => ?_⟩
  have h3 := hΦe b x
  have h4 : Φ b = b := hbfix
  rwa [h4] at h3

/-! ### The gap -/

/-- The gap after a change of the matrix with small rows and columns. -/
private theorem jroot_gap {Q Q' : Matrix (Site l) (Site l) ℂ} {q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ)
    (hg : AnalyticGap Q q) {K : Site l → Site l → ℝ} (hK : ∀ x z, ‖Q' x z - Q x z‖ ≤ K x z)
    (hr : ∀ x, ∑ z, K x z ≤ τ) (hc : ∀ z, ∑ x, K x z ≤ τ) : AnalyticGap Q' (q + τ) := by
  intro v
  have hK0 : ∀ x z, 0 ≤ K x z := fun x z => (norm_nonneg _).trans (hK x z)
  -- the test of Schur
  have h1 : ∑ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 ≤ τ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    have h2 : ∀ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 ≤ τ * ∑ z, K x z * ‖v z‖ ^ 2 := fun x => by
      have h3 : ‖((Q' - Q) *ᵥ v) x‖ ≤ ∑ z, K x z * ‖v z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK x z) (norm_nonneg _)
      calc _ ≤ (∑ z, K x z * ‖v z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ (∑ z, K x z) * ∑ z, K x z * ‖v z‖ ^ 2 :=
            Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => hK0 x z)
              (fun z _ => mul_nonneg (hK0 x z) (sq_nonneg _)) fun z _ => by
                rw [mul_pow, sq (K x z), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hr x)
            (Finset.sum_nonneg fun z _ => mul_nonneg (hK0 x z) (sq_nonneg _))
    calc _ ≤ ∑ x, τ * ∑ z, K x z * ‖v z‖ ^ 2 := Finset.sum_le_sum fun x _ => h2 x
      _ = τ * ∑ z, (∑ x, K x z) * ‖v z‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ τ * ∑ z, τ * ‖v z‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hτ
          exact mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  obtain ⟨N, hN⟩ : ∃ N : (Site l → ℂ) → ℝ, N = fun f => Real.sqrt (∑ x, ‖f x‖ ^ 2) := ⟨_, rfl⟩
  have hN' : ∀ f, N f = ‖WithLp.toLp 2 f‖ := fun f => by rw [hN, EuclideanSpace.norm_eq]
  have hsq : ∀ f, N f ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun f => by
    rw [hN]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hN0 : ∀ f, 0 ≤ N f := fun f => by rw [hN]; exact Real.sqrt_nonneg _
  have hle : ∀ (f : Site l → ℂ) (c : ℝ), 0 ≤ c → ∑ x, ‖f x‖ ^ 2 ≤ c ^ 2 * ∑ x, ‖v x‖ ^ 2 →
      N f ≤ c * N v := fun f c hc0 h => by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc0 (hN0 v)) ?_
    rw [mul_pow, hsq, hsq]
    exact h
  have h4 : N (Q' *ᵥ v) ≤ N (Q *ᵥ v) + N ((Q' - Q) *ᵥ v) := by
    have h5 := norm_add_le (WithLp.toLp 2 (Q *ᵥ v)) (WithLp.toLp 2 ((Q' - Q) *ᵥ v))
    rw [← WithLp.toLp_add, ← add_mulVec, add_sub_cancel] at h5
    rw [hN', hN', hN']
    exact h5
  have h6 : N (Q' *ᵥ v) ≤ (q + τ) * N v := by
    have := hle _ q hq (hg v)
    have := hle _ τ hτ h1
    linarith
  have h7 := pow_le_pow_left₀ (hN0 _) h6 2
  rwa [mul_pow, hsq, hsq] at h7

/-! ### The state -/

private theorem jroot_data (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).m = 1 / γ ∧ (stateData' H0 E γ p).β = remVar γ p.2 := ⟨rfl, rfl⟩

omit [NeZero l] in
/-- The real diagonal and the sum of two real symmetric matrices. -/
private theorem jroot_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (V : Site l → ℝ) : RealSym (H0 + diagonal fun x => (V x : ℂ)) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (V x))), fun x z => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ h, Complex.zero_im]

omit [NeZero l] in
private theorem jroot_ham {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := jroot_realSym hH Z

/-- The kernel and the field of a state in the domain. -/
private theorem jroot_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (stateData' H0 E γ p).ν ∧
      (stateData' H0 E γ p).G =
        (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (stateData' H0 E γ p).ν)⁻¹ := by
  have h1 : (stateData' H0 E γ p).ν = rootField' H0 E γ p := rfl
  have h2 : (stateData' H0 E γ p).G =
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))⁻¹ := rfl
  obtain ⟨ν, q, hν⟩ := hp
  have h3 := (rootField_eq' hH hν hγ).2
  rw [h1, h2, h3]
  exact ⟨hν.1, rfl⟩

/-- `|Q|y = y` for `y = Im ν` at a root. -/
private theorem jroot_absQ {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ} {ν : Site l → ℂ}
    (hH : RealSym H) (hβ : 0 ≤ β) (hν : IsPositiveRoot H E β ν) (x : Site l) :
    ∑ z, ‖analyticQ (fieldPencil H E β ν)⁻¹ β x z‖ * (ν z).im = (ν x).im := by
  have h1 : (H - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z)) * (fieldPencil H E β ν)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hν.1
  have h2 := Ward.weighted_column hH.1 h1 x
  rw [← hν.2.1 x] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h3 : ((E : ℂ) + (β : ℂ) * ν z).im = β * (ν z).im := by simp
  rw [root_resolvent_symm hH.1 hH.2 hν.1 x z, h3]
  unfold analyticQ
  rw [Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ]
  ring

omit [NeZero l] in
/-- The pencil of the new matrix at the field `ν + v`. -/
private theorem jroot_pencil (H0 : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (Z U : Site l → ℝ)
    (ν v : Site l → ℂ) :
    fieldPencil (respHam' (H0 + diagonal fun x => (U x : ℂ)) Z) E β (ν + v) =
      (fieldPencil (respHam' H0 Z) E β ν + diagonal fun x => (U x : ℂ)) -
        (β : ℂ) • diagonal v := by
  have h1 : diagonal (ν + v) = diagonal ν + diagonal v := (diagonal_add ν v).symm
  unfold fieldPencil respHam'
  rw [h1, smul_add]
  abel

/-! ### The powers -/

/-- The smallness conditions of the fixed point of §35.3 [sub:compress-4], for `X = e^b`,
`S = e^{C_Sb}`, `V = e^{C_Kb}`, `e = e^{−n}` and the radius `t = eSX⁷`. -/
private theorem jroot_numbers {C X S V e t : ℝ} (hC : 1 ≤ C) (hX : 27 / 10 ≤ X) (hS : 1 ≤ S)
    (hV : 1 ≤ V) (he : 0 ≤ e) (h : 12 * C * X ^ 18 * S ^ 2 * V * e ≤ 1) (ht : t = e * (S * X ^ 7)) :
    6 * X ^ 4 * (S * (e + t ^ 2)) ≤ t ∧ 6 * X ^ 4 * (V * (e + t)) ≤ 1 / 2 ∧
      (e ≤ t ∧ S * t ≤ 1 ∧ V * t ≤ 1) ∧ X * t ≤ 1 / 2 ∧ 6 * C * X ^ 3 * (S * t) ≤ 1 / 2 ∧
      2 * (S * t) ≤ e * (12 * C * X ^ 18 * S ^ 2 * V) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = X ^ 11 * S ^ 2 * V := ⟨_, rfl⟩
  have hX7 : 100 ≤ X ^ 7 := by
    calc (100 : ℝ) ≤ (27 / 10) ^ 7 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX 7
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hm : ∀ i a k : ℕ, i ≤ 11 → a ≤ 2 → k ≤ 1 → X ^ i * S ^ a * V ^ k * e ≤ P * e :=
    fun i a k hi ha hk => by
      rw [hP]
      have h1 := pow_le_pow_right₀ hX1 hi
      have h2 := pow_le_pow_right₀ hS ha
      have h3 := (pow_le_pow_right₀ hV hk).trans_eq (pow_one V)
      gcongr
  have hPe : 1200 * (C * (P * e)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hX7
      (show 0 ≤ 12 * (C * (P * e)) by positivity)
    calc 1200 * (C * (P * e)) = 100 * (12 * (C * (P * e))) := by ring
      _ ≤ X ^ 7 * (12 * (C * (P * e))) := h1
      _ = 12 * C * X ^ 18 * S ^ 2 * V * e := by rw [hP]; ring
      _ ≤ 1 := h
  have hPe' : 1200 * (P * e) ≤ 1 := by
    have h1 : 1 * (P * e) ≤ C * (P * e) := mul_le_mul_of_nonneg_right hC (by positivity)
    linarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have het : e ≤ t := by
    rw [ht]
    exact le_mul_of_one_le_right he (one_le_mul_of_one_le_of_one_le hS (by linarith))
  have h12 : 12 * (X ^ 4 * S * e) ≤ t := by
    have h1 : 12 ≤ X ^ 3 := by
      calc (12 : ℝ) ≤ (27 / 10) ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX 3
    calc 12 * (X ^ 4 * S * e) ≤ X ^ 3 * (X ^ 4 * S * e) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = t := by rw [ht]; ring
  have h13 : 12 * (X ^ 4 * S * t) ≤ 1 := by
    have h1 := hm 11 2 0 le_rfl le_rfl (by norm_num)
    have h2 : X ^ 4 * S * t = X ^ 11 * S ^ 2 * V ^ 0 * e := by rw [ht]; ring
    rw [h2]; linarith
  refine ⟨?_, ?_, ⟨het, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right h13 ht0
    calc 6 * X ^ 4 * (S * (e + t ^ 2)) =
          (12 * (X ^ 4 * S * e) + 12 * (X ^ 4 * S * t) * t) / 2 := by ring
      _ ≤ t := by linarith
  · have h1 := hm 11 1 1 le_rfl (by norm_num) le_rfl
    have h2 : X ^ 4 * V * t = X ^ 11 * S ^ 1 * V ^ 1 * e := by rw [ht]; ring
    have h3 : X ^ 4 * V * e ≤ X ^ 4 * V * t := by gcongr
    calc 6 * X ^ 4 * (V * (e + t)) = 6 * (X ^ 4 * V * e) + 6 * (X ^ 4 * V * t) := by ring
      _ ≤ 1 / 2 := by linarith
  · have h1 := hm 7 2 0 (by norm_num) le_rfl (by norm_num)
    have h2 : S * t = X ^ 7 * S ^ 2 * V ^ 0 * e := by rw [ht]; ring
    linarith
  · have h1 := hm 7 1 1 (by norm_num) (by norm_num) le_rfl
    have h2 : V * t = X ^ 7 * S ^ 1 * V ^ 1 * e := by rw [ht]; ring
    linarith
  · have h1 := hm 8 1 0 (by norm_num) (by norm_num) (by norm_num)
    have h2 : X * t = X ^ 8 * S ^ 1 * V ^ 0 * e := by rw [ht]; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hm 10 2 0 (by norm_num) le_rfl (by norm_num))
      (show 0 ≤ C by linarith)
    have h2 : 6 * C * X ^ 3 * (S * t) = 6 * (C * (X ^ 10 * S ^ 2 * V ^ 0 * e)) := by
      rw [ht]; ring
    linarith
  · have h1 := hm 7 2 0 (by norm_num) le_rfl (by norm_num)
    have h2 : S * t = X ^ 7 * S ^ 2 * V ^ 0 * e := by rw [ht]; ring
    have h3 : 1 * (P * e) ≤ C * X ^ 7 * (P * e) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact one_le_mul_of_one_le_of_one_le hC (by linarith)
    have h4 : 0 ≤ P * e := by positivity
    calc 2 * (S * t) ≤ 12 * (C * X ^ 7 * (P * e)) := by linarith
      _ = _ := by rw [hP]; ring

/-! ### The root -/

/-- The conclusion of §35 [sec:compress] on the root: at a state in the domain for `H₀`, with the
gap `q`, a real diagonal `U` whose frozen inverse is within `e^{−n}` of `G` in the norm of order
`m`, `C₀b ≤ n`, leaves the state in the domain for `H₀ + diag(U)`, with no loss of directions, and
the
two states are close with `ε = e^{−n + C₀b}`. The constant depends on `m` only; the gap enters
through `e^{−b} ≤ 1 − q`. -/
theorem jump_root (m : ℕ) (hm : 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (E γ b n q : ℝ)
    (H0 : Matrix (Site l) (Site l) ℂ) (U : Site l → ℝ) (p : (Site l → ℝ) × ℝ) (d : RespData l),
    0 < γ → γ ≤ 1 → 1 ≤ b → Real.log l ≤ Real.exp b → RealSym H0 → p ∈ rootDomain' H0 E γ →
    d = stateData' H0 E γ p → Real.log d.m ≤ b → 1 ≤ ellOf d → 0 ≤ q → Real.exp (-b) ≤ 1 - q →
    AnalyticGap (analyticQ d.G d.β) q → (∀ x, Real.exp (-b) ≤ d.y x) →
    WBound (ellOf d) m d.G (Real.exp b) →
    IsUnit (d.G⁻¹ + diagonal fun x => (U x : ℂ)).det →
    WBound (ellOf d) m ((d.G⁻¹ + diagonal fun x => (U x : ℂ))⁻¹ - d.G) (Real.exp (-n)) →
    C₀ * b ≤ n →
      p ∈ rootDomain' (H0 + diagonal fun x => (U x : ℂ)) E γ ∧
      JumpPair m b (Real.exp (-n + C₀ * b)) d
        (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p) := by
  obtain ⟨C, hC, HC⟩ := wMass_one m hm
  obtain ⟨CS, hCS, HS⟩ := jump_step m hm
  obtain ⟨CK, hCK, HK⟩ := jroot_contract m hm
  have hK : 1 ≤ 12 * C := by linarith
  have hlK := Real.log_nonneg hK
  refine ⟨2 * CS + CK + ((18 : ℕ) + Real.log (12 * C)), by push_cast; linarith, ?_⟩
  intro l _ E γ b n q H0 U p d hγ hγ1 hb hl hH hp hd hmb hℓ hq0 hqb hgap hlow hW hdet hnear hn
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 * CS + CK + ((18 : ℕ) + Real.log (12 * C)) := ⟨_, rfl⟩
  rw [← hC₀] at hn ⊢
  -- the first state
  have hdm : d.m = 1 / γ := hd ▸ (jroot_data H0 E γ p).1
  have hdβ : d.β = remVar γ p.2 := hd ▸ (jroot_data H0 E γ p).2
  obtain ⟨hroot, hG⟩ := jroot_state hH hγ hp
  rw [← hd, ← hdβ] at hroot hG
  have hβ : 0 < d.β := by rw [hdβ]; exact mul_pos hγ (Real.exp_pos _)
  have hm1 : 1 ≤ d.m := by rw [hdm, le_div_iff₀ hγ]; linarith
  have hsymH := jroot_ham hH p.1
  have hGinv : d.G⁻¹ = fieldPencil (respHam' H0 p.1) E d.β d.ν := by
    rw [hG, nonsing_inv_nonsing_inv _ hroot.1]
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    rw [hG]; exact root_resolvent_symm hsymH.1 hsymH.2 hroot.1 z x
  have hνG : ∀ x, d.ν x = d.G x x := fun x => by
    have h1 := hroot.2.1 x
    rwa [← hG] at h1
  have hℓ0 : 0 < ellOf d := by linarith
  have w0 := fun x y : Site l => jroot_w hℓ0 m x y
  have hrow := jroot_row (by linarith) (HC l (ellOf d) hℓ) hm1 hmb hβ
  -- the frozen inverse
  obtain ⟨Gb, hGb⟩ : ∃ Gb, Gb = (d.G⁻¹ + diagonal fun x => (U x : ℂ))⁻¹ := ⟨_, rfl⟩
  have hGbi : Gb⁻¹ = d.G⁻¹ + diagonal fun x => (U x : ℂ) := by
    rw [hGb, nonsing_inv_nonsing_inv _ hdet]
  have hGbu : IsUnit Gb.det := by rw [hGb]; exact (isUnit_nonsing_inv_det_iff).2 hdet
  have hGbs : ∀ x z, Gb x z = Gb z x := by
    rw [hGb]
    refine jroot_symm_inv fun x z => ?_
    rw [Matrix.add_apply, Matrix.add_apply, jroot_symm_inv hGs x z, jroot_diag_symm _ x z]
  rw [← hGb] at hnear
  -- the numbers
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.exp (CS * b) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Real.exp (CK * b) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-n) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = e * (S * X ^ 7) := ⟨_, rfl⟩
  have hX27 : 27 / 10 ≤ X := by
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_le_exp.2 hb
    rw [hX]; linarith
  have hX0 : 0 < X := by linarith
  have hS1 : 1 ≤ S := hS ▸ Real.one_le_exp (by positivity)
  have hV1 : 1 ≤ V := hV ▸ Real.one_le_exp (by positivity)
  have hS0 : 0 < S := by linarith
  have hV0 : 0 < V := by linarith
  have he0 : 0 ≤ e := he ▸ (Real.exp_pos _).le
  have hM : 12 * C * X ^ 18 * S ^ 2 * V ≤ Real.exp (C₀ * b) := by
    have h1 := jroot_absorb hK hb 18
    have h2 : Real.exp (C₀ * b) =
        Real.exp (((18 : ℕ) + Real.log (12 * C)) * b) * S ^ 2 * V := by
      rw [hC₀, hS, hV, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [h2, hX]
    gcongr
  have heM : e * Real.exp (C₀ * b) = Real.exp (-n + C₀ * b) := by rw [he, Real.exp_add]
  have heM1 : e * Real.exp (C₀ * b) ≤ 1 := by
    rw [heM]; exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨n1, n2, ⟨n3, n4, n5⟩, n6, n7, n8⟩ := jroot_numbers hC hX27 hS1 hV1 he0
    ((mul_le_mul_of_nonneg_right hM he0).trans (by linarith)) ht
  have ht0 : 0 ≤ t := he0.trans n3
  have hSi : Real.exp (-(CS * b)) = 1 / S := by rw [Real.exp_neg, ← hS, one_div]
  have hVi : Real.exp (-(CK * b)) = 1 / V := by rw [Real.exp_neg, ← hV, one_div]
  have s1 : t ≤ Real.exp (-(CS * b)) := by rw [hSi, le_div_iff₀ hS0]; linarith
  have s2 : t ≤ Real.exp (-(CK * b)) := by rw [hVi, le_div_iff₀ hV0]; linarith
  rw [← he] at hnear
  have step := fun (v : Site l → ℂ) (hv : ∀ x, ‖v x‖ ≤ t) =>
    HS l d Gb b e t v hb he0 hm1 hmb hβ hℓ hW hGbu hGbs hnear (n3.trans s1) hv s1
  rw [← hS] at step
  -- the inverse of `1 − Q`
  have hXi : Real.exp (-b) = 1 / X := by rw [Real.exp_neg, ← hX, one_div]
  rw [← hX] at hl hrow
  rw [hXi] at hqb
  simp only [hXi] at hlow
  have hq1 : 0 < 1 - q := lt_of_lt_of_le (by positivity) hqb
  have hy0 : ∀ x, 0 < d.y x := fun x => lt_of_lt_of_le (by positivity) (hlow x)
  have hyd : ∀ x, d.y x = (d.ν x).im := fun x => rfl
  have hW' : WBound (ellOf d) m d.G X := by rw [hX]; exact hW
  have hinv : ∀ (f : Site l → ℂ) (s : ℝ), (∀ x, ‖f x - (analyticQ d.G d.β *ᵥ f) x‖ ≤ s) →
      ∀ x, ‖f x‖ ≤ 6 * X ^ 4 * s := by
    intro f s hf x
    have hs : 0 ≤ s := (norm_nonneg _).trans (hf x)
    have h1 := restart_supInverse (y := d.y) (r := X ^ 2) hy0 (fun x z => by
        have h2 : d.y x ≤ X := by
          rw [hyd, hνG]
          refine (Complex.im_le_norm _).trans ((hW' x x).trans_eq ?_)
          rw [jroot_w_self, mul_one]
        calc d.y x ≤ X := h2
          _ = X ^ 2 * (1 / X) := by field_simp
          _ ≤ X ^ 2 * d.y z := mul_le_mul_of_nonneg_left (hlow z) (by positivity))
      (fun x => by
        have h2 := jroot_absQ hsymH hβ.le hroot x
        rw [← hG] at h2
        simp only [hyd]
        exact h2.le) ⟨hq0, by linarith⟩ hgap hf x
    have h3 : 1 / (1 - q) ≤ X := by
      rw [div_le_iff₀ hq1]
      rwa [div_le_iff₀ hX0, mul_comm] at hqb
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hs)
    calc 3 * X ^ 2 * (1 + Real.log l) / (1 - q)
        = 3 * X ^ 2 * (1 + Real.log l) * (1 / (1 - q)) := by ring
      _ ≤ 3 * X ^ 2 * (X + X) * X := by
          have h4 : 0 ≤ 1 / (1 - q) := by positivity
          have h5 : 1 + Real.log l ≤ X + X := by linarith
          gcongr
      _ = 6 * X ^ 4 := by ring
  -- the fixed point
  obtain ⟨v, hv, hfix⟩ := jroot_fixed (Q := analyticQ d.G d.β) (s := S * (e + t ^ 2))
    (L := V * (e + t)) ht0 hinv
    (F := fun v x => (Gb⁻¹ - (d.β : ℂ) • diagonal v)⁻¹ x x - d.G x x -
      (analyticQ d.G d.β *ᵥ v) x)
    (fun v hv x => (step v hv).2.2 x) n1
    (fun v v' hv hv' δ hδ x => by
      have h1 := HK l d Gb b e t δ v v' hb he0 hm1 hmb hβ hℓ hW hGbu hGbs hnear (n3.trans s2) hv
        hv' s2 hδ x
      rwa [← hV] at h1) n2
  obtain ⟨u1, w1, -⟩ := step v hv
  obtain ⟨A, hA⟩ : ∃ A, A = (Gb⁻¹ - (d.β : ℂ) • diagonal v)⁻¹ := ⟨_, rfl⟩
  have hAv : ∀ x, (d.ν + v) x = A x x := fun x => by
    have h1 := hfix x
    rw [← hA] at h1
    rw [Pi.add_apply, hνG]
    linear_combination h1
  obtain ⟨η, hη⟩ : ∃ η, η = CS * e + S * t := ⟨_, rfl⟩
  rw [← hA, ← hη] at w1
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη1 : η ≤ 2 * (S * t) := by
    have h1 : CS ≤ S := by
      have h2 := Real.add_one_le_exp (CS * b)
      have h3 : CS * 1 ≤ CS * b := mul_le_mul_of_nonneg_left hb (by linarith)
      rw [hS]; linarith
    have h4 : CS * e ≤ S * t := mul_le_mul h1 n3 he0 hS0.le
    rw [hη]; linarith
  -- the pencil of the new matrix
  have hpen : fieldPencil (respHam' (H0 + diagonal fun x => (U x : ℂ)) p.1) E (remVar γ p.2)
      (d.ν + v) = Gb⁻¹ - (d.β : ℂ) • diagonal v := by
    rw [← hdβ, jroot_pencil, ← hGinv, ← hGbi]
  have hgapped : IsGappedRoot (respHam' (H0 + diagonal fun x => (U x : ℂ)) p.1) E (remVar γ p.2)
      (q + 3 * X * η * (C * X)) (d.ν + v) := by
    refine ⟨⟨by rw [hpen]; exact u1, fun x => by rw [hpen, ← hA]; exact hAv x, fun x => ?_⟩,
      by positivity, ?_, ?_⟩
    · have h1 : -t ≤ (v x).im := by
        have h2 := (abs_le.1 (Complex.abs_im_le_norm (v x))).1
        linarith [hv x]
      have h3 : 2 * t ≤ 1 / X := by rw [le_div_iff₀ hX0]; linarith
      have h4 := hlow x
      have h5 : 0 < 1 / X := by positivity
      rw [Pi.add_apply, Complex.add_im, ← hyd]
      linarith
    · have h1 : 3 * X * η * (C * X) ≤ 1 / 2 * (1 / X) := by
        rw [mul_one_div, le_div_iff₀ hX0]
        calc 3 * X * η * (C * X) * X = 3 * C * X ^ 3 * η := by ring
          _ ≤ 3 * C * X ^ 3 * (2 * (S * t)) := by gcongr
          _ = 6 * C * X ^ 3 * (S * t) := by ring
          _ ≤ 1 / 2 := n7
      have h2 : 0 < 1 / X := by positivity
      linarith
    · rw [hpen, ← hA, ← hdβ]
      have hτ : ∀ x : Site l, ∑ z, d.β * (3 * X * η * jumpW (ellOf d) m x z) ≤
          3 * X * η * (C * X) := fun x => by
        calc _ = 3 * X * η * (d.β * ∑ z, jumpW (ellOf d) m x z) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hrow x) (by positivity)
      refine jroot_gap hq0 (by positivity) hgap
        (K := fun x z => d.β * (3 * X * η * jumpW (ellOf d) m x z)) (fun x z => ?_) hτ
        fun z => ?_
      · unfold analyticQ
        rw [Matrix.of_apply, Matrix.of_apply, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hβ.le, sq (A x z)]
        exact mul_le_mul_of_nonneg_left (jroot_prod hη0 (by linarith) (w0 x z) (w1 x z) (w1 x z)
          (hW' x z)) hβ.le
      · simp only [jroot_w_comm (ellOf d) m _ z]
        exact hτ z
  -- the second state
  have hsym' := jroot_realSym hH U
  obtain ⟨hp', hfield⟩ := rootField_eq' hsym' hgapped hγ
  obtain ⟨hdm', hdβ'⟩ := jroot_data (H0 + diagonal fun x => (U x : ℂ)) E γ p
  obtain ⟨hroot', hG'⟩ := jroot_state hsym' hγ hp'
  have hν' : (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p).ν = d.ν + v :=
    positiveRoot_unique (jroot_ham hsym' p.1).1 (jroot_ham hsym' p.1).2 (hdβ ▸ hβ)
      ⟨hgapped.2.1, hgapped.2.2.1⟩ hgapped.1 hgapped.2.2.2 hroot'
  have hGA : (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p).G = A := by
    rw [hG', hν', hpen, ← hA]
  refine ⟨hp', ⟨hdm'.trans hdm.symm, hdβ'.trans hdβ.symm, ⟨hb, (Real.exp_pos _).le⟩, ⟨hm1, hmb⟩,
    ⟨hβ, hℓ⟩, fun x => by rw [hXi]; exact hlow x, fun x => ⟨hνG x, ?_⟩, hW, fun x y => ?_⟩⟩
  · rw [hν', hGA]; exact hAv x
  · rw [hGA]
    refine (w1 x y).trans (mul_le_mul_of_nonneg_right ?_ (w0 x y).1.le)
    rw [← heM]
    exact hη1.trans (n8.trans (mul_le_mul_of_nonneg_left hM he0))

/-- The root of the new matrix is unique, so the root of §35.3 [sub:compress-4] is the one that the
next leg reads. -/
theorem jump_unique {E γ q : ℝ} {H0 : Matrix (Site l) (Site l) ℂ} {U : Site l → ℝ}
    {p : (Site l → ℝ) × ℝ} (hγ : 0 < γ) (hH : RealSym H0)
    (hp : p ∈ rootDomain' (H0 + diagonal fun x => (U x : ℂ)) E γ) (hq : 0 ≤ q ∧ q < 1)
    (hgap : AnalyticGap (analyticQ (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p).G
      (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p).β) q) {ν' : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' (H0 + diagonal fun x => (U x : ℂ)) p.1) E (remVar γ p.2) ν') :
    ν' = (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p).ν := by
  obtain ⟨h1, h2⟩ := jroot_state (jroot_realSym hH U) hγ hp
  have h3 := jroot_ham (jroot_realSym hH U) p.1
  rw [h2, (jroot_data _ E γ p).2] at hgap
  exact positiveRoot_unique h3.1 h3.2 (mul_pos hγ (Real.exp_pos _)) hq h1 hgap hν

/-- (35.14) [eq:I15]: the changes of `ν`, of `y` and of `log y`. -/
theorem jump_field {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (hε : Real.exp b * ε ≤ 1 / 2) (x : Site l) :
    ‖d'.ν x - d.ν x‖ ≤ ε ∧ |d'.y x / d.y x - 1| ≤ Real.exp b * ε ∧
      |Real.log (d'.y x) - Real.log (d.y x)| ≤ 2 * (Real.exp b * ε) := by
  have hX := Real.exp_pos b
  have hlow : 1 / Real.exp b ≤ d.y x := by
    have h1 := H.low x
    rwa [Real.exp_neg, ← one_div] at h1
  have hy : 0 < d.y x := lt_of_lt_of_le (by positivity) hlow
  have h1 : ‖d'.ν x - d.ν x‖ ≤ ε := by
    have h2 := H.near x x
    rwa [jroot_w_self, mul_one, Matrix.sub_apply, ← (H.diag x).1, ← (H.diag x).2] at h2
  have h3 : |d'.y x - d.y x| ≤ ε := by
    have h4 : d'.y x - d.y x = (d'.ν x - d.ν x).im := by
      unfold RespData.y; rw [Complex.sub_im]
    rw [h4]
    exact (Complex.abs_im_le_norm _).trans h1
  have h5 : |d'.y x / d.y x - 1| ≤ Real.exp b * ε := by
    have h6 : d'.y x / d.y x - 1 = (d'.y x - d.y x) / d.y x := by field_simp
    rw [h6, abs_div, abs_of_pos hy, div_le_iff₀ hy]
    have h7 : 1 ≤ Real.exp b * d.y x := by
      rwa [div_le_iff₀ hX, mul_comm] at hlow
    calc |d'.y x - d.y x| ≤ ε * 1 := by linarith
      _ ≤ ε * (Real.exp b * d.y x) := mul_le_mul_of_nonneg_left h7 H.range.2
      _ = _ := by ring
  refine ⟨h1, h5, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = d'.y x / d.y x := ⟨_, rfl⟩
  rw [← hr] at h5
  obtain ⟨h6, h7⟩ := abs_le.1 h5
  have hr0 : 0 < r := by linarith
  have hy' : d'.y x = r * d.y x := by rw [hr, div_mul_cancel₀ _ hy.ne']
  rw [hy', Real.log_mul hr0.ne' hy.ne', add_sub_cancel_right, abs_le]
  constructor
  · have h8 := Real.one_sub_inv_le_log_of_pos hr0
    have h9 : r⁻¹ ≤ 1 + 2 * (Real.exp b * ε) := by
      have h10 : 0 ≤ Real.exp b * ε := mul_nonneg hX.le H.range.2
      rw [inv_eq_one_div, div_le_iff₀ hr0]
      nlinarith
    linarith
  · have h8 := Real.log_le_sub_one_of_pos hr0
    have h10 : 0 ≤ Real.exp b * ε := mul_nonneg hX.le H.range.2
    linarith

end AndersonEdge
