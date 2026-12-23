module

public import Anderson2D.Transmission.PairMoment

/-!
# Probe removal

The probed entry `S^γ_{ij} = 2iγF_{ij}/det(I - iγF)` of Section 46.2, the Green moments as lower
integrals, the removal of the probe by Hölder and (46.17), the interpolation of moments, and
`greenBound` from a bound on the moment of order `1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Matrix

noncomputable section

namespace Anderson2D.Transmission

variable {l : ℕ} [NeZero l]

/-- The probed entry `S^γ_{ij} = 2iγF_{ij}/det(I - iγF)` of Section 46.2 [step:KC5]. -/
def probedEntry (M E γ : ℝ) (i j : Site l) (ω : Site l → ℝ) : ℂ :=
  2 * Complex.I * γ * pairBlock M E i j ω 0 1 /
    (1 - (Complex.I * γ) • pairBlock M E i j ω).det

/-- `E|(H_l - E)^{-1}_{yx}|^s` as a lower integral. -/
def greenMoment (M E s : ℝ) (x y : Site l) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (‖(pencil M E ω)⁻¹ y x‖ ^ s) ∂noiseLaw l

/-- The `2 × 2` identity `((I - iγF)^{-1}F)_{01} = F_{01}/det(I - iγF)` behind
`S^γ_{ij} = 2iγF_{ij}/det(I - iγF)` (§46.2 [step:KC5]). -/
theorem probe_identity (F : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℂ) :
    ((1 - (Complex.I * γ) • F)⁻¹ * F) 0 1 = F 0 1 / (1 - (Complex.I * γ) • F).det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  field_simp
  ring

/-! ### Measurability -/

/-- Every entry of the inverse of the pencil is a measurable function of the potential. -/
private lemma probe_measurable_resolvent (M E : ℝ) (x y : Site l) :
    Measurable fun ω : Site l → ℝ => (pencil M E ω)⁻¹ x y := by
  have hc : Continuous fun ω : Site l → ℝ => pencil M E ω := by
    unfold pencil hamiltonian
    refine (continuous_const.add (Continuous.matrix_diagonal ?_)).sub continuous_const
    exact continuous_pi fun z => Complex.continuous_ofReal.comp (by fun_prop)
  have heq : (fun ω : Site l → ℝ => (pencil M E ω)⁻¹ x y) =
      fun ω => (pencil M E ω).det⁻¹ * (pencil M E ω).adjugate x y := by
    funext ω
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [heq]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem x y).measurable

/-- The powers of the entrywise norm of the pair block are measurable. -/
private lemma probe_measurable_pairNorm (M E v : ℝ) (x y : Site l) :
    Measurable fun ω : Site l → ℝ => pairNorm (pairBlock M E x y ω) ^ v := by
  refine Measurable.pow_const ?_ v
  unfold pairNorm
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    (probe_measurable_resolvent M E _ _).norm

/-- The probe determinant `det(I - iγF)` of the pair block is measurable. -/
private lemma probe_measurable_det (M E γ : ℝ) (i j : Site l) :
    Measurable fun ω : Site l → ℝ => (1 - (Complex.I * γ) • pairBlock M E i j ω).det := by
  have h : ∀ a b, Measurable fun ω : Site l → ℝ =>
      (1 - (Complex.I * γ) • pairBlock M E i j ω) a b := fun a b => by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.sub ((probe_measurable_resolvent M E _ _).const_mul _)
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- The probed entry is measurable. -/
private lemma probe_measurable_probedEntry (M E γ : ℝ) (i j : Site l) :
    Measurable fun ω : Site l → ℝ => probedEntry M E γ i j ω :=
  ((probe_measurable_resolvent M E _ _).const_mul _).div (probe_measurable_det M E γ i j)

/-! ### Moments of the pair block -/

/-- (46.17) [eq:KC18] integrated over the whole potential: the moment of order `v < 1` of the
entrywise norm of the pair block is at most `C_v M^{v/2}`. -/
private lemma probe_pairNorm_moment {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ (E : ℝ) (l : ℕ) [NeZero l] (x y : Site l),
      ∫⁻ ω, ENNReal.ofReal (pairNorm (pairBlock M E x y ω) ^ v) ∂noiseLaw l ≤
        ENNReal.ofReal (C * M ^ (v / 2)) := by
  obtain ⟨C, hC, h⟩ := pair_fracMoment hv0 hv1
  refine ⟨C, hC, fun M hM E l _ x y => ?_⟩
  have := noiseLaw_isProbabilityMeasure (l := l)
  rw [← lintegral_resampleTwo x y (probe_measurable_pairNorm M E v x y).ennreal_ofReal]
  refine (lintegral_mono_ae ((h M hM E l x y).mono fun ω hω => hω.2)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The moment of order `v < 1` of every Green function entry is at most `C_v M^{v/2}`. -/
private lemma probe_greenMoment_le {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ (E : ℝ) (l : ℕ) [NeZero l] (x y : Site l),
      greenMoment M E v x y ≤ ENNReal.ofReal (C * M ^ (v / 2)) := by
  obtain ⟨C, hC, h⟩ := probe_pairNorm_moment hv0 hv1
  refine ⟨C, hC, fun M hM E l _ x y => le_trans (lintegral_mono fun ω => ?_) (h M hM E l x y)⟩
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hv0.le)
  have h10 : pairBlock M E x y ω 1 0 = (pencil M E ω)⁻¹ y x := rfl
  rw [← h10]
  exact (Finset.single_le_sum (f := fun b => ‖pairBlock M E x y ω 1 b‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ 0)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖pairBlock M E x y ω a b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ 1))

/-! ### The probe determinant -/

/-- The pair block is Hermitian. -/
private lemma probe_pairBlock_isHermitian (M E : ℝ) (x y : Site l) (ω : Site l → ℝ) :
    (pairBlock M E x y ω).IsHermitian := by
  have h : (pencil M E ω).IsHermitian :=
    (hamiltonian_isHermitian M ω).sub
      (Matrix.isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  exact h.inv.submatrix ![x, y]

/-- For a Hermitian `2 × 2` block and real `γ`, the probe determinant has modulus at least `1`
and at least `2|γ||F_{01}|`. -/
private lemma probe_det_bounds {F : Matrix (Fin 2) (Fin 2) ℂ} (hF : F.IsHermitian) (γ : ℝ) :
    1 ≤ ‖(1 - (Complex.I * γ) • F).det‖ ∧
      2 * |γ| * ‖F 0 1‖ ≤ ‖(1 - (Complex.I * γ) • F).det‖ := by
  have h00 : (F 0 0).im = 0 := Complex.conj_eq_iff_im.1 (hF.apply 0 0)
  have h11 : (F 1 1).im = 0 := Complex.conj_eq_iff_im.1 (hF.apply 1 1)
  have h10 : F 1 0 = starRingEnd ℂ (F 0 1) := (hF.apply 1 0).symm
  set a := (F 0 0).re with ha
  set d := (F 1 1).re with hd
  set p := (F 0 1).re with hp
  set q := (F 0 1).im with hq
  have hdet : (1 - (Complex.I * γ) • F).det =
      ((1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2)) : ℝ) : ℂ) -
        ((γ * (a + d) : ℝ) : ℂ) * Complex.I := by
    rw [Matrix.det_fin_two]
    apply Complex.ext <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, h10, h00, h11, ← ha, ← hd, ← hp, ← hq,
        -Complex.ofReal_pow] <;> ring
  have hsq : ‖(1 - (Complex.I * γ) • F).det‖ ^ 2 =
      (1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 + (γ * (a + d)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hdet]
    simp [-Complex.ofReal_pow]
    ring
  have hb : ‖F 0 1‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hp, ← hq]
    ring
  constructor
  · refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    have hid : (1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 + (γ * (a + d)) ^ 2 =
        1 + (γ * a) ^ 2 + (γ * d) ^ 2 + 2 * (γ * p) ^ 2 + 2 * (γ * q) ^ 2 +
          (γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 := by ring
    rw [hsq, hid]
    nlinarith [sq_nonneg (γ * a), sq_nonneg (γ * d), sq_nonneg (γ * p), sq_nonneg (γ * q),
      sq_nonneg (γ ^ 2 * (a * d - (p ^ 2 + q ^ 2)))]
  · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    have hid : (1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 + (γ * (a + d)) ^ 2 =
        4 * γ ^ 2 * (p ^ 2 + q ^ 2) + (1 + γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 +
          (γ * (a - d)) ^ 2 := by ring
    rw [mul_pow, mul_pow, sq_abs, hsq, hb, hid]
    nlinarith [sq_nonneg (1 + γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))), sq_nonneg (γ * (a - d))]

/-- `|det(I - iγF)| ≤ (1 + γ pairNorm F)^2` for `γ ≥ 0`. -/
private lemma probe_det_le (F : Matrix (Fin 2) (Fin 2) ℂ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖(1 - (Complex.I * γ) • F).det‖ ≤ (1 + γ * pairNorm F) ^ 2 := by
  have hc : ‖Complex.I * (γ : ℂ)‖ = γ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hγ]
  have hp : pairNorm F = ‖F 0 0‖ + ‖F 0 1‖ + (‖F 1 0‖ + ‖F 1 1‖) := by
    simp [pairNorm, Fin.sum_univ_two]
  have hdet : (1 - (Complex.I * γ) • F).det =
      (1 - Complex.I * γ * F 0 0) * (1 - Complex.I * γ * F 1 1) -
        (Complex.I * γ * F 0 1) * (Complex.I * γ * F 1 0) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have h1 : ∀ z : ℂ, ‖1 - Complex.I * γ * z‖ ≤ 1 + γ * ‖z‖ := fun z =>
    (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_mul, hc])
  have h2 : ∀ z : ℂ, ‖Complex.I * γ * z‖ = γ * ‖z‖ := fun z => by rw [norm_mul, hc]
  have h00 : 0 ≤ γ * ‖F 0 0‖ := mul_nonneg hγ (norm_nonneg _)
  have h01 : 0 ≤ γ * ‖F 0 1‖ := mul_nonneg hγ (norm_nonneg _)
  have h10 : 0 ≤ γ * ‖F 1 0‖ := mul_nonneg hγ (norm_nonneg _)
  have h11 : 0 ≤ γ * ‖F 1 1‖ := mul_nonneg hγ (norm_nonneg _)
  rw [hdet, hp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, h2, h2]
  refine (add_le_add (mul_le_mul (h1 _) (h1 _) (norm_nonneg _) (by linarith)) le_rfl).trans ?_
  nlinarith [mul_nonneg h00 h11, mul_nonneg h01 h10, mul_nonneg h00 h01, mul_nonneg h00 h10,
    mul_nonneg h01 h11, mul_nonneg h10 h11, sq_nonneg (γ * ‖F 0 0‖), sq_nonneg (γ * ‖F 0 1‖),
    sq_nonneg (γ * ‖F 1 0‖), sq_nonneg (γ * ‖F 1 1‖)]

/-- The modulus of the probed entry, for `γ > 0`. -/
private lemma probe_norm_probedEntry (M E : ℝ) {γ : ℝ} (hγ : 0 < γ) (i j : Site l)
    (ω : Site l → ℝ) :
    ‖probedEntry M E γ i j ω‖ = 2 * γ * ‖pairBlock M E i j ω 0 1‖ /
      ‖(1 - (Complex.I * γ) • pairBlock M E i j ω).det‖ := by
  rw [probedEntry, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hγ.le, Complex.norm_ofNat, mul_one]

/-- The `p`-th power of the `ℝ≥0∞` image of a real power. -/
private lemma probe_ofReal_rpow {t : ℝ} (ht : 0 ≤ t) (s : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (t ^ s) ^ p = ENNReal.ofReal (t ^ (s * p)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht _) hp, ← Real.rpow_mul ht]

/-! ### Probe removal, interpolation and `greenBound` -/

/-- The probe removal of Section 46.2 [step:KC5]: with `γ = N^{-2}`, a bound `a` on
`E|S^γ_{ij}|^{1/2}` gives `E|F_{ij}|^{1/8} ≤ C N^{1/4} a^{1/4} (1 + N^{-2/3} M^{1/6})^{3/4}`, by
Hölder with exponents `4, 4/3` and (46.17) [eq:KC18] at `v = 1/3`. -/
theorem probe_removal :
    ∃ C : ℝ, 0 < C ∧ ∀ M E : ℝ, 0 < M → ∀ (N : ℕ) [NeZero N] (i j : Site N) (a : ℝ), 0 ≤ a →
      ∫⁻ ω, ENNReal.ofReal (‖probedEntry M E ((N : ℝ) ^ (-(2 : ℝ))) i j ω‖ ^ (1 / 2 : ℝ))
          ∂noiseLaw N ≤ ENNReal.ofReal a →
      greenMoment M E (1 / 8) j i ≤ ENNReal.ofReal (C * (N : ℝ) ^ (1 / 4 : ℝ) *
        a ^ (1 / 4 : ℝ) * (1 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₃, hC₃, hpair⟩ :=
    probe_pairNorm_moment (v := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨(2 : ℝ) ^ (-(1 / 8 : ℝ)) * max 1 C₃ ^ (3 / 4 : ℝ), by positivity, ?_⟩
  intro M E hM N _ i j a ha hS
  have := noiseLaw_isProbabilityMeasure (l := N)
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set γ : ℝ := (N : ℝ) ^ (-(2 : ℝ)) with hγdef
  have hγ : 0 < γ := Real.rpow_pos_of_pos hN _
  set x : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  set D : (Site N → ℝ) → ℂ := fun ω => (1 - (Complex.I * γ) • pairBlock M E i j ω).det with hD
  set f : (Site N → ℝ) → ENNReal := fun ω =>
    ENNReal.ofReal (‖probedEntry M E γ i j ω‖ ^ (1 / 8 : ℝ)) with hf
  set g : (Site N → ℝ) → ENNReal := fun ω => ENNReal.ofReal (‖D ω‖ ^ (1 / 8 : ℝ)) with hg
  have hfm : Measurable f :=
    ((probe_measurable_probedEntry M E γ i j).norm.pow_const _).ennreal_ofReal
  have hgm : Measurable g := ((probe_measurable_det M E γ i j).norm.pow_const _).ennreal_ofReal
  -- the entry is recovered from the probed entry and the determinant
  have hpt : ∀ ω, ENNReal.ofReal (‖(pencil M E ω)⁻¹ i j‖ ^ (1 / 8 : ℝ)) =
      ENNReal.ofReal ((2 * γ) ^ (-(1 / 8 : ℝ))) * (f * g) ω := by
    intro ω
    have hD1 : 1 ≤ ‖D ω‖ :=
      (probe_det_bounds (probe_pairBlock_isHermitian M E i j ω) γ).1
    have hF : ‖(pencil M E ω)⁻¹ i j‖ =
        (2 * γ)⁻¹ * (‖probedEntry M E γ i j ω‖ * ‖D ω‖) := by
      have h01 : pairBlock M E i j ω 0 1 = (pencil M E ω)⁻¹ i j := rfl
      have hD0 : ‖D ω‖ ≠ 0 := (one_pos.trans_le hD1).ne'
      rw [probe_norm_probedEntry M E hγ, h01, div_mul_cancel₀ _ hD0,
        inv_mul_cancel_left₀ (by positivity)]
    rw [Pi.mul_apply, hf, hg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hF,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfp : ∫⁻ ω, f ω ^ (4 : ℝ) ∂noiseLaw N ≤ ENNReal.ofReal a := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hS
    rw [hf, probe_ofReal_rpow (norm_nonneg _) _ (by norm_num)]
    norm_num
  -- the determinant has a moment of order 1/6
  have hγ3 : γ ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [hγdef, ← Real.rpow_mul hN.le]
    norm_num
  have hdetpt : ∀ ω, g ω ^ (4 / 3 : ℝ) ≤ 1 + ENNReal.ofReal (γ ^ (1 / 3 : ℝ)) *
      ENNReal.ofReal (pairNorm (pairBlock M E i j ω) ^ (1 / 3 : ℝ)) := by
    intro ω
    have hp0 : 0 ≤ pairNorm (pairBlock M E i j ω) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [hg, probe_ofReal_rpow (norm_nonneg _) _ (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg hp0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 0 ≤ γ * pairNorm (pairBlock M E i j ω) := mul_nonneg hγ.le hp0
    calc ‖D ω‖ ^ (1 / 8 * (4 / 3) : ℝ)
        ≤ ((1 + γ * pairNorm (pairBlock M E i j ω)) ^ 2) ^ (1 / 8 * (4 / 3) : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) (probe_det_le _ hγ.le) (by norm_num)
      _ = (1 + γ * pairNorm (pairBlock M E i j ω)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ 1 ^ (1 / 3 : ℝ) + (γ * pairNorm (pairBlock M E i j ω)) ^ (1 / 3 : ℝ) :=
          Real.rpow_add_le_add_rpow zero_le_one hy (by norm_num) (by norm_num)
      _ = 1 + γ ^ (1 / 3 : ℝ) * pairNorm (pairBlock M E i j ω) ^ (1 / 3 : ℝ) := by
          rw [Real.one_rpow, Real.mul_rpow hγ.le hp0]
  have hgq : ∫⁻ ω, g ω ^ (4 / 3 : ℝ) ∂noiseLaw N ≤ ENNReal.ofReal (1 + C₃ * x) := by
    refine (lintegral_mono hdetpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add le_rfl (mul_le_mul' le_rfl (hpair M hM E N i j))).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add zero_le_one (by positivity), hγ3, hx]
    congr 1
    rw [show (1 / 3 / 2 : ℝ) = 1 / 6 by norm_num]
    ring
  have hholder : ∫⁻ ω, (f * g) ω ∂noiseLaw N ≤
      ENNReal.ofReal (a ^ (1 / 4 : ℝ) * (1 + C₃ * x) ^ (3 / 4 : ℝ)) := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hfm.aemeasurable hgm.aemeasurable).trans ?_
    rw [show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num,
      ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
      ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 1 + C₃ * x) (by norm_num)]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hfp (by norm_num))
      (ENNReal.rpow_le_rpow hgq (by norm_num))
  unfold greenMoment
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hholder).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (2 * γ) ^ (-(1 / 8 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow zero_le_two hγ.le, hγdef, ← Real.rpow_mul hN.le]
    norm_num
  have hmax : (1 + C₃ * x) ^ (3 / 4 : ℝ) ≤
      max 1 C₃ ^ (3 / 4 : ℝ) * (1 + x) ^ (3 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have h1 := le_max_left 1 C₃
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 C₃) hx0
    linarith
  rw [hpow]
  calc (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) *
        (a ^ (1 / 4 : ℝ) * (1 + C₃ * x) ^ (3 / 4 : ℝ))
      ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) *
          (a ^ (1 / 4 : ℝ) * (max 1 C₃ ^ (3 / 4 : ℝ) * (1 + x) ^ (3 / 4 : ℝ))) := by gcongr
    _ = (2 : ℝ) ^ (-(1 / 8 : ℝ)) * max 1 C₃ ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
          a ^ (1 / 4 : ℝ) * (1 + x) ^ (3 / 4 : ℝ) := by ring

/-- The interpolation of Section 46.2 [step:KC5]: `1/2 = (2/5)(1/8) + (3/5)(3/4)` and Hölder
give `E|G|^{1/2} ≤ (E|G|^{1/8})^{2/5} (E|G|^{3/4})^{3/5}`. -/
theorem greenMoment_interpolate {M E a b : ℝ} {x y : Site l} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : greenMoment M E (1 / 8) x y ≤ ENNReal.ofReal a)
    (h2 : greenMoment M E (3 / 4) x y ≤ ENNReal.ofReal b) :
    greenMoment M E (1 / 2) x y ≤ ENNReal.ofReal (a ^ (2 / 5 : ℝ) * b ^ (3 / 5 : ℝ)) := by
  set G : (Site l → ℝ) → ℝ := fun ω => ‖(pencil M E ω)⁻¹ y x‖ with hG
  have hGm : Measurable G := (probe_measurable_resolvent M E y x).norm
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => norm_nonneg _
  set f : (Site l → ℝ) → ENNReal := fun ω => ENNReal.ofReal (G ω ^ (1 / 20 : ℝ)) with hf
  set g : (Site l → ℝ) → ENNReal := fun ω => ENNReal.ofReal (G ω ^ (9 / 20 : ℝ)) with hg
  have hfm : Measurable f := (hGm.pow_const _).ennreal_ofReal
  have hgm : Measurable g := (hGm.pow_const _).ennreal_ofReal
  have hpq : (5 / 2 : ℝ).HolderConjugate (5 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsplit : ∀ ω, ENNReal.ofReal (G ω ^ (1 / 2 : ℝ)) = (f * g) ω := fun ω => by
    rw [Pi.mul_apply, hf, hg, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hG0 ω) _),
      ← Real.rpow_add_of_nonneg (hG0 ω) (by norm_num) (by norm_num)]
    norm_num
  have hfp : ∫⁻ ω, f ω ^ (5 / 2 : ℝ) ∂noiseLaw l ≤ ENNReal.ofReal a := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h1
    rw [hf, probe_ofReal_rpow (hG0 ω) _ (by norm_num), hG]
    norm_num
  have hgq : ∫⁻ ω, g ω ^ (5 / 3 : ℝ) ∂noiseLaw l ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
    rw [hg, probe_ofReal_rpow (hG0 ω) _ (by norm_num), hG]
    norm_num
  change ∫⁻ ω, ENNReal.ofReal (G ω ^ (1 / 2 : ℝ)) ∂noiseLaw l ≤ _
  rw [lintegral_congr hsplit]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hfm.aemeasurable hgm.aemeasurable).trans ?_
  rw [show (1 / (5 / 2) : ℝ) = 2 / 5 by norm_num, show (1 / (5 / 3) : ℝ) = 3 / 5 by norm_num,
    ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
    ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hb (by norm_num)]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hfp (by norm_num))
    (ENNReal.rpow_le_rpow hgq (by norm_num))

/-- A bound on the lower integral `E|(H_l - v)^{-1}_{yx}|^{1/2}` with a nonnegative constant
gives `greenBound` (almost sure invertibility, integrability and the bound). -/
theorem greenBound_of_greenMoment {M v c C C₀ : ℝ} (hM : 0 < M) (hC : 0 ≤ C) {x y : Site l}
    (h : greenMoment M v (1 / 2) x y ≤ ENNReal.ofReal (C * Real.sqrt (Real.sqrt M) *
      Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v)))) :
    greenBound M v c C C₀ x y := by
  have hm : Measurable (greenHalf M v x y) :=
    (probe_measurable_resolvent M v y x).norm.sqrt
  have h0 : ∀ ω, 0 ≤ greenHalf M v x y ω := fun ω => Real.sqrt_nonneg _
  have heq : ∫⁻ ω, ENNReal.ofReal (greenHalf M v x y ω) ∂noiseLaw l =
      greenMoment M v (1 / 2) x y := by
    unfold greenHalf greenMoment
    simp_rw [Real.sqrt_eq_rpow]
  refine ⟨ae_isUnit_det_pencil hM v, ?_, ?_⟩
  · refine ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).2 ?_⟩
    rw [heq]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable, heq]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.exp_nonneg _)) h

/-- (46.17) [eq:KC18] integrated, `E|G_yx|^v ≤ C_v M^{v/2}` for `0 < v < 1`. -/
theorem greenMoment_le_uniform {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ (E : ℝ) (l : ℕ) [NeZero l] (x y : Site l),
      greenMoment M E v x y ≤ ENNReal.ofReal (C * M ^ (v / 2)) :=
  probe_greenMoment_le hv0 hv1

end Anderson2D.Transmission
