module

public import AndersonEdge.Removal.Caps
public import AndersonEdge.Removal.GaussReturn
public import AndersonEdge.Removal.TileInputs

/-!
# The reference side and the return to the Gaussian law

The pitch and the even reference side of §44.1 [inw:38.1], the translation that puts two sites off
the cores (§57), and the return to independent Gaussian potentials, §59.2 [sub:gaussian-2], for all
pairs of sites at distance at least `N/20`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

/-- An even integer within two of `100 √M` exists (§44.1 [inw:38.1]). -/
theorem exists_pitch {M : ℝ} (hM : 1 ≤ M) : ∃ P : ℕ, 0 < P ∧ IsPitch M P := by
  have h1 : 1 ≤ √M := Real.one_le_sqrt.2 hM
  have h2 := Nat.le_ceil (50 * √M)
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ 50 * √M by positivity)
  refine ⟨2 * ⌈50 * √M⌉₊, ?_, even_two_mul _, ?_⟩
  · have : 0 < ⌈50 * √M⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  · push_cast
    rw [abs_le]
    constructor <;> linarith

/-- The reference side `N = P_*⌈e^{C_NK}/P_*⌉` of §44.1 [inw:38.1] is even and lies between
`e^{C_NK}` and `2e^{C_NK}`, and `√M` is at most `e^{K/2}`. -/
theorem pitch_side {M E CN : ℝ} (hM : 1 < M) (hE : |E| ≤ 4) (hCN : 500 ≤ CN)
    (hK : 8 ≤ edgeScale M E) {P m : ℕ} (hP : IsPitch M P) (hP0 : 0 < P)
    (hm : m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊) :
    Even (P * m) ∧ Real.exp (CN * edgeScale M E) ≤ (P * m : ℕ) ∧
      ((P * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * edgeScale M E) ∧
      √M ≤ Real.exp (edgeScale M E / 2) := by
  set K := edgeScale M E with hKdef
  have hM0 : 0 < M := by linarith
  have hMK : √M ≤ Real.exp (K / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM0]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ M * (4 - |E|) := mul_nonneg hM0.le (by linarith)
    rw [hKdef]; unfold edgeScale; linarith
  have hPK : (P : ℝ) ≤ Real.exp (CN * K) := by
    have h1 := (abs_le.1 hP.2).2
    have h2 : (1 : ℝ) ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
    have h3 : (102 : ℝ) ≤ Real.exp (13 * K) := by linarith [Real.add_one_le_exp (13 * K)]
    calc (P : ℝ) ≤ 102 * Real.exp (K / 2) := by linarith
      _ ≤ Real.exp (13 * K) * Real.exp (K / 2) := by gcongr
      _ = Real.exp (13 * K + K / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have h1 := Nat.le_ceil (Real.exp (CN * K) / P)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (CN * K) / P by positivity)
  have h3 : (P : ℝ) * (Real.exp (CN * K) / P) = Real.exp (CN * K) := by field_simp
  rw [← hm] at h1 h2
  refine ⟨hP.1.mul_right m, ?_, ?_, hMK⟩ <;> push_cast <;> nlinarith

/-- Two sites have a common translate off the cores of radius `⌈8√M⌉` of the tiles of pitch `P_*`
(§57): among three translates in the first coordinate each site excludes at most one. -/
theorem exists_offCore_edge {M : ℝ} (hM : 1 ≤ M) {P m : ℕ} [NeZero P] [NeZero m]
    (hP : IsPitch M P) (i j : Site (P * m * 1)) : ∃ w : Site (P * m * 1),
      tilePos P 1 m (i + w) ∉ tileSquare P 1 ⌈8 * √M⌉₊ ∧
      tilePos P 1 m (j + w) ∉ tileSquare P 1 ⌈8 * √M⌉₊ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈8 * √M⌉₊ := ⟨_, rfl⟩
  rw [← hr]
  have hsize : 6 * r + 2 < P := by
    have h1 : 1 ≤ √M := Real.one_le_sqrt.2 hM
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 8 * √M by positivity)
    rw [← hr] at h2
    have h3 := (abs_le.1 hP.2).1
    have h4 : ((6 * r + 2 : ℕ) : ℝ) < P := by push_cast; linarith
    exact_mod_cast h4
  have hPe : P / 2 * 2 = P := Nat.div_mul_cancel (even_iff_two_dvd.1 hP.1)
  have hP0 : 0 < P * 1 := by omega
  have hdvd : P * 1 ∣ P * m * 1 := ⟨m, by ring⟩
  have hpos : ∀ (x : Site (P * m * 1)) (t : ℕ), t < P →
      ((tilePos P 1 m (x + ((t : ZMod (P * m * 1)), 0))).1 : ℕ) =
        if x.1.val % (P * 1) + t < P then x.1.val % (P * 1) + t
        else x.1.val % (P * 1) + t - P := by
    intro x t ht
    have h0 := Nat.mod_lt x.1.val hP0
    have h1 : ((tilePos P 1 m (x + ((t : ZMod (P * m * 1)), 0))).1 : ℕ) =
        (x.1.val + t) % (P * 1) := by
      simp only [tilePos, Prod.fst_add, Fin.val_ofNat]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
        Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]
    rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show t < P * 1 by omega)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hctr : ((tileCtr P 1).1 : ℕ) = P / 2 := by
    simp only [tileCtr, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hin : ∀ (x : Site (P * m * 1)) (t : ℕ), t < P →
      tilePos P 1 m (x + ((t : ZMod (P * m * 1)), 0)) ∈ tileSquare P 1 r →
      P / 2 ≤ (if x.1.val % (P * 1) + t < P then x.1.val % (P * 1) + t
        else x.1.val % (P * 1) + t - P) + r ∧
      (if x.1.val % (P * 1) + t < P then x.1.val % (P * 1) + t
        else x.1.val % (P * 1) + t - P) ≤ P / 2 + r := by
    intro x t ht h
    have h1 := h.1
    rw [← hpos x t ht]
    have h2 := abs_le.1 h1
    have h3 : (((tileCtr P 1).1 : ℕ) : ℤ) = ((P / 2 : ℕ) : ℤ) := by rw [hctr]
    rw [h3] at h2
    omega
  have key : ∀ x : Site (P * m * 1), ∀ s t : ℕ, t < P → s + 2 * r < t → t + 2 * r < s + P →
      tilePos P 1 m (x + ((s : ZMod (P * m * 1)), 0)) ∈ tileSquare P 1 r →
      tilePos P 1 m (x + ((t : ZMod (P * m * 1)), 0)) ∉ tileSquare P 1 r := by
    intro x s t ht h1 h2 hs ht'
    have a1 := hin x s (by omega) hs
    have a2 := hin x t ht ht'
    have h0 := Nat.mod_lt x.1.val hP0
    split_ifs at a1 a2 <;> omega
  by_contra hcon
  push Not at hcon
  have hb : ∀ t : ℕ, tilePos P 1 m (i + ((t : ZMod (P * m * 1)), 0)) ∈ tileSquare P 1 r ∨
      tilePos P 1 m (j + ((t : ZMod (P * m * 1)), 0)) ∈ tileSquare P 1 r := by
    intro t
    by_cases h : tilePos P 1 m (i + ((t : ZMod (P * m * 1)), 0)) ∈ tileSquare P 1 r
    · exact Or.inl h
    · exact Or.inr (hcon _ h)
  have k1 := fun x => key x 0 (2 * r + 1) (by omega) (by omega) (by omega)
  have k2 := fun x => key x (2 * r + 1) (4 * r + 2) (by omega) (by omega) (by omega)
  have k3 := fun x => key x 0 (4 * r + 2) (by omega) (by omega) (by omega)
  rcases hb 0 with h1 | h1 <;> rcases hb (2 * r + 1) with h2 | h2 <;>
    rcases hb (4 * r + 2) with h3 | h3 <;>
    first
    | exact k1 _ h1 h2
    | exact k2 _ h2 h3
    | exact k3 _ h1 h3

/-- The matrix of the translated potential is the translated matrix. -/
private theorem edgeReturn_ham {l : ℕ} [NeZero l] (v : Site l → ℝ) (w : Site l) :
    torusHam l (fun x => v (x + w)) =
      (torusHam l v).submatrix (Equiv.addRight w) (Equiv.addRight w) := by
  ext x y
  have h : ∀ d : Site l, (y + w = x + w + d) = (y = x + d) := by
    intro d; rw [add_right_comm, add_left_inj]
  have h' : ∀ d : Site l, (y + w = x + w - d) = (y = x - d) := by
    intro d; rw [sub_eq_add_neg, sub_eq_add_neg, h]
  simp only [torusHam, Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply,
    Anderson2D.hopping, Matrix.of_apply, Equiv.coe_addRight, h, h', Matrix.diagonal_apply,
    add_left_inj]

/-- The scattering matrix of permuted data is the permuted scattering matrix. -/
private theorem edgeReturn_scat {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℝ)
    (b : Site l → ℝ) (E : ℝ) (e : Site l ≃ Site l) :
    scatMatrix (H.submatrix e e) (fun x => b (e x)) E 0 = (scatMatrix H b E 0).submatrix e e := by
  have hd : ∀ f : Site l → ℂ, Matrix.diagonal (fun x => f (e x)) =
      (Matrix.diagonal f).submatrix e e := fun f => (Matrix.submatrix_diagonal_equiv f e).symm
  have h1 : scatArg (H.submatrix e e) (fun x => b (e x)) E 0 =
      (scatArg H b E 0).submatrix e e := by
    ext x y
    simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  rw [scatMatrix, scatMatrix, scatResolvent_eq, scatResolvent_eq, h1, Matrix.inv_submatrix_equiv,
    hd fun x => ((Real.sqrt (b x) : ℝ) : ℂ), Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.injective.eq_iff]

/-- The Gaussian half moment of the entry between two probes does not change under a common
translation of the probes (§57, §59.2 [sub:gaussian-2]). -/
private theorem probeHalf_shift {l : ℕ} [NeZero l] (M γ E : ℝ) (i j w : Site l) :
    ∫ g, ‖scatMatrix (torusHam l fun x => g x / √M) (probeStr γ {i + w, j + w}) E 0
        (i + w) (j + w)‖ ^ (1 / 2 : ℝ) ∂noiseLaw l =
      ∫ g, ‖scatMatrix (torusHam l fun x => g x / √M) (probeStr γ {i, j}) E 0 i j‖ ^
        (1 / 2 : ℝ) ∂noiseLaw l := by
  have hmp : MeasurePreserving (fun (g : Site l → ℝ) x => g (x + w)) (noiseLaw l) (noiseLaw l) := by
    have h := measurePreserving_piCongrLeft (α := fun _ : Site l => ℝ)
      (fun _ => ProbabilityTheory.gaussianReal 0 1) (Equiv.addRight w).symm
    have e' : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.addRight w).symm) =
        fun (g : Site l → ℝ) x => g (x + w) := by
      funext g x
      have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site l => ℝ)
        (Equiv.addRight w).symm g ((Equiv.addRight w) x)
      simpa using h2
    rw [e'] at h
    exact h
  have hemb : MeasurableEmbedding fun (g : Site l → ℝ) x => g (x + w) := by
    have : (fun (g : Site l → ℝ) x => g (x + w)) =
        ⇑(MeasurableEquiv.arrowCongr' (Equiv.addRight w).symm (MeasurableEquiv.refl ℝ)) := by
      funext g x; simp [MeasurableEquiv.arrowCongr']
    rw [this]
    exact MeasurableEquiv.measurableEmbedding _
  rw [← hmp.integral_comp hemb fun g => ‖scatMatrix (torusHam l fun x => g x / √M)
    (probeStr γ {i, j}) E 0 i j‖ ^ (1 / 2 : ℝ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have h1 := edgeReturn_ham (fun x => g x / √M) w
  have h2 : (fun x => probeStr γ {i + w, j + w} ((Equiv.addRight w) x)) = probeStr γ {i, j} := by
    funext x
    simp [probeStr]
  have h3 := edgeReturn_scat (torusHam l fun x => g x / √M) (probeStr γ {i + w, j + w}) E
    (Equiv.addRight w)
  have h4 : scatMatrix (torusHam l fun x => g (x + w) / √M) (probeStr γ {i, j}) E 0 i j =
      scatMatrix (torusHam l fun x => g x / √M) (probeStr γ {i + w, j + w}) E 0
        (i + w) (j + w) := by
    have h5 := congrFun (congrFun h3 i) j
    rw [h2, ← h1, Matrix.submatrix_apply, Equiv.coe_addRight] at h5
    exact h5
  exact congrArg (fun z : ℂ => ‖z‖ ^ (1 / 2 : ℝ)) h4.symm

/-- The rows of §59.2 [sub:gaussian-2] with the cap `L₁ = N^{B₀+4}`: `e` is the accuracy
`e^{−a₀u}`, `g` the mass of the total shift outside its range and `ρ` the probability of the
cap. -/
private theorem edgeReturn_rows {B₀ Cg N m e g ρ sM : ℝ} (hB₀ : 1 ≤ B₀) (_hCg : 0 < Cg)
    (hN : 100 ≤ N) (hm0 : 0 ≤ m) (hm : m ≤ N) (he0 : 0 ≤ e) (he : e ≤ N ^ (-(4 * B₀ + 10)))
    (hg : g ≤ 6 * N ^ (-(B₀ + 4))) (hsM : 4 * Cg * sM ≤ N)
    (hρ : ρ ≤ Cg * N ^ (2 : ℕ) * sM / N ^ (B₀ + 4)) :
    1 ≤ N ^ (B₀ + 4) ∧ 2 * N ^ (B₀ + 4) * e ≤ 1 ∧
      m ^ 2 * (g + e) + ρ + (8 * N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * e) ^ (1 / 2 : ℝ) ≤
        N ^ (-(B₀ + 1)) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set Y := N ^ (-(B₀ + 1)) with hY
  have hY0 : 0 < Y := by positivity
  have hstep : N ^ (-(B₀ + 2)) = Y * N⁻¹ := by
    rw [hY, ← Real.rpow_neg_one, ← Real.rpow_add hN0]; congr 1; ring
  have hNinv : N⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hN
  have hsm : N ^ (-(B₀ + 2)) ≤ Y * (1 / 100) := by rw [hstep]; gcongr
  refine ⟨Real.one_le_rpow hN1 (by linarith), ?_, ?_⟩
  · calc 2 * N ^ (B₀ + 4) * e ≤ 2 * N ^ (B₀ + 4) * N ^ (-(4 * B₀ + 10)) := by gcongr
      _ = 2 * N ^ (-(3 * B₀ + 6)) := by
        rw [mul_assoc, ← Real.rpow_add hN0]; congr 2; ring
      _ ≤ 2 * N ^ (-1 : ℝ) := by
        gcongr
        linarith
      _ ≤ 1 := by rw [Real.rpow_neg_one]; linarith
  · have h2 : N ^ 2 = N ^ (2 : ℝ) := (Real.rpow_natCast N 2).symm
    have t1 : m ^ 2 * (g + e) ≤ 7 * N ^ (-(B₀ + 2)) := by
      have e1 : N ^ (-(4 * B₀ + 10)) ≤ N ^ (-(B₀ + 4)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc m ^ 2 * (g + e) ≤ m ^ 2 * (7 * N ^ (-(B₀ + 4))) := by gcongr; linarith
        _ ≤ N ^ 2 * (7 * N ^ (-(B₀ + 4))) := by gcongr
        _ = 7 * (N ^ (2 : ℝ) * N ^ (-(B₀ + 4))) := by rw [h2]; ring
        _ = 7 * N ^ (-(B₀ + 2)) := by rw [← Real.rpow_add hN0]; congr 2; ring
    have t2 : ρ ≤ Y * (1 / 4) := by
      refine hρ.trans ?_
      have e1 : N ^ (2 : ℕ) / N ^ (B₀ + 4) = Y * N⁻¹ := by
        rw [h2, ← Real.rpow_sub hN0, hY, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
        congr 1; ring
      calc Cg * N ^ (2 : ℕ) * sM / N ^ (B₀ + 4) = (N ^ (2 : ℕ) / N ^ (B₀ + 4)) * (Cg * sM) := by
            ring
        _ = Y * (N⁻¹ * (Cg * sM)) := by rw [e1]; ring
        _ ≤ Y * (1 / 4) := by
          gcongr
          rw [inv_mul_le_iff₀ hN0]
          linarith
    have t3 : (8 * N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * e) ^ (1 / 2 : ℝ) ≤
        3 * N ^ (-(B₀ + 2)) := by
      have e1 : N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * N ^ (-(4 * B₀ + 10)) =
          (N ^ (-(B₀ + 2))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
          ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1; push_cast; ring
      have e2 : 8 * N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * e ≤ (3 * N ^ (-(B₀ + 2))) ^ 2 := by
        calc 8 * N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * e
            ≤ 8 * N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * N ^ (-(4 * B₀ + 10)) := by gcongr
          _ = 8 * (N ^ (-2 : ℝ) * (N ^ (B₀ + 4)) ^ 2 * N ^ (-(4 * B₀ + 10))) := by ring
          _ = 8 * (N ^ (-(B₀ + 2))) ^ 2 := by rw [e1]
          _ ≤ _ := by nlinarith [sq_nonneg (N ^ (-(B₀ + 2)))]
      calc _ ≤ ((3 * N ^ (-(B₀ + 2))) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
        _ = _ := by
          have : 0 ≤ 3 * N ^ (-(B₀ + 2)) := by positivity
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq this]
    linarith

/-- The strength `e^{−u^{0.9}}` is eventually below every power of `u`. -/
private theorem edgeReturn_small (C₀ : ℝ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    4 * Real.exp (-u ^ (9 / 10 : ℝ)) ≤ u ^ (-C₀) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (C₀ / (9 / 10)) * Real.exp (-1 * x)) Filter.atTop
      (nhds 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ 1 one_pos
  have h2 := h1.comp (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num))
  have h3 : ∀ᶠ u : ℝ in Filter.atTop,
      4 * Real.exp (-u ^ (9 / 10 : ℝ)) ≤ u ^ (-C₀) := by
    filter_upwards [h2.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
      Filter.eventually_gt_atTop 0] with u hu h0
    simp only [Function.comp_apply] at hu
    rw [← Real.rpow_mul h0.le, show 9 / 10 * (C₀ / (9 / 10)) = C₀ by ring, neg_one_mul] at hu
    rw [Real.rpow_neg h0.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h0 _)]
    linarith
  exact Filter.eventually_atTop.1 h3

/-- **§59.2 [sub:gaussian-2]** on the tile of §44: from (59.5) [eq:C37] for the completed law at one
number `n` of pieces and two sites off the cores to the Gaussian law and all pairs of sites at
distance at least `N/20`. The accuracy `a₀` of the central map is chosen after `B₀` and `C_N`; the
threshold on `K` is the last constant. -/
theorem edge_return {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (B₀ CN Cout a₀ η Bch CΘ C₀ : ℝ)
    (hB₀ : 1 ≤ B₀) (hCN : 500 ≤ CN) (ha₀ : (4 * B₀ + 10) * (4 * Real.pi * CN + 1) ≤ a₀) :
    ∃ K₀ : ℝ, ∀ M E : ℝ, 1 < M → |E| ≤ 4 → K₀ ≤ edgeScale M E →
    ∀ (P m : ℕ) [NeZero P] [NeZero m], IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let Astar := edgeU M E ^ (-C₀)
    let N : ℝ := (P * m : ℕ)
    ∀ (t : Tile P 1) (τ : ℝ) (n : ℕ), t.IsTileLaw s → 0 < τ → τ ≤ 1 → 1 ≤ n →
      (∀ i j : Site (P * m * 1), tilePos P 1 m i ∉ tileSquare P 1 s.rc →
        tilePos P 1 m j ∉ tileSquare P 1 s.rc → N / 20 ≤ unitDist i j →
        ∫ ω, ‖maskState s τ t (probeStr (N ^ (-2 : ℝ)) {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
          ∂fullLaw χ s Astar τ t (cutShift χ Astar s.p τ n s.R) m n ≤ Cout * N ^ (-(B₀ + 1))) →
      ∀ i j : Site (P * m * 1), N / 20 ≤ unitDist i j →
        ∫ g, ‖scatMatrix (torusHam (P * m * 1) fun x => g x / √M)
          (probeStr (N ^ (-2 : ℝ)) {i, j}) E 0 i j‖ ^ (1 / 2 : ℝ) ∂noiseLaw (P * m * 1) ≤
            (Cout + 1) * N ^ (-(B₀ + 1)) := by
  obtain ⟨Cg, hCg, hcap⟩ := gauss_cap
  obtain ⟨u₀, hsm⟩ := edgeReturn_small C₀
  have hπ := Real.pi_gt_three
  set Λ : ℝ := 4 * Real.pi * CN + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  refine ⟨max (4 * Real.pi * max u₀ (max ((B₀ + 4) * Λ) 2)) (max 8 (8 * Cg)), ?_⟩
  intro M E hM hE hK P m _ _ hP hm s Astar N t τ n ht hτ hτ1 hn hmain
  simp only [max_le_iff] at hK
  obtain ⟨hKu, hK8, hKC⟩ := hK
  set K := edgeScale M E with hKdef
  set u := edgeU M E with hudef
  have hM0 : 0 < M := by linarith
  have hd : 0 ≤ M * (4 - |E|) := mul_nonneg hM0.le (by linarith)
  have hKu' : K ≤ 4 * Real.pi * u := by
    have h1 : 4 * Real.pi * u = 4 * Real.pi * (M * (4 - |E|)) + Real.log M := by
      rw [hudef]; unfold edgeU; field_simp
    rw [h1, hKdef]; unfold edgeScale; nlinarith
  have hu := le_of_mul_le_mul_left (hKu.trans hKu') (by positivity : 0 < 4 * Real.pi)
  simp only [max_le_iff] at hu
  obtain ⟨hu0, huΛ, hu2⟩ := hu
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨-, hN1, hN2, hMK⟩ := pitch_side hM hE hCN hK8 hP hP0 hm
  have hCK : 500 * K ≤ CN * K := mul_le_mul_of_nonneg_right hCN (by linarith)
  have hN500 : Real.exp (500 * K) ≤ N := (Real.exp_le_exp.2 hCK).trans hN1
  have hN100 : 100 ≤ N := by linarith [Real.add_one_le_exp (500 * K)]
  have hN0 : 0 < N := by linarith
  have hlogN : Real.log N ≤ Λ * u := by
    have h1 := Real.log_le_log hN0 hN2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 : CN * K ≤ CN * (4 * Real.pi * u) := by gcongr
    rw [hΛ]
    nlinarith [Real.log_two_lt_d9]
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  -- the class of the central shifts
  have hA : 0 < Astar := Real.rpow_pos_of_pos (by linarith) _
  have hsp : 4 * s.p ≤ Astar := hsm u hu0
  have hsR : s.R = u ^ 3 * Astar := rfl
  have hR4 : 4 * Astar ≤ s.R := by
    have : (4 : ℝ) ≤ u ^ 3 := by
      calc (4 : ℝ) ≤ 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    rw [hsR]; gcongr
  -- the accuracy against the side
  have he : Real.exp (-(s.a₀ * s.v)) ≤ N ^ (-(4 * B₀ + 10)) := by
    have h1 : s.a₀ * s.v = a₀ * u := rfl
    rw [h1, Real.rpow_def_of_pos hN0]
    refine Real.exp_le_exp.2 ?_
    have h2 : (4 * B₀ + 10) * Real.log N ≤ (4 * B₀ + 10) * (Λ * u) := by gcongr
    have h3 : (4 * B₀ + 10) * Λ * u ≤ a₀ * u := by gcongr
    linarith
  have htail : (totalShift χ Astar s.p τ n).real {y | s.R < |y|} ≤ 6 * N ^ (-(B₀ + 4)) := by
    refine (totalShift_tail hχ ht.p_pos hsp hτ hτ1 hn (by rw [hsR]; positivity)).trans ?_
    have h1 : s.R / Astar = u ^ 3 := by rw [hsR, mul_div_assoc, div_self hA.ne', mul_one]
    have h2 : 0.51 * s.p / Astar ≤ 1 := by
      rw [div_le_one hA]; linarith [ht.p_pos]
    have h3 : (B₀ + 4) * Real.log N ≤ u ^ 3 := by
      calc (B₀ + 4) * Real.log N ≤ (B₀ + 4) * (Λ * u) := by gcongr
        _ = (B₀ + 4) * Λ * u := by ring
        _ ≤ u * u := by gcongr
        _ ≤ u * u * u := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = u ^ 3 := by ring
    have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [h1]
    calc 2 * Real.exp (-u ^ 3 + 0.51 * s.p / Astar)
        ≤ 2 * Real.exp (Real.log N * -(B₀ + 4) + 1) := by gcongr; linarith
      _ = 2 * (N ^ (-(B₀ + 4)) * Real.exp 1) := by rw [Real.exp_add, Real.rpow_def_of_pos hN0]
      _ ≤ 2 * (N ^ (-(B₀ + 4)) * 3) := by gcongr
      _ = _ := by ring
  have hsM : 4 * Cg * √M ≤ N := by
    have h1 : 4 * Cg ≤ Real.exp (K / 2) := by linarith [Real.add_one_le_exp (K / 2)]
    calc 4 * Cg * √M ≤ Real.exp (K / 2) * Real.exp (K / 2) := by gcongr
      _ = Real.exp K := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (500 * K) := Real.exp_le_exp.2 (by linarith)
      _ ≤ N := hN500
  have hmN : (m : ℝ) ≤ N := by
    have h1 : m ≤ P * m := Nat.le_mul_of_pos_left m hP0
    exact Nat.cast_le.2 h1
  have hl : ((P * m * 1 : ℕ) : ℝ) = N := by rw [mul_one]
  -- two sites off the cores
  have hoff : ∀ i j : Site (P * m * 1), tilePos P 1 m i ∉ tileSquare P 1 s.rc →
      tilePos P 1 m j ∉ tileSquare P 1 s.rc → N / 20 ≤ unitDist i j →
      ∫ g, ‖scatMatrix (torusHam (P * m * 1) fun x => g x / √M)
        (probeStr (N ^ (-2 : ℝ)) {i, j}) E 0 i j‖ ^ (1 / 2 : ℝ) ∂noiseLaw (P * m * 1) ≤
          (Cout + 1) * N ^ (-(B₀ + 1)) := by
    intro i j hi hj hij
    have hne : i ≠ j := by
      rintro rfl
      have h2 : torusDist i i = 0 := by simp [torusDist, cyclicDist]
      rw [unitDist, h2, Nat.cast_zero, zero_div] at hij
      linarith
    have hc := hcap (P * m * 1) M E (N ^ (B₀ + 4)) (probeStr (N ^ (-2 : ℝ)) {i, j}) hM0
      (fun x => by unfold probeStr; split_ifs <;> positivity) (by positivity)
    rw [hl] at hc
    obtain ⟨r1, r2, r3⟩ := edgeReturn_rows hB₀ hCg hN100 (Nat.cast_nonneg m) hmN
      (Real.exp_pos _).le he htail hsM le_rfl
    have key := gauss_return hχ (γ := N ^ (-2 : ℝ)) (L₁ := N ^ (B₀ + 4)) (i := i) (j := j) ht rfl
      hsp hR4 hτ hτ1 hn (by positivity) hi hj hne r1 r2 hc
    have hmij := hmain i j hi hj hij
    have hsM' : s.M = M := rfl
    have hsE : s.E = E := rfl
    rw [hsM', hsE] at key
    refine key.trans ?_
    linarith
  intro i j hij
  obtain ⟨w, hw1, hw2⟩ := exists_offCore_edge hM.le hP i j
  have hdw : unitDist (b := P) (q := 1) (m := m) (i + w) (j + w) = unitDist i j := by
    simp only [unitDist, torusDist, cyclicDist, Prod.fst_add, Prod.snd_add,
      add_sub_add_right_eq_sub]
  have h1 := hoff (i + w) (j + w) hw1 hw2 (by rw [hdw]; exact hij)
  rwa [probeHalf_shift] at h1

end AndersonEdge
