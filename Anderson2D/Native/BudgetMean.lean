module

public import Anderson2D.Native.AuxCompare
public import Anderson2D.Native.CombesThomas

/-!
# The copied column and its mean

The column energy, the zero-filled copy of a window on the auxiliary torus, and the copied column
`d̃_x` on a reference torus: its distance in mean to the column energy, its mean against the
truncated energy on the auxiliary torus, measurability and the a.s. bounds.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Comparison

noncomputable section

namespace Anderson2D.Native

/-- The representative site of a residue on side `L` (translate `c₀′ = 0`). -/
def ctResSite (L : ℕ) [NeZero L] (ρ : ℕ × ℕ) : Site L := ((ρ.1 : ZMod L), (ρ.2 : ZMod L))

/-- The sample on side `L` equal to the window data `u` on `x′ + Box(R)` and to `(0, 0)`
elsewhere. -/
def ctExt (L R : ℕ) [NeZero L] (x' : Site L) (u : Win R → ℝ × ℝ) :
    (Site L → ℝ) × (Site L → ℝ) := by
  classical
  exact (fun z => if h : ∃ v, winSite x' R v = z then (u h.choose).1 else 0,
    fun z => if h : ∃ v, winSite x' R v = z then (u h.choose).2 else 0)

/-- The column energy `d_x = Σ_y r²_{xy}|S_{yx}|²`. -/
def ctColEnergy {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (x : Site N) : ℝ :=
  ∑ y, chordSq N x y * ‖S y x‖ ^ 2

/-- The copied column `F_ρ(u)`: the column of `S_a` on side `L` at the residue site of `ρ`,
for the sample `ctExt` of the window data `u`, over `Box(r)`, with reference chords on side
`N`. -/
def ctCopyCol (L N Rw r : ℕ) [NeZero L] [NeZero N] (E a : ℝ) (ρ : ℕ × ℕ)
    (u : Win Rw → ℝ × ℝ) : ℝ :=
  ∑ v : Win r, chordSq N 0 (winSite 0 r v) *
    ‖scatMatrix (torusHam L (ctExt L Rw (ctResSite L ρ) u).1) (ctExt L Rw (ctResSite L ρ) u).2
      E a (winSite (ctResSite L ρ) r v) (ctResSite L ρ)‖ ^ 2

/-! ### Chords on windows -/

section Chords

variable {K : ℕ} [NeZero K]

/-- `(cos θ_u − cos θ_v)² + (sin θ_u − sin θ_v)² = 2 − 2 cos θ_{u−v}` with `θ_u = 2πu/K`. -/
private theorem budgetMean_pair (u v : ZMod K) :
    (Real.cos (2 * Real.pi * (u.val : ℝ) / K) - Real.cos (2 * Real.pi * (v.val : ℝ) / K)) ^ 2 +
      (Real.sin (2 * Real.pi * (u.val : ℝ) / K) - Real.sin (2 * Real.pi * (v.val : ℝ) / K)) ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * ((u - v).val : ℝ) / K) := by
  have hN : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : ∃ m : ℤ, (u.val : ℤ) - v.val - (u - v).val = K * m := by
    have h : (((u.val : ℤ) - v.val : ℤ) : ZMod K) = (((u - v).val : ℤ) : ZMod K) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨-m, by linarith⟩
  obtain ⟨m, hm⟩ := hm
  have hm' : (u.val : ℝ) - v.val - (u - v).val = K * m := by exact_mod_cast hm
  have e1 : 2 * Real.pi * (u.val : ℝ) / K - 2 * Real.pi * (v.val : ℝ) / K =
      2 * Real.pi * ((u - v).val : ℝ) / K + m * (2 * Real.pi) := by
    have h2 : (u.val : ℝ) = v.val + (u - v).val + K * m := by linarith
    rw [h2]
    field_simp
    ring
  have hc := congrArg Real.cos e1
  rw [Real.cos_add_int_mul_two_pi, Real.cos_sub] at hc
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * (u.val : ℝ) / K) +
    Real.sin_sq_add_cos_sq (2 * Real.pi * (v.val : ℝ) / K) - 2 * hc

/-- The chord `r²_{xy}` depends on `x − y` only. -/
private theorem budgetMean_chordSq_eq (x y : Site K) :
    chordSq K x y = ((K : ℝ) / Real.pi) ^ 2 *
      ((2 - 2 * Real.cos (2 * Real.pi * ((x.1 - y.1).val : ℝ) / K)) +
        (2 - 2 * Real.cos (2 * Real.pi * ((x.2 - y.2).val : ℝ) / K))) := by
  have h1 := budgetMean_pair x.1 y.1
  have h2 := budgetMean_pair x.2 y.2
  simp only [chordSq]
  linear_combination ((K : ℝ) / Real.pi) ^ 2 * (h1 + h2)

/-- The chord is invariant under translation of the window: `r²_{x, x+v} = r²_{0, v}`. -/
theorem budgetMean_chordSq_winSite (x : Site K) (r : ℕ) (v : Win r) :
    chordSq K x (winSite x r v) = chordSq K 0 (winSite 0 r v) := by
  rw [budgetMean_chordSq_eq, budgetMean_chordSq_eq]
  have e1 : x.1 - (winSite x r v).1 = (0 : Site K).1 - (winSite 0 r v).1 := by
    simp only [winSite]; ring
  have e2 : x.2 - (winSite x r v).2 = (0 : Site K).2 - (winSite 0 r v).2 := by
    simp only [winSite]; ring
  rw [e1, e2]

/-- The chord is symmetric. -/
theorem budgetMean_chordSq_comm (x y : Site K) : chordSq K x y = chordSq K y x := by
  unfold chordSq
  ring

/-- The chord is nonnegative. -/
theorem budgetMean_chordSq_nonneg (x y : Site K) : 0 ≤ chordSq K x y := by
  unfold chordSq
  positivity

omit [NeZero K] in
/-- The max torus distance is symmetric. -/
theorem budgetMean_torusDist_comm (x y : Site K) : torusDist x y = torusDist y x := by
  unfold torusDist
  rw [combesThomas_cyc_comm x.1, combesThomas_cyc_comm x.2]

/-- A site of `x + Box(r)` is within max torus distance `r` of `x`. -/
theorem budgetMean_torusDist_winSite (x : Site K) (r : ℕ) (v : Win r) :
    torusDist x (winSite x r v) ≤ r := by
  rw [budgetMean_torusDist_comm, combesThomas_winSite]
  refine (combesThomas_torusDist_emb_le _ _).trans ?_
  have h := combesThomas_off_mem v
  rw [combesThomas_mem_box] at h
  simp only
  omega

/-- Every site within max torus distance `r` of `x` lies in `x + Box(r)`. -/
theorem budgetMean_exists_winSite (x y : Site K) (r : ℕ) (h : torusDist x y ≤ r) :
    ∃ v : Win r, winSite x r v = y := by
  have h1 : cyclicDist y.1 x.1 ≤ r := by
    rw [combesThomas_cyc_comm]; exact le_trans (le_max_left _ _) h
  have h2 : cyclicDist y.2 x.2 ≤ r := by
    rw [combesThomas_cyc_comm]; exact le_trans (le_max_right _ _) h
  rw [combesThomas_cyc_eq] at h1 h2
  set k₁ := (y.1 - x.1).valMinAbs with hk₁
  set k₂ := (y.2 - x.2).valMinAbs with hk₂
  refine ⟨(⟨(k₁ + r).toNat, by omega⟩, ⟨(k₂ + r).toNat, by omega⟩), ?_⟩
  have e1 : (((k₁ + r).toNat : ℕ) : ℤ) - (r : ℤ) = k₁ := by omega
  have e2 : (((k₂ + r).toNat : ℕ) : ℤ) - (r : ℤ) = k₂ := by omega
  simp only [winSite, e1, e2]
  rw [hk₁, hk₂, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  ext <;> simp

/-- `r²_{0,v} ≤ 8 r²` and `r²_{0,v} ≥ 0` on `Box(r)`. -/
theorem budgetMean_weight_le (r : ℕ) (v : Win r) :
    0 ≤ chordSq K 0 (winSite 0 r v) ∧ chordSq K 0 (winSite 0 r v) ≤ 8 * (r : ℝ) ^ 2 := by
  refine ⟨budgetMean_chordSq_nonneg _ _, (chordSq_le_torusDist _ _).trans ?_⟩
  have h : (torusDist (0 : Site K) (winSite 0 r v) : ℝ) ≤ r := by
    exact_mod_cast budgetMean_torusDist_winSite 0 r v
  have h0 : (0 : ℝ) ≤ torusDist (0 : Site K) (winSite 0 r v) := Nat.cast_nonneg _
  nlinarith

/-- Comparison of the chords on two sides on `Box(r)`, `2r < L`:
`r²_N(0, v) ≤ (π²/2) r²_L(x′, x′ + v)`. -/
theorem budgetMean_weight_le_chord {L : ℕ} [NeZero L] (r : ℕ) (hr : 2 * r < L) (x' : Site L)
    (v : Win r) :
    chordSq K 0 (winSite 0 r v) ≤ Real.pi ^ 2 / 2 * chordSq L x' (winSite x' r v) := by
  have hk := combesThomas_off_mem v
  rw [combesThomas_mem_box] at hk
  set k : ℤ × ℤ := ((((v.1 : ℕ) : ℤ) - r), (((v.2 : ℕ) : ℤ) - r)) with hkdef
  set m : ℕ := max k.1.natAbs k.2.natAbs with hm
  have h1 : torusDist (0 : Site K) (winSite 0 r v) ≤ m := by
    rw [budgetMean_torusDist_comm, combesThomas_winSite]
    exact combesThomas_torusDist_emb_le _ _
  have h2 : torusDist x' (winSite x' r v) = m := by
    rw [budgetMean_torusDist_comm, combesThomas_winSite]
    exact combesThomas_torusDist_emb _ _ (by omega) (by omega)
  have h1' : (torusDist (0 : Site K) (winSite 0 r v) : ℝ) ≤ m := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ torusDist (0 : Site K) (winSite 0 r v) := Nat.cast_nonneg _
  have a1 := chordSq_le_torusDist (0 : Site K) (winSite 0 r v)
  have a2 := chordSq_ge_torusDist x' (winSite x' r v)
  rw [h2] at a2
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have a3 : Real.pi ^ 2 / 2 * (16 / Real.pi ^ 2 * (m : ℝ) ^ 2) = 8 * (m : ℝ) ^ 2 := by
    field_simp
    ring
  have a4 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
  nlinarith

end Chords

/-! ### Columns, windows and copies -/

section Columns

variable {K : ℕ} [NeZero K]

/-- A sum of nonnegative terms over the image of an injection is at most the full sum. -/
private theorem budgetMean_sum_le_of_inj {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → β) (hφ : Function.Injective φ) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a, f (φ a) ≤ ∑ b, f b := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => hφ h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- The column energy split at max torus distance `r` (§40.5, proof of Proposition 26
[ct:budget]): for `2r < K`, `0 < r₀ < r + 1` and weights `s ≥ 0`, the part of
`Σ_y r²_{xy} s_y` outside `x + Box(r)` is nonnegative and at most
`(π²/16) r₀⁻² Σ_y r⁴_{xy} s_y`. -/
theorem budgetMean_split (r : ℕ) (hr : 2 * r < K) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀' : r₀ < r + 1) (x : Site K) (s : Site K → ℝ) (hs : ∀ y, 0 ≤ s y) :
    0 ≤ (∑ y, chordSq K x y * s y) -
        ∑ v : Win r, chordSq K 0 (winSite 0 r v) * s (winSite x r v) ∧
      (∑ y, chordSq K x y * s y) -
          ∑ v : Win r, chordSq K 0 (winSite 0 r v) * s (winSite x r v) ≤
        Real.pi ^ 2 / 16 / r₀ ^ 2 * ∑ y, chordSq K x y ^ 2 * s y := by
  classical
  set img := Finset.univ.image (winSite x r) with himg
  have hinj : Function.Injective (winSite x r) := fun v v' h =>
    combesThomas_winSite_inj hr x v v' h
  have hsplit := Finset.sum_add_sum_compl img (fun y => chordSq K x y * s y)
  have himgsum : ∑ y ∈ img, chordSq K x y * s y =
      ∑ v : Win r, chordSq K 0 (winSite 0 r v) * s (winSite x r v) := by
    rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl fun v _ => by rw [budgetMean_chordSq_winSite]
  rw [← hsplit, himgsum, add_sub_cancel_left]
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hfar : ∀ y ∈ imgᶜ, chordSq K x y * s y ≤
      Real.pi ^ 2 / 16 / r₀ ^ 2 * (chordSq K x y ^ 2 * s y) := by
    intro y hy
    have hd : (r : ℝ) + 1 ≤ torusDist x y := by
      have : r < torusDist x y := by
        by_contra hc
        obtain ⟨v, hv⟩ := budgetMean_exists_winSite x y r (not_lt.1 hc)
        exact (Finset.mem_compl.1 hy) (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
      exact_mod_cast this
    have hc := chordSq_ge_torusDist x y
    have hr2 : r₀ ^ 2 ≤ (torusDist x y : ℝ) ^ 2 := pow_le_pow_left₀ hr₀.le (by linarith) 2
    have hcr : 16 / Real.pi ^ 2 * r₀ ^ 2 ≤ chordSq K x y :=
      le_trans (mul_le_mul_of_nonneg_left hr2 (by positivity)) hc
    have hc0 := budgetMean_chordSq_nonneg x y
    have hs0 := hs y
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hcr (mul_nonneg hc0 hs0)
    have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
    have e : Real.pi ^ 2 * (chordSq K x y * s y * (16 / Real.pi ^ 2 * r₀ ^ 2)) =
        chordSq K x y * s y * (16 * r₀ ^ 2) := by field_simp
    rw [e] at h2
    nlinarith
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (budgetMean_chordSq_nonneg x y) (hs y)
  · calc ∑ y ∈ imgᶜ, chordSq K x y * s y
        ≤ ∑ y ∈ imgᶜ, Real.pi ^ 2 / 16 / r₀ ^ 2 * (chordSq K x y ^ 2 * s y) :=
          Finset.sum_le_sum hfar
      _ ≤ ∑ y, Real.pi ^ 2 / 16 / r₀ ^ 2 * (chordSq K x y ^ 2 * s y) :=
          Finset.sum_le_univ_sum_of_nonneg fun y => by
            have := hs y; positivity
      _ = _ := by rw [Finset.mul_sum]

/-- On `x + Box(r)`, `2r < K`, the window part of a nonnegative sum is at most the full sum. -/
theorem budgetMean_win_le (r : ℕ) (hr : 2 * r < K) (x : Site K) (s : Site K → ℝ)
    (hs : ∀ y, 0 ≤ s y) : ∑ v : Win r, s (winSite x r v) ≤ ∑ y, s y := by
  classical
  exact budgetMean_sum_le_of_inj _ (fun v v' h => combesThomas_winSite_inj hr x v v' h) s hs

/-- The real hopping matrix of the torus is symmetric. -/
private theorem budgetMean_hop_transpose :
    ((hopping K).map Complex.re)ᵀ = (hopping K).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site K, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site K, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian is symmetric. -/
theorem budgetMean_ham_symm (v : Site K → ℝ) : (torusHam K v)ᵀ = torusHam K v := by
  simp only [torusHam, Matrix.transpose_add, budgetMean_hop_transpose, Matrix.diagonal_transpose]

/-- For strengths `≥ 0` and height `ξ ≥ 0` every column of `S_ξ` has squared norm at most `1`
(Section 37.2.1): `S_ξ*S_ξ = I − 4ξ(G√D)*(G√D)` when `Ĥ − E − iD − iξ` is invertible, and
`S_ξ = I` otherwise. -/
theorem budgetMean_col_le (w : (Site K → ℝ) × (Site K → ℝ)) (hw : ∀ z, 0 ≤ w.2 z) (E : ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (x : Site K) :
    ∑ y, ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 ≤ 1 := by
  have hH := budgetMean_ham_symm w.1
  set S := scatMatrix (torusHam K w.1) w.2 E ξ with hSdef
  by_cases hu : IsUnit (scatArg (torusHam K w.1) w.2 E ξ).det
  · set B := scatResolvent (torusHam K w.1) w.2 E ξ * scatChan w.2 with hBdef
    have hS : (star S * S) x x = ((∑ y, ‖S y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
    have hB : (star B * B) x x = ((∑ y, ‖B y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
    have h : (star S * S) x x = (1 - ((4 * ξ : ℝ) : ℂ) • (star B * B)) x x := by
      rw [hSdef, hBdef, scatMatrix_star_mul hH hw E ξ hu]
    rw [Matrix.sub_apply, Matrix.smul_apply, hS, hB, Matrix.one_apply_eq, smul_eq_mul] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h2
    rw [h2]
    have : 0 ≤ ∑ y, ‖B y x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · have hG : scatResolvent (torusHam K w.1) w.2 E ξ = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hu
    have hS1 : S = 1 := by
      rw [hSdef, scatMatrix, hG, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [hS1, Finset.sum_eq_single x (fun y _ hy => by simp [Matrix.one_apply_ne hy])
      (fun h => absurd (Finset.mem_univ x) h)]
    simp

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem budgetMean_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem budgetMean_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (budgetMean_meas_det hA).inv.mul (budgetMean_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ − E − iD − iξ` are measurable in (potential, strength). -/
private theorem budgetMean_meas_arg (E ξ : ℝ) (i j : Site K) :
    Measurable fun w : (Site K → ℝ) × (Site K → ℝ) =>
      scatArg (torusHam K w.1) w.2 E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> fun_prop

/-- The entries of `S_ξ` are measurable in (potential, strength). -/
theorem budgetMean_meas_S (E ξ : ℝ) (i j : Site K) :
    Measurable fun w : (Site K → ℝ) × (Site K → ℝ) =>
      scatMatrix (torusHam K w.1) w.2 E ξ i j := by
  have e : ∀ w : (Site K → ℝ) × (Site K → ℝ), scatMatrix (torusHam K w.1) w.2 E ξ i j =
      (1 : Matrix (Site K) (Site K) ℂ) i j + 2 * Complex.I *
        ((Real.sqrt (w.2 i) : ℂ) * scatResolvent (torusHam K w.1) w.2 E ξ i j *
          (Real.sqrt (w.2 j) : ℂ)) := fun w => by
    simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [e]
  refine measurable_const.add (measurable_const.mul (Measurable.mul (Measurable.mul ?_
    (budgetMean_meas_inv (budgetMean_meas_arg E ξ) i j)) ?_)) <;>
  · fun_prop

end Columns

/-! ### The zero-filled copy -/

section Copy

variable {L : ℕ} [NeZero L]

/-- On `x′ + Box(R)`, `2R < L`, the copy carries the window data: `ext(u)(x′ + v) = u(v)`. -/
theorem budgetMean_ext_winSite (R : ℕ) (hR : 2 * R < L) (x' : Site L) (u : Win R → ℝ × ℝ)
    (v : Win R) :
    (ctExt L R x' u).1 (winSite x' R v) = (u v).1 ∧
      (ctExt L R x' u).2 (winSite x' R v) = (u v).2 := by
  have h : ∃ v', winSite x' R v' = winSite x' R v := ⟨v, rfl⟩
  have hc : h.choose = v := combesThomas_winSite_inj hR x' _ _ h.choose_spec
  refine ⟨?_, ?_⟩ <;> simp only [ctExt, h, dite_true, hc]

/-- Every strength of the copy is a strength of the window data or `0`. -/
theorem budgetMean_ext_snd (R : ℕ) (x' : Site L) (u : Win R → ℝ × ℝ) (p : ℝ → Prop)
    (h0 : p 0) (hu : ∀ v, p (u v).2) (z : Site L) : p ((ctExt L R x' u).2 z) := by
  simp only [ctExt]
  split_ifs
  · exact hu _
  · exact h0

/-- The copy is a measurable function of the window data. -/
theorem budgetMean_ext_measurable (R : ℕ) (x' : Site L) :
    Measurable (ctExt L R x') := by
  refine Measurable.prodMk (Measurable.of_eval fun z => ?_) (Measurable.of_eval fun z => ?_)
  · by_cases h : ∃ v, winSite x' R v = z
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).fst
    · simp only [h, dite_false]
      exact measurable_const
  · by_cases h : ∃ v, winSite x' R v = z
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).snd
    · simp only [h, dite_false]
      exact measurable_const

/-- The offset `v ∈ Box(r)` seen as an offset of `Box(R)`, `r ≤ R`. -/
def budgetMean_shift {r R : ℕ} (h : r ≤ R) (v : Win r) : Win R :=
  (⟨v.1 + (R - r), by omega⟩, ⟨v.2 + (R - r), by omega⟩)

omit [NeZero L] in
/-- The shift is injective. -/
theorem budgetMean_shift_injective {r R : ℕ} (h : r ≤ R) :
    Function.Injective (budgetMean_shift h) := by
  intro v v' hv
  simp only [budgetMean_shift, Prod.mk.injEq, Fin.mk.injEq] at hv
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The shift does not move the site: `y + v` is the same point of `y + Box(r) ⊆ y + Box(R)`. -/
theorem budgetMean_winSite_shift {r R : ℕ} (h : r ≤ R) (y : Site L) (v : Win r) :
    winSite y R (budgetMean_shift h v) = winSite y r v := by
  have e1 : (((v.1 + (R - r) : ℕ) : ℤ) - (R : ℤ)) = ((v.1 : ℕ) : ℤ) - r := by omega
  have e2 : (((v.2 + (R - r) : ℕ) : ℤ) - (R : ℤ)) = ((v.2 : ℕ) : ℤ) - r := by omega
  simp only [winSite, budgetMean_shift, e1, e2]

/-- The window of radius `R_c ≤ R_w` of the copy at `x′` equals the window of the sample at `x`,
`2R_w < L`. -/
theorem budgetMean_window_ext {K : ℕ} [NeZero K] (Rw Rc : ℕ) (hRc : Rc ≤ Rw) (hLw : 2 * Rw < L)
    (x : Site K) (x' : Site L) (w : (Site K → ℝ) × (Site K → ℝ)) :
    ctWindow L Rc x' (ctExt L Rw x' (ctWindow K Rw x w)) = ctWindow K Rc x w := by
  funext v
  have h := budgetMean_ext_winSite Rw hLw x' (ctWindow K Rw x w) (budgetMean_shift hRc v)
  rw [budgetMean_winSite_shift] at h
  simp only [ctWindow, h.1, h.2, budgetMean_winSite_shift]

end Copy

/-! ### Columns of the copy -/

section Pointwise

/-- The step "Cauchy–Schwarz on the differences of squared moduli" of §40.5 (proof of
Proposition 26 [ct:budget]): for weights in `[0, C]` and `t > 0`,
`|Σ c_i|A_i|² − Σ c_i|B_i|²| ≤ C(t(Σ|A_i|² + Σ|B_i|²) + Σ|A_i − B_i|²/(2t))`. -/
theorem budgetMean_energy_diff {ι : Type*} [Fintype ι] (c : ι → ℝ) (C : ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ C) (A B : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    |(∑ i, c i * ‖A i‖ ^ 2) - ∑ i, c i * ‖B i‖ ^ 2| ≤
      C * (t * ((∑ i, ‖A i‖ ^ 2) + ∑ i, ‖B i‖ ^ 2) + (∑ i, ‖A i - B i‖ ^ 2) / (2 * t)) := by
  have hpt : ∀ i, |c i * ‖A i‖ ^ 2 - c i * ‖B i‖ ^ 2| ≤
      C * (t * (‖A i‖ ^ 2 + ‖B i‖ ^ 2) + ‖A i - B i‖ ^ 2 / (2 * t)) := by
    intro i
    have hp : 0 ≤ ‖A i‖ := norm_nonneg _
    have hq : 0 ≤ ‖B i‖ := norm_nonneg _
    have hpq : |‖A i‖ - ‖B i‖| ≤ ‖A i - B i‖ := abs_norm_sub_norm_le _ _
    generalize ‖A i‖ = p at hp hpq ⊢
    generalize ‖B i‖ = q at hq hpq ⊢
    generalize ‖A i - B i‖ = d at hpq ⊢
    have key : |p ^ 2 - q ^ 2| ≤ t * (p ^ 2 + q ^ 2) + d ^ 2 / (2 * t) := by
      rw [show p ^ 2 - q ^ 2 = (p + q) * (p - q) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ p + q)]
      have h1 : (p + q) * |p - q| ≤ (p + q) * d :=
        mul_le_mul_of_nonneg_left hpq (by linarith)
      have h2 : (p + q) * d ≤ t * (p ^ 2 + q ^ 2) + d ^ 2 / (2 * t) := by
        rw [← sub_nonneg]
        have e : t * (p ^ 2 + q ^ 2) + d ^ 2 / (2 * t) - (p + q) * d =
            ((t * (p + q) - d) ^ 2 + t ^ 2 * (p - q) ^ 2) / (2 * t) := by
          field_simp
          ring
        rw [e]
        positivity
      linarith
    rw [← mul_sub, abs_mul, abs_of_nonneg (hc i).1]
    have h0 : 0 ≤ t * (p ^ 2 + q ^ 2) + d ^ 2 / (2 * t) := by positivity
    calc c i * |p ^ 2 - q ^ 2| ≤ c i * (t * (p ^ 2 + q ^ 2) + d ^ 2 / (2 * t)) :=
          mul_le_mul_of_nonneg_left key (hc i).1
      _ ≤ C * (t * (p ^ 2 + q ^ 2) + d ^ 2 / (2 * t)) := mul_le_mul_of_nonneg_right (hc i).2 h0
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_div]

/-- Combes–Thomas for the copy (§40.5, proof of Proposition 26 [ct:budget]): for a sample `w`
on side `K` with strengths in `[0, 1]`, the column of `S_a` at `x` and the column of `S_a` of the
zero-filled copy of `w|_{x + Box(R_w)}` at `x′` on side `L` differ on `Box(r)`, `r ≤ R_c ≤ R_w`,
by at most `32a⁻²e^{−aR_c/16}` in `ℓ²`. -/
theorem budgetMean_copy_close {K L : ℕ} [NeZero K] [NeZero L] (Rw Rc r : ℕ) (hr : r ≤ Rc)
    (hRc : Rc ≤ Rw) (hK : 2 * Rc + 5 ≤ K) (hL : 2 * Rc + 5 ≤ L) (hLw : 2 * Rw < L) (x : Site K)
    (x' : Site L) (w : (Site K → ℝ) × (Site K → ℝ)) (hw : ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1)
    (E a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∑ v : Win r, ‖scatMatrix (torusHam K w.1) w.2 E a (winSite x r v) x -
        scatMatrix (torusHam L (ctExt L Rw x' (ctWindow K Rw x w)).1)
          (ctExt L Rw x' (ctWindow K Rw x w)).2 E a (winSite x' r v) x'‖ ^ 2 ≤
      (32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) ^ 2 := by
  set e := ctExt L Rw x' (ctWindow K Rw x w) with hedef
  have he : ∀ z, 0 ≤ e.2 z ∧ e.2 z ≤ 1 :=
    budgetMean_ext_snd Rw x' _ (fun t => 0 ≤ t ∧ t ≤ 1) ⟨le_rfl, zero_le_one⟩ (fun v => hw _)
  have hag : ctWindow K Rc x w = ctWindow L Rc x' e :=
    (budgetMean_window_ext Rw Rc hRc hLw x x' w).symm
  have hct := ct_combes_thomas Rc hK hL x x' w e hw he hag E a ha ha1
  refine le_trans ?_ hct
  have h := budgetMean_sum_le_of_inj (budgetMean_shift hr) (budgetMean_shift_injective hr)
    (fun v => ‖scatMatrix (torusHam K w.1) w.2 E a (winSite x Rc v) x -
      scatMatrix (torusHam L e.1) e.2 E a (winSite x' Rc v) x'‖ ^ 2) (fun _ => sq_nonneg _)
  simpa only [budgetMean_winSite_shift] using h

/-- The copied column is a measurable function of the window data (measurability part of (M3)
for `d̃_x`, §40.5). -/
theorem budgetMean_copyCol_measurable (L N Rw r : ℕ) [NeZero L] [NeZero N] (E a : ℝ)
    (ρ : ℕ × ℕ) : Measurable (ctCopyCol L N Rw r E a ρ) := by
  unfold ctCopyCol
  refine Finset.measurable_sum _ fun v _ => measurable_const.mul ?_
  exact (((budgetMean_meas_S E a _ _).comp (budgetMean_ext_measurable Rw _)).norm).pow_const 2

/-- The bound part of (M3) for `d̃_x` (§40.5, "bounded by `C_*r₀²`"): for window data with
nonnegative strengths, `2r < L` and `a ≥ 0`, `0 ≤ F_ρ(u) ≤ 8r²`. -/
theorem budgetMean_copyCol_bound (L N Rw r : ℕ) [NeZero L] [NeZero N] (hr : 2 * r < L) (E : ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ρ : ℕ × ℕ) (u : Win Rw → ℝ × ℝ) (hu : ∀ v, 0 ≤ (u v).2) :
    0 ≤ ctCopyCol L N Rw r E a ρ u ∧ ctCopyCol L N Rw r E a ρ u ≤ 8 * (r : ℝ) ^ 2 := by
  set e := ctExt L Rw (ctResSite L ρ) u with hedef
  have he : ∀ z, 0 ≤ e.2 z := budgetMean_ext_snd Rw _ u (fun t => 0 ≤ t) le_rfl hu
  have hcol := budgetMean_col_le e he E ha (ctResSite L ρ)
  have hwin := budgetMean_win_le r hr (ctResSite L ρ)
    (fun y => ‖scatMatrix (torusHam L e.1) e.2 E a y (ctResSite L ρ)‖ ^ 2)
    (fun _ => sq_nonneg _)
  unfold ctCopyCol
  rw [← hedef]
  constructor
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (budgetMean_weight_le r v).1 (sq_nonneg _)
  · calc _ ≤ ∑ v : Win r, 8 * (r : ℝ) ^ 2 *
            ‖scatMatrix (torusHam L e.1) e.2 E a (winSite (ctResSite L ρ) r v)
              (ctResSite L ρ)‖ ^ 2 :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (budgetMean_weight_le r v).2 (sq_nonneg _)
      _ = 8 * (r : ℝ) ^ 2 * ∑ v : Win r,
            ‖scatMatrix (torusHam L e.1) e.2 E a (winSite (ctResSite L ρ) r v)
              (ctResSite L ρ)‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 8 * (r : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hwin.trans hcol) (by positivity)
      _ = 8 * (r : ℝ) ^ 2 := mul_one _

/-- The copied column on the auxiliary torus against the truncated column (§40.5, "the two chord
distances are comparable on this range"): for `x′` on side `L` with strengths in `[0, 1]`,
`r ≤ R_c ≤ R_w`, `r ≤ r₀`, `F_ρ(w|_{x′+Box(R_w)}) ≤ (π²/2) Σ_{torusDist(x′,y) ≤ r₀}
r²_{x′y}|S_a(w)_{yx′}|² + 20r₀²ε` with `ε = 32a⁻²e^{−aR_c/16}`. -/
theorem budgetMean_pt_mean {N L : ℕ} [NeZero N] [NeZero L] (Rw Rc r : ℕ) (hr : r ≤ Rc)
    (hRc : Rc ≤ Rw) (hL : 2 * Rc + 5 ≤ L) (hLw : 2 * Rw < L) {r₀ : ℝ} (hr₀ : (r : ℝ) ≤ r₀)
    (E : ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ρ : ℕ × ℕ) (x' : Site L)
    (w : (Site L → ℝ) × (Site L → ℝ)) (hw : ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1) :
    ctCopyCol L N Rw r E a ρ (ctWindow L Rw x' w) ≤
      Real.pi ^ 2 / 2 * (∑ y, if (torusDist x' y : ℝ) ≤ r₀ then
          chordSq L x' y * ‖scatMatrix (torusHam L w.1) w.2 E a y x'‖ ^ 2 else 0) +
        20 * r₀ ^ 2 * (32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) := by
  set ε := 32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16)) with hεdef
  have hε : 0 < ε := by positivity
  have hrL : 2 * r < L := by omega
  have hr0 : (0 : ℝ) ≤ r₀ := le_trans (Nat.cast_nonneg r) hr₀
  set e := ctExt L Rw (ctResSite L ρ) (ctWindow L Rw x' w) with hedef
  have he : ∀ z, 0 ≤ e.2 z := budgetMean_ext_snd Rw _ _ (fun t => 0 ≤ t) le_rfl
    (fun v => (hw _).1)
  set A : Win r → ℂ := fun v => scatMatrix (torusHam L w.1) w.2 E a (winSite x' r v) x'
    with hA
  set B : Win r → ℂ := fun v =>
    scatMatrix (torusHam L e.1) e.2 E a (winSite (ctResSite L ρ) r v) (ctResSite L ρ) with hB
  set c : Win r → ℝ := fun v => chordSq N 0 (winSite 0 r v) with hc
  have hcw : ∀ v, 0 ≤ c v ∧ c v ≤ 8 * r₀ ^ 2 := fun v => by
    obtain ⟨h0, h1⟩ := budgetMean_weight_le (K := N) r v
    have : (r : ℝ) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr₀ 2
    exact ⟨h0, by simp only [hc]; linarith⟩
  have hclose : ∑ v, ‖A v - B v‖ ^ 2 ≤ ε ^ 2 :=
    budgetMean_copy_close Rw Rc r hr hRc hL hL hLw x' (ctResSite L ρ) w hw E a ha ha1
  have hAs : ∑ v, ‖A v‖ ^ 2 ≤ 1 :=
    (budgetMean_win_le r hrL x' (fun y => ‖scatMatrix (torusHam L w.1) w.2 E a y x'‖ ^ 2)
      (fun _ => sq_nonneg _)).trans (budgetMean_col_le w (fun z => (hw z).1) E ha.le x')
  have hBs : ∑ v, ‖B v‖ ^ 2 ≤ 1 :=
    (budgetMean_win_le r hrL (ctResSite L ρ)
      (fun y => ‖scatMatrix (torusHam L e.1) e.2 E a y (ctResSite L ρ)‖ ^ 2)
      (fun _ => sq_nonneg _)).trans (budgetMean_col_le e he E ha.le _)
  have hdiff := budgetMean_energy_diff c (8 * r₀ ^ 2) hcw A B hε
  have hAsB : (∑ v, ‖A v‖ ^ 2) + ∑ v, ‖B v‖ ^ 2 ≤ 2 := by linarith
  have hq : (∑ v, ‖A v - B v‖ ^ 2) / (2 * ε) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hdiff' : |(∑ v, c v * ‖A v‖ ^ 2) - ∑ v, c v * ‖B v‖ ^ 2| ≤ 20 * r₀ ^ 2 * ε := by
    refine hdiff.trans ?_
    have h8 : (0 : ℝ) ≤ 8 * r₀ ^ 2 := by positivity
    have : ε * ((∑ v, ‖A v‖ ^ 2) + ∑ v, ‖B v‖ ^ 2) ≤ ε * 2 := mul_le_mul_of_nonneg_left hAsB hε.le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add this hq) h8]
  set g : Site L → ℝ := fun y => if (torusDist x' y : ℝ) ≤ r₀ then
    chordSq L x' y * ‖scatMatrix (torusHam L w.1) w.2 E a y x'‖ ^ 2 else 0 with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    simp only [hg]
    split_ifs
    · exact mul_nonneg (budgetMean_chordSq_nonneg _ _) (sq_nonneg _)
    · exact le_rfl
  have hnear : ∑ v, c v * ‖A v‖ ^ 2 ≤ Real.pi ^ 2 / 2 * ∑ y, g y := by
    have h1 : ∀ v, c v * ‖A v‖ ^ 2 ≤ Real.pi ^ 2 / 2 * g (winSite x' r v) := fun v => by
      have hd : (torusDist x' (winSite x' r v) : ℝ) ≤ r₀ :=
        le_trans (by exact_mod_cast budgetMean_torusDist_winSite x' r v) hr₀
      simp only [hg, hd, ite_true, hc, hA]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (budgetMean_weight_le_chord r hrL x' v) (sq_nonneg _)
    calc ∑ v, c v * ‖A v‖ ^ 2 ≤ ∑ v, Real.pi ^ 2 / 2 * g (winSite x' r v) :=
          Finset.sum_le_sum fun v _ => h1 v
      _ = Real.pi ^ 2 / 2 * ∑ v, g (winSite x' r v) := by rw [Finset.mul_sum]
      _ ≤ Real.pi ^ 2 / 2 * ∑ y, g y :=
          mul_le_mul_of_nonneg_left (budgetMean_win_le r hrL x' g hg0) (by positivity)
  have hF : ctCopyCol L N Rw r E a ρ (ctWindow L Rw x' w) = ∑ v, c v * ‖B v‖ ^ 2 := rfl
  rw [hF]
  have := neg_abs_le ((∑ v, c v * ‖A v‖ ^ 2) - ∑ v, c v * ‖B v‖ ^ 2)
  linarith

/-- The column energy against the copied column on the reference torus (§40.5, the display
bounding `N⁻²Σ_x E|d_x(0) − d̃_x|`), pointwise: for `x` on side `N` with strengths in `[0, 1]`,
`r ≤ R_c ≤ R_w`, `0 < r₀ < r + 1`, `r ≤ r₀`, `t > 0` and `ε = 32a⁻²e^{−aR_c/16}`,
`|d_x(0) − F_ρ(w|_{x+Box(R_w)})| ≤ (π²/16)r₀⁻² Σ_y r⁴_{xy}|S₀_{yx}|² + 8r₀²(2t + ε²/t) +
(8r₀²/t) Σ_y |(S_a − S₀)_{yx}|²`. -/
theorem budgetMean_pt_dist {N L : ℕ} [NeZero N] [NeZero L] (Rw Rc r : ℕ) (hr : r ≤ Rc)
    (hRc : Rc ≤ Rw) (hN : 2 * Rc + 5 ≤ N) (hL : 2 * Rc + 5 ≤ L) (hLw : 2 * Rw < L) {r₀ : ℝ}
    (hr₀ : (r : ℝ) ≤ r₀) (hr₀0 : 0 < r₀) (hr₀' : r₀ < r + 1) (E : ℝ) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) {t : ℝ} (ht : 0 < t) (ρ : ℕ × ℕ) (x : Site N)
    (w : (Site N → ℝ) × (Site N → ℝ)) (hw : ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1) :
    |ctColEnergy (scatMatrix (torusHam N w.1) w.2 E 0) x -
        ctCopyCol L N Rw r E a ρ (ctWindow N Rw x w)| ≤
      Real.pi ^ 2 / 16 / r₀ ^ 2 *
          (∑ y, chordSq N x y ^ 2 * ‖scatMatrix (torusHam N w.1) w.2 E 0 y x‖ ^ 2) +
        8 * r₀ ^ 2 * (2 * t + (32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) ^ 2 / t) +
        8 * r₀ ^ 2 / t * ∑ y, ‖(scatMatrix (torusHam N w.1) w.2 E a -
          scatMatrix (torusHam N w.1) w.2 E 0) y x‖ ^ 2 := by
  set ε := 32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16)) with hεdef
  have hrN : 2 * r < N := by omega
  have hrL : 2 * r < L := by omega
  set S0 := scatMatrix (torusHam N w.1) w.2 E 0 with hS0
  set Sa := scatMatrix (torusHam N w.1) w.2 E a with hSa
  set e := ctExt L Rw (ctResSite L ρ) (ctWindow N Rw x w) with hedef
  have he : ∀ z, 0 ≤ e.2 z := budgetMean_ext_snd Rw _ _ (fun t => 0 ≤ t) le_rfl
    (fun v => (hw _).1)
  set A : Win r → ℂ := fun v => S0 (winSite x r v) x with hA
  set A' : Win r → ℂ := fun v => Sa (winSite x r v) x with hA'
  set B : Win r → ℂ := fun v =>
    scatMatrix (torusHam L e.1) e.2 E a (winSite (ctResSite L ρ) r v) (ctResSite L ρ) with hB
  set c : Win r → ℝ := fun v => chordSq N 0 (winSite 0 r v) with hc
  have hcw : ∀ v, 0 ≤ c v ∧ c v ≤ 8 * r₀ ^ 2 := fun v => by
    obtain ⟨h0, h1⟩ := budgetMean_weight_le (K := N) r v
    have : (r : ℝ) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr₀ 2
    exact ⟨h0, by simp only [hc]; linarith⟩
  -- the split at distance `r`
  obtain ⟨hs0, hs1⟩ := budgetMean_split r hrN r₀ hr₀0 hr₀' x (fun y => ‖S0 y x‖ ^ 2)
    (fun _ => sq_nonneg _)
  have hd : ctColEnergy S0 x = ∑ y, chordSq N x y * ‖S0 y x‖ ^ 2 := rfl
  have hF : ctCopyCol L N Rw r E a ρ (ctWindow N Rw x w) = ∑ v, c v * ‖B v‖ ^ 2 := rfl
  -- the near part
  have hAs : ∑ v, ‖A v‖ ^ 2 ≤ 1 :=
    (budgetMean_win_le r hrN x (fun y => ‖S0 y x‖ ^ 2) (fun _ => sq_nonneg _)).trans
      (budgetMean_col_le w (fun z => (hw z).1) E le_rfl x)
  have hBs : ∑ v, ‖B v‖ ^ 2 ≤ 1 :=
    (budgetMean_win_le r hrL (ctResSite L ρ)
      (fun y => ‖scatMatrix (torusHam L e.1) e.2 E a y (ctResSite L ρ)‖ ^ 2)
      (fun _ => sq_nonneg _)).trans (budgetMean_col_le e he E ha.le _)
  set H := ∑ y, ‖(Sa - S0) y x‖ ^ 2 with hH
  have hAA' : ∑ v, ‖A v - A' v‖ ^ 2 ≤ H := by
    have := budgetMean_win_le r hrN x (fun y => ‖(Sa - S0) y x‖ ^ 2) (fun _ => sq_nonneg _)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) this
    simp only [hA, hA', Matrix.sub_apply, norm_sub_rev]
  have hA'B : ∑ v, ‖A' v - B v‖ ^ 2 ≤ ε ^ 2 :=
    budgetMean_copy_close Rw Rc r hr hRc hN hL hLw x (ctResSite L ρ) w hw E a ha ha1
  have hAB : ∑ v, ‖A v - B v‖ ^ 2 ≤ 2 * H + 2 * ε ^ 2 := by
    have hpt : ∀ v, ‖A v - B v‖ ^ 2 ≤ 2 * ‖A v - A' v‖ ^ 2 + 2 * ‖A' v - B v‖ ^ 2 := fun v => by
      have h := norm_sub_le_norm_sub_add_norm_sub (A v) (A' v) (B v)
      nlinarith [norm_nonneg (A v - B v), norm_nonneg (A v - A' v), norm_nonneg (A' v - B v),
        sq_nonneg (‖A v - A' v‖ - ‖A' v - B v‖)]
    calc ∑ v, ‖A v - B v‖ ^ 2 ≤ ∑ v, (2 * ‖A v - A' v‖ ^ 2 + 2 * ‖A' v - B v‖ ^ 2) :=
          Finset.sum_le_sum fun v _ => hpt v
      _ = 2 * (∑ v, ‖A v - A' v‖ ^ 2) + 2 * ∑ v, ‖A' v - B v‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * H + 2 * ε ^ 2 := by linarith
  have hdiff := budgetMean_energy_diff c (8 * r₀ ^ 2) hcw A B ht
  have hq : (∑ v, ‖A v - B v‖ ^ 2) / (2 * t) ≤ H / t + ε ^ 2 / t := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : (H / t + ε ^ 2 / t) * (2 * t) = 2 * H + 2 * ε ^ 2 := by field_simp
    rw [e1]
    exact hAB
  have hAsB : t * ((∑ v, ‖A v‖ ^ 2) + ∑ v, ‖B v‖ ^ 2) ≤ 2 * t := by nlinarith
  have h8 : (0 : ℝ) ≤ 8 * r₀ ^ 2 := by positivity
  have hnear : |(∑ v, c v * ‖A v‖ ^ 2) - ∑ v, c v * ‖B v‖ ^ 2| ≤
      8 * r₀ ^ 2 * (2 * t + ε ^ 2 / t) + 8 * r₀ ^ 2 / t * H := by
    refine hdiff.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hAsB hq) h8
    have e2 : 8 * r₀ ^ 2 * (2 * t + (H / t + ε ^ 2 / t)) =
        8 * r₀ ^ 2 * (2 * t + ε ^ 2 / t) + 8 * r₀ ^ 2 / t * H := by ring
    linarith
  -- the near part of the column energy is the window sum with the weights `c`
  have hnear_eq : ∑ v : Win r, chordSq N 0 (winSite 0 r v) * (fun y => ‖S0 y x‖ ^ 2)
      (winSite x r v) = ∑ v, c v * ‖A v‖ ^ 2 := rfl
  rw [hd, hF]
  rw [hnear_eq] at hs0 hs1
  rw [abs_le]
  constructor
  · have := neg_abs_le ((∑ v, c v * ‖A v‖ ^ 2) - ∑ v, c v * ‖B v‖ ^ 2)
    have h0 : 0 ≤ Real.pi ^ 2 / 16 / r₀ ^ 2 *
        (∑ y, chordSq N x y ^ 2 * ‖S0 y x‖ ^ 2) := by
      have : 0 ≤ ∑ y, chordSq N x y ^ 2 * ‖S0 y x‖ ^ 2 :=
        Finset.sum_nonneg fun y _ => by positivity
      positivity
    have hH0 : 0 ≤ 8 * r₀ ^ 2 / t * H := by
      have : 0 ≤ H := Finset.sum_nonneg fun y _ => sq_nonneg _
      positivity
    have hc0 : 0 ≤ 8 * r₀ ^ 2 * (2 * t + ε ^ 2 / t) := by positivity
    linarith
  · have := le_abs_self ((∑ v, c v * ‖A v‖ ^ 2) - ∑ v, c v * ‖B v‖ ^ 2)
    linarith

end Pointwise

/-! ### Laws, integrals and scales -/

section Laws

/-- Under the exposed law (40.1) [ct:exposed] at the status law `δ_(1,0)` every strength lies in
`[0, 1]` almost surely (Lemma 24 [ph:law]), when the mark probability is at most `1`. -/
theorem budgetMean_exposed_unit {L : ℕ} [NeZero L] (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) (c₀ : Site L) (hσ1 : markProb M ≤ 1) :
    ∀ᵐ w ∂(stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))),
      ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1 := by
  have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
  have : SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc)
      (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
    have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
      unfold stdCellLaw cellLaw; infer_instance
    unfold cellStateLaw; infer_instance
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} := by
    have e : {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} =
        ⋂ z, ({w | 0 ≤ w.2 z} ∩ {w | w.2 z ≤ 1}) := by
      ext w; simp
    rw [e]
    exact MeasurableSet.iInter fun z =>
      (measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)).inter
        (measurableSet_le ((measurable_pi_apply z).comp measurable_snd) measurable_const)
  have hmeas := exposedMap_measurable L (cellSide M) (candPeriod M) c₀ (markProb M)
  unfold stdExposed exposedLaw
  rw [ae_map_iff hmeas.aemeasurable hS]
  refine (Measure.ae_prod_iff_ae_ae (hmeas hS)).2 ?_
  have hq1 : MeasurableSet
      {q : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) | 0 ≤ q.2.1 ∧ q.2.1 ≤ 1} :=
    (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
  have hq : ∀ᵐ q ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))),
      0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
    unfold cellStateLaw
    rw [ae_add_measure_iff, Measure.ae_prod_iff_ae_ae hq1, Measure.ae_prod_iff_ae_ae hq1]
    refine ⟨Filter.Eventually.of_forall fun _ => ?_, Filter.Eventually.of_forall fun _ => ?_⟩
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 ⟨zero_le_one, le_rfl⟩
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 ⟨le_rfl, zero_le_one⟩
  have hξ : ∀ᵐ ξ ∂(Measure.pi fun _ : candSet L (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, 0 ≤ (ξ c).2.1 ∧ (ξ c).2.1 ≤ 1 :=
    ae_all_iff.2 fun c => (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet L (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
        (i := c)).eventually hq
  filter_upwards [hξ] with ξ hξ
  refine Filter.Eventually.of_forall fun W z => ?_
  simp only [exposedMap]
  split_ifs with h1 h2
  · obtain ⟨hq0, hq1⟩ := hξ ⟨z, h1⟩
    exact ⟨mul_nonneg hσ hq0, by nlinarith⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- A measurable function with values in `[0, B]` almost surely is integrable under a finite
measure. -/
theorem budgetMean_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (B : ℝ)
    (h : ∀ᵐ w ∂μ, 0 ≤ f w ∧ f w ≤ B) : Integrable f μ :=
  Integrable.mono' (integrable_const B) hf.aestronglyMeasurable (h.mono fun w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact hw.2)

/-- The site average of integrals of nonnegative measurable functions with finite lower
integrals is the real part of the site average of the lower integrals. -/
theorem budgetMean_avg_toReal {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Site K → Ω → ℝ) (hf : ∀ x, Measurable (f x))
    (h0 : ∀ x w, 0 ≤ f x w) (hfin : ∀ x, ∫⁻ w, ENNReal.ofReal (f x w) ∂μ ≠ ⊤) :
    ((K : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, f x w ∂μ =
      (((K : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w, ENNReal.ofReal (f x w) ∂μ).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun x _ => hfin x, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (h0 x)) (hf x).aestronglyMeasurable

/-- For a nonnegative weight `c ≤ D` and strengths `≥ 0`, height `ξ ≥ 0`:
`0 ≤ Σ_y c_y |S_ξ(w)_{yx}|² ≤ D`. -/
theorem budgetMean_colsum_le {K : ℕ} [NeZero K] (c : Site K → ℝ) (D : ℝ)
    (hc : ∀ y, 0 ≤ c y ∧ c y ≤ D) (w : (Site K → ℝ) × (Site K → ℝ)) (hw : ∀ z, 0 ≤ w.2 z)
    (E : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : Site K) :
    0 ≤ ∑ y, c y * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 ∧
      ∑ y, c y * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 ≤ D := by
  have hcol := budgetMean_col_le w hw E hξ x
  obtain ⟨y₀⟩ : Nonempty (Site K) := inferInstance
  have hD : 0 ≤ D := (hc y₀).1.trans (hc y₀).2
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hc y).1 (sq_nonneg _), ?_⟩
  calc ∑ y, c y * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2
      ≤ ∑ y, D * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hc y).2 (sq_nonneg _)
    _ = D * ∑ y, ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ D * 1 := mul_le_mul_of_nonneg_left hcol hD
    _ = D := mul_one D

/-- `w ↦ Σ_y c_y |S_ξ(w)_{yx}|²` is measurable. -/
theorem budgetMean_colsum_measurable {K : ℕ} [NeZero K] (c : Site K → ℝ) (E ξ : ℝ)
    (x : Site K) :
    Measurable fun w : (Site K → ℝ) × (Site K → ℝ) =>
      ∑ y, c y * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 :=
  Finset.measurable_sum _ fun y _ =>
    measurable_const.mul ((budgetMean_meas_S E ξ y x).norm.pow_const 2)

end Laws

/-! ### Scales -/

section Scales

/-- `c e^X ≤ e^Y` whenever `c ≤ 1 + (Y − X)`. -/
private theorem budgetMean_exp_le {c X Y : ℝ} (h : c ≤ 1 + (Y - X)) :
    c * Real.exp X ≤ Real.exp Y := by
  have e : Real.exp Y = Real.exp X * Real.exp (Y - X) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := Real.add_one_le_exp (Y - X)
  have hX := Real.exp_pos X
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (by linarith : 1 + (Y - X) ≤ Real.exp (Y - X)))
    hX.le]

/-- For large `M`: `M ≥ 30`, `P ≥ 100`, `P ≤ M` and `√M ≤ e^P`, with `P = M^{1−5·10⁻⁹}`
(Section 36 [bulk:upper]). -/
private theorem budgetMean_scales : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    30 ≤ M ∧ 100 ≤ transP M ∧ transP M ≤ M ∧ Real.sqrt M ≤ Real.exp (transP M) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 5 / 10 ^ 9)).eventually_ge_atTop
    (100 : ℝ)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop (30 : ℝ)))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨h1, h2⟩ := hM₀ M hM
  have hM1 : 1 ≤ M := by linarith
  have hP : transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := transP_eq_rpow (by linarith)
  refine ⟨h2, hP ▸ h1, ?_, ?_⟩
  · rw [hP]
    calc M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = M := Real.rpow_one M
  · have hs : Real.sqrt M ≤ transP M := by
      rw [Real.sqrt_eq_rpow, hP]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    linarith [Real.add_one_le_exp (transP M)]

/-- `M⁴e^{64P} ≤ L_*` for `M ≥ 1` (37.1) [ph:scales]. -/
private theorem budgetMean_side_ge {M : ℝ} (hM : 1 ≤ M) :
    M ^ 4 * Real.exp (64 * transP M) ≤ (auxSide M : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hcs : (1 : ℝ) ≤ cellSide M := by
    have : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
    exact_mod_cast this
  have hc : (0 : ℝ) < candPeriod M := by unfold candPeriod; push_cast; linarith
  have h4 : M ^ (4 : ℝ) = M ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h := Nat.le_ceil (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M)
  unfold auxSide
  rw [Nat.cast_mul, ← h4]
  calc M ^ (4 : ℝ) * Real.exp (64 * transP M) =
        candPeriod M * (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

/-- `P_* = 100⌈M^{1/5}⌉ ≤ 200M` for `M ≥ 1` (37.1) [ph:scales]. -/
private theorem budgetMean_period_le {M : ℝ} (hM : 1 ≤ M) : (candPeriod M : ℝ) ≤ 200 * M := by
  have hM0 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h1 : M ^ (1 / 5 : ℝ) ≤ M := by
    calc M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M := Real.rpow_one M
  have h2 := Nat.ceil_lt_add_one hM0
  unfold candPeriod cellSide
  push_cast
  linarith

/-- The Combes–Thomas error at height `a = e^{−64P}` with `aR_c ≥ M⁴/8 − 1`, `P ≤ M`, `M ≥ 30`:
`32a⁻²e^{−aR_c/16} ≤ e^{−64P}` (§40.5, "`≤ η_f^{12}` since `aL_* ≍ M⁴`"). -/
private theorem budgetMean_eps {M P a Rc : ℝ} (hM : 30 ≤ M) (hPM : P ≤ M)
    (ha : a = Real.exp (-(64 * P))) (hRc : M ^ 4 / 8 - 1 ≤ a * Rc) :
    32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16)) ≤ Real.exp (-(64 * P)) := by
  have ha2 : (a ^ 2)⁻¹ = Real.exp (128 * P) := by
    rw [ha, sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  rw [ha2, mul_assoc, ← Real.exp_add]
  refine budgetMean_exp_le ?_
  have hM3 : 27000 ≤ M ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hM 3
    norm_num at this
    linarith
  have hM4 : 27000 * M ≤ M ^ 4 := by nlinarith
  nlinarith

/-- The exponents of the mean bound (M1) (§40.5): with `r₀² = e^{(64/3)P}`, `t = e^{−28P}`,
`a = e^{−64P}`, `√M ≤ e^P`, `ε ≤ e^{−64P}` and `P ≥ 100`,
`(π²/16)r₀⁻²e^{9P} + 8r₀²(2t + ε²/t) + (8r₀²/t)·12√M a ≤ e^{−(16/3)P} = η_f^{1/24}`. -/
private theorem budgetMean_num_dist {P s ε : ℝ} (hP : 100 ≤ P) (hs : s ≤ Real.exp P)
    (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (-(64 * P))) :
    Real.pi ^ 2 / 16 / Real.exp (32 / 3 * P) ^ 2 * Real.exp (8 * P + 1 * P) +
      8 * Real.exp (32 / 3 * P) ^ 2 * (2 * Real.exp (-(28 * P)) + ε ^ 2 / Real.exp (-(28 * P))) +
      8 * Real.exp (32 / 3 * P) ^ 2 / Real.exp (-(28 * P)) *
        (12 * s * Real.exp (-(64 * P))) ≤ Real.exp (-(16 / 3 * P)) := by
  have hr2 : Real.exp (32 / 3 * P) ^ 2 = Real.exp (64 / 3 * P) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hr2]
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hpi0 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  -- the tail term
  have t1 : Real.pi ^ 2 / 16 / Real.exp (64 / 3 * P) * Real.exp (8 * P + 1 * P) ≤
      Real.exp (-(16 / 3 * P)) / 4 := by
    have e : Real.pi ^ 2 / 16 / Real.exp (64 / 3 * P) * Real.exp (8 * P + 1 * P) =
        Real.pi ^ 2 / 16 * Real.exp (8 * P + 1 * P - 64 / 3 * P) := by
      rw [Real.exp_sub]; ring
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, ← mul_assoc]
    exact budgetMean_exp_le (by nlinarith)
  -- the term `16 r₀² t`
  have t2 : 8 * Real.exp (64 / 3 * P) * (2 * Real.exp (-(28 * P))) ≤
      Real.exp (-(16 / 3 * P)) / 4 := by
    have e : 8 * Real.exp (64 / 3 * P) * (2 * Real.exp (-(28 * P))) =
        16 * Real.exp (64 / 3 * P + -(28 * P)) := by rw [Real.exp_add]; ring
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, ← mul_assoc]
    exact budgetMean_exp_le (by nlinarith)
  -- the term `8 r₀² ε²/t`
  have t3 : 8 * Real.exp (64 / 3 * P) * (ε ^ 2 / Real.exp (-(28 * P))) ≤
      Real.exp (-(16 / 3 * P)) / 4 := by
    have hε2 : ε ^ 2 ≤ Real.exp (-(64 * P)) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    have h1 : 8 * Real.exp (64 / 3 * P) * (ε ^ 2 / Real.exp (-(28 * P))) ≤
        8 * Real.exp (64 / 3 * P) * (Real.exp (-(64 * P)) ^ 2 / Real.exp (-(28 * P))) := by
      gcongr
    have e : 8 * Real.exp (64 / 3 * P) * (Real.exp (-(64 * P)) ^ 2 / Real.exp (-(28 * P))) =
        8 * Real.exp (64 / 3 * P + -(64 * P) + -(64 * P) - -(28 * P)) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add]; ring
    refine h1.trans ?_
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, ← mul_assoc]
    exact budgetMean_exp_le (by nlinarith)
  -- the term `(8 r₀²/t)·12√M a`
  have t4 : 8 * Real.exp (64 / 3 * P) / Real.exp (-(28 * P)) * (12 * s * Real.exp (-(64 * P))) ≤
      Real.exp (-(16 / 3 * P)) / 4 := by
    have h1 : 8 * Real.exp (64 / 3 * P) / Real.exp (-(28 * P)) * (12 * s * Real.exp (-(64 * P))) ≤
        8 * Real.exp (64 / 3 * P) / Real.exp (-(28 * P)) *
          (12 * Real.exp P * Real.exp (-(64 * P))) := by
      gcongr
    have e : 8 * Real.exp (64 / 3 * P) / Real.exp (-(28 * P)) *
        (12 * Real.exp P * Real.exp (-(64 * P))) =
        96 * Real.exp (64 / 3 * P - -(28 * P) + P + -(64 * P)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_sub]; ring
    refine h1.trans ?_
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, ← mul_assoc]
    exact budgetMean_exp_le (by nlinarith)
  rw [mul_add]
  linarith

end Scales

/-! ### The mean bound -/

section Mean

/-- The copied column is nonnegative. -/
theorem budgetMean_copyCol_nonneg (L N Rw r : ℕ) [NeZero L] [NeZero N] (E a : ℝ) (ρ : ℕ × ℕ)
    (u : Win Rw → ℝ × ℝ) : 0 ≤ ctCopyCol L N Rw r E a ρ u :=
  Finset.sum_nonneg fun v _ => mul_nonneg (budgetMean_weight_le r v).1 (sq_nonneg _)

/-- A function bounded by `B` almost surely has a finite lower integral of `ofReal` under a
probability measure. -/
private theorem budgetMean_lintegral_ne_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (B : ℝ) (h : ∀ᵐ w ∂μ, f w ≤ B) :
    ∫⁻ w, ENNReal.ofReal (f w) ∂μ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top ?_
  calc ∫⁻ w, ENNReal.ofReal (f w) ∂μ ≤ ∫⁻ _, ENNReal.ofReal B ∂μ :=
        lintegral_mono_ae (h.mono fun w hw => ENNReal.ofReal_le_ofReal hw)
    _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]

/-- For strengths `≥ 0` and heights `a, ξ ≥ 0`: `Σ_y |(S_a − S_ξ)_{yx}|² ≤ 4`. -/
private theorem budgetMean_hsum_le {K : ℕ} [NeZero K] (w : (Site K → ℝ) × (Site K → ℝ))
    (hw : ∀ z, 0 ≤ w.2 z) (E : ℝ) {a ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 ≤ ξ) (x : Site K) :
    ∑ y, ‖(scatMatrix (torusHam K w.1) w.2 E a - scatMatrix (torusHam K w.1) w.2 E ξ) y x‖ ^ 2
      ≤ 4 := by
  have h1 := budgetMean_col_le w hw E ha x
  have h2 := budgetMean_col_le w hw E hξ x
  have hpt : ∀ y, ‖(scatMatrix (torusHam K w.1) w.2 E a -
      scatMatrix (torusHam K w.1) w.2 E ξ) y x‖ ^ 2 ≤
      2 * ‖scatMatrix (torusHam K w.1) w.2 E a y x‖ ^ 2 +
        2 * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 := fun y => by
    rw [Matrix.sub_apply]
    have h := norm_sub_le (scatMatrix (torusHam K w.1) w.2 E a y x)
      (scatMatrix (torusHam K w.1) w.2 E ξ y x)
    nlinarith [norm_nonneg (scatMatrix (torusHam K w.1) w.2 E a y x -
      scatMatrix (torusHam K w.1) w.2 E ξ y x),
      sq_nonneg (‖scatMatrix (torusHam K w.1) w.2 E a y x‖ -
        ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖)]
  calc _ ≤ ∑ y, (2 * ‖scatMatrix (torusHam K w.1) w.2 E a y x‖ ^ 2 +
        2 * ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2) := Finset.sum_le_sum fun y _ => hpt y
    _ = 2 * (∑ y, ‖scatMatrix (torusHam K w.1) w.2 E a y x‖ ^ 2) +
        2 * ∑ y, ‖scatMatrix (torusHam K w.1) w.2 E ξ y x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 := by linarith

/-- (M0)–(M3) for the copied column `d̃_x = F_{ρ(x)}(w|_{x+Box(⌊L_*/4⌋)})` on a reference torus
`N` with `P_* ∣ N`, `N ≥ 2L_*`, `log N ≤ M²`. -/
theorem ct_budget_mean {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ (L : ℕ) [NeZero L], L = auxSide M → ∀ (N : ℕ) [NeZero N], candPeriod M ∣ N →
    2 * L ≤ N → Real.log N ≤ M ^ (2 : ℝ) → ∀ c₀ : Site N,
      (∀ x, Integrable (fun w => ctColEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) x)
          (stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac (1, 0))) ∧
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, |ctColEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) x -
          ctCopyCol L N (L / 4) ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E (Real.sqrt (etaF M))
            (ctResid (candPeriod M) c₀ x) (ctWindow N (L / 4) x w)|
          ∂(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac (1, 0)) ≤
        etaF M ^ (1 / 24 : ℝ) ∧
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w,
          ctCopyCol L N (L / 4) ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E (Real.sqrt (etaF M))
            (ctResid (candPeriod M) c₀ x) (ctWindow N (L / 4) x w)
          ∂(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac (1, 0)) ≤
        Real.pi ^ 2 / 2 * (((L : ℝ) ^ 2)⁻¹ * ∫ w, ctTrunc (etaF M ^ (-(1 / 12 : ℝ)))
            (scatMatrix (torusHam L w.1) w.2 cc.E (Real.sqrt (etaF M)))
            ∂(stdExposed χ M D₁ D₂ Db cc L 0 fun _ => Measure.dirac (1, 0)) + 1) ∧
      ∀ ρ : ℕ × ℕ, Measurable (ctCopyCol L N (L / 4) ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E
          (Real.sqrt (etaF M)) ρ) ∧
        ∀ u : Win (L / 4) → ℝ × ℝ, (∀ v, 0 ≤ (u v).2) →
          0 ≤ ctCopyCol L N (L / 4) ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E (Real.sqrt (etaF M)) ρ u ∧
          ctCopyCol L N (L / 4) ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E (Real.sqrt (etaF M)) ρ u ≤
            8 * (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 := by
  obtain ⟨M₁, h₁⟩ := exposed_average hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₂, h₂⟩ := fourth_moment hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb 1 one_pos
  obtain ⟨M₃, h₃⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₄, h₄⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  obtain ⟨M₅, h₅⟩ := budgetMean_scales
  refine ⟨max (max M₁ M₂) (max (max M₃ M₄) M₅),
    fun M hM cc hcc L _ hL N _ hPN hLN hlog c₀ => ?_⟩
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMM₂ : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMM₃ : M₃ ≤ M :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have hMM₄ : M₄ ≤ M :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have hMM₅ : M₅ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨hM30, hP100, hPM, hsqrt⟩ := h₅ M hMM₅
  have hsc := h₄ M hMM₄
  have h1000 : 1000 * cellSide M ≤ L := hL ▸ hsc.2.2.2.2.1
  have hPL : candPeriod M ∣ L := hL ▸ hsc.2.2.2.2.2.1
  have hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := h₃ M hMM₃ cc hcc
  set μN := stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))
    with hμN
  set μL := stdExposed χ M D₁ D₂ Db cc L 0 fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))
    with hμL
  have hμNp : IsProbabilityMeasure μN :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  have hμLp : IsProbabilityMeasure μL :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  -- the scales
  set P := transP M with hPdef
  have hM1 : 1 ≤ M := by linarith
  set η := etaF M with hηdef
  have hη : η = Real.exp (-128 * P) := rfl
  set a := Real.sqrt η with hadef
  have ha : a = Real.exp (-(64 * P)) := by
    rw [hadef, hη, show -128 * P = -(64 * P) + -(64 * P) by ring, Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  have ha0 : 0 < a := by rw [ha]; exact Real.exp_pos _
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.exp_le_one_iff.2 (by linarith)
  set r₀ := η ^ (-(1 / 12 : ℝ)) with hr₀def
  have hr₀ : r₀ = Real.exp (32 / 3 * P) := by
    rw [hr₀def, hη, ← Real.exp_mul]; congr 1; ring
  have hr₀0 : 0 < r₀ := by rw [hr₀]; exact Real.exp_pos _
  set r := ⌊r₀⌋₊ with hrdef
  have hrr₀ : (r : ℝ) ≤ r₀ := Nat.floor_le hr₀0.le
  have hr₀r : r₀ < r + 1 := Nat.lt_floor_add_one r₀
  have hrr₀2 : (r : ℝ) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hrr₀ 2
  have hσ1 : markProb M ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the sides
  have hLM : M ^ 4 * Real.exp (64 * P) ≤ (L : ℝ) := by rw [hL]; exact budgetMean_side_ge hM1
  have hM3 : 27000 ≤ M ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hM30 3
    norm_num at this
    linarith
  have hM4 : 27000 * M ≤ M ^ 4 := by nlinarith
  have he64 : 1 ≤ Real.exp (64 * P) := Real.one_le_exp (by linarith)
  have hM4L : M ^ 4 ≤ (L : ℝ) := le_trans (le_mul_of_one_le_right (by positivity) he64) hLM
  have hPst := budgetMean_period_le hM1
  have hL4 : 4 * candPeriod M + 8 ≤ L := by
    have : ((4 * candPeriod M + 8 : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
    exact_mod_cast this
  set Rw := L / 4 with hRw
  set Rc := L / 8 with hRc
  have hRcR : (L : ℝ) ≤ 8 * Rc + 7 := by
    have : L ≤ 8 * Rc + 7 := by omega
    exact_mod_cast this
  have hrRc : r ≤ Rc := by
    have h1 : r₀ ≤ Real.exp (64 * P) := by rw [hr₀]; exact Real.exp_le_exp.2 (by linarith)
    have h2 : 16 * Real.exp (64 * P) ≤ M ^ 4 * Real.exp (64 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h3 : (r : ℝ) ≤ Rc := by linarith
    exact_mod_cast h3
  have hRcRw : Rc ≤ Rw := by omega
  have hLc5 : 2 * Rc + 5 ≤ L := by omega
  have hNc5 : 2 * Rc + 5 ≤ N := by omega
  have hLw : 2 * Rw < L := by omega
  have hRwL : 2 * Rw + 2 * candPeriod M ≤ L := by omega
  have hRwN : 2 * Rw + 2 * candPeriod M ≤ N := by omega
  have hrL : 2 * r < L := by omega
  have h1000N : 1000 * cellSide M ≤ N := by omega
  -- the Combes–Thomas error
  set ε := 32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ Real.exp (-(64 * P)) := by
    refine budgetMean_eps hM30 hPM ha ?_
    have haL : M ^ 4 ≤ a * L := by
      have e : a * (M ^ 4 * Real.exp (64 * P)) = M ^ 4 := by
        rw [ha, mul_left_comm, ← Real.exp_add]; simp
      calc M ^ 4 = a * (M ^ 4 * Real.exp (64 * P)) := e.symm
        _ ≤ a * L := mul_le_mul_of_nonneg_left hLM ha0.le
    have := mul_le_mul_of_nonneg_left hRcR ha0.le
    linarith
  -- strengths in `[0, 1]` almost surely
  have hNae := budgetMean_exposed_unit (L := N) χ M D₁ D₂ Db cc c₀ hσ1
  have hLae := budgetMean_exposed_unit (L := L) χ M D₁ D₂ Db cc 0 hσ1
  -- the copied column
  set F := fun ρ u => ctCopyCol L N Rw r cc.E a ρ u with hFdef
  have hFm : ∀ ρ, Measurable (F ρ) := fun ρ => budgetMean_copyCol_measurable L N Rw r cc.E a ρ
  have hF0 : ∀ ρ u, 0 ≤ F ρ u := fun ρ u => budgetMean_copyCol_nonneg L N Rw r cc.E a ρ u
  have hFB : ∀ ρ u, (∀ v, 0 ≤ (u v).2) → F ρ u ≤ 8 * r₀ ^ 2 := fun ρ u hu =>
    (budgetMean_copyCol_bound L N Rw r hrL cc.E ha0.le ρ u hu).2.trans (by linarith)
  refine ⟨?_, ?_, ?_, fun ρ => ⟨hFm ρ, fun u hu => ⟨hF0 ρ u, hFB ρ u hu⟩⟩⟩
  · -- (M0)
    intro x
    refine budgetMean_integrable μN (budgetMean_colsum_measurable (chordSq N x) cc.E 0 x)
      (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) (hNae.mono fun w hw => ?_)
    exact budgetMean_colsum_le (chordSq N x) _
      (fun y => ⟨budgetMean_chordSq_nonneg x y, chordSq_le_diam x y⟩) w (fun z => (hw z).1)
      cc.E le_rfl x
  · -- (M1)
    set t := Real.exp (-(28 * P)) with htdef
    have ht : 0 < t := Real.exp_pos _
    set c1 := Real.pi ^ 2 / 16 / r₀ ^ 2 with hc1
    set c2 := 8 * r₀ ^ 2 * (2 * t + ε ^ 2 / t) with hc2
    set c3 := 8 * r₀ ^ 2 / t with hc3
    set q : Site N → (Site N → ℝ) × (Site N → ℝ) → ℝ := fun x w =>
      ∑ y, chordSq N x y ^ 2 * ‖scatMatrix (torusHam N w.1) w.2 cc.E 0 y x‖ ^ 2 with hqdef
    set h : Site N → (Site N → ℝ) × (Site N → ℝ) → ℝ := fun x w =>
      ∑ y, ‖(scatMatrix (torusHam N w.1) w.2 cc.E a -
        scatMatrix (torusHam N w.1) w.2 cc.E 0) y x‖ ^ 2 with hhdef
    have hqm : ∀ x, Measurable (q x) := fun x =>
      budgetMean_colsum_measurable (fun y => chordSq N x y ^ 2) cc.E 0 x
    have hDN : ∀ x y, 0 ≤ chordSq N x y ^ 2 ∧
        chordSq N x y ^ 2 ≤ (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) ^ 2 := fun x y =>
      ⟨sq_nonneg _, pow_le_pow_left₀ (budgetMean_chordSq_nonneg x y) (chordSq_le_diam x y) 2⟩
    have hqint : ∀ x, Integrable (q x) μN := fun x =>
      budgetMean_integrable μN (hqm x) _ (hNae.mono fun w hw =>
        budgetMean_colsum_le (fun y => chordSq N x y ^ 2) _ (hDN x) w (fun z => (hw z).1) cc.E
          le_rfl x)
    have hhm : ∀ x, Measurable (h x) := fun x =>
      Finset.measurable_sum _ fun y _ =>
        (((budgetMean_meas_S cc.E a y x).sub (budgetMean_meas_S cc.E 0 y x)).norm).pow_const 2
    have hhint : ∀ x, Integrable (h x) μN := fun x =>
      budgetMean_integrable μN (hhm x) 4 (hNae.mono fun w hw =>
        ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
          budgetMean_hsum_le w (fun z => (hw z).1) cc.E ha0.le le_rfl x⟩)
    have hpt : ∀ x, ∫ w, |ctColEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) x -
        F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w)| ∂μN ≤
        c1 * ∫ w, q x w ∂μN + c2 + c3 * ∫ w, h x w ∂μN := by
      intro x
      have hi1 : Integrable (fun w => c1 * q x w + c2) μN :=
        ((hqint x).const_mul c1).add (integrable_const c2)
      have hi2 : Integrable (fun w => c1 * q x w + c2 + c3 * h x w) μN :=
        hi1.add ((hhint x).const_mul c3)
      have hle := integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _) hi2
        (hNae.mono fun w hw => budgetMean_pt_dist Rw Rc r hrRc hRcRw hNc5 hLc5 hLw hrr₀ hr₀0
          hr₀r cc.E ha0 ha1 ht (ctResid (candPeriod M) c₀ x) x w hw)
      rw [integral_add hi1 ((hhint x).const_mul c3),
        integral_add ((hqint x).const_mul c1) (integrable_const c2), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hle
      exact hle
    have hcard : ∀ u : ℝ, ∑ _x : Site N, u = (N : ℝ) ^ 2 * u := fun u => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
      ring
    have hQ : ∑ x, ∫ w, q x w ∂μN = ∫ w, ∑ i, ∑ j, chordSq N i j ^ 2 *
        ‖scatMatrix (torusHam N w.1) w.2 cc.E 0 i j‖ ^ 2 ∂μN := by
      rw [← integral_finsetSum _ fun x _ => hqint x]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hqdef]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [budgetMean_chordSq_comm]
    have hH : ∑ x, ∫ w, h x w ∂μN = ∫ w, ∑ i, ∑ j, ‖(scatMatrix (torusHam N w.1) w.2 cc.E a -
        scatMatrix (torusHam N w.1) w.2 cc.E 0) i j‖ ^ 2 ∂μN := by
      rw [← integral_finsetSum _ fun x _ => hhint x]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hhdef]
      rw [Finset.sum_comm]
    have hfour := h₂ M hMM₂ cc hcc N hPN h1000N hlog c₀
    have hexp := (h₁ M hMM₁ cc hcc N hPN c₀ (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ)))
      (fun _ => inferInstance)
      (fun _ => by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 zero_le_one) 0
      (fun _ => le_rfl) cc.E 0 a le_rfl ha0).2
    simp only [add_zero] at hexp
    have hHSm : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ∑ i, ∑ j,
        ‖(scatMatrix (torusHam N w.1) w.2 cc.E a -
          scatMatrix (torusHam N w.1) w.2 cc.E 0) i j‖ ^ 2 :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (((budgetMean_meas_S cc.E a i j).sub (budgetMean_meas_S cc.E 0 i j)).norm).pow_const 2
    have hHS : ∫ w, ∑ i, ∑ j, ‖(scatMatrix (torusHam N w.1) w.2 cc.E a -
        scatMatrix (torusHam N w.1) w.2 cc.E 0) i j‖ ^ 2 ∂μN ≤
        12 * Real.sqrt M * (N : ℝ) ^ 2 * a := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => by positivity)
        hHSm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hexp
    have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
      positivity
    have hHS' : ((N : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ j, ‖(scatMatrix (torusHam N w.1) w.2 cc.E a -
        scatMatrix (torusHam N w.1) w.2 cc.E 0) i j‖ ^ 2 ∂μN ≤ 12 * Real.sqrt M * a := by
      rw [inv_mul_le_iff₀ hN0]
      linarith
    have hc10 : 0 ≤ c1 := by positivity
    have hc30 : 0 ≤ c3 := by positivity
    have hsum : ((N : ℝ) ^ 2)⁻¹ * ∑ x, (c1 * ∫ w, q x w ∂μN + c2 + c3 * ∫ w, h x w ∂μN) =
        c1 * (((N : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ j, chordSq N i j ^ 2 *
          ‖scatMatrix (torusHam N w.1) w.2 cc.E 0 i j‖ ^ 2 ∂μN) + c2 +
        c3 * (((N : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ j, ‖(scatMatrix (torusHam N w.1) w.2 cc.E a -
          scatMatrix (torusHam N w.1) w.2 cc.E 0) i j‖ ^ 2 ∂μN) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, ← Finset.mul_sum,
        ← Finset.mul_sum, hQ, hH, mul_add, mul_add, inv_mul_cancel_left₀ hN0.ne']
      ring
    have hη24 : η ^ (1 / 24 : ℝ) = Real.exp (-(16 / 3 * P)) := by
      rw [hη, ← Real.exp_mul]; congr 1; ring
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, |ctColEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) x -
          F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w)| ∂μN
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ x, (c1 * ∫ w, q x w ∂μN + c2 + c3 * ∫ w, h x w ∂μN) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ ≤ c1 * Real.exp (8 * P + 1 * P) + c2 + c3 * (12 * Real.sqrt M * a) := by
          rw [hsum]
          have := mul_le_mul_of_nonneg_left hfour hc10
          have := mul_le_mul_of_nonneg_left hHS' hc30
          linarith
      _ ≤ η ^ (1 / 24 : ℝ) := by
          rw [hη24, hc1, hc2, hc3, htdef, hr₀, ha]
          exact budgetMean_num_dist hP100 hsqrt hε0.le hε
  · -- (M2)
    have hfinN : ∀ x, ∫⁻ w, ENNReal.ofReal (F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w))
        ∂μN ≠ ⊤ := fun x =>
      budgetMean_lintegral_ne_top μN _ (8 * r₀ ^ 2) (hNae.mono fun w hw =>
        hFB _ _ fun v => (hw _).1)
    have hfinL : ∀ x', ∫⁻ w, ENNReal.ofReal (F (ctResid (candPeriod M) 0 x') (ctWindow L Rw x' w))
        ∂μL ≠ ⊤ := fun x' =>
      budgetMean_lintegral_ne_top μL _ (8 * r₀ ^ 2) (hLae.mono fun w hw =>
        hFB _ _ fun v => (hw _).1)
    have hW := (ct_window_average χ M D₁ D₂ Db cc hcell (Measure.dirac ((1 : ℝ), (0 : ℝ))) N L
      hPN hPL c₀ 0 Rw hRwN hRwL (fun ρ u => ENNReal.ofReal (F ρ u))
      (fun ρ => ENNReal.measurable_ofReal.comp (hFm ρ))).1
    -- the truncated column on the auxiliary torus
    set T : Site L → (Site L → ℝ) × (Site L → ℝ) → ℝ := fun x' w =>
      ∑ y, (if (torusDist x' y : ℝ) ≤ r₀ then chordSq L x' y else 0) *
        ‖scatMatrix (torusHam L w.1) w.2 cc.E a y x'‖ ^ 2 with hTdef
    have hTeq : ∀ x' w, (∑ y, if (torusDist x' y : ℝ) ≤ r₀ then
        chordSq L x' y * ‖scatMatrix (torusHam L w.1) w.2 cc.E a y x'‖ ^ 2 else 0) = T x' w :=
      fun x' w => Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    have hTc : ∀ x' y, 0 ≤ (if (torusDist x' y : ℝ) ≤ r₀ then chordSq L x' y else 0) ∧
        (if (torusDist x' y : ℝ) ≤ r₀ then chordSq L x' y else 0) ≤
          8 * (L : ℝ) ^ 2 / Real.pi ^ 2 := fun x' y => by
      split_ifs
      · exact ⟨budgetMean_chordSq_nonneg _ _, chordSq_le_diam _ _⟩
      · exact ⟨le_rfl, by positivity⟩
    have hTint : ∀ x', Integrable (T x') μL := fun x' =>
      budgetMean_integrable μL (budgetMean_colsum_measurable _ cc.E a x') _
        (hLae.mono fun w hw => budgetMean_colsum_le _ _ (hTc x') w (fun z => (hw z).1) cc.E
          ha0.le x')
    have hptL : ∀ x', ∫ w, F (ctResid (candPeriod M) 0 x') (ctWindow L Rw x' w) ∂μL ≤
        Real.pi ^ 2 / 2 * ∫ w, T x' w ∂μL + 20 * r₀ ^ 2 * ε := by
      intro x'
      have hi : Integrable (fun w => Real.pi ^ 2 / 2 * T x' w + 20 * r₀ ^ 2 * ε) μL :=
        ((hTint x').const_mul _).add (integrable_const _)
      have hle := integral_mono_of_nonneg (ae_of_all _ fun w => hF0 _ _) hi
        (hLae.mono fun w hw => (budgetMean_pt_mean (N := N) Rw Rc r hrRc hRcRw hLc5 hLw hrr₀
          cc.E ha0 ha1 (ctResid (candPeriod M) 0 x') x' w hw).trans_eq (by rw [hTeq]))
      rw [integral_add ((hTint x').const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hle
      exact hle
    have hcardL : ∀ u : ℝ, ∑ _x : Site L, u = (L : ℝ) ^ 2 * u := fun u => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
      ring
    have hTsum : ∑ x', ∫ w, T x' w ∂μL = ∫ w, ctTrunc r₀
        (scatMatrix (torusHam L w.1) w.2 cc.E a) ∂μL := by
      rw [← integral_finsetSum _ fun x' _ => hTint x']
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      unfold ctTrunc
      exact Finset.sum_congr rfl fun x' _ => (hTeq x' w).symm
    have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
      positivity
    have hsmall : 20 * r₀ ^ 2 * ε ≤ Real.pi ^ 2 / 2 := by
      have h1 : 20 * r₀ ^ 2 * ε ≤ 20 * Real.exp (64 / 3 * P + -(64 * P)) := by
        rw [Real.exp_add, hr₀, sq, ← Real.exp_add]
        have : 32 / 3 * P + 32 / 3 * P = 64 / 3 * P := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 20 *
          Real.exp (64 / 3 * P))
        linarith
      have h2 : 20 * Real.exp (64 / 3 * P + -(64 * P)) ≤ Real.exp 0 :=
        budgetMean_exp_le (by linarith)
      rw [Real.exp_zero] at h2
      have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      linarith only [h1, h2, hpi]
    have hW' : ((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w,
        ENNReal.ofReal (F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w)) ∂μN =
        ((L : ℝ≥0∞) ^ 2)⁻¹ * ∑ x', ∫⁻ w,
        ENNReal.ofReal (F (ctResid (candPeriod M) 0 x') (ctWindow L Rw x' w)) ∂μL := by
      beta_reduce at hW
      exact hW
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w) ∂μN
        = (((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w,
            ENNReal.ofReal (F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w)) ∂μN).toReal :=
          budgetMean_avg_toReal μN (fun x w => F (ctResid (candPeriod M) c₀ x) (ctWindow N Rw x w))
            (fun x => (hFm _).comp (ctWindow_measurable N Rw x)) (fun x w => hF0 _ _) hfinN
      _ = (((L : ℝ≥0∞) ^ 2)⁻¹ * ∑ x', ∫⁻ w,
            ENNReal.ofReal (F (ctResid (candPeriod M) 0 x') (ctWindow L Rw x' w)) ∂μL).toReal := by
          rw [hW']
      _ = ((L : ℝ) ^ 2)⁻¹ * ∑ x', ∫ w, F (ctResid (candPeriod M) 0 x') (ctWindow L Rw x' w) ∂μL :=
          (budgetMean_avg_toReal μL (fun x w => F (ctResid (candPeriod M) 0 x)
            (ctWindow L Rw x w)) (fun x => (hFm _).comp (ctWindow_measurable L Rw x))
            (fun x w => hF0 _ _) hfinL).symm
      _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ x', (Real.pi ^ 2 / 2 * ∫ w, T x' w ∂μL + 20 * r₀ ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ => hptL x') (by positivity)
      _ = Real.pi ^ 2 / 2 * (((L : ℝ) ^ 2)⁻¹ * ∫ w, ctTrunc r₀
            (scatMatrix (torusHam L w.1) w.2 cc.E a) ∂μL) + 20 * r₀ ^ 2 * ε := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hTsum, hcardL, mul_add,
            inv_mul_cancel_left₀ hL0.ne']
          ring
      _ ≤ Real.pi ^ 2 / 2 * (((L : ℝ) ^ 2)⁻¹ * ∫ w, ctTrunc r₀
            (scatMatrix (torusHam L w.1) w.2 cc.E a) ∂μL + 1) := by
          rw [mul_add, mul_one]
          linarith

end Mean

end Anderson2D.Native
