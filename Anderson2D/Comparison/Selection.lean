module

public import Anderson2D.Comparison.InnerCut
public import Anderson2D.Comparison.TwoCopies
public import Anderson2D.Comparison.OuterBlock
public import Anderson2D.Comparison.CutResponse

/-!
# The selection event at the exterior probe, (46.10)

The event that the transmission at the probe `j` of the outer copy exceeds `θ/2`, and its three
bounds: the probability that it misses a large transmission, the block energy at `X` on it, and
the block of the scattering matrix between `X` and the outer annulus during the outer clock.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Select

variable {N : ℕ} [NeZero N]

/-- The selection event `𝓗_z = {h_z(ŵ) > θ/2}`, `ŵ` the reflection at `j` of the outer copy
(§46.1.4). -/
def selectEvent (Lc P : ℕ) (c₀ i j : Site N) (h E γ : ℝ) (z : ℂ) (θ : ℝ) :
    Set (Sample N × Sample N × Sample N) :=
  {ω | θ / 2 < transFun z (probedScat N E γ i j (outerCopy Lc P c₀ i h ω) j j)}

end Select

/-! ### The two-port transform of a unitary matrix -/

section Port

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private theorem sel_norm_add_sq (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The denominator of (46.9): `‖1 - z S_jj‖ ≥ 1 - ‖z‖` for a unitary `S`. -/
private theorem sel_denom {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) (z : ℂ) :
    1 - ‖z‖ ≤ ‖1 - z * S j j‖ := by
  have hr : ‖S j j‖ ≤ 1 := entry_norm_bound_of_unitary hS j j
  have h1 : ‖z * S j j‖ ≤ ‖z‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg (S j j)]
  have h2 := norm_sub_norm_le (1 : ℂ) (z * S j j)
  rw [norm_one] at h2
  linarith

/-- The transmission `√(1 - |z|²)` of the two-port has modulus at most `1`. -/
private theorem sel_portTrans_le (z : ℂ) : ‖portTrans z‖ ≤ 1 := by
  unfold portTrans
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (1 - Complex.normSq z) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg z])
    _ = 1 := Real.sqrt_one

/-- An entry of row `x ≠ j` of `S(z)` of (46.9):
`|S(z)_xy|² ≤ 2|S_xy|² + 2(1 - |z|)⁻²|S_xj|²` for a unitary `S`. -/
private theorem sel_redheffer_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {j x : ι}
    (hx : x ≠ j) {z : ℂ} (hz : ‖z‖ < 1) (y : ι) :
    ‖redheffer S j z x y‖ ^ 2 ≤ 2 * ‖S x y‖ ^ 2 + 2 * ((1 - ‖z‖) ^ 2)⁻¹ * ‖S x j‖ ^ 2 := by
  have hd := sel_denom hS j z
  have hy0 : 0 < 1 - ‖z‖ := by linarith
  have hq : ‖S x j‖ / ‖1 - z * S j j‖ ≤ ‖S x j‖ / (1 - ‖z‖) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hy0 hd
  have hq2 : (‖S x j‖ / (1 - ‖z‖)) ^ 2 = ((1 - ‖z‖) ^ 2)⁻¹ * ‖S x j‖ ^ 2 := by
    field_simp
  have hq0 : 0 ≤ ‖S x j‖ / (1 - ‖z‖) := div_nonneg (norm_nonneg _) hy0.le
  by_cases hyj : y = j
  · rw [hyj]
    simp only [redheffer, hx, ↓reduceIte]
    have hb : ‖portTrans z * S x j / (1 - z * S j j)‖ ≤ ‖S x j‖ / (1 - ‖z‖) := by
      rw [norm_div, norm_mul]
      calc ‖portTrans z‖ * ‖S x j‖ / ‖1 - z * S j j‖ ≤ 1 * ‖S x j‖ / ‖1 - z * S j j‖ := by
            gcongr
            exact sel_portTrans_le z
        _ ≤ _ := by rw [one_mul]; exact hq
    calc _ ≤ (‖S x j‖ / (1 - ‖z‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = ((1 - ‖z‖) ^ 2)⁻¹ * ‖S x j‖ ^ 2 := hq2
      _ ≤ _ := by
        have h1 : 0 ≤ ((1 - ‖z‖) ^ 2)⁻¹ * ‖S x j‖ ^ 2 := by positivity
        nlinarith [sq_nonneg ‖S x j‖]
  · simp only [redheffer, hx, hyj, ↓reduceIte]
    have hb : ‖z * S x j * S j y / (1 - z * S j j)‖ ≤ ‖S x j‖ / (1 - ‖z‖) := by
      rw [norm_div, norm_mul, norm_mul]
      have h1 : ‖z‖ ≤ 1 := hz.le
      have h2 : ‖S j y‖ ≤ 1 := entry_norm_bound_of_unitary hS j y
      calc ‖z‖ * ‖S x j‖ * ‖S j y‖ / ‖1 - z * S j j‖ ≤ 1 * ‖S x j‖ * 1 / ‖1 - z * S j j‖ := by
            gcongr
        _ ≤ _ := by rw [one_mul, mul_one]; exact hq
    calc _ ≤ 2 * ‖S x y‖ ^ 2 + 2 * ‖z * S x j * S j y / (1 - z * S j j)‖ ^ 2 :=
          sel_norm_add_sq _ _
      _ ≤ 2 * ‖S x y‖ ^ 2 + 2 * (‖S x j‖ / (1 - ‖z‖)) ^ 2 := by
          gcongr
      _ = _ := by rw [hq2]; ring

/-- The block of `S(z)` of (46.9) from `X ∌ j` to `Y`:
`‖S(z)_{X,Y}‖² ≤ 2‖S_{X,Y}‖² + 2(1 - |z|)⁻²|Y| ‖S_{X,j}‖²`. -/
private theorem sel_sum_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {j : ι} {z : ℂ}
    (hz : ‖z‖ < 1) (X Y : Finset ι) (hX : j ∉ X) :
    ∑ x ∈ X, ∑ y ∈ Y, ‖redheffer S j z x y‖ ^ 2 ≤
      2 * (∑ x ∈ X, ∑ y ∈ Y, ‖S x y‖ ^ 2) +
        2 * ((1 - ‖z‖) ^ 2)⁻¹ * Y.card * ∑ x ∈ X, ‖S x j‖ ^ 2 := by
  calc _ ≤ ∑ x ∈ X, ∑ y ∈ Y, (2 * ‖S x y‖ ^ 2 + 2 * ((1 - ‖z‖) ^ 2)⁻¹ * ‖S x j‖ ^ 2) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ =>
          sel_redheffer_le hS (fun h => hX (by rw [← h]; exact hx)) hz y
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        refine congrArg₂ _ rfl (Finset.sum_congr rfl fun x _ => by ring)

/-- `A_X = ‖S_{X, Xᶜ}‖²_HS ≤ ‖S_{X, Y}‖²_HS` for a symmetric `S` whose entries from `X` vanish
off `X ∪ Y` (§46.1.4). -/
private theorem sel_block_le {U : Matrix ι ι ℂ} (hU : Uᵀ = U) (X Y : Finset ι)
    (h0 : ∀ a ∈ X, ∀ b, b ∉ X → b ∉ Y → U a b = 0) :
    blockEnergy U X ≤ ∑ a ∈ X, ∑ b ∈ Y, ‖U a b‖ ^ 2 := by
  have hs : ∀ a b, U a b = U b a := fun a b => by rw [← transpose_apply U b a, hU]
  set g : ι → ι → ℝ := fun a b => if a ∈ X then (if b ∈ Y then ‖U a b‖ ^ 2 else 0) else 0
    with hg
  have hg0 : ∀ a b, 0 ≤ g a b := fun a b => by
    simp only [hg]; split_ifs <;> positivity
  have hpt : ∀ a b, ‖U a b‖ ^ 2 * ((if a ∈ X then (1 : ℝ) else 0) -
      (if b ∈ X then 1 else 0)) ^ 2 ≤ g a b + g b a := by
    intro a b
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · simp only [ha, hb, ↓reduceIte, sub_self]
      nlinarith [hg0 a b, hg0 b a]
    · simp only [ha, hb, ↓reduceIte, sub_zero, one_pow, mul_one]
      by_cases hbY : b ∈ Y
      · have : g a b = ‖U a b‖ ^ 2 := by simp only [hg, ha, hbY, ↓reduceIte]
        linarith [hg0 b a]
      · rw [h0 a ha b hb hbY, norm_zero]
        nlinarith [hg0 a b, hg0 b a]
    · simp only [ha, hb, ↓reduceIte, zero_sub, even_two, Even.neg_pow, one_pow, mul_one]
      by_cases haY : a ∈ Y
      · have : g b a = ‖U b a‖ ^ 2 := by simp only [hg, hb, haY, ↓reduceIte]
        rw [hs a b]
        linarith [hg0 a b]
      · rw [hs a b, h0 b hb a ha haY, norm_zero]
        nlinarith [hg0 a b, hg0 b a]
    · simp only [ha, hb, ↓reduceIte, sub_self]
      nlinarith [hg0 a b, hg0 b a]
  have hsum : ∑ a, ∑ b, g a b = ∑ a ∈ X, ∑ b ∈ Y, ‖U a b‖ ^ 2 := by
    symm
    calc ∑ a ∈ X, ∑ b ∈ Y, ‖U a b‖ ^ 2 = ∑ a ∈ X, ∑ b ∈ Y, g a b :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
            simp only [hg, ha, hb, ↓reduceIte]
      _ = ∑ a ∈ X, ∑ b, g a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_subset (Finset.subset_univ Y)
            fun b _ hb => by simp only [hg, hb, ↓reduceIte, ite_self]
      _ = ∑ a, ∑ b, g a b :=
          Finset.sum_subset (Finset.subset_univ X) fun a _ ha =>
            Finset.sum_eq_zero fun b _ => by simp only [hg, ha, ↓reduceIte]
  unfold blockEnergy dataEnergy
  have hle : ∑ a, ∑ b, ‖U a b‖ ^ 2 * ((if a ∈ X then (1 : ℝ) else 0) -
      (if b ∈ X then 1 else 0)) ^ 2 ≤ ∑ a, ∑ b, (g a b + g b a) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
  have hsplit : ∑ a, ∑ b, (g a b + g b a) = 2 * ∑ a, ∑ b, g a b := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => g b a)]
    ring
  rw [hsplit, hsum] at hle
  linarith

omit [Fintype ι] in
/-- An entry `S(z)_xb`, `x, b ≠ j`, vanishes when `S_xb = S_jb = 0`. -/
private theorem sel_redheffer_zero {S : Matrix ι ι ℂ} {j x b : ι} (hx : x ≠ j) (hb : b ≠ j)
    (h1 : S x b = 0) (h2 : S j b = 0) (z : ℂ) : redheffer S j z x b = 0 := by
  simp only [redheffer, hx, hb, ↓reduceIte, h1, h2, mul_zero, zero_div, add_zero]

end Port

/-! ### The probed scattering matrix on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem sel_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem sel_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, sel_hop_transpose, Matrix.diagonal_transpose]

/-- The entries of `S_ξ = I + 2i U G_ξ U`, `U = diag √a`. -/
private theorem sel_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E ξ : ℝ) (x y : Site N) :
    scatMatrix H a E ξ x y = (if x = y then 1 else 0) + 2 * Complex.I *
      (((Real.sqrt (a x) : ℝ) : ℂ) * scatResolvent H a E ξ x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

/-- `S_0` is unitary for nonnegative strengths: by Section 37.2.1 when `Ĥ - E - iD` is
invertible, and `S_0 = 1` otherwise. -/
private theorem sel_scat_unitary (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix (torusHam N v) a E 0 ∈ unitaryGroup (Site N) ℂ := by
  by_cases hdet : IsUnit (scatArg (torusHam N v) a E 0).det
  · exact scatMatrix_mem_unitaryGroup (sel_ham_transpose v) ha E hdet
  · have h0 : scatResolvent (torusHam N v) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have h1 : scatMatrix (torusHam N v) a E 0 = 1 := by
      simp only [scatMatrix, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [h1]
    exact one_mem _

/-- An off-diagonal entry `S_xb` vanishes when the strength at `b` vanishes. -/
private theorem sel_scat_zero (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (E ξ : ℝ)
    {x b : Site N} (hxb : x ≠ b) (hb : a b = 0) : scatMatrix H a E ξ x b = 0 := by
  rw [sel_scat_apply, hb, Real.sqrt_zero]
  simp [hxb]

end Torus

/-! ### Measurability and the strengths of the exposed law -/

section Meas

variable {N : ℕ} [NeZero N]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem sel_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem sel_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (sel_meas_det hA).inv.mul (sel_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem sel_meas_arg (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of the probed scattering matrix are measurable in the sample. -/
private theorem sel_meas_scat (γ : Site N → ℝ) (E : ℝ) (x y : Site N) :
    Measurable fun w : Sample N => scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y := by
  simp only [sel_scat_apply]
  have hst : ∀ z, Measurable fun w : Sample N => (w.2 + γ) z := fun z => by
    simp only [Pi.add_apply]
    have h : Measurable fun w : Sample N => w.2 z := (measurable_pi_apply z).comp measurable_snd
    exact h.add_const (γ z)
  have hs : ∀ z, Measurable fun w : Sample N => ((Real.sqrt ((w.2 + γ) z) : ℝ) : ℂ) := fun z =>
    Complex.measurable_ofReal.comp (hst z).sqrt
  have hres : Measurable fun w : Sample N => scatResolvent (torusHam N w.1) (w.2 + γ) E 0 x y :=
    sel_meas_inv (sel_meas_arg γ E 0) x y
  exact measurable_const.add (measurable_const.mul (((hs x).mul hres).mul (hs y)))

/-- The transmission `h_z` of an entry of the probed scattering matrix is measurable. -/
private theorem sel_meas_trans (γ : Site N → ℝ) (E : ℝ) (j : Site N) (z : ℂ) :
    Measurable fun w : Sample N =>
      transFun z (scatMatrix (torusHam N w.1) (w.2 + γ) E 0 j j) := by
  have hr := sel_meas_scat γ E j j
  have hn : Measurable Complex.normSq := Complex.continuous_normSq.measurable
  exact (measurable_const.mul (measurable_const.sub (hn.comp hr))).div
    (hn.comp (measurable_const.sub (measurable_const.mul hr)))

omit [NeZero N] in
/-- The tile mixture is measurable in the pair of samples. -/
private theorem sel_tileMix_meas (keep : Site N → Prop) :
    Measurable fun p : Sample N × Sample N => tileMix keep p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun y => ?_) (Measurable.of_eval fun y => ?_)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate, and `t = 0` at
the candidates off `A`, all strengths are nonnegative and vanish off `A` almost surely. -/
private theorem sel_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)] (A : Finset (Site L))
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1 ∧ (z ∉ A → p.1 = 0)) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z ∧ (z ∉ A → w.2 z = 0) := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c),
      0 ≤ cs.2.1 ∧ (c ∉ A → cs.2.1 = 0) := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae
          (p := fun q : ℝ × ℝ => 0 ≤ q.1 ∧ (c ∉ A → q.1 = 0)) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i : candSet L P c₀, 0 ≤ (c i).2.1 ∧ ((i : Site L) ∉ A → (c i).2.1 = 0) :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z ∧ (z ∉ A → w.2 z = 0)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun z => ?_
    have hm : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z :=
      (measurable_pi_apply z).comp measurable_snd
    rw [Set.ofPred_and]
    refine (measurableSet_le measurable_const hm).inter ?_
    by_cases hz : z ∈ A
    · simp only [hz, not_true_eq_false, false_implies, Set.ofPred_true, MeasurableSet.univ]
    · simp only [hz, not_false_eq_true, true_implies]
      exact measurableSet_eq_fun hm measurable_const
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact ⟨mul_nonneg hσ0 (hx _).1, fun hz => by rw [(hx ⟨z, h1⟩).2 hz, mul_zero]⟩
  · exact ⟨le_rfl, fun _ => rfl⟩
  · exact ⟨le_rfl, fun _ => rfl⟩

end Meas

/-! ### The statuses, the setting and the exponents -/

section Setting

/-- The completed status has relative strength `0` almost surely. -/
private theorem sel_complete_ae (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) :
    ∀ᵐ p ∂completeStatus χ Astar σ τ n, p.1 = 0 := by
  unfold completeStatus
  have hm : Measurable fun y : Fin (n + 1) → ℝ => ((0 : ℝ), ∑ k, y k) :=
    measurable_const.prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
  exact Filter.Eventually.of_forall fun _ => rfl

/-- The setting of §46 at `M ≥ 2` with `9 log M ≤ K`: `T ≥ 0`, `0 ≤ τ < 1`, `n ≥ 1` and
`s_* > 0`. -/
private theorem sel_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 2 ≤ M) (hCT : 1 ≤ CT)
    (hS : CompSetting κ C₀ C c M Y CT CN τ T cc n N)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y) :
    0 ≤ T ∧ 0 ≤ τ ∧ τ < 1 ∧ 1 ≤ n ∧ 0 < passTime M CT CN (trialMass M / Y) := by
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hS
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hKpos : 0 < trialMass M / Y := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hpass : 0 < passTime M CT CN (trialMass M / Y) := by
    unfold passTime
    rw [← hN]
    have h1 : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have h2 : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) hKpos
    positivity
  refine ⟨by rw [hT]; exact mul_nonneg (by linarith) hKpos.le,
    by rw [hτ]; exact (Real.exp_pos _).le, ?_, hn, hpass⟩
  rw [hτ, Real.exp_lt_one_iff, neg_lt_zero]
  exact hpass

/-- `x^a x ≤ x^b` for `x ≥ 1` and `a + 1 ≤ b`. -/
private theorem sel_rpow_mul_le {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a + 1 ≤ b) :
    x ^ a * x ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_add_one hx0.ne']
  exact Real.rpow_le_rpow_of_exponent_le hx h

/-- The threshold `N ≥ 8C₂/c_s + 32(c_s + 1)/θ + 10` gives `32/θ ≤ N`, `32 c_s/θ + 4 ≤ N` and
`8 C₂ ≤ c_s N`. -/
private theorem sel_consts {N θ cs C₂ : ℝ} (hθ : 0 < θ) (hcs : 0 < cs) (hC₂ : 0 < C₂)
    (hK : 8 * C₂ / cs + 32 * (cs + 1) / θ + 10 ≤ N) :
    32 / θ ≤ N ∧ cs * (32 / θ) + 4 ≤ N ∧ 8 * C₂ ≤ cs * N := by
  have e : 32 * (cs + 1) / θ = cs * (32 / θ) + 32 / θ := by ring
  have h1 : 0 ≤ 32 / θ := by positivity
  have h2 : 0 ≤ cs * (32 / θ) := by positivity
  have h3 : 0 ≤ 8 * C₂ / cs := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have h4 : 8 * C₂ / cs ≤ N := by linarith
  rw [div_le_iff₀ hcs] at h4
  linarith

/-- At time `0` of the outer clock the statuses of the stage `(P' ∪ Z_i, Z_o)` are those of the
mask `P' ∪ Z`. -/
private theorem sel_stage_zero {N : ℕ} [NeZero N] (χ : ℝ → ℝ) (M τ T : ℝ) (n : ℕ)
    (P' : Finset (Site N)) (P : ℕ) (c₀ i : Site N) (h : ℝ) :
    stageStatus χ M τ T n (P' ∪ annulusIn P c₀ i h) (annulusOut P c₀ i h) 0 =
      maskStatus χ M τ T n (P' ∪ annulus P c₀ i h) := by
  funext c
  simp only [maskStatus, stageStatus, add_zero, Finset.notMem_empty, ↓reduceIte]
  have hin : annulusIn P c₀ i h ⊆ annulus P c₀ i h := Finset.filter_subset _ _
  have hiff : c ∈ P' ∪ annulus P c₀ i h ↔
      c ∈ P' ∪ annulusIn P c₀ i h ∨ c ∈ annulusOut P c₀ i h := by
    simp only [annulusOut, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : c ∈ annulusIn P c₀ i h
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    · rintro ((h1 | h1) | ⟨h1, -⟩)
      · exact Or.inl h1
      · exact Or.inr (hin h1)
      · exact Or.inr h1
  by_cases h1 : c ∈ P' ∪ annulusIn P c₀ i h
  · simp only [h1, ↓reduceIte, hiff.2 (Or.inl h1)]
  · by_cases h2 : c ∈ annulusOut P c₀ i h
    · simp only [h1, h2, ↓reduceIte, hiff.2 (Or.inr h2)]
    · have h3 : c ∉ P' ∪ annulus P c₀ i h := fun h' => (hiff.1 h').elim h1 h2
      simp only [h1, h2, h3, ↓reduceIte]

/-- The error terms of the second bound of (46.10) [eq:SD1]:
`c_s (32/θ) A₁ + 2A₂ + 2A₃ ≤ p` when `A_k N ≤ p` and `32 c_s/θ + 4 ≤ N`. -/
private theorem sel_real2 {N p cs θ A1 A2 A3 : ℝ} (hN0 : 0 < N) (hcs : 0 ≤ cs) (hθ : 0 < θ)
    (hp0 : 0 ≤ p) (hcu : cs * (32 / θ) + 4 ≤ N) (h1 : A1 * N ≤ p) (h2 : A2 * N ≤ p)
    (h3 : A3 * N ≤ p) : cs * (32 / θ * A1) + (2 * A2 + 2 * A3) ≤ p := by
  have hk : 0 ≤ cs * (32 / θ) := by positivity
  refine le_of_mul_le_mul_right ?_ hN0
  calc (cs * (32 / θ * A1) + (2 * A2 + 2 * A3)) * N
      = cs * (32 / θ) * (A1 * N) + 2 * (A2 * N) + 2 * (A3 * N) := by ring
    _ ≤ cs * (32 / θ) * p + 2 * p + 2 * p := by
        have := mul_le_mul_of_nonneg_left h1 hk
        linarith
    _ = (cs * (32 / θ) + 4) * p := by ring
    _ ≤ N * p := mul_le_mul_of_nonneg_right hcu hp0
    _ = p * N := mul_comm _ _

/-- The error term of the third bound of (46.10) [eq:SD1]: `(2 + 2B) C ≤ p` when `C N ≤ p`,
`B C N ≤ p` and `4 ≤ N`. -/
private theorem sel_real3 {N p B C : ℝ} (hN0 : 0 < N) (hp0 : 0 ≤ p) (hN4 : 4 ≤ N)
    (h1 : C * N ≤ p) (h2 : B * C * N ≤ p) : (2 + 2 * B) * C ≤ p := by
  refine le_of_mul_le_mul_right ?_ hN0
  calc (2 + 2 * B) * C * N = 2 * (C * N) + 2 * (B * C * N) := by ring
    _ ≤ 4 * p := by linarith
    _ ≤ N * p := mul_le_mul_of_nonneg_right hN4 hp0
    _ = p * N := mul_comm _ _

/-- `C₂(ε₀ + N^{-2}√M + N^{-100B}) ≤ c_s/2` for `ε₀ ≤ c_s/(4C₂)`, `8C₂ ≤ c_s N` and
`1 ≤ M ≤ N`. -/
private theorem sel_inner_real {N M C₂ cs ε₀ : ℝ} (hN0 : 0 < N) (hN1 : 1 ≤ N) (hM0 : 0 < M)
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (hC₂ : 0 < C₂) (hε₀1 : ε₀ ≤ cs / (4 * C₂))
    (hC₂N : 8 * C₂ ≤ cs * N) :
    C₂ * (ε₀ + N ^ (-(2 : ℝ)) * Real.sqrt M + N ^ (-(10000 : ℝ))) ≤ cs / 2 := by
  set n1 : ℝ := N ^ (-(1 : ℝ)) with hn1
  have hn10 : 0 ≤ n1 := by positivity
  have hn1N : n1 * N = 1 := by
    rw [hn1, Real.rpow_neg_one]; exact inv_mul_cancel₀ hN0.ne'
  have hsq : Real.sqrt M ≤ N :=
    (Real.sqrt_le_iff.2 ⟨hM0.le, le_self_pow₀ hM1 (by norm_num)⟩).trans hMN
  have ha : N ^ (-(2 : ℝ)) * Real.sqrt M ≤ n1 := by
    calc N ^ (-(2 : ℝ)) * Real.sqrt M ≤ N ^ (-(2 : ℝ)) * N := by gcongr
      _ = n1 := by
        rw [hn1, ← Real.rpow_add_one hN0.ne']; norm_num
  have hb : N ^ (-(10000 : ℝ)) ≤ n1 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hc8 : 8 * C₂ * n1 ≤ cs := by
    calc 8 * C₂ * n1 ≤ cs * N * n1 := mul_le_mul_of_nonneg_right hC₂N hn10
      _ = cs := by rw [mul_assoc, mul_comm N n1, hn1N, mul_one]
  have hε : C₂ * ε₀ ≤ cs / 4 := by
    calc C₂ * ε₀ ≤ C₂ * (cs / (4 * C₂)) := mul_le_mul_of_nonneg_left hε₀1 hC₂.le
      _ = cs / 4 := by field_simp
  have ha' := mul_le_mul_of_nonneg_left ha hC₂.le
  have hb' := mul_le_mul_of_nonneg_left hb hC₂.le
  rw [mul_add, mul_add]
  linarith

/-- The last step of the second bound of (46.10) [eq:SD1]: from
`a ≤ c_s m + y`, `m ≤ m' + x` and `c_s x + y ≤ p`, `a ≤ c_s m' + p`. -/
private theorem sel_ennreal {a m m' : ℝ≥0∞} {cs x y p : ℝ} (hcs : 0 ≤ cs) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ha : a ≤ ENNReal.ofReal cs * m + ENNReal.ofReal y)
    (hm : m ≤ m' + ENNReal.ofReal x) (hp : cs * x + y ≤ p) :
    a ≤ ENNReal.ofReal cs * m' + ENNReal.ofReal p := by
  calc a ≤ ENNReal.ofReal cs * (m' + ENNReal.ofReal x) + ENNReal.ofReal y := by
        refine ha.trans (add_le_add ?_ le_rfl)
        exact mul_le_mul_right hm _
    _ = ENNReal.ofReal cs * m' + ENNReal.ofReal (cs * x + y) := by
        rw [mul_add, add_assoc, ← ENNReal.ofReal_mul hcs,
          ← ENNReal.ofReal_add (mul_nonneg hcs hx) hy]
    _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal hp)

end Setting

/-! ### The selected block and the outer block -/

section Bounds

variable {N : ℕ} [NeZero N]

/-- The block of `S(z)` of (46.9) from `X ∌ j` to `Y'` against the block of `S` from `X` to
`Y' ∪ {j}`: `‖S(z)_{X,Y'}‖² ≤ 2‖S_{X,Y'}‖² + 2 L K ‖S_{X, Z_o ∪ {j}}‖²` with
`(1 - |z|)⁻² ≤ L`, `|Y'| ≤ K`, for any `Z_o`. -/
private theorem sel_sum_bound {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {j : Site N} {z : ℂ} (hz : ‖z‖ < 1)
    {X Y' Zo : Finset (Site N)} (hjX : j ∉ X) {L K : ℝ} (hL' : 1 ≤ L * (1 - ‖z‖) ^ 2)
    (hK : (Y'.card : ℝ) ≤ K) :
    ∑ x ∈ X, ∑ y ∈ Y', ‖redheffer S j z x y‖ ^ 2 ≤
      2 * (∑ x ∈ X, ∑ y ∈ Y', ‖S x y‖ ^ 2) +
        2 * L * K * ∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S x y‖ ^ 2 := by
  have hL : ((1 - ‖z‖) ^ 2)⁻¹ ≤ L :=
    (inv_le_iff_one_le_mul₀ (pow_pos (by linarith) 2)).2 hL'
  refine (sel_sum_le hS hz X Y' hjX).trans ?_
  have hXj : ∑ x ∈ X, ‖S x j‖ ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S x y‖ ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun y => ‖S x y‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_insert_self j _)
  have h0 : 0 ≤ ∑ x ∈ X, ‖S x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz0 : 0 ≤ ((1 - ‖z‖) ^ 2)⁻¹ := by positivity
  have hY0 : (0 : ℝ) ≤ Y'.card := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := hz0.trans hL
  have hK0 : 0 ≤ K := hY0.trans hK
  have e1 : 2 * ((1 - ‖z‖) ^ 2)⁻¹ * (Y'.card : ℝ) * ∑ x ∈ X, ‖S x j‖ ^ 2 ≤
      2 * L * K * ∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S x y‖ ^ 2 := by
    gcongr
  linarith

/-- The third bound of (46.10) [eq:SD1] for a law `ν` of unitary probed matrices: the mean of
`‖S(z)_{X, Z_o}‖²` is at most `(2 + 2LK) r` when the mean of `‖S_{X, Z_o ∪ {j}}‖²` is at
most `r`. -/
private theorem sel_line3 (ν : Measure (Sample N)) (S : Sample N → Matrix (Site N) (Site N) ℂ)
    (X Zo : Finset (Site N)) {j : Site N} {z : ℂ} (hz : ‖z‖ < 1) (hjX : j ∉ X)
    (hunit : ∀ᵐ w ∂ν, S w ∈ unitaryGroup (Site N) ℂ) {L K r : ℝ}
    (hL : 1 ≤ L * (1 - ‖z‖) ^ 2) (hK : (Zo.card : ℝ) ≤ K) (hK0 : 0 ≤ K)
    (hW : ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S w x y‖ ^ 2) ∂ν ≤
      ENNReal.ofReal r) :
    ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ Zo, ‖redheffer (S w) j z x y‖ ^ 2) ∂ν ≤
      ENNReal.ofReal ((2 + 2 * L * K) * r) := by
  have hL0 : 0 ≤ L := le_trans (by positivity)
    ((inv_le_iff_one_le_mul₀ (pow_pos (by linarith) 2)).2 hL)
  have hc0 : 0 ≤ 2 + 2 * L * K := by positivity
  calc ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ Zo, ‖redheffer (S w) j z x y‖ ^ 2) ∂ν
      ≤ ∫⁻ w, ENNReal.ofReal (2 + 2 * L * K) *
          ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S w x y‖ ^ 2) ∂ν := by
        refine lintegral_mono_ae (hunit.mono fun w hw => ?_)
        rw [← ENNReal.ofReal_mul hc0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := sel_sum_bound (Zo := Zo) hw hz hjX hL hK
        have h2 : ∑ x ∈ X, ∑ y ∈ Zo, ‖S w x y‖ ^ 2 ≤
            ∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S w x y‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_insert _ _) fun _ _ _ => sq_nonneg _
        linarith
    _ = ENNReal.ofReal (2 + 2 * L * K) *
          ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ insert j Zo, ‖S w x y‖ ^ 2) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 + 2 * L * K) * ENNReal.ofReal r := mul_le_mul_right hW _
    _ = _ := (ENNReal.ofReal_mul hc0).symm

/-- The second bound of (46.10) [eq:SD1] for two copies `inn`, `out` of a law `μ` under `μ⊗3`,
independent, and the selection `{out ∈ H'}`: if `A ≤ 2𝒰² + L_z W` `μ`-a.s.,
`E 𝒰² ≤ c_s/2`, `E (𝒰²(ω₁) - 𝒰²(inn))₊ ≤ r` and `E W ≤ r_W`, then
`E 1_{out ∈ H'} A(ω₁) ≤ c_s P(out ∈ H') + 2r + L_z r_W`. -/
private theorem sel_line2 (μ : Measure (Sample N)) [IsProbabilityMeasure μ]
    {inn out : Sample N × Sample N × Sample N → Sample N} (hinm : Measurable inn)
    (houtm : Measurable out) (hl1 : (μ.prod (μ.prod μ)).map inn = μ)
    (hl2 : (μ.prod (μ.prod μ)).map out = μ) (hind : IndepFun inn out (μ.prod (μ.prod μ)))
    {H' : Set (Sample N)} (hH'm : MeasurableSet H') {U2 W A : Sample N → ℝ}
    (hU2m : Measurable U2) (hWm : Measurable W) (hU20 : ∀ w, 0 ≤ U2 w) (hW0 : ∀ w, 0 ≤ W w)
    {Lz cs r rW : ℝ} (hLz0 : 0 ≤ Lz) (hr : 0 ≤ r) (hrW : 0 ≤ rW)
    (hA : ∀ᵐ w ∂μ, A w ≤ 2 * U2 w + Lz * W w)
    (hU2 : ∫⁻ w, ENNReal.ofReal (U2 w) ∂μ ≤ ENNReal.ofReal (cs / 2))
    (hb : ∫⁻ ω, ENNReal.ofReal (max 0 (U2 ω.1 - U2 (inn ω))) ∂(μ.prod (μ.prod μ)) ≤
      ENNReal.ofReal r)
    (hWb : ∫⁻ w, ENNReal.ofReal (W w) ∂μ ≤ ENNReal.ofReal rW) :
    ∫⁻ ω, (out ⁻¹' H').indicator (fun ω => ENNReal.ofReal (A ω.1)) ω ∂(μ.prod (μ.prod μ)) ≤
      ENNReal.ofReal cs * (μ.prod (μ.prod μ)) (out ⁻¹' H') + ENNReal.ofReal (2 * r + Lz * rW) := by
  set Q := μ.prod (μ.prod μ) with hQ
  set H := out ⁻¹' H' with hHdef
  have hHm : MeasurableSet H := houtm hH'm
  have hφm : Measurable fun v : Sample N => ENNReal.ofReal (U2 v) :=
    ENNReal.measurable_ofReal.comp hU2m
  have hψm : Measurable (H'.indicator (1 : Sample N → ℝ≥0∞)) := measurable_one.indicator hH'm
  have hA1 : ∀ᵐ ω ∂Q, A ω.1 ≤ 2 * U2 ω.1 + Lz * W ω.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).ae hA
  -- the pointwise split
  have hpt : ∀ᵐ ω ∂Q, H.indicator (fun ω => ENNReal.ofReal (A ω.1)) ω ≤
      H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω +
        (2 * ENNReal.ofReal (max 0 (U2 ω.1 - U2 (inn ω))) +
          ENNReal.ofReal Lz * ENNReal.ofReal (W ω.1)) := by
    filter_upwards [hA1] with ω h1
    by_cases hω : ω ∈ H
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hm0 : 0 ≤ max 0 (U2 ω.1 - U2 (inn ω)) := le_max_left _ _
      have hm1 : U2 ω.1 - U2 (inn ω) ≤ max 0 (U2 ω.1 - U2 (inn ω)) := le_max_right _ _
      have hu0 := hU20 (inn ω)
      have hLW : 0 ≤ Lz * W ω.1 := mul_nonneg hLz0 (hW0 ω.1)
      calc ENNReal.ofReal (A ω.1)
          ≤ ENNReal.ofReal (2 * U2 (inn ω) + (2 * max 0 (U2 ω.1 - U2 (inn ω)) + Lz * W ω.1)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) hLW, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hLz0, ENNReal.ofReal_ofNat]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_add]
      exact zero_le
  -- the selected inner term, by independence of the two copies
  have hI1 : ∫⁻ ω, H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω ∂Q =
      2 * ((∫⁻ v, ENNReal.ofReal (U2 v) ∂μ) * Q H) := by
    have hindc := hind.comp hφm hψm
    have heq : (fun ω => H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω) =
        fun ω => 2 * (((fun v : Sample N => ENNReal.ofReal (U2 v)) ∘ inn) ω *
          ((H'.indicator (1 : Sample N → ℝ≥0∞)) ∘ out) ω) := by
      funext ω
      by_cases hω : ω ∈ H
      · have hω' : out ω ∈ H' := hω
        simp only [Set.indicator_of_mem hω, Function.comp_apply, Set.indicator_of_mem hω',
          Pi.one_apply, mul_one]
      · have hω' : out ω ∉ H' := hω
        simp only [Set.indicator_of_notMem hω, Function.comp_apply,
          Set.indicator_of_notMem hω', mul_zero]
    rw [heq, lintegral_const_mul' _ _ (by simp),
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hφm.comp hinm).aemeasurable
        (hψm.comp houtm).aemeasurable hindc]
    have e1 := lintegral_map hφm hinm (μ := Q)
    rw [hl1] at e1
    have e2 := lintegral_map hψm houtm (μ := Q)
    rw [hl2, lintegral_indicator_one hH'm] at e2
    have e3 := Measure.map_apply houtm hH'm (μ := Q)
    rw [hl2] at e3
    have e4 : ∫⁻ ω, ((H'.indicator (1 : Sample N → ℝ≥0∞)) ∘ out) ω ∂Q = Q H := e2.symm.trans e3
    rw [e4]
    congr 2
    exact e1.symm
  have hI1' : ∫⁻ ω, H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω ∂Q ≤
      ENNReal.ofReal cs * Q H := by
    have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (cs / 2) = ENNReal.ofReal cs := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hI1, ← mul_assoc, ← e2]
    exact mul_le_mul_left (mul_le_mul_right hU2 _) _
  -- the remaining two terms
  have hI2 : ∫⁻ ω, 2 * ENNReal.ofReal (max 0 (U2 ω.1 - U2 (inn ω))) ∂Q ≤
      ENNReal.ofReal (2 * r) := by
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hb _
  have hI3 : ∫⁻ ω, ENNReal.ofReal Lz * ENNReal.ofReal (W ω.1) ∂Q ≤ ENNReal.ofReal (Lz * rW) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hLz0]
    refine mul_le_mul_right ?_ _
    have e3 : ∫⁻ ω, ENNReal.ofReal (W ω.1) ∂Q = ∫⁻ w, ENNReal.ofReal (W w) ∂μ := by
      have e := lintegral_map (ENNReal.measurable_ofReal.comp hWm) measurable_fst
        (μ := μ.prod (μ.prod μ))
      rw [Measure.map_fst_prod, measure_univ, one_smul] at e
      exact e.symm
    rw [e3]
    exact hWb
  have hF1m : Measurable fun ω => H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω :=
    ((hφm.comp hinm).const_mul 2).indicator hHm
  have hF2m : Measurable fun ω : Sample N × Sample N × Sample N =>
      2 * ENNReal.ofReal (max 0 (U2 ω.1 - U2 (inn ω))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.max
      ((hU2m.comp measurable_fst).sub (hU2m.comp hinm)))).const_mul 2
  calc ∫⁻ ω, H.indicator (fun ω => ENNReal.ofReal (A ω.1)) ω ∂Q
      ≤ ∫⁻ ω, (H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω +
          (2 * ENNReal.ofReal (max 0 (U2 ω.1 - U2 (inn ω))) +
            ENNReal.ofReal Lz * ENNReal.ofReal (W ω.1))) ∂Q := lintegral_mono_ae hpt
    _ = ∫⁻ ω, H.indicator (fun ω => 2 * ENNReal.ofReal (U2 (inn ω))) ω ∂Q +
          (∫⁻ ω, 2 * ENNReal.ofReal (max 0 (U2 ω.1 - U2 (inn ω))) ∂Q +
            ∫⁻ ω, ENNReal.ofReal Lz * ENNReal.ofReal (W ω.1) ∂Q) := by
        rw [lintegral_add_left hF1m, lintegral_add_left hF2m]
    _ ≤ ENNReal.ofReal cs * Q H + (ENNReal.ofReal (2 * r) + ENNReal.ofReal (Lz * rW)) :=
        add_le_add hI1' (add_le_add hI2 hI3)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end Bounds

/-! ### The three bounds -/

/-- (46.10): for `1/2 ≤ |z| ≤ 1 - N^{-4B-4}`, a fixed `θ`, any `c_0 > 0` and `ε₀`
small for `c_0`: `P(𝓗_zᶜ, h_z(w) > θ) ≤ N^{-100B}`,
`E 1_{𝓗_z} A_X^0(z) ≤ c_0 P(h_z(w) > θ/4) + N^{-100B}`, and
`E ‖S(z)_{X, Z_o}‖²_HS ≤ N^{-100B}` during the outer clock. -/
theorem select_bounds {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ θ cs : ℝ, 0 < θ → θ < 1 → 0 < cs → ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₁ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN →
      0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
      ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 - (N : ℝ) ^ (-(404 : ℝ)) →
        let μ := maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h)
        let S := probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j
        let H := selectEvent (cellSide M) (candPeriod M) c₀ i j h cc.E
          ((N : ℝ) ^ (-(2 : ℝ))) z θ
        (μ.prod (μ.prod μ)).real {ω | ω ∉ H ∧ θ < transFun z (S ω.1 j j)} ≤
            (N : ℝ) ^ (-(10000 : ℝ)) ∧
        ∫⁻ ω, H.indicator (fun ω => ENNReal.ofReal
            (blockEnergy (redheffer (S ω.1) j z) (insert i P'))) ω ∂(μ.prod (μ.prod μ)) ≤
          ENNReal.ofReal cs * (μ.prod (μ.prod μ)) {ω | θ / 4 < transFun z (S ω.1 j j)} +
            ENNReal.ofReal ((N : ℝ) ^ (-(10000 : ℝ))) ∧
        ∀ s ∈ Set.Icc 0 (passTime M CT CN (trialMass M / Y)),
          ∫⁻ w, ENNReal.ofReal (∑ x ∈ insert i P', ∑ y ∈ annulusOut (candPeriod M) c₀ i h,
              ‖redheffer (S w) j z x y‖ ^ 2)
              ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulusIn (candPeriod M) c₀ i h)
                (annulusOut (candPeriod M) c₀ i h) s ≤
            ENNReal.ofReal ((N : ℝ) ^ (-(10000 : ℝ))) := by
  obtain ⟨C₂, hC₂, D₂a, hic⟩ := inner_cut hK
  obtain ⟨D₂b, htc⟩ := two_copies hK
  obtain ⟨D₂c, hob⟩ := outer_block hK
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨max (max D₂a D₂b) (max D₂c (2 * C₀ + 5)), fun D₂ hD₂ θ cs hθ _ hcs => ?_⟩
  obtain ⟨⟨hDa, hDb'⟩, hDc, hDd⟩ : (D₂a ≤ D₂ ∧ D₂b ≤ D₂) ∧ D₂c ≤ D₂ ∧ 2 * C₀ + 5 ≤ D₂ := by
    simpa only [max_le_iff] using hD₂
  refine ⟨cs / (4 * C₂), by positivity, fun ε₀ hε₀ hε₀1 CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hic D₂ hDa ε₀ hε₀ CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := htc D₂ hDb' CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₃, hM₃⟩ := hob D₂ hDc CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₄, hM₄⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hDd hDb
  obtain ⟨M₅, hM₅⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄))
      (max M₅ (max (8 * C₂ / cs + 32 * (cs + 1) / θ + 10) 2)),
    fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j hfree hsmall h hh1 hh2 hij P' hP' z hz1 hz2 => ?_⟩
  obtain ⟨⟨⟨hMa, hMb⟩, hMc, hMd⟩, hMe, hMf, hMg⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, -, -, hM4N, -, -, hK9, -⟩ := hM₅ M hMe Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, hn, hpass⟩ := sel_setting hMg hCT hS hK9
  have hNref : N = refSide M CN (trialMass M / Y) := hS.2.2.2.1
  rw [← hNref] at hM4N
  have : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := hM₄ M hMd cc hS.1
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMN : M ≤ N := (le_self_pow₀ hM1 (by norm_num)).trans hM4N
  have hKN : 8 * C₂ / cs + 32 * (cs + 1) / θ + 10 ≤ N := hMf.trans hMN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  -- the range of `z`
  have hη : 0 < (N : ℝ) ^ (-(404 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hz : ‖z‖ < 1 := by linarith
  have hLip : ((1 - ‖z‖) ^ 2)⁻¹ ≤ (N : ℝ) ^ (808 : ℝ) := by
    have h1 : ((N : ℝ) ^ (-(404 : ℝ))) ^ 2 ≤ (1 - ‖z‖) ^ 2 :=
      pow_le_pow_left₀ hη.le (by linarith) 2
    have h2 : (((N : ℝ) ^ (-(404 : ℝ))) ^ 2)⁻¹ = (N : ℝ) ^ (808 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
      norm_num
    rw [← h2]
    exact inv_anti₀ (by positivity) h1
  have hLip' : 1 ≤ (N : ℝ) ^ (808 : ℝ) * (1 - ‖z‖) ^ 2 :=
    (inv_le_iff_one_le_mul₀ (pow_pos (by linarith) 2)).1 hLip
  have hcard : ∀ s : Finset (Site N), (s.card : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := fun s => by
    have h1 : s.card ≤ Fintype.card (Site N) := Finset.card_le_univ s
    have h2 : Fintype.card (Site N) = N * N := by simp [Fintype.card_prod, ZMod.card]
    rw [h2] at h1
    rw [Real.rpow_two]
    calc (s.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (N : ℝ) ^ 2 := by push_cast; ring
  -- the bounds (46.2), (46.8) and (46.6) at this point
  have hU2 := hM₁ M hMa Y hY1 hY2 cc τ T n N hS c₀ i j hfree hsmall h hh1 hh2 hij P' hP'
  obtain ⟨hl1, hl2, hind, hb⟩ := hM₂ M hMb Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP'
  have hW := hM₃ M hMc Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP'
  intro μ S H
  -- the geometry: `j ∉ X`
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hh1
  have hjX : j ∉ insert i P' := by
    intro hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have : torusDist j j = 0 := by simp [torusDist, cyclicDist]
      rw [this] at hij
      push_cast at hij
      linarith
    · have := (Finset.mem_inter.1 (hP' hj)).2
      simp only [maxBall, Finset.mem_filter, Finset.mem_univ, true_and] at this
      linarith
  -- the statuses and the law of the mask
  have hstp : ∀ c, IsProbabilityMeasure
      (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) c) := fun c =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl c).1
  have : IsProbabilityMeasure μ := exposedLaw_isProbability _ _ _ _ _ _ _ _ hstp
  have hgood : ∀ᵐ w ∂μ, ∀ x, 0 ≤ w.2 x ∧
      (x ∉ P' ∪ annulus (candPeriod M) c₀ i h → w.2 x = 0) := by
    have := hstp
    refine sel_ae_str c₀ M (markProb M) (Real.exp_pos _).le (stdCellLaw χ M D₁ D₂ Db cc) _
      (P' ∪ annulus (candPeriod M) c₀ i h) fun c => ?_
    have h1 := (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0
      (P' ∪ annulus (candPeriod M) c₀ i h) ∅ le_rfl c).2
    by_cases hc : c ∈ P' ∪ annulus (candPeriod M) c₀ i h
    · exact h1.mono fun p hp => ⟨hp, fun h' => absurd hc h'⟩
    · have h2 : ∀ᵐ p ∂maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) c, p.1 = 0 := by
        simp only [maskStatus, stageStatus, hc, Finset.notMem_empty, ↓reduceIte]
        exact sel_complete_ae _ _ _ _ _
      filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, fun _ => hp2⟩
  -- unitarity, symmetry and measurability of the probed scattering matrix
  have hγ0 : ∀ x, 0 ≤ probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) x := fun x => by
    simp only [probeVec]
    split_ifs
    · exact (Real.rpow_pos_of_pos hN0 _).le
    · exact le_rfl
  have hunit : ∀ w : Sample N, (∀ x, 0 ≤ w.2 x) → S w ∈ unitaryGroup (Site N) ℂ :=
    fun w hw => sel_scat_unitary w.1 _ (fun x => add_nonneg (hw x) (hγ0 x)) cc.E
  have hsym : ∀ w : Sample N, (redheffer (S w) j z)ᵀ = redheffer (S w) j z := fun w =>
    redheffer_transpose (scatMatrix_transpose (sel_ham_transpose w.1) _ _ _) j z
  have hSm : ∀ x y, Measurable fun w : Sample N => S w x y := fun x y =>
    sel_meas_scat _ cc.E x y
  have hinm : Measurable (innerCopy (cellSide M) (candPeriod M) c₀ i h) :=
    (sel_tileMix_meas _).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have houtm : Measurable (outerCopy (cellSide M) (candPeriod M) c₀ i h) :=
    (sel_tileMix_meas _).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  -- the Lipschitz bound of `h_z` and the Markov event
  have hlip : ∀ w w' : Sample N, (∀ x, 0 ≤ w.2 x) → (∀ x, 0 ≤ w'.2 x) →
      |transFun z (S w j j) - transFun z (S w' j j)| ≤
        8 * (N : ℝ) ^ (808 : ℝ) * ‖S w j j - S w' j j‖ := by
    intro w w' hw hw'
    refine (transFun_lipschitz hz (entry_norm_bound_of_unitary (hunit w hw) j j)
      (entry_norm_bound_of_unitary (hunit w' hw') j j)).trans ?_
    gcongr
  set δ : ℝ := θ / (32 * (N : ℝ) ^ (808 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  set D := {ω : Sample N × Sample N × Sample N | ENNReal.ofReal δ ≤
    ENNReal.ofReal ‖S ω.1 j j - S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j‖} with hD
  have hDm : Measurable fun ω : Sample N × Sample N × Sample N => ENNReal.ofReal
      ‖S ω.1 j j - S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j‖ :=
    ENNReal.measurable_ofReal.comp
      (((hSm j j).comp measurable_fst).sub ((hSm j j).comp houtm)).norm
  have hDμ : (μ.prod (μ.prod μ)) D ≤ ENNReal.ofReal ((N : ℝ) ^ (-(100000 : ℝ)) / δ) := by
    calc (μ.prod (μ.prod μ)) D ≤ (∫⁻ ω, ENNReal.ofReal
          ‖S ω.1 j j - S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j‖
            ∂(μ.prod (μ.prod μ))) / ENNReal.ofReal δ :=
          meas_ge_le_lintegral_div hDm.aemeasurable (ENNReal.ofReal_pos.2 hδ0).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-(100000 : ℝ))) / ENNReal.ofReal δ :=
          ENNReal.div_le_div_right (le_trans le_self_add hb) _
      _ = _ := (ENNReal.ofReal_div_of_pos hδ0).symm
  have hg1 : ∀ᵐ ω ∂μ.prod (μ.prod μ), ∀ x, 0 ≤ ω.1.2 x ∧
      (x ∉ P' ∪ annulus (candPeriod M) c₀ i h → ω.1.2 x = 0) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).ae hgood
  have hg2 : ∀ᵐ ω ∂μ.prod (μ.prod μ), ∀ x,
      0 ≤ (outerCopy (cellSide M) (candPeriod M) c₀ i h ω).2 x ∧
      (x ∉ P' ∪ annulus (candPeriod M) c₀ i h →
        (outerCopy (cellSide M) (candPeriod M) c₀ i h ω).2 x = 0) :=
    ae_of_ae_map houtm.aemeasurable (by rw [hl2]; exact hgood)
  have hkey : ∀ᵐ ω ∂μ.prod (μ.prod μ), θ / 4 < |transFun z (S ω.1 j j) -
      transFun z (S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j)| → ω ∈ D := by
    filter_upwards [hg1, hg2] with ω h1 h2 hlt
    have hl := hlip ω.1 _ (fun x => (h1 x).1) (fun x => (h2 x).1)
    change ENNReal.ofReal δ ≤ _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hδ, div_le_iff₀ (by positivity)]
    linarith only [hl, hlt]
  -- the exponents
  set p : ℝ := (N : ℝ) ^ (-(10000 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hN0 _
  have hA1 : (N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (-(100000 : ℝ)) * N ≤ p := by
    rw [← Real.rpow_add hN0]
    exact sel_rpow_mul_le hN1 (by norm_num)
  have hA2 : (N : ℝ) ^ (-(100000 : ℝ)) * N ≤ p := sel_rpow_mul_le hN1 (by norm_num)
  have hA3 : (N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(900000 : ℝ)) * N ≤ p := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact sel_rpow_mul_le hN1 (by norm_num)
  have hA4 : (N : ℝ) ^ (-(900000 : ℝ)) * N ≤ p := sel_rpow_mul_le hN1 (by norm_num)
  have hDδ : (N : ℝ) ^ (-(100000 : ℝ)) / δ =
      32 / θ * ((N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (-(100000 : ℝ))) := by
    rw [hδ]
    field_simp
  obtain ⟨hu, hcu, hC₂N⟩ := sel_consts hθ hcs hC₂ hKN
  have hN4 : (4 : ℝ) ≤ N := by
    have : 0 ≤ cs * (32 / θ) := by positivity
    linarith only [this, hcu]
  -- line 1
  have hline1 : (μ.prod (μ.prod μ)).real {ω | ω ∉ H ∧ θ < transFun z (S ω.1 j j)} ≤ p := by
    refine ENNReal.toReal_le_of_le_ofReal hp0.le ?_
    have hsub : (μ.prod (μ.prod μ)) {ω | ω ∉ H ∧ θ < transFun z (S ω.1 j j)} ≤
        (μ.prod (μ.prod μ)) D := by
      refine measure_mono_ae ?_
      filter_upwards [hkey] with ω hω hmem
      obtain ⟨hnH, hθw⟩ := hmem
      have hnH' : ¬ (θ / 2 < transFun z
          (S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j)) := hnH
      refine hω (lt_abs.2 (Or.inl ?_))
      linarith only [not_lt.1 hnH', hθw, hθ]
    refine hsub.trans (hDμ.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hDδ]
    have hNp : 32 / θ * ((N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (-(100000 : ℝ))) * N ≤ p * N := by
      calc 32 / θ * ((N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (-(100000 : ℝ))) * N
          = 32 / θ * ((N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (-(100000 : ℝ)) * N) := by ring
        _ ≤ 32 / θ * p := by gcongr
        _ ≤ N * p := by gcongr
        _ = p * N := by ring
    exact le_of_mul_le_mul_right hNp hN0
  refine ⟨hline1, ?_, ?_⟩
  · -- the inputs `𝒰²`, the outer block and their measurability
    set U2 : Sample N → ℝ := fun w => ∑ x ∈ insert i P',
      ∑ y ∈ insert j (annulus (candPeriod M) c₀ i h), ‖S w x y‖ ^ 2 with hU2def
    set W : Sample N → ℝ := fun w => ∑ x ∈ insert i P',
      ∑ y ∈ insert j (annulusOut (candPeriod M) c₀ i h), ‖S w x y‖ ^ 2 with hWdef
    have hU2m : Measurable U2 := Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => (hSm x y).norm.pow_const 2
    have hWm : Measurable W := Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => (hSm x y).norm.pow_const 2
    have hU20 : ∀ w, 0 ≤ U2 w := fun w =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hW0 : ∀ w, 0 ≤ W w := fun w =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hH'm : MeasurableSet {v : Sample N | θ / 2 < transFun z (S v j j)} :=
      measurableSet_lt measurable_const (sel_meas_trans _ cc.E j z)
    -- the pointwise bound on the block energy
    have hA : ∀ w : Sample N, (∀ x, 0 ≤ w.2 x ∧
        (x ∉ P' ∪ annulus (candPeriod M) c₀ i h → w.2 x = 0)) →
        blockEnergy (redheffer (S w) j z) (insert i P') ≤
          2 * U2 w + 2 * (N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (2 : ℝ) * W w := by
      intro w hw
      refine (sel_block_le (hsym w) (insert i P') (insert j (annulus (candPeriod M) c₀ i h))
        ?_).trans (sel_sum_bound (hunit w fun x => (hw x).1) hz hjX hLip' (hcard _))
      intro a ha b hbX hbY
      have hbi : b ≠ i := fun e => hbX (by rw [e]; exact Finset.mem_insert_self i P')
      have hbP : b ∉ P' := fun e => hbX (Finset.mem_insert_of_mem e)
      have hbj : b ≠ j := fun e => hbY (by rw [e]; exact Finset.mem_insert_self _ _)
      have hbZ : b ∉ annulus (candPeriod M) c₀ i h := fun e => hbY (Finset.mem_insert_of_mem e)
      have hbPZ : b ∉ P' ∪ annulus (candPeriod M) c₀ i h := by
        rw [Finset.mem_union]
        rintro (e | e)
        · exact hbP e
        · exact hbZ e
      have hstr : (w.2 + probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) b = 0 := by
        simp only [Pi.add_apply, probeVec, hbi, hbj, or_self, ↓reduceIte, add_zero]
        exact (hw b).2 hbPZ
      have haj : a ≠ j := fun e => hjX (by rw [← e]; exact ha)
      have hab : a ≠ b := fun e => hbX (by rw [← e]; exact ha)
      exact sel_redheffer_zero haj hbj (sel_scat_zero (torusHam N w.1) cc.E 0 hab hstr)
        (sel_scat_zero (torusHam N w.1) cc.E 0 (Ne.symm hbj) hstr) z
    -- the inner cut: `E 𝒰² ≤ c_s/2`
    have hφ : ∫⁻ v, ENNReal.ofReal (U2 v) ∂μ ≤ ENNReal.ofReal (cs / 2) := by
      refine hU2.trans (ENNReal.ofReal_le_ofReal ?_)
      exact sel_inner_real hN0 hN1 hM0 hM1 hMN hC₂ hε₀1 hC₂N
    -- the outer block at the start of the outer clock
    have hWb : ∫⁻ v, ENNReal.ofReal (W v) ∂μ ≤ ENNReal.ofReal ((N : ℝ) ^ (-(900000 : ℝ))) := by
      have hW0' := hW 0 ⟨le_rfl, hpass.le⟩
      have hstage0 : stageLaw χ M D₁ D₂ Db cc N c₀ τ T n
          (P' ∪ annulusIn (candPeriod M) c₀ i h) (annulusOut (candPeriod M) c₀ i h) 0 = μ :=
        congrArg (stdExposed χ M D₁ D₂ Db cc N c₀) (sel_stage_zero χ M τ T n P' _ c₀ i h)
      rw [hstage0] at hW0'
      exact hW0'
    -- the selection event against `h_z(w) > θ/4`
    have hH : (μ.prod (μ.prod μ)) H ≤ (μ.prod (μ.prod μ)) {ω | θ / 4 < transFun z (S ω.1 j j)} +
        ENNReal.ofReal ((N : ℝ) ^ (-(100000 : ℝ)) / δ) := by
      refine ((measure_mono_ae ?_).trans (measure_union_le _ _)).trans (add_le_add le_rfl hDμ)
      filter_upwards [hkey] with ω hω hmem
      have hmem' : θ / 2 < transFun z
          (S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j) := hmem
      by_cases hw : θ / 4 < transFun z (S ω.1 j j)
      · exact Or.inl hw
      · refine Or.inr (hω (lt_abs.2 (Or.inr ?_)))
        linarith only [not_lt.1 hw, hmem', hθ]
    have hmain := sel_line2 μ hinm houtm hl1 hl2 hind hH'm hU2m hWm hU20 hW0
      (by positivity) (by positivity) (by positivity) (hgood.mono fun w hw => hA w hw) hφ
      (le_trans le_add_self hb) hWb
    refine sel_ennreal hcs.le (by positivity) (by positivity) hmain hH ?_
    rw [hDδ, show 2 * (N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(900000 : ℝ)) =
      2 * ((N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(900000 : ℝ))) by ring]
    exact sel_real2 hN0 hcs.le hθ hp0.le hcu hA1 hA2 hA3
  · intro s hs
    have hst := fun c => stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0
      (P' ∪ annulusIn (candPeriod M) c₀ i h) (annulusOut (candPeriod M) c₀ i h) hs.1 c
    have := fun c => (hst c).1
    have hgood' : ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n
        (P' ∪ annulusIn (candPeriod M) c₀ i h) (annulusOut (candPeriod M) c₀ i h) s,
        ∀ x, 0 ≤ w.2 x ∧ (x ∉ (Finset.univ : Finset (Site N)) → w.2 x = 0) :=
      sel_ae_str c₀ M (markProb M) (Real.exp_pos _).le (stdCellLaw χ M D₁ D₂ Db cc) _
        Finset.univ fun c => (hst c).2.mono fun p hp =>
          ⟨hp, fun h' => absurd (Finset.mem_univ c) h'⟩
    refine (sel_line3 _ S (insert i P') (annulusOut (candPeriod M) c₀ i h) hz hjX
      (hgood'.mono fun w hw => hunit w fun x => (hw x).1) hLip' (hcard _) (by positivity)
      (hW s hs)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (2 + 2 * (N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (2 : ℝ)) * (N : ℝ) ^ (-(900000 : ℝ)) =
      (2 + 2 * ((N : ℝ) ^ (808 : ℝ) * (N : ℝ) ^ (2 : ℝ))) * (N : ℝ) ^ (-(900000 : ℝ)) by ring]
    exact sel_real3 hN0 hp0.le hN4 hA4 hA3

end Anderson2D.Comparison
