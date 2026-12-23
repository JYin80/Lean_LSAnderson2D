module

public import Anderson2D.Plane.Column
public import Anderson2D.Model.Finite
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The plane sample on periodic squares and the resolvent limit

The restriction of the plane sample to a periodic square has the torus law, and the torus resolvents
of the centred squares converge to the plane resolvent column, §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace Anderson2D

/-- The plane sample on the side-`L` periodic square at `x` (offsets `valMinAbs`). -/
def planeSquare (L : ℕ) [NeZero L] (ω : Plane → ℝ) (x : Plane) : Site L → ℝ :=
  fun i => ω (x + (ZMod.valMinAbs i.1, ZMod.valMinAbs i.2))

/-- The torus site of a plane site. -/
def torusSite (l : ℕ) [NeZero l] (x : Plane) : Site l := ((x.1 : ZMod l), (x.2 : ZMod l))

/-- The sample on a periodic square has the law `noiseLaw L`, (2.1) [eq:model]. -/
theorem measurePreserving_planeSquare (L : ℕ) [NeZero L] (x : Plane) :
    MeasurePreserving (fun ω => planeSquare L ω x) planeLaw (noiseLaw L) := by
  have hinj : Function.Injective
      fun i : Site L => x + ((ZMod.valMinAbs i.1, ZMod.valMinAbs i.2) : Plane) := fun i j h => by
    have h' := add_left_cancel h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (ZMod.injective_valMinAbs h'.1) (ZMod.injective_valMinAbs h'.2)
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply
    (x + ((ZMod.valMinAbs i.1, ZMod.valMinAbs i.2) : Plane)), ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Plane => ProbabilityTheory.gaussianReal 0 1) hinj
  exact h.trans (Measure.infinitePi_eq_pi _)

/-- The spectral sum `∑_j f(v_j) U_yj conj U_xj` of a frame, the integral of `f` against the
torus spectral measure `μ^l_yx`. -/
def frameIntegral {l : ℕ} [NeZero l] (f : ℝ → ℂ) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) (x y : Site l) : ℂ :=
  ∑ j, f (v j) * atomEntry U x y j

/-! ### The torus resolvent column -/

section Torus

open scoped Matrix ComplexConjugate

variable {l : ℕ} [NeZero l]

/-- The torus pencil of (2.1) [eq:model] at nonreal `z` is invertible. -/
theorem coupling_isUnit_det (M : ℝ) (ω : Site l → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have him := congrArg (fun t => (star v ⬝ᵥ t).im) hv
  have hH := (hamiltonian_isHermitian M ω).im_star_dotProduct_mulVec_self v
  have hn : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  replace hH : (star v ⬝ᵥ hamiltonian M ω *ᵥ v).im = 0 := hH
  simp only [dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, Complex.sub_im, hH,
    Complex.im_mul_ofReal, dotProduct_zero, Complex.zero_im, zero_sub, neg_eq_zero] at him
  have hs := (mul_eq_zero.mp him).resolve_left hz
  refine hv0 (funext fun i => ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).mp hs i
    (Finset.mem_univ i)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hi)

/-- `Im z · ‖G_l(z)δ_s‖² = Im G_l(z)(s, s)` for the resolvent of the torus Hamiltonian. -/
theorem coupling_im_mul_sum (M : ℝ) (ω : Site l → ℝ) {z : ℂ} (hz : z.im ≠ 0) (s : Site l) :
    z.im * ∑ i, ‖(hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i s‖ ^ 2 =
      ((hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ s s).im := by
  set A := hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (coupling_isUnit_det M ω hz)
  have h2 : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h3 : Aᴴ = A + (z - conj z) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hA, Matrix.conjTranspose_sub, (hamiltonian_isHermitian M ω).eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, sub_smul, Complex.star_def]
    abel
  have h4 : A⁻¹ = (A⁻¹)ᴴ + (z - conj z) • ((A⁻¹)ᴴ * A⁻¹) := by
    calc A⁻¹ = (A⁻¹)ᴴ * Aᴴ * A⁻¹ := by rw [h2, Matrix.one_mul]
      _ = _ := by
        rw [h3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.mul_one,
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h5 : ((A⁻¹)ᴴ * A⁻¹) s s = ((∑ i, ‖A⁻¹ i s‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  have h6 := congrArg Complex.im (congrFun (congrFun h4 s) s)
  rw [Matrix.add_apply, Matrix.smul_apply, h5, Matrix.conjTranspose_apply, smul_eq_mul,
    Complex.add_im, Complex.im_mul_ofReal, Complex.star_def, Complex.conj_im, Complex.sub_im,
    Complex.conj_im] at h6
  linarith

/-- The torus resolvent column satisfies `‖G_l(z)δ_s‖² ≤ 1/(Im z)²`. -/
theorem coupling_sum_le (M : ℝ) (ω : Site l → ℝ) {z : ℂ} (hz : z.im ≠ 0) (s : Site l) :
    ∑ i, ‖(hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i s‖ ^ 2 ≤
      1 / z.im ^ 2 := by
  have h := coupling_im_mul_sum M ω hz s
  set G := (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹
  set N := ∑ i, ‖G i s‖ ^ 2 with hN
  have hs : ‖G s s‖ ^ 2 ≤ N :=
    Finset.single_le_sum (f := fun i => ‖G i s‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
  have h1 : (z.im * N) ^ 2 ≤ N := by
    rw [h]
    refine le_trans ?_ hs
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hz2 : 0 < z.im ^ 2 := by positivity
  rcases (show 0 ≤ N from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hz2]
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- Every entry of the torus resolvent is bounded by `1/|Im z|`. -/
theorem coupling_entry_le (M : ℝ) (ω : Site l → ℝ) {z : ℂ} (hz : z.im ≠ 0) (i s : Site l) :
    ‖(hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i s‖ ≤ 1 / |z.im| := by
  have h := (Finset.single_le_sum
    (f := fun i => ‖(hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i s‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (coupling_sum_le M ω hz s)
  have h1 : 1 / z.im ^ 2 = (1 / |z.im|) ^ 2 := by rw [div_pow, one_pow, sq_abs]
  rw [h1] at h
  exact le_of_sq_le_sq h (by positivity)

/-- Row `i` of `(H_l − z) G_l(z) = 1` at the column `s`. -/
theorem coupling_row (M : ℝ) (ω : Site l → ℝ) {z : ℂ} (hz : z.im ≠ 0) (i s : Site l) :
    let G := (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹
    G (i + (1, 0)) s + G (i - (1, 0)) s + G (i + (0, 1)) s + G (i - (0, 1)) s +
      ((ω i / Real.sqrt M : ℝ) : ℂ) * G i s - z * G i s = if i = s then 1 else 0 := by
  intro G
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ (coupling_isUnit_det M ω hz)) i) s
  rw [Matrix.one_apply] at h
  rw [← h, Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul, hamiltonian, Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- For an orthonormal eigenframe `(v, U)` of the torus Hamiltonian, the frame integral of
`e ↦ 1/(e − z)` is the resolvent entry `G_l(z)(y, x)`. -/
theorem coupling_frame_resolvent {M : ℝ} {ω : Site l → ℝ} {v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : Uᴴ * U = 1)
    (hH : hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))) {z : ℂ}
    (hz : z.im ≠ 0) (x y : Site l) :
    frameIntegral (fun e => ((e : ℂ) - z)⁻¹) v U x y =
      (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ y x := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hne : ∀ j, (v j : ℂ) - z ≠ 0 := fun j h => hz <| by
    have h' := congrArg Complex.im h
    simpa using h'
  have h1 : (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ)) *
      (U * Matrix.diagonal (fun j => ((v j : ℂ) - z)⁻¹) * Uᴴ) = 1 := by
    have h2 : (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ)) * U =
        U * Matrix.diagonal (fun j => (v j : ℂ) - z) := by
      rw [Matrix.sub_mul, hH, Matrix.smul_mul, Matrix.one_mul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc U,
      Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hne _), Matrix.diagonal_one, Matrix.mul_one, hU']
  rw [Matrix.inv_eq_right_inv h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, atomEntry]
  ring

/-! ### Plane sites on the torus -/

/-- A site within distance less than `l/2` of the origin is the offset of its torus site. -/
theorem coupling_valMinAbs {y : Plane} (hy : 2 * planeDist y 0 < l) :
    ((ZMod.valMinAbs (torusSite l y).1, ZMod.valMinAbs (torusSite l y).2) : Plane) = y := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hy
  refine Prod.ext ((ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩)
    ((ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩) <;> constructor <;> lia

/-- The centred square reads the plane sample at sites within distance less than `l/2`. -/
theorem coupling_planeSquare (ω : Plane → ℝ) {y : Plane} (hy : 2 * planeDist y 0 < l) :
    planeSquare l ω 0 (torusSite l y) = ω y := by
  rw [planeSquare, coupling_valMinAbs hy, zero_add]

/-- Sites within distance less than `l/2` of the origin have distinct torus sites. -/
theorem coupling_torusSite_inj {x y : Plane} (hx : 2 * planeDist x 0 < l)
    (hy : 2 * planeDist y 0 < l) : torusSite l y = torusSite l x ↔ y = x := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← coupling_valMinAbs hy, h, coupling_valMinAbs hx]

/-- The torus resolvent column of the centred square solves the plane equation at every site
`y` within distance less than `l/2` of the origin. -/
theorem coupling_interior (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) {x y : Plane}
    (hx : 2 * planeDist x 0 < l) (hy : 2 * planeDist y 0 < l) :
    let g : Plane → ℂ := fun w => (hamiltonian M (planeSquare l ω 0) -
      z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ (torusSite l w) (torusSite l x)
    planeApply M ω g y - z * g y = if y = x then 1 else 0 := by
  intro g
  have h := coupling_row M (planeSquare l ω 0) hz (torusSite l y) (torusSite l x)
  simp only [coupling_planeSquare ω hy, coupling_torusSite_inj hx hy] at h
  have hs : ∀ a : Plane, torusSite l (y + a) = torusSite l y + torusSite l a ∧
      torusSite l (y - a) = torusSite l y - torusSite l a := fun a =>
    ⟨by ext <;> simp [torusSite], by ext <;> simp [torusSite]⟩
  have h10 : torusSite l (1, 0) = (1, 0) := by simp [torusSite]
  have h01 : torusSite l (0, 1) = (0, 1) := by simp [torusSite]
  simp only [planeApply, g, hs, h10, h01]
  exact h

end Torus

/-! ### The limit -/

/-- Along every sequence of sides tending to infinity, a subsequence of the torus columns
converges at every site to a plane resolvent column. -/
private theorem coupling_subseq (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : Plane)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ g : Plane → ℂ, IsResolventColumn M ω z x g ∧ ∃ ms : ℕ → ℕ, ∀ y : Plane,
      Tendsto (fun k => (hamiltonian M (planeSquare (ns (ms k) + 1) ω 0) -
          z • (1 : Matrix (Site (ns (ms k) + 1)) (Site (ns (ms k) + 1)) ℂ))⁻¹
            (torusSite (ns (ms k) + 1) y) (torusSite (ns (ms k) + 1) x)) atTop (𝓝 (g y)) := by
  set u : ℕ → Plane → ℂ := fun n y => (hamiltonian M (planeSquare (n + 1) ω 0) -
    z • (1 : Matrix (Site (n + 1)) (Site (n + 1)) ℂ))⁻¹
      (torusSite (n + 1) y) (torusSite (n + 1) x) with hu
  obtain ⟨g, -, ms, hms, hg⟩ := (isCompact_univ_pi fun _ : Plane =>
    isCompact_closedBall (0 : ℂ) (1 / |z.im|)).tendsto_subseq (x := fun k => u (ns k))
      fun k y _ => by
        rw [mem_closedBall_zero_iff]
        exact coupling_entry_le _ _ hz _ _
  have hlim : ∀ y, Tendsto (fun k => u (ns (ms k)) y) atTop (𝓝 (g y)) := tendsto_pi_nhds.mp hg
  have hsub : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have hside : ∀ y : Plane, ∀ᶠ k in atTop, 2 * planeDist y 0 < ns (ms k) + 1 := fun y =>
    (hsub.eventually_ge_atTop (2 * planeDist y 0)).mono fun _ h => Nat.lt_succ_of_le h
  refine ⟨g, ⟨?_, fun y => ?_⟩, ms, hlim⟩
  · have hF : ∀ F : Finset Plane, ∑ y ∈ F, ‖g y‖ ^ 2 ≤ 1 / z.im ^ 2 := fun F => by
      refine le_of_tendsto (tendsto_finsetSum F fun y _ => ((hlim y).norm.pow 2)) ?_
      filter_upwards [(Filter.eventually_all_finset F).mpr fun y _ => hside y] with k hk
      refine le_trans ?_ (coupling_sum_le M (planeSquare (ns (ms k) + 1) ω 0) hz
        (torusSite (ns (ms k) + 1) x))
      rw [← Finset.sum_image (s := F) (g := torusSite (ns (ms k) + 1))
        (f := fun i => ‖(hamiltonian M (planeSquare (ns (ms k) + 1) ω 0) -
          z • (1 : Matrix (Site (ns (ms k) + 1)) (Site (ns (ms k) + 1)) ℂ))⁻¹ i
            (torusSite (ns (ms k) + 1) x)‖ ^ 2)
        fun a ha b hb h => (coupling_torusSite_inj (hk b hb) (hk a ha)).mp h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _
    refine memℓp_gen ?_
    simpa using summable_of_sum_le (fun _ => sq_nonneg _) hF
  · have h1 : Tendsto (fun k => planeApply M ω (u (ns (ms k))) y - z * u (ns (ms k)) y) atTop
        (𝓝 (planeApply M ω g y - z * g y)) := by
      unfold planeApply
      exact ((((((hlim _).add (hlim _)).add (hlim _)).add (hlim _)).add
        ((hlim y).const_mul _)).sub ((hlim y).const_mul z))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hside x, hside y] with k hx hy
    exact (coupling_interior M ω hz hx hy).symm

/-- §3 [sec:spectral]: for every sample and nonreal `z` the plane resolvent column exists, and
the resolvent entries of the centred tori of side `n + 1` converge to it. -/
theorem tendsto_torusResolvent (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : Plane) :
    ∃ g : Plane → ℂ, IsResolventColumn M ω z x g ∧ ∀ y : Plane,
      Tendsto (fun n => (hamiltonian M (planeSquare (n + 1) ω 0) -
          z • (1 : Matrix (Site (n + 1)) (Site (n + 1)) ℂ))⁻¹
            (torusSite (n + 1) y) (torusSite (n + 1) x)) atTop (𝓝 (g y)) := by
  obtain ⟨g, hg, -⟩ := coupling_subseq M ω hz x tendsto_id
  refine ⟨g, hg, fun y => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨g', hg', ms, hms⟩ := coupling_subseq M ω hz x hns
  exact ⟨ms, hg.unique hz hg' ▸ hms y⟩

/-- The squared norms of the torus resolvent columns converge to that of the plane column; with
the entrywise limit this gives `ℓ²` convergence of the column, §3 [sec:spectral]. -/
theorem coupling_tendsto_sum {M : ℝ} {ω : Plane → ℝ} {z : ℂ} (hz : z.im ≠ 0) {x : Plane}
    {g : Plane → ℂ} (hg : IsResolventColumn M ω z x g) :
    Tendsto (fun n => ∑ i, ‖(hamiltonian M (planeSquare (n + 1) ω 0) -
        z • (1 : Matrix (Site (n + 1)) (Site (n + 1)) ℂ))⁻¹ i (torusSite (n + 1) x)‖ ^ 2)
      atTop (𝓝 (∑' y, ‖g y‖ ^ 2)) := by
  obtain ⟨g', hg', hlim⟩ := tendsto_torusResolvent M ω hz x
  obtain rfl := hg.unique hz hg'
  have h := ((Complex.continuous_im.tendsto _).comp (hlim x)).const_mul z.im⁻¹
  rw [← hg.im_mul_tsum, inv_mul_cancel_left₀ hz] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, ← coupling_im_mul_sum M _ hz, inv_mul_cancel_left₀ hz]

end Anderson2D
