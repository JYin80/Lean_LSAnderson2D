module

public import Anderson2D.ListTests.Geometry
public import Anderson2D.Sharp.ScheduleRows

/-!
# The frames at the last time

(25.11) [low:A:frames] and the number of frames, §25.7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Lists Anderson2D.Return Anderson2D.Unif
open Anderson2D.Sharp

noncomputable section

namespace Anderson2D.RLists

variable {L : ℕ} [NeZero L]

/-- The real part of the form of a real matrix at a complex vector is the sum of the forms at
the real part and at the imaginary part of the vector. -/
private lemma frames_re_form {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (a : ι → ℂ) :
    (star a ⬝ᵥ (A.map Complex.ofReal *ᵥ a)).re =
      (fun i => (a i).re) ⬝ᵥ (A *ᵥ fun i => (a i).re) +
        (fun i => (a i).im) ⬝ᵥ (A *ᵥ fun i => (a i).im) := by
  simp only [dotProduct, mulVec, map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

/-- A subspace of dimension at least `m` of the real functions on a finite set holds `m` vectors
with `Σ_z u_i(z) u_j(z) = δ_ij`, and the sum of the squares of a combination of them is the sum
of the squares of its coefficients. -/
private lemma frames_exists_orthonormal {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : ℕ}
    (hm : m ≤ Module.finrank ℝ V) :
    ∃ u : Fin m → ι → ℝ, (∀ j, u j ∈ V) ∧
      (∀ i j, ∑ z, u i z * u j z = if i = j then 1 else 0) ∧
      ∀ c : Fin m → ℝ, ∑ z, (∑ j, c j * u j z) ^ 2 = ∑ j, c j ^ 2 := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let V' : Submodule ℝ (EuclideanSpace ℝ ι) := V.map e.symm.toLinearMap
  have hm' : m ≤ Module.finrank ℝ V' := hm.trans_eq (LinearEquiv.finrank_map_eq e.symm V).symm
  let b := stdOrthonormalBasis ℝ V'
  let q : Fin m → EuclideanSpace ℝ ι := fun j => (b (Fin.castLE hm' j) : EuclideanSpace ℝ ι)
  have hq : Orthonormal ℝ q :=
    (b.orthonormal.comp_linearIsometry V'.subtypeₗᵢ).comp _ (Fin.castLE_injective hm')
  refine ⟨fun j z => q j z, fun j => ?_, fun i j => ?_, fun c => ?_⟩
  · exact (Submodule.mem_map_equiv _).1 (b (Fin.castLE hm' j)).property
  · rw [← orthonormal_iff_ite.1 hq i j, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  · have h1 := EuclideanSpace.real_norm_sq_eq (∑ j, c j • q j)
    have h2 := hq.inner_sum c c Finset.univ
    rw [real_inner_self_eq_norm_sq, h1] at h2
    simpa [Finset.sum_apply, sq] using h2

/-- (25.11) [low:A:frames] on one subset: from a real space of vectors on `s` with floor `e^{−λ}`
for `Im G`, a complexified real orthonormal frame of any size `m ≤ dim(W ∩ ℝ^t)` supported on `t`,
with `s_m((Im G)^{1/2}U) ≥ e^{−λ/2}` in the form of a lower bound of the quadratic form. -/
theorem frame_exists {d : RespData L} (hG : d.Gᵀ = d.G) {W : Submodule ℝ (Site L → ℝ)}
    {s t : Finset (Site L)} (hW : W ≤ coordSp s) (hts : t ⊆ s) {lam : ℝ}
    (hf : ∀ v ∈ W, Real.exp (-lam) * ∑ z, v z ^ 2 ≤ v ⬝ᵥ (d.G.map Complex.im *ᵥ v)) {m : ℕ}
    (hm : m + s.card ≤ Module.finrank ℝ W + t.card) :
    ∃ U : Matrix (Site L) (Fin m) ℂ, Uᴴ * U = 1 ∧ (∀ z ∉ t, ∀ j, U z j = 0) ∧
      ∀ w : Fin m → ℂ, Real.exp (-lam) * ∑ j, ‖w j‖ ^ 2 ≤
        (star (U *ᵥ w) ⬝ᵥ (((d.G.map Complex.im).map Complex.ofReal) *ᵥ (U *ᵥ w))).re := by
  have hdim : m ≤ Module.finrank ℝ (W ⊓ coordSp t : Submodule ℝ (Site L → ℝ)) := by
    have := coord_inter hW hts
    omega
  obtain ⟨u, hu, horth, hsq⟩ := frames_exists_orthonormal hdim
  refine ⟨Matrix.of fun z j => (u j z : ℂ), ?_, fun z hz j => ?_, fun w => ?_⟩
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, of_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, horth]
    split_ifs <;> simp
  · simp [(hu j).2 z hz]
  · have hform : ∀ c : Fin m → ℝ, Real.exp (-lam) * ∑ j, c j ^ 2 ≤
        (fun z => ∑ j, c j * u j z) ⬝ᵥ (d.G.map Complex.im *ᵥ fun z => ∑ j, c j * u j z) := by
      intro c
      rw [← hsq c]
      refine hf _ ?_
      have e : (fun z => ∑ j, c j * u j z) = ∑ j, c j • u j := by
        ext z
        simp
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j).1
    have hre : (fun z => (((Matrix.of fun z j => (u j z : ℂ)) *ᵥ w) z).re) =
        fun z => ∑ j, (w j).re * u j z := by
      ext z
      simp [mulVec, dotProduct, Complex.re_sum, mul_comm]
    have him : (fun z => (((Matrix.of fun z j => (u j z : ℂ)) *ᵥ w) z).im) =
        fun z => ∑ j, (w j).im * u j z := by
      ext z
      simp [mulVec, dotProduct, Complex.im_sum, mul_comm]
    have hn : ∑ j, ‖w j‖ ^ 2 = (∑ j, (w j).re ^ 2) + ∑ j, (w j).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [frames_re_form, hre, him, hn, mul_add]
    exact add_le_add (hform _) (hform _)

/-- `LastFrames`, assembled: at the last time a list with a space of dimension at least `(1 −
1/50)k` and floor `e^{−λ}`, `λ = MD^{−.00022}`, has for every subset of at least `k/6` sites a
frame of size `k₀` as in (25.11) [low:A:frames]. -/
theorem last_frames : ∀ᶠ M in Filter.atTop, ∀ (L : ℕ) [NeZero L] (d : RespData L),
    d.Gᵀ = d.G → ∀ (s t : Finset (Site L)) (W : Submodule ℝ (Site L → ℝ)), W ≤ coordSp s →
    t ⊆ s → lastLen M ≤ 1000 * s.card → s.card ≤ 6 * t.card →
    (1 - 1 / 50) * (s.card : ℝ) ≤ Module.finrank ℝ W →
    (∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
      v ⬝ᵥ (d.G.map Complex.im *ᵥ v)) →
    ∃ U : Matrix (Site L) (Fin (lastLen0 M)) ℂ, Uᴴ * U = 1 ∧ (∀ z ∉ t, ∀ j, U z j = 0) ∧
      ∀ w : Fin (lastLen0 M) → ℂ,
        Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ j, ‖w j‖ ^ 2 ≤
          (star (U *ᵥ w) ⬝ᵥ (((d.G.map Complex.im).map Complex.ofReal) *ᵥ (U *ᵥ w))).re := by
  refine Filter.Eventually.of_forall fun M L _ d hG s t W hW hts h1 h2 h3 h4 => ?_
  refine frame_exists hG hW hts h4 ?_
  have h5 : (lastLen0 M : ℝ) ≤ s.card / 10 := by
    have h6 : 10000 * lastLen0 M ≤ lastLen M := by
      rw [lastLen0, mul_comm]
      exact Nat.div_mul_le_self _ _
    have h7 : (10 : ℝ) * lastLen0 M ≤ s.card := by
      exact_mod_cast (by omega : 10 * lastLen0 M ≤ s.card)
    linarith
  have h8 : (s.card : ℝ) ≤ 6 * t.card := by exact_mod_cast h2
  have h9 : (lastLen0 M : ℝ) + s.card ≤ Module.finrank ℝ W + t.card := by linarith
  exact_mod_cast h9

end Anderson2D.RLists
