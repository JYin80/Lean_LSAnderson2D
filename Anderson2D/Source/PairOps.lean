module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Return.SourceSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Restriction and normalization of a source

Deletion at the barriers, the normalization in the Gram and their Borel property, §16.2 and §16.4
of Proposition 12 [pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)
open Filter Topology

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### The functional calculus of a real symmetric matrix -/

/-- A real symmetric matrix is Hermitian. -/
private lemma po_herm {M : Matrix (Fin kk) (Fin kk) ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM

/-- A real Hermitian matrix is symmetric. -/
private lemma po_symm {M : Matrix (Fin kk) (Fin kk) ℝ} (hM : M.IsHermitian) : M.IsSymm := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hM; exact hM

/-- `f(B) = Q diag(f(λ)) Qᵀ` for a real symmetric `B` with orthonormal eigenvectors `Q`. -/
private lemma po_cfc_eq {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f B = (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) *
      diagonal (fun i => f (hB.eigenvalues i)) *
      (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ)ᵀ := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- `f(B)` is positive semidefinite for `f ≥ 0`. -/
private lemma po_psd {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : B.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) : (cfc f B).PosSemidef := by
  have h := (PosSemidef.diagonal (d := fun i => f (hB.eigenvalues i))
    fun i => hf _).mul_mul_conjTranspose_same
      (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rwa [po_cfc_eq hB]

/-! ### Forms, traces and projections -/

/-- A symmetric matrix moves from one side of the dot product to the other. -/
private lemma po_dot {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : E.IsSymm) (u z : Fin kk → ℝ) :
    u ⬝ᵥ (E *ᵥ z) = (E *ᵥ u) ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hE.eq]

/-- The square norm of a vector as a dot product. -/
private lemma po_sq (w : Fin kk → ℝ) : ∑ j, w j ^ 2 = w ⬝ᵥ w := by
  simp only [dotProduct, sq]

/-- The square Hilbert–Schmidt norm as a trace. -/
private lemma po_hs (M : Matrix (Fin kk) (Fin kk) ℝ) :
    ∑ i, ∑ j, M i j ^ 2 = (Mᵀ * M).trace := by
  simp only [trace, diag_apply, sq]
  exact Finset.sum_comm

/-- The rank of an idempotent matrix is its trace. -/
private lemma po_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- The square norm splits along an orthogonal projection. -/
private lemma po_split {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (v : Fin kk → ℝ) :
    v ⬝ᵥ v = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) + ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := by
  have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [← po_dot hP.1, mulVec_mulVec, hP.2]
  rw [sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1,
    dotProduct_comm (P *ᵥ v) v]
  ring

/-- For `A` on the range of `P`, the matrix `B = A + (1 - P)` is symmetric and `PB = BP = A`. -/
private lemma po_base {A P : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.IsSymm) (hP : IsOrthProj P)
    (hPA : P * A = A) :
    (A + (1 - P)).IsHermitian ∧ A * P = A ∧ P * (A + (1 - P)) = A ∧
      (A + (1 - P)) * P = A := by
  have hAP : A * P = A := by
    have h := congrArg transpose hPA
    rwa [transpose_mul, hA.eq, hP.1.eq] at h
  refine ⟨po_herm (hA.add (isSymm_one.sub hP.1)), hAP, ?_, ?_⟩
  · rw [mul_add, mul_sub, mul_one, hP.2, hPA, sub_self, add_zero]
  · rw [add_mul, sub_mul, one_mul, hP.2, hAP, sub_self, add_zero]

/-! ### The deletion and the normalization -/

/-- The deletion. For a real symmetric `A` that lives on the range of a projection `P`: the result
is a projection below `P`, commutes with `A`, the form of `A` on it lies between the barriers, and
at the barriers `1 ± θ` each deleted direction lowers `‖A − P‖²_HS` by at least `θ²` (§16.2). -/
theorem srcDel_spec {A P : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.IsSymm) (hP : IsOrthProj P)
    (hPA : P * A = A) {lo hi : ℝ} (hlo : lo < 1) (hhi : 1 < hi) :
    let P' := srcDel lo hi A P
    IsOrthProj P' ∧ P * P' = P' ∧ P' * A = A * P' ∧
    (∀ v : Fin kk → ℝ, lo * ∑ j, (P' *ᵥ v) j ^ 2 ≤ v ⬝ᵥ ((P' * A * P') *ᵥ v) ∧
      v ⬝ᵥ ((P' * A * P') *ᵥ v) ≤ hi * ∑ j, (P' *ᵥ v) j ^ 2) ∧
    ∀ θ : ℝ, 0 ≤ θ → lo ≤ 1 - θ → 1 + θ ≤ hi →
      θ ^ 2 * ((P.rank : ℝ) - P'.rank) + ∑ i, ∑ j, (P' * A * P' - P') i j ^ 2 ≤
        ∑ i, ∑ j, (A - P) i j ^ 2 := by
  intro P'
  obtain ⟨hBh, hAP, hPB, hBP⟩ := po_base hA hP hPA
  set B := A + (1 - P) with hBdef
  have hBsa : IsSelfAdjoint B := hBh
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ B) := fun f =>
    (Matrix.finite_real_spectrum (A := B)).continuousOn f
  set ind : ℝ → ℝ := fun t => if lo < t ∧ t < hi then 1 else 0 with hind
  set E := cfc ind B with hEdef
  have hP' : P' = P * E := rfl
  have hEs : E.IsSymm := po_symm (cfc_predicate ind B)
  have hcomP : Commute B P := by
    change B * P = P * B
    rw [hBP, hPB]
  have hcomA : Commute B A := by
    change B * A = A * B
    rw [hBdef, add_mul, sub_mul, one_mul, hPA, sub_self, add_zero, mul_add, mul_sub, mul_one, hAP,
      sub_self, add_zero]
  have hEP : E * P = P * E := (hcomP.cfc_real ind).eq
  have hEA : E * A = A * E := (hcomA.cfc_real ind).eq
  have hEE : E * E = E := by
    rw [hEdef, ← cfc_mul ind ind B (hc _) (hc _)]
    exact congrArg (fun f => cfc f B) (funext fun t => by simp only [hind]; split_ifs <;> simp)
  have hP's : (P * E).IsSymm := by
    rw [IsSymm, transpose_mul, hEs.eq, hP.1.eq, hEP]
  have hEP' : E * (P * E) = P * E := by rw [← mul_assoc, hEP, mul_assoc, hEE]
  have hPP' : P * (P * E) = P * E := by rw [← mul_assoc, hP.2]
  have hP'i : P * E * (P * E) = P * E := by rw [mul_assoc, hEP', hPP']
  have hP'A : P * E * A = A * E := by rw [mul_assoc, hEA, ← mul_assoc, hPA]
  have hAP' : A * (P * E) = A * E := by rw [← mul_assoc, hAP]
  have hPAP : P * E * A * (P * E) = A * E := by rw [hP'A, mul_assoc, hEP', hAP']
  rw [hP']
  refine ⟨⟨hP's, hP'i⟩, hPP', hP'A.trans hAP'.symm, fun v => ?_, fun θ hθ hloθ hhiθ => ?_⟩
  · set w := (P * E) *ᵥ v with hw
    have hform : v ⬝ᵥ ((P * E * A * (P * E)) *ᵥ v) = w ⬝ᵥ (A *ᵥ w) := by
      rw [hw, mul_assoc (P * E) A, ← mulVec_mulVec, po_dot hP's]
      simp only [mulVec_mulVec]
    have hEw : E *ᵥ w = w := by rw [hw, mulVec_mulVec, hEP']
    have hPw : P *ᵥ w = w := by rw [hw, mulVec_mulVec, hPP']
    have hBw : B *ᵥ w = A *ᵥ w := by
      rw [hBdef, add_mulVec, sub_mulVec, one_mulVec, hPw, sub_self, add_zero]
    have key : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ ind t * g t) → 0 ≤ w ⬝ᵥ (cfc g B *ᵥ w) := by
      intro g hg
      have h := (po_psd hBh hg).dotProduct_mulVec_nonneg w
      rw [star_trivial, cfc_mul ind g B (hc _) (hc _), ← hEdef, ← mulVec_mulVec, po_dot hEs,
        hEw] at h
      exact h
    have hlow := key (fun t => t - lo) (fun t => by
      simp only [hind]
      split_ifs with h
      · linarith [h.1]
      · simp)
    have hupp := key (fun t => hi - t) (fun t => by
      simp only [hind]
      split_ifs with h
      · linarith [h.2]
      · simp)
    rw [cfc_sub (fun t => t) (fun _ => lo) B (hc _) (hc _), cfc_id' ℝ B hBsa,
      cfc_const lo B hBsa, sub_mulVec, hBw, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hlow
    rw [cfc_sub (fun _ => hi) (fun t => t) B (hc _) (hc _), cfc_id' ℝ B hBsa,
      cfc_const hi B hBsa, sub_mulVec, hBw, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hupp
    rw [po_sq, hform]
    exact ⟨by linarith, by linarith⟩
  · have hD : B - 1 = A - P := by rw [hBdef]; abel
    set D := A - P with hDdef
    have hDs : D.IsSymm := hA.sub hP.1
    have hPD : P * D = D := by rw [hDdef, mul_sub, hPA, hP.2]
    set g : ℝ → ℝ := fun t => (1 - ind t) * ((t - 1) * (t - 1) - θ ^ 2) with hgdef
    have hg : ∀ t, 0 ≤ g t := by
      intro t
      simp only [hgdef, hind]
      split_ifs with h
      · simp
      · rw [sub_zero, one_mul, sub_nonneg]
        rcases not_and_or.1 h with h | h
        · have : t ≤ 1 - θ := (not_lt.1 h).trans hloθ
          nlinarith
        · have : 1 + θ ≤ t := hhiθ.trans (not_lt.1 h)
          nlinarith
    have hM : cfc g B = (1 - E) * (D * D - θ ^ 2 • 1) := by
      rw [← hD, cfc_mul (fun t => 1 - ind t) (fun t => (t - 1) * (t - 1) - θ ^ 2) B (hc _) (hc _),
        cfc_sub (fun _ => 1) ind B (hc _) (hc _), cfc_const_one ℝ B hBsa, ← hEdef,
        cfc_sub (fun t => (t - 1) * (t - 1)) (fun _ => θ ^ 2) B (hc _) (hc _),
        cfc_mul (fun t => t - 1) (fun t => t - 1) B (hc _) (hc _),
        cfc_sub (fun t => t) (fun _ => 1) B (hc _) (hc _), cfc_id' ℝ B hBsa,
        cfc_const_one ℝ B hBsa, cfc_const (θ ^ 2) B hBsa, Algebra.algebraMap_eq_smul_one]
    have hPM : P * ((1 - E) * (D * D - θ ^ 2 • 1)) =
        D * D - E * (D * D) - θ ^ 2 • P + θ ^ 2 • (P * E) := by
      have hPDD : P * (D * D) = D * D := by rw [← mul_assoc, hPD]
      have hPEDD : P * (E * (D * D)) = E * (D * D) := by
        rw [← mul_assoc, ← hEP, mul_assoc, hPDD]
      simp only [sub_mul, mul_sub, one_mul, mul_smul_comm, mul_one, hPDD, hPEDD, smul_sub]
      abel
    have htr := ((po_psd hBh hg).conjTranspose_mul_mul_same P).trace_nonneg
    rw [conjTranspose_eq_transpose_of_trivial, hP.1.eq, hM, trace_mul_cycle, hP.2, hPM] at htr
    simp only [trace_add, trace_sub, trace_smul, smul_eq_mul] at htr
    have hDE : A * E - P * E = D * E := by rw [hDdef, sub_mul]
    have hT : ((D * E)ᵀ * (D * E)).trace = (E * (D * D)).trace := by
      rw [transpose_mul, hEs.eq, hDs.eq, ← mul_assoc, trace_mul_comm, mul_assoc E D D,
        ← mul_assoc E E, hEE]
    rw [po_rank hP.2, po_rank hP'i, po_hs (P * E * A * (P * E) - P * E), po_hs D, hPAP, hDE, hT,
      hDs.eq]
    linarith

/-- The normalization: `N = srcNorm A P` is symmetric, lives on the range of `P`, and `NAN = P`
when the form of `A` is at least `c > 0` on the range of `P`; then `‖N‖² ≤ 1/c`. -/
theorem srcNorm_spec {A P : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.IsSymm) (hP : IsOrthProj P)
    (hPA : P * A = A) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : Fin kk → ℝ, c * ∑ j, (P *ᵥ v) j ^ 2 ≤ v ⬝ᵥ (A *ᵥ v)) :
    let N := srcNorm A P
    N.IsSymm ∧ P * N = N ∧ N * A * N = P ∧
      ∀ v : Fin kk → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ 1 / c * ∑ j, v j ^ 2 := by
  intro N
  obtain ⟨hBh, _, hPB, hBP⟩ := po_base hA hP hPA
  set B := A + (1 - P) with hBdef
  have hBsa : IsSelfAdjoint B := hBh
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ B) := fun f =>
    (Matrix.finite_real_spectrum (A := B)).continuousOn f
  have hpos : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hBh fun x hx => ?_
    rw [star_trivial]
    have hform : x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) := by
      have h1 : ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) = x ⬝ᵥ ((1 - P) *ᵥ x) := by
        have h2 : (1 - P) * (1 - P) = 1 - P := by
          rw [sub_mul, one_mul, mul_sub, mul_one, hP.2, sub_self, sub_zero]
        rw [← po_dot (isSymm_one.sub hP.1), mulVec_mulVec, h2]
      rw [h1, hBdef, add_mulVec, dotProduct_add]
    have hlx := hlow x
    rw [po_sq] at hlx
    have hsplit := po_split hP x
    have hxx : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
        fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h0 : 0 ≤ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h0' : 0 ≤ ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [hform]
    rcases h0.lt_or_eq with h | h
    · have := mul_pos hc h
      linarith
    · have := mul_nonneg hc.le h0
      linarith
  have hcomP : Commute B P := by
    change B * P = P * B
    rw [hBP, hPB]
  set g : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ with hg
  set G := cfc g B with hGdef
  have hN : N = P * G := rfl
  have hGs : G.IsSymm := po_symm (cfc_predicate g B)
  have hGP : G * P = P * G := (hcomP.cfc_real g).eq
  have hGBG : G * B * G = 1 := by
    have h1 : cfc (fun t => g t * t * g t) B = 1 := by
      rw [← cfc_const_one ℝ B hBsa]
      refine cfc_congr fun t ht => ?_
      rw [hBh.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      have hi := hpos.eigenvalues_pos i
      simp only [hg]
      rw [mul_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hi.le, inv_mul_cancel₀ hi.ne']
    rwa [cfc_mul (fun t => g t * t) g B (hcont _) (hcont _),
      cfc_mul g (fun t => t) B (hcont _) (hcont _), cfc_id' ℝ B hBsa] at h1
  have hNs : (P * G).IsSymm := by rw [IsSymm, transpose_mul, hGs.eq, hP.1.eq, hGP]
  have hPN : P * (P * G) = P * G := by rw [← mul_assoc, hP.2]
  have hNAN : P * G * A * (P * G) = P := by
    rw [← hBP]
    simp only [mul_assoc]
    rw [hPN, ← hGP, ← mul_assoc B G P, ← mul_assoc G (B * G) P, ← mul_assoc G B G, hGBG, one_mul,
      hP.2]
  rw [hN]
  refine ⟨hNs, hPN, hNAN, fun v => ?_⟩
  set w := (P * G) *ᵥ v with hw
  have hPw : P *ᵥ w = w := by rw [hw, mulVec_mulVec, hPN]
  have hwA : w ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ (P *ᵥ v) := by
    rw [hw, mulVec_mulVec, ← po_dot hNs, mulVec_mulVec, ← mul_assoc, hNAN]
  have h1 : c * (w ⬝ᵥ w) ≤ v ⬝ᵥ (P *ᵥ v) := by
    have h := hlow w
    rwa [po_sq, hPw, hwA] at h
  have h2 : v ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
    have h3 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [← po_dot hP.1, mulVec_mulVec, hP.2]
    have h4 : 0 ≤ ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h5 := po_split hP v
    linarith
  rw [po_sq, po_sq, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  linarith

/-! ### The Borel property -/

/-- A pointwise limit of continuous functions on `ℝ` is a pointwise limit of polynomials. -/
private lemma po_poly {f : ℝ → ℝ} (F : ℕ → ℝ → ℝ) (hF : ∀ n, Continuous (F n))
    (hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    ∃ p : ℕ → Polynomial ℝ, ∀ t, Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  have h : ∀ n : ℕ, ∃ p : Polynomial ℝ,
      ∀ x ∈ Set.Icc (-(n : ℝ)) n, |p.eval x - F n x| < 1 / (n + 1) := fun n =>
    exists_polynomial_near_of_continuousOn _ _ _ (hF n).continuousOn _ (by positivity)
  choose p hp using h
  refine ⟨p, fun t => ?_⟩
  have h0 : Tendsto (fun n => (p n).eval t - F n t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
    have ht : |t| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [Real.norm_eq_abs]
    exact (hp n t (abs_le.1 ht)).le
  simpa using h0.add (hlim t)

/-- The functional calculus of a pointwise limit of continuous functions is Borel on all real
matrices; it vanishes off the closed set of the symmetric ones. -/
private lemma po_meas_cfc {f : ℝ → ℝ} (F : ℕ → ℝ → ℝ) (hF : ∀ n, Continuous (F n))
    (hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Measurable (fun B : Matrix (Fin kk) (Fin kk) ℝ => cfc f B) := by
  classical
  obtain ⟨p, hp⟩ := po_poly F hF hlim
  have hS : MeasurableSet {B : Matrix (Fin kk) (Fin kk) ℝ | B.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine Matrix.measurable_iff.2 fun i j => ?_
  refine measurable_of_tendsto_metrizable
    (f := fun n (B : Matrix (Fin kk) (Fin kk) ℝ) =>
      if B.IsHermitian then Polynomial.aeval B (p n) i j else 0)
    (fun n => ?_) (tendsto_pi_nhds.2 fun B => ?_)
  · exact Measurable.ite hS
      ((Polynomial.continuous_aeval (p n)).matrix_elem i j).measurable measurable_const
  · by_cases hB : B.IsHermitian
    · have heq : ∀ n, Polynomial.aeval B (p n) = cfc (p n).eval B := fun n =>
        (cfc_polynomial (p n) B hB).symm
      simp only [ite_eq_left hB, heq, po_cfc_eq hB]
      have hd : Tendsto (fun n k => (p n).eval (hB.eigenvalues k)) atTop
          (𝓝 fun k => f (hB.eigenvalues k)) := tendsto_pi_nhds.2 fun k => hp _
      have hcont : Continuous fun d : Fin kk → ℝ =>
          ((hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) * diagonal d *
            (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ)ᵀ) i j :=
        ((continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul
          continuous_const).matrix_elem i j
      exact (hcont.tendsto _).comp hd
    · simp only [ite_eq_right hB]
      rw [cfc_apply_of_not_predicate B (show ¬IsSelfAdjoint B from hB)]
      exact tendsto_const_nhds

/-- The spectral projection on an open interval is Borel. -/
private lemma po_meas_between (lo hi : ℝ) :
    Measurable (fun B : Matrix (Fin kk) (Fin kk) ℝ =>
      cfc (fun t : ℝ => if lo < t ∧ t < hi then (1 : ℝ) else 0) B) := by
  refine po_meas_cfc (fun n t => min 1 (max 0 (n * min (t - lo) (hi - t))))
    (fun n => by fun_prop) fun t => ?_
  split_ifs with h
  · have hm : 0 < min (t - lo) (hi - t) := lt_min (sub_pos.2 h.1) (sub_pos.2 h.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈(min (t - lo) (hi - t))⁻¹⌉₊] with n hn
    have h1 : 1 ≤ (n : ℝ) * min (t - lo) (hi - t) := by
      have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hn)
      rwa [inv_le_iff_one_le_mul₀ hm] at this
    rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  · have hm : min (t - lo) (hi - t) ≤ 0 := by
      rcases not_and_or.1 h with h | h
      · exact (min_le_left _ _).trans (by linarith [not_lt.1 h])
      · exact (min_le_right _ _).trans (by linarith [not_lt.1 h])
    refine tendsto_const_nhds.congr fun n => ?_
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hm),
      min_eq_right zero_le_one]

/-- The spectral projection on `(-∞, τ]` is Borel. -/
private lemma po_meas_low (τ : ℝ) :
    Measurable (fun B : Matrix (Fin kk) (Fin kk) ℝ =>
      cfc (fun t : ℝ => if t ≤ τ then (1 : ℝ) else 0) B) := by
  refine po_meas_cfc (fun n t => max 0 (min 1 (1 - n * (t - τ))))
    (fun n => by fun_prop) fun t => ?_
  split_ifs with h
  · refine tendsto_const_nhds.congr fun n => ?_
    have h1 : (n : ℝ) * (t - τ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 h)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have hm : 0 < t - τ := sub_pos.2 (not_le.1 h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈(t - τ)⁻¹⌉₊] with n hn
    have h1 : 1 ≤ (n : ℝ) * (t - τ) := by
      have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hn)
      rwa [inv_le_iff_one_le_mul₀ hm] at this
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The inverse square root, extended by `0`, gives a Borel map on all real matrices. -/
private lemma po_meas_invSqrt :
    Measurable (fun B : Matrix (Fin kk) (Fin kk) ℝ => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) B) := by
  refine po_meas_cfc (fun n t => Real.sqrt (max t 0) / (max t 0 + 1 / (n + 1)))
    (fun n => ?_) fun t => ?_
  · refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    have : 0 < max t 0 + 1 / ((n : ℝ) + 1) :=
      add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity)
    exact this.ne'
  · rcases le_or_gt t 0 with h | h
    · simp [max_eq_right h, Real.sqrt_eq_zero_of_nonpos h]
    · simp only [max_eq_left h.le]
      have hd : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hq := (tendsto_const_nhds (x := Real.sqrt t)).div hd h.ne'
      rw [Real.sqrt_div_self] at hq
      exact hq

/-- The Borel property of the three operations, §16.4 "Borel operations". -/
theorem srcOps_measurable (lo hi τ : ℝ) :
    Measurable (fun q : Matrix (Fin kk) (Fin kk) ℝ × Matrix (Fin kk) (Fin kk) ℝ =>
      srcDel lo hi q.1 q.2) ∧
    Measurable (fun q : Matrix (Fin kk) (Fin kk) ℝ × Matrix (Fin kk) (Fin kk) ℝ =>
      srcNorm q.1 q.2) ∧
    Measurable (fun A : Matrix (Fin kk) (Fin kk) ℝ => lowProj τ A) := by
  have : SecondCountableTopology (Matrix (Fin kk) (Fin kk) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin kk → Fin kk → ℝ))
  have hB : Measurable fun q : Matrix (Fin kk) (Fin kk) ℝ × Matrix (Fin kk) (Fin kk) ℝ =>
      q.1 + (1 - q.2) :=
    (continuous_fst.add (continuous_const.sub continuous_snd)).measurable
  have hmul : Measurable fun q : Matrix (Fin kk) (Fin kk) ℝ × Matrix (Fin kk) (Fin kk) ℝ =>
      q.1 * q.2 := (continuous_fst.matrix_mul continuous_snd).measurable
  refine ⟨?_, ?_, po_meas_low τ⟩
  · exact hmul.comp (measurable_snd.prodMk ((po_meas_between lo hi).comp hB))
  · exact hmul.comp (measurable_snd.prodMk (po_meas_invSqrt.comp hB))

end Anderson2D.Stage
