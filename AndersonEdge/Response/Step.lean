module

public import AndersonEdge.Response.Observable
public import Anderson2D.Resp.FrameStep

/-!
# The observable on the grid

§34.2 [sub:response-2] on the grid of the evolution: the derivative caps and one step of `g + K a f`
for a real frame of bounded size that is a function of the past at the start.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-! ### The regularized Gram matrix -/

/-- `wᵀ(Im G)w ≥ 0` at a frozen state. -/
private theorem obsStep_quad {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) (w : Site l → ℝ) :
    0 ≤ ∑ x, ∑ z, w x * (d.G x z).im * w z := by
  set U : Matrix (Site l) (Fin 1) ℝ := Matrix.of fun y _ => w y with hU
  have h1 := congrFun (congrFun (frame_gram (lam := 0) hd (κ₀ := 1) one_pos U).1 0) 0
  have h2 : (Uᵀ * d.G.map Complex.im * U) 0 0 = ∑ x, ∑ z, w x * (d.G x z).im * w z := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hU, Matrix.of_apply,
      Finset.sum_mul]
    exact Finset.sum_comm
  have h3 : ((frameX U d)ᴴ * frameX U d) 0 0 =
      ((∑ a, Complex.normSq (frameX U d a 0) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [h3, Matrix.map_apply, h2] at h1
  rw [← Complex.ofReal_injective h1]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The Gram matrix `Uᵀ(Im G)U` is positive semidefinite at a frozen state. -/
private theorem obsStep_psd {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (Uᵀ * d.G.map Complex.im * U) *ᵥ v := by
  have e : v ⬝ᵥ (Uᵀ * d.G.map Complex.im * U) *ᵥ v =
      (U *ᵥ v) ⬝ᵥ (d.G.map Complex.im) *ᵥ (U *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e]
  refine (obsStep_quad hd (U *ᵥ v)).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (d.G.map Complex.im *ᵥ (U *ᵥ v)) x = ∑ z, (d.G x z).im * (U *ᵥ v) z := rfl
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _

/-- `|Im G_xz| ≤ max y` at a frozen state. -/
private theorem obsStep_entry {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) {Y : ℝ} (hY : ∀ x, d.y x ≤ Y) (x z : Site l) :
    |(d.G x z).im| ≤ Y := by
  have hdiag : ∀ a, (d.G a a).im = d.y a := fun a => by
    have h : d.G a a = d.ν a := by
      rw [hd.2.2.2.2]
      exact (hd.2.2.2.1.2.1 a).symm
    rw [h]
    rfl
  have hsym : d.G z x = d.G x z := by
    obtain ⟨hH, -, -, hroot, hG⟩ := hd
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hroot.1 x z
  have hq : ∀ s : ℝ, 0 ≤ (d.G x x).im + s * (d.G x z).im + s * (d.G z x).im +
      s * s * (d.G z z).im := by
    intro s
    refine (obsStep_quad hd (Pi.single x 1 + Pi.single z s)).trans_eq ?_
    have h1 : ∀ (f : Site l → ℝ),
        ∑ a, (Pi.single x 1 + Pi.single z s : Site l → ℝ) a * f a = f x + s * f z := fun f => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∀ a : Site l, ∑ b, (Pi.single x 1 + Pi.single z s : Site l → ℝ) a * (d.G a b).im *
        (Pi.single x 1 + Pi.single z s : Site l → ℝ) b =
        (Pi.single x 1 + Pi.single z s : Site l → ℝ) a * ((d.G a x).im + s * (d.G a z).im) := by
      intro a
      rw [← h1 fun b => (d.G a b).im, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl fun a _ => h2 a, h1]
    ring
  have hp := hq 1
  have hm := hq (-1)
  rw [hsym] at hp hm
  have hx := (hdiag x).trans_le (hY x)
  have hz := (hdiag z).trans_le (hY z)
  rw [abs_le]
  constructor <;> linarith

/-- The regularized Gram matrix at a state: `κI ≤ B` and `Tr B ≤ d₁κ + max y ∑_j‖u_j‖₁²`, so that
`log det B` is bounded on both sides by powers of the volume. -/
theorem frameB_bounds {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {κ₀ lam Y : ℝ} (hκ : 0 < κ₀) (hY : ∀ x, d.y x ≤ Y) {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Site l) (Fin n) ℝ) :
    Real.log (regOf κ₀ lam d) ≤ frameLog κ₀ lam U d / n ∧
      frameLog κ₀ lam U d / n ≤ Real.log ((frameB κ₀ lam U d).trace / n) ∧
      (frameB κ₀ lam U d).trace ≤ n * regOf κ₀ lam d + Y * ∑ i, (∑ y, |U y i|) ^ 2 := by
  have hreg : 0 < regOf κ₀ lam d :=
    mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hd.2.1 hd.2.2.1) _)
  have hB := (frame_gram (lam := lam) hd hκ U).2.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hμpos : ∀ i, 0 < hB.1.eigenvalues i := hB.eigenvalues_pos
  have hμ : ∀ i, regOf κ₀ lam d ≤ hB.1.eigenvalues i := by
    intro i
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = ⇑(hB.1.eigenvectorBasis i) := ⟨_, rfl⟩
    have hBv : frameB κ₀ lam U d *ᵥ v = hB.1.eigenvalues i • v := by
      rw [hv]
      exact hB.1.mulVec_eigenvectorBasis i
    have hv1 : v ⬝ᵥ v = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (hB.1.eigenvectorBasis i)
      rw [hB.1.eigenvectorBasis.orthonormal.1 i, one_pow] at h1
      rw [hv]
      simp only [dotProduct, ← sq]
      simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
    have h1 : v ⬝ᵥ frameB κ₀ lam U d *ᵥ v = hB.1.eigenvalues i := by
      rw [hBv, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    have h2 : v ⬝ᵥ frameB κ₀ lam U d *ᵥ v =
        v ⬝ᵥ (Uᵀ * d.G.map Complex.im * U) *ᵥ v + regOf κ₀ lam d := by
      rw [frameB, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, hv1,
        smul_eq_mul, mul_one]
    have h3 := obsStep_psd hd U v
    linarith
  have hdet : (frameB κ₀ lam U d).det = ∏ i, hB.1.eigenvalues i := by
    simpa using hB.1.det_eq_prod_eigenvalues
  have htr : (frameB κ₀ lam U d).trace = ∑ i, hB.1.eigenvalues i := by
    simpa using hB.1.trace_eq_sum_eigenvalues
  have hlog : frameLog κ₀ lam U d = ∑ i, Real.log (hB.1.eigenvalues i) := by
    rw [frameLog, hdet]
    exact Real.log_prod fun i _ => (hμpos i).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hn0, hlog, mul_comm]
    have h1 : ∑ _i : Fin n, Real.log (regOf κ₀ lam d) ≤
        ∑ i, Real.log (hB.1.eigenvalues i) :=
      Finset.sum_le_sum fun i _ => Real.log_le_log hreg (hμ i)
    simpa using h1
  · obtain ⟨m, hm⟩ : ∃ m, m = (frameB κ₀ lam U d).trace / n := ⟨_, rfl⟩
    have hm0 : 0 < m := by
      rw [hm, htr]
      exact div_pos (Finset.sum_pos (fun i _ => hμpos i) Finset.univ_nonempty) hn0
    have hsum : ∑ i, hB.1.eigenvalues i = n * m := by
      rw [hm, htr]
      field_simp
    have h1 : ∀ i, Real.log (hB.1.eigenvalues i) ≤
        Real.log m + (hB.1.eigenvalues i / m - 1) := fun i => by
      have h := Real.log_le_sub_one_of_pos (div_pos (hμpos i) hm0)
      rw [Real.log_div (hμpos i).ne' hm0.ne'] at h
      linarith
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    have h3 : ∑ i, (Real.log m + (hB.1.eigenvalues i / m - 1)) = n * Real.log m := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    rw [← hm, div_le_iff₀ hn0, hlog, mul_comm]
    exact h2.trans_eq h3
  · have hA : (Uᵀ * d.G.map Complex.im * U).trace ≤ Y * ∑ i, (∑ y, |U y i|) ^ 2 := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have e : (Uᵀ * d.G.map Complex.im * U) i i = ∑ x, ∑ z, U x i * (d.G x z).im * U z i := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [Matrix.diag_apply, e, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc |U x i| * |(d.G x z).im| * |U z i| ≤ |U x i| * Y * |U z i| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (obsStep_entry hd hY x z) (abs_nonneg _)) (abs_nonneg _)
        _ = Y * (|U x i| * |U z i|) := by ring
    have e : (frameB κ₀ lam U d).trace =
        (Uᵀ * d.G.map Complex.im * U).trace + n * regOf κ₀ lam d := by
      rw [frameB, trace_add, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin, mul_comm]
    rw [e]
    linarith

/-! ### Derivative caps on open sets -/

/-- The fields of the state `p = (Z, s)`. -/
private theorem obsStep_fields {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).m = 1 / γ ∧ (stateData' H0 E γ p).β = remVar γ p.2 ∧
      (stateData' H0 E γ p).G = stateG' H0 E γ p := by
  simp only [stateData', stateG', and_self]

/-- The squared Hilbert–Schmidt norm of a real matrix. -/
private theorem obsStep_hs {l : ℕ} [NeZero l] {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) :
    hsSq (toC U) = ∑ a, ∑ i, U a i ^ 2 := by
  unfold hsSq toC
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `ab ≤ 1` for `a ≤ 1` and `0 ≤ b ≤ 1`. -/
private theorem obsStep_le_one {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb₀).trans (by rwa [one_mul])

section Calc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {K : ℝ}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Caps `K^m` give caps `K^{m'}` for `m ≤ m'`. -/
private theorem obsStep_mono {g : X → V} {m m' : ℕ} (h : derivCaps_bnd U K g m) (hK : 1 ≤ K)
    (hm : m ≤ m') : derivCaps_bnd U K g m' :=
  ⟨h.1, fun p hp i hi => (h.2 p hp i hi).trans (pow_le_pow_right₀ hK hm)⟩

/-- Caps pass to a function equal on the set. -/
private theorem obsStep_congr {f g : X → V} {m : ℕ} (h : derivCaps_bnd U K f m)
    (he : ∀ p ∈ U, g p = f p) : derivCaps_bnd U K g m := by
  refine ⟨h.1.congr he, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_congr (fun y hy => he y hy) hp]
  exact h.2 p hp i hi

/-- Caps of a constant. -/
private theorem obsStep_const (c : V) {m : ℕ} (hK : 0 ≤ K) (hc : ‖c‖ ≤ K ^ m) :
    derivCaps_bnd U K (fun _ : X => c) m := by
  refine ⟨contDiffOn_const, fun p _ i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    exact hc
  · rw [iteratedFDerivWithin_const_of_ne h.ne' c U]
    simpa using pow_nonneg hK m

/-- Caps are kept by a linear map of norm at most `1`. -/
private theorem obsStep_clm (hU : IsOpen U) (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) {a : X → V} {m : ℕ}
    (ha : derivCaps_bnd U K a m) : derivCaps_bnd U K (fun p => L (a p)) m := by
  refine ⟨L.contDiff.comp_contDiffOn ha.1, fun p hp i hi => ?_⟩
  have h := L.norm_iteratedFDerivWithin_comp_left (ha.1 p hp) hU.uniqueDiffOn hp
    (n := i) (by exact_mod_cast hi)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (ha.2 p hp i hi))

/-- Caps of a sum of at most `K` terms. -/
private theorem obsStep_sum (hU : IsOpen U) (hK : 0 ≤ K) {ι : Type*} (s : Finset ι)
    {f : ι → X → V} {m : ℕ} (hs : (s.card : ℝ) ≤ K) (h : ∀ j ∈ s, derivCaps_bnd U K (f j) m) :
    derivCaps_bnd U K (fun p => ∑ j ∈ s, f j p) (m + 1) := by
  refine ⟨ContDiffOn.sum fun j hj => (h j hj).1, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_fun_sum_apply hU.uniqueDiffOn hp
    (fun j hj => ((h j hj).1 p hp).of_le (by exact_mod_cast hi))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => (h j hj).2 p hp i hi).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hs (pow_nonneg hK _)

/-- Caps of the inverse of an invertible element of a normed ring. -/
private theorem obsStep_inv (hU : IsOpen U) (hK : 16 ≤ K) {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {g : X → R} {m mb : ℕ} (hg : derivCaps_bnd U K g m)
    (hu : ∀ p ∈ U, IsUnit (g p)) (hb : ∀ p ∈ U, ‖Ring.inverse (g p)‖ ≤ K ^ mb) :
    derivCaps_bnd U K (fun p => Ring.inverse (g p)) (7 + 8 * mb + 7 * m) := by
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  set h : X → R := fun p => Ring.inverse (g p) with hh
  have hcd : ContDiffOn ℝ 3 h U := fun p hp => by
    obtain ⟨a, ha⟩ := hu p hp
    have h1 : ContDiffAt ℝ 3 (Ring.inverse : R → R) (g p) := ha ▸ contDiffAt_ringInverse ℝ a
    exact h1.comp_contDiffWithinAt p (hg.1 p hp)
  set P : R →L[ℝ] (X →L[ℝ] R) →L[ℝ] (X →L[ℝ] R) :=
    (ContinuousLinearMap.compL ℝ X R R).comp (ContinuousLinearMap.mul ℝ R) with hP
  set Q : R →L[ℝ] (X →L[ℝ] R) →L[ℝ] (X →L[ℝ] R) :=
    (ContinuousLinearMap.compL ℝ X R R).comp (ContinuousLinearMap.mul ℝ R).flip with hQ
  have hPn : ‖P‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (obsStep_le_one (ContinuousLinearMap.norm_compL_le ℝ X R R) (norm_nonneg _)
      (ContinuousLinearMap.opNorm_mul_le ℝ R))
  have hQn : ‖Q‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (obsStep_le_one (ContinuousLinearMap.norm_compL_le ℝ X R R) (norm_nonneg _)
      (by rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.opNorm_mul_le ℝ R))
  set Dg := fderivWithin ℝ g U with hDg
  have hDgc : ContDiffOn ℝ 2 Dg U := hg.1.fderivWithin hU.uniqueDiffOn (by norm_num)
  have hder : ∀ p ∈ U, fderivWithin ℝ h U p = -Q (h p) (P (h p) (Dg p)) := by
    intro p hp
    obtain ⟨a, ha⟩ := hu p hp
    have h1 : HasFDerivAt (Ring.inverse : R → R)
        (-ContinuousLinearMap.mulLeftRight ℝ R ↑a⁻¹ ↑a⁻¹) (g p) := ha ▸ hasFDerivAt_ringInverse a
    have h2 : HasFDerivAt g (Dg p) p := by
      rw [hDg, fderivWithin_of_isOpen hU hp]
      exact ((hg.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have h3 : HasFDerivAt h
        ((-ContinuousLinearMap.mulLeftRight ℝ R ↑a⁻¹ ↑a⁻¹).comp (Dg p)) p := h1.comp p h2
    have hhp : h p = ↑a⁻¹ := by simp only [hh, ← ha, Ring.inverse_unit]
    rw [fderivWithin_of_isOpen hU hp, h3.fderiv, hhp]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hP, hQ]
  have hDgb : ∀ p ∈ U, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDerivWithin ℝ i Dg U p‖ ≤ K ^ m :=
      fun p hp i hi => by
    rw [hDg, norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
    exact hg.2 p hp (i + 1) (by omega)
  have hKm : 1 ≤ K ^ m := one_le_pow₀ hK1
  have step : ∀ n : ℕ, n ≤ 2 → ∀ M : ℝ, 1 ≤ M →
      (∀ p ∈ U, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i h U p‖ ≤ M) →
      ∀ p ∈ U, ∀ i ≤ n + 1, ‖iteratedFDerivWithin ℝ i h U p‖ ≤ 16 * M ^ 2 * K ^ m := by
    intro n hn M hM H p hp i hi
    have hM0 : 0 ≤ M := by linarith
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · refine (H p hp i (by omega)).trans ?_
      have h1 : M ≤ M ^ 2 := by nlinarith
      have h2 : M ^ 2 * 1 ≤ M ^ 2 * K ^ m := mul_le_mul_of_nonneg_left hKm (sq_nonneg _)
      nlinarith [sq_nonneg M]
    · obtain rfl : i = n + 1 := by omega
      rw [← norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp,
        iteratedFDerivWithin_congr hder hp]
      have hhc : ContDiffOn ℝ n h U := hcd.of_le (by exact_mod_cast (by omega : n ≤ 3))
      have hDc : ContDiffOn ℝ n Dg U := hDgc.of_le (by exact_mod_cast hn)
      have hPc : ContDiffOn ℝ n (fun p => P (h p) (Dg p)) U :=
        (P.contDiff.comp_contDiffOn hhc).clm_apply hDc
      have hPb : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun p => P (h p) (Dg p)) U p‖ ≤
          4 * M * K ^ m := by
        intro k hk
        refine (P.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hhc hDc hU.uniqueDiffOn hp
          (by exact_mod_cast hk) hPn).trans ?_
        calc _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M * K ^ m := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' := Finset.mem_range.1 hj
              gcongr
              · exact H p hp j (by omega)
              · exact hDgb p hp (k - j) (by omega)
          _ = 2 ^ k * M * K ^ m := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              congr 2
              exact_mod_cast Nat.sum_range_choose k
          _ ≤ 4 * M * K ^ m := by
              gcongr
              calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
                _ = 4 := by norm_num
      have hneg : iteratedFDerivWithin ℝ n (fun p => -Q (h p) (P (h p) (Dg p))) U p =
          -iteratedFDerivWithin ℝ n (fun p => Q (h p) (P (h p) (Dg p))) U p :=
        iteratedFDerivWithin_neg_apply hU.uniqueDiffOn hp
      rw [hneg, norm_neg]
      refine (Q.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hhc hPc hU.uniqueDiffOn hp
        le_rfl hQn).trans ?_
      calc _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M * (4 * M * K ^ m) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := Finset.mem_range.1 hj
            gcongr
            · exact H p hp j (by omega)
            · exact hPb (n - j) (by omega)
        _ = 2 ^ n * (M * (4 * M * K ^ m)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
            congr 1
            exact_mod_cast Nat.sum_range_choose n
        _ ≤ 4 * (M * (4 * M * K ^ m)) := by
            gcongr
            calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
              _ = 4 := by norm_num
        _ = 16 * M ^ 2 * K ^ m := by ring
  have h0 : ∀ p ∈ U, ∀ i : ℕ, i ≤ 0 → ‖iteratedFDerivWithin ℝ i h U p‖ ≤ K ^ mb := by
    intro p hp i hi
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDerivWithin_zero]
    exact hb p hp
  have hKb : 1 ≤ K ^ mb := one_le_pow₀ hK1
  have hge : ∀ M : ℝ, 1 ≤ M → 1 ≤ 16 * M ^ 2 * K ^ m := fun M hM => by
    have h1 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
    exact one_le_mul_of_one_le_of_one_le (by linarith) hKm
  have h1 := step 0 (by omega) _ hKb h0
  have h2 := step 1 (by omega) _ (hge _ hKb) h1
  have h3 := step 2 le_rfl _ (hge _ (hge _ hKb)) h2
  refine ⟨hcd, fun p hp i hi => (h3 p hp i hi).trans ?_⟩
  have h16 : (16 : ℝ) ^ 7 ≤ K ^ 7 := pow_le_pow_left₀ (by norm_num) hK 7
  calc 16 * (16 * (16 * (K ^ mb) ^ 2 * K ^ m) ^ 2 * K ^ m) ^ 2 * K ^ m
      = 16 ^ 7 * K ^ (8 * mb + 7 * m) := by ring
    _ ≤ K ^ 7 * K ^ (8 * mb + 7 * m) := by gcongr
    _ = K ^ (7 + 8 * mb + 7 * m) := by rw [← pow_add, add_assoc]

/-- Caps of orders `1`–`3` from `dF = ∑ a_j df_j`. -/
private theorem obsStep_of_fderiv (hU : IsOpen U) (hK : 4 ≤ K) {ι : Type*} (s : Finset ι)
    {F : X → ℝ} {a f : ι → X → ℝ} {m₁ m₂ : ℕ}
    (hd : ∀ p ∈ U, fderiv ℝ F p = ∑ j ∈ s, a j p • fderiv ℝ (f j) p) (hs : (s.card : ℝ) ≤ K)
    (ha : ∀ j ∈ s, derivCaps_bnd U K (a j) m₁) (hf : ∀ j ∈ s, derivCaps_bnd U K (f j) m₂) :
    ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDerivWithin ℝ i F U p‖ ≤ K ^ (m₁ + m₂ + 2) := by
  intro p hp i h1 h3
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n ≤ 2 := by omega
  have hK0 : 0 ≤ K := by linarith
  have hd' : Set.EqOn (fderivWithin ℝ F U)
      (fun p => ∑ j ∈ s, a j p • fderivWithin ℝ (f j) U p) U := by
    intro q hq
    simp only [fderivWithin_of_isOpen hU hq]
    exact hd q hq
  rw [← norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp,
    iteratedFDerivWithin_congr hd' hp]
  have hfc : ∀ j ∈ s, ContDiffOn ℝ n (fderivWithin ℝ (f j) U) U := fun j hj =>
    (hf j hj).1.fderivWithin hU.uniqueDiffOn (by exact_mod_cast (by omega : n + 1 ≤ 3))
  have hac : ∀ j ∈ s, ContDiffOn ℝ n (a j) U := fun j hj =>
    (ha j hj).1.of_le (by exact_mod_cast (by omega : n ≤ 3))
  rw [iteratedFDerivWithin_fun_sum_apply (f := fun j p => a j p • fderivWithin ℝ (f j) U p)
    hU.uniqueDiffOn hp (fun j hj => ((hac j hj).smul (hfc j hj)) p hp)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ s, ‖iteratedFDerivWithin ℝ n
      (fun p => a j p • fderivWithin ℝ (f j) U p) U p‖ ≤ 4 * (K ^ m₁ * K ^ m₂) := by
    intro j hj
    refine (norm_iteratedFDerivWithin_smul_le (hac j hj) (hfc j hj) hU.uniqueDiffOn hp
      le_rfl).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * K ^ m₁ * K ^ m₂ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          gcongr
          · exact (ha j hj).2 p hp k (by omega)
          · rw [norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
            exact (hf j hj).2 p hp _ (by omega)
      _ = 2 ^ n * (K ^ m₁ * K ^ m₂) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
          congr 1
          exact_mod_cast Nat.sum_range_choose n
      _ ≤ 4 * (K ^ m₁ * K ^ m₂) := by
          gcongr
          calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = 4 := by norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * (4 * (K ^ m₁ * K ^ m₂)) ≤ K * (K * (K ^ m₁ * K ^ m₂)) := by gcongr
    _ = K ^ (m₁ + m₂ + 2) := by ring

/-- Caps of `k e^{L p}` for a linear form `L` of norm at most `1`. -/
private theorem obsStep_exp (L : X →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (hU : IsOpen U) (k : ℝ)
    (h : ∀ p ∈ U, |k * Real.exp (L p)| ≤ K) :
    derivCaps_bnd U K (fun p => k * Real.exp (L p)) 1 := by
  set f : ℝ → ℝ := fun t => k * Real.exp t with hf
  have hfc : ContDiff ℝ 3 f := contDiff_const.mul Real.contDiff_exp
  have e : (fun p => k * Real.exp (L p)) = f ∘ L := rfl
  refine ⟨e ▸ (hfc.comp L.contDiff).contDiffOn, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i hU hp, e,
    L.iteratedFDeriv_comp_right hfc p (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hit : iteratedDeriv i f (L p) = k * Real.exp (L p) := by
    rw [hf, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hit, Real.norm_eq_abs, pow_one]
  have hprod : ∏ _ : Fin i, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  exact (mul_le_of_le_one_right (abs_nonneg _) hprod).trans (h p hp)

end Calc

section LogDet

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The determinant of a smooth matrix is smooth. -/
private theorem obsStep_det_contDiffAt {M : V → Matrix n n ℝ} {q : V} {k : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y => M y i j) q) : ContDiffAt ℝ k (fun y => (M y).det) q := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hM _ _)

/-- `d log det M = ∑_{ik} (M⁻¹)_{ik} dM_{ki}`. -/
private theorem obsStep_logdet_fderiv {M : V → Matrix n n ℝ} {q : V}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) q) (h0 : (M q).det ≠ 0) (v : V) :
    fderiv ℝ (fun y => Real.log (M y).det) q v =
      ∑ r : n × n, (M q)⁻¹ r.1 r.2 * fderiv ℝ (fun y => M y r.2 r.1) q v := by
  set dt : (n → n → ℝ) → ℝ := fun A => (Matrix.of A).det with hdt
  have hdc : ∀ A, DifferentiableAt ℝ dt A := fun A => by
    have : ContDiffAt ℝ 1 (fun A : n → n → ℝ => (Matrix.of A).det) A :=
      obsStep_det_contDiffAt fun i j => by
        simp only [Matrix.of_apply]
        fun_prop
    exact this.differentiableAt (by norm_num)
  set A₀ : n → n → ℝ := fun i j => M q i j with hA
  have hu : IsUnit (M q).det := isUnit_iff_ne_zero.2 h0
  have hdir : ∀ N : n → n → ℝ, fderiv ℝ dt A₀ N = (M q).det * ((M q)⁻¹ * Matrix.of N).trace := by
    intro N
    have h1 : HasDerivAt (fun t : ℝ => A₀ + t • N) N 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add A₀
    have h2 : HasFDerivAt dt (fderiv ℝ dt A₀) (A₀ + (0 : ℝ) • N) := by
      rw [zero_smul, add_zero]
      exact (hdc A₀).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have e : (dt ∘ fun t : ℝ => A₀ + t • N) = fun t : ℝ => (M q).det *
        (1 + ((M q)⁻¹ * Matrix.of N).trace * t +
          (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
            ((M q)⁻¹ * Matrix.of N).map Polynomial.C)).divX.divX.eval t * t ^ 2) := by
      funext t
      rw [← Matrix.det_one_add_smul, ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
      rfl
    have h4 : HasDerivAt (fun t : ℝ => (M q).det * (1 + ((M q)⁻¹ * Matrix.of N).trace * t +
          (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
            ((M q)⁻¹ * Matrix.of N).map Polynomial.C)).divX.divX.eval t * t ^ 2))
        ((M q).det * ((M q)⁻¹ * Matrix.of N).trace) 0 := by
      set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
            ((M q)⁻¹ * Matrix.of N).map Polynomial.C)).divX.divX
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul ((M q)⁻¹ * Matrix.of N).trace).const_add
        1).add ((P.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))).const_mul (M q).det
      convert this using 1
      all_goals simp
    rw [e] at h3
    exact h3.unique h4
  have hAq : HasFDerivAt (fun y => (fun i j => M y i j : n → n → ℝ))
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        fderiv ℝ (fun y => M y i j) q) q :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (hM i j).hasFDerivAt
  have hD : HasFDerivAt (dt ∘ fun y => (fun i j => M y i j : n → n → ℝ)) _ q :=
    HasFDerivAt.comp q (hdc A₀).hasFDerivAt hAq
  replace hD : HasFDerivAt (fun y => (M y).det) _ q := hD
  have hL := hD.log h0
  rw [hL.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hdir, inv_mul_cancel_left₀ h0, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    ContinuousLinearMap.coe_pi']

end LogDet

/-- A coercive operator is invertible with a bounded inverse. -/
private theorem obsStep_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ v (T v)) : IsUnit T ∧ ‖Ring.inverse T‖ ≤ c⁻¹ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hinj : Function.Injective T := by
    intro a b hab
    have h1 := h (a - b)
    rw [map_sub, hab, sub_self, inner_zero_right] at h1
    have h2 : ‖a - b‖ ^ 2 ≤ 0 := by
      by_contra hcon
      exact absurd h1 (not_le.2 (mul_pos hc (not_le.1 hcon)))
    have h3 : ‖a - b‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hunit : IsUnit T := T.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (T : E →ₗ[ℝ] E))).1 hinj⟩
  refine ⟨hunit, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  set v := Ring.inverse T w with hv
  have hTv : T v = w := by
    have := congrArg (fun A : E →L[ℝ] E => A w) (Ring.mul_inverse_cancel T hunit)
    simpa [hv] using this
  have h1 := h v
  rw [hTv] at h1
  have h2 := h1.trans (real_inner_le_norm v w)
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖v‖ * (‖v‖ * c) = c * ‖v‖ ^ 2 := by ring
      _ ≤ ‖v‖ * ‖w‖ := h2

/-- A form with entries at most `δ` is at least `−δ|ι|‖w‖²`. -/
private theorem obsStep_form_le {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a b, |D a b| ≤ δ) (w : ι → ℝ) :
    -(δ * Fintype.card ι * ∑ a, w a ^ 2) ≤ w ⬝ᵥ D *ᵥ w := by
  have h1 : |w ⬝ᵥ D *ᵥ w| ≤ δ * (∑ a, |w a|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [abs_mul, abs_mul]
    calc |w a| * (|D a b| * |w b|) = |D a b| * (|w a| * |w b|) := by ring
      _ ≤ δ * (|w a| * |w b|) := mul_le_mul_of_nonneg_right (h a b) (by positivity)
  have h2 : (∑ a, |w a|) ^ 2 ≤ Fintype.card ι * ∑ a, w a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |w a|)
    simpa only [sq_abs, Finset.card_univ] using this
  have h3 := mul_le_mul_of_nonneg_left h2 hδ
  have h4 := neg_abs_le (w ⬝ᵥ D *ᵥ w)
  have e : δ * ((Fintype.card ι : ℝ) * ∑ a, w a ^ 2) = δ * Fintype.card ι * ∑ a, w a ^ 2 := by
    ring
  linarith

/-- `γ` times the normalized resolvent is the resolvent. -/
private theorem obsStep_gPr {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    γ * (gPr (stateData' H0 E γ p) a b).re = (stateG' H0 E γ p a b).re ∧
      γ * (gPr (stateData' H0 E γ p) a b).im = (stateG' H0 E γ p a b).im := by
  have e : gPr (stateData' H0 E γ p) a b = ((1 / γ : ℝ) : ℂ) * stateG' H0 E γ p a b := by
    rw [gPr, Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor <;> field_simp

/-- Joint caps of `g + K a f` at a capped gapped point, uniformly in the frame of squared
Hilbert–Schmidt norm at most `e^{C_r p}`, in place of an orthonormal frame, and in
`κ₀ ∈ [γ, e^{C_r p}]`. -/
theorem respObs_cap (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH Cr : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ s κ₀ lam K : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Fin n) ℝ),
      BaseMat H0 aH ((l : ℝ) ^ 2) → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → 0 ≤ s →
      s ≤ pVol l → CappedPt H0 E γ q ((l : ℝ) ^ 2) Z s → γ ≤ κ₀ →
      κ₀ ≤ Real.exp (Cr * pVol l) → 0 < lam → lam ≤ 1 / 100 → 1 ≤ n → n * γ ≤ 1 →
      hsSq (toC U) ≤ Real.exp (Cr * pVol l) → 0 ≤ K → K ≤ 2 →
      JointCap (fun p => respObs κ₀ lam K U (stateData' H0 E γ p)) Z s
        (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂) := by
  obtain ⟨cs, hcs, as0, as2, Cs, H⟩ := derivCaps_state' q hq aH
  set A : ℕ := ⌈max as2 0⌉₊ with hA
  set B : ℕ := ⌈|Cr|⌉₊ with hB
  set N : ℕ := A + B + 2 with hN
  set E0 : ℝ := Real.exp |Cr| with hE0
  have hE01 : 1 ≤ E0 := Real.one_le_exp (abs_nonneg _)
  set C0 : ℝ := max 1024 (max Cs (4 * E0)) with hC0
  have hC01024 : (1024 : ℝ) ≤ C0 := le_max_left _ _
  have hC0Cs : Cs ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hC0e : 4 * E0 ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
  have hC00 : 0 < C0 := by linarith
  set a0 : ℝ := max as0 ((N : ℝ) + B + 6) with ha0
  set c' : ℝ := min cs (1 / (16 * C0 * E0)) with hc'
  have hc'0 : 0 < c' := lt_min hcs (by positivity)
  refine ⟨c' / 2, by positivity, a0, ((N * 219 : ℕ) : ℝ), C0 ^ 219, ?_⟩
  intro l _ m H0 E γ s κ₀ lam K Z U hBM hE hγ hγ1 hγV hs hsp hcap hγκ hκ hlam hlam1
    hm1 hmγ hUs hK0' hK2
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  set Kc : ℝ := C0 * V ^ N with hK
  have hK1024 : 1024 ≤ Kc :=
    le_trans hC01024 (le_mul_of_one_le_right hC00.le (one_le_pow₀ hV1))
  have hK1 : 1 ≤ Kc := by linarith
  have hK0 : 0 ≤ Kc := by linarith
  have h8 : (8 : ℝ) ≤ Kc := by linarith
  have h2 : (2 : ℝ) ≤ Kc := by linarith
  set r : ℝ := c' * V ^ (-a0) with hr
  have hr0 : 0 < r := mul_pos hc'0 (Real.rpow_pos_of_pos hV0 _)
  have hrcs : r ≤ cs * V ^ (-as0) :=
    mul_le_mul (min_le_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
      (Real.rpow_nonneg hV0.le _) hcs.le
  have hr1 : r ≤ 1 := by
    have h1 : V ^ (-a0) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hV1 (neg_nonpos.2 ?_)
      exact le_trans (by positivity) (le_max_right _ _)
    have h2' : c' ≤ 1 :=
      (min_le_right _ _).trans (by
        rw [div_le_one (by positivity)]
        nlinarith [mul_le_mul hC01024 hE01 zero_le_one hC00.le])
    exact obsStep_le_one h2' (Real.rpow_nonneg hV0.le _) h1
  set Mu : ℝ := E0 * V ^ B with hMu
  have hMu1 : 1 ≤ Mu := one_le_mul_of_one_le_of_one_le hE01 (one_le_pow₀ hV1)
  have hKrM : Kc * r ≤ (V ^ 6 * Mu)⁻¹ / 16 := by
    have h1 : V ^ (-a0) ≤ (V ^ N)⁻¹ * (V ^ B)⁻¹ * (V ^ 6)⁻¹ := by
      refine (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _))).trans_eq ?_
      rw [Real.rpow_neg hV0.le, show (N : ℝ) + B + 6 = ((N + B + 6 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_add, pow_add, mul_inv, mul_inv]
    calc Kc * r ≤ (C0 * V ^ N) * (1 / (16 * C0 * E0) * ((V ^ N)⁻¹ * (V ^ B)⁻¹ * (V ^ 6)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (min_le_right _ _) h1
            (Real.rpow_nonneg hV0.le _) (by positivity)) (by positivity)
      _ = (V ^ 6 * Mu)⁻¹ / 16 := by rw [hMu]; field_simp
  have hKr : Kc * r ≤ (V ^ 6)⁻¹ / 16 :=
    hKrM.trans (div_le_div_of_nonneg_right (inv_anti₀ (pow_pos hV0 6)
      (le_mul_of_one_le_right (pow_nonneg hV0.le 6) hMu1)) (by norm_num))
  have hV6 : ∀ k : ℕ, k ≤ 6 → (V ^ 6)⁻¹ ≤ (V ^ k)⁻¹ := fun k hk =>
    inv_anti₀ (pow_pos hV0 k) (pow_le_pow_right₀ hV1 hk)
  have hKrV : Kc * r ≤ 1 / (16 * V) := by
    have h := hV6 1 (by norm_num)
    rw [pow_one] at h
    refine hKr.trans (le_trans (div_le_div_of_nonneg_right h (by norm_num)) (le_of_eq ?_))
    field_simp
  have hKr1 : Kc * r ≤ 1 := by
    refine hKrV.trans ?_
    rw [div_le_one (by positivity)]
    linarith
  have hr0' : 0 ≤ Kc * r := mul_nonneg hK0 hr0.le
  -- sizes
  have hV2N : V ^ 2 ≤ V ^ N := pow_le_pow_right₀ hV1 (by omega)
  have hKV : 1024 * V ^ 2 ≤ Kc := mul_le_mul hC01024 hV2N (by positivity) hC00.le
  have hVV : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
  have hVK : V ≤ Kc := by linarith
  have hV2K : V ^ 2 ≤ Kc := by linarith [sq_nonneg V]
  have hCsK : Cs * V ^ as2 ≤ Kc := by
    have h1 : V ^ as2 ≤ V ^ N := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      have h3 : as2 ≤ (A : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h4 : (A : ℝ) ≤ N := by exact_mod_cast (by omega : A ≤ N)
      linarith
    exact mul_le_mul hC0Cs h1 (Real.rpow_nonneg hV0.le _) hC00.le
  -- the state at the centre
  have hsV : s ≤ 1 + Real.log V := hsp
  have hcen := runHypCaps_center hq hγ hV1 hγV hsV hcap
  have hcaps := H l H0 E γ V s Z hBM hE hγ hγ1 hV1 hγV le_rfl hs hsV hcap
  set p0 : (Site l → ℝ) × ℝ := (Z, s) with hp0
  set Ub : Set ((Site l → ℝ) × ℝ) := Metric.ball p0 r with hUbdef
  have hUb : IsOpen Ub := Metric.isOpen_ball
  have hp0m : p0 ∈ Ub := Metric.mem_ball_self hr0
  have hball : ∀ p ∈ Ub, |p.2 - s| < r := fun p hp => (runHypCaps_ball hp).2
  have hcardK : ((Finset.univ : Finset (Site l)).card : ℝ) ≤ Kc := by
    have : ((Finset.univ : Finset (Site l)).card : ℝ) = V := by
      rw [Finset.card_univ]
      simp [Site, ZMod.card, hV]
      ring
    rw [this]
    exact hVK
  have hmV : (m : ℝ) ≤ V := by
    refine le_trans ?_ hγV
    rw [le_div_iff₀ hγ]
    exact hmγ
  have hmK : ((Finset.univ : Finset (Fin m)).card : ℝ) ≤ Kc := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hmV.trans hVK
  have hm2K : ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) ≤ Kc := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    refine le_trans ?_ hV2K
    rw [sq]
    exact mul_le_mul hmV hmV (Nat.cast_nonneg _) hV0.le
  have hUsum : ∑ a, ∑ i, U a i ^ 2 ≤ Mu := by
    have h5 : Cr * pVol l ≤ |Cr| * (1 + Real.log V) :=
      mul_le_mul_of_nonneg_right (le_abs_self _)
        (by have := Real.log_nonneg hV1; linarith : (0 : ℝ) ≤ 1 + Real.log V)
    have h6 : Real.exp (|Cr| * (1 + Real.log V)) = E0 * V ^ |Cr| := by
      rw [hE0, Real.rpow_def_of_pos hV0, ← Real.exp_add]
      ring_nf
    have h7 : V ^ |Cr| ≤ V ^ B := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (Nat.le_ceil _)
    rw [← obsStep_hs U]
    exact hUs.trans ((Real.exp_le_exp.2 h5).trans (h6 ▸
      mul_le_mul_of_nonneg_left h7 (zero_le_one.trans hE01)))
  have hUle : ∀ a i, |U a i| ≤ Mu := by
    intro a i
    have h1 : U a i ^ 2 ≤ Mu :=
      ((Finset.single_le_sum (f := fun i => U a i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun a => ∑ i, U a i ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))).trans hUsum
    refine abs_le_of_sq_le_sq (h1.trans ?_) (zero_le_one.trans hMu1)
    exact le_self_pow₀ hMu1 two_ne_zero
  have hMuK : Mu ≤ Kc := by
    have h1 : E0 ≤ C0 := by
      have := Real.exp_pos |Cr|
      rw [hE0] at hC0e ⊢
      linarith
    exact mul_le_mul h1 (pow_le_pow_right₀ hV1 (by omega)) (pow_nonneg hV0.le _) hC00.le
  have hUc : ∀ a i, derivCaps_bnd Ub Kc (fun _ => U a i) 1 := fun a i =>
    obsStep_const _ hK0 (by rw [pow_one, Real.norm_eq_abs]; exact (hUle a i).trans hMuK)
  -- the field stays away from the real axis
  have hy : ∀ a, ∀ p ∈ Ub, 0 < (rootField' H0 E γ p a).im := by
    intro a p hp
    have h := runHypCaps_mvt (hcaps a a).2.2.1 hrcs p hp
    have h2' : (Cs * V ^ as2) * r ≤ 1 / (2 * V) := by
      refine (mul_le_mul_of_nonneg_right hCsK hr0.le).trans (hKrV.trans ?_)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 := (hcen.1 a).1
    have h4 := abs_le.1 (h.trans h2')
    have h5 : 1 / V = 1 / (2 * V) + 1 / (2 * V) := by
      field_simp
      norm_num
    have h6 : (0 : ℝ) < 1 / (2 * V) := by positivity
    change -(1 / (2 * V)) ≤ (rootField' H0 E γ p a).im - (rootField' H0 E γ p0 a).im ∧ _ at h4
    change 1 / V ≤ (rootField' H0 E γ p0 a).im at h3
    linarith [h4.1]
  -- the entries of the resolvent
  have hgen : ∀ F : (Site l → ℝ) × ℝ → ℝ, JointCap F Z s (cs * V ^ (-as0)) (Cs * V ^ as2) →
      |F p0| ≤ 2 * V ^ 2 → derivCaps_bnd Ub Kc (fun p => γ * F p) 2 ∧
        ∀ p ∈ Ub, |γ * F p - γ * F p0| ≤ Kc * r := by
    intro F hF h0
    have hmv : ∀ p ∈ Ub, |F p - F p0| ≤ Kc * r := fun p hp =>
      (runHypCaps_mvt hF hrcs p hp).trans (mul_le_mul_of_nonneg_right hCsK hr0.le)
    have hval : ∀ p ∈ Ub, ‖F p‖ ≤ Kc := by
      intro p hp
      rw [Real.norm_eq_abs]
      have h1 := abs_sub_abs_le_abs_sub (F p) (F p0)
      have h2' := hmv p hp
      linarith
    have hF1 := runHypCaps_bnd_of_cap hF hrcs hCsK hval
    refine ⟨?_, fun p hp => ?_⟩
    · exact runHypCaps_bnd_mul hUb h8 (obsStep_const γ hK0
        (by rw [pow_zero, Real.norm_eq_abs, abs_of_pos hγ]; exact hγ1)) hF1
    · rw [← mul_sub, abs_mul, abs_of_pos hγ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hγ1).trans (hmv p hp)
  set gR : Site l → Site l → (Site l → ℝ) × ℝ → ℝ := fun a b p => (stateG' H0 E γ p a b).re
    with hgR
  set gI : Site l → Site l → (Site l → ℝ) × ℝ → ℝ := fun a b p => (stateG' H0 E γ p a b).im
    with hgI
  have hgRc : ∀ a b, derivCaps_bnd Ub Kc (gR a b) 2 := fun a b =>
    obsStep_congr (hgen _ (hcaps a b).2.2.2.2.2.1 (hcen.2 a b).1).1
      fun p _ => ((obsStep_gPr H0 E hγ p a b).1).symm
  have hgIc : ∀ a b, derivCaps_bnd Ub Kc (gI a b) 2 ∧
      ∀ p ∈ Ub, |gI a b p - gI a b p0| ≤ Kc * r := by
    intro a b
    have h := hgen _ (hcaps a b).2.2.2.2.2.2 (hcen.2 a b).2
    refine ⟨obsStep_congr h.1 fun p _ => ((obsStep_gPr H0 E hγ p a b).2).symm, fun p hp => ?_⟩
    have h' := h.2 p hp
    rwa [(obsStep_gPr H0 E hγ p a b).2, (obsStep_gPr H0 E hγ p0 a b).2] at h'
  -- the regularizer
  set kf : (Site l → ℝ) × ℝ → ℝ := fun p => regOf κ₀ lam (stateData' H0 E γ p) with hkf
  have hkfe : ∀ p, kf p = κ₀ * Real.exp (-lam * p.2) := by
    intro p
    have h : (stateData' H0 E γ p).m * (stateData' H0 E γ p).β = Real.exp (-p.2) := by
      rw [(obsStep_fields H0 E γ p).1, (obsStep_fields H0 E γ p).2.1]
      unfold remVar
      field_simp
    simp only [hkf, regOf]
    rw [h, ← Real.exp_mul]
    ring_nf
  have hκ0 : 0 < κ₀ := lt_of_lt_of_le hγ hγκ
  have hkup : ∀ p ∈ Ub, κ₀ * Real.exp (-lam * p.2) ≤ Kc := by
    intro p hp
    have h1 := (abs_lt.1 (hball p hp)).1
    have h2' : -lam * p.2 ≤ 1 := by
      have h3 : -p.2 ≤ 1 := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
      linarith
    have h3 : Real.exp (-lam * p.2) ≤ 3 :=
      (Real.exp_le_exp.2 h2').trans (by have := Real.exp_one_lt_d9; linarith)
    have h4 : κ₀ ≤ Real.exp |Cr| * V ^ B := by
      have h5 : Cr * pVol l ≤ |Cr| * (1 + Real.log V) :=
        mul_le_mul_of_nonneg_right (le_abs_self _)
          (by have := Real.log_nonneg hV1; linarith : (0 : ℝ) ≤ 1 + Real.log V)
      have h6 : Real.exp (|Cr| * (1 + Real.log V)) = Real.exp |Cr| * V ^ |Cr| := by
        rw [Real.rpow_def_of_pos hV0, ← Real.exp_add]
        ring_nf
      have h7 : V ^ |Cr| ≤ V ^ B := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hV1 (Nat.le_ceil _)
      exact hκ.trans ((Real.exp_le_exp.2 h5).trans (h6 ▸
        mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le))
    calc κ₀ * Real.exp (-lam * p.2) ≤ (Real.exp |Cr| * V ^ B) * 3 :=
          mul_le_mul h4 h3 (Real.exp_pos _).le (by positivity)
      _ ≤ (4 * Real.exp |Cr|) * V ^ N := by
          have h5 : V ^ B ≤ V ^ N := pow_le_pow_right₀ hV1 (by omega)
          have h6 : Real.exp |Cr| * V ^ B ≤ Real.exp |Cr| * V ^ N :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
          have h7 : 0 ≤ Real.exp |Cr| * V ^ N := by positivity
          linarith
      _ ≤ C0 * V ^ N := mul_le_mul_of_nonneg_right hC0e (by positivity)
  have hklow : ∀ p ∈ Ub, 1 / (2 * V ^ 2) ≤ kf p := by
    intro p hp
    have h1 := (abs_lt.1 (hball p hp)).2
    have hlog := Real.log_nonneg hV1
    have h2' : p.2 ≤ 2 + Real.log V := by linarith
    have h3 : lam * p.2 ≤ (2 + Real.log V) / 100 := by
      have h4 := mul_le_mul_of_nonneg_left h2' hlam.le
      have h5 := mul_le_mul_of_nonneg_right hlam1 (by linarith : (0 : ℝ) ≤ 2 + Real.log V)
      linarith
    have h4 : (1 / 2) / V ≤ Real.exp (-lam * p.2) := by
      have h5 : -(1 / 50) - Real.log V ≤ -lam * p.2 := by linarith
      refine le_trans ?_ (Real.exp_le_exp.2 h5)
      rw [Real.exp_sub, Real.exp_log hV0]
      refine div_le_div_of_nonneg_right ?_ hV0.le
      have := Real.add_one_le_exp (-(1 / 50 : ℝ))
      linarith
    have h5 : 1 / V ≤ κ₀ := by
      refine le_trans ?_ hγκ
      rw [div_le_iff₀ hV0]
      rw [div_le_iff₀ hγ] at hγV
      linarith
    rw [hkfe]
    calc 1 / (2 * V ^ 2) = (1 / V) * ((1 / 2) / V) := by field_simp
      _ ≤ κ₀ * Real.exp (-lam * p.2) := mul_le_mul h5 h4 (by positivity) hκ0.le
  have hkfc : derivCaps_bnd Ub Kc kf 1 := by
    set L : (Site l → ℝ) × ℝ →L[ℝ] ℝ := (-lam) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ
      with hL
    have hLn : ‖L‖ ≤ 1 := by
      rw [hL, norm_smul, norm_neg, Real.norm_of_nonneg hlam.le]
      have h : ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
          rw [one_mul]
          exact le_max_right _ _
      exact obsStep_le_one (by linarith) (norm_nonneg _) h
    have hLp : ∀ p, L p = -lam * p.2 := fun p => by simp [hL]
    have h := obsStep_exp (U := Ub) (K := Kc) L hLn hUb κ₀ (fun p hp => by
      rw [hLp, abs_of_pos (mul_pos hκ0 (Real.exp_pos _))]
      exact hkup p hp)
    exact obsStep_congr h fun p _ => by rw [hkfe, hLp]
  -- the regularized form `B`
  set M : (Site l → ℝ) × ℝ → Matrix (Fin m) (Fin m) ℝ := fun p =>
    frameB κ₀ lam U (stateData' H0 E γ p) with hM
  have hMij : ∀ p i j, M p i j = (∑ b, ∑ a, U a i * gI a b p * U b j) +
      kf p * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    intro p i j
    simp only [hM, frameB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, hgI, hkf,
      (obsStep_fields H0 E γ p).2.2]
  have hMc : ∀ i j, derivCaps_bnd Ub Kc (fun p => M p i j) 9 := by
    intro i j
    have h1 : derivCaps_bnd Ub Kc (fun p => ∑ b, ∑ a, U a i * gI a b p * U b j) 8 :=
      obsStep_sum hUb hK0 _ hcardK fun b _ => obsStep_sum hUb hK0 _ hcardK fun a _ =>
        runHypCaps_bnd_mul hUb h8 (runHypCaps_bnd_mul hUb h8 (hUc a i) (hgIc a b).1) (hUc b j)
    have h2' : derivCaps_bnd Ub Kc (fun p => kf p * (1 : Matrix (Fin m) (Fin m) ℝ) i j) 2 :=
      runHypCaps_bnd_mul hUb h8 hkfc
        (obsStep_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j) hK0 (by
          rw [pow_zero, Matrix.one_apply]
          split_ifs <;> simp))
    exact obsStep_congr (runHypCaps_bnd_add hUb h2 h1 (obsStep_mono h2' hK1 (by norm_num : 2 ≤ 8)))
      fun p _ => hMij p i j
  have hpsd : ∀ v : Fin m → ℝ,
      0 ≤ v ⬝ᵥ (Uᵀ * Matrix.of (fun a b => gI a b p0) * U) *ᵥ v := by
    intro v
    obtain ⟨hm, hβ, hpos, hG, -⟩ := Unif.dynGenR_state H0 E γ Z s hBM.1 hγ hcap.1
    have hst : StatePt (respHam' H0 Z) E (stateData' H0 E γ p0) :=
      ⟨Unif.dynGenR_ham H0 hBM.1 Z, hm, hβ, hpos, hG⟩
    have e : Matrix.of (fun a b => gI a b p0) =
        (stateData' H0 E γ p0).G.map Complex.im := by
      ext a b
      simp only [hgI, Matrix.of_apply, Matrix.map_apply, (obsStep_fields H0 E γ p0).2.2]
    rw [e]
    exact obsStep_psd hst U v
  have hcoer : ∀ p ∈ Ub, ∀ v : Fin m → ℝ, (4 * V ^ 2)⁻¹ * ∑ i, v i ^ 2 ≤ v ⬝ᵥ M p *ᵥ v := by
    intro p hp v
    set w : Site l → ℝ := U *ᵥ v with hw
    have hww : ∑ a, w a ^ 2 ≤ Mu * ∑ i, v i ^ 2 := by
      have h1 : ∑ a, w a ^ 2 ≤ (∑ a, ∑ i, U a i ^ 2) * ∑ i, v i ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        have e : w a = ∑ i, U a i * v i := rfl
        rw [e]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      exact h1.trans (mul_le_mul_of_nonneg_right hUsum
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hform : ∀ G : Matrix (Site l) (Site l) ℝ,
        v ⬝ᵥ (Uᵀ * G * U) *ᵥ v = w ⬝ᵥ G *ᵥ w := by
      intro G
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    set Gp : Matrix (Site l) (Site l) ℝ := Matrix.of fun a b => gI a b p with hGp
    set G0 : Matrix (Site l) (Site l) ℝ := Matrix.of fun a b => gI a b p0 with hG0
    have hGe : (stateData' H0 E γ p).G.map Complex.im = Gp := by
      ext a b
      simp only [hGp, hgI, Matrix.of_apply, Matrix.map_apply, (obsStep_fields H0 E γ p).2.2]
    have hMp : M p = Uᵀ * Gp * U + kf p • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      simp only [hM, frameB, hkf, hGe]
    have e1 : v ⬝ᵥ M p *ᵥ v = w ⬝ᵥ G0 *ᵥ w + w ⬝ᵥ (Gp - G0) *ᵥ w + kf p * ∑ i, v i ^ 2 := by
      rw [hMp, add_mulVec, dotProduct_add, hform, sub_mulVec, dotProduct_sub, smul_mulVec,
        one_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, sq]
      ring
    have e2 : 0 ≤ w ⬝ᵥ G0 *ᵥ w := by rw [← hform]; exact hpsd v
    have e3 := obsStep_form_le (Gp - G0) hr0' (fun a b => (hgIc a b).2 p hp) w
    have e4 : (Fintype.card (Site l) : ℝ) = V := by
      simp [Site, ZMod.card, hV]
      ring
    have e5 : Kc * r * V * Mu ≤ 1 / (4 * V ^ 2) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKrM hV0.le)
        (zero_le_one.trans hMu1)).trans ?_
      have hMu0 : Mu ≠ 0 := by positivity
      have h1 := hV6 3 (by norm_num)
      calc (V ^ 6 * Mu)⁻¹ / 16 * V * Mu = (V ^ 6)⁻¹ / 16 * V := by
            rw [mul_inv]
            field_simp
        _ ≤ (V ^ 3)⁻¹ / 16 * V :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) hV0.le
        _ = 1 / (16 * V ^ 2) := by field_simp
        _ ≤ 1 / (4 * V ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg V])
    have e6 := hklow p hp
    have hS : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [e4] at e3
    have e3' : -(Kc * r * V * Mu * ∑ i, v i ^ 2) ≤ w ⬝ᵥ (Gp - G0) *ᵥ w := by
      refine le_trans (neg_le_neg ?_) e3
      have := mul_le_mul_of_nonneg_left hww (mul_nonneg hr0' hV0.le)
      linarith only [this]
    have e7 := mul_le_mul_of_nonneg_right e5 hS
    have e8 := mul_le_mul_of_nonneg_right e6 hS
    have e9 : (4 * V ^ 2)⁻¹ * ∑ i, v i ^ 2 =
        1 / (2 * V ^ 2) * (∑ i, v i ^ 2) - 1 / (4 * V ^ 2) * ∑ i, v i ^ 2 := by
      field_simp
      ring
    rw [e1, e9]
    linarith only [e2, e3', e7, e8]
  have hdet : ∀ p ∈ Ub, (M p).det ≠ 0 := by
    intro p hp h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hcoer p hp v
    rw [hv, dotProduct_zero] at h1
    have h2' : 0 < ∑ i, v i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact absurd h1 (not_le.2 (mul_pos (by positivity) h2'))
  -- `B` as an operator, and its inverse
  set e : Fin m → EuclideanSpace ℝ (Fin m) := fun i => EuclideanSpace.single i 1 with he
  have hen : ∀ i, ‖e i‖ = 1 := fun i => by simp [he]
  set Eij : Fin m → Fin m → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun i j => (innerSL ℝ (e j)).smulRight (e i) with hEij
  set Bop : (Site l → ℝ) × ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun p => ∑ i, ∑ j, M p i j • Eij i j with hBop
  have hBv : ∀ p (u : Fin m → ℝ), Bop p (WithLp.toLp 2 u) = WithLp.toLp 2 (M p *ᵥ u) := by
    intro p u
    apply WithLp.ofLp_injective
    funext k
    simp only [hBop, hEij, he, _root_.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp [mulVec, dotProduct]
    · intro i _ hik
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hik]
    · exact fun h => absurd (Finset.mem_univ k) h
  have hBc : derivCaps_bnd Ub Kc Bop 11 := by
    refine obsStep_sum hUb hK0 _ hmK fun i _ => obsStep_sum hUb hK0 _ hmK fun j _ => ?_
    have hE : ‖Eij i j‖ ≤ 1 := by
      simp only [hEij]
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hen, hen, one_mul]
    exact obsStep_clm hUb (ContinuousLinearMap.toSpanSingleton ℝ (Eij i j))
      (by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hE) (hMc i j)
  have hBu : ∀ p ∈ Ub, IsUnit (Bop p) ∧ ‖Ring.inverse (Bop p)‖ ≤ 4 * V ^ 2 := by
    intro p hp
    have h := obsStep_coercive (Bop p) (c := (4 * V ^ 2)⁻¹) (by positivity) (fun v => by
      have h1 := hcoer p hp v.ofLp
      have h2' : Bop p v = WithLp.toLp 2 (M p *ᵥ v.ofLp) := by rw [← hBv]
      rw [h2', EuclideanSpace.real_norm_sq_eq]
      refine h1.trans (le_of_eq ?_)
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm])
    rwa [inv_inv] at h
  have hNc : derivCaps_bnd Ub Kc (fun p => Ring.inverse (Bop p)) 92 :=
    obsStep_inv hUb (by linarith) (m := 11) (mb := 1) hBc (fun p hp => (hBu p hp).1)
      fun p hp => (hBu p hp).2.trans (by rw [pow_one]; linarith [sq_nonneg V])
  have hBic : ∀ i j, derivCaps_bnd Ub Kc (fun p => (M p)⁻¹ i j) 92 := by
    intro i j
    set L : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
      (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (e j))
      with hL
    have hLn : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      rw [one_mul, hL]
      refine (norm_inner_le_norm (e i) (T (e j))).trans ?_
      rw [hen, one_mul]
      exact (T.le_opNorm _).trans (by rw [hen, mul_one])
    refine obsStep_congr (obsStep_clm hUb L hLn hNc) fun p hp => ?_
    set u : Fin m → ℝ := (M p)⁻¹ *ᵥ Pi.single j 1 with hu
    have h1 : Bop p (WithLp.toLp 2 u) = e j := by
      rw [hBv, hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet p hp)),
        one_mulVec]
      rfl
    have h2' : Ring.inverse (Bop p) (e j) = WithLp.toLp 2 u := by
      rw [← h1]
      have := congrArg (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) =>
        A (WithLp.toLp 2 u)) (Ring.inverse_mul_cancel (Bop p) (hBu p hp).1)
      simpa using this
    have h3 : L (Ring.inverse (Bop p)) = u i := by
      change inner ℝ (e i) (Ring.inverse (Bop p) (e j)) = u i
      rw [h2', he]
      simp [EuclideanSpace.inner_single_left]
    rw [h3, hu, mulVec_single_one]
    rfl
  -- `log det B`
  have hFcd : ContDiffOn ℝ 3 (fun p => Real.log (M p).det) Ub := fun p hp =>
    ((obsStep_det_contDiffAt fun i j => (hMc i j).1.contDiffAt (hUb.mem_nhds hp)).log
      (hdet p hp)).contDiffWithinAt
  have hlogb : ∀ p ∈ Ub, ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDerivWithin ℝ i (fun p => Real.log (M p).det) Ub p‖ ≤ Kc ^ 103 := by
    refine obsStep_of_fderiv (m₁ := 92) (m₂ := 9) hUb (by linarith)
      (Finset.univ : Finset (Fin m × Fin m)) (a := fun t p => (M p)⁻¹ t.1 t.2)
      (f := fun t p => M p t.2 t.1) (fun p hp => ?_) hm2K (fun t _ => hBic _ _)
      (fun t _ => hMc _ _)
    refine ContinuousLinearMap.ext fun v => ?_
    rw [obsStep_logdet_fderiv (fun i j => ((hMc i j).1.contDiffAt
      (hUb.mem_nhds hp)).differentiableAt (by norm_num)) (hdet p hp) v]
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  -- `F/n²`
  set aa : Site l → Fin m → (Site l → ℝ) × ℝ → ℝ := fun x i p => ∑ b, gR x b p * U b i with haa
  set bb : Site l → Fin m → (Site l → ℝ) × ℝ → ℝ := fun x i p => ∑ b, gI x b p * U b i with hbb
  set Rq' : Site l → (Site l → ℝ) × ℝ → ℝ := fun x p => ∑ t : Fin m × Fin m,
    (M p)⁻¹ t.1 t.2 * (aa x t.1 p * aa x t.2 p - bb x t.1 p * bb x t.2 p) with hRq
  set Iq : Site l → (Site l → ℝ) × ℝ → ℝ := fun x p => ∑ t : Fin m × Fin m,
    (M p)⁻¹ t.1 t.2 * (aa x t.1 p * bb x t.2 p + bb x t.1 p * aa x t.2 p) with hIq
  have haac : ∀ x i, derivCaps_bnd Ub Kc (aa x i) 5 := fun x i =>
    obsStep_sum hUb hK0 _ hcardK fun b _ => runHypCaps_bnd_mul hUb h8 (hgRc x b) (hUc b i)
  have hbbc : ∀ x i, derivCaps_bnd Ub Kc (bb x i) 5 := fun x i =>
    obsStep_sum hUb hK0 _ hcardK fun b _ => runHypCaps_bnd_mul hUb h8 (hgIc x b).1 (hUc b i)
  have hRc : ∀ x, derivCaps_bnd Ub Kc (Rq' x) 106 := fun x =>
    obsStep_sum hUb hK0 _ hm2K fun t _ => runHypCaps_bnd_mul hUb h8 (hBic t.1 t.2)
      (runHypCaps_bnd_sub hUb h2 (runHypCaps_bnd_mul hUb h8 (haac x t.1) (haac x t.2))
        (runHypCaps_bnd_mul hUb h8 (hbbc x t.1) (hbbc x t.2)))
  have hIc : ∀ x, derivCaps_bnd Ub Kc (Iq x) 106 := fun x =>
    obsStep_sum hUb hK0 _ hm2K fun t _ => runHypCaps_bnd_mul hUb h8 (hBic t.1 t.2)
      (runHypCaps_bnd_add hUb h2 (runHypCaps_bnd_mul hUb h8 (haac x t.1) (hbbc x t.2))
        (runHypCaps_bnd_mul hUb h8 (hbbc x t.1) (haac x t.2)))
  have hTc : derivCaps_bnd Ub Kc (fun p => ∑ x, (Rq' x p * Rq' x p + Iq x p * Iq x p)) 215 :=
    obsStep_sum hUb hK0 _ hcardK fun x _ => runHypCaps_bnd_add hUb h2
      (runHypCaps_bnd_mul hUb h8 (hRc x) (hRc x)) (runHypCaps_bnd_mul hUb h8 (hIc x) (hIc x))
  have hEc := runHypCaps_bnd_exp (Z := Z) (s := s) (r := r) (K := Kc) hs hr1 (by linarith)
  have hm2 : ‖((m : ℝ) ^ 2)⁻¹‖ ≤ Kc ^ 0 := by
    rw [pow_zero, norm_inv, norm_pow, Real.norm_natCast]
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast h))
  have hFn := runHypCaps_bnd_mul hUb h8 (obsStep_const ((m : ℝ) ^ 2)⁻¹ hK0 hm2)
    (runHypCaps_bnd_mul hUb h8 hEc hTc)
  have hFe : ∀ p ∈ Ub, frameFn κ₀ lam U (stateData' H0 E γ p) =
      ((m : ℝ) ^ 2)⁻¹ *
        (Real.exp (-p.2) * ∑ x, (Rq' x p * Rq' x p + Iq x p * Iq x p)) := by
    intro p hp
    set d := stateData' H0 E γ p with hd
    have hdm : d.m = 1 / γ := (obsStep_fields H0 E γ p).1
    have hdβ : d.β = γ * Real.exp (-p.2) := (obsStep_fields H0 E γ p).2.1
    have hβ : 0 < d.β := by
      rw [hdβ]
      positivity
    have hF : frameF κ₀ lam U d =
        Real.exp (-p.2) * ∑ x, (Rq' x p * Rq' x p + Iq x p * Iq x p) := by
      rw [frameF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hyx : 0 < d.y x := hy x p hp
      have hβy : 0 ≤ d.β * d.y x := mul_nonneg hβ.le hyx.le
      have hgc : ∀ i, (∑ b, d.G x b * (U b i : ℂ)) =
          (aa x i p : ℂ) + (bb x i p : ℂ) * Complex.I := by
        intro i
        apply Complex.ext <;>
          simp [haa, hbb, hgR, hgI, hd, stateData', Complex.re_sum, Complex.im_sum]
      have hX : ∀ i, frameX U d x i = (Real.sqrt (d.β * d.y x) : ℂ) *
          ((aa x i p : ℂ) + (bb x i p : ℂ) * Complex.I) := by
        intro i
        rw [← hgc, frameX, Matrix.mul_assoc, Rmat, Matrix.diagonal_mul, Matrix.mul_apply]
        rfl
      have hsq : (Real.sqrt (d.β * d.y x) : ℂ) * (Real.sqrt (d.β * d.y x) : ℂ) =
          ((d.β * d.y x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβy]
      have hu : frameu κ₀ lam U d x =
          ((d.β * d.y x : ℝ) : ℂ) * ((Rq' x p : ℂ) + (Iq x p : ℂ) * Complex.I) := by
        have h1 : frameu κ₀ lam U d x = ∑ t : Fin m × Fin m,
            frameX U d x t.1 * (((M p)⁻¹ t.1 t.2 : ℝ) : ℂ) * frameX U d x t.2 := by
          rw [frameu, Matrix.mul_apply, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          rfl
        rw [h1]
        simp only [hRq, hIq, Complex.ofReal_sum, Finset.sum_mul]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hX, hX, ← hsq]
        push_cast
        linear_combination (Real.sqrt (d.β * d.y x) : ℂ) * (Real.sqrt (d.β * d.y x) : ℂ) *
          (((M p)⁻¹ t.1 t.2 : ℝ) : ℂ) * (bb x t.1 p : ℂ) * (bb x t.2 p : ℂ) * Complex.I_sq
      have hn : ‖frameu κ₀ lam U d x‖ ^ 2 =
          (d.β * d.y x) ^ 2 * (Rq' x p * Rq' x p + Iq x p * Iq x p) := by
        rw [hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
          Complex.normSq_add_mul_I]
        ring
      rw [hn, RespData.mass, RespData.h, hdm, hdβ]
      have hy0 := hyx.ne'
      have he0 := (Real.exp_pos (-p.2)).ne'
      field_simp
    rw [frameFn, hF, div_eq_inv_mul]
  have hFnc := obsStep_congr hFn hFe
  -- assembly
  have hC : C0 ^ 219 * V ^ ((N * 219 : ℕ) : ℝ) = Kc ^ 219 := by
    rw [Real.rpow_natCast, pow_mul, ← mul_pow]
  have hrad : c' / 2 * V ^ (-a0) < r := by
    rw [hr]
    exact mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hV0 _)
  have hsub : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ c' / 2 * V ^ (-a0) →
      |s' - s| ≤ c' / 2 * V ^ (-a0) → (Z', s') ∈ Ub := by
    intro Z' s' h1 h2'
    rw [hUbdef, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt (by rwa [dist_eq_norm]) hrad,
      lt_of_le_of_lt (by rwa [Real.dist_eq]) hrad⟩
  intro Z' s' h1 h2'
  have hp := hsub Z' s' h1 h2'
  set F1 : (Site l → ℝ) × ℝ → ℝ := fun p => Real.log (M p).det with hF1
  set F2 : (Site l → ℝ) × ℝ → ℝ := fun p => frameFn κ₀ lam U (stateData' H0 E γ p) with hF2
  have hsplit : (fun p => respObs κ₀ lam K U (stateData' H0 E γ p)) =
      (m : ℝ)⁻¹ • F1 + (K * (m * γ)) • F2 := by
    funext p
    rw [respObs, (obsStep_fields H0 E γ p).1, div_div_eq_mul_div, div_one, div_eq_inv_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF1, hF2, hM, frameLog]
  have h1' : ContDiffAt ℝ 3 F1 (Z', s') := hFcd.contDiffAt (hUb.mem_nhds hp)
  have h2'' : ContDiffAt ℝ 3 F2 (Z', s') := hFnc.1.contDiffAt (hUb.mem_nhds hp)
  have hA1 : ContDiffAt ℝ 3 ((m : ℝ)⁻¹ • F1) (Z', s') := h1'.const_smul ((m : ℝ)⁻¹)
  have hA2 : ContDiffAt ℝ 3 ((K * (m * γ)) • F2) (Z', s') := h2''.const_smul (K * (m * γ))
  rw [hsplit]
  refine ⟨hA1.add hA2, fun i hi => ?_⟩
  obtain ⟨hi1, hi3⟩ := Finset.mem_Icc.1 hi
  have hiN : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi3
  have ha : ContDiffAt ℝ i F1 (Z', s') := h1'.of_le hiN
  have hb : ContDiffAt ℝ i F2 (Z', s') := h2''.of_le hiN
  have hca : ContDiffAt ℝ i ((m : ℝ)⁻¹ • F1) (Z', s') := ha.const_smul ((m : ℝ)⁻¹)
  have hcb : ContDiffAt ℝ i ((K * (m * γ)) • F2) (Z', s') := hb.const_smul (K * (m * γ))
  rw [iteratedFDeriv_add_apply hca hcb, iteratedFDeriv_const_smul_apply ha,
    iteratedFDeriv_const_smul_apply hb, hC]
  have b1 : ‖iteratedFDeriv ℝ i F1 (Z', s')‖ ≤ Kc ^ 218 := by
    rw [← iteratedFDerivWithin_of_isOpen i hUb hp]
    exact (hlogb _ hp i hi1 hi3).trans (pow_le_pow_right₀ hK1 (by norm_num))
  have b2 : ‖iteratedFDeriv ℝ i F2 (Z', s')‖ ≤ Kc ^ 218 := by
    rw [← iteratedFDerivWithin_of_isOpen i hUb hp]
    exact hFnc.2 _ hp i hi3
  have c1 : ‖(m : ℝ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
  have c2 : ‖K * (m * γ)‖ ≤ 2 := by
    have h0 : (0 : ℝ) ≤ m * γ := mul_nonneg (Nat.cast_nonneg _) hγ.le
    rw [Real.norm_of_nonneg (mul_nonneg hK0' h0)]
    exact (mul_le_mul hK2 hmγ h0 zero_le_two).trans_eq (mul_one 2)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have hP : (0 : ℝ) ≤ Kc ^ 218 := pow_nonneg hK0 _
  calc _ ≤ 1 * Kc ^ 218 + 2 * Kc ^ 218 :=
        add_le_add (mul_le_mul c1 b1 (norm_nonneg _) zero_le_one)
          (mul_le_mul c2 b2 (norm_nonneg _) zero_le_two)
    _ = 3 * Kc ^ 218 := by ring
    _ ≤ Kc * Kc ^ 218 := mul_le_mul_of_nonneg_right (by linarith) hP
    _ = Kc ^ 219 := by rw [← pow_succ']

/-! ### One step on the grid -/

section Step

open ProbabilityTheory Filter Topology Anderson2D.Unif
/-- One grid step: the increment of time and the variance of the draw. -/
private theorem obsStep_grid {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm : g.mesh ≤ 1) (k : ℕ) :
    0 ≤ gridTime g k ∧ 0 ≤ gridTime g (k + 1) - gridTime g k ∧
      gridTime g (k + 1) - gridTime g k ≤ g.mesh ∧ 0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k ∧
      |g.stepVarN γ k - (gridTime g (k + 1) - gridTime g k) * remVar γ (gridTime g k)| ≤
        (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have ht0 : ∀ i : Fin (n + 1), 0 ≤ g.time i := fun i => by
    rw [← g.time_zero]
    exact g.strictMono.monotone (Fin.zero_le i)
  have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun j =>
    sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ j))
  refine ⟨ht0 _, ?_⟩
  by_cases hk : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left hk.le]
      rfl
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rfl
    have hsv : g.stepVarN γ k = remVar γ (g.time (Fin.castSucc ⟨k, hk⟩)) -
        remVar γ (g.time (Fin.succ ⟨k, hk⟩)) := by
      simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
    rw [e1, e2, hsv]
    have hle : g.time (Fin.succ ⟨k, hk⟩) - g.time (Fin.castSucc ⟨k, hk⟩) ≤ g.mesh := by
      unfold GridNodes.mesh
      exact le_ciSup (f := fun j : Fin n => g.time j.succ - g.time j.castSucc)
        (Set.finite_range _).bddAbove ⟨k, hk⟩
    set a := g.time (Fin.castSucc ⟨k, hk⟩)
    set b := g.time (Fin.succ ⟨k, hk⟩)
    have hab : a ≤ b := g.strictMono.monotone (Fin.castSucc_le_succ _)
    have ha : 0 ≤ a := ht0 _
    set D := b - a with hD
    have hD0 : 0 ≤ D := sub_nonneg.2 hab
    have hD1 : D ≤ 1 := hle.trans hm
    have hβ0 : 0 ≤ γ * Real.exp (-a) := by positivity
    have hβ1 : γ * Real.exp (-a) ≤ 1 :=
      obsStep_le_one hγ1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    have hv : remVar γ a - remVar γ b = γ * Real.exp (-a) * (1 - Real.exp (-D)) := by
      have hexp : Real.exp (-b) = Real.exp (-a) * Real.exp (-D) := by
        rw [← Real.exp_add, hD]
        ring_nf
      unfold remVar
      rw [hexp]
      ring
    have hw0 : 0 ≤ 1 - Real.exp (-D) := by
      have : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hw1 : 1 - Real.exp (-D) ≤ D := by
      have := Real.add_one_le_exp (-D)
      linarith
    have hw2 : |Real.exp (-D) - 1 - -D| ≤ (-D) ^ 2 :=
      Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg, abs_of_nonneg hD0]; exact hD1)
    refine ⟨hD0, hle, ?_, ?_, ?_⟩
    · rw [hv]
      exact mul_nonneg hβ0 hw0
    · rw [hv]
      exact (mul_le_of_le_one_left hw0 hβ1).trans hw1
    · have e3 : remVar γ a - remVar γ b - D * remVar γ a =
          -(γ * Real.exp (-a) * (Real.exp (-D) - 1 - -D)) := by
        rw [hv]
        unfold remVar
        ring
      rw [e3, abs_neg, abs_mul, abs_of_nonneg hβ0]
      rw [neg_sq] at hw2
      exact (mul_le_of_le_one_left (abs_nonneg _) hβ1).trans hw2
  · have hk' : n ≤ k := not_lt.1 hk
    have e : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime, Nat.min_eq_right hk', Nat.min_eq_right (hk'.trans (Nat.le_succ k))]
    have hsv : g.stepVarN γ k = 0 := by simp [GridNodes.stepVarN, hk]
    rw [e, hsv, sub_self]
    exact ⟨le_rfl, hmesh0, le_rfl, le_rfl, by simp⟩

/-- Lipschitz bound and quadratic Taylor remainder on a cap ball. -/
private theorem obsStep_taylor2 {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {Z u : ι → ℝ}
    {ρ K : ℝ} (h : Anderson2D.Grid.DerivCap F Z ρ K) (hu : ‖u‖ ≤ ρ) :
    |F (Z + u) - F Z| ≤ K * ‖u‖ ∧ |F (Z + u) - F Z - fderiv ℝ F Z u| ≤ K * ‖u‖ ^ 2 := by
  set S := Metric.closedBall Z ‖u‖ with hS
  have hsub : S ⊆ Metric.closedBall Z ρ := Metric.closedBall_subset_closedBall hu
  have hc : Convex ℝ S := convex_closedBall _ _
  have hZ : Z ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hZu : Z + u ∈ S := by simp [hS]
  have hcd : ∀ z ∈ S, ContDiffAt ℝ 3 F z := fun z hz => (h z (hsub hz)).1
  have hdf : ∀ z ∈ S, DifferentiableAt ℝ F z := fun z hz =>
    (hcd z hz).differentiableAt (by norm_num)
  have h1 : ∀ z ∈ S, ‖fderiv ℝ F z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one]
    exact (h z (hsub hz)).2 1 (by simp)
  have h2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (h z (hsub hz)).2 2 (by simp)
  have hd2 : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ F) z := fun z hz =>
    ((hcd z hz).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h1 Z hZ)
  have hnorm : ‖Z + u - Z‖ = ‖u‖ := by rw [add_sub_cancel_left]
  constructor
  · have := hc.norm_image_sub_le_of_norm_fderiv_le hdf h1 hZ hZu
    rwa [hnorm, Real.norm_eq_abs] at this
  · have hlip : ∀ z ∈ S, ‖fderiv ℝ F z - fderiv ℝ F Z‖ ≤ K * ‖u‖ := fun z hz => by
      refine (hc.norm_image_sub_le_of_norm_fderiv_le hd2 h2 hZ hz).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK0
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hz
    have := hc.norm_image_sub_le_of_norm_fderiv_le' hdf hlip hZ hZu
    rw [hnorm, add_sub_cancel_left, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    ring

/-- The Laplacian under a cap at the center. -/
private theorem obsStep_lap {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {Z : ι → ℝ} {ρ K : ℝ}
    (h : Anderson2D.Grid.DerivCap F Z ρ K) (hρ : 0 ≤ ρ) :
    |laplacianAt F Z| ≤ Fintype.card ι * K := by
  classical
  have h2 := (h Z (Metric.mem_closedBall_self hρ)).2 2 (by simp)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans h2
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : ι, |iteratedFDeriv ℝ 2 F Z (fun _ => Pi.single y 1)| ≤ K := by
    intro y
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hs : ‖(Pi.single y 1 : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
      by_cases hx : x = y
      · subst hx
        simp
      · simp [hx]
    have hp : ∏ _j : Fin 2, ‖(Pi.single y 1 : ι → ℝ)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hs
    exact (mul_le_mul h2 hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hK0).trans_eq
      (mul_one K)
  refine (Finset.sum_le_sum fun y _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  convert hterm y

/-- A linear form on `ℝ^ι` in coordinates. -/
private theorem obsStep_clm_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ)
    (u : ι → ℝ) : L u = ∑ y, L (Pi.single y 1) * u y := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (Pi.single y (u y) : ι → ℝ) = u y • Pi.single y 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, smul_eq_mul, mul_comm]

/-- The indicator of the box is measurable. -/
private theorem obsStep_box_meas {ι : Type*} [Fintype ι] (x : ℝ) :
    Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- The indicator of the box inside the box. -/
private theorem obsStep_box_one {ι : Type*} [Fintype ι] {x : ℝ} {w : ι → ℝ} (h : ∀ y, |w y| ≤ x) :
    boxInd x w = 1 := by
  unfold boxInd
  exact ite_eq_left h

/-- The indicator of the box outside the box. -/
private theorem obsStep_box_zero {ι : Type*} [Fintype ι] {x : ℝ} {w : ι → ℝ}
    (h : ¬ ∀ y, |w y| ≤ x) : boxInd x w = 0 := by
  unfold boxInd
  exact ite_eq_right h

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem obsStep_box_int {ι : Type*} [Fintype ι] (x : ℝ) (y : ι) :
    ∫ w, boxInd x w * w y ∂stdGauss ι = 0 := by
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have h := hneg.integral_comp hemb (fun w => boxInd x w * w y)
  have e : ∀ w : ι → ℝ, boxInd x (-w) = boxInd x w := fun w => by simp [boxInd]
  simp only [e, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith

/-- The determinant of a measurable matrix is measurable. -/
private theorem obsStep_det_meas {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℝ) (hM : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (M ω).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- `log det B` and `F/n²` are measurable along a family of states. -/
private theorem obsStep_meas_data {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] {m : ℕ}
    (d : α → RespData l) (U : α → Matrix (Site l) (Fin m) ℝ) (κ₀ lam : ℝ)
    (hm : Measurable fun q => (d q).m) (hβ : Measurable fun q => (d q).β)
    (hGe : ∀ a b, Measurable fun q => (d q).G a b) (hν : ∀ a, Measurable fun q => (d q).ν a)
    (hUe : ∀ a i, Measurable fun q => U q a i) :
    (Measurable fun q => frameLog κ₀ lam (U q) (d q)) ∧
      Measurable fun q => frameFn κ₀ lam (U q) (d q) := by
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => Complex.measurable_im.comp (hν a)
  have hreg : Measurable fun q => regOf κ₀ lam (d q) :=
    ((hm.mul hβ).pow_const lam).const_mul κ₀
  have hM : ∀ i j, Measurable fun q => frameB κ₀ lam (U q) (d q) i j := by
    intro i j
    have e : (fun q => frameB κ₀ lam (U q) (d q) i j) = fun q =>
        (∑ b, ∑ a, U q a i * ((d q).G a b).im * U q b j) +
          regOf κ₀ lam (d q) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      funext q
      simp only [frameB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [e]
    refine Measurable.add (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ =>
      ?_) (hreg.mul_const _)
    exact ((hUe a i).mul (Complex.measurable_im.comp (hGe a b))).mul (hUe b j)
  have hdet := obsStep_det_meas (fun q => frameB κ₀ lam (U q) (d q)) hM
  refine ⟨Real.measurable_log.comp hdet, ?_⟩
  have hinv : ∀ i j, Measurable fun q => (frameB κ₀ lam (U q) (d q))⁻¹ i j := by
    intro i j
    simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
    refine hdet.inv.mul (obsStep_det_meas _ fun a b => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hM a b
  have hX : ∀ x i, Measurable fun q => frameX (U q) (d q) x i := by
    intro x i
    have e : (fun q => frameX (U q) (d q) x i) = fun q =>
        ((Real.sqrt ((d q).β * (d q).y x) : ℝ) : ℂ) * ∑ b, (d q).G x b * (U q b i : ℂ) := by
      funext q
      rw [frameX, Matrix.mul_assoc, Rmat, Matrix.diagonal_mul, Matrix.mul_apply]
      rfl
    rw [e]
    exact (Complex.measurable_ofReal.comp ((hβ.mul (hy x)).sqrt)).mul
      (Finset.measurable_sum _ fun b _ => (hGe x b).mul (Complex.measurable_ofReal.comp (hUe b i)))
  have hu : ∀ x, Measurable fun q => frameu κ₀ lam (U q) (d q) x := by
    intro x
    simp_rw [frameu, Matrix.mul_apply, Matrix.transpose_apply, frameBi, Matrix.map_apply]
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun i _ =>
      (hX x i).mul (Complex.measurable_ofReal.comp (hinv i j))).mul (hX x j)
  have hmass : ∀ x, Measurable fun q => (d q).mass x := fun x =>
    (hβ.div hm).mul ((hy x).pow_const 2)
  have hF : Measurable fun q => frameF κ₀ lam (U q) (d q) :=
    Finset.measurable_sum _ fun x _ => ((hu x).norm.pow_const 2).div (hmass x)
  exact hF.div_const _

/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem obsStep_draw {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- One grid step of a functional read through a parameter measurable
at the start, with joint caps at every guard point. -/
private theorem obsStep_step (c a₀ a₂ C : ℝ) (hc : 0 < c) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (gp : GuardPar) (aH Ng D : ℝ) (j' : ℕ) (Θ : Type) [MeasurableSpace Θ]
      (θ : GridSpace (Site l) n Ωs → Θ) (F : Θ → ℝ → (Site l → ℝ) → ℝ)
      (Φ : GridSpace (Site l) n Ωs → RespData l → ℝ),
      RunHyps r gp aH Ng N0 AF D → Measurable[gridPast (r.k₀ + j')] θ →
      (∀ t, Measurable fun q : Θ × (Site l → ℝ) => F q.1 t q.2) →
      (∀ ω s Z, fOf (r.H0 ω) r.E r.γ (Φ ω) s Z = F (θ ω) s Z) →
      (∀ ω k, ∀ Z ∈ r.guard ω k, JointCap (fun p => F (θ ω) p.2 p.1) Z (gridTime r.g k)
        (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂)) →
      StepDecomp P r j' Ng Φ := by
  obtain ⟨AF0, HG⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨max AF0 0, fun AF hAF => ?_⟩
  obtain ⟨N0, HG⟩ := HG AF ((le_max_left _ _).trans hAF)
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  refine ⟨max N0 64, ?_⟩
  intro l _ n Ωs _ P _ r gp aH Ng D j' Θ _ θ F Φ hR hθ hF hΦ hcap
  have hR' := hR
  obtain ⟨hgp, hB, hz, hBM, hsz, hE, hT⟩ := hR
  obtain ⟨hγ, hγ1, hγV, hN, hlN, hmesh, hx1, hxt, hxN⟩ := hsz
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hV]
    ring
  have hNg64 : 64 ≤ Ng := (le_max_right _ _).trans hN
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  set K : ℝ := Ng ^ AF with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow hNg1 hAF0
  have hK0 : 0 ≤ K := by linarith
  have hexp : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → Ng ^ e₁ ≤ Ng ^ e₂ := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le hNg1 h
  have hmesh10 : r.g.MeshCond Ng (2 * AF + 10) := hmesh.trans (hexp _ _ (by linarith))
  have hmesh1 : r.g.mesh ≤ 1 :=
    hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hgrid := obsStep_grid r.g hγ hγ1 hmesh1
  have hstep := fun ω => HG l n r.g r.γ Ng r.x (r.guard ω) (F (θ ω)) hγ hγ1
    ((le_max_left _ _).trans hN) hlN hmesh10 hxN (hcap ω)
  set Δ : ℕ → ℝ := fun i => gridTime r.g (r.k₀ + i + 1) - gridTime r.g (r.k₀ + i) with hΔ
  set v : ℕ → ℝ := fun i => r.g.stepVarN r.γ (r.k₀ + i) with hv
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => (hgrid (r.k₀ + i)).2.1
  have hΔm : ∀ i, Δ i ≤ Ng ^ (-(2 * AF + 36)) := fun i => (hgrid (r.k₀ + i)).2.2.1.trans hmesh
  have hΔ1 : ∀ i, Δ i ≤ 1 := fun i => (hgrid (r.k₀ + i)).2.2.1.trans hmesh1
  have hv0 : ∀ i, 0 ≤ v i := fun i => (hgrid (r.k₀ + i)).2.2.2.1
  have hvΔ : ∀ i, v i ≤ Δ i := fun i => (hgrid (r.k₀ + i)).2.2.2.2.1
  set A : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | (r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)} with hA
  have had := fun i => run_adapted gp aH D l n Ωs r Ng (max N0 64) AF (fun _ => 0) i hR'
    measurable_const
  set u : ℕ → (Site l → ℝ) → (Site l → ℝ) := fun i w =>
    (boxInd r.x w * Real.sqrt (v i)) • w with hu
  have hum : ∀ i, Measurable (u i) := fun i =>
    ((obsStep_box_meas r.x).mul measurable_const).smul measurable_id
  have hx0 : 0 ≤ r.x := by linarith
  have hun : ∀ i w, ‖u i w‖ ≤ Real.sqrt (v i) * r.x := by
    intro i w
    by_cases h : ∀ y, |w y| ≤ r.x
    · have e : u i w = Real.sqrt (v i) • w := by simp only [hu, obsStep_box_one h, one_mul]
      rw [e, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (pi_norm_le_iff_of_nonneg hx0).2 fun y => by simpa using h y
    · have e : u i w = 0 := by simp only [hu, obsStep_box_zero h, zero_mul, zero_smul]
      rw [e, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) hx0
  -- the next state
  have hnext : ∀ ω i, ω ∈ A i →
      (r.st ω (i + 1)).2 = (r.st ω i).2 + u i (drawAt ω (r.k₀ + i)) := by
    intro ω i hω
    change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (i + 1)).2 =
      (r.st ω i).2 + u i (drawAt ω (r.k₀ + i))
    rw [frozenSeq]
    dsimp only
    split_ifs with h
    · simp only [hu, obsStep_box_one h.2.2, one_mul]
      rfl
    · have h0 : boxInd r.x (drawAt ω (r.k₀ + i)) = 0 :=
        obsStep_box_zero fun h' => h ⟨hω.1, hω.2, h'⟩
      simp only [hu, h0, zero_mul, zero_smul, add_zero]
      rfl
  -- the gradient at the earlier time
  set Dg : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun i ω y =>
    (A i).indicator (fun ω => fderiv ℝ (F (θ ω) (gridTime r.g (r.k₀ + i))) (r.st ω i).2
      (Pi.single y 1)) ω with hDg
  have hθm : ∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i)] θ := fun i hi =>
    hθ.mono (gridPast_mono (by omega)) le_rfl
  have hDm : ∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i)] (Dg i) := by
    intro i hi
    have hθi := hθm i hi
    obtain ⟨hZ, hAm, -, -⟩ := had i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    refine Measurable.of_eval fun y => ?_
    set h : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1) with hh
    set t := gridTime r.g (r.k₀ + i)
    set Q : ℕ → GridSpace (Site l) n Ωs → ℝ := fun N => (A i).indicator fun ω =>
      (h N)⁻¹ • (F (θ ω) t ((r.st ω i).2 + h N • Pi.single y 1) - F (θ ω) t (r.st ω i).2) with hQ
    have hQm : ∀ N, Measurable (Q N) := fun N => by
      refine Measurable.indicator ?_ hAm
      have h1 : Measurable fun ω => F (θ ω) t ((r.st ω i).2 + h N • Pi.single y 1) :=
        (hF t).comp (hθi.prodMk (hZ.add_const _))
      have h2 : Measurable fun ω => F (θ ω) t (r.st ω i).2 := (hF t).comp (hθi.prodMk hZ)
      exact (h1.sub h2).const_mul _
    refine measurable_of_tendsto_metrizable hQm (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ A i
    · have hd : DifferentiableAt ℝ (F (θ ω) t) (r.st ω i).2 :=
        (((hstep ω _ _ hω.2).2.2.2.2 _ (Metric.mem_closedBall_self le_rfl)).1).differentiableAt
          (by norm_num)
      have hline : HasDerivAt (fun τ : ℝ => (r.st ω i).2 + τ • Pi.single y (1 : ℝ))
          (Pi.single y 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y (1 : ℝ))).const_add
          (r.st ω i).2
      have hF0 : HasFDerivAt (F (θ ω) t) (fderiv ℝ (F (θ ω) t) (r.st ω i).2)
          ((r.st ω i).2 + (0 : ℝ) • Pi.single y (1 : ℝ)) := by
        rw [zero_smul, add_zero]
        exact hd.hasFDerivAt
      have hl := (hF0.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero
      simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hl
      have hh0 : Tendsto h atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun N => ?_⟩
        simp only [hh, Set.mem_compl_iff, Set.mem_singleton_iff]
        positivity
      have := hl.comp hh0
      simp only [hQ, hDg, Set.indicator_of_mem hω]
      exact this
    · simp only [hQ, hDg, Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  -- the increment as a function of the past and the draw
  set Y : ℕ → GridSpace (Site l) n Ωs → Θ × (Site l → ℝ) × (Site l → ℝ) × ℝ := fun i ω =>
    (θ ω, (r.st ω i).2, Dg i ω, (A i).indicator (fun _ => 1) ω) with hY
  set f : ℕ → Θ × (Site l → ℝ) × (Site l → ℝ) × ℝ → (Site l → ℝ) → ℝ := fun i y w =>
    y.2.2.2 * (F y.1 (gridTime r.g (r.k₀ + i + 1)) (y.2.1 + u i w) -
      ∫ w', F y.1 (gridTime r.g (r.k₀ + i + 1)) (y.2.1 + u i w') ∂stdGauss (Site l) -
      boxInd r.x w * Real.sqrt (v i) * ∑ z, y.2.2.1 z * w z) with hf
  set dd : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
    if j' ≤ i then f i (Y i ω) (drawAt ω (r.k₀ + i)) else 0 with hdd
  have hfm : ∀ i, Measurable (Function.uncurry (f i)) := by
    intro i
    have hFu : Measurable fun q : (Θ × (Site l → ℝ) × (Site l → ℝ) × ℝ) × (Site l → ℝ) =>
        F q.1.1 (gridTime r.g (r.k₀ + i + 1)) (q.1.2.1 + u i q.2) :=
      (hF _).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).add
          ((hum i).comp measurable_snd)))
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have hI : Measurable fun y : Θ × (Site l → ℝ) × (Site l → ℝ) × ℝ =>
        ∫ w', F y.1 (gridTime r.g (r.k₀ + i + 1)) (y.2.1 + u i w') ∂stdGauss (Site l) :=
      (hFu.stronglyMeasurable.integral_prod_right' (ν := stdGauss (Site l))).measurable
    have hS : Measurable fun q : (Θ × (Site l → ℝ) × (Site l → ℝ) × ℝ) × (Site l → ℝ) =>
        ∑ z, q.1.2.2.1 z * q.2 z :=
      Finset.measurable_sum _ fun z _ => ((measurable_pi_apply z).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul
          ((measurable_pi_apply z).comp measurable_snd)
    have h4 : Measurable fun q : (Θ × (Site l → ℝ) × (Site l → ℝ) × ℝ) × (Site l → ℝ) =>
        q.1.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    exact h4.mul ((hFu.sub (hI.comp measurable_fst)).sub
      ((((obsStep_box_meas r.x).comp measurable_snd).mul measurable_const).mul hS))
  have hYm : ∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i)] (Y i) := by
    intro i hi
    have hθi := hθm i hi
    have hDi := hDm i hi
    obtain ⟨hZ, hAm, -, -⟩ := had i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    exact hθi.prodMk (hZ.prodMk (hDi.prodMk (measurable_const.indicator hAm)))
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  -- the remainder and its two bounds
  have hrem : ∀ ω i, ω ∈ A i → ∀ (Z : Site l → ℝ), Z = (r.st ω i).2 →
      Integrable (fun w => F (θ ω) (gridTime r.g (r.k₀ + i + 1)) (Z + u i w))
        (stdGauss (Site l)) ∧
      ∃ R : (Site l → ℝ) → ℝ,
        (∀ w, R w = F (θ ω) (gridTime r.g (r.k₀ + i + 1)) (Z + u i w) -
          F (θ ω) (gridTime r.g (r.k₀ + i)) Z -
          Δ i * genAt (r.H0 ω) r.E r.γ (Φ ω) Z (gridTime r.g (r.k₀ + i)) -
          boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z) ∧
        (∀ w, |R w| ≤ 4 * K * Ng * Δ i) ∧ Integrable R (stdGauss (Site l)) ∧
        ∫ w, R w ∂stdGauss (Site l) =
          (∫ w, F (θ ω) (gridTime r.g (r.k₀ + i + 1)) (Z + u i w) ∂stdGauss (Site l)) -
            F (θ ω) (gridTime r.g (r.k₀ + i)) Z -
            Δ i * genAt (r.H0 ω) r.E r.γ (Φ ω) Z (gridTime r.g (r.k₀ + i)) ∧
        |∫ w, R w ∂stdGauss (Site l)| ≤
          K * (taylorErr (Fintype.card (Site l)) (v i) r.x + 2 * V * Δ i ^ 2) := by
    intro ω i hω Z hZ
    have hZg : Z ∈ r.guard ω (r.k₀ + i) := hZ ▸ hω.2
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep ω _ Z hZg
    set t := gridTime r.g (r.k₀ + i) with ht
    set t' := gridTime r.g (r.k₀ + i + 1) with ht'
    set G := F (θ ω) t with hG
    set G' := F (θ ω) t' with hG'
    have hΔt : t' - t = Δ i := rfl
    rw [hΔt] at h2 h3 h4
    have hGm : Measurable fun w => G' (Z + u i w) :=
      (hF t').comp (measurable_const.prodMk (measurable_const.add (hum i)))
    have hlip : ∀ w, |G' (Z + u i w) - G' Z| ≤ K * (Real.sqrt (v i) * r.x) := fun w =>
      (obsStep_taylor2 h1 (hun i w)).1.trans (mul_le_mul_of_nonneg_left (hun i w) hK0)
    have hGi : Integrable (fun w => G' (Z + u i w)) (stdGauss (Site l)) := by
      refine Integrable.of_bound hGm.aestronglyMeasurable
        (|G' Z| + K * (Real.sqrt (v i) * r.x)) (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (G' (Z + u i w)) (G' Z)
      linarith [hlip w]
    refine ⟨hGi, ?_⟩
    set gen := genAt (r.H0 ω) r.E r.γ (Φ ω) Z t with hgen
    set β := remVar r.γ t with hβ
    have hgene : gen = deriv (fun s => F (θ ω) s Z) t + β / 2 * laplacianAt G Z := by
      have e1 : (fun s => fOf (r.H0 ω) r.E r.γ (Φ ω) s Z) = fun s => F (θ ω) s Z :=
        funext fun s => hΦ ω s Z
      have e2 : fOf (r.H0 ω) r.E r.γ (Φ ω) t = G := funext fun z => hΦ ω t z
      rw [hgen, genAt, e1, e2]
    have ht0 : 0 ≤ t := (hgrid (r.k₀ + i)).1
    have hβ0 : 0 ≤ β := mul_nonneg hγ.le (Real.exp_pos _).le
    have hβ1 : β ≤ 1 :=
      obsStep_le_one hγ1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    have hL : |laplacianAt G Z| ≤ V * K := hcard ▸ obsStep_lap h5 le_rfl
    have hρ : 0 ≤ Real.sqrt (v i) * r.x := mul_nonneg (Real.sqrt_nonneg _) hx0
    have hDz : ∀ z, Dg i ω z = fderiv ℝ G Z (Pi.single z 1) := fun z => by
      simp only [hDg, Set.indicator_of_mem hω, ← hZ, ← ht, ← hG]
    have hvx : v i * r.x ^ 2 ≤ Δ i * Ng :=
      mul_le_mul (hvΔ i) hxN (sq_nonneg _) (hΔ0 i)
    have hsx2 : (Real.sqrt (v i) * r.x) ^ 2 = v i * r.x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hv0 i)]
    have hsx : Real.sqrt (v i) * r.x ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg hρ two_ne_zero).1 ?_
      rw [hsx2]
      have h6 : v i * r.x ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Ng :=
        mul_le_mul ((hvΔ i).trans (hΔm i)) hxN (sq_nonneg _) (by positivity)
      refine h6.trans ?_
      have h7 : Ng ^ (-(2 * AF + 36)) * Ng = Ng ^ (-(2 * AF + 35)) := by
        nth_rewrite 2 [← Real.rpow_one Ng]
        rw [← Real.rpow_add hNg0]
        ring_nf
      rw [h7]
      exact Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)
    have hΔsq : Δ i ^ 2 ≤ Δ i := by
      rw [sq]
      exact mul_le_of_le_one_left (hΔ0 i) (hΔ1 i)
    set R : (Site l → ℝ) → ℝ := fun w => G' (Z + u i w) - G Z - Δ i * gen -
      boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z with hRdef
    have hlin : ∀ w, boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z =
        ∑ z, fderiv ℝ G Z (Pi.single z 1) * u i w z := by
      intro w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hDz]
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      ring
    have hRb : ∀ w, |R w| ≤ 4 * K * Ng * Δ i := by
      intro w
      have hT := (obsStep_taylor2 h1 (hun i w)).2
      have hun' := hun i w
      have e : R w = (G' (Z + u i w) - G' Z - fderiv ℝ G' Z (u i w)) +
          (G' Z - G Z - Δ i * deriv (fun s => F (θ ω) s Z) t) +
          (∑ z, (fderiv ℝ G' Z (Pi.single z 1) - fderiv ℝ G Z (Pi.single z 1)) * u i w z) +
          -(Δ i * (β / 2) * laplacianAt G Z) := by
        have e1 : ∑ z, (fderiv ℝ G' Z (Pi.single z 1) - fderiv ℝ G Z (Pi.single z 1)) * u i w z =
            fderiv ℝ G' Z (u i w) - ∑ z, fderiv ℝ G Z (Pi.single z 1) * u i w z := by
          rw [obsStep_clm_sum (fderiv ℝ G' Z) (u i w), ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [e1, hRdef]
        dsimp only
        rw [hlin, hgene]
        ring
      have b1 : |G' (Z + u i w) - G' Z - fderiv ℝ G' Z (u i w)| ≤ K * (Δ i * Ng) := by
        refine hT.trans (mul_le_mul_of_nonneg_left ?_ hK0)
        exact (pow_le_pow_left₀ (norm_nonneg _) hun' 2).trans (hsx2 ▸ hvx)
      have b2 : |G' Z - G Z - Δ i * deriv (fun s => F (θ ω) s Z) t| ≤ K * Δ i :=
        h2.trans (mul_le_mul_of_nonneg_left hΔsq hK0)
      have b3 : |∑ z, (fderiv ℝ G' Z (Pi.single z 1) - fderiv ℝ G Z (Pi.single z 1)) *
          u i w z| ≤ Ng * (K * Δ i) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ z, |(fderiv ℝ G' Z (Pi.single z 1) - fderiv ℝ G Z (Pi.single z 1)) *
            u i w z| ≤ K * Δ i := by
          intro z
          rw [abs_mul]
          have hz1 : |u i w z| ≤ 1 := by
            have := norm_le_pi_norm (u i w) z
            rw [Real.norm_eq_abs] at this
            exact this.trans (hun'.trans hsx)
          exact (mul_le_mul (h4 z) hz1 (abs_nonneg _) (mul_nonneg hK0 (hΔ0 i))).trans_eq
            (mul_one _)
        refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        exact mul_le_mul_of_nonneg_right hlN (mul_nonneg hK0 (hΔ0 i))
      have b4 : |-(Δ i * (β / 2) * laplacianAt G Z)| ≤ Ng * (K * Δ i) := by
        rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (hΔ0 i) (by linarith))]
        have h6 : Δ i * (β / 2) ≤ Δ i := mul_le_of_le_one_right (hΔ0 i) (by linarith)
        refine (mul_le_mul h6 hL (abs_nonneg _) (hΔ0 i)).trans ?_
        calc Δ i * (V * K) = V * (K * Δ i) := by ring
          _ ≤ Ng * (K * Δ i) := mul_le_mul_of_nonneg_right hlN (mul_nonneg hK0 (hΔ0 i))
      have b5 : K * Δ i ≤ Ng * (K * Δ i) :=
        le_mul_of_one_le_left (mul_nonneg hK0 (hΔ0 i)) hNg1
      have e5 : K * (Δ i * Ng) = Ng * (K * Δ i) := by ring
      have e6 : 4 * K * Ng * Δ i = 4 * (Ng * (K * Δ i)) := by ring
      rw [e, e6]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add_left (abs_add_le _ _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
      linarith
    have hboxm : Measurable fun w : Site l → ℝ =>
        boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z :=
      ((obsStep_box_meas r.x).mul measurable_const).mul
        (Finset.measurable_sum _ fun z _ => measurable_const.mul (measurable_pi_apply z))
    have hRm : Measurable R := (hGm.sub measurable_const |>.sub measurable_const).sub hboxm
    have hRi : Integrable R (stdGauss (Site l)) :=
      Integrable.of_bound hRm.aestronglyMeasurable (4 * K * Ng * Δ i)
        (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hRb w)
    have hzi : ∀ z, Integrable (fun w => boxInd r.x w * w z) (stdGauss (Site l)) := by
      intro z
      refine Integrable.of_bound ((obsStep_box_meas r.x).mul
        (measurable_pi_apply z)).aestronglyMeasurable r.x (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      by_cases h : ∀ y, |w y| ≤ r.x
      · rw [obsStep_box_one h, one_mul]
        exact h z
      · rw [obsStep_box_zero h, zero_mul, abs_zero]
        exact hx0
    have hlinI : (fun w => boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z) =
        fun w => ∑ z, Real.sqrt (v i) * Dg i ω z * (boxInd r.x w * w z) := by
      funext w
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hbi : Integrable (fun w => boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z)
        (stdGauss (Site l)) := by
      rw [hlinI]
      exact integrable_finsetSum _ fun z _ => (hzi z).const_mul _
    have hb0 : ∫ w, boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z
        ∂stdGauss (Site l) = 0 := by
      rw [hlinI, integral_finsetSum _ fun z _ => (hzi z).const_mul _]
      exact Finset.sum_eq_zero fun z _ => by
        rw [integral_const_mul, obsStep_box_int, mul_zero]
    have hRint : ∫ w, R w ∂stdGauss (Site l) =
        (∫ w, G' (Z + u i w) ∂stdGauss (Site l)) - G Z - Δ i * gen := by
      have e : R = fun w => (G' (Z + u i w) - (G Z + Δ i * gen)) -
          boxInd r.x w * Real.sqrt (v i) * ∑ z, Dg i ω z * w z := by
        funext w
        rw [hRdef]
        ring
      have hc : Integrable (fun _ : Site l → ℝ => G Z + Δ i * gen) (stdGauss (Site l)) :=
        integrable_const _
      have hsub : Integrable (fun w => G' (Z + u i w) - (G Z + Δ i * gen)) (stdGauss (Site l)) :=
        hGi.sub hc
      rw [e, integral_sub hsub hbi, hb0, sub_zero, integral_sub hGi hc, integral_const,
        probReal_univ, one_smul, sub_add_eq_sub_sub]
    refine ⟨R, fun w => rfl, hRb, hRi, hRint, ?_⟩
    have hopen : IsOpen {z : Site l → ℝ | ContDiffAt ℝ 3 G' z} :=
      isOpen_iff_mem_nhds.2 fun z hz => hz.eventually (by decide)
    have hcd : ContDiffOn ℝ 3 G' {z : Site l → ℝ | ContDiffAt ℝ 3 G' z} := fun z hz =>
      hz.contDiffWithinAt
    have hgs := gaussStep_taylor hopen hcd Z (hv0 i) hx1 (fun z hz => (h1 z hz).1)
      (K := K) (fun z hz j hj => (h1 z hz).2 j hj)
    have hite : ∀ (w : Site l → ℝ) [Decidable (w ∈ gaussFreezeSet r.x)],
        (if w ∈ gaussFreezeSet r.x then G' (Z + Real.sqrt (v i) • w) else G' Z) =
          G' (Z + u i w) := by
      intro w _
      by_cases h : ∀ y, |w y| ≤ r.x
      · rw [ite_eq_left (show w ∈ gaussFreezeSet r.x from h)]
        simp only [hu, obsStep_box_one h, one_mul]
      · rw [ite_eq_right (show w ∉ gaussFreezeSet r.x from h)]
        simp only [hu, obsStep_box_zero h, zero_mul, zero_smul, add_zero]
    simp only [hite] at hgs
    have hvβ : |v i - Δ i * β| ≤ Δ i ^ 2 := (hgrid (r.k₀ + i)).2.2.2.2.2
    set I := ∫ w, G' (Z + u i w) ∂stdGauss (Site l)
    have e : I - G Z - Δ i * gen = (I - G' Z - v i / 2 * laplacianAt G' Z) +
        (G' Z - G Z - Δ i * deriv (fun s => F (θ ω) s Z) t) +
        v i / 2 * (laplacianAt G' Z - laplacianAt G Z) +
        (v i - Δ i * β) / 2 * laplacianAt G Z := by
      rw [hgene]
      ring
    rw [hRint, e]
    have b3 : |v i / 2 * (laplacianAt G' Z - laplacianAt G Z)| ≤ K * Δ i ^ 2 / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hv0 i] : (0 : ℝ) ≤ v i / 2)]
      have h6 : v i / 2 ≤ Δ i / 2 := by linarith [hvΔ i]
      refine (mul_le_mul h6 h3 (abs_nonneg _) (by linarith [hΔ0 i])).trans_eq ?_
      ring
    have b4 : |(v i - Δ i * β) / 2 * laplacianAt G Z| ≤ Δ i ^ 2 / 2 * (V * K) := by
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul (div_le_div_of_nonneg_right hvβ two_pos.le) hL (abs_nonneg _)
        (by positivity)
    have hsum : K * Δ i ^ 2 + K * Δ i ^ 2 / 2 + Δ i ^ 2 / 2 * (V * K) ≤
        K * (2 * V * Δ i ^ 2) := by
      have h6 : 0 ≤ K * Δ i ^ 2 * (V - 1) :=
        mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) (by linarith)
      linarith
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
    linarith
  -- the value of the increment
  have hfval : ∀ ω i, j' ≤ i → ∀ w, |f i (Y i ω) w| ≤ 8 * K * Ng * Δ i := by
    intro ω i hi w
    by_cases hω : ω ∈ A i
    · obtain ⟨hGi, R, hR1, hR2, hR3, hR4, -⟩ := hrem ω i hω _ rfl
      have e : f i (Y i ω) w = R w - ∫ w', R w' ∂stdGauss (Site l) := by
        rw [hR4, hR1]
        simp only [hf, hY, Set.indicator_of_mem hω]
        ring
      have h1 : |∫ w', R w' ∂stdGauss (Site l)| ≤ 4 * K * Ng * Δ i := by
        have := norm_integral_le_of_norm_le_const (μ := stdGauss (Site l)) (f := R)
          (C := 4 * K * Ng * Δ i)
          (Eventually.of_forall fun w' => by rw [Real.norm_eq_abs]; exact hR2 w')
        rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith [hR2 w]
    · have e : f i (Y i ω) w = 0 := by
        simp only [hf, hY, Set.indicator_of_notMem hω, zero_mul]
      rw [e, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hNg0.le) (hΔ0 i)
  have hddc0 : ∀ i, 0 ≤ 8 * K * Ng * Δ i := fun i =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hNg0.le) (hΔ0 i)
  have hddb : ∀ i ω, |dd i ω| ≤ 8 * K * Ng * Δ i := by
    intro i ω
    simp only [hdd]
    split_ifs with hi
    · exact hfval ω i hi _
    · rw [abs_zero]
      exact hddc0 i
  have hddm : ∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i + 1)] (dd i) := by
    intro i hi
    have hYi := (hYm i hi).mono (gridPast_mono (Nat.le_succ _)) le_rfl
    have hw := obsStep_draw (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + i)
    have e : dd i = fun ω => Function.uncurry (f i) (Y i ω, drawAt ω (r.k₀ + i)) := by
      funext ω
      simp only [hdd, ite_eq_left hi, Function.uncurry]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i + 1)
    rw [e]
    exact (hfm i).comp (hYi.prodMk hw)
  have hΔsum : ∑ i ∈ Finset.range n, Δ i ≤ Ng := by
    have h1 : ∑ i ∈ Finset.range n, Δ i =
        gridTime r.g (r.k₀ + n) - gridTime r.g (r.k₀ + 0) :=
      Finset.sum_range_sub (fun i => gridTime r.g (r.k₀ + i)) n
    have h2 : gridTime r.g (r.k₀ + n) = gridTime r.g n := by
      simp only [gridTime, Nat.min_self, Nat.min_eq_right (Nat.le_add_left n r.k₀)]
    have h3 : pVol l ≤ V := by
      have := Real.log_le_sub_one_of_pos hV0
      change 1 + Real.log V ≤ V
      linarith
    have h4 := (hgrid (r.k₀ + 0)).1
    rw [h1, h2]
    linarith
  have hΔsq : ∑ i ∈ Finset.range n, Δ i ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Ng := by
    have h1 : ∀ i ∈ Finset.range n, Δ i ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Δ i := fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hΔm i) (hΔ0 i)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hΔsum (by positivity)
  have hpow : ∀ (e : ℝ) (k : ℕ), Ng ^ e * Ng ^ k = Ng ^ (e + k) := fun e k => by
    rw [← Real.rpow_natCast, ← Real.rpow_add hNg0]
  have hKm : K * Ng ^ (-(2 * AF + 36)) = Ng ^ (-AF - 36) := by
    rw [hK, ← Real.rpow_add hNg0]
    ring_nf
  have her0 : ∀ i, 0 ≤ K * (taylorErr (Fintype.card (Site l)) (v i) r.x + 2 * V * Δ i ^ 2) := by
    intro i
    have h1 : 0 ≤ taylorErr (Fintype.card (Site l)) (v i) r.x := by
      unfold taylorErr gaussTail
      have := hv0 i
      positivity
    exact mul_nonneg hK0 (add_nonneg h1 (mul_nonneg (by linarith) (sq_nonneg _)))
  refine ⟨dd, fun i => 8 * K * Ng * Δ i,
    fun i => K * (taylorErr (Fintype.card (Site l)) (v i) r.x + 2 * V * Δ i ^ 2),
    hddm, ?_, hddb, ?_, her0, ?_, ?_⟩
  · intro i hi
    by_cases hk : r.k₀ + i < n
    · have e : dd i = fun ω => f i (Y i ω) (ω.2.1 ⟨r.k₀ + i, hk⟩) := by
        funext ω
        simp only [hdd, ite_eq_left hi, drawAt, dite_eq_left hk]
      have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
        unfold gridMeasure
        infer_instance
      have hint : Integrable (fun ω => f i (Y i ω) (ω.2.1 ⟨r.k₀ + i, hk⟩)) (gridMeasure P) := by
        rw [← e]
        refine Integrable.of_bound ((hddm i hi).mono (gridPast_le _) le_rfl).aestronglyMeasurable
          (8 * K * Ng * Δ i) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs]
        exact hddb i ω
      have h := grid_freeze P ⟨r.k₀ + i, hk⟩ (Y i) (hYm i hi) (f i) (hfm i) hint
      rw [e]
      refine h.trans (Eventually.of_forall fun ω => ?_)
      change ∫ w, f i (Y i ω) w ∂stdGauss (Site l) = 0
      by_cases hω : ω ∈ A i
      · obtain ⟨hGi, R, hR1, hR2, hR3, hR4, -⟩ := hrem ω i hω _ rfl
        have e2 : (fun w => f i (Y i ω) w) = fun w => R w - ∫ w', R w' ∂stdGauss (Site l) := by
          funext w
          rw [hR4, hR1]
          simp only [hf, hY, Set.indicator_of_mem hω]
          ring
        rw [e2, integral_sub hR3 (integrable_const _), integral_const, probReal_univ, one_smul,
          sub_self]
      · have e2 : (fun w => f i (Y i ω) w) = fun _ => 0 := by
          funext w
          simp only [hf, hY, Set.indicator_of_notMem hω, zero_mul]
        rw [e2, integral_zero]
    · have e : dd i = 0 := by
        funext ω
        have hv00 : v i = 0 := by simp [hv, GridNodes.stepVarN, hk]
        have hu0 : ∀ w, u i w = 0 := fun w => by simp [hu, hv00]
        simp only [hdd, ite_eq_left hi, hf, hu0, hv00, Real.sqrt_zero, mul_zero, zero_mul,
          add_zero, integral_const, probReal_univ, one_smul, sub_self, Pi.zero_apply]
      rw [e, condExp_zero]
  · have h1 : ∑ i ∈ Finset.range n, (8 * K * Ng * Δ i) ^ 2 =
        64 * K ^ 2 * Ng ^ 2 * ∑ i ∈ Finset.range n, Δ i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have h2 : 64 * K ^ 2 * Ng ^ 2 * ∑ i ∈ Finset.range n, Δ i ^ 2 ≤
        64 * K ^ 2 * Ng ^ 2 * (Ng ^ (-(2 * AF + 36)) * Ng) :=
      mul_le_mul_of_nonneg_left hΔsq (by positivity)
    have h3 : 64 * K ^ 2 * Ng ^ 2 * (Ng ^ (-(2 * AF + 36)) * Ng) = 64 * Ng ^ (-33 : ℝ) := by
      have h4 : K ^ 2 * Ng ^ (-(2 * AF + 36)) = Ng ^ (-36 : ℝ) := by
        rw [hK, ← Real.rpow_natCast, ← Real.rpow_mul hNg0.le, ← Real.rpow_add hNg0]
        congr 1
        push_cast
        ring
      have h5 : Ng ^ (-36 : ℝ) * Ng ^ 3 = Ng ^ (-33 : ℝ) := by
        rw [hpow]
        norm_num
      rw [← h5, ← h4]
      ring
    have h4 : 64 * Ng ^ (-33 : ℝ) ≤ Ng ^ (-7 : ℝ) := by
      have h5 : (64 : ℝ) ≤ Ng ^ 26 := hNg64.trans (le_self_pow₀ hNg1 (by norm_num))
      have h6 : Ng ^ (-33 : ℝ) * Ng ^ 26 = Ng ^ (-7 : ℝ) := by
        rw [hpow]
        norm_num
      rw [← h6, mul_comm (Ng ^ (-33 : ℝ))]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    exact h2.trans (h3.trans_le h4)
  · have h5 : (0 : ℝ) < Ng ^ (-5 : ℝ) := by positivity
    have hA1 : ∑ i ∈ Finset.range n, K * (2 * V * Δ i ^ 2) ≤ 2 * Ng ^ (-5 : ℝ) := by
      have h1 : ∑ i ∈ Finset.range n, K * (2 * V * Δ i ^ 2) =
          K * (2 * V) * ∑ i ∈ Finset.range n, Δ i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : K * (2 * V) * ∑ i ∈ Finset.range n, Δ i ^ 2 ≤
          K * (2 * Ng) * (Ng ^ (-(2 * AF + 36)) * Ng) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK0) hΔsq
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h3 : K * (2 * Ng) * (Ng ^ (-(2 * AF + 36)) * Ng) = 2 * Ng ^ (-AF - 34) := by
        have h4 : Ng ^ (-AF - 36) * Ng ^ 2 = Ng ^ (-AF - 34) := by
          rw [hpow]
          congr 1
          push_cast
          ring
        rw [← h4, ← hKm]
        ring
      rw [h1]
      exact h2.trans (h3.trans_le (mul_le_mul_of_nonneg_left (hexp _ _ (by linarith)) two_pos.le))
    have hA2 : ∑ i ∈ Finset.range n, K * taylorErr (Fintype.card (Site l)) (v i) r.x ≤
        (1 / 2 + 3) * Ng ^ (-5 : ℝ) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have h0 : Finset.range n = ∅ := by rw [hn]; rfl
        rw [h0, Finset.sum_empty]
        positivity
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      set E2 : ℝ := Ng ^ (-(AF + 6)) / (2 * n * V) with hE2
      have htail : Real.exp (-r.x ^ 2 / 2) ≤ E2 := by
        set D' := max (D + 2) (AF + 4) with hD'
        have hD4 : AF + 4 ≤ D' := le_max_right _ _
        have hlog0 : 0 ≤ Real.log Ng := Real.log_nonneg hNg1
        have h2n : (1 : ℝ) ≤ 2 * n * V := by
          have := one_le_mul_of_one_le_of_one_le hnR hV1
          nlinarith
        have hlog1 : 0 ≤ Real.log (2 * n * V) := Real.log_nonneg h2n
        set arg := 2 * Real.log (2 * n * V) + 2 * (D' + 2) * Real.log Ng with harg
        have harg0 : 2 * Real.log (2 * n * V) + 2 * (AF + 6) * Real.log Ng ≤ arg := by
          have : (AF + 6) * Real.log Ng ≤ (D' + 2) * Real.log Ng :=
            mul_le_mul_of_nonneg_right (by linarith) hlog0
          linarith
        have harg1 : 0 ≤ arg := le_trans (by
          have : 0 ≤ (AF + 6) * Real.log Ng := mul_nonneg (by linarith) hlog0
          linarith) harg0
        have hsq : arg ≤ r.x ^ 2 := by
          have h1 : truncCap (Fintype.card (Site l)) n Ng D' = Real.sqrt arg := by
            rw [truncCap, harg, hcard]
          rw [h1] at hxt
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hxt 2
          rwa [Real.sq_sqrt harg1] at this
        have h3 : -r.x ^ 2 / 2 ≤ -(Real.log (2 * n * V)) + Real.log Ng * (-(AF + 6)) := by
          linarith
        refine (Real.exp_le_exp.2 h3).trans_eq ?_
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), ← Real.rpow_def_of_pos hNg0,
          hE2, div_eq_inv_mul]
      have hsm : Real.sqrt r.g.mesh ≤ Ng ^ (-(AF + 18)) := by
        refine (Real.sqrt_le_sqrt hmesh).trans_eq ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNg0.le]
        ring_nf
      have hV32 : V ^ (3 / 2 : ℝ) ≤ Ng ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hV0.le hlN (by norm_num)
      have hxNg : r.x ≤ Ng := (le_self_pow₀ hx1 two_ne_zero).trans hxN
      have hterm : ∀ i ∈ Finset.range n, K * taylorErr (Fintype.card (Site l)) (v i) r.x ≤
          Ng ^ (-(33 / 2 : ℝ)) / 2 * Δ i + 3 * Ng ^ (-5 : ℝ) / n := by
        intro i _
        have hvm : v i ≤ r.g.mesh := (hvΔ i).trans (hgrid (r.k₀ + i)).2.2.1
        have hv32 : v i ^ (3 / 2 : ℝ) ≤ Ng ^ (-(AF + 18)) * Δ i := by
          have h1 : v i ^ (3 / 2 : ℝ) = Real.sqrt (v i) * v i := by
            rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
              Real.rpow_add' (hv0 i) (by norm_num), Real.rpow_one]
          rw [h1]
          exact mul_le_mul ((Real.sqrt_le_sqrt hvm).trans hsm) (hvΔ i) (hv0 i) (by positivity)
        have hv1 : v i ≤ 1 := (hvΔ i).trans (hΔ1 i)
        have hfac : Real.sqrt (v i) / r.x + v i / 2 ≤ 2 := by
          have h1 : Real.sqrt (v i) ≤ 1 := Real.sqrt_le_one.2 hv1
          have h2 : Real.sqrt (v i) / r.x ≤ 1 := (div_le_one (by linarith)).2 (h1.trans hx1)
          linarith
        have hgt : gaussTail (Fintype.card (Site l)) r.x ≤ V * (3 * Ng) * E2 := by
          unfold gaussTail
          rw [hcard]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hV0.le) htail
            (Real.exp_pos _).le (by positivity)
        have hgt0 : 0 ≤ gaussTail (Fintype.card (Site l)) r.x := by
          unfold gaussTail
          positivity
        unfold taylorErr
        rw [mul_add, hcard] at *
        refine add_le_add ?_ ?_
        · have h1 : V ^ (3 / 2 : ℝ) * v i ^ (3 / 2 : ℝ) ≤
              Ng ^ (3 / 2 : ℝ) * (Ng ^ (-(AF + 18)) * Δ i) :=
            mul_le_mul hV32 hv32 (Real.rpow_nonneg (hv0 i) _) (by positivity)
          have h2 : K * (Ng ^ (3 / 2 : ℝ) * (Ng ^ (-(AF + 18)) * Δ i)) =
              Ng ^ (-(33 / 2 : ℝ)) * Δ i := by
            have h3 : K * Ng ^ (3 / 2 : ℝ) * Ng ^ (-(AF + 18)) = Ng ^ (-(33 / 2 : ℝ)) := by
              rw [hK, ← Real.rpow_add hNg0, ← Real.rpow_add hNg0]
              ring_nf
            rw [← h3]
            ring
          have h3 := mul_le_mul_of_nonneg_left h1 hK0
          rw [h2] at h3
          linarith
        · have h1 : (Real.sqrt (v i) / r.x + v i / 2) * gaussTail V r.x ≤
              2 * (V * (3 * Ng) * E2) := by
            rw [hcard] at hgt hgt0
            exact mul_le_mul hfac hgt hgt0 two_pos.le
          refine (mul_le_mul_of_nonneg_left h1 hK0).trans_eq ?_
          have h2 : K * Ng ^ (-(AF + 6)) = Ng ^ (-6 : ℝ) := by
            rw [hK, ← Real.rpow_add hNg0]
            ring_nf
          have h3 : Ng ^ (-6 : ℝ) * Ng ^ 1 = Ng ^ (-5 : ℝ) := by
            rw [hpow]
            norm_num
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          rw [hE2, ← h3, ← h2]
          field_simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have h1 : Ng ^ (-(33 / 2 : ℝ)) / 2 * ∑ i ∈ Finset.range n, Δ i ≤
          Ng ^ (-(33 / 2 : ℝ)) / 2 * Ng := mul_le_mul_of_nonneg_left hΔsum (by positivity)
      have h2 : Ng ^ (-(33 / 2 : ℝ)) * Ng ≤ Ng ^ (-5 : ℝ) := by
        have h3 : Ng ^ (-(33 / 2 : ℝ)) * Ng ^ 1 = Ng ^ (-(31 / 2 : ℝ)) := by
          rw [hpow]
          norm_num
        rw [pow_one] at h3
        rw [h3]
        exact hexp _ _ (by norm_num)
      have h3 : (n : ℝ) * (3 * Ng ^ (-5 : ℝ) / n) = 3 * Ng ^ (-5 : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    have hsum : ∑ i ∈ Finset.range n,
        K * (taylorErr (Fintype.card (Site l)) (v i) r.x + 2 * V * Δ i ^ 2) =
        (∑ i ∈ Finset.range n, K * taylorErr (Fintype.card (Site l)) (v i) r.x) +
          ∑ i ∈ Finset.range n, K * (2 * V * Δ i ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    have hfin : (1 / 2 + 3 + 2) * Ng ^ (-5 : ℝ) ≤ Ng ^ (-3 : ℝ) := by
      have h1 : (1 / 2 + 3 + 2 : ℝ) ≤ Ng ^ 2 := by
        have := le_self_pow₀ hNg1 (two_ne_zero)
        linarith
      have h2 : Ng ^ (-5 : ℝ) * Ng ^ 2 = Ng ^ (-3 : ℝ) := by
        rw [hpow]
        norm_num
      rw [← h2, mul_comm (Ng ^ (-5 : ℝ))]
      exact mul_le_mul_of_nonneg_right h1 h5.le
    rw [hsum]
    linarith
  · intro ω i hij _ halive hguard
    have hω : ω ∈ A i := ⟨halive, hguard⟩
    obtain ⟨hGi, R, hR1, hR2, hR3, hR4, hR5⟩ := hrem ω i hω _ rfl
    have hval : ∀ j, Φ ω (r.dat ω j) = F (θ ω) (r.t j) (r.st ω j).2 := fun j => hΦ ω _ _
    have hfd : fOf (r.H0 ω) r.E r.γ (Φ ω) (r.t i) = F (θ ω) (gridTime r.g (r.k₀ + i)) :=
      funext fun z => hΦ ω _ z
    have hD : ∀ y, Dg i ω y = fderiv ℝ (F (θ ω) (gridTime r.g (r.k₀ + i))) (r.st ω i).2
        (Pi.single y 1) := fun y => by simp only [hDg, Set.indicator_of_mem hω]
    have hdi : dd i ω = F (θ ω) (gridTime r.g (r.k₀ + i + 1))
          ((r.st ω i).2 + u i (drawAt ω (r.k₀ + i))) -
        (∫ w, F (θ ω) (gridTime r.g (r.k₀ + i + 1)) ((r.st ω i).2 + u i w) ∂stdGauss (Site l)) -
        boxInd r.x (drawAt ω (r.k₀ + i)) * Real.sqrt (v i) *
          ∑ z, Dg i ω z * drawAt ω (r.k₀ + i) z := by
      simp only [hdd, ite_eq_left hij, hf, hY, Set.indicator_of_mem hω, one_mul]
    rw [hval, hval, hnext ω i hω, hfd]
    change |F (θ ω) (gridTime r.g (r.k₀ + i + 1)) ((r.st ω i).2 + u i (drawAt ω (r.k₀ + i))) -
        F (θ ω) (gridTime r.g (r.k₀ + i)) (r.st ω i).2 -
        (Δ i * genAt (r.H0 ω) r.E r.γ (Φ ω) (r.st ω i).2 (gridTime r.g (r.k₀ + i)) +
          boxInd r.x (drawAt ω (r.k₀ + i)) * Real.sqrt (v i) *
            (∑ y, fderiv ℝ (F (θ ω) (gridTime r.g (r.k₀ + i))) (r.st ω i).2 (Pi.single y 1) *
              drawAt ω (r.k₀ + i) y) + dd i ω)| ≤ _
    simp only [← hD]
    refine le_trans (le_of_eq ?_) hR5
    rw [hR4, hdi]
    congr 1
    ring

/-- The observable is Borel in the base matrix, the frame and the potential. -/
private theorem obsStep_meas {l : ℕ} [NeZero l] (m : ℕ) (E γ : ℝ) (hγ : 0 < γ) (κ₀ lam K t : ℝ) :
    Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) =>
      respObs κ₀ lam K q.1.2 (stateData' q.1.1.val E γ (q.2, t)) := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (q.1.1, (q.2, t)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  have hf := fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => obsStep_fields q.1.1.val E γ (q.2, t)
  have hm : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (stateData' q.1.1.val E γ (q.2, t)).m := by
    simp only [(hf _).1]
    exact measurable_const
  have hβ : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (stateData' q.1.1.val E γ (q.2, t)).β := by
    simp only [(hf _).2.1]
    exact measurable_const
  have h := obsStep_meas_data
    (fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ) ×
      (Site l → ℝ) => stateData' q.1.1.val E γ (q.2, t))
    (fun q => q.1.2) κ₀ lam hm hβ (fun _ _ => h1.eval_matrix)
    (fun _ => h2.eval) fun _ _ => (measurable_snd.comp measurable_fst).eval_matrix
  have e : ∀ q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ) ×
      (Site l → ℝ), respObs κ₀ lam K q.1.2 (stateData' q.1.1.val E γ (q.2, t)) =
      frameLog κ₀ lam q.1.2 (stateData' q.1.1.val E γ (q.2, t)) / m +
        K * (m * γ) * frameFn κ₀ lam q.1.2 (stateData' q.1.1.val E γ (q.2, t)) := fun q => by
    rw [respObs, (obsStep_fields q.1.1.val E γ (q.2, t)).1, div_div_eq_mul_div, div_one]
  simp only [e]
  exact (h.1.div_const _).add (h.2.const_mul _)

end Step

/-- One step of `g + K a f` on the grid of a run: the drift, the linear noise, a centered bounded
remainder and a deterministic error, for a frame that is a function of the past at `j'`. -/
theorem respObs_step (gp : GuardPar) (aH D Cr : ℝ)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (hD : 0 < D) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (j' m : ℕ) (κ₀ lam K : ℝ) (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ),
      Unif.RunHyps r gp aH Ng N0 AF D → 1 ≤ m → m * r.γ ≤ 1 → r.γ ≤ κ₀ →
      κ₀ ≤ Real.exp (Cr * pVol l) → 0 < lam → lam ≤ 1 / 100 → 0 ≤ K → K ≤ 2 →
      Measurable[gridPast (r.k₀ + j')] U → (∀ ω, hsSq (toC (U ω)) ≤ Real.exp (Cr * pVol l)) →
      StepDecomp P r j' Ng fun ω => respObs κ₀ lam K (U ω) := by
  obtain ⟨c, hc, a₀, a₂, C, H⟩ := respObs_cap gp.q ⟨hgp.1.le, hgp.2.1⟩ aH Cr
  obtain ⟨AF0, H2⟩ := obsStep_step c a₀ a₂ C hc
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H2⟩ := H2 AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng j' m κ₀ lam K U hR hm hmγ hγκ hκC hlam hlam1 hK0 hK2 hUm hUs
  have hR' := hR
  obtain ⟨hgpr, hB, -, hBM, hsz, hE, hT⟩ := hR
  obtain ⟨hγ, hγ1, hγV, -⟩ := hsz
  have hguard : ∀ ω k, ∀ Z ∈ r.guard ω k,
      CappedPt (r.H0 ω) r.E r.γ gp.q ((l : ℝ) ^ 2) Z (gridTime r.g k) ∧ 0 ≤ gridTime r.g k ∧
        gridTime r.g k ≤ pVol l := by
    intro ω k Z hZ
    have hcp := derivCaps_guard_capped r ω k Z hZ
    rw [hgpr] at hcp
    have h0 : ∀ i : Fin (n + 1), 0 ≤ r.g.time i := fun i => by
      rw [← r.g.time_zero]
      exact r.g.strictMono.monotone (Fin.zero_le i)
    have hkn : gridTime r.g k ≤ gridTime r.g n :=
      r.g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k n).trans (min_self n).ge))
    exact ⟨hcp, h0 _, hkn.trans hT⟩
  set θ : GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ :=
    fun ω => (⟨r.H0 ω, hB.2 ω⟩, U ω) with hθdef
  have hθ : Measurable[gridPast (r.k₀ + j')] θ :=
    ((hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk).prodMk hUm
  refine H2 l n Ωs P r gp aH Ng D j' _ θ
    (fun q s Z => respObs κ₀ lam K q.2 (stateData' q.1.val r.E r.γ (Z, s))) _ hR' hθ
    (fun t => obsStep_meas m r.E r.γ hγ κ₀ lam K t) (fun ω s Z => ?_) fun ω k Z hZ => ?_
  · simp only [fOf, hθdef]
  · obtain ⟨h1, h2, h3⟩ := hguard ω k Z hZ
    exact H l m (r.H0 ω) r.E r.γ (gridTime r.g k) κ₀ lam K Z (U ω) (hBM ω) hE hγ hγ1 hγV h2 h3 h1
      hγκ hκC hlam hlam1 hm hmγ (hUs ω) hK0 hK2

end AndersonEdge
