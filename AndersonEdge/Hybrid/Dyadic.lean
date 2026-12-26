module

public import AndersonEdge.Hybrid.HighWidth
public import AndersonEdge.Hybrid.Phi

/-!
# Dyadic widths in trace norm

§33.5 [sub:hybrid-5], before (33.4) [eq:L14]: for the matrix `X` of weighted point columns the trace
norm of `Xᵗ(G − G_ω)X` is at most `C(1 + log ω)∑w`, and the replacement of `y` by a constant and the
largest widths cost `C∑w`. No bound contains the number of columns.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Stage

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- The compression `XᵗGX` of a kernel by the point columns `√w_j e_{x_j}`,
§33.5 [sub:hybrid-5]. -/
def compr {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l) (G : Matrix (Site l) (Site l) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  of fun i j => ((Real.sqrt (w i) * Real.sqrt (w j) : ℝ) : ℂ) * G (x i) (x j)

/-- The factorization of §33.5 [sub:hybrid-5]: for a diagonal `D` in the middle the trace norm
of `XᵗA[D]BX` is at most the product of two weighted sums of the masses of point columns. -/
theorem compr_diag {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l)
    (A B : Matrix (Site l) (Site l) ℂ) (D : Site l → ℂ) :
    trNorm (compr w x (A * diagonal D * B)) ≤
      Real.sqrt (∑ i, w i * ∑ z, ‖D z‖ * ‖A (x i) z‖ ^ 2) *
        Real.sqrt (∑ j, w j * ∑ z, ‖D z‖ * ‖B z (x j)‖ ^ 2) := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin N) (Site l) ℂ, U = of fun i z =>
      (Real.sqrt (w i) : ℂ) * A (x i) z * (D z / (Real.sqrt ‖D z‖ : ℂ)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Site l) (Fin N) ℂ, V = of fun z j =>
      (Real.sqrt ‖D z‖ : ℂ) * B z (x j) * (Real.sqrt (w j) : ℂ) := ⟨_, rfl⟩
  have hsplit : ∀ z, D z / (Real.sqrt ‖D z‖ : ℂ) * (Real.sqrt ‖D z‖ : ℂ) = D z := fun z => by
    by_cases h : D z = 0
    · rw [h, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (norm_pos_iff.2 h)).ne')
  have hUV : compr w x (A * diagonal D * B) = U * V := by
    ext i j
    simp only [compr, of_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [hU, hV, of_apply]
    push_cast
    linear_combination -((Real.sqrt (w i) : ℂ) * (Real.sqrt (w j) : ℂ) * A (x i) z *
      B z (x j)) * hsplit z
  have hnorm : ∀ z, ‖D z / (Real.sqrt ‖D z‖ : ℂ)‖ = Real.sqrt ‖D z‖ := fun z => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]
  have hUs : ∑ i, ∑ z, ‖U i z‖ ^ 2 = ∑ i, w i * ∑ z, ‖D z‖ * ‖A (x i) z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hU, of_apply]
    rw [norm_mul, norm_mul, hnorm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (norm_nonneg _)]
    ring
  have hVs : ∑ z, ∑ j, ‖V z j‖ ^ 2 = ∑ j, w j * ∑ z, ‖D z‖ * ‖B z (x j)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hV, of_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (hw j), Real.sq_sqrt (norm_nonneg _)]
    ring
  rw [hUV, ← hUs, ← hVs]
  exact trNorm_mul U V

/-! ### The inverse with an absorption, §33.5 [sub:hybrid-5] -/

/-- `4 − A − V` is Hermitian and symmetric. -/
private lemma dy_herm {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) :
    ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV).IsHermitian ∧
      ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV)ᵀ =
        (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV := by
  have e : (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV =
      (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - P.base -
        diagonal fun x => ((P.X x + P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ) := by
    unfold LiftData.wV LiftData.base
    abel
  have h4 : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofNat]
  have hD : (diagonal fun x =>
      ((P.X x + P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  have hbt : P.baseᵀ = P.base := by
    ext x y
    rw [transpose_apply, ← hP.real.1.apply y x, Complex.star_def]
    exact Complex.conj_eq_iff_im.2 (hP.real.2 x y)
  rw [e]
  refine ⟨(h4.sub hP.real.1).sub hD, ?_⟩
  rw [transpose_sub, transpose_sub, transpose_smul, transpose_one, hbt, diagonal_transpose]

/-- The imaginary part of the form of `4 − A − V + i[a]` is that of the absorption. -/
private lemma dy_form {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) (a : Site l → ℝ)
    (v : Site l → ℂ) :
    (star v ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => (a x : ℂ) * Complex.I) *ᵥ v)).im = ∑ z, a z * ‖v z‖ ^ 2 := by
  have h0 : (star v ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l -
      P.wV) *ᵥ v)).im = 0 := (dy_herm hP).1.im_star_dotProduct_mulVec_self v
  rw [add_mulVec, dotProduct_add, Complex.add_im, h0, zero_add, dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `4 − A − V + i[a]` is inverted by `absG a` for a positive absorption `a`. -/
private lemma dy_mul {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {a : Site l → ℝ}
    (ha : ∀ x, 0 < a x) :
    ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => (a x : ℂ) * Complex.I) * P.absG a = 1 := by
  unfold LiftData.absG
  refine mul_nonsing_inv _ (isUnit_iff_ne_zero.2 fun h0 => ?_)
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := dy_form hP a v
  rw [hMv, dotProduct_zero, Complex.zero_im] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (ha z).le (sq_nonneg ‖v z‖)).1 h1.symm
  refine hv (funext fun z => ?_)
  rcases mul_eq_zero.1 (h2 z (Finset.mem_univ z)) with h | h
  · exact absurd h (ha z).ne'
  · simpa using h

/-- The inverse with an absorption is symmetric. -/
private lemma dy_symm {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) (a : Site l → ℝ)
    (x z : Site l) : P.absG a x z = P.absG a z x := by
  have h : (P.absG a)ᵀ = P.absG a := by
    unfold LiftData.absG
    rw [transpose_nonsing_inv, transpose_add, (dy_herm hP).2, diagonal_transpose]
  exact congrFun (congrFun h z) x

/-- The resolvent identity of two positive absorptions, §33.5 [sub:hybrid-5]. -/
private lemma dy_resolvent {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P)
    {a b : Site l → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) :
    P.absG a - P.absG b =
      P.absG a * diagonal (fun x => ((b x - a x : ℝ) : ℂ) * Complex.I) * P.absG b := by
  have h1 := mul_eq_one_comm.1 (dy_mul hP ha)
  have h2 := dy_mul hP hb
  have e : (diagonal fun x => ((b x - a x : ℝ) : ℂ) * Complex.I) =
      ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
          diagonal fun x => (b x : ℂ) * Complex.I) -
        ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
          diagonal fun x => (a x : ℂ) * Complex.I) := by
    rw [add_sub_add_left_eq_sub, diagonal_sub]
    refine congrArg diagonal (funext fun x => ?_)
    push_cast
    ring
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, h1, Matrix.one_mul]

/-- A column of the inverse with an absorption `a ≥ c > 0` has squared norm at most `c^{−2}`,
§33.5 [sub:hybrid-5]. -/
private lemma dy_column {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {a : Site l → ℝ}
    {c : ℝ} (hc : 0 < c) (ha : ∀ x, c ≤ a x) (x : Site l) :
    c ^ 2 * ∑ z, ‖P.absG a z x‖ ^ 2 ≤ 1 := by
  have h1 := dy_mul hP fun z => hc.trans_le (ha z)
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = fun z => P.absG a z x := ⟨_, rfl⟩
  have hfa : ∀ z, P.absG a z x = f z := fun z => (congrFun hf z).symm
  simp only [hfa]
  have hcol : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => (a x : ℂ) * Complex.I) *ᵥ f = Pi.single x 1 := by
    funext z
    have h := congrFun (congrFun h1 z) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Pi.single_apply, hf]
    exact h
  have h2 := dy_form hP a f
  rw [hcol, dotProduct_single, mul_one, Pi.star_apply] at h2
  have hS : 0 ≤ ∑ z, ‖f z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : c * ∑ z, ‖f z‖ ^ 2 ≤ ‖f x‖ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (ha z) (sq_nonneg _)).trans ?_
    rw [← h2]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (norm_star _))
  have h4 : ‖f x‖ ^ 2 ≤ ∑ z, ‖f z‖ ^ 2 :=
    Finset.single_le_sum (f := fun z => ‖f z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h5 := (pow_le_pow_left₀ (mul_nonneg hc.le hS) h3 2).trans h4
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact zero_le_one
  refine le_of_mul_le_mul_right ?_ h0
  rw [one_mul]
  linear_combination h5

/-! ### The dyadic widths, §33.5 [sub:hybrid-5] -/

/-- The positivity of the absorption `ωβy` at a width `ω ≥ 1`. -/
private lemma dy_pos {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {ω : ℝ}
    (hω : 1 ≤ ω) :
    0 < P.dat.β ∧ ∀ z, 0 < ω * P.dat.β * P.dat.y z := by
  have hu : 0 < P.u := lt_of_lt_of_le one_pos hP.scale.size
  have hβ : 0 < P.dat.β := by
    rw [hP.state.2.1]
    exact mul_pos (div_pos (pow_pos hP.scale.mesh.1 2) hu) (Real.exp_pos _)
  exact ⟨hβ, fun z => mul_pos (mul_pos (by linarith) hβ)
    (lt_of_lt_of_le (by norm_num) (hP.range z).1)⟩

/-- At a width `ω` a part `δ ≤ ω` of the absorption of a column of the inverse is at most `C_P`, by
Ward's identity, §33.5 [sub:hybrid-5]. -/
private lemma dy_ward {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {Cp : ℝ}
    (hC : PassiveDiagLine P.dat Cp) {ω δ : ℝ} (hω : 1 ≤ ω) (hδω : δ ≤ ω) (x : Site l) :
    ∑ z, δ * P.dat.β * P.dat.y z *
      ‖P.absG (fun v => ω * P.dat.β * P.dat.y v) z x‖ ^ 2 ≤ Cp := by
  have h := (width_ward hP hω).2 x
  have h2 := hC ω hω x
  rw [h] at h2
  have hβ := (dy_pos hP hω).1
  have hy : 0 < P.dat.y x := lt_of_lt_of_le (by norm_num) (hP.range x).1
  rw [div_le_iff₀ hy] at h2
  set S := ∑ z, P.dat.y z * ‖P.absG (fun v => ω * P.dat.β * P.dat.y v) z x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ =>
    mul_nonneg (le_trans (by norm_num) (hP.range z).1) (sq_nonneg _)
  have h3 : 0 ≤ ω * P.dat.β * S :=
    mul_nonneg (mul_nonneg (by linarith) hβ.le) hS0
  have hCp : 0 ≤ Cp := nonneg_of_mul_nonneg_left (h3.trans h2) hy
  have h4 : ∑ z, δ * P.dat.β * P.dat.y z *
      ‖P.absG (fun v => ω * P.dat.β * P.dat.y v) z x‖ ^ 2 = δ * P.dat.β * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h4]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδω hβ.le) hS0).trans ?_
  exact h2.trans (mul_le_of_le_one_right hCp (hP.range x).2)

/-- One step between two widths `ω₁ ≤ ω₂ ≤ 2ω₁` costs at most `C_P∑w`, §33.5 [sub:hybrid-5]. -/
private lemma dy_step {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {Cp : ℝ}
    (hC : PassiveDiagLine P.dat Cp) {ω₁ ω₂ : ℝ} (h1 : 1 ≤ ω₁) (h12 : ω₁ ≤ ω₂)
    (h2 : ω₂ ≤ 2 * ω₁) {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l) :
    trNorm (compr w x (P.absG (fun z => ω₂ * P.dat.β * P.dat.y z) -
      P.absG fun z => ω₁ * P.dat.β * P.dat.y z)) ≤ Cp * ∑ j, w j := by
  have h21 : 1 ≤ ω₂ := h1.trans h12
  have hβ := (dy_pos hP h1).1
  rw [dy_resolvent hP (dy_pos hP h21).2 (dy_pos hP h1).2]
  refine (compr_diag hw x _ _ _).trans ?_
  have hD : ∀ z, ‖((ω₁ * P.dat.β * P.dat.y z - ω₂ * P.dat.β * P.dat.y z : ℝ) : ℂ) *
      Complex.I‖ = (ω₂ - ω₁) * P.dat.β * P.dat.y z := fun z => by
    have hy : 0 ≤ P.dat.y z := le_trans (by norm_num) (hP.range z).1
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      ← sub_mul, ← sub_mul]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hβ.le) hy)
  simp only [hD]
  have side : ∀ ω : ℝ, 1 ≤ ω → ω₂ - ω₁ ≤ ω →
      ∑ i, w i * ∑ z, (ω₂ - ω₁) * P.dat.β * P.dat.y z *
        ‖P.absG (fun v => ω * P.dat.β * P.dat.y v) z (x i)‖ ^ 2 ≤ Cp * ∑ j, w j :=
    fun ω hω hle => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm Cp]
      exact mul_le_mul_of_nonneg_left (dy_ward hP hC hω hle (x i)) (hw i)
  have hA := side ω₂ h21 (by linarith)
  have hB := side ω₁ h1 (by linarith)
  have h0 : 0 ≤ Cp * ∑ j, w j := by
    refine le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hβ.le)
        (le_trans (by norm_num) (hP.range z).1)) (sq_nonneg _))) hB
  have e : ∀ i z, P.absG (fun v => ω₂ * P.dat.β * P.dat.y v) (x i) z =
      P.absG (fun v => ω₂ * P.dat.β * P.dat.y v) z (x i) := fun i z => dy_symm hP _ _ _
  simp only [e]
  exact (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt h0)

omit [NeZero l] in
/-- The compression is additive in the kernel. -/
private lemma dy_compr_add {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l)
    (A B : Matrix (Site l) (Site l) ℂ) : compr w x (A + B) = compr w x A + compr w x B := by
  ext i j
  simp only [compr, of_apply, Matrix.add_apply, mul_add]

/-- The trace norm of the zero matrix vanishes. -/
private lemma dy_trNorm_zero (N : ℕ) : trNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  refine le_antisymm ?_ (trNorm_basic 0 0).1
  have h := trNorm_mul (0 : Matrix (Fin N) (Fin N) ℂ) (0 : Matrix (Fin N) (Fin N) ℂ)
  simpa using h

/-- The telescoping sum over `n` dyadic widths, §33.5 [sub:hybrid-5]. -/
private lemma dy_chain {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {Cp : ℝ}
    (hC : PassiveDiagLine P.dat Cp) {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    (x : Fin N → Site l) (n : ℕ) : ∀ ω : ℝ, 1 ≤ ω → ω ≤ 2 ^ n →
      trNorm (compr w x (P.absG (fun z => ω * P.dat.β * P.dat.y z) -
        P.absG fun z => 1 * P.dat.β * P.dat.y z)) ≤ n * (Cp * ∑ j, w j) := by
  induction n with
  | zero =>
    intro ω hω h
    have e : ω = 1 := le_antisymm (by simpa using h) hω
    have e0 : compr w x (0 : Matrix (Site l) (Site l) ℂ) = 0 := by
      ext i j
      simp only [compr, of_apply, Matrix.zero_apply, mul_zero]
    rw [e, sub_self, e0, dy_trNorm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro ω hω h
    obtain ⟨ω', hω'⟩ : ∃ ω', ω' = max 1 (ω / 2) := ⟨_, rfl⟩
    have h1 : 1 ≤ ω' := hω' ▸ le_max_left _ _
    have h2 : ω' ≤ ω := hω' ▸ max_le hω (by linarith)
    have h3 : ω ≤ 2 * ω' := by
      have : ω / 2 ≤ ω' := hω' ▸ le_max_right _ _
      linarith
    have h4 : ω' ≤ 2 ^ n := by
      rw [pow_succ] at h
      exact hω' ▸ max_le (one_le_pow₀ one_le_two) (by linarith)
    have e : P.absG (fun z => ω * P.dat.β * P.dat.y z) -
          P.absG (fun z => 1 * P.dat.β * P.dat.y z) =
        (P.absG (fun z => ω * P.dat.β * P.dat.y z) -
            P.absG fun z => ω' * P.dat.β * P.dat.y z) +
          (P.absG (fun z => ω' * P.dat.β * P.dat.y z) -
            P.absG fun z => 1 * P.dat.β * P.dat.y z) := (sub_add_sub_cancel _ _ _).symm
    rw [e, dy_compr_add, Nat.cast_succ, add_one_mul, add_comm ((n : ℝ) * _)]
    exact (trNorm_basic _ _).2.2.1.trans
      (add_le_add (dy_step hP hC h1 h2 h3 hw x) (ih ω' h1 h4))

/-- The sum over dyadic widths, §33.5 [sub:hybrid-5]: if the passive diagonal is at most `C_P` at
every width, then `‖Xᵗ(G − G_ω)X‖_tr ≤ 4C_P(1 + log ω)∑w` for every `ω ≥ 1`; `G` and `G_ω` are minus
the inverses with the absorptions `βy` and `ωβy`. -/
theorem dyadic_sum {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {Cp : ℝ}
    (hC : PassiveDiagLine P.dat Cp) {ω : ℝ} (hω : 1 ≤ ω) {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l) :
    trNorm (compr w x (P.dat.G + P.absG fun z => ω * P.dat.β * P.dat.y z)) ≤
      4 * Cp * (1 + Real.log ω) * ∑ j, w j := by
  have hG : P.dat.G = -P.absG fun z => 1 * P.dat.β * P.dat.y z := by
    have h := (width_ward hP (le_refl (1 : ℝ))).1
    have e : (fun v => P.dat.ν v + ((((1 : ℝ) - 1) * P.dat.y v : ℝ) : ℂ) * Complex.I) =
        P.dat.ν := funext fun v => by
      rw [sub_self, zero_mul, Complex.ofReal_zero, zero_mul, add_zero]
    rw [e, ← hP.state.2.2.1] at h
    exact h
  have e : P.dat.G + P.absG (fun z => ω * P.dat.β * P.dat.y z) =
      P.absG (fun z => ω * P.dat.β * P.dat.y z) -
        P.absG fun z => 1 * P.dat.β * P.dat.y z := by
    rw [hG]
    abel
  rw [e]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 ≤ Real.log ω := Real.log_nonneg hω
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈Real.log ω / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hn1 : ω ≤ 2 ^ n := by
    have h1 : Real.log ω ≤ n * Real.log 2 := by
      have := Nat.le_ceil (Real.log ω / Real.log 2)
      rwa [← hn, div_le_iff₀ hl2] at this
    calc ω = Real.exp (Real.log ω) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 ^ n := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have hn2 : (n : ℝ) ≤ 4 * (1 + Real.log ω) := by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hL hl2.le)).le
    rw [← hn] at h1
    have h2 : Real.log ω / Real.log 2 ≤ 2 * Real.log ω := by
      rw [div_le_iff₀ hl2]
      have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * Real.log 2 by
        linarith [Real.log_two_gt_d9]) hL
      linear_combination h3
    linarith
  have hCp : 0 ≤ Cp := by
    have := dy_ward hP hC (ω := 1) (δ := 0) le_rfl zero_le_one 0
    simpa using this
  have h0 : 0 ≤ Cp * ∑ j, w j := mul_nonneg hCp (Finset.sum_nonneg fun j _ => hw j)
  refine (dy_chain hP hC hw x n ω hω hn1).trans ?_
  exact (mul_le_mul_of_nonneg_right hn2 h0).trans_eq (by ring)

/-- The change of the absorption from `y` to a constant `Y` at `τ ≥ u^{139}`, §33.5
[sub:hybrid-5]: the trace norm is at most `C∑w`, by the second norm of the point columns on both
sides. -/
theorem absorb_switch : ∃ C : ℝ, 0 < C ∧ ∀ Cg Cq : ℝ, 1 ≤ Cg → 0 ≤ Cq → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u → HybridPt Cg Cq P →
    8 * P.h ≤ P.u ^ (-(12 : ℝ)) → ∀ τ Y : ℝ, P.u ^ (139 : ℝ) ≤ τ → 1 / 8 ≤ Y → Y ≤ 1 / 2 →
    ∀ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Site l), (∀ j, 0 ≤ w j) →
      trNorm (compr w x ((P.absG fun z => P.h ^ 2 * (τ * P.dat.y z)) -
        P.absG fun _ => P.h ^ 2 * (τ * Y))) ≤ C * ∑ j, w j := by
  obtain ⟨C, hC, H⟩ := width_point
  refine ⟨C, hC, fun Cg Cq hg hq => ?_⟩
  obtain ⟨u₀, hu₀, H⟩ := H Cg Cq hg hq
  refine ⟨u₀, hu₀, fun l l' _ _ P hu hP hmesh τ Y hτ hY hY' N w x hw => ?_⟩
  have hu0 : 0 < P.u := lt_of_lt_of_le one_pos hP.scale.size
  have hτ0 : 0 < τ := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) hτ
  have hh := hP.scale.mesh.1
  have hY01 : 1 / 32 ≤ Y ∧ Y ≤ 1 := ⟨by linarith, by linarith⟩
  have b1 := (H l l' P hu hP hmesh τ P.dat.y hτ hP.range).2.2
  have b2 := (H l l' P hu hP hmesh τ (fun _ => Y) hτ fun _ => hY01).2.2
  have ha : ∀ z, 0 < P.h ^ 2 * (τ * P.dat.y z) := fun z =>
    mul_pos (pow_pos hh 2) (mul_pos hτ0 (lt_of_lt_of_le (by norm_num) (hP.range z).1))
  have hb : ∀ _ : Site l, 0 < P.h ^ 2 * (τ * Y) := fun _ =>
    mul_pos (pow_pos hh 2) (mul_pos hτ0 (by linarith))
  rw [dy_resolvent hP ha hb]
  refine (compr_diag hw x _ _ _).trans ?_
  have hD : ∀ z, ‖((P.h ^ 2 * (τ * Y) - P.h ^ 2 * (τ * P.dat.y z) : ℝ) : ℂ) * Complex.I‖ ≤
      P.h ^ 2 * τ := fun z => by
    have h0 : 0 ≤ P.h ^ 2 * τ := mul_nonneg (sq_nonneg _) hτ0.le
    have e : P.h ^ 2 * (τ * Y) - P.h ^ 2 * (τ * P.dat.y z) =
        P.h ^ 2 * τ * (Y - P.dat.y z) := by ring
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, e, abs_mul,
      abs_of_nonneg h0]
    refine mul_le_of_le_one_right h0 (abs_le.2 ⟨?_, ?_⟩)
    · linarith [(hP.range z).2]
    · linarith [(hP.range z).1]
  have side : ∀ K : Matrix (Site l) (Site l) ℂ,
      (∀ v, τ * (P.h ^ 2 * ∑ z, ‖K z v‖ ^ 2) ≤ C) →
      ∑ i, w i * ∑ z, ‖((P.h ^ 2 * (τ * Y) - P.h ^ 2 * (τ * P.dat.y z) : ℝ) : ℂ) * Complex.I‖ *
        ‖K z (x i)‖ ^ 2 ≤ C * ∑ j, w j := fun K hK => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm C]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hK (x i))) (hw i)
    refine (Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (hD z) (sq_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  have hA := side _ fun v => (b1 v).2
  have hB := side _ fun v => (b2 v).2
  have h0 : 0 ≤ C * ∑ j, w j := mul_nonneg hC.le (Finset.sum_nonneg fun j _ => hw j)
  have e : ∀ i z, P.absG (fun v => P.h ^ 2 * (τ * P.dat.y v)) (x i) z =
      P.absG (fun v => P.h ^ 2 * (τ * P.dat.y v)) z (x i) := fun i z => dy_symm hP _ _ _
  simp only [e]
  exact (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt h0)

/-- The width `1/β_w` in the literal case, §33.5 [sub:hybrid-5]: the inverse with an absorption at
least `y ≥ 1/32` has norm at most `32`, so the trace norm is at most `32∑w`. -/
theorem compr_tail {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {N : ℕ}
    {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l) :
    trNorm (compr w x (P.absG P.dat.y)) ≤ 32 * ∑ j, w j := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin N) (Site l) ℂ,
      U = of fun i z => if z = x i then (Real.sqrt (w i) : ℂ) else 0 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Site l) (Fin N) ℂ,
      V = of fun z j => P.absG P.dat.y z (x j) * (Real.sqrt (w j) : ℂ) := ⟨_, rfl⟩
  have hUV : compr w x (P.absG P.dat.y) = U * V := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [compr, hU, hV, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    push_cast
    ring
  have hUs : ∑ i, ∑ z, ‖U i z‖ ^ 2 = ∑ j, w j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (x i)]
    · simp only [hU, of_apply, ite_true]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i)]
    · intro z _ hz
      simp only [hU, of_apply, hz, ite_false, norm_zero]
      ring
    · exact fun h => absurd (Finset.mem_univ _) h
  have hVs : ∑ z, ∑ j, ‖V z j‖ ^ 2 ≤ 32 ^ 2 * ∑ j, w j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : ∑ z, ‖V z j‖ ^ 2 = w j * ∑ z, ‖P.absG P.dat.y z (x j)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hV, of_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hw j), mul_comm]
    have h := dy_column hP (c := 1 / 32) (by norm_num) (fun z => (hP.range z).1) (x j)
    rw [e, mul_comm (32 ^ 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linear_combination (32 ^ 2 : ℝ) * h) (hw j)
  rw [hUV]
  refine (trNorm_mul U V).trans ?_
  rw [hUs]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVs) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), mul_left_comm,
    Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => hw j)]

end AndersonEdge
