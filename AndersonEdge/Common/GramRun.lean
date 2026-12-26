module

public import AndersonEdge.Common.DirRate
public import AndersonEdge.Common.GramRow
public import AndersonEdge.Glue.Lists
public import AndersonEdge.Glue.Run
public import Anderson2D.Return.JointSteps

/-!
# The Gram matrix of a list on the short prefix

§25.4 [sub:common-path-4]: from `s_w = 60 log u` to `s₁ = 80 log u` a fixed fraction of the
eigenvalues of `S₀ᵗ(Im G)S₀` keeps a positive lower bound.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Return
open Anderson2D.RLists Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- A list of `q` probability columns with `1 ≤ q ≤ u^{.98}`, §25.4 [sub:common-path-4]. -/
def ProbList {l q : ℕ} [NeZero l] (u : ℝ) (S₀ : Matrix (Site l) (Fin q) ℝ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ u ^ (0.98 : ℝ) ∧ (∀ x i, 0 ≤ S₀ x i) ∧ ∀ i, ∑ x, S₀ x i = 1

/-- The normalized trace `r⁻¹Tr(1 + Y)⁻¹` of §25.4 [sub:common-path-4] for the compressed Gram
matrix `Y = Dᵗ S₀ᵗ (Im G) S₀ D`. -/
def normTr {l q r : ℕ} [NeZero l] (d : RespData l) (S₀ : Matrix (Site l) (Fin q) ℝ)
    (D : Matrix (Fin q) (Fin r) ℝ) : ℝ :=
  ((1 + srcGram d (S₀ * D))⁻¹).trace / r

/-! ### States at a positive root -/

/-- The Ward identity `‖RGw‖² = wᵀ(Im G)w` of §4 for a real `w` at a positive solution. -/
private theorem normTr_ward {l : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d)
    (w : Site l → ℝ) : Rq d (realVec w) = w ⬝ᵥ (d.G.map Complex.im *ᵥ w) := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [nonsing_inv_apply_not_isUnit d.C hn] at hC
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hC
    simp at this
  set s : Site l → ℂ := fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ) with hs
  set L : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal with hLc
  have hs0 : ∀ x, s x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCs : d.C = (d.β : ℂ) • (diagonal s * d.G * diagonal s) := by
    ext a b
    simp only [RespData.C, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, hs]
    ring
  set P : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • (diagonal s * d.C⁻¹ * diagonal s) with hP
  have h1 : P * d.G * diagonal s = diagonal s :=
    calc P * d.G * diagonal s
        = diagonal s * d.C⁻¹ * ((d.β : ℂ) • (diagonal s * d.G * diagonal s)) := by
          simp only [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = diagonal s := by rw [← hCs, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hD : diagonal s * diagonal (fun x => (s x)⁻¹) = (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hs0 x))
  have hPG : P * d.G = 1 := by
    have h2 := congrArg (fun M => M * diagonal (fun x => (s x)⁻¹)) h1
    simpa only [Matrix.mul_assoc (P * d.G), hD, Matrix.mul_one] using h2
  set H : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • (diagonal s * L * diagonal s) +
    diagonal (fun x => ((d.β * (d.ν x).re : ℝ) : ℂ)) with hH
  have hLH : L.IsHermitian := Matrix.IsHermitian.ext fun a b => by
    simp [hLc, hL.apply a b]
  have hsH : (diagonal s)ᴴ = diagonal s := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)
  have hHH : H.IsHermitian := by
    have h2 := isHermitian_mul_mul_conjTranspose (diagonal s) hLH
    rw [hsH] at h2
    exact (h2.smul (show IsSelfAdjoint (d.β : ℂ) from Complex.conj_ofReal _)).add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))
  have hpen : fieldPencil H 0 d.β d.ν = P := by
    unfold fieldPencil
    rw [hP, hC]
    ext a b
    simp only [hH, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_diagonal,
      diagonal_mul, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    by_cases h : a = b
    · subst h
      have h2 : s a * s a = ((d.y a : ℝ) : ℂ) := by
        simp only [hs]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
      have h3 : d.ν a = ((d.ν a).re : ℂ) + ((d.y a : ℝ) : ℂ) * Complex.I :=
        (Complex.re_add_im (d.ν a)).symm
      simp only [diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_mul]
      linear_combination (-(d.β : ℂ)) * h3 + (d.β : ℂ) * Complex.I * h2
    · simp [h]
  have hinv : P⁻¹ = d.G := inv_eq_right_inv hPG
  have hroot : IsPositiveRoot H 0 d.β d.ν :=
    ⟨by rw [hpen]; exact isUnit_det_of_right_inverse hPG,
      fun x => by rw [hpen, hinv]; exact hν x, hy⟩
  rw [Unif.dynGenR_ward_data hHH d hβ hroot (by rw [hpen, hinv]) (realVec w)]
  simp [dotProduct, mulVec, realVec, Complex.im_sum]

/-- The resolvent of a positive solution is symmetric. -/
private theorem normTr_sym {l : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d) :
    d.Gᵀ = d.G := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [nonsing_inv_apply_not_isUnit d.C hn] at hC
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hC
    simp at this
  set s : Site l → ℂ := fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ) with hs
  have hs0 : ∀ x, s x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCs : d.C = (d.β : ℂ) • (diagonal s * d.G * diagonal s) := by
    ext a b
    simp only [RespData.C, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, hs]
    ring
  have hCi : (d.C⁻¹)ᵀ = d.C⁻¹ := by
    rw [hC, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hCT : d.Cᵀ = d.C := by
    have h1 : (d.Cᵀ)⁻¹ = d.C⁻¹ := by rw [← transpose_nonsing_inv]; exact hCi
    have h2 : IsUnit d.Cᵀ.det := by rwa [det_transpose]
    rw [← nonsing_inv_nonsing_inv d.Cᵀ h2, h1, nonsing_inv_nonsing_inv d.C hu]
  ext x z
  have h := congrFun (congrFun hCT x) z
  rw [transpose_apply, hCs] at h
  simp only [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul] at h
  rw [transpose_apply]
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ.ne') (mul_left_cancel₀ (hs0 x)
    (mul_left_cancel₀ (hs0 z) ?_))
  linear_combination h

/-- `Im G ≥ 0` at a positive solution. -/
private theorem normTr_psd {l : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d) :
    (d.G.map Complex.im).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun a b => ?_) fun w => ?_
  · have h := congrFun (congrFun (normTr_sym hd) a) b
    rw [transpose_apply] at h
    simp [h]
  · rw [star_trivial, ← normTr_ward hd]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Gram matrix of real columns at a positive solution is positive semidefinite. -/
private theorem normTr_gpsd {l r : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin r) ℝ) : (srcGram d S).PosSemidef := by
  have h := (normTr_psd hd).conjTranspose_mul_mul_same S
  rwa [conjTranspose_eq_transpose_of_trivial] at h

private theorem normTr_compress {l q r : ℕ} [NeZero l] (d : RespData l)
    (S : Matrix (Site l) (Fin q) ℝ) (D : Matrix (Fin q) (Fin r) ℝ) :
    srcGram d (S * D) = Dᵀ * srcGram d S * D := by
  unfold srcGram
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-! ### Isometries, contractions and the eigenframe -/

private theorem normTr_iso {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1)
    (v : Fin r → ℝ) : ∑ i, (D *ᵥ v) i ^ 2 = ∑ j, v j ^ 2 := by
  have h : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hD, one_mulVec]
  simpa only [dotProduct, ← sq] using h

private theorem normTr_unitcol {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1)
    (j : Fin r) : ∑ i, D i j ^ 2 = 1 := by
  have h := congrFun (congrFun hD j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa only [transpose_apply, ← sq] using h

private theorem normTr_entry {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1)
    (i : Fin q) (j : Fin r) : |D i j| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  rw [← sq, ← normTr_unitcol hD j]
  exact Finset.single_le_sum (f := fun i => D i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem normTr_le_q {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1) : r ≤ q := by
  have hrow : ∀ i, ∑ j, D i j ^ 2 ≤ 1 := by
    intro i
    have h1 := normTr_iso hD (D i)
    have h2 : (D *ᵥ D i) i = ∑ j, D i j ^ 2 := by
      simp only [mulVec, dotProduct, ← sq]
    have h3 : ((D *ᵥ D i) i) ^ 2 ≤ ∑ j, D i j ^ 2 :=
      h1 ▸ Finset.single_le_sum (f := fun k => (D *ᵥ D i) k ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [h2] at h3
    have h4 : 0 ≤ ∑ j, D i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have h : (r : ℝ) ≤ q :=
    calc (r : ℝ) = ∑ j : Fin r, ∑ i, D i j ^ 2 := by simp [normTr_unitcol hD]
      _ = ∑ i, ∑ j, D i j ^ 2 := Finset.sum_comm
      _ ≤ ∑ _i : Fin q, (1 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
      _ = q := by simp
  exact_mod_cast h

private theorem normTr_contract {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Y.PosSemidef)
    (x : Fin r → ℝ) : ∑ i, ((1 + Y)⁻¹ *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2 := by
  have hu : IsUnit (1 + Y).det := (Matrix.PosDef.one.add_posSemidef hY).det_pos.ne'.isUnit
  set z := (1 + Y)⁻¹ *ᵥ x with hz
  have hx : x = z + Y *ᵥ z := by
    have h : (1 + Y) *ᵥ z = x := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [add_mulVec, one_mulVec] at h
    exact h.symm
  have h1 : 0 ≤ z ⬝ᵥ (Y *ᵥ z) := by simpa using hY.dotProduct_mulVec_nonneg z
  have h2 : ∑ i, x i ^ 2 = (∑ i, z i ^ 2) + 2 * (z ⬝ᵥ (Y *ᵥ z)) + ∑ i, (Y *ᵥ z) i ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun hx i
    rw [Pi.add_apply] at h
    rw [h]
    ring
  have h3 : 0 ≤ ∑ i, (Y *ᵥ z) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem normTr_inv_symm {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Y.PosSemidef) :
    ((1 + Y)⁻¹)ᵀ = (1 + Y)⁻¹ := by
  have h : Yᵀ = Y := by
    have := hY.1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [transpose_nonsing_inv, transpose_add, transpose_one, h]

private theorem normTr_inv_entry {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Y.PosSemidef)
    (i j : Fin r) : |((1 + Y)⁻¹) i j| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  have h := normTr_contract hY (Pi.single j 1)
  have h1 : ∀ k, ((1 + Y)⁻¹ *ᵥ Pi.single j 1) k = ((1 + Y)⁻¹) k j := fun k => by
    rw [mulVec_single_one]; rfl
  have h2 : ∑ k, (Pi.single j 1 : Fin r → ℝ) k ^ 2 = 1 := by
    simp [Pi.single_apply, ite_pow]
  simp only [h1, h2] at h
  rw [← sq]
  exact (Finset.single_le_sum (f := fun k => ((1 + Y)⁻¹) k j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h

private theorem normTr_eig {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Y.IsHermitian) :
    ∃ V : Matrix (Fin r) (Fin r) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      Y = V * diagonal hY.eigenvalues * Vᵀ := by
  refine ⟨hY.eigenvectorUnitary, ?_, ?_, ?_⟩
  · have h1 := Matrix.mem_unitaryGroup_iff'.1 hY.eigenvectorUnitary.property
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h1 := Matrix.mem_unitaryGroup_iff.1 hY.eigenvectorUnitary.property
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · conv_lhs => rw [hY.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    rfl

/-- The directions of `GramCount`: the eigenvectors of `S₀ᵗ(Im G)S₀` with eigenvalue at least
`c'`. -/
private theorem normTr_frame {l q : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d)
    {S₀ : Matrix (Site l) (Fin q) ℝ} {c' : ℝ} (hc : 0 < c') (hq : 1 ≤ q) (h : GramCount d S₀ c') :
    ∃ (r : ℕ) (D : Matrix (Fin q) (Fin r) ℝ), 1 ≤ r ∧ c' * (q / Real.log (2 + q)) ≤ r ∧
      Dᵀ * D = 1 ∧ normTr d S₀ D ≤ 1 / (1 + c') := by
  have hH : (srcGram d S₀).IsHermitian := (normTr_gpsd hd S₀).1
  have hcount := h hH
  obtain ⟨V, hVV, -, hY⟩ := normTr_eig hH
  let e : Fin (Fintype.card {i // c' ≤ hH.eigenvalues i}) ≃ {i // c' ≤ hH.eigenvalues i} :=
    (Fintype.equivFin _).symm
  set f : Fin (Fintype.card {i // c' ≤ hH.eigenvalues i}) → Fin q := fun j => (e j).val with hf
  set D : Matrix (Fin q) (Fin (Fintype.card {i // c' ≤ hH.eigenvalues i})) ℝ :=
    V.submatrix id f with hDdef
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hDD : Dᵀ * D = 1 := by
    have h1 : Dᵀ * D = (Vᵀ * V).submatrix f f := by
      rw [submatrix_mul _ _ _ id _ Function.bijective_id, hDdef, transpose_submatrix]
    rw [h1, hVV, submatrix_one _ hinj]
  have hYD : srcGram d (S₀ * D) = diagonal (fun j => hH.eigenvalues (f j)) := by
    have h2 : srcGram d S₀ * D = D * diagonal (fun j => hH.eigenvalues (f j)) := by
      have h3 : srcGram d S₀ * V = V * diagonal hH.eigenvalues := by
        conv_lhs => arg 1; rw [hY]
        rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
      have h4 : srcGram d S₀ * D = (srcGram d S₀ * V).submatrix id f := by
        rw [submatrix_mul _ _ id id f Function.bijective_id, submatrix_id_id]
      rw [h4, h3]
      ext i j
      simp [hDdef, mul_diagonal]
    rw [normTr_compress, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  have hlog : 0 < Real.log (2 + q) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact Real.log_pos (by linarith)
  have hr : 0 < (Fintype.card {i // c' ≤ hH.eigenvalues i} : ℝ) :=
    lt_of_lt_of_le (mul_pos hc (div_pos (Nat.cast_pos.2 hq) hlog)) hcount
  refine ⟨_, D, Nat.cast_pos.1 hr, hcount, hDD, ?_⟩
  have hμ : ∀ j, c' ≤ hH.eigenvalues (f j) := fun j => (e j).property
  have hinv : (1 + srcGram d (S₀ * D))⁻¹ =
      diagonal (fun j => (1 + hH.eigenvalues (f j))⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [hYD, ← diagonal_one, diagonal_add, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun j => mul_inv_cancel₀ (by linarith [hμ j]))
  rw [normTr, hinv, trace_diagonal, div_le_iff₀ hr]
  refine (Finset.sum_le_sum (g := fun _ => 1 / (1 + c')) fun j _ => ?_).trans_eq ?_
  · rw [one_div]
    exact inv_anti₀ (by linarith) (by linarith [hμ j])
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-! ### Averages over signs -/

/-- The sign `±1` of a Boolean, for the averages over signs. -/
def gramRun_sg (b : Bool) : ℝ := if b then 1 else -1

private theorem normTr_sg_sq (b : Bool) : gramRun_sg b * gramRun_sg b = 1 := by
  cases b <;> simp [gramRun_sg]

private theorem normTr_orth {r : ℕ} (i j : Fin r) :
    ∑ σ : Fin r → Bool, gramRun_sg (σ i) * gramRun_sg (σ j) =
      if i = j then (2 : ℝ) ^ r else 0 := by
  split_ifs with h
  · subst h
    simp [normTr_sg_sq]
  · have hinv : Function.Involutive fun σ : Fin r → Bool => Function.update σ i (!σ i) := by
      intro σ
      change Function.update (Function.update σ i (!σ i)) i
        (!(Function.update σ i (!σ i) i)) = σ
      rw [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
    have h1 := Equiv.sum_comp (hinv.toPerm _)
      fun σ : Fin r → Bool => gramRun_sg (σ i) * gramRun_sg (σ j)
    have h2 : ∀ σ : Fin r → Bool, gramRun_sg (Function.update σ i (!σ i) i) *
        gramRun_sg (Function.update σ i (!σ i) j) = -(gramRun_sg (σ i) * gramRun_sg (σ j)) := by
      intro σ
      have hn : gramRun_sg (!σ i) = -gramRun_sg (σ i) := by
        cases σ i <;> simp [gramRun_sg]
      rw [Function.update_self, Function.update_of_ne (Ne.symm h), hn, neg_mul]
    simp only [Function.Involutive.coe_toPerm, h2, Finset.sum_neg_distrib] at h1
    linarith

private theorem normTr_sqsum {r : ℕ} (a : Fin r → ℝ) :
    ∑ σ : Fin r → Bool, (∑ i, a i * gramRun_sg (σ i)) ^ 2 = 2 ^ r * ∑ i, a i ^ 2 := by
  have h : ∀ σ : Fin r → Bool, (∑ i, a i * gramRun_sg (σ i)) ^ 2 =
      ∑ i, ∑ j, a i * a j * (gramRun_sg (σ i) * gramRun_sg (σ j)) := fun σ => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, normTr_orth, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The average of `sᵀMs` over signs is the trace. -/
private theorem normTr_quad {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    ∑ σ : Fin r → Bool, (fun i => gramRun_sg (σ i)) ⬝ᵥ (M *ᵥ fun i => gramRun_sg (σ i)) =
      2 ^ r * M.trace := by
  have h : ∀ σ : Fin r → Bool, (fun i => gramRun_sg (σ i)) ⬝ᵥ (M *ᵥ fun i => gramRun_sg (σ i)) =
      ∑ i, ∑ j, M i j * (gramRun_sg (σ i) * gramRun_sg (σ j)) := fun σ => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h]
  rw [Finset.sum_comm, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, normTr_orth, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, diag_apply]
  ring

/-- The Hilbert–Schmidt norm as an average over two sign vectors. -/
private theorem normTr_hs {r : ℕ} (F : Matrix (Fin r) (Fin r) ℝ) :
    ∑ σ : Fin r → Bool, ∑ τ : Fin r → Bool,
      ((fun i => gramRun_sg (σ i)) ⬝ᵥ (F *ᵥ fun j => gramRun_sg (τ j))) ^ 2 =
      2 ^ r * 2 ^ r * ∑ i, ∑ j, F i j ^ 2 := by
  rw [Finset.sum_comm]
  have h : ∀ τ : Fin r → Bool, ∑ σ : Fin r → Bool,
      ((fun i => gramRun_sg (σ i)) ⬝ᵥ (F *ᵥ fun j => gramRun_sg (τ j))) ^ 2 =
      2 ^ r * ∑ i, (∑ j, F i j * gramRun_sg (τ j)) ^ 2 := fun τ => by
    rw [← normTr_sqsum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => normTr_sqsum _

private theorem normTr_cons {r : ℕ} (f : (Fin (r + 1) → Bool) → ℝ) :
    ∑ σ, f σ = ∑ τ : Fin r → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  rfl

/-- The second and fourth moments of a sum with signs. -/
private theorem normTr_khin {r : ℕ} (a : Fin r → ℂ) :
    (∑ σ : Fin r → Bool, ‖∑ i, a i * (gramRun_sg (σ i) : ℂ)‖ ^ 2 = 2 ^ r * ∑ i, ‖a i‖ ^ 2) ∧
      ∑ σ : Fin r → Bool, ‖∑ i, a i * (gramRun_sg (σ i) : ℂ)‖ ^ 4 ≤
        3 * 2 ^ r * (∑ i, ‖a i‖ ^ 2) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h2, h4⟩ := ih (fun i => a i.succ)
    have hz : ∀ (b : Bool) (τ : Fin r → Bool),
        ∑ i, a i * (gramRun_sg ((Fin.cons b τ : Fin (r + 1) → Bool) i) : ℂ) =
          a 0 * (gramRun_sg b : ℂ) + ∑ i : Fin r, a i.succ * (gramRun_sg (τ i) : ℂ) := by
      intro b τ
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have ht : (gramRun_sg true : ℂ) = 1 := by simp [gramRun_sg]
    have hf : (gramRun_sg false : ℂ) = -1 := by simp [gramRun_sg]
    set A := ‖a 0‖ ^ 2 with hA
    have hpt : ∀ z : ℂ, ‖a 0 * 1 + z‖ ^ 2 + ‖a 0 * (-1) + z‖ ^ 2 = 2 * (A + ‖z‖ ^ 2) ∧
        ‖a 0 * 1 + z‖ ^ 4 + ‖a 0 * (-1) + z‖ ^ 4 ≤
          2 * (A + ‖z‖ ^ 2) ^ 2 + 8 * A * ‖z‖ ^ 2 := by
      intro z
      have e1 : ‖a 0 * 1 + z‖ ^ 2 = A + ‖z‖ ^ 2 + 2 * (a 0 * (starRingEnd ℂ) z).re := by
        rw [mul_one, hA, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
      have e2 : ‖a 0 * (-1) + z‖ ^ 2 = A + ‖z‖ ^ 2 - 2 * (a 0 * (starRingEnd ℂ) z).re := by
        rw [mul_neg_one, hA, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
          Complex.normSq_neg, neg_mul, Complex.neg_re]
        ring
      have hre : (a 0 * (starRingEnd ℂ) z).re ^ 2 ≤ A * ‖z‖ ^ 2 := by
        have h := Complex.abs_re_le_norm (a 0 * (starRingEnd ℂ) z)
        rw [norm_mul, RCLike.norm_conj] at h
        rw [show A * ‖z‖ ^ 2 = (‖a 0‖ * ‖z‖) ^ 2 by rw [hA]; ring, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have h4e : ∀ x : ℂ, ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := fun x => by ring
      constructor
      · rw [e1, e2]
        ring
      · rw [h4e (a 0 * 1 + z), h4e (a 0 * (-1) + z), e1, e2]
        nlinarith
    have hS : ∑ i, ‖a i‖ ^ 2 = A + ∑ i : Fin r, ‖a i.succ‖ ^ 2 := Fin.sum_univ_succ _
    set S' := ∑ i : Fin r, ‖a i.succ‖ ^ 2 with hS'
    have hA0 : 0 ≤ A := sq_nonneg _
    have hS0 : 0 ≤ S' := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
    constructor
    · rw [normTr_cons]
      simp only [hz, ht, hf]
      rw [Finset.sum_congr rfl fun τ _ => (hpt _).1, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, hc, h2, hS, nsmul_eq_mul]
      push_cast
      ring
    · rw [normTr_cons]
      simp only [hz, ht, hf]
      refine (Finset.sum_le_sum fun τ _ => (hpt _).2).trans ?_
      have h5 : ∀ τ : Fin r → Bool,
          2 * (A + ‖∑ i : Fin r, a i.succ * (gramRun_sg (τ i) : ℂ)‖ ^ 2) ^ 2 +
              8 * A * ‖∑ i : Fin r, a i.succ * (gramRun_sg (τ i) : ℂ)‖ ^ 2 =
            2 * A ^ 2 + 12 * A * ‖∑ i : Fin r, a i.succ * (gramRun_sg (τ i) : ℂ)‖ ^ 2 +
              2 * ‖∑ i : Fin r, a i.succ * (gramRun_sg (τ i) : ℂ)‖ ^ 4 := fun τ => by ring
      simp only [h5]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hc, ← Finset.mul_sum,
        ← Finset.mul_sum, h2, hS, nsmul_eq_mul]
      push_cast
      have h2r : (0 : ℝ) ≤ 2 ^ r := by positivity
      rw [pow_succ (2 : ℝ) r]
      nlinarith [mul_nonneg h2r (sq_nonneg A), mul_nonneg h2r (mul_nonneg hA0 hS0),
        mul_nonneg h2r (sq_nonneg S')]

/-! ### Matrix bounds for one step -/

private theorem normTr_S0 {l q : ℕ} [NeZero l] {S₀ : Matrix (Site l) (Fin q) ℝ}
    (h0 : ∀ x i, 0 ≤ S₀ x i) (h1 : ∀ i, ∑ x, S₀ x i = 1) (b : Fin q → ℝ) :
    ∑ x, (S₀ *ᵥ b) x ^ 2 ≤ q * ∑ i, b i ^ 2 := by
  have hle : ∀ x i, S₀ x i ≤ 1 := fun x i => by
    rw [← h1 i]
    exact Finset.single_le_sum (f := fun x => S₀ x i) (fun y _ => h0 y i) (Finset.mem_univ x)
  have hx : ∀ x, (S₀ *ᵥ b) x ^ 2 ≤ q * ∑ i, S₀ x i * b i ^ 2 := by
    intro x
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => S₀ x i * b i) (f := fun i => S₀ x i) (g := fun i => S₀ x i * b i ^ 2)
      (fun i _ => h0 x i) (fun i _ => mul_nonneg (h0 x i) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
    refine h2.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun i _ => mul_nonneg (h0 x i) (sq_nonneg _)))
    exact (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => hle x i).trans (by simp)
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, h1 i, one_mul]

private theorem normTr_colsum {l q r : ℕ} [NeZero l] {S₀ : Matrix (Site l) (Fin q) ℝ}
    (h0 : ∀ x i, 0 ≤ S₀ x i) (h1 : ∀ i, ∑ x, S₀ x i = 1) {D : Matrix (Fin q) (Fin r) ℝ}
    (hD : Dᵀ * D = 1) (j : Fin r) : ∑ a, |(S₀ * D) a j| ≤ q := by
  have h2 : ∀ a, |(S₀ * D) a j| ≤ ∑ i, S₀ a i * 1 := fun a => by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (h0 a i)]
    exact mul_le_mul_of_nonneg_left (normTr_entry hD i j) (h0 a i)
  refine (Finset.sum_le_sum fun a _ => h2 a).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [mul_one, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem normTr_sandwich {ι : Type*} [Fintype ι] {r : ℕ} {U : Matrix ι (Fin r) ℝ}
    {E : Matrix ι ι ℝ} {δ c : ℝ} (hδ : 0 ≤ δ) (hE : ∀ a b, |E a b| ≤ δ)
    (hU : ∀ j, ∑ a, |U a j| ≤ c) (j k : Fin r) : |(Uᵀ * E * U) j k| ≤ c ^ 2 * δ := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun a _ => abs_nonneg (U a j)).trans (hU j)
  have h1 : ∀ b, |(Uᵀ * E) j b| ≤ c * δ := fun b => by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun a => |U a j| * δ) fun a _ => ?_).trans ?_
    · rw [abs_mul, transpose_apply]
      exact mul_le_mul_of_nonneg_left (hE a b) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hU j) hδ
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun b => c * δ * |U b k|) fun b _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 b) (abs_nonneg _)
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hU k) (mul_nonneg hc hδ)).trans_eq (by ring)

private theorem normTr_form {ι : Type*} [Fintype ι] {r : ℕ} (U : Matrix ι (Fin r) ℝ)
    (M : Matrix ι ι ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ ((Uᵀ * M * U) *ᵥ a) = (U *ᵥ a) ⬝ᵥ (M *ᵥ (U *ᵥ a)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-! ### Measurability and integrability -/

private theorem normTr_meas (r : ℕ) :
    Measurable fun M : Matrix (Fin r) (Fin r) ℝ => (M⁻¹).trace := by
  have e : (fun M : Matrix (Fin r) (Fin r) ℝ => (M⁻¹).trace) =
      fun M => (M.det)⁻¹ * M.adjugate.trace := by
    funext M
    rw [Matrix.inv_def, Matrix.trace_smul, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  exact (continuous_id.matrix_det.measurable.inv).mul
    (continuous_id.matrix_adjugate.matrix_trace).measurable

private theorem normTr_int {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {S : Set α} (hS : MeasurableSet S) {r : ℕ} {F : α → Fin r → Fin r → ℝ} (hF : Measurable F)
    {c : ℝ} (hc : ∀ w ∈ S, ∀ i j, |F w i j| ≤ c) {φ : (Fin r → Fin r → ℝ) → ℝ}
    (hφ : Continuous φ) : IntegrableOn (fun w => φ (F w)) S ν := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := fun (_ _ : Fin r) => -c)
    (b := fun (_ _ : Fin r) => c)).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound (hφ.measurable.comp hF).aestronglyMeasurable B ?_
  rw [ae_restrict_iff' hS]
  exact ae_of_all _ fun w hw => hB _
    ⟨fun i j => (abs_le.1 (hc w hw i j)).1, fun i j => (abs_le.1 (hc w hw i j)).2⟩

/-! ### The state at a point of the root domain -/

private theorem normTr_realSym {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
  by_cases h : x = z
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

private theorem normTr_src {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    SrcRoot (stateData' H0 E γ p) := by
  obtain ⟨ν, q, hg⟩ := hp
  have hrf : rootField' H0 E γ p = ν := (rootField_eq' hH hg hγ).2
  have hroot := hg.1
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hRS : RootState (stateData' H0 E γ p) := by
    refine ⟨hβ, one_div_pos.2 hγ, respHam' H0 p.1, E, normTr_realSym hH _, ?_, ?_⟩
    · simp only [stateData']
      rw [hrf]
      exact hroot
    · simp only [stateData', stateG']
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap _ hRS
  obtain ⟨hβ', hm, H, E', -, hν, hG⟩ := hRS
  refine ⟨hm, hβ', fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]
    exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

private theorem normTr_neumann {l : ℕ} [NeZero l] {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ}
    (hq : 0 ≤ q ∧ q < 1) (h : OpNormLe Q q) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ (1 / (1 - q)) := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have key : ∀ v : Site l → ℂ,
      ∑ a, ‖v a‖ ^ 2 ≤ (1 / (1 - q)) ^ 2 * ∑ a, ‖((1 - Q) *ᵥ v) a‖ ^ 2 := by
    intro v
    set x : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 v with hx
    set y : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 ((1 - Q) *ᵥ v) with hy
    set z : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (Q *ᵥ v) with hz
    have hxe : ‖x‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    have hye : ‖y‖ ^ 2 = ∑ a, ‖((1 - Q) *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq y
    have hze : ‖z‖ ^ 2 = ∑ a, ‖(Q *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq z
    have hsum : x = y + z := by
      rw [hx, hy, hz, ← WithLp.toLp_add, sub_mulVec, one_mulVec, sub_add_cancel]
    have h1 : ‖z‖ ≤ q * ‖x‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hq.1 (norm_nonneg _))
      rw [mul_pow, hxe, hze]
      exact h v
    have h2 : ‖x‖ ≤ 1 / (1 - q) * ‖y‖ := by
      have h3 := norm_add_le y z
      rw [← hsum] at h3
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1q]
      nlinarith
    rw [← hxe, ← hye, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := key v
    simp only [hv, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero] at h1
    refine hv0 (funext fun a => ?_)
    have h2 : ‖v a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1
        (le_antisymm h1 (Finset.sum_nonneg fun b _ => sq_nonneg _)) a (Finset.mem_univ a)
    simpa using h2
  refine ⟨hdet, fun b => ?_⟩
  have h1 := key ((1 - Q)⁻¹ *ᵥ b)
  rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1

private theorem normTr_scale {l : ℕ} [NeZero l] (d : RespData l) (c : ℝ) (v : Site l → ℝ) :
    Rq d (realVec (c • v)) = c ^ 2 * Rq d (realVec v) ∧
      Fq d (realVec (c • v)) = c ^ 4 * Fq d (realVec v) := by
  have h : realVec (c • v) = (c : ℂ) • realVec v := by
    funext x
    simp [realVec]
  have h4 : |c| ^ 4 = c ^ 4 := by
    rw [← abs_pow]
    exact abs_of_nonneg (by positivity)
  constructor
  · unfold Rq l2sq
    rw [h, mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  · unfold Fq fourthC
    rw [h, mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, h4,
      mul_div_assoc]

private theorem normTr_Fq4 {l r : ℕ} [NeZero l] (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (U₀ : Matrix (Site l) (Fin r) ℝ) (a b : Fin r → ℝ) :
    Fq d (realVec (U₀ *ᵥ (a + b))) + Fq d (realVec (U₀ *ᵥ (a - b))) ≤
      16 * (Fq d (realVec (U₀ *ᵥ a)) + Fq d (realVec (U₀ *ᵥ b))) := by
  set za := (Rmat d * d.G) *ᵥ realVec (U₀ *ᵥ a) with hza
  set zb := (Rmat d * d.G) *ᵥ realVec (U₀ *ᵥ b) with hzb
  have h1 : (Rmat d * d.G) *ᵥ realVec (U₀ *ᵥ (a + b)) = za + zb := by
    rw [hza, hzb, ← mulVec_add]
    congr 1
    funext x
    simp [realVec, mulVec_add]
  have h2 : (Rmat d * d.G) *ᵥ realVec (U₀ *ᵥ (a - b)) = za - zb := by
    rw [hza, hzb, ← mulVec_sub]
    congr 1
    funext x
    simp [realVec, mulVec_sub]
  have h4 : ∀ (x : ℂ) (y z : ℝ), ‖x‖ ≤ y + z → 0 ≤ y → 0 ≤ z → ‖x‖ ^ 4 ≤ 8 * (y ^ 4 + z ^ 4) := by
    intro x y z h hy0 hz0
    refine (pow_le_pow_left₀ (norm_nonneg _) h 4).trans ?_
    have e1 : (y + z) ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (y - z)]
    have e2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
    nlinarith [sq_nonneg (y ^ 2 - z ^ 2)]
  unfold Fq fourthC
  rw [h1, h2, ← hza, ← hzb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← add_div, ← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (hmass x).le
  have e1 := h4 ((za + zb) x) ‖za x‖ ‖zb x‖ (norm_add_le _ _) (norm_nonneg _) (norm_nonneg _)
  have e2 := h4 ((za - zb) x) ‖za x‖ ‖zb x‖ (norm_sub_le _ _) (norm_nonneg _) (norm_nonneg _)
  linarith

private theorem normTr_Fqsum {l r : ℕ} [NeZero l] (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (U₀ : Matrix (Site l) (Fin r) ℝ) {B : ℝ}
    (hB : ∑ x, (∑ j, ‖srcU d U₀ x j‖ ^ 2) ^ 2 / d.mass x ≤ B) :
    ∑ σ : Fin r → Bool, Fq d (realVec (U₀ *ᵥ fun i => gramRun_sg (σ i))) ≤ 3 * 2 ^ r * B := by
  have h1 : ∀ σ : Fin r → Bool, Fq d (realVec (U₀ *ᵥ fun i => gramRun_sg (σ i))) =
      ∑ x, ‖∑ j, srcU d U₀ x j * (gramRun_sg (σ j) : ℂ)‖ ^ 4 / d.mass x := by
    intro σ
    have h2 : realVec (U₀ *ᵥ fun i => gramRun_sg (σ i)) =
        U₀.map Complex.ofReal *ᵥ fun i => (gramRun_sg (σ i) : ℂ) := by
      funext x
      simp [realVec, mulVec, dotProduct]
    unfold Fq fourthC
    rw [h2, mulVec_mulVec]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h3 : ∀ x, ∑ σ : Fin r → Bool,
      ‖∑ j, srcU d U₀ x j * (gramRun_sg (σ j) : ℂ)‖ ^ 4 / d.mass x ≤
        3 * 2 ^ r * ((∑ j, ‖srcU d U₀ x j‖ ^ 2) ^ 2 / d.mass x) := by
    intro x
    rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (normTr_khin _).2 (hmass x).le
  refine (Finset.sum_le_sum fun x _ => h3 x).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- The resolvent at a gapped root near a root state is Lipschitz in the potential and the time,
with a polynomial constant in the volume. -/
private theorem normTr_lip (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ V : ℝ) (p : (Site l → ℝ) × ℝ)
      (ν₀ : Site l → ℂ), RealSym H0 → 0 < γ → (l : ℝ) ^ 2 ≤ V → 1000 * C₀ ≤ V →
    (remVar γ p.2)⁻¹ ≤ V → IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    Anderson2D.Warm.InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    ∀ (q' : (Site l → ℝ) × ℝ) (q₂ : ℝ) (ν' : Site l → ℂ),
      ‖q'.1 - p.1‖ + |q'.2 - p.2| < V ^ (-38 : ℝ) →
      IsGappedRoot (respHam' H0 q'.1) E (remVar γ q'.2) q₂ ν' → ∀ a b : Site l,
      ‖(fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) ν')⁻¹ a b -
          (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹ a b‖ ≤
        (Cd + 16) * V ^ (A + 2) * (‖q'.1 - p.1‖ + |q'.2 - p.2|) := by
  obtain ⟨Cd, Ad, hCd, hAd, hbase⟩ := baseStep_branch C₀ hC₀
  refine ⟨Cd, Ad, hCd, hAd, ?_⟩
  intro l _ H0 E γ V p ν₀ hH hγ hlV h1000 hβV hroot hInv hcap q' q₂ ν' hnear hg a b
  have hC0 : 0 < C₀ := by linarith
  have hV2 : 2 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  set ρ : ℝ := 1 / (1000 * C₀) * V ^ (-18 : ℝ) with hρ
  have hρ0 : 0 < ρ := mul_pos (by positivity) (Real.rpow_pos_of_pos hV0 _)
  obtain ⟨hbr, hpU, hνp, hstep, -, hder⟩ :=
    hbase l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hInv hcap hρ0 le_rfl
  have h36 : V ^ (-38 : ℝ) ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    have h1 : V ^ (-1 : ℝ) ≤ 1 / (1000 * C₀) := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by positivity) h1000
    have h2 : V ^ (-38 : ℝ) =
        V ^ (-1 : ℝ) * V ^ (-18 : ℝ) * (V ^ (-1 : ℝ) * V ^ (-18 : ℝ)) := by
      rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]
      norm_num
    have h3 : 0 ≤ V ^ (-18 : ℝ) := (Real.rpow_pos_of_pos hV0 _).le
    have h4 : 0 ≤ V ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hV0 _).le
    rw [h2, hρ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) (mul_le_mul_of_nonneg_right h1 h3)
      (mul_nonneg h4 h3) (mul_nonneg (by positivity) h3)
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : 1 / (1000 * C₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h2
    exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos hV0 _).le h1).trans h2
  have hrad : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
    have h2 : ρ ≤ 1 / 2 := hρV.trans (by
      rw [one_div]
      exact inv_anti₀ two_pos hV2)
    have h3 : ρ * ρ ≤ 1 / 2 * 1 := mul_le_mul h2 (h2.trans (by norm_num)) hρ0.le (by norm_num)
    rw [← hρ]
    linarith
  have hbp := (be_prim (U := {x : (Site l → ℝ) × ℝ | ‖x.1 - p.1‖ + |x.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}) (ν := fun x => (baseStep H0 E γ ρ x ν₀).getD 0)
    hH hγ hlV hβV hroot hcap hρV hCd hAd hbr
    (fun x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans_lt (lt_of_lt_of_le hx hrad))
    (fun x hx y => (hstep x hx).2 y) hder).1
  have hq'U : q' ∈ {x : (Site l → ℝ) × ℝ | ‖x.1 - p.1‖ + |x.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} := lt_of_lt_of_le hnear h36
  have hRS := normTr_realSym hH q'.1
  have hνq : (baseStep H0 E γ ρ q' ν₀).getD 0 = ν' :=
    positiveRoot_unique hRS.1 hRS.2 (mul_pos hγ (Real.exp_pos _)) ⟨hg.2.1, hg.2.2.1⟩
      hg.1 hg.2.2.2 (hbr.2.2 q' hq'U)
  have hp' : (baseStep H0 E γ ρ p ν₀).getD 0 = ν₀ := hνp
  obtain ⟨hT0, hcd, hbound⟩ := hbp.cap_G a b
  have hW := be_W (l := l) p (1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun x => baseBranch_G H0 E γ (fun x => (baseStep H0 E γ ρ x ν₀).getD 0) x a b)
    (s := {x : (Site l → ℝ) × ℝ | ‖x.1 - p.1‖ + |x.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}) (C := (Cd + 16) * V ^ (Ad + 2))
    (fun x hx => (hcd.contDiffAt (hbp.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
    (fun x hx => by
      rw [← norm_iteratedFDeriv_one]
      exact hbound x hx 1 (by norm_num)) hW.2.1 hpU hq'U
  simp only [baseBranch_G, hνq, hp'] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (hW.2.2 q') hT0)

set_option maxHeartbeats 1000000 in
-- A long chain of integrals and finite sums in one statement.
/-- The averaging step: from the bounds for each direction to the sup, the mean and the second
moment of the increment of `r⁻¹Tr(1 + Y)⁻¹`, §25.4 [sub:common-path-4]. -/
private theorem normTr_avg {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {S : Set α} (hSm : MeasurableSet S) {r : ℕ} (hr : 1 ≤ r)
    {Y0 : Matrix (Fin r) (Fin r) ℝ} (hY0p : Y0.PosSemidef) {F : α → Matrix (Fin r) (Fin r) ℝ}
    (hFm : Measurable F) (hFsym : ∀ w ∈ S, (F w)ᵀ = F w)
    (hFpsd : ∀ w ∈ S, (Y0 + F w).PosSemidef) {q u V CR B τ : ℝ} (hu2 : 2 ≤ u) (hu8 : u ^ 8 ≤ V)
    (hrq : (r : ℝ) ≤ q) (hqu : q ≤ u) (hCR : 0 < CR) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hFb : ∀ w ∈ S, ∀ j k, |F w j k| ≤ q ^ 2 * (V ^ 7)⁻¹)
    (n Φ : (Fin r → ℝ) → ℝ) (hn0 : ∀ a, 0 ≤ n a) (hnq : ∀ a, n a ≤ q * ∑ j, a j ^ 2)
    (hΦ4 : ∀ a b, Φ (a + b) + Φ (a - b) ≤ 16 * (Φ a + Φ b))
    (hΦ1 : ∑ σ : Fin r → Bool, Φ (fun i => gramRun_sg (σ i)) ≤ 3 * 2 ^ r * (q ^ 2 * B))
    (hΦ2 : ∑ σ : Fin r → Bool, Φ ((1 + Y0)⁻¹ *ᵥ fun i => gramRun_sg (σ i)) ≤
      3 * 2 ^ r * (q ^ 2 * B))
    (hdir : ∀ a : Fin r → ℝ, |∫ w in S, a ⬝ᵥ (F w *ᵥ a) ∂ν| ≤
          τ * (CR / Real.sqrt u * (a ⬝ᵥ (Y0 *ᵥ a)) + (n a + 1) * V⁻¹) ∧
        ∫ w in S, (a ⬝ᵥ (F w *ᵥ a)) ^ 2 ∂ν ≤ τ * (CR / u * Φ a + (n a + 1) ^ 2 * V⁻¹))
    (Δ : α → ℝ)
    (hΔ : ∀ w, Δ w = (((1 + (Y0 + F w))⁻¹).trace - ((1 + Y0)⁻¹).trace) / r) :
    (∀ w ∈ S, |Δ w| ≤ V⁻¹) ∧
      |∫ w in S, Δ w ∂ν| ≤
        τ * ((CR + 30 * (CR * B) + 22) * (1 / Real.sqrt u + q ^ 2 / (r * u))) ∧
      ∫ w in S, Δ w ^ 2 ∂ν ≤ τ * ((CR + 30 * (CR * B) + 22) * (q ^ 2 / ((r : ℝ) ^ 2 * u))) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hu8
  have hV2 : 2 ≤ V := hu2.trans huV
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hCB : 0 ≤ CR * B := mul_nonneg hCR.le hB
  have hq1 : 1 ≤ q := hr1.trans hrq
  have hq0 : 0 ≤ q := by linarith
  have hqV : q ≤ V := hqu.trans huV
  obtain rfl : Δ = fun w => (((1 + (Y0 + F w))⁻¹).trace - ((1 + Y0)⁻¹).trace) / r := funext hΔ
  set Δ : α → ℝ := fun w => (((1 + (Y0 + F w))⁻¹).trace - ((1 + Y0)⁻¹).trace) / r with hΔdef
  set c : ℝ := q ^ 2 * (V ^ 7)⁻¹ with hc
  have hc0 : 0 ≤ c := mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg hV0.le _))
  have hint : ∀ φ : Matrix (Fin r) (Fin r) ℝ → ℝ, Continuous φ →
      IntegrableOn (fun w => φ (F w)) S ν := fun φ hφ =>
    normTr_int hSm (F := fun w => F w) hFm hFb (φ := φ) hφ
  have hQc : ∀ a : Fin r → ℝ, Continuous fun N : Matrix (Fin r) (Fin r) ℝ => a ⬝ᵥ (N *ᵥ a) :=
    fun a => Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
  have hBc : ∀ a b : Fin r → ℝ,
      Continuous fun N : Matrix (Fin r) (Fin r) ℝ => a ⬝ᵥ (N *ᵥ b) :=
    fun a b => Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
  -- the eigenframe of the Gram matrix
  obtain ⟨Vm, hVV, hVV', hYV⟩ := normTr_eig hY0p.1
  set μ : Fin r → ℝ := hY0p.1.eigenvalues with hμdef
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => hY0p.eigenvalues_nonneg k
  set A : Matrix (Fin r) (Fin r) ℝ := (1 + Y0)⁻¹ with hAdef
  have hsand : ∀ d1 d2 : Fin r → ℝ, Vm * diagonal d1 * Vmᵀ * (Vm * diagonal d2 * Vmᵀ) =
      Vm * diagonal (fun k => d1 k * d2 k) * Vmᵀ := by
    intro d1 d2
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vmᵀ Vm, hVV, Matrix.one_mul]
  have hAV : A = Vm * diagonal (fun k => (1 + μ k)⁻¹) * Vmᵀ := by
    have h1 : 1 + Y0 = Vm * diagonal (fun k => 1 + μ k) * Vmᵀ := by
      have h2 : diagonal (fun k => 1 + μ k) = 1 + diagonal μ := by
        rw [← diagonal_one, diagonal_add]
      rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV', ← hYV]
    refine inv_eq_right_inv ?_
    rw [h1, hsand]
    have h3 : (fun k => (1 + μ k) * (1 + μ k)⁻¹) = fun _ => (1 : ℝ) :=
      funext fun k => mul_inv_cancel₀ (by linarith [hμ0 k])
    rw [h3, diagonal_one, Matrix.mul_one, hVV']
  set col : Fin r → Fin r → ℝ := fun k i => Vm i k with hcoldef
  have hkk : ∀ (N : Matrix (Fin r) (Fin r) ℝ) (k : Fin r),
      (Vmᵀ * N * Vm) k k = col k ⬝ᵥ (N *ᵥ col k) := by
    intro N k
    have h1 := normTr_form Vm N (Pi.single k 1)
    rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h1
    exact h1
  have hcolY : ∀ k, col k ⬝ᵥ (Y0 *ᵥ col k) = μ k := fun k => by
    have h1 : Vmᵀ * Y0 * Vm = diagonal μ := by
      rw [hYV]
      simp only [Matrix.mul_assoc]
      rw [hVV, Matrix.mul_one, ← Matrix.mul_assoc Vmᵀ Vm, hVV, Matrix.one_mul]
    rw [← hkk, h1, diagonal_apply_eq]
  have hcol1 : ∀ k, ∑ i, col k i ^ 2 = 1 := fun k => normTr_unitcol hVV k
  have htr : ∀ N : Matrix (Fin r) (Fin r) ℝ,
      (A * N * A).trace = ∑ k, ((1 + μ k)⁻¹) ^ 2 * (col k ⬝ᵥ (N *ᵥ col k)) := by
    intro N
    have h1 : A * A = Vm * diagonal (fun k => ((1 + μ k)⁻¹) ^ 2) * Vmᵀ := by
      rw [hAV, hsand]
      simp only [sq]
    rw [Matrix.trace_mul_cycle, h1, Matrix.mul_assoc (Vm * _) Vmᵀ N,
      Matrix.trace_mul_comm (Vm * _) (Vmᵀ * N), ← Matrix.mul_assoc (Vmᵀ * N), Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diag_apply, mul_diagonal, hkk, mul_comm]
  have hAT : Aᵀ = A := normTr_inv_symm hY0p
  -- the trace term: drift and second moment
  have htrc : Continuous fun N : Matrix (Fin r) (Fin r) ℝ => (A * N * A).trace :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
  have hsqc : Continuous fun N : Matrix (Fin r) (Fin r) ℝ => ∑ i, ∑ j, N i j ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).pow 2
  have hT1 : |∫ w in S, (A * F w * A).trace ∂ν| ≤
      τ * (r * (CR / (4 * Real.sqrt u) + (q + 1) * V⁻¹)) := by
    have e1 : ∫ w in S, (A * F w * A).trace ∂ν =
        ∑ k, ((1 + μ k)⁻¹) ^ 2 * ∫ w in S, col k ⬝ᵥ (F w *ᵥ col k) ∂ν := by
      simp only [htr]
      rw [integral_finsetSum _ fun k _ => (hint _ (hQc (col k))).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hk' : ∀ k, |((1 + μ k)⁻¹) ^ 2 *
          ∫ w in S, col k ⬝ᵥ (F w *ᵥ col k) ∂ν| ≤
        τ * (CR / (4 * Real.sqrt u) + (q + 1) * V⁻¹) := by
      intro k
      set a : ℝ := ((1 + μ k)⁻¹) ^ 2 with ha
      have h1k : 0 < 1 + μ k := by linarith [hμ0 k]
      have ha0 : 0 ≤ a := sq_nonneg _
      have ha1 : a ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2 h1k.le) (inv_le_one_of_one_le₀ (by linarith [hμ0 k]))
      have ha4 : a * μ k ≤ 1 / 4 := by
        rw [ha, inv_pow, inv_mul_le_iff₀ (pow_pos h1k 2)]
        nlinarith [sq_nonneg (1 - μ k)]
      have h1 := (hdir (col k)).1
      rw [hcolY] at h1
      have h2 : n (col k) ≤ q := (hnq (col k)).trans_eq (by rw [hcol1, mul_one])
      rw [abs_mul, abs_of_nonneg ha0]
      refine (mul_le_mul_of_nonneg_left h1 ha0).trans ?_
      have h3 : a * (CR / Real.sqrt u * μ k + (n (col k) + 1) * V⁻¹) ≤
          CR / (4 * Real.sqrt u) + (q + 1) * V⁻¹ := by
        have h4 : CR / Real.sqrt u * (a * μ k) ≤ CR / (4 * Real.sqrt u) := by
          refine (mul_le_mul_of_nonneg_left ha4
            (div_nonneg hCR.le (Real.sqrt_nonneg _))).trans_eq ?_
          ring
        have h5 : a * ((n (col k) + 1) * V⁻¹) ≤ (q + 1) * V⁻¹ := by
          have h6 : 0 ≤ (n (col k) + 1) * V⁻¹ :=
            mul_nonneg (add_nonneg (hn0 _) zero_le_one)
              (inv_nonneg.2 hV0.le)
          refine (mul_le_of_le_one_left h6 ha1).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hV0.le)
        linear_combination h4 + h5
      exact (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left h3 hτ)
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk' k).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrV : (r : ℝ) ^ 2 * V⁻¹ ≤ u⁻¹ := by
    have h1 : (r : ℝ) ^ 2 * u ≤ V := by
      have h2 : (r : ℝ) ≤ u := hrq.trans hqu
      calc (r : ℝ) ^ 2 * u ≤ u ^ 2 * u :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le h2 2) hu0.le
        _ = u ^ 3 := by ring
        _ ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
        _ ≤ V := hu8
    rw [← div_eq_mul_inv, div_le_iff₀ hV0, inv_mul_eq_div, le_div_iff₀ hu0]
    exact h1
  have hqrV : q ^ 2 * (r : ℝ) ^ 2 * V⁻¹ ≤ q ^ 2 / u := by
    rw [mul_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hrV (sq_nonneg _)
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hcard : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
  have hsg : ∀ σ : Fin r → Bool, ∑ j, gramRun_sg (σ j) ^ 2 = r := fun σ => by
    simp [sq, normTr_sg_sq]
  -- the Hilbert-Schmidt norm of the increment
  have hT2 : ∫ w in S, ∑ i, ∑ j, F w i j ^ 2 ∂ν ≤
      τ * ((12 * (CR * B) + 7) * (q ^ 2 / u)) := by
    set sv : (Fin r → Bool) → Fin r → ℝ := fun σ i => gramRun_sg (σ i) with hsv
    have hpol : ∀ σ σ' : Fin r → Bool,
        ∫ w in S, (sv σ ⬝ᵥ (F w *ᵥ sv σ')) ^ 2 ∂ν ≤
          τ * (CR / u * (16 * (Φ (sv σ) + Φ (sv σ'))) +
            50 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) / 8 := by
      intro σ σ'
      have hpt : ∀ w ∈ S, (sv σ ⬝ᵥ (F w *ᵥ sv σ')) ^ 2 ≤
          (((sv σ + sv σ') ⬝ᵥ (F w *ᵥ (sv σ + sv σ'))) ^ 2 +
            ((sv σ - sv σ') ⬝ᵥ (F w *ᵥ (sv σ - sv σ'))) ^ 2) / 8 := by
        intro w hw
        have h1 : sv σ' ⬝ᵥ (F w *ᵥ sv σ) = sv σ ⬝ᵥ (F w *ᵥ sv σ') := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hFsym w hw, dotProduct_comm]
        have h2 : (sv σ + sv σ') ⬝ᵥ (F w *ᵥ (sv σ + sv σ')) -
            (sv σ - sv σ') ⬝ᵥ (F w *ᵥ (sv σ - sv σ')) = 4 * (sv σ ⬝ᵥ (F w *ᵥ sv σ')) := by
          simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
            sub_dotProduct, h1]
          ring
        have h3 : sv σ ⬝ᵥ (F w *ᵥ sv σ') =
            ((sv σ + sv σ') ⬝ᵥ (F w *ᵥ (sv σ + sv σ')) -
              (sv σ - sv σ') ⬝ᵥ (F w *ᵥ (sv σ - sv σ'))) / 4 := by
          rw [h2]
          ring
        rw [h3]
        nlinarith [sq_nonneg ((sv σ + sv σ') ⬝ᵥ (F w *ᵥ (sv σ + sv σ')) +
          (sv σ - sv σ') ⬝ᵥ (F w *ᵥ (sv σ - sv σ')))]
      have hi1 := hint _ ((hQc (sv σ + sv σ')).pow 2)
      have hi2 := hint _ ((hQc (sv σ - sv σ')).pow 2)
      have h4 := setIntegral_mono_on (hint _ ((hBc (sv σ) (sv σ')).pow 2))
        ((hi1.add hi2).div_const 8) hSm hpt
      refine h4.trans ?_
      simp only [Pi.add_apply]
      rw [integral_div, integral_add hi1 hi2]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hbd : ∀ a : Fin r → ℝ, ∑ j, a j ^ 2 ≤ 4 * r →
          ∫ w in S, (a ⬝ᵥ (F w *ᵥ a)) ^ 2 ∂ν ≤
            τ * (CR / u * Φ a + 25 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) := by
        intro a ha
        refine (hdir a).2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hτ)
        have h5 : n a + 1 ≤ 5 * (q * r) := by
          have h6 := (hnq a).trans (mul_le_mul_of_nonneg_left ha hq0)
          nlinarith
        have h7 : 0 ≤ n a + 1 := add_nonneg (hn0 a) zero_le_one
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h7 h5 2)
          (inv_nonneg.2 hV0.le)).trans_eq ?_
        ring
      have hsum : (∑ j, (sv σ + sv σ') j ^ 2) + ∑ j, (sv σ - sv σ') j ^ 2 = 4 * r := by
        rw [← Finset.sum_add_distrib]
        have h5 : ∀ j, (sv σ + sv σ') j ^ 2 + (sv σ - sv σ') j ^ 2 = 4 := fun j => by
          have h6 := normTr_sg_sq (σ j)
          have h7 := normTr_sg_sq (σ' j)
          simp only [Pi.add_apply, Pi.sub_apply, hsv]
          linear_combination 2 * h6 + 2 * h7
        rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have hnn : ∀ a : Fin r → ℝ, 0 ≤ ∑ j, a j ^ 2 :=
        fun a => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have e1 := hbd (sv σ + sv σ') (by linarith [hnn (sv σ - sv σ')])
      have e2 := hbd (sv σ - sv σ') (by linarith [hnn (sv σ + sv σ')])
      have e3 := mul_le_mul_of_nonneg_left (hΦ4 (sv σ) (sv σ')) (div_nonneg hCR.le hu0.le)
      have e4 := mul_le_mul_of_nonneg_left e3 hτ
      linear_combination e1 + e2 + e4
    have e1 : ∀ w, ∑ i, ∑ j, F w i j ^ 2 = (2 ^ r * 2 ^ r)⁻¹ *
        ∑ σ : Fin r → Bool, ∑ σ' : Fin r → Bool, (sv σ ⬝ᵥ (F w *ᵥ sv σ')) ^ 2 := fun w => by
      rw [normTr_hs, ← mul_assoc, inv_mul_cancel₀ (mul_pos h2r h2r).ne', one_mul]
    have hi : ∀ σ σ' : Fin r → Bool,
        IntegrableOn (fun w => (sv σ ⬝ᵥ (F w *ᵥ sv σ')) ^ 2) S ν :=
      fun σ σ' => hint _ ((hBc (sv σ) (sv σ')).pow 2)
    simp only [e1]
    rw [integral_const_mul, inv_mul_le_iff₀ (mul_pos h2r h2r),
      integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun σ' _ => hi σ σ',
      Finset.sum_congr rfl fun σ _ => integral_finsetSum _ fun σ' _ => hi σ σ']
    refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ => hpol σ σ').trans ?_
    have e2 : ∑ σ : Fin r → Bool, ∑ σ' : Fin r → Bool,
          τ * (CR / u * (16 * (Φ (sv σ) + Φ (sv σ'))) +
            50 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) / 8 =
        τ / 8 * (CR / u * 16 * (2 * (2 ^ r * ∑ σ : Fin r → Bool, Φ (sv σ))) +
          50 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹) * (2 ^ r * 2 ^ r)) := by
      have e3 : ∀ σ σ' : Fin r → Bool, τ * (CR / u * (16 * (Φ (sv σ) + Φ (sv σ'))) +
            50 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) / 8 =
          τ / 8 * (CR / u * 16) * Φ (sv σ) + τ / 8 * (CR / u * 16) * Φ (sv σ') +
            τ / 8 * (50 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) := fun σ σ' => by ring
      simp only [e3, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast
      ring
    rw [e2]
    have e4 : CR / u * 16 * (2 * (2 ^ r * ∑ σ : Fin r → Bool, Φ (sv σ))) ≤
        CR / u * 16 * (2 * (2 ^ r * (3 * 2 ^ r * (q ^ 2 * B)))) := by
      have h5 : 0 ≤ CR / u * 16 := mul_nonneg (div_nonneg hCR.le hu0.le) (by norm_num)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hΦ1 h2r.le) two_pos.le) h5
    have e5 : CR / u * 16 * (2 * (2 ^ r * (3 * 2 ^ r * (q ^ 2 * B)))) =
        2 ^ r * 2 ^ r * (96 * (CR * B) * (q ^ 2 / u)) := by
      ring
    have e6 : 50 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹) * (2 ^ r * 2 ^ r) ≤
        2 ^ r * 2 ^ r * (50 * (q ^ 2 / u)) := by
      rw [mul_comm (2 ^ r * 2 ^ r : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqrV (by norm_num))
        (mul_pos h2r h2r).le
    refine (mul_le_mul_of_nonneg_left (add_le_add (e4.trans_eq e5) e6)
      (div_nonneg hτ (by norm_num))).trans ?_
    have h6 : 0 ≤ τ * (2 ^ r * 2 ^ r) * (q ^ 2 / u) :=
      mul_nonneg (mul_nonneg hτ (mul_pos h2r h2r).le) (div_nonneg (sq_nonneg _) hu0.le)
    linear_combination (3 / 4 : ℝ) * h6
  -- the second moment of the trace term
  have hT3 : ∫ w in S, (A * F w * A).trace ^ 2 ∂ν ≤
      τ * ((3 * (CR * B) + 4) * (q ^ 2 / u)) := by
    set sv : (Fin r → Bool) → Fin r → ℝ := fun σ i => gramRun_sg (σ i) with hsv
    have hQA : ∀ (N : Matrix (Fin r) (Fin r) ℝ) (σ : Fin r → Bool),
        sv σ ⬝ᵥ ((A * N * A) *ᵥ sv σ) = (A *ᵥ sv σ) ⬝ᵥ (N *ᵥ (A *ᵥ sv σ)) := by
      intro N σ
      have h1 := normTr_form A N (sv σ)
      rwa [hAT] at h1
    have hpt : ∀ w, (A * F w * A).trace ^ 2 ≤ (2 ^ r)⁻¹ *
        ∑ σ : Fin r → Bool, ((A *ᵥ sv σ) ⬝ᵥ (F w *ᵥ (A *ᵥ sv σ))) ^ 2 := by
      intro w
      have h1 := normTr_quad (A * F w * A)
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r → Bool)))
        (f := fun σ => sv σ ⬝ᵥ ((A * F w * A) *ᵥ sv σ))
      rw [h1, hcard] at h2
      simp only [hQA] at h2
      push_cast at h2
      rw [le_inv_mul_iff₀ h2r]
      refine le_of_mul_le_mul_left ?_ h2r
      linear_combination h2
    have hi : ∀ σ : Fin r → Bool, IntegrableOn
        (fun w => ((A *ᵥ sv σ) ⬝ᵥ (F w *ᵥ (A *ᵥ sv σ))) ^ 2) S ν :=
      fun σ => hint _ ((hQc (A *ᵥ sv σ)).pow 2)
    have h3 := setIntegral_mono_on (hint _ (htrc.pow 2))
      ((integrable_finsetSum _ fun σ _ => hi σ).const_mul _) hSm fun w _ => hpt w
    refine h3.trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hi σ, inv_mul_le_iff₀ h2r]
    have h4 : ∀ σ : Fin r → Bool,
        ∫ w in S, ((A *ᵥ sv σ) ⬝ᵥ (F w *ᵥ (A *ᵥ sv σ))) ^ 2 ∂ν ≤
          τ * (CR / u * Φ (A *ᵥ sv σ) + 4 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) := by
      intro σ
      refine (hdir (A *ᵥ sv σ)).2.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) hτ)
      have h5 : n (A *ᵥ sv σ) + 1 ≤ 2 * (q * r) := by
        have h6 : ∑ j, (A *ᵥ sv σ) j ^ 2 ≤ r :=
          (normTr_contract hY0p (sv σ)).trans_eq (hsg σ)
        have h7 := (hnq (A *ᵥ sv σ)).trans (mul_le_mul_of_nonneg_left h6 hq0)
        nlinarith
      have h8 : 0 ≤ n (A *ᵥ sv σ) + 1 := add_nonneg (hn0 _) zero_le_one
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h8 h5 2)
        (inv_nonneg.2 hV0.le)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun σ _ => h4 σ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard,
      nsmul_eq_mul]
    push_cast
    have h10 := mul_le_mul_of_nonneg_left hΦ2 (div_nonneg hCR.le hu0.le)
    have h11 : CR / u * (3 * 2 ^ r * (q ^ 2 * B)) = 2 ^ r * (3 * (CR * B) * (q ^ 2 / u)) := by
      ring
    have h12 : (2 : ℝ) ^ r * (4 * (q ^ 2 * (r : ℝ) ^ 2 * V⁻¹)) ≤
        2 ^ r * (4 * (q ^ 2 / u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqrV (by norm_num)) h2r.le
    have h13 := mul_le_mul_of_nonneg_left (add_le_add (h10.trans_eq h11) h12) hτ
    linear_combination h13
  -- the increment of the trace at one draw
  have hcard' : (r : ℝ) ≠ 0 := hr0.ne'
  have hrem : ∀ w ∈ S, |r * Δ w + (A * F w * A).trace| ≤ ∑ i, ∑ j, F w i j ^ 2 := by
    intro w hw
    have h2 := trace_inverse_step (Y := Y0) (F := F w) hY0p (hFpsd w hw)
    have h3 : r * Δ w = ((1 + (Y0 + F w))⁻¹).trace - A.trace := by
      change (r : ℝ) * ((((1 + (Y0 + F w))⁻¹).trace - A.trace) / r) = _
      field_simp
    rw [h3]
    exact h2
  have hsq1 : ∀ w ∈ S, ∑ i, ∑ j, F w i j ^ 2 ≤ (r : ℝ) ^ 2 * c ^ 2 := by
    intro w hw
    have h1 : ∀ i j, F w i j ^ 2 ≤ c ^ 2 := fun i j => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb w hw i j) 2
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htrb : ∀ w ∈ S, |(A * F w * A).trace| ≤ (r : ℝ) ^ 3 * c := by
    intro w hw
    have h1 : ∀ i, |(A * F w * A) i i| ≤ (r : ℝ) ^ 2 * c := by
      intro i
      rw [Matrix.mul_apply]
      have h2 : ∀ j, |(A * F w) i j| ≤ r * c := by
        intro j
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => c) fun k _ => ?_).trans_eq (by simp)
        rw [abs_mul]
        exact (mul_le_mul (normTr_inv_entry hY0p i k) (hFb w hw k j) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul c)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (r : ℝ) * c) fun j _ => ?_).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      rw [abs_mul]
      exact (mul_le_mul (h2 j) (normTr_inv_entry hY0p j i) (abs_nonneg _)
        (mul_nonneg hr0.le hc0)).trans_eq (mul_one _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrV' : (r : ℝ) ≤ V := hrq.trans hqV
  have hsqle : (r : ℝ) ^ 2 * c ^ 2 ≤ (V ^ 8)⁻¹ := by
    have h1 : (r : ℝ) ^ 2 * q ^ 4 ≤ V ^ 6 :=
      calc (r : ℝ) ^ 2 * q ^ 4 ≤ V ^ 2 * V ^ 4 :=
            mul_le_mul (pow_le_pow_left₀ hr0.le hrV' 2)
              (pow_le_pow_left₀ hq0 hqV 4) (by positivity) (by positivity)
        _ = V ^ 6 := by ring
    have h2 : (r : ℝ) ^ 2 * c ^ 2 = (r : ℝ) ^ 2 * q ^ 4 * (V ^ 14)⁻¹ := by
      rw [hc, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
      ring
    have h3 : V ^ 6 * (V ^ 14)⁻¹ = (V ^ 8)⁻¹ := by
      field_simp
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (pow_nonneg hV0.le _))
  have hsqle1 : (V ^ 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV1)
  have hΔb : ∀ w ∈ S, |Δ w| ≤ V⁻¹ := by
    intro w hw
    have h1 := (hrem w hw).trans (hsq1 w hw)
    have h2 := htrb w hw
    have h3 : (r : ℝ) * |Δ w| ≤ (r : ℝ) ^ 2 * c ^ 2 + (r : ℝ) ^ 3 * c := by
      have h4 := abs_sub_abs_le_abs_add ((r : ℝ) * Δ w) (A * F w * A).trace
      rw [abs_mul, abs_of_pos hr0] at h4
      linarith
    have h5 : |Δ w| ≤ (r : ℝ) * c ^ 2 + (r : ℝ) ^ 2 * c := by
      refine le_of_mul_le_mul_left (h3.trans_eq ?_) hr0
      ring
    have h6 : (r : ℝ) * c ^ 2 ≤ (V ^ 8)⁻¹ := by
      refine le_trans ?_ hsqle
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h7 : (r : ℝ) ^ 2 * c ≤ (V ^ 3)⁻¹ := by
      have h8 : (r : ℝ) ^ 2 * q ^ 2 ≤ V ^ 4 :=
        calc (r : ℝ) ^ 2 * q ^ 2 ≤ V ^ 2 * V ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hr0.le hrV' 2)
                (pow_le_pow_left₀ hq0 hqV 2) (by positivity) (by positivity)
          _ = V ^ 4 := by ring
      have h9 : V ^ 4 * (V ^ 7)⁻¹ = (V ^ 3)⁻¹ := by field_simp
      rw [hc, ← mul_assoc, ← h9]
      exact mul_le_mul_of_nonneg_right h8 (inv_nonneg.2 (pow_nonneg hV0.le _))
    have h10 : (V ^ 8)⁻¹ + (V ^ 3)⁻¹ ≤ V⁻¹ := by
      have h11 : (V ^ 8)⁻¹ ≤ (V ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hV0 _) (pow_le_pow_right₀ hV1 (by norm_num))
      have h12 : (V ^ 3)⁻¹ * 2 ≤ V⁻¹ := by
        have h13 : (V ^ 3)⁻¹ = V⁻¹ * (V ^ 2)⁻¹ := by
          rw [← mul_inv]
          congr 1
          ring
        have h14 : (V ^ 2)⁻¹ * 2 ≤ 1 := by
          rw [inv_mul_le_iff₀ (pow_pos hV0 _)]
          nlinarith
        rw [h13, mul_assoc]
        exact mul_le_of_le_one_right (inv_nonneg.2 hV0.le) h14
      linarith
    linarith
  have hΔm : Measurable Δ := by
    have h1 : Measurable fun M : Matrix (Fin r) (Fin r) ℝ => ((1 + (Y0 + M))⁻¹).trace :=
      (normTr_meas r).comp
        (continuous_const.add (continuous_const.add continuous_id)).measurable
    exact ((h1.comp hFm).sub measurable_const).div_const (r : ℝ)
  have hΔi : IntegrableOn Δ S ν := by
    refine Integrable.of_bound hΔm.aestronglyMeasurable V⁻¹ ?_
    rw [ae_restrict_iff' hSm]
    exact ae_of_all _ hΔb
  have hΔ2i : IntegrableOn (fun w => Δ w ^ 2) S ν := by
    refine Integrable.of_bound (hΔm.pow_const 2).aestronglyMeasurable (V⁻¹ ^ 2) ?_
    rw [ae_restrict_iff' hSm]
    refine ae_of_all _ fun w hw => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΔb w hw) 2
  have htri := hint _ htrc
  have htr2i := hint _ (htrc.pow 2)
  have hsqi := hint _ hsqc
  have hqu0 : 0 ≤ q ^ 2 / u := div_nonneg (sq_nonneg _) hu0.le
  refine ⟨hΔb, ?_, ?_⟩
  · have hremi : IntegrableOn (fun w => r * Δ w + (A * F w * A).trace) S ν :=
      (hΔi.const_mul _).add htri
    have h1 : |∫ w in S, (r * Δ w + (A * F w * A).trace) ∂ν| ≤
        τ * ((12 * (CR * B) + 7) * (q ^ 2 / u)) := by
      refine (abs_integral_le_integral_abs).trans ?_
      exact (setIntegral_mono_on hremi.abs hsqi hSm hrem).trans hT2
    rw [integral_add (hΔi.const_mul _) htri, integral_const_mul] at h1
    have h2 : (r : ℝ) * |∫ w in S, Δ w ∂ν| ≤
        τ * ((12 * (CR * B) + 7) * (q ^ 2 / u)) +
          τ * (r * (CR / (4 * Real.sqrt u) + (q + 1) * V⁻¹)) := by
      have h3 := abs_sub_abs_le_abs_add ((r : ℝ) * ∫ w in S, Δ w ∂ν)
        (∫ w in S, (A * F w * A).trace ∂ν)
      rw [abs_mul, abs_of_pos hr0] at h3
      linarith
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
    have h4 : (q + 1) * V⁻¹ ≤ 1 / Real.sqrt u := by
      have h5 : (q + 1) * u ≤ V := by
        have h6 : q + 1 ≤ 2 * u := by linarith
        calc (q + 1) * u ≤ 2 * u * u := mul_le_mul_of_nonneg_right h6 hu0.le
          _ ≤ u * u * u :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu2 hu0.le) hu0.le
          _ = u ^ 3 := by ring
          _ ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
          _ ≤ V := hu8
      have h7 : (q + 1) * V⁻¹ ≤ 1 / u := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 hu0, one_mul]
        exact h5
      have h8 : Real.sqrt u ≤ u := by
        rw [Real.sqrt_le_iff]
        exact ⟨hu0.le, by nlinarith⟩
      exact h7.trans (one_div_le_one_div_of_le hsu h8)
    have h9 : |∫ w in S, Δ w ∂ν| ≤
        τ * ((12 * (CR * B) + 7) * (q ^ 2 / (r * u)) +
          (CR / 4 + 1) * (1 / Real.sqrt u)) := by
      refine le_of_mul_le_mul_left (h2.trans ?_) hr0
      have h10 : (r : ℝ) * (q ^ 2 / (r * u)) = q ^ 2 / u := by
        field_simp
      have h11 : CR / (4 * Real.sqrt u) = CR / 4 * (1 / Real.sqrt u) := by ring
      have h12 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hτ hr0.le)
      rw [h11]
      linear_combination h12 - τ * (12 * (CR * B) + 7) * h10
    refine h9.trans (mul_le_mul_of_nonneg_left ?_ hτ)
    have h13 : 0 ≤ q ^ 2 / (r * u) :=
      div_nonneg (sq_nonneg _) (mul_nonneg hr0.le hu0.le)
    have h14 : 0 ≤ 1 / Real.sqrt u := one_div_nonneg.2 hsu.le
    have h15 := mul_le_mul_of_nonneg_right
      (show 12 * (CR * B) + 7 ≤ CR + 30 * (CR * B) + 22 by linarith [hCR.le]) h13
    have h16 := mul_le_mul_of_nonneg_right
      (show CR / 4 + 1 ≤ CR + 30 * (CR * B) + 22 by linarith [hCR.le]) h14
    linear_combination h15 + h16
  · have hpt : ∀ w ∈ S, Δ w ^ 2 ≤
        2 / (r : ℝ) ^ 2 * ((A * F w * A).trace ^ 2 + ∑ i, ∑ j, F w i j ^ 2) := by
      intro w hw
      have h1 := hrem w hw
      have h2 := (hsq1 w hw).trans (hsqle.trans hsqle1)
      have h3 : (r * Δ w + (A * F w * A).trace) ^ 2 ≤ ∑ i, ∑ j, F w i j ^ 2 := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
        rw [sq]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) h2
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr0 2)]
      nlinarith [sq_nonneg (r * Δ w + 2 * (A * F w * A).trace)]
    have h4 := setIntegral_mono_on hΔ2i ((htr2i.add hsqi).const_mul _) hSm hpt
    refine h4.trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add htr2i hsqi]
    refine (mul_le_mul_of_nonneg_left (add_le_add hT3 hT2)
      (div_nonneg two_pos.le (sq_nonneg _))).trans ?_
    have h5 : 2 / (r : ℝ) ^ 2 * (τ * ((3 * (CR * B) + 4) * (q ^ 2 / u)) +
          τ * ((12 * (CR * B) + 7) * (q ^ 2 / u))) =
        τ * ((30 * (CR * B) + 22) * (q ^ 2 / ((r : ℝ) ^ 2 * u))) := by
      field_simp
      ring
    rw [h5]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hCR.le]) ?_) hτ
    exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hu0.le)

set_option maxHeartbeats 1000000 in
-- A long chain of integrals and finite sums in one statement.
/-- One step of the grid for the normalized trace, §25.4 [sub:common-path-4]: the drift is at most
`C(u^{−1/2} + q²/(ru))` and the bracket at most `Cq²/(r²u)` when `y` lies between two constants. -/
theorem normTr_move (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ Y : ℝ) (hY : 1 ≤ Y) :
    ∃ C Ag ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (l q r : ℕ) [NeZero l] (u h E T e b : ℝ) (m₀ : ℂ) (H0 : Matrix (Site l) (Site l) ℂ)
      (Z : Site l → ℝ) (s s' : ℝ) (S₀ : Matrix (Site l) (Fin q) ℝ) (D : Matrix (Fin q) (Fin r) ℝ),
      NatScale ε l u h E T → BaseMat H0 κ ((l : ℝ) ^ 2) → ProbList u S₀ → 1 ≤ r → Dᵀ * D = 1 →
      -(2 * Real.log h) ≤ s → s < s' → s' ≤ T - 2 * Real.log h →
      s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) → (Z, s) ∈ rootDomain' H0 E (1 / u) →
      StateGood p m₀ e b (stateData' H0 E (1 / u) (Z, s)) → b ≤ T →
      let d := stateData' H0 E (1 / u) (Z, s)
      let v := remVar (1 / u) s - remVar (1 / u) s'
      let X : (Site l → ℝ) → RespData l := fun w =>
        stateData' H0 E (1 / u) (Z + Real.sqrt v • w, s')
      let I : ((Site l → ℝ) → ℝ) → ℝ := fun f =>
        ∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator f w ∂stdGauss (Site l)
      (∀ x, Y⁻¹ ≤ d.y x ∧ d.y x ≤ Y) →
      (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)),
          |normTr (X w) S₀ D - normTr d S₀ D| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
        |I (fun w => normTr (X w) S₀ D - normTr d S₀ D)| ≤
          (s' - s) * (C * (1 / Real.sqrt u + (q : ℝ) ^ 2 / (r * u))) ∧
        I (fun w => (normTr (X w) S₀ D - normTr d S₀ D) ^ 2) ≤
          (s' - s) * (C * ((q : ℝ) ^ 2 / ((r : ℝ) ^ 2 * u))) := by
  obtain ⟨CR, u₀, hCR, hrate⟩ := dirRate_good p hp hq hk
  obtain ⟨AgD, εD, hεD, hmove⟩ := dirMove_good p hp hq hk κ
  have h1q : 0 < 1 - p.q := by linarith [hq.2]
  set C₀ : ℝ := 1 / (1 - p.q) with hC₀def
  have hC₀ : 1 ≤ C₀ := by
    rw [hC₀def, le_div_iff₀ h1q]
    linarith [hq.1]
  obtain ⟨Cd, Ad, hCd, hAd, hbase⟩ := normTr_lip C₀ hC₀
  set K : ℝ := max (p.O.K 0) 0 with hKdef
  set M : ℝ := CR * K * Y ^ 2 with hMdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hM0 : 0 ≤ M := by positivity
  set big : ℝ := |u₀| + 2 * (Cd + 16) + 1000 * C₀ + 2 with hbig
  have hbig0 : 0 < big := by
    have := abs_nonneg u₀
    rw [hbig]
    linarith
  refine ⟨CR + 30 * M + 22, max AgD (max (3 * (Ad + 12)) 96), min (min εD 1) big⁻¹,
    by positivity, lt_min (lt_min hεD one_pos) (inv_pos.2 hbig0), ?_⟩
  intro l q r _ u h E T e b m₀ H0 Z s s' S₀ D hN hB hS₀ hr hD hs hss hs' hmesh hmem hgood hbT
    d v X I hy
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  -- the scales
  have hε0 : 0 < min (min εD 1) big⁻¹ := lt_min (lt_min hεD one_pos) (inv_pos.2 hbig0)
  have hubig : big ≤ u := by
    have h1 : 1 / big⁻¹ ≤ 1 / min (min εD 1) big⁻¹ :=
      one_div_le_one_div_of_le hε0 (min_le_right _ _)
    rw [one_div, inv_inv] at h1
    exact h1.trans hN.large
  have hu2 : 2 ≤ u := by
    have := abs_nonneg u₀
    linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left hε0).1 (hlog0.trans hN.log_small)
  have huT : u ≤ Real.exp T := by
    refine (Real.log_le_iff_le_exp hu0).1 (hN.log_small.trans ?_)
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hT0).trans_eq
      (one_mul T)
  have hN' : NatScale εD l u h E T := by
    have hle : min (min εD 1) big⁻¹ ≤ εD := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨hN.base, (one_div_le_one_div_of_le hε0 hle).trans hN.large,
      hN.log_small.trans (mul_le_mul_of_nonneg_right hle hT0),
      hN.clock.trans (mul_le_mul_of_nonneg_right hle hu0.le), hN.side⟩
  have hh0 : 0 < h := hN.base.mesh.1
  have hh1 : h ≤ 1 := hN.base.mesh.2
  have h8 : Real.exp (8 * T) ≤ h ^ 2 * V := by
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hN.side.1 2
    rw [← Real.exp_natCast_mul, mul_pow] at h2
    calc Real.exp (8 * T) = Real.exp ((2 : ℕ) * (4 * T)) := by
          congr 1
          push_cast
          ring
      _ ≤ _ := h2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  have h8V : Real.exp (8 * T) ≤ V :=
    h8.trans (mul_le_of_le_one_left hV0.le (pow_le_one₀ hh0.le hh1))
  have hu8 : u ^ 8 ≤ V := by
    refine (pow_le_pow_left₀ hu0.le huT 8).trans ?_
    rw [← Real.exp_natCast_mul]
    exact_mod_cast h8V
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hu8
  have hbigV : big ≤ V := hubig.trans huV
  have hV2 : 2 ≤ V := hu2.trans huV
  have hs0 : 0 ≤ s := by
    have := Real.log_nonpos hh0.le hh1
    linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hH : RealSym H0 := hB.1
  have hβ : 0 < remVar (1 / u) s := mul_pos hγ (Real.exp_pos _)
  have hβV : (remVar (1 / u) s)⁻¹ ≤ V := by
    have h1 : (remVar (1 / u) s)⁻¹ = u * Real.exp s := by
      rw [remVar, mul_inv, one_div, inv_inv, ← Real.exp_neg, neg_neg]
    have h2 : Real.exp s ≤ Real.exp T * (h ^ 2)⁻¹ := by
      have h3 : Real.exp (-(2 * Real.log h)) = (h ^ 2)⁻¹ := by
        rw [Real.exp_neg, show 2 * Real.log h = Real.log (h ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      rw [← h3, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : u * Real.exp s ≤ Real.exp (8 * T) * (h ^ 2)⁻¹ := by
      refine (mul_le_mul huT h2 (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
        (inv_nonneg.2 (sq_nonneg _))
    rw [h1]
    refine h4.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [h8, mul_comm V (h ^ 2)]
  -- the step
  have hv0 : 0 < v := by
    have h1 : Real.exp (-s') < Real.exp (-s) := Real.exp_lt_exp.2 (by linarith)
    have h2 := mul_lt_mul_of_pos_left h1 hγ
    exact sub_pos.2 h2
  have hvs : v ≤ s' - s := by
    have h1 : v = 1 / u * Real.exp (-s) * (1 - Real.exp (-(s' - s))) := by
      have h2 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change remVar (1 / u) s - remVar (1 / u) s' = _
      unfold remVar
      rw [h2]
      ring
    have h3 : 1 - Real.exp (-(s' - s)) ≤ s' - s := by
      linarith [Real.add_one_le_exp (-(s' - s))]
    have h4 : 1 / u * Real.exp (-s) ≤ 1 := by
      have h6 : 1 / u ≤ 1 := by
        rw [div_le_one hu0]
        exact hu1
      exact (mul_le_mul h6 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
        zero_le_one).trans_eq (one_mul 1)
    have h5 : 0 ≤ 1 - Real.exp (-(s' - s)) := by
      have := Real.exp_le_one_iff.2 (show -(s' - s) ≤ 0 by linarith)
      linarith
    rw [h1]
    exact (mul_le_of_le_one_left h5 h4).trans h3
  have hmesh' : s' - s ≤ V ^ (-AgD) := hmesh.trans
    (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hA96 : (96 : ℝ) ≤ max AgD (max (3 * (Ad + 12)) 96) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hAAd : 3 * (Ad + 12) ≤ max AgD (max (3 * (Ad + 12)) 96) :=
    (le_max_left _ _).trans (le_max_right _ _)
  set Ag : ℝ := max AgD (max (3 * (Ad + 12)) 96) with hAg
  have hss1 : s' - s ≤ 1 := hmesh.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  set S : Set (Site l → ℝ) := gaussFreezeSet (v ^ (-(1 / 12) : ℝ)) with hSdef
  have hSm : MeasurableSet S := by
    have h1 : S = ⋂ y, {w : Site l → ℝ | |w y| ≤ v ^ (-(1 / 12) : ℝ)} := by
      ext w
      simp [hSdef, gaussFreezeSet]
    rw [h1]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (measurable_pi_apply y).norm measurable_const
  have hγP : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  -- the state and the draws
  have hsrc : SrcRoot d := normTr_src hH hγ hmem
  have hdm : d.m = u := one_div_one_div u
  have hmv := fun (v₀ : Site l → ℝ) (hv₀ : ∑ x, v₀ x ^ 2 ≤ 1) =>
    hmove l u h E T e b m₀ H0 Z v₀ s s' hN' hB hs hss hs' hmesh' hmem hgood hbT hv₀
  have hmemw : ∀ w ∈ S, (Z + Real.sqrt v • w, s') ∈ rootDomain' H0 E (1 / u) := fun w hw =>
    ((hmv 0 (by simp)).1 w hw).1
  have hsrcw : ∀ w ∈ S, SrcRoot (X w) := fun w hw => normTr_src hH hγ (hmemw w hw)
  -- the increment of the resolvent
  have hGm : Measurable fun w : Site l → ℝ =>
      stateG' H0 E (1 / u) (Z + Real.sqrt v • w, s') :=
    (rootField_smooth' (l := l) E (1 / u) hγ).2.2.comp
      (f := fun w : Site l → ℝ =>
        ((⟨H0, hH⟩ : {H // RealSym H}), (Z + Real.sqrt v • w, s')))
      (measurable_const.prodMk
        (by fun_prop : Measurable fun w : Site l → ℝ => (Z + Real.sqrt v • w, s')))
  have hΔG : ∀ w ∈ S, ∀ a₁ a₂ : Site l, ‖(X w).G a₁ a₂ - d.G a₁ a₂‖ ≤ (V ^ 7)⁻¹ := by
    obtain ⟨ν₁, q₁, hg⟩ := id hmem
    have hrf : rootField' H0 E (1 / u) (Z, s) = ν₁ := (rootField_eq' (p := (Z, s)) hH hg hγ).2
    have hbd : branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₁) (Z, s) = d := by
      simp only [d, branchData', stateData', stateG', hrf]
    have hyd : ∀ x, 0 < d.y x := hsrc.2.2.1
    have hhd : 0 < d.h := div_pos hsrc.2.1 hsrc.1
    have hInv : Anderson2D.Warm.InvBound
        (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₁) (Z, s)) C₀ := by
      rw [hbd]
      exact (Anderson2D.Evol.invBound_iff_opNormLe d C₀ hhd hyd).2 (normTr_neumann hq hgood.gap)
    have hcap : FieldCap (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₁) (Z, s)) V := by
      rw [hbd]
      intro x
      have h1 := hgood.cap x x
      have hpos : 0 < 2 + (‖d.G x x‖ + 1 / d.y x) := by
        have := hyd x
        positivity
      have h2 := (Real.log_le_iff_le_exp hpos).1 h1
      have h3 : Real.exp b ≤ V := (Real.exp_le_exp.2 (hbT.trans (by linarith))).trans h8V
      have h4 : d.ν x = d.G x x := hsrc.2.2.2.1 x
      change 2 + (‖d.G x x‖ + 1 / d.y x) ≤ Real.exp b at h2
      rw [h4]
      linarith
    have h1000 : 1000 * C₀ ≤ V := by
      refine le_trans ?_ hbigV
      have := abs_nonneg u₀
      rw [hbig]
      linarith
    intro w hw a₁ a₂
    set δ1 : ℝ := (s' - s) ^ (5 / 12 : ℝ) with hδ1
    have hss0 : 0 < s' - s := by linarith
    have hδ1V : δ1 ≤ V ^ (-(5 * Ag / 12)) := by
      have h1 := Real.rpow_le_rpow hss0.le hmesh (show (0 : ℝ) ≤ 5 / 12 by norm_num)
      rw [← Real.rpow_mul hV0.le] at h1
      refine h1.trans_eq ?_
      congr 1
      ring
    have hδ1a : δ1 ≤ V ^ (-(Ad + 12)) :=
      hδ1V.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
    have hδ1b : δ1 ≤ V ^ (-40 : ℝ) :=
      hδ1V.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
    have hsδ : s' - s ≤ δ1 := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hss0 hss1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h1
    have hw1 : ‖Real.sqrt v • w‖ ≤ δ1 := by
      have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := Real.rpow_nonneg hv0.le _
      have h1 : ‖w‖ ≤ v ^ (-(1 / 12) : ℝ) :=
        (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
          rw [Real.norm_eq_abs]
          exact hw y
      have h2 : Real.sqrt v * v ^ (-(1 / 12) : ℝ) = v ^ (5 / 12 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
        norm_num
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v)]
      refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg v)).trans ?_
      rw [h2]
      exact Real.rpow_le_rpow hv0.le hvs (by norm_num)
    have hsum : ‖(Z + Real.sqrt v • w) - Z‖ + |s' - s| ≤ 2 * δ1 := by
      rw [add_sub_cancel_left, abs_of_pos hss0]
      linarith
    have hnear : ‖(Z + Real.sqrt v • w) - Z‖ + |s' - s| < V ^ (-38 : ℝ) := by
      refine lt_of_le_of_lt hsum ?_
      have h1 : V ^ (-38 : ℝ) = V ^ (-40 : ℝ) * V ^ 2 := by
        rw [← Real.rpow_natCast V 2, ← Real.rpow_add hV0]
        norm_num
      have h2 : 2 < V ^ 2 := by nlinarith
      have h3 : 0 < V ^ (-40 : ℝ) := Real.rpow_pos_of_pos hV0 _
      calc 2 * δ1 ≤ V ^ (-40 : ℝ) * 2 := by linarith
        _ < V ^ (-40 : ℝ) * V ^ 2 := mul_lt_mul_of_pos_left h2 h3
        _ = V ^ (-38 : ℝ) := h1.symm
    obtain ⟨ν', q₂, hg'⟩ := id (hmemw w hw)
    have hrf' : rootField' H0 E (1 / u) (Z + Real.sqrt v • w, s') = ν' :=
      (rootField_eq' (p := (Z + Real.sqrt v • w, s')) hH hg' hγ).2
    have hG1 : (X w).G = (fieldPencil (respHam' H0 (Z + Real.sqrt v • w)) E
        (remVar (1 / u) s') ν')⁻¹ := by
      simp only [X, stateData', stateG', hrf']
    have hG0 : d.G = (fieldPencil (respHam' H0 Z) E (remVar (1 / u) s) ν₁)⁻¹ := by
      simp only [d, stateData', stateG', hrf]
    have hlip := hbase l H0 E (1 / u) V (Z, s) ν₁ hH hγ le_rfl h1000 hβV hg.1 hInv hcap
      (Z + Real.sqrt v • w, s') q₂ ν' hnear hg' a₁ a₂
    rw [hG1, hG0]
    refine hlip.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hV0 _).le)).trans ?_)
    have h1 : (Cd + 16) * V ^ (Ad + 2) * (2 * δ1) ≤ 2 * (Cd + 16) * V ^ (-10 : ℝ) := by
      have h2 : V ^ (-10 : ℝ) = V ^ (Ad + 2) * V ^ (-(Ad + 12)) := by
        rw [← Real.rpow_add hV0]
        congr 1
        ring
      have h3 : 0 ≤ (Cd + 16) * V ^ (Ad + 2) :=
        mul_nonneg (by linarith) (Real.rpow_pos_of_pos hV0 _).le
      rw [h2]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ1a two_pos.le) h3).trans_eq
        (by ring)
    have h4 : 2 * (Cd + 16) ≤ V := by
      refine le_trans ?_ hbigV
      have := abs_nonneg u₀
      rw [hbig]
      linarith
    have h5 : V * V ^ (-10 : ℝ) = (V ^ 9)⁻¹ := by
      rw [← Real.rpow_natCast V 9, ← Real.rpow_neg hV0.le]
      nth_rewrite 1 [← Real.rpow_one V]
      rw [← Real.rpow_add hV0]
      norm_num
    refine h1.trans ((mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hV0 _).le).trans ?_)
    rw [h5]
    exact inv_anti₀ (pow_pos hV0 _) (pow_le_pow_right₀ hV1 (by norm_num))
  -- the compressed Gram matrix and its increment
  set U₀ : Matrix (Site l) (Fin r) ℝ := S₀ * D with hU₀
  set Y0 : Matrix (Fin r) (Fin r) ℝ := srcGram d U₀ with hY0
  set F : (Site l → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun w => srcGram (X w) U₀ - Y0 with hF
  have hFe : ∀ w, F w = U₀ᵀ * ((X w).G.map Complex.im - d.G.map Complex.im) * U₀ := fun w => by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hS₀.1
  have hqu : (q : ℝ) ≤ u := hS₀.2.1.trans
    ((Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans_eq (Real.rpow_one u))
  have hqV : (q : ℝ) ≤ V := hqu.trans huV
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast normTr_le_q hD
  have hcol : ∀ j, ∑ a, |U₀ a j| ≤ q := normTr_colsum hS₀.2.2.1 hS₀.2.2.2 hD
  have hn2 : ∀ a : Fin r → ℝ, ∑ x, (U₀ *ᵥ a) x ^ 2 ≤ q * ∑ j, a j ^ 2 := fun a => by
    rw [hU₀, ← mulVec_mulVec, ← normTr_iso hD a]
    exact normTr_S0 hS₀.2.2.1 hS₀.2.2.2 _
  set c : ℝ := (q : ℝ) ^ 2 * (V ^ 7)⁻¹ with hc
  have hc0 : 0 ≤ c := mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg hV0.le _))
  have hFb : ∀ w ∈ S, ∀ j k, |F w j k| ≤ c := by
    intro w hw j k
    rw [hFe]
    refine normTr_sandwich (inv_nonneg.2 (pow_nonneg hV0.le _)) (fun a b => ?_) hcol j k
    rw [Matrix.sub_apply, map_apply, map_apply, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hΔG w hw a b)
  have hcont : Continuous fun G : Matrix (Site l) (Site l) ℂ => U₀ᵀ * G.map Complex.im * U₀ :=
    (continuous_const.matrix_mul (continuous_id.matrix_map Complex.continuous_im)).matrix_mul
      continuous_const
  have hFm : Measurable F := (hcont.sub (continuous_const (y := Y0))).measurable.comp hGm
  have hint : ∀ φ : Matrix (Fin r) (Fin r) ℝ → ℝ, Continuous φ →
      IntegrableOn (fun w => φ (F w)) S (stdGauss (Site l)) := fun φ hφ =>
    normTr_int hSm (F := fun w => F w) hFm hFb (φ := φ) hφ
  have hQc : ∀ a : Fin r → ℝ, Continuous fun N : Matrix (Fin r) (Fin r) ℝ => a ⬝ᵥ (N *ᵥ a) :=
    fun a => Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
  have hBc : ∀ a b : Fin r → ℝ,
      Continuous fun N : Matrix (Fin r) (Fin r) ℝ => a ⬝ᵥ (N *ᵥ b) :=
    fun a b => Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
  have hward : ∀ w ∈ S, ∀ a : Fin r → ℝ,
      a ⬝ᵥ (F w *ᵥ a) = Rq (X w) (realVec (U₀ *ᵥ a)) - Rq d (realVec (U₀ *ᵥ a)) := by
    intro w hw a
    rw [normTr_ward (hsrcw w hw), normTr_ward hsrc, hFe, normTr_form, sub_mulVec, dotProduct_sub]
  have hwardY : ∀ a : Fin r → ℝ, a ⬝ᵥ (Y0 *ᵥ a) = Rq d (realVec (U₀ *ᵥ a)) := fun a => by
    rw [normTr_ward hsrc, ← normTr_form]
    rfl
  -- one direction
  have hu₀ : u₀ ≤ d.m := by
    rw [hdm]
    linarith [le_abs_self u₀]
  have hdh0 : 0 < d.h := div_pos hsrc.2.1 hsrc.1
  have hell : 1 / 4 ≤ ellOf d := by
    have h1 : d.h ≤ 1 := by
      change remVar (1 / u) s / d.m ≤ 1
      rw [hdm, div_le_one hu0]
      refine le_trans ?_ hu1
      have h2 : 1 / u ≤ 1 := by
        rw [div_le_one hu0]
        exact hu1
      exact (mul_le_mul h2 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
        zero_le_one).trans_eq (one_mul 1)
    have h3 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 h1
    have h4 : 1 ≤ ellOf d := by
      unfold ellOf
      rw [le_div_iff₀ (Real.sqrt_pos.2 hdh0), one_mul]
      exact h3
    linarith
  have hVr : V ^ (-(1 : ℝ)) = V⁻¹ := Real.rpow_neg_one V
  have hss0 : 0 ≤ s' - s := by linarith
  have hdir : ∀ a : Fin r → ℝ,
      |∫ w in S, a ⬝ᵥ (F w *ᵥ a) ∂stdGauss (Site l)| ≤ (s' - s) *
          (CR / Real.sqrt u * (a ⬝ᵥ (Y0 *ᵥ a)) + ((∑ x, (U₀ *ᵥ a) x ^ 2) + 1) * V⁻¹) ∧
        ∫ w in S, (a ⬝ᵥ (F w *ᵥ a)) ^ 2 ∂stdGauss (Site l) ≤ (s' - s) *
          (CR / u * Fq d (realVec (U₀ *ᵥ a)) + ((∑ x, (U₀ *ᵥ a) x ^ 2) + 1) ^ 2 * V⁻¹) := by
    intro a
    set ξ : Site l → ℝ := U₀ *ᵥ a with hξdef
    set n2 : ℝ := ∑ x, ξ x ^ 2 with hn2def
    have hn20 : 0 ≤ n2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set t : ℝ := Real.sqrt (n2 + 1) with htdef
    have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
    have ht2 : t ^ 2 = n2 + 1 := Real.sq_sqrt (by linarith)
    have ht4 : t ^ 4 = (n2 + 1) ^ 2 := by rw [← ht2]; ring
    set v₀ : Site l → ℝ := t⁻¹ • ξ with hv₀def
    have hv₀ : ∑ x, v₀ x ^ 2 ≤ 1 := by
      have h1 : ∑ x, v₀ x ^ 2 = (t ^ 2)⁻¹ * n2 := by
        rw [hn2def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hv₀def, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
      rw [h1, ht2, inv_mul_le_iff₀ (by linarith)]
      linarith
    have hξ : ξ = t • v₀ := (smul_inv_smul₀ ht0.ne' ξ).symm
    have hmv0 := hmv v₀ hv₀
    have h1 : |(∫ w in S, (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) ∂stdGauss (Site l)) -
        (s' - s) * rateA d (realVec v₀)| ≤ (s' - s) * V ^ (-(1 : ℝ)) := by
      rw [← integral_indicator hSm]
      exact hmv0.2.1
    have h2 : |(∫ w in S, (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) ^ 2 ∂stdGauss (Site l)) -
        (s' - s) * brA d (realVec v₀)| ≤ (s' - s) * V ^ (-(1 : ℝ)) := by
      rw [← integral_indicator hSm]
      exact hmv0.2.2.1
    have hr' := hrate l d m₀ e b v₀ hsrc hu₀ hell hgood
    have hra : |rateA d (realVec v₀)| ≤ CR / Real.sqrt u * Rq d (realVec v₀) := by
      have h3 := hr'.1
      rwa [hdm] at h3
    have hbra : brA d (realVec v₀) ≤ CR / u * Fq d (realVec v₀) := by
      have h3 := hr'.2.1
      rwa [hdm] at h3
    have hR : Rq d (realVec ξ) = t ^ 2 * Rq d (realVec v₀) := by
      rw [hξ]
      exact (normTr_scale d t v₀).1
    have hFq : Fq d (realVec ξ) = t ^ 4 * Fq d (realVec v₀) := by
      rw [hξ]
      exact (normTr_scale d t v₀).2
    have hpt : ∀ w ∈ S, a ⬝ᵥ (F w *ᵥ a) =
        t ^ 2 * (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) := by
      intro w hw
      rw [hward w hw a, ← hξdef, hξ, (normTr_scale (X w) t v₀).1, (normTr_scale d t v₀).1]
      ring
    constructor
    · have e1 : ∫ w in S, a ⬝ᵥ (F w *ᵥ a) ∂stdGauss (Site l) = t ^ 2 *
          ∫ w in S, (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) ∂stdGauss (Site l) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hSm hpt
      set J := ∫ w in S, (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) ∂stdGauss (Site l)
      have h3 : |J| ≤ (s' - s) * (CR / Real.sqrt u * Rq d (realVec v₀) + V⁻¹) := by
        have h4 := abs_sub_abs_le_abs_sub J ((s' - s) * rateA d (realVec v₀))
        rw [abs_mul, abs_of_nonneg hss0] at h4
        rw [hVr] at h1
        have h5 := mul_le_mul_of_nonneg_left hra hss0
        linarith
      rw [e1, abs_mul, abs_of_nonneg (sq_nonneg t), hwardY, ← hξdef, hR, ← ht2]
      refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)).trans_eq ?_
      ring
    · have e1 : ∫ w in S, (a ⬝ᵥ (F w *ᵥ a)) ^ 2 ∂stdGauss (Site l) = t ^ 4 *
          ∫ w in S, (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) ^ 2 ∂stdGauss (Site l) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hSm fun w hw => ?_
        simp only [hpt w hw]
        ring
      set J := ∫ w in S, (Rq (X w) (realVec v₀) - Rq d (realVec v₀)) ^ 2 ∂stdGauss (Site l)
      have h3 : J ≤ (s' - s) * (CR / u * Fq d (realVec v₀) + V⁻¹) := by
        have h4 := (le_abs_self _).trans h2
        rw [hVr] at h4
        have h5 := mul_le_mul_of_nonneg_left hbra hss0
        linarith
      rw [e1, hFq, ← ht4]
      refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg ht0.le 4)).trans_eq ?_
      ring
  have hY0p : Y0.PosSemidef := normTr_gpsd hsrc U₀
  -- the fourth norms of the columns
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos hdh0 (pow_pos (hsrc.2.2.1 x) 2)
  set Φ : (Fin r → ℝ) → ℝ := fun a => Fq d (realVec (U₀ *ᵥ a)) with hΦdef
  have hFq4 : ∀ a b : Fin r → ℝ, Φ (a + b) + Φ (a - b) ≤ 16 * (Φ a + Φ b) := fun a b =>
    normTr_Fq4 d hmass U₀ a b
  have hΦ : ∀ D' : Matrix (Fin q) (Fin r) ℝ, (∀ a, ∑ i, (D' *ᵥ a) i ^ 2 ≤ ∑ j, a j ^ 2) →
      ∑ σ : Fin r → Bool, Fq d (realVec ((S₀ * D') *ᵥ fun i => gramRun_sg (σ i))) ≤
        3 * 2 ^ r * ((q : ℝ) ^ 2 * (K * Y ^ 2)) := by
    intro D' hD'
    refine normTr_Fqsum d hmass (S₀ * D') ?_
    have h4 := gram_jensen (d := d) (Y := Y) hsrc.1 hsrc.2.1
      (fun x => ⟨hsrc.2.2.1 x, (hy x).2⟩) (normTr_sym hsrc) hS₀.2.2.1 hS₀.2.2.2 hD'
    refine h4.trans ?_
    have h5 : d.J 0 ≤ K := (hgood.moments 0 hp).trans (le_max_left _ _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) (sq_nonneg _)
  have hFsym : ∀ w ∈ S, (F w)ᵀ = F w := by
    intro w hw
    have h1 := (normTr_gpsd (hsrcw w hw) U₀).1.sub hY0p.1
    have h2 := h1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hFpsd : ∀ w ∈ S, (Y0 + F w).PosSemidef := by
    intro w hw
    have h1 : Y0 + F w = srcGram (X w) U₀ := add_sub_cancel _ _
    rw [h1]
    exact normTr_gpsd (hsrcw w hw) U₀
  have hΔ : ∀ w, normTr (X w) S₀ D - normTr d S₀ D =
      (((1 + (Y0 + F w))⁻¹).trace - ((1 + Y0)⁻¹).trace) / r := by
    intro w
    have h1 : Y0 + F w = srcGram (X w) U₀ := add_sub_cancel _ _
    rw [h1, sub_div]
    rfl
  have hΦ1 : ∑ σ : Fin r → Bool, Φ (fun i => gramRun_sg (σ i)) ≤
      3 * 2 ^ r * ((q : ℝ) ^ 2 * (K * Y ^ 2)) := hΦ D fun a => (normTr_iso hD a).le
  have hΦ2 : ∑ σ : Fin r → Bool, Φ ((1 + Y0)⁻¹ *ᵥ fun i => gramRun_sg (σ i)) ≤
      3 * 2 ^ r * ((q : ℝ) ^ 2 * (K * Y ^ 2)) := by
    have h1 : ∀ σ : Fin r → Bool, Φ ((1 + Y0)⁻¹ *ᵥ fun i => gramRun_sg (σ i)) =
        Fq d (realVec ((S₀ * (D * (1 + Y0)⁻¹)) *ᵥ fun i => gramRun_sg (σ i))) := fun σ => by
      simp only [hΦdef, hU₀, mulVec_mulVec, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun σ _ => h1 σ]
    refine hΦ (D * (1 + Y0)⁻¹) fun a => ?_
    rw [← mulVec_mulVec, normTr_iso hD]
    exact normTr_contract hY0p a
  have h := normTr_avg (ν := stdGauss (Site l)) hSm hr hY0p (F := F) hFm hFsym hFpsd
    (q := (q : ℝ)) (u := u) (V := V) (CR := CR) (B := K * Y ^ 2) (τ := s' - s) hu2 hu8 hrq hqu
    hCR (mul_nonneg hK0 (sq_nonneg Y)) hss0 hFb (fun a => ∑ x, (U₀ *ᵥ a) x ^ 2) Φ
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hn2 hFq4 hΦ1 hΦ2 hdir _ hΔ
  have hI : ∀ f : (Site l → ℝ) → ℝ, I f = ∫ w in S, f w ∂stdGauss (Site l) := fun f =>
    integral_indicator hSm
  have hCM : CR + 30 * M + 22 = CR + 30 * (CR * (K * Y ^ 2)) + 22 := by
    rw [hMdef]
    ring
  rw [hI, hI, hVr, hCM]
  exact h

/-! ### The prefix: eigenvalue counts, the maximal inequality and the draws -/

/-- Compression by an isometry does not increase the number of large eigenvalues. -/
private theorem normTr_eigcount {q r : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.IsHermitian)
    {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1) (hN : (Dᵀ * M * D).IsHermitian) (t : ℝ) :
    Fintype.card {i // t ≤ hN.eigenvalues i} ≤ Fintype.card {i // t ≤ hM.eigenvalues i} := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨V, hVV, hVV', hMV⟩ := normTr_eig hM
  obtain ⟨W, hWW, -, hNW⟩ := normTr_eig hN
  set lam : Fin q → ℝ := hM.eigenvalues with hlam
  set μ : Fin r → ℝ := hN.eigenvalues with hμ
  set E : Matrix (Fin q) (Fin r) ℝ := Vᵀ * D * W with hE
  let T : ({i // t ≤ μ i} → ℝ) →ₗ[ℝ] ({i // t ≤ lam i} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).comp
      ((Matrix.mulVecLin E).comp (Function.ExtendByZero.linearMap ℝ ℝ Subtype.val))
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨β, hβ, hβ0⟩ := (Submodule.ne_bot_iff _).1 hker
  set v : Fin r → ℝ := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : {i // t ≤ μ i} → Fin r) β
    with hv
  set c : Fin q → ℝ := E *ᵥ v with hcdef
  have hv1 : ∀ i : {i // t ≤ μ i}, v i.val = β i := fun i =>
    Subtype.val_injective.extend_apply β (0 : Fin r → ℝ) i
  have hv0 : ∀ i, ¬t ≤ μ i → v i = 0 := fun i hi =>
    Function.extend_apply' β (0 : Fin r → ℝ) i fun ⟨j, hj⟩ => hi (hj ▸ j.property)
  have hc0 : ∀ i, t ≤ lam i → c i = 0 := fun i hi => congrFun (LinearMap.mem_ker.1 hβ) ⟨i, hi⟩
  have hEE : Eᵀ * E = 1 := by
    rw [hE, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hVV', Matrix.one_mul, ← Matrix.mul_assoc Dᵀ, hD, Matrix.one_mul,
      hWW]
  have hED : Eᵀ * diagonal lam * E = diagonal μ := by
    have h1 : Eᵀ * diagonal lam * E = Wᵀ * (Dᵀ * (V * diagonal lam * Vᵀ) * D) * W := by
      rw [hE, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [h1, ← hMV, hNW]
    simp only [Matrix.mul_assoc]
    rw [hWW, Matrix.mul_one, ← Matrix.mul_assoc Wᵀ W, hWW, Matrix.one_mul]
  have hcc : ∑ i, c i ^ 2 = ∑ j, v j ^ 2 := normTr_iso hEE v
  have hform : ∑ j, μ j * v j ^ 2 = ∑ i, lam i * c i ^ 2 := by
    have h1 := normTr_form E (diagonal lam) v
    rw [hED, ← hcdef] at h1
    have h2 : v ⬝ᵥ (diagonal μ *ᵥ v) = ∑ j, μ j * v j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mulVec_diagonal]; ring
    have h3 : c ⬝ᵥ (diagonal lam *ᵥ c) = ∑ i, lam i * c i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    rw [← h2, ← h3, h1]
  have hlow : t * ∑ j, v j ^ 2 ≤ ∑ j, μ j * v j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : t ≤ μ j
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · simp [hv0 j hj]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hβ0
  have hpos : 0 < ∑ i, c i ^ 2 := hcc ▸
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j.val, Finset.mem_univ _, by rw [hv1]; exact sq_pos_of_ne_zero hj⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hi0 : c i ≠ 0 := fun h0 => hi (by rw [h0]; ring)
  rw [hform, ← hcc, Finset.mul_sum] at hlow
  refine hlow.not_gt (Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩)
  · by_cases hk : t ≤ lam k
    · simp [hc0 k hk]
    · exact mul_le_mul_of_nonneg_right (le_of_not_ge hk) (sq_nonneg _)
  · exact mul_lt_mul_of_pos_right (not_le.1 fun hk => hi0 (hc0 i hk)) (sq_pos_of_ne_zero hi0)

/-- A one-sided maximal inequality for increments that are centred on the past and bounded, on an
event of the initial past. -/
private theorem normTr_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Δ : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (B t x : ℝ)
    (K : ℕ) (hΔ : ∀ j, Measurable[𝓕 (j + 1)] (Δ j)) (hB : ∀ j ω, |Δ j ω| ≤ B) (ht : 0 ≤ t)
    (htB : t * B ≤ 1) (hσ : ∀ j, 0 ≤ σ j) (h0 : ∀ j, P[Δ j | 𝓕 j] =ᵐ[P] 0)
    (h2 : ∀ j, P[fun ω => Δ j ω ^ 2 | 𝓕 j] ≤ᵐ[P] fun _ => σ j)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    P.real (A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω}) ≤
      Real.exp (-(t * x) + t ^ 2 * ∑ i ∈ Finset.range K, σ i) * P.real A := by
  set Z : ℕ → Ω → ℝ := fun j ω => A.indicator (fun _ => (1 : ℝ)) ω *
    Real.exp (t * (∑ i ∈ Finset.range j, Δ i ω) - t ^ 2 * ∑ i ∈ Finset.range j, σ i) with hZ
  have hAm : MeasurableSet A := 𝓕.le 0 _ hA
  have hΔm : ∀ j, Measurable (Δ j) := fun j => (hΔ j).mono (𝓕.le _) le_rfl
  have hZm : ∀ j, Measurable[𝓕 j] (Z j) := by
    intro j
    have h1 : Measurable[𝓕 j] (fun ω => ∑ i ∈ Finset.range j, Δ i ω) :=
      Finset.measurable_sum _ fun i hi =>
        (hΔ i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl
    have h3 : MeasurableSet[𝓕 j] A := 𝓕.mono (Nat.zero_le j) _ hA
    exact (measurable_const.indicator h3).mul
      (Real.measurable_exp.comp ((h1.const_mul t).sub measurable_const))
  have hnn : ∀ j ω, 0 ≤ Z j ω := fun j ω =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Real.exp_pos _).le
  have hZb : ∀ j ω, ‖Z j ω‖ ≤ Real.exp (t * (j * B)) := by
    intro j ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn j ω)]
    have h1 : ∑ i ∈ Finset.range j, Δ i ω ≤ j * B :=
      (Finset.sum_le_sum (g := fun _ => B) fun i _ => (le_abs_self _).trans (hB i ω)).trans_eq
        (by simp)
    have h3 : 0 ≤ t ^ 2 * ∑ i ∈ Finset.range j, σ i :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hσ i)
    have h4 : A.indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    exact (mul_le_of_le_one_left (Real.exp_pos _).le h4).trans
      (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left h1 ht]))
  have hZi : ∀ j, Integrable (Z j) P := fun j =>
    Integrable.of_bound ((hZm j).mono (𝓕.le j) le_rfl).aestronglyMeasurable _
      (ae_of_all _ (hZb j))
  have hstep : ∀ j, P[Z (j + 1) | 𝓕 j] ≤ᵐ[P] Z j := by
    intro j
    set f : Ω → ℝ := fun ω => Z j ω * Real.exp (-(t ^ 2 * σ j)) with hf
    set G : Ω → ℝ := fun ω => Real.exp (t * Δ j ω) with hG
    have hfg : Z (j + 1) = f * G := by
      funext ω
      simp only [hZ, hf, hG, Pi.mul_apply, Finset.sum_range_succ]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    have htΔ : ∀ ω, |t * Δ j ω| ≤ 1 := fun ω => by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hB j ω) ht).trans htB
    have hGi : Integrable G P := by
      refine Integrable.of_bound ((hΔm j).const_mul t).exp.aestronglyMeasurable (Real.exp 1)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (htΔ ω))
    have hΔi : Integrable (Δ j) P :=
      Integrable.of_bound (hΔm j).aestronglyMeasurable B (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact hB j ω)
    have hΔ2 : Integrable (fun ω => Δ j ω ^ 2) P :=
      Integrable.of_bound ((hΔm j).pow_const 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB j ω) 2)
    have hfm : StronglyMeasurable[𝓕 j] f := ((hZm j).mul_const _).stronglyMeasurable
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hfm (hfg ▸ hZi (j + 1)) hGi
    have hquad : P[G | 𝓕 j] ≤ᵐ[P] fun _ => Real.exp (t ^ 2 * σ j) := by
      set L : Ω → ℝ := (fun _ => (1 : ℝ)) + (t • Δ j + t ^ 2 • fun ω => Δ j ω ^ 2) with hL
      have hLi : Integrable L P := (integrable_const _).add ((hΔi.smul t).add (hΔ2.smul _))
      have h3 : G ≤ᵐ[P] L := ae_of_all _ fun ω => by
        have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (htΔ ω))).2
        simp only [hG, hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_pow] at h4
        linarith
      have h5 := condExp_mono (m := 𝓕 j) hGi hLi h3
      have h6 := condExp_add (μ := P) (integrable_const (1 : ℝ))
        ((hΔi.smul t).add (hΔ2.smul (t ^ 2))) (𝓕 j)
      have h7 := condExp_add (μ := P) (hΔi.smul t) (hΔ2.smul (t ^ 2)) (𝓕 j)
      have h8 := condExp_smul (μ := P) t (Δ j) (𝓕 j)
      have h9 := condExp_smul (μ := P) (t ^ 2) (fun ω => Δ j ω ^ 2) (𝓕 j)
      filter_upwards [h5, h6, h7, h8, h9, h0 j, h2 j] with ω e5 e6 e7 e8 e9 e0 e2
      rw [condExp_const (𝓕.le j)] at e6
      refine e5.trans ?_
      rw [hL, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, e0, Pi.zero_apply, mul_zero, zero_add]
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg t)]
    rw [hfg]
    filter_upwards [h1, hquad] with ω e1 e2
    rw [e1, Pi.mul_apply]
    refine (mul_le_mul_of_nonneg_left e2
      (mul_nonneg (hnn j ω) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsuper : Supermartingale Z 𝓕 P :=
    supermartingale_nat (fun j => (hZm j).stronglyMeasurable) hZi hstep
  set y : ℝ := Real.exp (t * x - t ^ 2 * ∑ i ∈ Finset.range K, σ i) with hy
  have hv := Anderson2D.Grid.ville_supermartingale 𝓕 Z hsuper hnn K y (Real.exp_pos _)
  have hZ0 : ∫ ω, Z 0 ω ∂P = P.real A := by
    have h1 : Z 0 = A.indicator 1 := by
      funext ω
      simp only [hZ, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, Real.exp_zero,
        mul_one]
      rfl
    rw [h1, integral_indicator_one hAm]
  have hsub : A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω} ⊆ {ω | ∃ j ≤ K, y ≤ Z j ω} := by
    rintro ω ⟨hω, J, hJ, hx⟩
    refine ⟨J, hJ, ?_⟩
    simp only [hZ, hy, Set.indicator_of_mem hω, one_mul]
    have h1 : ∑ i ∈ Finset.range J, σ i ≤ ∑ i ∈ Finset.range K, σ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ) fun i _ _ => hσ i
    exact Real.exp_le_exp.2
      (by linarith [mul_le_mul_of_nonneg_left hx ht,
        mul_le_mul_of_nonneg_left h1 (sq_nonneg t)])
  refine (measureReal_mono hsub).trans (hv.trans_eq ?_)
  rw [hZ0, hy, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  congr 2
  ring

/-- The draw leaves the box of side `x` with probability at most `2|ι|e^{−x²/2}`. -/
private theorem normTr_gtail {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 ≤ x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤
      Fintype.card ι * (2 * Real.exp (-x ^ 2 / 2)) := by
  have hP : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have h1d : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | x < |t|} ≤
      2 * Real.exp (-x ^ 2 / 2) := by
    have hmgf : ∀ t : ℝ, ProbabilityTheory.mgf (fun s : ℝ => s)
        (ProbabilityTheory.gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := fun t => by
      simp [ProbabilityTheory.mgf_gaussianReal (p := ProbabilityTheory.gaussianReal 0 1)
        (X := fun s : ℝ => s) (μ := 0) (v := 1) ProbabilityTheory.HasLaw.id]
    have hup : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | x ≤ id t} ≤
        Real.exp (-x ^ 2 / 2) := by
      refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf x hx
        (ProbabilityTheory.integrable_exp_mul_gaussianReal x)).trans_eq ?_
      rw [hmgf, ← Real.exp_add]
      ring_nf
    have hlo : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | id t ≤ -x} ≤
        Real.exp (-x ^ 2 / 2) := by
      refine (ProbabilityTheory.measure_le_le_exp_mul_mgf (-x) (neg_nonpos.2 hx)
        (ProbabilityTheory.integrable_exp_mul_gaussianReal (-x))).trans_eq ?_
      rw [hmgf, ← Real.exp_add]
      ring_nf
    have hsub : {t : ℝ | x < |t|} ⊆ {t : ℝ | x ≤ id t} ∪ {t : ℝ | id t ≤ -x} := by
      intro t (ht : x < |t|)
      rcases lt_abs.1 ht with h | h
      · exact Or.inl h.le
      · exact Or.inr (show t ≤ -x by linarith)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  have hunion : (gaussFreezeSet (ι := ι) x)ᶜ = ⋃ y : ι, {w : ι → ℝ | x < |w y|} := by
    ext w
    simp [gaussFreezeSet]
  have h2 : ∀ y : ι, (stdGauss ι).real {w : ι → ℝ | x < |w y|} ≤ 2 * Real.exp (-x ^ 2 / 2) := by
    intro y
    have hsite : MeasurePreserving (fun w : ι → ℝ => w y) (stdGauss ι)
        (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) y
    have hS : MeasurableSet {t : ℝ | x < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine le_trans (le_of_eq ?_) h1d
    exact congrArg ENNReal.toReal (hsite.measure_preimage hS.nullMeasurableSet)
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun y _ => h2 y).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A draw of a later step is independent of an event of the past. -/
private theorem normTr_indep {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) {A : Set (GridSpace ι n Ωs)} (hA : MeasurableSet[gridPast k] A)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (gridMeasure P).real (A ∩ {ω | ω.2.1 k ∈ S}) =
      (stdGauss ι).real S * (gridMeasure P).real A := by
  have hγ : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
    unfold gridMeasure
    infer_instance
  have hAm : MeasurableSet A := gridPast_le _ _ hA
  set Y : GridSpace ι n Ωs → ℝ := A.indicator fun _ => 1 with hY
  set f : ℝ → (ι → ℝ) → ℝ := fun a w => a * S.indicator (fun _ => (1 : ℝ)) w with hf
  have hYm : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact measurable_const.indicator hA
  have hfm : Measurable (Function.uncurry f) :=
    measurable_fst.mul ((measurable_const.indicator hS).comp measurable_snd)
  have hdraw : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hind : (fun ω => f (Y ω) (ω.2.1 k)) =
      (A ∩ {ω | ω.2.1 k ∈ S}).indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω.2.1 k ∈ S <;> simp [hf, hY, h1, h2]
  have hm2 : MeasurableSet (A ∩ {ω | ω.2.1 k ∈ S}) := hAm.inter (hdraw hS)
  have hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    rw [hind]
    exact (integrable_const _).indicator hm2
  have h := grid_freeze P k Y hYm f hfm hint
  have h1 := integral_congr_ae h
  rw [integral_condExp (gridPast_le _), hind] at h1
  have h2 : ∀ ω, ∫ w, f (Y ω) w ∂stdGauss ι = (stdGauss ι).real S * Y ω := fun ω => by
    simp only [hf]
    rw [integral_const_mul, mul_comm]
    congr 1
    exact integral_indicator_one hS
  simp only [h2] at h1
  rw [integral_const_mul, hY] at h1
  rw [integral_indicator (hm2), integral_indicator hAm] at h1
  simpa using h1

/-- The thresholds on `u` of the short prefix. -/
private theorem normTr_thresh {Cm c' Kv lam : ℝ} (hlam : 0 < lam) :
    ∃ u₂ : ℝ, 10 ≤ u₂ ∧ ∀ u : ℝ, u₂ ≤ u →
      20 * Cm * Real.log u * (1 / Real.sqrt u + 2 * (1 + Real.log u) * u ^ (-(0.02 : ℝ)) / c') ≤
          lam ∧
        (1 + Real.log u) ^ 4 ≤ u / 2 ∧ 8 * Kv / lam ^ 2 ≤ Real.log u := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (0.01 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h4 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have n1 : Filter.Tendsto (fun x : ℝ => x ^ (-(0.01 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have n4 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hF : Filter.Tendsto (fun x : ℝ => 20 * Cm * (Real.log x / x ^ (1 / 2 : ℝ)) +
      40 * Cm / c' * (Real.log x / x ^ (0.01 : ℝ) *
        (x ^ (-(0.01 : ℝ)) + Real.log x / x ^ (0.01 : ℝ)))) Filter.atTop (nhds 0) := by
    have := (h2.const_mul (20 * Cm)).add ((h1.mul (n1.add h1)).const_mul (40 * Cm / c'))
    simpa using this
  have hG : Filter.Tendsto (fun x : ℝ => (x ^ (-(1 / 4 : ℝ)) + Real.log x / x ^ (1 / 4 : ℝ)) ^ 4)
      Filter.atTop (nhds 0) := by
    have := (n4.add h4).pow 4
    simpa using this
  have hall := (hF.eventually (eventually_le_nhds hlam)).and
    ((hG.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (8 * Kv / lam ^ 2)).and
        (Filter.eventually_ge_atTop (10 : ℝ))))
  obtain ⟨u₂, hu₂⟩ := Filter.eventually_atTop.1 hall
  refine ⟨max u₂ 10, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hu₂ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  refine ⟨le_of_eq_of_le ?_ e1, ?_, e3⟩
  · have ha : 0 < u ^ (0.01 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have h5 : u ^ (-(0.01 : ℝ)) = (u ^ (0.01 : ℝ))⁻¹ := Real.rpow_neg hu0.le _
    have h6 : u ^ (-(0.02 : ℝ)) = (u ^ (0.01 : ℝ))⁻¹ * (u ^ (0.01 : ℝ))⁻¹ := by
      rw [← h5, ← Real.rpow_add hu0]
      norm_num
    rw [h5, h6, Real.sqrt_eq_rpow]
    ring
  · have hb : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have h5 : u ^ (-(1 / 4 : ℝ)) = (u ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hu0.le _
    have h6 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
      rw [← Real.rpow_mul_natCast hu0.le]
      norm_num
    have h7 : (u ^ (-(1 / 4 : ℝ)) + Real.log u / u ^ (1 / 4 : ℝ)) ^ 4 =
        (1 + Real.log u) ^ 4 / u := by
      rw [h5, inv_eq_one_div, ← add_div, div_pow, h6]
    rw [h7, div_le_iff₀ hu0] at e2
    linarith

/-- The sizes of `q/r` for a frame with `r ≥ c'q/log(2+q)` directions. -/
private theorem normTr_ratio {u c' q r : ℝ} (hu : 10 ≤ u) (hc : 0 < c') (hq : 1 ≤ q)
    (hqu : q ≤ u ^ (0.98 : ℝ)) (hr : 1 ≤ r) (hrc : c' * (q / Real.log (2 + q)) ≤ r) :
    q ^ 2 / (r * u) ≤ 2 * (1 + Real.log u) * u ^ (-(0.02 : ℝ)) / c' ∧
      q ^ 2 / (r ^ 2 * u) ≤ 4 * (1 + Real.log u) ^ 2 / (c' ^ 2 * u) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hqu1 : q ≤ u := hqu.trans ((Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans_eq
    (Real.rpow_one u))
  have hlq0 : 0 < Real.log (2 + q) := Real.log_pos (by linarith)
  have hlq : Real.log (2 + q) ≤ 2 * (1 + Real.log u) := by
    have h1 : 2 + q ≤ u ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hqr : q / r ≤ 2 * (1 + Real.log u) / c' := by
    have h1 : c' * q ≤ r * Real.log (2 + q) := by
      rw [← mul_div_assoc, div_le_iff₀ hlq0] at hrc
      exact hrc
    rw [div_le_div_iff₀ hr0 hc]
    nlinarith [mul_le_mul_of_nonneg_left hlq hr0.le]
  have hqr0 : 0 ≤ q / r := (div_pos hq0 hr0).le
  have h2L : 0 ≤ 2 * (1 + Real.log u) / c' := div_nonneg (by linarith) hc.le
  constructor
  · have h1 : q / u ≤ u ^ (-(0.02 : ℝ)) := by
      rw [div_le_iff₀ hu0]
      refine hqu.trans_eq ?_
      nth_rewrite 3 [← Real.rpow_one u]
      rw [← Real.rpow_add hu0]
      norm_num
    have h3 : q ^ 2 / (r * u) = q / r * (q / u) := by
      rw [div_mul_div_comm, sq]
    rw [h3]
    refine (mul_le_mul hqr h1 (div_pos hq0 hu0).le h2L).trans_eq ?_
    ring
  · have h3 : q ^ 2 / (r ^ 2 * u) = (q / r) ^ 2 / u := by
      rw [div_pow, div_div]
    rw [h3]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hqr0 hqr 2) hu0.le).trans_eq ?_
    rw [div_pow, div_div]
    ring

/-- The two failure probabilities add up to the stated one. -/
private theorem normTr_exp_sum {u w : ℝ} (hw : 2 ≤ w) (hwu : 2 * w ≤ u) :
    Real.exp (-u) + Real.exp (-(2 * w)) ≤ Real.exp (-w) := by
  have h1 : Real.exp (-u) ≤ Real.exp (-(2 * w)) := Real.exp_le_exp.2 (by linarith)
  have h2 : 2 * Real.exp (-w) ≤ 1 := by
    have h3 : 2 ≤ Real.exp w := by
      linarith [Real.add_one_le_exp w]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h3
  have h4 : Real.exp (-(2 * w)) = Real.exp (-w) * Real.exp (-w) := by
    rw [← Real.exp_add]
    ring_nf
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-w)).le
  linarith

/-- A step variance below `V^{−96}` makes the draw leave its box with a probability that is small
compared with the variance. -/
private theorem normTr_boxexp {v V : ℝ} (hv : 0 < v) (hV : 10 ≤ V) (hvV : v ≤ V ^ (-(96 : ℝ))) :
    Real.exp (-(v ^ (-(1 / 12) : ℝ)) ^ 2 / 2) ≤ v * Real.exp (-(V ^ 16 / 4)) := by
  have hV0 : 0 < V := by linarith
  set y : ℝ := v ^ (-(1 / 6) : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hv _
  have h1 : (v ^ (-(1 / 12) : ℝ)) ^ 2 = y := by
    rw [hy, ← Real.rpow_mul_natCast hv.le]
    norm_num
  have h2 : V ^ 16 ≤ y := by
    have h3 := Real.rpow_le_rpow_of_nonpos hv hvV (show (-(1 / 6) : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hV0.le] at h3
    rw [← Real.rpow_natCast V 16]
    refine le_of_eq_of_le ?_ h3
    norm_num
  have hy2304 : 2304 ≤ y := by
    refine le_trans ?_ h2
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hV 16)
  have h4 : Real.log y ≤ 2 * Real.sqrt y := by
    have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at h5
    linarith
  have h6 : 48 ≤ Real.sqrt y := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have h7 : 6 * Real.log y ≤ y / 4 := by
    have h8 := Real.mul_self_sqrt hy0.le
    have h9 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg y)
    linarith
  have hvy : Real.log v = -(6 * Real.log y) := by
    rw [hy, Real.log_rpow hv]
    ring
  have h10 : Real.exp (-(6 * Real.log y)) = v := by
    rw [← hvy, Real.exp_log hv]
  rw [h1]
  conv_rhs => rw [← h10, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The scales used on the short prefix. -/
private theorem normTr_scales {ε u h E T : ℝ} {l : ℕ} [NeZero l] (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : 10 ≤ u) (hN : NatScale ε l u h E T) : u ^ 8 ≤ (l : ℝ) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left hε).1 (hlog0.trans hN.log_small)
  have huT : u ≤ Real.exp T :=
    (Real.log_le_iff_le_exp hu0).1 (hN.log_small.trans
      ((mul_le_mul_of_nonneg_right hε1 hT0).trans_eq (one_mul T)))
  have hh0 : 0 < h := hN.base.mesh.1
  have hh1 : h ≤ 1 := hN.base.mesh.2
  have h8 : Real.exp (8 * T) ≤ h ^ 2 * (l : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hN.side.1 2
    rw [← Real.exp_natCast_mul, mul_pow] at h2
    calc Real.exp (8 * T) = Real.exp ((2 : ℕ) * (4 * T)) := by
          congr 1
          push_cast
          ring
      _ ≤ _ := h2
  have h8V : Real.exp (8 * T) ≤ (l : ℝ) ^ 2 :=
    h8.trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh0.le hh1))
  refine (pow_le_pow_left₀ hu0.le huT 8).trans ?_
  rw [← Real.exp_natCast_mul]
  exact_mod_cast h8V

/-- A normalized trace at most `1 − δ` gives `GramCount` for the whole list. -/
private theorem normTr_gc {l q r : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d)
    {S₀ : Matrix (Site l) (Fin q) ℝ} {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1) (hr : 1 ≤ r)
    {c' δ c₂ : ℝ} (hrc : c' * (q / Real.log (2 + q)) ≤ r) (hδ : 0 < δ ∧ δ < 1)
    (h1 : c₂ ≤ δ / 2 * c') (h2 : c₂ ≤ δ / 2) (h : normTr d S₀ D ≤ 1 - δ) :
    GramCount d S₀ c₂ := by
  intro hS
  have hY : (Dᵀ * srcGram d S₀ * D).PosSemidef := by
    rw [← normTr_compress]
    exact normTr_gpsd hd (S₀ * D)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have htr : ((1 + Dᵀ * srcGram d S₀ * D)⁻¹).trace ≤ (1 - δ) * r := by
    rw [← normTr_compress, ← div_le_iff₀ hr0]
    exact h
  have h3 := trace_count hY hδ htr
  have h4 := normTr_eigcount hS hD hY.isHermitian (δ / 2)
  have h5 : Fintype.card {i // δ / 2 ≤ hS.eigenvalues i} ≤
      Fintype.card {i // c₂ ≤ hS.eigenvalues i} :=
    Fintype.card_subtype_mono _ _ fun i hi => h2.trans hi
  have h6 : (0 : ℝ) ≤ q / Real.log (2 + q) :=
    div_nonneg q.cast_nonneg
      (Real.log_nonneg (by linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]))
  have h7 : δ / 2 * r ≤ (Fintype.card {i // c₂ ≤ hS.eigenvalues i} : ℝ) :=
    h3.trans (by exact_mod_cast h4.trans h5)
  refine le_trans ?_ h7
  refine (mul_le_mul_of_nonneg_right h1 h6).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hrc (by linarith [hδ.1])

/-- The native potential at the next node is the one at the node plus the draw of the step. -/
private theorem normTr_native_succ {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (n₀ : ℕ) {k : ℕ} (hk : k < n)
    (ω : GridSpace (Site l) n Ωs) :
    nativeX g γ n₀ (k + 1) ω =
      nativeX g γ n₀ k ω + Real.sqrt (g.stepVarN γ k) • drawAt ω k := by
  funext x
  have h : gridX g γ (k + 1) ω x =
      gridX g γ k ω x + Real.sqrt (g.stepVar γ ⟨k, hk⟩) * ω.2.1 ⟨k, hk⟩ x := by
    unfold gridX
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      by_cases h : (j : ℕ) < k
      · rw [ite_eq_left (by omega), ite_eq_left h, sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right h, sub_self]
    · simp
  have h1 : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := dite_eq_left hk
  have h2 : drawAt ω k = ω.2.1 ⟨k, hk⟩ := dite_eq_left hk
  simp only [nativeX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, h1, h2]
  ring

/-- The source Gram matrix is a measurable function of the resolvent. -/
private theorem normTr_Gm {α : Type*} [MeasurableSpace α] {l r : ℕ} [NeZero l]
    (U : Matrix (Site l) (Fin r) ℝ) {G : α → Matrix (Site l) (Site l) ℂ} (hG : Measurable G) :
    Measurable fun a => ((1 + Uᵀ * (G a).map Complex.im * U)⁻¹).trace / (r : ℝ) := by
  have hc : Continuous fun G : Matrix (Site l) (Site l) ℂ => 1 + Uᵀ * G.map Complex.im * U :=
    continuous_const.add ((continuous_const.matrix_mul
      (continuous_id.matrix_map Complex.continuous_im)).matrix_mul continuous_const)
  exact ((normTr_meas r).comp (hc.measurable.comp hG)).div_const _

/-- The normalized trace is continuous in the frame. -/
private theorem normTr_cont {l q r : ℕ} [NeZero l] {d : RespData l} (hd : SrcRoot d)
    (S₀ : Matrix (Site l) (Fin q) ℝ) :
    Continuous fun f : {f : Fin q → Fin r → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1} =>
      normTr d S₀ (Matrix.of f.val) := by
  set M : {f : Fin q → Fin r → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1} →
      Matrix (Fin r) (Fin r) ℝ := fun f => 1 + srcGram d (S₀ * Matrix.of f.val) with hM
  have hD : Continuous fun f : {f : Fin q → Fin r → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1} =>
      (Matrix.of f.val : Matrix (Fin q) (Fin r) ℝ) :=
    continuous_matrix fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
  have hU : Continuous fun f : {f : Fin q → Fin r → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1} =>
      S₀ * Matrix.of f.val := continuous_const.matrix_mul hD
  have hMc : Continuous M :=
    continuous_const.add ((hU.matrix_transpose.matrix_mul continuous_const).matrix_mul hU)
  have hdet : ∀ f, (M f).det ≠ 0 := fun f =>
    (Matrix.PosDef.one.add_posSemidef (normTr_gpsd hd (S₀ * Matrix.of f.val))).det_pos.ne'
  have e : (fun f : {f : Fin q → Fin r → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1} =>
      normTr d S₀ (Matrix.of f.val)) = fun f => ((M f).det)⁻¹ * (M f).adjugate.trace / r := by
    funext f
    rw [normTr, Matrix.inv_def, Matrix.trace_smul, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  exact ((hMc.matrix_det.inv₀ hdet).mul hMc.matrix_adjugate.matrix_trace).div_const _

/-- A step of the clock `s` has a positive variance, at most its length. -/
private theorem normTr_var {u s s' : ℝ} (hu : 1 ≤ u) (hs : 0 ≤ s) (hss : s < s') :
    0 < remVar (1 / u) s - remVar (1 / u) s' ∧
      remVar (1 / u) s - remVar (1 / u) s' ≤ s' - s ∧ remVar (1 / u) s ≤ 1 := by
  have hu0 : 0 < u := by linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have h6 : 1 / u ≤ 1 := by
    rw [div_le_one hu0]
    exact hu
  have h4 : remVar (1 / u) s ≤ 1 :=
    (mul_le_mul h6 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  refine ⟨?_, ?_, h4⟩
  · have h1 : Real.exp (-s') < Real.exp (-s) := Real.exp_lt_exp.2 (by linarith)
    exact sub_pos.2 (mul_lt_mul_of_pos_left h1 hγ)
  · have h1 : remVar (1 / u) s - remVar (1 / u) s' =
        remVar (1 / u) s * (1 - Real.exp (-(s' - s))) := by
      have h2 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
        rw [← Real.exp_add]
        ring_nf
      unfold remVar
      rw [h2]
      ring
    have h3 : 1 - Real.exp (-(s' - s)) ≤ s' - s := by
      linarith [Real.add_one_le_exp (-(s' - s))]
    have h5 : 0 ≤ 1 - Real.exp (-(s' - s)) := by
      have := Real.exp_le_one_iff.2 (show -(s' - s) ≤ 0 by linarith)
      linarith
    rw [h1]
    exact (mul_le_of_le_one_left h5 h4).trans h3

/-- The point of a node is known at the node. -/
private theorem normTr_ptm {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (u : ℝ) {n₀ k : ℕ} (hn : n₀ ≤ k) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => nodePt g u n₀ k ω := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.prodMk (Measurable.of_eval fun x => ?_) measurable_const
  exact ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) hn))

/-- The draw of the step `k` is known at the node `k + 1`. -/
private theorem normTr_drawm {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] {k : ℕ} (hk : k < n) :
    Measurable[gridPast (k + 1)] fun ω : GridSpace (Site l) n Ωs => drawAt ω k := by
  have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) = fun ω => ω.2.1 ⟨k, hk⟩ :=
    funext fun ω => dite_eq_left hk
  rw [e]
  refine measurable_iff_comap_le.2 (le_sup_of_le_right ?_)
  exact le_iSup₂_of_le (⟨k, hk⟩ : Fin n) (Nat.lt_succ_self k) le_rfl

/-- The exponent of the maximal inequality on the short prefix. -/
private theorem normTr_expo {lam u Kv L S : ℝ} (hlam : 0 < lam) (hu : 0 < u) (hKv : 0 < Kv)
    (hL : 0 < L) (hS : S ≤ Kv * L ^ 3 / u) (h8 : 8 * Kv ≤ lam ^ 2 * L) :
    -(lam * u / (2 * Kv * L ^ 3) * lam) + (lam * u / (2 * Kv * L ^ 3)) ^ 2 * S ≤
      -(2 * (u / L ^ 4)) := by
  have h1 := mul_le_mul_of_nonneg_left hS (sq_nonneg (lam * u / (2 * Kv * L ^ 3)))
  have h2 : (lam * u / (2 * Kv * L ^ 3)) ^ 2 * (Kv * L ^ 3 / u) =
      lam ^ 2 * u / (4 * Kv * L ^ 3) := by
    field_simp
    ring
  have h3 : lam * u / (2 * Kv * L ^ 3) * lam = 2 * (lam ^ 2 * u / (4 * Kv * L ^ 3)) := by
    field_simp
    ring
  have h4 : 2 * (u / L ^ 4) ≤ lam ^ 2 * u / (4 * Kv * L ^ 3) := by
    have h5 : 2 * (u / L ^ 4) = 8 * Kv * (u / (4 * Kv * L ^ 4)) := by
      field_simp
      ring
    have h6 : lam ^ 2 * u / (4 * Kv * L ^ 3) = lam ^ 2 * L * (u / (4 * Kv * L ^ 4)) := by
      field_simp
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_right h8 (div_nonneg hu.le (by positivity))
  linarith

set_option maxHeartbeats 1000000 in
-- The proof assembles the frames, the maximal inequality and the freeze of the draws.
/-- The Gram matrix on the short prefix, §25.4 [sub:common-path-4]: a list with `GramCount` at `s_w`
has it with a smaller constant at every node up to `s₁`, except for a joint failure
`exp(−u/(1 + log u)^C)`. -/
theorem gram_prefix (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ Y c' : ℝ) (hY : 1 ≤ Y) (hc : 0 < c') :
    ∃ C Ag ε c₂ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < c₂ ∧
    ∀ (l q n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T e b : ℝ) (m₀ : ℂ)
      (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (S₀ : Matrix (Site l) (Fin q) ℝ),
      NatScale ε l u h E T → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₀ ≤ k₁ → k₁ ≤ n →
      physTime g h k₁ ≤ T → 0 ≤ physTime g h k₀ →
      physTime g h k₁ - physTime g h k₀ ≤ 20 * Real.log u →
      StartOp κ k₀ H0 → ProbList u S₀ → b ≤ T →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c' ∧
          GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
            (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
          ¬ ∀ j, k₀ ≤ j → j ≤ k₁ → GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂}
        (Real.exp (-(u / (1 + Real.log u) ^ C))) := by
  obtain ⟨Cm, Agm, εm, hCm, hεm, hmove⟩ := normTr_move p hp hq hk κ Y hY
  set δ₀ : ℝ := c' / (2 + c') with hδ₀
  have hδ₀0 : 0 < δ₀ := div_pos hc (by linarith)
  have hδ₀1 : δ₀ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hδ₀c : 1 / (1 + c' / 2) = 1 - δ₀ := by
    have h2 : (0 : ℝ) < 2 + c' := by linarith
    rw [hδ₀]
    field_simp
    ring
  set lam : ℝ := δ₀ / 4 with hlamdef
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by linarith
  set Kv : ℝ := max 1 (80 * Cm / c' ^ 2) with hKvdef
  have hKv1 : 1 ≤ Kv := le_max_left _ _
  have hKv0 : 0 < Kv := by linarith
  obtain ⟨u₂, hu₂10, hth⟩ := normTr_thresh (Cm := Cm) (c' := c') (Kv := Kv) hlam0
  have hu₂0 : 0 < u₂ := by linarith
  set c₂ : ℝ := min (δ₀ / 2 / 2 * c') (δ₀ / 2 / 2) with hc₂
  refine ⟨4, max Agm 96, min (min εm 1) u₂⁻¹, c₂, by norm_num,
    lt_min (lt_min hεm one_pos) (inv_pos.2 hu₂0), lt_min (by positivity) (by positivity), ?_⟩
  intro l q n _ Ωs _ P _ u h E T e b m₀ g n₀ k₀ k₁ H0 S₀ hN hmeshc h0 h01 h1n hT hk0 hlen
    hstart hlist hbT Ev hEv
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  -- the scales
  have hε0 : 0 < min (min εm 1) u₂⁻¹ := lt_min (lt_min hεm one_pos) (inv_pos.2 hu₂0)
  have huu : u₂ ≤ u := by
    have h1 : 1 / u₂⁻¹ ≤ 1 / min (min εm 1) u₂⁻¹ :=
      one_div_le_one_div_of_le hε0 (min_le_right _ _)
    rw [one_div, inv_inv] at h1
    exact h1.trans hN.large
  obtain ⟨hth1, hth2, hth3⟩ := hth u huu
  have hu10 : 10 ≤ u := hu₂10.trans huu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu8 : u ^ 8 ≤ V :=
    normTr_scales hε0 ((min_le_left _ _).trans (min_le_right _ _)) hu10 hN
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hu8
  have hV10 : 10 ≤ V := hu10.trans huV
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left hε0).1 (hlog0.trans hN.log_small)
  have hNm : NatScale εm l u h E T :=
    hN.mono hε0 ((min_le_left _ _).trans (min_le_left _ _)) hT0
  set L : ℝ := 1 + Real.log u with hLdef
  have h8L : 8 * Kv ≤ lam ^ 2 * L := by
    rw [div_le_iff₀ (pow_pos hlam0 2)] at hth3
    nlinarith [sq_nonneg lam]
  have hL2 : 2 ≤ L := by
    have h1 : lam ^ 2 ≤ 1 := pow_le_one₀ hlam0.le hlam1
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ L by linarith)
    linarith
  have hL0 : 0 < L := by linarith
  set w : ℝ := u / L ^ 4 with hwdef
  have hw2 : 2 ≤ w := by
    rw [hwdef, le_div_iff₀ (pow_pos hL0 4)]
    linarith
  have hwu : 2 * w ≤ u := by
    have h1 : 2 ≤ L ^ 4 := hL2.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ w by linarith)
    have h3 : w * L ^ 4 = u := div_mul_cancel₀ u (pow_pos hL0 4).ne'
    linarith
  have hpow : L ^ (4 : ℝ) = L ^ 4 := by exact_mod_cast Real.rpow_natCast L 4
  rw [hpow, ← hwdef]
  have hreal : ∀ ω, RealSym (H0 ω) := fun ω => (hstart.2 ω).1
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure stdGauss
    infer_instance
  have hγP : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  -- the good nodes
  set Nd : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
    {ω | (nodePt g u n₀ j ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
        StateGood p m₀ e b (nodeSt g u E n₀ (H0 ω) j ω)) ∧
      ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧ (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y}
    with hNd
  have hpair : ∀ j, k₀ ≤ j → Measurable[gridPast j] fun ω =>
      ((⟨H0 ω, hreal ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
        nodePt g u n₀ j ω) := by
    intro j hj
    have h1 := normTr_ptm (Ωs := Ωs) (l := l) g u (h0.trans hj)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have h2 : Measurable H0 := hstart.1.mono (gridPast_mono hj) le_rfl
    exact h2.subtype_mk.prodMk h1
  have hNdm : ∀ j, k₀ ≤ j → MeasurableSet[gridPast j] (Nd j) := by
    intro j hj
    have h1 := stateGood_meas g hu0 E e b p m₀ (h0.trans hj) hj hstart.1 hreal
    have h2 := hpair j hj
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have h3 := (rootField_smooth' (l := l) E (1 / u) hγ).2.1.comp h2
    have hν : Measurable fun ω => rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) := h3
    have e0 : Nd j = {ω | nodePt g u n₀ j ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
          StateGood p m₀ e b (nodeSt g u E n₀ (H0 ω) j ω)} ∩
        {ω | ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y} := rfl
    rw [e0]
    refine h1.inter ?_
    have e1 : {ω | ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y} =
        ⋂ x, {ω | Y⁻¹ ≤ (rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) x).im} ∩
          {ω | (rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) x).im ≤ Y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      rfl
    rw [e1]
    refine MeasurableSet.iInter fun x => ?_
    have h4 : Measurable fun ω => (rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) x).im :=
      Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
    exact (measurableSet_le measurable_const h4).inter (measurableSet_le h4 measurable_const)
  set Gd : ℕ → Set (GridSpace (Site l) n Ωs) := fun m =>
    {ω | ∀ j, k₀ ≤ j → j ≤ m → ω ∈ Nd j} with hGd
  have hGdm : ∀ m, MeasurableSet[gridPast m] (Gd m) := by
    intro m
    have e1 : Gd m = ⋂ j, ⋂ (_ : k₀ ≤ j), ⋂ (_ : j ≤ m), Nd j := by
      ext ω
      simp only [hGd, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e1]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast m
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      MeasurableSet.iInter fun hjm => gridPast_mono hjm _ (hNdm j hj)
  -- the clock
  have htm : ∀ a a' : ℕ, a ≤ a' → gridTime g a ≤ gridTime g a' := fun a a' ha =>
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n ha))
  have ht0 : ∀ a, 0 ≤ gridTime g a := by
    intro a
    have h1 : gridTime g 0 = 0 := by
      have h2 : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (Nat.zero_min n)
      unfold gridTime
      rw [h2, g.time_zero]
    exact h1 ▸ htm 0 a (Nat.zero_le a)
  set K : ℕ := k₁ - k₀ with hKdef
  have hK : k₀ + K = k₁ := by omega
  set s : ℕ → ℝ := fun j => gridTime g (k₀ + j) with hsdef
  set v : ℕ → ℝ := fun j => remVar (1 / u) (s j) - remVar (1 / u) (s (j + 1)) with hvdef
  have hjn : ∀ j, j < K → k₀ + j < n := fun j hj => by omega
  have htime : ∀ j (hj : j < K),
      s j = g.time (Fin.castSucc ⟨k₀ + j, hjn j hj⟩) ∧
        s (j + 1) = g.time (Fin.succ ⟨k₀ + j, hjn j hj⟩) := by
    intro j hj
    have h1 := hjn j hj
    constructor
    · simp only [hsdef, gridTime]
      congr 1
      exact Fin.ext (min_eq_left h1.le)
    · simp only [hsdef, gridTime]
      congr 1
      exact Fin.ext (min_eq_left (show k₀ + (j + 1) ≤ n by omega))
  have hs_lt : ∀ j, j < K → s j < s (j + 1) := by
    intro j hj
    rw [(htime j hj).1, (htime j hj).2]
    exact g.strictMono Fin.castSucc_lt_succ
  have hs_mesh : ∀ j, j < K → s (j + 1) - s j ≤ V ^ (-(max Agm 96)) := by
    intro j hj
    have h1 := le_ciSup (Set.finite_range fun k : Fin n =>
      g.time k.succ - g.time k.castSucc).bddAbove ⟨k₀ + j, hjn j hj⟩
    rw [(htime j hj).1, (htime j hj).2]
    exact h1.trans hmeshc
  have hs_V : ∀ j, j < K → s (j + 1) - s j ≤ V ^ (-Agm) := fun j hj =>
    (hs_mesh j hj).trans
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hs_V96 : ∀ j, j < K → s (j + 1) - s j ≤ V ^ (-(96 : ℝ)) := fun j hj =>
    (hs_mesh j hj).trans
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hs_lo : ∀ j, -(2 * Real.log h) ≤ s j := by
    intro j
    have h1 := htm k₀ (k₀ + j) (Nat.le_add_right _ _)
    unfold physTime at hk0
    simp only [hsdef]
    linarith
  have hs_hi : ∀ j, j < K → s (j + 1) ≤ T - 2 * Real.log h := by
    intro j hj
    have h1 := htm (k₀ + (j + 1)) k₁ (by omega)
    unfold physTime at hT
    simp only [hsdef]
    linarith
  have hs_len : s K - s 0 ≤ 20 * Real.log u := by
    unfold physTime at hlen
    simp only [hsdef, hK, Nat.add_zero]
    linarith
  have hvar : ∀ j, j < K → 0 < v j ∧ v j ≤ s (j + 1) - s j ∧ remVar (1 / u) (s j) ≤ 1 :=
    fun j hj => normTr_var hu1 (ht0 _) (hs_lt j hj)
  have hvsum : ∑ j ∈ Finset.range K, v j ≤ 1 := by
    have h1 : ∑ j ∈ Finset.range K, v j = remVar (1 / u) (s 0) - remVar (1 / u) (s K) :=
      Finset.sum_range_sub' (fun j => remVar (1 / u) (s j)) K
    have h2 : 0 ≤ remVar (1 / u) (s K) := (mul_pos hγ (Real.exp_pos _)).le
    have h3 : remVar (1 / u) (s 0) ≤ 1 := by
      have h4 : 1 / u ≤ 1 := by
        rw [div_le_one hu0]
        exact hu1
      exact (mul_le_mul h4 (Real.exp_le_one_iff.2 (neg_nonpos.2 (ht0 _))) (Real.exp_pos _).le
        zero_le_one).trans_eq (one_mul 1)
    linarith
  -- the frames at the first node
  choose Sd hSdc hSdd using fun r : Fin (q + 1) => TopologicalSpace.exists_countable_dense
    {f : Fin q → Fin r.val → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1}
  have hSdc' : ∀ r, Countable (Sd r) := fun r => (hSdc r).to_subtype
  have : Encodable (Σ r : Fin (q + 1), Sd r) := Encodable.ofCountable _
  set A : (Σ r : Fin (q + 1), Sd r) → Set (GridSpace (Site l) n Ωs) := fun i =>
    Nd k₀ ∩ {ω | 1 ≤ i.fst.val ∧ c' * (q / Real.log (2 + q)) ≤ (i.fst.val : ℝ) ∧
      normTr (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ (Matrix.of i.snd.val.val) ≤ 1 / (1 + c' / 2)}
    with hA
  have hGm0 : Measurable[gridPast k₀] fun ω => (nodeSt g u E n₀ (H0 ω) k₀ ω).G := by
    have h2 := hpair k₀ le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    have h3 := (rootField_smooth' (l := l) E (1 / u) hγ).2.2.comp h2
    exact h3
  have hAm : ∀ i, MeasurableSet[gridPast k₀] (A i) := by
    intro i
    have h1 := hNdm k₀ le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    have h2 : Measurable fun ω =>
        normTr (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ (Matrix.of i.snd.val.val) :=
      normTr_Gm (S₀ * Matrix.of i.snd.val.val) hGm0
    exact h1.inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le h2 measurable_const)))
  set B : ℕ → Set (GridSpace (Site l) n Ωs) := fun m =>
    (Encodable.decode₂ (Σ r : Fin (q + 1), Sd r) m).elim ∅ A with hB
  have hBm : ∀ m, MeasurableSet[gridPast k₀] (disjointed B m) := by
    intro m
    have h1 : ∀ m, MeasurableSet[gridPast k₀] (B m) := by
      intro m
      simp only [hB]
      cases Encodable.decode₂ (Σ r : Fin (q + 1), Sd r) m with
      | none => exact @MeasurableSet.empty _ (gridPast k₀)
      | some i => exact hAm i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact MeasurableSet.disjointed h1 m
  -- one frame
  have hcore : ∀ (i : Σ r : Fin (q + 1), Sd r) (E' : Set (GridSpace (Site l) n Ωs)),
      MeasurableSet[gridPast k₀] E' → E' ⊆ A i →
      gridMeasure P (E' ∩ {ω | ω ∈ Gd k₁ ∧ ¬ ∀ j, k₀ ≤ j → j ≤ k₁ →
          GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂}) ≤
        ENNReal.ofReal (Real.exp (-w)) * gridMeasure P E' := by
    intro i E' hE' hsubA
    rcases Set.eq_empty_or_nonempty E' with hne | ⟨ω₀, hω₀⟩
    · simp [hne]
    obtain ⟨-, hr1, hrc, -⟩ := hsubA hω₀
    set r : ℕ := i.fst.val with hrdef
    set D : Matrix (Fin q) (Fin r) ℝ := Matrix.of i.snd.val.val with hDdef
    have hD : Dᵀ * D = 1 := i.snd.val.property
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hlist.1
    obtain ⟨hra, hrb⟩ := normTr_ratio (u := u) hu10 hc hqR hlist.2.1 hr1' hrc
    set a : ℝ := Cm * (1 / Real.sqrt u + (q : ℝ) ^ 2 / (r * u)) with hadef
    set σ0 : ℝ := Cm * ((q : ℝ) ^ 2 / ((r : ℝ) ^ 2 * u)) with hσ0def
    have hr0 : (0 : ℝ) < r := by linarith
    have ha0 : 0 ≤ a := mul_nonneg hCm.le (add_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg _))
      (div_nonneg (sq_nonneg _) (mul_nonneg hr0.le hu0.le)))
    have hσ00 : 0 ≤ σ0 :=
      mul_nonneg hCm.le (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hu0.le))
    -- the increments
    set nt : {H : Matrix (Site l) (Site l) ℂ // RealSym H} → (Site l → ℝ) → ℝ → ℝ :=
      fun H Z t => normTr (stateData' H.val E (1 / u) (Z, t)) S₀ D with hnt
    have hntm : ∀ t : ℝ, Measurable
        fun y : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
          nt y.1 y.2 t := by
      intro t
      have h1 := (rootField_smooth' (l := l) E (1 / u) hγ).2.2.comp
        (show Measurable fun y : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
          (y.1, (y.2, t)) from measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      exact normTr_Gm (S₀ * D) h1
    set S : ℕ → Set (Site l → ℝ) := fun j => gaussFreezeSet (v j ^ (-(1 / 12) : ℝ)) with hSdef
    have hSm : ∀ j, MeasurableSet (S j) := by
      intro j
      have e1 : S j = ⋂ x, {z : Site l → ℝ | |z x| ≤ v j ^ (-(1 / 12) : ℝ)} := by
        ext z
        simp [hSdef, gaussFreezeSet]
      rw [e1]
      exact MeasurableSet.iInter fun x =>
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply x))
          measurable_const
    set φ : ℕ → {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × ℝ →
        (Site l → ℝ) → ℝ := fun j y z => y.2.2 * (S j).indicator (fun z =>
          nt y.1 (y.2.1 + Real.sqrt (v j) • z) (s (j + 1)) - nt y.1 y.2.1 (s j)) z with hφ
    have hφm : ∀ j, Measurable (Function.uncurry (φ j)) := by
      intro j
      have e1 : Function.uncurry (φ j) = fun y => y.1.2.2 * (Prod.snd ⁻¹' S j).indicator
          (fun y => nt y.1.1 (y.1.2.1 + Real.sqrt (v j) • y.2) (s (j + 1)) -
            nt y.1.1 y.1.2.1 (s j)) y := by
        funext y
        obtain ⟨y, z⟩ := y
        simp only [Function.uncurry, hφ]
        by_cases hz : z ∈ S j
        · rw [Set.indicator_of_mem hz,
            Set.indicator_of_mem (show (y, z) ∈ Prod.snd ⁻¹' S j from hz)]
        · rw [Set.indicator_of_notMem hz,
            Set.indicator_of_notMem (show (y, z) ∉ Prod.snd ⁻¹' S j from hz)]
      rw [e1]
      refine measurable_fst.snd.snd.mul (Measurable.indicator ?_ (measurable_snd (hSm j)))
      have h1 := (hntm (s (j + 1))).comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.add (measurable_snd.const_smul (Real.sqrt (v j)))) :
        Measurable fun y : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × ℝ) ×
          (Site l → ℝ) => (y.1.1, y.1.2.1 + Real.sqrt (v j) • y.2))
      have h2 := (hntm (s j)).comp (measurable_fst.fst.prodMk measurable_fst.snd.fst :
        Measurable fun y : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × ℝ) ×
          (Site l → ℝ) => (y.1.1, y.1.2.1))
      exact h1.sub h2
    set Yf : ℕ → GridSpace (Site l) n Ωs →
        {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × ℝ := fun j ω =>
      (⟨H0 ω, hreal ω⟩, nativeX g (1 / u) n₀ (k₀ + j) ω,
        (Gd (k₀ + j)).indicator (fun _ => (1 : ℝ)) ω) with hYf
    have hYm : ∀ j, Measurable[gridPast (k₀ + j)] (Yf j) := by
      intro j
      have h1 := normTr_ptm (Ωs := Ωs) (l := l) g u (h0.trans (Nat.le_add_right k₀ j))
      have h2 := hGdm (k₀ + j)
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
      have h3 : Measurable H0 := hstart.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
      exact h3.subtype_mk.prodMk (h1.fst.prodMk (measurable_const.indicator h2))
    set mj : ℕ → {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × ℝ → ℝ :=
      fun j y => ∫ z, φ j y z ∂stdGauss (Site l) with hmj
    have hmm : ∀ j, Measurable (mj j) := fun j =>
      ((hφm j).stronglyMeasurable.integral_prod_right').measurable
    set Δ : ℕ → GridSpace (Site l) n Ωs → ℝ := fun j ω =>
      if j < K then φ j (Yf j ω) (drawAt ω (k₀ + j)) - mj j (Yf j ω) else 0 with hΔdef
    have hstep : ∀ j, j < K → ∀ ω, (∀ z, |φ j (Yf j ω) z| ≤ V⁻¹) ∧
        |mj j (Yf j ω)| ≤ (s (j + 1) - s j) * a ∧
        ∫ z, φ j (Yf j ω) z ^ 2 ∂stdGauss (Site l) ≤ (s (j + 1) - s j) * σ0 := by
      intro j hj ω
      have hΔs : 0 ≤ s (j + 1) - s j := (sub_pos.2 (hs_lt j hj)).le
      by_cases hω : ω ∈ Gd (k₀ + j)
      swap
      · have e1 : ∀ z, φ j (Yf j ω) z = 0 := fun z => by
          simp only [hφ, hYf, Set.indicator_of_notMem hω, zero_mul]
        refine ⟨fun z => ?_, ?_, ?_⟩
        · rw [e1, abs_zero]
          exact inv_nonneg.2 hV0.le
        · have e2 : mj j (Yf j ω) = 0 := by
            simp only [hmj, e1, integral_zero]
          rw [e2, abs_zero]
          exact mul_nonneg hΔs ha0
        · simp only [e1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
          exact mul_nonneg hΔs hσ00
      obtain ⟨⟨hmem, hgood⟩, hy⟩ := hω (k₀ + j) (Nat.le_add_right _ _) le_rfl
      have hmv := hmove l q r u h E T e b m₀ (H0 ω) (nativeX g (1 / u) n₀ (k₀ + j) ω) (s j)
        (s (j + 1)) S₀ D hNm (hstart.2 ω) hlist hr1 hD (hs_lo j) (hs_lt j hj) (hs_hi j hj)
        (hs_V j hj) hmem hgood hbT hy
      set Z : Site l → ℝ := nativeX g (1 / u) n₀ (k₀ + j) ω with hZ
      set f : (Site l → ℝ) → ℝ := fun z =>
        normTr (stateData' (H0 ω) E (1 / u) (Z + Real.sqrt (v j) • z, s (j + 1))) S₀ D -
          normTr (stateData' (H0 ω) E (1 / u) (Z, s j)) S₀ D with hf
      have h1 : ∀ z ∈ S j, |f z| ≤ V ^ (-(1 : ℝ)) := hmv.1
      have h2 : |∫ z, (S j).indicator f z ∂stdGauss (Site l)| ≤ (s (j + 1) - s j) * a := hmv.2.1
      have h3 : ∫ z, (S j).indicator (fun z => f z ^ 2) z ∂stdGauss (Site l) ≤
          (s (j + 1) - s j) * σ0 := hmv.2.2
      have e1 : φ j (Yf j ω) = (S j).indicator f := by
        funext z
        have hχ : (Gd (k₀ + j)).indicator (fun _ => (1 : ℝ)) ω = 1 := Set.indicator_of_mem hω _
        simp only [hφ, hYf, hχ, one_mul]
        rfl
      refine ⟨fun z => ?_, ?_, ?_⟩
      · rw [e1]
        by_cases hz : z ∈ S j
        · rw [Set.indicator_of_mem hz]
          exact (h1 z hz).trans_eq (Real.rpow_neg_one V)
        · rw [Set.indicator_of_notMem hz, abs_zero]
          exact inv_nonneg.2 hV0.le
      · simp only [hmj, e1]
        exact h2
      · have e2 : (fun z => φ j (Yf j ω) z ^ 2) = (S j).indicator (fun z => f z ^ 2) := by
          funext z
          rw [e1]
          by_cases hz : z ∈ S j <;> simp [hz]
        rw [e2]
        exact h3
    have hφi : ∀ j, j < K → ∀ ω, Integrable (φ j (Yf j ω)) (stdGauss (Site l)) := by
      intro j hj ω
      refine Integrable.of_bound
        ((hφm j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable V⁻¹
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]
      exact (hstep j hj ω).1 z
    have hΔb : ∀ j ω, |Δ j ω| ≤ 2 * V⁻¹ := by
      intro j ω
      by_cases hj : j < K
      swap
      · simp only [hΔdef, ite_eq_right hj, abs_zero]
        positivity
      have h4 : |mj j (Yf j ω)| ≤ V⁻¹ := by
        have h5 := norm_integral_le_of_norm_le_const (μ := stdGauss (Site l))
          (f := φ j (Yf j ω)) (C := V⁻¹) (ae_of_all _ fun z => (hstep j hj ω).1 z)
        rwa [probReal_univ, mul_one] at h5
      simp only [hΔdef, ite_eq_left hj]
      refine (abs_sub _ _).trans ?_
      linarith [(hstep j hj ω).1 (drawAt ω (k₀ + j))]
    have hΔm : ∀ j, Measurable[gridPast (k₀ + (j + 1))] (Δ j) := by
      intro j
      by_cases hj : j < K
      swap
      · have e1 : Δ j = fun _ => 0 := funext fun ω => by simp only [hΔdef, ite_eq_right hj]
        rw [e1]
        exact measurable_const
      have h1 := normTr_drawm (l := l) (Ωs := Ωs) (hjn j hj)
      have h2 : Measurable[gridPast (k₀ + j + 1)] (Yf j) :=
        (hYm j).mono (gridPast_mono (Nat.le_succ _)) le_rfl
      have e1 : Δ j = fun ω => Function.uncurry (φ j) (Yf j ω, drawAt ω (k₀ + j)) -
          mj j (Yf j ω) := funext fun ω => by
        simp only [hΔdef, ite_eq_left hj, Function.uncurry]
      rw [e1]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j + 1)
      exact ((hφm j).comp (h2.prodMk h1)).sub ((hmm j).comp h2)
    set 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
      { seq := fun j => gridPast (k₀ + j)
        mono' := fun a a' ha => gridPast_mono (Nat.add_le_add_left ha k₀)
        le' := fun j => gridPast_le _ } with h𝓕
    set σ : ℕ → ℝ := fun j => if j < K then (s (j + 1) - s j) * σ0 else 0 with hσdef
    have hσ : ∀ j, 0 ≤ σ j := by
      intro j
      by_cases hj : j < K
      · simp only [hσdef, ite_eq_left hj]
        exact mul_nonneg (sub_pos.2 (hs_lt j hj)).le hσ00
      · simp only [hσdef, ite_eq_right hj, le_refl]
    have hdrawf : ∀ j (hj : j < K), Δ j = fun ω =>
        φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hjn j hj⟩) - mj j (Yf j ω) := by
      intro j hj
      funext ω
      have e1 : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, hjn j hj⟩ := dite_eq_left (hjn j hj)
      simp only [hΔdef, ite_eq_left hj, e1]
    have hΔm' : ∀ j, Measurable (Δ j) := fun j => (hΔm j).mono (gridPast_le _) le_rfl
    have h0c : ∀ j, (gridMeasure P)[Δ j | 𝓕 j] =ᵐ[gridMeasure P] 0 := by
      intro j
      by_cases hj : j < K
      swap
      · have e1 : Δ j = 0 := funext fun ω => by
          simp only [hΔdef, ite_eq_right hj, Pi.zero_apply]
        rw [e1, condExp_zero]
      have hint : Integrable (fun ω => φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hjn j hj⟩) - mj j (Yf j ω))
          (gridMeasure P) := by
        rw [← hdrawf j hj]
        refine Integrable.of_bound (hΔm' j).aestronglyMeasurable (2 * V⁻¹)
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs]
        exact hΔb j ω
      have h1 := grid_freeze P ⟨k₀ + j, hjn j hj⟩ (Yf j) (hYm j) (fun y z => φ j y z - mj j y)
        ((hφm j).sub ((hmm j).comp measurable_fst)) hint
      rw [hdrawf j hj]
      refine h1.trans (ae_of_all _ fun ω => ?_)
      simp only [Pi.zero_apply]
      rw [integral_sub (hφi j hj ω) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    have h2c : ∀ j, (gridMeasure P)[fun ω => Δ j ω ^ 2 | 𝓕 j] ≤ᵐ[gridMeasure P]
        fun _ => σ j := by
      intro j
      by_cases hj : j < K
      swap
      · have e1 : (fun ω => Δ j ω ^ 2) = 0 := funext fun ω => by
          simp [hΔdef, hj]
        rw [e1, condExp_zero]
        exact ae_of_all _ fun _ => hσ j
      have hint : Integrable
          (fun ω => (φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hjn j hj⟩) - mj j (Yf j ω)) ^ 2)
          (gridMeasure P) := by
        have e1 : (fun ω => (φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hjn j hj⟩) - mj j (Yf j ω)) ^ 2) =
            fun ω => Δ j ω ^ 2 := by
          rw [hdrawf j hj]
        rw [e1]
        refine Integrable.of_bound ((hΔm' j).pow_const 2).aestronglyMeasurable ((2 * V⁻¹) ^ 2)
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔb j ω) 2
      have h1 := grid_freeze P ⟨k₀ + j, hjn j hj⟩ (Yf j) (hYm j)
        (fun y z => (φ j y z - mj j y) ^ 2)
        (((hφm j).sub ((hmm j).comp measurable_fst)).pow_const 2) hint
      have e2 : (fun ω => Δ j ω ^ 2) =
          fun ω => (φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hjn j hj⟩) - mj j (Yf j ω)) ^ 2 := by
        rw [hdrawf j hj]
      rw [e2]
      refine h1.trans_le (ae_of_all _ fun ω => ?_)
      have hf1 := hφi j hj ω
      have hsq : Integrable (fun z => φ j (Yf j ω) z ^ 2) (stdGauss (Site l)) := by
        refine Integrable.of_bound (hf1.aestronglyMeasurable.pow 2) (V⁻¹ ^ 2)
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hstep j hj ω).1 z) 2
      have e3 : (fun z => (φ j (Yf j ω) z - mj j (Yf j ω)) ^ 2) = fun z =>
          φ j (Yf j ω) z ^ 2 - 2 * mj j (Yf j ω) * φ j (Yf j ω) z + mj j (Yf j ω) ^ 2 := by
        funext z
        ring
      have e4 : ∫ z, φ j (Yf j ω) z ∂stdGauss (Site l) = mj j (Yf j ω) := rfl
      have e5 : σ j = (s (j + 1) - s j) * σ0 := ite_eq_left hj
      simp only [e3]
      rw [integral_add (f := fun z => φ j (Yf j ω) z ^ 2 -
            2 * mj j (Yf j ω) * φ j (Yf j ω) z) (hsq.sub (hf1.const_mul _)) (integrable_const _),
        integral_sub hsq (hf1.const_mul _), integral_const_mul, integral_const, probReal_univ,
        one_smul, e4, e5]
      nlinarith [(hstep j hj ω).2.2, sq_nonneg (mj j (Yf j ω))]
    -- the maximal inequality
    set t : ℝ := lam * u / (2 * Kv * L ^ 3) with htdef
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hlam0.le hu0.le) (by positivity)
    have htB : t * (2 * V⁻¹) ≤ 1 := by
      have h1 : t * (2 * V⁻¹) = lam * u / (Kv * L ^ 3 * V) := by
        rw [htdef]
        field_simp
      rw [h1, div_le_one (mul_pos (mul_pos hKv0 (pow_pos hL0 3)) hV0)]
      have h2 : 1 ≤ Kv * L ^ 3 :=
        one_le_mul_of_one_le_of_one_le hKv1 (one_le_pow₀ (by linarith))
      exact (mul_le_of_le_one_left hu0.le hlam1).trans
        (huV.trans (le_mul_of_one_le_left hV0.le h2))
    have hS : ∑ j ∈ Finset.range K, σ j ≤ Kv * L ^ 3 / u := by
      have h1 : ∑ j ∈ Finset.range K, σ j = (s K - s 0) * σ0 := by
        rw [← Finset.sum_range_sub s K, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)
      have h2 : s K - s 0 ≤ 20 * L := by linarith
      have h3 : σ0 ≤ Cm * (4 * L ^ 2 / (c' ^ 2 * u)) := mul_le_mul_of_nonneg_left hrb hCm.le
      have h4 : (s K - s 0) * σ0 ≤ 20 * L * (Cm * (4 * L ^ 2 / (c' ^ 2 * u))) :=
        mul_le_mul h2 h3 hσ00 (by linarith)
      have h5 : 20 * L * (Cm * (4 * L ^ 2 / (c' ^ 2 * u))) = 80 * Cm / c' ^ 2 * (L ^ 3 / u) := by
        field_simp
        ring
      rw [h1, mul_div_assoc]
      exact h4.trans (h5.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg (pow_nonneg hL0.le 3) hu0.le)))
    have htail := normTr_tail (P := gridMeasure P) 𝓕 Δ σ (2 * V⁻¹) t lam K hΔm hΔb ht htB hσ
      h0c h2c (A := E') hE'
    have htail' : (gridMeasure P).real (E' ∩ {ω | ∃ J ≤ K, lam ≤ ∑ j ∈ Finset.range J, Δ j ω}) ≤
        Real.exp (-(2 * w)) * (gridMeasure P).real E' :=
      htail.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (normTr_expo hlam0 hu0 hKv0 hL0 hS h8L)) measureReal_nonneg)
    -- the draws stay in their boxes
    set F : Set (GridSpace (Site l) n Ωs) :=
      ⋃ j ∈ Finset.range K, E' ∩ {ω | drawAt ω (k₀ + j) ∉ S j} with hF
    have hFle : (gridMeasure P).real F ≤ Real.exp (-u) * (gridMeasure P).real E' := by
      have hcard : (Fintype.card (Site l) : ℝ) = V := by
        rw [Fintype.card_prod, ZMod.card, hVdef]
        push_cast
        ring
      have h1 : ∀ j ∈ Finset.range K,
          (gridMeasure P).real (E' ∩ {ω | drawAt ω (k₀ + j) ∉ S j}) ≤
            2 * V * Real.exp (-(V ^ 16 / 4)) * (gridMeasure P).real E' * v j := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have e1 : {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ S j} =
            {ω | ω.2.1 ⟨k₀ + j, hjn j hj'⟩ ∈ (S j)ᶜ} := by
          ext ω
          have e2 : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, hjn j hj'⟩ := dite_eq_left (hjn j hj')
          simp only [Set.mem_ofPred_eq, e2, Set.mem_compl_iff]
        have h2 := normTr_indep P ⟨k₀ + j, hjn j hj'⟩ (A := E')
          (gridPast_mono (Nat.le_add_right k₀ j) _ hE') (hSm j).compl
        rw [e1, h2]
        have h3 := normTr_gtail (ι := Site l)
          (show (0 : ℝ) ≤ v j ^ (-(1 / 12) : ℝ) from Real.rpow_nonneg (hvar j hj').1.le _)
        have h4 := normTr_boxexp (hvar j hj').1 hV10
          ((hvar j hj').2.1.trans (hs_V96 j hj'))
        rw [hcard] at h3
        have h5 : (stdGauss (Site l)).real (S j)ᶜ ≤
            2 * V * Real.exp (-(V ^ 16 / 4)) * v j := by
          refine h3.trans ?_
          have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * V by linarith)
          linear_combination h6
        refine (mul_le_mul_of_nonneg_right h5 measureReal_nonneg).trans_eq ?_
        ring
      have h6 : 2 * V * Real.exp (-(V ^ 16 / 4)) ≤ Real.exp (-u) := by
        have h7 : 2 * V ≤ Real.exp (2 * V) := by
          linarith [Real.add_one_le_exp (2 * V)]
        have h8 : 12 * V ≤ V ^ 16 := by
          have h9 : 12 ≤ V ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hV10 15)
          rw [pow_succ V 15]
          exact mul_le_mul_of_nonneg_right h9 hV0.le
        refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h10 : 0 ≤ 2 * V * Real.exp (-(V ^ 16 / 4)) * (gridMeasure P).real E' :=
        mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) measureReal_nonneg
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hvsum h10).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right h6 measureReal_nonneg
    -- a failing node moves the normalized trace
    have hdrift : 20 * Real.log u * a ≤ lam := by
      refine le_trans ?_ hth1
      have h1 : a ≤ Cm * (1 / Real.sqrt u + 2 * L * u ^ (-(0.02 : ℝ)) / c') :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hra) hCm.le
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq ?_
      ring
    have hincl : E' ∩ {ω | ω ∈ Gd k₁ ∧ ¬ ∀ j, k₀ ≤ j → j ≤ k₁ →
          GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂} ⊆
        F ∪ (E' ∩ {ω | ∃ J ≤ K, lam ≤ ∑ j ∈ Finset.range J, Δ j ω}) := by
      rintro ω ⟨hE, hG, hnot⟩
      by_cases hfr : ∃ j < K, drawAt ω (k₀ + j) ∉ S j
      · obtain ⟨j, hj, hj'⟩ := hfr
        exact Or.inl (Set.mem_biUnion (Finset.mem_range.2 hj) ⟨hE, hj'⟩)
      refine Or.inr ⟨hE, ?_⟩
      obtain ⟨j, hj0, hj1, hj⟩ : ∃ j, k₀ ≤ j ∧ j ≤ k₁ ∧
          ¬ GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂ := by
        by_contra hcon
        exact hnot fun j h1 h2 => by_contra fun h3 => hcon ⟨j, h1, h2, h3⟩
      obtain ⟨J, rfl⟩ : ∃ J, j = k₀ + J := Nat.exists_eq_add_of_le hj0
      have hJ : J ≤ K := by omega
      refine ⟨J, hJ, ?_⟩
      set tr : ℕ → ℝ := fun i => normTr (nodeSt g u E n₀ (H0 ω) (k₀ + i) ω) S₀ D with htr
      have hsrc := normTr_src (hreal ω) hγ (hG (k₀ + J) hj0 hj1).1.1
      have hbig : 1 - δ₀ / 2 < tr J := by
        by_contra hcon
        rw [not_lt] at hcon
        exact hj (normTr_gc hsrc hD hr1 hrc ⟨by linarith, by linarith⟩ (min_le_left _ _)
          (min_le_right _ _) hcon)
      have hfirst : tr 0 ≤ 1 - δ₀ := (hsubA hE).2.2.2.trans_eq hδ₀c
      have hterm : ∀ i, i < K → Δ i ω + mj i (Yf i ω) = tr (i + 1) - tr i := by
        intro i hi
        have hχ : (Gd (k₀ + i)).indicator (fun _ => (1 : ℝ)) ω = 1 :=
          Set.indicator_of_mem (s := Gd (k₀ + i)) (a := ω)
            (fun j' h1 h2 => hG j' h1 (h2.trans (by omega))) _
        have hz : drawAt ω (k₀ + i) ∈ S i := by
          by_contra h
          exact hfr ⟨i, hi, h⟩
        have hstepv : g.stepVarN (1 / u) (k₀ + i) = v i := by
          have h1 : g.stepVarN (1 / u) (k₀ + i) = g.stepVar (1 / u) ⟨k₀ + i, hjn i hi⟩ :=
            dite_eq_left (hjn i hi)
          rw [h1]
          simp only [hvdef, GridNodes.stepVar, (htime i hi).1, (htime i hi).2]
        have hnext : nodePt g u n₀ (k₀ + (i + 1)) ω =
            (nativeX g (1 / u) n₀ (k₀ + i) ω + Real.sqrt (v i) • drawAt ω (k₀ + i),
              s (i + 1)) := by
          have h1 := normTr_native_succ g (1 / u) n₀ (hjn i hi) ω
          rw [hstepv] at h1
          exact Prod.ext h1 rfl
        have e1 : tr (i + 1) = nt ⟨H0 ω, hreal ω⟩
            (nativeX g (1 / u) n₀ (k₀ + i) ω + Real.sqrt (v i) • drawAt ω (k₀ + i))
            (s (i + 1)) := by
          simp only [htr, hnt, nodeSt, hnext]
        have e2 : tr i = nt ⟨H0 ω, hreal ω⟩ (nativeX g (1 / u) n₀ (k₀ + i) ω) (s i) := rfl
        rw [e1, e2]
        simp only [hΔdef, ite_eq_left hi, sub_add_cancel]
        simp only [hφ, hYf, hχ, one_mul, Set.indicator_of_mem hz]
      have hsum : (∑ i ∈ Finset.range J, Δ i ω) + ∑ i ∈ Finset.range J, mj i (Yf i ω) =
          tr J - tr 0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_range_sub tr J]
        exact Finset.sum_congr rfl fun i hi => hterm i ((Finset.mem_range.1 hi).trans_le hJ)
      have hm : ∑ i ∈ Finset.range J, mj i (Yf i ω) ≤ lam := by
        have h1 : ∑ i ∈ Finset.range J, mj i (Yf i ω) ≤
            ∑ i ∈ Finset.range J, (s (i + 1) - s i) * a :=
          Finset.sum_le_sum fun i hi =>
            (le_abs_self _).trans (hstep i ((Finset.mem_range.1 hi).trans_le hJ) ω).2.1
        have h2 : ∑ i ∈ Finset.range J, (s (i + 1) - s i) * a ≤
            ∑ i ∈ Finset.range K, (s (i + 1) - s i) * a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ) fun i hi _ =>
            mul_nonneg (sub_pos.2 (hs_lt i (Finset.mem_range.1 hi))).le ha0
        have h3 : ∑ i ∈ Finset.range K, (s (i + 1) - s i) * a = (s K - s 0) * a := by
          rw [← Finset.sum_mul, Finset.sum_range_sub]
        exact h1.trans (h2.trans (h3.trans_le
          ((mul_le_mul_of_nonneg_right hs_len ha0).trans hdrift)))
      linarith
    have hfin : (gridMeasure P).real (E' ∩ {ω | ω ∈ Gd k₁ ∧ ¬ ∀ j, k₀ ≤ j → j ≤ k₁ →
          GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂}) ≤
        Real.exp (-w) * (gridMeasure P).real E' := by
      refine (measureReal_mono hincl).trans ((measureReal_union_le _ _).trans ?_)
      refine (add_le_add hFle htail').trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (normTr_exp_sum hw2 hwu) measureReal_nonneg
    have h1 := ENNReal.ofReal_le_ofReal hfin
    rwa [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_measureReal (measure_ne_top _ _)] at h1
  -- the union over the frames
  have hcover : ∀ ω, GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c' → ω ∈ Gd k₁ →
      ∃ i, ω ∈ A i := by
    intro ω hGC hG
    have hNk : ω ∈ Nd k₀ := hG k₀ le_rfl h01
    have hsrc := normTr_src (hreal ω) hγ hNk.1.1
    obtain ⟨r, D, hr1, hrc, hD, hle⟩ := normTr_frame hsrc hc hlist.1 hGC
    have hrq := normTr_le_q hD
    set r' : Fin (q + 1) := ⟨r, by omega⟩ with hr'
    have hopen : IsOpen {f : {f : Fin q → Fin r'.val → ℝ // (Matrix.of f)ᵀ * Matrix.of f = 1} |
        normTr (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ (Matrix.of f.val) < 1 / (1 + c' / 2)} :=
      isOpen_lt (normTr_cont hsrc S₀) continuous_const
    have hlt : 1 / (1 + c') < 1 / (1 + c' / 2) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    obtain ⟨f, hf1, hf2⟩ := (hSdd r').exists_mem_open hopen
      ⟨⟨fun i j => D i j, hD⟩, hle.trans_lt hlt⟩
    exact ⟨⟨r', ⟨f, hf1⟩⟩, hNk, hr1, hrc, le_of_lt hf2⟩
  have hsub : Ev ∩ {ω | GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c' ∧
        GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
        ¬ ∀ j, k₀ ≤ j → j ≤ k₁ → GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂} ⊆
      ⋃ m, (Ev ∩ disjointed B m) ∩ {ω | ω ∈ Gd k₁ ∧ ¬ ∀ j, k₀ ≤ j → j ≤ k₁ →
        GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂} := by
    rintro ω ⟨hE, hGC, hgood, hy, hnot⟩
    have hG : ω ∈ Gd k₁ := fun j h1 h2 => ⟨hgood j h1 h2, hy j h1 h2⟩
    obtain ⟨i, hi⟩ := hcover ω hGC hG
    have h1 : ω ∈ ⋃ m, disjointed B m := by
      rw [iUnion_disjointed]
      refine Set.mem_iUnion.2 ⟨Encodable.encode i, ?_⟩
      simp only [hB, Encodable.encodek₂, Option.elim_some]
      exact hi
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
    exact Set.mem_iUnion.2 ⟨m, ⟨hE, hm⟩, hG, hnot⟩
  have hm : ∀ m, gridMeasure P ((Ev ∩ disjointed B m) ∩ {ω | ω ∈ Gd k₁ ∧
        ¬ ∀ j, k₀ ≤ j → j ≤ k₁ → GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂}) ≤
      ENNReal.ofReal (Real.exp (-w)) * gridMeasure P (Ev ∩ disjointed B m) := by
    intro m
    cases hd : Encodable.decode₂ (Σ r : Fin (q + 1), Sd r) m with
    | none =>
      have h1 : disjointed B m = ∅ := by
        refine Set.subset_empty_iff.1 ((disjointed_subset B m).trans_eq ?_)
        simp only [hB, hd, Option.elim_none]
      simp [h1]
    | some i =>
      refine hcore i _ (@MeasurableSet.inter _ (gridPast k₀) _ _ hEv (hBm m))
        (Set.inter_subset_right.trans ((disjointed_subset B m).trans_eq ?_))
      simp only [hB, hd, Option.elim_some]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum hm).trans ?_))
  have hdis : Pairwise (Function.onFun Disjoint fun m => Ev ∩ disjointed B m) := fun a a' ha =>
    (disjoint_disjointed B ha).mono Set.inter_subset_right Set.inter_subset_right
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis
    fun m => gridPast_le k₀ _ (@MeasurableSet.inter _ (gridPast k₀) _ _ hEv (hBm m))]
  exact mul_le_mul_right (measure_mono (Set.iUnion_subset fun m => Set.inter_subset_left)) _

end AndersonEdge
