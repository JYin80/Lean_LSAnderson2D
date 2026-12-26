module

public import AndersonEdge.Gap.Main
public import AndersonEdge.Remesh.Curve
public import AndersonEdge.Remesh.Event
public import AndersonEdge.Remesh.Match
public import AndersonEdge.Remesh.Test

/-!
# The good event at two meshes and the pairs of states

The event on which the inverses are close, both spectra have gaps and the fourth norms are
polynomial, and the partner of every state near `v`, §69.5 [ss:limit:5].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The parameters of the comparison at two meshes: `R ≥ e^{3(1+|v|)}` and two periods whose scaled
sides are within two spacings of `R`, such as the even periods nearest to `R/h` and `R/h'`,
§69.5 [ss:limit:5]. -/
structure MeshRange (R v h h' : ℝ) (n n' : ℕ) : Prop where
  /-- The comparison size is large against the energy. -/
  R_ge : Real.exp (3 * (1 + |v|)) ≤ R
  /-- The first mesh is positive. -/
  h_pos : 0 < h
  /-- The first mesh is at most one. -/
  h_le : h ≤ 1
  /-- The second mesh is positive. -/
  h_pos' : 0 < h'
  /-- The second mesh is at most one. -/
  h_le' : h' ≤ 1
  /-- The first scaled side is close to `R`. -/
  side : |n * h - R| ≤ 2 * h
  /-- The second scaled side is close to `R`. -/
  side' : |n' * h' - R| ≤ 2 * h'

variable {k n n' : ℕ} [NeZero n] [NeZero n']

/-- The good event of §69.5 [ss:limit:5] for the passage from the first mesh to the second: the
inverses at zero differ by at most `R^{-(2H+3)}`, no gap up to `R` is below `R^{-a}`, and the
fourth norms on the second mesh are at most `R^K`. -/
structure MeshGood (S : Fin k → Set (ℝ × ℝ)) (c : Fin k → Site n) (c' : Fin k → Site n')
    (h h' R H a K : ℝ) (g : Fin k → ℝ) : Prop where
  /-- The inverses exist and are close, (8.2) [disp:proxy:2]. -/
  close : MeshClose S c c' h h' 0 (R ^ (-(2 * H + 3))) (R ^ (-(2 * H + 3))) g
  /-- The gaps on the first mesh. -/
  gap : ¬LowGap (gapK_isHermitian 1 h 0 (meshField S c g)) R (R ^ (-a))
  /-- The gaps on the second mesh. -/
  gap' : ¬LowGap (gapK_isHermitian 1 h' 0 (meshField S c' g)) R (R ^ (-a))
  /-- The fourth norms on the second mesh. -/
  four : FourBound h' R (R ^ K) (meshField S c' g)

/-! ### Numbers, ranges and gaps -/

/-- The number `e³` is at least `20`. -/
private theorem pair_exp : (20 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [e]
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ _ := by gcongr

/-- The numbers of the comparison size: `w = 1 + |v|`. -/
private theorem pair_numbers {R v : ℝ} (h : Real.exp (3 * (1 + |v|)) ≤ R) :
    20 ≤ R ∧ 2 * (1 + |v|) ≤ R ∧ 2 * (1 + |v|) ^ 2 ≤ R := by
  have h0 := abs_nonneg v
  have h1 : Real.exp 3 ≤ Real.exp (3 * (1 + |v|)) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 3 * (1 + |v|)) (by positivity)
  refine ⟨pair_exp.trans (h1.trans h), ?_, ?_⟩ <;> nlinarith

/-- The parameters are unchanged when the two meshes are exchanged. -/
private theorem pair_symm {R v h h' : ℝ} {n n' : ℕ} (H : MeshRange R v h h' n n') :
    MeshRange R v h' h n' n :=
  ⟨H.R_ge, H.h_pos', H.h_le', H.h_pos, H.h_le, H.side', H.side⟩

/-- The first mesh is in the range of the gap estimate, with error parameter `R`. -/
private theorem pair_gapRange {R v h h' : ℝ} {n n' : ℕ} (H : MeshRange R v h h' n n') :
    GapRange h R R n := by
  have h1 := (pair_numbers H.R_ge).1
  have h2 := abs_le.1 H.side
  have h3 := H.h_le
  exact ⟨H.h_pos, H.h_le, h1, le_rfl, by linarith, by linarith⟩

/-- The first mesh is a mesh for the comparison size `R` with the constant `2`. -/
private theorem pair_isMesh {R v h h' : ℝ} {n n' : ℕ} (H : MeshRange R v h h' n n') :
    IsMesh 2 R h n := by
  have h1 := (pair_numbers H.R_ge).1
  have h2 := abs_le.1 H.side
  have h3 := H.h_le
  exact ⟨by linarith, H.h_pos, H.h_le, by linarith, by linarith⟩

/-- The matrix with no added diagonal is the matrix of the mesh at energy zero. -/
private theorem pair_gapK {n : ℕ} [NeZero n] (h : ℝ) (U : Site n → ℝ) :
    gapK 1 h 0 U = meshK h 0 U := by
  have e : (Matrix.diagonal fun x => (((0 : Site n → ℝ) x : ℝ) : ℂ)) = (0 : Matrix _ _ ℂ) := by
    ext x y
    simp [Matrix.diagonal_apply]
  rw [gapK, addDiag, e, add_zero, scaledK, meshK, invDisorder]

/-- A small gap passes to an equal matrix. -/
private theorem pair_lowGap_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) {R ε : ℝ} (h : LowGap hB R ε) :
    LowGap hA R ε := by
  subst hAB
  exact h

/-- A real number with an eigenvector is one of the listed eigenvalues. -/
private theorem pair_eigen_index {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {v : ℝ} {f : n → ℂ} (hf : f ≠ 0) (h : K.mulVec f = (v : ℂ) • f) :
    ∃ i, hK.eigenvalues i = v := by
  have h1 : v ∈ spectrum ℝ K := by
    rw [spectrum.mem_iff]
    intro hu
    apply hf
    have h2 : (algebraMap ℝ (Matrix n n ℂ) v - K).mulVec f = 0 := by
      rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext x
      simp
    exact Matrix.mulVec_injective_of_isUnit hu (h2.trans (Matrix.mulVec_zero _).symm)
  rw [hK.spectrum_real_eq_range_eigenvalues] at h1
  exact h1

/-- A unit vector is not zero. -/
private theorem pair_unit_ne {n : Type*} [Fintype n] {f : n → ℂ} (h : ∑ x, ‖f x‖ ^ 2 = 1) :
    f ≠ 0 := by
  rintro rfl
  simp at h

/-- Two different eigenvalues within `ε`, the lower one at most `R`, give a small gap. -/
private theorem pair_lowGap_of_ne {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {R ε b b' : ℝ} {f g : n → ℂ} (hf : K.mulVec f = (b : ℂ) • f)
    (hg : K.mulVec g = (b' : ℂ) • g) (hf1 : ∑ x, ‖f x‖ ^ 2 = 1) (hg1 : ∑ x, ‖g x‖ ^ 2 = 1)
    (hne : b ≠ b') (hb : min b b' ≤ R) (h : |b - b'| ≤ ε) : LowGap hK R ε := by
  obtain ⟨i, hi⟩ := pair_eigen_index hK (pair_unit_ne hf1) hf
  obtain ⟨j, hj⟩ := pair_eigen_index hK (pair_unit_ne hg1) hg
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hi.symm.trans hj)
  have h' := abs_le.1 h
  rcases le_total b b' with hle | hle
  · exact ⟨i, j, hij, by rw [hi]; rwa [min_eq_left hle] at hb, by rw [hi, hj]; exact hle,
      by rw [hi, hj]; linarith [h'.1]⟩
  · exact ⟨j, i, hij.symm, by rw [hj]; rwa [min_eq_right hle] at hb, by rw [hi, hj]; exact hle,
      by rw [hi, hj]; linarith [h'.2]⟩

/-- The states of `H` on the upper branch are the eigenvectors of `K`. -/
private theorem pair_state {n : ℕ} [NeZero n] {h : ℝ} (hh : 0 < h) (V : Site n → ℝ) (e : ℝ)
    (ψ : Site n → ℂ) : TorusState (invDisorder h) V e ψ ↔
      (meshK h 0 V).mulVec ψ = ((branchCoord 1 h e : ℝ) : ℂ) • ψ ∧ ∑ y, ‖ψ y‖ ^ 2 = 1 := by
  have hsq : Real.sqrt (invDisorder h) = h⁻¹ := by
    unfold invDisorder
    rw [Real.sqrt_inv, Real.sqrt_sq hh.le]
  have hM : ((invDisorder h : ℝ) : ℂ) ≠ 0 := by
    have : 0 < invDisorder h := by
      unfold invDisorder
      positivity
    exact_mod_cast this.ne'
  have e1 : torusH 1 h V = hamiltonian (invDisorder h) V := by
    unfold torusH hamiltonian
    rw [hsq, Complex.ofReal_one, one_smul]
    congr 2
    funext x
    rw [div_inv_eq_mul, mul_comm]
  have e2 : (meshK h 0 V).mulVec ψ = ((invDisorder h : ℝ) : ℂ) •
      ((shiftedEdge h : ℂ) • ψ - (hamiltonian (invDisorder h) V).mulVec ψ) := by
    rw [meshK, torusK, e1, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, mul_zero, sub_zero, invDisorder]
  refine and_congr ?_ Iff.rfl
  rw [e2]
  constructor
  · intro he
    rw [he, ← sub_smul, smul_smul, branchCoord]
    refine congrArg (· • ψ) ?_
    push_cast
    ring
  · intro he
    have h1 := congrArg (fun u => ((invDisorder h : ℝ) : ℂ)⁻¹ • u) he
    simp only [smul_smul, inv_mul_cancel₀ hM, one_smul, branchCoord] at h1
    have h2 : (((invDisorder h : ℝ) : ℂ)⁻¹ *
        ((invDisorder h * (shiftedEdge h - 1 * e) : ℝ) : ℂ)) = (shiftedEdge h : ℂ) - e := by
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hM]
      ring
    rw [h2, sub_smul] at h1
    exact sub_right_injective h1

/-- The coordinate of the energy with coordinate `b` is `b`. -/
private theorem pair_coord_energy {h : ℝ} (hh : 0 < h) (b : ℝ) :
    branchCoord 1 h (branchEnergy 1 h b) = b := by
  unfold branchCoord branchEnergy invDisorder
  field_simp
  ring

/-- The energy with the coordinate of `e` is `e`. -/
private theorem pair_energy_coord {h : ℝ} (hh : 0 < h) (e : ℝ) :
    branchEnergy 1 h (branchCoord 1 h e) = e := by
  unfold branchCoord branchEnergy invDisorder
  field_simp
  ring

/-! ### The probability of the good event -/

/-- The good event fails with probability at most `C R^{-D}`, in both directions at once. The powers
`a` of the gaps and `K` of the fourth norm depend on `D` only; the power `H` of the accuracy is
chosen after them, and the power `A` of the meshes last, §69.5 [ss:limit:5]. -/
theorem meshGood_prob (D : ℝ) : ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ H : ℝ, 0 ≤ H → ∃ A C : ℝ, 0 < A ∧
    0 < C ∧ ∀ (R v h h' : ℝ) (n n' : ℕ) [NeZero n] [NeZero n'], MeshRange R v h h' n n' →
      h ≤ R ^ (-A) → h' ≤ R ^ (-A) →
      ∃ (k : ℕ) (S : Fin k → Set (ℝ × ℝ)) (c : Fin k → Site n) (c' : Fin k → Site n'),
        IsPieces S ∧ IsRefined n S c ∧ IsRefined n' S c' ∧
        stdGauss (Fin k) {g | ¬(MeshGood S c c' h h' R H a K g ∧
          MeshGood S c' c h' h R H a K g)} ≤ ENNReal.ofReal (C * R ^ (-D)) := by
  obtain ⟨a, Cg, ha, hCg, hgap⟩ := gap_fact D
  obtain ⟨K, Cf, hK, hCf, hfour⟩ := remesh_four D
  refine ⟨a, K, ha, hK, fun H hH => ?_⟩
  obtain ⟨A, hA, hev⟩ := remesh_event (J := 2 * H + 3) (b := max D 1) (by positivity)
    (by positivity)
  refine ⟨A, 1 + 2 * Cg + 2 * Cf, hA, by positivity, ?_⟩
  intro R v h h' n n' _ _ hR hh hh'
  have hR20 := (pair_numbers hR.R_ge).1
  have hR0 : 0 < R := by linarith
  obtain ⟨k, S, c, c', hS, hc, hc', hP⟩ := hev R h h' (by linarith) hR.h_pos hh hR.h_pos' hh' n n'
    hR.side hR.side'
  refine ⟨k, S, c, c', hS, hc, hc', ?_⟩
  have pull : ∀ {N : ℕ} [NeZero N] {d : Fin k → Site N} (_ : IsRefined N S d)
      (s : Set (Site N → ℝ)), stdGauss (Fin k) {g | meshField S d g ∈ s} ≤ noiseLaw N s := by
    intro N _ d hd s
    have hp := meshField_measurePreserving hS hd
    conv_rhs => rw [← hp.map_eq]
    exact Measure.le_map_apply hp.measurable.aemeasurable s
  have hZ : ∀ {N : ℕ} (x : Site N), |(0 : Site N → ℝ) x| ≤ R := fun x => by
    simpa using hR0.le
  have g1 := (pull hc _).trans (hgap h R R n (pair_gapRange hR) 1 (Or.inl rfl) false 0 hZ)
  have g2 := (pull hc' _).trans (hgap h' R R n' (pair_gapRange (pair_symm hR)) 1
    (Or.inl rfl) false 0 hZ)
  have f1 := (pull hc _).trans (hfour R h n (pair_isMesh hR))
  have f2 := (pull hc' _).trans (hfour R h' n' (pair_isMesh (pair_symm hR)))
  have hsub : {g | ¬(MeshGood S c c' h h' R H a K g ∧ MeshGood S c' c h' h R H a K g)} ⊆
      {g | ¬(MeshClose S c c' h h' 0 (R ^ (-(2 * H + 3))) (R ^ (-(2 * H + 3))) g ∧
        MeshClose S c' c h' h 0 (R ^ (-(2 * H + 3))) (R ^ (-(2 * H + 3))) g)} ∪
      ({g | meshField S c g ∈ {V | LowGap (gapK_isHermitian 1 h 0 (residual false V)) R
          (R ^ (-a))}} ∪
        {g | meshField S c' g ∈ {V | LowGap (gapK_isHermitian 1 h' 0 (residual false V)) R
          (R ^ (-a))}} ∪
      ({g | meshField S c g ∈ {V | ¬FourBound h R (R ^ K) V}} ∪
        {g | meshField S c' g ∈ {V | ¬FourBound h' R (R ^ K) V}})) := by
    intro g hg
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨⟨c1, c2⟩, ⟨g1, g2⟩, f1, f2⟩ := hno
    exact hg ⟨⟨c1, g1, g2, f2⟩, ⟨c2, g2, g1, f1⟩⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hP
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add g1 g2))
      ((measure_union_le _ _).trans (add_le_add f1 f2))))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : R ^ (-max D 1) ≤ R ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_max_left D 1])
  linarith

/-! ### The partner of a state -/

/-- **The partner of a state, §69.5 [ss:limit:5].** On the good event every eigenvector of the first
mesh with eigenvalue in `[v - 1, v + 1]` has a partner on the second mesh, with eigenvalue within
`R^{-H}` and with a curve at distance at most `R^{-H}` plus the cost of the dilation. -/
theorem meshGood_state {R v h h' H a K : ℝ} (hR : MeshRange R v h h' n n') (ha : 0 < a)
    (hH : a + 2 ≤ H) {S : Fin k → Set (ℝ × ℝ)} {c : Fin k → Site n} {c' : Fin k → Site n'}
    (hS : IsPieces S) (hc : IsRefined n S c) (hc' : IsRefined n' S c') {g : Fin k → ℝ}
    (hg : MeshGood S c c' h h' R H a K g) {b : ℝ} {f : Site n → ℂ} (hb : |b - v| ≤ 1)
    (hf : (meshK h 0 (meshField S c g)).mulVec f = (b : ℂ) • f) (hf1 : ∑ x, ‖f x‖ ^ 2 = 1) :
    ∃ (b' : ℝ) (f' : Site n' → ℂ), (meshK h' 0 (meshField S c' g)).mulVec f' = (b' : ℂ) • f' ∧
      ∑ x, ‖f' x‖ ^ 2 = 1 ∧ |b - b'| ≤ R ^ (-H) ∧ dist (torusCurve h f) (torusCurve h' f') ≤
        R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R) := by
  obtain ⟨r20, r1, r2⟩ := pair_numbers hR.R_ge
  have hR0 : 0 < R := by linarith
  set w : ℝ := 1 + |v| with hw
  have hw1 : 1 ≤ w := by
    rw [hw]
    linarith [abs_nonneg v]
  have hbw : |b| ≤ w := by
    have := abs_sub_abs_le_abs_sub b v
    rw [hw]
    linarith
  set δ : ℝ := R ^ (-(H + 1)) with hδ
  set ε : ℝ := R ^ (-(2 * H + 3)) with hε
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hR0 _
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hR0 _
  have eεδ : ε / δ = R ^ (-(2 : ℝ)) * R ^ (-H) := by
    rw [hε, hδ, ← Real.rpow_sub hR0, ← Real.rpow_add hR0]
    exact congrArg (R ^ ·) (by ring)
  have eδ : δ = R⁻¹ * R ^ (-H) := by
    rw [hδ, ← Real.rpow_neg_one, ← Real.rpow_add hR0]
    exact congrArg (R ^ ·) (by ring)
  have eR2 : R ^ (-(2 : ℝ)) = (R ^ 2)⁻¹ := by
    rw [Real.rpow_neg hR0.le]
    norm_num
  have hH1 : R ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hHa : R ^ (-H) ≤ (R ^ 2)⁻¹ * R ^ (-a) := by
    rw [← eR2, ← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hHp : 0 < R ^ (-H) := Real.rpow_pos_of_pos hR0 _
  have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hδw : 2 * w * δ ≤ 1 := by
    rw [eδ]
    calc 2 * w * (R⁻¹ * R ^ (-H)) ≤ R * (R⁻¹ * 1) := by gcongr
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ hR0.ne']
  -- the matrices
  set K₁ := meshK h 0 (meshField S c g) with hK₁
  set K₂ := meshK h' 0 (meshField S c' g) with hK₂
  have u₁ : IsUnit K₁.det := hg.close.fst
  have u₂ : IsUnit K₂.det := hg.close.snd
  have h₂ : K₂.IsHermitian := torusK_isHermitian _ _ _ _ _
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h0 : K₁.mulVec f = 0 := by
      rw [hf]
      simp
    have : f = 0 := by
      have := congrArg K₁⁻¹.mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ u₁, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    rw [this] at hf1
    simp at hf1
  have hbi : w⁻¹ ≤ |b⁻¹| := by
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.2 hb0) hbw
  have hδb : 2 * δ ≤ |b⁻¹| := by
    refine le_trans ?_ hbi
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  -- the partners are not large
  have hpart : ∀ b' : ℝ, |b'⁻¹ - b⁻¹| ≤ δ → b' ≠ 0 ∧ |b'| ≤ 2 * w := by
    intro b' h'
    have h1 : |b⁻¹| / 2 ≤ |b'⁻¹| := by
      have := abs_sub_abs_le_abs_sub b⁻¹ b'⁻¹
      rw [abs_sub_comm] at h'
      linarith
    have h2 : (2 * w)⁻¹ ≤ |b'⁻¹| := by
      refine le_trans ?_ h1
      rw [mul_inv]
      linarith
    have h3 : b' ≠ 0 := by
      rintro rfl
      rw [inv_zero, abs_zero] at h2
      have : 0 < (2 * w)⁻¹ := by positivity
      linarith
    refine ⟨h3, ?_⟩
    rw [abs_inv] at h2
    exact (inv_le_inv₀ (by positivity) (abs_pos.2 h3)).1 h2
  have hdiff : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → |x - y| = |x| * |y| * |x⁻¹ - y⁻¹| := by
    intro x y hx hy
    rw [← abs_mul, ← abs_mul, abs_sub_comm]
    refine congrArg _ ?_
    field_simp
  have hgap' : ¬LowGap h₂ R (R ^ (-a)) := fun hL =>
    hg.gap' (pair_lowGap_congr (pair_gapK h' _) _ h₂ hL)
  obtain ⟨b', f', θ, hb'0, hbd, hf', hf'1, hθ, hdist⟩ := inverse_match h₂ u₁ u₂
    (meshIso_isometry hS hc) (meshIso_isometry hS hc') (a := b) (ε := ε) hδ0
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)) (by
      rw [mul_div_assoc, eεδ, eR2]
      calc 2 * ((R ^ 2)⁻¹ * R ^ (-H)) ≤ 2 * ((20 ^ 2 : ℝ)⁻¹ * 1) := by gcongr
        _ < 1 := by norm_num) hg.close.op hδb (by
      intro b₁ b₂ g₁ g₂ e₁ e₂ n₁ n₂ ho hd₁ hd₂
      obtain ⟨z₁, l₁⟩ := hpart b₁ hd₁
      obtain ⟨z₂, l₂⟩ := hpart b₂ hd₂
      refine hgap' (lowGap_of_pair h₂ e₁ e₂ n₁ n₂ ho ((min_le_left _ _).trans ((le_abs_self _).trans
        (l₁.trans r1))) ?_)
      rw [hdiff z₁ z₂]
      have k1 : |b₁⁻¹ - b₂⁻¹| ≤ 2 * δ := by
        have := abs_sub_le b₁⁻¹ b⁻¹ b₂⁻¹
        rw [abs_sub_comm b⁻¹] at this
        linarith
      calc |b₁| * |b₂| * |b₁⁻¹ - b₂⁻¹| ≤ (2 * w) * (2 * w) * (2 * δ) := by gcongr
        _ = (2 * w) * (2 * w) * (2 * R⁻¹) * R ^ (-H) := by rw [eδ]; ring
        _ ≤ R * R * 1 * ((R ^ 2)⁻¹ * R ^ (-a)) := by
            gcongr
            rw [← div_eq_mul_inv, div_le_one hR0]
            linarith
        _ = R ^ (-a) := by field_simp) hf hf1
  obtain ⟨-, hb'w⟩ := hpart b' hbd
  refine ⟨b', f', hf', hf'1, ?_, ?_⟩
  · rw [hdiff hb0 hb'0, abs_sub_comm b⁻¹]
    calc |b| * |b'| * |b'⁻¹ - b⁻¹| ≤ w * (2 * w) * δ := by gcongr
      _ = 2 * w ^ 2 * (R⁻¹ * R ^ (-H)) := by rw [eδ]; ring
      _ ≤ R * (R⁻¹ * R ^ (-H)) := by gcongr
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul]
  · refine (meshCurve_dist hS hc hc' hR.h_pos hR.h_pos' hf1 hf'1 hθ).trans (add_le_add ?_ ?_)
    · calc 2 * Real.sqrt _ ≤ 2 * (4 * ε / δ) := by gcongr
        _ = 8 * ((R ^ 2)⁻¹ * R ^ (-H)) := by rw [mul_div_assoc, eεδ, eR2]; ring
        _ ≤ R ^ 2 * ((R ^ 2)⁻¹ * R ^ (-H)) := by gcongr; nlinarith
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    · have k1 := hg.four b' f' (hb'w.trans r1) hf' hf'1
      have k2 : Real.sqrt (R ^ K) = R ^ (K / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le]
        exact congrArg (R ^ ·) (by ring)
      have a1 := abs_le.1 hR.side
      have a2 := abs_le.1 hR.side'
      have p1 := hR.h_pos
      have p2 := hR.h_pos'
      have p3 := hR.h_le
      have k3 : R / 2 ≤ max (n * h) (n' * h') := le_max_of_le_left (by linarith)
      have k4 : |n * h - n' * h'| ≤ 2 * (h + h') := by rw [abs_le]; constructor <;> linarith
      have k5 : |n * h - n' * h'| / max (n * h) (n' * h') ≤ 2 ^ 2 * ((h + h') / R) := by
        calc |n * h - n' * h'| / max (n * h) (n' * h') ≤ 2 * (h + h') / (R / 2) := by gcongr
          _ = _ := by field_simp
      have k6 : Real.sqrt (|n * h - n' * h'| / max (n * h) (n' * h')) ≤
          2 * Real.sqrt ((h + h') / R) := by
        refine (Real.sqrt_le_sqrt k5).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      calc 2 * Real.sqrt ((n' : ℝ) ^ 2 * ∑ x, ‖f' x‖ ^ 4) *
            Real.sqrt (|n * h - n' * h'| / max (n * h) (n' * h'))
          ≤ 2 * R ^ (K / 2) * (2 * Real.sqrt ((h + h') / R)) := by
            gcongr
            rw [← k2]
            exact Real.sqrt_le_sqrt k1
        _ = _ := by ring

/-! ### The sums over the states -/

/-- The sums over the states of the two meshes on the good event, in one direction: the partners of
different states are different. The error is a small multiple of the number of states in
`[v - 1, v + 1]`, §69.5 [ss:limit:5]. -/
theorem meshGood_sum {R v h h' H a K : ℝ} (hR : MeshRange R v h h' n n') (ha : 0 < a)
    (hH : a + 2 ≤ H) {S : Fin k → Set (ℝ × ℝ)} {c : Fin k → Site n} {c' : Fin k → Site n'}
    (hS : IsPieces S) (hc : IsRefined n S c) (hc' : IsRefined n' S c') {g : Fin k → ℝ}
    (hg : MeshGood S c c' h h' R H a K g) {Λ : ℝ} {z : ℝ → ℝ} (hz : IsScaledTest v Λ z)
    (hz0 : ∀ u, 0 ≤ z u) {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    torusSum (invDisorder h) Set.univ (testWeight h z G) (meshField S c g) ≤
      torusSum (invDisorder h') Set.univ (testWeight h' z G) (meshField S c' g) +
      ENNReal.ofReal (Λ * (2 * R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R))) *
        torusSum (invDisorder h) (branchSet 1 h (Set.Icc (v - 1) (v + 1))) (fun _ _ => 1)
          (meshField S c g) := by
  obtain ⟨r20, r1, r2⟩ := pair_numbers hR.R_ge
  have hR0 : 0 < R := by linarith
  have hh := hR.h_pos
  have hh' := hR.h_pos'
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hz.bound 0)
  set V₁ := meshField S c g with hV₁
  set V₂ := meshField S c' g with hV₂
  set η : ℝ := R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R) with hη
  have hHp : 0 < R ^ (-H) := Real.rpow_pos_of_pos hR0 _
  have hη0 : 0 ≤ η := by
    have := Real.rpow_pos_of_pos hR0 (K / 2)
    positivity
  have hsmall : 2 * R ^ (-H) ≤ R ^ (-a) := by
    have e : R ^ (-H) ≤ R ^ (-(2 : ℝ)) * R ^ (-a) := by
      rw [← Real.rpow_add hR0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have e2 : R ^ (-(2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hR0.le, one_div]
      refine inv_anti₀ (by norm_num) ?_
      norm_num
      nlinarith
    have := Real.rpow_pos_of_pos hR0 (-a)
    nlinarith
  have gap₁ : ¬LowGap (torusK_isHermitian 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * 0) V₁) R
      (R ^ (-a)) := fun hL => hg.gap (pair_lowGap_congr (pair_gapK h _) _ _ hL)
  have gap₂ : ¬LowGap (torusK_isHermitian 1 h' (h' ^ 2)⁻¹ (shiftedEdge h' - h' ^ 2 * 0) V₂) R
      (R ^ (-a)) := fun hL => hg.gap' (pair_lowGap_congr (pair_gapK h' _) _ _ hL)
  have hvR : ∀ x : ℝ, |x - v| ≤ 1 → x ≤ R := fun x hx => by
    have h1 := (abs_le.1 hx).2
    have h2 := le_abs_self v
    linarith [abs_nonneg v]
  -- the energies of the states near `v`
  set T : Set ℝ := {e | |branchCoord 1 h e - v| ≤ 1 ∧ ∃ ψ, TorusState (invDisorder h) V₁ e ψ}
    with hT
  have hpart : ∀ e, |branchCoord 1 h e - v| ≤ 1 → ∀ ψ, TorusState (invDisorder h) V₁ e ψ →
      ∃ (b' : ℝ) (ψ' : Site n' → ℂ), (meshK h' 0 V₂).mulVec ψ' = (b' : ℂ) • ψ' ∧
        ∑ x, ‖ψ' x‖ ^ 2 = 1 ∧ |branchCoord 1 h e - b'| ≤ R ^ (-H) ∧
          dist (torusCurve h ψ) (torusCurve h' ψ') ≤ η := fun e he ψ hψ => by
    have h1 := (pair_state hh V₁ e ψ).1 hψ
    exact meshGood_state hR ha hH hS hc hc' hg he h1.1 h1.2
  choose! ψ₀ hψ₀ using fun e (he : e ∈ T) => he.2
  choose! b₀ f₀ q1 q2 q3 q4 using fun e (he : e ∈ T) => hpart e he.1 (ψ₀ e) (hψ₀ e he)
  set f₁ : ℝ → ℝ≥0∞ := fun e => ⨆ (ψ : Site n → ℂ) (_ : e ∈ Set.univ ∧
    TorusState (invDisorder h) V₁ e ψ), testWeight h z G e ψ with hf₁
  set f₂ : ℝ → ℝ≥0∞ := fun e => ⨆ (ψ : Site n' → ℂ) (_ : e ∈ Set.univ ∧
    TorusState (invDisorder h') V₂ e ψ), testWeight h' z G e ψ with hf₂
  set c₁ : ℝ → ℝ≥0∞ := fun e => ⨆ (ψ : Site n → ℂ)
    (_ : e ∈ branchSet 1 h (Set.Icc (v - 1) (v + 1)) ∧ TorusState (invDisorder h) V₁ e ψ), 1
    with hc₁
  have hsupp : Function.support f₁ ⊆ T := by
    intro e he
    by_contra hno
    apply he
    simp only [hf₁, ENNReal.iSup_eq_zero]
    intro ψ hψ
    have h1 : 1 < |branchCoord 1 h e - v| := by
      by_contra h2
      exact hno ⟨not_lt.1 h2, ψ, hψ.2⟩
    rw [testWeight, hz.supp _ h1, ENNReal.ofReal_zero, zero_mul]
  have hstep : ∀ e ∈ T, f₁ e ≤ f₂ (branchEnergy 1 h' (b₀ e)) +
      ENNReal.ofReal (Λ * (2 * R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R))) *
        c₁ e := by
    intro e he
    have hc1 : 1 ≤ c₁ e := by
      refine le_iSup₂_of_le (ψ₀ e) ⟨⟨branchCoord 1 h e, ?_, pair_energy_coord hh e⟩, hψ₀ e he⟩
        le_rfl
      have := abs_le.1 he.1
      exact ⟨by linarith, by linarith⟩
    refine le_trans ?_ (add_le_add le_rfl (le_mul_of_one_le_right' hc1))
    refine iSup₂_le fun ψ hψ => ?_
    obtain ⟨b', ψ', p1, p2, p3, p4⟩ := hpart e he.1 ψ hψ.2
    have hbb : b' = b₀ e := by
      by_contra hne
      refine gap₂ (pair_lowGap_of_ne _ p1 (q1 e he) p2 (q2 e he) hne ?_ ?_)
      · have k1 := (abs_le.1 p3).1
        have k2 := abs_le.1 he.1
        have k3 := le_abs_self v
        have k4 : R ^ (-H) ≤ 1 := by
          have : R ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          linarith
        refine (min_le_left _ _).trans ?_
        linarith [abs_nonneg v]
      · refine le_trans ?_ hsmall
        have := abs_sub_le b' (branchCoord 1 h e) (b₀ e)
        have p3' : |b' - branchCoord 1 h e| ≤ R ^ (-H) := by rwa [abs_sub_comm]
        linarith [q3 e he]
    subst hbb
    set b' := b₀ e with hb'
    have k1 : testWeight h' z G (branchEnergy 1 h' b') ψ' ≤ f₂ (branchEnergy 1 h' b') :=
      le_iSup₂_of_le ψ' ⟨Set.mem_univ _, (pair_state hh' V₂ _ ψ').2
        ⟨by rw [pair_coord_energy hh']; exact p1, p2⟩⟩ le_rfl
    refine le_trans ?_ (add_le_add k1 le_rfl)
    rw [testWeight, testWeight, pair_coord_energy hh', ← ENNReal.ofReal_mul (hz0 _),
      ← ENNReal.ofReal_mul (hz0 _), ← ENNReal.ofReal_add (mul_nonneg (hz0 _) (hG0 _))
        (by have := Real.rpow_pos_of_pos hR0 (K / 2); positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := branchCoord 1 h e
    have m1 : z x - z b' ≤ Λ * R ^ (-H) :=
      (le_abs_self _).trans ((hz.lip _ _).trans (by gcongr))
    have m2 : G (torusCurve h ψ) - G (torusCurve h' ψ') ≤ η := by
      have := hG.lip.dist_le_mul (torusCurve h ψ) (torusCurve h' ψ')
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
      exact (le_abs_self _).trans (this.trans p4)
    have m3 : G (torusCurve h ψ) ≤ 1 := (le_abs_self _).trans (hG.bound _)
    have m4 : z b' ≤ Λ := (le_abs_self _).trans (hz.bound _)
    have m5 := hz0 b'
    have m6 := hG0 (torusCurve h ψ)
    have n1 : (z x - z b') * G (torusCurve h ψ) ≤ Λ * R ^ (-H) := by
      have : (z x - z b') * G (torusCurve h ψ) ≤ Λ * R ^ (-H) * G (torusCurve h ψ) := by gcongr
      nlinarith [mul_nonneg hΛ hHp.le]
    have n2 : z b' * (G (torusCurve h ψ) - G (torusCurve h' ψ')) ≤ Λ * η := by
      calc _ ≤ z b' * η := by gcongr
        _ ≤ _ := by gcongr
    have n3 : Λ * (2 * R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R)) =
        Λ * R ^ (-H) + Λ * η := by rw [hη]; ring
    rw [n3]
    nlinarith
  have hinj : Function.Injective fun e : T => branchEnergy 1 h' (b₀ e) := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ hee
    have h1 : b₀ e = b₀ e' := by
      have := congrArg (branchCoord 1 h') hee
      simpa only [pair_coord_energy hh'] using this
    refine Subtype.ext ?_
    by_contra hne
    have hne' : branchCoord 1 h e ≠ branchCoord 1 h e' := fun h2 => hne
      ((pair_energy_coord hh e).symm.trans ((congrArg _ h2).trans (pair_energy_coord hh e')))
    have s1 := (pair_state hh V₁ e _).1 (hψ₀ e he)
    have s2 := (pair_state hh V₁ e' _).1 (hψ₀ e' he')
    refine gap₁ (pair_lowGap_of_ne _ s1.1 s2.1 s1.2 s2.2 hne'
      ((min_le_left _ _).trans (hvR _ he.1)) (le_trans ?_ hsmall))
    have := abs_sub_le (branchCoord 1 h e) (b₀ e) (branchCoord 1 h e')
    have k1 := q3 e he
    have k2 := q3 e' he'
    rw [← h1, abs_sub_comm] at k2
    linarith
  rw [torusSum, torusSum, torusSum]
  refine (le_of_eq ?_).trans (b := ∑' e : T, f₁ e) ?_
  · exact (tsum_subtype_eq_of_support_subset hsupp).symm
  calc ∑' e : T, f₁ e ≤ ∑' e : T, (f₂ (branchEnergy 1 h' (b₀ e)) +
        ENNReal.ofReal (Λ * (2 * R ^ (-H) + 4 * R ^ (K / 2) * Real.sqrt ((h + h') / R))) *
          c₁ e) := tsum_le_tsum fun e => hstep e e.property
    _ = (∑' e : T, f₂ (branchEnergy 1 h' (b₀ e))) + ENNReal.ofReal _ * ∑' e : T, c₁ e := by
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        gcongr
        · exact tsum_comp_le_tsum_of_injective hinj f₂
        · exact tsum_comp_le_tsum_of_injective Subtype.val_injective c₁

end AndersonEdge
