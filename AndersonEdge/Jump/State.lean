module

public import AndersonEdge.Jump.Weight
public import AndersonEdge.Lift.Residual
public import AndersonEdge.Restart.Scale
public import Anderson2D.Flow.Entrance

/-!
# The state before the change

§35 [sec:compress]: the four inputs at the time `i` in one record, for a native potential, the
marked diagonal, and signed blocks in layers.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The state at the elapsed time `r` of the outstanding matrix `A − ∑_jB_j + diag(Z₁ + Z₂)`, with
the native potential `Z₁` and the marked diagonal `Z₂ = −d`, §35 [sec:compress]. All powers of `u`
are at most `u^κ`, the bounds of the kernel are `e^b`, and `m` is the order of the weight. -/
structure JumpIn (κ : ℝ) (m : ℕ) (u h E r b : ℝ) (Z₁ Z₂ : Site l → ℝ) {nl : ℕ}
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l) :
    Prop where
  /-- The ranges of the size, the mesh, the side and the energy. -/
  scale : RestartScale l u h E
  /-- `u ≥ 2`, `r ≥ 0`, `b ≥ 1` and `u ≤ e^b`. -/
  range : 2 ≤ u ∧ 0 ≤ r ∧ 1 ≤ b ∧ Real.log u ≤ b
  /-- (22.2) [eq:G28] and (22.3) [eq:G29] for the native potential. -/
  native : LocalGood h (u ^ κ) 0 (u ^ κ) Z₁
  /-- The local second norm of the marked diagonal, (35.3) [eq:I3]. -/
  marked : LocalDiag h (u ^ κ) Z₂
  /-- The signed blocks. -/
  blocks : SignedLayers h (u ^ κ) cg B
  /-- There is a gapped positive root at the clock `r − 2 log h`. -/
  root : (fun a => Z₁ a + Z₂ a, r - 2 * Real.log h) ∈
    rootDomain' (Anderson2D.hopping l - ∑ j, B j) E (1 / u)
  /-- The state of that root. -/
  state : d = stateData' (Anderson2D.hopping l - ∑ j, B j) E (1 / u)
    (fun a => Z₁ a + Z₂ a, r - 2 * Real.log h)
  /-- (35.7) [eq:I8] for the kernel. -/
  weight : WBound (ellOf d) m d.G (Real.exp b)
  /-- (35.7) [eq:I8] for `1/y`. -/
  low : ∀ x, Real.exp (-b) ≤ d.y x

/-! ### The numbers, the root and the kernel -/

/-- The hopping matrix minus real symmetric blocks is real symmetric. -/
private lemma jumpState_realSym {nl : ℕ} {B : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hB : ∀ j, RealSym (B j)) : RealSym (Anderson2D.hopping l - ∑ j, B j) := by
  have h1 : RealSym (∑ j, B j) := by
    refine Finset.sum_induction B RealSym (fun a b ha hb => ⟨ha.1.add hb.1, fun x z => ?_⟩)
      ⟨isHermitian_zero, fun x z => by simp⟩ fun j _ => hB j
    rw [Matrix.add_apply, Complex.add_im, ha.2, hb.2, add_zero]
  have h2 := Anderson2D.Probe.realSym_hopping (l := l)
  refine ⟨h2.1.sub h1.1, fun x z => ?_⟩
  rw [Matrix.sub_apply, Complex.sub_im, h2.2, h1.2, sub_zero]

/-- On the domain the root field is a positive root of the pencil. -/
private lemma jumpState_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s)) := by
  obtain ⟨ν, q, hν⟩ := hp
  rw [(rootField_eq' (p := (Z, s)) hH hν hγ).2]
  exact hν.1

/-- `β = h²e^{−r}/u` at `γ = 1/u` and the clock `r − 2 log h`. -/
private lemma jumpState_var {u h r : ℝ} (hh : 0 < h) :
    remVar (1 / u) (r - 2 * Real.log h) = h ^ 2 * Real.exp (-r) / u := by
  have h1 : Real.exp (-(r - 2 * Real.log h)) = Real.exp (-r) * h ^ 2 := by
    have h2 : -(r - 2 * Real.log h) = -r + ((2 : ℕ) : ℝ) * Real.log h := by push_cast; ring
    rw [h2, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hh]
  unfold remVar
  rw [h1]
  ring

/-- `hℓ = ue^{r/2}` and `βℓ² = u` from `𝔪 = u` and `β = h²e^{−r}/u`. -/
private lemma jumpState_len {d : RespData l} {u h r : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-r) / u) :
    h * ellOf d = u * Real.exp (r / 2) ∧ d.β * ellOf d ^ 2 = u := by
  have he : Real.exp (-r) = (Real.exp (r / 2))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have hp := Real.exp_pos (r / 2)
  have h1 : d.h = (h * (Real.exp (r / 2))⁻¹ / u) ^ 2 := by
    unfold RespData.h
    rw [hβ, hm, he]
    ring
  have h2 : ellOf d = u * Real.exp (r / 2) / h := by
    unfold ellOf
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp
  constructor
  · rw [h2]; field_simp
  · rw [h2, hβ, he]; field_simp

/-- The inverse pencil of a real symmetric matrix with any diagonal field is symmetric. -/
private lemma jumpState_symm {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hR : ∀ x z, (H x z).im = 0) (E β : ℝ) (ν : Site l → ℂ) (x z : Site l) :
    (fieldPencil H E β ν)⁻¹ x z = (fieldPencil H E β ν)⁻¹ z x := by
  have h1 : Hᵀ = H := by
    ext a b
    have h2 := hH.apply a b
    rw [Matrix.transpose_apply, ← h2]
    exact (Complex.conj_eq_iff_im.2 (hR b a)).symm
  have h3 : (fieldPencil H E β ν)ᵀ = fieldPencil H E β ν := by
    unfold fieldPencil
    rw [transpose_sub, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      diagonal_transpose, h1]
  have h4 := congrFun (congrFun (transpose_nonsing_inv (fieldPencil H E β ν)) z) x
  rw [h3, Matrix.transpose_apply] at h4
  exact h4

/-- The row identity: the imaginary part of the diagonal equation at a positive root. -/
private lemma jumpState_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    {ν : Site l → ℂ} (hν : IsPositiveRoot H E β ν) (x : Site l) :
    ∑ z, β * ‖(fieldPencil H E β ν)⁻¹ x z‖ ^ 2 * (ν z).im = (ν x).im := by
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil H E β ν := ⟨_, rfl⟩
  have hdet : IsUnit P.det := hP ▸ hν.1
  have hx : ν x = P⁻¹ x x := hP ▸ hν.2.1 x
  rw [← hP]
  have h1 : Pᴴ - P = diagonal fun z => 2 * Complex.I * (β : ℂ) * ((ν z).im : ℂ) := by
    have h2 : Pᴴ = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        (β : ℂ) • diagonal (star ν) := by
      rw [hP]
      unfold fieldPencil
      rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
        conjTranspose_one, diagonal_conjTranspose, hH.eq, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
    rw [h2, hP]
    unfold fieldPencil
    ext a c
    by_cases hac : a = c
    · subst hac
      simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, Pi.star_apply,
        smul_eq_mul, Complex.star_def]
      have h8 := Complex.sub_conj (ν a)
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h8
      linear_combination (β : ℂ) * h8
    · simp [diagonal_apply_ne _ hac]
  have h3 : P⁻¹ - P⁻¹ᴴ = P⁻¹ * (Pᴴ - P) * P⁻¹ᴴ := by
    have h4 : Pᴴ * P⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul P hdet, conjTranspose_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h4, Matrix.mul_one,
      nonsing_inv_mul P hdet, Matrix.one_mul]
  have h5 := congrFun (congrFun h3 x) x
  rw [h1, Matrix.sub_apply, conjTranspose_apply, Matrix.mul_apply] at h5
  have h6 : ∀ z, (P⁻¹ * diagonal fun z => 2 * Complex.I * (β : ℂ) * ((ν z).im : ℂ)) x z *
      P⁻¹ᴴ z x = 2 * Complex.I * ((β * ‖P⁻¹ x z‖ ^ 2 * (ν z).im : ℝ) : ℂ) := fun z => by
    have h7 := Complex.mul_conj' (P⁻¹ x z)
    rw [mul_diagonal, conjTranspose_apply, Complex.star_def]
    push_cast
    linear_combination (2 * Complex.I * (β : ℂ) * ((ν z).im : ℂ)) * h7
  rw [Finset.sum_congr rfl fun z _ => h6 z, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Complex.star_def, Complex.sub_conj, ← hx] at h5
  have h8 := congrArg Complex.im h5
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at h8
  linarith

/-- The numbers of a state in the domain, (35.2) [eq:I2]: `𝔪 = u`, `β = h²e^{−r}/u ≤ h²`,
`hℓ = ue^{r/2}`, `ν = diag G`, `y > 0`, the symmetry and the invertibility of the kernel, and the
row identity `|Q|y = y`. -/
theorem jumpIn_basic {κ : ℝ} {m : ℕ} {u h E r b : ℝ} {Z₁ Z₂ : Site l → ℝ} {nl : ℕ}
    {cg : Fin nl → Spatial.CellGrid l} {B : Fin nl → Matrix (Site l) (Site l) ℂ} {d : RespData l}
    (H : JumpIn κ m u h E r b Z₁ Z₂ cg B d) :
    d.m = u ∧ d.β = h ^ 2 * Real.exp (-r) / u ∧ h * ellOf d = u * Real.exp (r / 2) ∧
      d.β * ellOf d ^ 2 = u ∧ (∀ x, d.ν x = d.G x x) ∧ (∀ x, 0 < d.y x) ∧
      (∀ x z, d.G x z = d.G z x) ∧ IsUnit d.G.det ∧
      ∀ x, ∑ z, d.β * ‖d.G x z‖ ^ 2 * d.y z = d.y x := by
  have hu : 0 < u := by linarith [H.range.1]
  have hh := H.scale.mesh.1
  have hγ : 0 < 1 / u := one_div_pos.2 hu
  have hR := jumpState_realSym (fun j => H.blocks.real j)
  have hroot := jumpState_root hR hγ H.root
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = Anderson2D.hopping l - ∑ j, B j := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Site l → ℝ, Z = fun a => Z₁ a + Z₂ a := ⟨_, rfl⟩
  have hstate := H.state
  rw [← hH0] at hR hroot hstate
  rw [← hZ] at hroot hstate
  have hm : d.m = u := by
    rw [hstate]
    simp only [stateData', one_div_one_div]
  have hβs : d.β = remVar (1 / u) (r - 2 * Real.log h) := by
    rw [hstate]
    simp only [stateData']
  have hν : d.ν = rootField' H0 E (1 / u) (Z, r - 2 * Real.log h) := by
    rw [hstate]
    simp only [stateData']
  have hG : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := by
    rw [hβs, hν, hstate]
    simp only [stateData', stateG']
  rw [← hβs, ← hν] at hroot
  have hβ : d.β = h ^ 2 * Real.exp (-r) / u := hβs.trans (jumpState_var hh)
  have hherm : (respHam' H0 Z).IsHermitian :=
    hR.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))
  have hreal : ∀ x z, (respHam' H0 Z x z).im = 0 := by
    intro x z
    unfold respHam'
    rw [Matrix.add_apply, Complex.add_im, hR.2, zero_add]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [diagonal_apply_ne _ hxz]
  obtain ⟨hlen, hwid⟩ := jumpState_len hu hh hm hβ
  refine ⟨hm, hβ, hlen, hwid, fun x => ?_, fun x => hroot.2.2 x, fun x z => ?_, ?_, fun x => ?_⟩
  · rw [hG]; exact hroot.2.1 x
  · rw [hG]; exact jumpState_symm hherm hreal E d.β d.ν x z
  · rw [hG]; exact isUnit_nonsing_inv_det _ hroot.1
  · rw [hG]; exact jumpState_ward hherm hroot x

/-! ### A real diagonal in the base matrix -/

omit [NeZero l] in
/-- Equal predicates give equal choices. -/
private lemma jumpState_choose {α : Type} {P P' : α → Prop} (h : P = P') (a : ∃ x, P x)
    (b : ∃ x, P' x) : a.choose = b.choose := by
  subst h
  rfl

/-- The root field depends on the pencil matrix and the clock only. -/
private lemma jumpState_rootField {A A' : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ}
    {Z Z' : Site l → ℝ} (h : respHam' A Z = respHam' A' Z') :
    rootField' A E γ (Z, s) = rootField' A' E γ (Z', s) := by
  have hiff : (Z, s) ∈ rootDomain' A E γ ↔ (Z', s) ∈ rootDomain' A' E γ := by
    unfold rootDomain'
    simp only [Set.mem_ofPred_eq, h]
  unfold rootField'
  by_cases hm : (Z, s) ∈ rootDomain' A E γ
  · rw [dite_eq_left hm, dite_eq_left (hiff.1 hm)]
    exact jumpState_choose (by rw [h]) _ _
  · rw [dite_eq_right hm, dite_eq_right (mt hiff.2 hm)]

omit [NeZero l] in
/-- A real diagonal of the base matrix adds to the potential in the pencil. -/
private lemma jumpState_pencil (H0 : Matrix (Site l) (Site l) ℂ) (Z V : Site l → ℝ) :
    respHam' (H0 + diagonal fun x => (V x : ℂ)) Z = respHam' H0 (fun x => Z x + V x) := by
  have h1 : (diagonal fun x => (V x : ℂ)) + (diagonal fun x => (Z x : ℂ)) =
      diagonal fun x => ((Z x + V x : ℝ) : ℂ) := by
    rw [diagonal_add]
    exact congrArg diagonal (funext fun x => by push_cast; ring)
  unfold respHam'
  rw [add_assoc, h1]

/-- A real diagonal may be put into the base matrix or into the potential: the pencils are equal, so
the domains and the states are equal. -/
theorem state_shift (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z V : Site l → ℝ) :
    ((Z, s) ∈ rootDomain' (H0 + diagonal fun x => (V x : ℂ)) E γ ↔
      (fun x => Z x + V x, s) ∈ rootDomain' H0 E γ) ∧
    stateData' (H0 + diagonal fun x => (V x : ℂ)) E γ (Z, s) =
      stateData' H0 E γ (fun x => Z x + V x, s) := by
  have hP := jumpState_pencil H0 Z V
  refine ⟨?_, ?_⟩
  · unfold rootDomain'
    simp only [Set.mem_ofPred_eq, hP]
  · have hν : rootField' (H0 + diagonal fun x => (V x : ℂ)) E γ (Z, s) =
        rootField' H0 E γ (fun x => Z x + V x, s) := jumpState_rootField hP
    unfold stateData' stateG'
    dsimp only
    rw [hν, hP]

end AndersonEdge
