module

public import AndersonEdge.Returns.PatchBlocks
public import Anderson2D.Flow.SourceCaps

/-!
# Objects of the sources of one interval

§16 [sec:sources]: the outputs `R₀∂^jG_sξ` and the pairings `η*∂^jG_sξ` in both orientations, the
form `B_s` of Proposition 18 [pr:sources] on a coefficient space, the bounds (16.1) [eq:F58] for a
coefficient map, the condition at the start, and the hypotheses at one state.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- `∂^jG` for `w = φ/ℓ_s`, or `∂^j(G*)` with the commutator after the adjoint (`rev = true`),
§16.1 [sub:sources-1]. -/
def srcDer (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) : Matrix (Site l) (Site l) ℂ :=
  derIter (lipW d φ) j (if rev then d.Gᴴ else d.G)

/-- The output `Z_j = R₀∂^jGξ` of (16.1) [eq:F58], `R₀ = diag √(β_s y)`. -/
def srcOut (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    Site l → ℂ := (Rmat d * srcDer d φ j rev) *ᵥ ξ

/-- `N_j = ‖Z_j‖₂²`, §16.2 [sub:sources-2]. -/
def outN (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) : ℝ :=
  l2sq (srcOut d φ j rev ξ)

/-- `F_j = ‖Z_j‖⁴_{4,c}`, §16.2 [sub:sources-2]. -/
def outF (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) : ℝ :=
  wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 4

/-- The pairing `A_j = η*∂^jGξ`, §16.2 [sub:sources-2]. -/
def srcPair (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (η ξ : Site l → ℂ) : ℂ :=
  star η ⬝ᵥ (srcDer d φ j rev *ᵥ ξ)

/-- The imaginary part (`im = true`) or the real part of a complex number. -/
def partC (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

/-- The form `B_s(f) = (Df)*(Im G_s)Df + κ r(f)²` of Proposition 18 [pr:sources] for the
coefficient map `D` of `n` complex coefficients and a size `r`. -/
def normForm (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (r : (Fin n → ℂ) → ℝ) (f : Fin n → ℂ) : ℝ :=
  (star (D *ᵥ f) ⬝ᵥ (d.G *ᵥ (D *ᵥ f))).im + κ * r f ^ 2

/-- The form `B_s(f) = (Df)*(Im G_s)Df + κ|f|²` with the Euclidean norm of the coefficients. -/
def mapForm (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) (f : Fin n → ℂ) :
    ℝ := (star (D *ᵥ f) ⬝ᵥ (d.G *ᵥ (D *ᵥ f))).im + κ * ∑ i, ‖f i‖ ^ 2

/-- The bounds (16.1) [eq:F58] through order `m`, both orientations, for the coefficient map `D`
and a form `B` on the coefficients. -/
def OutBounds (d : RespData l) (φ : Site l → ℝ) (m : ℕ) (C : ℕ → ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (B : (Fin n → ℂ) → ℝ) : Prop :=
  ∀ (rev : Bool) (f : Fin n → ℂ),
    (∀ j ≤ m, Real.sqrt (l2sq (srcOut d φ j rev (D *ᵥ f))) +
      wNorm 4 d.mass (srcOut d φ j rev (D *ᵥ f)) ≤ C j * Real.sqrt (B f)) ∧
    ∀ j, 1 ≤ j → j ≤ m → ∀ g : Fin n → ℂ,
      ‖srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)‖ ≤ C j * Real.sqrt (B g) * Real.sqrt (B f)

/-- The condition at the start of the source space, §16.3 [sub:sources-3]: `N_j ≤ B/4`,
`F_j ≤ B²/4` and `|A_j| ≤ √(BB)/4` for the Euclidean form at `K₀`, both orientations. -/
def StartBounds (d : RespData l) (K₀ : ℝ) (φ : Site l → ℝ) (m : ℕ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) : Prop :=
  ∀ (rev : Bool) (f : Fin n → ℂ), ∀ j ≤ m,
    outN d φ j rev (D *ᵥ f) ≤ mapForm d K₀ D f / 4 ∧
    outF d φ j rev (D *ᵥ f) ≤ mapForm d K₀ D f ^ 2 / 4 ∧
    (1 ≤ j → ∀ g : Fin n → ℂ, ‖srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)‖ ≤
      Real.sqrt (mapForm d K₀ D g) * Real.sqrt (mapForm d K₀ D f) / 4)

/-- The hypotheses of §16 at one state `(Z, s)`: the root with its guard, the high tests of
(15.5) [eq:F37] on a partition, the mass constant `K_V`, and `J₀, J_ν ≤ K_J`. -/
structure SrcNode (gp : GuardPar) (sc : Schedule) (KV KJ : ℝ) (ν : ℕ)
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l) :
    Prop where
  /-- The matrix at the start is real symmetric. -/
  sym : RealSym H0
  /-- The energy is bounded. -/
  energy : |E| ≤ 4
  /-- `0 < γ ≤ 1`. -/
  width : 0 < γ ∧ γ ≤ 1
  /-- The time is nonnegative. -/
  time : 0 ≤ s
  /-- There is a positive root with a strict gap. -/
  dom : (Z, s) ∈ rootDomain' H0 E γ
  /-- The guard. -/
  guard : RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40
  /-- The sides of the partition are in `[ℓ/2, 2ℓ]`. -/
  cells : G.Comparable (1 / 2) 2 (ellOf (stateData' H0 E γ (Z, s)))
  /-- The high tests on the partition. -/
  matrix : MatrixBounds sc (stateData' H0 E γ (Z, s)) s G
  /-- The masses of balls of radius `Rℓ` are at most `K_V R²`. -/
  mass : ∀ a, ∀ R : ℝ, 1 ≤ R →
    ∑ b, (if (stateData' H0 E γ (Z, s)).rho a b ≤ R then (stateData' H0 E γ (Z, s)).mass b else 0) ≤
      KV * R ^ 2
  /-- The low moments. -/
  moments : (stateData' H0 E γ (Z, s)).J 0 ≤ KJ ∧ (stateData' H0 E γ (Z, s)).J ν ≤ KJ

/-- The coefficient map `(z, a) ↦ Wz + ae_x` of (24.6) [eq:G62] and (42.3) [eq:L37]. -/
def joinCol {n : ℕ} (W : Matrix (Site l) (Fin n) ℂ) (x : Site l) :
    Matrix (Site l) (Fin (n + 1)) ℂ := fun y => Fin.snoc (W y) (if y = x then 1 else 0)

/-! ### Units, chords and the coefficient map -/

private theorem objects_der_smul (w : Site l → ℝ) (c : ℂ) (A : Matrix (Site l) (Site l) ℂ) :
    commW w (c • A) = c • der w A := by
  unfold commW der diagR
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem objects_iter_smul (w : Site l → ℝ) (j : ℕ) (c : ℂ)
    (A : Matrix (Site l) (Site l) ℂ) : (commW w)^[j] (c • A) = c • derIter w j A := by
  induction j generalizing A with
  | zero => simp [derIter]
  | succ j ih =>
    rw [Function.iterate_succ_apply, objects_der_smul, ih]
    simp only [derIter, Function.iterate_succ_apply]

private theorem objects_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d (lipW d φ) j rev = (d.m : ℂ) • srcDer d φ j rev := by
  have h : (if rev then (gPr d)ᴴ else gPr d) = (d.m : ℂ) • (if rev then d.Gᴴ else d.G) := by
    cases rev
    · simp [gPr]
    · simp [gPr, conjTranspose_smul]
  unfold gj srcDer
  rw [h, objects_iter_smul]

/-- `√(β y/u) · u · u^{−1/2} = √(β y)`. -/
private theorem objects_unit {m : ℝ} (hm : 0 < m) (β y : ℝ) :
    Real.sqrt (β / m * y) * (m * (Real.sqrt m)⁻¹) = Real.sqrt (β * y) := by
  have h0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  have h1 : m * (Real.sqrt m)⁻¹ = Real.sqrt m := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  rw [h1, div_mul_eq_mul_div, Real.sqrt_div' _ hm.le, div_mul_cancel₀ _ h0]

/-- `u^{−1/2} · u · u^{−1/2} = 1`. -/
private theorem objects_unit_sq {m : ℝ} (hm : 0 < m) :
    ((Real.sqrt m)⁻¹ : ℂ) * ((m : ℂ) * ((Real.sqrt m)⁻¹ : ℂ)) = 1 := by
  have h0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  have h1 : (Real.sqrt m)⁻¹ * (m * (Real.sqrt m)⁻¹) = 1 := by
    rw [← div_eq_mul_inv m, Real.div_sqrt, inv_mul_cancel₀ h0]
  exact_mod_cast h1

private theorem objects_star_smul (c : ℝ) (η : Site l → ℂ) :
    star ((c⁻¹ : ℂ) • η) = (c⁻¹ : ℂ) • star η := by
  rw [star_smul]
  congr 1
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

/-- A function of period `2π` and Lipschitz constant `1` along the circle of `l` sites. -/
private theorem objects_arc {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hf : ∀ s t, |f s - f t| ≤ |s - t|) (a b : ZMod l) :
    |(l : ℝ) / (2 * Real.pi) * f (2 * Real.pi * (a.val : ℝ) / l) -
      (l : ℝ) / (2 * Real.pi) * f (2 * Real.pi * (b.val : ℝ) / l)| ≤ (a - b).val := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hpi := Real.pi_pos
  have h1 : ((b.val + (a - b).val) % l : ℕ) = a.val := by
    rw [← ZMod.val_add, add_sub_cancel]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, b.val + (a - b).val = a.val + q * l :=
    ⟨(b.val + (a - b).val) / l, by
      have := Nat.mod_add_div (b.val + (a - b).val) l
      rw [h1] at this
      rw [mul_comm _ l]
      exact this.symm⟩
  have hqR : (b.val : ℝ) + ((a - b).val : ℝ) = a.val + q * l := by exact_mod_cast hq
  have h2 : f (2 * Real.pi * (a.val : ℝ) / l) =
      f (2 * Real.pi * ((b.val : ℝ) + ((a - b).val : ℝ)) / l) := by
    have e : 2 * Real.pi * ((b.val : ℝ) + ((a - b).val : ℝ)) / l =
        2 * Real.pi * (a.val : ℝ) / l + q * (2 * Real.pi) := by
      rw [hqR]
      field_simp
    rw [e]
    exact (hp.nat_mul q _).symm
  have h3 := hf (2 * Real.pi * ((b.val : ℝ) + ((a - b).val : ℝ)) / l)
    (2 * Real.pi * (b.val : ℝ) / l)
  have e3 : 2 * Real.pi * ((b.val : ℝ) + ((a - b).val : ℝ)) / l - 2 * Real.pi * (b.val : ℝ) / l =
      2 * Real.pi / l * ((a - b).val : ℝ) := by ring
  rw [e3, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / l * ((a - b).val : ℝ))] at h3
  rw [h2, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (l : ℝ) / (2 * Real.pi))]
  calc _ ≤ (l : ℝ) / (2 * Real.pi) * (2 * Real.pi / l * ((a - b).val : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp

private theorem objects_arc_cyclic {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi))
    (hf : ∀ s t, |f s - f t| ≤ |s - t|) (a b : ZMod l) :
    |(l : ℝ) / (2 * Real.pi) * f (2 * Real.pi * (a.val : ℝ) / l) -
      (l : ℝ) / (2 * Real.pi) * f (2 * Real.pi * (b.val : ℝ) / l)| ≤ cyclicDist a b := by
  unfold cyclicDist
  rw [Nat.cast_min]
  refine le_min (objects_arc hp hf a b) ?_
  rw [abs_sub_comm]
  exact objects_arc hp hf b a

/-- The outputs and the pairings in the units of the generator: `z_j(ξ/√u) = R₀∂^jGξ` and
`R_s(ξ/√u) = ξ*(Im G)ξ`, (15.4) [eq:dictionary]. -/
theorem srcOut_dictionary (d : RespData l) (hm : 0 < d.m) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (η ξ : Site l → ℂ) :
    zj d (lipW d φ) j rev (((Real.sqrt d.m)⁻¹ : ℂ) • ξ) = srcOut d φ j rev ξ ∧
      star (((Real.sqrt d.m)⁻¹ : ℂ) • η) ⬝ᵥ
          (gj d (lipW d φ) j rev *ᵥ (((Real.sqrt d.m)⁻¹ : ℂ) • ξ)) = srcPair d φ j rev η ξ ∧
      srcR d (((Real.sqrt d.m)⁻¹ : ℂ) • ξ) = (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im := by
  have hu := objects_unit_sq hm
  refine ⟨?_, ?_, ?_⟩
  · funext x
    unfold zj srcOut Rmat
    rw [objects_gj, smul_mulVec, mulVec_smul, ← mulVec_mulVec, mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    have e := objects_unit hm d.β (d.y x)
    have eC : ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * ((d.m : ℂ) * ((Real.sqrt d.m)⁻¹ : ℂ)) =
        ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) := by
      unfold RespData.h
      exact_mod_cast e
    rw [← eC]
    ring
  · unfold srcPair
    rw [objects_gj, objects_star_smul, smul_mulVec, mulVec_smul, smul_dotProduct,
      dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc (d.m : ℂ), ← mul_assoc, hu, one_mul]
  · unfold srcR gPr
    rw [objects_star_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
      dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc (d.m : ℂ), ← mul_assoc, hu, one_mul]

/-- The four chords of §16.1 [sub:sources-1] are coordinates `φ/ℓ_s` with `φ` Lipschitz. -/
theorem srcChord (d : RespData l) (i : Fin 4) :
    chord (ellOf d) i = lipW d (chord 1 i) ∧ IsLip (chord (l := l) 1 i) := by
  constructor
  · funext x
    unfold chord lipW ellOf
    rw [← mul_assoc]
    congr 1
    rw [mul_one, one_div, ← div_div, div_inv_eq_mul, mul_comm]
  · intro x y
    have hs1 := objects_arc_cyclic Real.sin_periodic Real.abs_sin_sub_sin_le x.1 y.1
    have hs2 := objects_arc_cyclic Real.sin_periodic Real.abs_sin_sub_sin_le x.2 y.2
    have hc1 := objects_arc_cyclic Real.cos_periodic Real.abs_cos_sub_cos_le x.1 y.1
    have hc2 := objects_arc_cyclic Real.cos_periodic Real.abs_cos_sub_cos_le x.2 y.2
    have h1 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := by
      unfold torusDist
      exact_mod_cast le_max_left _ _
    have h2 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := by
      unfold torusDist
      exact_mod_cast le_max_right _ _
    unfold chord
    rw [mul_one]
    fin_cases i
    · exact hc1.trans h1
    · exact hs1.trans h1
    · exact hc2.trans h2
    · exact hs2.trans h2

/-- (16.1) [eq:F58] is monotone in the constants and in the form; in particular it passes from
the rate `1/100` of `κ_s` to every smaller rate, as in (34.2) [eq:restr]. -/
theorem OutBounds.mono {d : RespData l} {φ : Site l → ℝ} {m m' : ℕ} {C C' : ℕ → ℝ} {n : ℕ}
    {D : Matrix (Site l) (Fin n) ℂ} {B B' : (Fin n → ℂ) → ℝ} (h : OutBounds d φ m C D B)
    (hm : m' ≤ m) (hC : ∀ j, 0 ≤ C j ∧ C j ≤ C' j) (hB : ∀ f, B f ≤ B' f) :
    OutBounds d φ m' C' D B' := by
  have hs : ∀ f, Real.sqrt (B f) ≤ Real.sqrt (B' f) := fun f => Real.sqrt_le_sqrt (hB f)
  have h1 : ∀ j f, C j * Real.sqrt (B f) ≤ C' j * Real.sqrt (B' f) := fun j f =>
    mul_le_mul (hC j).2 (hs f) (Real.sqrt_nonneg _) ((hC j).1.trans (hC j).2)
  intro rev f
  refine ⟨fun j hj => ((h rev f).1 j (hj.trans hm)).trans (h1 j f), fun j hj hj' g => ?_⟩
  exact ((h rev f).2 j hj (hj'.trans hm) g).trans (mul_le_mul (h1 j g) (hs f) (Real.sqrt_nonneg _)
    (mul_nonneg ((hC j).1.trans (hC j).2) (Real.sqrt_nonneg _)))

omit [NeZero l] in
private theorem objects_joinCol {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) (x : Site l)
    (z : Fin n → ℂ) (a : ℂ) :
    joinCol (toC W) x *ᵥ (Fin.snoc z a : Fin (n + 1) → ℂ) = srcVec W x z a := by
  funext y
  simp only [joinCol, srcVec, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Pi.add_apply, Pi.single_apply, ite_mul, one_mul, zero_mul]

private theorem objects_mapForm {d : RespData l} {κ : ℝ} {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ)
    (x : Site l) (z : Fin n → ℂ) (a : ℂ) :
    mapForm d κ (joinCol (toC W) x) (Fin.snoc z a : Fin (n + 1) → ℂ) = srcForm d κ W x z a := by
  unfold mapForm srcForm
  rw [objects_joinCol, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The bounds for `(z, a) ↦ Wz + ae_x`, written with `srcVec` and the matrices `G`, `G*`. -/
private theorem objects_split {d : RespData l} {m : ℕ} {C : ℕ → ℝ} {n : ℕ}
    {W : Matrix (Site l) (Fin n) ℝ} {x : Site l} {B : (Fin (n + 1) → ℂ) → ℝ} {i : Fin 4}
    (h : OutBounds d (chord 1 i) m C (joinCol (toC W) x) B) (z : Fin n → ℂ) (a : ℂ) :
    (∀ j ≤ m, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec W x z a)) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec W x z a) ≤
        C j * Real.sqrt (B (Fin.snoc z a))) ∧
    ∀ j, 1 ≤ j → j ≤ m → ∀ (z' : Fin n → ℂ) (a' : ℂ),
      ‖star (srcVec W x z' a') ⬝ᵥ (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a)‖ ≤
        C j * Real.sqrt (B (Fin.snoc z a)) * Real.sqrt (B (Fin.snoc z' a')) := by
  rw [(srcChord d i).1]
  refine ⟨fun j hj A hA => ?_, fun j h1 hj z' a' => ?_⟩
  · rcases hA with rfl | hA
    · have := (h false (Fin.snoc z a)).1 j hj
      rwa [objects_joinCol] at this
    · obtain rfl : A = d.Gᴴ := hA
      have := (h true (Fin.snoc z a)).1 j hj
      rwa [objects_joinCol] at this
  · have := (h false (Fin.snoc z a)).2 j h1 hj (Fin.snoc z' a')
    rw [objects_joinCol, objects_joinCol, mul_right_comm] at this
    exact this

/-- (16.1) [eq:F58] for the map `(z, a) ↦ Wz + ae_x` with the Euclidean form, along the four
chords, is the source bound `SourceCoeff` of (42.3) [eq:L37] and of the pairs of sites in (24.6)
[eq:G62]. -/
theorem sourceCoeff_of_out {d : RespData l} {κ : ℝ} {m : ℕ} {C : ℕ → ℝ} {n : ℕ}
    {W : Matrix (Site l) (Fin n) ℝ} {x : Site l}
    (h : ∀ i, OutBounds d (chord 1 i) m C (joinCol (toC W) x) (mapForm d κ (joinCol (toC W) x))) :
    SourceCoeff d κ m C W x := by
  intro i z a
  have h1 := objects_split (h i) z a
  simp only [objects_mapForm] at h1
  exact h1

/-- (16.1) [eq:F58] for the map `(z, a) ↦ Wz + ae_x` with the size `‖Wz‖₁ + |a|` along the four
chords is the source bound `SourceFirst` of (24.6) [eq:G62]. -/
theorem sourceFirst_of_out {d : RespData l} {κ : ℝ} {m : ℕ} {C : ℕ → ℝ} {n : ℕ}
    {W : Matrix (Site l) (Fin n) ℝ} {x : Site l}
    (h : ∀ i, OutBounds d (chord 1 i) m C (joinCol (toC W) x) (normForm d κ (joinCol (toC W) x)
      fun f => (∑ y, ‖(toC W *ᵥ fun i => f i.castSucc) y‖) + ‖f (Fin.last n)‖)) :
    SourceFirst d κ m C W x := by
  intro i z a
  have hF : ∀ (z : Fin n → ℂ) (a : ℂ), normForm d κ (joinCol (toC W) x)
      (fun f => (∑ y, ‖(toC W *ᵥ fun i => f i.castSucc) y‖) + ‖f (Fin.last n)‖)
      (Fin.snoc z a) = (star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
        κ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2 := fun z a => by
    unfold normForm
    rw [objects_joinCol]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h1 := objects_split (h i) z a
  simp only [hF] at h1
  exact h1

end AndersonEdge
