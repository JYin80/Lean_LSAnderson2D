module

public import AndersonEdge.Cumul.Mesh
public import AndersonEdge.Mesh.Count
public import AndersonEdge.Mesh.Moments

/-!
# The inverses of two meshes and the fourth norm of the states

The coupling of (8.2) [disp:proxy:2] at the parameter zero with free powers for the error and for
the failure, and the bound of the fourth norm of the eigenvectors from (8.12) [disp:proxy:12] on an
event, as they are used in §69.5 [ss:limit:5].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The operator norm of a difference does not depend on the order of the two matrices. -/
private theorem event_op_symm {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    opOn (A - B) Finset.univ Finset.univ = opOn (B - A) Finset.univ Finset.univ := by
  unfold opOn
  rw [← neg_sub B A, Matrix.submatrix_neg, Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, norm_neg]

/-- The Hilbert–Schmidt norm of a difference does not depend on the order of the two matrices. -/
private theorem event_hs_symm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hsOn (A - B) Finset.univ Finset.univ = hsOn (B - A) Finset.univ Finset.univ := by
  unfold hsOn
  simp only [Matrix.sub_apply, norm_sub_rev]

/-- The event of (8.2) [disp:proxy:2] does not depend on the order of the two meshes. -/
private theorem event_close_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {N N' : ℕ} [NeZero N]
    [NeZero N'] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} {h h' u ε δ : ℝ}
    {g : ι → ℝ} (H : MeshClose S c c' h h' u ε δ g) : MeshClose S c' c h' h u ε δ g := by
  refine ⟨H.snd, H.fst, ?_, ?_⟩
  · have := H.op
    rw [meshDiff] at this ⊢
    rwa [event_op_symm]
  · have := H.hs
    rw [meshDiff] at this ⊢
    rwa [event_hs_symm]

/-- (8.2) [disp:proxy:2] at the parameter zero with error `R^{-J}` and failure `R^{-b}` for any
`J`, `b`, on two periods whose scaled sides are within two spacings of `R`: "for arbitrary fixed
`B₁`, `J` this is possible by taking `A` sufficiently large", §69.5 [ss:limit:5]. The two meshes
are not ordered, and the inverses exist on the event. -/
theorem remesh_event {J b : ℝ} (hJ : 0 < J) (hb : 0 < b) : ∃ A : ℝ, 0 < A ∧ ∀ R h h' : ℝ,
    4 ≤ R → 0 < h → h ≤ R ^ (-A) → 0 < h' → h' ≤ R ^ (-A) → ∀ (n n' : ℕ) [NeZero n] [NeZero n'],
    |n * h - R| ≤ 2 * h → |n' * h' - R| ≤ 2 * h' →
    ∃ (k : ℕ) (S : Fin k → Set (ℝ × ℝ)) (c : Fin k → Site n) (c' : Fin k → Site n'),
      IsPieces S ∧ IsRefined n S c ∧ IsRefined n' S c' ∧
      stdGauss (Fin k) {g | ¬(MeshClose S c c' h h' 0 (R ^ (-J)) (R ^ (-J)) g ∧
        MeshClose S c' c h' h 0 (R ^ (-J)) (R ^ (-J)) g)} ≤ ENNReal.ofReal (R ^ (-b)) := by
  obtain ⟨A, hA, H⟩ := mesh_compare_power (A := 16) (b := b) (J := J) (by norm_num) hb hJ
  -- the case where the second mesh is the finer one
  have key : ∀ R h h' : ℝ, 4 ≤ R → 0 < h' → h' ≤ h → h ≤ R ^ (-A) →
      ∀ (n n' : ℕ) [NeZero n] [NeZero n'], |n * h - R| ≤ 2 * h → |n' * h' - R| ≤ 2 * h' →
      ∃ (k : ℕ) (S : Fin k → Set (ℝ × ℝ)) (c : Fin k → Site n) (c' : Fin k → Site n'),
        IsPieces S ∧ IsRefined n S c ∧ IsRefined n' S c' ∧
        stdGauss (Fin k) {g | ¬(MeshClose S c c' h h' 0 (R ^ (-J)) (R ^ (-J)) g ∧
          MeshClose S c' c h' h 0 (R ^ (-J)) (R ^ (-J)) g)} ≤ ENNReal.ofReal (R ^ (-b)) := by
    intro R h h' hR hh hhh hhR n n' _ _ hn hn'
    have h1 : h ≤ 1 := hhR.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    have hP := round_meshPair hR hh hhh h1 hn hn'
    have hP' : IsMeshPair 16 R h' h n' n := by
      have p1 := hP.fst
      have p2 := hP.snd
      have q1 : 0 ≤ (n' : ℝ) * h' := mul_nonneg (Nat.cast_nonneg _) p1.pos.le
      have q2 : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) p2.pos.le
      exact ⟨⟨p1.two_le, p1.pos, p1.le_one, by linarith [p1.le_side], by linarith [p1.side_le]⟩,
        ⟨p2.two_le, p2.pos, p2.le_one, by linarith [p2.le_side], by linarith [p2.side_le]⟩, hP.le,
        hP.side.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) p2.pos.le)⟩
    obtain ⟨k, θ, S, c', c, tile, hS, hc', hc, hT, hν⟩ :=
      exists_refTiling (R := R) (by linarith) n' n
    refine ⟨k, S, c, c', hS, hc, hc', le_trans (measure_mono ?_)
      (H R h' h 0 n' n hP' hhR (by rw [abs_zero]; positivity) S c' c tile _ hS hc' hc hT hν)⟩
    intro g hg hq
    exact hg ⟨event_close_symm hq, hq⟩
  refine ⟨A, hA, fun R h h' hR hh hhR hh' hhR' n n' _ _ hn hn' => ?_⟩
  rcases le_total h' h with hle | hle
  · exact key R h h' hR hh' hle hhR n n' hn hn'
  · obtain ⟨k, S, c, c', h1, h2, h3, h4⟩ := key R h' h hR hh hle hhR' n' n hn' hn
    exact ⟨k, S, c', c, h1, h3, h2, by simpa only [and_comm] using h4⟩

/-- The step densities of the eigenvectors of `K` with eigenvalue in `[-R, R]` have, in unit
coordinates, square integral at most `B`, §69.5 [ss:limit:5]. -/
def FourBound {n : ℕ} [NeZero n] (h R B : ℝ) (V : Site n → ℝ) : Prop :=
  ∀ (b : ℝ) (g : Site n → ℂ), |b| ≤ R → (meshK h 0 V).mulVec g = (b : ℂ) • g →
    ∑ x, ‖g x‖ ^ 2 = 1 → (n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ B

/-- A constant is at most the power of `R ≥ 2` with its ceiling as exponent. -/
private theorem event_const_le {R C : ℝ} (hR : 2 ≤ R) : C ≤ R ^ (⌈C⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  calc C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    _ ≤ (2 : ℝ) ^ ⌈C⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ R ^ ⌈C⌉₊ := pow_le_pow_left₀ (by norm_num) hR _

/-- The left side of (8.5) [disp:proxy:5] is measurable in the noise. -/
private theorem event_measurable_meshP {n : ℕ} [NeZero n] (r : ℝ) :
    Measurable fun V : Site n → ℝ => meshP r V := by
  have h1 (a : Site n → ℂ) (x : Site n) : Measurable fun V => gridMult a V x := by
    unfold gridMult gridHat
    fun_prop
  have h2 (x : Site n) : Measurable fun V : Site n → ℝ => massField r V x := h1 _ x
  have h3 (x : Site n) : Measurable fun V : Site n → ℝ => meshZ r V x := by
    unfold meshZ gridQuad nbrSum
    fun_prop
  have h4 (k : Site n) : Measurable fun V : Site n → ℝ =>
      gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k := by
    unfold gridHat
    fun_prop
  unfold meshP gridSup holderSemi sobSq
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Real.measurable_exp.comp (Measurable.iSup fun x => (h2 x).norm)
  · refine Measurable.iSup fun x => ?_
    fun_prop
  · fun_prop

/-- The left side of (8.5) [disp:proxy:5] is nonnegative. -/
private theorem event_meshP_nonneg {n : ℕ} [NeZero n] (r : ℝ) (V : Site n → ℝ) :
    0 ≤ meshP r V := by
  unfold meshP holderSemi
  refine add_nonneg (add_nonneg (Real.exp_nonneg _) ?_) (Real.sqrt_nonneg _)
  exact Real.iSup_nonneg fun p => div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

/-- "The fourth norm of each embedded eigenvector is polynomial on the form event",
§69.5 [ss:limit:5], from (8.12) [disp:proxy:12] and (8.5) [disp:proxy:5]. -/
theorem remesh_four (D : ℝ) : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (R h : ℝ) (n : ℕ) [NeZero n],
    IsMesh 2 R h n → noiseLaw n {V | ¬FourBound h R (R ^ K) V} ≤ ENNReal.ofReal (C * R ^ (-D)) := by
  obtain ⟨Cm, hCm, Hm⟩ := meshP_moment (A := 16) (p := 2) (by norm_num) le_rfl
  obtain ⟨Ce, hCe, He⟩ := meshK_eigen_four_le (A := 2) (by norm_num)
  -- the exponent of the bound for the random constant
  set q : ℝ := Cm + max D 0 / 2 with hq
  have hq0 : 0 ≤ q := add_nonneg hCm.le (div_nonneg (le_max_right _ _) (by norm_num))
  have hK : 0 < (⌈Ce⌉₊ : ℝ) + (3 + q) * Ce :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (by linarith) hCe)
  refine ⟨(⌈Ce⌉₊ : ℝ) + (3 + q) * Ce, Cm ^ 2, hK, by positivity, ?_⟩
  intro R h n _ hM
  have hR := hM.two_le
  have hR0 : 0 < R := by linarith
  have hM' : IsMesh 16 R h n := by
    have q2 : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hM.pos.le
    exact ⟨hR, hM.pos, hM.le_one, by linarith [hM.le_side], by linarith [hM.side_le]⟩
  obtain ⟨k, θ, S, c, c', tile, hS, hc, hc', hT, hν⟩ := exists_refTiling hR n n
  have hmom := Hm R h n hM' S c tile _ hS hc hT hν
  have hpres := meshField_measurePreserving hS hc
  set X : (Fin k → ℝ) → ℝ := fun g => meshP (n * h) (meshField S c g) with hX
  -- the Markov inequality at the second moment
  have hB : 0 < R ^ q := Real.rpow_pos_of_pos hR0 _
  have hmk : stdGauss (Fin k) {g | R ^ q ≤ X g} ≤ ENNReal.ofReal (Cm ^ 2 * R ^ (-D)) := by
    have h1 := mul_meas_ge_le_pow_eLpNorm' (stdGauss (Fin k)) (p := ENNReal.ofReal 2) (f := X)
      (by simp) (by simp) (ENNReal.ofReal (R ^ q))
    rw [ENNReal.toReal_ofReal (by norm_num)] at h1
    have h2 : ENNReal.ofReal (R ^ q) ^ (2 : ℝ) * stdGauss (Fin k) {g | R ^ q ≤ X g} ≤
        ENNReal.ofReal (Cm * R ^ Cm) ^ (2 : ℝ) := by
      refine le_trans (mul_le_mul_right (measure_mono fun g hg => ?_) _) (h1.trans ?_)
      · exact (ENNReal.ofReal_le_ofReal (le_trans hg (le_abs_self _))).trans
          (by rw [← Real.norm_eq_abs, ofReal_norm])
      · exact ENNReal.rpow_le_rpow hmom (by norm_num)
    rw [ENNReal.ofReal_rpow_of_pos hB, ENNReal.ofReal_rpow_of_pos (by positivity)] at h2
    have h3 : stdGauss (Fin k) {g | R ^ q ≤ X g} ≤
        ENNReal.ofReal ((Cm * R ^ Cm) ^ (2 : ℝ)) / ENNReal.ofReal ((R ^ q) ^ (2 : ℝ)) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h2
    refine h3.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (Cm * R ^ Cm) ^ (2 : ℝ) / (R ^ q) ^ (2 : ℝ) = Cm ^ 2 * R ^ (-max D 0) := by
      have e1 : Cm * 2 - q * 2 = -max D 0 := by rw [hq]; ring
      rw [Real.mul_rpow hCm.le (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le,
        ← Real.rpow_mul hR0.le, mul_div_assoc, ← Real.rpow_sub hR0, Real.rpow_two, e1]
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (neg_le_neg (le_max_left _ _))) (sq_nonneg _)
  -- the same event for the field of the mesh
  have hXm : Measurable fun V : Site n → ℝ => meshP (n * h) V := event_measurable_meshP _
  have hpre : stdGauss (Fin k) {g | R ^ q ≤ X g} =
      noiseLaw n {V | R ^ q ≤ meshP (n * h) V} := by
    rw [← hpres.measure_preimage (measurableSet_le measurable_const hXm).nullMeasurableSet]
    simp only [hX, Set.preimage_ofPred_eq]
  rw [hpre] at hmk
  refine le_trans (measure_mono fun V hV => ?_) hmk
  by_contra hlt
  have hP : meshP (n * h) V ≤ R ^ q := (not_le.1 hlt).le
  refine hV fun b g hb hg hg1 => ?_
  have h1 := He R h n hM 0 b V g
    (hg.trans (funext fun x => by rw [Pi.smul_apply, smul_eq_mul]))
  have hP0 : 0 ≤ meshP (n * h) V := event_meshP_nonneg _ _
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have := NeZero.pos n
    positivity
  have hmass : gridMass g = ((n : ℝ) ^ 2)⁻¹ := by rw [gridMass, hg1, mul_one]
  rw [hmass, abs_zero, zero_add, meshBd, abs_abs] at h1
  have h2 : (n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ Ce * (R * (1 + |b|) * meshP (n * h) V) ^ Ce := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((n : ℝ) ^ 2) ^ 2)
    have e1 : ((n : ℝ) ^ 2) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ∑ x, ‖g x‖ ^ 4) =
        (n : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 4 := by field_simp
    have e2 : ((n : ℝ) ^ 2) ^ 2 * (Ce * (R * (1 + |b|) * meshP (n * h) V) ^ Ce *
        (((n : ℝ) ^ 2)⁻¹) ^ 2) = Ce * (R * (1 + |b|) * meshP (n * h) V) ^ Ce := by
      rw [mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hn.ne', one_pow, mul_one]
    rwa [e1, e2] at this
  refine h2.trans ?_
  have h3 : R * (1 + |b|) * meshP (n * h) V ≤ R ^ (3 + q) := by
    have hbR : 1 + |b| ≤ R * R := by nlinarith
    calc R * (1 + |b|) * meshP (n * h) V ≤ R * (R * R) * R ^ q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbR hR0.le) hP hP0 (by positivity)
      _ = R ^ (3 + q) := by
          rw [Real.rpow_add hR0 3 q, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  calc Ce * (R * (1 + |b|) * meshP (n * h) V) ^ Ce
      ≤ R ^ (⌈Ce⌉₊ : ℝ) * (R ^ (3 + q)) ^ Ce := by
        have h0 : 0 ≤ R * (1 + |b|) * meshP (n * h) V := by positivity
        exact mul_le_mul (event_const_le hR) (Real.rpow_le_rpow h0 h3 hCe.le)
          (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hR0.le _)
    _ = R ^ ((⌈Ce⌉₊ : ℝ) + (3 + q) * Ce) := by rw [← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]

/-- "The change in the factor `s⁻²` is `O((h+h')/R³)`", §69.5 [ss:limit:5]. -/
theorem remesh_area {R r r' h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (h1 : 4 * h ≤ R)
    (h2 : 4 * h' ≤ R) (hr : |r - R| ≤ 2 * h) (hr' : |r' - R| ≤ 2 * h') :
    |(r ^ 2)⁻¹ - (r' ^ 2)⁻¹| ≤ 32 * (h + h') / R ^ 3 := by
  have a := abs_le.1 hr
  have b := abs_le.1 hr'
  have hR : 0 < R := by linarith
  have r1 : R / 2 ≤ r := by linarith
  have r2 : R / 2 ≤ r' := by linarith
  have hr0 : 0 < r := by linarith
  have hr0' : 0 < r' := by linarith
  have e : (r ^ 2)⁻¹ - (r' ^ 2)⁻¹ = (r' - r) * ((r * r' ^ 2)⁻¹ + (r ^ 2 * r')⁻¹) := by
    field_simp
    ring
  have k1 : (r * r' ^ 2)⁻¹ ≤ (R ^ 3 / 8)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    calc R ^ 3 / 8 = R / 2 * (R / 2) ^ 2 := by ring
      _ ≤ r * r' ^ 2 := by gcongr
  have k2 : (r ^ 2 * r')⁻¹ ≤ (R ^ 3 / 8)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    calc R ^ 3 / 8 = (R / 2) ^ 2 * (R / 2) := by ring
      _ ≤ r ^ 2 * r' := by gcongr
  have k3 : |r' - r| ≤ 2 * (h + h') := by
    rw [abs_le]
    constructor <;> linarith
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (r * r' ^ 2)⁻¹ + (r ^ 2 * r')⁻¹)]
  calc |r' - r| * ((r * r' ^ 2)⁻¹ + (r ^ 2 * r')⁻¹)
      ≤ 2 * (h + h') * ((R ^ 3 / 8)⁻¹ + (R ^ 3 / 8)⁻¹) := by gcongr
    _ = 32 * (h + h') / R ^ 3 := by
        field_simp
        ring

end AndersonEdge
