module

public import AndersonEdge.Cumul.Inverse
public import AndersonEdge.Cumul.Local
public import AndersonEdge.Mesh.Derived

/-!
# The change of mesh at zero

The comparison of the cumulative counts on two tori of nearly the same scaled side `R` at two
meshes, from (8.2) [disp:proxy:2] at the parameter zero, §74 [pow:sec]. The ratio of the meshes is
free.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The nearest even integer `n` to `R/h`, with `|n h - R| ≤ h`, §74 [pow:sec]. -/
theorem exists_even_period {R h : ℝ} (hh : 0 < h) (hR : 2 * h ≤ R) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ |n * h - R| ≤ h := by
  -- The nearest integer to `R / (2h)`, doubled.
  have h1 := abs_le.1 (abs_sub_round (R / (2 * h)))
  have e1 : R / (2 * h) * (2 * h) = R := by field_simp
  have h2 : 1 ≤ R / (2 * h) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : 0 < round (R / (2 * h)) := by
    have : (0 : ℝ) < round (R / (2 * h)) := by linarith [h1.2]
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h3.le
  rw [hk] at h1 h3
  have h4 : 0 < k := by exact_mod_cast h3
  refine ⟨2 * k, by omega, even_two_mul k, ?_⟩
  push_cast at h1 ⊢
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

/-- Two periods whose scaled sides are within two spacings of `R`, such as the nearest even integers
to `R/h` and `R/h'`, are a pair of meshes in the sense of (8.1) [disp:proxy:1], §74 [pow:sec]. The
finer mesh comes first. -/
theorem round_meshPair {R h h' : ℝ} {n n' : ℕ} (hR : 4 ≤ R) (hh : 0 < h') (hhh : h' ≤ h)
    (h1 : h ≤ 1) (hn : |n * h - R| ≤ 2 * h) (hn' : |n' * h' - R| ≤ 2 * h') :
    IsMeshPair 2 R h' h n' n := by
  have a := abs_le.1 hn
  have b := abs_le.1 hn'
  refine ⟨⟨by linarith, hh, by linarith, by linarith [b.1], by linarith [b.2]⟩,
    ⟨by linarith, by linarith, h1, by linarith [a.1], by linarith [a.2]⟩, hhh, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

/-- (8.2) [disp:proxy:2] at the parameter zero with failure and error at most `R^{-8}`, under
`h ≤ R^{-A₈}`, §74 [pow:sec]. -/
theorem mesh_event : ∃ A : ℝ, 0 < A ∧ ∀ R h h' : ℝ, 4 ≤ R → 0 < h' → h' ≤ h → h ≤ R ^ (-A) →
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], |n * h - R| ≤ 2 * h → |n' * h' - R| ≤ 2 * h' →
    ∃ (k : ℕ) (S : Fin k → Set (ℝ × ℝ)) (c : Fin k → Site n) (c' : Fin k → Site n'),
      IsPieces S ∧ IsRefined n S c ∧ IsRefined n' S c' ∧
      stdGauss (Fin k) {g | ¬MeshClose S c' c h' h 0 (R ^ (-8 : ℝ)) (R ^ (-8 : ℝ)) g} ≤
        ENNReal.ofReal (R ^ (-8 : ℝ)) := by
  obtain ⟨A, hA, H⟩ := mesh_compare_power (A := 16) (b := 8) (J := 8) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro R h h' hR hh hhh hhR n n' _ _ hn hn'
  have hR0 : 0 < R := by linarith
  have h1 : h ≤ 1 := hhR.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hP := round_meshPair hR hh hhh h1 hn hn'
  have hP' : IsMeshPair 16 R h' h n' n := by
    have p1 := hP.fst
    have p2 := hP.snd
    have q1 : 0 ≤ (n' : ℝ) * h' := by have := p1.pos; positivity
    have q2 : 0 ≤ (n : ℝ) * h := by have := p2.pos; positivity
    exact ⟨⟨p1.two_le, p1.pos, p1.le_one, by linarith [p1.le_side], by linarith [p1.side_le]⟩,
      ⟨p2.two_le, p2.pos, p2.le_one, by linarith [p2.le_side], by linarith [p2.side_le]⟩, hP.le,
      hP.side.trans (by have := p2.pos; gcongr; norm_num)⟩
  obtain ⟨k, θ, S, c', c, tile, hS, hc', hc, hT, hν⟩ := exists_refTiling (R := R) (by linarith) n' n
  refine ⟨k, S, c, c', hS, hc, hc', ?_⟩
  exact H R h' h 0 n' n hP' hhR (by rw [abs_zero]; positivity) S c' c tile _ hS hc' hc hT hν

/-- The matrix of (8.2) [disp:proxy:2] at the parameter zero is the matrix of the counts. -/
private theorem mesh_K_zero {l : ℕ} [NeZero l] (h : ℝ) (V : Site l → ℝ) :
    meshK h 0 V = torusK 1 h (h ^ 2)⁻¹ (shiftedEdge h) V := by
  rw [meshK, mul_zero, sub_zero]

/-- The operator norm of a difference is symmetric. -/
private theorem mesh_op_symm {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    opOn (A - B) Finset.univ Finset.univ = opOn (B - A) Finset.univ Finset.univ := by
  unfold opOn
  rw [← neg_sub B A, Matrix.submatrix_neg, Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, norm_neg]

/-- On the event of (8.2) [disp:proxy:2] the counts on `[-a, v]` compare in both directions with the
level `v / (1 - v ε)`, §74 [pow:sec]. -/
theorem MeshClose.count_le {k n n' : ℕ} [NeZero n] [NeZero n'] {S : Fin k → Set (ℝ × ℝ)}
    {c : Fin k → Site n} {c' : Fin k → Site n'} (hS : IsPieces S) (hc : IsRefined n S c)
    (hc' : IsRefined n' S c') {h h' ε δ : ℝ} {g : Fin k → ℝ} (hg : MeshClose S c' c h' h 0 ε δ g)
    {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (haε : a * ε < 1) (hvε : v * ε < 1) :
    specIn (torusK_isHermitian 1 h (h ^ 2)⁻¹ (shiftedEdge h) (meshField S c g)) (Set.Icc (-a) v) ≤
        specCount (torusK_isHermitian 1 h' (h' ^ 2)⁻¹ (shiftedEdge h') (meshField S c' g))
          (v / (1 - v * ε)) ∧
      specIn (torusK_isHermitian 1 h' (h' ^ 2)⁻¹ (shiftedEdge h') (meshField S c' g))
          (Set.Icc (-a) v) ≤
        specCount (torusK_isHermitian 1 h (h ^ 2)⁻¹ (shiftedEdge h) (meshField S c g))
          (v / (1 - v * ε)) := by
  have h1 := hg.fst
  have h2 := hg.snd
  have h3 := hg.op
  rw [meshDiff] at h3
  simp only [mesh_K_zero, meshLift] at h1 h2 h3
  have hε : 0 ≤ ε := (norm_nonneg _).trans h3
  exact ⟨count_inverse (torusK_isHermitian _ _ _ _ _) (torusK_isHermitian _ _ _ _ _) h2 h1
      (meshIso_isometry hS hc) (meshIso_isometry hS hc') (by rwa [mesh_op_symm]) ha hv hε haε hvε,
    count_inverse (torusK_isHermitian _ _ _ _ _) (torusK_isHermitian _ _ _ _ _) h1 h2
      (meshIso_isometry hS hc') (meshIso_isometry hS hc) h3 ha hv hε haε hvε⟩

/-- The standard Gaussian vector has total mass one. -/
private theorem mesh_gauss_prob (k : ℕ) : IsProbabilityMeasure (stdGauss (Fin k)) := by
  unfold stdGauss; infer_instance

/-- The matrix of §74 [pow:sec] at the energy `B_h`. -/
private theorem mesh_herm {l : ℕ} [NeZero l] (sg h : ℝ) (V : Site l → ℝ) :
    (torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) V).IsHermitian := torusK_isHermitian _ _ _ _ V

/-- The count up to `v` is almost everywhere measurable in the field. -/
private theorem mesh_count_meas {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (v : ℝ) : AEMeasurable (fun V : Site l → ℝ => (specCount (mesh_herm sg h V) v : ℝ≥0∞))
      (noiseLaw l) := by
  have h1 := (specMass_aemeasurable (l := l) hsg hh (measurableSet_Iic (a := v))).1
  refine h1.congr (ae_of_all _ fun V => ?_)
  exact congrArg _ (specCount_split (mesh_herm sg h V) 0 v).1.symm

/-- `v / (1 - v ε) ≤ v + 8 s² ε` for `0 < v ≤ 2s` and `6 s ε ≤ 1`. -/
private theorem mesh_level_le {s v ε : ℝ} (hs : 1 ≤ s) (hv : 0 < v) (hv2 : v ≤ 2 * s) (hε : 0 ≤ ε)
    (h6 : 6 * s * ε ≤ 1) : v / (1 - v * ε) ≤ v + 8 * s ^ 2 * ε := by
  have h1 : v * ε ≤ 1 / 3 := by nlinarith
  have h0 : 0 ≤ v * ε := by positivity
  rw [div_le_iff₀ (by linarith)]
  have h2 : v ^ 2 * ε ≤ 4 * s ^ 2 * ε := by gcongr; nlinarith
  have h3 : 0 ≤ s ^ 2 * ε := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-- One direction of the change of mesh; the two meshes are not ordered here. -/
private theorem mesh_one_way {c C r₀ : ℝ} (hC : 0 < C)
    (hap : ∀ sg h : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 → ∀ (l : ℕ) [NeZero l], r₀ ≤ l * h →
      (∀ s : ℝ, 1 ≤ s → cumCount (Space.torus l (NeZero.pos l)) sg h (-s) ≤
        ENNReal.ofReal (C * Real.exp (-(c * s)))) ∧
      ∀ v : ℝ, 0 ≤ v →
        cumCount (Space.torus l (NeZero.pos l)) sg h v ≤ ENNReal.ofReal (C * (1 + v)) ∧
        ∫⁻ V, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) v :
          ℝ≥0∞) ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (C * ((1 + v) * (l * h) ^ 2) ^ 2))
    {R h₁ h₂ H s v : ℝ} (hR : 4 ≤ R) (hRr : 2 * r₀ ≤ R) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hH : h₁ ≤ H) (hH' : h₂ ≤ H) (hH1 : H ≤ 1) (hs : 1 ≤ s) (h6 : 6 * s * R ^ (-8 : ℝ) ≤ 1)
    (hv : 0 < v) (hv2 : v ≤ 2 * s) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : |n₁ * h₁ - R| ≤ 2 * h₁) (hn₂ : |n₂ * h₂ - R| ≤ 2 * h₂) {k : ℕ}
    {φ₁ : (Fin k → ℝ) → Site n₁ → ℝ} {φ₂ : (Fin k → ℝ) → Site n₂ → ℝ}
    (hφ₁ : MeasurePreserving φ₁ (stdGauss (Fin k)) (noiseLaw n₁))
    (hφ₂ : MeasurePreserving φ₂ (stdGauss (Fin k)) (noiseLaw n₂)) {G : Set (Fin k → ℝ)}
    (hG : stdGauss (Fin k) Gᶜ ≤ ENNReal.ofReal (R ^ (-8 : ℝ)))
    (hcount : ∀ g ∈ G, specIn (mesh_herm 1 h₁ (φ₁ g)) (Set.Icc (-(3 * s)) v) ≤
      specCount (mesh_herm 1 h₂ (φ₂ g)) (v + 8 * s ^ 2 * R ^ (-8 : ℝ))) :
    cumCount (Space.torus n₁ (NeZero.pos n₁)) 1 h₁ v ≤
      cumCount (Space.torus n₂ (NeZero.pos n₂)) 1 h₂ (v + 8 * s ^ 2 * R ^ (-8 : ℝ)) +
        ENNReal.ofReal ((800 * C + 2) * (s * R ^ (-4 : ℝ) + s * H / R +
          Real.exp (-(3 * c * s)))) := by
  have := mesh_gauss_prob k
  have hR0 : 0 < R := by linarith
  have hup : IsEdgeSign (1 : ℝ) := Or.inl rfl
  have a₁ := abs_le.1 hn₁
  have a₂ := abs_le.1 hn₂
  set r₁ : ℝ := n₁ * h₁ with hr₁
  set r₂ : ℝ := n₂ * h₂ with hr₂
  have b1 : R / 2 ≤ r₁ := by linarith [a₁.1]
  have b2 : r₁ ≤ 2 * R := by linarith [a₁.2]
  have b3 : R / 2 ≤ r₂ := by linarith [a₂.1]
  have b4 : r₂ ≤ r₁ + 4 * H := by linarith [a₂.2, a₁.1]
  have hH0 : 0 < H := by linarith
  set ε := R ^ (-8 : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  set w := v + 8 * s ^ 2 * ε with hw
  have hw4 : w ≤ 4 * s := by nlinarith
  have hw0 : 0 ≤ w := by positivity
  set N : (Fin k → ℝ) → ℝ≥0∞ := fun g => (specCount (mesh_herm 1 h₁ (φ₁ g)) v : ℝ≥0∞) with hN
  set D : (Fin k → ℝ) → ℝ≥0∞ :=
    fun g => (specCount (mesh_herm 1 h₁ (φ₁ g)) (-(3 * s)) : ℝ≥0∞) with hD
  set N' : (Fin k → ℝ) → ℝ≥0∞ := fun g => (specCount (mesh_herm 1 h₂ (φ₂ g)) w : ℝ≥0∞) with hN'
  have mN : AEMeasurable N (stdGauss (Fin k)) :=
    (mesh_count_meas hup hh₁ v).comp_quasiMeasurePreserving hφ₁.quasiMeasurePreserving
  have mD : AEMeasurable D (stdGauss (Fin k)) :=
    (mesh_count_meas hup hh₁ _).comp_quasiMeasurePreserving hφ₁.quasiMeasurePreserving
  have mN' : AEMeasurable N' (stdGauss (Fin k)) :=
    (mesh_count_meas hup hh₂ w).comp_quasiMeasurePreserving hφ₂.quasiMeasurePreserving
  have tr : ∀ {l : ℕ} [NeZero l] {φ : (Fin k → ℝ) → Site l → ℝ} {F : (Site l → ℝ) → ℝ≥0∞},
      MeasurePreserving φ (stdGauss (Fin k)) (noiseLaw l) → AEMeasurable F (noiseLaw l) →
      ∫⁻ g, F (φ g) ∂stdGauss (Fin k) = ∫⁻ V, F V ∂noiseLaw l := by
    intro l _ φ F hφ hF
    have h2 : AEMeasurable F (Measure.map φ (stdGauss (Fin k))) := by rwa [hφ.map_eq]
    rw [← lintegral_map' h2 hφ.measurable.aemeasurable, hφ.map_eq]
  -- A measurable set that contains the failure event.
  obtain ⟨T, hGT, hT, hTm⟩ := exists_measurable_superset (stdGauss (Fin k)) Gᶜ
  set t : ℝ := R ^ (-6 : ℝ) / s with ht
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by positivity
  have pt : ∀ g, N g ≤ D g + (N' g + (ENNReal.ofReal (t / 2) * N g ^ 2 +
      T.indicator (fun _ => ENNReal.ofReal (1 / (2 * t))) g)) := fun g => by
    by_cases hg : g ∈ G
    · have k1 := (specCount_split (mesh_herm 1 h₁ (φ₁ g)) (3 * s) v).2.2
      have k2 : N g ≤ D g + N' g := by
        simp only [hN, hD, hN']
        exact_mod_cast k1.trans (add_le_add_right (hcount g hg) _)
      refine k2.trans ?_
      rw [← add_assoc]
      exact le_self_add
    · have hgT : g ∈ T := hGT hg
      have k3 : N g ≤ ENNReal.ofReal (t / 2) * N g ^ 2 + ENNReal.ofReal (1 / (2 * t)) := by
        have : N g = ENNReal.ofReal (specCount (mesh_herm 1 h₁ (φ₁ g)) v) := by
          simp only [hN, ENNReal.ofReal_natCast]
        rw [this, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set x : ℝ := (specCount (mesh_herm 1 h₁ (φ₁ g)) v : ℝ)
        have h5 : t / 2 * x ^ 2 + 1 / (2 * t) - x = (t * x - 1) ^ 2 / (2 * t) := by
          field_simp; ring
        have h6 : 0 ≤ (t * x - 1) ^ 2 / (2 * t) := by positivity
        linarith
      rw [Set.indicator_of_mem hgT]
      exact k3.trans (le_add_left (le_add_left le_rfl))
  have hmain := lintegral_mono (μ := stdGauss (Fin k)) pt
  rw [lintegral_add_left' mD, lintegral_add_left' mN',
    lintegral_add_left' ((mN.pow_const 2).const_mul _), lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, lintegral_indicator hT, lintegral_const,
    Measure.restrict_apply_univ, hTm] at hmain
  have i1 : ∫⁻ g, N g ∂stdGauss (Fin k) =
      ∫⁻ V : Site n₁ → ℝ, (specCount (mesh_herm 1 h₁ V) v : ℝ≥0∞) ∂noiseLaw n₁ :=
    tr hφ₁ (mesh_count_meas hup hh₁ v)
  have i2 : ∫⁻ g, D g ∂stdGauss (Fin k) =
      ∫⁻ V : Site n₁ → ℝ, (specCount (mesh_herm 1 h₁ V) (-(3 * s)) : ℝ≥0∞) ∂noiseLaw n₁ :=
    tr hφ₁ (mesh_count_meas hup hh₁ _)
  have i3 : ∫⁻ g, N' g ∂stdGauss (Fin k) =
      ∫⁻ V : Site n₂ → ℝ, (specCount (mesh_herm 1 h₂ V) w : ℝ≥0∞) ∂noiseLaw n₂ :=
    tr hφ₂ (mesh_count_meas hup hh₂ w)
  have i4 : ∫⁻ g, N g ^ 2 ∂stdGauss (Fin k) =
      ∫⁻ V : Site n₁ → ℝ, (specCount (mesh_herm 1 h₁ V) v : ℝ≥0∞) ^ 2 ∂noiseLaw n₁ :=
    tr hφ₁ ((mesh_count_meas hup hh₁ v).pow_const 2)
  rw [i1, i2, i3, i4] at hmain
  obtain ⟨d1, d2⟩ := hap 1 h₁ hup hh₁ (by linarith) n₁ (by linarith)
  obtain ⟨-, d3⟩ := hap 1 h₂ hup hh₂ (by linarith) n₂ (by linarith)
  have hmain' := (mul_le_mul_right hmain (ENNReal.ofReal ((r₁ ^ 2)⁻¹)))
  rw [mul_add, mul_add, mul_add] at hmain'
  rw [cumCount_torus hup hh₁ v, ← hr₁]
  refine hmain'.trans ?_
  have hr₁0 : 0 < r₁ := by linarith
  have hr₂0 : 0 < r₂ := by linarith
  have inv4 : (r₁ ^ 2)⁻¹ ≤ 4 / R ^ 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num)]
    nlinarith
  -- The deep levels.
  have c1 : ENNReal.ofReal ((r₁ ^ 2)⁻¹) * ∫⁻ V : Site n₁ → ℝ,
      (specCount (mesh_herm 1 h₁ V) (-(3 * s)) : ℝ≥0∞) ∂noiseLaw n₁ ≤
        ENNReal.ofReal (C * Real.exp (-(3 * c * s))) := by
    have := d1 (3 * s) (by linarith)
    rw [cumCount_torus hup hh₁, ← hr₁] at this
    refine this.trans (le_of_eq ?_)
    congr 3
    ring
  -- The other mesh, with the ratio of the areas.
  have c2 : ENNReal.ofReal ((r₁ ^ 2)⁻¹) * ∫⁻ V : Site n₂ → ℝ,
      (specCount (mesh_herm 1 h₂ V) w : ℝ≥0∞) ∂noiseLaw n₂ ≤
        cumCount (Space.torus n₂ (NeZero.pos n₂)) 1 h₂ w +
          ENNReal.ofReal (400 * C * (s * H / R)) := by
    have e1 : ENNReal.ofReal ((r₁ ^ 2)⁻¹) * ∫⁻ V : Site n₂ → ℝ,
        (specCount (mesh_herm 1 h₂ V) w : ℝ≥0∞) ∂noiseLaw n₂ =
          ENNReal.ofReal ((r₂ / r₁) ^ 2) * cumCount (Space.torus n₂ (NeZero.pos n₂)) 1 h₂ w := by
      rw [cumCount_torus hup hh₂ w, ← hr₂, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    have e2 : (r₂ / r₁) ^ 2 ≤ 1 + 80 * (H / R) := by
      have q1 : r₂ / r₁ ≤ 1 + 8 * (H / R) := by
        rw [div_le_iff₀ hr₁0]
        have : 4 * H ≤ 8 * (H / R) * r₁ := by
          have : 8 * (H / R) * (R / 2) ≤ 8 * (H / R) * r₁ := by gcongr
          refine le_trans (le_of_eq ?_) this
          field_simp
          norm_num
        linarith
      have q2 : H / R ≤ 1 := by rw [div_le_one hR0]; linarith
      have q3 : 0 ≤ H / R := by positivity
      calc (r₂ / r₁) ^ 2 ≤ (1 + 8 * (H / R)) ^ 2 := pow_le_pow_left₀ (by positivity) q1 2
        _ ≤ _ := by nlinarith
    rw [e1]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal e2) _).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
    refine add_le_add_right ((mul_le_mul_right (d3 w hw0).1 _).trans ?_) _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 80 * (H / R) * (C * (1 + w)) ≤ 80 * (H / R) * (C * (5 * s)) := by gcongr; linarith
      _ = _ := by ring
  -- The failure event.
  have c3 : ENNReal.ofReal ((r₁ ^ 2)⁻¹) * (ENNReal.ofReal (t / 2) * ∫⁻ V : Site n₁ → ℝ,
      (specCount (mesh_herm 1 h₁ V) v : ℝ≥0∞) ^ 2 ∂noiseLaw n₁) ≤
        ENNReal.ofReal (288 * C * (s * R ^ (-4 : ℝ))) := by
    refine (mul_le_mul_right (mul_le_mul_right (d2 v hv.le).2 _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (1 + v) * r₁ ^ 2 ≤ 12 * (s * R ^ 2) := by
      calc (1 + v) * r₁ ^ 2 ≤ (3 * s) * (2 * R) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have e2 : R ^ (-6 : ℝ) * R ^ 2 = R ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR0]; norm_num
    calc (r₁ ^ 2)⁻¹ * (t / 2 * (C * ((1 + v) * r₁ ^ 2) ^ 2))
        ≤ 4 / R ^ 2 * (t / 2 * (C * (12 * (s * R ^ 2)) ^ 2)) := by gcongr
      _ = 288 * C * (s * (R ^ (-6 : ℝ) * R ^ 2)) := by rw [ht]; field_simp; norm_num
      _ = _ := by rw [e2]
  have c4 : ENNReal.ofReal ((r₁ ^ 2)⁻¹) * (ENNReal.ofReal (1 / (2 * t)) * stdGauss (Fin k) Gᶜ) ≤
      ENNReal.ofReal (2 * (s * R ^ (-4 : ℝ))) := by
    refine (mul_le_mul_right (mul_le_mul_right hG _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : ε = R ^ (-4 : ℝ) * R ^ (-6 : ℝ) * R ^ 2 := by
      rw [hε, ← Real.rpow_natCast R 2, ← Real.rpow_add hR0, ← Real.rpow_add hR0]; norm_num
    calc (r₁ ^ 2)⁻¹ * (1 / (2 * t) * ε) ≤ 4 / R ^ 2 * (1 / (2 * t) * ε) := by gcongr
      _ = _ := by rw [e2, ht]; field_simp; norm_num
  refine (add_le_add c1 (add_le_add c2 (add_le_add c3 c4))).trans ?_
  have x1 : 0 ≤ C * (s * R ^ (-4 : ℝ)) := by positivity
  have x2 : 0 ≤ C * (s * H / R) := by positivity
  have x3 : 0 ≤ C * Real.exp (-(3 * c * s)) := by positivity
  have x4 : 0 ≤ s * H / R := by positivity
  have x5 : 0 ≤ Real.exp (-(3 * c * s)) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_left_comm, add_assoc,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
  linarith

/-- The change of mesh of §74 [pow:sec] in both directions: the levels move by `8 s² R^{-8}`, the
failure costs `O(s R^{-4})`, the areas `O(s h / R)`, and the deep levels `O(e^{-cs})`. -/
theorem mesh_change : ∃ A c C R₀ : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ 4 ≤ R₀ ∧ ∀ R h h' s v : ℝ,
    R₀ ≤ R → 0 < h' → h' ≤ h → h ≤ R ^ (-A) → 1 ≤ s → 6 * s * R ^ (-8 : ℝ) ≤ 1 → 0 < v →
    v ≤ 2 * s → ∀ (n n' : ℕ) [NeZero n] [NeZero n'], |n * h - R| ≤ 2 * h →
    |n' * h' - R| ≤ 2 * h' →
      cumCount (Space.torus n (NeZero.pos n)) 1 h v ≤
        cumCount (Space.torus n' (NeZero.pos n')) 1 h' (v + 8 * s ^ 2 * R ^ (-8 : ℝ)) +
          ENNReal.ofReal (C * (s * R ^ (-4 : ℝ) + s * h / R + Real.exp (-(c * s)))) ∧
      cumCount (Space.torus n' (NeZero.pos n')) 1 h' v ≤
        cumCount (Space.torus n (NeZero.pos n)) 1 h (v + 8 * s ^ 2 * R ^ (-8 : ℝ)) +
          ENNReal.ofReal (C * (s * R ^ (-4 : ℝ) + s * h / R + Real.exp (-(c * s)))) := by
  obtain ⟨A, hA, hev⟩ := mesh_event
  obtain ⟨c, C, r₀, hc, hC, hr₀, hap⟩ := cumCount_apriori
  refine ⟨A, 3 * c, 800 * C + 2, max 4 (2 * r₀), hA, by positivity, by positivity,
    le_max_left _ _, ?_⟩
  intro R h h' s v hR hh hhh hhR hs h6 hv hv2 n n' _ _ hn hn'
  have hR4 := (le_max_left _ _).trans hR
  have hRr := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have h1 : h ≤ 1 := hhR.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hh0 : 0 < h := by linarith
  obtain ⟨k, S, c₁, c₂, hS, hc₁, hc₂, hbad⟩ := hev R h h' hR4 hh hhh hhR n n' hn hn'
  set ε := R ^ (-8 : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  have hw := mesh_level_le hs hv hv2 hε0.le h6
  have mono : ∀ {l : ℕ} [NeZero l] (x : ℝ) (V : Site l → ℝ), specCount (mesh_herm 1 x V)
      (v / (1 - v * ε)) ≤ specCount (mesh_herm 1 x V) (v + 8 * s ^ 2 * ε) := fun x V =>
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans hw
  have key : ∀ g ∈ {g | MeshClose S c₂ c₁ h' h 0 ε ε g}, _ := fun g hg =>
    MeshClose.count_le hS hc₁ hc₂ hg (a := 3 * s) (v := v) (by linarith) hv (by nlinarith)
      (by nlinarith)
  constructor
  · exact mesh_one_way hC hap hR4 hRr hh0 hh le_rfl hhh h1 hs h6 hv hv2 hn hn'
      (meshField_measurePreserving hS hc₁) (meshField_measurePreserving hS hc₂) hbad
      fun g hg => (key g hg).1.trans (mono _ _)
  · exact mesh_one_way hC hap hR4 hRr hh hh0 hhh le_rfl h1 hs h6 hv hv2 hn' hn
      (meshField_measurePreserving hS hc₂) (meshField_measurePreserving hS hc₁) hbad
      fun g hg => (key g hg).2.trans (mono _ _)

end AndersonEdge
