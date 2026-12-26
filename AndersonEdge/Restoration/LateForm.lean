module

public import AndersonEdge.Discard.Late
public import AndersonEdge.Restoration.Guard
public import AndersonEdge.Restoration.InnerLeg
public import AndersonEdge.Restoration.ProjFrame
public import AndersonEdge.Restoration.Rates
public import AndersonEdge.Returns.LateCoeff

/-!
# The sources of a late component

§42.1 [sub:restoration-1]: (42.3) [eq:L37] on the whole input map at the end of a late leg, from the
projection of Lemma 25 [lem:rank] at the time `δt`, the sources on the retained space from this time
on, and the discarded part (37.6) [eq:L27].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Resp AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- **The sources of one late component**, (42.3) [eq:L37]: the bounds through the order `m` at
every site with the regularizer `ϖ`, and one orthogonal projection `P` of rank at most `q`, the
number `m₀d₁`, whose discarded part has a form at most `ϖ`. -/
def LateCols {l N : ℕ} [NeZero l] (d : RespData l) (ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ) (q : ℕ)
    (W : Matrix (Site l) (Fin N) ℝ) : Prop :=
  (∀ x, SourceCoeff d ϖ m S W x) ∧ ∃ P : Matrix (Fin N) (Fin N) ℝ, P.IsSymm ∧ P * P = P ∧
    P.rank ≤ q ∧ ∀ z : Fin N → ℂ, coeffSq d 0 (W * (1 - P)) z ≤ ϖ * ∑ i, ‖z i‖ ^ 2

/-- The chords of the scale `ℓ` are the weighted chords of the scale one. -/
private theorem lateForm_chord {l : ℕ} [NeZero l] (d : RespData l) (i : Fin 4) :
    Anderson2D.Return.chord (ellOf d) i = lipW d (Anderson2D.Return.chord 1 i) := by
  funext x
  simp only [lipW, ellOf, Anderson2D.Return.chord, mul_one, div_eq_mul_inv, mul_inv,
    inv_inv]
  ring

/-- The entries of an iterated commutator. -/
private theorem lateForm_derIter_apply {l : ℕ} [NeZero l] (w : Site l → ℝ) (j : ℕ)
    (A : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j generalizing a b with
  | zero => simp [derIter]
  | succ j ih =>
    have h1 : derIter w (j + 1) A = der w (derIter w j A) :=
      Function.iterate_succ_apply' _ _ _
    rw [h1, der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- The two norms of an output depend on the moduli of its entries. -/
private theorem lateForm_norms {l : ℕ} [NeZero l] {c : Site l → ℝ} {u v : Site l → ℂ}
    (h : ∀ a, ‖u a‖ = ‖v a‖) : l2sq u = l2sq v ∧ wNorm 4 c u = wNorm 4 c v :=
  ⟨by simp only [l2sq, h], by simp only [wNorm, h]⟩

/-- Cauchy–Schwarz at one site for a combination of columns. -/
private theorem lateForm_cs {l : ℕ} [NeZero l] {ι : Type*} [Fintype ι] (v : ι → Site l → ℂ)
    (z : ι → ℂ) (a : Site l) :
    ‖(∑ i, z i • v i) a‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖v i a‖ ^ 2 := by
  have h1 : ‖(∑ i, z i • v i) a‖ ≤ ∑ i, ‖z i‖ * ‖v i a‖ := by
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The `ℓ²` norm of a combination of columns. -/
private theorem lateForm_l2sq {l : ℕ} [NeZero l] {ι : Type*} [Fintype ι] (v : ι → Site l → ℂ)
    (z : ι → ℂ) : l2sq (∑ i, z i • v i) ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, l2sq (v i) := by
  refine (Finset.sum_le_sum fun a _ => lateForm_cs v z a).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  rfl

/-- The fourth power of the weighted `ℓ⁴` norm. -/
private theorem lateForm_wNorm_pow {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : wNorm 4 c x ^ 4 = ∑ a, (c a)⁻¹ * ‖x a‖ ^ 4 := by
  have h1 : (∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖x a‖ ^ (4 : ℝ)) = ∑ a, (c a)⁻¹ * ‖x a‖ ^ 4 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : (1 - (4 : ℝ) / 2) = -1 := by norm_num
    have h3 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_neg_one, h3, Real.rpow_natCast]
  have h4 : (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [wNorm, h1, h4, Real.rpow_inv_natCast_pow
    (Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a)) (by positivity)) (by norm_num)]

/-- The weighted `ℓ⁴` norm of a combination of columns, by Cauchy–Schwarz and the triangle
inequality in `ℓ²`. -/
private theorem lateForm_wNorm {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {ι : Type*} [Fintype ι] (v : ι → Site l → ℂ) (z : ι → ℂ) :
    wNorm 4 c (∑ i, z i • v i) ≤
      √(∑ i, ‖z i‖ ^ 2) * √(∑ i, √(wNorm 4 c (v i) ^ 4)) := by
  have hw : ∀ x : Site l → ℂ, 0 ≤ wNorm 4 c x := fun x =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hsq : ∀ i, √(wNorm 4 c (v i) ^ 4) = wNorm 4 c (v i) ^ 2 := fun i => by
    rw [show wNorm 4 c (v i) ^ 4 = (wNorm 4 c (v i) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  simp only [hsq]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, ‖z i‖ ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨g, hg⟩ : ∃ g : ι → EuclideanSpace ℝ (Site l),
      g = fun i => WithLp.toLp 2 fun a => √((c a)⁻¹) * ‖v i a‖ ^ 2 := ⟨_, rfl⟩
  have hsum : ∀ a, (∑ i, g i) a = √((c a)⁻¹) * ∑ i, ‖v i a‖ ^ 2 := fun a => by
    rw [hg, Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hc2 : ∀ a, √((c a)⁻¹) ^ 2 = (c a)⁻¹ := fun a => Real.sq_sqrt (inv_nonneg.2 (hc a))
  have hgi : ∀ i, ‖g i‖ = wNorm 4 c (v i) ^ 2 := fun i => by
    have h1 : ‖g i‖ ^ 2 = (wNorm 4 c (v i) ^ 2) ^ 2 := by
      rw [show (wNorm 4 c (v i) ^ 2) ^ 2 = wNorm 4 c (v i) ^ 4 by ring,
        lateForm_wNorm_pow hc, hg, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only
      rw [mul_pow, hc2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).1 h1
  have h4 : wNorm 4 c (∑ i, z i • v i) ^ 4 ≤ A ^ 2 * ‖∑ i, g i‖ ^ 2 := by
    rw [lateForm_wNorm_pow hc, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hsum, mul_pow, hc2]
    have h5 : ‖(∑ i, z i • v i) a‖ ^ 4 ≤ (A * ∑ i, ‖v i a‖ ^ 2) ^ 2 := by
      rw [show ‖(∑ i, z i • v i) a‖ ^ 4 = (‖(∑ i, z i • v i) a‖ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (hA ▸ lateForm_cs v z a) 2
    refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 (hc a))).trans_eq ?_
    ring
  have h6 : ‖∑ i, g i‖ ≤ ∑ i, wNorm 4 c (v i) ^ 2 :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => hgi i)
  have h7 : wNorm 4 c (∑ i, z i • v i) ^ 2 ≤ A * ∑ i, wNorm 4 c (v i) ^ 2 := by
    refine (pow_le_pow_iff_left₀ (sq_nonneg _)
      (mul_nonneg hA0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) two_ne_zero).1 ?_
    rw [show (wNorm 4 c (∑ i, z i • v i) ^ 2) ^ 2 = wNorm 4 c (∑ i, z i • v i) ^ 4 by ring,
      mul_pow]
    exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h6 2)
      (sq_nonneg _))
  rw [← hA, ← Real.sqrt_mul hA0]
  exact Real.le_sqrt_of_sq_le h7

/-- The entrywise conjugate of a matrix acts with the moduli of the matrix on the conjugate
vector. -/
private theorem lateForm_conj {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (z : κ → ℂ) (a : ι) :
    ‖(M.map (starRingEnd ℂ) *ᵥ z) a‖ = ‖(M *ᵥ star z) a‖ := by
  have h1 : (M.map (starRingEnd ℂ) *ᵥ z) a = starRingEnd ℂ ((M *ᵥ star z) a) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Pi.star_apply,
      starRingEnd_apply, star_star]
  rw [h1, RCLike.norm_conj]

/-- The output of a combination of the columns of a real map. -/
private theorem lateForm_columns {l : ℕ} [NeZero l] {ι : Type} [Fintype ι]
    (M : Matrix (Site l) (Site l) ℂ) (X : Matrix (Site l) ι ℝ) (z : ι → ℂ) :
    M *ᵥ (toC X *ᵥ z) = ∑ i, z i • (M *ᵥ AndersonEdge.colC X i) := by
  have h1 : toC X *ᵥ z = ∑ i, z i • AndersonEdge.colC X i := by
    funext y
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _

/-- Cauchy–Schwarz for a bilinear form with the Hilbert–Schmidt norm. -/
private theorem lateForm_bilin {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix κ ι ℂ)
    (u : κ → ℂ) (z : ι → ℂ) :
    ‖∑ k, ∑ i, u k * M k i * z i‖ ≤
      √(∑ k, ‖u k‖ ^ 2) * √(∑ i, ‖z i‖ ^ 2) * √(AndersonEdge.hsSq M) := by
  have h1 : ∀ k, ‖∑ i, u k * M k i * z i‖ ≤
      ‖u k‖ * (√(∑ i, ‖M k i‖ ^ 2) * √(∑ i, ‖z i‖ ^ 2)) := fun k => by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (by rw [norm_mul, norm_mul, mul_assoc] :
      ‖u k * M k i * z i‖ ≤ ‖u k‖ * (‖M k i‖ * ‖z i‖))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
  have h2 : ∑ k, ‖u k‖ * √(∑ i, ‖M k i‖ ^ 2) ≤
      √(∑ k, ‖u k‖ ^ 2) * √(AndersonEdge.hsSq M) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    rw [AndersonEdge.hsSq]
    refine congrArg (fun s => √(∑ k, ‖u k‖ ^ 2) * √s)
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ k, ‖u k‖ * (√(∑ i, ‖M k i‖ ^ 2) * √(∑ i, ‖z i‖ ^ 2))
      = (∑ k, ‖u k‖ * √(∑ i, ‖M k i‖ ^ 2)) * √(∑ i, ‖z i‖ ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    _ ≤ (√(∑ k, ‖u k‖ ^ 2) * √(AndersonEdge.hsSq M)) * √(∑ i, ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **The discarded part in coefficients**, (37.6) [eq:L27] as (42.3) [eq:L37] reads it: at a state
with `ℓ ≥ 1` the bounds of the outputs and of the pairings of `X = W(1 − P)` with `W` and with the
single sites give, on every coefficient vector and for the chords of the scale `ℓ`, the two premises
of `late_sources` and the form of the discarded part. -/
theorem discard_coeff {l N : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E b F : ℝ}
    {d : RespData l} {m : ℕ} (hd : StatePt H E d) (hℓ : 1 ≤ ellOf d) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {W X : Matrix (Site l) (Fin N) ℝ} (hF : firstSq W ≤ F)
    (h : LateGood d m b F (fun _ : Fin 1 => W) X) :
    (∀ (i : Fin 4), ∀ j ≤ m, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ z : Fin N → ℂ,
      √(l2sq ((Rmat d * derIter (Anderson2D.Return.chord (ellOf d) i) j A) *ᵥ (toC X *ᵥ z))) +
          wNorm 4 d.mass ((Rmat d * derIter (Anderson2D.Return.chord (ellOf d) i) j A) *ᵥ
            (toC X *ᵥ z)) ≤
        4 * √b * √(∑ i, ‖z i‖ ^ 2)) ∧
    (∀ (i : Fin 4), ∀ j, 1 ≤ j → j ≤ m → ∀ (x : Site l) (z z' : Fin N → ℂ) (a' : ℂ),
      ‖star (srcVec W x z' a') ⬝ᵥ (derIter (Anderson2D.Return.chord (ellOf d) i) j d.G *ᵥ
          (toC X *ᵥ z))‖ ≤
        4 * √b * √(∑ i, ‖z i‖ ^ 2) * √((∑ i, ‖z' i‖ ^ 2) + ‖a'‖ ^ 2)) ∧
    ∀ z : Fin N → ℂ, coeffSq d 0 X z ≤ b * ∑ i, ‖z i‖ ^ 2 := by
  obtain ⟨hH, hm, hβ, hroot, hG⟩ := hd
  have hmass : ∀ a, 0 ≤ d.mass a := fun a =>
    mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  have hsN : ∀ (φ : Site l → ℝ) (o : ℕ), 0 ≤ sumN d φ o X := fun φ o =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsS : ∀ (φ : Site l → ℝ) (o : ℕ), 0 ≤ sumS d φ o X := fun φ o =>
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨fun i j hj A hA z => ?_, fun i j h1 h2 x z z' a' => ?_, fun z => ?_⟩
  · rw [lateForm_chord]
    have hout := h.out i j hj
    have hNb : sumN d (Anderson2D.Return.chord 1 i) j X ≤ b :=
      (le_add_of_nonneg_right (hsS _ _)).trans hout
    have hSb : sumS d (Anderson2D.Return.chord 1 i) j X ≤ b :=
      (le_add_of_nonneg_left (hsN _ _)).trans hout
    have key : ∀ y : Fin N → ℂ,
        √(l2sq ((Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.G) *ᵥ
            (toC X *ᵥ y))) +
          wNorm 4 d.mass ((Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.G) *ᵥ
            (toC X *ᵥ y)) ≤
        4 * √b * √(∑ i, ‖y i‖ ^ 2) := fun y => by
      rw [lateForm_columns]
      have e1 := lateForm_l2sq (fun k => (Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i))
        j d.G) *ᵥ AndersonEdge.colC X k) y
      have e2 := lateForm_wNorm hmass (fun k => (Rmat d * derIter
        (lipW d (Anderson2D.Return.chord 1 i)) j d.G) *ᵥ AndersonEdge.colC X k) y
      have f1 : √(l2sq (∑ k, y k • ((Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i))
          j d.G) *ᵥ AndersonEdge.colC X k))) ≤ √(∑ i, ‖y i‖ ^ 2) * √b := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.sqrt_le_sqrt (e1.trans (mul_le_mul_of_nonneg_left hNb
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      have f2 := e2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSb)
        (Real.sqrt_nonneg _))
      refine (add_le_add f1 f2).trans ?_
      have f3 : 0 ≤ √b * √(∑ i, ‖y i‖ ^ 2) := by positivity
      linear_combination 2 * f3
    rcases hA with rfl | hA
    · exact key z
    · rw [Set.mem_singleton_iff] at hA
      subst hA
      have hGT : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
      have hGH : d.Gᴴ = d.G.map (starRingEnd ℂ) := by
        rw [Matrix.conjTranspose, hGT]
        rfl
      have hD : derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.Gᴴ =
          (derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.G).map (starRingEnd ℂ) := by
        ext a c
        rw [Matrix.map_apply, lateForm_derIter_apply, lateForm_derIter_apply, map_mul, map_pow,
          Complex.conj_ofReal, hGH, Matrix.map_apply]
      have hR : (Rmat d).map (starRingEnd ℂ) = Rmat d := by
        rw [Rmat, Matrix.diagonal_map (map_zero _)]
        exact congrArg _ (funext fun _ => Complex.conj_ofReal _)
      have hX : (toC X).map (starRingEnd ℂ) = toC X := by
        ext c k
        exact Complex.conj_ofReal _
      have hM : Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.Gᴴ * toC X =
          (Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.G * toC X).map
            (starRingEnd ℂ) := by
        rw [Matrix.map_mul, Matrix.map_mul, hR, hX, hD]
      have hnorm : ∀ a,
          ‖((Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.Gᴴ) *ᵥ
              (toC X *ᵥ z)) a‖ =
            ‖((Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.G) *ᵥ
              (toC X *ᵥ star z)) a‖ := fun a => by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, lateForm_conj]
      obtain ⟨n1, n2⟩ := lateForm_norms (c := d.mass) hnorm
      rw [n1, n2]
      refine (key (star z)).trans_eq ?_
      simp only [Pi.star_apply, norm_star]
  · rw [lateForm_chord]
    have hb' : b ≤ √b := Real.le_sqrt_of_sq_le (by nlinarith)
    obtain ⟨D, hD⟩ : ∃ D, D = derIter (lipW d (Anderson2D.Return.chord 1 i)) j d.G := ⟨_, rfl⟩
    rw [← hD]
    have hpair := h.pair i j h1 h2 0 hF
    have hsing := h.single i j h1 h2 x
    have hW : star (toC W *ᵥ z') ⬝ᵥ (D *ᵥ (toC X *ᵥ z)) =
        ∑ k, ∑ i', star (z' k) *
          pairMat d (Anderson2D.Return.chord 1 i) j W X k i' * z i' := by
      have e1 : toC W *ᵥ z' = ∑ k, z' k • AndersonEdge.colC W k := by
        have := lateForm_columns (1 : Matrix (Site l) (Site l) ℂ) W z'
        simpa only [Matrix.one_mulVec] using this
      rw [e1, lateForm_columns, star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, pairMat,
        Matrix.of_apply, srcPair, srcDer, hD, mul_assoc, mul_comm (z i')]
      simp only [Bool.false_eq_true, ite_false]
    have hx : (D *ᵥ (toC X *ᵥ z)) x =
        ∑ i', pairMat d (Anderson2D.Return.chord 1 i) j (unitMap x) X () i' * z i' := by
      rw [lateForm_columns, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i' _ => ?_
      have e1 : AndersonEdge.colC (unitMap x) () = Pi.single x 1 := by
        funext y
        simp only [AndersonEdge.colC, unitMap, Matrix.of_apply, Pi.single_apply]
        split_ifs <;> simp
      have e2 : pairMat d (Anderson2D.Return.chord 1 i) j (unitMap x) X () i' =
          (D *ᵥ AndersonEdge.colC X i') x := by
        rw [pairMat, Matrix.of_apply, srcPair, srcDer, e1, ← Pi.single_star, star_one,
          single_dotProduct, one_mul, hD]
        simp only [Bool.false_eq_true, ite_false]
      rw [e2, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hsplit : star (srcVec W x z' a') ⬝ᵥ (D *ᵥ (toC X *ᵥ z)) =
        star (toC W *ᵥ z') ⬝ᵥ (D *ᵥ (toC X *ᵥ z)) + star a' * (D *ᵥ (toC X *ᵥ z)) x := by
      rw [srcVec, star_add, add_dotProduct, ← Pi.single_star, single_dotProduct]
    have B1 : ‖star (toC W *ᵥ z') ⬝ᵥ (D *ᵥ (toC X *ᵥ z))‖ ≤
        √(∑ k, ‖z' k‖ ^ 2) * √(∑ i', ‖z i'‖ ^ 2) * b := by
      rw [hW]
      refine (lateForm_bilin _ _ _).trans ?_
      simp only [norm_star]
      exact mul_le_mul_of_nonneg_left hpair (by positivity)
    have B2 : ‖star a' * (D *ᵥ (toC X *ᵥ z)) x‖ ≤ ‖a'‖ * √(∑ i', ‖z i'‖ ^ 2) * b := by
      have e1 : star a' * (D *ᵥ (toC X *ᵥ z)) x = ∑ _k : Unit, ∑ i', star a' *
          pairMat d (Anderson2D.Return.chord 1 i) j (unitMap x) X () i' * z i' := by
        simp only [hx, Finset.mul_sum, Finset.univ_unique, Finset.sum_singleton]
        exact Finset.sum_congr rfl fun i' _ => (mul_assoc _ _ _).symm
      rw [e1]
      refine (lateForm_bilin (pairMat d (Anderson2D.Return.chord 1 i) j (unitMap x) X)
        (fun _ => star a') z).trans ?_
      have e2 : √(∑ _k : Unit, ‖star a'‖ ^ 2) = ‖a'‖ := by
        rw [Fintype.sum_unique, norm_star, Real.sqrt_sq (norm_nonneg _)]
      rw [e2]
      exact mul_le_mul_of_nonneg_left hsing (by positivity)
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add B1 B2).trans ?_)
    obtain ⟨A, hA⟩ : ∃ A, A = ∑ k, ‖z' k‖ ^ 2 := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← hA]
    have r1 : √A ≤ √(A + ‖a'‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have r2 : ‖a'‖ ≤ √(A + ‖a'‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hA0)
    have r3 := mul_le_mul (add_le_add r1 r2) hb' hb
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have r4 := mul_le_mul_of_nonneg_left r3 (Real.sqrt_nonneg (∑ i', ‖z i'‖ ^ 2))
    have r5 : 0 ≤ √b * √(∑ i', ‖z i'‖ ^ 2) * √(A + ‖a'‖ ^ 2) := by positivity
    linear_combination r4 + 2 * r5
  · rw [coeffSq, zero_mul, add_zero, ← Anderson2D.Unif.dynGenR_ward_data hH.1 d hβ hroot hG, Rq,
      lateForm_columns]
    have h0 : ∀ k, (Rmat d * d.G) *ᵥ AndersonEdge.colC X k =
        (Rmat d * derIter (lipW d (Anderson2D.Return.chord 1 0)) 0 d.G) *ᵥ
          AndersonEdge.colC X k := fun k => by
      simp only [derIter, Function.iterate_zero_apply]
    simp only [h0]
    refine (lateForm_l2sq _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hsS _ _)).trans
      (h.out 0 0 (Nat.zero_le _))) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The columns of `m₀` parts in one list, `W = ⊕_αW_α`, §42.1 [sub:restoration-1]. -/
def flatCols {l N m₀ : ℕ} (W : Fin m₀ → Matrix (Site l) (Fin N) ℝ) :
    Matrix (Site l) (Fin (m₀ * N)) ℝ :=
  Matrix.of fun x p => W (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2

/-- `LateGood` does not depend on the names of the columns. -/
private theorem lateForm_reindex {l : ℕ} [NeZero l] {d : RespData l} {m : ℕ} {b F : ℝ}
    {card : ℕ} {κ : Fin card → Type} [∀ v, Fintype (κ v)] {Y : ∀ v, Matrix (Site l) (κ v) ℝ}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (σ : ι ≃ ι') {X : Matrix (Site l) ι ℝ}
    (h : LateGood d m b F Y X) : LateGood d m b F Y (X.submatrix id σ.symm) := by
  have hN : ∀ φ o, sumN d φ o (X.submatrix id σ.symm) = sumN d φ o X := fun φ o =>
    Equiv.sum_comp σ.symm fun i => outN d φ o false (AndersonEdge.colC X i)
  have hS : ∀ φ o, sumS d φ o (X.submatrix id σ.symm) = sumS d φ o X := fun φ o =>
    Equiv.sum_comp σ.symm fun i => √(outF d φ o false (AndersonEdge.colC X i))
  have hP : ∀ φ o {κ' : Type} [Fintype κ'] (Z : Matrix (Site l) κ' ℝ),
      AndersonEdge.hsSq (pairMat d φ o Z (X.submatrix id σ.symm)) =
        AndersonEdge.hsSq (pairMat d φ o Z X) := fun φ o κ' _ Z =>
    Finset.sum_congr rfl fun k _ => Equiv.sum_comp σ.symm fun i => ‖pairMat d φ o Z X k i‖ ^ 2
  refine ⟨fun i o ho => ?_, fun i o h1 h2 v hv => ?_, fun i o h1 h2 z => ?_⟩
  · rw [hN, hS]
    exact h.out i o ho
  · rw [hP]
    exact h.pair i o h1 h2 v hv
  · rw [hP]
    exact h.single i o h1 h2 z

/-- The discarded part in the two index sets of the columns of `m₀` parts. -/
private theorem lateForm_discard {l N m₀ : ℕ} [NeZero l]
    (W : Fin m₀ → Matrix (Site l) (Fin N) ℝ)
    (Q : Matrix (Fin N × Fin m₀) (Fin N × Fin m₀) ℝ) :
    (partsMap W * (1 - Q)).submatrix id
        ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm =
      flatCols W *
        (1 - Q.submatrix ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm
          ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm) := by
  obtain ⟨e, he⟩ : ∃ e : Fin N × Fin m₀ ≃ Fin (m₀ * N),
      e = (Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv := ⟨_, rfl⟩
  have h1 : flatCols W = (partsMap W).submatrix id e.symm := by
    ext x p
    rw [he]
    rfl
  have h2 : (1 : Matrix (Fin (m₀ * N)) (Fin (m₀ * N)) ℝ) =
      (1 : Matrix (Fin N × Fin m₀) (Fin N × Fin m₀) ℝ).submatrix e.symm e.symm := by
    rw [Matrix.submatrix_one_equiv]
  have h3 : (1 : Matrix (Fin (m₀ * N)) (Fin (m₀ * N)) ℝ) - Q.submatrix e.symm e.symm =
      (1 - Q).submatrix e.symm e.symm := by
    ext x p
    simp only [h2, Matrix.sub_apply, Matrix.submatrix_apply]
  rw [← he, h1, h3, Matrix.submatrix_mul_equiv]

/-- The first norms of the columns of all parts. -/
private theorem lateForm_first {l N m₀ : ℕ} [NeZero l]
    (W : Fin m₀ → Matrix (Site l) (Fin N) ℝ) :
    ∑ i, (∑ x, |flatCols W x i|) ^ 2 = ∑ α, ∑ j, (∑ x, |W α x j|) ^ 2 := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m₀) (n := N)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [flatCols, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The sizes of a leg are monotone in the smallness and in the bound of the grid. -/
private theorem lateForm_adm {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (h : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF Dt := by
  have hp : 0 ≤ L.p := zero_le_one.trans hL.one_le_p
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  have h1 : ε * L.p ≤ ε' * L.p := mul_le_mul_of_nonneg_right h hp
  exact { hL with
    grid := ⟨hL.grid.1, hL.grid.2.1, hL.grid.2.2.1, hN.trans hL.grid.2.2.2.1, hL.grid.2.2.2.2⟩
    p_small := hL.p_small.trans (mul_le_mul_of_nonneg_right h hu)
    log_small := hL.log_small.trans h1
    bi_small := ⟨hL.bi_small.1, hL.bi_small.2.trans h1⟩
    bs_small := ⟨hL.bs_small.1, hL.bs_small.2.trans h1⟩
    ei_small := ⟨hL.ei_small.1, hL.ei_small.2.trans h⟩ }

/-- The number of the parts, the volume and the constants against the exponent of a late event. -/
private theorem lateForm_prob {c₀ K : ℝ} (hc : 0 < c₀) (hK : 0 ≤ K) (e : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ (u p L2 m₀ : ℝ), 1 ≤ p → p ≤ ε * u → Real.log u ≤ ε * p → 0 < u → L2 = Real.exp (p - 1) →
      m₀ ≤ u ^ e → 1 ≤ u ∧
      (m₀ + K * (1 + p) * (1 + L2)) * Real.exp (-(c₀ * u)) + Real.exp (-(c₀ * u)) ≤
        Real.exp (-(c₀ / 2 * u)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Real.log (2 + 4 * K) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Real.log_nonneg (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (c₀ / (4 * (e + 3) + 4 * B)) := ⟨_, rfl⟩
  have hD : 0 < 4 * ((e : ℝ) + 3) + 4 * B := by positivity
  have h0 : 0 < ε := hε ▸ lt_min one_pos (div_pos hc hD)
  have h1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have h2 : ε * (4 * (e + 3) + 4 * B) ≤ c₀ := by
    have := hε ▸ min_le_right (1 : ℝ) (c₀ / (4 * (e + 3) + 4 * B))
    rwa [le_div_iff₀ hD] at this
  refine ⟨ε, h0, h1, fun u p L2 m₀ g1 g2 g3 g4 g5 g6 => ?_⟩
  have h3 : 1 ≤ ε * u := g1.trans g2
  have h4 : 1 ≤ u := h3.trans (mul_le_of_le_one_left g4.le h1)
  refine ⟨h4, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (ε * u) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have i1 : 1 + p ≤ X := by
    rw [hX]
    exact (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans
      (Real.exp_le_exp.2 g2)
  have i2 : L2 ≤ X := by
    rw [g5, hX]
    exact Real.exp_le_exp.2 (by linarith)
  have i3 : m₀ ≤ X ^ e := by
    refine g6.trans (pow_le_pow_left₀ g4.le ?_ e)
    rw [hX, ← Real.log_le_iff_le_exp g4]
    exact g3.trans ((mul_le_of_le_one_left (by linarith) h1).trans g2)
  have i4 : m₀ + K * (1 + p) * (1 + L2) + 1 ≤ (2 + 4 * K) * X ^ (e + 2) := by
    have j1 : X ^ e ≤ X ^ (e + 2) := pow_le_pow_right₀ hX1 (by omega)
    have j2 : X ^ 2 ≤ X ^ (e + 2) := pow_le_pow_right₀ hX1 (by omega)
    have j3 : 1 ≤ X ^ (e + 2) := one_le_pow₀ hX1
    have j5 : 0 ≤ L2 := g5 ▸ (Real.exp_pos _).le
    have j4 : K * (1 + p) * (1 + L2) ≤ K * (4 * X ^ (e + 2)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      calc (1 + p) * (1 + L2) ≤ X * (2 * X) := by
            refine mul_le_mul i1 (by linarith) (by linarith) (by linarith)
        _ = 2 * X ^ 2 := by ring
        _ ≤ _ := by nlinarith [sq_nonneg X]
    nlinarith
  have i5 : (2 + 4 * K) * X ^ (e + 2) ≤ Real.exp (c₀ / 2 * u) := by
    rw [← Real.exp_log (by linarith : 0 < 2 + 4 * K), ← hB, hX, ← Real.exp_natCast_mul,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have j1 : B ≤ B * (ε * u) := le_mul_of_one_le_right hB0 h3
    have j2 := mul_le_mul_of_nonneg_right h2 g4.le
    nlinarith
  calc _ = (m₀ + K * (1 + p) * (1 + L2) + 1) * Real.exp (-(c₀ * u)) := by ring
    _ ≤ Real.exp (c₀ / 2 * u) * Real.exp (-(c₀ * u)) :=
        mul_le_mul_of_nonneg_right (i4.trans i5) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add]
        ring_nf

/-- A matrix is measurable if its entries are, for every σ-algebra. -/
private theorem lateForm_meas {α ι κ β : Type*} {mα : MeasurableSpace α} [MeasurableSpace β]
    {M : α → Matrix ι κ β} (h : ∀ i j, Measurable fun a => M a i j) : Measurable M :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j

/-- The entries of a measurable matrix are measurable. -/
private theorem lateForm_entry {α ι κ β : Type*} {mα : MeasurableSpace α} [MeasurableSpace β]
    {M : α → Matrix ι κ β} (h : Measurable M) (i : ι) (j : κ) : Measurable fun a => M a i j :=
  measurable_pi_iff.1 (measurable_pi_iff.1 h i) j

/-- Products of measurable matrices are measurable, for every σ-algebra. -/
private theorem lateForm_meas_mul {α ι κ μ : Type*} {mα : MeasurableSpace α} [Fintype κ]
    {M : α → Matrix ι κ ℝ} {M' : α → Matrix κ μ ℝ} (h : Measurable M) (h' : Measurable M') :
    Measurable fun a => M a * M' a := by
  refine lateForm_meas fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (lateForm_entry h i k).mul (lateForm_entry h' k j)

/-- A block diagonal matrix of measurable blocks, on a list of its indices, is measurable. -/
private theorem lateForm_block_meas {α : Type*} {mα : MeasurableSpace α} {N m₀ q : ℕ}
    {B : Fin m₀ → α → Matrix (Fin N) (Fin N) ℝ} (hB : ∀ v, Measurable (B v))
    (σ : Fin q → Fin N × Fin m₀) :
    Measurable fun a => (blockDiagonal fun v => B v a).submatrix σ σ := by
  refine lateForm_meas fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  split_ifs with h
  · exact lateForm_entry (hB _) _ _
  · exact measurable_const

/-- A block diagonal matrix of orthogonal projections, on a list of its indices, is an orthogonal
projection. -/
private theorem lateForm_block_proj {N m₀ q : ℕ} {B : Fin m₀ → Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ v, (B v)ᵀ = B v ∧ B v * B v = B v) (σ : Fin q ≃ Fin N × Fin m₀) :
    ((blockDiagonal B).submatrix σ σ)ᵀ = (blockDiagonal B).submatrix σ σ ∧
      (blockDiagonal B).submatrix σ σ * (blockDiagonal B).submatrix σ σ =
        (blockDiagonal B).submatrix σ σ := by
  constructor
  · simp only [Matrix.transpose_submatrix, Matrix.blockDiagonal_transpose, (hB _).1]
  · simp only [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul, (hB _).2]

/-- `LateCols` at one state, from the sources on the retained space `WU` with the regularizer
`ϖ/2` and the bounds of the discarded part `W(1 − P)`. -/
private theorem lateForm_parts {l N q m : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    {E b F ϖ : ℝ} {d : RespData l} (hd : StatePt H E d) (hℓ : 1 ≤ ellOf d) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hϖ : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) (h1 : ϖ / 2 + 2 * (4 * √b) ^ 2 ≤ ϖ)
    (h2 : 4 * √b ≤ ϖ) {W : Matrix (Site l) (Fin N) ℝ} (hF : firstSq W ≤ F)
    {U : Matrix (Fin N) (Fin q) ℝ}
    (hU : ∀ z : Fin N → ℝ, ∑ j, (Uᵀ *ᵥ z) j ^ 2 ≤ ∑ i, z i ^ 2) {P : Matrix (Fin N) (Fin N) ℝ}
    (hUP : U * Uᵀ = P) (hP : P.IsSymm) (hPP : P * P = P) (hr : P.rank ≤ q) {C : ℕ → ℝ}
    (hC : ∀ j, 1 ≤ C j) (hret : ∀ x, SourceCoeff d (ϖ / 2) m C (W * U) x)
    (hdis : LateGood d m b F (fun _ : Fin 1 => W) (W * (1 - P))) :
    LateCols d ϖ m (fun j => 5 * C j) q W := by
  obtain ⟨g1, g2, g3⟩ := discard_coeff hd hℓ hb hb1 hF hdis
  obtain ⟨hH, -, hβ, hroot, hG⟩ := hd
  refine ⟨fun x => ?_, P, hP, hPP, hr, fun z => (g3 z).trans ?_⟩
  · have h3 := source_factor (by linarith) (fun j => by linarith [hC j]) W hU (hret x)
    rw [hUP] at h3
    exact late_sources hH hβ hroot hG hC P hP hPP (by linarith) (by positivity) h1 hϖ1 h2 h3 g1
      fun i j a1 a2 z z' a' => g2 i j a1 a2 x z z' a'
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 : √b ^ 2 = b := Real.sq_sqrt hb
    have h5 : √b ≤ 1 := Real.sqrt_le_one.2 hb1
    nlinarith [Real.sqrt_nonneg b]

/-- The two rows of `lateForm_parts` for `b = e^{−γ₁v}` and `ϖ = e^{−b₀v}`. -/
private theorem lateForm_rows {γ₁ : ℝ} (hγ : 0 < γ₁) : ∃ v₀ : ℝ, ∀ b₀ v : ℝ, 0 < b₀ →
    b₀ ≤ γ₁ / 20 → v₀ ≤ v →
    let ϖ := Real.exp (-(b₀ * v))
    let b := Real.exp (-(γ₁ * v))
    ϖ / 2 + 2 * (4 * √b) ^ 2 ≤ ϖ ∧ 4 * √b ≤ ϖ := by
  obtain ⟨v₀, h⟩ := discard_row γ₁ 4 hγ (by norm_num)
  refine ⟨v₀, fun b₀ v h1 h2 h3 => ?_⟩
  have h4 : 4 * √(Real.exp (-(γ₁ * v))) = 4 * Real.exp (-(γ₁ * v / 2)) := by
    rw [← Real.exp_half, neg_div]
  obtain ⟨g1, g2, -⟩ := h b₀ v _ _ h1 h2 h3 h4 rfl
  exact ⟨g1, g2⟩

/-- The scale `ℓ` at a node of a leg is `ℓ_s` of the size `u` and the time of the node. -/
private theorem lateForm_ell {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : ellOf (L.dat ω j) = ellAt L.uSize (L.t j) := by
  have hm : (L.dat ω j).m = L.uSize := by simp only [Run.dat, stateData', Leg.uSize]
  have hβ : (L.dat ω j).β = L.γ * Real.exp (-(L.t j)) := by
    simp only [Run.dat, stateData', remVar]
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  rw [← hm]
  refine ellOf_eq_ellAt (L.dat ω j) (L.t j) (hm ▸ hu) ?_
  rw [hβ, hm, Leg.uSize, div_div_eq_mul_div, div_one, mul_comm]

/-- **(42.3) [eq:L37] at the end of a late leg**, except with probability `e^{−cu}`: for `m₀` parts
with `N` columns each that are known at the start of the leg, on the guards of the leg and (34.4)
[eq:L17] at both starts. The order: the guards, the stop, the source constants and the constants
`C_G`, `C_e`, the powers; then `b₀`; then the time `δ` of the projection and the smallness; then
the grid; then the leg, the slope `a` and the numbers of columns. -/
theorem late_cols {KV KJ CG : ℝ} {ν e k' k : ℕ} {Cκ δS : ℝ} {C : ℕ → ℝ} (hKV : 1 ≤ KV) (hν : 4 ≤ ν)
    (hC : ∀ j, 1 ≤ C j) (h : RetainedTail KV KJ CG ν (2 * e + 1) (k' + 10) k Cκ δS C)
    (hk : 4 * k' + 500 ≤ k) (S : LegStop) (low : Finset ℕ) (hS : S.Ok low) (hSk : S.k = k)
    (hδ : S.δ = δS) (Ce : ℝ) (hCG : 0 ≤ CG) (hCe : 0 ≤ Ce) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ b₁ →
    ∃ δ a₀ ε₁ cs ε v₀ : ℝ, (0 < δ ∧ δ ≤ 1 / 8) ∧ 0 < a₀ ∧ 0 < ε₁ ∧ 0 < cs ∧ 0 < ε ∧
    ∀ c : LegLow, c.low = low → ∀ Dt : ℝ, 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js : ℕ)
        (r X a s t : ℝ) (m₀ N : ℕ)
        (W : Fin m₀ → GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ),
        LateRun c S ε N0 AF Dt ε₁ a₀ δ r X a s t L js → v₀ ≤ a * t → 1 ≤ m₀ →
        (∀ α, Measurable[gridPast L.k₀] (W α)) → (m₀ : ℝ) ≤ L.uSize ^ e →
        (m₀ * ⌊a * L.uSize⌋₊ + 1 : ℝ) ≤ a₀ * L.uSize →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧ KernelStart (L.dat ω js) CG s X ∧
          (∀ α, RankStart CG e r X L (W α ω) ω) ∧
          (∀ j ≤ L.nT, RankGuard c S KV KJ Ce ν L ω j) ∧
          ¬ LateCols (L.dat ω L.nT) (Real.exp (-(b₀ * (a * t)))) (k' + 10) (fun j => 5 * C j)
            (m₀ * (⌊a * L.uSize⌋₊ - 1)) (flatCols fun α => W α ω)}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨c₁, c₅, hc₁, -, -, Pr, hPr, D⟩ := late_discard KV KJ ν hKV hν
  obtain ⟨aD, haD, haD1, D⟩ := D S low hS (k' + 10) (by omega)
  obtain ⟨δ₀, hδ₀, hδ₀8, D⟩ := D CG Ce (2 * e) e hCG hCe
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = max Cκ 0 := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := hCp ▸ le_max_right _ _
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = min δ₀ (1 / (400 * (Cp + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδd ▸ lt_min hδ₀ (by positivity)
  obtain ⟨ε₁, CD, cD, εD, hε₁, hCD, hcD, hεD, D⟩ := D δ hδ0 (hδd ▸ min_le_left _ _)
  obtain ⟨aR, cR, εR, haR, hcR, hεR, R⟩ := retained_inner h S low hS hSk hδ
  have hγ : 0 < c₁ * δ / 256 := by positivity
  obtain ⟨v₁, hv₁⟩ := lateForm_rows hγ
  obtain ⟨t₀, ht₀⟩ := retained_row Cp hCp0
  obtain ⟨εP, hεP, -, hpr⟩ := lateForm_prob (c₀ := min cD cR) (K := CD) (lt_min hcD hcR) hCD.le e
  refine ⟨min (c₁ * δ / 256 / 20) (1 / 250), lt_min (by positivity) (by norm_num),
    fun b₀ hb hb₁ => ?_⟩
  refine ⟨δ, min aD aR, min ε₁ 1, min cD cR / 2, min (min εD εR) εP, max (max v₁ t₀) 0,
    ⟨hδ0, (hδd ▸ min_le_left _ _ : δ ≤ δ₀).trans hδ₀8⟩, lt_min haD haR, lt_min hε₁ one_pos,
    half_pos (lt_min hcD hcR), lt_min (lt_min hεD hεR) hεP, fun c hc Dt hDt => ?_⟩
  obtain ⟨A1, D⟩ := D c Dt hDt
  obtain ⟨A2, R⟩ := R c Dt hDt
  refine ⟨max A1 A2, fun AF hAF => ?_⟩
  obtain ⟨N1, D⟩ := D AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, R⟩ := R AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, fun l _ n Ωs _ P _ L js r X a s t m₀ N W hL hv _ hW hm hd => ?_⟩
  have hS' : S.Ok c.low := hc ▸ hS
  have hu0 : 0 < L.uSize := one_div_pos.2 hL.adm.grid.1
  have hp1 := hL.adm.one_le_p
  obtain ⟨hu1, hbound⟩ := hpr L.uSize L.p ((l : ℝ) ^ 2) m₀ hp1
    (hL.adm.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le))
    (hL.adm.log_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))) hu0
    (by
      have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
        have : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
        positivity
      rw [hL.volume, pVol, add_sub_cancel_left, Real.exp_log hl]) hm
  have ha : 0 < a := hL.ratios.slope.1
  have ha1 : a ≤ 1 := hL.ratios.slope.2.trans ((min_le_left _ _).trans haD1)
  have hv0 : 0 ≤ a * t := (le_max_right _ _).trans hv
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_right hv0 ha
  have hs : 0 ≤ s := (mul_nonneg hδ0.le ht).trans hL.time.1
  have hsr : r ≤ s := hL.ratios.start.trans (mul_le_of_le_one_left hs (min_le_right _ _))
  -- the runs of the two estimates
  have hrun : LateRun c S εD N1 AF Dt ε₁ aD δ r X a s t L js :=
    { hL with
      adm := lateForm_adm hL.adm ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)
      ratios :=
        { hL.ratios with
          slope := ⟨ha, hL.ratios.slope.2.trans (min_le_left _ _)⟩
          small := hL.ratios.small.trans
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg ha.le hs))
          start := hL.ratios.start.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs)
          rate := (one_div_le_one_div_of_le (lt_min hε₁ one_pos) (min_le_left _ _)).trans
            hL.ratios.rate } }
  have hadm := lateForm_adm hL.adm ((min_le_left _ _).trans (min_le_right _ _))
    (le_max_right N1 N2)
  obtain ⟨τ, hτ, hτ'⟩ := good_stop (KV := KV) (KJ := KJ) (Ce := Ce) (ν := ν) L hL.adm hS' hL.gp_eq
  -- the retained columns
  have hWs : ∀ α, Measurable[gridPast (L.k₀ + js)] (W α) := fun α =>
    (hW α).mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  have hF : Measurable[gridPast (L.k₀ + js)] fun ω => flatCols fun α => W α ω :=
    lateForm_meas fun x p => lateForm_entry (hWs _) x _
  obtain ⟨B, hB⟩ : ∃ B : Fin m₀ → GridSpace (Site l) n Ωs → Matrix (Fin N) (Fin N) ℝ,
      B = fun α ω => Pr N (Real.exp (-(c₅ * (a * s))))
        ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : GridSpace (Site l) n Ωs → Matrix (Fin (m₀ * N)) (Fin (m₀ * N)) ℝ,
      Q = fun ω => (blockDiagonal fun α => B α ω).submatrix
        ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm
        ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm := ⟨_, rfl⟩
  have hQm : Measurable[gridPast (L.k₀ + js)] Q := by
    have hG := ((leg_measurable L hL.adm.grid.1 hL.adm.base hL.adm.meas_z).2 js).1
    have hT : ∀ α, Measurable[gridPast (L.k₀ + js)] fun ω => (W α ω)ᵀ := fun α =>
      lateForm_meas fun i j => lateForm_entry (hWs α) j i
    have hI : Measurable[gridPast (L.k₀ + js)] fun ω => (L.dat ω js).G.map Complex.im :=
      lateForm_meas fun i j => Complex.measurable_im.comp (lateForm_entry hG i j)
    have hBm : ∀ α, Measurable[gridPast (L.k₀ + js)] (B α) := fun α => by
      rw [hB]
      exact (hPr N _).1.comp (lateForm_meas_mul (lateForm_meas_mul (hT α) hI) (hWs α))
    rw [hQ]
    exact lateForm_block_meas hBm _
  obtain ⟨U, hUm, hU⟩ := proj_factor (Fin (m₀ * N)) (m₀ * (⌊a * L.uSize⌋₊ - 1))
  have hsub : ((m₀ * (⌊a * L.uSize⌋₊ - 1) : ℕ) : ℝ) ≤ m₀ * ⌊a * L.uSize⌋₊ := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  have hX := R l n Ωs P L τ js _ (fun ω => (flatCols fun α => W α ω) * U (Q ω)) s X hadm hL.volume
    hτ hL.node.1 hL.start.1 hL.node.2 (hL.ratios.late.trans hsr)
    (by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right aD aR) hu0.le
      linarith)
    (lateForm_meas_mul hF (hUm.comp hQm))
  have hY := D l n Ωs P L js r X a s t 1 (fun _ => Fin (m₀ * N))
    (fun _ ω => flatCols fun α => W α ω) m₀ N W hrun (fun _ => hF) hW hm
  -- the two events
  refine (measure_mono (t := _ ∪ _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hY hX).trans ?_))
  · rintro ω ⟨hA, k0, ks, hR, hg, hbad⟩
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    have hR2 : ∀ α, RankStart CG (2 * e) r X L (W α ω) ω := fun α => by
      have h1 : L.uSize ^ e ≤ L.uSize ^ (2 * e) := pow_le_pow_right₀ hu1 (by omega)
      exact ⟨k0, (hR α).cols.trans h1, fun y y' i i' g g' => ((hR α).part y y' i i' g g').trans
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)⟩
    obtain ⟨g1, -, g3⟩ := not_not.1 fun hn => n1 ⟨hA, k0, hR2, hg, hn⟩
    have e1 : (blockDiagonal fun α => Pr N (Real.exp (-(c₅ * (a * s))))
        ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)).submatrix
          ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm
          ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm = Q ω := by
      rw [hQ, hB]
    obtain ⟨p1, p2⟩ := lateForm_block_proj
      (B := fun α => Pr N (Real.exp (-(c₅ * (a * s))))
        ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω))
      (fun _ => (hPr N _).2 _) ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv).symm
    rw [e1] at p1 p2
    have p3 : (Q ω).rank ≤ m₀ * (⌊a * L.uSize⌋₊ - 1) := by
      rw [← e1]
      exact (Matrix.rank_submatrix _ _ _).le.trans g1
    obtain ⟨u1, u2⟩ := hU (Q ω) p1 p2 p3
    have f1 : firstSq (flatCols fun α => W α ω) ≤ m₀ * L.uSize ^ e := by
      rw [firstSq, lateForm_first]
      refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => (hR α).cols).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have f2 : firstSq (flatCols fun α => W α ω) ≤ L.uSize ^ (2 * e) := by
      refine f1.trans ?_
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    obtain ⟨hτn, hal⟩ := hτ' ω hg
    have hret : ∀ x, SourceCoeff (L.dat ω L.nT)
        (srcKap (Real.exp (Cκ * (1 + s))) (L.t js) (L.t L.nT)) (k' + 10) C
          ((flatCols fun α => W α ω) * U (Q ω)) x := by
      intro x
      by_contra hx
      refine n2 ⟨hA, hal js hL.node.1, ks, ?_, x, L.nT, hL.node.1, hτn.ge, hal _ le_rfl, hx⟩
      refine (cols_factor _ u2).trans ?_
      have q1 : ((m₀ * (⌊a * L.uSize⌋₊ - 1) : ℕ) : ℝ) ≤ L.uSize := by
        have h2 := mul_le_mul_of_nonneg_right ((min_le_left aD aR).trans haD1) hu0.le
        linarith
      calc _ ≤ L.uSize * L.uSize ^ (2 * e) :=
            mul_le_mul q1 f2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hu0.le
        _ = _ := by rw [pow_succ']
    -- the state at the end
    have hgd := (hg L.nT le_rfl).node.guard.1
    obtain ⟨c1, c2, s1, s2, s3, s4⟩ := commOps_root (hL.adm.base.2 ω) hL.adm.grid.1 hgd
    have hℓ : 1 ≤ ellOf (L.dat ω L.nT) := by
      rw [lateForm_ell L hL.adm.grid.1, ellAt, hL.finish]
      have h2 : 1 ≤ Real.exp ((t + X) / 2) := Real.one_le_exp (by linarith [hL.start.1])
      exact one_le_mul_of_one_le_of_one_le hu1 h2
    have hbt : b₀ * a ≤ 1 / 250 :=
      (mul_le_of_le_one_right hb.le ha1).trans (hb₁.trans (min_le_right _ _))
    have hreg : srcKap (Real.exp (Cκ * (1 + s))) (L.t js) (L.t L.nT) ≤
        Real.exp (-(b₀ * (a * t))) / 2 := by
      have h1 := ht₀ δ s t X (b₀ * a) hδ0 (hδd ▸ min_le_right _ _) hL.time.2
        (((le_max_right _ _).trans (le_max_left _ _)).trans
          (hv.trans (mul_le_of_le_one_left ht ha1))) hbt
      rw [mul_assoc] at h1
      refine le_trans ?_ h1
      rw [hL.node.2, hL.finish]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (hCp ▸ le_max_left _ _) (by linarith))) (Real.exp_pos _).le
    obtain ⟨r1, r2⟩ := hv₁ b₀ (a * t) hb (hb₁.trans (min_le_left _ _))
      (((le_max_left _ _).trans (le_max_left _ _)).trans hv)
    have hdis := lateForm_reindex ((Equiv.prodComm (Fin N) (Fin m₀)).trans finProdFinEquiv) g3
    rw [lateForm_discard] at hdis
    have hdis' : LateGood (L.dat ω L.nT) (k' + 10) (Real.exp (-(c₁ * δ / 256 * (a * t))))
        (L.uSize ^ (2 * e)) (fun _ : Fin 1 => flatCols fun α => W α ω)
        ((flatCols fun α => W α ω) * (1 - Q ω)) := by
      rw [← e1]
      exact hdis
    exact hbad (lateForm_parts (H := respHam' (L.H0 ω) (L.st ω L.nT).2) (E := L.E)
      ⟨⟨c1, c2⟩, s1, s2, s3, s4⟩ hℓ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ.le hv0))) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb.le hv0))) r1 r2 f2 u2 u1 p1 p2 p3 hC
      (fun x => source_mono hreg (fun j => ⟨by linarith [hC j], le_rfl⟩) (hret x)) hdis')
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans ?_ hbound)) _
    have w1 : Real.exp (-(cD * L.uSize)) ≤ Real.exp (-(min cD cR * L.uSize)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le))
    have w2 : Real.exp (-(cR * L.uSize)) ≤ Real.exp (-(min cD cR * L.uSize)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le))
    have w3 : 0 ≤ (m₀ : ℝ) + CD * (1 + L.p) * ((1 : ℕ) + (l : ℝ) ^ 2) := by positivity
    have w4 := mul_le_mul_of_nonneg_left w1 w3
    rw [Nat.cast_one] at w4 ⊢
    linarith

end AndersonEdge
