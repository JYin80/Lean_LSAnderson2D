module

public import AndersonEdge.Mesh.Count
public import AndersonEdge.Mesh.Inner

/-!
# Fractional moments of the inverse under a tile law

(8.11) [disp:proxy:11] with the explicit power of `1 + |u|`, for all meshes.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Grid ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The null set -/

/-- At a fixed `u` the inverse exists almost surely, after (8.11) [disp:proxy:11]. -/
theorem mesh_ae_isUnit {ι θ : Type*} [Fintype ι] [Fintype θ] {N : ℕ} [NeZero N]
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {tile : ι → θ} {ν : Measure (ι → ℝ)} (hS : IsPieces S)
    (hc : IsRefined N S c) (hν : MeshTileLaw tile ν) {h : ℝ} (hh : 0 < h) (u : ℝ) :
    ∀ᵐ g ∂ν, IsUnit (meshK h u (meshField S c g)).det := by
  have h1 : ∀ᵐ g ∂stdGauss ι, IsUnit (meshK h u (meshField S c g)).det :=
    (meshField_measurePreserving hS hc).quasiMeasurePreserving.ae
      ((torusK_ae_isUnit (l := N) 1 (shiftedEdge h - h ^ 2 * u) hh.ne'
        (inv_ne_zero (pow_ne_zero 2 hh.ne'))).mono fun _ hV => hV.1)
  exact (meshTileLaw_prob hν).2.ae_le h1

/-! ### Measurability and the change of law -/

section Law

variable {N : ℕ} [NeZero N]

/-- The powers of the norm of a block of the inverse are measurable in the field,
§8.5 [ss:proxy:5]. -/
private theorem inverse_meas (h u q : ℝ) (X Y : Finset (Site N)) :
    Measurable fun V : Site N → ℝ => ENNReal.ofReal (hsOn (meshK h u V)⁻¹ X Y ^ q) := by
  have hK : ∀ x y : Site N, Measurable fun V : Site N → ℝ => meshK h u V x y := by
    intro x y
    simp only [meshK, torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq]
      fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hxy]
      fun_prop
  refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ q)
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun b _ => (matrix_inv_measurable hK a b).norm.pow_const 2)

/-- The reference law of §8.1 [ss:proxy:1] is a probability measure. -/
private theorem inverse_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Taking the coordinates in `P` from a second independent sample preserves the reference law,
§8.5 [ss:proxy:5]. -/
private theorem inverse_mix {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => fun i => if P i then z.2 i else z.1 i)
      ((stdGauss ι).prod (stdGauss ι)) (stdGauss ι) := by
  have hm : Measurable fun z : (ι → ℝ) × (ι → ℝ) => fun i => if P i then z.2 i else z.1 i := by
    refine Measurable.of_eval fun i => ?_
    split_ifs <;> fun_prop
  refine ⟨hm, ?_⟩
  unfold stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun z : (ι → ℝ) × (ι → ℝ) => fun i => if P i then z.2 i else z.1 i) ⁻¹'
        Set.univ.pi s =
      (Set.univ.pi fun i => if P i then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if P i then s i else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> split_ifs at this ⊢ <;> trivial
    · rintro ⟨h1, h2⟩ i
      have a := h1 i
      have b := h2 i
      split_ifs at a b ⊢ <;> assumption
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The change of law of §8.5 [ss:proxy:5]: a bound over the independent variables on `D`, uniform
in the exterior fields with invertible exterior matrix, gives a bound under a tile law, at a cost
`3` for every tile with a nonempty piece in a cell of `D`. -/
private theorem inverse_replace {ι θ : Type*} [Fintype ι] [Fintype θ] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} {tile : ι → θ} {ν : Measure (ι → ℝ)} (hS : IsPieces S)
    (hc : IsRefined N S c) (hν : MeshTileLaw tile ν) {h : ℝ} (hh : 0 < h) (u : ℝ)
    (D : Finset (Site N)) (T : Finset θ) (hT : ∀ i, c i ∈ D → (S i).Nonempty → tile i ∈ T)
    {F : (Site N → ℝ) → ℝ≥0∞} (hF : Measurable F) {b : ℝ≥0∞}
    (hb : ∀ V : Site N → ℝ, IsUnit (compress (meshK h u V) Dᶜ).det →
      ∫⁻ V', F (fun z => if z ∈ D then V' z else V z) ∂noiseLaw N ≤ b) :
    ∫⁻ g, F (meshField S c g) ∂ν ≤ 3 ^ T.card * b := by
  classical
  have := inverse_prob ι
  have := (meshTileLaw_prob hν).1
  have hP := meshField_measurePreserving hS hc
  refine (meshTileLaw_replace hν T (hF.comp hP.measurable)).trans
    (mul_le_mul le_rfl ?_ zero_le zero_le)
  have good : ∀ᵐ g ∂stdGauss ι, IsUnit (compress (meshK h u (meshField S c g)) Dᶜ).det :=
    hP.quasiMeasurePreserving.ae
      ((torusK_ae_isUnit (l := N) 1 (shiftedEdge h - h ^ 2 * u) hh.ne'
        (inv_ne_zero (pow_ne_zero 2 hh.ne'))).mono fun _ hV => hV.2 _)
  have good2 : ∀ᵐ z ∂ν.prod (stdGauss ι), IsUnit (compress (meshK h u (meshField S c
      fun i => if tile i ∈ T then z.2 i else z.1 i)) Dᶜ).det :=
    ((meshTileLaw_prob hν).2.prod Measure.AbsolutelyContinuous.rfl).ae_le
      ((inverse_mix fun i => tile i ∈ T).quasiMeasurePreserving.ae good)
  have field (g g₁ g₂ : ι → ℝ) : meshField S c (fun i => if tile i ∈ T then
        (if c i ∈ D then g₂ i else g₁ i) else g i) =
      fun z => if z ∈ D then meshField S c g₂ z else
        meshField S c (fun i => if tile i ∈ T then g₁ i else g i) z := by
    funext z
    unfold meshField
    split_ifs with hz
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hci : c i ∈ D := (Finset.mem_filter.1 hi).2 ▸ hz
      by_cases hne : (S i).Nonempty
      · simp only [ite_eq_left (hT i hci hne), ite_eq_left hci]
      · have h0 : pieceArea S i = 0 := by
          rw [pieceArea, Set.not_nonempty_iff_eq_empty.1 hne, measure_empty, ENNReal.toReal_zero]
        rw [h0, Real.sqrt_zero, zero_mul, zero_mul]
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hci : c i ∉ D := (Finset.mem_filter.1 hi).2 ▸ hz
      simp only [ite_eq_right hci]
  have key : ∀ᵐ g ∂ν, ∫⁻ g', F (meshField S c fun i => if tile i ∈ T then g' i else g i)
      ∂stdGauss ι ≤ b := by
    filter_upwards [Measure.ae_ae_of_ae_prod good2] with g hg
    have hG : Measurable fun g' : ι → ℝ =>
        F (meshField S c fun i => if tile i ∈ T then g' i else g i) := by
      refine hF.comp (hP.measurable.comp (Measurable.of_eval fun i => ?_))
      split_ifs <;> fun_prop
    rw [← (inverse_mix fun i => c i ∈ D).lintegral_comp hG]
    refine (lintegral_prod _
      (hG.comp (inverse_mix fun i => c i ∈ D).measurable).aemeasurable).trans_le ?_
    calc _ ≤ ∫⁻ _, b ∂stdGauss ι := by
          refine lintegral_mono_ae ?_
          filter_upwards [hg] with g₁ hg₁
          refine (lintegral_congr fun g₂ => congrArg F (field g g₁ g₂)).trans_le ?_
          refine le_trans (le_of_eq ?_) (hb _ hg₁)
          refine hP.lintegral_comp (f := fun V' => F fun z => if z ∈ D then V' z else
            meshField S c (fun i => if tile i ∈ T then g₁ i else g i) z) ?_
          refine hF.comp (Measurable.of_eval fun z => ?_)
          split_ifs <;> fun_prop
      _ = b := by rw [lintegral_const, measure_univ, mul_one]
  calc _ ≤ ∫⁻ _, b ∂ν := lintegral_mono_ae key
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

/-- The cost of the change of law, §8.5 [ss:proxy:5], as a real number. -/
private theorem inverse_pow (k : ℕ) (x : ℝ) :
    (3 : ℝ≥0∞) ^ k * ENNReal.ofReal x = ENNReal.ofReal (3 ^ k * x) := by
  rw [ENNReal.ofReal_mul (p := 3 ^ k) (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

end Law

/-! ### The number of tiles near a ball -/

/-- A point of a cell in a ball of the torus is near one of `2 m + 1` marks in each coordinate, in
the periodic distance, §8.5 [ss:proxy:5]. -/
private theorem inverse_near {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) {ρ m : ℕ}
    (hρ : R * (ρ + 1) ≤ m * N) {a z : ZMod N} (hza : cyclicDist z a ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Ico ((z.val : ℝ) / N) ((z.val + 1) / N)) :
    ∃ k ∈ Finset.Icc (-(m : ℤ)) m,
      R * |(a.val : ℝ) / N + k / R - t - round ((a.val : ℝ) / N + k / R - t)| ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Set.mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN] at ht
  -- the lift of the difference
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |(z.val : ℤ) - a.val - N * n| ≤ ρ := by
    have cast : ∀ x : ZMod N, ((x.val : ℤ) : ZMod N) = x := fun x => by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rcases min_le_iff.1 hza with h | h
    · have h1 : (((z.val : ℤ) - a.val - (z - a).val : ℤ) : ZMod N) = 0 := by
        rw [Int.cast_sub, Int.cast_sub, cast, cast, cast, sub_self]
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
      refine ⟨n, ?_⟩
      rw [abs_le]
      constructor <;> omega
    · have h1 : (((z.val : ℤ) - a.val + (a - z).val : ℤ) : ZMod N) = 0 := by
        rw [Int.cast_add, Int.cast_sub, cast, cast, cast]
        ring
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
      refine ⟨n, ?_⟩
      rw [abs_le]
      constructor <;> omega
  have hn' : |(z.val : ℝ) - a.val - N * n| ≤ ρ := by exact_mod_cast hn
  rw [abs_le] at hn'
  set e : ℝ := t * N - a.val - N * n with he
  have he1 : |e| ≤ ρ + 1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hn'.1, hn'.2]
  set s : ℝ := R * e / N with hs
  have hs1 : |s| ≤ m := by
    rw [hs, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hN, div_le_iff₀ hN]
    exact (mul_le_mul_of_nonneg_left he1 hR.le).trans hρ
  have hr := abs_le.1 (abs_sub_round s)
  rw [abs_le] at hs1
  refine ⟨round s, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : (-(m : ℤ) : ℝ) < ((round s : ℤ) : ℝ) + 1 := by push_cast; linarith [hs1.1, hr.2]
    have : (-(m : ℤ)) < round s + 1 := by exact_mod_cast this
    omega
  · have : ((round s : ℤ) : ℝ) < ((m : ℤ) : ℝ) + 1 := by push_cast; linarith [hs1.2, hr.1]
    have : round s < (m : ℤ) + 1 := by exact_mod_cast this
    omega
  · refine (mul_le_mul_of_nonneg_left (round_le _ (-n)) hR.le).trans ?_
    have h1 : (a.val : ℝ) / N + (round s : ℝ) / R - t - ((-n : ℤ) : ℝ) = -(s - round s) / R := by
      rw [hs, he]
      push_cast
      field_simp
      ring
    rw [h1, abs_div, abs_neg, abs_of_pos hR, mul_div_cancel₀ _ hR.ne']
    exact (abs_sub_round s).trans (by norm_num)

/-- The number of tiles with a nonempty piece in a cell of a ball of radius `ρ` depends on `A` and
on the scaled radius only, §8.5 [ss:proxy:5]. -/
private theorem inverse_tiles {ι θ : Type*} [Finite θ] {N : ℕ} [NeZero N] {A R : ℝ} (hR : 0 < R)
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {tile : ι → θ} (hc : IsRefined N S c)
    (hT : IsTiling A R S tile) (x : Site N) {ρ m : ℕ} (hρ : R * (ρ + 1) ≤ m * N) :
    (({t | ∃ i, tile i = t ∧ (S i).Nonempty ∧ c i ∈ tball x ρ} : Set θ).ncard : ℝ) ≤
      A * (2 * m + 1) ^ 2 := by
  classical
  set I : Finset ℤ := Finset.Icc (-(m : ℤ)) m with hI
  have hIc : I.card = 2 * m + 1 := by rw [hI, Int.card_Icc]; omega
  let ctr : ℤ × ℤ → ℝ × ℝ := fun a => ((x.1.val : ℝ) / N + a.1 / R, (x.2.val : ℝ) / N + a.2 / R)
  let B : ℤ × ℤ → Set θ := fun a => {t | ∃ i, tile i = t ∧ ∃ q ∈ S i, R * squareDist (ctr a) q ≤ 1}
  have hcov : (Set.toFinite {t | ∃ i, tile i = t ∧ (S i).Nonempty ∧ c i ∈ tball x ρ}).toFinset ⊆
      (I ×ˢ I).biUnion fun a => (Set.toFinite (B a)).toFinset := by
    intro t ht
    obtain ⟨i, hi, ⟨q, hq⟩, hx⟩ := (Set.toFinite _).mem_toFinset.1 ht
    have hx' : torusDist (c i) x ≤ ρ := by simpa [tball] using hx
    have hq' := hc i hq
    obtain ⟨a, ha, h1⟩ := inverse_near hR hρ ((le_max_left _ _).trans hx') hq'.1
    obtain ⟨b, hb, h2⟩ := inverse_near hR hρ ((le_max_right _ _).trans hx') hq'.2
    refine Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩,
      (Set.toFinite _).mem_toFinset.2 ⟨i, hi, q, hq, ?_⟩⟩
    rw [squareDist, mul_max_of_nonneg _ _ hR.le]
    exact max_le h1 h2
  have hcard := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  calc _ ≤ ∑ a ∈ I ×ˢ I, ((Set.toFinite (B a)).toFinset.card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _a ∈ I ×ˢ I, A := Finset.sum_le_sum fun a _ => by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite (B a))]
        exact hT.count _
    _ = A * (2 * m + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, hIc, nsmul_eq_mul]
        push_cast
        ring

/-! ### The mean over the whole torus -/

section Mean

variable {N : ℕ} [NeZero N]

/-- The number of sites of the torus. -/
private theorem inverse_card : Real.sqrt (Finset.univ : Finset (Site N)).card = N := by
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  exact Real.sqrt_mul_self (Nat.cast_nonneg N)

/-- The mean over the torus enters `K` as a multiple of the identity, §8.5 [ss:proxy:5]. -/
private theorem inverse_shift (h u g : ℝ) (V : Site N → ℝ) :
    meshK h u (withMean Finset.univ g V) = meshK h u (withMean Finset.univ 0 V) +
      ((-(h⁻¹ / N) * g : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) := by
  have h3 : (h ^ 2)⁻¹ * h = h⁻¹ := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · field_simp
  unfold meshK
  rw [torusK_withMean, inverse_card, h3, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 2
  funext x
  simp

/-- The field is recovered from its mean and the centred field, §8.5 [ss:proxy:5]. -/
private theorem inverse_withMean (V : Site N → ℝ) :
    withMean Finset.univ ((∑ x, V x) / N) V = V := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  funext x
  rw [withMean, ite_eq_left (Finset.mem_univ x), inverse_card, centreOn, Finset.card_univ,
    Fintype.card_prod, ZMod.card, Nat.cast_mul, div_div, sub_add_cancel]

/-- The normalized mean of the field is a standard Gaussian, §8.5 [ss:proxy:5]. -/
private theorem inverse_mean {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ V, f ((∑ x, V x) / N) ∂noiseLaw N = ∫⁻ g, f g ∂gaussianReal 0 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have : IsProbabilityMeasure (noiseLaw N) := inverse_prob (Site N)
  have hm : Measurable fun V : Site N → ℝ => f ((∑ x, V x) / N) := hf.comp (by fun_prop)
  rw [noise_split_mean Finset.univ hm]
  have e (V : Site N → ℝ) (g : ℝ) : (∑ x, withMean Finset.univ g V x) / N = g := by
    simp only [withMean, Finset.mem_univ, ite_true, inverse_card, centreOn]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    field_simp
    ring
  simp only [e, lintegral_const, measure_univ, mul_one]

/-- The cells of a mesh are pieces, §8.1 [ss:proxy:1]. -/
private theorem inverse_pieces (M : ℕ) [NeZero M] : IsPieces (meshCell M) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have mem (x : Site M) (p : ℝ × ℝ) (hp : p ∈ meshCell M x) : siteOf M p = x := by
    have key (a : ZMod M) (t : ℝ) (ht : t ∈ Set.Ico ((a.val : ℝ) / M) ((a.val + 1) / M)) :
        ((⌊(M : ℝ) * t⌋ : ℤ) : ZMod M) = a := by
      have h1 : ⌊(M : ℝ) * t⌋ = (a.val : ℤ) := by
        rw [Set.mem_Ico, div_le_iff₀ hM, lt_div_iff₀ hM] at ht
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [ht.1, ht.2]
      rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact Prod.ext (key _ _ hp.1) (key _ _ hp.2)
  refine ⟨fun i => measurableSet_Ico.prod measurableSet_Ico, fun i j hij => ?_, ?_⟩
  · exact Set.disjoint_left.2 fun p hi hj => hij ((mem i p hi).symm.trans (mem j p hj))
  · have sub (a : ZMod M) : Set.Ico ((a.val : ℝ) / M) ((a.val + 1) / M) ⊆ Set.Ico 0 1 :=
      Set.Ico_subset_Ico (by positivity)
        ((div_le_one hM).2 (by exact_mod_cast ZMod.val_lt a))
    refine Set.Subset.antisymm
      (Set.iUnion_subset fun x => Set.prod_mono (sub _) (sub _)) fun p hp => ?_
    have key (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
        t ∈ Set.Ico ((((⌊(M : ℝ) * t⌋₊ : ZMod M)).val : ℝ) / M)
          ((((⌊(M : ℝ) * t⌋₊ : ZMod M)).val + 1) / M) := by
      have h0 : 0 ≤ (M : ℝ) * t := mul_nonneg hM.le ht.1
      have hlt : ⌊(M : ℝ) * t⌋₊ < M := (Nat.floor_lt h0).2 (mul_lt_of_lt_one_right hM ht.2)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Set.mem_Ico, div_le_iff₀ hM, lt_div_iff₀ hM,
        mul_comm t]
      exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
    exact Set.mem_iUnion.2 ⟨((⌊(M : ℝ) * p.1⌋₊ : ZMod M), (⌊(M : ℝ) * p.2⌋₊ : ZMod M)),
      key _ hp.1, key _ hp.2⟩

/-- With the cells as pieces the field is the sample itself, §8.1 [ss:proxy:1]. -/
private theorem inverse_field (g : Site N → ℝ) : meshField (meshCell N) id g = g := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hv (x : Site N) : Real.sqrt (pieceArea (meshCell N) x) = (N : ℝ)⁻¹ := by
    have key (a : ℝ) : (a + 1) / N - a / N = (N : ℝ)⁻¹ := by ring
    rw [pieceArea, meshCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Ico, key, key, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    exact Real.sqrt_mul_self (by positivity)
  funext x
  rw [meshField, show (Finset.univ.filter fun i : Site N => id i = x) = {x} by ext; simp,
    Finset.sum_singleton, hv, mul_inv_cancel_left₀ hN]

/-- The moments of the random constant of (8.5) [disp:proxy:5] on a bounded range of `R`, for the
reference law. The pieces are the cells of the mesh, and the unit square is one tile. -/
private theorem inverse_const {A p R₁ : ℝ} (hA : 1 ≤ A) (hp : 2 ≤ p) (hR₁ : 2 ≤ R₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N → R ≤ R₁ →
      ∫⁻ V, ENNReal.ofReal (|meshP (N * h) V| ^ p) ∂noiseLaw N ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, H⟩ := meshP_moment (A := max A R₁) (le_max_of_le_left hA) hp
  have hp0 : 0 < p := by linarith
  have hR0 : 0 < R₁ := by linarith
  refine ⟨(C * R₁ ^ C) ^ p, by positivity, ?_⟩
  intro R h N _ hM hR
  have hR2 := hM.two_le
  have hNh : 0 ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg N) hM.pos.le
  have hmesh : IsMesh (max A R₁) R h N := ⟨hM.two_le, hM.pos, hM.le_one,
    hM.le_side.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNh),
    hM.side_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩
  have htile : IsTiling (max A R₁) R (meshCell N) fun _ => () := by
    refine ⟨fun i j _ p _ q _ => ?_, fun p => ?_⟩
    · have h1 : squareDist p q ≤ 1 / 2 := max_le (abs_sub_round _) (abs_sub_round _)
      have h2 : R * squareDist p q ≤ R * (1 / 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 := le_max_right A R₁
      linarith
    · refine le_trans ?_ (le_max_of_le_left hA)
      have h1 := Set.ncard_le_card (α := Unit) {t | ∃ i : Site N, () = t ∧
        ∃ q ∈ meshCell N i, R * squareDist p q ≤ 1}
      rw [Nat.card_unique] at h1
      exact_mod_cast h1
  have := inverse_prob (Site N)
  have hlaw : MeshTileLaw (fun _ : Site N => ()) (stdGauss (Site N)) :=
    ⟨fun _ _ => 1, fun _ => measurable_const, fun _ _ _ _ => rfl, fun _ _ => by norm_num,
      fun _ => by rw [lintegral_const, measure_univ, mul_one], by simp⟩
  have key := H R h N hmesh (meshCell N) id (fun _ => ()) _ (inverse_pieces N)
    (fun i => subset_rfl) htile hlaw
  simp only [inverse_field] at key
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top key)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le] at key
  have key2 := ENNReal.rpow_le_rpow key hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at key2
  refine le_trans (le_of_eq ?_) (key2.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine lintegral_congr fun V => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.norm_eq_abs, ofReal_norm]
  · gcongr

end Mean

/-! ### Bounded range of `R` -/

/-- The bounded range of `R` in the proof of (8.11) [disp:proxy:11], for the reference law: `D` is
the whole torus and the count is that of (8.12) [disp:proxy:12]. -/
theorem mesh_inverse_bounded {A R₀ q : ℝ} (hA : 1 ≤ A) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N → R ≤ R₀ → ∀ u : ℝ,
      ∫⁻ V, ENNReal.ofReal (hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ q) ∂noiseLaw N ≤
        ENNReal.ofReal (C * (1 + |u|) ^ q) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨Cs, hCs, hshift⟩ := shift_moment_two.{0} (k := 0) (σ₀ := A) hq hq' le_rfl hA0
  obtain ⟨Cw, hCw, hw⟩ := meshK_weight_le hA
  set R₁ : ℝ := max R₀ 2 with hR₁
  have hR₁2 : 2 ≤ R₁ := le_max_right _ _
  have hR₁0 : 0 < R₁ := by linarith
  set p : ℝ := max 2 (Cw * (2 * q)) with hp
  obtain ⟨Cp, hCp, hP⟩ := inverse_const (p := p) hA (le_max_left _ _) hR₁2
  have hfin : ∫⁻ g, ENNReal.ofReal ((1 + A * |g|) ^ 2) ∂gaussianReal 0 1 < ⊤ := by
    have h1 : MemLp (fun g : ℝ => 1 + A * |g|) 2 (gaussianReal 0 1) :=
      (memLp_const 1).add (((memLp_id_gaussianReal' 2 (by norm_num)).abs).const_mul A)
    exact h1.integrable_sq.lintegral_lt_top
  set M₁ : ℝ := (∫⁻ g, ENNReal.ofReal ((1 + A * |g|) ^ 2) ∂gaussianReal 0 1).toReal with hM₁
  have hM₁0 : 0 ≤ M₁ := ENNReal.toReal_nonneg
  set k : ℝ := Cw ^ (2 * q) * R₁ ^ (Cw * (2 * q)) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨Cs * (A * R₁) * (M₁ + k * Cp), by positivity, ?_⟩
  intro R h N _ H hRR u
  have hRR₁ : R ≤ R₁ := hRR.trans (le_max_left _ _)
  have hR2 := H.two_le
  have hh := H.pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr : 0 < (N : ℝ) * h := mul_pos hN hh
  have hinv : h⁻¹ / N ≤ A := by
    rw [div_le_iff₀ hN, inv_le_iff_one_le_mul₀ hh]
    linarith [H.le_side]
  have hc0 : 0 < h⁻¹ / N := by positivity
  have hu0 : 0 < 1 + |u| := by linarith [abs_nonneg u]
  -- the weight of the centred field
  have hK (V : Site N → ℝ) := meshK_isHermitian h u (withMean Finset.univ 0 V)
  have hU (V : Site N → ℝ) : opWeight (hK V) ^ q ≤ (1 + |u|) ^ q *
      ((1 + A * |(∑ x, V x) / N|) ^ 2 + k * |meshP (N * h) V| ^ p) := by
    set γ := (∑ x, V x) / N
    have hP1 : 1 ≤ meshP (N * h) V := by
      have h1 : 0 ≤ holderSemi (3 / 4) (massField (N * h) V) :=
        (holderNorm_bounds (α := 3 / 4) (by norm_num) (massField (N * h) V) 0 0).2.2.1
      have h2 : 0 ≤ gridSup (massField (N * h) V) := Real.iSup_nonneg fun _ => abs_nonneg _
      have h3 := Real.sqrt_nonneg
        (sobSq (-(1 / 8)) fun x => ((meshZ (N * h) V x : ℝ) : ℂ))
      have h4 := Real.one_le_exp h2
      unfold meshP
      linarith
    set P := meshP (N * h) V
    have e : meshK h u (withMean Finset.univ 0 V) =
        meshK h u V + ((h⁻¹ / N * γ : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) := by
      have h1 := inverse_shift h u γ V
      rw [inverse_withMean] at h1
      rw [h1, add_assoc, ← add_smul, ← Complex.ofReal_add, neg_mul, neg_add_cancel,
        Complex.ofReal_zero, zero_smul, add_zero]
    have h1 := (opWeight_shift_le (meshK_isHermitian h u V) (hK V) e).trans
      (mul_le_mul_of_nonneg_left (hw R h N H u V) (by positivity))
    have hB0 : 0 ≤ meshBd Cw R 0 P := by
      unfold meshBd
      rw [abs_zero, add_zero, mul_one]
      positivity
    have h2 : |h⁻¹ / N * γ| ≤ A * |γ| := by
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
    have h3 : opWeight (hK V) ≤ (1 + |u|) * ((1 + A * |γ|) * meshBd Cw R 0 P) := by
      refine h1.trans ?_
      calc _ ≤ (1 + A * |γ|) * ((1 + |u|) * meshBd Cw R 0 P) := by gcongr
        _ = _ := by ring
    have h4 : meshBd Cw R 0 P ^ (2 * q) ≤ k * |P| ^ p := by
      unfold meshBd
      rw [abs_zero, add_zero, mul_one, Real.mul_rpow hCw.le (by positivity),
        ← Real.rpow_mul (by positivity), Real.mul_rpow (by linarith) (by linarith), hk, mul_assoc,
        abs_of_pos (by linarith)]
      gcongr
      exact le_max_right _ _
    have hγ : 1 ≤ 1 + A * |γ| := le_add_of_nonneg_right (by positivity)
    have h5 : (1 + A * |γ|) ^ q ≤ 1 + A * |γ| := by
      simpa using Real.rpow_le_rpow_of_exponent_le hγ hq'.le
    have h6 : meshBd Cw R 0 P ^ (2 * q) = (meshBd Cw R 0 P ^ q) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hB0, Real.rpow_two]
    refine (Real.rpow_le_rpow (zero_le_one.trans (opWeight_spec _).1) h3 hq.le).trans ?_
    rw [Real.mul_rpow hu0.le (by positivity), Real.mul_rpow (by linarith) hB0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hb0 : 0 ≤ meshBd Cw R 0 P ^ q := by positivity
    rw [h6] at h4
    refine le_trans (mul_le_mul_of_nonneg_right h5 hb0) ?_
    nlinarith [sq_nonneg (1 + A * |γ| - meshBd Cw R 0 P ^ q)]
  -- the average over the mean
  set F : (Site N → ℝ) → ℝ≥0∞ := fun V =>
    ENNReal.ofReal (hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ q) with hF
  have hFm : Measurable F := inverse_meas h u q _ _
  set c : ℝ := -(h⁻¹ / N) with hc
  have hcne : c ≠ 0 := neg_ne_zero.2 hc0.ne'
  set σ : ℝ≥0 := ⟨h⁻¹ / N, hc0.le⟩ with hσ
  have hlaw : gaussianReal (c * 0) (NNReal.mk (c ^ 2) (sq_nonneg _) * 1) =
      gaussianReal 0 (σ ^ 2) := by
    congr 1
    · exact mul_zero c
    · rw [mul_one]
      refine NNReal.eq ?_
      change c ^ 2 = (h⁻¹ / N) ^ 2
      rw [hc, neg_sq]
  have hin (V : Site N → ℝ) : ∫⁻ g, F (withMean Finset.univ g V) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Cs * (A * R₁) * opWeight (hK V) ^ q) := by
    have hpt (g : ℝ) : F (withMean Finset.univ g V) = ENNReal.ofReal ((1 + |c * g|) ^ (0 : ℝ) *
        hsOn (meshK h u (withMean Finset.univ 0 V) +
          ((c * g : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ))⁻¹
            Finset.univ Finset.univ ^ q) := by
      rw [Real.rpow_zero, one_mul, hF, ← inverse_shift]
    simp only [hpt]
    rw [← (measurableEmbedding_mulLeft₀ hcne).lintegral_map (fun t => ENNReal.ofReal
        ((1 + |t|) ^ (0 : ℝ) * hsOn (meshK h u (withMean Finset.univ 0 V) +
          (t : ℂ) • (1 : Matrix (Site N) (Site N) ℂ))⁻¹ Finset.univ Finset.univ ^ q)),
      gaussianReal_map_const_mul, hlaw]
    have hW := opWeight_spec (hK V)
    refine (hshift (hK V) Finset.univ _ hW.1 (traceGrowth_univ (hK V) hW.2.1) σ hc0
      hinv).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (σ : ℝ)⁻¹ = N * h := by
      change (h⁻¹ / N)⁻¹ = N * h
      rw [inv_div, div_inv_eq_mul]
    have h1 : (N : ℝ) * h ≤ A * R₁ := H.side_le.trans (mul_le_mul_of_nonneg_left hRR₁ hA0.le)
    have h2 : 0 ≤ opWeight (hK V) := zero_le_one.trans hW.1
    rw [e]
    gcongr
  change ∫⁻ V, F V ∂noiseLaw N ≤ _
  rw [noise_split_mean Finset.univ hFm]
  set a : ℝ := Cs * (A * R₁) * (1 + |u|) ^ q with ha
  have ha0 : 0 ≤ a := by positivity
  calc ∫⁻ V, ∫⁻ g, F (withMean Finset.univ g V) ∂gaussianReal 0 1 ∂noiseLaw N
      ≤ ∫⁻ V, ENNReal.ofReal a * (ENNReal.ofReal ((1 + A * |(∑ x, V x) / N|) ^ 2) +
          ENNReal.ofReal k * ENNReal.ofReal (|meshP (N * h) V| ^ p)) ∂noiseLaw N := by
        refine lintegral_mono fun V => (hin V).trans ?_
        rw [← ENNReal.ofReal_mul hk0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul ha0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ha, mul_assoc _ ((1 + |u|) ^ q)]
        exact mul_le_mul_of_nonneg_left (hU V) (by positivity)
    _ = ENNReal.ofReal a * (∫⁻ g, ENNReal.ofReal ((1 + A * |g|) ^ 2) ∂gaussianReal 0 1 +
          ENNReal.ofReal k * ∫⁻ V, ENNReal.ofReal (|meshP (N * h) V| ^ p) ∂noiseLaw N) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          inverse_mean (f := fun g => ENNReal.ofReal ((1 + A * |g|) ^ 2)) (by fun_prop)]
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal M₁ + ENNReal.ofReal k * ENNReal.ofReal Cp) := by
        gcongr
        · rw [hM₁, ENNReal.ofReal_toReal hfin.ne]
        · exact hP R h N H hRR₁
    _ = ENNReal.ofReal (Cs * (A * R₁) * (M₁ + k * Cp) * (1 + |u|) ^ q) := by
        rw [← ENNReal.ofReal_mul hk0.le, ← ENNReal.ofReal_add hM₁0 (by positivity),
          ← ENNReal.ofReal_mul ha0, ha]
        congr 1
        ring

/-! ### One pair of blocks -/

/-- The moment of one pair of blocks under a tile law, proof of (8.11) [disp:proxy:11]. The lower
bound on `R` makes the ball of radius `50 L₀` embedded. -/
theorem mesh_block_moment {A q : ℝ} (hA : 1 ≤ A) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N → 202 * A ≤ R →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν → ∀ (u : ℝ) (x y : Site N),
        ∫⁻ g, ENNReal.ofReal (hsOn (meshK h u (meshField S c g))⁻¹
            (tball x (10 * formLen h)) (tball y (10 * formLen h)) ^ q) ∂ν ≤
          ENNReal.ofReal (C * (1 + |u|) ^ q) := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨C₁, hC₁, H₁⟩ := inner_moment_one hq hq'
  obtain ⟨C₂, hC₂, H₂⟩ := inner_moment_two hq hq'
  set m : ℕ := ⌈101 * A⌉₊ with hm
  set K : ℕ := ⌈2 * (A * (2 * m + 1) ^ 2)⌉₊ with hK
  refine ⟨3 ^ K * max C₁ C₂, by positivity, ?_⟩
  intro R h N _ H hR ι θ _ _ S c tile ν hS hc hT hν u x y
  have hh := H.pos
  have h1 := H.le_one
  have hR0 : 0 < R := by linarith [H.two_le]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set L := formLen h with hL
  have hL1 : (L : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hhL : h * L < 1 + h := by
    have := mul_lt_mul_of_pos_left hL1 hh
    rwa [mul_add, mul_one_div_cancel hh.ne', mul_one] at this
  have hNh : 202 ≤ (N : ℝ) * h := by
    have := hR.trans H.le_side
    rw [mul_comm] at this
    exact le_of_mul_le_mul_left this hA0
  have hN1 : 100 * L + 2 ≤ N := by
    have h2 : h * (100 * L + 2) < h * N := by nlinarith
    have h3 : ((100 * L + 2 : ℕ) : ℝ) < N := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hh.le
    exact_mod_cast h3.le
  have hρ : R * ((50 * L : ℕ) + 1) ≤ m * N := by
    have h2 : 101 * A ≤ m := Nat.le_ceil _
    have h3 : h * (50 * L + 1) ≤ 101 := by nlinarith
    push_cast
    calc R * (50 * (L : ℝ) + 1) ≤ A * (N * h) * (50 * L + 1) :=
          mul_le_mul_of_nonneg_right H.le_side (by positivity)
      _ = A * N * (h * (50 * L + 1)) := by ring
      _ ≤ A * N * 101 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 101 * A * N := by ring
      _ ≤ m * N := mul_le_mul_of_nonneg_right h2 hN.le
  -- the tiles near the two centres
  let U : Site N → Set θ := fun z =>
    {t | ∃ i, tile i = t ∧ (S i).Nonempty ∧ c i ∈ tball z (50 * L)}
  set T : Finset θ := (Set.toFinite (U x)).toFinset ∪ (Set.toFinite (U y)).toFinset with hTdef
  have hTK : T.card ≤ K := by
    have h2 (z : Site N) : ((Set.toFinite (U z)).toFinset.card : ℝ) ≤ A * (2 * m + 1) ^ 2 := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite (U z))]
      exact inverse_tiles hR0 hc hT z hρ
    have h3 : (T.card : ℝ) ≤ 2 * (A * (2 * m + 1) ^ 2) := by
      refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
      push_cast
      linarith [h2 x, h2 y]
    exact Nat.cast_le.1 (h3.trans (Nat.le_ceil _))
  have hmem (z : Site N) (r : ℕ) (hr : r ≤ 50 * L) (hz : U z ⊆ T) (i : ι) (hi : c i ∈ tball z r)
      (hne : (S i).Nonempty) : tile i ∈ T := by
    refine hz ⟨i, rfl, hne, ?_⟩
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hr
  have hx : U x ⊆ T := fun t ht =>
    Finset.mem_coe.2 (Finset.mem_union_left _ ((Set.toFinite _).mem_toFinset.2 ht))
  have hy : U y ⊆ T := fun t ht =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.toFinite _).mem_toFinset.2 ht))
  have hF := inverse_meas (N := N) h u q (tball x (10 * L)) (tball y (10 * L))
  have hu0 : 0 ≤ (1 + |u|) ^ q := Real.rpow_nonneg (by linarith [abs_nonneg u]) _
  have fin : ∫⁻ g, ENNReal.ofReal (hsOn (meshK h u (meshField S c g))⁻¹
        (tball x (10 * L)) (tball y (10 * L)) ^ q) ∂ν ≤
      3 ^ T.card * ENNReal.ofReal (max C₁ C₂ * (1 + |u|) ^ q) := by
    by_cases hxy : torusDist y x ≤ 32 * L
    · refine inverse_replace hS hc hν hh u (tball x (50 * L)) T
        (hmem x _ le_rfl hx) hF fun V hV => ?_
      exact (H₁ h u N hh h1 hN1 x y hxy V hV).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0))
    · refine inverse_replace hS hc hν hh u (tball x (14 * L) ∪ tball y (14 * L)) T
        (fun i hi hne => ?_) hF fun V hV => ?_
      · exact (Finset.mem_union.1 hi).elim (fun hi => hmem x _ (by omega) hx i hi hne)
          fun hi => hmem y _ (by omega) hy i hi hne
      · exact (H₂ h u N hh h1 (by omega) x y (not_le.1 hxy) V hV).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0))
  refine fin.trans ?_
  calc _ ≤ (3 : ℝ≥0∞) ^ K * ENNReal.ofReal (max C₁ C₂ * (1 + |u|) ^ q) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hTK) le_rfl zero_le zero_le
    _ = ENNReal.ofReal (3 ^ K * max C₁ C₂ * (1 + |u|) ^ q) := by
        rw [mul_assoc, inverse_pow]

/-! ### The whole matrix -/

/-- A cover of the torus by balls of radius `l` with at most `N / l + 1` centres in each
coordinate, §8.5 [ss:proxy:5]. -/
private theorem inverse_cover (N : ℕ) [NeZero N] {l : ℕ} (hl : 0 < l) :
    ∃ Z : Finset (ZMod N), Z.card ≤ N / l + 1 ∧ ∀ a, ∃ z ∈ Z, cyclicDist a z ≤ l := by
  refine ⟨(Finset.range (N / l + 1)).image fun k : ℕ => ((l * k : ℕ) : ZMod N),
    Finset.card_image_le.trans (Finset.card_range _).le, fun a => ?_⟩
  refine ⟨((l * (a.val / l) : ℕ) : ZMod N), Finset.mem_image.2 ⟨a.val / l, Finset.mem_range.2
    (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt a).le)), rfl⟩, ?_⟩
  refine min_le_of_left_le ?_
  have h1 : a - ((l * (a.val / l) : ℕ) : ZMod N) = ((a.val % l : ℕ) : ZMod N) := by
    have h2 : ((l * (a.val / l) + a.val % l : ℕ) : ZMod N) = a := by
      rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    nth_rewrite 1 [← h2]
    rw [Nat.cast_add, add_sub_cancel_left]
  rw [h1, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (Nat.mod_lt _ hl).le

/-- Subadditivity over the pairs of a cover, §8.5 [ss:proxy:5]. -/
private theorem inverse_sum {n : Type*} [Fintype n] (G : Matrix n n ℂ)
    {Z : Finset n} {B : n → Finset n} (hB : ∀ a, ∃ z ∈ Z, a ∈ B z) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1) :
    hsOn G Finset.univ Finset.univ ^ q ≤ ∑ z ∈ Z, ∑ w ∈ Z, hsOn G (B z) (B w) ^ q := by
  classical
  have hsum {f : n → ℝ} (hf : ∀ a, 0 ≤ f a) : ∑ a, f a ≤ ∑ z ∈ Z, ∑ a ∈ B z, f a := by
    have e (z : n) : ∑ a ∈ B z, f a = ∑ a, if a ∈ B z then f a else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    obtain ⟨z, hz, ha⟩ := hB a
    refine (ite_eq_left ha).symm.trans_le
      (Finset.single_le_sum (f := fun z => if a ∈ B z then f a else 0) (fun z _ => ?_) hz)
    split_ifs
    exacts [hf a, le_rfl]
  have h1 : ∑ a, ∑ b, ‖G a b‖ ^ 2 ≤
      ∑ i ∈ Z ×ˢ Z, ∑ a ∈ B i.1, ∑ b ∈ B i.2, ‖G a b‖ ^ 2 := by
    rw [Finset.sum_product]
    refine (hsum fun a => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
      (Finset.sum_le_sum fun z _ => ?_)
    refine (Finset.sum_le_sum fun a _ => hsum fun b => sq_nonneg ‖G a b‖).trans_eq ?_
    exact Finset.sum_comm
  have h0 (i : n × n) : 0 ≤ ∑ a ∈ B i.1, ∑ b ∈ B i.2, ‖G a b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ q = x ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [← Finset.sum_product' Z Z fun z w => hsOn G (B z) (B w) ^ q]
  unfold hsOn
  rw [e (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [fun i : n × n => e (h0 i)]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    h1 (by positivity)).trans
      (Real.rpow_sum_le_sum_rpow _ (fun i _ => h0 i) (by positivity) (by linarith))

/-- (8.11) [disp:proxy:11], for every mesh and every real `u`, with the power `q` of `1 + |u|`. -/
theorem mesh_inverse_moment {A q : ℝ} (hA : 1 ≤ A) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν → ∀ u : ℝ,
        ∫⁻ g, ENNReal.ofReal (hsOn (meshK h u (meshField S c g))⁻¹
            Finset.univ Finset.univ ^ q) ∂ν ≤ ENNReal.ofReal (C * R ^ 4 * (1 + |u|) ^ q) := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨C₁, hC₁, H₁⟩ := mesh_block_moment hA hq hq'
  obtain ⟨C₂, hC₂, H₂⟩ := mesh_inverse_bounded (R₀ := 202 * A) hA hq hq'
  set K : ℕ := ⌈A * (202 * A + 1) ^ 2⌉₊ with hK
  refine ⟨A ^ 4 * C₁ + 3 ^ K * C₂, by positivity, ?_⟩
  intro R h N _ H ι θ _ _ S c tile ν hS hc hT hν u
  have hh := H.pos
  have hR2 := H.two_le
  have hR0 : 0 < R := by linarith
  have hu0 : 0 ≤ (1 + |u|) ^ q := Real.rpow_nonneg (by linarith [abs_nonneg u]) _
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ (by linarith)
  rcases le_or_gt (202 * A) R with hR | hR
  · -- the pairs of a cover
    set L := formLen h with hL
    have hL0 : 0 < L := Nat.ceil_pos.2 (by positivity)
    obtain ⟨Z, hZ, hcov⟩ := inverse_cover N (l := 10 * L) (by omega)
    have hZR : (Z.card : ℝ) ≤ A * R := by
      have h1 : 1 ≤ h * L := by
        have := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / h)) hh.le
        rwa [mul_one_div_cancel hh.ne'] at this
      have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
      have h2 : ((N / (10 * L) : ℕ) : ℝ) ≤ A * R / 10 := by
        refine Nat.cast_div_le.trans ?_
        push_cast
        rw [div_le_iff₀ (by positivity)]
        calc (N : ℝ) ≤ N * (h * L) := le_mul_of_one_le_right (Nat.cast_nonneg N) h1
          _ = N * h * L := by ring
          _ ≤ A * R * L := mul_le_mul_of_nonneg_right H.side_le hL0'.le
          _ = A * R / 10 * (10 * L) := by ring
      have h3 : (Z.card : ℝ) ≤ ((N / (10 * L) : ℕ) : ℝ) + 1 := by exact_mod_cast hZ
      nlinarith
    have hball (a : Site N) : ∃ z ∈ Z ×ˢ Z, a ∈ tball z (10 * L) := by
      obtain ⟨z, hz, hz'⟩ := hcov a.1
      obtain ⟨w, hw, hw'⟩ := hcov a.2
      refine ⟨(z, w), Finset.mem_product.2 ⟨hz, hw⟩, ?_⟩
      simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and]
      exact max_le hz' hw'
    have hm := (meshField_measurePreserving hS hc).measurable
    have h0 (V : Site N → ℝ) (z w : Site N) :
        0 ≤ hsOn (meshK h u V)⁻¹ (tball z (10 * L)) (tball w (10 * L)) ^ q :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    calc _ ≤ ∫⁻ g, ∑ z ∈ Z ×ˢ Z, ∑ w ∈ Z ×ˢ Z, ENNReal.ofReal
            (hsOn (meshK h u (meshField S c g))⁻¹ (tball z (10 * L)) (tball w (10 * L)) ^ q)
              ∂ν := by
          refine lintegral_mono fun g => ?_
          refine (ENNReal.ofReal_le_ofReal (inverse_sum _ hball hq hq')).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_sum_of_nonneg fun z _ => Finset.sum_nonneg fun w _ => h0 _ z w]
          exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_sum_of_nonneg fun w _ => h0 _ z w
      _ = ∑ z ∈ Z ×ˢ Z, ∑ w ∈ Z ×ˢ Z, ∫⁻ g, ENNReal.ofReal
            (hsOn (meshK h u (meshField S c g))⁻¹ (tball z (10 * L)) (tball w (10 * L)) ^ q)
              ∂ν := by
          have hF (z w : Site N) : Measurable fun g => ENNReal.ofReal (hsOn
              (meshK h u (meshField S c g))⁻¹ (tball z (10 * L)) (tball w (10 * L)) ^ q) :=
            (inverse_meas (N := N) h u q (tball z (10 * L)) (tball w (10 * L))).comp hm
          rw [lintegral_finsetSum _ fun z _ => Finset.measurable_fun_sum _ fun w _ => hF z w]
          exact Finset.sum_congr rfl fun z _ => lintegral_finsetSum _ fun w _ => hF z w
      _ ≤ ∑ _z ∈ Z ×ˢ Z, ∑ _w ∈ Z ×ˢ Z, ENNReal.ofReal (C₁ * (1 + |u|) ^ q) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ =>
            H₁ R h N H hR S c tile ν hS hc hT hν u z w
      _ = ENNReal.ofReal ((Z.card : ℝ) ^ 4 * (C₁ * (1 + |u|) ^ q)) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_product, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_mul (p := (Z.card : ℝ) ^ 4) (by positivity),
            ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
          push_cast
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ (A * R) ^ 4 * (C₁ * (1 + |u|) ^ q) := by gcongr
            _ = A ^ 4 * C₁ * R ^ 4 * (1 + |u|) ^ q := by ring
            _ ≤ _ := by
                gcongr
                exact le_add_of_nonneg_right (by positivity)
  · -- all tiles are replaced
    set U : Set θ := {t | ∃ i, tile i = t ∧ (S i).Nonempty} with hU
    set T : Finset θ := (Set.toFinite U).toFinset with hTdef
    have hTK : T.card ≤ K := by
      have h1 := tiling_card_le hR2 hT
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h1
      have h2 : (T.card : ℝ) ≤ A * (202 * A + 1) ^ 2 := by
        refine h1.trans ?_
        gcongr
      exact_mod_cast h2.trans (Nat.le_ceil _)
    have key := inverse_replace hS hc hν hh u Finset.univ T
      (fun i _ hne => (Set.toFinite _).mem_toFinset.2 ⟨i, rfl, hne⟩)
      (inverse_meas (N := N) h u q Finset.univ Finset.univ)
      (b := ENNReal.ofReal (C₂ * (1 + |u|) ^ q)) fun V _ => by
        simpa only [Finset.mem_univ, ite_true] using H₂ R h N H hR.le u
    refine key.trans ?_
    calc _ ≤ (3 : ℝ≥0∞) ^ K * ENNReal.ofReal (C₂ * (1 + |u|) ^ q) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hTK) le_rfl zero_le zero_le
      _ = ENNReal.ofReal (3 ^ K * (C₂ * (1 + |u|) ^ q)) := inverse_pow K _
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ = 3 ^ K * C₂ * 1 * (1 + |u|) ^ q := by ring
            _ ≤ _ := by
                gcongr
                exact le_add_of_nonneg_left (by positivity)

end AndersonEdge
