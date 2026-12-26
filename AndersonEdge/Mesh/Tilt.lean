module

public import AndersonEdge.Form.Gauss
public import AndersonEdge.Mesh.Cells

/-!
# Moments under a law of independent tiles

The laws `ν` of §8.1 [ss:proxy:1], the change to the reference law on a few tiles of
§8.5 [ss:proxy:5], and the moments of linear and centred quadratic Gaussian polynomials of
§8.3 [ss:proxy:3].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The laws `ν` of §8.1 [ss:proxy:1]: independent tiles, each of density at most `3` relative to
the Gaussian reference law. -/
def MeshTileLaw {ι θ : Type*} [Fintype ι] [Fintype θ] (tile : ι → θ) (ν : Measure (ι → ℝ)) : Prop :=
  ∃ f : θ → (ι → ℝ) → ℝ≥0∞, (∀ t, Measurable (f t)) ∧
    (∀ t g g', (∀ i, tile i = t → g i = g' i) → f t g = f t g') ∧ (∀ t g, f t g ≤ 3) ∧
    (∀ t, ∫⁻ g, f t g ∂stdGauss ι = 1) ∧ ν = (stdGauss ι).withDensity fun g => ∏ t, f t g

variable {ι θ : Type*} [Fintype ι] [Fintype θ]

/-! ### Independence of the pieces under the reference law -/

/-- The reference law of §8.1 [ss:proxy:1] is a probability measure. -/
private theorem tilt_ref_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Taking the coordinates in `P` from a second independent sample preserves the reference law,
§8.5 [ss:proxy:5]. -/
private theorem tilt_mix (P : ι → Prop) [DecidablePred P] :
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

/-- Integrating first over the coordinates in `P`, §8.5 [ss:proxy:5]. -/
private theorem tilt_lintegral_mix (P : ι → Prop) [DecidablePred P] {F : (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ g, F g ∂stdGauss ι =
      ∫⁻ g, ∫⁻ g', F (fun i => if P i then g' i else g i) ∂stdGauss ι ∂stdGauss ι := by
  have := tilt_ref_prob (ι := ι)
  rw [← (tilt_mix P).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp (tilt_mix P).measurable).aemeasurable

/-- Functions of disjoint sets of pieces are independent under the reference law,
§8.1 [ss:proxy:1]. -/
private theorem tilt_lintegral_mul (P : ι → Prop) {F G : (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G)
    (hFP : ∀ g g', (∀ i, P i → g i = g' i) → F g = F g')
    (hGP : ∀ g g', (∀ i, ¬ P i → g i = g' i) → G g = G g') :
    ∫⁻ g, F g * G g ∂stdGauss ι =
      (∫⁻ g, F g ∂stdGauss ι) * ∫⁻ g, G g ∂stdGauss ι := by
  classical
  rw [tilt_lintegral_mix P (F := fun g => F g * G g) (hF.mul hG)]
  have h1 (g g' : ι → ℝ) : F (fun i => if P i then g' i else g i) = F g' :=
    hFP _ _ fun i hi => ite_eq_left hi
  have h2 (g g' : ι → ℝ) : G (fun i => if P i then g' i else g i) = G g :=
    hGP _ _ fun i hi => ite_eq_right hi
  simp only [h1, h2, lintegral_mul_const _ hF]
  rw [lintegral_const_mul _ hG]

omit [Fintype θ] in
/-- The product of the tile densities over any set of tiles has integral one, §8.1 [ss:proxy:1]. -/
private theorem tilt_prod_one {tile : ι → θ} {f : θ → (ι → ℝ) → ℝ≥0∞} (hm : ∀ t, Measurable (f t))
    (hdep : ∀ t g g', (∀ i, tile i = t → g i = g' i) → f t g = f t g')
    (h1 : ∀ t, ∫⁻ g, f t g ∂stdGauss ι = 1) (s : Finset θ) :
    ∫⁻ g, ∏ t ∈ s, f t g ∂stdGauss ι = 1 := by
  classical
  have := tilt_ref_prob (ι := ι)
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    simp only [Finset.prod_insert ht]
    rw [tilt_lintegral_mul (fun i => tile i = t) (hm t)
      (Finset.measurable_fun_prod s fun u _ => hm u) (hdep t), h1, ih, one_mul]
    intro g g' h
    refine Finset.prod_congr rfl fun u hu => hdep u g g' fun i hi => h i fun h' => ?_
    exact ht (h' ▸ hi.symm ▸ hu)

/-- A tile law is a probability measure and has a density relative to the reference law. -/
theorem meshTileLaw_prob {tile : ι → θ} {ν : Measure (ι → ℝ)} (hν : MeshTileLaw tile ν) :
    IsProbabilityMeasure ν ∧ ν ≪ stdGauss ι := by
  obtain ⟨f, hm, hdep, -, h1, rfl⟩ := hν
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact tilt_prod_one hm hdep h1 Finset.univ

omit [Fintype ι] [Fintype θ] in
/-- The number of tiles is `O(R²)`, §8.3 [ss:proxy:3]. Tiles all of whose pieces are empty are not
counted. -/
theorem tiling_card_le {A R : ℝ} (hR : 2 ≤ R) {S : ι → Set (ℝ × ℝ)} {tile : ι → θ}
    (hT : IsTiling A R S tile) :
    (({t | ∃ i, tile i = t ∧ (S i).Nonempty} : Set θ).ncard : ℝ) ≤ A * (R + 1) ^ 2 := by
  classical
  have hA : 0 ≤ A := le_trans (Nat.cast_nonneg _) (hT.count (0, 0))
  set U : Set θ := {t | ∃ i, tile i = t ∧ (S i).Nonempty} with hUdef
  rcases U.finite_or_infinite with hU | hU
  swap
  · rw [hU.ncard, Nat.cast_zero]
    positivity
  set n := ⌈R / 2⌉₊ with hndef
  have hn0 : 0 < n := Nat.ceil_pos.2 (by linarith)
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR : R ≤ 2 * n := by
    have := Nat.le_ceil (R / 2)
    rw [← hndef] at this
    linarith
  have hn1 : (n : ℝ) ≤ R + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ R / 2 by linarith)
    rw [← hndef] at this
    linarith
  -- the centres of the covering balls
  let ctr : ℕ × ℕ → ℝ × ℝ := fun a => ((2 * a.1 + 1) / (2 * n), (2 * a.2 + 1) / (2 * n))
  let B : ℕ × ℕ → Set θ := fun a =>
    {t | ∃ i, tile i = t ∧ ∃ q ∈ S i, R * squareDist (ctr a) q ≤ 1}
  have hBf (a : ℕ × ℕ) : (B a).Finite :=
    hU.subset fun t ⟨i, hi, q, hq, _⟩ => ⟨i, hi, q, hq⟩
  have hnear (x : ℝ) : ∃ a : ℕ, a < n ∧
      |(2 * (a : ℝ) + 1) / (2 * n) - x - round ((2 * (a : ℝ) + 1) / (2 * n) - x)| ≤
        1 / (2 * n) := by
    have h0 : 0 ≤ (n : ℝ) * Int.fract x := mul_nonneg hn0'.le (Int.fract_nonneg x)
    refine ⟨⌊(n : ℝ) * Int.fract x⌋₊,
      (Nat.floor_lt h0).2 (mul_lt_of_lt_one_right hn0' (Int.fract_lt_one x)), ?_⟩
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * Int.fract x)
    set a := ⌊(n : ℝ) * Int.fract x⌋₊
    refine (round_le _ (-⌊x⌋)).trans ?_
    have h3 : (2 * (a : ℝ) + 1) / (2 * n) - x - ((-⌊x⌋ : ℤ) : ℝ) =
        (2 * (a : ℝ) + 1 - 2 * (n * Int.fract x)) / (2 * n) := by
      rw [Int.fract]
      push_cast
      field_simp
      ring
    rw [h3, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have hcov : hU.toFinset ⊆
      (Finset.range n ×ˢ Finset.range n).biUnion fun a => (hBf a).toFinset := by
    intro t ht
    obtain ⟨i, hi, q, hq⟩ := hU.mem_toFinset.1 ht
    obtain ⟨a, ha, h1⟩ := hnear q.1
    obtain ⟨b, hb, h2⟩ := hnear q.2
    refine Finset.mem_biUnion.2 ⟨(a, b),
      Finset.mem_product.2 ⟨Finset.mem_range.2 ha, Finset.mem_range.2 hb⟩,
      (hBf _).mem_toFinset.2 ⟨i, hi, q, hq, ?_⟩⟩
    have h : squareDist (ctr (a, b)) q ≤ 1 / (2 * n) := max_le h1 h2
    refine (mul_le_mul_of_nonneg_left h (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact hnR
  have hcard := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hB (a : ℕ × ℕ) : ((hBf a).toFinset.card : ℝ) ≤ A := by
    rw [← Set.ncard_eq_toFinset_card _ (hBf a)]
    exact hT.count _
  rw [Set.ncard_eq_toFinset_card _ hU]
  calc (hU.toFinset.card : ℝ)
      ≤ ∑ a ∈ Finset.range n ×ˢ Finset.range n, ((hBf a).toFinset.card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ a ∈ Finset.range n ×ˢ Finset.range n, A := Finset.sum_le_sum fun a _ => hB a
    _ = A * (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ A * (R + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0'.le hn1 2) hA

/-- Replacing the laws on the tiles of `T` by the reference law costs `3^|T|` for a nonnegative
function, §8.5 [ss:proxy:5]. If `F` depends on these tiles only, it is the density bound for the
marginal. -/
theorem meshTileLaw_replace [DecidableEq θ] {tile : ι → θ} {ν : Measure (ι → ℝ)}
    (hν : MeshTileLaw tile ν) (T : Finset θ) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂ν ≤
      3 ^ T.card * ∫⁻ g, ∫⁻ g', F (fun i => if tile i ∈ T then g' i else g i) ∂stdGauss ι ∂ν := by
  have := tilt_ref_prob (ι := ι)
  obtain ⟨f, hm, hdep, h3, h1, rfl⟩ := hν
  set a : (ι → ℝ) → ℝ≥0∞ := fun g => ∏ t ∈ T, f t g with ha
  set b : (ι → ℝ) → ℝ≥0∞ := fun g => ∏ t ∈ Tᶜ, f t g with hb
  have hab : (fun g => ∏ t, f t g) = fun g => a g * b g :=
    funext fun g => (Finset.prod_mul_prod_compl T fun t => f t g).symm
  set G : (ι → ℝ) → ℝ≥0∞ := fun g =>
    ∫⁻ g', F (fun i => if tile i ∈ T then g' i else g i) ∂stdGauss ι with hG
  have ham : Measurable a := Finset.measurable_fun_prod T fun t _ => hm t
  have hbm : Measurable b := Finset.measurable_fun_prod Tᶜ fun t _ => hm t
  have hmix := (tilt_mix fun i => tile i ∈ T).measurable
  have hGm : Measurable G := (hF.comp hmix).lintegral_prod_right'
  have haT (g g' : ι → ℝ) (h : ∀ i, tile i ∈ T → g i = g' i) : a g = a g' :=
    Finset.prod_congr rfl fun t ht => hdep t g g' fun i hi => h i (hi ▸ ht)
  have hbT (g g' : ι → ℝ) (h : ∀ i, tile i ∉ T → g i = g' i) : b g = b g' :=
    Finset.prod_congr rfl fun t ht => hdep t g g' fun i hi => h i (hi ▸ Finset.mem_compl.1 ht)
  have hGT (g g' : ι → ℝ) (h : ∀ i, tile i ∉ T → g i = g' i) : G g = G g' := by
    refine lintegral_congr fun x => congrArg F (funext fun i => ?_)
    split_ifs with hi
    · rfl
    · exact h i hi
  have hDm : Measurable fun g => a g * b g := ham.mul hbm
  rw [hab, lintegral_withDensity_eq_lintegral_mul _ hDm hF,
    lintegral_withDensity_eq_lintegral_mul _ hDm hGm]
  simp only [Pi.mul_apply]
  have s1 : ∫⁻ g, a g * b g * F g ∂stdGauss ι ≤
      3 ^ T.card * ∫⁻ g, b g * F g ∂stdGauss ι := by
    rw [← lintegral_const_mul (f := fun g => b g * F g) _ (hbm.mul hF)]
    refine lintegral_mono fun g => ?_
    rw [mul_assoc]
    exact mul_le_mul (Finset.prod_le_pow_card T (fun t => f t g) 3 fun t _ => h3 t g) le_rfl
      zero_le zero_le
  have s2 : ∫⁻ g, b g * F g ∂stdGauss ι = ∫⁻ g, b g * G g ∂stdGauss ι := by
    rw [tilt_lintegral_mix (fun i => tile i ∈ T) (F := fun g => b g * F g) (hbm.mul hF)]
    refine lintegral_congr fun g => ?_
    have h (g' : ι → ℝ) : b (fun i => if tile i ∈ T then g' i else g i) = b g :=
      hbT _ _ fun i hi => ite_eq_right hi
    simp only [h]
    exact lintegral_const_mul _ (hF.comp (hmix.comp measurable_prodMk_left))
  have s3 : ∫⁻ g, a g * b g * G g ∂stdGauss ι = ∫⁻ g, b g * G g ∂stdGauss ι := by
    simp only [mul_assoc]
    rw [tilt_lintegral_mul (fun i => tile i ∈ T) (G := fun g => b g * G g) ham (hbm.mul hGm) haT
        fun g g' h => by rw [hbT g g' h, hGT g g' h],
      tilt_prod_one hm hdep h1 T, one_mul]
  rw [s3, ← s2]
  exact s1

/-! ### Moments -/

/-- The density bound for the norm of a function of the tiles in `T`, §8.3 [ss:proxy:3]. -/
private theorem tilt_norm_le {tile : ι → θ} {ν : Measure (ι → ℝ)}
    (hν : MeshTileLaw tile ν) (T : Finset θ) {X : (ι → ℝ) → ℝ} (hX : Measurable X)
    (hdep : ∀ g g', (∀ i, tile i ∈ T → g i = g' i) → X g = X g') {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) ν ≤ 3 ^ T.card * eLpNorm X (ENNReal.ofReal p) (stdGauss ι) := by
  classical
  have hp0 : 0 < p := by linarith
  have := tilt_ref_prob (ι := ι)
  have := (meshTileLaw_prob hν).1
  have h := meshTileLaw_replace hν T (F := fun g => ‖X g‖ₑ ^ p) (by fun_prop)
  have hin (g g' : ι → ℝ) : X (fun i => if tile i ∈ T then g' i else g i) = X g' :=
    hdep _ _ fun i hi => ite_eq_left hi
  simp only [hin, lintegral_const, measure_univ, mul_one] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine mul_le_mul ?_ le_rfl zero_le zero_le
  refine (ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (show 1 / p ≤ 1 by rw [div_le_one hp0]; exact hp)).trans_eq (ENNReal.rpow_one _)

/-- A linear polynomial under a tile law: the standard deviations of the tiles add. It gives the
bound at one point before (8.5) [disp:proxy:5], uniform in `R`. -/
theorem meshTileLaw_linear_sum [DecidableEq θ] {tile : ι → θ} {ν : Measure (ι → ℝ)}
    (hν : MeshTileLaw tile ν) (a : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => ∑ i, a i * g i) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (6 * Real.sqrt p * ∑ t, Real.sqrt (∑ i with tile i = t, a i ^ 2)) := by
  have hfib : (fun g : ι → ℝ => ∑ i, a i * g i) =
      ∑ t, fun g : ι → ℝ => ∑ i, (if tile i = t then a i else 0) * g i := by
    funext g
    rw [Finset.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have key (t : θ) : eLpNorm (fun g => ∑ i, (if tile i = t then a i else 0) * g i)
      (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (6 * Real.sqrt p * Real.sqrt (∑ i with tile i = t, a i ^ 2)) := by
    refine (tilt_norm_le hν {t} (X := fun g => ∑ i, (if tile i = t then a i else 0) * g i)
      (by fun_prop) (fun g g' h => ?_) hp).trans ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : tile i = t
      · rw [h i (Finset.mem_singleton.2 hi)]
      · simp [hi]
    · rw [Finset.card_singleton, pow_one]
      refine (mul_le_mul le_rfl (gaussLinear_eLpNorm_le _ hp) zero_le zero_le).trans ?_
      have h : ∑ i, (if tile i = t then a i else 0) ^ 2 = ∑ i with tile i = t, a i ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [h, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact le_of_eq (congrArg _ (by ring))
  rw [hfib]
  refine (eLpNorm_sum_le hp1).trans ((Finset.sum_le_sum fun t _ => key t).trans_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity, ← Finset.mul_sum]

/-- A linear polynomial that uses the tiles of `T`: with `|T| = O(R²)` the factor is `C √p R`,
§8.3 [ss:proxy:3]. -/
theorem meshTileLaw_linear {tile : ι → θ} {ν : Measure (ι → ℝ)} (hν : MeshTileLaw tile ν)
    (T : Finset θ) {a : ι → ℝ} (ha : ∀ i, a i ≠ 0 → tile i ∈ T) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => ∑ i, a i * g i) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (6 * Real.sqrt p * Real.sqrt T.card * Real.sqrt (∑ i, a i ^ 2)) := by
  classical
  refine (meshTileLaw_linear_sum hν a hp).trans (ENNReal.ofReal_le_ofReal ?_)
  set s : θ → ℝ := fun t => ∑ i with tile i = t, a i ^ 2 with hs
  have h0 (t : θ) : 0 ≤ s t := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hT : ∑ t, Real.sqrt (s t) = ∑ t ∈ T, Real.sqrt (s t) := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun t _ ht => ?_).symm
    have : s t = 0 := Finset.sum_eq_zero fun i hi => by
      have : a i = 0 := by_contra fun h => ht ((Finset.mem_filter.1 hi).2 ▸ ha i h)
      simp [this]
    rw [this, Real.sqrt_zero]
  have hsum : ∑ t ∈ T, s t ≤ ∑ i, a i ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg h0).trans_eq
      (Finset.sum_fiberwise Finset.univ tile fun i => a i ^ 2)
  have hCS := Real.sum_sqrt_mul_sqrt_le T (f := fun _ => 1) (g := s) (fun _ => zero_le_one) h0
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [hT, mul_assoc (6 * Real.sqrt p)]
  refine mul_le_mul_of_nonneg_left (hCS.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)

/-- A centred quadratic polynomial that uses the tiles of `T`: with `|T| = O(R²)` the factor is
`C p R²`, §8.3 [ss:proxy:3]. -/
theorem meshTileLaw_chaos [DecidableEq ι] {tile : ι → θ} {ν : Measure (ι → ℝ)}
    (hν : MeshTileLaw tile ν) (T : Finset θ) {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hT : ∀ i j, A i j ≠ 0 → tile i ∈ T ∧ tile j ∈ T) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (gaussChaos A) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (90 * p * T.card * matrixHS A) := by
  classical
  -- the expansion split by the set of tiles used
  let B : Finset θ → Matrix ι ι ℝ := fun s =>
    Matrix.of fun i j => if ({tile i, tile j} : Finset θ) = s then A i j else 0
  let 𝒮 : Finset (Finset θ) := (T ×ˢ T).image fun x => {x.1, x.2}
  have hsplit (i j : ι) : ∑ s ∈ 𝒮, B s i j = A i j := by
    simp only [B, Matrix.of_apply, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra h'
      obtain ⟨hi, hj⟩ := hT i j (Ne.symm h')
      exact h (Finset.mem_image.2 ⟨(tile i, tile j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  have hX : gaussChaos A = ∑ s ∈ 𝒮, gaussChaos (B s) := by
    funext g
    rw [Finset.sum_apply]
    simp only [gaussChaos]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hsplit]
  have hsymm (s : Finset θ) : (B s).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [B, Matrix.of_apply, Finset.pair_comm (tile j), hA.apply i j]
  have hdep (s : Finset θ) (g g' : ι → ℝ) (h : ∀ i, tile i ∈ s → g i = g' i) :
      gaussChaos (B s) g = gaussChaos (B s) g' := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : ({tile i, tile j} : Finset θ) = s
    · rw [h i (hs ▸ Finset.mem_insert_self _ _),
        h j (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    · simp [B, hs]
  have hone : ∀ s ∈ 𝒮, eLpNorm (gaussChaos (B s)) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (90 * p * matrixHS (B s)) := by
    intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    refine (tilt_norm_le hν _ (by unfold gaussChaos; fun_prop) (hdep _) hp).trans ?_
    have hc : ({x.1, x.2} : Finset θ).card ≤ 2 := Finset.card_le_two
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num) hc) (gaussChaos_eLpNorm_le (hsymm _) hp)
      zero_le zero_le).trans ?_
    rw [show (3 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (congrArg _ (by ring))
  -- Cauchy–Schwarz over at most `|T|²` sets of tiles
  have hsq (M : Matrix ι ι ℝ) : matrixHS M ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hHS : ∑ s ∈ 𝒮, matrixHS (B s) ≤ T.card * matrixHS A := by
    have h1 : ∑ s ∈ 𝒮, matrixHS (B s) ^ 2 ≤ matrixHS A ^ 2 := by
      simp only [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [B, Matrix.of_apply, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have h2 : (𝒮.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
      have h : 𝒮.card ≤ T.card * T.card :=
        Finset.card_image_le.trans (Finset.card_product _ _).le
      rw [sq]
      exact_mod_cast h
    have h3 := Real.sum_sqrt_mul_sqrt_le 𝒮 (f := fun _ => 1) (g := fun s => matrixHS (B s) ^ 2)
      (fun _ => zero_le_one) fun _ => sq_nonneg _
    have h4 (s : Finset θ) : Real.sqrt (matrixHS (B s) ^ 2) = matrixHS (B s) :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    simp only [Real.sqrt_one, one_mul, h4, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
    refine h3.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    · exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, h2⟩
    · exact Real.sqrt_le_iff.2 ⟨Real.sqrt_nonneg _, h1⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h0 (s : Finset θ) : 0 ≤ 90 * p * matrixHS (B s) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [hX]
  refine (eLpNorm_sum_le hp1).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, ← Finset.mul_sum, mul_assoc (90 * p)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hHS (by linarith))

/-! ### The field of one mesh -/

/-- A centred quadratic polynomial is the quadratic form minus the trace, §8.3 [ss:proxy:3]. -/
private theorem tilt_chaos_trace {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ)
    (h : κ → ℝ) : gaussChaos A h = dotProduct h (A.mulVec h) - A.trace := by
  simp only [gaussChaos, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The square of the Hilbert–Schmidt norm of a symmetric matrix is the trace of its square,
§8.3 [ss:proxy:3]. -/
private theorem tilt_hs_trace {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} (hA : A.IsSymm) :
    ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq, hA.apply i j]

omit [Fintype θ] in
/-- Linear and centred quadratic polynomials in the field of a mesh are such polynomials in the
Gaussians of the pieces, with the same norm of the coefficients. A piece of area zero has the
coefficient zero. -/
theorem meshField_chaos [DecidableEq ι] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N}
    (hS : IsPieces S) (hc : IsRefined N S c) :
    (∀ a : Site N → ℝ, ∃ b : ι → ℝ, (∀ i, b i ≠ 0 → pieceArea S i ≠ 0) ∧
      ∑ i, b i ^ 2 = ∑ x, a x ^ 2 ∧
      ∀ g, ∑ x, a x * meshField S c g x = ∑ i, b i * g i) ∧
    ∀ M : Matrix (Site N) (Site N) ℝ, M.IsSymm → ∃ B : Matrix ι ι ℝ, B.IsSymm ∧
      (∀ i j, B i j ≠ 0 → pieceArea S i ≠ 0 ∧ pieceArea S j ≠ 0) ∧ matrixHS B = matrixHS M ∧
      ∀ g, gaussChaos M (meshField S c g) = gaussChaos B g := by
  -- the real matrix of the isometry `J_N`
  set J : Matrix ι (Site N) ℝ :=
    Matrix.of fun i x => if c i = x then (N : ℝ) * Real.sqrt (pieceArea S i) else 0 with hJ
  have hJJ : J.transpose * J = 1 := by
    ext x y
    have h := congrFun (congrFun (meshIso_isometry hS hc) x) y
    apply Complex.ofReal_injective
    have h1 : (((1 : Matrix (Site N) (Site N) ℝ) x y : ℝ) : ℂ) =
        (1 : Matrix (Site N) (Site N) ℂ) x y := by
      simp [Matrix.one_apply, apply_ite]
    rw [h1, ← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [J, meshIso, Matrix.of_apply]
    split_ifs <;> simp [Complex.conj_ofReal]
  have hV (g : ι → ℝ) : meshField S c g = J.transpose.mulVec g := by
    funext x
    change _ = ∑ i, (if c i = x then (N : ℝ) * Real.sqrt (pieceArea S i) else 0) * g i
    simp only [meshField, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, ite_mul,
      zero_mul, mul_assoc]
  have hJ0 (i : ι) (hi : pieceArea S i = 0) (x : Site N) : J i x = 0 := by
    simp [J, hi]
  constructor
  · intro a
    refine ⟨J.mulVec a, fun i hi h0 => hi ?_, ?_, fun g => ?_⟩
    · exact Finset.sum_eq_zero fun x _ => by
        change J i x * a x = 0
        rw [hJ0 i h0, zero_mul]
    · have h : dotProduct (J.mulVec a) (J.mulVec a) = dotProduct a a := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hJJ,
          Matrix.one_mulVec]
      simpa only [dotProduct, ← sq] using h
    · have h : dotProduct a (J.transpose.mulVec g) = dotProduct (J.mulVec a) g := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hV]
      exact h
  · intro M hM
    have hB : (J * M * J.transpose).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hM.eq, Matrix.mul_assoc]
    refine ⟨J * M * J.transpose, hB, fun i j hij => ⟨fun h0 => hij ?_, fun h0 => hij ?_⟩, ?_,
      fun g => ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [hJ0 i h0, zero_mul]
    · rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [Matrix.transpose_apply, hJ0 j h0, mul_zero]
    · have h1 : J * M * J.transpose * (J * M * J.transpose) = J * (M * M) * J.transpose := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc J.transpose J, hJJ, Matrix.one_mul]
      unfold matrixHS
      rw [tilt_hs_trace hB, tilt_hs_trace hM, h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJJ,
        Matrix.one_mul]
    · have h1 : (J * M * J.transpose).trace = M.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
      have h2 : dotProduct (J.transpose.mulVec g) (M.mulVec (J.transpose.mulVec g)) =
          dotProduct g ((J * M * J.transpose).mulVec g) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec g J,
          ← Matrix.mulVec_transpose J]
      rw [tilt_chaos_trace, tilt_chaos_trace, hV, h1, h2]

end AndersonEdge
