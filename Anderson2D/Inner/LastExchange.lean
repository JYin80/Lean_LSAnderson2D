module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.Section
public import Anderson2D.Inner.ExactEq
public import Anderson2D.Inner.LastFrames

/-!
# The exchange of two free increments

The exchange of the two free increments of §33.6 at finitely many sites, which keeps the law of the
history, and the closed conditions and the norms on a patch that the last tests read.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### The exchange of two increments -/

section Exchange

variable {ι : Type*} [Fintype ι] {n N : ℕ}

open Classical in
/-- The draws in which, at the sites `e i`, the components along `a` and `b` are replaced by `X/σ`
and `Z/s`. -/
def last_put (σ s : ℝ) (a b : Fin n → ℝ) (e : Fin N → ι) (g : Fin n → ι → ℝ)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) : Fin n → ι → ℝ := fun j z =>
  g j z + ∑ i, if e i = z then a j * (p.1 i / σ - ∑ k, a k * g k z) +
    b j * (p.2 i / s - ∑ k, b k * g k z) else 0

omit [Fintype ι] in
/-- At a replaced site. -/
private theorem last_put_at (σ s : ℝ) (a b : Fin n → ℝ) {e : Fin N → ι}
    (he : Function.Injective e) (g : Fin n → ι → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) (j : Fin n)
    (i : Fin N) : last_put σ s a b e g p j (e i) = g j (e i) +
      (a j * (p.1 i / σ - ∑ k, a k * g k (e i)) + b j * (p.2 i / s - ∑ k, b k * g k (e i))) := by
  unfold last_put
  rw [Finset.sum_eq_single i (fun i' _ h => ite_eq_right fun h' => h (he h')) (by simp),
    ite_eq_left rfl]

omit [Fintype ι] in
/-- At the other sites nothing changes. -/
private theorem last_put_off (σ s : ℝ) (a b : Fin n → ℝ) {e : Fin N → ι}
    (g : Fin n → ι → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) (j : Fin n) {z : ι}
    (hz : ∀ i, e i ≠ z) : last_put σ s a b e g p j z = g j z := by
  unfold last_put
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hz i), add_zero]

omit [Fintype ι] in
/-- A second replacement forgets the first one. -/
private theorem last_put_put (σ s : ℝ) {a b : Fin n → ℝ} (ha : ∑ j, a j ^ 2 = 1)
    (hb : ∑ j, b j ^ 2 = 1) (hab : ∑ j, a j * b j = 0) {e : Fin N → ι}
    (he : Function.Injective e) (g : Fin n → ι → ℝ) (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    last_put σ s a b e (last_put σ s a b e g p) q = last_put σ s a b e g q := by
  funext j z
  by_cases hz : ∃ i, e i = z
  · obtain ⟨i, rfl⟩ := hz
    simp only [last_put_at σ s a b he]
    set x := p.1 i / σ
    set y := p.2 i / s
    set α := ∑ k, a k * g k (e i)
    set β := ∑ k, b k * g k (e i)
    have h1 : ∑ k, a k * (g k (e i) + (a k * (x - α) + b k * (y - β))) = x := by
      have h : ∀ k, a k * (g k (e i) + (a k * (x - α) + b k * (y - β))) =
          a k * g k (e i) + a k ^ 2 * (x - α) + a k * b k * (y - β) := fun k => by ring
      simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hab]
      ring
    have h2 : ∑ k, b k * (g k (e i) + (a k * (x - α) + b k * (y - β))) = y := by
      have h : ∀ k, b k * (g k (e i) + (a k * (x - α) + b k * (y - β))) =
          b k * g k (e i) + a k * b k * (x - α) + b k ^ 2 * (y - β) := fun k => by ring
      simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hb, hab]
      ring
    rw [h1, h2]
    ring
  · push Not at hz
    rw [last_put_off σ s a b _ _ _ hz, last_put_off σ s a b _ _ _ hz,
      last_put_off σ s a b _ _ _ hz]

omit [Fintype ι] in
/-- The replacement is continuous. -/
private theorem last_put_cont (σ s : ℝ) (a b : Fin n → ℝ) (e : Fin N → ι) :
    Continuous fun q : (Fin n → ι → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      last_put σ s a b e q.1 q.2 := by
  refine continuous_pi fun j => continuous_pi fun z => ?_
  unfold last_put
  have h : Continuous fun q : (Fin n → ι → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) => q.1 j z := by
    fun_prop
  refine h.add (continuous_finsetSum _ fun i _ => ?_)
  split_ifs
  · fun_prop
  · exact continuous_const

omit [Fintype ι] in
/-- The replacement as a linear map. -/
private theorem last_put_linear (σ s : ℝ) (a b : Fin n → ℝ) (e : Fin N → ι) :
    ∃ T : ((Fin n → ι → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) →L[ℝ] (Fin n → ι → ℝ),
      ∀ q, T q = last_put σ s a b e q.1 q.2 := by
  refine ⟨⟨⟨⟨fun q => last_put σ s a b e q.1 q.2, fun q q' => ?_⟩, fun c q => ?_⟩,
    last_put_cont σ s a b e⟩, fun _ => rfl⟩
  · funext j z
    simp only [last_put, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    have h : ∀ x y u v w : ℝ, w = u + v → x + y + w = x + u + (y + v) := fun x y u v w hw => by
      rw [hw]
      ring
    refine h _ _ _ _ _ ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_add_distrib
    split_ifs
    · ring
    · ring
  · funext j z
    simp only [last_put, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · have h : ∀ v : Fin n → ℝ, ∑ k, v k * (c * q.1 k z) = c * ∑ k, v k * q.1 k z := fun v => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h, h]
      ring
    · ring

/-- The characteristic functional of independent centered coordinates. -/
private theorem last_char {κ : Type*} [Fintype κ] [DecidableEq κ] (v : NNReal)
    (L : StrongDual ℝ (κ → ℝ)) :
    charFunDual (Measure.pi fun _ : κ => gaussianReal 0 v) L =
      Complex.exp (((-(v * ∑ z, L (Pi.single z 1) ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [charFunDual_pi]
  have h : ∀ z, charFunDual (gaussianReal 0 v) (L.comp (.single ℝ (fun _ : κ => ℝ) z)) =
      Complex.exp (((-(v * L (Pi.single z 1) ^ 2) / 2 : ℝ) : ℂ)) := fun z => by
    rw [charFunDual_apply]
    have h1 : ∀ y : ℝ, (L.comp (.single ℝ (fun _ : κ => ℝ) z)) y = L (Pi.single z 1) * y := by
      intro y
      have h2 : (Pi.single z y : κ → ℝ) = y • Pi.single z 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      change L (Pi.single z y) = _
      rw [h2, map_smul, smul_eq_mul, mul_comm]
    have h3 := charFun_gaussianReal (μ := 0) (v := v) (L (Pi.single z 1))
    rw [charFun_apply_real] at h3
    simp only [h1]
    push_cast at h3 ⊢
    rw [h3]
    congr 1
    ring
  rw [Finset.prod_congr rfl fun z _ => h z, ← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.mul_sum]

/-- The replacement of two orthogonal components by independent ones keeps the law. -/
private theorem last_put_law {σ R : ℝ} (hσ : 0 < σ) {a b : Fin n → ℝ}
    (ha : ∑ j, a j ^ 2 = 1) (hb : ∑ j, b j ^ 2 = 1) (hab : ∑ j, a j * b j = 0) {e : Fin N → ι}
    (he : Function.Injective e) :
    MeasurePreserving (fun q : (Fin n → ι → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      last_put σ (Real.exp (-(20 * R))) a b e q.1 q.2)
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (twoGaussLaw N σ R))
      (Measure.pi fun _ : Fin n => stdGauss ι) := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (twoGaussLaw N σ R) := by unfold twoGaussLaw; infer_instance
  set s := Real.exp (-(20 * R)) with hs
  have hs0 : 0 < s := Real.exp_pos _
  obtain ⟨T, hT⟩ := last_put_linear σ s a b e
  have hTm : (fun q : (Fin n → ι → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      last_put σ s a b e q.1 q.2) = T := funext fun q => (hT q).symm
  rw [hTm]
  refine ⟨T.continuous.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [charFunDual_map, charFunDual_prod]
  -- the coordinates of the functional
  set l : Fin n → ι → ℝ := fun j z => L (Pi.single j (Pi.single z 1)) with hl
  have hchar : ∀ L' : StrongDual ℝ (Fin n → ι → ℝ),
      charFunDual (Measure.pi fun _ : Fin n => stdGauss ι) L' =
        Complex.exp (((-(∑ j, ∑ z, L' (Pi.single j (Pi.single z 1)) ^ 2) / 2 : ℝ) : ℂ)) := by
    intro L'
    rw [charFunDual_pi]
    have h : ∀ j, charFunDual (stdGauss ι) (L'.comp (.single ℝ (fun _ : Fin n => ι → ℝ) j)) =
        Complex.exp (((-(∑ z, L' (Pi.single j (Pi.single z 1)) ^ 2) / 2 : ℝ) : ℂ)) := fun j => by
      have h1 := last_char (κ := ι) 1 (L'.comp (.single ℝ (fun _ : Fin n => ι → ℝ) j))
      simp only [NNReal.coe_one, one_mul] at h1
      exact h1
    rw [Finset.prod_congr rfl fun z _ => h z, ← Complex.exp_sum, ← Complex.ofReal_sum]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hLe : ∀ v : Fin n → ι → ℝ, L v = ∑ j, ∑ z, v j z * l j z := by
    intro v
    have h1 : v = ∑ j, ∑ z, v j z • (Pi.single j (Pi.single z 1) : Fin n → ι → ℝ) := by
      funext j z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun j' _ h => Finset.sum_eq_zero fun z' _ => by simp [h.symm])
        (by simp), Finset.sum_eq_single z (fun z' _ h => by simp [h.symm]) (by simp)]
      simp
    conv_lhs => rw [h1]
    simp only [map_sum, map_smul, smul_eq_mul, hl]
  rw [hchar, hchar]
  unfold twoGaussLaw
  rw [charFunDual_prod, last_char, last_char, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  -- the values on the coordinate vectors
  set α : ι → ℝ := fun z => ∑ k, a k * l k z with hα
  set β : ι → ℝ := fun z => ∑ k, b k * l k z with hβ
  have hin : ∀ z : ι, (∃ i, e i = z) → ∀ j,
      L (T (Pi.single j (Pi.single z 1), 0)) = l j z - a j * α z - b j * β z := by
    intro z ⟨i, hi⟩ j
    rw [hT, hLe]
    have h1 : ∀ k w, last_put σ s a b e (Pi.single j (Pi.single z 1)) 0 k w =
        if w = z then (if k = j then 1 else 0) - a k * a j - b k * b j else 0 := by
      intro k w
      by_cases hw : w = z
      · subst hw
        subst hi
        rw [last_put_at σ s a b he]
        have h2 : ∀ v : Fin n → ℝ, ∑ k, v k * (Pi.single j (Pi.single (e i) 1) :
            Fin n → ι → ℝ) k (e i) = v j := fun v => by
          rw [Finset.sum_eq_single j (fun k _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
          simp
        rw [h2, h2]
        simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_div, zero_sub, ite_true]
        by_cases hk : k = j
        · subst hk
          simp
          ring
        · simp [hk]
          ring
      · have h3 : (Pi.single j (Pi.single z 1) : Fin n → ι → ℝ) k w = 0 := by
          by_cases hk : k = j
          · subst hk
            simp [Pi.single_eq_of_ne hw]
          · simp [Pi.single_eq_of_ne hk]
        have h4 : ∀ k, (Pi.single j (Pi.single z 1) : Fin n → ι → ℝ) k w = 0 := by
          intro k
          by_cases hk : k = j
          · subst hk
            simp [Pi.single_eq_of_ne hw]
          · simp [Pi.single_eq_of_ne hk]
        simp [last_put, h4, hw]
    simp only [h1, ite_mul, zero_mul]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hα, hβ, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hout : ∀ z : ι, (¬ ∃ i, e i = z) → ∀ j,
      L (T (Pi.single j (Pi.single z 1), 0)) = l j z := by
    intro z hz j
    push Not at hz
    rw [hT]
    have h1 : last_put σ s a b e (Pi.single j (Pi.single z 1)) 0 =
        Pi.single j (Pi.single z 1) := by
      funext k w
      by_cases hw : w = z
      · subst hw
        exact last_put_off σ s a b _ _ _ hz
      · have h4 : ∀ k, (Pi.single j (Pi.single z 1) : Fin n → ι → ℝ) k w = 0 := by
          intro k
          by_cases hk : k = j
          · subst hk
            simp [Pi.single_eq_of_ne hw]
          · simp [Pi.single_eq_of_ne hk]
        simp [last_put, h4]
    rw [h1]
  have hX : ∀ i, L (T (0, (Pi.single i 1, 0))) = α (e i) / σ := by
    intro i
    rw [hT, hLe, hα, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (e i) (fun w _ hw => ?_) (by simp)]
    · rw [last_put_at σ s a b he]
      simp
      ring
    · by_cases h : ∃ i', e i' = w
      · obtain ⟨i', rfl⟩ := h
        have hii : i' ≠ i := fun h => hw (by rw [h])
        rw [last_put_at σ s a b he]
        simp [Pi.single_eq_of_ne hii]
      · push Not at h
        rw [last_put_off σ s a b _ _ _ h]
        simp
  have hZ : ∀ i, L (T (0, (0, Pi.single i 1))) = β (e i) / s := by
    intro i
    rw [hT, hLe, hβ, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (e i) (fun w _ hw => ?_) (by simp)]
    · rw [last_put_at σ s a b he]
      simp
      ring
    · by_cases h : ∃ i', e i' = w
      · obtain ⟨i', rfl⟩ := h
        have hii : i' ≠ i := fun h => hw (by rw [h])
        rw [last_put_at σ s a b he]
        simp [Pi.single_eq_of_ne hii]
      · push Not at h
        rw [last_put_off σ s a b _ _ _ h]
        simp
  have e1 : ∀ j z, ((L.comp T).comp (.inl ℝ _ _)) (Pi.single j (Pi.single z 1)) =
      L (T (Pi.single j (Pi.single z 1), 0)) := fun _ _ => rfl
  have e2 : ∀ i, (((L.comp T).comp (.inr ℝ (Fin n → ι → ℝ) _)).comp (.inl ℝ _ _))
      (Pi.single i 1) = L (T (0, (Pi.single i 1, 0))) := fun _ => rfl
  have e3 : ∀ i, (((L.comp T).comp (.inr ℝ (Fin n → ι → ℝ) _)).comp (.inr ℝ _ _))
      (Pi.single i 1) = L (T (0, (0, Pi.single i 1))) := fun _ => rfl
  simp only [e1, e2, e3, hX, hZ]
  have hv1 : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hv2 : ((Real.exp (-(40 * R))).toNNReal : ℝ) = s ^ 2 := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, hs, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hv1, hv2]
  have h6 : σ ^ 2 * ∑ i, (α (e i) / σ) ^ 2 = ∑ i, α (e i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have h7 : s ^ 2 * ∑ i, (β (e i) / s) ^ 2 = ∑ i, β (e i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [h6, h7]
  -- the sum over the sites
  have h8 : ∀ z, ∑ j, L (T (Pi.single j (Pi.single z 1), 0)) ^ 2 =
      (∑ j, l j z ^ 2) - if ∃ i, e i = z then α z ^ 2 + β z ^ 2 else 0 := by
    intro z
    split_ifs with hz
    · simp only [hin z hz]
      have h : ∀ j, (l j z - a j * α z - b j * β z) ^ 2 = l j z ^ 2 + a j ^ 2 * α z ^ 2 +
          b j ^ 2 * β z ^ 2 - 2 * α z * (a j * l j z) - 2 * β z * (b j * l j z) +
          2 * α z * β z * (a j * b j) := fun j => by ring
      simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ha, hb, hab]
      change _ + 1 * α z ^ 2 + 1 * β z ^ 2 - 2 * α z * α z - 2 * β z * β z + _ = _
      ring
    · simp only [hout z hz, sub_zero]
  have h9 : ∑ z, (if ∃ i, e i = z then α z ^ 2 + β z ^ 2 else 0) =
      ∑ i, (α (e i) ^ 2 + β (e i) ^ 2) := by
    rw [← Finset.sum_filter]
    have h : (Finset.univ.filter fun z => ∃ i, e i = z) = Finset.univ.image e := by
      ext z
      simp
    rw [h, Finset.sum_image fun x _ y _ hxy => he hxy]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun z _ => h8 z, Finset.sum_sub_distrib, h9,
    Finset.sum_comm (f := fun j z => l j z ^ 2), Finset.sum_add_distrib]
  ring

end Exchange

/-- An event with small conditional probability given everything but an exchanged part, on a
subset `Q` which need not be measurable. -/
theorem last_core {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Y} [IsProbabilityMeasure γ]
    {Θ : Ω → Y → Ω} (hΘ : MeasurePreserving (fun q : Ω × Y => Θ q.1 q.2) (μ.prod γ) μ)
    (hid : ∀ ω y y', Θ (Θ ω y) y' = Θ ω y') {B V Q : Set Ω} (hB : MeasurableSet B)
    (hV : MeasurableSet V) (hVi : ∀ ω y, Θ ω y ∈ V ↔ ω ∈ V) (ε : ENNReal)
    (hQ : ∀ ω ∈ Q, γ {y | Θ ω y ∈ B} ≤ ε) : μ (Q ∩ (B ∩ V)) ≤ ε * μ V := by
  set m : Ω → ENNReal := fun ω => γ {y | Θ ω y ∈ B} with hm
  have hBm : MeasurableSet {q : Ω × Y | Θ q.1 q.2 ∈ B} := hΘ.measurable hB
  have hmm : Measurable m := measurable_measure_prodMk_left hBm
  have hG : MeasurableSet {ω | m ω ≤ ε} := measurableSet_le hmm measurable_const
  have hmi : ∀ ω y, m (Θ ω y) = m ω := fun ω y => by simp only [hm, hid]
  have hS : MeasurableSet (B ∩ V ∩ {ω | m ω ≤ ε}) := (hB.inter hV).inter hG
  calc μ (Q ∩ (B ∩ V)) ≤ μ (B ∩ V ∩ {ω | m ω ≤ ε}) :=
        measure_mono fun ω hω => ⟨hω.2, hQ ω hω.1⟩
    _ = (μ.prod γ) ((fun q : Ω × Y => Θ q.1 q.2) ⁻¹' (B ∩ V ∩ {ω | m ω ≤ ε})) :=
        (hΘ.measure_preimage hS.nullMeasurableSet).symm
    _ = ∫⁻ ω, γ (Prod.mk ω ⁻¹' ((fun q : Ω × Y => Θ q.1 q.2) ⁻¹' (B ∩ V ∩ {ω | m ω ≤ ε}))) ∂μ :=
        Measure.prod_apply (hΘ.measurable hS)
    _ ≤ ∫⁻ ω, V.indicator (fun _ => ε) ω ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases h : ω ∈ V ∧ m ω ≤ ε
        · rw [Set.indicator_of_mem h.1]
          have hsub : Prod.mk ω ⁻¹' ((fun q : Ω × Y => Θ q.1 q.2) ⁻¹' (B ∩ V ∩ {ω | m ω ≤ ε})) ⊆
              {y | Θ ω y ∈ B} := by
            intro y hy
            replace hy : Θ ω y ∈ B ∩ V ∩ {ω | m ω ≤ ε} := hy
            exact hy.1.1
          exact (measure_mono hsub).trans h.2
        · have e : Prod.mk ω ⁻¹' ((fun q : Ω × Y => Θ q.1 q.2) ⁻¹' (B ∩ V ∩ {ω | m ω ≤ ε})) =
              ∅ := by
            refine Set.eq_empty_of_forall_notMem fun y hy => ?_
            replace hy : Θ ω y ∈ B ∩ V ∩ {ω | m ω ≤ ε} := hy
            refine h ⟨(hVi ω y).1 hy.1.2, ?_⟩
            have := hy.2
            simp only [Set.mem_ofPred_eq, hmi] at this
            exact this
          rw [e, measure_empty]
          exact bot_le
    _ = ε * μ V := by rw [lintegral_indicator hV, setLIntegral_const]

/-! ### The exchange on the enlarged space -/

section Space

variable {ι : Type} [Fintype ι] {n N : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The history with the replaced draws. -/
def last_swap (σ s : ℝ) (a b : Fin n → ℝ) (e : Fin N → ι) (ω : GridSpace ι n Ωs)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) : GridSpace ι n Ωs :=
  (ω.1, last_put σ s a b e ω.2.1 p, ω.2.2)

/-- The exchange keeps the law of the history. -/
theorem last_swap_law (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {σ R : ℝ} (hσ : 0 < σ) {a b : Fin n → ℝ} (ha : ∑ j, a j ^ 2 = 1) (hb : ∑ j, b j ^ 2 = 1)
    (hab : ∑ j, a j * b j = 0) {e : Fin N → ι} (he : Function.Injective e) :
    MeasurePreserving (fun q : GridSpace ι n Ωs × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      last_swap σ (Real.exp (-(20 * R))) a b e q.1 q.2)
      ((gridMeasure P).prod (twoGaussLaw N σ R)) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (twoGaussLaw N σ R) := by unfold twoGaussLaw; infer_instance
  have h0 := last_put_law (R := R) hσ ha hb hab he
  set D := Measure.pi fun _ : Fin n => stdGauss ι
  set γ := twoGaussLaw N σ R
  -- `((S × D) × F) × Y → S × ((D × Y) × F)`
  have h1 := measurePreserving_prodAssoc (Measure.pi P) (D.prod (stdGauss ι)) γ
  have h2 : MeasurePreserving (fun q : ((Fin n → ι → ℝ) × (ι → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      (last_put σ (Real.exp (-(20 * R))) a b e q.1.1 q.2, q.1.2))
      ((D.prod (stdGauss ι)).prod γ) (D.prod (stdGauss ι)) := by
    have a1 := measurePreserving_prodAssoc D (stdGauss ι) γ
    have a2 := (MeasurePreserving.id D).prod
      (Measure.measurePreserving_swap (μ := stdGauss ι) (ν := γ))
    have a3 := (measurePreserving_prodAssoc D γ (stdGauss ι)).symm
    have a4 := h0.prod (MeasurePreserving.id (stdGauss ι))
    exact a4.comp (a3.comp (a2.comp a1))
  exact ((MeasurePreserving.id (Measure.pi P)).prod h2).comp h1

omit [Fintype ι] in
/-- A function of the past agrees at histories with the same past. -/
theorem last_agree {κ : ℕ} {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : GridSpace ι n Ωs → β} (hf : Measurable[gridPast κ] f)
    {ω ω' : GridSpace ι n Ωs} (h1 : ω.1 = ω'.1)
    (h2 : ∀ j : Fin n, (j : ℕ) < κ → ω.2.1 j = ω'.2.1 j) : f ω = f ω' := by
  set h : Bool → GridSpace ι n Ωs := fun b => if b then ω else ω' with hh
  have key : @Measurable Bool _ ⊥ (gridPast κ) h := by
    rw [measurable_iff_comap_le]
    simp only [gridPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    refine sup_le (iSup₂_le fun k hk => ?_) (iSup₂_le fun j hj => ?_)
    · have e : (fun ω : GridSpace ι n Ωs => ω.1 k) ∘ h = fun _ => ω.1 k := by
        funext b
        cases b <;> simp [hh, h1]
      rw [e, MeasurableSpace.comap_const]
    · have e : (fun ω : GridSpace ι n Ωs => ω.2.1 j) ∘ h = fun _ => ω.2.1 j := by
        funext b
        cases b <;> simp [hh, h2 j hj]
      rw [e, MeasurableSpace.comap_const]
  have h3 : @Measurable Bool _ ⊥ _ (f ∘ h) := hf.comp key
  have h4 := h3 (measurableSet_singleton (f ω'))
  rw [MeasurableSpace.measurableSet_bot_iff] at h4
  have h5 : false ∈ (f ∘ h) ⁻¹' {f ω'} := by simp [hh]
  have h6 : true ∈ (f ∘ h) ⁻¹' {f ω'} := by
    rcases h4 with h4 | h4
    · rw [h4] at h5
      exact absurd h5 (Set.notMem_empty _)
    · rw [h4]
      exact Set.mem_univ _
  simpa [hh] using h6

omit [Fintype ι] in
/-- An event of the past holds at both of two histories with the same past or at none. -/
theorem last_agree_set {κ : ℕ} {A : Set (GridSpace ι n Ωs)}
    (hA : MeasurableSet[gridPast κ] A) {ω ω' : GridSpace ι n Ωs} (h1 : ω.1 = ω'.1)
    (h2 : ∀ j : Fin n, (j : ℕ) < κ → ω.2.1 j = ω'.2.1 j) : ω ∈ A ↔ ω' ∈ A := by
  have hf : Measurable[gridPast κ] fun ω : GridSpace ι n Ωs => (ω ∈ A : Prop) := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast κ
    exact measurable_mem.2 hA
  exact (last_agree hf h1 h2).to_iff

end Space

/-! ### Closed conditions on the state -/

section Closed

/-- The projection of a closed set along a compact set is closed. -/
private theorem last_closed_ex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsCompact S) {K : Set (Y × X)} (hK : IsClosed K) :
    IsClosed {y | ∃ x ∈ S, (y, x) ∈ K} := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have h1 : IsClosed {q : Y × S | (q.1, (q.2 : X)) ∈ K} :=
    hK.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  convert h2 using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨y, x, hx, h, rfl⟩, fun ⟨y', x, hx, h, e⟩ => by
    subst e
    exact ⟨x, hx, h⟩⟩

/-- The singular values are continuous. -/
private theorem last_sv_cont {m n : ℕ} (k : ℕ) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℂ => sv A k := by
  have key : ∀ A B : Matrix (Fin m) (Fin n) ℂ, sv A k ≤ sv B k + ‖A - B‖ := fun A B => by
    have h := sv_add_le B (A - B) k 0
    rwa [add_sub_cancel, add_zero, sv_zero_eq_norm] at h
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun A B => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, abs_sub_le_iff]
  have h1 := key A B
  have h2 := key B A
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- The exterior budget is a closed condition on the matrix and the weights. -/
theorem last_budget_closed {n : ℕ} (k : ℕ) (H : ℝ) :
    IsClosed {q : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℝ) | ExteriorBudget k q.1 q.2 H} := by
  have e : {q : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℝ) | ExteriorBudget k q.1 q.2 H} =
      ⋂ D₀ : Fin n → ℂ, ⋂ _ : ∀ i, ‖D₀ i‖ ≤ 4, ⋂ j : ℕ, ⋂ _ : j ≤ k,
        {q | (∏ i ∈ Finset.range (n - j), sv (1 + diagonal D₀ * weightA q.2 q.1) i) ≤
          Real.exp H} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  refine isClosed_iInter fun D₀ => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => (last_sv_cont i).comp ?_
  have hw : Continuous fun q : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℝ) =>
      rdiag fun i => √(q.2 i) := by
    unfold rdiag
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    exact Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_apply i).comp continuous_snd))
  unfold weightA
  exact continuous_const.add (continuous_const.matrix_mul
    ((hw.matrix_mul continuous_fst).matrix_mul hw))

/-- The matrices with entries of modulus at most one form a compact set. -/
private theorem last_compact {ι κ : Type*} [Finite ι] [Finite κ] :
    IsCompact {U : Matrix ι κ ℂ | ∀ i j, ‖U i j‖ ≤ 1} := by
  have h : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have e : {U : Matrix ι κ ℂ | ∀ i j, ‖U i j‖ ≤ 1} = (Set.univ.pi fun _ : ι =>
      Set.univ.pi fun _ : κ => Metric.closedBall (0 : ℂ) 1) :=
    Set.ext fun U => ⟨fun h i _ j _ => mem_closedBall_zero_iff.2 (h i j),
      fun h i j => mem_closedBall_zero_iff.1 (h i (Set.mem_univ _) j (Set.mem_univ _))⟩
  rw [e]
  exact h

/-- A frame with a floor on the image is a closed condition on the matrix. -/
theorem last_frame_closed {m n k : ℕ} (t : Finset (Fin n)) (c : ℝ) (j : ℕ) :
    IsClosed {B : Matrix (Fin m) (Fin n) ℂ | ∃ U : Matrix (Fin n) (Fin k) ℂ,
      TwoGauss.IsFrame U t ∧ c ≤ sv (B * U) j} := by
  have hK : IsClosed {q : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ |
      TwoGauss.IsFrame q.2 t ∧ c ≤ sv (q.1 * q.2) j} := by
    have h1 : IsClosed {q : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ |
        q.2ᴴ * q.2 = 1} :=
      isClosed_eq (continuous_snd.matrix_conjTranspose.matrix_mul continuous_snd) continuous_const
    have h2 : IsClosed {q : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ |
        ∀ i ∉ t, ∀ a, q.2 i a = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun a =>
        isClosed_eq (continuous_snd.matrix_elem i a) continuous_const
    have h3 : IsClosed {q : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ |
        c ≤ sv (q.1 * q.2) j} := isClosed_le continuous_const
      ((last_sv_cont j).comp (continuous_fst.matrix_mul continuous_snd))
    exact (h1.inter h2).inter h3
  convert last_closed_ex (last_compact (ι := Fin n) (κ := Fin k)) hK using 1
  ext B
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨U, hU, h⟩ => ⟨U, fun i a => ?_, hU, h⟩, fun ⟨U, _, hU, h⟩ => ⟨U, hU, h⟩⟩
  have h4 := congrFun (congrFun hU.1 a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h4
  have h5 : ∑ i, ‖U i a‖ ^ 2 = 1 := by
    have h6 : ((∑ i, ‖U i a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h4]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast h6
  have h7 := Finset.single_le_sum (f := fun i => ‖U i a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [h5] at h7
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h7

variable {L : ℕ} [NeZero L]

/-- The maximum of the output on a set is continuous. -/
private theorem last_max_cont (F : Finset (Site L)) :
    Continuous fun q : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) => jointWitnessMax q.1 F q.2 := by
  unfold jointWitnessMax
  refine NNReal.continuous_coe.comp (Continuous.finset_sup_apply fun z _ => ?_)
  exact continuous_nnNorm.comp ((continuous_apply z).comp
    (continuous_fst.matrix_mulVec continuous_snd))

/-- A witness (33.13) [low:I:9] with a floor on a set of sites is a closed condition on `G^b`. -/
theorem last_witness_closed (F A J : Finset (Site L)) {Z : ℝ} (hZ : 0 < Z)
    (θ T c : ℝ) (isNorm : Bool) (x : Site L) :
    IsClosed {Gb : Matrix (Site L) (Site L) ℂ | ∃ χ, JointWitness Gb F A Z θ T isNorm x χ ∧
      ∀ z ∈ J, c ≤ ‖jointWitnessVec Gb F χ z‖} := by
  have hout : ∀ z, Continuous fun q : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) =>
      (q.1 *ᵥ q.2) z := fun z => (continuous_apply z).comp
    (continuous_fst.matrix_mulVec continuous_snd)
  have hmax := last_max_cont F
  set K : Set (Matrix (Site L) (Site L) ℂ × (Site L → ℂ)) := {q |
    (∃ z ∈ F, (torusDist x z : ℝ) ≤ Real.exp (3 * T)) ∧ (∀ z ∉ insert x F, q.2 z = 0) ∧
    ∑ z, ‖q.2 z‖ ^ 2 = 1 ∧ (isNorm = false → q.2 = Pi.single x 1) ∧
    (Z ^ 3)⁻¹ ≤ jointWitnessMax q.1 F q.2 ∧
    Real.sqrt (jointImForm q.1 q.2) + (if isNorm then 1 else 0) ≤
      Z ^ 6 * Real.exp (-(θ * T)) * jointWitnessMax q.1 F q.2 ∧
    (isNorm = true → Real.exp (5 * θ * T) * (Z ^ 4)⁻¹ ≤ jointWitnessMax q.1 F q.2) ∧
    Real.sqrt (∑ z ∈ A, ‖(q.1 *ᵥ q.2) z‖ ^ 2) ≤ Z ^ 7 * jointWitnessMax q.1 F q.2 ∧
    ∀ z ∈ J, c * jointWitnessMax q.1 F q.2 ≤ ‖(q.1 *ᵥ q.2) z‖} with hKdef
  have hK : IsClosed K := by
    have himp : ∀ (p : Prop) {s : Set (Matrix (Site L) (Site L) ℂ × (Site L → ℂ))}, IsClosed s →
        IsClosed {q | p → q ∈ s} := fun p s hs => by
      by_cases hp : p
      · simpa [hp] using hs
      · simp [hp]
    refine isClosed_const.inter ((?_ : IsClosed {q : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) |
      ∀ z ∉ insert x F, q.2 z = 0}).inter ((isClosed_eq ?_ continuous_const).inter
      ((himp _ (isClosed_eq continuous_snd continuous_const)).inter
      ((isClosed_le continuous_const hmax).inter ((isClosed_le ?_ (continuous_const.mul hmax)).inter
      ((himp _ (isClosed_le continuous_const hmax)).inter
      ((isClosed_le ?_ (continuous_const.mul hmax)).inter (?_ : IsClosed
        {q : Matrix (Site L) (Site L) ℂ × (Site L → ℂ) |
          ∀ z ∈ J, c * jointWitnessMax q.1 F q.2 ≤ ‖(q.1 *ᵥ q.2) z‖}))))))))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply z).comp continuous_snd) continuous_const
    · exact continuous_finsetSum _ fun z _ =>
        (((continuous_apply z).comp continuous_snd).norm).pow 2
    · refine (Real.continuous_sqrt.comp ?_).add continuous_const
      unfold jointImForm
      refine Complex.continuous_im.comp ?_
      refine continuous_finsetSum _ fun z _ => ?_
      exact (Complex.continuous_conj.comp ((continuous_apply z).comp continuous_snd)).mul (hout z)
    · exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun z _ => (hout z).norm.pow 2)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le (continuous_const.mul hmax) (hout z).norm
  have hS : IsCompact {χ : Site L → ℂ | ∀ z, ‖χ z‖ ≤ 1} := by
    have h : IsCompact (Set.univ.pi fun _ : Site L => Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_closedBall _ _
    convert h using 1
    ext χ
    simp [Set.mem_pi]
  convert last_closed_ex hS hK using 1
  ext Gb
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun χ => ?_
  have hvec : ∀ z, ‖jointWitnessVec Gb F χ z‖ =
      (jointWitnessMax Gb F χ)⁻¹ * ‖(Gb *ᵥ χ) z‖ := fun z => by
    unfold jointWitnessVec
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact inv_nonneg.2 NNReal.zero_le_coe
  have hsum : 0 < jointWitnessMax Gb F χ → Real.sqrt (∑ z ∈ A, ‖jointWitnessVec Gb F χ z‖ ^ 2) =
      (jointWitnessMax Gb F χ)⁻¹ * Real.sqrt (∑ z ∈ A, ‖(Gb *ᵥ χ) z‖ ^ 2) := fun h0 => by
    simp only [hvec, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 h0.le)]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩
    refine ⟨fun z => ?_, h1, h2, h3, h4, ?_, ?_, h8, ?_, fun z hz => ?_⟩
    · have h := Finset.single_le_sum (f := fun z => ‖χ z‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ z)
      rw [h3] at h
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    · exact inv_le_of_inv_le₀ h5 h6
    · exact (div_le_iff₀ h5).1 h7
    · rw [hsum h5, inv_mul_le_iff₀ h5] at h9
      linarith
    · have h := h10 z hz
      rw [hvec, ← div_eq_inv_mul, le_div_iff₀ h5] at h
      exact h
  · rintro ⟨-, h1, h2, h3, h4, h6, h7, h8, h9, h10⟩
    have h5 : 0 < jointWitnessMax Gb F χ := lt_of_lt_of_le (by positivity) h6
    refine ⟨⟨h1, h2, h3, h4, h5, inv_le_of_inv_le₀ (by positivity) h6, (div_le_iff₀ h5).2 h7, h8,
      ?_⟩, fun z hz => ?_⟩
    · rw [hsum h5, inv_mul_le_iff₀ h5]
      linarith
    · rw [hvec, ← div_eq_inv_mul, le_div_iff₀ h5]
      exact h10 z hz

/-- The inverse of a measurable family of matrices is measurable. -/
theorem last_inv_meas {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {M : Ω → Matrix κ κ ℂ} (hM : Measurable M) : Measurable fun ω => (M ω)⁻¹ := by
  have hdet : Continuous fun A : Matrix κ κ ℂ => A.det := continuous_id.matrix_det
  have hadj : Continuous fun A : Matrix κ κ ℂ => A.adjugate := continuous_id.matrix_adjugate
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have e : (fun ω => (M ω)⁻¹ i j) = fun ω => ((M ω).det)⁻¹ * (M ω).adjugate i j := by
    funext ω
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  exact (hdet.measurable.comp hM).inv.mul ((hadj.measurable.comp hM).eval_matrix)

end Closed

/-! ### Norms of the patch and of a witness -/

section Patch

/-- A bound of the operator norm from vectors. -/
private theorem last_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : κ → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖x j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h x.ofLp

/-- An entry is at most the operator norm. -/
theorem last_entry_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 := l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j 1))
  have h2 : ‖(WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℂ κ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
    simp
  rw [h2, mul_one] at h1
  have h3 := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ Pi.single j 1) : EuclideanSpace ℂ ι) i
  have h4 : (A *ᵥ Pi.single j 1) i = A i j := by simp [mulVec_single]
  change ‖(A *ᵥ Pi.single j 1) i‖ ≤ _ at h3
  rw [h4] at h3
  exact h3.trans h1

/-- A square matrix with entries at most `K`. -/
theorem last_norm_entries {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ N * K := by
  refine last_norm_le (by positivity) fun x => ?_
  have hrow : ∀ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ N * K ^ 2 * ∑ j, ‖x j‖ ^ 2 := fun i => by
    have h1 : ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
      refine (norm_sum_le Finset.univ fun j => A i j * x j).trans (le_of_eq ?_)
      simp only [norm_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) fun j => ‖x j‖).trans
      (mul_le_mul_of_nonneg_right ?_ ?_)
    · calc ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _j : Fin N, K ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
        _ = _ := by simp
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ _i : Fin N, N * K ^ 2 * ∑ j, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

variable {L : ℕ} [NeZero L] {N : ℕ}

omit [NeZero L] in
/-- The columns of `P_F`. -/
private theorem last_inc_mulVec {e : Fin N → Site L} (he : Function.Injective e)
    (η : Fin N → ℂ) (i : Fin N) : (inc e *ᵥ η) (e i) = η i := by
  simp only [inc, mulVec, dotProduct, of_apply]
  rw [Finset.sum_eq_single i (fun i' _ h => by simp [he.ne h]) (by simp)]
  simp

omit [NeZero L] in
/-- `P_F η` vanishes off the patch. -/
private theorem last_inc_off {e : Fin N → Site L} (η : Fin N → ℂ) {z : Site L}
    (hz : ∀ i, e i ≠ z) : (inc e *ᵥ η) z = 0 := by
  simp only [inc, mulVec, dotProduct, of_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [hz i]

/-- The quadratic form of the patch. -/
private theorem last_patch_form (d : RespData L) {e : Fin N → Site L}
    (he : Function.Injective e) (η : Fin N → ℂ) :
    star (inc e *ᵥ η) ⬝ᵥ (d.G *ᵥ (inc e *ᵥ η)) = star η ⬝ᵥ (patchC d e *ᵥ η) := by
  have h1 : ∀ f : Site L → ℂ, star (inc e *ᵥ η) ⬝ᵥ f = ∑ i, star (η i) * f (e i) := fun f => by
    simp only [dotProduct, Pi.star_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun z _ hz => by
      rw [last_inc_off η fun i hi => hz (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩),
        star_zero, zero_mul], Finset.sum_image fun x _ y _ h => he h]
    exact Finset.sum_congr rfl fun i _ => by rw [last_inc_mulVec he]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun z _ hz => by
      change d.G (e i) z * (inc e *ᵥ η) z = 0
      rw [last_inc_off η fun i hi => hz (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩),
        mul_zero], Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun j _ => ?_
  change d.G (e i) (e j) * (inc e *ᵥ η) (e j) = _
  rw [last_inc_mulVec he]
  rfl

/-- The norms of the patch `C` and of `B_G^F` at a state with entries at most `Z`. -/
theorem last_patch_norm {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    (hd : StatePt H 0 d) {Z : ℝ} (hZ : 1 ≤ Z) (hG : ∀ x z, ‖d.G x z‖ ≤ Z) {e : Fin N → Site L}
    (he : Function.Injective e) (hN : 1 ≤ N) : ‖patchC d e‖ ≤ N * Z ∧ ‖bF d e‖ ≤ N * Z := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNZ : 1 ≤ N * Z := one_le_mul_of_one_le_of_one_le hN' hZ
  have hC : ‖patchC d e‖ ≤ N * Z := last_norm_entries (by linarith) fun i j => hG _ _
  refine ⟨hC, last_norm_le (by linarith) fun η => ?_⟩
  have h1 : ∑ i, ‖(bF d e *ᵥ η) i‖ ^ 2 = Rq d (inc e *ᵥ η) := by
    have h2 : bF d e *ᵥ η = fun k => ((Rmat d * d.G) *ᵥ (inc e *ᵥ η))
        ((Fintype.equivFin (Site L)).symm k) := by
      funext k
      rw [mulVec_mulVec]
      simp [bF, mulVec, dotProduct]
    rw [h2]
    exact Equiv.sum_comp (Fintype.equivFin (Site L)).symm
      fun z => ‖((Rmat d * d.G) *ᵥ (inc e *ᵥ η)) z‖ ^ 2
  have h3 : ‖star η ⬝ᵥ (patchC d e *ᵥ η)‖ ≤ ‖patchC d e‖ * ∑ j, ‖η j‖ ^ 2 := by
    have h4 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 η : EuclideanSpace ℂ (Fin N))
      (WithLp.toLp 2 (patchC d e *ᵥ η))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h4
    refine h4.trans ?_
    have h5 := l2_opNorm_mulVec (patchC d e) (WithLp.toLp 2 η)
    have h6 : ‖(WithLp.toLp 2 η : EuclideanSpace ℂ (Fin N))‖ ^ 2 = ∑ j, ‖η j‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    rw [← h6]
    calc _ ≤ ‖(WithLp.toLp 2 η : EuclideanSpace ℂ (Fin N))‖ *
          (‖patchC d e‖ * ‖(WithLp.toLp 2 η : EuclideanSpace ℂ (Fin N))‖) :=
          mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ = _ := by ring
  have h0 : 0 ≤ ∑ j, ‖η j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h1, dynGenR_ward_data hd.1.1 d hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2, last_patch_form d he]
  refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (h3.trans ?_)
  refine mul_le_mul_of_nonneg_right (hC.trans ?_) h0
  nlinarith

/-- A witness on the buffer is a witness on the buffer with the extra site, with `Z²` for `Z`. -/
theorem last_witness_insert {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    (hd : StatePt H 0 d) {Z : ℝ} (hZ : 2 ≤ Z) (hG : ∀ x z, ‖d.G x z‖ ≤ Z)
    {Δ : Matrix (Site L) (Site L) ℂ} (hΔ : RealSym Δ) (hΔn : ‖Δ‖ ≤ Z) {F A : Finset (Site L)}
    (hsupp : ∀ z w, z ∉ F ∨ w ∉ F → Δ z w = 0) {x : Site L} (hF : ((insert x F).card : ℝ) ≤ Z)
    {θ T : ℝ} {isNorm : Bool} {χ : Site L → ℂ}
    (hW : JointWitness (gB d Δ) F A Z θ T isNorm x χ) :
    JointWitness (gB d Δ) F (insert x A) (Z ^ 2) θ T isNorm x χ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hW
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  refine ⟨h1, h2, h3, h4, h5, h6.trans (pow_le_pow_left₀ hZ0.le hZZ 3), h7.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZ0.le hZZ 6) (Real.exp_pos _).le),
    fun hn => le_trans ?_ (h8 hn), ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hZ0.le hZZ 4)
  set v := jointWitnessVec (gB d Δ) F χ with hv
  set a := jointWitnessMax (gB d Δ) F χ with ha
  -- the equation of the witness
  have hdetG := hd.2.2.2.1.1
  have hGQ : d.G * fieldPencil H 0 d.β d.ν = 1 := by
    rw [hd.2.2.2.2]
    exact Matrix.nonsing_inv_mul _ hdetG
  have hGinv : d.G⁻¹ = fieldPencil H 0 d.β d.ν := Matrix.inv_eq_right_inv hGQ
  have hpen : fieldPencil (H + Δ) 0 d.β d.ν = fieldPencil H 0 d.β d.ν + Δ := by
    unfold fieldPencil
    abel
  have hdet := root_det_ne_zero (hd.1.1.add hΔ.1) (E := 0) hd.2.2.1 hd.2.2.2.1.2.2
  have hgb : gB d Δ = (fieldPencil (H + Δ) 0 d.β d.ν)⁻¹ := by rw [gB, hGinv, hpen]
  have hv0 : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ v = ((a⁻¹ : ℝ) : ℂ) • χ := by
    rw [hv, jointWitnessVec, mulVec_smul, mulVec_mulVec, hgb,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, ← hgb]
  have hv1 : v = d.G *ᵥ (((a⁻¹ : ℝ) : ℂ) • χ - Δ *ᵥ v) := by
    rw [← hv0, hpen, add_mulVec, add_sub_cancel_right, mulVec_mulVec, hGQ, one_mulVec]
  -- the sizes
  have hv2 : ∀ w ∈ F, ‖v w‖ ≤ 1 := fun w hw => by
    have h10 : ‖(gB d Δ *ᵥ χ) w‖ ≤ a := by
      rw [ha, jointWitnessMax, ← coe_nnNorm]
      exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun z => ‖(gB d Δ *ᵥ χ) z‖₊) hw)
    rw [hv, jointWitnessVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 h5.le), inv_mul_le_iff₀ h5, mul_one]
    exact h10
  have hχ : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
    have h10 := Finset.single_le_sum (f := fun z => ‖χ z‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
    rw [h3] at h10
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h10
  have hFc : (F.card : ℝ) ≤ Z :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.subset_insert x F)) hF
  set g : Site L → ℂ := ((a⁻¹ : ℝ) : ℂ) • χ - Δ *ᵥ v with hg
  have hg0 : ∀ z ∉ insert x F, g z = 0 := fun z hz => by
    have h10 : z ∉ F := fun h => hz (Finset.mem_insert_of_mem h)
    rw [hg, Pi.sub_apply, Pi.smul_apply, h2 z hz, smul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun w _ => mul_eq_zero_of_left (hsupp z w (Or.inl h10)) _
  have hg1 : ∀ z, ‖g z‖ ≤ Z ^ 3 + Z ^ 2 := fun z => by
    rw [hg, Pi.sub_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 h5.le)]
      exact (mul_le_of_le_one_right (inv_nonneg.2 h5.le) (hχ z)).trans h6
    · change ‖∑ w, Δ z w * v w‖ ≤ _
      rw [← Finset.sum_subset (Finset.subset_univ F) fun w _ hw => by
        rw [hsupp z w (Or.inr hw), zero_mul]]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w ∈ F, ‖Δ z w * v w‖ ≤ ∑ _w ∈ F, Z := Finset.sum_le_sum fun w hw => by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (hv2 w hw)).trans
              ((last_entry_le Δ z w).trans hΔn)
        _ = F.card * Z := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Z * Z := mul_le_mul_of_nonneg_right hFc hZ0.le
        _ = Z ^ 2 := by ring
  have hvx : ‖v x‖ ≤ Z * (Z * (Z ^ 3 + Z ^ 2)) := by
    rw [hv1]
    change ‖∑ z, d.G x z * g z‖ ≤ _
    rw [← Finset.sum_subset (Finset.subset_univ (insert x F)) fun w _ hw => by
      rw [hg0 w hw, mul_zero]]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w ∈ insert x F, ‖d.G x w * g w‖ ≤ ∑ _w ∈ insert x F, Z * (Z ^ 3 + Z ^ 2) :=
          Finset.sum_le_sum fun w _ => by
            rw [norm_mul]
            exact mul_le_mul (hG x w) (hg1 w) (norm_nonneg _) hZ0.le
      _ = (insert x F).card * (Z * (Z ^ 3 + Z ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)
  -- the sum over the buffer
  have hs0 : 0 ≤ ∑ z ∈ A, ‖v z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h10 : ∑ z ∈ A, ‖v z‖ ^ 2 ≤ (Z ^ 7) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h9
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h11 : ∑ z ∈ insert x A, ‖v z‖ ^ 2 ≤ ‖v x‖ ^ 2 + ∑ z ∈ A, ‖v z‖ ^ 2 := by
    by_cases hx : x ∈ A
    · rw [Finset.insert_eq_of_mem hx]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [Finset.sum_insert hx]
  have h12 : ‖v x‖ ^ 2 ≤ (Z * (Z * (Z ^ 3 + Z ^ 2))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvx 2
  have h13 : Z * (Z * (Z ^ 3 + Z ^ 2)) ≤ Z ^ 7 := by
    have h14 : Z ^ 3 + Z ^ 2 ≤ Z ^ 5 := by
      have h15 : Z ^ 5 = Z ^ 2 * (Z * Z ^ 2) := by ring
      have h16 : Z ^ 3 + Z ^ 2 = Z ^ 2 * (Z + 1) := by ring
      rw [h15, h16]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    calc _ ≤ Z * (Z * Z ^ 5) := by gcongr
      _ = Z ^ 7 := by ring
  have h14 : (Z * (Z * (Z ^ 3 + Z ^ 2))) ^ 2 ≤ (Z ^ 7) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h13 2
  have h15 : 2 * (Z ^ 7) ^ 2 ≤ ((Z ^ 2) ^ 7) ^ 2 := by
    have h16 : ((Z ^ 2) ^ 7) ^ 2 = (Z ^ 7) ^ 2 * (Z ^ 7) ^ 2 := by ring
    have h17 : (2 : ℝ) ≤ (Z ^ 7) ^ 2 := by
      calc (2 : ℝ) ≤ Z := hZ
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 14 := pow_le_pow_right₀ hZ1 (by norm_num)
        _ = _ := by ring
    rw [h16]
    exact mul_le_mul_of_nonneg_right h17 (by positivity)
  linarith

/-- The number of sets of at most `m` indices. -/
theorem last_count (N m : ℕ) (𝒟 : Finset (Finset (Fin N)))
    (h : ∀ t ∈ 𝒟, t.card ≤ m) : (𝒟.card : ℝ) ≤ ((N : ℝ) + 1) ^ m := by
  classical
  have h1 : 𝒟 ⊆ (Finset.univ : Finset (Fin m → Option (Fin N))).image fun f =>
      Finset.univ.filter fun i => ∃ a, f a = some i := by
    intro t ht
    obtain ⟨g⟩ : Nonempty (t ↪ Fin m) := by
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe, Fintype.card_fin]
      exact h t ht
    refine Finset.mem_image.2 ⟨fun a => if h : ∃ i, g i = a then some h.choose.val else none,
      Finset.mem_univ _, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      split_ifs at ha with h2
      rw [← Option.some.inj ha]
      exact h2.choose.property
    · intro hi
      have h2 : ∃ j, g j = g ⟨i, hi⟩ := ⟨_, rfl⟩
      refine ⟨g ⟨i, hi⟩, ?_⟩
      rw [dite_eq_left h2, g.injective h2.choose_spec]
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin] at h2
  exact_mod_cast h2

/-- A frame of `k` vectors needs `k` sites. -/
theorem last_frame_card {k : ℕ} {U : Matrix (Fin N) (Fin k) ℂ} {t : Finset (Fin N)}
    (h : TwoGauss.IsFrame U t) : k ≤ N := by
  have h1 := congrArg Matrix.rank h.1
  rw [rank_one, Fintype.card_fin] at h1
  have h2 := (rank_mul_le_right Uᴴ U).trans U.rank_le_height
  omega

end Patch

/-! ### The two grid intervals -/

section Grid

variable {n : ℕ}

/-- The normalized coefficients `√v_j/s` of the draws between the nodes `k` and `k'`. -/
def last_dir (g : GridNodes n) (γ : ℝ) (k k' : ℕ) (s : ℝ) (j : Fin n) : ℝ :=
  if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then √(g.stepVar γ j) / s else 0

/-- The step variances are nonnegative. -/
private theorem last_step_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : Fin n) :
    0 ≤ g.stepVar γ j := by
  have h : g.time j.castSucc ≤ g.time j.succ := (g.strictMono (Fin.castSucc_lt_succ (i := j))).le
  unfold GridNodes.stepVar remVar
  exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hγ.le)

/-- The step variances between two nodes telescope. -/
private theorem last_step_sum (g : GridNodes n) (γ : ℝ) {k k' : ℕ} (hk : k ≤ k')
    (hn : k' ≤ n) : ∑ j : Fin n, (if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then g.stepVar γ j else 0) =
      remVar γ (gridTime g k) - remVar γ (gridTime g k') := by
  have hstep : ∀ j : Fin n, g.stepVar γ j =
      remVar γ (gridTime g j) - remVar γ (gridTime g (j + 1)) := fun j => by
    unfold GridNodes.stepVar gridTime
    congr 3 <;> ext <;> simp
  have hset : (Finset.range n).filter (fun i => k ≤ i ∧ i < k') = Finset.Ico k k' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_congr rfl fun j _ => by rw [hstep j],
    Fin.sum_univ_eq_sum_range (fun i => if k ≤ i ∧ i < k' then
      remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) else 0) n,
    ← Finset.sum_filter, hset, Finset.sum_Ico_eq_sum_range]
  have htel := Finset.sum_range_sub' (fun i => remVar γ (gridTime g (k + i))) (k' - k)
  simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hk] at htel
  exact htel

/-- The coefficients form a unit vector when `s²` is the variance of the interval. -/
theorem last_dir_sq (g : GridNodes n) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    {k k' : ℕ} (hk : k ≤ k') (hn : k' ≤ n)
    (h : remVar γ (gridTime g k) - remVar γ (gridTime g k') = s ^ 2) :
    ∑ j, last_dir g γ k k' s j ^ 2 = 1 := by
  have h1 : ∀ j, last_dir g γ k k' s j ^ 2 =
      (if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then g.stepVar γ j else 0) / s ^ 2 := fun j => by
    unfold last_dir
    split_ifs
    · rw [div_pow, Real.sq_sqrt (last_step_nonneg g hγ j)]
    · simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, last_step_sum g γ hk hn, h,
    div_self (by positivity)]

/-- The sum of the weighted coefficients. -/
private theorem last_dir_sum (g : GridNodes n) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    {k k' m : ℕ} (hk : k ≤ k') (hn : k' ≤ n) (hm : k' ≤ m)
    (h : remVar γ (gridTime g k) - remVar γ (gridTime g k') = s ^ 2) :
    ∑ j : Fin n, (if (j : ℕ) < m then √(g.stepVar γ j) * last_dir g γ k k' s j else 0) =
      s := by
  have h1 : ∀ j : Fin n, (if (j : ℕ) < m then √(g.stepVar γ j) * last_dir g γ k k' s j
      else 0) = (if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then g.stepVar γ j else 0) / s := fun j => by
    unfold last_dir
    by_cases h2 : k ≤ (j : ℕ) ∧ (j : ℕ) < k'
    · rw [ite_eq_left (h2.2.trans_le hm), ite_eq_left h2, ite_eq_left h2, mul_div_assoc',
        Real.mul_self_sqrt (last_step_nonneg g hγ j)]
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, zero_div, ite_self]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, last_step_sum g γ hk hn, h, sq,
    mul_div_assoc, div_self hs.ne', mul_one]

/-- Disjoint intervals have orthogonal coefficients. -/
theorem last_dir_orth (g : GridNodes n) (γ s s' : ℝ) {k₁ k₂ k₃ : ℕ} :
    ∑ j, last_dir g γ k₁ k₂ s j * last_dir g γ k₂ k₃ s' j = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold last_dir
  split_ifs with h1 h2
  · omega
  all_goals simp

variable {ι : Type} [Fintype ι] {N : ℕ} {Ωs : Fin (n + 1) → Type}

omit [Fintype ι] in
/-- The native potential after the exchange: at the exchanged sites the two increments are `X` and
`Z`. -/
theorem last_swap_X (g : GridNodes n) {γ σ s : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hs : 0 < s) {k₁ k₂ k₃ m : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (h3 : k₃ ≤ n) (hm : k₃ ≤ m)
    (hv : remVar γ (gridTime g k₁) - remVar γ (gridTime g k₂) = σ ^ 2)
    (hw : remVar γ (gridTime g k₂) - remVar γ (gridTime g k₃) = s ^ 2) {e : Fin N → ι}
    (he : Function.Injective e) (ω : GridSpace ι n Ωs) (p q : (Fin N → ℝ) × (Fin N → ℝ))
    (i : Fin N) :
    gridX g γ m (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₂ k₃ s) e ω p)
        (e i) -
      gridX g γ m (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₂ k₃ s) e ω q)
        (e i) = p.1 i - q.1 i + (p.2 i - q.2 i) := by
  set a := last_dir g γ k₁ k₂ σ
  set b := last_dir g γ k₂ k₃ s
  have h1 := last_dir_sum g hγ hσ h12 (h23.trans h3) (h23.trans hm) hv
  have h2 := last_dir_sum g hγ hs h23 h3 hm hw
  unfold gridX last_swap
  rw [← Finset.sum_sub_distrib]
  simp only [last_put_at σ s a b he]
  have h4 : ∀ j : Fin n, ((if (j : ℕ) < m then √(g.stepVar γ j) * (ω.2.1 j (e i) +
        (a j * (p.1 i / σ - ∑ k, a k * ω.2.1 k (e i)) +
          b j * (p.2 i / s - ∑ k, b k * ω.2.1 k (e i)))) else 0) -
      if (j : ℕ) < m then √(g.stepVar γ j) * (ω.2.1 j (e i) +
        (a j * (q.1 i / σ - ∑ k, a k * ω.2.1 k (e i)) +
          b j * (q.2 i / s - ∑ k, b k * ω.2.1 k (e i)))) else 0) =
      (if (j : ℕ) < m then √(g.stepVar γ j) * a j else 0) * ((p.1 i - q.1 i) / σ) +
      (if (j : ℕ) < m then √(g.stepVar γ j) * b j else 0) * ((p.2 i - q.2 i) / s) := fun j => by
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, h1, h2, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hs.ne']

omit [Fintype ι] in
/-- The native potential does not change at the other sites. -/
theorem last_swap_X_off (g : GridNodes n) (γ σ s : ℝ) (a b : Fin n → ℝ) {m : ℕ}
    {e : Fin N → ι} (ω : GridSpace ι n Ωs) (p : (Fin N → ℝ) × (Fin N → ℝ)) {z : ι}
    (hz : ∀ i, e i ≠ z) : gridX g γ m (last_swap σ s a b e ω p) z = gridX g γ m ω z := by
  unfold gridX last_swap
  exact Finset.sum_congr rfl fun j _ => by
    dsimp only
    rw [last_put_off σ s a b _ _ _ hz]

omit [Fintype ι] in
/-- The draws before the first interval do not change. -/
theorem last_swap_past (g : GridNodes n) (γ σ s : ℝ) {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂)
    {e : Fin N → ι} (ω : GridSpace ι n Ωs) (p : (Fin N → ℝ) × (Fin N → ℝ)) (j : Fin n)
    (hj : (j : ℕ) < k₁) :
    (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₂ k₃ s) e ω p).2.1 j =
      ω.2.1 j := by
  funext z
  have h1 : last_dir g γ k₁ k₂ σ j = 0 := by
    unfold last_dir
    exact ite_eq_right fun h => by omega
  have h2 : last_dir g γ k₂ k₃ s j = 0 := by
    unfold last_dir
    exact ite_eq_right fun h => by omega
  change last_put _ _ _ _ _ _ _ _ _ = _
  unfold last_put
  simp [h1, h2]

omit [Fintype ι] in
/-- A second exchange forgets the first one. -/
theorem last_swap_swap (g : GridNodes n) {γ σ s : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hs : 0 < s) {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (h3 : k₃ ≤ n)
    (hv : remVar γ (gridTime g k₁) - remVar γ (gridTime g k₂) = σ ^ 2)
    (hw : remVar γ (gridTime g k₂) - remVar γ (gridTime g k₃) = s ^ 2) {e : Fin N → ι}
    (he : Function.Injective e) (ω : GridSpace ι n Ωs) (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₂ k₃ s) e
        (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₂ k₃ s) e ω p) q =
      last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₂ k₃ s) e ω q := by
  unfold last_swap
  rw [last_put_put σ s (last_dir_sq g hγ hσ h12 (h23.trans h3) hv)
    (last_dir_sq g hγ hs h23 h3 hw) (last_dir_orth g γ σ s) he]

end Grid

end Anderson2D.Inner
