module

public import Anderson2D.Assign.Defs
public import Anderson2D.Host.Cost

/-!
# The exponential moment of the costs

(27.1) [low:C:1], (28.2) [low:M:2] and the budget event of §§27.4 and 28.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

section Moment

/-- A bound on the integrals of `g` over the sets of a sub-σ-algebra passes to every nonnegative
factor that is measurable for it. -/
private lemma moment_lintegral_mul_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (hm : m ≤ mΩ) {g F : Ω → ℝ≥0∞} (hg : Measurable g) (hF : Measurable[m] F) (c : ℝ≥0∞)
    (h : ∀ E, MeasurableSet[m] E → ∫⁻ ω in E, g ω ∂P ≤ c * P E) :
    ∫⁻ ω, F ω * g ω ∂P ≤ c * ∫⁻ ω, F ω ∂P := by
  have hle : (P.withDensity g).trim hm ≤ c • P.trim hm := by
    refine Measure.le_iff.2 fun E hE => ?_
    rw [smul_apply, trim_measurableSet_eq hm hE, trim_measurableSet_eq hm hE,
      withDensity_apply _ (hm E hE), smul_eq_mul]
    exact h E hE
  have h1 := lintegral_mono' hle (le_refl F)
  rw [lintegral_trim hm hF, lintegral_smul_measure, lintegral_trim hm hF,
    lintegral_withDensity_eq_lintegral_mul _ hg (hF.mono hm le_rfl), smul_eq_mul] at h1
  simpa only [Pi.mul_apply, mul_comm] using h1

/-- A product of nonnegative factors adapted to a filtration, integrated from the last factor
down. -/
private lemma moment_lintegral_prod_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω) (hmono : Monotone ℱ) (mm : ℕ)
    (φ : Fin mm → Ω → ℝ≥0∞) (hφ : ∀ i : Fin mm, Measurable[ℱ (i + 1)] (φ i)) (c : Fin mm → ℝ≥0∞)
    (h : ∀ i : Fin mm, ∀ F : Ω → ℝ≥0∞, Measurable[ℱ i] F →
      ∫⁻ ω, F ω * φ i ω ∂P ≤ c i * ∫⁻ ω, F ω ∂P) :
    ∫⁻ ω, ∏ i, φ i ω ∂P ≤ ∏ i, c i := by
  induction mm with
  | zero => simp
  | succ mm ih =>
    simp only [Fin.prod_univ_castSucc]
    refine (h (Fin.last mm) (fun ω => ∏ i : Fin mm, φ i.castSucc ω) ?_).trans ?_
    · refine Finset.measurable_prod _ fun i _ => (hφ i.castSucc).mono (hmono ?_) le_rfl
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
    · rw [mul_comm (∏ i : Fin mm, c i.castSucc)]
      gcongr
      exact ih (fun i => φ i.castSucc) (fun i => hφ i.castSucc) _ fun i => h i.castSucc

/-- The static exponential estimate in the common form of (27.1) [low:C:1] and (28.2) [low:M:2].
-/
theorem position_moment {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (mm : ℕ) (ℱ : ℕ → MeasurableSpace Ω) (hmono : Monotone ℱ) (hle : ∀ i, ℱ i ≤ mΩ)
    (X : Fin mm → Ω → ℝ) (hX0 : ∀ i ω, 0 ≤ X i ω) (hXm : ∀ i : Fin mm, Measurable[ℱ (i + 1)] (X i))
    (ε : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ i : Fin mm, ∀ E, MeasurableSet[ℱ i] E →
      ∫⁻ ω in E ∩ {ω | 0 < X i ω}, ENNReal.ofReal (Real.exp (1 / 16 * X i ω)) ∂P ≤
        ENNReal.ofReal ε * P E)
    {σ : Type} [Fintype σ] [DecidableEq σ] (pos : Fin mm → σ) (Nst : ℕ)
    (hN : ∀ A, (Finset.univ.filter fun i => pos i = A).card ≤ Nst) (S : Finset σ) :
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < ∑ i ∈ Finset.univ.filter fun i => pos i = A, X i ω},
      ENNReal.ofReal (Real.exp (1 / 16 * ∑ A ∈ S,
        ∑ i ∈ Finset.univ.filter fun i => pos i = A, X i ω)) ∂P ≤
      ENNReal.ofReal ((Nst * ε * (1 + ε) ^ Nst) ^ S.card) := by
  classical
  set fib : σ → Finset (Fin mm) := fun A => Finset.univ.filter fun i => pos i = A with hfib
  set J : Finset (Fin mm) := Finset.univ.filter fun i => pos i ∈ S with hJ
  set f : Fin mm → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (1 / 16 * X i ω)) with hf
  set χ : Fin mm → Ω → ℝ≥0∞ := fun i => {ω | 0 < X i ω}.indicator 1 with hχ
  -- the factors: a witness position carries the indicator of a positive cost
  set W : (∀ A ∈ S, Fin mm) → Fin mm → Prop :=
    fun w i => ∃ h : pos i ∈ S, w (pos i) h = i with hW
  set φ : (∀ A ∈ S, Fin mm) → Fin mm → Ω → ℝ≥0∞ := fun w i ω =>
    (if W w i then χ i ω else 1) * (if pos i ∈ S then f i ω else 1) with hφ
  set c : (∀ A ∈ S, Fin mm) → Fin mm → ℝ≥0∞ := fun w i =>
    (if W w i then ENNReal.ofReal ε else 1) *
      (if pos i ∈ S then ENNReal.ofReal (1 + ε) else 1) with hc
  have hmem : ∀ w ∈ S.pi fib, ∀ A (hA : A ∈ S), pos (w A hA) = A := by
    intro w hw A hA
    exact (Finset.mem_filter.1 (Finset.mem_pi.1 hw A hA)).2
  have hpos : ∀ i : Fin mm, MeasurableSet[ℱ (i + 1)] {ω | 0 < X i ω} := fun i =>
    @measurableSet_lt ℝ Ω _ _ _ (ℱ (i + 1)) _ _ _ _ _ measurable_const (hXm i)
  have hfm : ∀ i : Fin mm, Measurable[ℱ (i + 1)] (f i) := fun i =>
    (Real.measurable_exp.comp ((hXm i).const_mul _)).ennreal_ofReal
  have hχm : ∀ i : Fin mm, Measurable[ℱ (i + 1)] (χ i) := fun i =>
    Measurable.indicator measurable_const (hpos i)
  have hφm : ∀ w (i : Fin mm), Measurable[ℱ (i + 1)] (φ w i) := by
    intro w i
    refine Measurable.mul ?_ ?_
    · by_cases h : W w i
      · simpa only [ite_eq_left h] using hχm i
      · simp only [ite_eq_right h, measurable_const]
    · by_cases h : pos i ∈ S
      · simpa only [ite_eq_left h] using hfm i
      · simp only [ite_eq_right h, measurable_const]
  have hφm' : ∀ w (i : Fin mm), Measurable (φ w i) := fun w i => (hφm w i).mono (hle _) le_rfl
  have h1ε : ENNReal.ofReal (1 + ε) = 1 + ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_add zero_le_one hε, ENNReal.ofReal_one]
  -- one step of the backward iteration
  have hstep : ∀ i : Fin mm, ∀ F : Ω → ℝ≥0∞, Measurable[ℱ i] F →
      ∫⁻ ω, F ω * (χ i ω * f i ω) ∂P ≤ ENNReal.ofReal ε * ∫⁻ ω, F ω ∂P := by
    intro i F hF
    refine moment_lintegral_mul_le P (hle i) (g := fun ω => χ i ω * f i ω)
      (((hχm i).mono (hle _) le_rfl).mul ((hfm i).mono (hle _) le_rfl)) hF _ fun E hE => ?_
    have e : (fun ω => χ i ω * f i ω) = {ω | 0 < X i ω}.indicator (f i) := by
      funext ω
      by_cases h : ω ∈ {ω | 0 < X i ω}
      · simp only [hχ, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      · simp only [hχ, Set.indicator_of_notMem h, zero_mul]
    rw [e, setLIntegral_indicator (hle _ _ (hpos i)), Set.inter_comm]
    exact h1 i E hE
  have hfle : ∀ i ω, f i ω ≤ 1 + χ i ω * f i ω := by
    intro i ω
    by_cases h : ω ∈ {ω | 0 < X i ω}
    · simp only [hχ, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      exact le_add_self
    · have h0 : X i ω = 0 := le_antisymm (not_lt.1 h) (hX0 i ω)
      simp only [hf, h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
  have hstep' : ∀ i : Fin mm, ∀ F : Ω → ℝ≥0∞, Measurable[ℱ i] F →
      ∫⁻ ω, F ω * f i ω ∂P ≤ ENNReal.ofReal (1 + ε) * ∫⁻ ω, F ω ∂P := by
    intro i F hF
    have hF' : Measurable F := hF.mono (hle _) le_rfl
    calc ∫⁻ ω, F ω * f i ω ∂P
        ≤ ∫⁻ ω, (F ω + F ω * (χ i ω * f i ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          calc F ω * f i ω ≤ F ω * (1 + χ i ω * f i ω) := by gcongr; exact hfle i ω
            _ = F ω + F ω * (χ i ω * f i ω) := by rw [mul_add, mul_one]
      _ = ∫⁻ ω, F ω ∂P + ∫⁻ ω, F ω * (χ i ω * f i ω) ∂P := lintegral_add_left hF' _
      _ ≤ ∫⁻ ω, F ω ∂P + ENNReal.ofReal ε * ∫⁻ ω, F ω ∂P := by gcongr; exact hstep i F hF
      _ = ENNReal.ofReal (1 + ε) * ∫⁻ ω, F ω ∂P := by rw [h1ε, add_mul, one_mul]
  have hfac : ∀ w, ∀ i : Fin mm, ∀ F : Ω → ℝ≥0∞, Measurable[ℱ i] F →
      ∫⁻ ω, F ω * φ w i ω ∂P ≤ c w i * ∫⁻ ω, F ω ∂P := by
    intro w i F hF
    by_cases hWi : W w i
    · have hS : pos i ∈ S := hWi.1
      simp only [hφ, hc, ite_eq_left hWi, ite_eq_left hS]
      refine (hstep i F hF).trans ?_
      gcongr
      calc ENNReal.ofReal ε = ENNReal.ofReal ε * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (1 + ε) := by
          gcongr
          rw [h1ε]
          exact le_self_add
    · by_cases hS : pos i ∈ S
      · simp only [hφ, hc, ite_eq_right hWi, ite_eq_left hS, one_mul]
        exact hstep' i F hF
      · simp only [hφ, hc, ite_eq_right hWi, ite_eq_right hS, one_mul, mul_one, le_refl]
  -- the bound of one choice of witnesses
  set B : ℝ≥0∞ := ENNReal.ofReal ε ^ S.card * (ENNReal.ofReal (1 + ε) ^ Nst) ^ S.card with hB
  have hJcard : J.card ≤ Nst * S.card := by
    have hsub : J ⊆ S.biUnion fib := by
      intro i hi
      exact Finset.mem_biUnion.2 ⟨pos i, (Finset.mem_filter.1 hi).2,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    calc J.card ≤ (S.biUnion fib).card := Finset.card_le_card hsub
      _ ≤ ∑ A ∈ S, (fib A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ S, Nst := Finset.sum_le_sum fun A _ => hN A
      _ = Nst * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hBw : ∀ w ∈ S.pi fib, ∏ i, c w i ≤ B := by
    intro w hw
    have hWset : (Finset.univ.filter fun i => W w i) =
        S.attach.image fun A => w A.val A.property := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨h, e⟩
        exact ⟨⟨pos i, h⟩, e⟩
      · rintro ⟨⟨A, hA⟩, rfl⟩
        have key : ∀ A' (hA' : A' ∈ S), A' = A → w A' hA' = w A hA := by
          rintro A' hA' rfl
          rfl
        have hp := hmem w hw A hA
        exact ⟨by rw [hp]; exact hA, key _ _ hp⟩
    have hWcard : (Finset.univ.filter fun i => W w i).card = S.card := by
      rw [hWset, Finset.card_image_of_injective, Finset.card_attach]
      rintro ⟨A, hA⟩ ⟨A', hA'⟩ h
      have h2 := congrArg pos h
      simp only [hmem w hw] at h2
      exact Subtype.ext h2
    have e : ∏ i, c w i = ENNReal.ofReal ε ^ S.card * ENNReal.ofReal (1 + ε) ^ J.card := by
      simp only [hc]
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
        Finset.prod_const, Finset.prod_const, hWcard]
    rw [e, hB, ← pow_mul]
    gcongr
    rw [h1ε]
    exact le_self_add
  have hcard : (S.pi fib).card ≤ Nst ^ S.card := by
    rw [Finset.card_pi]
    exact Finset.prod_le_pow_card _ _ _ fun A _ => hN A
  -- the union over the witnesses
  have hpt : ∀ ω ∈ {ω | ∀ A ∈ S, 0 < ∑ i ∈ fib A, X i ω},
      ENNReal.ofReal (Real.exp (1 / 16 * ∑ A ∈ S, ∑ i ∈ fib A, X i ω)) ≤
        ∑ w ∈ S.pi fib, ∏ i, φ w i ω := by
    intro ω hω
    have hex : ∀ A ∈ S, ∃ i ∈ fib A, 0 < X i ω := by
      intro A hA
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hω A hA).ne'
      exact ⟨i, hi, lt_of_le_of_ne (hX0 i ω) hne.symm⟩
    choose w hw hwpos using hex
    have hwm : w ∈ S.pi fib := Finset.mem_pi.2 hw
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) hwm)
    have e1 : ∀ i, φ w i ω = if pos i ∈ S then f i ω else 1 := by
      intro i
      by_cases hWi : W w i
      · obtain ⟨h, e⟩ := hWi
        have hX : 0 < X i ω := by
          have h3 := hwpos (pos i) h
          rwa [e] at h3
        have hχ1 : χ i ω = 1 := by
          simp only [hχ, Set.indicator_of_mem (show ω ∈ {ω | 0 < X i ω} from hX), Pi.one_apply]
        simp only [hφ, hχ1, ite_self, one_mul]
      · simp only [hφ, ite_eq_right hWi, one_mul]
    simp only [e1]
    rw [← Finset.prod_filter]
    have e2 : ∑ A ∈ S, ∑ i ∈ fib A, X i ω = ∑ i ∈ J, X i ω := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := S) (g := pos)
        (fun i hi => (Finset.mem_filter.1 hi).2) (fun i => X i ω)]
      refine Finset.sum_congr rfl fun A hA => Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [hfib, hJ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hA, h⟩, fun h => h.2⟩
    rw [e2, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have hGm : Measurable fun ω => ∑ w ∈ S.pi fib, ∏ i, φ w i ω :=
    Finset.measurable_sum _ fun w _ => Finset.measurable_prod _ fun i _ => hφm' w i
  refine (setLIntegral_mono hGm hpt).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_finsetSum _ fun w _ => Finset.measurable_prod _ fun i _ => hφm' w i]
  calc ∑ w ∈ S.pi fib, ∫⁻ ω, ∏ i, φ w i ω ∂P
      ≤ ∑ _w ∈ S.pi fib, B := Finset.sum_le_sum fun w hw =>
        (moment_lintegral_prod_le P ℱ hmono mm (φ w) (hφm w) (c w) (hfac w)).trans (hBw w hw)
    _ = (S.pi fib).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nst ^ S.card : ℕ) : ℝ≥0∞) * B := by gcongr
    _ = ENNReal.ofReal ((Nst * ε * (1 + ε) ^ Nst) ^ S.card) := by
      have h0 : 0 ≤ 1 + ε := by linarith
      rw [hB, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
        mul_pow, mul_pow, Nat.cast_pow, mul_assoc]

variable {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The product law of the grid space is a probability measure. -/
private lemma moment_gridProb {ι : Type*} [Fintype ι] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (gridMeasure (ι := ι) (n := n) P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  unfold gridMeasure
  infer_instance

/-- `ε_M` is nonnegative. -/
private lemma moment_epsM_nonneg (Hrej Hact : ℝ) : 0 ≤ epsM Hrej Hact := by
  have h : 0 ≤ Host.costConst (1 / 2) := by
    unfold Host.costConst
    positivity
  unfold epsM
  exact mul_nonneg (by norm_num)
    (le_min (Real.sqrt_nonneg _) (mul_nonneg h (Real.exp_pos _).le))

/-- A sum of terms that are each `0` or above `H ≥ 0` is `0` or above `H`. -/
private lemma moment_sum_zero_or_lt {ι : Type*} (s : Finset ι) (f : ι → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i ∈ s, f i = 0 ∨ H < f i) : ∑ i ∈ s, f i = 0 ∨ H < ∑ i ∈ s, f i := by
  by_cases h0 : ∀ i ∈ s, f i = 0
  · exact Or.inl (Finset.sum_eq_zero h0)
  · push Not at h0
    obtain ⟨i, hi, hne⟩ := h0
    refine Or.inr (((h i hi).resolve_left hne).trans_le
      (Finset.single_le_sum (fun j hj => ?_) hi))
    rcases h j hj with e | e <;> linarith

/-- A balanced division of an axis of `k` tiles into `⌊k/m⌋` intervals has at most `2m` tiles in
each interval. -/
private lemma moment_card_interval (k q mt : ℕ) [NeZero k] (hq : q = k / mt) (hmt : mt ≤ k)
    (h0 : 0 < mt) (r : ℕ) :
    (Finset.univ.filter fun x : Fin k =>
      Host.tileOf k q ((x.val : ℕ) : ZMod k) = r).card ≤ 2 * mt := by
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact (Nat.le_div_iff_mul_le h0).2 (by simpa using hmt)
  have hlt : k / q < 2 * mt := by
    rw [Nat.div_lt_iff_lt_mul hq1]
    have h1 : k < mt * (q + 1) := by
      rw [hq]
      exact Nat.lt_mul_div_succ k h0
    have h2 : mt ≤ mt * q := Nat.le_mul_of_pos_right mt hq1
    rw [mul_add, mul_one] at h1
    rw [mul_assoc]
    omega
  have hle : (Finset.univ.filter fun x : Fin k =>
      Host.tileOf k q ((x.val : ℕ) : ZMod k) = r).card ≤
      (Finset.Ico (Host.tileStart k q r) (Host.tileStart k q (r + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val : ℤ)) (fun x hx => ?_)
      fun x _ y _ h => Fin.ext (by simpa using h)
    have hr := (Finset.mem_filter.1 hx).2
    have hs := Host.tileOf_spec (L := k) hq1 ((x.val : ℕ) : ZMod k)
    rw [hr, ZMod.val_natCast_of_lt x.isLt] at hs
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hs.2.1, hs.2.2⟩)
  refine hle.trans ?_
  rw [Int.card_Ico]
  have h := (Host.tileStart_step (L := k) (k := q) hq1 (r : ℤ)).1
  simp only [Host.tileLen] at h
  generalize k / q = d at h hlt
  omega

/-- The cost moment and the budget event from the moments of the positions. -/
theorem cost_moment (F : Fr n) {Hact Hrej acap : ℝ} (hact : 0 ≤ Hact) (hac : 0 ≤ acap * F.K)
    {la : I → Tl k} {lev : I → ℕ} {W : HistProp np n} {Wx : I → HistProp np n}
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    {q mt : ℕ} (hq : SuperOK k q F.N mt) (ϱ : ℝ)
    (hϱ : let Nst : ℕ := 4 * mt ^ 2 * (F.N + 1)
      Nst * epsM Hrej Hact * (1 + epsM Hrej Hact) ^ Nst ≤ ϱ) :
    CostMoment F Hact ϱ q P As ∧ BudgetEvent F Hact ϱ acap q P As := by
  classical
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site L) (n := n) P) := moment_gridProb P
  set Nst : ℕ := 4 * mt ^ 2 * (F.N + 1) with hNst
  have hε : 0 ≤ epsM Hrej Hact := moment_epsM_nonneg _ _
  have hϱ' : (Nst : ℝ) * epsM Hrej Hact * (1 + epsM Hrej Hact) ^ Nst ≤ ϱ := hϱ
  have hb0 : 0 ≤ (Nst : ℝ) * epsM Hrej Hact * (1 + epsM Hrej Hact) ^ Nst := by positivity
  have hϱ0 : 0 ≤ ϱ := hb0.trans hϱ'
  have hchg : ∀ j a ω, chg F natD Hact q As j a ω = 0 ∨ Hact < chg F natD Hact q As j a ω := by
    intro j a ω
    unfold chg
    dsimp only
    split_ifs with h1
    · exact Or.inr h1
    · exact Or.inl rfl
  have hchg0 : ∀ j a ω, 0 ≤ chg F natD Hact q As j a ω := by
    intro j a ω
    rcases hchg j a ω with e | e <;> linarith
  have hBA : ∀ ω A, BA F natD Hact q As ω A = ∑ a : Tl k,
      if InSuper k q A a then ∑ j ∈ Finset.range (F.N + 1), chg F natD Hact q As j a ω else 0 :=
    fun _ _ => rfl
  have hzero : ∀ ω A, BA F natD Hact q As ω A = 0 ∨ Hact < BA F natD Hact q As ω A := by
    intro ω A
    rw [hBA]
    refine moment_sum_zero_or_lt _ _ hact fun a _ => ?_
    split_ifs
    · exact moment_sum_zero_or_lt _ _ hact fun j _ => hchg j a ω
    · exact Or.inl rfl
  obtain ⟨e, ℱ, hmono, hle, hm, hb⟩ := h.mom q mt hq
  have hmt0 : 0 < mt := by
    have := hq.2.2
    omega
  have hq1 : 1 ≤ q := by
    rw [hq.2.1]
    exact (Nat.le_div_iff_mul_le hmt0).2 (by simpa using hq.1)
  -- the supertile of a fine tile
  set sup : Tl k → Tl q := fun a =>
    (⟨Host.tileOf k q ((a.1.val : ℕ) : ZMod k), (Host.tileOf_spec (L := k) hq1 _).1⟩,
      ⟨Host.tileOf k q ((a.2.val : ℕ) : ZMod k), (Host.tileOf_spec (L := k) hq1 _).1⟩) with hsupd
  have hsup : ∀ a A, InSuper k q A a ↔ sup a = A := by
    intro a A
    simp only [InSuper, hsupd, Prod.ext_iff, Fin.ext_iff]
  have hcard : ∀ A, (Finset.univ.filter fun i => sup (e i).2 = A).card ≤ Nst := by
    intro A
    have h1 : (Finset.univ.filter fun i => sup (e i).2 = A).card ≤
        ((Finset.univ : Finset (Fin (F.N + 1))) ×ˢ
          (Finset.univ.filter fun a => sup a = A)).card := by
      refine Finset.card_le_card_of_injOn e (fun i hi => ?_) e.injective.injOn
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩⟩)
    have h2 : (Finset.univ.filter fun a => sup a = A).card ≤ (2 * mt) * (2 * mt) := by
      have hsub : (Finset.univ.filter fun a => sup a = A) ⊆
          (Finset.univ.filter fun x : Fin k =>
              Host.tileOf k q ((x.val : ℕ) : ZMod k) = A.1.val) ×ˢ
            (Finset.univ.filter fun x : Fin k =>
              Host.tileOf k q ((x.val : ℕ) : ZMod k) = A.2.val) := by
        intro a ha
        have h3 := (hsup a A).2 (Finset.mem_filter.1 ha).2
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h3.1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h3.2⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (moment_card_interval k q mt hq.2.1 hq.1 hmt0 _)
        (moment_card_interval k q mt hq.2.1 hq.1 hmt0 _)
    refine h1.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hNst]
    calc (F.N + 1) * (Finset.univ.filter fun a => sup a = A).card
        ≤ (F.N + 1) * ((2 * mt) * (2 * mt)) := Nat.mul_le_mul_left _ h2
      _ = 4 * mt ^ 2 * (F.N + 1) := by ring
  have hsum : ∀ ω A, ∑ i ∈ Finset.univ.filter (fun i => sup (e i).2 = A),
      chg F natD Hact q As (e i).1 (e i).2 ω = BA F natD Hact q As ω A := by
    intro ω A
    rw [Finset.sum_filter, Equiv.sum_comp e (fun p : Fin (F.N + 1) × Tl k =>
      if sup p.2 = A then chg F natD Hact q As p.1 p.2 ω else 0),
      Fintype.sum_prod_type_right, hBA]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : sup a = A
    · simp only [ite_eq_left h1, ite_eq_left ((hsup a A).2 h1)]
      exact Fin.sum_univ_eq_sum_range (fun j => chg F natD Hact q As j a ω) _
    · have h2 : ¬InSuper k q A a := fun h => h1 ((hsup a A).1 h)
      simp only [ite_eq_right h1, ite_eq_right h2, Finset.sum_const_zero]
  have main : ∀ S : Finset (Tl q),
      ∫⁻ ω in {ω | ∀ A ∈ S, 0 < BA F natD Hact q As ω A},
        ENNReal.ofReal (Real.exp (1 / 16 * ∑ A ∈ S, BA F natD Hact q As ω A)) ∂(gridMeasure P) ≤
        ENNReal.ofReal (ϱ ^ S.card) := by
    intro S
    have h1 := position_moment (gridMeasure P) _ ℱ hmono hle
      (fun i ω => chg F natD Hact q As (e i).1 (e i).2 ω) (fun i ω => hchg0 _ _ ω) hm
      (epsM Hrej Hact) hε hb (fun i => sup (e i).2) Nst hcard S
    simp only [hsum] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb0 hϱ' _))
  refine ⟨⟨hzero, main⟩, ?_⟩
  -- the budget event
  have hchgm : ∀ j ∈ Finset.range (F.N + 1), ∀ a, Measurable (chg F natD Hact q As j a) := by
    intro j hj a
    have h1 := (hm (e.symm (⟨j, Finset.mem_range.1 hj⟩, a))).mono (hle _) le_rfl
    rwa [e.apply_symm_apply] at h1
  have hBAm : ∀ A, Measurable fun ω => BA F natD Hact q As ω A := by
    intro A
    simp only [hBA]
    refine Finset.measurable_sum _ fun a _ => ?_
    split_ifs
    · exact Finset.measurable_sum _ fun j hj => hchgm j hj a
    · exact measurable_const
  have hA : ∀ A, gridMeasure P {ω | acap * F.K < BA F natD Hact q As ω A} ≤
      ENNReal.ofReal (ϱ * Real.exp (-(acap * F.K) / 16)) := by
    intro A
    have h1 := main {A}
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton, Finset.card_singleton,
      pow_one] at h1
    set s := {ω | acap * F.K < BA F natD Hact q As ω A} with hs
    have h2 : ENNReal.ofReal (Real.exp (1 / 16 * (acap * F.K))) * gridMeasure P s ≤
        ENNReal.ofReal ϱ := by
      refine le_trans ?_ h1
      calc ENNReal.ofReal (Real.exp (1 / 16 * (acap * F.K))) * gridMeasure P s
          = ∫⁻ _ in s, ENNReal.ofReal (Real.exp (1 / 16 * (acap * F.K))) ∂(gridMeasure P) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in s, ENNReal.ofReal (Real.exp (1 / 16 * BA F natD Hact q As ω A))
              ∂(gridMeasure P) := by
            refine setLIntegral_mono
              (Real.measurable_exp.comp ((hBAm A).const_mul _)).ennreal_ofReal fun ω hω => ?_
            have h3 : acap * F.K < BA F natD Hact q As ω A := hω
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
        _ ≤ ∫⁻ ω in {ω | 0 < BA F natD Hact q As ω A},
              ENNReal.ofReal (Real.exp (1 / 16 * BA F natD Hact q As ω A)) ∂(gridMeasure P) :=
            lintegral_mono_set fun ω hω => lt_of_le_of_lt hac hω
    have h4 : ENNReal.ofReal (Real.exp (-(acap * F.K) / 16)) *
        ENNReal.ofReal (Real.exp (1 / 16 * (acap * F.K))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -(acap * F.K) / 16 + 1 / 16 * (acap * F.K) = 0 by ring, Real.exp_zero,
        ENNReal.ofReal_one]
    calc gridMeasure P s = ENNReal.ofReal (Real.exp (-(acap * F.K) / 16)) *
          (ENNReal.ofReal (Real.exp (1 / 16 * (acap * F.K))) * gridMeasure P s) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(acap * F.K) / 16)) * ENNReal.ofReal ϱ := by gcongr
      _ = ENNReal.ofReal (ϱ * Real.exp (-(acap * F.K) / 16)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  unfold BudgetEvent
  have hU : {ω | ∃ A, acap * F.K < BA F natD Hact q As ω A} =
      ⋃ A, {ω | acap * F.K < BA F natD Hact q As ω A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hU]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun A _ => hA A).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul]
  congr 1
  ring

/-- The rates. Central, `H_rej = 2^{19}(2D₁ + 34)Λ`: `ϱ = M^{−D₁}`. Transition, `H_act =
M^{.00014}`: `ϱ = e^{−H_act/32}`. -/
theorem cost_rates (D₁ c : ℝ) (hD : 0 < D₁) (hc : 0 < c) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ N mt : ℕ, (N : ℝ) + 1 ≤ c * Real.log M → (mt : ℝ) ≤ 2 * Real.log M ^ 2 →
    let Nst : ℕ := 4 * mt ^ 2 * (N + 1)
    (∀ Hact : ℝ, 0 ≤ Hact →
      Nst * epsM (2 ^ 19 * (2 * D₁ + 34) * Real.log M) Hact *
        (1 + epsM (2 ^ 19 * (2 * D₁ + 34) * Real.log M) Hact) ^ Nst ≤ M ^ (-D₁)) ∧
    ∀ Hrej : ℝ, Nst * epsM Hrej (M ^ (0.00014 : ℝ)) *
      (1 + epsM Hrej (M ^ (0.00014 : ℝ))) ^ Nst ≤ Real.exp (-M ^ (0.00014 : ℝ) / 32) := by
  have hC : 0 ≤ Host.costConst (1 / 2) := by
    unfold Host.costConst
    positivity
  set K₁ : ℝ := 2 ^ 9 * Real.sqrt (9 * Host.costConst (1 / 2)) with hK₁
  set K₂ : ℝ := 2 ^ 9 * Host.costConst (1 / 2) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (by norm_num) hC
  have ev : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x ∧
      Real.exp 1 * (16 * c * K₁) ≤ Real.exp (17 * x) / x ^ ((5 : ℕ) : ℝ) ∧
      32 * (Real.exp 1 * (16 * c * K₂)) ≤
        Real.exp (0.00014 * x) / x ^ ((5 : ℕ) : ℝ) :=
    (Filter.eventually_ge_atTop 1).and
      (((tendsto_exp_mul_div_rpow_atTop _ 17 (by norm_num)).eventually_ge_atTop _).and
        ((tendsto_exp_mul_div_rpow_atTop _ 0.00014 (by norm_num)).eventually_ge_atTop _))
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 ev
  refine ⟨Real.exp x₀, fun M hM N mt hN hmt => ?_⟩
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  obtain ⟨h1, h2, h3⟩ := hx _ ((Real.le_log_iff_exp_le hM0).2 hM)
  have eD : M ^ (-D₁) = Real.exp (-(D₁ * Real.log M)) := by
    rw [Real.rpow_def_of_pos hM0]
    congr 1
    ring
  have eα : M ^ (0.00014 : ℝ) = Real.exp (0.00014 * Real.log M) := by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  rw [eD]
  set Λ := Real.log M with hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hΛ5 : 0 < Λ ^ ((5 : ℕ) : ℝ) := Real.rpow_pos_of_pos hΛ0 _
  rw [le_div_iff₀ hΛ5, Real.rpow_natCast] at h2 h3
  intro Nst
  have hNst : (Nst : ℝ) ≤ 16 * c * Λ ^ 5 := by
    have e : (Nst : ℝ) = 4 * (mt : ℝ) ^ 2 * ((N : ℝ) + 1) := by
      simp only [Nst, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hmt2 : (mt : ℝ) ^ 2 ≤ (2 * Λ ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmt 2
    rw [e]
    calc 4 * (mt : ℝ) ^ 2 * ((N : ℝ) + 1) ≤ 4 * (2 * Λ ^ 2) ^ 2 * (c * Λ) :=
          mul_le_mul (by linarith) hN (by positivity) (by positivity)
      _ = 16 * c * Λ ^ 5 := by ring
  -- the common step
  have step : ∀ ε Kc δ τ : ℝ, 0 ≤ ε → ε ≤ Kc * Real.exp (-δ) → 0 ≤ Kc → 0 ≤ τ →
      Real.exp 1 * (16 * c * Kc) * Λ ^ 5 ≤ Real.exp (δ - τ) →
      (Nst : ℝ) * ε * (1 + ε) ^ Nst ≤ Real.exp (-τ) := by
    intro ε Kc δ τ hε hεK hKc hτ hmain
    have hxy : (Nst : ℝ) * ε ≤ 16 * c * Λ ^ 5 * (Kc * Real.exp (-δ)) :=
      mul_le_mul hNst hεK hε (by positivity)
    have hy : 16 * c * Λ ^ 5 * (Kc * Real.exp (-δ)) * Real.exp 1 ≤ Real.exp (-τ) := by
      have h4 := mul_le_mul_of_nonneg_right hmain (Real.exp_pos (-δ)).le
      rw [← Real.exp_add, show δ - τ + -δ = -τ by ring] at h4
      refine le_trans (le_of_eq ?_) h4
      ring
    have hτ1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hx1 : (Nst : ℝ) * ε ≤ 1 := by
      have h5 : 16 * c * Λ ^ 5 * (Kc * Real.exp (-δ)) ≤
          16 * c * Λ ^ 5 * (Kc * Real.exp (-δ)) * Real.exp 1 :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one)
      exact hxy.trans (h5.trans (hy.trans hτ1))
    have hpow : (1 + ε) ^ Nst ≤ Real.exp 1 := by
      have h6 : 1 + ε ≤ Real.exp ε := by
        rw [add_comm]
        exact Real.add_one_le_exp ε
      calc (1 + ε) ^ Nst ≤ Real.exp ε ^ Nst := pow_le_pow_left₀ (by positivity) h6 _
        _ = Real.exp (Nst * ε) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.2 hx1
    calc (Nst : ℝ) * ε * (1 + ε) ^ Nst
        ≤ 16 * c * Λ ^ 5 * (Kc * Real.exp (-δ)) * Real.exp 1 :=
          mul_le_mul hxy hpow (by positivity) (by positivity)
      _ ≤ Real.exp (-τ) := hy
  refine ⟨fun Hact _ => ?_, fun Hrej => ?_⟩
  · refine step _ K₁ ((D₁ + 17) * Λ) (D₁ * Λ) (moment_epsM_nonneg _ _) ?_ hK₁0
      (by positivity) ?_
    · have e1 : Real.exp (-(2 ^ 19 * (2 * D₁ + 34) * Λ) / 2 ^ 19) =
          Real.exp (-((D₁ + 17) * Λ)) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have e2 : Real.sqrt (Host.costConst (1 / 2) * (9 * Real.exp (-((D₁ + 17) * Λ)) ^ 2)) =
          Real.sqrt (9 * Host.costConst (1 / 2)) * Real.exp (-((D₁ + 17) * Λ)) := by
        rw [show Host.costConst (1 / 2) * (9 * Real.exp (-((D₁ + 17) * Λ)) ^ 2) =
          9 * Host.costConst (1 / 2) * Real.exp (-((D₁ + 17) * Λ)) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
      unfold epsM
      rw [e1, hK₁, mul_assoc, ← e2]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    · rw [show (D₁ + 17) * Λ - D₁ * Λ = 17 * Λ by ring]
      exact h2
  · rw [eα]
    set t : ℝ := Real.exp (0.00014 * Λ) with ht
    have ht0 : 0 < t := Real.exp_pos _
    rw [neg_div]
    refine step _ K₂ (t / 16) (t / 32) (moment_epsM_nonneg _ _) ?_ hK₂0 (by positivity) ?_
    · unfold epsM
      rw [hK₂, show -(t / 16) = -t / 16 by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    · rw [show t / 16 - t / 32 = t / 32 by ring]
      have h7 := Real.add_one_le_exp (t / 32)
      linarith

omit [NeZero L] [NeZero np] [NeZero k] [Fintype I] in
/-- A draw before the node `i` is measurable in the past of that node. -/
private lemma moment_draw_meas {ι : Type*} {m : ℕ} (i : Fin n) (hi : (i : ℕ) < m) :
    Measurable[gridPast (ι := ι) (n := n) (Ωs := Ωs) m]
      fun ω : GridSpace ι n Ωs => ω.2.1 i :=
  Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))

/-- The standardized endpoint of a stage is measurable when the draws before its join are. -/
private lemma moment_stEnd_meas {α ι : Type} [MeasurableSpace α] (F : Fr n) (j : ℕ)
    (H : α → Fin n → ι → ℝ) (h : ∀ i : Fin n, (i : ℕ) < F.k j → Measurable fun ω => H ω i)
    (x : ι) : Measurable fun ω => F.stEnd j (H ω) x := by
  unfold Fr.stEnd
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  split_ifs with hi
  · exact ((measurable_pi_apply x).comp (h i hi.2)).const_mul _
  · exact measurable_const

/-- The charges are read in the past of `s_w`. -/
theorem cost_meas (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n) {Hact Hrej : ℝ}
    {la : I → Tl k} {lev : I → ℕ} {W : HistProp np n} {Wx : I → HistProp np n}
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    (mk : Finset (Tl k)) (a : Tl k) :
    Measurable[gridPast (F.k F.N)] ((As mk).Bu F natD Hact mk · a) := by
  classical
  have hdv : ∀ j ∈ Finset.range (F.N + 1), ∀ x,
      Measurable[gridPast (F.k F.N)] fun ω => (As mk).dv F natD ω j x := by
    intro j hj x
    have hjN : j ≤ F.N := by
      have := Finset.mem_range.1 hj
      omega
    have hkj : F.k j ≤ F.k F.N := hk.monotone hjN
    have h1 : Measurable[gridPast (F.k F.N)]
        fun ω : GridSpace (Site L) n Ωs => F.stEnd j (natD ω) x :=
      @moment_stEnd_meas n _ _ (gridPast (F.k F.N)) F j natD
        (fun i hi => moment_draw_meas i (lt_of_lt_of_le hi hkj)) x
    have h2 : Measurable[gridPast (F.k F.N)]
        fun ω : GridSpace (Site L) n Ωs => F.stEnd j ((As mk).G ω) x :=
      @moment_stEnd_meas n _ _ (gridPast (F.k F.N)) F j (As mk).G
        (fun i hi => (((h.meas mk j hjN).2.2.2.2.2.2 i hi).1).mono (gridPast_mono hkj) le_rfl) x
    exact h1.sub h2
  unfold Asg.Bu
  refine Finset.measurable_sum _ fun b _ => ?_
  split_ifs
  · unfold Asg.tc
    refine Finset.measurable_sum _ fun j hj => ?_
    have ht : Measurable[gridPast (F.k F.N)] fun ω => tcost L k ((As mk).dv F natD ω j) b := by
      unfold tcost
      exact Finset.measurable_sum _ fun x _ => (hdv j hj x).pow_const 2
    exact Measurable.ite (measurableSet_lt measurable_const ht) ht measurable_const
  · exact measurable_const

omit [NeZero k] [Fintype I] [∀ k, MeasurableSpace (Ωs k)] in
/-- The thresholded cost of a tile for a mask of supertiles is at most the sum of its charges. -/
private lemma moment_tc_le (F : Fr n) (nat : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ)
    {Hact : ℝ} (hH : 0 ≤ Hact) (q : ℕ)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (S : Finset (Tl q)) (a : Tl k) (ω : GridSpace (Site L) n Ωs) :
    (As (smask k q S)).tc F nat Hact ω a ≤
      ∑ j ∈ Finset.range (F.N + 1), chg F nat Hact q As j a ω := by
  unfold Asg.tc
  refine Finset.sum_le_sum fun j _ => ?_
  unfold chg
  dsimp only
  have hle := Finset.le_sup' (fun S : Finset (Tl q) =>
    tcost L k ((As (smask k q S)).dv F nat ω j) a) (Finset.mem_univ S)
  split_ifs with h1 h2 h2
  · exact hle
  · exact absurd (h1.trans_le hle) h2
  · exact (hH.trans_lt h2).le
  · exact le_rfl

/-- On a mask of supertiles the cost of one tile is at most `B_A` of its supertile, so the budget
event gives the premise of the residual bounds. -/
theorem cost_dom (F : Fr n) (nat : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ) {Hact : ℝ}
    (hH : 0 ≤ Hact) (q : ℕ) (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (S : Finset (Tl q)) (A : Tl q) (a : Tl k) (ha : InSuper k q A a)
    (ω : GridSpace (Site L) n Ωs) :
    (As (smask k q S)).tc F nat Hact ω a ≤ BA F nat Hact q As ω A := by
  classical
  have hBA : BA F nat Hact q As ω A = ∑ b ∈ Finset.univ.filter (InSuper k q A),
      ∑ j ∈ Finset.range (F.N + 1), chg F nat Hact q As j b ω := by
    rw [Finset.sum_filter]
    rfl
  rw [hBA]
  refine (moment_tc_le F nat hH q As S a ω).trans
    (Finset.single_le_sum (f := fun b => ∑ j ∈ Finset.range (F.N + 1), chg F nat Hact q As j b ω)
      (fun b _ => Finset.sum_nonneg fun j _ => ?_)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
  unfold chg
  dsimp only
  split_ifs with h
  · exact (hH.trans_lt h).le
  · exact le_rfl

open Classical in
/-- On a mask of supertiles the costs of all fine tiles of a supertile add up to at most `B_A`. -/
theorem cost_sum (F : Fr n) (nat : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ) {Hact : ℝ}
    (hH : 0 ≤ Hact) (q : ℕ) (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (S : Finset (Tl q)) (A : Tl q) (ω : GridSpace (Site L) n Ωs) :
    ∑ a ∈ Finset.univ.filter (InSuper k q A), (As (smask k q S)).tc F nat Hact ω a ≤
      BA F nat Hact q As ω A := by
  have hBA : BA F nat Hact q As ω A = ∑ b ∈ Finset.univ.filter (InSuper k q A),
      ∑ j ∈ Finset.range (F.N + 1), chg F nat Hact q As j b ω := by
    rw [Finset.sum_filter]
    rfl
  rw [hBA]
  exact Finset.sum_le_sum fun a _ => moment_tc_le F nat hH q As S a ω

end Moment

/-- The cost moment and the budget event in both ranges, on hosts with at least `⌈log²M⌉` tiles
per axis: central rate `M^{−D₁}` at `H_act = 0`, transition rate `e^{−H_act/32}`. -/
theorem costs_out (D₁ : ℝ) (hD : 0 < D₁) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ (n : ℕ) (F : Fr n) (acap Hrej : ℝ), 0 ≤ acap * F.K → (F.N : ℝ) + 1 ≤ 61 * Real.log M →
    ∀ (L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (κ I : Type) [Fintype I]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (la : I → Tl k) (lev : I → ℕ) (W : HistProp np n)
      (Wx : I → HistProp np n)
      (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
      (Aw : Set (GridSpace (Site L) n Ωs)) (q : ℕ), SuperOK k q F.N ⌈Real.log M ^ 2⌉₊ →
    (AsgOut F 0 (2 ^ 19 * (2 * D₁ + 34) * Real.log M) la lev W Wx P As Aw →
      CostMoment F 0 (M ^ (-D₁)) q P As ∧ BudgetEvent F 0 (M ^ (-D₁)) acap q P As) ∧
    (AsgOut F (M ^ (0.00014 : ℝ)) Hrej la lev W Wx P As Aw →
      CostMoment F (M ^ (0.00014 : ℝ)) (Real.exp (-M ^ (0.00014 : ℝ) / 32)) q P As ∧
        BudgetEvent F (M ^ (0.00014 : ℝ)) (Real.exp (-M ^ (0.00014 : ℝ) / 32)) acap q P As) := by
  obtain ⟨M₁, h⟩ := cost_rates D₁ 61 hD (by norm_num)
  refine ⟨max M₁ (Real.exp 1), fun M hM n F acap Hrej ha hN L k np _ _ _ κ I _ Ωs _ P _ la lev W Wx
    As Aw q hq => ?_⟩
  have hM1 := (le_max_left _ _).trans hM
  have hM2 := (le_max_right _ _).trans hM
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM2
  have hl : 1 ≤ Real.log M := (Real.le_log_iff_exp_le hM0).2 hM2
  have hm : ((⌈Real.log M ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log M ^ 2 := by
    have h1 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log M))).le
    nlinarith
  obtain ⟨h1, h2⟩ := h M hM1 F.N _ hN hm
  exact ⟨fun hO => cost_moment F le_rfl ha P hO hq _ (h1 0 le_rfl),
    fun hO => cost_moment F (Real.rpow_nonneg hM0.le _) ha P hO hq _ (h2 Hrej)⟩

end Anderson2D.Assign
