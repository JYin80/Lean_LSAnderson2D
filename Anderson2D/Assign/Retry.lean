module

public import Anderson2D.Assign.Defs
public import Anderson2D.Host.Cost

/-!
# The nearest acceptable retry

The Markov step for one variable and the retry of §27.3.

Paper: Section 27.3 [low:C:s3].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

/-- Independent draws from a probability law hit a set of positive mass almost surely. -/
private lemma ae_exists_mem_infinitePi {α : Type*} [MeasurableSpace α] (γ : Measure α)
    [IsProbabilityMeasure γ] (S : Set α) (hS : MeasurableSet S) (h0 : γ S ≠ 0) :
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => γ), ∃ n, s n ∈ S := by
  have hlt : γ Sᶜ < 1 := by
    rw [prob_compl_eq_one_sub hS]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have hle : ∀ N : ℕ, (Measure.infinitePi fun _ : ℕ => γ) {s | ¬∃ n, s n ∈ S} ≤ γ Sᶜ ^ N := by
    intro N
    have hsub : {s : ℕ → α | ¬∃ n, s n ∈ S} ⊆ Set.pi (Finset.range N) fun _ => Sᶜ :=
      fun s hs n _ hn => hs ⟨n, hn⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.infinitePi_pi (fun _ : ℕ => γ) fun _ _ => hS.compl, Finset.prod_const,
      Finset.card_range]
  rw [ae_iff]
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle) zero_le

/-- The Euclidean distance of two measurable maps is measurable. -/
private lemma measurable_eDist_comp {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {f g : α → ι → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => Host.eDist (f a) (g a) := by
  unfold Host.eDist
  fun_prop

/-- Translation preserves the null sets of the standard Gaussian measure. -/
private lemma stdGauss_preimage_sub_null {ι : Type*} [Fintype ι] (y : ι → ℝ) {N : Set (ι → ℝ)}
    (hN : stdGauss ι N = 0) : stdGauss ι ((fun x => x - y) ⁻¹' N) = 0 := by
  have h1 : stdGauss ι ≪ (volume : Measure (ι → ℝ)) := by
    rw [volume_pi]
    exact finite_pi_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have h2 : (volume : Measure (ι → ℝ)) ≪ stdGauss ι := by
    rw [volume_pi]
    exact finite_pi_absolutelyContinuous (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  refine h1 ?_
  simp_rw [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  exact h2 hN

/-- For independent standard Gaussians `X`, `Y`, the pair `(Y, X − Y)` avoids a set whose sections
are Gaussian null for almost every first coordinate. -/
private lemma stdGauss_prod_shear_null {ι : Type*} [Fintype ι]
    {T : Set ((ι → ℝ) × (ι → ℝ))} (hT : MeasurableSet T)
    (h : ∀ᵐ y ∂stdGauss ι, stdGauss ι (Prod.mk y ⁻¹' T) = 0) :
    ((stdGauss ι).prod (stdGauss ι)) {q | (q.2, q.1 - q.2) ∈ T} = 0 := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) => (q.2, q.1 - q.2) := by fun_prop
  have hS : MeasurableSet {q : (ι → ℝ) × (ι → ℝ) | (q.2, q.1 - q.2) ∈ T} := hm hT
  rw [Measure.prod_apply_symm hS, lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)]
  filter_upwards [h] with y hy
  exact stdGauss_preimage_sub_null y hy

/-- The nearest acceptable retry, measurable in the past `θ`: an accepted draw is kept, the result
is accepted almost surely, the squared displacement has the exponential moment `C₀(1/2)` at `1/8`,
and the pair (result, displacement) has a law dominated by `γ ⊗ (½δ₀ + ½γ)`. -/
theorem retry_exists {Θ ι : Type} [MeasurableSpace Θ] [Fintype ι] (𝒜 : Set (Θ × (ι → ℝ)))
    (h𝒜 : MeasurableSet 𝒜)
    (hm : ∀ θ, ENNReal.ofReal (1 / 2) ≤ stdGauss ι {z | (θ, z) ∈ 𝒜}) :
    ∃ ret : Θ × (ι → ℝ) × (ℕ → ι → ℝ) → ι → ℝ, Measurable ret ∧
      (∀ θ X s, (θ, X) ∈ 𝒜 → ret (θ, X, s) = X) ∧
      (∀ θ X, ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : ι => gaussianReal 0 1)),
        (θ, ret (θ, X, s)) ∈ 𝒜) ∧
      (∀ θ, ∫⁻ X, ∫⁻ s, ENNReal.ofReal (Real.exp ((∑ x, (X x - ret (θ, X, s) x) ^ 2) / 8))
        ∂(Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : ι => gaussianReal 0 1))
        ∂(stdGauss ι) ≤ ENNReal.ofReal (Host.costConst (1 / 2))) ∧
      ∀ θ, ((stdGauss ι).prod
          (Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : ι => gaussianReal 0 1))).map
          (fun p => (ret (θ, p.1, p.2), fun x => p.1 x - ret (θ, p.1, p.2) x)) ≪
        (stdGauss ι).prod (mixLaw ι) := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hP : (Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : ι => gaussianReal 0 1)) =
      Measure.infinitePi fun _ : ℕ => stdGauss ι := rfl
  simp only [hP]
  -- the acceptable points of the open ball of radius `m` about the native draw
  let S : Θ × (ι → ℝ) → ℕ → Set (ι → ℝ) := fun q m => {z | (q.1, z) ∈ 𝒜 ∧ Host.eDist q.2 z < m}
  have hSsec : ∀ m : ℕ, MeasurableSet {w : (Θ × (ι → ℝ)) × (ι → ℝ) | w.2 ∈ S w.1 m} := by
    intro m
    have h1 : Measurable fun w : (Θ × (ι → ℝ)) × (ι → ℝ) => (w.1.1, w.2) := by fun_prop
    have h2 : Measurable fun w : (Θ × (ι → ℝ)) × (ι → ℝ) => Host.eDist w.1.2 w.2 :=
      measurable_eDist_comp (measurable_snd.comp measurable_fst) measurable_snd
    exact (h1 h𝒜).inter (measurableSet_lt h2 measurable_const)
  have hSmeas : ∀ q m, MeasurableSet (S q m) := fun q m => measurable_prodMk_left (hSsec m)
  -- the smallest radius of positive Gaussian mass
  have hex : ∀ q, ∃ m : ℕ, 0 < stdGauss ι (S q m) := by
    intro q
    by_contra h
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at h
    have h0 : stdGauss ι {z | (q.1, z) ∈ 𝒜} = 0 := by
      refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null h)
      obtain ⟨m, hm'⟩ := exists_nat_gt (Host.eDist q.2 z)
      exact Set.mem_iUnion.2 ⟨m, hz, hm'⟩
    have := hm q.1
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨r, hr, hr_spec, hr_min⟩ : ∃ r : Θ × (ι → ℝ) → ℕ, Measurable r ∧
      (∀ q, 0 < stdGauss ι (S q (r q))) ∧ ∀ q m, 0 < stdGauss ι (S q m) → r q ≤ m :=
    ⟨fun q => Nat.find (hex q), measurable_find hex fun m =>
      measurableSet_lt measurable_const (measurable_measure_prodMk_left (hSsec m)),
      fun q => Nat.find_spec (hex q), fun q _ h => Nat.find_le h⟩
  -- the first draw of the retry stream that is acceptable and in the ball
  let good : Θ × (ι → ℝ) × (ℕ → ι → ℝ) → ℕ → Prop :=
    fun x n => x.2.2 n ∈ S (x.1, x.2.1) (r (x.1, x.2.1))
  have hgood : ∀ n, MeasurableSet {x | good x n} := by
    intro n
    have hs : Measurable fun x : Θ × (ι → ℝ) × (ℕ → ι → ℝ) => x.2.2 n :=
      (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
    have h1 : Measurable fun x : Θ × (ι → ℝ) × (ℕ → ι → ℝ) => (x.1, x.2.2 n) :=
      measurable_fst.prodMk hs
    have h2 : Measurable fun x : Θ × (ι → ℝ) × (ℕ → ι → ℝ) => Host.eDist x.2.1 (x.2.2 n) :=
      measurable_eDist_comp (measurable_fst.comp measurable_snd) hs
    have h3 : Measurable fun x : Θ × (ι → ℝ) × (ℕ → ι → ℝ) => (r (x.1, x.2.1) : ℝ) :=
      (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
        (hr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    exact (h1 h𝒜).inter (measurableSet_lt h2 h3)
  obtain ⟨idx, hidx, hidx_good⟩ : ∃ idx : Θ × (ι → ℝ) × (ℕ → ι → ℝ) → ℕ, Measurable idx ∧
      ∀ x, (∃ n, good x n) → good x (idx x) := by
    have hpick : ∀ x, ∃ n, good x n ∨ ((∀ m, ¬good x m) ∧ n = 0) := by
      intro x
      by_cases h : ∃ n, good x n
      · obtain ⟨n, hn⟩ := h
        exact ⟨n, Or.inl hn⟩
      · exact ⟨0, Or.inr ⟨not_exists.1 h, rfl⟩⟩
    refine ⟨fun x => Nat.find (hpick x), measurable_find hpick fun n => ?_, fun x ⟨n, hn⟩ => ?_⟩
    · have hnone : MeasurableSet {x | ∀ m, ¬good x m} := by
        rw [show {x | ∀ m, ¬good x m} = ⋂ m, {x | good x m}ᶜ by ext; simp]
        exact MeasurableSet.iInter fun m => (hgood m).compl
      exact (hgood n).union (hnone.inter (MeasurableSet.const (n = 0)))
    · rcases Nat.find_spec (hpick x) with h | ⟨h, -⟩
      · exact h
      · exact absurd hn (h n)
  let ret : Θ × (ι → ℝ) × (ℕ → ι → ℝ) → ι → ℝ :=
    fun x => if (x.1, x.2.1) ∈ 𝒜 then x.2.1 else x.2.2 (idx x)
  have hret : Measurable ret := by
    have hev : Measurable fun w : (ℕ → ι → ℝ) × ℕ => w.1 w.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    exact Measurable.ite
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd) h𝒜)
      (measurable_fst.comp measurable_snd)
      (hev.comp ((measurable_snd.comp measurable_snd).prodMk hidx))
  have hkeep : ∀ θ X s, (θ, X) ∈ 𝒜 → ret (θ, X, s) = X := fun θ X s h => ite_eq_left h
  have hrej : ∀ θ X s, (θ, X) ∉ 𝒜 → ret (θ, X, s) = s (idx (θ, X, s)) :=
    fun θ X s h => ite_eq_right h
  -- the retry stream succeeds almost surely
  have hsucc : ∀ θ X, ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => stdGauss ι),
      ∃ n, good (θ, X, s) n := fun θ X =>
    ae_exists_mem_infinitePi (stdGauss ι) (S (θ, X) (r (θ, X))) (hSmeas _ _)
      (hr_spec (θ, X)).ne'
  refine ⟨ret, hret, hkeep, ?_, ?_, ?_⟩
  · intro θ X
    filter_upwards [hsucc θ X] with s hs
    by_cases h : (θ, X) ∈ 𝒜
    · rwa [hkeep θ X s h]
    · rw [hrej θ X s h]
      exact (hidx_good _ hs).1
  · intro θ
    set σ : Measure (ι → ℝ) := (stdGauss ι).restrict {z | (θ, z) ∈ 𝒜} with hσ
    have hmass : ENNReal.ofReal (1 / 2) ≤ σ Set.univ := by
      rw [hσ, Measure.restrict_apply_univ]
      exact hm θ
    obtain ⟨-, -, hint, hle⟩ := Host.gaussCost_bound σ Measure.restrict_le_self (1 / 2)
      ⟨by norm_num, by norm_num⟩ hmass
    have hne : σ.support.Nonempty := by
      refine Measure.nonempty_support fun h => ?_
      rw [h, FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hmass
      linarith
    -- the radius is at most one more than the distance to the support
    have hrad : ∀ X, (r (θ, X) : ℝ) ≤ 1 + Host.suppDist σ X := by
      intro X
      have hd : 0 ≤ Host.suppDist σ X :=
        Real.sInf_nonneg (by rintro _ ⟨y, -, rfl⟩; exact Real.sqrt_nonneg _)
      set m : ℕ := ⌊Host.suppDist σ X⌋₊ + 1 with hm_def
      have hlt : Host.suppDist σ X < (m : ℝ) := by
        rw [hm_def, Nat.cast_add_one]
        exact Nat.lt_floor_add_one _
      obtain ⟨_, ⟨y, hy, rfl⟩, hym⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
      have hopen : IsOpen {z : ι → ℝ | Host.eDist X z < m} := by
        refine isOpen_lt ?_ continuous_const
        unfold Host.eDist
        fun_prop
      have hpos := (Measure.mem_support_iff_forall y).1 hy _ (hopen.mem_nhds hym)
      rw [hσ, Measure.restrict_apply hopen.measurableSet] at hpos
      have hfind : r (θ, X) ≤ m :=
        hr_min _ _ (hpos.trans_le (measure_mono fun z hz => ⟨hz.2, hz.1⟩))
      have hfl : (⌊Host.suppDist σ X⌋₊ : ℝ) ≤ Host.suppDist σ X := Nat.floor_le hd
      have : (r (θ, X) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfind
      rw [hm_def, Nat.cast_add_one] at this
      linarith
    have hbound : ∀ X, ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => stdGauss ι),
        (∑ x, (X x - ret (θ, X, s) x) ^ 2) ≤ Host.cost σ X := by
      intro X
      filter_upwards [hsucc θ X] with s hs
      by_cases h : (θ, X) ∈ 𝒜
      · rw [hkeep θ X s h]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        exact sq_nonneg _
      · rw [hrej θ X s h]
        have hb : Host.eDist X (s (idx (θ, X, s))) < (r (θ, X) : ℝ) := (hidx_good _ hs).2
        have h1 := (hb.trans_le (hrad X)).le
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        exact h2
    have hinner : ∀ X, ∫⁻ s, ENNReal.ofReal (Real.exp ((∑ x, (X x - ret (θ, X, s) x) ^ 2) / 8))
        ∂(Measure.infinitePi fun _ : ℕ => stdGauss ι) ≤
          ENNReal.ofReal (Real.exp (Host.cost σ X / 8)) := by
      intro X
      refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp (Host.cost σ X / 8)))
        ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      filter_upwards [hbound X] with s hs
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hs (by norm_num)))
    refine (lintegral_mono hinner).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle
  · intro θ
    have hpair : Measurable fun p : (ι → ℝ) × (ℕ → ι → ℝ) =>
        (ret (θ, p.1, p.2), fun x => p.1 x - ret (θ, p.1, p.2) x) := by
      have h1 : Measurable fun p : (ι → ℝ) × (ℕ → ι → ℝ) => ret (θ, p.1, p.2) :=
        hret.comp (measurable_const.prodMk measurable_id)
      exact h1.prodMk (measurable_fst.sub h1)
    have : IsFiniteMeasure (mixLaw ι) := by
      refine ⟨?_⟩
      simp [mixLaw, ENNReal.inv_two_add_inv_two]
    refine Measure.AbsolutelyContinuous.mk fun T hT h0 => ?_
    rw [Measure.map_apply hpair hT]
    rw [Measure.prod_apply hT, lintegral_eq_zero_iff (measurable_measure_prodMk_left hT)] at h0
    have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
    have hsplit : ∀ᵐ x ∂stdGauss ι, (x, 0) ∉ T ∧ stdGauss ι (Prod.mk x ⁻¹' T) = 0 := by
      filter_upwards [h0] with x hx
      simp only [mixLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, add_eq_zero, mul_eq_zero, h2, false_or] at hx
      refine ⟨fun h => ?_, hx.2⟩
      have h1 := Measure.dirac_apply_of_mem (a := (0 : ι → ℝ)) (s := Prod.mk x ⁻¹' T) h
      rw [hx.1] at h1
      exact zero_ne_one h1
    have hsub : (fun p : (ι → ℝ) × (ℕ → ι → ℝ) =>
          (ret (θ, p.1, p.2), fun x => p.1 x - ret (θ, p.1, p.2) x)) ⁻¹' T ⊆
        ({x | (x, 0) ∈ T} ×ˢ Set.univ ∪
          ⋃ n : ℕ, (Prod.map id fun s : ℕ → ι → ℝ => s n) ⁻¹' {q | (q.2, q.1 - q.2) ∈ T}) ∪
          {p | ¬∃ n, good (θ, p.1, p.2) n} := by
      rintro ⟨X, s⟩ hp
      simp only [Set.mem_preimage] at hp
      by_cases hg : ∃ n, good (θ, X, s) n
      · left
        by_cases h : (θ, X) ∈ 𝒜
        · left
          rw [hkeep θ X s h] at hp
          simp only [sub_self] at hp
          exact ⟨hp, Set.mem_univ _⟩
        · right
          rw [hrej θ X s h] at hp
          exact Set.mem_iUnion.2 ⟨idx (θ, X, s), hp⟩
      · exact Or.inr hg
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · have h1 : stdGauss ι {x | (x, 0) ∈ T} = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (hsplit.mono fun x hx => hx.1)
      rw [Measure.prod_prod, h1, zero_mul]
    · refine measure_iUnion_null fun n => ?_
      have hmp : MeasurePreserving (Prod.map id fun s : ℕ → ι → ℝ => s n)
          ((stdGauss ι).prod (Measure.infinitePi fun _ : ℕ => stdGauss ι))
          ((stdGauss ι).prod (stdGauss ι)) :=
        (MeasurePreserving.id _).prod
          ⟨measurable_pi_apply n, Measure.infinitePi_map_eval (fun _ : ℕ => stdGauss ι) n⟩
      have hm' : Measurable fun q : (ι → ℝ) × (ι → ℝ) => (q.2, q.1 - q.2) := by fun_prop
      have hS : MeasurableSet {q : (ι → ℝ) × (ι → ℝ) | (q.2, q.1 - q.2) ∈ T} := hm' hT
      rw [hmp.measure_preimage hS.nullMeasurableSet]
      exact stdGauss_prod_shear_null hT (hsplit.mono fun x hx => hx.2)
    · have hN : MeasurableSet {p : (ι → ℝ) × (ℕ → ι → ℝ) | ¬∃ n, good (θ, p.1, p.2) n} := by
        have h1 : Measurable fun p : (ι → ℝ) × (ℕ → ι → ℝ) => (θ, p.1, p.2) :=
          measurable_const.prodMk measurable_id
        rw [show {p : (ι → ℝ) × (ℕ → ι → ℝ) | ¬∃ n, good (θ, p.1, p.2) n} =
          ⋂ n, ((fun p : (ι → ℝ) × (ℕ → ι → ℝ) => (θ, p.1, p.2)) ⁻¹' {x | good x n})ᶜ by
            ext; simp]
        exact MeasurableSet.iInter fun n => (h1 (hgood n)).compl
      rw [Measure.measure_prod_null hN]
      exact ae_of_all _ fun X => ae_iff.1 (hsucc θ X)

end Anderson2D.Assign
