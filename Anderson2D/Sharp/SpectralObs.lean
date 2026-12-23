module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Sharp.SpectralEntry

/-!
# The spectral row at its observation time

The estimates of the periodic row at the observation time, §48.2 [win:row].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The estimates at the observation time `T` for the native matrix `Y(H - u)` with the physical
potential `ω'/√M`: a root at `T`, the low moments `J_0, J_60 ≤ K₀`, and the field bound. -/
def spectralObs_good (L : ℕ) [NeZero L] (M u Y γ T K₀ : ℝ) (ω' : Site L → ℝ) : Prop :=
  ((0 : Site L → ℝ), T) ∈ rootDomain' (ctNative Y u fun x => ω' x / Real.sqrt M) 0 γ ∧
    let d := stateData' (ctNative Y u fun x => ω' x / Real.sqrt M) 0 γ (0, T)
    d.J 0 ≤ K₀ ∧ d.J 60 ≤ K₀ ∧
      ∀ x, 0 < d.y x ∧ max Y Y⁻¹ * (‖d.ν x‖ + 1 / d.y x) ≤ ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ)

section Tools

open Complex Anderson2D.Grid Anderson2D.Sampling

/-! ### Laws of Gaussian block sums -/

/-- The sum of two independent vectors with i.i.d. centred Gaussian coordinates of variances `s`
and `t` has i.i.d. centred Gaussian coordinates of variance `s + t`. -/
private theorem spectralObs_conv_pi {ι : Type} [Fintype ι] (s t : NNReal) :
    ((Measure.pi fun _ : ι => gaussianReal 0 s).prod
      (Measure.pi fun _ : ι => gaussianReal 0 t)).map (fun p => p.1 + p.2) =
      Measure.pi fun _ : ι => gaussianReal 0 (s + t) := by
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 s)
    (fun _ => gaussianReal 0 t)).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have h : ((fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)) =
      fun q i => (fun pr : ℝ × ℝ => pr.1 + pr.2) (q i) := by
    ext q i
    simp [MeasurableEquiv.arrowProdEquivProdArrow]
  rw [h, Measure.pi_map_pi (f := fun _ (pr : ℝ × ℝ) => pr.1 + pr.2) (fun _ => by fun_prop)]
  congr 1
  ext1 i
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := s) (v₂ := t)
  rw [zero_add] at this
  exact this

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem spectralObs_stdGauss_prob (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Scaling a standard Gaussian vector by `c` gives i.i.d. centred Gaussian coordinates of
variance `c²`. -/
private theorem spectralObs_scale_pi {ι : Type} [Fintype ι] (c : ℝ) :
    (stdGauss ι).map (fun v => c • v) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (c ^ 2)) := by
  unfold stdGauss
  have h : (fun v : ι → ℝ => c • v) = fun v i => (fun _ (t : ℝ) => c * t) i (v i) := by
    ext v i; simp
  rw [h, Measure.pi_map_pi (f := fun _ (t : ℝ) => c * t) (fun _ => by fun_prop)]
  congr 1
  ext1 i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp [Real.coe_toNNReal _ (sq_nonneg c)]

/-- Under i.i.d. standard Gaussian draws, the weighted block sum `∑_{m ∈ s} a_m ξ_m` has i.i.d.
centred Gaussian coordinates of variance `∑_{m ∈ s} a_m²`. -/
private theorem spectralObs_block_law {ι : Type} [Fintype ι] {n : ℕ} (a : Fin n → ℝ)
    (s : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => stdGauss ι).map (fun d => ∑ m ∈ s, a m • d m) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (∑ m ∈ s, a m ^ 2)) := by
  classical
  have := spectralObs_stdGauss_prob ι
  induction s using Finset.induction_on with
  | empty =>
    have h0 := spectralObs_scale_pi (ι := ι) 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.toNNReal_zero] at h0
    simp only [Finset.sum_empty, Real.toNNReal_zero]
    rw [← h0, Measure.map_const, Measure.map_const]
    simp
  | insert m s hm ih =>
    have hind : iIndepFun (fun (i : Fin n) (d : Fin n → ι → ℝ) => a i • d i)
        (Measure.pi fun _ : Fin n => stdGauss ι) :=
      iIndepFun_pi (X := fun i (v : ι → ℝ) => a i • v) (fun i => by fun_prop)
    have hmeas : ∀ i, Measurable (fun d : Fin n → ι → ℝ => a i • d i) := fun i => by fun_prop
    have hI := hind.indepFun_finsetSum_of_notMem hmeas hm
    have hsum : (fun d : Fin n → ι → ℝ => ∑ j ∈ insert m s, a j • d j) =
        (fun d => a m • d m) + ∑ j ∈ s, (fun d : Fin n → ι → ℝ => a j • d j) := by
      ext d i
      simp [Finset.sum_insert hm]
    rw [hsum, hI.symm.map_add_eq_map_conv_map (hmeas m) (by fun_prop)]
    have hs : (∑ j ∈ s, (fun d : Fin n → ι → ℝ => a j • d j)) =
        fun d => ∑ j ∈ s, a j • d j := by
      ext d i; simp
    rw [hs, ih]
    have hm' : (Measure.pi fun _ : Fin n => stdGauss ι).map (fun d : Fin n → ι → ℝ => a m • d m) =
        Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (a m ^ 2)) := by
      have h1 : (Measure.pi fun _ : Fin n => stdGauss ι).map
          (fun d : Fin n → ι → ℝ => a m • d m) =
          ((Measure.pi fun _ : Fin n => stdGauss ι).map (Function.eval m)).map
            (fun v : ι → ℝ => a m • v) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [h1, (measurePreserving_eval (fun _ : Fin n => stdGauss ι) m).map_eq,
        spectralObs_scale_pi]
    rw [hm']
    unfold Measure.conv
    rw [spectralObs_conv_pi, Finset.sum_insert hm,
      Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- The law of a function of the first factor of a product probability measure. -/
private theorem spectralObs_map_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → γ} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.1) = μ.map f := by
  rw [← Function.comp_def, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- The law of a function of the second factor of a product probability measure. -/
private theorem spectralObs_map_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : β → γ} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.2) = ν.map f := by
  rw [← Function.comp_def, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- A sum over `[lo, hi)` with `hi ≤ n` is the sum over the matching nodes of `Fin n`. -/
private theorem spectralObs_sum_Ico {M : Type*} [AddCommMonoid M] {n : ℕ} (lo hi : ℕ) (hhi : hi ≤ n)
    (f : ℕ → M) :
    ∑ m ∈ Finset.Ico lo hi, f m =
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => lo ≤ (m : ℕ) ∧ (m : ℕ) < hi), f m := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun m => if lo ≤ m ∧ m < hi then f m else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

/-- Step variances are nonnegative for `γ ≥ 0`. -/
private theorem spectralObs_stepVarN_nonneg {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) :
    0 ≤ g.stepVarN γ m := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have hlt : g.time (⟨m, h⟩ : Fin n).castSucc < g.time (⟨m, h⟩ : Fin n).succ :=
      g.strictMono (Fin.castSucc_lt_succ)
    have := Real.exp_lt_exp.2 (neg_lt_neg hlt)
    nlinarith
  · exact le_rfl

/-- The step variances between two nodes add up to `β_{s_lo} − β_{s_hi}`. -/
private theorem spectralObs_telescope {n : ℕ} (g : GridNodes n) (γ : ℝ) (lo hi : Fin (n + 1))
    (h : lo ≤ hi) :
    ∑ m ∈ Finset.Ico (lo : ℕ) hi, g.stepVarN γ m = remVar γ (g.time lo) - remVar γ (g.time hi) := by
  have key : ∀ k : ℕ, (lo : ℕ) ≤ k → ∀ hk : k < n + 1,
      ∑ m ∈ Finset.Ico (lo : ℕ) k, g.stepVarN γ m =
        remVar γ (g.time lo) - remVar γ (g.time ⟨k, hk⟩) := by
    intro k hlo
    induction k, hlo using Nat.le_induction with
    | base =>
      intro hk
      simp
    | succ k hlo ih =>
      intro hk
      rw [Finset.sum_Ico_succ_top hlo, ih (by omega)]
      have hkn : k < n := by omega
      simp only [GridNodes.stepVarN, hkn, ↓reduceDIte, GridNodes.stepVar, Fin.castSucc_mk,
        Fin.succ_mk]
      ring
  exact key hi h hi.isLt

section Past

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

omit [Fintype ι] in
/-- A seed at a node `≤ k` is measurable for the past at `k`. -/
private theorem spectralObs_seed_past {k : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) ≤ k) :
    Measurable[gridPast k] (fun ω : GridSpace ι n Ωs => ω.1 j) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le j hj le_rfl))

end Past

section Frozen

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}

/-- While the frozen sequence is alive, its value is the initial value plus the scaled
draws. -/
private theorem spectralObs_frozen_alive (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ)
    (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : (frozenSeq g γ guard x k₀ z₀ ω m).1 = true) :
    (frozenSeq g γ guard x k₀ z₀ ω m).2 = z₀ ω +
      ∑ i ∈ Finset.range m, Real.sqrt (g.stepVarN γ (k₀ + i)) • drawAt ω (k₀ + i) := by
  induction m with
  | zero => simp [frozenSeq]
  | succ m ih =>
    simp only [frozenSeq] at h ⊢
    by_cases hc : (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
        (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x
    · rw [ite_eq_left hc]
      rw [ih hc.1, Finset.sum_range_succ, add_assoc]
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)

end Frozen

section Native

variable {L : ℕ} [NeZero L]

/-! ### The native matrix and the grid walk -/

omit [NeZero L] in
/-- `Y⁻¹(Z_hi − Z_lo)` is the weighted sum of the draws on `[lo, hi)`. -/
private theorem spectralObs_term {n : ℕ} (Y γ : ℝ) (g : GridNodes n) (lo hi : ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ n) (ω : GridSpace (Site L) n fun _ => Site L → ℝ) :
    Y⁻¹ • (ctGridZ g γ ω hi - ctGridZ g γ ω lo) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => lo ≤ (m : ℕ) ∧ (m : ℕ) < hi),
        (Y⁻¹ * Real.sqrt (g.stepVarN γ m)) • ω.2.1 m := by
  ext x
  simp only [Pi.smul_apply, Pi.sub_apply, ctGridZ, smul_eq_mul, Finset.sum_apply]
  rw [← Finset.sum_Ico_eq_sub _ hlh, Finset.mul_sum,
    spectralObs_sum_Ico lo hi hhi (fun m => Y⁻¹ * (Real.sqrt (g.stepVarN γ m) * drawAt ω m x))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [drawAt, mul_assoc]

omit [NeZero L] in
/-- The increment of the sampled grid walk between two nodes is the sum of the scaled
draws. -/
private theorem spectralObs_gridZ_sub {n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n) (γ : ℝ)
    (ω : GridSpace (Site L) n Ωs) {k₀ k₁ : ℕ} (h : k₀ ≤ k₁) :
    ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀ =
      ∑ i ∈ Finset.range (k₁ - k₀), Real.sqrt (g.stepVarN γ (k₀ + i)) • drawAt ω (k₀ + i) := by
  funext x
  simp only [ctGridZ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.sum_Ico_eq_sum_range]
  ring

/-- The entries of `Ĥ = Adj + diag v` on the torus. -/
private theorem spectralObs_torusHam_apply (v : Site L → ℝ) (x y : Site L) :
    torusHam L v x y = (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
      (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0) +
      (if x = y then v x else 0) := by
  simp [torusHam, hopping, apply_ite Complex.re, Matrix.diagonal_apply]

/-- The torus Hamiltonian matrix is symmetric. -/
private theorem spectralObs_torusHam_symm (v : Site L → ℝ) (x y : Site L) :
    torusHam L v x y = torusHam L v y x := by
  rw [spectralObs_torusHam_apply, spectralObs_torusHam_apply]
  have key : ∀ a b e : Site L, (a = b + e) ↔ (b = a - e) := fun a b e => by
    constructor <;> (rintro rfl; simp)
  have key' : ∀ a b e : Site L, (a = b - e) ↔ (b = a + e) := fun a b e => by
    constructor <;> (rintro rfl; simp)
  simp only [key x y (1, 0), key' x y (1, 0), key x y (0, 1), key' x y (0, 1)]
  have hd : (if y = x then v y else 0) = (if x = y then v x else 0) := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hd]
  ring

/-- Entries of the native evolution matrix `ctNative`. -/
private theorem spectralObs_ctNative_apply (Y E : ℝ) (v : Site L → ℝ) (x z : Site L) :
    ctNative Y E v x z =
      ((Y * (torusHam L v x z - if x = z then E else 0) : ℝ) : ℂ) := by
  by_cases h : x = z
  · subst h
    simp [ctNative]
  · simp [ctNative, h]

/-- The Schur test for a symmetric matrix: row sums at most `s` give operator norm at most `s`. -/
private theorem spectralObs_schur {M : Matrix (Site L) (Site L) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hMs : ∀ x a, M x a = M a x) (hrow : ∀ x, ∑ a, ‖M x a‖ ≤ s) : OpNormLe M s := by
  intro x
  have hpt : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ c, ‖M a c‖ * ‖x c‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have h2 : (∑ c, ‖M a c‖ * ‖x c‖) ^ 2 ≤ (∑ c, ‖M a c‖) * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => Real.sqrt ‖M a c‖)
        (fun c => Real.sqrt ‖M a c‖ * ‖x c‖)
      have e1 : ∀ c, Real.sqrt ‖M a c‖ * (Real.sqrt ‖M a c‖ * ‖x c‖) = ‖M a c‖ * ‖x c‖ := by
        intro c
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ c, Real.sqrt ‖M a c‖ ^ 2 = ‖M a c‖ := fun c =>
        Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ c, (Real.sqrt ‖M a c‖ * ‖x c‖) ^ 2 = ‖M a c‖ * ‖x c‖ ^ 2 := by
        intro c
        rw [mul_pow, e2]
      simpa only [e1, e2, e3] using this
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ c, ‖M a c‖ * ‖x c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ c, ‖M a c‖) * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := h2
      _ ≤ s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = s * ∑ c, ‖x c‖ ^ 2 * ∑ a, ‖M a c‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ s * ∑ c, ‖x c‖ ^ 2 * s := by
        gcongr with c _
        have : ∑ a, ‖M a c‖ = ∑ a, ‖M c a‖ := Finset.sum_congr rfl fun a _ => by rw [hMs a c]
        rw [this]
        exact hrow c
    _ = s ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- The row sums of the moduli of the entries of `H⁰ = Y(Ĥ − E)`. -/
private theorem spectralObs_ctNative_row (Y E : ℝ) (hY : 0 ≤ Y) (v : Site L → ℝ) (x : Site L) :
    ∑ z, ‖ctNative Y E v x z‖ ≤ Y * (4 + |E| + |v x|) := by
  obtain ⟨a, ha⟩ : ∃ a : Site L → ℝ, a = fun z => (if z = x + (1, 0) then 1 else 0) +
    (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
    (if z = x - (0, 1) then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have ha0 : ∀ z, 0 ≤ a z := fun z => by
    rw [ha]
    dsimp only
    split_ifs <;> norm_num
  have hkey : ∀ z, torusHam L v x z = a z + (if x = z then v x else 0) := fun z => by
    rw [spectralObs_torusHam_apply, ha]
  have hpt : ∀ z, ‖ctNative Y E v x z‖ ≤ Y * (a z + if x = z then |v x| + |E| else 0) := by
    intro z
    rw [spectralObs_ctNative_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hY, hkey]
    refine mul_le_mul_of_nonneg_left ?_ hY
    have h0 := ha0 z
    by_cases h : x = z
    · simp only [h, ite_true]
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [le_abs_self (v z), neg_abs_le (v z), le_abs_self E, neg_abs_le E]
    · simp only [h, ite_false, add_zero, sub_zero]
      rw [abs_of_nonneg h0]
  have hsum : ∑ z, a z = 4 := by
    rw [ha]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  calc ∑ z, ‖ctNative Y E v x z‖ ≤ ∑ z, Y * (a z + if x = z then |v x| + |E| else 0) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = Y * (4 + (|v x| + |E|)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum]
        simp
    _ = Y * (4 + |E| + |v x|) := by ring

/-- A bounded potential on the coordinate box gives a bounded native evolution
matrix: `‖ctNative‖ ≤ Y (8 + t)`. -/
private theorem spectralObs_ctNative_opNorm (Y E t : ℝ) (hY : 0 ≤ Y) (hE : |E| ≤ 4) (ht : 0 ≤ t)
    (v : Site L → ℝ) (hv : ∀ x, |v x| ≤ t) : OpNormLe (ctNative Y E v) (Y * (8 + t)) := by
  refine spectralObs_schur (by positivity) (fun x a => ?_) (fun x => ?_)
  · rw [spectralObs_ctNative_apply, spectralObs_ctNative_apply, spectralObs_torusHam_symm v x a]
    by_cases h : x = a
    · subst h; rfl
    · simp [h, Ne.symm h]
  · refine (spectralObs_ctNative_row Y E hY v x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hY
    linarith [hv x]

/-- The native evolution matrix is real symmetric. -/
private theorem spectralObs_ctNative_realSym (Y E : ℝ) (v : Site L → ℝ) :
    RealSym (ctNative Y E v) := by
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · rw [spectralObs_ctNative_apply, spectralObs_ctNative_apply, Complex.star_def,
      Complex.conj_ofReal, spectralObs_torusHam_symm v x z]
    by_cases h : x = z
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [spectralObs_ctNative_apply, Complex.ofReal_im]

/-! ### Gaussian tails, cells and the seed marginal -/

/-- The two-sided Gaussian tail: a centred Gaussian of variance `v ≤ V` exceeds `t ≥ 0` in
absolute value with probability at most `2e^{−t²/(2V)}`. -/
private theorem spectralObs_gauss_tail (v : NNReal) (V t : ℝ) (hv : (v : ℝ) ≤ V)
    (ht : 0 ≤ t) :
    gaussianReal 0 v {y | t < |y|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * V)))) := by
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    rw [gaussianReal_zero_var, Measure.dirac_apply,
      Set.indicator_of_notMem (by simpa using ht)]
    simp
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (by exact_mod_cast h0))
  set μ := gaussianReal 0 v with hμ
  have hmgf : ∀ a, mgf id μ a = Real.exp (v * a ^ 2 / 2) := by
    intro a
    rw [hμ, mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
  have ha : 0 ≤ t / v := div_nonneg ht hvpos.le
  have hexp : Real.exp (-(t / v) * t) * Real.exp (v * (t / v) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp' : Real.exp (- -(t / v) * -t) * Real.exp (v * (-(t / v)) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hup : μ.real {y | t ≤ id y} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (μ := μ) t ha
      (integrable_exp_mul_gaussianReal (t / v))).trans_eq ?_
    rw [hmgf, hexp]
  have hlo : μ.real {y | id y ≤ -t} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (μ := μ) (t := -(t / v)) (-t)
      (neg_nonpos.2 ha) (integrable_exp_mul_gaussianReal (-(t / v)))).trans_eq ?_
    rw [hmgf, hexp']
  have hsub : {y : ℝ | t < |y|} ⊆ {y | t ≤ id y} ∪ {y | id y ≤ -t} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, id, Set.mem_union] at hy ⊢
    rcases le_or_gt 0 y with h | h
    · left
      rw [abs_of_nonneg h] at hy
      linarith
    · right
      rw [abs_of_neg h] at hy
      linarith
  have hmono : Real.exp (-(t ^ 2 / (2 * v))) ≤ Real.exp (-(t ^ 2 / (2 * V))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have he : 0 ≤ Real.exp (-(t ^ 2 / (2 * v))) := (Real.exp_pos _).le
  calc μ {y | t < |y|} ≤ μ ({y | t ≤ id y} ∪ {y | id y ≤ -t}) := measure_mono hsub
    _ ≤ μ {y | t ≤ id y} + μ {y | id y ≤ -t} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | t ≤ id y}) + ENNReal.ofReal (μ.real {y | id y ≤ -t}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) +
          ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hup) (ENNReal.ofReal_le_ofReal hlo)
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
        rw [← ENNReal.ofReal_add he he]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- Union bound for the coordinate box under a product Gaussian of variance at most `V`. -/
private theorem spectralObs_box_tail {κ : Type*} [Fintype κ] (v : NNReal) (V t : ℝ)
    (hv : (v : ℝ) ≤ V) (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ => gaussianReal 0 v) {x | ¬ ∀ i, |x i| ≤ t} ≤
      ENNReal.ofReal (2 * (Fintype.card κ : ℝ) * Real.exp (-(t ^ 2 / (2 * V)))) := by
  set μ := gaussianReal 0 v with hμ
  have hset : {x : κ → ℝ | ¬ ∀ i, |x i| ≤ t} =
      ⋃ i, (Function.eval i) ⁻¹' {y : ℝ | t < |y|} := by
    ext x
    simp [not_forall, not_le]
  have hA : MeasurableSet {y : ℝ | t < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi : ∀ i : κ, (Measure.pi fun _ : κ => μ) ((Function.eval i) ⁻¹'
      {y : ℝ | t < |y|}) = μ {y | t < |y|} :=
    fun i => (measurePreserving_eval (fun _ => μ) i).measure_preimage hA.nullMeasurableSet
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (2 : ℝ) * (Fintype.card κ : ℝ) * Real.exp (-(t ^ 2 / (2 * V))) =
      (Fintype.card κ : ℝ) * (2 * Real.exp (-(t ^ 2 / (2 * V)))) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact spectralObs_gauss_tail v V t hv ht

omit [NeZero L] in
/-- Arc comparability is monotone in the two constants. -/
private theorem spectralObs_arc_mono {k : ℕ} (cz : ZMod L → Fin k) {κm κp κm' κp' ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (h : ArcComparable cz κm κp ℓ) :
    ArcComparable cz κm' κp' ℓ := fun i => by
  obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
  refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
  · rcases hlo with h | h
    · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
    · exact Or.inr h
  · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)

omit [NeZero L] in
/-- Comparability at `ℓ` is monotone in the constants: smaller `κ₋` and larger `κ₊` keep it. -/
private theorem spectralObs_comparable_mono (G : CellGrid L) {κm κp κm' κp' ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (hG : G.Comparable κm κp ℓ) : G.Comparable κm' κp' ℓ :=
  ⟨spectralObs_arc_mono _ hℓ h1 h2 hG.1, spectralObs_arc_mono _ hℓ h1 h2 hG.2⟩

/-- The low entrance hypothesis is monotone in the two grid constants. -/
private theorem spectralObs_entranceLow_mono {d : RespData L} {i qin εi Kf Cm ym : ℝ} {m : ℂ}
    {ρ₀ e b B κm κp κm' κp' : ℝ} {G : CellGrid L} {low : Finset ℕ} {K : ℕ → ℝ}
    (h : EntranceLow d i qin εi Kf Cm ym m ρ₀ e b B κm κp G low K) (h1 : κm' ≤ κm)
    (h2 : κp ≤ κp') : EntranceLow d i qin εi Kf Cm ym m ρ₀ e b B κm' κp' G low K := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  refine ⟨g1, g2, g3, ?_, g5, g6⟩
  exact spectralObs_comparable_mono G (by unfold ellOf; positivity) h1 h2 g4

/-- `gridTime` agrees with the node time on `Fin (n + 1)`. -/
private theorem spectralObs_gridTime_fin {n : ℕ} (g : GridNodes n) (k : Fin (n + 1)) :
    gridTime g (k : ℕ) = g.time k := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.isLt))

/-- The operator-norm bound is monotone in the bound. -/
private theorem spectralObs_opNorm_mono {M : Matrix (Site L) (Site L) ℂ} {s s' : ℝ}
    (h : OpNormLe M s) (hs : 0 ≤ s) (hss : s ≤ s') : OpNormLe M s' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hss 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The zero matrix has operator norm `0`. -/
private theorem spectralObs_opNorm_zero {s : ℝ} :
    OpNormLe (0 : Matrix (Site L) (Site L) ℂ) s := fun x => by
  simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]
  positivity

omit [NeZero L] in
/-- The zero matrix is real symmetric. -/
private theorem spectralObs_realSym_zero : RealSym (0 : Matrix (Site L) (Site L) ℂ) :=
  ⟨Matrix.isHermitian_zero, fun x z => by simp⟩

/-- The marginal of the grid measure at a seed is the seed law. -/
private theorem spectralObs_marginal {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : Fin (n + 1))
    {B : Set (Ωs k)} (hB : MeasurableSet B) :
    gridMeasure (ι := Site L) P {ω | ω.1 k ∈ B} = P k B := by
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have h1 : {ω : GridSpace (Site L) n Ωs | ω.1 k ∈ B} =
      Prod.fst ⁻¹' ((Function.eval k) ⁻¹' B) := rfl
  rw [h1]
  unfold gridMeasure
  rw [(measurePreserving_fst (μ := Measure.pi P)
      (ν := (Measure.pi fun _ : Fin n => stdGauss (Site L)).prod
        (stdGauss (Site L)))).measure_preimage
      ((measurable_pi_apply k hB).nullMeasurableSet),
    (measurePreserving_eval P k).measure_preimage hB.nullMeasurableSet]

/-- The native evolution matrix is a measurable function of the potential. -/
private theorem spectralObs_measurable_ctNative (Y E : ℝ) :
    Measurable (fun v : Site L → ℝ => ctNative Y E v) := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [spectralObs_ctNative_apply]
  refine Complex.measurable_ofReal.comp ?_
  simp only [spectralObs_torusHam_apply]
  by_cases h : x = z
  · subst h
    simp only [ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

/-! ### The state at a shifted potential -/

/-- `Y(H_v - u) + diag Z = Y(H_{v + Z/Y} - u)`. -/
private theorem spectralObs_respHam {Y : ℝ} (hY : Y ≠ 0) (u : ℝ) (v Z : Site L → ℝ) :
    respHam' (ctNative Y u v) Z = respHam' (ctNative Y u (v + Y⁻¹ • Z)) 0 := by
  ext x z
  simp only [respHam', Matrix.add_apply, spectralObs_ctNative_apply, spectralObs_torusHam_apply,
    Matrix.diagonal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  by_cases h : x = z
  · simp only [h, ite_true]
    push_cast
    field_simp
    ring
  · simp only [h, ite_false]

/-- The root domain and the state depend on the base matrix and the potential only through their
sum. -/
private theorem spectralObs_state_congr {H0 H1 : Matrix (Site L) (Site L) ℂ} {Z Z' : Site L → ℝ}
    (h : respHam' H0 Z = respHam' H1 Z') (E γ s : ℝ) :
    ((Z, s) ∈ rootDomain' H0 E γ ↔ (Z', s) ∈ rootDomain' H1 E γ) ∧
      stateData' H0 E γ (Z, s) = stateData' H1 E γ (Z', s) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Site L) (Site L) ℂ → Site L → ℂ, ∀ (H : Matrix (Site L) (Site L) ℂ)
      (W : Site L → ℝ), rootField' H E γ (W, s) = F (respHam' H W) :=
    ⟨fun H => if h : ∃ ν q, IsGappedRoot H E (remVar γ s) q ν then h.choose else 0,
      fun H W => rfl⟩
  have hν : rootField' H0 E γ (Z, s) = rootField' H1 E γ (Z', s) := by rw [hF, hF, h]
  constructor
  · change (∃ ν q, IsGappedRoot (respHam' H0 Z) E (remVar γ s) q ν) ↔
      ∃ ν q, IsGappedRoot (respHam' H1 Z') E (remVar γ s) q ν
    rw [h]
  · have hG : stateG' H0 E γ (Z, s) = stateG' H1 E γ (Z', s) := by
      unfold stateG'
      rw [hν]
      change (fieldPencil (respHam' H0 Z) E _ _)⁻¹ = (fieldPencil (respHam' H1 Z') E _ _)⁻¹
      rw [h]
    unfold stateData'
    rw [hν, hG]

/-- The state of `Y(H_v - u)` at the potential `Z` is the state of `Y(H_{v + Z/Y} - u)` at `0`. -/
private theorem spectralObs_state {Y : ℝ} (hY : Y ≠ 0) (u γ s : ℝ) (v Z : Site L → ℝ) :
    ((Z, s) ∈ rootDomain' (ctNative Y u v) 0 γ ↔
        ((0 : Site L → ℝ), s) ∈ rootDomain' (ctNative Y u (v + Y⁻¹ • Z)) 0 γ) ∧
      stateData' (ctNative Y u v) 0 γ (Z, s) =
        stateData' (ctNative Y u (v + Y⁻¹ • Z)) 0 γ (0, s) :=
  spectralObs_state_congr (spectralObs_respHam hY u v Z) 0 γ s

/-- The imaginary part of the root field is positive on the root domain. -/
private theorem spectralObs_y_pos {H0 : Matrix (Site L) (Site L) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site L → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (x : Site L) :
    0 < (stateData' H0 E γ p).y x := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  change 0 < (rootField' H0 E γ p x).im
  rw [hrf]
  exact hν.1.2.2 x

/-- The set of native potentials with the estimates at time `T` is Borel. -/
private theorem spectralObs_measurable {Y γ : ℝ} (hY : Y ≠ 0) (hγ : 0 < γ) (u T K₀ c r : ℝ) :
    MeasurableSet {v : Site L → ℝ | ((0 : Site L → ℝ), T) ∈ rootDomain' (ctNative Y u v) 0 γ ∧
      (stateData' (ctNative Y u v) 0 γ (0, T)).J 0 ≤ K₀ ∧
      (stateData' (ctNative Y u v) 0 γ (0, T)).J 60 ≤ K₀ ∧
      ∀ x, 0 < (stateData' (ctNative Y u v) 0 γ (0, T)).y x ∧
        c * (‖(stateData' (ctNative Y u v) 0 γ (0, T)).ν x‖ +
          1 / (stateData' (ctNative Y u v) 0 γ (0, T)).y x) ≤ r} := by
  obtain ⟨H1, hH1⟩ : ∃ H1 : Matrix (Site L) (Site L) ℂ, H1 = ctNative Y u 0 := ⟨_, rfl⟩
  have hsym : RealSym H1 := hH1 ▸ spectralObs_ctNative_realSym Y u 0
  have hst : ∀ v : Site L → ℝ, (((0 : Site L → ℝ), T) ∈ rootDomain' (ctNative Y u v) 0 γ ↔
      (Y • v, T) ∈ rootDomain' H1 0 γ) ∧
      stateData' (ctNative Y u v) 0 γ (0, T) = stateData' H1 0 γ (Y • v, T) := by
    intro v
    have h := spectralObs_state hY u γ T (0 : Site L → ℝ) (Y • v)
    rw [zero_add, inv_smul_smul₀ hY, ← hH1] at h
    exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨h1, h2, h3⟩ := rootField_smooth' (l := L) 0 γ hγ
  have hf : Continuous fun v : Site L → ℝ => ((Y • v, T) : (Site L → ℝ) × ℝ) := by fun_prop
  have hp : Measurable fun v : Site L → ℝ =>
      ((⟨H1, hsym⟩, (Y • v, T)) :
        {H : Matrix (Site L) (Site L) ℂ // RealSym H} × ((Site L → ℝ) × ℝ)) :=
    measurable_const.prodMk hf.measurable
  obtain ⟨d, hd⟩ : ∃ d : (Site L → ℝ) → RespData L, ∀ v, d v = stateData' H1 0 γ (Y • v, T) :=
    ⟨_, fun _ => rfl⟩
  have hν : ∀ a, Measurable fun v => (d v).ν a := by
    intro a
    have h : Measurable fun v : Site L → ℝ => rootField' H1 0 γ (Y • v, T) := by
      have h := h2.comp hp
      simpa only [Function.comp_def] using h
    have e : (fun v => (d v).ν a) = fun v => rootField' H1 0 γ (Y • v, T) a := by
      funext v
      rw [hd]
      rfl
    rw [e]
    exact measurable_pi_iff.1 h a
  have hG : ∀ a b, Measurable fun v => (d v).G a b := by
    intro a b
    have h : Measurable fun v : Site L → ℝ => stateG' H1 0 γ (Y • v, T) := by
      have h := h3.comp hp
      simpa only [Function.comp_def] using h
    have e : (fun v => (d v).G a b) = fun v => stateG' H1 0 γ (Y • v, T) a b := by
      funext v
      rw [hd]
      rfl
    rw [e]
    exact h.eval_matrix
  have hm : ∀ v, (d v).m = 1 / γ := fun v => by rw [hd]; rfl
  have hβ : ∀ v, (d v).β = remVar γ T := fun v => by rw [hd]; rfl
  have hy : ∀ a, Measurable fun v => (d v).y a := fun a => Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun v => (d v).mass a := by
    intro a
    have := hy a
    simp only [RespData.mass, RespData.h, hm, hβ]
    fun_prop
  have hC : ∀ a b, Measurable fun v => (d v).C a b := by
    intro a b
    have e1 := hy a
    have e2 := hy b
    have e3 := hG a b
    simp only [RespData.C, Matrix.of_apply, hβ]
    fun_prop
  have hJ : ∀ k, Measurable fun v => (d v).J k := by
    intro k
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    have e1 := hmass b
    have e2 := hmass a
    have e3 := (hC a b).norm
    simp only [RespData.D, RespData.rho, RespData.h, hm, hβ]
    fun_prop
  simp only [hst, ← hd]
  have m1 : MeasurableSet {v : Site L → ℝ | (Y • v, T) ∈ rootDomain' H1 0 γ} :=
    ((h1 H1 hsym).1.preimage hf).measurableSet
  have m2 : ∀ i, MeasurableSet {v | (d v).J i ≤ K₀} := fun i =>
    measurableSet_le (hJ i) measurable_const
  have m3 : MeasurableSet {v | ∀ x, 0 < (d v).y x ∧
      c * (‖(d v).ν x‖ + 1 / (d v).y x) ≤ r} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => (measurableSet_lt measurable_const (hy x)).inter
      (measurableSet_le (((hν x).norm.add (measurable_const.div (hy x))).const_mul c)
        measurable_const)
  exact m1.inter ((m2 0).inter ((m2 60).inter m3))

/-! ### The law at the observation time -/

/-- The seed at `k₀` plus the later increments of the grid walk has independent centred Gaussian
coordinates, with the sum of the two variances. -/
private theorem spectralObs_law {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (Y : ℝ)
    (k₀ : Fin (n + 1)) (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (c₀ : NNReal)
    (hP0 : P k₀ = Measure.pi fun _ : Site L => gaussianReal 0 c₀) :
    Measurable (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
        ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω n - ctGridZ g γ ω k₀)) ∧
      (gridMeasure P).map (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
        ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω n - ctGridZ g γ ω k₀)) =
      Measure.pi fun _ : Site L => gaussianReal 0 (c₀ + Real.toNNReal
        (Y⁻¹ ^ 2 * (remVar γ (g.time k₀) - remVar γ (g.time (Fin.last n))))) := by
  have hstd := spectralObs_stdGauss_prob (Site L)
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, ∀ m, a m = Y⁻¹ * Real.sqrt (g.stepVarN γ m) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n), s = Finset.univ.filter
      (fun m : Fin n => (k₀ : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < n) := ⟨_, rfl⟩
  have he : (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω n - ctGridZ g γ ω k₀)) =
      fun ω => ω.1 k₀ + ∑ m ∈ s, a m • ω.2.1 m := by
    funext ω
    rw [spectralObs_term Y γ g k₀ n k₀.is_le le_rfl ω, hs]
    simp only [ha]
  have hsum : ∑ m ∈ s, a m ^ 2 =
      Y⁻¹ ^ 2 * (remVar γ (g.time k₀) - remVar γ (g.time (Fin.last n))) := by
    rw [← spectralObs_telescope g γ k₀ (Fin.last n) (Fin.le_last k₀), Finset.mul_sum, Fin.val_last,
      spectralObs_sum_Ico (k₀ : ℕ) n le_rfl (fun m => Y⁻¹ ^ 2 * g.stepVarN γ m), hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ha, mul_pow, Real.sq_sqrt (spectralObs_stepVarN_nonneg g hγ m)]
  have hSm : Measurable (fun u : Fin (n + 1) → Site L → ℝ => u k₀) := measurable_pi_apply k₀
  have hBm : Measurable (fun d : Fin n → Site L → ℝ => ∑ m ∈ s, a m • d m) := by fun_prop
  have hBm' : Measurable (fun r : (Fin n → Site L → ℝ) × (Site L → ℝ) => ∑ m ∈ s, a m • r.1 m) :=
    hBm.comp measurable_fst
  have h0 : (gridMeasure P).map (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ω.1 k₀) =
      Measure.pi fun _ : Site L => gaussianReal 0 c₀ := by
    rw [← hP0]
    exact (spectralObs_map_fst (Measure.pi P) _ hSm).trans (measurePreserving_eval P k₀).map_eq
  have h1 : (gridMeasure P).map (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ∑ m ∈ s, a m • ω.2.1 m) =
      Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal (∑ m ∈ s, a m ^ 2)) :=
    (spectralObs_map_snd (Measure.pi P) ((Measure.pi fun _ : Fin n => stdGauss (Site L)).prod
      (stdGauss (Site L))) hBm').trans
      ((spectralObs_map_fst (Measure.pi fun _ : Fin n => stdGauss (Site L)) (stdGauss (Site L))
        hBm).trans (spectralObs_block_law a s))
  have hind : IndepFun (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ω.1 k₀)
      (fun ω => ∑ m ∈ s, a m • ω.2.1 m) (gridMeasure P) :=
    indepFun_prod hSm hBm'
  have m0 : Measurable (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ω.1 k₀) :=
    hSm.comp measurable_fst
  have m1 : Measurable (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ∑ m ∈ s, a m • ω.2.1 m) := hBm'.comp measurable_snd
  rw [he, ← hsum]
  refine ⟨m0.add m1, ?_⟩
  have h := hind.map_add_eq_map_conv_map m0 m1
  rw [h0, h1] at h
  refine Eq.trans h ?_
  unfold Measure.conv
  exact spectralObs_conv_pi _ _

/-- The seed variance and the variance of the later increments add up to `M⁻¹` at the observation
time. -/
private theorem spectralObs_variance (o : Obs) {M Y : ℝ} (hM : 0 < M) (hY : 0 < Y)
    (htm : 0 < trialMassOf o M) (j : ℝ) :
    (1 - Real.exp (-j) / Y) / trialMassOf o M +
      Y⁻¹ ^ 2 * (remVar (Y / trialMassOf o M) j - remVar (Y / trialMassOf o M) (obsTime o M Y)) =
      M⁻¹ := by
  rw [← exposed_at_obsTime o hM hY]
  unfold remVar
  field_simp
  ring

/-- The physical potential `ω'/√M` has independent centred Gaussian coordinates of variance
`M⁻¹`. -/
private theorem spectralObs_noise {M : ℝ} (hM : 0 < M) :
    Measurable (fun ω' : Site L → ℝ => fun x => ω' x / Real.sqrt M) ∧
      (noiseLaw L).map (fun ω' => fun x => ω' x / Real.sqrt M) =
        Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹) := by
  have he : (fun ω' : Site L → ℝ => fun x => ω' x / Real.sqrt M) =
      fun ω' => (Real.sqrt M)⁻¹ • ω' := by
    funext ω' x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  refine ⟨by fun_prop, ?_⟩
  have h := spectralObs_scale_pi (ι := Site L) (Real.sqrt M)⁻¹
  rw [inv_pow, Real.sq_sqrt hM.le] at h
  exact h

/-! ### The cutoff and the failure probability -/

/-- The cutoff `t = V/Y - 12` with `V = L²` and `Y ≤ V^{1/100}`: the Gaussian box fails with
probability at most `V^{-120}`. -/
private theorem spectralObs_cutoff {M Y N : ℝ} (hM : 8 ≤ M) (hN : 4096 ≤ N) (hY : 0 < Y)
    (hYV : Y ≤ (N ^ 2) ^ (1 / 100 : ℝ)) :
    0 ≤ N ^ 2 / Y - 12 ∧
      2 * N ^ 2 * Real.exp (-(M * (N ^ 2 / Y - 12) ^ 2 / 4)) ≤
        (N ^ 2) ^ (-60 : ℝ) * (N ^ 2) ^ (-60 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hV0 : 0 < N ^ 2 := by positivity
  have hV1 : 1 ≤ N ^ 2 := one_le_pow₀ (by linarith)
  have hYN : Y ≤ N := by
    refine hYV.trans ((Real.rpow_le_rpow_of_exponent_le hV1
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_))
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hN0.le]
  have h1 : N ≤ N ^ 2 / Y := by
    rw [le_div_iff₀ hY, sq]
    exact mul_le_mul_of_nonneg_left hYN hN0.le
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = N ^ 2 / Y - 12 := ⟨_, rfl⟩
  rw [← ht]
  have ht2 : N / 2 ≤ t := by linarith
  refine ⟨by linarith, ?_⟩
  have hsq : N ^ 2 / 2 ≤ M * t ^ 2 / 4 := by
    have h2 : (N / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht2 2
    have h3 : 8 * t ^ 2 ≤ M * t ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg t)
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt N := ⟨_, rfl⟩
  have hs64 : 64 ≤ s := by
    rw [hs]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hs2 : s ^ 2 = N := by rw [hs, Real.sq_sqrt hN0.le]
  have hlog : Real.log (N ^ 2) ≤ 4 * (s - 1) := by
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    rw [← hs2, ← pow_mul, Real.log_pow]
    push_cast
    linarith
  have hs4 : 131072 * s ≤ N ^ 2 / 2 := by
    have h2 : (64 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs64 3
    have h3 : (64 : ℝ) ^ 3 * s ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : N ^ 2 = s ^ 3 * s := by rw [← hs2]; ring
    rw [h4]
    linarith
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc 2 * N ^ 2 * Real.exp (-(M * t ^ 2 / 4))
      = Real.exp (Real.log 2 + Real.log (N ^ 2) - M * t ^ 2 / 4) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log two_pos, Real.exp_log hV0]
    _ ≤ Real.exp (Real.log (N ^ 2) * -60 + Real.log (N ^ 2) * -60) :=
        Real.exp_le_exp.2 (by linarith)
    _ = (N ^ 2) ^ (-60 : ℝ) * (N ^ 2) ^ (-60 : ℝ) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hV0]

/-- The bound `x + w(1 - x) ≤ 2w` for the failure probability, with `x ≤ w + w²`. -/
private theorem spectralObs_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A₀ bad B : Set Ω} {w : ℝ} (hA : MeasurableSet A₀) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (h1 : μ A₀ᶜ ≤ ENNReal.ofReal w + ENNReal.ofReal (w * w))
    (h2 : μ (A₀ ∩ bad) ≤ ENNReal.ofReal w * μ A₀) (hB : B ⊆ A₀ᶜ ∪ (A₀ ∩ bad)) :
    μ B ≤ ENNReal.ofReal (2 * w) := by
  have hww : 0 ≤ w * w := mul_nonneg hw0 hw0
  have e1 : μ A₀ᶜ = ENNReal.ofReal (μ.real A₀ᶜ) := (ofReal_measureReal).symm
  have e2 : μ A₀ = ENNReal.ofReal (1 - μ.real A₀ᶜ) := by
    rw [probReal_compl_eq_one_sub hA, sub_sub_cancel, ofReal_measureReal]
  have hx0 : 0 ≤ μ.real A₀ᶜ := measureReal_nonneg
  have hx1 : μ.real A₀ᶜ ≤ 1 := measureReal_le_one
  rw [e1, ← ENNReal.ofReal_add hw0 hww, ENNReal.ofReal_le_ofReal_iff (add_nonneg hw0 hww)] at h1
  rw [e2, ← ENNReal.ofReal_mul hw0] at h2
  refine (measure_mono hB).trans ((measure_union_le _ _).trans ?_)
  rw [e1]
  refine (add_le_add le_rfl h2).trans ?_
  rw [← ENNReal.ofReal_add hx0 (mul_nonneg hw0 (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : μ.real A₀ᶜ * (1 - w) ≤ (w + w * w) * (1 - w) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : 0 ≤ w * w * w := mul_nonneg hww hw0
  linarith

/-- The field envelope is at least `1` and increases in its first constant. -/
private theorem spectralObs_env {C εi j Cs p K t : ℝ} (hε : 0 ≤ εi) (hj : 0 ≤ j) (hCs : 0 ≤ Cs)
    (ht : 0 ≤ t) : 1 ≤ fieldEnv (max C 0) εi j Cs p K t ∧
      fieldEnv C εi j Cs p K t ≤ fieldEnv (max C 0) εi j Cs p K t := by
  have h0 : 0 ≤ 1 + εi * j := by positivity
  have h1 : 0 ≤ Cs * (Real.sqrt ((1 + t) * p / K) + (1 + t) / Real.sqrt K) := by positivity
  unfold fieldEnv
  constructor
  · exact Real.one_le_exp (add_nonneg (mul_nonneg (le_max_right _ _) h0) h1)
  · exact Real.exp_le_exp.2
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h0) le_rfl)

end Native

end Tools

/-- §48.2 [win:row]: from the spectral row of Proposition 19 [prop:sharp], the estimates at the
observation time fail with probability at most `2V^{-60}` in the law of the physical potential. -/
theorem spectralObs_of_sharp {κ a : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (ha : 0 < a)
    (hS : SharpSpectralHyp κ a) :
    ∃ cκ Cκ K₀ b₀ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧ 0 < K₀ ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ u ∈ energyWindow M a E,
      ∃ Y : ℝ, cκ ≤ Y ∧ cκ * height M u ≤ Y ∧ Y ≤ Cκ * height M u ∧
      ∀ (L : ℕ) [NeZero L], L = hostSide (.spectral b E) M →
        noiseLaw L {ω' | ¬ spectralObs_good L M u Y (Y / trialMassOf (.spectral b E) M)
            (obsTime (.spectral b E) M Y) K₀ ω'} ≤
          ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
  classical
  obtain ⟨cκ, Cκ, hc0, hcC, qg, Cent, Cm, ρ₀, bm, B, κm, κp, hqg0, hqg1, hCent, hρ0, hρ1, hbm0,
    hbB, hκm0, hκmp, m₀, hH⟩ := hS
  have hCκ : 0 < Cκ := hc0.trans_le hcC
  -- the constants of the continuation theorem, in their order
  obtain ⟨q, J, KV, K40, -, hq1, bf, Bf, mlo, mhi, -, -, -, -, Klow, hlow⟩ :=
    flow_continuation_low qg Cent (Real.exp Cent) Cm 1 ρ₀ bm B 1 (κm / 2) (2 * κp) 1 {0, 60}
      (fun _ => Cent) ⟨hqg0, hqg1⟩ hCent (Real.one_le_exp hCent) one_pos ⟨hρ0, hρ1⟩
      ⟨hbm0, hbB⟩ one_pos ⟨by positivity, by linarith⟩ ⟨by simp, by simp, by simp⟩ 60
      (by norm_num)
  obtain ⟨k, hk1, -, -, hk⟩ := hlow m₀
  obtain ⟨Cm', hCm'⟩ := hH k hk1
  obtain ⟨Ac, Chigh, C, Cs, ηin, -, -, hCs, hηin, hef⟩ := hk Cm'
  obtain ⟨ei, cvol, hei, -, hcvol, AF0, hAF⟩ := hef 1 one_pos
  obtain ⟨N0, hN0⟩ := hAF (max AF0 0) (le_max_left _ _)
  obtain ⟨b₁, hb₁, hdata⟩ := hCm' ei hei
  obtain ⟨b₂, hb₂, hrows⟩ := spectralEntry_rows (κ := κ) (a := a) (cκ := cκ) (Cκ := 2 * Cκ)
    (ηin := ηin) (cvol := min cvol (κm / 2)) (C := max C 0) (εi := Cent) (Cs := Cs) hκ ha
    ⟨hc0, by linarith⟩ hηin (lt_min hcvol (by positivity)) (le_max_right _ _) hCent hCs.le
  refine ⟨cκ, Cκ, max 1 (max (Klow 0) (Klow 60)), min b₁ b₂, hc0, hcC,
    lt_of_lt_of_le one_pos (le_max_left _ _), lt_min hb₁ hb₂, fun b hb hbb => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hdata b hb (hbb.trans (min_le_left _ _)) 2 two_pos
  obtain ⟨M₂, -, hM₂⟩ := hrows b hb (hbb.trans (min_le_right _ _))
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.1 trialMassOf_bounds
  refine ⟨max (max M₁ M₂) (max M₃ (max 8 (1 / cκ))), lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8)
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun M hM E hE u hu => ?_⟩
  obtain ⟨⟨hMa, hMb⟩, hMc, hM8, hMcκ⟩ : (M₁ ≤ M ∧ M₂ ≤ M) ∧ M₃ ≤ M ∧ 8 ≤ M ∧ 1 / cκ ≤ M := by
    simpa only [max_le_iff] using hM
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  obtain ⟨huκ, huE, hLlo, -, hrest⟩ := hM₂ M hMb E hE u hu
  obtain ⟨Y, hY1, hY2, hY3, j, hj1, hj2, hL⟩ := hM₁ M hMa E hE u huκ huE
  refine ⟨Y, hY1, hY2, hY3, fun L _ hLeq => ?_⟩
  have hY0 : 0 < Y := hc0.trans_le hY1
  have hj0 : 0 < j := by linarith
  have hheight : 0 < height M u := zero_lt_one.trans_le (one_le_height M u)
  have hlast2 : 2 * j ≤ 2 * Cκ * lastTime M := by linarith only [hj2]
  have hlast : j ≤ 2 * Cκ * lastTime M := by linarith only [hlast2, hj0]
  have hK : 0 < scale M E := (scale_bounds hM0 E).1
  obtain ⟨htm1, -⟩ := hM₃ M hMc (.spectral b E) (mul_nonneg hb.le hK.le)
  have htm0 : 0 < trialMassOf (.spectral b E) M := by linarith
  obtain ⟨m, G, S, hSm, hSdata, hSμ⟩ := hL L hLeq
  have hvar := spectralObs_variance (.spectral b E) hM0 hY0 htm0 j
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = Y / trialMassOf (.spectral b E) M := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = obsTime (.spectral b E) M Y := ⟨_, rfl⟩
  obtain ⟨hγ0, hγ1, hγV, hvol, -, hwf⟩ := hrest Y hY1 hY2
    (hY3.trans (mul_le_mul_of_nonneg_right (by linarith only [hCκ]) hheight.le)) L hLeq γ T hγ hT
  obtain ⟨hW, hfield⟩ := hwf j hj1 hlast
  have hjT : 2 * j ≤ T := (hwf (2 * j) (by linarith only [hj1, hj0]) hlast2).1.2.1
  rw [← hγ, ← hT] at hvar ⊢
  rw [← hγ] at hSdata
  -- sizes of the side and of the height
  have hL4 : (4096 : ℝ) ≤ L := by
    rw [hLeq]
    refine le_trans ?_ hLlo
    have h1 : (8 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM8 4
    have h2 : 1 ≤ Real.exp (64 * b * scale M E) := Real.one_le_exp (by positivity)
    calc (4096 : ℝ) ≤ M ^ 4 * 1 := by linarith only [h1]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hV1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hp1 : 1 ≤ pVol L := by
    unfold pVol
    linarith [Real.log_nonneg hV1]
  have hK0 : 0 < 1 / γ := one_div_pos.2 hγ0
  have hvol1 : pVol L ≤ cvol / γ :=
    hvol.trans (div_le_div_of_nonneg_right (min_le_left _ _) hγ0.le)
  have hvol2 : pVol L ≤ κm / 2 * (1 / γ) := by
    refine hvol.trans ((div_le_div_of_nonneg_right (min_le_right _ _) hγ0.le).trans_eq ?_)
    ring
  obtain ⟨henv1, henv2⟩ := spectralObs_env (C := C) (p := pVol L) (K := 1 / γ) hCent hj0.le hCs.le
    (by linarith : 0 ≤ T - j)
  have hmax0 : 0 < max Y Y⁻¹ := hY0.trans_le (le_max_left _ _)
  have hYV : Y ≤ ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ) :=
    (le_max_left _ _).trans ((le_mul_of_one_le_right hmax0.le henv1).trans hfield)
  obtain ⟨ht0, hbox⟩ := spectralObs_cutoff hM8 hL4 hY0 hYV
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (L : ℝ) ^ 2 / Y - 12 := ⟨_, rfl⟩
  rw [← ht] at ht0 hbox
  have hYt : Y * (8 + t) ≤ (L : ℝ) ^ 2 := by
    have : Y * (8 + t) = (L : ℝ) ^ 2 - 4 * Y := by
      rw [ht]
      field_simp
      ring
    linarith
  -- the grid and the cells
  obtain ⟨n, g, k₀, k₁, Ng, x, hk01, hg0, -, hgn, hGS⟩ := ct_gridNodes_exists L γ j ((j + T) / 2) T
    N0 (max AF0 0) ⟨hγ0, hγ1, hγV⟩ ⟨hj0, by linarith, by linarith⟩ (le_max_right _ _)
  have hk0n : (k₀ : ℕ) ≤ n := k₀.is_le
  have hcell : ∀ i : ℕ, ∃ G' : CellGrid L,
      G'.Comparable (κm / 2) (2 * κp) (ellAt (1 / γ) (gridTime g i)) := by
    intro i
    refine ct_cellGrid_exists _ _ _ ⟨by positivity, by linarith⟩ ?_
    have h1 : 0 ≤ gridTime g i := by
      unfold gridTime
      rw [← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    have h2 : 1 / γ ≤ ellAt (1 / γ) (gridTime g i) :=
      le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith))
    exact hp1.trans (hvol2.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  choose Gr hGr using hcell
  -- the seed law and the base matrix
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : NNReal, c₀ = Real.toNNReal
      ((1 - Real.exp (-j) / Y) / trialMassOf (.spectral b E) M) := ⟨_, rfl⟩
  rw [← hc₀] at hSμ
  obtain ⟨P, hP⟩ : ∃ P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ),
      P = fun _ => Measure.pi fun _ : Site L => gaussianReal 0 c₀ := ⟨_, rfl⟩
  have hPprob : ∀ i, IsProbabilityMeasure (P i) := fun i => by rw [hP]; infer_instance
  have hP0 : P k₀ = Measure.pi fun _ : Site L => gaussianReal 0 c₀ := by rw [hP]
  obtain ⟨H0, hH0⟩ : ∃ H0 : Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) →
      Matrix (Site L) (Site L) ℂ, ∀ ω, H0 ω =
        if ∀ y, |ω.1 k₀ y| ≤ t then ctNative Y u (ω.1 k₀) else 0 :=
    ⟨fun ω => if ∀ y, |ω.1 k₀ y| ≤ t then ctNative Y u (ω.1 k₀) else 0, fun _ => rfl⟩
  have hseed : Measurable[Grid.gridPast (k₀ : ℕ)]
      (fun ω : Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) => ω.1 k₀) :=
    spectralObs_seed_past k₀ le_rfl
  have hbm0 : MeasurableSet {y : Site L → ℝ | ∀ i, |y i| ≤ t} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hboxm : MeasurableSet[Grid.gridPast (k₀ : ℕ)]
      {ω : Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) | ∀ y, |ω.1 k₀ y| ≤ t} :=
    hseed hbm0
  have hH0m : Measurable[Grid.gridPast (k₀ : ℕ)] H0 := by
    let _ : MeasurableSpace (Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ)) :=
      Grid.gridPast (k₀ : ℕ)
    have : H0 = fun ω => if ∀ y, |ω.1 k₀ y| ≤ t then ctNative Y u (ω.1 k₀) else 0 :=
      funext hH0
    rw [this]
    exact Measurable.ite hboxm ((spectralObs_measurable_ctNative Y u).comp hseed) measurable_const
  have hu4 : |u| ≤ 4 := huκ.trans (by linarith)
  have hbase : ∀ ω : Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ),
      BaseMat (H0 ω) 1 ((L : ℝ) ^ 2) := by
    intro ω
    rw [hH0 ω]
    by_cases hb : ∀ y, |ω.1 k₀ y| ≤ t
    · rw [ite_eq_left hb]
      refine ⟨spectralObs_ctNative_realSym Y u _, ?_⟩
      rw [Real.rpow_one]
      exact spectralObs_opNorm_mono (spectralObs_ctNative_opNorm Y u t hY0.le hu4 ht0 _ hb)
        (by positivity) hYt
    · rw [ite_eq_right hb]
      exact ⟨spectralObs_realSym_zero, by rw [Real.rpow_one]; exact spectralObs_opNorm_zero⟩
  -- the event of the past at `j`
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Set (Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ)),
      A₀ = {ω | ω.1 k₀ ∈ S} ∩ {ω | ∀ y, |ω.1 k₀ y| ≤ t} := ⟨_, rfl⟩
  have hA₀m : MeasurableSet[Grid.gridPast (k₀ : ℕ)] A₀ := by
    rw [hA₀]
    exact (hseed hSm).inter hboxm
  have hentr : ∀ ω ∈ A₀, ((fun _ => (0 : Site L → ℝ)) ω, j) ∈ rootDomain' (H0 ω) 0 γ ∧
      EntranceLow (stateData' (H0 ω) 0 γ ((fun _ => (0 : Site L → ℝ)) ω, j)) j qg
        Cent (Real.exp Cent) Cm 1 m ρ₀ ei bm B (κm / 2) (2 * κp) G {0, 60} (fun _ => Cent) ∧
      EntranceHigh (stateData' (H0 ω) 0 γ ((fun _ => (0 : Site L → ℝ)) ω, j)) k Cm' G := by
    intro ω hω
    rw [hA₀] at hω
    obtain ⟨hS', hbox'⟩ := hω
    rw [hH0 ω, ite_eq_left (show ∀ y, |ω.1 k₀ y| ≤ t from hbox')]
    obtain ⟨hroot, hlowE, hhigh⟩ := hSdata (ω.1 k₀) hS'
    exact ⟨hroot, spectralObs_entranceLow_mono hlowE (by linarith) (by linarith), hhigh⟩
  have hnT : (k₀ : ℕ) + (n - k₀) = n := Nat.add_sub_cancel' hk0n
  have hgT : gridTime g n = T := by
    have h := spectralObs_gridTime_fin g (Fin.last n)
    rw [Fin.val_last] at h
    rw [h, hgn]
  have hrun := hN0 L n (fun _ => Site L → ℝ) P 0 γ g Ng x k₀ (n - k₀)
    (fun _ => 0) H0 j T m G (fun i => Gr (k₀ + i)) A₀ hGS (by norm_num) hW hvol1
    (by rw [spectralObs_gridTime_fin, hg0]) (by rw [hnT, hgT]) hnT.le
    (by rw [hgT]; exact hW.2.2.1)
    (fun i => hGr (k₀ + i)) (@measurable_const _ _ _ (Grid.gridPast (k₀ : ℕ)) _)
    hH0m hbase hA₀m hentr
  unfold CondFail at hrun
  have : IsProbabilityMeasure (Grid.stdGauss (Site L)) := spectralObs_stdGauss_prob _
  have : IsProbabilityMeasure (Grid.gridMeasure (ι := Site L) P) := by
    unfold Grid.gridMeasure; infer_instance
  -- the seed variance
  have hexpj : Real.exp (-j) ≤ Y := by
    have h1 : Real.exp (-j) ≤ Real.exp (-Real.log M) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log M), Real.exp_log hM0] at h1
    refine h1.trans (le_trans ?_ hY1)
    rw [inv_eq_one_div]
    exact (one_div_le hM0 hc0).2 hMcκ
  have hq0 : 0 ≤ (1 - Real.exp (-j) / Y) / trialMassOf (.spectral b E) M :=
    div_nonneg (sub_nonneg.2 ((div_le_one hY0).2 hexpj)) htm0.le
  have hc₀M : (c₀ : ℝ) ≤ 2 / M := by
    rw [hc₀, Real.coe_toNNReal _ hq0, div_le_div_iff₀ htm0 hM0]
    have h1 : 0 ≤ Real.exp (-j) / Y := div_nonneg (Real.exp_pos _).le hY0.le
    have h2 : (1 - Real.exp (-j) / Y) * M ≤ 1 * M :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) hM0.le
    linarith only [h2, htm1]
  have hw0 : 0 ≤ ((L : ℝ) ^ 2) ^ (-60 : ℝ) := Real.rpow_nonneg hV0.le _
  have hw1 : ((L : ℝ) ^ 2) ^ (-60 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hμ1 : Grid.gridMeasure P A₀ᶜ ≤ ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) +
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ) * ((L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
    have hsub : A₀ᶜ ⊆ {ω | ω.1 k₀ ∈ Sᶜ} ∪
        {ω | ω.1 k₀ ∈ {v : Site L → ℝ | ¬ ∀ y, |v y| ≤ t}} := by
      intro ω hω
      rw [hA₀] at hω
      by_cases hS' : ω.1 k₀ ∈ S
      · exact Or.inr fun hbox' => hω ⟨hS', hbox'⟩
      · exact Or.inl hS'
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [spectralObs_marginal P k₀ hSm.compl, hP0]
      exact hSμ
    · have hbm1 : MeasurableSet {v : Site L → ℝ | ¬ ∀ y, |v y| ≤ t} := hbm0.compl
      rw [spectralObs_marginal P k₀ hbm1, hP0]
      refine (spectralObs_box_tail _ (2 / M) t hc₀M ht0).trans (ENNReal.ofReal_le_ofReal ?_)
      have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
        simp [Fintype.card_prod, ZMod.card, sq]
      have h1 : t ^ 2 / (2 * (2 / M)) = M * t ^ 2 / 4 := by
        field_simp
        ring
      rw [hcard, h1]
      exact hbox
  -- the law of the potential at the observation time
  obtain ⟨W, hWdef⟩ : ∃ W : Grid.GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) →
      Site L → ℝ, W = fun ω => ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω n - ctGridZ g γ ω k₀) := ⟨_, rfl⟩
  obtain ⟨hWm, hWlaw⟩ := spectralObs_law (L := L) g hγ0.le Y k₀ P c₀ hP0
  rw [← hWdef] at hWm hWlaw
  have hinc : 0 ≤ Y⁻¹ ^ 2 * (Grid.remVar γ j - Grid.remVar γ T) := by
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.2 (mul_le_mul_of_nonneg_left ?_ hγ0.le))
    exact Real.exp_le_exp.2 (by linarith)
  rw [hg0, hgn, hc₀, ← Real.toNNReal_add hq0 hinc, hvar] at hWlaw
  obtain ⟨hNm, hNlaw⟩ := spectralObs_noise (L := L) hM0
  have hgood := spectralObs_measurable (L := L) hY0.ne' hγ0 u T (max 1 (max (Klow 0) (Klow 60)))
    (max Y Y⁻¹) (((L : ℝ) ^ 2) ^ (1 / 100 : ℝ))
  have hpre : noiseLaw L {ω' | ¬ spectralObs_good L M u Y γ T
      (max 1 (max (Klow 0) (Klow 60))) ω'} = Grid.gridMeasure P (W ⁻¹' {v : Site L → ℝ |
        ((0 : Site L → ℝ), T) ∈ rootDomain' (ctNative Y u v) 0 γ ∧
        (stateData' (ctNative Y u v) 0 γ (0, T)).J 0 ≤ max 1 (max (Klow 0) (Klow 60)) ∧
        (stateData' (ctNative Y u v) 0 γ (0, T)).J 60 ≤ max 1 (max (Klow 0) (Klow 60)) ∧
        ∀ x, 0 < (stateData' (ctNative Y u v) 0 γ (0, T)).y x ∧
          max Y Y⁻¹ * (‖(stateData' (ctNative Y u v) 0 γ (0, T)).ν x‖ +
            1 / (stateData' (ctNative Y u v) 0 γ (0, T)).y x) ≤
              ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ)}ᶜ) := by
    rw [← Measure.map_apply hWm hgood.compl, hWlaw, ← hNlaw, Measure.map_apply hNm hgood.compl]
    rfl
  rw [hpre]
  refine spectralObs_prob (Grid.gridPast_le _ _ hA₀m) hw0 hw1 hμ1 hrun fun ω hω => ?_
  by_cases hωA : ω ∈ A₀
  · refine Or.inr ⟨hωA, ?_⟩
    by_contra hωbad
    refine hω ?_
    simp only [Set.mem_ofPred_eq] at hωbad
    rw [not_exists] at hωbad
    have hgd := hωbad (n - k₀)
    rw [not_and, not_not] at hgd
    obtain ⟨halive, hroot, hcg⟩ := hgd le_rfl
    have hz := spectralObs_frozen_alive g γ _ x k₀ (fun _ => 0) ω (n - k₀) halive
    have hsum : (fun _ => (0 : Site L → ℝ)) ω + ∑ i ∈ Finset.range (n - k₀),
        Real.sqrt (g.stepVarN γ (k₀ + i)) • Grid.drawAt ω (k₀ + i) =
          ctGridZ g γ ω n - ctGridZ g γ ω k₀ := by
      rw [← spectralObs_gridZ_sub g _ ω hk0n]
      simp
    rw [hz, hsum] at hroot hcg
    have hbox' : ∀ y, |ω.1 k₀ y| ≤ t := by
      rw [hA₀] at hωA
      exact hωA.2
    rw [hnT, hgT, hH0 ω, ite_eq_left hbox'] at hroot hcg
    obtain ⟨hs1, hs2⟩ := spectralObs_state hY0.ne' u γ T (ω.1 k₀)
      (ctGridZ g γ ω n - ctGridZ g γ ω k₀)
    have hWω : W ω = ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω n - ctGridZ g γ ω k₀) := by rw [hWdef]
    rw [hs1, ← hWω] at hroot
    rw [hs2, ← hWω] at hcg
    obtain ⟨-, -, -, -, hJ, -, -, -, hν⟩ := hcg
    refine ⟨hroot, (hJ 0 (by simp)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hJ 60 (by simp)).trans ((le_max_right _ _).trans (le_max_right _ _)), fun y => ⟨?_, ?_⟩⟩
    · exact spectralObs_y_pos (spectralObs_ctNative_realSym Y u _) hγ0 hroot y
    · exact (mul_le_mul_of_nonneg_left ((hν y).trans henv2) hmax0.le).trans hfield
  · exact Or.inl hωA

end Anderson2D
