module

public import Anderson2D.Spatial.ActionEpoch

/-!
# The endpoint comparison on a node track

The node pairing standing for the martingale and drift terms, the jump pairing at the returns,
the backward solution and the comparison hypothesis (6.14), the exact product rule on the node
grid, the endpoint bound (6.15), and the bound of the jump pairing.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

section Objects

variable {l : ℕ} [NeZero l]

namespace Track

variable (T : Track l)

/-- The node pairing: the increments `wᵀ(𝓛⁻_{j+1} − 𝓛_j)z` at the nodes plus the frozen
quadratic drift `∫ wᵀ𝓛_jΓ_j⁻¹𝓛_j z`; it stands for `∫ wᵀ(d𝒩 + ℛ ds)z` of (6.3). -/
def gridMart (k : ℕ) (w z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
      ∫ u in T.s j..T.s (j + 1),
        w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u))

/-- The jump pairing `𝔍_t(w, z)` of §6.2.1. -/
def jumpPair (k : ℕ) (w z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  ∑ j ∈ (Finset.range k).filter (fun j => 0 < j ∧ j ∈ T.ret),
    (w j (T.s j) ⬝ᵥ ((T.dat j).Lap *ᵥ z j (T.s j)) -
      w (j - 1) (T.s j) ⬝ᵥ ((T.pre j).Lap *ᵥ z (j - 1) (T.s j)))

/-- The backward equation `ż = Γ⁻¹𝓛z` on each step (§6.2.6). -/
def IsBackward (k : ℕ) (z : ℕ → ℝ → Site l → ℝ) : Prop :=
  ∀ j < k, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
    HasDerivWithinAt (z j) (((T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)
      (Set.Icc (T.s j) (T.s (j + 1))) u

/-- (6.14) up to node `k`: `|𝔐_t(w, z) + 𝔍_t(w, z)| ≤ e√(A_t(w)A_t(z))` for all
admissible paths and every node `0 < t ≤ k`. -/
def CompareHyp (e : ℝ) (k : ℕ) : Prop :=
  ∀ t, 0 < t → t ≤ k → ∀ w z, T.Admissible t w → T.Admissible t z →
    |T.gridMart t w z + T.jumpPair t w z| ≤ e * Real.sqrt (T.action t w * T.action t z)

end Track

end Objects

/-! ### Calculus on one step -/

section EndpointCalculus

variable {l : ℕ} [NeZero l]

/-- The derivative of `u ↦ f(u) ⬝ g(u)`. -/
private theorem endpoint_hasDerivAt_dot {f g : ℝ → Site l → ℝ} {f' g' : Site l → ℝ} {u : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun x => f x ⬝ᵥ g x) (f' ⬝ᵥ g u + f u ⬝ᵥ g') u := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (x := u)
    (A := fun a x => f x a * g x a) (A' := fun a => f' a * g u a + f u a * g' a)
    fun a _ => ((hasDerivAt_pi.1 hf) a).mul ((hasDerivAt_pi.1 hg) a)
  convert h using 1
  · rfl
  · rw [Finset.sum_add_distrib]
    rfl

/-- The derivative of `u ↦ M f(u)`. -/
private theorem endpoint_hasDerivAt_mulVec (M : Matrix (Site l) (Site l) ℝ) {f : ℝ → Site l → ℝ}
    {f' : Site l → ℝ} {u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x => M *ᵥ f x) (M *ᵥ f') u := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).hasFDerivAt.comp_hasDerivAt u hf
  simpa [Function.comp_def, Matrix.toLin'_apply] using h

/-- A function that agrees on `(a, b)` with a function continuous on `[a, b]` is integrable on
`[a, b]`. -/
private theorem endpoint_ii_of_eqOn {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (h : Set.EqOn f g (Set.Ioo a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun h.symm measurableSet_Ioo

/-- Two functions that agree on `(a, b)` have the same integral over `[a, b]`. -/
private theorem endpoint_integral_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : Set.EqOn f g (Set.Ioo a b)) : ∫ u in a..b, f u = ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- On `(a, b)` the derivative of a function is its derivative within `[a, b]`. -/
private theorem endpoint_deriv_eq {f : ℝ → Site l → ℝ} {a b : ℝ} :
    Set.EqOn (deriv f) (derivWithin f (Set.Icc a b)) (Set.Ioo a b) :=
  fun _ hu => (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)).symm

/-- `u ↦ ∑_a c(a) ẇ(u)_a ż(u)_a` is integrable on a step `[a, b]` of two `C¹` paths. -/
private theorem endpoint_ii_pair (c : Site l → ℝ) {w z : ℝ → Site l → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContDiffOn ℝ 1 w (Set.Icc a b)) (hz : ContDiffOn ℝ 1 z (Set.Icc a b)) :
    IntervalIntegrable (fun u => ∑ x, c x * deriv w u x * deriv z u x) volume a b := by
  have hdw : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hdz : ContinuousOn (derivWithin z (Set.Icc a b)) (Set.Icc a b) :=
    hz.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  refine endpoint_ii_of_eqOn hab.le
    (g := fun u => ∑ x, c x * derivWithin w (Set.Icc a b) u x * derivWithin z (Set.Icc a b) u x)
    ?_ ?_
  · refine continuousOn_finsetSum _ fun x _ => ?_
    exact (continuousOn_const.mul ((continuous_apply x).comp_continuousOn hdw)).mul
      ((continuous_apply x).comp_continuousOn hdz)
  · intro u hu
    simp only [endpoint_deriv_eq hu]

/-- The exact product rule on one step `[a, b]` of the frozen generator, for a `C¹` path `w`
and a solution `z` of `ż = Γ⁻¹𝓛z`:
`w(b)ᵀ𝓛z(b) − w(a)ᵀ𝓛z(a) = ∫⟨ẇ, ż⟩_c + ∫wᵀ𝓛Γ⁻¹𝓛z`. -/
private theorem endpoint_step (d : SpatialData l) {a b : ℝ} (hab : a < b) (hc : ∀ x, 0 < d.c x)
    (w z : ℝ → Site l → ℝ) (hw : ContDiffOn ℝ 1 w (Set.Icc a b))
    (hz : ∀ u ∈ Set.Icc a b, HasDerivWithinAt z ((d.Ginv * d.Lap) *ᵥ z u) (Set.Icc a b) u) :
    w b ⬝ᵥ (d.Lap *ᵥ z b) - w a ⬝ᵥ (d.Lap *ᵥ z a) =
      (∫ u in a..b, ∑ x, d.c x * deriv w u x * deriv z u x) +
        ∫ u in a..b, w u ⬝ᵥ ((d.Lap * d.Ginv * d.Lap) *ᵥ z u) := by
  set M := d.Ginv * d.Lap with hM
  set L := d.Lap with hL
  have hzc : ContinuousOn z (Set.Icc a b) := fun u hu => (hz u hu).continuousWithinAt
  have hwc : ContinuousOn w (Set.Icc a b) := hw.continuousOn
  have hdw : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hLc : Continuous fun v : Site l → ℝ => L *ᵥ v :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hMc : Continuous fun v : Site l → ℝ => L *ᵥ (M *ᵥ v) :=
    Continuous.matrix_mulVec continuous_const
      (Continuous.matrix_mulVec continuous_const continuous_id)
  have hdot : Continuous fun p : (Site l → ℝ) × (Site l → ℝ) => p.1 ⬝ᵥ p.2 :=
    continuous_fst.dotProduct continuous_snd
  set F' : ℝ → ℝ := fun u =>
    derivWithin w (Set.Icc a b) u ⬝ᵥ (L *ᵥ z u) + w u ⬝ᵥ (L *ᵥ (M *ᵥ z u)) with hF'
  have hF'c : ContinuousOn F' (Set.Icc a b) := by
    refine (hdot.comp_continuousOn (hdw.prodMk (hLc.comp_continuousOn hzc))).add
      (hdot.comp_continuousOn (hwc.prodMk (hMc.comp_continuousOn hzc)))
  have hFc : ContinuousOn (fun u => w u ⬝ᵥ (L *ᵥ z u)) (Set.Icc a b) :=
    hdot.comp_continuousOn (hwc.prodMk (hLc.comp_continuousOn hzc))
  have hzd : ∀ u ∈ Set.Ioo a b, HasDerivAt z (M *ᵥ z u) u := fun u hu =>
    (hz u (Set.Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hwd : ∀ u ∈ Set.Ioo a b, HasDerivAt w (derivWithin w (Set.Icc a b) u) u := by
    intro u hu
    have hdf : DifferentiableAt ℝ w u :=
      (hw.differentiableOn one_ne_zero u (Set.Ioo_subset_Icc_self hu)).differentiableAt
        (Icc_mem_nhds hu.1 hu.2)
    rw [← endpoint_deriv_eq hu]
    exact hdf.hasDerivAt
  have hftc : ∫ u in a..b, F' u = w b ⬝ᵥ (L *ᵥ z b) - w a ⬝ᵥ (L *ᵥ z a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFc (fun u hu => ?_)
      (hF'c.intervalIntegrable_of_Icc hab.le)
    exact endpoint_hasDerivAt_dot (hwd u hu) (endpoint_hasDerivAt_mulVec L (hzd u hu))
  -- the integrand on the open step
  have hQc : ContinuousOn (fun u => ∑ x, d.c x * derivWithin w (Set.Icc a b) u x *
      (M *ᵥ z u) x) (Set.Icc a b) := by
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact (continuousOn_const.mul ((continuous_apply x).comp_continuousOn hdw)).mul
      ((continuous_apply x).comp_continuousOn
        ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn hzc))
  have hQeq : Set.EqOn (fun u => ∑ x, d.c x * deriv w u x * deriv z u x)
      (fun u => ∑ x, d.c x * derivWithin w (Set.Icc a b) u x * (M *ᵥ z u) x) (Set.Ioo a b) := by
    intro u hu
    simp only
    rw [endpoint_deriv_eq (f := w) hu, (hzd u hu).deriv]
  have hRc : ContinuousOn (fun u => w u ⬝ᵥ ((L * d.Ginv * L) *ᵥ z u)) (Set.Icc a b) :=
    hdot.comp_continuousOn (hwc.prodMk
      ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn hzc))
  have hsplit : Set.EqOn F' (fun u => (∑ x, d.c x * deriv w u x * deriv z u x) +
      w u ⬝ᵥ ((L * d.Ginv * L) *ᵥ z u)) (Set.Ioo a b) := by
    intro u hu
    simp only [hF']
    rw [endpoint_deriv_eq (f := w) hu, (hzd u hu).deriv]
    congr 1
    · simp only [dotProduct, hM, ← Matrix.mulVec_mulVec, SpatialData.Ginv, mulVec_diagonal]
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp [(hc x).ne']
    · rw [hM, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← hftc, endpoint_integral_congr hab.le hsplit,
    intervalIntegral.integral_add (endpoint_ii_of_eqOn hab.le hQc hQeq)
      (hRc.intervalIntegrable_of_Icc hab.le)]

/-- Telescoping over the nodes `0 … k`, `0 < k`. -/
private theorem endpoint_tele (a ψ : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    ψ k - a 0 = (∑ j ∈ Finset.range k, (ψ (j + 1) - a j)) +
      ∑ j ∈ (Finset.range k).filter (fun j => 0 < j), (a j - ψ j) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Finset.sum_filter]
    · rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
      simp only [hn, ↓reduceIte]
      rw [Finset.sum_insert (by simp)]
      have := ih hn
      linarith

/-- `‖f‖²_c = ∑_a c(a) f_a f_a`. -/
private theorem endpoint_sqNorm_eq (d : SpatialData l) (f : Site l → ℝ) :
    d.sqNorm f = ∑ a, d.c a * f a * f a := by
  simp [SpatialData.sqNorm, sq, mul_assoc]

/-- The Laplacian of Markov data is symmetric: `vᵀ𝓛w = wᵀ𝓛v`. -/
private theorem endpoint_dot_symm (d : SpatialData l) (hDs : d.Dᵀ = d.D) (v w : Site l → ℝ) :
    v ⬝ᵥ (d.Lap *ᵥ w) = w ⬝ᵥ (d.Lap *ᵥ v) := by
  have hsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    have := congrFun (congrFun hDs a) b
    simpa [Matrix.transpose_apply] using this
  have hL : d.Lapᵀ = d.Lap := by
    rw [SpatialData.Lap, Matrix.transpose_sub, Matrix.diagonal_transpose]
    congr 1
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, hsym]
    ring
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL, dotProduct_comm]

/-- The energy of Markov data is nonnegative:
`2E(f) = ∑_{a,b} c(a)D_ab c(b)(f_a − f_b)² ≥ 0`. -/
private theorem endpoint_energy_nonneg (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    0 ≤ d.energy f := by
  obtain ⟨hc, hDs, hD0, hrow⟩ := hd
  have hsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    have := congrFun (congrFun hDs a) b
    simpa [Matrix.transpose_apply] using this
  set K : Site l → Site l → ℝ := fun a b => d.c a * d.D a b * d.c b with hK
  have hE : d.energy f = (∑ a, d.c a * f a ^ 2) - ∑ a, ∑ b, K a b * f a * f b := by
    simp only [SpatialData.energy, SpatialData.Lap, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, hK]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∑ a, ∑ b, K a b * f a ^ 2 = ∑ a, d.c a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by
      have := hrow a
      calc ∑ b, K a b * f a ^ 2 = d.c a * f a ^ 2 * ∑ b, d.D a b * d.c b := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by simp only [hK]; ring
        _ = d.c a * f a ^ 2 := by rw [this, mul_one]
  have h2 : ∑ a, ∑ b, K a b * f b ^ 2 = ∑ a, d.c a * f a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hrow b
    calc ∑ a, K a b * f b ^ 2 = d.c b * f b ^ 2 * ∑ a, d.D b a * d.c a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by simp only [hK, hsym b a]; ring
      _ = d.c b * f b ^ 2 := by rw [this, mul_one]
  have h3 : 0 ≤ ∑ a, ∑ b, K a b * (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le) (sq_nonneg _)
  have h4 : ∑ a, ∑ b, K a b * (f a - f b) ^ 2 =
      (∑ a, ∑ b, K a b * f a ^ 2) + (∑ a, ∑ b, K a b * f b ^ 2) -
        2 * ∑ a, ∑ b, K a b * f a * f b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hE]
  linarith

/-- On increasing nodes with Markov step data the action is nonnegative. -/
private theorem endpoint_action_nonneg (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov) (z : ℕ → ℝ → Site l → ℝ) : 0 ≤ T.action k z := by
  refine add_nonneg (endpoint_energy_nonneg _ (hM 0 (Nat.zero_le _)) _)
    (Finset.sum_nonneg fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  exact intervalIntegral.integral_nonneg (hs j hj').le fun u _ =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM j hj'.le).1 a).le (sq_nonneg _)

/-- The Cauchy–Schwarz inequality for the action:
`|w(i)ᵀ𝓛_i z(i) + ∫⟨ẇ, ż⟩_c| ≤ √(A_t(w)A_t(z))`. -/
private theorem endpoint_cs (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov) (w z : ℕ → ℝ → Site l → ℝ)
    (hw : ∀ j < k, ContDiffOn ℝ 1 (w j) (Set.Icc (T.s j) (T.s (j + 1))))
    (hz : ∀ j < k, ContDiffOn ℝ 1 (z j) (Set.Icc (T.s j) (T.s (j + 1)))) :
    |w 0 (T.s 0) ⬝ᵥ ((T.dat 0).Lap *ᵥ z 0 (T.s 0)) +
        ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
          ∑ a, (T.dat j).c a * deriv (w j) u a * deriv (z j) u a| ≤
      Real.sqrt (T.action k w * T.action k z) := by
  set B := w 0 (T.s 0) ⬝ᵥ ((T.dat 0).Lap *ᵥ z 0 (T.s 0)) +
    ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
      ∑ a, (T.dat j).c a * deriv (w j) u a * deriv (z j) u a with hB
  have hM0 := hM 0 (Nat.zero_le _)
  have hact : ∀ v : ℕ → ℝ → Site l → ℝ,
      T.action k v = v 0 (T.s 0) ⬝ᵥ ((T.dat 0).Lap *ᵥ v 0 (T.s 0)) +
      ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
        ∑ a, (T.dat j).c a * deriv (v j) u a * deriv (v j) u a := fun v => by
    simp only [Track.action, SpatialData.energy, endpoint_sqNorm_eq]
  have hquad : ∀ t : ℝ, 0 ≤ T.action k z * (t * t) + 2 * B * t + T.action k w := by
    intro t
    set x := w 0 (T.s 0)
    set y := z 0 (T.s 0)
    have hE : (T.dat 0).energy (x + t • y) = x ⬝ᵥ ((T.dat 0).Lap *ᵥ x) +
        2 * t * (x ⬝ᵥ ((T.dat 0).Lap *ᵥ y)) + t * t * (y ⬝ᵥ ((T.dat 0).Lap *ᵥ y)) := by
      simp only [SpatialData.energy, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [endpoint_dot_symm _ hM0.2.1 y x]
      ring
    have hj : ∀ j ∈ Finset.range k,
        (∫ u in T.s j..T.s (j + 1), ∑ a, (T.dat j).c a * deriv (w j) u a * deriv (w j) u a) +
          2 * t * (∫ u in T.s j..T.s (j + 1),
            ∑ a, (T.dat j).c a * deriv (w j) u a * deriv (z j) u a) +
          t * t * (∫ u in T.s j..T.s (j + 1),
            ∑ a, (T.dat j).c a * deriv (z j) u a * deriv (z j) u a) =
        ∫ u in T.s j..T.s (j + 1), ∑ a, (T.dat j).c a *
          (deriv (w j) u a + t * deriv (z j) u a) * (deriv (w j) u a + t * deriv (z j) u a) := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have i1 := endpoint_ii_pair (T.dat j).c (hs j hj') (hw j hj') (hw j hj')
      have i2 := endpoint_ii_pair (T.dat j).c (hs j hj') (hw j hj') (hz j hj')
      have i3 := endpoint_ii_pair (T.dat j).c (hs j hj') (hz j hj') (hz j hj')
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add i1 (i2.const_mul _),
        ← intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hpos : 0 ≤ (T.dat 0).energy (x + t • y) + ∑ j ∈ Finset.range k,
        ∫ u in T.s j..T.s (j + 1), ∑ a, (T.dat j).c a *
          (deriv (w j) u a + t * deriv (z j) u a) * (deriv (w j) u a + t * deriv (z j) u a) := by
      refine add_nonneg (endpoint_energy_nonneg _ hM0 _) (Finset.sum_nonneg fun j hj => ?_)
      have hj' := Finset.mem_range.1 hj
      exact intervalIntegral.integral_nonneg (hs j hj').le fun u _ =>
        Finset.sum_nonneg fun a _ => by
          rw [mul_assoc]
          exact mul_nonneg ((hM j hj'.le).1 a).le (mul_self_nonneg _)
    rw [hE, ← Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hpos
    rw [hact w, hact z, hB]
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hB2 : B ^ 2 ≤ T.action k w * T.action k z := by nlinarith
  exact Real.abs_le_sqrt hB2

/-- Increasing node times: `s_0 ≤ s_j` for `j ≤ k`. -/
private theorem endpoint_s_mono (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1)) :
    ∀ j ≤ k, T.s 0 ≤ T.s j := by
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ n ih => exact (ih (by omega)).trans (hs n (by omega)).le

/-- The backward solution through `z(t) = g`: on each step
`z_j(u) = exp((u − s_{j+1})Γ_j⁻¹𝓛_j) z_j(s_{j+1})`, carried across a return by the jump map. -/
private theorem endpoint_backward (T : Track l) (k : ℕ) (hk : 0 < k) (g : Site l → ℝ) :
    ∃ z : ℕ → ℝ → Site l → ℝ, T.Admissible k z ∧ T.IsBackward k z ∧ T.endVal k z = g := by
  classical
  set A : ℕ → (Site l → ℝ) →L[ℝ] (Site l → ℝ) := fun j =>
    LinearMap.toContinuousLinearMap (Matrix.toLin' ((T.dat j).Ginv * (T.dat j).Lap)) with hAdef
  have hA : ∀ j v, A j v = ((T.dat j).Ginv * (T.dat j).Lap) *ᵥ v := fun j v => by
    simp [hAdef, Matrix.toLin'_apply]
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → ℝ → (Site l → ℝ) → Site l → ℝ,
      ∀ j u v, P j u v = NormedSpace.exp ((u - T.s (j + 1)) • A j) v := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ j v u, HasDerivAt (fun u => P j u v) (A j (P j u v)) u := by
    intro j v u
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A j) (u - T.s (j + 1))
    have h2 := (h1.comp_sub_const u (T.s (j + 1))).clm_apply (hasDerivAt_const u v)
    simp only [hPdef]
    convert h2 using 1
    simp
  have hP1 : ∀ j v, P j (T.s (j + 1)) v = v := fun j v => by simp [hPdef]
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → (Site l → ℝ) → Site l → ℝ, ∀ j f, J j f =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c f else f :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y, hY0, hYs⟩ : ∃ Y : ℕ → Site l → ℝ, Y 0 = g ∧
      ∀ n, Y (n + 1) = J (k - 1 - n) (P (k - 1 - n) (T.s (k - 1 - n)) (Y n)) :=
    ⟨fun n => Nat.rec (motive := fun _ => Site l → ℝ) g
      (fun n y => J (k - 1 - n) (P (k - 1 - n) (T.s (k - 1 - n)) y)) n, rfl, fun _ => rfl⟩
  refine ⟨fun j u => P j u (Y (k - 1 - j)), ⟨fun j _ => ?_, fun j hj0 hjk => ?_⟩,
    fun j _ u _ => ?_, ?_⟩
  · have hd : Differentiable ℝ fun u => P j u (Y (k - 1 - j)) := fun u =>
      (hP j _ u).differentiableAt
    have hderiv : deriv (fun u => P j u (Y (k - 1 - j))) =
        fun u => A j (P j u (Y (k - 1 - j))) := funext fun u => (hP j _ u).deriv
    have hc1 : ContDiff ℝ 1 fun u => P j u (Y (k - 1 - j)) :=
      contDiff_one_iff_deriv.2 ⟨hd, by rw [hderiv]; exact (A j).continuous.comp hd.continuous⟩
    exact hc1.contDiffOn
  · have e1 : j - 1 + 1 = j := Nat.sub_add_cancel hj0
    have e2 : k - 1 - (j - 1) = (k - 1 - j) + 1 := by omega
    have e3 : k - 1 - (k - 1 - j) = j := by omega
    have h := hP1 (j - 1) (Y (k - 1 - (j - 1)))
    rw [e1] at h
    simp only
    rw [h, e2, hYs, e3, hJ]
  · rw [← hA]
    exact (hP j _ u).hasDerivWithinAt
  · have e1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have h := hP1 (k - 1) (Y (k - 1 - (k - 1)))
    rw [e1] at h
    simp only [Track.endVal]
    rw [h, Nat.sub_self, hY0]

end EndpointCalculus

/-! ### The jump pairing at one return -/

section EndpointJump

variable {l : ℕ} [NeZero l]

/-- The cell mean is linear: `(f + s g)_I = f_I + s g_I`. -/
private theorem endpoint_cellMean_lin (G : CellGrid l) (c f g : Site l → ℝ) (s : ℝ)
    (I : Fin G.k₁ × Fin G.k₂) :
    G.cellMean c (f + s • g) I = G.cellMean c f I + s * G.cellMean c g I := by
  simp only [CellGrid.cellMean]
  rw [mul_div_assoc', ← add_div]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ring

/-- The jump map is linear: `𝒯(f + s g) = 𝒯f + s 𝒯g`. -/
private theorem endpoint_jumpMap_lin (G : CellGrid l) (cm cp f g : Site l → ℝ) (s : ℝ) :
    G.jumpMap cm cp (f + s • g) = G.jumpMap cm cp f + s • G.jumpMap cm cp g := by
  funext a
  simp only [CellGrid.jumpMap, endpoint_cellMean_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The parallelogram law of the neighbour form:
`𝒟(f + s g) + 𝒟(f − s g) = 2𝒟(f) + 2s²𝒟(g)`. -/
private theorem endpoint_form_par (G : CellGrid l) (c f g : Site l → ℝ) (s : ℝ) :
    G.form c (f + s • g) + G.form c (f + (-s) • g) = 2 * G.form c f + 2 * s ^ 2 * G.form c g := by
  classical
  simp only [CellGrid.form, endpoint_cellMean_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ a, c a * (f a + s * g a - (G.cellMean c f (G.cell a) +
        s * G.cellMean c g (G.cell a))) ^ 2) +
      ∑ a, c a * (f a + -s * g a - (G.cellMean c f (G.cell a) +
        -s * G.cellMean c g (G.cell a))) ^ 2 =
      2 * (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
        2 * s ^ 2 * ∑ a, c a * (g a - G.cellMean c g (G.cell a)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I + s * G.cellMean c g I -
        (G.cellMean c f I' + s * G.cellMean c g I')) ^ 2 else 0) +
      (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I + -s * G.cellMean c g I -
        (G.cellMean c f I' + -s * G.cellMean c g I')) ^ 2 else 0) =
      2 * (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) +
        2 * s ^ 2 *
          ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c g I - G.cellMean c g I') ^ 2 else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I' _ => ?_
    split_ifs <;> ring
  linarith

/-- The neighbour form of a nonnegative weight is nonnegative. -/
private theorem endpoint_form_nonneg (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    0 ≤ G.form c f := by
  classical
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Polarization of a symmetric form: `(f + s g)ᵀ𝓛(f + s g) − (f − s g)ᵀ𝓛(f − s g) = 4s fᵀ𝓛g`. -/
private theorem endpoint_polar (d : SpatialData l) (hDs : d.Dᵀ = d.D) (f g : Site l → ℝ)
    (s : ℝ) : d.energy (f + s • g) - d.energy (f + (-s) • g) = 4 * s * (f ⬝ᵥ (d.Lap *ᵥ g)) := by
  simp only [SpatialData.energy, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [endpoint_dot_symm d hDs g f]
  ring

/-- `x ≤ Ps + Q/s` for every `s > 0`, with `P, Q ≥ 0`, gives `x ≤ 2√(PQ)`. -/
private theorem endpoint_amgm {x P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ s : ℝ, 0 < s → x ≤ P * s + Q / s) : x ≤ 2 * Real.sqrt (P * Q) := by
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hx
    replace hx := not_le.1 hx
    have := h (2 * (Q + 1) / x) (by positivity)
    rw [zero_mul, zero_add, div_div_eq_mul_div] at this
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  rcases hQ.eq_or_lt with hQ0 | hQ0
  · subst hQ0
    rw [mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hx
    replace hx := not_le.1 hx
    have := h (x / (2 * P)) (by positivity)
    have e : P * (x / (2 * P)) = x / 2 := by field_simp
    rw [zero_div, add_zero, e] at this
    linarith
  have hp := Real.sqrt_pos.2 hP0
  have hq := Real.sqrt_pos.2 hQ0
  have h1 := h (Real.sqrt Q / Real.sqrt P) (div_pos hq hp)
  have hP2 := Real.sq_sqrt hP0.le
  have hQ2 := Real.sq_sqrt hQ0.le
  rw [Real.sqrt_mul hP0.le]
  have e : P * (Real.sqrt Q / Real.sqrt P) + Q / (Real.sqrt Q / Real.sqrt P) =
      2 * (Real.sqrt P * Real.sqrt Q) := by
    rw [← hP2, ← hQ2]
    field_simp
    rw [Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
    ring
  linarith

/-- The dyadic depth: for `0 < x ≤ L` some `n` has `x ≤ L/2ⁿ < 2x`. -/
private theorem endpoint_depth (l : ℕ) {x : ℝ} (hx : 0 < x) (hxl : x ≤ l) :
    ∃ n : ℕ, x ≤ (l : ℝ) / 2 ^ n ∧ (l : ℝ) / 2 ^ n < 2 * x := by
  set r := ⌊(l : ℝ) / x⌋₊ with hr
  have hr1 : 1 ≤ (l : ℝ) / x := by rw [le_div_iff₀ hx]; linarith
  have hr0 : r ≠ 0 := (Nat.floor_pos.2 hr1).ne'
  refine ⟨Nat.log 2 r, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 hr0
    have h2 : ((2 ^ Nat.log 2 r : ℕ) : ℝ) ≤ (l : ℝ) / x :=
      (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
    push_cast at h2
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hx] at h2
    linarith
  · have h1 : r < 2 ^ (Nat.log 2 r).succ := Nat.lt_pow_succ_log_self (by norm_num) r
    have h2 : (l : ℝ) / x < ((2 ^ (Nat.log 2 r).succ : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h1)
    push_cast at h2
    rw [div_lt_iff₀ hx, pow_succ] at h2
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-- The pairing at one return: if `|E⁺(f) − E⁻(𝒯f)| ≤ λ𝒟(f)` for all `f`, with `𝒟(f) ≤ Ca`
and `𝒟(g) ≤ Cb`, then `|fᵀ𝓛⁺g − (𝒯f)ᵀ𝓛⁻(𝒯g)| ≤ λC√(ab)`. -/
private theorem endpoint_pair (G : CellGrid l) (dm dp : SpatialData l)
    (hm : dm.Dᵀ = dm.D) (hp : dp.Dᵀ = dp.D) (hcp : ∀ a, 0 ≤ dp.c a) {lam C a b : ℝ}
    (hlam : 0 ≤ lam) (hC : 0 < C) (hR : ∀ f, |dp.energy f - dm.energy (G.jumpMap dm.c dp.c f)| ≤
      lam * G.form dp.c f) (f g : Site l → ℝ) (hf : G.form dp.c f ≤ C * a)
    (hg : G.form dp.c g ≤ C * b) :
    |f ⬝ᵥ (dp.Lap *ᵥ g) - G.jumpMap dm.c dp.c f ⬝ᵥ (dm.Lap *ᵥ G.jumpMap dm.c dp.c g)| ≤
      lam * C * Real.sqrt (a * b) := by
  set B := f ⬝ᵥ (dp.Lap *ᵥ g) - G.jumpMap dm.c dp.c f ⬝ᵥ (dm.Lap *ᵥ G.jumpMap dm.c dp.c g)
    with hB
  have hf0 := endpoint_form_nonneg G dp.c f hcp
  have hg0 := endpoint_form_nonneg G dp.c g hcp
  have ha : 0 ≤ a := by
    by_contra h
    replace h := not_le.1 h
    nlinarith
  have hb : 0 ≤ b := by
    by_contra h
    replace h := not_le.1 h
    nlinarith
  have hstep : ∀ s : ℝ, 0 < s → |B| ≤ (lam * C * b / 2) * s + (lam * C * a / 2) / s := by
    intro s hs
    have h1 := hR (f + s • g)
    have h2 := hR (f + (-s) • g)
    rw [endpoint_jumpMap_lin] at h1 h2
    have hpol : (dp.energy (f + s • g) -
          dm.energy (G.jumpMap dm.c dp.c f + s • G.jumpMap dm.c dp.c g)) -
        (dp.energy (f + (-s) • g) -
          dm.energy (G.jumpMap dm.c dp.c f + (-s) • G.jumpMap dm.c dp.c g)) = 4 * s * B := by
      have e1 := endpoint_polar dp hp f g s
      have e2 := endpoint_polar dm hm (G.jumpMap dm.c dp.c f) (G.jumpMap dm.c dp.c g) s
      rw [hB]
      linarith
    have hpar := endpoint_form_par G dp.c f g s
    have h4 : 4 * s * |B| ≤ lam * (2 * G.form dp.c f + 2 * s ^ 2 * G.form dp.c g) := by
      rw [← hpar, mul_add, ← abs_of_pos (by linarith : (0 : ℝ) < 4 * s), ← abs_mul, ← hpol]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have h5 : lam * (2 * G.form dp.c f + 2 * s ^ 2 * G.form dp.c g) ≤
        lam * (2 * (C * a) + 2 * s ^ 2 * (C * b)) := by
      gcongr
    have e : (lam * C * b / 2) * s + (lam * C * a / 2) / s =
        lam * (2 * (C * a) + 2 * s ^ 2 * (C * b)) / (4 * s) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have := endpoint_amgm (by positivity) (by positivity) hstep
  have e : 2 * Real.sqrt (lam * C * b / 2 * (lam * C * a / 2)) = lam * C * Real.sqrt (a * b) := by
    rw [show lam * C * b / 2 * (lam * C * a / 2) = (lam * C / 2) ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  linarith

end EndpointJump

section EndpointPins

variable {l : ℕ} [NeZero l]

/-- The product rule of §6.2.6 on the node grid, exact: for the backward solution `z`
and an admissible `w`,
`w(t)ᵀ𝓛_t z(t) = w(i)ᵀ𝓛_i z(i) + ∫⟨ẇ, ż⟩_c + 𝔐_t(w, z) + 𝔍_t(w, z)`. -/
theorem spatial_productRule (T : Track l) (hT : T.Consistent) (k : ℕ) (hk : 0 < k)
    (hs : ∀ j < k, T.s j < T.s (j + 1)) (hc : ∀ j < k, ∀ a, 0 < (T.dat j).c a)
    (w z : ℕ → ℝ → Site l → ℝ) (hw : T.Admissible k w) (hz : T.Admissible k z)
    (hzb : T.IsBackward k z) :
    T.endVal k w ⬝ᵥ ((T.pre k).Lap *ᵥ T.endVal k z) =
      w 0 (T.s 0) ⬝ᵥ ((T.dat 0).Lap *ᵥ z 0 (T.s 0)) +
        (∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
          ∑ a, (T.dat j).c a * deriv (w j) u a * deriv (z j) u a) +
        T.gridMart k w z + T.jumpPair k w z := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j = w j (T.s j) ⬝ᵥ ((T.dat j).Lap *ᵥ z j (T.s j)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ, ∀ j,
      ψ j = w (j - 1) (T.s j) ⬝ᵥ ((T.pre j).Lap *ᵥ z (j - 1) (T.s j)) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ j ∈ Finset.range k, ψ (j + 1) - a j =
      (∫ u in T.s j..T.s (j + 1), ∑ x, (T.dat j).c x * deriv (w j) u x * deriv (z j) u x) +
        (w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
          ∫ u in T.s j..T.s (j + 1),
            w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h := endpoint_step (T.dat j) (hs j hj') (hc j hj') (w j) (z j) (hw.1 j hj') (hzb j hj')
    rw [hψ, ha, Nat.add_sub_cancel, Matrix.sub_mulVec, dotProduct_sub]
    linarith
  have hjump : ∀ j ∈ (Finset.range k).filter (fun j => 0 < j),
      a j - ψ j = if j ∈ T.ret then a j - ψ j else 0 := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    split_ifs with hr
    · rfl
    · have hw' := hw.2 j hj.2 hj.1
      have hz' := hz.2 j hj.2 hj.1
      simp only [hr, ↓reduceIte] at hw' hz'
      rw [ha, hψ, hw', hz', hT j hr, sub_self]
  have htele := endpoint_tele a ψ hk
  rw [Finset.sum_congr rfl hjump, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_congr rfl hstep, Finset.sum_add_distrib] at htele
  have hgm : T.gridMart k w z = ∑ j ∈ Finset.range k,
      (w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
        ∫ u in T.s j..T.s (j + 1),
          w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)) := rfl
  have hjp : T.jumpPair k w z =
      ∑ j ∈ (Finset.range k).filter (fun j => 0 < j ∧ j ∈ T.ret), (a j - ψ j) :=
    Finset.sum_congr rfl fun j _ => by rw [ha, hψ]
  have hend : T.endVal k w ⬝ᵥ ((T.pre k).Lap *ᵥ T.endVal k z) = ψ k := (hψ k).symm
  rw [hend, hgm, hjp, ← ha 0]
  linarith

/-- (6.4) = (6.15): from (6.14) with `0 ≤ e < 1`,
`(1 − e)𝔉_t(g) ≤ E_t(g) ≤ (1 + e)²/(1 − e) 𝔉_t(g)`. -/
theorem spatial_endpoint (T : Track l) (hT : T.Consistent) (k : ℕ) (hk : 0 < k)
    (hs : ∀ j < k, T.s j < T.s (j + 1)) (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hcmp : T.CompareHyp e k) (g : Site l → ℝ) :
    (1 - e) * T.freeEnergy k g ≤ (T.pre k).energy g ∧
      (T.pre k).energy g ≤ (1 + e) ^ 2 / (1 - e) * T.freeEnergy k g := by
  classical
  have hc : ∀ j < k, ∀ a, 0 < (T.dat j).c a := fun j hj => (hM j hj.le).1.1
  have hMd : ∀ j ≤ k, (T.dat j).IsMarkov := fun j hj => (hM j hj).1
  obtain ⟨z, hz, hzb, hzg⟩ := endpoint_backward T k hk g
  have hAz := endpoint_action_nonneg T hs hMd z
  have hbdd : BddBelow {A | ∃ z, T.Admissible k z ∧ T.endVal k z = g ∧ A = T.action k z} :=
    ⟨0, fun A ⟨w, _, _, hA⟩ => hA ▸ endpoint_action_nonneg T hs hMd w⟩
  have hzS : T.action k z ∈ {A | ∃ z, T.Admissible k z ∧ T.endVal k z = g ∧ A = T.action k z} :=
    ⟨z, hz, hzg, rfl⟩
  have hEg : (T.pre k).energy g = g ⬝ᵥ ((T.pre k).Lap *ᵥ g) := rfl
  -- the product rule at `(z, z)`: `E_t(g) = A_t(z) + 𝔐_t(z, z) + 𝔍_t(z, z)`
  have hpz := spatial_productRule T hT k hk hs hc z z hz hz hzb
  rw [hzg] at hpz
  have hBzz : z 0 (T.s 0) ⬝ᵥ ((T.dat 0).Lap *ᵥ z 0 (T.s 0)) +
      ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
        ∑ a, (T.dat j).c a * deriv (z j) u a * deriv (z j) u a = T.action k z := by
    simp only [Track.action, SpatialData.energy, endpoint_sqNorm_eq]
  have hcz := hcmp k hk le_rfl z z hz hz
  rw [Real.sqrt_mul_self hAz] at hcz
  have hlow : (1 - e) * T.action k z ≤ (T.pre k).energy g := by
    rw [hEg, hpz]
    have := (abs_le.1 hcz).1
    linarith
  have hE0 : 0 ≤ (T.pre k).energy g :=
    le_trans (mul_nonneg (by linarith) hAz) hlow
  refine ⟨(mul_le_mul_of_nonneg_left (csInf_le hbdd hzS) (by linarith)).trans hlow, ?_⟩
  have hX : 0 < (1 + e) ^ 2 / (1 - e) := div_pos (by positivity) (by linarith)
  rw [mul_comm, ← div_le_iff₀ hX]
  refine le_csInf ⟨_, hzS⟩ fun A ⟨w, hw, hwg, hA⟩ => ?_
  rw [hA]
  have hAw := endpoint_action_nonneg T hs hMd w
  have hpw := spatial_productRule T hT k hk hs hc w z hw hz hzb
  rw [hwg, hzg] at hpw
  have hcs := endpoint_cs T hs hMd w z hw.1 hz.1
  have hcw := hcmp k hk le_rfl w z hw hz
  set r := Real.sqrt (T.action k w * T.action k z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = T.action k w * T.action k z := Real.sq_sqrt (mul_nonneg hAw hAz)
  set E := (T.pre k).energy g with hEdef
  have hup : E ≤ (1 + e) * r := by
    rw [hEg, hpw]
    have h1 := (abs_le.1 hcs).2
    have h2 := (abs_le.1 hcw).2
    linarith
  have hsq : E ^ 2 ≤ (1 + e) ^ 2 * (T.action k w * T.action k z) := by
    rw [← hr2, ← mul_pow]
    exact pow_le_pow_left₀ hE0 hup 2
  have hmain : E * (1 - e) ≤ (1 + e) ^ 2 * T.action k w := by
    rcases hE0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      positivity
    · have h3 : (1 - e) * E ^ 2 ≤ (1 + e) ^ 2 * T.action k w * E := by
        calc (1 - e) * E ^ 2 ≤ (1 - e) * ((1 + e) ^ 2 * (T.action k w * T.action k z)) :=
              mul_le_mul_of_nonneg_left hsq (by linarith)
          _ = (1 + e) ^ 2 * T.action k w * ((1 - e) * T.action k z) := by ring
          _ ≤ (1 + e) ^ 2 * T.action k w * E :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
      have h4 : (E * (1 - e)) * E ≤ ((1 + e) ^ 2 * T.action k w) * E := by nlinarith
      exact le_of_mul_le_mul_right h4 h0
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The jump pairing bound of §6.2.6:
`|𝔍_t(w, z)| ≤ C∑_{0 < t_j < t} λ_j √(A_t(w)A_t(z))`, once `η ≤ η₀` and `Λ ≤ Λ₀` (or,
without returns, `η ≤ 1/4`); `C, η₀, Λ₀` depend only on the basic data and `d₀`. -/
theorem spatial_jumpPair_le (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) :
    ∃ C η₀ Λ₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η →
      (η ≤ η₀ ∨ (T.ret = ∅ ∧ η ≤ 1 / 4)) → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k →
      ∀ w z : ℕ → ℝ → Site l → ℝ, T.Admissible k w → T.Admissible k z →
        |T.jumpPair k w z| ≤
          C * (∑ j ∈ T.ret.filter (fun j => 0 < j ∧ j < k), lam j) *
            Real.sqrt (T.action k w * T.action k z) := by
  classical
  obtain ⟨C, η₀, Λ₀, hC, hη₀, hΛ₀, hAB⟩ :=
    spatial_actionBound κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  refine ⟨C, η₀, Λ₀, hC, hη₀, hΛ₀, ?_⟩
  intro l _ T m η Λ lam k hcons hk hs hmesh hB hη0 hηc hmd hΛ0 hΛ hR w z hw hz
  -- the dyadic depth of the window `ℓ_{s_0} ≤ ℓ_{s_k} ≤ L`
  have hℓ0 : 2 ≤ ellAt m (T.s 0) := hB.2.2.1
  have hℓk : ellAt m (T.s k) ≤ l := hB.2.2.2.1
  have hm0 : 0 < m := by
    by_contra h
    replace h := not_lt.1 h
    have : ellAt m (T.s 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    linarith
  have hℓ : ellAt m (T.s 0) ≤ ellAt m (T.s k) := by
    have := endpoint_s_mono T hs k le_rfl
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm0.le
  obtain ⟨n, hn1, hn2⟩ := endpoint_depth l (by linarith) (hℓ.trans hℓk)
  have hw2 := (hAB l T m η Λ lam k n hcons hk hs hmesh hB hη0 hηc hmd hΛ0 hΛ hR hn1 hn2 w
    hw).2.1
  have hz2 := (hAB l T m η Λ lam k n hcons hk hs hmesh hB hη0 hηc hmd hΛ0 hΛ hR hn1 hn2 z
    hz).2.1
  -- one return at a time
  have hterm : ∀ j ∈ (Finset.range k).filter (fun j => 0 < j ∧ j ∈ T.ret),
      |w j (T.s j) ⬝ᵥ ((T.dat j).Lap *ᵥ z j (T.s j)) -
        w (j - 1) (T.s j) ⬝ᵥ ((T.pre j).Lap *ᵥ z (j - 1) (T.s j))| ≤
      lam j * C * Real.sqrt (T.action k w * T.action k z) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjk, hj0, hjr⟩ := hj
    obtain ⟨hcomp, hret⟩ := hR.1 j hjr hj0 hjk.le
    have hMj := hB.1 j hjk.le
    have hlam : 0 ≤ lam j :=
      (Real.sqrt_nonneg _).trans (hret.1 ((T.grid j).cell (0 : Site l)))
    have hwj := hw.2 j hj0 hjk
    have hzj := hz.2 j hj0 hjk
    simp only [hjr, ↓reduceIte] at hwj hzj
    rw [hwj, hzj]
    have hu : T.s j ∈ Set.Icc (T.s j) (T.s (j + 1)) := ⟨le_rfl, (hs j hjk).le⟩
    exact endpoint_pair (T.grid j) (T.pre j) (T.dat j) hMj.2.2.1 hMj.1.2.1
      (fun a => (hMj.1.1 a).le) hlam hC hret.2 _ _ (hw2 j hjk (T.s j) hu (T.grid j) hcomp)
      (hz2 j hjk (T.s j) hu (T.grid j) hcomp)
  have hS : (Finset.range k).filter (fun j => 0 < j ∧ j ∈ T.ret) =
      T.ret.filter (fun j => 0 < j ∧ j < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto
  calc |T.jumpPair k w z|
      ≤ ∑ j ∈ (Finset.range k).filter (fun j => 0 < j ∧ j ∈ T.ret),
          |w j (T.s j) ⬝ᵥ ((T.dat j).Lap *ᵥ z j (T.s j)) -
            w (j - 1) (T.s j) ⬝ᵥ ((T.pre j).Lap *ᵥ z (j - 1) (T.s j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.range k).filter (fun j => 0 < j ∧ j ∈ T.ret),
          lam j * C * Real.sqrt (T.action k w * T.action k z) := Finset.sum_le_sum hterm
    _ = C * (∑ j ∈ T.ret.filter (fun j => 0 < j ∧ j < k), lam j) *
          Real.sqrt (T.action k w * T.action k z) := by
        rw [hS, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring

end EndpointPins

end Anderson2D.Spatial
