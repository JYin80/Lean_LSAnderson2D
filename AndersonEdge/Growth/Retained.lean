module

public import AndersonEdge.Growth.Centered
public import AndersonEdge.Lower.CenteredBudget

/-!
# The chronological addition of the retained ranks

The second half of §38.4 [sub:growth-4] for arbitrary matrices: a rank-`k` change costs the new norm
to the power `k`, the changes are added in chronological order, and the result is the budget
(38.2) [eq:D11] for every retained set of labels with the same scalar.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Growth Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge

variable {N : ℕ}

open scoped Matrix.Norms.L2Operator in
/-- The matrices `Z_0, …, Z_J` of §38.4 [sub:growth-4]: the first satisfies (38.4) [eq:L30], each
change is a retained part of rank at most `r_h` plus an error of size at most `e_h`, the errors have
the total of (38.6) [eq:L32], and `log(2 + ‖Z_{h+1}‖) ≤ ρ_h`. -/
structure RetChain (w : Fin N → ℝ) (g X : ℝ) (J : ℕ) (Z : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (r ρ e : ℕ → ℝ) : Prop where
  /-- The first observation. -/
  start : CenStart w g X (Z 0)
  /-- The change of one interval with the jump before it. -/
  step : ∀ h < J, ∃ K E : Matrix (Fin N) (Fin N) ℂ, Z (h + 1) - Z h = K + E ∧
    (K.rank : ℝ) ≤ r h ∧ errSize E ≤ e h
  /-- The norm after the change. -/
  norm : ∀ h < J, Real.log (2 + ‖Z (h + 1)‖) ≤ ρ h
  /-- (38.6) [eq:L32]. -/
  total : ∑ h ∈ Finset.range J, e h ≤ 1 / 32

/-! ### The chronological addition, before (38.8) [eq:L34] -/

/-- A singular value is nonnegative. -/
private theorem retained_sv_nonneg (M : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) : 0 ≤ sv M i :=
  LinearMap.singularValues_nonneg _ _

/-- A rank-`k` change bounds the new product of `q` singular values by the new norm to the power
`min(k, q)` times the product of `q − k` singular values before the change, before (38.8) [eq:L34].
-/
theorem rank_prod (M K : Matrix (Fin N) (Fin N) ℂ) {k : ℕ} (hK : K.rank ≤ k) (q : ℕ) :
    ∏ i ∈ Finset.range q, sv (M + K) i ≤
      sv (M + K) 0 ^ min k q * ∏ i ∈ Finset.range (q - k), sv M i := by
  have hshift : ∀ i, sv (M + K) (i + k) ≤ sv M i := fun i => by
    have h := sv_add_rank_le (M + K) K i k hK
    rwa [add_sub_cancel_right] at h
  have htop : ∀ m, ∏ i ∈ Finset.range m, sv (M + K) i ≤ sv (M + K) 0 ^ m := fun m => by
    refine (Finset.prod_le_prod₀ (g := fun _ => sv (M + K) 0)
      (fun i _ => retained_sv_nonneg (M + K) i) fun i _ => ?_).trans_eq (by simp)
    exact (Matrix.toEuclideanLin (M + K)).singularValues_antitone (Nat.zero_le i)
  rcases le_total q k with h | h
  · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, Finset.prod_range_zero, mul_one]
    exact htop q
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h, Nat.add_sub_cancel_left, Finset.prod_range_add]
    refine mul_le_mul (htop k)
      (Finset.prod_le_prod₀ (fun i _ => retained_sv_nonneg _ _) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => retained_sv_nonneg _ _)
      (pow_nonneg (retained_sv_nonneg _ _) _)
    rw [Nat.add_comm k i]
    exact hshift i

open scoped Matrix.Norms.L2Operator in
/-- The operator norm is at most the Hilbert–Schmidt norm, for §38.4 [sub:growth-4]. -/
private theorem retained_norm_le_hs (M : Matrix (Fin N) (Fin N) ℂ) : ‖M‖ ≤ √(hsSq M) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  change ‖Matrix.toEuclideanLin M x‖ ≤ _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by unfold hsSq; positivity)]
  refine Real.sqrt_le_sqrt ?_
  unfold hsSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(Matrix.toEuclideanLin M x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

open scoped Matrix.Norms.L2Operator in
/-- The induction of the chronological addition with an accumulated error `E`, starting from (38.7)
[eq:L33]; the error and the errors still to come have total size at most `1/32`. -/
private theorem retained_chain_aux {w : Fin N → ℝ} {g X : ℝ}
    {Z : ℕ → Matrix (Fin N) (Fin N) ℂ} {r ρ e : ℕ → ℝ} (D₀ : Fin N → ℂ) (hD : ∀ j, ‖D₀ j‖ ≤ 4) :
    ∀ (J : ℕ), CenStart w g X (Z 0) →
    (∀ h < J, ∃ K E : Matrix (Fin N) (Fin N) ℂ, Z (h + 1) - Z h = K + E ∧
      (K.rank : ℝ) ≤ r h ∧ errSize E ≤ e h) → (∀ h < J, Real.log (2 + ‖Z (h + 1)‖) ≤ ρ h) →
    (∀ h < J, 0 ≤ e h) → ∀ (E : Matrix (Fin N) (Fin N) ℂ),
    errSize E + ∑ h ∈ Finset.range J, e h ≤ 1 / 32 → ∀ q ≤ N,
      Real.exp (-(g * ∑ j, (D₀ j).re * w j)) *
          ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D₀ * (Z J + E)) i ≤
        2 ^ q * Real.exp (500 * X + ∑ h ∈ Finset.range J, 4 * (r h * ρ h)) := by
  intro J
  induction J with
  | zero =>
    intro h0 _ _ _ E hE q hq
    simpa using centered_prod h0 (by simpa using hE) D₀ hD q hq
  | succ J ih =>
    intro h0 hs hn he E hE q hq
    obtain ⟨K, F, hKF, hK, hF⟩ := hs J (Nat.lt_succ_self J)
    have hFEsum := (errSize_rules F E (Function.Embedding.refl _)).2.1
    have hFe0 := (errSize_rules F F (Function.Embedding.refl _)).1
    rw [Finset.sum_range_succ] at hE
    have hsum0 : 0 ≤ ∑ h ∈ Finset.range J, e h :=
      Finset.sum_nonneg fun h hh => he h (by have := Finset.mem_range.1 hh; omega)
    have hE1 : ‖E‖ ≤ 1 := by
      have h1 := retained_norm_le_hs E
      have h2 : 0 ≤ diagSum E := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h3 : errSize E ≤ 1 / 32 := by linarith
      unfold errSize at h3
      linarith
    have hnew : errSize (F + E) + ∑ h ∈ Finset.range J, e h ≤ 1 / 32 := by linarith
    have key := fun q' hq' => ih h0 (fun h hh => hs h (by omega)) (fun h hh => hn h (by omega))
      (fun h hh => he h (by omega)) (F + E) hnew q' hq'
    have hdecomp : 1 + diagonal D₀ * (Z (J + 1) + E) =
        (1 + diagonal D₀ * (Z J + (F + E))) + diagonal D₀ * K := by
      have h1 : Z (J + 1) = Z J + (K + F) := by rw [← hKF]; abel
      rw [h1]
      noncomm_ring
    have hrk : (diagonal D₀ * K).rank ≤ K.rank := Matrix.rank_mul_le_right _ _
    have hr := rank_prod (1 + diagonal D₀ * (Z J + (F + E))) (diagonal D₀ * K) hrk (N - q)
    rw [← hdecomp] at hr
    have hρ := hn J (Nat.lt_succ_self J)
    have hρ0 : 0 ≤ ρ J :=
      (Real.log_nonneg (by linarith [norm_nonneg (Z (J + 1))])).trans hρ
    have hz0 : (0 : ℝ) < 2 + ‖Z (J + 1)‖ := by positivity
    have hz : 2 + ‖Z (J + 1)‖ ≤ Real.exp (ρ J) := by rwa [← Real.log_le_iff_le_exp hz0]
    have h2 : (2 : ℝ) ≤ Real.exp (ρ J) := by linarith [norm_nonneg (Z (J + 1))]
    have hsv : sv (1 + diagonal D₀ * (Z (J + 1) + E)) 0 ≤ Real.exp (3 * ρ J) := by
      rw [sv_zero_eq_norm]
      have hd : ‖(diagonal D₀ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 4 := by
        rw [Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 hD
      have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (by simp)
      calc _ ≤ 1 + 4 * (‖Z (J + 1)‖ + 1) := by
            refine (norm_add_le _ _).trans (add_le_add h1 ((norm_mul_le _ _).trans ?_))
            exact mul_le_mul hd ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
              (by norm_num)
        _ ≤ 4 * (2 + ‖Z (J + 1)‖) := by linarith [norm_nonneg (Z (J + 1))]
        _ ≤ Real.exp (ρ J) * Real.exp (ρ J) * Real.exp (ρ J) := by
            have h4 : (4 : ℝ) ≤ Real.exp (ρ J) * Real.exp (ρ J) := by nlinarith
            exact mul_le_mul h4 hz hz0.le (by positivity)
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    set k := K.rank with hk
    set S := Real.exp (-(g * ∑ j, (D₀ j).re * w j))
    have hS : 0 < S := Real.exp_pos _
    have hsv1 : (1 : ℝ) ≤ Real.exp (3 * ρ J) := Real.one_le_exp (by linarith)
    have hpow : sv (1 + diagonal D₀ * (Z (J + 1) + E)) 0 ^ min k (N - q) ≤
        Real.exp (3 * ρ J) ^ k :=
      (pow_le_pow_left₀ (retained_sv_nonneg _ _) hsv _).trans
        (pow_le_pow_right₀ hsv1 (min_le_left _ _))
    have hmin : N - q - k = N - min (q + k) N := by omega
    have hk2 := key (min (q + k) N) (min_le_right _ _)
    rw [← hmin] at hk2
    have h2pow : (2 : ℝ) ^ min (q + k) N ≤ 2 ^ q * Real.exp (ρ J) ^ k := by
      calc (2 : ℝ) ^ min (q + k) N ≤ 2 ^ (q + k) :=
            pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
        _ = 2 ^ q * 2 ^ k := pow_add _ _ _
        _ ≤ _ := by gcongr
    have hPnn : 0 ≤ ∏ i ∈ Finset.range (N - q - k), sv (1 + diagonal D₀ * (Z J + (F + E))) i :=
      Finset.prod_nonneg fun i _ => retained_sv_nonneg _ _
    have hkr : (k : ℝ) * ρ J ≤ r J * ρ J := mul_le_mul_of_nonneg_right hK hρ0
    calc S * ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D₀ * (Z (J + 1) + E)) i
        ≤ S * (Real.exp (3 * ρ J) ^ k *
            ∏ i ∈ Finset.range (N - q - k), sv (1 + diagonal D₀ * (Z J + (F + E))) i) := by
          refine mul_le_mul_of_nonneg_left (hr.trans ?_) hS.le
          exact mul_le_mul_of_nonneg_right hpow hPnn
      _ = Real.exp (3 * ρ J) ^ k * (S *
            ∏ i ∈ Finset.range (N - q - k), sv (1 + diagonal D₀ * (Z J + (F + E))) i) := by ring
      _ ≤ Real.exp (3 * ρ J) ^ k * (2 ^ min (q + k) N *
            Real.exp (500 * X + ∑ h ∈ Finset.range J, 4 * (r h * ρ h))) := by gcongr
      _ ≤ Real.exp (3 * ρ J) ^ k * (2 ^ q * Real.exp (ρ J) ^ k *
            Real.exp (500 * X + ∑ h ∈ Finset.range J, 4 * (r h * ρ h))) := by gcongr
      _ = 2 ^ q * Real.exp (500 * X + (∑ h ∈ Finset.range J, 4 * (r h * ρ h)) +
            4 * (k * ρ J)) := by
          rw [Real.exp_add _ (4 * (k * ρ J)), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
            show 4 * ((k : ℝ) * ρ J) = k * (3 * ρ J) + k * ρ J by ring,
            Real.exp_add ((k : ℝ) * (3 * ρ J))]
          ring
      _ ≤ _ := by
          rw [Finset.sum_range_succ]; gcongr 2 ^ q * Real.exp ?_; linarith

open scoped Matrix.Norms.L2Operator in
/-- The cost `r_hρ_h` of one change in (38.8) [eq:L34] is nonnegative. -/
private theorem retained_cost_nonneg {w : Fin N → ℝ} {g X : ℝ} {J : ℕ}
    {Z : ℕ → Matrix (Fin N) (Fin N) ℂ} {r ρ e : ℕ → ℝ} (h : RetChain w g X J Z r ρ e) :
    0 ≤ ∑ i ∈ Finset.range J, r i * ρ i := by
  refine Finset.sum_nonneg fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨K, E, -, hK, -⟩ := h.step i hi
  refine mul_nonneg ((Nat.cast_nonneg _).trans hK) ((Real.log_nonneg ?_).trans (h.norm i hi))
  linarith [norm_nonneg (Z (i + 1))]

/-- The chronological addition, (38.8) [eq:L34] before the schedule is inserted: for every order
`q ≤ n` the logarithm is at most `q log 2 + 1000(X + ∑_h r_hρ_h)`. -/
theorem chain_prod {w : Fin N → ℝ} {g X : ℝ} {J : ℕ} {Z : ℕ → Matrix (Fin N) (Fin N) ℂ}
    {r ρ e : ℕ → ℝ} (h : RetChain w g X J Z r ρ e) (D₀ : Fin N → ℂ) (hD : ∀ j, ‖D₀ j‖ ≤ 4) (q : ℕ)
    (hq : q ≤ N) :
    Real.exp (-(g * ∑ j, (D₀ j).re * w j)) *
        ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D₀ * Z J) i ≤
      2 ^ q * Real.exp (1000 * (X + ∑ h ∈ Finset.range J, r h * ρ h)) := by
  have he : ∀ i < J, 0 ≤ e i := fun i hi => by
    obtain ⟨K, E, -, -, hE⟩ := h.step i hi
    exact ((errSize_rules E E (Function.Embedding.refl _)).1).trans hE
  have h0 : errSize (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [errSize, hsSq, diagSum]
  have := retained_chain_aux D₀ hD J h.start h.step h.norm he 0 (by rw [h0]; linarith [h.total])
    q hq
  rw [add_zero] at this
  refine this.trans ?_
  have hX := h.start.one_le
  have hnn := retained_cost_nonneg h
  rw [← Finset.mul_sum]
  gcongr 2 ^ q * Real.exp ?_
  linarith

/-! ### Restriction to a set of labels, after (38.6) [eq:L32] -/

/-- A sum of nonnegative terms decreases under restriction to a set of labels. -/
private theorem retained_sum_le {N' : ℕ} (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (f : Fin N' ↪ Fin N) : ∑ x, a (f x) ≤ ∑ i, a i := by
  rw [← Finset.sum_map Finset.univ f a]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ha i

open scoped Matrix.Norms.L2Operator in
/-- The matrix that selects a set of labels has operator norm at most one. -/
private theorem retained_select_norm {N' : ℕ} (f : Fin N' ↪ Fin N) :
    ‖(1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id‖ ≤ 1 := by
  set P := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id with hP
  have hPP : P * Pᴴ = 1 := by
    rw [hP, conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one _ f.injective]
  have h1 : ‖(1 : Matrix (Fin N') (Fin N') ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h := l2_opNorm_conjTranspose_mul_self Pᴴ
  rw [conjTranspose_conjTranspose, hPP, l2_opNorm_conjTranspose] at h
  nlinarith [norm_nonneg P]

/-- A principal submatrix is a compression by the matrix that selects the labels. -/
private theorem retained_compress {N' : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (f : Fin N' ↪ Fin N) :
    M.submatrix f f = (1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id * M *
      ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id)ᴴ := by
  rw [conjTranspose_submatrix, conjTranspose_one]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id * M = M.submatrix f id := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h2 : M.submatrix f id * (1 : Matrix (Fin N) (Fin N) ℂ).submatrix id f =
      M.submatrix f f := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  rw [h1, h2]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm, hence `log(2 + ‖·‖)`, and `Φ` decrease under restriction to a set of labels.
-/
private theorem retained_submatrix_le {N' : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin N' ↪ Fin N) :
    Real.log (2 + ‖M.submatrix f f‖) ≤ Real.log (2 + ‖M‖) ∧
      smoothTrace (M.submatrix f f) ≤ smoothTrace M := by
  have hP := retained_select_norm f
  set P := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id with hPdef
  have hPh : ‖Pᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have e : M.submatrix f f = P * M * Pᴴ := retained_compress M f
  rw [e]
  refine ⟨Real.log_le_log (by positivity) (add_le_add le_rfl ?_),
    (smoothTrace_bounds M M P Pᴴ hP hPh).2⟩
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hPh).trans ?_)
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)

/-- The chain restricts to every retained set of labels with the same scalar, ranks, norms and
errors, after (38.6) [eq:L32]. -/
theorem chain_restrict {w : Fin N → ℝ} {g X : ℝ} {J : ℕ} {Z : ℕ → Matrix (Fin N) (Fin N) ℂ}
    {r ρ e : ℕ → ℝ} (h : RetChain w g X J Z r ρ e) {N' : ℕ} (f : Fin N' ↪ Fin N) :
    RetChain (w ∘ f) g X J (fun i => (Z i).submatrix f f) r ρ e := by
  have hcen : (Z 0).submatrix f f - (rdiag fun j => g * (w ∘ f) j) =
      (Z 0 - rdiag fun j => g * w j).submatrix f f := by
    ext a b
    simp [rdiag, Matrix.diagonal_apply, f.injective.eq_iff]
  have hstart : CenStart (w ∘ f) g X ((Z 0).submatrix f f) := by
    refine ⟨h.start.one_le, fun j => h.start.nonneg _, ?_, ?_, fun j => h.start.scalar _, ?_⟩
    · rw [hcen]
      exact (retained_submatrix_le _ f).2.trans h.start.trace
    · rw [hcen]
      exact (retained_sum_le (fun i => ‖(Z 0 - rdiag fun j => g * w j) i i‖)
        (fun _ => norm_nonneg _) f).trans h.start.diag
    · exact (mul_le_mul_of_nonneg_left
        (retained_sum_le (fun i => w i ^ 2) (fun _ => sq_nonneg _) f)
        (sq_nonneg g)).trans h.start.scalar_sq
  refine ⟨hstart, fun i hi => ?_, fun i hi => ?_, h.total⟩
  · obtain ⟨K, E, hKE, hK, hE⟩ := h.step i hi
    refine ⟨K.submatrix f f, E.submatrix f f, ?_, ?_, (errSize_rules E E f).2.2.trans hE⟩
    · ext a b
      have := congrFun (congrFun hKE (f a)) (f b)
      simpa using this
    · exact (Nat.cast_le.2 (Matrix.rank_submatrix_le K f f)).trans hK
  · exact (retained_submatrix_le _ f).1.trans (h.norm i hi)

/-! ### The budget (38.2) [eq:D11] -/

/-- (38.2) [eq:D11] from the chain: the budget of §40 at every order `k ≤ u`, for every retained
set of labels at once and with the same scalar. -/
theorem chain_budget {w : Fin N → ℝ} {g X u H : ℝ} {J : ℕ} {Z : ℕ → Matrix (Fin N) (Fin N) ℂ}
    {r ρ e : ℕ → ℝ} (h : RetChain w g X J Z r ρ e) {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : Z J = weightA w C)
    (hH : u + 1000 * (X + ∑ h ∈ Finset.range J, r h * ρ h) ≤ H) {N' : ℕ} (f : Fin N' ↪ Fin N)
    {k : ℕ} (hk : k ≤ N') (hu : (k : ℝ) ≤ u) :
    Lower.CenteredBudget k (C.submatrix f f) (w ∘ f) g H := by
  intro D₀ hD j hj
  have h1 := chain_prod (chain_restrict h f) D₀ hD j (hj.trans hk)
  have h2 : (Z J).submatrix f f = weightA (w ∘ f) (C.submatrix f f) := by
    rw [hC]
    ext a b
    simp [weightA, rdiag, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [h2] at h1
  refine h1.trans ?_
  have h3 : (2 : ℝ) ^ j ≤ Real.exp u := by
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ j ≤ Real.exp 1 ^ j := by gcongr
      _ = Real.exp j := by rw [← Real.exp_natCast_mul]; simp
      _ ≤ _ := Real.exp_le_exp.2 ((Nat.cast_le.2 hj).trans hu)
  calc _ ≤ Real.exp u * Real.exp (1000 * (X + ∑ h ∈ Finset.range J, r h * ρ h)) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 hH

end AndersonEdge
