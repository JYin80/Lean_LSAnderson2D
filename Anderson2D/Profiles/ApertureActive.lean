module

public import Anderson2D.Profiles.ApertureCompare

/-!
# The active aperture estimate, (43.2)

On the grid prefix, the energy of the rows whose local aperture exceeds `K_ap √(KH)` is bounded
by the excess (43.1), an exponentially small term, the initial gap and small errors, (43.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Measurability on the clock grid -/

section AaClock

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem aa_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem aa_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (aa_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem aa_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    aa_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem aa_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

/-- The shifts of the rung copies at node `j` are measurable for the past of node `j`. -/
private theorem aa_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => aa_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (aa_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (aa_coin_meas hij a (measurableSet_singleton true)).inter
    (aa_mem_rung_meas hij.le a).compl

/-- A state function of the sample and the shifts, measurable for every closed set, is
measurable on the grid sample space at every node. -/
private theorem aa_node_meas (e : Experiment)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (aa_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      (fun ω : e.GridΩ n => ω.2) ⁻¹'
        ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (aa_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end AaClock

/-! ### Rows -/

section AaRows

/-- The weights `W_ik = |(S − 1)_ik|²` are nonnegative. -/
private theorem aa_W_nonneg {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- A symmetric matrix has symmetric weights `W_ik = W_ki`. -/
private theorem aa_W_symm {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    rw [Matrix.transpose_apply] at this
    exact this
  unfold scatW
  rw [Matrix.sub_apply, Matrix.sub_apply, h, Matrix.one_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [ite_eq_right hik, ite_eq_right (Ne.symm hik)]

/-- The weights of a family of matrices with measurable entries are measurable. -/
private theorem aa_W_meas {N : ℕ} {X : Type*} [MeasurableSpace X]
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (i k : Site N) : Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- `d_i ≥ 0` for nonnegative weights. -/
private theorem aa_rowEn_nonneg {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ} (hW : ∀ j k, 0 ≤ W j k)
    (i : Site N) : 0 ≤ rowEn W (siteVec N) i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

/-- The total energy `d = Σ_r d_r` of a state as a sum of row energies. -/
private theorem aa_trans_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ r, rowEn (scatW S) (siteVec N) r := by
  rw [show transEnergy S = ∑ r, siteEnergy S r from rfl]
  exact Finset.sum_congr rfl fun r _ => siteEnergy_eq_rowEn S r

/-- The total energy is nonnegative. -/
private theorem aa_trans_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    0 ≤ transEnergy S := by
  rw [aa_trans_eq]
  exact Finset.sum_nonneg fun r _ => aa_rowEn_nonneg (aa_W_nonneg S) r

/-- `0 ≤ q_j(R)` for nonnegative weights. -/
private theorem aa_rowQR_nonneg {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (R : ℝ) (j : Site N) : 0 ≤ rowQR W R j := by
  have hα0 : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (hW j k) hα0) (le_min zero_le_one (by positivity))

/-- `R² α_j q_j(R)² ≤ d_j`: every row's aperture energy is at most its row energy. -/
private theorem aa_row_le {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {R : ℝ} (hR : 0 < R) (j : Site N) :
    R ^ 2 * wAlpha W j * rowQR W R j ^ 2 ≤ rowEn W (siteVec N) j := by
  have hα0 : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  have hd0 := aa_rowEn_nonneg hW j
  have hR2 : 0 < R ^ 2 := by positivity
  rcases hα0.eq_or_lt with hα | hα
  · rw [← hα, mul_zero, zero_mul]
    exact hd0
  · have hq0 := aa_rowQR_nonneg hW R j
    have hq1 : rowQR W R j ≤ 1 := by
      unfold rowQR wP
      calc ∑ k, W j k / wAlpha W j * min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2)
          ≤ ∑ k, W j k / wAlpha W j :=
            Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (div_nonneg (hW j k) hα.le)
              (min_le_left _ _)
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hα.ne'
    have hαq : wAlpha W j * rowQR W R j ≤ rowEn W (siteVec N) j / R ^ 2 := by
      unfold rowQR wP
      rw [Finset.mul_sum]
      calc ∑ k, wAlpha W j * (W j k / wAlpha W j *
            min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2))
          = ∑ k, W j k * min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2) :=
            Finset.sum_congr rfl fun k _ => by field_simp
        _ ≤ ∑ k, W j k * (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hW j k)
        _ = rowEn W (siteVec N) j / R ^ 2 := by
            rw [rowEn, Finset.sum_div]
            exact Finset.sum_congr rfl fun k _ => by ring
    have h1 : R ^ 2 * (wAlpha W j * rowQR W R j) ≤ rowEn W (siteVec N) j := by
      rw [le_div_iff₀ hR2] at hαq
      linarith
    calc R ^ 2 * wAlpha W j * rowQR W R j ^ 2
        = R ^ 2 * (wAlpha W j * rowQR W R j) * rowQR W R j := by ring
      _ ≤ R ^ 2 * (wAlpha W j * rowQR W R j) * 1 :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ ≤ rowEn W (siteVec N) j := by linarith

/-- The aperture integrand of (43.2) [eq:FC2] at one state, with a `0/1` cutoff `c_r`, is at
most the total energy, and splits into the retained rows `θR² ≤ e_r` and `θ d`. -/
private theorem aa_split {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {R : ℝ}
    (hR : 0 < R) {θ : ℝ} (hθ : 0 ≤ θ) (c : Site N → ℝ) (hc0 : ∀ r, 0 ≤ c r) (hc1 : ∀ r, c r ≤ 1) :
    (∑ r, R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 * c r) ≤ transEnergy S ∧
    (∑ r, R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 * c r) ≤
      (∑ r ∈ Finset.univ.filter (fun r => θ * R ^ 2 ≤
          rowEn (scatW S) (siteVec N) r / scatAlpha S r),
        R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 * c r) + θ * transEnergy S := by
  have hW := aa_W_nonneg S
  have ht : ∀ r, R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 * c r ≤
      R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 := fun r => by
    have h0 : 0 ≤ R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hW r k)) (sq_nonneg _)
    exact mul_le_of_le_one_right h0 (hc1 r)
  have ht0 : ∀ r, 0 ≤ R ^ 2 * scatAlpha S r * rowQR (scatW S) R r ^ 2 * c r := fun r =>
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hW r k))
      (sq_nonneg _)) (hc0 r)
  refine ⟨?_, ?_⟩
  · rw [aa_trans_eq]
    exact Finset.sum_le_sum fun r _ => (ht r).trans (aa_row_le hW hR r)
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => θ * R ^ 2 ≤
      rowEn (scatW S) (siteVec N) r / scatAlpha S r)]
    refine add_le_add le_rfl ?_
    rw [aa_trans_eq, Finset.mul_sum]
    calc _ ≤ ∑ r ∈ Finset.univ.filter (fun r => ¬θ * R ^ 2 ≤
          rowEn (scatW S) (siteVec N) r / scatAlpha S r), θ * rowEn (scatW S) (siteVec N) r :=
          Finset.sum_le_sum fun r hr => by
            have hlow : rowEn (scatW S) (siteVec N) r / wAlpha (scatW S) r < θ * R ^ 2 :=
              lt_of_not_ge (Finset.mem_filter.1 hr).2
            exact (ht r).trans (low_row_crowd (scatW S) hW hR r hlow)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun r _ _ => mul_nonneg hθ (aa_rowEn_nonneg hW r)

end AaRows

/-! ### The centres within `R_n` of a row -/

section AaCentre

/-- `x ↦ X_x` is continuous. -/
private theorem aa_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- `(cos a − cos b)² + (sin a − sin b)² = (cos (a − b) − 1)² + sin² (a − b)`. -/
private theorem aa_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- One coordinate pair of the chord: `(N/π)² ((cos d − 1)² + sin² d) ≤ 4t²` at
`d = 2πt/N`. -/
private theorem aa_chord_one (N : ℕ) [NeZero N] (t : ℝ) :
    ((N : ℝ) / Real.pi) ^ 2 * ((Real.cos (2 * Real.pi * t / N) - 1) ^ 2 +
      Real.sin (2 * Real.pi * t / N) ^ 2) ≤ 4 * t ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set d := 2 * Real.pi * t / N with hd
  have h1 : (Real.cos d - 1) ^ 2 + Real.sin d ^ 2 = 2 - 2 * Real.cos d := by
    nlinarith [Real.sin_sq_add_cos_sq d]
  have h2 : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
  have h3 : ((N : ℝ) / Real.pi) ^ 2 * d ^ 2 = 4 * t ^ 2 := by
    rw [hd]
    field_simp
    ring
  rw [h1]
  calc ((N : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos d) ≤ ((N : ℝ) / Real.pi) ^ 2 * d ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 4 * t ^ 2 := h3

/-- The chord distance is at most twice the displacement:
`‖X_x − X_y‖² ≤ 4((x₁ − y₁)² + (x₂ − y₂)²)`. -/
private theorem aa_chord_le (N : ℕ) [NeZero N] (x y : ℝ × ℝ) :
    ‖chordVec N x - chordVec N y‖ ^ 2 ≤ 4 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have e1 := aa_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := aa_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  have s1 : 2 * Real.pi * x.1 / N - 2 * Real.pi * y.1 / N = 2 * Real.pi * (x.1 - y.1) / N := by
    ring
  have s2 : 2 * Real.pi * x.2 / N - 2 * Real.pi * y.2 / N = 2 * Real.pi * (x.2 - y.2) / N := by
    ring
  rw [s1] at e1
  rw [s2] at e2
  have k1 := aa_chord_one N (x.1 - y.1)
  have k2 := aa_chord_one N (x.2 - y.2)
  rw [← e1] at k1
  rw [← e2] at k2
  nlinarith [k1, k2]

/-- An interval of length `R/4` inside `[0, N)` within `R/4` of a point `c ∈ [0, N)`, for
`R ≤ N`. -/
private theorem aa_interval {N R c : ℝ} (hR : 0 < R) (hRN : R ≤ N) (hc0 : 0 ≤ c) (hcN : c < N) :
    ∃ b, 0 ≤ b ∧ b + R / 4 ≤ N ∧ ∀ t ∈ Set.Ico b (b + R / 4), |t - c| ≤ R / 4 := by
  by_cases h : c + R / 4 ≤ N
  · refine ⟨c, hc0, h, fun t ht => ?_⟩
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine ⟨c - R / 4, by linarith, by linarith, fun t ht => ?_⟩
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The centres within `R` of a row have measure at least `R²/16` for `R ≤ N`:
`R² a ≤ 16 ∫_{[0,N)²} a 1{‖X_x − X_r‖ ≤ R} dx` for `a ≥ 0`. -/
private theorem aa_centre (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (r : Site N)
    {a : ℝ} (ha : 0 ≤ a) :
    R ^ 2 * a ≤ 16 * ∫ x in torusBox N, (if ‖chordVec N x - siteVec N r‖ ≤ R then a else 0) := by
  have hr1 : ((r.1.val : ℕ) : ℝ) < N := by exact_mod_cast ZMod.val_lt r.1
  have hr2 : ((r.2.val : ℕ) : ℝ) < N := by exact_mod_cast ZMod.val_lt r.2
  obtain ⟨b₁, hb₁0, hb₁N, hb₁⟩ := aa_interval hR hRN (Nat.cast_nonneg _) hr1
  obtain ⟨b₂, hb₂0, hb₂N, hb₂⟩ := aa_interval hR hRN (Nat.cast_nonneg _) hr2
  set I := Set.Ico b₁ (b₁ + R / 4) ×ˢ Set.Ico b₂ (b₂ + R / 4) with hI
  have hIsub : I ⊆ torusBox N := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, ⟨by linarith [hx2.1], by linarith [hx2.2]⟩⟩
  have hIin : ∀ x ∈ I, ‖chordVec N x - siteVec N r‖ ≤ R := by
    rintro x ⟨hx1, hx2⟩
    have h1 := hb₁ x.1 hx1
    have h2 := hb₂ x.2 hx2
    have hc := aa_chord_le N x (siteEmb r)
    have e1 : (x.1 - (siteEmb r).1) ^ 2 ≤ (R / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 : (x.2 - (siteEmb r).2) ^ 2 ≤ (R / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hsq : ‖chordVec N x - siteVec N r‖ ^ 2 ≤ R ^ 2 := by
      unfold siteVec
      nlinarith
    nlinarith [norm_nonneg (chordVec N x - siteVec N r)]
  have hmeas : Measurable fun x : ℝ × ℝ =>
      if ‖chordVec N x - siteVec N r‖ ≤ R then a else 0 :=
    Measurable.ite (measurableSet_le ((aa_chordVec_cont N).sub continuous_const).norm.measurable
      measurable_const) measurable_const measurable_const
  have hint : IntegrableOn (fun x : ℝ × ℝ =>
      if ‖chordVec N x - siteVec N r‖ ≤ R then a else 0) (torusBox N) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable a (Eventually.of_forall fun x => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg ha]
    · simpa using ha
  have hmono := setIntegral_mono_set (s := I) hint
    (Eventually.of_forall fun x => by dsimp only; split_ifs <;> simp [ha])
    (Eventually.of_forall hIsub)
  have hIm : MeasurableSet I := measurableSet_Ico.prod measurableSet_Ico
  rw [setIntegral_congr_fun hIm (g := fun _ => a) fun x hx => by simp only [hIin x hx, ↓reduceIte],
    setIntegral_const] at hmono
  have hvol : volume.real I = R / 4 * (R / 4) := by
    rw [measureReal_def, hI, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol, smul_eq_mul] at hmono
  nlinarith

end AaCentre

/-! ### The crowded rows at one centre, §43.1.5 [step:FC5] -/

section AaCrowd

/-- The case split of §43.1.5 [step:FC5]: if a crowded row forces `2C C_LA t < 𝒩 ≤ C_LA B` and
`B + J ≤ C(H + X + Y)` with `H ≤ t`, then `J ≤ C((2/c_X) e^{−c_X t/2} e^{c_X X} + Y)`. -/
private theorem aa_arith {CP CLA t cX X Y H B J L : ℝ} (hCP : 0 < CP) (hCLA : 0 < CLA)
    (hcX : 0 < cX) (ht : 0 ≤ t) (hH : H ≤ t) (hL : 2 * CP * CLA * t < L)
    (hLB : L ≤ CLA * B) (hBJ : B + J ≤ CP * (H + X + Y)) :
    J ≤ CP * (2 / cX * Real.exp (-(cX * t / 2)) * Real.exp (cX * X) + Y) := by
  have hB : 2 * CP * t < B := by
    have h1 : CLA * (2 * CP * t) < CLA * B := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hCLA.le
  have hJ : J ≤ CP * (X + Y - t) := by nlinarith
  have ha0 : 0 ≤ 2 / cX * Real.exp (-(cX * t / 2)) * Real.exp (cX * X) := by positivity
  rcases lt_or_ge X t with hXt | hXt
  · have : CP * (X + Y - t) ≤ CP * Y := mul_le_mul_of_nonneg_left (by linarith) hCP.le
    nlinarith
  · have h1 : cX * X / 2 + 1 ≤ Real.exp (cX * X / 2) := Real.add_one_le_exp _
    have h2 : X ≤ 2 / cX * Real.exp (cX * X / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcX]
      linarith
    have h3 : Real.exp (cX * X / 2) ≤ Real.exp (-(cX * t / 2)) * Real.exp (cX * X) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h4 : X ≤ 2 / cX * Real.exp (-(cX * t / 2)) * Real.exp (cX * X) := by
      calc X ≤ 2 / cX * Real.exp (cX * X / 2) := h2
        _ ≤ 2 / cX * (Real.exp (-(cX * t / 2)) * Real.exp (cX * X)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have : CP * (X + Y - t) ≤ CP * (2 / cX * Real.exp (-(cX * t / 2)) * Real.exp (cX * X) + Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hCP.le
    linarith

/-- At one centre `x`, the crowded rows within `R_n = 2^n` of `x` integrated over the prefix:
with (43.9) [eq:FC9] `c F_i ≥ Σ_{r ∈ sel_i, r_xr ≤ R_n} α_r q_r(R_n)²` and `Σ_{i<j} h_i F_i ≤ Φ`
whenever some node `i < j` has a crowded row within `R_n`, the prefix sum of
`α_r q_r(R_n)² 1{𝒩_r > κ}` over the rows of `sel_i` within `R_n` is at most `Φ / c`. -/
private theorem aa_crowd {N : ℕ} [NeZero N] (W : ℕ → Site N → Site N → ℝ)
    (hW : ∀ i a b, 0 ≤ W i a b) (sel : ℕ → Finset (Site N)) (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i)
    (j n : ℕ) (x : ℝ × ℝ) (κ A δ : ℝ) (F : ℕ → ℝ) {cl Φ : ℝ} (hcl : 0 < cl) (hΦ0 : 0 ≤ Φ)
    (hF : ∀ i, cl * ∑ r ∈ (sel i).filter (fun r => ‖chordVec N x - siteVec N r‖ ≤ 1 * 2 ^ n),
      wAlpha (W i) r * rowQR (W i) (2 ^ n) r ^ 2 ≤ F i)
    (hcrowd : (∃ i < j, ∃ r, ‖chordVec N x - siteVec N r‖ ≤ 2 ^ n ∧
      κ < localAp (W i) (2 ^ n) A δ r) → ∑ i ∈ Finset.range j, h i * F i ≤ Φ) :
    ∑ i ∈ Finset.range j, h i * ∑ r ∈ sel i,
      (if ‖chordVec N x - siteVec N r‖ ≤ 2 ^ n then
        wAlpha (W i) r * rowQR (W i) (2 ^ n) r ^ 2 *
          (if κ < localAp (W i) (2 ^ n) A δ r then 1 else 0) else 0) ≤ cl⁻¹ * Φ := by
  have hα : ∀ i r, 0 ≤ wAlpha (W i) r * rowQR (W i) (2 ^ n) r ^ 2 := fun i r =>
    mul_nonneg (Finset.sum_nonneg fun k _ => hW i r k) (sq_nonneg _)
  by_cases hex : ∃ i < j, ∃ r, ‖chordVec N x - siteVec N r‖ ≤ 2 ^ n ∧
      κ < localAp (W i) (2 ^ n) A δ r
  · have hsum := hcrowd hex
    calc _ ≤ ∑ i ∈ Finset.range j, h i * (cl⁻¹ * F i) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hh i)
          rw [le_inv_mul_iff₀ hcl]
          refine le_trans ?_ (hF i)
          refine mul_le_mul_of_nonneg_left ?_ hcl.le
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun r _ => ?_
          simp only [one_mul]
          split_ifs <;> simp [hα i r]
      _ = cl⁻¹ * ∑ i ∈ Finset.range j, h i * F i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ cl⁻¹ * Φ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcl.le)
  · have hzero : ∀ i ∈ Finset.range j, h i * ∑ r ∈ sel i,
        (if ‖chordVec N x - siteVec N r‖ ≤ 2 ^ n then
          wAlpha (W i) r * rowQR (W i) (2 ^ n) r ^ 2 *
            (if κ < localAp (W i) (2 ^ n) A δ r then 1 else 0) else 0) = 0 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [Finset.sum_eq_zero fun r _ => ?_, mul_zero]
      split_ifs with h1 h2
      · exact (hex ⟨i, hi', r, h1, h2⟩).elim
      · ring
      · rfl
    rw [Finset.sum_eq_zero hzero]
    exact mul_nonneg (inv_nonneg.2 hcl.le) hΦ0

end AaCrowd

/-! ### The grid law -/

section AaGrid

variable {ng : ℕ}

/-- The node times are nondecreasing. -/
private theorem aa_time_mono (gr : GridNodes ng) : Monotone (clockTime gr) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ ng
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact gr.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ ng
    · rw [dite_eq_left hj]; exact gr.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps of a grid are nonnegative. -/
private theorem aa_step_nonneg (gr : GridNodes ng) (k : ℕ) : 0 ≤ clockStep gr k :=
  sub_nonneg.2 (aa_time_mono gr (Nat.le_succ k))

/-- The clock weights are nonnegative at nonnegative times. -/
private theorem aa_clockWeight_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

/-- The real-time mean of a nonnegative state function is nonnegative at times `s ≥ 0`. -/
private theorem aa_mean_nonneg (e : Experiment) {G : e.Sample → Finset (Fin e.m) →
    (Fin e.m → ℝ) → ℝ}
    (hG : ∀ w A y, 0 ≤ G w A y) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.mean G s := by
  unfold Experiment.mean clockMix
  exact integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (aa_clockWeight_nonneg e.m hs A) (integral_nonneg fun y => hG w A y)

/-- The grid law is finite when the sample law has mass at most one. -/
private theorem aa_gridLaw_finite (e : Experiment) (hlaw : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) (gr : GridNodes ng) :
    IsFiniteMeasure (e.gridLaw hν gr) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hlaw ENNReal.one_lt_top⟩
  unfold Experiment.gridLaw
  infer_instance

/-- A.e. sample has nonnegative strengths. -/
private theorem aa_law_good (e : Experiment) : ∀ᵐ w ∂e.law, ∀ z, 0 ≤ w.2 z :=
  e.law_marks.mono fun w hw z => by
    rcases hw z with h0 | h1
    · rw [h0]
    · rw [h1]; exact (Real.exp_pos _).le

/-- A.e. grid sample has nonnegative strengths. -/
private theorem aa_good_ae (e : Experiment) (hν : IsProbabilityMeasure e.shift)
    (gr : GridNodes ng) : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ z, 0 ≤ ω.1.2 z :=
  Measure.quasiMeasurePreserving_fst.ae (aa_law_good e)

/-- The total energy is a measurable function of the sample and the shifts. -/
private theorem aa_trans_meas (e : Experiment) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp_rw [aa_trans_eq]
  refine Finset.measurable_sum _ fun r _ => ?_
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ =>
    (aa_W_meas (S := fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2)
      (fun i k => e.state_measurable A i k) r k).mul measurable_const

/-- The total energy at a sample with nonnegative strengths is in `[0, N²·8N²/π²]`. -/
private theorem aa_trans_bound (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) :
    ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
  (aa_law_good e).mono fun w hw A y => by
    rw [abs_of_nonneg (aa_trans_nonneg _)]
    exact transEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1

/-- Under (41.9) [eq:SB2] with `ε < 0` the mean energy vanishes on `[0, T]`. -/
private theorem aa_energy_zero {e : Experiment} {κc q ε T : ℝ} (hT : 0 ≤ T)
    (hinc : IncidentHyp e κc q ε T) (hε : ε < 0) :
    ∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := by
  have hz : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := fun s hs => by
    rw [Set.uIcc_of_le hT] at hs
    have h1 := hinc.2 s hs
    have hd := aa_mean_nonneg e (G := fun w A y => transEnergy (e.state w A y))
      (fun w A y => aa_trans_nonneg _) hs.1
    have hF := aa_mean_nonneg e (G := fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i)
      (fun w A y => Finset.sum_nonneg fun i _ => mul_nonneg
        (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num))
        (by rw [siteEnergy_eq_rowEn]; exact aa_rowEn_nonneg (aa_W_nonneg _) i)) hs.1
    nlinarith
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

/-- The aperture integrand of (43.2) [eq:FC2] of a family of matrices with measurable entries is
measurable. -/
private theorem aa_integrand_meas {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (R A δ κ : ℝ) :
    Measurable fun a => ∑ r, R ^ 2 * scatAlpha (S a) r * rowQR (scatW (S a)) R r ^ 2 *
      if κ < localAp (scatW (S a)) R A δ r then 1 else 0 := by
  have hα : ∀ r, Measurable fun a => wAlpha (scatW (S a)) r := fun r =>
    Finset.measurable_sum _ fun k _ => aa_W_meas hS r k
  have hq : ∀ r, Measurable fun a => rowQR (scatW (S a)) R r := fun r => by
    unfold rowQR wP
    exact Finset.measurable_sum _ fun k _ =>
      ((aa_W_meas hS r k).div (hα r)).mul measurable_const
  have hN : ∀ r, Measurable fun a => localAp (scatW (S a)) R A δ r := fun r => by
    unfold localAp
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : ‖siteVec N i - siteVec N r‖ ≤ A * R
    · simp only [hc, true_and]
      exact Measurable.ite (measurableSet_le measurable_const (hq i)) (hα i) measurable_const
    · simp only [hc, false_and, ↓reduceIte]
      exact measurable_const
  refine Finset.measurable_sum _ fun r _ => ?_
  exact ((measurable_const.mul (hα r)).mul ((hq r).pow_const 2)).mul
    (Measurable.ite (measurableSet_lt measurable_const (hN r)) measurable_const measurable_const)

end AaGrid

/-! ### The prefix at one sample -/

section AaPath

/-- A row's term `1{‖X_x − X_r‖ ≤ R} a` is integrable on the fundamental domain. -/
private theorem aa_ind_int (N : ℕ) (r : Site N) [NeZero N] (R a : ℝ) :
    IntegrableOn (fun x : ℝ × ℝ => if ‖chordVec N x - siteVec N r‖ ≤ R then a else 0)
      (torusBox N) := by
  have hmeas : Measurable fun x : ℝ × ℝ =>
      if ‖chordVec N x - siteVec N r‖ ≤ R then a else 0 :=
    Measurable.ite (measurableSet_le ((aa_chordVec_cont N).sub continuous_const).norm.measurable
      measurable_const) measurable_const measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable |a| (Eventually.of_forall fun x => ?_)
  split_ifs
  · rw [Real.norm_eq_abs]
  · simp

/-- (43.2) [eq:FC2] at one sample before the expectation: if every centre `x` with a crowded row
within `R_n` of `x` at some node `i < j` has `Σ_{i<j} h_i F_n^*(i, x) ≤ Φ(x)`, then the prefix
sum of the aperture integrand is at most `(16/c) ∫ Φ + 𝓑^{−100} Σ_{i<j} h_i d(i)`; here `c` is
the constant of (43.9) [eq:FC9]. -/
private theorem aa_pathwise (e : Experiment) (S : ℕ → Matrix (Site e.N) (Site e.N) ℂ)
    (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) (j n : ℕ) (hnN : (2 : ℝ) ^ n ≤ e.N) (Bs : ℝ)
    (hθ : 0 ≤ Bs ^ (-100 : ℝ)) (κ A δ : ℝ) {cl : ℝ} (hcl : 0 < cl)
    (hcen : ∀ (W : Site e.N → Site e.N → ℝ), (∀ i k, 0 ≤ W i k) →
      ∀ (𝒟 : Finset (Site e.N)) (x : ℝ × ℝ),
        cl * ∑ r ∈ 𝒟.filter (fun r => ‖chordVec e.N x - siteVec e.N r‖ ≤ 1 * 2 ^ n),
          wAlpha W r * rowQR W (2 ^ n) r ^ 2 ≤ testZ W 𝒟 n x)
    (Φ : ℝ × ℝ → ℝ) (hΦ : IntegrableOn Φ (torusBox e.N)) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hcr : ∀ x, (∃ i < j, ∃ r, ‖chordVec e.N x - siteVec e.N r‖ ≤ 2 ^ n ∧
      κ < localAp (scatW (S i)) (2 ^ n) A δ r) →
        ∑ i ∈ Finset.range j, h i * e.retainF Bs n (S i) x ≤ Φ x) :
    ∑ i ∈ Finset.range j, h i * (∑ r, ((2 : ℝ) ^ n) ^ 2 * scatAlpha (S i) r *
        rowQR (scatW (S i)) (2 ^ n) r ^ 2 *
          if κ < localAp (scatW (S i)) (2 ^ n) A δ r then 1 else 0) ≤
      16 / cl * (∫ x in torusBox e.N, Φ x) +
        Bs ^ (-100 : ℝ) * ∑ i ∈ Finset.range j, h i * transEnergy (S i) := by
  set R : ℝ := (2 : ℝ) ^ n with hRdef
  have hR : 0 < R := by positivity
  set θ : ℝ := Bs ^ (-100 : ℝ) with hθdef
  set ret : ℕ → Finset (Site e.N) := fun i => Finset.univ.filter (fun r => θ * R ^ 2 ≤
    rowEn (scatW (S i)) (siteVec e.N) r / scatAlpha (S i) r) with hret
  set c : ℕ → Site e.N → ℝ := fun i r =>
    if κ < localAp (scatW (S i)) R A δ r then 1 else 0 with hc
  set a : ℕ → Site e.N → ℝ := fun i r =>
    wAlpha (scatW (S i)) r * rowQR (scatW (S i)) R r ^ 2 * c i r with ha
  set s : ℕ → ℝ × ℝ → ℝ := fun i x => ∑ r ∈ ret i,
    (if ‖chordVec e.N x - siteVec e.N r‖ ≤ R then a i r else 0) with hs
  have hc01 : ∀ i r, 0 ≤ c i r ∧ c i r ≤ 1 := fun i r => by
    simp only [hc]; split_ifs <;> norm_num
  have hα : ∀ i r, 0 ≤ a i r := fun i r => mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun k _ => aa_W_nonneg _ r k) (sq_nonneg _)) (hc01 i r).1
  have hsint : ∀ i, IntegrableOn (s i) (torusBox e.N) := fun i =>
    integrable_finsetSum _ fun r _ => aa_ind_int e.N r R (a i r)
  -- one node
  have hnode : ∀ i, (∑ r, R ^ 2 * scatAlpha (S i) r * rowQR (scatW (S i)) R r ^ 2 * c i r) ≤
      16 * (∫ x in torusBox e.N, s i x) + θ * transEnergy (S i) := by
    intro i
    have h1 := (aa_split (S i) hR hθ (c i) (fun r => (hc01 i r).1) (fun r => (hc01 i r).2)).2
    have h2 : (∑ r ∈ ret i, R ^ 2 * scatAlpha (S i) r * rowQR (scatW (S i)) R r ^ 2 * c i r) ≤
        16 * ∫ x in torusBox e.N, s i x := by
      have e1 : ∫ x in torusBox e.N, s i x = ∑ r ∈ ret i, ∫ x in torusBox e.N,
          (if ‖chordVec e.N x - siteVec e.N r‖ ≤ R then a i r else 0) :=
        integral_finsetSum _ fun r _ => aa_ind_int e.N r R (a i r)
      rw [e1, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have := aa_centre e.N hR hnN r (hα i r)
      calc R ^ 2 * scatAlpha (S i) r * rowQR (scatW (S i)) R r ^ 2 * c i r
          = R ^ 2 * a i r := by
            simp only [ha, scatAlpha, wAlpha]; ring
        _ ≤ _ := this
    have h2' : (∑ r ∈ Finset.univ.filter (fun r => θ * R ^ 2 ≤
        rowEn (scatW (S i)) (siteVec e.N) r / scatAlpha (S i) r),
          R ^ 2 * scatAlpha (S i) r * rowQR (scatW (S i)) R r ^ 2 * c i r) ≤
        16 * ∫ x in torusBox e.N, s i x := h2
    linarith
  -- the centres
  have hcentre : ∀ x, ∑ i ∈ Finset.range j, h i * s i x ≤ cl⁻¹ * Φ x := fun x =>
    aa_crowd (fun i => scatW (S i)) (fun i => aa_W_nonneg (S i)) ret h hh j n x κ A δ
      (fun i => e.retainF Bs n (S i) x) hcl (hΦ0 x)
      (fun i => hcen (scatW (S i)) (aa_W_nonneg (S i)) (ret i) x) (hcr x)
  have hsum_int : Integrable (fun x => ∑ i ∈ Finset.range j, h i * s i x)
      (volume.restrict (torusBox e.N)) :=
    integrable_finsetSum _ fun i _ => (hsint i).const_mul (h i)
  have hint : ∫ x in torusBox e.N, ∑ i ∈ Finset.range j, h i * s i x ≤
      cl⁻¹ * ∫ x in torusBox e.N, Φ x := by
    rw [← integral_const_mul]
    exact integral_mono hsum_int (hΦ.const_mul _) hcentre
  have hsplit : ∑ i ∈ Finset.range j, h i * (16 * (∫ x in torusBox e.N, s i x) +
      θ * transEnergy (S i)) = 16 * (∫ x in torusBox e.N, ∑ i ∈ Finset.range j, h i * s i x) +
        θ * ∑ i ∈ Finset.range j, h i * transEnergy (S i) := by
    rw [integral_finsetSum _ fun i _ => (hsint i).const_mul (h i), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  have hle : ∑ i ∈ Finset.range j, h i * (∑ r, R ^ 2 * scatAlpha (S i) r *
      rowQR (scatW (S i)) R r ^ 2 * c i r) ≤
      ∑ i ∈ Finset.range j, h i * (16 * (∫ x in torusBox e.N, s i x) + θ * transEnergy (S i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnode i) (hh i)
  have h16 : 16 * (∫ x in torusBox e.N, ∑ i ∈ Finset.range j, h i * s i x) ≤
      16 / cl * ∫ x in torusBox e.N, Φ x := by
    have := mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 16)
    rw [div_eq_mul_inv, mul_assoc]
    exact this
  rw [hsplit] at hle
  simp only [hc] at hle
  linarith

end AaPath

/-! ### Parameters -/

section AaParams

/-- The scale hypothesis `𝓑^G 2^k ≤ 2^n` of (43.8) [eq:FC8] at `n = k + ⌈2G log₂ 𝓑⌉` for `𝓑 ≥ 1`. -/
private theorem aa_scale (Bs G : ℝ) (hBs : 1 ≤ Bs) (k : ℕ) :
    Bs ^ G * 2 ^ k ≤ (2 : ℝ) ^ (k + ⌈2 * G * Real.logb 2 Bs⌉₊) := by
  have hBs0 : 0 < Bs := by linarith
  have hl : 0 ≤ Real.logb 2 Bs := Real.logb_nonneg one_lt_two hBs
  have h1 : Bs ^ G = (2 : ℝ) ^ (Real.logb 2 Bs * G) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hBs0]
  have h2 : Real.logb 2 Bs * G ≤ (⌈2 * G * Real.logb 2 Bs⌉₊ : ℝ) := by
    have h4 := Nat.le_ceil (2 * G * Real.logb 2 Bs)
    have h5 : (0 : ℝ) ≤ ⌈2 * G * Real.logb 2 Bs⌉₊ := Nat.cast_nonneg _
    rcases le_total 0 G with hG | hG
    · nlinarith [mul_nonneg hl hG]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hG]
  have h3 : (2 : ℝ) ^ (Real.logb 2 Bs * G) ≤ (2 : ℝ) ^ ⌈2 * G * Real.logb 2 Bs⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [h1, pow_add, mul_comm ((2 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- The scale gap: `⌈2G log₂ 𝓑⌉ ≥ h` for `G ≥ 500` and `K ≥ e^h`, `h ≥ 1`, with
`𝓑 = exp((log K)⁴)`. -/
private theorem aa_gap {h : ℕ} (hh : 1 ≤ h) {G K : ℝ} (hG : 500 ≤ G)
    (hK : Real.exp (h : ℝ) ≤ K) : h ≤ ⌈2 * G * Real.logb 2 (boxScale K)⌉₊ := by
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hL : (h : ℝ) ≤ Real.log K := by
    rw [← Real.log_exp (h : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL1 : 1 ≤ Real.log K := le_trans h1 hL
  have hL4 : Real.log K ≤ Real.log K ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hb : Real.logb 2 (boxScale K) = Real.log K ^ 4 / Real.log 2 := by
    unfold boxScale Real.logb
    rw [Real.log_exp]
  have hge : Real.log K ^ 4 ≤ 2 * G * Real.logb 2 (boxScale K) := by
    rw [hb, mul_div_assoc']
    rw [le_div_iff₀ hlog2]
    have hp : 0 ≤ Real.log K ^ 4 := by positivity
    nlinarith
  have : (h : ℝ) ≤ ⌈2 * G * Real.logb 2 (boxScale K)⌉₊ :=
    le_trans (le_trans hL (le_trans hL4 hge)) (Nat.le_ceil _)
  exact_mod_cast this

/-- `H ≤ √C_H · √(KH)` for `0 < H ≤ C_H K`. -/
private theorem aa_height {K H CH : ℝ} (hH : 0 < H) (hHK : H ≤ CH * K) (hCH : 0 < CH) :
    H ≤ Real.sqrt CH * Real.sqrt (K * H) := by
  rw [← Real.sqrt_mul hCH.le]
  calc H = Real.sqrt (H ^ 2) := (Real.sqrt_sq hH.le).symm
    _ ≤ Real.sqrt (CH * (K * H)) := Real.sqrt_le_sqrt (by nlinarith)

/-- The fundamental domain has area `N²`. -/
private theorem aa_box_vol (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [measureReal_def, torusBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by simp), sub_zero]
  ring

end AaParams

/-! ### The active aperture estimate -/

/-- The active aperture estimate (43.2) on the grid prefix `0, …, j`: the energy of the
rows whose local aperture `𝒩_r(R_n; A, δ)` exceeds `K_ap √(KH)` is bounded by the excess
`⟨(g_k ∗ J_k^*(s_j) − H)_+⟩` of (43.1) at `g_k = λ_{R_k 𝓑^G}`, `e^{−c√(KH)}`, the
initial gap `E‖Q_k(0) − P_k ∗ d_•(0)‖₁` and `(𝓑^{−50} + ε + e^{−T})𝒟`, up to a copy error
uniform in the node; `K_ap, c, C` depend only on `A, δ, C_H` and the cutoff. -/
theorem active_aperture {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A δ CH : ℝ) (hA : 1 ≤ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCH : 0 < CH) :
    ∃ Kap c C : ℝ, 0 < Kap ∧ 0 < c ∧ 0 < C ∧ ∀ G : ℝ, 500 ≤ G → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, 2 < T → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T) →
    ∀ n k : ℕ, (2 : ℝ) ^ n ≤ e.N → k + ⌈2 * G * Real.logb 2 (boxScale K)⌉₊ = n →
    ∀ H : ℝ, 0 < H → H ≤ CH * K → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ j ≤ ng,
        let Bs := boxScale K
        let DH := Real.sqrt (K * H)
        (∑ i ∈ Finset.range j, clockStep gr i * (((e'.N : ℝ) ^ 2)⁻¹ *
          ∫ ω, (∑ r, ((2 : ℝ) ^ n) ^ 2 * scatAlpha (e'.nodeS ω i) r *
            rowQR (scatW (e'.nodeS ω i)) (2 ^ n) r ^ 2 *
            if Kap * DH < localAp (scatW (e'.nodeS ω i)) (2 ^ n) A δ r then 1 else 0)
            ∂e'.gridLaw hν gr)) ≤
          C * (e'.retainExcess hν gr Bs G k j H + Real.exp (-(c * DH)) +
            (∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
                ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law) +
            (Bs ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
              (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s)) +
          η := by
  obtain ⟨CP, cX, hCP, hcX, hpc⟩ := prefix_compare hχ
  obtain ⟨hg, CLA, hCLA, hla⟩ := local_aperture A δ 1 hA hδ0 hδ1 le_rfl
  obtain ⟨cl, hcl, hcen⟩ := centroid_lower 1 one_pos
  set C₁ : ℝ := 16 / cl * CP with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hsCH : 0 < Real.sqrt CH := Real.sqrt_pos.2 hCH
  refine ⟨2 * CP * CLA * Real.sqrt CH, cX * Real.sqrt CH / 2,
    C₁ * (1 + 2 * CP / cX + CP) + 1, by positivity, by positivity, by positivity, ?_⟩
  intro G hG
  refine ⟨Real.exp ((max hg 1 : ℕ) : ℝ), ?_⟩
  intro K hK e he hM hlaw T κc q ε hT hτ0 hτT hinc n k hnN hkn H hH hHK η hη
  have hBs : 1 ≤ boxScale K := Real.one_le_exp (by positivity)
  have hgap := aa_gap (h := max hg 1) (le_max_right _ _) hG hK
  have hg1 : hg ≤ max hg 1 := le_max_left _ _
  have hg2 : 1 ≤ max hg 1 := le_max_right _ _
  have hkn' : k < n := by omega
  have hkh : k + hg ≤ n := by omega
  have hscale : boxScale K ^ G * 2 ^ k ≤ (2 : ℝ) ^ n := hkn ▸ aa_scale _ G hBs k
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hT0 : 0 < T := by linarith
  have hτ1 : e.τ ≤ 1 := hτT.trans (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨n₁, hn₁⟩ := hpc e he hM hlaw T κc q ε hT hτ0 hτT hinc (boxScale K) G hBs n k hkn' hnN
    hscale H hH.le (η / (2 * C₁)) (by positivity)
  refine ⟨max n₁ 1, fun ncp hncp => ?_⟩
  intro e'
  obtain ⟨hν, h₀₁, hh₀₁, hgr⟩ := hn₁ ncp (le_of_max_le_left hncp)
  have hincp : IncidentHyp e' κc q ε T := hinc ncp (by omega)
  have hlaw' : e'.law Set.univ ≤ 1 := hlaw
  have hτ0' : 0 ≤ e'.τ := hτ0.le
  have hτ1' : e'.τ ≤ 1 := hτ1
  have hnN' : (2 : ℝ) ^ n ≤ e'.N := hnN
  set v : ℝ := ((e'.N : ℝ) ^ 2)⁻¹ with hv
  have hN0 : (e'.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e'.N)
  have hv0 : 0 < v := by positivity
  set θ : ℝ := boxScale K ^ (-100 : ℝ) with hθ
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
  set Gd : ℝ := (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2) with hGd
  have hGd0 : 0 ≤ Gd := by positivity
  set Km : ℝ := θ * v * (2 * e'.m * Gd * T) + 1 with hKm
  have hKm0 : 0 < Km := by positivity
  refine ⟨hν, min h₀₁ (η / (2 * Km)), by positivity, fun ng gr hfit j hj => ?_⟩
  intro Bs DH
  obtain ⟨X, Y, hXm, hYm, hXY0, hpath, hmom, hYint, hYavg⟩ :=
    hgr ng gr (gridFits_mono hfit (min_le_left _ _)) j hj
  have hfin : IsFiniteMeasure (e'.gridLaw hν gr) := aa_gridLaw_finite e' hlaw' hν gr
  have hprob : IsProbabilityMeasure e'.shift := hν
  have hsf : SFinite (e'.gridLaw hν gr) := by
    have h1 : SigmaFinite (e'.gridLaw hν gr) := @IsFiniteMeasure.toSigmaFinite _ _ _ hfin
    exact @instSFiniteOfSigmaFinite _ _ _ h1
  set t : ℝ := Real.sqrt CH * DH with ht
  have ht0 : 0 ≤ t := mul_nonneg hsCH.le (Real.sqrt_nonneg _)
  have hHt : H ≤ t := aa_height hH hHK hCH
  set aC : ℝ := 2 / cX * Real.exp (-(cX * t / 2)) with haC
  have haC0 : 0 ≤ aC := by positivity
  -- the field `Ψ = a_C e^{c_X X} + Y` is integrable on centres × samples
  have hexpm : Measurable fun p : (ℝ × ℝ) × e'.GridΩ ng => Real.exp (cX * X p.1 p.2) :=
    Real.measurable_exp.comp (measurable_const.mul hXm)
  have hexpi : Integrable (fun p : (ℝ × ℝ) × e'.GridΩ ng => Real.exp (cX * X p.1 p.2))
      ((volume.restrict (torusBox e'.N)).prod (e'.gridLaw hν gr)) := by
    rw [integrable_prod_iff hexpm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (hmom x).1, ?_⟩
    refine Integrable.of_bound hexpm.norm.aestronglyMeasurable.integral_prod_right' CP
      (Eventually.of_forall fun x => ?_)
    have e1 : ∫ ω, ‖Real.exp (cX * X (x, ω).1 (x, ω).2)‖ ∂e'.gridLaw hν gr =
        ∫ ω, Real.exp (cX * X x ω) ∂e'.gridLaw hν gr :=
      integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e1]
    exact (hmom x).2
  have hΨ : Integrable (fun p : (ℝ × ℝ) × e'.GridΩ ng =>
      aC * Real.exp (cX * X p.1 p.2) + Y p.1 p.2)
      ((volume.restrict (torusBox e'.N)).prod (e'.gridLaw hν gr)) :=
    (hexpi.const_mul aC).add hYint
  -- the integrand at node `i`
  set F : Matrix (Site e'.N) (Site e'.N) ℂ → ℝ := fun S => ∑ r, ((2 : ℝ) ^ n) ^ 2 *
    scatAlpha S r * rowQR (scatW S) (2 ^ n) r ^ 2 *
      if 2 * CP * CLA * Real.sqrt CH * DH < localAp (scatW S) (2 ^ n) A δ r then 1 else 0
    with hF
  have hF0 : ∀ S, 0 ≤ F S := fun S => Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => aa_W_nonneg S r k)) (sq_nonneg _))
    (by split_ifs <;> norm_num)
  have hFle : ∀ S, F S ≤ transEnergy S := fun S =>
    (aa_split S (by positivity : (0 : ℝ) < 2 ^ n) le_rfl
      (fun r => if 2 * CP * CLA * Real.sqrt CH * DH < localAp (scatW S) (2 ^ n) A δ r then 1 else 0)
      (fun r => by split_ifs <;> norm_num) (fun r => by split_ifs <;> norm_num)).1
  have hTEm : ∀ i, Measurable fun ω : e'.GridΩ ng => transEnergy (e'.nodeS ω i) := fun i =>
    aa_node_meas e' (G := fun w B y => transEnergy (e'.state w B y)) (aa_trans_meas e') i
  have hTEi : ∀ i, Integrable (fun ω : e'.GridΩ ng => transEnergy (e'.nodeS ω i))
      (e'.gridLaw hν gr) := fun i => by
    refine Integrable.of_bound (hTEm i).aestronglyMeasurable Gd ?_
    filter_upwards [aa_good_ae e' hν gr] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (aa_trans_nonneg _)]
    exact transEnergy_le (e'.state_unitary hτ0' hτ1' hw _ _).1
  have hFm : ∀ i, Measurable fun ω : e'.GridΩ ng => F (e'.nodeS ω i) := fun i =>
    aa_node_meas e' (G := fun w B y => F (e'.state w B y))
      (fun B => aa_integrand_meas (S := fun p : e'.Sample × (Fin e'.m → ℝ) => e'.state p.1 B p.2)
        (fun a b => e'.state_measurable B a b) _ A δ _) i
  have hFi : ∀ i, Integrable (fun ω : e'.GridΩ ng => F (e'.nodeS ω i)) (e'.gridLaw hν gr) :=
    fun i => (hTEi i).mono' (hFm i).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
      exact hFle _)
  -- one sample
  have hpw : ∀ᵐ ω ∂e'.gridLaw hν gr, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i) ≤
      C₁ * (∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω)) +
        θ * ∑ i ∈ Finset.range j, clockStep gr i * transEnergy (e'.nodeS ω i) := by
    filter_upwards [aa_good_ae e' hν gr, hpath, hΨ.prod_left_ae] with ω hw hpω hsec
    have h1 := aa_pathwise e' (fun i => e'.nodeS ω i) (clockStep gr) (aa_step_nonneg gr) j n
      hnN' Bs hθ0 (2 * CP * CLA * Real.sqrt CH * DH) A δ hcl
      (fun W hW 𝒟 x => hcen e'.N W hW n hnN' 𝒟 x)
      (fun x => CP * (aC * Real.exp (cX * X x ω) + Y x ω)) (hsec.const_mul CP)
      (fun x => mul_nonneg hCP.le (add_nonneg (by positivity) (hXY0 x ω).2)) ?_
    · rw [integral_const_mul] at h1
      have e2 : 16 / cl * (CP * ∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω)) =
          C₁ * ∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω) := by
        rw [hC₁]; ring
      rw [e2] at h1
      exact h1
    · rintro x ⟨i₀, hi₀, r₀, hch, hcr⟩
      have hT : (e'.nodeS ω i₀)ᵀ = e'.nodeS ω i₀ := (e'.state_unitary hτ0' hτ1' hw _ _).2
      have hL := hla e'.N (scatW (e'.nodeS ω i₀)) (aa_W_nonneg _) (aa_W_symm hT) k n hkh hnN' x
        r₀ (by rwa [one_mul])
      have hP := hpω x i₀ hi₀.le
      have hJ := aa_arith (X := X x ω) (Y := Y x ω) hCP hCLA hcX ht0 hHt
        (L := localAp (scatW (e'.nodeS ω i₀)) (2 ^ n) A δ r₀)
        (by have : 2 * CP * CLA * t = 2 * CP * CLA * Real.sqrt CH * DH := by rw [ht]; ring
            rw [this]; exact hcr) hL hP
      exact hJ
  -- the expectation
  set h₀ : ℝ := min h₀₁ (η / (2 * Km)) with hh₀
  set D : ℝ := ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s with hD
  set Iy : ℝ := ∫ x in torusBox e'.N, ∫ ω, Y x ω ∂e'.gridLaw hν gr with hIy
  set IΨ : ℝ := ∫ ω, (∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω))
    ∂e'.gridLaw hν gr with hIΨ
  have hLHS : (∑ i ∈ Finset.range j, clockStep gr i * (v *
      ∫ ω, F (e'.nodeS ω i) ∂e'.gridLaw hν gr)) =
      v * ∫ ω, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i) ∂e'.gridLaw hν gr := by
    rw [integral_finsetSum _ fun i _ => (hFi i).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  have hRint : Integrable (fun ω : e'.GridΩ ng =>
      C₁ * (∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω)) +
        θ * ∑ i ∈ Finset.range j, clockStep gr i * transEnergy (e'.nodeS ω i))
      (e'.gridLaw hν gr) :=
    (hΨ.integral_prod_right.const_mul C₁).add
      ((integrable_finsetSum _ fun i _ => (hTEi i).const_mul _).const_mul θ)
  have h2 : ∫ ω, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i) ∂e'.gridLaw hν gr ≤
      C₁ * IΨ + θ * ∑ i ∈ Finset.range j, clockStep gr i *
        ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr := by
    refine (integral_mono_ae (integrable_finsetSum _ fun i _ => (hFi i).const_mul _) hRint
      hpw).trans (le_of_eq ?_)
    rw [integral_add (hΨ.integral_prod_right.const_mul C₁)
      ((integrable_finsetSum _ fun i _ => (hTEi i).const_mul _).const_mul θ),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hTEi i).const_mul _]
    congr 2
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h4 : IΨ = ∫ x in torusBox e'.N, ∫ ω, (aC * Real.exp (cX * X x ω) + Y x ω)
      ∂e'.gridLaw hν gr :=
    (integral_integral_swap (f := fun x ω => aC * Real.exp (cX * X x ω) + Y x ω) hΨ).symm
  have h5 : IΨ ≤ aC * CP * (e'.N : ℝ) ^ 2 + Iy := by
    rw [h4]
    have hpt : ∀ᵐ x ∂volume.restrict (torusBox e'.N),
        ∫ ω, (aC * Real.exp (cX * X x ω) + Y x ω) ∂e'.gridLaw hν gr ≤
          aC * CP + ∫ ω, Y x ω ∂e'.gridLaw hν gr := by
      filter_upwards [hYint.prod_right_ae] with x hYx
      rw [integral_add ((hmom x).1.const_mul aC) hYx, integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hmom x).2 haC0
      linarith
    have hYi : Integrable (fun x => ∫ ω, Y x ω ∂e'.gridLaw hν gr)
        (volume.restrict (torusBox e'.N)) := hYint.integral_prod_left
    have hci : Integrable (fun x => aC * CP + ∫ ω, Y x ω ∂e'.gridLaw hν gr)
        (volume.restrict (torusBox e'.N)) := (integrable_const _).add hYi
    refine (integral_mono_ae hΨ.integral_prod_left hci hpt).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) hYi, setIntegral_const, aa_box_vol, smul_eq_mul]
    ring
  have h6 : e'.cAvg hν gr (fun _ => Set.univ) Y = v * Iy := by
    unfold Experiment.cAvg
    simp only [Set.indicator_univ]
    rfl
  -- the low rows: node sums of the energy
  have h7 : ∑ i ∈ Finset.range j, clockStep gr i *
      ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr ≤ D + 2 * e'.m * Gd * T * h₀ := by
    have hnn : ∀ i, 0 ≤ clockStep gr i * ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr :=
      fun i => mul_nonneg (aa_step_nonneg gr i) (integral_nonneg fun ω => aa_trans_nonneg _)
    have hsub : ∑ i ∈ Finset.range j, clockStep gr i *
        ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr ≤ ∑ i ∈ Finset.range ng,
          clockStep gr i * ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj) fun i _ _ => hnn i
    have hnode : ∀ i, ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr =
        e'.mean (fun w A y => transEnergy (e'.state w A y)) (clockTime gr i) := fun i =>
      e'.node_mean hlaw' hν gr (G := fun w A y => transEnergy (e'.state w A y))
        (aa_trans_meas e') (aa_trans_bound e' hτ0' hτ1') i
    have hR := e'.riemann_mean hlaw' gr (G := fun w A y => transEnergy (e'.state w A y))
      (aa_trans_meas e') (aa_trans_bound e' hτ0' hτ1') hGd0 ng le_rfl
      (fun k hk => hfit.1 k hk)
    rw [hfit.2] at hR
    have hR' : |(∑ k ∈ Finset.range ng, clockStep gr k *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) (clockTime gr k)) - D| ≤
        2 * e'.m * Gd * T * h₀ := hR
    simp only [hnode] at hsub ⊢
    linarith [(abs_le.1 hR').2]
  -- assembly
  have hh₀0 : 0 ≤ h₀ := le_min hh₀₁.le (by positivity)
  have hmesh : θ * v * (2 * e'.m * Gd * T) * h₀ ≤ η / 2 := by
    have k1 : θ * v * (2 * e'.m * Gd * T) * h₀ ≤ Km * h₀ :=
      mul_le_mul_of_nonneg_right (by rw [hKm]; linarith) hh₀0
    have k2 := mul_le_mul_of_nonneg_left (min_le_right h₀₁ (η / (2 * Km))) hKm0.le
    have k3 : Km * (η / (2 * Km)) = η / 2 := by field_simp
    rw [k3] at k2
    linarith
  have hvN : v * (e'.N : ℝ) ^ 2 = 1 := by rw [hv]; field_simp
  have hmain : v * ∫ ω, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i)
      ∂e'.gridLaw hν gr ≤ C₁ * (aC * CP) + C₁ * (v * Iy) + θ * v * D + η / 2 := by
    have a1 := mul_le_mul_of_nonneg_left h2 hv0.le
    have a2 : C₁ * IΨ ≤ C₁ * (aC * CP * (e'.N : ℝ) ^ 2 + Iy) :=
      mul_le_mul_of_nonneg_left h5 hC₁0.le
    have a3 := mul_le_mul_of_nonneg_left h7 hθ0
    have a4 : v * (C₁ * IΨ + θ * ∑ i ∈ Finset.range j, clockStep gr i *
        ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr) ≤
        v * (C₁ * (aC * CP * (e'.N : ℝ) ^ 2 + Iy) + θ * (D + 2 * e'.m * Gd * T * h₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) hv0.le
    have a5 : v * (C₁ * (aC * CP * (e'.N : ℝ) ^ 2 + Iy) + θ * (D + 2 * e'.m * Gd * T * h₀)) =
        C₁ * (aC * CP) * (v * (e'.N : ℝ) ^ 2) + C₁ * (v * Iy) + θ * v * D +
          θ * v * (2 * e'.m * Gd * T) * h₀ := by ring
    rw [a5, hvN, mul_one] at a4
    linarith
  set εH := e'.retainExcess hν gr Bs G k j H with hεH
  set I0 := ∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
    ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law with hI0
  set aε : ℝ := Bs ^ (-50 : ℝ) + ε + Real.exp (-T) with haε
  set E : ℝ := Real.exp (-(cX * Real.sqrt CH / 2 * DH)) with hE
  have hY' : v * Iy ≤ εH + I0 + CP * aε * v * D + η / (2 * C₁) := by
    rw [← h6]; exact hYavg
  have hεH0 : 0 ≤ εH := by
    rw [hεH]
    unfold Experiment.retainExcess Experiment.cAvg
    exact mul_nonneg hv0.le (integral_nonneg fun y => integral_nonneg fun ω => by
      simp only [Set.indicator_univ]; exact le_max_left _ _)
  have hI00 : 0 ≤ I0 := integral_nonneg fun w => by
    unfold cNorm1
    exact mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hT0.le fun s hs =>
    aa_mean_nonneg e' (fun w B y => aa_trans_nonneg _) hs.1
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have haCE : aC * CP = 2 * CP / cX * E := by
    have : cX * t / 2 = cX * Real.sqrt CH / 2 * DH := by rw [ht]; ring
    rw [haC, hE, this]; ring
  have hCη : C₁ * (η / (2 * C₁)) = η / 2 := by field_simp
  set C : ℝ := C₁ * (1 + 2 * CP / cX + CP) + 1 with hC
  have hq : 0 ≤ 2 * CP / cX := by positivity
  have hq2 : 0 ≤ C₁ * CP := mul_nonneg hC₁0.le hCP.le
  have hq3 : 0 ≤ C₁ * (2 * CP / cX) := mul_nonneg hC₁0.le hq
  have hCx : C = C₁ + C₁ * (2 * CP / cX) + C₁ * CP + 1 := by rw [hC]; ring
  have k1 : C₁ * (2 * CP / cX) * E ≤ C * E :=
    mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hE0
  have k2 : C₁ * εH ≤ C * εH :=
    mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hεH0
  have k3 : C₁ * I0 ≤ C * I0 :=
    mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hI00
  have k4 : C₁ * (CP * aε * v * D) + θ * v * D ≤ C * (aε * v * D) := by
    by_cases hcase : 0 ≤ ε + Real.exp (-T)
    · have hθa : θ ≤ aε := by
        have : θ ≤ Bs ^ (-50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBs (by norm_num)
        rw [haε]; linarith
      have hP0 : 0 ≤ aε * v * D := mul_nonneg (mul_nonneg (by linarith) hv0.le) hD0
      have h1 : θ * v * D ≤ aε * v * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθa hv0.le) hD0
      have h2 : (C₁ * CP + 1) * (aε * v * D) ≤ C * (aε * v * D) :=
        mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hP0
      have e4 : C₁ * (CP * aε * v * D) = C₁ * CP * (aε * v * D) := by ring
      have e5 : (C₁ * CP + 1) * (aε * v * D) = C₁ * CP * (aε * v * D) + aε * v * D := by ring
      linarith
    · have hε : ε < 0 := by linarith [Real.exp_pos (-T)]
      have hD' : D = 0 := aa_energy_zero hT0.le hincp hε
      rw [hD']
      simp
  change (∑ i ∈ Finset.range j, clockStep gr i * (v *
      ∫ ω, F (e'.nodeS ω i) ∂e'.gridLaw hν gr)) ≤ C * (εH + E + I0 + aε * v * D) + η
  rw [hLHS]
  have e1 : C * (εH + E + I0 + aε * v * D) = C * εH + C * E + C * I0 + C * (aε * v * D) := by
    ring
  have e2 : C₁ * (εH + I0 + CP * aε * v * D + η / (2 * C₁)) =
      C₁ * εH + C₁ * I0 + C₁ * (CP * aε * v * D) + C₁ * (η / (2 * C₁)) := by ring
  have h3 := mul_le_mul_of_nonneg_left hY' hC₁0.le
  rw [e2, hCη] at h3
  have e3 : C₁ * (aC * CP) = C₁ * (2 * CP / cX) * E := by rw [haCE]; ring
  rw [e1]
  linarith

/-! ### The threshold before the cell choice -/

/-- `active_aperture` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem active_aperture' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A δ CH : ℝ) (hA : 1 ≤ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCH : 0 < CH) :
    ∃ Kap c C : ℝ, 0 < Kap ∧ 0 < c ∧ 0 < C ∧ ∀ G : ℝ, 500 ≤ G → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, 2 < T → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
    ∀ n k : ℕ, (2 : ℝ) ^ n ≤ e.N → k + ⌈2 * G * Real.logb 2 (boxScale K)⌉₊ = n →
    ∀ H : ℝ, 0 < H → H ≤ CH * K → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ j ≤ ng,
        let Bs := boxScale K
        let DH := Real.sqrt (K * H)
        (∑ i ∈ Finset.range j, clockStep gr i * (((e'.N : ℝ) ^ 2)⁻¹ *
          ∫ ω, (∑ r, ((2 : ℝ) ^ n) ^ 2 * scatAlpha (e'.nodeS ω i) r *
            rowQR (scatW (e'.nodeS ω i)) (2 ^ n) r ^ 2 *
            if Kap * DH < localAp (scatW (e'.nodeS ω i)) (2 ^ n) A δ r then 1 else 0)
            ∂e'.gridLaw hν gr)) ≤
          C * (e'.retainExcess hν gr Bs G k j H + Real.exp (-(c * DH)) +
            (∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
                ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law) +
            (Bs ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
              (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s)) +
          η := by
  obtain ⟨CP, cX, hCP, hcX, hpc⟩ := prefix_compare' hχ
  obtain ⟨hg, CLA, hCLA, hla⟩ := local_aperture A δ 1 hA hδ0 hδ1 le_rfl
  obtain ⟨cl, hcl, hcen⟩ := centroid_lower 1 one_pos
  set C₁ : ℝ := 16 / cl * CP with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hsCH : 0 < Real.sqrt CH := Real.sqrt_pos.2 hCH
  refine ⟨2 * CP * CLA * Real.sqrt CH, cX * Real.sqrt CH / 2,
    C₁ * (1 + 2 * CP / cX + CP) + 1, by positivity, by positivity, by positivity, ?_⟩
  intro G hG
  refine ⟨Real.exp ((max hg 1 : ℕ) : ℝ), ?_⟩
  intro K hK e he hM T κc q ε hT hτ0 hτT n k hnN hkn H hH hHK η hη
  have hBs : 1 ≤ boxScale K := Real.one_le_exp (by positivity)
  have hgap := aa_gap (h := max hg 1) (le_max_right _ _) hG hK
  have hg1 : hg ≤ max hg 1 := le_max_left _ _
  have hg2 : 1 ≤ max hg 1 := le_max_right _ _
  have hkn' : k < n := by omega
  have hkh : k + hg ≤ n := by omega
  have hscale : boxScale K ^ G * 2 ^ k ≤ (2 : ℝ) ^ n := hkn ▸ aa_scale _ G hBs k
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hT0 : 0 < T := by linarith
  have hτ1 : e.τ ≤ 1 := hτT.trans (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨n₁, hn₁⟩ := hpc e he hM T κc q ε hT hτ0 hτT (boxScale K) G hBs n k hkn' hnN
    hscale H hH.le (η / (2 * C₁)) (by positivity)
  refine ⟨max n₁ 1, fun cc' hlaw hinc ncp hncp => ?_⟩
  intro e'
  obtain ⟨hν, h₀₁, hh₀₁, hgr⟩ := hn₁ cc' hlaw hinc ncp (le_of_max_le_left hncp)
  have hincp : IncidentHyp e' κc q ε T := hinc ncp (by omega)
  have hlaw' : e'.law Set.univ ≤ 1 := hlaw
  have hτ0' : 0 ≤ e'.τ := hτ0.le
  have hτ1' : e'.τ ≤ 1 := hτ1
  have hnN' : (2 : ℝ) ^ n ≤ e'.N := hnN
  set v : ℝ := ((e'.N : ℝ) ^ 2)⁻¹ with hv
  have hN0 : (e'.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e'.N)
  have hv0 : 0 < v := by positivity
  set θ : ℝ := boxScale K ^ (-100 : ℝ) with hθ
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
  set Gd : ℝ := (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2) with hGd
  have hGd0 : 0 ≤ Gd := by positivity
  set Km : ℝ := θ * v * (2 * e'.m * Gd * T) + 1 with hKm
  have hKm0 : 0 < Km := by positivity
  refine ⟨hν, min h₀₁ (η / (2 * Km)), by positivity, fun ng gr hfit j hj => ?_⟩
  intro Bs DH
  obtain ⟨X, Y, hXm, hYm, hXY0, hpath, hmom, hYint, hYavg⟩ :=
    hgr ng gr (gridFits_mono hfit (min_le_left _ _)) j hj
  have hfin : IsFiniteMeasure (e'.gridLaw hν gr) := aa_gridLaw_finite e' hlaw' hν gr
  have hprob : IsProbabilityMeasure e'.shift := hν
  have hsf : SFinite (e'.gridLaw hν gr) := by
    have h1 : SigmaFinite (e'.gridLaw hν gr) := @IsFiniteMeasure.toSigmaFinite _ _ _ hfin
    exact @instSFiniteOfSigmaFinite _ _ _ h1
  set t : ℝ := Real.sqrt CH * DH with ht
  have ht0 : 0 ≤ t := mul_nonneg hsCH.le (Real.sqrt_nonneg _)
  have hHt : H ≤ t := aa_height hH hHK hCH
  set aC : ℝ := 2 / cX * Real.exp (-(cX * t / 2)) with haC
  have haC0 : 0 ≤ aC := by positivity
  -- the field `Ψ = a_C e^{c_X X} + Y` is integrable on centres × samples
  have hexpm : Measurable fun p : (ℝ × ℝ) × e'.GridΩ ng => Real.exp (cX * X p.1 p.2) :=
    Real.measurable_exp.comp (measurable_const.mul hXm)
  have hexpi : Integrable (fun p : (ℝ × ℝ) × e'.GridΩ ng => Real.exp (cX * X p.1 p.2))
      ((volume.restrict (torusBox e'.N)).prod (e'.gridLaw hν gr)) := by
    rw [integrable_prod_iff hexpm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (hmom x).1, ?_⟩
    refine Integrable.of_bound hexpm.norm.aestronglyMeasurable.integral_prod_right' CP
      (Eventually.of_forall fun x => ?_)
    have e1 : ∫ ω, ‖Real.exp (cX * X (x, ω).1 (x, ω).2)‖ ∂e'.gridLaw hν gr =
        ∫ ω, Real.exp (cX * X x ω) ∂e'.gridLaw hν gr :=
      integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e1]
    exact (hmom x).2
  have hΨ : Integrable (fun p : (ℝ × ℝ) × e'.GridΩ ng =>
      aC * Real.exp (cX * X p.1 p.2) + Y p.1 p.2)
      ((volume.restrict (torusBox e'.N)).prod (e'.gridLaw hν gr)) :=
    (hexpi.const_mul aC).add hYint
  -- the integrand at node `i`
  set F : Matrix (Site e'.N) (Site e'.N) ℂ → ℝ := fun S => ∑ r, ((2 : ℝ) ^ n) ^ 2 *
    scatAlpha S r * rowQR (scatW S) (2 ^ n) r ^ 2 *
      if 2 * CP * CLA * Real.sqrt CH * DH < localAp (scatW S) (2 ^ n) A δ r then 1 else 0
    with hF
  have hF0 : ∀ S, 0 ≤ F S := fun S => Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => aa_W_nonneg S r k)) (sq_nonneg _))
    (by split_ifs <;> norm_num)
  have hFle : ∀ S, F S ≤ transEnergy S := fun S =>
    (aa_split S (by positivity : (0 : ℝ) < 2 ^ n) le_rfl
      (fun r => if 2 * CP * CLA * Real.sqrt CH * DH < localAp (scatW S) (2 ^ n) A δ r then 1 else 0)
      (fun r => by split_ifs <;> norm_num) (fun r => by split_ifs <;> norm_num)).1
  have hTEm : ∀ i, Measurable fun ω : e'.GridΩ ng => transEnergy (e'.nodeS ω i) := fun i =>
    aa_node_meas e' (G := fun w B y => transEnergy (e'.state w B y)) (aa_trans_meas e') i
  have hTEi : ∀ i, Integrable (fun ω : e'.GridΩ ng => transEnergy (e'.nodeS ω i))
      (e'.gridLaw hν gr) := fun i => by
    refine Integrable.of_bound (hTEm i).aestronglyMeasurable Gd ?_
    filter_upwards [aa_good_ae e' hν gr] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (aa_trans_nonneg _)]
    exact transEnergy_le (e'.state_unitary hτ0' hτ1' hw _ _).1
  have hFm : ∀ i, Measurable fun ω : e'.GridΩ ng => F (e'.nodeS ω i) := fun i =>
    aa_node_meas e' (G := fun w B y => F (e'.state w B y))
      (fun B => aa_integrand_meas (S := fun p : e'.Sample × (Fin e'.m → ℝ) => e'.state p.1 B p.2)
        (fun a b => e'.state_measurable B a b) _ A δ _) i
  have hFi : ∀ i, Integrable (fun ω : e'.GridΩ ng => F (e'.nodeS ω i)) (e'.gridLaw hν gr) :=
    fun i => (hTEi i).mono' (hFm i).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
      exact hFle _)
  -- one sample
  have hpw : ∀ᵐ ω ∂e'.gridLaw hν gr, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i) ≤
      C₁ * (∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω)) +
        θ * ∑ i ∈ Finset.range j, clockStep gr i * transEnergy (e'.nodeS ω i) := by
    filter_upwards [aa_good_ae e' hν gr, hpath, hΨ.prod_left_ae] with ω hw hpω hsec
    have h1 := aa_pathwise e' (fun i => e'.nodeS ω i) (clockStep gr) (aa_step_nonneg gr) j n
      hnN' Bs hθ0 (2 * CP * CLA * Real.sqrt CH * DH) A δ hcl
      (fun W hW 𝒟 x => hcen e'.N W hW n hnN' 𝒟 x)
      (fun x => CP * (aC * Real.exp (cX * X x ω) + Y x ω)) (hsec.const_mul CP)
      (fun x => mul_nonneg hCP.le (add_nonneg (by positivity) (hXY0 x ω).2)) ?_
    · rw [integral_const_mul] at h1
      have e2 : 16 / cl * (CP * ∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω)) =
          C₁ * ∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω) := by
        rw [hC₁]; ring
      rw [e2] at h1
      exact h1
    · rintro x ⟨i₀, hi₀, r₀, hch, hcr⟩
      have hT : (e'.nodeS ω i₀)ᵀ = e'.nodeS ω i₀ := (e'.state_unitary hτ0' hτ1' hw _ _).2
      have hL := hla e'.N (scatW (e'.nodeS ω i₀)) (aa_W_nonneg _) (aa_W_symm hT) k n hkh hnN' x
        r₀ (by rwa [one_mul])
      have hP := hpω x i₀ hi₀.le
      have hJ := aa_arith (X := X x ω) (Y := Y x ω) hCP hCLA hcX ht0 hHt
        (L := localAp (scatW (e'.nodeS ω i₀)) (2 ^ n) A δ r₀)
        (by have : 2 * CP * CLA * t = 2 * CP * CLA * Real.sqrt CH * DH := by rw [ht]; ring
            rw [this]; exact hcr) hL hP
      exact hJ
  -- the expectation
  set h₀ : ℝ := min h₀₁ (η / (2 * Km)) with hh₀
  set D : ℝ := ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s with hD
  set Iy : ℝ := ∫ x in torusBox e'.N, ∫ ω, Y x ω ∂e'.gridLaw hν gr with hIy
  set IΨ : ℝ := ∫ ω, (∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω))
    ∂e'.gridLaw hν gr with hIΨ
  have hLHS : (∑ i ∈ Finset.range j, clockStep gr i * (v *
      ∫ ω, F (e'.nodeS ω i) ∂e'.gridLaw hν gr)) =
      v * ∫ ω, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i) ∂e'.gridLaw hν gr := by
    rw [integral_finsetSum _ fun i _ => (hFi i).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  have hRint : Integrable (fun ω : e'.GridΩ ng =>
      C₁ * (∫ x in torusBox e'.N, (aC * Real.exp (cX * X x ω) + Y x ω)) +
        θ * ∑ i ∈ Finset.range j, clockStep gr i * transEnergy (e'.nodeS ω i))
      (e'.gridLaw hν gr) :=
    (hΨ.integral_prod_right.const_mul C₁).add
      ((integrable_finsetSum _ fun i _ => (hTEi i).const_mul _).const_mul θ)
  have h2 : ∫ ω, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i) ∂e'.gridLaw hν gr ≤
      C₁ * IΨ + θ * ∑ i ∈ Finset.range j, clockStep gr i *
        ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr := by
    refine (integral_mono_ae (integrable_finsetSum _ fun i _ => (hFi i).const_mul _) hRint
      hpw).trans (le_of_eq ?_)
    rw [integral_add (hΨ.integral_prod_right.const_mul C₁)
      ((integrable_finsetSum _ fun i _ => (hTEi i).const_mul _).const_mul θ),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hTEi i).const_mul _]
    congr 2
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h4 : IΨ = ∫ x in torusBox e'.N, ∫ ω, (aC * Real.exp (cX * X x ω) + Y x ω)
      ∂e'.gridLaw hν gr :=
    (integral_integral_swap (f := fun x ω => aC * Real.exp (cX * X x ω) + Y x ω) hΨ).symm
  have h5 : IΨ ≤ aC * CP * (e'.N : ℝ) ^ 2 + Iy := by
    rw [h4]
    have hpt : ∀ᵐ x ∂volume.restrict (torusBox e'.N),
        ∫ ω, (aC * Real.exp (cX * X x ω) + Y x ω) ∂e'.gridLaw hν gr ≤
          aC * CP + ∫ ω, Y x ω ∂e'.gridLaw hν gr := by
      filter_upwards [hYint.prod_right_ae] with x hYx
      rw [integral_add ((hmom x).1.const_mul aC) hYx, integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hmom x).2 haC0
      linarith
    have hYi : Integrable (fun x => ∫ ω, Y x ω ∂e'.gridLaw hν gr)
        (volume.restrict (torusBox e'.N)) := hYint.integral_prod_left
    have hci : Integrable (fun x => aC * CP + ∫ ω, Y x ω ∂e'.gridLaw hν gr)
        (volume.restrict (torusBox e'.N)) := (integrable_const _).add hYi
    refine (integral_mono_ae hΨ.integral_prod_left hci hpt).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) hYi, setIntegral_const, aa_box_vol, smul_eq_mul]
    ring
  have h6 : e'.cAvg hν gr (fun _ => Set.univ) Y = v * Iy := by
    unfold Experiment.cAvg
    simp only [Set.indicator_univ]
    rfl
  -- the low rows: node sums of the energy
  have h7 : ∑ i ∈ Finset.range j, clockStep gr i *
      ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr ≤ D + 2 * e'.m * Gd * T * h₀ := by
    have hnn : ∀ i, 0 ≤ clockStep gr i * ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr :=
      fun i => mul_nonneg (aa_step_nonneg gr i) (integral_nonneg fun ω => aa_trans_nonneg _)
    have hsub : ∑ i ∈ Finset.range j, clockStep gr i *
        ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr ≤ ∑ i ∈ Finset.range ng,
          clockStep gr i * ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj) fun i _ _ => hnn i
    have hnode : ∀ i, ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr =
        e'.mean (fun w A y => transEnergy (e'.state w A y)) (clockTime gr i) := fun i =>
      e'.node_mean hlaw' hν gr (G := fun w A y => transEnergy (e'.state w A y))
        (aa_trans_meas e') (aa_trans_bound e' hτ0' hτ1') i
    have hR := e'.riemann_mean hlaw' gr (G := fun w A y => transEnergy (e'.state w A y))
      (aa_trans_meas e') (aa_trans_bound e' hτ0' hτ1') hGd0 ng le_rfl
      (fun k hk => hfit.1 k hk)
    rw [hfit.2] at hR
    have hR' : |(∑ k ∈ Finset.range ng, clockStep gr k *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) (clockTime gr k)) - D| ≤
        2 * e'.m * Gd * T * h₀ := hR
    simp only [hnode] at hsub ⊢
    linarith [(abs_le.1 hR').2]
  -- assembly
  have hh₀0 : 0 ≤ h₀ := le_min hh₀₁.le (by positivity)
  have hmesh : θ * v * (2 * e'.m * Gd * T) * h₀ ≤ η / 2 := by
    have k1 : θ * v * (2 * e'.m * Gd * T) * h₀ ≤ Km * h₀ :=
      mul_le_mul_of_nonneg_right (by rw [hKm]; linarith) hh₀0
    have k2 := mul_le_mul_of_nonneg_left (min_le_right h₀₁ (η / (2 * Km))) hKm0.le
    have k3 : Km * (η / (2 * Km)) = η / 2 := by field_simp
    rw [k3] at k2
    linarith
  have hvN : v * (e'.N : ℝ) ^ 2 = 1 := by rw [hv]; field_simp
  have hmain : v * ∫ ω, ∑ i ∈ Finset.range j, clockStep gr i * F (e'.nodeS ω i)
      ∂e'.gridLaw hν gr ≤ C₁ * (aC * CP) + C₁ * (v * Iy) + θ * v * D + η / 2 := by
    have a1 := mul_le_mul_of_nonneg_left h2 hv0.le
    have a2 : C₁ * IΨ ≤ C₁ * (aC * CP * (e'.N : ℝ) ^ 2 + Iy) :=
      mul_le_mul_of_nonneg_left h5 hC₁0.le
    have a3 := mul_le_mul_of_nonneg_left h7 hθ0
    have a4 : v * (C₁ * IΨ + θ * ∑ i ∈ Finset.range j, clockStep gr i *
        ∫ ω, transEnergy (e'.nodeS ω i) ∂e'.gridLaw hν gr) ≤
        v * (C₁ * (aC * CP * (e'.N : ℝ) ^ 2 + Iy) + θ * (D + 2 * e'.m * Gd * T * h₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) hv0.le
    have a5 : v * (C₁ * (aC * CP * (e'.N : ℝ) ^ 2 + Iy) + θ * (D + 2 * e'.m * Gd * T * h₀)) =
        C₁ * (aC * CP) * (v * (e'.N : ℝ) ^ 2) + C₁ * (v * Iy) + θ * v * D +
          θ * v * (2 * e'.m * Gd * T) * h₀ := by ring
    rw [a5, hvN, mul_one] at a4
    linarith
  set εH := e'.retainExcess hν gr Bs G k j H with hεH
  set I0 := ∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
    ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law with hI0
  set aε : ℝ := Bs ^ (-50 : ℝ) + ε + Real.exp (-T) with haε
  set E : ℝ := Real.exp (-(cX * Real.sqrt CH / 2 * DH)) with hE
  have hY' : v * Iy ≤ εH + I0 + CP * aε * v * D + η / (2 * C₁) := by
    rw [← h6]; exact hYavg
  have hεH0 : 0 ≤ εH := by
    rw [hεH]
    unfold Experiment.retainExcess Experiment.cAvg
    exact mul_nonneg hv0.le (integral_nonneg fun y => integral_nonneg fun ω => by
      simp only [Set.indicator_univ]; exact le_max_left _ _)
  have hI00 : 0 ≤ I0 := integral_nonneg fun w => by
    unfold cNorm1
    exact mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hT0.le fun s hs =>
    aa_mean_nonneg e' (fun w B y => aa_trans_nonneg _) hs.1
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have haCE : aC * CP = 2 * CP / cX * E := by
    have : cX * t / 2 = cX * Real.sqrt CH / 2 * DH := by rw [ht]; ring
    rw [haC, hE, this]; ring
  have hCη : C₁ * (η / (2 * C₁)) = η / 2 := by field_simp
  set C : ℝ := C₁ * (1 + 2 * CP / cX + CP) + 1 with hC
  have hq : 0 ≤ 2 * CP / cX := by positivity
  have hq2 : 0 ≤ C₁ * CP := mul_nonneg hC₁0.le hCP.le
  have hq3 : 0 ≤ C₁ * (2 * CP / cX) := mul_nonneg hC₁0.le hq
  have hCx : C = C₁ + C₁ * (2 * CP / cX) + C₁ * CP + 1 := by rw [hC]; ring
  have k1 : C₁ * (2 * CP / cX) * E ≤ C * E :=
    mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hE0
  have k2 : C₁ * εH ≤ C * εH :=
    mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hεH0
  have k3 : C₁ * I0 ≤ C * I0 :=
    mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hI00
  have k4 : C₁ * (CP * aε * v * D) + θ * v * D ≤ C * (aε * v * D) := by
    by_cases hcase : 0 ≤ ε + Real.exp (-T)
    · have hθa : θ ≤ aε := by
        have : θ ≤ Bs ^ (-50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBs (by norm_num)
        rw [haε]; linarith
      have hP0 : 0 ≤ aε * v * D := mul_nonneg (mul_nonneg (by linarith) hv0.le) hD0
      have h1 : θ * v * D ≤ aε * v * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθa hv0.le) hD0
      have h2 : (C₁ * CP + 1) * (aε * v * D) ≤ C * (aε * v * D) :=
        mul_le_mul_of_nonneg_right (by rw [hCx]; linarith) hP0
      have e4 : C₁ * (CP * aε * v * D) = C₁ * CP * (aε * v * D) := by ring
      have e5 : (C₁ * CP + 1) * (aε * v * D) = C₁ * CP * (aε * v * D) + aε * v * D := by ring
      linarith
    · have hε : ε < 0 := by linarith [Real.exp_pos (-T)]
      have hD' : D = 0 := aa_energy_zero hT0.le hincp hε
      rw [hD']
      simp
  change (∑ i ∈ Finset.range j, clockStep gr i * (v *
      ∫ ω, F (e'.nodeS ω i) ∂e'.gridLaw hν gr)) ≤ C * (εH + E + I0 + aε * v * D) + η
  rw [hLHS]
  have e1 : C * (εH + E + I0 + aε * v * D) = C * εH + C * E + C * I0 + C * (aε * v * D) := by
    ring
  have e2 : C₁ * (εH + I0 + CP * aε * v * D + η / (2 * C₁)) =
      C₁ * εH + C₁ * I0 + C₁ * (CP * aε * v * D) + C₁ * (η / (2 * C₁)) := by ring
  have h3 := mul_le_mul_of_nonneg_left hY' hC₁0.le
  rw [e2, hCη] at h3
  have e3 : C₁ * (aC * CP) = C₁ * (2 * CP / cX) * E := by rw [haCE]; ring
  rw [e1]
  linarith

end Anderson2D.Variation
