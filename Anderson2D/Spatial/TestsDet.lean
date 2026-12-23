module

public import Anderson2D.Spatial.Tests
public import Anderson2D.Spatial.Endpoint
public import Anderson2D.Spatial.ActionEpoch
public import Anderson2D.Spatial.FormEquiv
public import Anderson2D.Spatial.Interp
public import Anderson2D.Spatial.TestsDetSteps

/-!
# The deterministic estimate of the martingale term on the node grid

The deterministic estimate of §6.2.4 for the martingale term `𝔐_t(w, z)` of a node track, from
the step decomposition, the drift bounds, the pieces and the bounded tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

/-- The deterministic estimate of §6.2.4 on the node grid: for a track with the
decomposition `𝓛⁻_{j+1} − 𝓛_j + Δ_j𝓛_jΓ_j⁻¹𝓛_j = Δ_jℛ_j + M_j + e_j` at the steps before `k`,
the drift bounds of `ℛ`, symmetric increments `M_j` with zero row sums, pieces and bounded tests,
at every node `0 < t ≤ k` and for all admissible paths
`|𝔐_t(w, z)| ≤ C_*(√v(Z_op + √K) + r_row√N_e + r_smN_e + √δ(s_t − s_0) + N_g⁸∑|e|)√(A_t(w)A_t(z))`,
with `δ` the largest step (at most `1`), lower masses `N_g^{−8}`, the level-zero side `l/2^{nd}`
in `[ℓ_{s_0}, 2ℓ_{s_0})` and at most `N_mul` pieces in each epoch; `η₀, Λ₀` depend on the basic
data and `d₀`, and `C_*` also on `C_disp` and `N_mul`. -/
theorem spatial_testsDet (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin)
    (hd₀ : 0 < d₀) :
    ∃ η₀ Λ₀ : ℝ, 0 < η₀ ∧ 0 < Λ₀ ∧ ∀ Cdisp : ℝ, 0 < Cdisp → ∀ Nmul : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ v rrow rsm δ Ng Zop K : ℝ) (lam : ℕ → ℝ)
      (k nd Ne : ℕ) (u ep : ℕ → ℕ) (Rm M ee : ℕ → Matrix (Site l) (Site l) ℝ)
      (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ)
      (Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η →
      (η ≤ η₀ ∨ (T.ret = ∅ ∧ η ≤ 1 / 4)) → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k →
      0 ≤ v → 0 ≤ rrow → 0 ≤ rsm → 0 ≤ Zop → 0 ≤ K → (l : ℝ) ^ 2 ≤ Ng →
      (∀ j < k, T.s (j + 1) - T.s j ≤ δ) → (∀ j < k, ∀ a, Ng ^ (-8 : ℝ) ≤ (T.dat j).c a) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      (∀ j < k, (T.pre (j + 1)).Lap - (T.dat j).Lap +
          (T.s (j + 1) - T.s j) • ((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) =
        (T.s (j + 1) - T.s j) • Rm j + M j + ee j) →
      (∀ j < k, DriftBounds T m κm κp rrow rsm Cdisp (Rm j) j) →
      (∀ j < k, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0) →
      PieceSched T m nd u ep Ne k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ nd → (l : ℝ) / 2 ^ nd < 2 * ellAt m (T.s 0) →
      (∀ e : ℕ, ((Finset.range Ne).filter (fun J => ep J = e)).card ≤ Nmul) →
      TestBounds T M nd u ep Ne v Zop Zsc Zve →
      TestK nd ep Ne Zsc Zve K →
      ∀ t, 0 < t → t ≤ k → ∀ w z, T.Admissible t w → T.Admissible t z →
        |T.gridMart t w z| ≤
          C * (Real.sqrt v * (Zop + Real.sqrt K) + rrow * Real.sqrt Ne + rsm * Ne +
            Real.sqrt δ * (T.s t - T.s 0) +
            Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b|) *
          Real.sqrt (T.action t w * T.action t z) := by
  classical
  obtain ⟨CA, ηA, ΛA, hCA, hηA, hΛA, hAB⟩ :=
    spatial_actionBound κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨CP, hCP, hpath⟩ := testsDetSteps_path κm κp mlo mhi bin hκ hm hb.1
  obtain ⟨Co, hCo, hosc⟩ := interp_node_osc
  have hmhi : 0 ≤ mhi := hm.1.le.trans hm.2
  have hlog := testsDetSteps_log2
  refine ⟨min ηA (1 / 4), ΛA, lt_min hηA (by norm_num), hΛA, fun Cdisp hCd Nmul => ?_⟩
  set c4 : ℝ := 768 * (Nmul : ℝ) * CA + 3072 * mhi * Nmul * CP + 512 * Real.log 2 with hc4
  set X : ℝ := Real.sqrt (18 * c4 * CP) + Real.sqrt (18 * Nmul) * CP with hX
  set KM : ℝ := 3 * c4 + 2 * Co * X with hKM
  set K1 : ℝ := 6 * CA + 4 * Real.sqrt mhi * Real.sqrt CP * Real.sqrt (6 * CA) with hK1
  set K2 : ℝ := 4 * CP with hK2
  set K3 : ℝ := 4 * (2 * Real.sqrt (2 * CA) + Real.sqrt (Cdisp * mhi) * Real.sqrt CP) + 4
    with hK3
  set K4 : ℝ := (2 * Real.sqrt (2 * CA) + 8 * Real.sqrt CP) ^ 2 with hK4
  have hc40 : 0 ≤ c4 := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hKM0 : 0 ≤ KM := by positivity
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  have hK40 : 0 ≤ K4 := by positivity
  refine ⟨KM + K1 + K2 + K3 + K4 + 1, by positivity, ?_⟩
  intro l _ T m η Λ v rrow rsm δ Ng Zop K lam k nd Ne u ep Rm M ee Zsc Zve hcons hk hs hB hη0
    hηor hmd hΛ0 hΛ hRet hv hrr hrs hZop hK0 hNg hδ hcN hmesh1 hdec hDB hMs hPS hn1 hn2 hNm hTB
    hTK t ht htk w z hw hz
  -- the hypotheses up to node `t`
  have hs_t : ∀ j < t, T.s j < T.s (j + 1) := fun j hj => hs j (lt_of_lt_of_le hj htk)
  have hmesh_t : ∀ j < t, T.s (j + 1) - T.s j ≤ 1 := fun j hj =>
    hmesh1 j (lt_of_lt_of_le hj htk)
  have hB_t := testsDetSteps_basic_le T hs htk hB
  have hmd_t : T.MassDrift η t := fun v' u' h1 h2 h3 => hmd v' u' h1 (h2.trans htk) h3
  have hRet_t := testsDetSteps_returns_le T htk hRet
  have hη4 : η ≤ 1 / 4 := by
    rcases hηor with h | h
    · exact h.trans (min_le_right _ _)
    · exact h.2
  have hηor' : η ≤ ηA ∨ (T.ret = ∅ ∧ η ≤ 1 / 4) := by
    rcases hηor with h | h
    · exact Or.inl (h.trans (min_le_left _ _))
    · exact Or.inr h
  have hAw := (hAB l T m η Λ lam t nd hcons ht hs_t hmesh_t hB_t hη0 hηor' hmd_t hΛ0 hΛ hRet_t
    hn1 hn2 w hw).1
  have hAz := (hAB l T m η Λ lam t nd hcons ht hs_t hmesh_t hB_t hη0 hηor' hmd_t hΛ0 hΛ hRet_t
    hn1 hn2 z hz).1
  obtain ⟨hAw0, hperw, hΔw, hαw, hSw, hGw⟩ := hpath l T m Bin J0 J60 η CA t nd w hcons ht hs_t
    hmesh_t hB_t hη4 hmd_t hn1 hn2 hw hCA.le hAw
  obtain ⟨hAz0, hperz, hΔz, hαz, hSz, hGz⟩ := hpath l T m Bin J0 J60 η CA t nd z hcons ht hs_t
    hmesh_t hB_t hη4 hmd_t hn1 hn2 hz hCA.le hAz
  have hc : ∀ j ≤ t, ∀ a, 0 < (T.dat j).c a := fun j hj => (hB_t.1 j hj).1.1
  -- the action splits into the energy and the step energies
  have hHle : ∀ y : ℕ → ℝ → Site l → ℝ,
      ∑ p ∈ T.pieceStarts t, (T.pieceHsq t nd p y + T.pieceQsq t p y) ≤ CA * T.action t y →
      ∑ p ∈ T.pieceStarts t, T.pieceHsq t nd p y ≤ CA * T.action t y := fun y h => by
    refine le_trans (Finset.sum_le_sum fun p hp => le_add_of_nonneg_right ?_) h
    have hpt := ((testsDetSteps_mem_starts T).1 hp).1
    refine Finset.sum_nonneg fun j hj => ?_
    have hjt := ((testsDetSteps_mem_steps T).1 hj).1
    exact intervalIntegral.integral_nonneg (hs_t j hjt).le fun x _ =>
      Finset.sum_nonneg fun a _ => mul_nonneg (hc p hpt.le a).le (sq_nonneg _)
  have hIle : ∀ y : ℕ → ℝ → Site l → ℝ,
      ∑ j ∈ Finset.range t, testsDetSteps_I T j y ≤ T.action t y := fun y => by
    obtain ⟨-, he⟩ := testsDetSteps_action T hs_t (fun j hj => hc j hj.le) y
    have := testsDetSteps_energy_nonneg T hB_t hb.1 (y 0 (T.s 0))
    rw [← he]
    exact le_add_of_nonneg_left this
  have hI0 : ∀ y : ℕ → ℝ → Site l → ℝ, ∀ j < t, 0 ≤ testsDetSteps_I T j y := fun y j hj =>
    (testsDetSteps_action T hs_t (fun j hj => hc j hj.le) y).1 j hj
  -- the martingale part
  have hmart := testsDetSteps_martSum T hcons M ⟨hκ.2.1, hκ.2.2⟩ hs_t hB_t hmd_t hη4 hn1 hn2
    hPS htk hmhi hTB hK0 hTK hNm hMs hosc hCo.le hZop hCA.le hCP.le hAw0 hAz0 w z hw hz
    (hHle w hAw) (hHle z hAz) hSw hSz hGw hGz (hIle w) (hIle z)
  -- the cell weights of the epoch fields
  choose! αw hαw0 hαwb hαws using hαw
  choose! αz hαz0 hαzb hαzs using hαz
  -- the steps
  set Aw := T.action t w with hAwd
  set Az := T.action t z with hAzd
  have hstep : ∀ j < t,
      |w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
        (∫ u in T.s j..T.s (j + 1),
          w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)) -
        w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))| ≤ _ := fun j hj => by
    have hjk : j < k := lt_of_lt_of_le hj htk
    obtain ⟨-, hℓ, -, -, -, -, hG, -⟩ := testsDetSteps_setup (n := nd) T ⟨hκ.2.1, hκ.2.2⟩ hs_t
      hB_t hn1 hn2 hj.le
    exact testsDetSteps_step T (hB.1 j hjk.le).1 (hB.1 (j + 1) hjk).2 (hs_t j hj) (Rm j) (M j)
      (ee j) (hdec j hjk) (hDB j hjk) hrr hCd.le (hMs j hjk).1 (hMs j hjk).2 hmhi
      (interpGrid l nd (T.epoch j)) hG (fun I => (hB_t.2.1 j hj.le _ hG I).2.1) hℓ hNg
      (hcN j hjk) (w j) (z j) (hw.1 j hj) (hz.1 j hj)
      (T.epochField nd (T.epoch j) (w 0 (T.s 0))) (T.epochField nd (T.epoch j) (z 0 (T.s 0)))
      (αw j) (αz j) (hαw0 j hj) (hαz0 j hj) (hαwb j hj) (hαzb j hj) rfl rfl rfl rfl
  -- the time of the schedule
  have hN1 : (1 : ℝ) ≤ Ne := by
    have hne : Ne ≠ 0 := by
      rintro rfl
      have h1 := hPS.2.2.2.1
      rw [hPS.2.1] at h1
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  have hsum : ∑ j ∈ Finset.range t, (T.s (j + 1) - T.s j) = T.s t - T.s 0 :=
    Finset.sum_range_sub T.s t
  have hl2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).2 (by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith)
  have hStime : T.s t - T.s 0 ≤ 4 * (Ne : ℝ) := by
    rw [← hsum, testsDetSteps_partition u Ne t hPS.2.1 hPS.2.2.1 (htk.trans hPS.2.2.2.1)]
    calc ∑ J ∈ Finset.range Ne, ∑ j ∈ Finset.Ico (min (u J) t) (min (u (J + 1)) t),
          (T.s (j + 1) - T.s j) ≤ ∑ J ∈ Finset.range Ne, (4 : ℝ) :=
          Finset.sum_le_sum fun J hJ => by
            by_cases hpq : min (u J) t < min (u (J + 1)) t
            · have hut : u J < t := by
                by_contra h
                rw [min_eq_right (not_lt.1 h)] at hpq
                exact absurd (lt_of_lt_of_le hpq (min_le_right _ _)) (lt_irrefl _)
              rw [Finset.sum_Ico_eq_sub _ hpq.le, Finset.sum_range_sub, Finset.sum_range_sub]
              obtain ⟨-, hsch⟩ := testsDetSteps_sched T ⟨hκ.2.1, hκ.2.2⟩ hs_t hB_t hn1 hn2 hPS
                htk (Finset.mem_range.1 hJ)
              have hpq' : u J < min (u (J + 1)) t := by rwa [min_eq_left hut.le] at hpq
              have h1 := (hsch (min (u (J + 1)) t) hpq'.le le_rfl).1
              rw [min_eq_left hut.le]
              linarith
            · rw [Finset.Ico_eq_empty hpq, Finset.sum_empty]; norm_num
      _ = 4 * Ne := by simp [mul_comm]
  -- the sum over the steps
  have hSS := testsDetSteps_stepSum (Ng := Ng) (mhi := mhi) (Cdisp := Cdisp) t
    (fun j => T.s (j + 1) - T.s j)
    (fun j => Real.sqrt (∑ s, (T.dat j).c s *
      (w j (T.s (j + 1)) s - T.epochField nd (T.epoch j) (w 0 (T.s 0)) s) ^ 2))
    (fun j => Real.sqrt (∑ s, (T.dat j).c s *
      (z j (T.s (j + 1)) s - T.epochField nd (T.epoch j) (z 0 (T.s 0)) s) ^ 2))
    (fun j => Real.sqrt (∑ I, αw j I ^ 2)) (fun j => Real.sqrt (∑ I, αz j I ^ 2))
    (fun j => ∑ a, ∑ b, |ee j a b|) (fun j => testsDetSteps_I T j w)
    (fun j => testsDetSteps_I T j z) hrr hrs hCA.le hCP.le hAw0 hAz0
    (fun j hj => (sub_pos.2 (hs_t j hj)).le) (fun j hj => hδ j (lt_of_lt_of_le hj htk))
    hmesh_t hsum hStime hN1 (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun j hj => by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hperw j hj _ ⟨(hs_t j hj).le, le_rfl⟩))
    (fun j hj => by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hperz j hj _ ⟨(hs_t j hj).le, le_rfl⟩))
    (fun j hj => by
      rw [← Real.sqrt_mul hCP.le]
      exact Real.sqrt_le_sqrt (hαws j hj))
    (fun j hj => by
      rw [← Real.sqrt_mul hCP.le]
      exact Real.sqrt_le_sqrt (hαzs j hj))
    (by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj => ?_) hΔw
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg
        (hc j (Finset.mem_range.1 hj).le a).le (sq_nonneg _))])
    (by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj => ?_) hΔz
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg
        (hc j (Finset.mem_range.1 hj).le a).le (sq_nonneg _))])
    (hI0 w) (hI0 z) (hIle w) (hIle z)
    (fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
  rw [← hK1, ← hK2, ← hK3, ← hK4] at hSS
  have hsteps := (Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.1 hj)).trans hSS
  -- the node pairing
  have hgrid : T.gridMart t w z =
      (∑ j ∈ Finset.range t, w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))) +
      ∑ j ∈ Finset.range t,
        (w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
          (∫ u in T.s j..T.s (j + 1),
            w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)) -
          w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))) := by
    rw [← Finset.sum_add_distrib]
    unfold Track.gridMart
    exact Finset.sum_congr rfl fun j _ => by ring
  have habs := abs_add_le (∑ j ∈ Finset.range t, w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1))))
    (∑ j ∈ Finset.range t,
        (w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
          (∫ u in T.s j..T.s (j + 1),
            w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)) -
          w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1)))))
  have habs2 := Finset.abs_sum_le_sum_abs (fun j =>
        (w j (T.s (j + 1)) ⬝ᵥ (((T.pre (j + 1)).Lap - (T.dat j).Lap) *ᵥ z j (T.s (j + 1))) +
          (∫ u in T.s j..T.s (j + 1),
            w j u ⬝ᵥ (((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) *ᵥ z j u)) -
          w j (T.s (j + 1)) ⬝ᵥ (M j *ᵥ z j (T.s (j + 1))))) (Finset.range t)
  -- assembly
  rw [hgrid, Real.sqrt_mul hAw0]
  set Q := Real.sqrt Aw * Real.sqrt Az with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hsv := Real.sqrt_nonneg v
  have hsK := Real.sqrt_nonneg K
  have hsN := Real.sqrt_nonneg (Ne : ℝ)
  have hsδ := Real.sqrt_nonneg δ
  have hS0 : 0 ≤ T.s t - T.s 0 := by
    rw [← hsum]; exact Finset.sum_nonneg fun j hj => (sub_pos.2 (hs_t j
      (Finset.mem_range.1 hj))).le
  have hE0 : 0 ≤ ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b| :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      abs_nonneg _
  have hNg8 : 0 ≤ Ng ^ 8 := by positivity
  have hM1 : Real.sqrt v * (3 * Zop * c4 + 2 * Co * Real.sqrt K * X) ≤
      KM * (Real.sqrt v * (Zop + Real.sqrt K)) := by
    have h1 : 3 * Zop * c4 + 2 * Co * Real.sqrt K * X ≤ KM * (Zop + Real.sqrt K) := by
      have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hc40) hsK
      have h4 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCo.le) hX0) hZop
      rw [hKM]; linarith only [h3, h4]
    linarith only [mul_le_mul_of_nonneg_left h1 hsv]
  have hM2 := mul_le_mul_of_nonneg_right hM1 hQ0
  have x0 : 0 ≤ Real.sqrt v * (Zop + Real.sqrt K) := by positivity
  have x1 : 0 ≤ rrow * Real.sqrt Ne := by positivity
  have x2 : 0 ≤ rsm * Ne := by positivity
  have x3 : 0 ≤ Real.sqrt δ * (T.s t - T.s 0) := by positivity
  have x4 : 0 ≤ Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b| := by positivity
  have F : KM * (Real.sqrt v * (Zop + Real.sqrt K)) + K1 * (rrow * Real.sqrt Ne) +
      K2 * (rsm * Ne) + K3 * (Real.sqrt δ * (T.s t - T.s 0)) +
      K4 * (Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b|) ≤
      (KM + K1 + K2 + K3 + K4 + 1) * (Real.sqrt v * (Zop + Real.sqrt K) + rrow * Real.sqrt Ne +
        rsm * Ne + Real.sqrt δ * (T.s t - T.s 0) +
        Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b|) := by
    linarith only [mul_nonneg (by positivity : 0 ≤ K1 + K2 + K3 + K4 + 1) x0,
      mul_nonneg (by positivity : 0 ≤ KM + K2 + K3 + K4 + 1) x1,
      mul_nonneg (by positivity : 0 ≤ KM + K1 + K3 + K4 + 1) x2,
      mul_nonneg (by positivity : 0 ≤ KM + K1 + K2 + K4 + 1) x3,
      mul_nonneg (by positivity : 0 ≤ KM + K1 + K2 + K3 + 1) x4]
  have F2 := mul_le_mul_of_nonneg_right F hQ0
  have eS : (rrow * K1 * Real.sqrt Ne + rsm * K2 * Ne + Real.sqrt δ * (T.s t - T.s 0) * K3 +
      Ng ^ 8 * (∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b|) * K4) * Q =
      (K1 * (rrow * Real.sqrt Ne) + K2 * (rsm * Ne) + K3 * (Real.sqrt δ * (T.s t - T.s 0)) +
        K4 * (Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j a b|)) * Q := by ring
  have eM : Real.sqrt v * (3 * Zop * c4 + 2 * Co * Real.sqrt K * X) * Q =
      Real.sqrt v * (3 * Zop * c4 + 2 * Co * Real.sqrt K * X) * Q := rfl
  rw [eS] at hsteps
  linarith only [habs, habs2, hsteps, hmart, hM2, F2]


end Anderson2D.Spatial
