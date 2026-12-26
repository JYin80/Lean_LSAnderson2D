module

public import AndersonEdge.Leg.Theorem
public import AndersonEdge.Native.Interval

/-!
# Continuation on the physical lattice

§24.1 [sub:native-legs-1]: Proposition 17 [pr:continuation] with `p = T` and the joint failure
`e^{−aT}`, the bound (24.2) [eq:G60], the field on the first `20 log u` after the start, and the cap
at a return.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace AndersonEdge

section Lemmas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The sizes of an interval at the smallness `ε` and the threshold `N₀` give the sizes at a larger
smallness and a lower threshold. -/
private lemma continue_adm_mono [∀ k, MeasurableSpace (Ωs k)] {c : LegLow}
    {ε ε' N0 N0' AF Dt : ℝ} {L : Leg l n Ωs} (he : ε ≤ ε') (hN : N0' ≤ N0)
    (h : L.Adm c ε N0 AF Dt) : L.Adm c ε' N0' AF Dt := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  have hp := mul_le_mul_of_nonneg_right he (zero_le_one.trans h.one_le_p)
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with
    grid := ⟨g1, g2, g3, hN.trans g4, g5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right he hu)
    log_small := h.log_small.trans hp
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans hp⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans hp⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans he⟩ }

/-- The union of the conditional failure and of the complement of `𝓗`: two failures `e^{−(a+1)T}`
are at most `e^{−aT}` for `T ≥ 1`. -/
private lemma continue_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A Hv F : Set Ω} {a p T u : ℝ} (h1 : CondFailP μ p A (Hv ∩ F) (a + 1))
    (h2 : μ Hvᶜ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * u)))) (hp : p = T) (hT : 1 ≤ T)
    (hu : T ≤ u) (ha : 0 ≤ a) : μ (A ∩ F) ≤ ENNReal.ofReal (Real.exp (-(a * T))) := by
  have hsub : A ∩ F ⊆ A ∩ (Hv ∩ F) ∪ Hvᶜ := fun ω hω => by
    by_cases h : ω ∈ Hv
    · exact Or.inl ⟨hω.1, h, hω.2⟩
    · exact Or.inr h
  have h3 : μ (A ∩ (Hv ∩ F)) ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T))) := by
    unfold CondFailP at h1
    rw [hp] at h1
    exact h1.trans (mul_le_of_le_one_right' prob_le_one)
  have h4 : μ Hvᶜ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T))) :=
    h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by gcongr))))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h3 h4).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have e : Real.exp (-(a * T)) = Real.exp T * Real.exp (-((a + 1) * T)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, ← two_mul]
  exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le

end Lemmas

/-- Proposition 17 [pr:continuation] with both kinds of conclusions at every node for one and the
same stop: the conclusions `LegGood` and the tests `Leg.NodeOK` of the common stop. -/
theorem leg_continuation_tests (c : LegLow) (hc : c.Ok) (q : ℝ) (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ c.low, j < k) ∧
    ∀ Ck : ℝ, ∃ (S : LegStop) (Ch : ℝ), S.gp.q = q ∧ S.k = k ∧ S.Ok c.low ∧
    ∀ D : ℝ, 0 < D → ∃ CD ε : ℝ, 0 < CD ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs),
        L.gp = S.gp → L.Adm c ε N0 AF D → L.Low c → L.High k Ck →
        L.Cmp (insert (2 * k) c.low) (L.tau c S) →
        CondFailP (gridMeasure P) L.p L.A
          (L.Hev ∩ {ω | ∃ j ≤ L.nT, ¬ (LegGood c O q k Ch CD L ω j ∧ L.NodeOK c S ω j)}) D :=
  leg_continuation c hc q hq

/-- The conclusion of §24.1 [sub:native-legs-1] on `[r, t]`: for every `a > 0`, except for a joint
failure `e^{−aT}`, all conclusions of Proposition 17 [pr:continuation] hold at every node. The bound
is the conditional one with `D = a + 1`, integrated over the histories, plus the unconditional
`P(𝓗ᶜ)`. One statement for the signed blocks and for the marks. -/
theorem native_continuation (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 160 ≤ B) (c : LegLow) (hc : c.Ok) (q : ℝ)
    (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ c.low, j < k) ∧
    ∀ Ck : ℝ, ∃ (S : LegStop) (Ch Cb : ℝ), S.gp.q = q ∧ S.k = k ∧ S.Ok c.low ∧ 0 < Cb ∧
    ∀ a : ℝ, 0 < a → ∃ CD ε : ℝ, 0 < CD ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (h T r σ : ℝ) (n₀ : ℕ) (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
        (D : GridSpace (Site l) n Ωs → Site l → ℝ), L.OnNative κ B ε h T r σ n₀ U D →
        L.gp = S.gp → L.Adm c ε N0 AF (a + 1) → L.Low c → L.High k Ck →
        Cb * Real.log L.uSize ≤ L.bs →
        gridMeasure P (L.A ∩
            {ω | ∃ j ≤ L.nT, ¬ (LegGood c O q k Ch CD L ω j ∧ L.NodeOK c S ω j)}) ≤
          ENNReal.ofReal (Real.exp (-(a * T))) := by
  obtain ⟨O, hO, H⟩ := leg_continuation_tests c hc q hq
  refine ⟨O, hO, fun kmin => ?_⟩
  obtain ⟨k, hk, hk6, hlow, H⟩ := H kmin
  refine ⟨k, hk, hk6, hlow, fun Ck => ?_⟩
  obtain ⟨S, Ch, hSq, hSk, hS, H⟩ := H Ck
  obtain ⟨Cb, ε₁, hCb, hε₁, A₁, HC⟩ := onNative_cmp κ B hκ hB c hc S hS Ck
  refine ⟨S, Ch, Cb, hSq, hSk, hS, hCb, fun a ha => ?_⟩
  obtain ⟨CD, ε₂, hCD, hε₂, A₂, H⟩ := H (a + 1) (by linarith)
  obtain ⟨ε₃, hε₃, HS⟩ := natScale_sizes
  obtain ⟨u₀, HE⟩ := natEvent_prob κ (a + 1) hκ (by linarith)
  obtain ⟨ε, h0, e1, e2, e3, e4, e5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ 1 ∧
      u₀ ≤ 1 / ε := by
    obtain ⟨M, hM⟩ : ∃ M, M = max 1 u₀ := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := hM ▸ le_max_left _ _
    have hM0 : 0 < M := by linarith
    refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / M)), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((div_le_one hM0).2 hM1)
    · have h1 : min (min ε₁ ε₂) (min ε₃ (1 / M)) ≤ 1 / M :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 := one_div_le_one_div_of_le (by positivity) h1
      rw [one_div_one_div] at h2
      exact (hM ▸ le_max_right 1 u₀).trans h2
  refine ⟨CD, ε, hCD, h0, max A₁ A₂, fun AF hAF => ?_⟩
  obtain ⟨N₁, HC⟩ := HC AF ((le_max_left _ _).trans hAF)
  obtain ⟨N₂, H⟩ := H AF ((le_max_right _ _).trans hAF)
  refine ⟨max N₁ N₂, ?_⟩
  intro l _ n Ωs _ P _ L h T r σ n₀ U D hL hgp hadm hlow' hhigh hbs
  have hu1 : 1 ≤ L.uSize := hL.scale.base.size
  have hp1 : 1 ≤ T := by rw [← hL.clock]; exact hadm.one_le_p
  -- the comparison and the conditional bound
  have hcmp := HC l n Ωs L h T r σ (a + 1) n₀ U D (interval_onNative_mono h0 e1 hL) hgp
    (continue_adm_mono e1 (le_max_left _ _) hadm) hlow' (by rw [hSk]; exact hhigh) hbs
  rw [hSk] at hcmp
  have h1 := H l n Ωs P L hgp (continue_adm_mono e2 (le_max_right _ _) hadm) hlow' hhigh hcmp
  -- the event of the native potential
  have hT : T ≤ L.uSize := hL.scale.clock.trans (mul_le_of_le_one_left (by linarith) e4)
  have hlog : Real.log l ≤ 14 * L.uSize :=
    (HS l L.uSize h L.E T 0 (hL.scale.mono h0 e3 (by linarith)) le_rfl (by linarith)).2.2.2.2.2.2
  have h2 := HE l L.uSize h L.E (e5.trans hL.scale.large) hL.scale.base hlog n L.g n₀ Ωs P
    (hL.prefix_time.1.trans ((Nat.le_add_right _ _).trans hL.last.1)) hL.prefix_time.2
  have hγ : 1 / L.uSize = L.γ := by unfold Leg.uSize; exact one_div_one_div _
  rw [hγ, ← hL.event] at h2
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  exact continue_union h1 h2 hL.clock hp1 hT ha.le

end AndersonEdge
