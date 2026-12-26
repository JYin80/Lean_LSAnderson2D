module

public import AndersonEdge.Common.Runs
public import Anderson2D.Native.Energy

/-!
# One grid for Proposition 22 and for the current

§53.2: a grid of the physical path from the native potential zero, with the coins
of the marks at the node `i` and the seeds of §25.2 at their own node.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace AndersonEdge.Incoming

/-- The nodes and the extra laws of §53.2: the physical times `0 < i < T` at the
nodes `k₀ < k₁` and at the last node, the native potential zero at the time zero, and independent
uniform coins at the time `i`. -/
structure EnergyGrid {L n : ℕ} [NeZero L] (u h : ℝ) (g : GridNodes n)
    (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) (k₀ k₁ : Fin (n + 1)) : Prop where
  /-- The order of the nodes. -/
  lt : k₀ < k₁
  /-- The physical time zero. -/
  start : physTime g h k₀ = 0
  /-- The time `i`. -/
  mark : physTime g h k₁ = markT u
  /-- The time `T`. -/
  last : physTime g h n = upT u
  /-- The potential starts from zero. -/
  seed : P k₀ = Measure.dirac 0
  /-- The coins of the marks. -/
  coin : P k₁ = Measure.pi fun _ : Site L => unifLaw (1 / 2)

/-! ### The grid -/

/-- The clock of §53.2 in the range of Proposition 22 [pr:common]: `0 < 60 log u < i ≤ T` and
`u ≤ L²`. -/
private theorem energyGrid_rows {L : ℕ} [NeZero L] {ε u h E : ℝ} (hε : ε ≤ 1 / 100)
    (hs : NatScale ε L u h E (upT u)) :
    0 < 60 * Real.log u ∧ 60 * Real.log u < markT u ∧ markT u ≤ upT u ∧ u ≤ (L : ℝ) ^ 2 := by
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT : 0 < upT u := by
    unfold upT
    positivity
  have hε0 : 0 < ε := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hu0.le
    linarith [hs.clock]
  have hu100 : 100 ≤ u := by
    have h1 : (100 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    exact h1.trans hs.large
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = u ^ (0.1 : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hu0 _
  have h10 : w ^ 10 = u := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have h9 : upT u = 32 * w ^ 9 := by
    rw [upT, hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have hw3200 : 3200 ≤ w := by
    have h1 : 32 * w ^ 9 ≤ 1 / 100 * w ^ 10 := by
      rw [← h9, h10]
      exact hs.clock.trans (mul_le_mul_of_nonneg_right hε hu0.le)
    have h2 : w ^ 10 = w ^ 9 * w := pow_succ w 9
    have h3 : 0 < w ^ 9 := pow_pos hw0 _
    nlinarith
  have hlog1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hlogw : Real.log u ≤ 10 * w := by
    rw [← h10, Real.log_pow]
    push_cast
    linarith [Real.log_le_self hw0.le]
  have h60 : 60 * Real.log u ^ 2 < upT u := by
    have h1 : Real.log u ^ 2 ≤ (10 * w) ^ 2 := pow_le_pow_left₀ (by linarith) hlogw 2
    have h2 : (3200 : ℝ) ^ 7 ≤ w ^ 7 := pow_le_pow_left₀ (by norm_num) hw3200 7
    have h3 : (10 * w) ^ 2 = 100 * w ^ 2 := by ring
    have h4 : w ^ 9 = w ^ 2 * w ^ 7 := by ring
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
    have h6 : 0 < w ^ 2 := pow_pos hw0 _
    rw [h9, h4]
    nlinarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · unfold markT
    rw [lt_div_iff₀ (by linarith)]
    calc 60 * Real.log u * Real.log u = 60 * Real.log u ^ 2 := by ring
      _ < upT u := h60
  · exact div_le_self hT.le hlog1
  · have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have h1 : Real.log u ≤ 4 * upT u := by
      have := mul_le_mul_of_nonneg_right hε hT.le
      linarith [hs.log_small]
    have h2 : u ≤ (L : ℝ) := by
      calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
        _ ≤ Real.exp (4 * upT u) := Real.exp_le_exp.2 h1
        _ ≤ h * L := hs.side.1
        _ ≤ 1 * L := mul_le_mul_of_nonneg_right hs.base.mesh.2 (by positivity)
        _ = L := one_mul _
    exact h2.trans (le_self_pow₀ hL1 two_ne_zero)

set_option maxHeartbeats 1000000 in
-- one proof gives all size conditions of the grid at once
/-- The grid of §25.1 [sub:common-path-1] through a finite list of times, for every `N₀, A_F, D`. -/
private theorem energyGrid_nodes {l : ℕ} [NeZero l] {γ X₂ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hl : 1 / γ ≤ (l : ℝ) ^ 2) (hX : 0 < X₂) (F : Finset ℝ) (hF : ∀ s ∈ F, 0 ≤ s ∧ s ≤ X₂)
    (N0 AF D : ℝ) :
    ∃ (n : ℕ) (g : GridNodes n) (Ng x : ℝ), GridSizes l γ g Ng x N0 AF D ∧
      gridTime g n = X₂ ∧ ∀ s ∈ F, ∃ k ≤ n, gridTime g k = s := by
  classical
  have hl0 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
    nlinarith
  obtain ⟨F', hF'⟩ : ∃ F', F' = insert 0 (insert X₂ F) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = F'.card + 2 := ⟨_, rfl⟩
  have hc0 : 2 ≤ c := by
    rw [hc]
    have := Nat.cast_nonneg (α := ℝ) F'.card
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = |2 * AF + 36| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ abs_nonneg _
  obtain ⟨b, hb⟩ : ∃ b, b = max (D + 2) (AF + 4) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (a + 3) + 2 * |b + 2| := ⟨_, rfl⟩
  have hK0 : 6 ≤ K := by
    rw [hK]
    linarith [abs_nonneg (b + 2)]
  obtain ⟨N, hN⟩ : ∃ N, N = N0 ^ 2 + (l : ℝ) ^ 2 + (2 * K) ^ 2 + 2 * c + 2 * X₂ + N0 ^ 2 + 1 :=
    ⟨_, rfl⟩
  have hNl : (l : ℝ) ^ 2 ≤ N := by rw [hN]; nlinarith [sq_nonneg N0, sq_nonneg K]
  have hN1 : 1 ≤ N := hl0.trans hNl
  have hNK : (2 * K) ^ 2 ≤ N := by rw [hN]; nlinarith [sq_nonneg N0]
  have hNe : 2 * c + 2 * X₂ ≤ N := by rw [hN]; nlinarith [sq_nonneg N0, sq_nonneg K]
  have hNN : N0 ≤ N := by rw [hN]; nlinarith [sq_nonneg (N0 - 1), sq_nonneg K]
  have hNp : 0 < N := by linarith
  have hδ : 0 < N ^ (-a) := Real.rpow_pos_of_pos hNp _
  have hδa : N ^ (-a) ≤ N ^ (-(2 * AF + 36)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [ha]; linarith [le_abs_self (2 * AF + 36)])
  obtain ⟨n, g, hg, hn1, hn, hgn, hFn⟩ := edgeDefs_grid_exists F' X₂ (N ^ (-a))
    hX hδ (by simp [hF']) (by simp [hF']) (by
      intro s hs
      rw [hF', Finset.mem_insert, Finset.mem_insert] at hs
      rcases hs with rfl | rfl | hs
      · exact ⟨le_rfl, hX.le⟩
      · exact ⟨hX.le, le_rfl⟩
      · exact hF s hs)
  have hinv : X₂ / N ^ (-a) = X₂ * N ^ a := by
    rw [Real.rpow_neg hNp.le, div_inv_eq_mul]
  have hNa : 1 ≤ N ^ a := Real.one_le_rpow hN1 ha0
  have hn2 : (n : ℝ) ≤ (c + X₂) * N ^ a := by
    rw [hinv] at hn
    rw [hc] at hc0 ⊢
    nlinarith
  have hx : truncCap (Fintype.card (Site l)) n N b ≤ Real.sqrt N := by
    refine Real.sqrt_le_sqrt ?_
    have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    have h1 : Real.log (2 * n * Fintype.card (Site l)) ≤ (a + 3) * Real.log N := by
      rw [← Real.log_rpow hNp]
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
      refine Real.log_le_log (by rw [hc]; positivity) ?_
      rw [hc]
      calc 2 * (n : ℝ) * (l : ℝ) ^ 2 ≤ 2 * ((c + X₂) * N ^ a) * N := by gcongr
        _ ≤ N * N ^ a * N := by
          nlinarith [mul_pos hNp hNp, mul_pos (Real.rpow_pos_of_pos hNp a) hNp]
        _ ≤ N ^ (a + 3) := by
          rw [Real.rpow_add hNp,
            show N ^ (3 : ℝ) = N ^ (3 : ℕ) from by exact_mod_cast Real.rpow_natCast N 3]
          have : 0 < N ^ a := Real.rpow_pos_of_pos hNp a
          nlinarith [mul_pos this hNp, mul_pos (mul_pos this hNp) hNp]
    have h2 : 2 * (b + 2) * Real.log N ≤ 2 * |b + 2| * Real.log N :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self (b + 2)]) hlogN
    have h3 : Real.log N ≤ 2 * Real.sqrt N := by
      have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hNp)
      have h5 : Real.log N = 2 * Real.log (Real.sqrt N) := by
        rw [Real.log_sqrt hNp.le]; ring
      linarith
    have h6 : 2 * K ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hNK
    have h7 := Real.mul_self_sqrt hNp.le
    calc _ ≤ K * Real.log N := by rw [hK]; linarith
      _ ≤ K * (2 * Real.sqrt N) := by gcongr
      _ ≤ Real.sqrt N * Real.sqrt N := by nlinarith [Real.sqrt_nonneg N]
      _ = N := h7
  refine ⟨n, g, N, Real.sqrt N, ⟨hγ, hγ1, hl, hNN, hNl, ?_, Real.one_le_sqrt.2 hN1, hb ▸ hx,
    ?_⟩, hgn, fun s hs => hFn s (by
      rw [hF']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))⟩
  · refine le_trans ?_ hδa
    unfold GridNodes.mesh
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ciSup_le hg
  · rw [Real.sq_sqrt hNp.le]

/-- The node with the earlier time comes first. -/
private theorem energyGrid_node_lt {n : ℕ} (g : GridNodes n) {a b : ℕ}
    (hab : gridTime g a < gridTime g b) : a < b := by
  by_contra hc
  exact absurd hab (not_lt.2 (g.strictMono.monotone
    (Fin.mk_le_mk.2 (min_le_min_right n (not_lt.1 hc)))))

/-- The order of two nodes up to the last one is the order of their times. -/
private theorem energyGrid_node_le {n : ℕ} (g : GridNodes n) {a b : ℕ} (ha : a ≤ n)
    (hab : gridTime g a ≤ gridTime g b) : a ≤ b := by
  by_contra hc
  have h1 : (⟨min b n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) <
      ⟨min a n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
    rw [Fin.mk_lt_mk]
    omega
  exact absurd hab (not_le.2 (g.strictMono h1))

/-- A grid of Proposition 22 [pr:common] through any finite list of physical times, with the laws of
`EnergyGrid`, for every `N₀` and `A_F`. -/
theorem energy_grid {L : ℕ} [NeZero L] {ε d₀ u M dd h : ℝ} (hε : ε ≤ 1 / 100)
    (hs : NatScale ε L u h (4 - dd) (upT u)) (hE : EdgeGrid u (upT u) M dd h) (hd : dd ≤ d₀)
    (Tm : Finset ℝ) (hTm : ∀ s ∈ Tm, 0 ≤ s ∧ s ≤ upT u) (N0 AF : ℝ) :
    ∃ (n : ℕ) (g : GridNodes n) (Ng x : ℝ) (k₀ k₁ : Fin (n + 1)) (kw : ℕ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) (_ : ∀ k, IsProbabilityMeasure (P k)),
      EnergyGrid u h g P k₀ k₁ ∧
        CommonGrid (Ωs := fun _ => Site L → ℝ) L ε d₀ AF 74 N0 Tm P u M dd h Ng x g k₀ kw := by
  classical
  obtain ⟨hw0, hwi, hiT, huL⟩ := energyGrid_rows hε hs
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT : 0 < upT u := by
    unfold upT
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = -(2 * Real.log h) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    have := Real.log_nonpos hs.base.mesh.1.le hs.base.mesh.2
    linarith
  have hph : ∀ (n : ℕ) (g : GridNodes n) (k : ℕ) (t : ℝ), gridTime g k = X + t →
      physTime g h k = t := fun n g k t hk => by
    unfold physTime
    linarith
  -- the times of the grid
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, F = insert X (insert (X + 60 * Real.log u)
      (insert (X + markT u) (Tm.image (X + ·)))) := ⟨_, rfl⟩
  have hFr : ∀ s ∈ F, 0 ≤ s ∧ s ≤ X + upT u := by
    intro s hs'
    rw [hF, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hs'
    rcases hs' with rfl | rfl | rfl | ⟨t, ht, rfl⟩
    · exact ⟨hX0, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · have := hTm t ht
      exact ⟨by linarith, by linarith⟩
  obtain ⟨n, g, Ng, x, hsz, hgn, hnode⟩ := energyGrid_nodes (l := L) (γ := 1 / u)
    (one_div_pos.2 hu0) ((div_le_one hu0).2 hu1) (by rwa [one_div_one_div]) (X₂ := X + upT u)
    (by linarith) F hFr N0 AF 74
  obtain ⟨k₀, hk₀, t₀⟩ := hnode X (by rw [hF]; exact Finset.mem_insert_self _ _)
  obtain ⟨kw, hkw, tw⟩ := hnode (X + 60 * Real.log u)
    (by rw [hF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨k₁, hk₁, t₁⟩ := hnode (X + markT u) (by
    rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h0w : k₀ < kw := energyGrid_node_lt g (by rw [t₀, tw]; linarith)
  have hw1 : kw < k₁ := energyGrid_node_lt g (by rw [tw, t₁]; linarith)
  -- the law of the seeds
  have hunc : ¬ Countable (Site L → ℝ) := by
    have : Uncountable (Site L → ℝ) := (Function.const_injective (α := Site L)).uncountable
    exact not_countable
  have hunc' : ¬ Countable (ℕ → ℝ) := by
    have : Uncountable (ℕ → ℝ) := (Function.const_injective (α := ℕ)).uncountable
    exact not_countable
  obtain ⟨e, -⟩ : ∃ e : (Site L → ℝ) ≃ᵐ (ℕ → ℝ), e = e :=
    ⟨PolishSpace.measurableEquivOfNotCountable hunc hunc', rfl⟩
  have hseq : IsProbabilityMeasure seqLaw := by
    unfold seqLaw
    infer_instance
  have hcoin : IsProbabilityMeasure (unifLaw (1 / 2)) := by
    have h1 : volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
      rw [Real.volume_Icc, show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num, ENNReal.ofReal_one]
    exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [h1]; exact one_ne_zero)
      (by rw [h1]; exact ENNReal.one_ne_top)
  obtain ⟨P, hP⟩ : ∃ P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ), P = fun k : Fin (n + 1) =>
      if (k : ℕ) = kw then seqLaw.map e.symm
      else if (k : ℕ) = k₁ then Measure.pi fun _ : Site L => unifLaw (1 / 2)
      else Measure.dirac 0 := ⟨_, rfl⟩
  have hPp : ∀ k, IsProbabilityMeasure (P k) := by
    intro k
    simp only [hP]
    split_ifs
    · exact (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 hseq
    · infer_instance
    · infer_instance
  have hPw : ∀ k : Fin (n + 1), (k : ℕ) = kw → P k = seqLaw.map e.symm := fun k hk => by
    rw [hP]
    exact ite_eq_left hk
  have hPc : ∀ k : Fin (n + 1), (k : ℕ) = k₁ →
      P k = Measure.pi fun _ : Site L => unifLaw (1 / 2) := fun k hk => by
    rw [hP]
    exact (ite_eq_right (hk ▸ hw1.ne')).trans (ite_eq_left hk)
  have hPs : ∀ k : Fin (n + 1), (k : ℕ) = k₀ → P k = Measure.dirac 0 := fun k hk => by
    rw [hP]
    exact (ite_eq_right (hk ▸ h0w.ne)).trans (ite_eq_right (hk ▸ (h0w.trans hw1).ne))
  have hkw' : kw < n + 1 := Nat.lt_succ_of_le hkw
  refine ⟨n, g, Ng, x, ⟨k₀, Nat.lt_succ_of_le hk₀⟩, ⟨k₁, Nat.lt_succ_of_le hk₁⟩, kw, P, hPp,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨hs, hsz, ⟨hk₀, ?_⟩, ?_⟩, ⟨hE, hd⟩, ?_, ?_⟩⟩
  · exact Fin.mk_lt_mk.2 (h0w.trans hw1)
  · exact hph n g k₀ 0 (by rw [t₀, add_zero])
  · exact hph n g k₁ _ t₁
  · exact hph n g n _ hgn
  · exact hPs _ (Fin.val_mk _)
  · exact hPc _ (Fin.val_mk _)
  · exact hph n g k₀ 0 (by rw [t₀, add_zero])
  · exact hph n g n _ hgn
  · intro s hs'
    obtain ⟨k, hk, tk⟩ := hnode (X + s) (by
      rw [hF]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨s, hs', rfl⟩))))
    refine ⟨k, hk, energyGrid_node_le g hk₀ ?_, hph n g k s tk⟩
    rw [t₀, tk]
    linarith [(hTm s hs').1]
  · refine ⟨h0w.le, hph n g kw _ tw, hkw', e, e.measurable, ?_⟩
    rw [hPw _ (Fin.val_mk _)]
    exact MeasurableEquiv.map_map_symm e

/-! ### The potential of the history -/

/-- The grid process of the history of §53.2 is the native diagonal of the grid. -/
private theorem energyGrid_process {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site L) n Ωs) (k : ℕ) (x : Site L) :
    ctGridZ g γ ω k x = gridX g γ k ω x := by
  unfold ctGridZ gridX
  have h1 : ∀ j : Fin n, (if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) * ω.2.1 j x else 0) =
      if (j : ℕ) < k then Real.sqrt (g.stepVarN γ j) * drawAt ω j x else 0 := fun j => by
    simp only [GridNodes.stepVarN, drawAt, dite_eq_left j.isLt, Fin.eta]
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Fin.sum_univ_eq_sum_range (fun m => if m < k then
      Real.sqrt (g.stepVarN γ m) * drawAt ω m x else 0) n, ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · rw [Finset.mem_filter, Finset.mem_range] at hm
    exact Finset.mem_range.2 hm.2
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm'
    have h2 : ¬ m < n := fun h => hm' ⟨h, hm⟩
    simp only [GridNodes.stepVarN, dite_eq_right h2, Real.sqrt_zero, zero_mul]

/-- The potential of the history at a node after `i`, when the potential starts from zero: the
native potential plus the correction. -/
theorem hist_pot {L n : ℕ} [NeZero L] (u : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (h0 : ω.1 k₀ = 0) (k : ℕ) :
    ctHistPot 1 (1 / u) g k₀ k₁ Φ ω k = nativeX g (1 / u) k₀ k ω +
      (Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁)).1 := by
  funext x
  have hV : ctHistVi 1 (1 / u) g k₀ k₁ ω x =
      gridX g (1 / u) k₁ ω x - gridX g (1 / u) k₀ ω x := by
    simp only [ctHistVi, h0, inv_one, one_smul, zero_add, Pi.sub_apply, energyGrid_process]
  simp only [ctHistPot, nativeX, Pi.add_apply, Pi.sub_apply, inv_one, one_smul,
    energyGrid_process]
  rw [hV]
  ring

/-! ### The Gaussian maximum estimate -/

/-- The native potential at a node, counted from the node `n₀`, is measurable. -/
private theorem energyGrid_meas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (n₀ k : ℕ) :
    Measurable fun ω : GridSpace (Site l) n Ωs => nativeX g γ n₀ k ω := by
  have h : ∀ m, Measurable fun ω : GridSpace (Site l) n Ωs => gridX g γ m ω := fun m => by
    refine Measurable.of_eval fun x => ?_
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  exact (h k).sub (h n₀)

/-- Changing the sign of the Gaussian draws of the steps `j ≥ k` preserves the law of the grid,
the symmetry of the increments of the native potential. -/
private theorem energyGrid_reflect {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) :
    MeasurePreserving (fun ω : GridSpace (Site l) n Ωs =>
      (ω.1, (fun j : Fin n => if k ≤ (j : ℕ) then -ω.2.1 j else ω.2.1 j), ω.2.2))
      (gridMeasure P) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have hneg : MeasurePreserving (fun w : Site l → ℝ => -w) (stdGauss (Site l))
      (stdGauss (Site l)) := by
    refine measurePreserving_pi _ _ (f := fun _ t => -t) fun _ => ⟨measurable_neg, ?_⟩
    rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]
  have hdraw : MeasurePreserving
      (fun (w : Fin n → Site l → ℝ) (j : Fin n) => if k ≤ (j : ℕ) then -w j else w j)
      (Measure.pi fun _ : Fin n => stdGauss (Site l))
      (Measure.pi fun _ : Fin n => stdGauss (Site l)) := by
    refine measurePreserving_pi _ _
      (f := fun (j : Fin n) (v : Site l → ℝ) => if k ≤ (j : ℕ) then -v else v) fun j => ?_
    split_ifs
    · exact hneg
    · exact MeasurePreserving.id _
  unfold gridMeasure
  exact (MeasurePreserving.id _).prod (hdraw.prod (MeasurePreserving.id _))

/-- Lévy's reflection inequality for the native potential from the node `n₀`: if the complement of
`B` is stable under midpoints, the probability that some node from `n₀` on lies in `B` is at most
twice the probability that the last node does. No factor for the number of nodes occurs. -/
private theorem energyGrid_levy {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ : ℝ) (n₀ : ℕ) {B : Set (Site l → ℝ)} (hB : MeasurableSet B)
    (hmid : ∀ X Y Z : Site l → ℝ, (∀ x, X x + Y x = 2 * Z x) → X ∉ B → Y ∉ B → Z ∉ B) :
    gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧ nativeX g γ n₀ k ω ∈ B} ≤
      2 * gridMeasure P {ω : GridSpace (Site l) n Ωs | nativeX g γ n₀ n ω ∈ B} := by
  have hY : ∀ k, MeasurableSet {ω : GridSpace (Site l) n Ωs | nativeX g γ n₀ k ω ∈ B} :=
    fun k => (energyGrid_meas g γ n₀ k) hB
  -- `E k` is the event that `k` is the first node from `n₀` on in `B`
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set (GridSpace (Site l) n Ωs), E = fun k =>
      {ω | (n₀ ≤ k ∧ nativeX g γ n₀ k ω ∈ B) ∧ ∀ j < k, n₀ ≤ j → nativeX g γ n₀ j ω ∉ B} :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Set (GridSpace (Site l) n Ωs), F = fun k =>
      E k ∩ {ω | nativeX g γ n₀ n ω ∈ B} := ⟨_, rfl⟩
  have hEm : ∀ k, MeasurableSet (E k) := fun k => by
    simp only [hE, Set.ofPred_and, Set.ofPred_forall]
    exact ((MeasurableSet.const _).inter (hY k)).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (hY j).compl)
  have hFm : ∀ k, MeasurableSet (F k) := fun k => by
    rw [hF]
    exact (hEm k).inter (hY n)
  have hcover : {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧ nativeX g γ n₀ k ω ∈ B} ⊆
      ⋃ k ∈ Finset.range (n + 1), E k := by
    classical
    intro ω hω
    obtain ⟨k, hk, hk0, hkB⟩ := hω
    have hex : ∃ k, n₀ ≤ k ∧ nativeX g γ n₀ k ω ∈ B := ⟨k, hk0, hkB⟩
    have hmem : ω ∈ E (Nat.find hex) := by
      rw [hE]
      exact ⟨Nat.find_spec hex, fun j hj hj0 hjB => Nat.find_min hex hj ⟨hj0, hjB⟩⟩
    exact Set.mem_iUnion₂.2 ⟨Nat.find hex,
      Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.find_min' hex ⟨hk0, hkB⟩).trans hk)), hmem⟩
  have htwice : ∀ k, gridMeasure P (E k) ≤ 2 * gridMeasure P (F k) := fun k => by
    by_cases hk0 : n₀ ≤ k
    swap
    · have h0 : E k = ∅ := by
        rw [hE]
        exact Set.eq_empty_of_forall_notMem fun ω hω => hk0 hω.1.1
      rw [h0, measure_empty]
      exact zero_le
    obtain ⟨R, hR⟩ : ∃ R : GridSpace (Site l) n Ωs → GridSpace (Site l) n Ωs, R = fun ω =>
        (ω.1, (fun j : Fin n => if k ≤ (j : ℕ) then -ω.2.1 j else ω.2.1 j), ω.2.2) := ⟨_, rfl⟩
    have hmp : MeasurePreserving R (gridMeasure P) (gridMeasure P) := by
      rw [hR]
      exact energyGrid_reflect P k
    have hX : ∀ ω, ∀ j ≤ k, gridX g γ j (R ω) = gridX g γ j ω := fun ω j hj => by
      funext x
      unfold gridX
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : (i : ℕ) < j
      · have h2 : ¬ k ≤ (i : ℕ) := by omega
        simp [hR, h1, h2]
      · simp [h1]
    have hsame : ∀ ω, ∀ j ≤ k, nativeX g γ n₀ j (R ω) = nativeX g γ n₀ j ω := fun ω j hj => by
      funext x
      simp only [nativeX, hX ω j hj, hX ω n₀ hk0]
    have hsum : ∀ ω x, nativeX g γ n₀ n ω x + nativeX g γ n₀ n (R ω) x =
        2 * nativeX g γ n₀ k ω x := fun ω x => by
      have h1 : gridX g γ n ω x + gridX g γ n (R ω) x = 2 * gridX g γ k ω x := by
        unfold gridX
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) < n := i.isLt
        by_cases h1 : (i : ℕ) < k
        · have h2 : ¬ k ≤ (i : ℕ) := by omega
          simp [hR, hi, h1, h2, two_mul]
        · have h2 : k ≤ (i : ℕ) := by omega
          simp [hR, hi, h1, h2]
      have h2 : gridX g γ n₀ (R ω) x = gridX g γ n₀ ω x := by
        rw [hX ω n₀ hk0]
      simp only [nativeX]
      linarith
    have hsub : E k ⊆ F k ∪ R ⁻¹' F k := fun ω hω => by
      rw [hE] at hω
      rw [hF, hE]
      by_cases h1 : nativeX g γ n₀ n ω ∈ B
      · exact Or.inl ⟨hω, h1⟩
      refine Or.inr ⟨⟨⟨hk0, ?_⟩, fun j hj hj0 => ?_⟩, ?_⟩
      · rw [hsame ω k le_rfl]
        exact hω.1.2
      · rw [hsame ω j hj.le]
        exact hω.2 j hj hj0
      · by_contra h2
        exact hmid _ _ _ (hsum ω) h1 h2 hω.1.2
    calc gridMeasure P (E k) ≤ gridMeasure P (F k) + gridMeasure P (R ⁻¹' F k) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 2 * gridMeasure P (F k) := by
          rw [hmp.measure_preimage (hFm k).nullMeasurableSet, two_mul]
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rw [hF, hE] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.1.2 i h hi.1.1.1 hi.1.1.2
    · exact hi.1.2 j h hj.1.1.1 hj.1.1.2
  calc gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧ nativeX g γ n₀ k ω ∈ B}
      ≤ ∑ k ∈ Finset.range (n + 1), gridMeasure P (E k) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * gridMeasure P (F k) :=
        Finset.sum_le_sum fun k _ => htwice k
    _ = 2 * gridMeasure P (⋃ k ∈ Finset.range (n + 1), F k) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun k _ => hFm k]
    _ ≤ 2 * gridMeasure P {ω : GridSpace (Site l) n Ωs | nativeX g γ n₀ n ω ∈ B} := by
        refine mul_le_mul_right (measure_mono (Set.iUnion₂_subset fun k _ => ?_)) _
        rw [hF]
        exact Set.inter_subset_right

/-- The two-sided tail of a centred Gaussian variable of variance at most one. -/
private theorem energyGrid_tail {v : NNReal} (hv : v ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.gaussianReal 0 v {t : ℝ | a < |t|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 / 2)) := by
  have hmgf : ∀ t : ℝ, ProbabilityTheory.mgf (fun s : ℝ => s)
      (ProbabilityTheory.gaussianReal 0 v) t = Real.exp (v * t ^ 2 / 2) := fun t => by
    simp [ProbabilityTheory.mgf_gaussianReal (p := ProbabilityTheory.gaussianReal 0 v)
      (X := fun s : ℝ => s) (μ := 0) (v := v) ProbabilityTheory.HasLaw.id]
  have hvr : (v : ℝ) ≤ 1 := by exact_mod_cast hv
  have hva : (v : ℝ) * a ^ 2 ≤ a ^ 2 := mul_le_of_le_one_left (sq_nonneg a) hvr
  have hup : (ProbabilityTheory.gaussianReal 0 v).real {t : ℝ | a ≤ t} ≤
      Real.exp (-a ^ 2 / 2) := by
    refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := fun s : ℝ => s) a ha
      (ProbabilityTheory.integrable_exp_mul_gaussianReal a)).trans ?_
    rw [hmgf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hlo : (ProbabilityTheory.gaussianReal 0 v).real {t : ℝ | t ≤ -a} ≤
      Real.exp (-a ^ 2 / 2) := by
    refine (ProbabilityTheory.measure_le_le_exp_mul_mgf (X := fun s : ℝ => s) (-a)
      (neg_nonpos.2 ha) (ProbabilityTheory.integrable_exp_mul_gaussianReal (-a))).trans ?_
    rw [hmgf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hsub : {t : ℝ | a < |t|} ⊆ {t : ℝ | a ≤ t} ∪ {t : ℝ | t ≤ -a} := by
    intro t (ht : a < |t|)
    rcases lt_abs.1 ht with h | h
    · exact Or.inl h.le
    · exact Or.inr (show t ≤ -a by linarith)
  have h2 : (ProbabilityTheory.gaussianReal 0 v).real {t : ℝ | a < |t|} ≤
      2 * Real.exp (-a ^ 2 / 2) :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h2

/-- The Gaussian maximum estimate of §53.2: at all nodes and sites the native
potential is at most `e^u` outside probability `e^{−32T}`. -/
theorem grid_sup : ∃ ε : ℝ, 0 < ε ∧ ∀ (L n : ℕ) [NeZero L] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (u h E : ℝ) (g : GridNodes n) (n₀ : ℕ), NatScale ε L u h E (upT u) →
    gridMeasure P {ω : GridSpace (Site L) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧
      ∃ x, Real.exp u < |nativeX g (1 / u) n₀ k ω x|} ≤
      ENNReal.ofReal (Real.exp (-(32 * upT u))) := by
  refine ⟨1 / 3, by norm_num, fun L n _ Ωs _ P _ u h E g n₀ hs => ?_⟩
  have hu1 := hs.base.size
  have hu0 : 0 < u := by linarith
  have hu3 : 3 ≤ u := by
    have := hs.large
    norm_num at this
    exact this
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hγ1 : 1 / u ≤ 1 := (div_le_one hu0).2 hu1
  by_cases hn₀ : n₀ ≤ n
  swap
  · have h0 : {ω : GridSpace (Site L) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧
        ∃ x, Real.exp u < |nativeX g (1 / u) n₀ k ω x|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨k, hk, hk', _⟩ => hn₀ (hk'.trans hk)
    rw [h0, measure_empty]
    exact zero_le
  obtain ⟨B, hB⟩ : ∃ B : Set (Site L → ℝ), B = {Y | ∃ x, Real.exp u < |Y x|} := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    have h1 : B = ⋃ x : Site L, {Y : Site L → ℝ | Real.exp u < |Y x|} := by
      ext Y
      simp [hB]
    rw [h1]
    exact MeasurableSet.iUnion fun x =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply x))
  have hmid : ∀ X Y Z : Site L → ℝ, (∀ x, X x + Y x = 2 * Z x) → X ∉ B → Y ∉ B → Z ∉ B := by
    intro X Y Z hXYZ hX hY hZ
    rw [hB] at hX hY hZ
    obtain ⟨x, hx⟩ := hZ
    have h1 : |X x| ≤ Real.exp u := not_lt.1 fun h => hX ⟨x, h⟩
    have h2 : |Y x| ≤ Real.exp u := not_lt.1 fun h => hY ⟨x, h⟩
    have h3 : |Z x| ≤ Real.exp u := by
      rw [abs_le] at h1 h2 ⊢
      have := hXYZ x
      exact ⟨by linarith, by linarith⟩
    exact absurd hx (not_lt.2 h3)
  have hset : {ω : GridSpace (Site L) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧
      ∃ x, Real.exp u < |nativeX g (1 / u) n₀ k ω x|} =
      {ω : GridSpace (Site L) n Ωs | ∃ k ≤ n, n₀ ≤ k ∧ nativeX g (1 / u) n₀ k ω ∈ B} := by
    ext ω
    simp [hB]
  -- the potential at the last node has independent coordinates of variance at most one
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), (k : ℕ) = n₀ := ⟨⟨n₀, Nat.lt_succ_of_le hn₀⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : NNReal, v = (remVar (1 / u) (g.time k) -
      remVar (1 / u) (g.time (Fin.last n))).toNNReal := ⟨_, rfl⟩
  have hv1 : v ≤ 1 := by
    rw [hv, Real.toNNReal_le_one]
    have ht : 0 ≤ g.time k := by
      have h1 := g.strictMono.monotone (Fin.zero_le k)
      rwa [g.time_zero] at h1
    have h1 : remVar (1 / u) (g.time k) ≤ 1 := by
      refine le_trans ?_ hγ1
      exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))
    have h2 : 0 ≤ remVar (1 / u) (g.time (Fin.last n)) := mul_nonneg hγ.le (Real.exp_pos _).le
    linarith
  have hlaw := (gridX_increment (ι := Site L) P g hγ k (Fin.last n) (Fin.le_last k)).2
  rw [Fin.val_last, hk, ← hv] at hlaw
  have hone : ∀ x : Site L, gridMeasure P {ω : GridSpace (Site L) n Ωs |
      Real.exp u < |nativeX g (1 / u) n₀ n ω x|} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.exp u ^ 2 / 2)) := fun x => by
    have hT : MeasurableSet {t : ℝ | Real.exp u < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hm : Measurable fun ω : GridSpace (Site L) n Ωs => nativeX g (1 / u) n₀ n ω :=
      energyGrid_meas g (1 / u) n₀ n
    have h1 : gridMeasure P {ω : GridSpace (Site L) n Ωs |
        Real.exp u < |nativeX g (1 / u) n₀ n ω x|} =
        ((gridMeasure P).map fun ω : GridSpace (Site L) n Ωs => nativeX g (1 / u) n₀ n ω)
          (Function.eval x ⁻¹' {t : ℝ | Real.exp u < |t|}) := by
      rw [Measure.map_apply hm ((measurable_pi_apply x) hT)]
      rfl
    have h2 : (gridMeasure P).map (fun ω : GridSpace (Site L) n Ωs =>
        nativeX g (1 / u) n₀ n ω) = Measure.pi fun _ : Site L =>
          ProbabilityTheory.gaussianReal 0 v := hlaw
    rw [h1, h2, (measurePreserving_eval (fun _ : Site L =>
      ProbabilityTheory.gaussianReal 0 v) x).measure_preimage hT.nullMeasurableSet]
    exact energyGrid_tail hv1 (Real.exp_pos _).le
  have hlast : gridMeasure P {ω : GridSpace (Site L) n Ωs | nativeX g (1 / u) n₀ n ω ∈ B} ≤
      ENNReal.ofReal ((L : ℝ) ^ 2 * (2 * Real.exp (-Real.exp u ^ 2 / 2))) := by
    have h1 : {ω : GridSpace (Site L) n Ωs | nativeX g (1 / u) n₀ n ω ∈ B} =
        ⋃ x ∈ (Finset.univ : Finset (Site L)),
          {ω : GridSpace (Site L) n Ωs | Real.exp u < |nativeX g (1 / u) n₀ n ω x|} := by
      ext ω
      simp [hB]
    have h2 : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
    rw [h1]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x _ => hone x).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h2,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hset]
  refine (energyGrid_levy P g (1 / u) n₀ hBm hmid).trans
    ((mul_le_mul_right hlast 2).trans ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the numerical row: `4 L² exp(−e^{2u}/2) ≤ e^{−32T}`
  have hh := hs.base.mesh.1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hT0 : 0 ≤ upT u := by
    unfold upT
    positivity
  have hT3 : upT u ≤ u / 3 := by
    have := hs.clock
    linarith
  have hlogL : Real.log L ≤ 6 * upT u + 8 * u - 1 := by
    have h1 : Real.log h + Real.log L ≤ 6 * upT u := by
      rw [← Real.log_mul hh.ne' hL0.ne', Real.log_le_iff_le_exp (mul_pos hh hL0)]
      exact hs.side.2
    have h2 := hs.base.log_le
    rw [one_div, Real.log_inv] at h2
    linarith
  have h6 : (387 : ℝ) ≤ Real.exp 6 := by
    have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [h1]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 6)
  have hbig : 62 * u ≤ Real.exp u ^ 2 := by
    have h1 : Real.exp u ^ 2 = Real.exp 6 * Real.exp (2 * u - 6) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    have h2 := Real.add_one_le_exp (2 * u - 6)
    rw [h1]
    calc 62 * u ≤ 387 * (2 * u - 6 + 1) := by linarith
      _ ≤ Real.exp 6 * Real.exp (2 * u - 6) :=
        mul_le_mul h6 h2 (by linarith) (Real.exp_pos _).le
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [h1]
    exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two h2 2)
  have hL2 : (L : ℝ) ^ 2 = Real.exp (2 * Real.log L) := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_natCast_mul, Real.exp_log hL0]
  calc 2 * ((L : ℝ) ^ 2 * (2 * Real.exp (-Real.exp u ^ 2 / 2)))
      = 4 * ((L : ℝ) ^ 2 * Real.exp (-Real.exp u ^ 2 / 2)) := by ring
    _ ≤ Real.exp 2 * ((L : ℝ) ^ 2 * Real.exp (-Real.exp u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = Real.exp (2 + 2 * Real.log L + -Real.exp u ^ 2 / 2) := by
        rw [hL2, ← Real.exp_add, ← Real.exp_add, add_assoc]
    _ ≤ Real.exp (-(32 * upT u)) := Real.exp_le_exp.2 (by linarith)

end AndersonEdge.Incoming
