module

public import AndersonEdge.Assembly.CyclicGrid
public import AndersonEdge.Common.LegRun
public import AndersonEdge.Glue.Out
public import AndersonEdge.Lower.ScheduleReturns
public import AndersonEdge.Lower.Volume
public import AndersonEdge.Warm.EdgeDefs

/-!
# A host and a native grid through the times of the schedule

§§31.1 and 43.4 [sub:joint-4]: for every large size there are a host of (L) [eq:lower] and a native
grid whose nodes contain `s_w`, `i` and all the times of (31.3) [eq:R3].
-/

@[expose] public section

open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Spatial
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- A grid through a finite set of times with all size conditions, for every `N₀, A_F, D`. -/
theorem grid_through {l : ℕ} [NeZero l] {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hl : 1 / γ ≤ (l : ℝ) ^ 2) (F : Finset ℝ) {E : ℝ} (hE : 0 < E) (h0 : (0 : ℝ) ∈ F) (hEF : E ∈ F)
    (hF : ∀ t ∈ F, 0 ≤ t ∧ t ≤ E) (N0 AF D : ℝ) :
    ∃ (n : ℕ) (g : GridNodes n) (Ng x : ℝ), GridSizes l γ g Ng x N0 AF D ∧ gridTime g n = E ∧
      ∀ t ∈ F, ∃ i, i ≤ n ∧ gridTime g i = t := by
  have hl0 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = F.card := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ a, a = |2 * AF + 36| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ abs_nonneg _
  obtain ⟨b, hb⟩ : ∃ b, b = max (D + 2) (AF + 4) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (a + 3) + 2 * |b + 2| := ⟨_, rfl⟩
  have hK0 : 6 ≤ K := by rw [hK]; linarith [abs_nonneg (b + 2)]
  obtain ⟨N, hN⟩ : ∃ N, N = N0 ^ 2 + (l : ℝ) ^ 2 + (2 * K) ^ 2 + 4 + 2 * c + 2 * E + 1 := ⟨_, rfl⟩
  have hNl : (l : ℝ) ^ 2 ≤ N := by rw [hN]; nlinarith [sq_nonneg N0, sq_nonneg K]
  have hN1 : 1 ≤ N := hl0.trans hNl
  have hNK : (2 * K) ^ 2 ≤ N := by rw [hN]; nlinarith [sq_nonneg N0]
  have hNe : 2 * (c + E + 2) ≤ N := by rw [hN]; nlinarith [sq_nonneg N0, sq_nonneg K]
  have hNN : N0 ≤ N := by rw [hN]; nlinarith [sq_nonneg (N0 - 1), sq_nonneg K]
  have hNp : 0 < N := by linarith
  have hδ : 0 < N ^ (-a) := Real.rpow_pos_of_pos hNp _
  have hδa : N ^ (-a) ≤ N ^ (-(2 * AF + 36)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [ha]; linarith [le_abs_self (2 * AF + 36)])
  obtain ⟨n, g, hg, hn1, hn, hgn, hF'⟩ := edgeDefs_grid_exists F E (N ^ (-a)) hE hδ h0 hEF hF
  have hinv : E / N ^ (-a) = E * N ^ a := by
    rw [Real.rpow_neg hNp.le, div_inv_eq_mul]
  have hNa : 1 ≤ N ^ a := Real.one_le_rpow hN1 ha0
  have hn2 : (n : ℝ) ≤ (c + E + 2) * N ^ a := by
    rw [hinv, ← hc] at hn; nlinarith
  have hx : truncCap (Fintype.card (Site l)) n N b ≤ Real.sqrt N := by
    refine Real.sqrt_le_sqrt ?_
    have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      have : Fintype.card (Site l) = l * l := by
        rw [Fintype.card_prod, ZMod.card]
      rw [this]; push_cast; ring
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    have h1 : Real.log (2 * n * Fintype.card (Site l)) ≤ (a + 3) * Real.log N := by
      rw [← Real.log_rpow hNp]
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
      refine Real.log_le_log (by rw [hc]; positivity) ?_
      rw [hc]
      calc 2 * (n : ℝ) * (l : ℝ) ^ 2 ≤ 2 * ((c + E + 2) * N ^ a) * N := by gcongr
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
  refine ⟨n, g, N, Real.sqrt N, ⟨hγ, hγ1, hl, hNN, hNl, ?_, ?_, hb ▸ hx, ?_⟩, hgn, hF'⟩
  · refine le_trans ?_ hδa
    unfold GridNodes.mesh
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ciSup_le hg
  · exact Real.one_le_sqrt.2 hN1
  · rw [Real.sq_sqrt hNp.le]

/-- Node times increase. -/
theorem gridTime_le {n : ℕ} (g : GridNodes n) {k k' : ℕ} (h : k ≤ k') :
    gridTime g k ≤ gridTime g k' :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- A native grid whose physical time zero, whose physical times `t₀ < ⋯ < t_M` and whose last time
`T > t_M` are nodes. -/
theorem nodes_through {l : ℕ} [NeZero l] {u h T : ℝ} (hu : 1 ≤ u) (hh : 0 < h) (hh1 : h ≤ 1)
    (hl : u ≤ (l : ℝ) ^ 2) (t : ℕ → ℝ) (M : ℕ) (ht0 : 0 < t 0) (ht : ∀ m < M, t m < t (m + 1))
    (hM : t M < T) (N0 AF D : ℝ) :
    ∃ (n : ℕ) (g : GridNodes n) (Ng x : ℝ) (n₀ : ℕ) (nd : ℕ → ℕ),
      GridSizes l (1 / u) g Ng x N0 AF D ∧ n₀ ≤ n ∧ physTime g h n₀ = 0 ∧ physTime g h n = T ∧
      n₀ < nd 0 ∧ (∀ m < M, nd m < nd (m + 1)) ∧ nd M < n ∧ (∀ m, M ≤ m → nd m = nd M) ∧
      ∀ m ≤ M, physTime g h (nd m) = t m := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hX : 0 ≤ -(2 * Real.log h) := by have := Real.log_nonpos hh.le hh1; linarith
  obtain ⟨X, hXd⟩ : ∃ X, X = -(2 * Real.log h) := ⟨_, rfl⟩
  rw [← hXd] at hX
  have hlow : ∀ m ≤ M, 0 < t m := by
    intro m
    induction m with
    | zero => exact fun _ => ht0
    | succ m ih => exact fun h => (ih (by omega)).trans (ht m (by omega))
  have hup : ∀ j ≤ M, t (M - j) < T := by
    intro j
    induction j with
    | zero => exact fun _ => hM
    | succ j ih =>
      intro h
      have h1 := ht (M - (j + 1)) (by omega)
      rw [show M - (j + 1) + 1 = M - j by omega] at h1
      exact h1.trans (ih (by omega))
  have hup' : ∀ m ≤ M, t m < T := fun m h => by
    have h1 := hup (M - m) (by omega)
    rwa [show M - (M - m) = m by omega] at h1
  have hT : 0 < T := (hlow M le_rfl).trans hM
  obtain ⟨n, g, Ng, x, hs, hn, hF⟩ := grid_through (l := l) (γ := 1 / u) (one_div_pos.2 hu0)
    ((div_le_one hu0).2 hu) (by rwa [one_div_one_div])
    ({0, X, X + T} ∪ (Finset.range (M + 1)).image fun m => X + t m) (E := X + T)
    (by linarith) (by simp) (by simp) (by
      intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> constructor <;> linarith
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs
        have h1 : m ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        have h2 := hlow m h1
        have h3 := hup' m h1
        constructor <;> linarith) N0 AF D
  obtain ⟨n₀, hn₀, hn₀X⟩ := hF X (by simp)
  have hnode : ∀ m, ∃ i, i ≤ n ∧ gridTime g i = X + t (min m M) := fun m =>
    hF _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨min m M, Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)), rfl⟩))
  choose f hfn hf using hnode
  have hlt : ∀ i j, gridTime g i < gridTime g j → i < j := fun i j h => by
    by_contra h'
    exact absurd (gridTime_le g (not_lt.1 h')) (not_le.2 h)
  refine ⟨n, g, Ng, x, n₀, fun m => f (min m M), hs, hn₀, ?_, ?_, ?_, fun m hm => ?_, ?_,
    fun m hm => ?_, fun m hm => ?_⟩
  · rw [physTime, hn₀X, hXd]; ring
  · rw [physTime, hn, hXd]; ring
  · refine hlt _ _ ?_
    rw [hn₀X, hf]
    simp only [Nat.zero_min]
    linarith
  · refine hlt _ _ ?_
    rw [hf, hf, min_eq_left (min_le_right _ _), min_eq_left (min_le_right _ _),
      min_eq_left hm.le, min_eq_left (Nat.succ_le_of_lt hm)]
    linarith [ht m hm]
  · refine hlt _ _ ?_
    rw [hf, hn, min_self, min_self]
    linarith
  · dsimp only
    rw [min_eq_right hm, min_self]
  · dsimp only
    rw [physTime, hf, min_eq_left hm, min_eq_left hm, hXd]; ring

/-- The order of the numbers of §§30 and 31 that the point below reads, at `T = c_*u`. -/
structure PointRows (κ ε cs u : ℝ) : Prop where
  /-- The powers of `u`. -/
  pow : 64 ≤ u ^ κ ∧ 1 ≤ u ∧ 2 ≤ cs * u
  /-- `3 ≤ u`, `100 log u ≤ L` and `3L ≤ J₀`. -/
  logs : 3 ≤ u ∧ 100 * Real.log u ≤ listCost u ∧ 3 * listCost u ≤ varCost u
  /-- `3 ≤ L ≤ H₀` and `L + 6 ≤ J₀`. -/
  costs : 3 ≤ listCost u ∧ listCost u ≤ sizeCut u ∧ listCost u + 6 ≤ varCost u
  /-- The mesh `e^{−c_*u/2}` against `H₀`. -/
  mesh : Real.log 2 + Real.log u / 2 + 2 * sizeCut u ≤ cs * u / 2
  /-- `log u ≤ εT`. -/
  log_small : Real.log u ≤ ε * (cs * u)
  /-- `0 < s_w < i < T₁`. -/
  first : 0 < 60 * Real.log u ∧ 60 * Real.log u < insertTime u ∧ insertTime u < levelScale u 1
  /-- The times of the levels increase. -/
  step : ∀ r, 1 ≤ r → r < lastLevel → levelScale u r < levelScale u (r + 1)
  /-- `t₅₀₀ < T`. -/
  last : levelScale u lastLevel < cs * u
  /-- `1 ≤ H_act ≤ u`. -/
  floor : 1 ≤ actFloor u ∧ actFloor u ≤ u
  /-- A tile of charge `u` is above every static threshold. -/
  high : ∀ n, 1 ≤ n → n ≤ numOrd → dropFrac u * levelCut u n < u
  /-- Four tiles of charge `H_act` are below the last static threshold. -/
  low : 4 * actFloor u ≤ dropFrac u * levelCut u numOrd

/-- The rows hold for every large size. -/
theorem pointRows_eventually {κ ε cs : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hcs : 0 < cs) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → PointRows κ ε cs u := by
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / 100) (min (cs / 16) (ε * cs)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη100 : η ≤ 1 / 100 := hη ▸ min_le_left _ _
  have hη1 : η ≤ 1 / 3 := hη100.trans (by norm_num)
  have hη2 : η ≤ cs / 16 := hη ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ε * cs := hη ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u₁, h₁⟩ := scaleOrder_eventually 0 hη0
  obtain ⟨u₂, h₂⟩ := schedule_forest one_pos one_pos
  obtain ⟨u₃, h₃⟩ := log_pow_absorb (C := 4) (η := 1) (g := 1 / 2) 2 one_pos (by norm_num)
  obtain ⟨u₄, h₄⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hκ).eventually_ge_atTop 64)
  refine ⟨max (max u₁ u₂) (max (max u₃ u₄) (max (Real.exp 2) (2 / cs))), fun u hu => ?_⟩
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu2 : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu3 : u₃ ≤ u :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hu))
  have hu4 : u₄ ≤ u :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hu))
  have hu5 : Real.exp 2 ≤ u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hu6 : 2 / cs ≤ u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have O := h₁ u hu1
  have hstep := (h₂ u hu2 (levelScale u) fun n => ⟨le_rfl, by linarith⟩).steps
  have hu0 : 0 < u := (Real.exp_pos 2).trans_le hu5
  have hone : 1 ≤ u := (Real.one_le_exp (by norm_num)).trans hu5
  have hlog : 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu5
  have hlast1 : 1 ≤ lastLevel := by unfold lastLevel numLate; omega
  have hD : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hone (by norm_num)
  have hD0 : 0 < scaleD u := one_pos.trans_le hD
  have htwo : ∀ r, 1 ≤ r → r ≤ lastLevel → 2 ≤ levelScale u r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => hstep.two_le
    | succ r hr ih =>
      intro h
      have h1 : 11 * levelScale u r ≤ 10 * levelScale u (r + 1) := hstep.step r hr (by omega)
      linarith [ih (by omega)]
  have hst : ∀ r, 1 ≤ r → r < lastLevel → levelScale u r < levelScale u (r + 1) :=
    fun r h1 h2 => by
      have h3 : 11 * levelScale u r ≤ 10 * levelScale u (r + 1) := hstep.step r h1 h2
      linarith [htwo r h1 h2.le]
  have hmono : ∀ r, 1 ≤ r → ∀ s, r ≤ s → s ≤ lastLevel → levelScale u r ≤ levelScale u s := by
    intro r hr s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ s hs ih => exact fun h => (ih (by omega)).trans (hst s (by omega) (by omega)).le
  have hone' : levelScale u 1 = ordScale u 1 := by
    unfold levelScale; exact ite_eq_left (by unfold numOrd; omega)
  have hord : numOrd ≤ lastLevel := by unfold lastLevel; omega
  have hlastv : levelScale u lastLevel = lateScale u numLate := by
    unfold levelScale
    rw [ite_eq_right (by unfold lastLevel numLate; omega), lastLevel, Nat.add_sub_cancel_left]
  have h1 := O.warm_insert
  have h2 := O.insert_list
  have h4 := O.list_size
  have h5 := O.size_var
  have h6 := O.var_first
  have h7 := O.last
  rw [pow_zero, one_mul] at h1 h2 h4 h5 h6 h7
  rw [← hone'] at h6
  rw [← hlastv] at h7
  have hrp : ∀ e : ℝ, 0 < u ^ e := fun e => Real.rpow_pos_of_pos hu0 _
  have hi0 : 0 < insertTime u := hrp _
  have hL0 : 0 < listCost u := hrp _
  have hS0 : 0 < sizeCut u := hrp _
  have hJ0 : 0 < varCost u := hrp _
  have hiJ : insertTime u ≤ varCost u := by
    unfold insertTime varCost
    exact Real.rpow_le_rpow_of_exponent_le hone (by norm_num [fineExp])
  have hsq := Real.sqrt_nonneg (insertTime u)
  have k2 := mul_le_mul_of_nonneg_right hη1 hL0.le
  have k4 := mul_le_mul_of_nonneg_right hη1 hS0.le
  have k5 := mul_le_mul_of_nonneg_right hη1 hJ0.le
  have hT1 : 2 ≤ levelScale u 1 := htwo 1 le_rfl hlast1
  have k6 := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ levelScale u 1 by linarith)
  have hT1u : levelScale u 1 ≤ η * u := (hmono 1 le_rfl _ hlast1 le_rfl).trans h7
  have k7 := mul_le_mul_of_nonneg_right hη2 hu0.le
  have k8 := mul_le_mul_of_nonneg_right hη3 hu0.le
  have hcu : 0 < cs * u := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hord1 : ∀ n, n ≤ numOrd → levelScale u n = ordScale u n := fun n h => by
    unfold levelScale; exact ite_eq_left h
  have hcut : ∀ n, n ≤ numOrd → levelCut u n = levelScale u n * scaleD u ^ (12 / 100000 : ℝ) :=
    fun n h => by
      rw [hord1 n h]; unfold levelCut; rw [ite_eq_left h]; unfold ordCut; rfl
  have htop : levelScale u numOrd = u * scaleD u ^ (-(4 / 100) : ℝ) := by
    rw [hord1 _ le_rfl]; exact (schedule_exponents hu0).2.2.1
  have hdrop : 0 < dropFrac u ∧ dropFrac u < 1 := by
    have h : 1 < Real.log u ^ 2 := by nlinarith
    unfold dropFrac
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩
  have hfl : actFloor u = u ^ (14 / 100000 : ℝ) := by
    unfold actFloor scaleD; rw [← Real.rpow_mul hu0.le]; norm_num
  have hu3e : 3 ≤ u := by
    have := Real.add_one_le_exp 2
    linarith
  have k100 := mul_le_mul_of_nonneg_right hη100 hL0.le
  refine ⟨⟨h₄ u hu4, hone, ?_⟩, ⟨hu3e, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith,
    ⟨by linarith, ?_, by linarith⟩, hst, by linarith, ⟨?_, ?_⟩, fun n hn1 hn2 => ?_, ?_⟩
  · rw [div_le_iff₀ hcs] at hu6; linarith
  · unfold warmEnd at h1
    have := mul_le_mul_of_nonneg_right hη1 hi0.le
    linarith
  · rw [hfl]; exact Real.one_le_rpow hone (by norm_num)
  · rw [hfl]
    calc u ^ (14 / 100000 : ℝ) ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
      _ = u := Real.rpow_one u
  · have g1 : levelCut u n ≤ u := by
      rw [hcut n hn2]
      calc levelScale u n * scaleD u ^ (12 / 100000 : ℝ)
          ≤ u * scaleD u ^ (-(4 / 100) : ℝ) * scaleD u ^ (12 / 100000 : ℝ) := by
            have := hmono n hn1 numOrd hn2 hord
            rw [htop] at this
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hD0.le _)
        _ = u * scaleD u ^ (-(4 / 100) + 12 / 100000 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hD0]
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)) hu0.le
        _ = u := mul_one u
    calc dropFrac u * levelCut u n ≤ dropFrac u * u := mul_le_mul_of_nonneg_left g1 hdrop.1.le
      _ < 1 * u := mul_lt_mul_of_pos_right hdrop.2 hu0
      _ = u := one_mul u
  · have g1 := h₃ u hu3 (14 / 100000) (1 - 4 / 1000000) (by norm_num)
    have g2 : u ^ (1 - 4 / 1000000 : ℝ) = levelScale u numOrd := by
      rw [htop]; unfold scaleD
      rw [← Real.rpow_mul hu0.le, sub_eq_add_neg, Real.rpow_add hu0, Real.rpow_one]; norm_num
    rw [g2, ← hfl, one_mul] at g1
    have g3 : levelScale u numOrd ≤ levelCut u numOrd := by
      rw [hcut _ le_rfl]
      have h0 : 0 ≤ levelScale u numOrd := by
        rw [htop]; exact mul_nonneg hu0.le (Real.rpow_nonneg hD0.le _)
      exact le_mul_of_one_le_right h0 (Real.one_le_rpow hD (by norm_num))
    unfold dropFrac
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith

/-- The times of the stages: `s_w`, `i`, and the levels of (31.3) [eq:R3]. -/
def stageTime (u : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 60 * Real.log u else if k = 1 then insertTime u else levelScale u (k - 1)

/-- **The scale of a host**: a host of (L) [eq:lower] with `(11 + 2J_ref)c_* ≤ 1/2`, `c_* ≤ ε` is in
the ranges of §24.1 [sub:native-legs-1] and of the output of §33 [sec:hybrid]. -/
theorem host_scale {J ε cs : ℝ} (hJ : 1 ≤ J) (hε : 0 < ε) (hcs : 0 < cs) (hcsε : cs ≤ ε)
    (hc : (11 + 2 * J) * cs ≤ 1 / 2) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (l : ℕ) [NeZero l]
    (η : ℝ), η ≤ 1 / 2 → u₀ ≤ H.u → HostParams cs J η H.u H.T H.M H.d l →
      NatScale ε l H.u H.h (4 - H.d) H.T ∧ H.u ≤ (l : ℝ) ^ 2 ∧
        PhysScale 1 η H.u H.T H.M H.d H.h l := by
  have hJcs : J * cs ≤ 1 / 4 := by nlinarith
  have hcs1 : cs ≤ 1 / 26 := by nlinarith
  obtain ⟨u₂, h₂⟩ := pointRows_eventually one_pos hε hcs
  obtain ⟨u₃, h₃⟩ := volumeRows_eventually (c := cs) (J := J) (η := 1 / 2) hcs hJ
    (by linarith [Real.pi_gt_three]) (by norm_num) le_rfl
  have hlogT : ∃ u₄ : ℝ, 1 ≤ u₄ ∧ ∀ u, u₄ ≤ u → √u ≤ cs * u := by
    refine ⟨max 1 (cs⁻¹ ^ 2), le_max_left _ _, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := max_le_iff.1 hu
    have h3 : cs⁻¹ ≤ √u := Real.le_sqrt_of_sq_le h2
    have h4 : 1 ≤ cs * √u := by
      have := mul_le_mul_of_nonneg_left h3 hcs.le
      rwa [mul_inv_cancel₀ hcs.ne'] at this
    calc √u = 1 * √u := (one_mul _).symm
      _ ≤ cs * √u * √u := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = cs * u := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
  obtain ⟨u₄, -, h₄⟩ := hlogT
  refine ⟨max 1 (max (max u₂ u₃) (max u₄ (1 / ε))), le_max_left _ _, fun H l _ η hη hu hl => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨hu1, ⟨hu2, hu3⟩, hu4, hu5⟩ := hu
  have R := h₂ H.u hu2
  have hl' : HostParams cs J (1 / 2) H.u H.T H.M H.d l :=
    { hl with gap_le := hl.gap_le.trans hη, side := hl.side.trans hη }
  have V := h₃ H.u H.T H.M H.d l hu3 hl'
  have hT := hl.time
  have hT2 : 2 ≤ H.T := hT ▸ R.pow.2.2
  have hu0 : 0 < H.u := by linarith
  have hM0 : 0 < H.M := one_pos.trans hl.mass_gt
  have hlp : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨h, hhd⟩ : ∃ h, h = H.h := ⟨_, rfl⟩
  have hhd' : h = Real.exp (-(edgeLog H.u (edgeVar H.M H.T) / 2)) := by rw [hhd, HostPar.h]
  obtain ⟨hγ1, hγ2⟩ := edgeDefs_var_bounds hM0 (by linarith : (1 : ℝ) ≤ H.T)
  have hγ0 : 0 < edgeVar H.M H.T := (one_div_pos.2 hM0).trans_le hγ1
  have hh0 : 0 < h := hhd' ▸ Real.exp_pos _
  have hsq : h ^ 2 = H.u * edgeVar H.M H.T := by
    rw [hhd', ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (H.u * edgeVar H.M H.T) / 2) =
        Real.log (H.u * edgeVar H.M H.T) by push_cast; ring, Real.exp_log (mul_pos hu0 hγ0)]
  have hh1 : h ≤ 1 := by
    have h1 : h ^ 2 ≤ 1 := by rw [hsq, mul_comm]; exact V.width
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(H.u / H.M) := ⟨_, rfl⟩
  have hrs : r ^ 2 = H.u / H.M := by rw [hr, Real.sq_sqrt (div_pos hu0 hM0).le]
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (div_pos hu0 hM0)
  have hrh : r ≤ h := by
    have h1 : r ^ 2 ≤ h ^ 2 := by
      rw [hrs, hsq, ← mul_one_div]; exact mul_le_mul_of_nonneg_left hγ1 hu0.le
    nlinarith
  have hhr : h ≤ 2 * r := by
    have h1 : h ^ 2 ≤ 2 * r ^ 2 := by
      rw [hrs, hsq]
      calc H.u * edgeVar H.M H.T ≤ H.u * (2 / H.M) := mul_le_mul_of_nonneg_left hγ2 hu0.le
        _ = 2 * (H.u / H.M) := by ring
    nlinarith
  have hside := abs_le.1 hl'.side
  rw [← hr] at hside
  have hrl : 0 < r * l := mul_pos hr0 hlp
  have hs1 : Real.exp (4 * H.T) ≤ h * l := by
    calc Real.exp (4 * H.T) ≤ Real.exp (Real.log (r * l)) := Real.exp_le_exp.2 (by linarith)
      _ = r * l := Real.exp_log hrl
      _ ≤ h * l := mul_le_mul_of_nonneg_right hrh hlp.le
  have hs2 : h * l ≤ Real.exp (6 * H.T) := by
    calc h * l ≤ 2 * r * l := mul_le_mul_of_nonneg_right hhr hlp.le
      _ = 2 * (r * l) := by ring
      _ ≤ Real.exp 1 * Real.exp (Real.log (r * l)) := by
          rw [Real.exp_log hrl]
          exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) hrl.le
      _ = Real.exp (1 + Real.log (r * l)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (6 * H.T) := Real.exp_le_exp.2 (by linarith)
  have hul : H.u ≤ (l : ℝ) ^ 2 := by
    have h1 : Real.log H.u ≤ 4 * H.T := by
      have h2 := R.mesh
      rw [← hT] at h2
      have h3 : 0 < sizeCut H.u := Real.rpow_pos_of_pos hu0 _
      have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have h2 : H.u ≤ l := by
      calc H.u = Real.exp (Real.log H.u) := (Real.exp_log hu0).symm
        _ ≤ Real.exp (4 * H.T) := Real.exp_le_exp.2 h1
        _ ≤ h * l := hs1
        _ ≤ 1 * l := mul_le_mul_of_nonneg_right hh1 hlp.le
        _ = l := one_mul _
    nlinarith
  have hbase := (restartScale_edge (l := l) (d := H.d) hu1 hl.mass_gt.le hl.gap_nonneg
    (by linarith : (1 : ℝ) ≤ H.T) hl.size V.width hhd' (by
      have h2 := Real.add_one_le_exp (4 * H.T)
      linarith)).1
  rw [hhd] at hbase hs1 hs2
  refine ⟨⟨hbase, hu5, ?_, ?_, hs1, hs2⟩, hul, ⟨?_, ?_⟩, ⟨hl.mass_gt.le, hl.gap_nonneg, hl.size,
    rfl⟩, hl.gap_le, hs1, hs2⟩
  · rw [hT]; exact R.log_small
  · rw [hT]; exact mul_le_mul_of_nonneg_right hcsε hu0.le
  · rw [hT]; exact h₄ H.u hu4
  · rw [hT]; exact mul_le_mul_of_nonneg_right (by linarith) hu0.le

/-- **The grid, the nodes and the partitions of the path**, §43.4 [sub:joint-4]: the fields
for the grid, `nodes`, `times` and `cells`
from the stage `1` on of `AsmPath.Ok`, with the times (31.3) [eq:R3]
themselves. The bound of `c_*` reads the smallness `ε` of the sizes. -/
theorem schedule_grid {J ε : ℝ} (hJ : 1 ≤ J) (hε : 0 < ε) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ cs : ℝ, 0 < cs → cs ≤ c₁ → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (l : ℕ) [NeZero l]
    (η : ℝ), η ≤ 1 / 2 → u₀ ≤ H.u → HostParams cs J η H.u H.T H.M H.d l → ∀ N0 AF D : ℝ,
    ∃ (n : ℕ) (g : GridNodes n) (n₀ : ℕ) (nd : ℕ → ℕ) (G : ℕ → CellGrid l),
      (∃ Ng x : ℝ, NodeGrid ε l H.u H.h (4 - H.d) H.T Ng x N0 AF D g n₀) ∧
      (n₀ < nd 0 ∧ (∀ m ≤ lastLevel, nd m < nd (m + 1)) ∧ nd (lastLevel + 1) < n ∧
        ∀ m, lastLevel < m → nd m = nd (lastLevel + 1)) ∧
      (physTime g H.h (nd 0) = 60 * Real.log H.u ∧ (insertTime H.u ≤ physTime g H.h (nd 1) ∧
        physTime g H.h (nd 1) ≤ insertTime H.u + 1) ∧ RoundedTimes H.u (levelScale H.u) ∧
        ∀ r, 1 ≤ r → r ≤ lastLevel → physTime g H.h (nd (r + 1)) = levelScale H.u r) ∧
      ∀ m, 1 ≤ m → m ≤ lastLevel + 1 →
        ((G m).Comparable (1 / 2) 2 (ellAt H.u (gridTime g (nd m))) ∧ CyclicArcs (G m)) ∧
          ∀ I, cellSet (G m) I ∈ cutRects (l := l) (Finset.range (l + 1)) := by
  obtain ⟨ε₂, hε₂, hsize⟩ := natScale_sizes
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε ε₂ := ⟨_, rfl⟩
  have hε0 : 0 < ε' := hε' ▸ lt_min hε hε₂
  have hJ0 : 0 < 11 + 2 * J := by linarith
  refine ⟨min ε' (1 / (2 * (11 + 2 * J))), by positivity, fun cs hcs hcs' => ?_⟩
  obtain ⟨hc1, hc2⟩ := le_min_iff.1 hcs'
  have hc : (11 + 2 * J) * cs ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hc2; linarith
  obtain ⟨u₂, h₂⟩ := pointRows_eventually one_pos hε0 hcs
  obtain ⟨u₃, hu₃, h₃⟩ := host_scale hJ hε0 hcs hc1 hc
  refine ⟨max u₂ u₃, hu₃.trans (le_max_right _ _), fun H l _ η hη hu hl N0 AF D => ?_⟩
  obtain ⟨hu2, hu3⟩ := max_le_iff.1 hu
  have R := h₂ H.u hu2
  obtain ⟨hN', hul, -⟩ := h₃ H l η hη hu3 hl
  have hT : H.T = cs * H.u := hl.time
  have hT0' : 0 ≤ H.T := by rw [hT]; linarith [R.pow.2.2]
  have hN : NatScale ε l H.u H.h (4 - H.d) H.T := hN'.mono hε0 (hε' ▸ min_le_left _ _) hT0'
  have hh0 : 0 < H.h := hN.base.mesh.1
  have hh1 : H.h ≤ 1 := hN.base.mesh.2
  have hs1 : ∀ k, k ≠ 0 → stageTime H.u (k + 1) = levelScale H.u k := fun k hk => by
    unfold stageTime
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
  have ht0 : stageTime H.u 0 = 60 * Real.log H.u := by unfold stageTime; exact ite_eq_left rfl
  have ht1 : stageTime H.u 1 = insertTime H.u := by
    unfold stageTime; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hlast : lastLevel ≠ 0 := by unfold lastLevel numLate; omega
  obtain ⟨n, g, Ng, x, n₀, nd, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := nodes_through (l := l)
    (u := H.u) (h := H.h) (T := H.T) R.pow.2.1 hh0 hh1 hul (stageTime H.u) (lastLevel + 1)
    (by rw [ht0]; exact R.first.1) (fun k hk => by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, ht0, zero_add, ht1]; exact R.first.2.1
      · rcases Nat.eq_or_lt_of_le h0 with h1 | h1
        · obtain rfl : k = 1 := h1.symm
          rw [hs1 1 one_ne_zero, ht1]
          exact R.first.2.2
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hs1 j (by omega), hs1 (j + 1) (by omega)]
          exact R.step j (by omega) (by omega))
    (by rw [hs1 _ hlast, hT]; exact R.last) N0 AF D
  have hsize := fun r => hsize l H.u H.h (4 - H.d) H.T r
    (hN'.mono hε0 (hε' ▸ min_le_right _ _) hT0')
  have hphys : ∀ k ≤ lastLevel + 1, 0 ≤ physTime g H.h (nd k) ∧ physTime g H.h (nd k) ≤ H.T := by
    have hinc : ∀ k ≤ lastLevel + 1, n₀ ≤ nd k := by
      intro k
      induction k with
      | zero => exact fun _ => g5.le
      | succ k ih => exact fun h => (ih (by omega)).trans (g6 k (by omega)).le
    have hdec : ∀ j ≤ lastLevel + 1, nd (lastLevel + 1 - j) ≤ n := by
      intro j
      induction j with
      | zero => exact fun _ => g7.le
      | succ j ih =>
        intro h
        have h1 := g6 (lastLevel + 1 - (j + 1)) (by omega)
        rw [show lastLevel + 1 - (j + 1) + 1 = lastLevel + 1 - j by omega] at h1
        exact h1.le.trans (ih (by omega))
    intro k hk
    have h1 := hdec (lastLevel + 1 - k) (by omega)
    rw [show lastLevel + 1 - (lastLevel + 1 - k) = k by omega] at h1
    have h2 := gridTime_le g (hinc k hk)
    have h3 := gridTime_le g h1
    unfold physTime at g3 g4 ⊢
    constructor <;> linarith
  have hGex : ∀ k, ∃ G : CellGrid l, k ≤ lastLevel + 1 →
      (G.Comparable (1 / 2) 2 (ellAt H.u (gridTime g (nd k))) ∧ CyclicArcs G) ∧
        ∀ I, cellSet G I ∈ cutRects (l := l) (Finset.range (l + 1)) := fun k => by
    by_cases hk : k ≤ lastLevel + 1
    · obtain ⟨hk1, hk2⟩ := hphys k hk
      obtain ⟨-, -, -, h1, h2, -, -⟩ := hsize _ hk1 hk2
      have e : physTime g H.h (nd k) - 2 * Real.log H.h = gridTime g (nd k) := by
        unfold physTime; ring
      rw [e] at h2
      have h3 : ellAt H.u (gridTime g (nd k)) ≤ l := by
        refine le_trans ?_ h1
        unfold ellAt
        have h4 : gridTime g (nd k) ≤ H.T - 2 * Real.log H.h := by
          rw [← e]; linarith
        have h5 : 0 ≤ H.u := by linarith [R.pow.2.1]
        gcongr
      obtain ⟨G, h4, h5⟩ := cyclic_cells h2 h3
      exact ⟨G, fun _ => ⟨h4, h5⟩⟩
    · exact ⟨CellGrid.single l, fun h => absurd h hk⟩
  choose G hG using hGex
  refine ⟨n, g, n₀, nd, G, ⟨Ng, x, hN, g1, ⟨g2, g3⟩, g4⟩, ⟨g5, fun m hm => g6 m (by omega), g7,
    fun m hm => g8 m (by omega)⟩, ⟨?_, ?_, fun r => ⟨le_rfl, by linarith⟩, fun r hr hr' => ?_⟩,
    fun m _ hm => hG m hm⟩
  · rw [g9 0 (by omega), ht0]
  · rw [g9 1 (by omega), ht1]; exact ⟨le_rfl, by linarith⟩
  · rw [g9 (r + 1) (by omega), hs1 r (by omega)]

end AndersonEdge
