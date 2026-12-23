module

public import Anderson2D.Inner.LastResponse
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.PathSpaces
public import Anderson2D.Trans.RoundTrans

/-!
# The rounds of one evolution

The components tested at the rounds as clusters, the rows of the size `M` and the transfer at every
return of an evolution of §34.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-! ### The rows of the size `M` -/

/-- The rows of the size `M` read by the rounds, with one large constant `B` and one small constant
`δ`: the number of ordinary levels, the polynomial sizes, the weights, the rows of §34.3 at every
round and the sum of the charges. -/
structure RoundHost_Rows (pr : CenPar) (D₂ B δ M K p : ℝ) : Prop where
  /-- `1 ≤ M`. -/
  one_le : 1 ≤ M
  /-- `B ≤ Λ`. -/
  log : B ≤ Real.log M
  /-- `2 ≤ H`. -/
  two_le : 2 ≤ lvJ pr M
  /-- `1 ≤ K`. -/
  oneK : 1 ≤ K
  /-- `1 ≤ δK`. -/
  oneδ : 1 ≤ δ * K
  /-- The range of a residual. -/
  hop : M ^ D₂ ≤ K ^ (2 * D₂ + 4)
  /-- The size of a residual. -/
  size : (3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (B * p) ≤ K ^ (2 * D₂ + 4)
  /-- The weights of the ordinary levels. -/
  wt : ∀ j, 1 ≤ j → j ≤ lvJ pr M → lvU pr M j ≤ lastTime M
  /-- The rows of a round. -/
  rnd : ∀ r : ℕ, 1 ≤ r → r ≤ 500 → 0 < roundTime pr.C₁ pr.Rs M r ∧ 0 < roundA M r ∧
    roundA M r ≤ δ ∧ 1 ≤ δ * (roundA M r ^ 2 * roundTime pr.C₁ pr.Rs M r) ∧
    1 ≤ δ * (roundA M r * √K) ∧ Real.log M ≤ δ * (roundA M r * roundTime pr.C₁ pr.Rs M r) ∧
    roundTime pr.C₁ pr.Rs M (r - 1) ≤ δ * roundTime pr.C₁ pr.Rs M r ∧
    roundTime pr.C₁ pr.Rs M r ≤ lastTime M ∧
    logT B pr.c₃ pr.C₁ pr.Rs M K r * Real.log M ≤ δ * roundRtest pr.c₃ pr.C₁ pr.Rs M r ∧
    B * mPrev M r * roundA M r ≤ δ
  /-- The charges. -/
  chg : (∀ i, 0 ≤ charge B pr M K i) ∧
    ∑ i ∈ Finset.Icc 1 (lvJ pr M + 500), charge B pr M K i ≤ δ * K

/-- `D^x > 0`. -/
private theorem roundHost_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) x

/-- `D^x` increases in `x` for `M ≥ 1`. -/
private theorem roundHost_dPow_mono {M x y : ℝ} (hM : 1 ≤ M) (h : x ≤ y) : dPow M x ≤ dPow M y :=
  Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hM (by norm_num)) h

/-- `m_prev ≥ 0`. -/
theorem roundHost_mPrev_nonneg {M : ℝ} (hM : 1 ≤ M) (s : ℕ) : 0 ≤ mPrev M s := by
  have hd := fun x => (roundHost_dPow_pos (by linarith : 0 < M) x).le
  unfold mPrev
  split_ifs
  exacts [mul_nonneg (sq_nonneg _) (hd _), hd _, hd _]

/-- The rows hold for all large `M`. -/
theorem roundHost_rows (pr : CenPar) {D₂ B δ : ℝ} (hC₁ : 1 < pr.C₁) (hRs : 1 < pr.Rs)
    (hτ : 0 < pr.τ) (hc₃ : 0 < pr.c₃) (hD : 10 ≤ D₂) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange B M K p → RoundHost_Rows pr D₂ B δ M K p := by
  have hB0 : 0 < B := by linarith
  have hcp : 0 < cPath pr := by unfold cPath; positivity
  have hlog : ∀ᶠ M : ℝ in atTop, B ^ 2 * Real.log M ^ 2 ≤ M := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show (0 : ℝ) < (B ^ 2)⁻¹ by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M h h1
    rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  filter_upwards [trn_rows (C₁ := pr.C₁) (Rs := pr.Rs) (c₃ := pr.c₃) (d₁ := 1) (B := B) (δ := δ)
      hC₁ hRs hc₃ one_pos hB hδ, eventually_ge_atTop (1 : ℝ), hlog,
    eventually_ge_atTop ((3 + B) * B * B), Real.tendsto_log_atTop.eventually_ge_atTop B,
    path_schedule_eventually (cp := 1) (C₁ := pr.C₁) (R := pr.Rs) (c₃ := 1) one_pos
      (by linarith) hRs one_pos,
    path_rows (cp := cPath pr) (ε := cPath pr * Real.log 20 + 1) (C₁ := pr.C₁) (R := pr.Rs)
      (c₃ := 1) (B := B) (δ := 1) hcp (lt_add_one _) (by linarith) hRs one_pos hB0 one_pos,
    trn_charges pr hC₁ hRs hτ (B := B) (C := B) hB hB hδ]
    with M hrow hM1 hM2 hM3 hΛB hsch hpath hchg K p hr
  have hr0 := hr
  obtain ⟨hΛ, hK1, hK2, hp1, hp2⟩ := hr
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hK0 : 0 < K := by
    have : 0 < B * K := (div_pos hM0 hΛ0).trans_le hK1
    exact pos_of_mul_pos_right this hB0.le
  have honeδ : 1 ≤ δ * K := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hrow K p hr0 1 le_rfl (by norm_num)
    refine le_trans ?_ h
    have h1 : 1 ≤ Real.log M + termLen M := le_add_of_le_of_nonneg hΛ (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le hB h1
  have hMK : M ≤ K ^ 2 := by
    have h1 : M ≤ B * K * Real.log M := (div_le_iff₀ hΛ0).1 hK1
    have h2 : M ^ 2 ≤ (B * K * Real.log M) ^ 2 := pow_le_pow_left₀ hM0.le h1 2
    have h3 : (B * K * Real.log M) ^ 2 = B ^ 2 * Real.log M ^ 2 * K ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg K)
    nlinarith
  have hK1' : 1 ≤ K := by nlinarith
  have hMD : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hpow : M ^ D₂ * M ^ 2 ≤ K ^ (2 * D₂ + 4) := by
    rw [Real.rpow_add hK0, Real.rpow_mul hK0.le]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow hM0.le (by rw [Real.rpow_two]; exact hMK) (by linarith)
    · have h1 : K ^ (4 : ℝ) = (K ^ 2) ^ 2 := by
        rw [← pow_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1]
      exact pow_le_pow_left₀ hM0.le hMK 2
  have hD1 : 1 ≤ Transmission.transD M := by
    unfold Transmission.transD; exact Real.one_le_rpow hM1 (by norm_num)
  have hDM : Transmission.transD M ≤ M := by
    unfold Transmission.transD
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one M)
  refine ⟨hM1, hΛB, hsch.1, hK1', honeδ,
    (le_mul_of_one_le_right hMD.le (one_le_pow₀ hM1)).trans hpow, le_trans ?_ hpow,
    fun j h1 h2 => ?_, fun r h1 h5 => ?_, hchg K p hr0⟩
  · have h1 : K ^ (0.02 : ℝ) ≤ B * M :=
      ((Real.rpow_le_rpow_of_exponent_le hK1' (by norm_num)).trans_eq (Real.rpow_one K)).trans hK2
    have h2 : dPow M (1 / 320000) ≤ M :=
      ((Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one _)).trans hDM
    have h3 : M ^ 2 ≤ M ^ D₂ := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have h4 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ B * M ^ D₂ := by
      calc K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ B * M * M :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = B * M ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : 3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ (3 + B) * M ^ D₂ := by linarith
    calc _ ≤ (3 + B) * M ^ D₂ * (B * (B * M)) :=
          mul_le_mul h5 (mul_le_mul_of_nonneg_left hp2 (by linarith)) (by nlinarith) (by positivity)
      _ = M ^ D₂ * ((3 + B) * B * B * M) := by ring
      _ ≤ M ^ D₂ * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM3 hM0.le) hMD.le
      _ = _ := by ring
  · have h3 : M / (2 * B * (1 + Real.log M)) ≤ K := by
      rw [div_le_iff₀ (by positivity)]
      have h4 := (div_le_iff₀ hΛ0).1 hK1
      nlinarith [mul_pos (mul_pos hB0 hK0) hΛ0, mul_pos hB0 hK0]
    have h4 := ((hpath K h3).1 j h1 h2).1
    unfold lvU
    rw [ite_eq_left h2]
    refine h4.trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (roundHost_dPow_mono hM1 (by norm_num)) hM0.le
  · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, -, -, -, -, -, -, -, -, r18⟩ := hrow K p hr0 r h1 h5
    exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r18⟩

/-! ### The residuals of a set of supertiles -/

section Residuals

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
  {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of one supertile vanishes off its residual cells. -/
private theorem roundHost_tile_zero (h : ResidOK D₂ M K tile C r) {A : TileIndex N₁ N₂}
    {x z : Site L} (hx : x ∉ r.cells A ∨ z ∉ r.cells A) : (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, hl, hd, -⟩ := h A
  rw [Matrix.add_apply, hl x z hx, zero_add, rdiag, diagonal_apply]
  split_ifs with hxz
  · subst hxz
    rw [hd x (by tauto), Complex.ofReal_zero]
  · rfl

/-- One supertile meets each row. -/
private theorem roundHost_apply (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x z : Site L) :
    r.Δ S x z = if tile x ∈ S then (r.lr (tile x) + rdiag (r.dg (tile x))) x z else 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  have h0 : ∀ A ∈ S, A ≠ tile x → (r.lr A + rdiag (r.dg A)) x z = 0 := fun A _ hA =>
    roundHost_tile_zero h (Or.inl fun hx => hA ((h A).2.2.1 x hx).symm)
  split_ifs with hS
  · exact Finset.sum_eq_single_of_mem _ hS h0
  · exact Finset.sum_eq_zero fun A hA => h0 A hA fun e => hS (e ▸ hA)

/-- The change vanishes off the residual cells. -/
private theorem roundHost_supp (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (hx : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  classical
  rw [roundHost_apply h]
  split_ifs with hS
  · refine roundHost_tile_zero h (hx.imp ?_ ?_) <;>
      exact fun h1 h2 => h1 (Finset.mem_biUnion.2 ⟨_, hS, h2⟩)
  · rfl

/-- The change is real symmetric. -/
private theorem roundHost_sym (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) := by
  refine ⟨?_, fun x z => ?_⟩
  · refine isSelfAdjoint_sum S fun A _ => ?_
    exact IsSelfAdjoint.add (h A).2.1.1
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (r.dg A x)))
  · rw [roundHost_apply h]
    split_ifs
    · rw [Matrix.add_apply, Complex.add_im, (h _).2.1.2, zero_add, rdiag, diagonal_apply]
      split_ifs <;> simp
    · rfl

/-- The range and the row sums of the change. -/
private theorem roundHost_hop (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M)
    (S : Finset (TileIndex N₁ N₂)) {Kp : ℝ} (hK : M ^ D₂ ≤ Kp) : HopRange (r.Δ S) Kp := by
  have hP : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM _
  have hoff : ∀ x z, x ≠ z → ‖r.Δ S x z‖ ≤ ‖r.lr (tile x) x z‖ := fun x z hxz => by
    rw [roundHost_apply h]
    split_ifs
    · rw [Matrix.add_apply, rdiag, diagonal_apply_ne _ hxz, add_zero]
    · rw [norm_zero]; exact norm_nonneg _
  have hh := fun A => (h A).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    have h1 := hoff x z hne
    rw [(hh (tile x)).1 x z (hK.trans_lt hxz), norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  · refine le_trans (Finset.sum_le_sum fun z hz => ?_) (((hh (tile x)).2 x).trans hK)
    exact hoff x z (Finset.ne_of_mem_erase hz).symm

/-- The number of residual cells and the norm of the change. -/
private theorem roundHost_size (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) + ‖r.Δ S‖ ≤ M ^ D₂ * S.card +
      (2 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * ∑ A ∈ S, r.B A := by
  classical
  have hc : 0 ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (Real.rpow_nonneg hM _) _)
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) := by
    have h0 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h0.trans (Finset.sum_le_sum fun A _ => ?_)
    exact (h A).2.2.2.2.2.2.2.2.1
  have h2 : ‖r.Δ S‖ ≤ ∑ A ∈ S, (M ^ D₂ * r.B A +
      K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (norm_add_le _ _).trans ?_)
    obtain ⟨hB, -, -, -, -, hm, hu, -, -, -, hn, -⟩ := h A
    refine add_le_add hn ?_
    unfold rdiag
    rw [l2_opNorm_diagonal]
    by_cases hAC : A ∈ C
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun x => |r.dg A x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)).trans (hm hAC).2
    · rw [(hu hAC).1]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      simpa using mul_nonneg hc hB
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- The change of `S` agrees with that of a larger set on a row without other residual cells. -/
private theorem roundHost_local (h : ResidOK D₂ M K tile C r) {S O : Finset (TileIndex N₁ N₂)}
    (hSO : S ⊆ O) {x : Site L} (hx : x ∈ r.cells (tile x) → tile x ∈ O → tile x ∈ S)
    (z : Site L) : r.Δ O x z = r.Δ S x z := by
  rw [roundHost_apply h, roundHost_apply h]
  by_cases h1 : x ∈ r.cells (tile x)
  · by_cases h2 : tile x ∈ O
    · rw [ite_eq_left h2, ite_eq_left (hx h1 h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (hSO h3)]
  · rw [roundHost_tile_zero h (Or.inl h1)]
    simp

/-- The range of the change lies in the coordinates of the support. -/
private theorem roundHost_src (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x : Site L) : srcSpace (r.Δ S) x ⊆ srcSpace (projOn (r.supp S)) x := by
  rintro ξ ⟨u, t, rfl⟩
  refine ⟨r.Δ S *ᵥ u, t, ?_⟩
  congr 1
  funext y
  unfold projOn
  rw [mulVec_diagonal]
  split_ifs with hy
  · rw [one_mul]
  · rw [zero_mul]
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun z _ => by rw [roundHost_supp h S (Or.inl hy), zero_mul]

/-- `‖M‖` bounds `M` in the sense of (5.1). -/
private theorem roundHost_opNorm (A : Matrix (Site L) (Site L) ℂ) : OpNormLe A ‖A‖ := by
  intro v
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- The change of a set of supertiles with bounded weight and number is a patch with polynomial
range. -/
private theorem roundHost_patch (h : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 1 ≤ K)
    {S : Finset (TileIndex N₁ N₂)} {X Kp : ℝ} (hS : ∑ A ∈ S, r.B A ≤ X) (hc : (S.card : ℝ) ≤ X)
    (hK1 : M ^ D₂ ≤ Kp)
    (hK2 : (3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * X ≤ Kp) :
    IsPatch (r.Δ S) (r.supp S) Kp ∧ HopRange (r.Δ S) Kp := by
  have hM0 : 0 ≤ M := by linarith
  refine ⟨⟨fun x z hx => roundHost_supp h _ hx, roundHost_sym h _, ‖r.Δ S‖, norm_nonneg _,
    roundHost_opNorm _, ?_⟩, roundHost_hop h hM0 _ hK1⟩
  refine (roundHost_size h hM0 (by linarith) S).trans (le_trans ?_ hK2)
  have hP : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM0 _
  have hc' : 0 ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.rpow_nonneg hM0 _) _)
  have k1 := mul_le_mul_of_nonneg_left hc hP
  have k2 := mul_le_mul_of_nonneg_left hS (add_nonneg (mul_nonneg zero_le_two hP) hc')
  linarith

end Residuals

/-! ### The clusters of a tested component -/

/-- A function of a finite-valued variable with measurable fibres has measurable events. -/
private theorem roundHost_factor {Ω β : Type*} {m : MeasurableSpace Ω} [Finite β] {f : Ω → β}
    (hf : ∀ b, MeasurableSet[m] {ω | f ω = b}) {p : Ω → Prop}
    (hp : ∀ ω ω', f ω = f ω' → p ω → p ω') : MeasurableSet[m] {ω | p ω} := by
  have e : {ω | p ω} = ⋃ b ∈ f '' {ω | p ω}, {ω | f ω = b} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨f ω, ⟨ω, h, rfl⟩, rfl⟩, fun ⟨_, ⟨ω', h, h1⟩, h2⟩ =>
      hp ω' ω (h1.trans h2.symm) h⟩
  rw [e]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun b _ => hf b

/-- A listed set belongs to `X` or is empty. -/
private theorem roundHost_enum_mem {α : Type*} {m : ℕ} (X : Finset (Finset α)) (c : Fin m) :
    lastResponse_enum m X c ∈ X ∨ lastResponse_enum m X c = ∅ := by
  unfold lastResponse_enum
  by_cases h : (c : ℕ) < X.toList.length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact Finset.mem_toList.1 (List.getElem_mem h)
  · right
    exact List.getD_eq_default _ _ (not_lt.1 h)

/-- Every set of `X` is listed when `|X| ≤ m`. -/
private theorem roundHost_enum_surj {α : Type*} {m : ℕ} {X : Finset (Finset α)}
    (hX : X.card ≤ m) {Q : Finset α} (hQ : Q ∈ X) : ∃ c : Fin m, lastResponse_enum m X c = Q := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem (Finset.mem_toList.2 hQ)
  refine ⟨⟨i, by rw [Finset.length_toList] at hi; omega⟩, ?_⟩
  unfold lastResponse_enum
  rw [List.getD_eq_getElem _ _ hi, h]

/-- Different indices list different sets, or an empty one. -/
private theorem roundHost_enum_inj {α : Type*} {m : ℕ} (X : Finset (Finset α)) {c c' : Fin m}
    (hc : c ≠ c') (h : lastResponse_enum m X c = lastResponse_enum m X c') :
    lastResponse_enum m X c = ∅ := by
  by_cases h1 : (c : ℕ) < X.toList.length
  · by_cases h2 : (c' : ℕ) < X.toList.length
    · unfold lastResponse_enum at h
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h
      exact absurd (Fin.ext ((X.nodup_toList.getElem_inj_iff).1 h)) hc
    · rw [h]
      exact List.getD_eq_default _ _ (not_lt.1 h2)
  · exact List.getD_eq_default _ _ (not_lt.1 h1)

/-- Two sets of `comps G X` with a common point are equal. -/
private theorem roundHost_comps_disj {α : Type*} {G : SimpleGraph α} {X P Q : Finset α}
    (hP : P ∈ comps G X) (hQ : Q ∈ comps G X) {x : α} (h1 : x ∈ P) (h2 : x ∈ Q) : P = Q :=
  (graphs_eq_compOf hP h1).symm.trans (graphs_eq_compOf hQ h2)

/-- Sites of one part: every edge joins two tiles with sites at distance at most `s`, and a tile
has diameter at most `w`. -/
private theorem roundHost_part_diam {L : ℕ} [NeZero L] {α : Type*} {tile : Site L → α}
    {G : SimpleGraph α} {X P : Finset α} {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hG : ∀ A A', G.Adj A A' → ∃ x z, tile x = A ∧ tile z = A' ∧ (torusDist x z : ℝ) ≤ s)
    (hT : ∀ x z, tile x = tile z → (torusDist x z : ℝ) ≤ w) (hP : P ∈ comps G X) {x z : Site L}
    (hx : tile x ∈ P) (hz : tile z ∈ P) :
    (torusDist x z : ℝ) ≤ X.card * (s + w) + w := by
  classical
  have hP' := graphs_eq_compOf hP hx
  rw [← hP'] at hz
  obtain ⟨hxX, hzX, hr⟩ := graphs_mem_compOf.1 hz
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen : p.length < X.card := by
    have h := hp.length_lt
    simpa using h
  have key : ∀ (u v : (X : Set α)) (q : (G.induce (X : Set α)).Walk u v) (x z : Site L),
      tile x = u → tile z = v → (torusDist x z : ℝ) ≤ q.length * (s + w) + w := by
    intro u v q
    induction q with
    | nil =>
      intro x z hx hz
      simpa using hT x z (hx.trans hz.symm)
    | @cons u v' v hadj q ih =>
      intro x z hx hz
      obtain ⟨a, b, ha, hb, hab⟩ := hG u v' hadj
      have h1 := hT x a (hx.trans ha.symm)
      have h2 := ih b z hb hz
      have t1 : (torusDist x z : ℝ) ≤ torusDist x a + torusDist a z := by
        exact_mod_cast transferSquares_torusDist_triangle x a z
      have t2 : (torusDist a z : ℝ) ≤ torusDist a b + torusDist b z := by
        exact_mod_cast transferSquares_torusDist_triangle a b z
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith
  refine (key _ _ p x z rfl rfl).trans ?_
  have : (p.length : ℝ) ≤ X.card := by exact_mod_cast hlen.le
  nlinarith


section Clusters

variable (h : TrnHost)

/-- The clusters of a set `P` of supertiles: the residual cells of its parts in the actual graph of
the level `p`. -/
def roundHost_cl (pr : CenPar) (M : ℝ) (p m : ℕ) (P : Finset (TileIndex h.N₁ h.N₂)) (c : Fin m)
    (ω : h.Ω) : Finset (Site h.L) :=
  (h.rs ω).supp (lastResponse_enum m (comps ((h.gdT pr M ω).act p) P) c)

/-- The clusters cover the residual cells of the component. -/
private theorem roundHost_cl_union {pr : CenPar} {M : ℝ} {p m : ℕ}
    {P : Finset (TileIndex h.N₁ h.N₂)} {ω : h.Ω}
    (hc : (comps ((h.gdT pr M ω).act p) P).card ≤ m) :
    (Finset.univ.biUnion fun c => roundHost_cl h pr M p m P c ω) = (h.rs ω).supp P := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, roundHost_cl, Resid.supp]
  constructor
  · rintro ⟨c, A, hA, hx⟩
    rcases roundHost_enum_mem (comps ((h.gdT pr M ω).act p) P) c with h1 | h1
    · exact ⟨A, graphs_subset h1 hA, hx⟩
    · rw [h1] at hA
      exact absurd hA (Finset.notMem_empty A)
  · rintro ⟨A, hA, hx⟩
    obtain ⟨c, hc⟩ := roundHost_enum_surj hc
      (graphs_mem_comps.2 ⟨A, hA, rfl⟩ : compOf ((h.gdT pr M ω).act p) P A ∈ _)
    exact ⟨c, A, by rw [hc]; exact graphs_self_mem _ hA, hx⟩

variable {h} {lo : TrnLow} {pr : CenPar} {e M B δ : ℝ}

/-- The times of the rounds. -/
theorem roundHost_lvT (pr : CenPar) (M : ℝ) (r : ℕ) :
    lvT pr M (lvJ pr M + r) = roundTime pr.C₁ pr.Rs M r := by
  unfold lvT
  split_ifs with hr
  · obtain rfl : r = 0 := by omega
    simp [roundTime, dPow, lvJ]
  · rw [Nat.add_sub_cancel_left]

/-- `m ≤ H₃m_prev` parts are at most `K`. -/
theorem roundHost_parts {K p : ℝ} (hrow : RoundHost_Rows pr lo.D₂ B δ M K p) (hδ1 : δ ≤ 1)
    (hH₃ : pr.H₃ ≤ B) {r m : ℕ} (h1 : 1 ≤ r) (h5 : r ≤ 500)
    (hm : (m : ℝ) ≤ pr.H₃ * mPrev M r) :
    (m : ℝ) ≤ B * mPrev M r ∧ (m : ℝ) * roundA M r ≤ δ ∧ (m : ℝ) ≤ K := by
  obtain ⟨-, ha, -, -, r5, -, -, -, -, r10⟩ := hrow.rnd r h1 h5
  have hM0 : 0 < M := by linarith [hrow.one_le]
  have hmP := roundHost_mPrev_nonneg hrow.one_le r
  have hm1 : (m : ℝ) ≤ B * mPrev M r := hm.trans (mul_le_mul_of_nonneg_right hH₃ hmP)
  have hm2 : (m : ℝ) * roundA M r ≤ δ := (mul_le_mul_of_nonneg_right hm1 ha.le).trans r10
  refine ⟨hm1, hm2, ?_⟩
  have hK := hrow.oneK
  have hs : √K ≤ K := by
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ K), Real.one_le_sqrt.2 hK]
  have h3 : 1 ≤ roundA M r * √K :=
    r5.trans (mul_le_of_le_one_left (mul_nonneg ha.le (Real.sqrt_nonneg _)) hδ1)
  calc (m : ℝ) ≤ m * (roundA M r * √K) := le_mul_of_one_le_right (Nat.cast_nonneg _) h3
    _ = m * roundA M r * √K := by ring
    _ ≤ 1 * √K := mul_le_mul_of_nonneg_right (hm2.trans hδ1) (Real.sqrt_nonneg _)
    _ ≤ K := by rw [one_mul]; exact hs

/-- The clusters of a component of the round `r` satisfy the premises of §30.4 at the scale `a_r`:
diameters `log(1 + diam) ≤ ηt_r` and total size `≤ ηa_rt_r`. -/
theorem roundHost_clusterOK {η : ℝ} (hok : h.OK lo pr e M)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) (hD : 10 ≤ lo.D₂) (hC₁ : 1 < pr.C₁)
    (hB : lo.Cq + 1 ≤ B) (hB1 : 1 ≤ B) (hH₃ : pr.H₃ ≤ B) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : (30 * pr.C₁ + 4 * lo.D₂ + 40) * δ ≤ η) {r m : ℕ} (h1 : 1 ≤ r) (h5 : r ≤ 500)
    (hm : (m : ℝ) ≤ pr.H₃ * mPrev M r) {ω : h.Ω} (hω : ω ∈ h.warm)
    {P : Finset (TileIndex h.N₁ h.N₂)} (hw : ∑ A ∈ P, (h.rs ω).B A ≤ B * pVol h.L)
    (hc : (P.card : ℝ) ≤ B * pVol h.L) :
    ClusterOK (1 / h.K M) (roundTime pr.C₁ pr.Rs M r) (roundA M r) η
      fun c => roundHost_cl h pr M (lvJ pr M + (r - 1)) m P c ω := by
  classical
  obtain ⟨hT, ha, -, -, -, r6, r7, -⟩ := hrow.rnd r h1 h5
  obtain ⟨-, -, hmK⟩ := roundHost_parts hrow hδ1 hH₃ h1 h5 hm
  set T := roundTime pr.C₁ pr.Rs M r with hTd
  set a := roundA M r with had
  have hres := (hok.resid ω hω).1
  have hM1 := hrow.one_le
  have hK1 := hrow.oneK
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < h.K M := by linarith
  have hΛ : 1 ≤ Real.log M := hB1.trans hrow.log
  have hΛ0 : 0 < Real.log M := by linarith
  have hBM : B ≤ M := hrow.log.trans (Real.log_le_self hM0.le)
  have haδ : a ≤ 1 := (hrow.rnd r h1 h5).2.2.1.trans hδ1
  have hp : pVol h.L ≤ B * M :=
    hok.range.1.2.2.2.2.trans (mul_le_mul_of_nonneg_right hB hM0.le)
  have hlogK0 : 0 ≤ Real.log (h.K M) := Real.log_nonneg hK1
  have hlogK : Real.log (h.K M) ≤ 2 * Real.log M := by
    have h3 : h.K M ≤ M ^ 2 := by
      have := hok.range.1.2.2.1.trans (mul_le_mul_of_nonneg_right hB hM0.le)
      nlinarith
    have := Real.log_le_log hK0 h3
    rwa [Real.log_pow] at this
  have hcell : ∀ (Q : Finset (TileIndex h.N₁ h.N₂)) x, x ∈ (h.rs ω).supp Q → h.tile x ∈ Q := by
    intro Q x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
    rw [(hres A).2.2.1 x hxA]
    exact hA
  have haT : 0 < a * T := mul_pos ha hT
  have hΛa : Real.log M ≤ δ * T := r6.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hT.le haδ) hδ0.le)
  have hC0 : 0 ≤ 30 * pr.C₁ := by linarith
  set G := (h.gdT pr M ω).act (lvJ pr M + (r - 1)) with hG
  refine ⟨fun c x hx z hz => ?_, fun c c' hcc => ?_, ?_⟩
  · have hx' := hcell _ x hx
    have hz' := hcell _ z hz
    rcases roundHost_enum_mem (comps G P) c with q | q
    swap
    · rw [q] at hx'
      exact absurd hx' (Finset.notMem_empty _)
    obtain ⟨t, ht⟩ : ∃ t, t = roundTime pr.C₁ pr.Rs M (r - 1) := ⟨_, rfl⟩
    have hj2 : 2 ≤ lvJ pr M + (r - 1) := by have := hrow.two_le; omega
    have ht0 : 0 ≤ t := by
      rw [ht, ← roundHost_lvT, ← hok.nodes.1 _ (by omega) (by omega)]
      exact chain_time_nonneg _ _
    have ht1 : roundTime pr.C₁ pr.Rs M 0 ≤ t := by
      have h3 : 0 ≤ levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) := by
        have h4 : lvT pr M (lvJ pr M) = levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) := by
          unfold lvT
          rw [ite_eq_left le_rfl]
          rfl
        rw [← h4, ← hok.nodes.1 _ (by have := hrow.two_le; omega) (by omega)]
        exact chain_time_nonneg _ _
      rw [ht]
      unfold roundTime
      refine mul_le_mul_of_nonneg_left (roundHost_dPow_mono hM1 ?_) h3
      rw [Nat.cast_zero, mul_zero]
      positivity
    have ht2 : t ≤ δ * T := by rw [ht]; exact r7
    set W := M ^ (30 * pr.C₁) * Real.log M ^ 2 with hW
    have hP1 : 1 ≤ M ^ (30 * pr.C₁) := Real.one_le_rpow hM1 hC0
    have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hΛ)
    have hs1 : 1 ≤ Real.exp (11 * t) := Real.one_le_exp (by linarith)
    have hdist := roundHost_part_diam (tile := h.tile) (s := Real.exp (11 * t)) (w := 2 * W)
      (Real.exp_pos _).le (by linarith) (fun A A' hA => ?_) (fun x z hxz => ?_) q hx' hz'
    · have hcard : (P.card : ℝ) ≤ M ^ 3 := by
        have h3 : B * pVol h.L ≤ M * (M * M) :=
          mul_le_mul hBM (hp.trans (mul_le_mul_of_nonneg_right hBM hM0.le))
            (by linarith [hok.range.1.2.2.2.1]) hM0.le
        calc (P.card : ℝ) ≤ M * (M * M) := hc.trans h3
          _ = M ^ 3 := by ring
      have h3 : 1 + (torusDist x z : ℝ) ≤ 2 * M ^ 3 * (Real.exp (11 * t) * (3 * W)) := by
        have q1 : (P.card : ℝ) * (Real.exp (11 * t) + 2 * W) ≤
            M ^ 3 * (Real.exp (11 * t) + 2 * W) :=
          mul_le_mul_of_nonneg_right hcard (by linarith)
        have q2 : Real.exp (11 * t) + 2 * W ≤ Real.exp (11 * t) * (3 * W) := by nlinarith
        have q3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
        have q4 := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ M ^ 3)
        have q5 : Real.exp (11 * t) + 2 * W ≤ M ^ 3 * (Real.exp (11 * t) * (3 * W)) :=
          q2.trans (le_mul_of_one_le_left (by linarith) q3)
        linarith
      refine (Real.log_le_log (by positivity) h3).trans ?_
      have e1 : Real.log W = 30 * pr.C₁ * Real.log M + 2 * Real.log (Real.log M) := by
        rw [hW, Real.log_mul (by positivity) (by positivity), Real.log_rpow hM0, Real.log_pow]
        push_cast
        ring
      have hll : Real.log (Real.log M) ≤ Real.log M := by
        linarith [Real.log_le_sub_one_of_pos hΛ0]
      have h23 : Real.log 2 ≤ 1 ∧ Real.log 3 ≤ 2 := by
        constructor
        · linarith [Real.log_two_lt_d9]
        · linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp, e1]
      push_cast
      have h4 : (30 * pr.C₁ + 8) * Real.log M ≤ (30 * pr.C₁ + 8) * (δ * T) :=
        mul_le_mul_of_nonneg_left hΛa (by linarith)
      have h5 := mul_le_mul_of_nonneg_right hη hT.le
      have h6 : 0 ≤ lo.D₂ * (δ * T) := mul_nonneg (by linarith) (mul_pos hδ0 hT).le
      nlinarith
    · obtain ⟨hs, hs', hG'⟩ := hok.edges
      rcases hA with hA | hA
      · obtain ⟨-, x, z, q1, q2, q3⟩ := (hG' _ hj2 A A').1 hA
        refine ⟨x, z, q1, q2, q3.trans (Real.exp_le_exp.2 ?_)⟩
        rw [roundHost_lvT, ← ht]
        linarith
      · have hA' : (h.Gs (lvJ pr M)).Adj A A' := by
          rcases Nat.eq_zero_or_pos (r - 1) with h0 | h0
          · have := hA.1
            rwa [h0, add_zero] at this
          · rw [← hs' (lvJ pr M + (r - 1)) (by omega)]
            exact hA.1
        obtain ⟨-, x, z, q1, q2, q3⟩ := (hs _ hrow.two_le le_rfl A A').1 hA'
        refine ⟨x, z, q1, q2, q3.trans (Real.exp_le_exp.2 ?_)⟩
        have h3 := roundHost_lvT pr M 0
        rw [add_zero] at h3
        rw [h3]
        linarith
    · refine (hok.tiles _ _ x z rfl hxz.symm).2.trans_eq ?_
      have : indexDist (h.tile x) (h.tile x) = 0 := by simp [indexDist, cyclicDist]
      rw [this]
      push_cast
      ring
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have h1 := hcell _ x hx
    have h2 := hcell _ x hx'
    rcases roundHost_enum_mem (comps G P) c with q1 | q1
    swap
    · rw [q1] at h1
      exact absurd h1 (Finset.notMem_empty _)
    rcases roundHost_enum_mem (comps G P) c' with q2 | q2
    swap
    · rw [q2] at h2
      exact absurd h2 (Finset.notMem_empty _)
    have q3 := roundHost_enum_inj _ hcc (roundHost_comps_disj q1 q2 h1 h2)
    rw [q3] at h1
    exact absurd h1 (Finset.notMem_empty _)
  · have hsub : (Finset.univ.biUnion fun c => roundHost_cl h pr M (lvJ pr M + (r - 1)) m P c ω) ⊆
        (h.rs ω).supp P := by
      intro x hx
      obtain ⟨c, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.1 hx
      rcases roundHost_enum_mem (comps G P) c with h1 | h1
      · exact Finset.mem_biUnion.2 ⟨A, graphs_subset h1 hA, hx⟩
      · rw [h1] at hA
        exact absurd hA (Finset.notMem_empty A)
    obtain ⟨⟨-, -, t, ht, -, hsize⟩, -⟩ :=
      roundHost_patch hres hM1 hK1 hw hc hrow.hop hrow.size
    have hlogn : ∀ {n : ℕ} {X : ℝ}, (n : ℝ) ≤ X → 1 ≤ X → Real.log n ≤ Real.log X := by
      intro n X hn hX
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg hX
      · exact Real.log_le_log (by exact_mod_cast h0) hn
    have l1 := hlogn (X := h.K M ^ (2 * lo.D₂ + 4)) (n := (Finset.univ.biUnion
        fun c => roundHost_cl h pr M (lvJ pr M + (r - 1)) m P c ω).card)
      ((Nat.cast_le.2 (Finset.card_le_card hsub)).trans (by linarith))
      (Real.one_le_rpow hK1 (by linarith))
    rw [Real.log_rpow hK0] at l1
    have l2 := hlogn hmK hK1
    rw [one_div_one_div]
    have l3 : (2 * lo.D₂ + 6) * Real.log (h.K M) ≤ (2 * lo.D₂ + 6) * (2 * (δ * (a * T))) :=
      mul_le_mul_of_nonneg_left (hlogK.trans (by linarith)) (by linarith)
    have l4 := mul_le_mul_of_nonneg_right hη haT.le
    have l5 : 0 ≤ pr.C₁ * (δ * (a * T)) := mul_nonneg (by linarith) (mul_pos hδ0 haT).le
    have l6 : 0 ≤ δ * (a * T) := (mul_pos hδ0 haT).le
    nlinarith

end Clusters

/-! ### The data of the estimates on one evolution -/

/-- The static selection is a function of the costs: its values are events of the past. -/
private theorem roundHost_static_meas {Ω α : Type*} {m : MeasurableSpace Ω} [Fintype α]
    (G : ℕ → SimpleGraph α) (B : Ω → α → ℝ) (θ : ℕ → ℝ) (hB : ∀ x, Measurable[m] fun ω => B ω x)
    (h : ℕ) (U : Finset α) : MeasurableSet[m] {ω | staticSel G (B ω) θ h = U} := by
  classical
  have key : ∀ q : Ω → α → Prop, (∀ x, MeasurableSet[m] {ω | q ω x}) → ∀ X U : Finset α,
      MeasurableSet[m] {ω | ∀ x, (x ∈ X ∧ q ω x) ↔ x ∈ U} := by
    intro q hq X U
    have e : {ω | ∀ x, (x ∈ X ∧ q ω x) ↔ x ∈ U} =
        ⋂ x, {ω | (x ∈ X ∧ q ω x) ↔ x ∈ U} := by ext; simp
    rw [e]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ X <;> by_cases hU : x ∈ U
    · simpa [hx, hU] using hq x
    · simp only [hx, hU, true_and, iff_false]
      exact (hq x).compl
    · simp [hx, hU]
    · simp [hx, hU]
  induction h generalizing U with
  | zero =>
    have e : {ω | staticSel G (B ω) θ 0 = U} =
        {ω | ∀ x, (x ∈ (Finset.univ : Finset α) ∧ 0 < B ω x) ↔ x ∈ U} := by
      ext ω
      simp only [Set.mem_ofPred_eq, staticSel, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    exact key _ (fun x => measurableSet_lt measurable_const (hB x)) _ _
  | succ h ih =>
    have e : {ω | staticSel G (B ω) θ (h + 1) = U} = ⋃ X : Finset α,
        {ω | staticSel G (B ω) θ h = X} ∩
          {ω | ∀ x, (x ∈ X ∧ θ (h + 1) < compWeight (G (h + 1)) X (B ω) x) ↔ x ∈ U} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_eq_left']
      simp only [staticSel, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    refine MeasurableSet.iUnion fun X => MeasurableSet.inter ?_ (key _ (fun x => ?_) X U)
    · exact ih X
    · refine measurableSet_lt measurable_const ?_
      unfold compWeight
      exact Finset.measurable_fun_sum _ fun y _ => hB y

section Family

variable (h : TrnHost)

open Classical in
/-- The sets of supertiles in the count of §34.4: nonempty, of tree cost at most `83p`. -/
def roundHost_sets : Finset (Finset (TileIndex h.N₁ h.N₂)) :=
  Finset.univ.filter fun P => P.Nonempty ∧ treeCost P ≤ 83 * pVol h.L

/-- The event at a return `i` in the rounds: all tests pass, the entries obey (34.13) [trn:logs],
and every tested component is in the count and obeys the bounds (34.9)–(34.11). -/
def roundHost_ev (pr : CenPar) (M : ℝ) (i : ℕ) : Set h.Ω :=
  {ω | h.PassAt pr M i ω ∧
    LogCapLe (h.dR ω i) (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (i - lvJ pr M)) ∧
    ∀ P, h.Tst pr M ω i P → P ∈ roundHost_sets h ∧ ∑ A ∈ P, (h.rs ω).B A ≤ pr.H₃ * pVol h.L ∧
      (P.card : ℝ) ≤ pr.H₃ * pVol h.L ∧
      ((comps ((h.gdT pr M ω).act (i - 1)) P).card : ℝ) ≤ pr.H₃ * mPrev M (i - lvJ pr M)}

/-- The set of supertiles with the number `f` in the count. -/
def roundHost_set (f : ℕ) : Finset (TileIndex h.N₁ h.N₂) := (roundHost_sets h).toList.getD f ∅

open Classical in
/-- The data of the first contact on one evolution of §34: at the ordinary levels the tested
components on the warm event, at the rounds the clusters of every set in the count at the scale
`a_s`, with at most `H₃m_prev` pieces, when they satisfy the premises of §30.4. -/
def roundHost_fam (pr : CenPar) (M η : ℝ) : RoundCore_Fam h.L h.n h.Ωs where
  nc p := if p < lvJ pr M then h.R.nc p else 0
  cmp p c ω := if p < lvJ pr M ∧ c < h.R.nc p ∧ ω ∈ h.warm then h.R.comp p c ω else 0
  sup p c ω := if p < lvJ pr M ∧ c < h.R.nc p ∧ ω ∈ h.warm then h.R.supp p c ω else ∅
  num p := if p < lvJ pr M then 0 else (roundHost_sets h).card
  sc p _ := roundA M (p + 1 - lvJ pr M)
  cl p _ := ⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊
  S p f c ω := if ClusterOK (1 / h.K M) (roundTime pr.C₁ pr.Rs M (p + 1 - lvJ pr M))
      (roundA M (p + 1 - lvJ pr M)) η
      (fun c => roundHost_cl h pr M p ⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊ (roundHost_set h f) c ω)
    then roundHost_cl h pr M p ⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊ (roundHost_set h f) c ω else ∅
  Q i := if lvJ pr M < i ∧ i < lvJ pr M + 500 then roundHost_ev h pr M i else Set.univ

variable {h} {lo : TrnLow} {pr : CenPar} {e M : ℝ}

/-- An event that depends only on the marked set and on the residual cells is an event of the past
at the start. -/
private theorem roundHost_warm_meas (hok : h.OK lo pr e M) {p : h.Ω → Prop}
    (hp : ∀ ω ω', (∀ j, (h.gdT pr M ω).act j = (h.gdT pr M ω').act j) →
      (h.rs ω).cells = (h.rs ω').cells → p ω → p ω') :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | p ω} := by
  have hw := hok.warmData.1
  refine roundHost_factor (f := fun ω => ((h.gdT pr M ω).marked, (h.rs ω).cells)) ?_
    fun ω ω' he => ?_
  · rintro ⟨U, V⟩
    have e : {ω | ((h.gdT pr M ω).marked, (h.rs ω).cells) = (U, V)} =
        {ω | (h.gdT pr M ω).marked = U} ∩ ⋂ A, {ω | (h.rs ω).cells A = V A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_iInter,
        funext_iff]
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun A => (hw A).2.2.2 (V A))
    exact roundHost_static_meas h.Gs (fun ω => (h.rs ω).B)
      (fun j => (Real.log M)⁻¹ ^ 2 * lvU pr M j) (fun A => (hw A).1) (lvJ pr M) U
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    refine hp ω ω' (fun j => ?_) h2
    ext x y
    change ((h.Ga j).Adj x y ∨ ((h.Gs j).Adj x y ∧ x ∈ (h.gdT pr M ω).marked ∧
      y ∈ (h.gdT pr M ω).marked)) ↔ ((h.Ga j).Adj x y ∨ ((h.Gs j).Adj x y ∧
        x ∈ (h.gdT pr M ω').marked ∧ y ∈ (h.gdT pr M ω').marked))
    rw [h1]

/-- The clusters are functions of the history at the start. -/
theorem roundHost_S_meas (hok : h.OK lo pr e M) (η : ℝ) (p f : ℕ)
    (c : Fin ((roundHost_fam h pr M η).cl p f)) :
    SetMeas (h.R.ret p) ((roundHost_fam h pr M η).S p f c) := by
  classical
  intro U
  refine gridPast_mono (hok.coh.1.monotone (Nat.zero_le p)) _
    (roundHost_warm_meas (pr := pr) hok fun ω ω' h1 h2 h3 => ?_)
  have e : ∀ m P (c : Fin m), roundHost_cl h pr M p m P c ω' = roundHost_cl h pr M p m P c ω := by
    intro m P c
    unfold roundHost_cl Resid.supp
    rw [h1, h2]
  rw [← h3]
  simp only [roundHost_fam, e]
  split_ifs
  exacts [e _ _ c, rfl]

/-- The events at the returns of the rounds are events of the past. -/
theorem roundHost_Q_meas (hok : h.OK lo pr e M) (hq : 0 < lo.gp.q ∧ lo.gp.q < 1) (η : ℝ)
    (i : ℕ) : MeasurableSet[gridPast (h.R.ret i)] ((roundHost_fam h pr M η).Q i) := by
  classical
  simp only [roundHost_fam]
  split_ifs with hi
  swap
  · exact MeasurableSet.univ
  obtain ⟨Ng, hN⟩ := hok.hyps
  have hle : h.R.ret (i - 1) ≤ h.R.ret i := hok.coh.1.monotone (Nat.sub_le i 1)
  have h0 : h.R.ret 0 ≤ h.R.ret i := hok.coh.1.monotone (Nat.zero_le i)
  have hT : ∀ P, MeasurableSet[gridPast (h.R.ret i)] {ω | h.Tst pr M ω i P} := fun P =>
    gridPast_mono hle _ (ord_tst_meas hok hi.2 P)
  have himp : ∀ q : Finset (TileIndex h.N₁ h.N₂) → h.Ω → Prop,
      (∀ P, MeasurableSet[gridPast (h.R.ret i)] {ω | q P ω}) →
      MeasurableSet[gridPast (h.R.ret i)] {ω | ∀ P, h.Tst pr M ω i P → q P ω} := by
    intro q hq
    have e : {ω | ∀ P, h.Tst pr M ω i P → q P ω} =
        ⋂ P, ({ω | h.Tst pr M ω i P}ᶜ ∪ {ω | q P ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun P => (hT P).compl.union (hq P)
  have h1 := himp (fun P ω => Tests h.R h.rs (lvθ pr M i) ω i P) fun P => ord_tests_meas hok _ i P
  have h2 : MeasurableSet[gridPast (h.R.ret i)] {ω | LogCapLe (h.dR ω i)
      (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (i - lvJ pr M))} := by
    have := (resp_adapted (hN (i - 1)) hq (h.R.ret i - h.R.ret (i - 1))
      (S := fun _ => ∅) (fun U => MeasurableSet.const _) 0 0
      (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (i - lvJ pr M))).2
    rwa [hok.coh.2.1 (i - 1), Nat.add_sub_cancel' hle] at this
  have h3 := himp (fun P ω => P ∈ roundHost_sets h ∧
      ∑ A ∈ P, (h.rs ω).B A ≤ pr.H₃ * pVol h.L ∧ (P.card : ℝ) ≤ pr.H₃ * pVol h.L ∧
      ((comps ((h.gdT pr M ω).act (i - 1)) P).card : ℝ) ≤ pr.H₃ * mPrev M (i - lvJ pr M))
      fun P => by
    refine gridPast_mono h0 _ ?_
    have q1 : MeasurableSet[gridPast (h.R.ret 0)]
        {ω | ∑ A ∈ P, (h.rs ω).B A ≤ pr.H₃ * pVol h.L} :=
      measurableSet_le (Finset.measurable_fun_sum _ fun A _ => (hok.warmData.1 A).1)
        measurable_const
    have q2 := roundHost_warm_meas (pr := pr) hok (p := fun ω =>
      ((comps ((h.gdT pr M ω).act (i - 1)) P).card : ℝ) ≤ pr.H₃ * mPrev M (i - lvJ pr M))
      fun ω ω' e1 _ e3 => by rwa [← e1]
    exact (MeasurableSet.const _).inter (q1.inter ((MeasurableSet.const _).inter q2))
  exact h1.inter (h2.inter h3)

/-- The components of the run at the levels `1, …, H + 499`. -/
theorem roundHost_idx (hok : h.OK lo pr e M) {p : ℕ} (hp : p < lvJ pr M + 499) :
    h.R.nc p = Fintype.card (Finset (TileIndex h.N₁ h.N₂)) ∧ ∀ c < h.R.nc p,
    ∃ P : Finset (TileIndex h.N₁ h.N₂),
      ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) = c ∧ ∀ ω,
      (h.Tst pr M ω (p + 1) P → h.R.comp p c ω = (h.rs ω).Δ P ∧
        h.R.supp p c ω = (h.rs ω).supp P) ∧
      (¬ h.Tst pr M ω (p + 1) P → h.R.comp p c ω = 0 ∧ h.R.supp p c ω = ∅) ∧
      (h.R.acc p c ω ↔ ∀ x, InverseTests (h.R.datAt ω p (h.R.ret (p + 1))) (h.R.comp p c ω)
        (h.R.supp p c ω) x (Real.exp (5 * lvθ pr M (p + 1) * tN h.R (p + 1)))
          (Real.exp (-(2 * lvθ pr M (p + 1) * tN h.R (p + 1))))) := by
  obtain ⟨-, -, hc⟩ := hok.comp
  obtain ⟨h1, h2⟩ := hc (p + 1) (Nat.succ_pos p) (by omega)
  simp only [Nat.add_sub_cancel] at h1 h2
  refine ⟨h1, fun c hc => ?_⟩
  rw [h1] at hc
  refine ⟨(Fintype.equivFin _).symm ⟨c, hc⟩, by simp, fun ω => ?_⟩
  obtain ⟨q1, q2, q3⟩ := h2 ((Fintype.equivFin _).symm ⟨c, hc⟩) ω
  simp only [Equiv.apply_symm_apply] at q1 q2 q3
  have hE : h.Tst pr M ω (p + 1) ((Fintype.equivFin _).symm ⟨c, hc⟩) ↔
      (h.gdT pr M ω).Elig (fun i Q => ¬ Tests h.R h.rs (lvθ pr M i) ω i Q) (p + 1)
        ((Fintype.equivFin _).symm ⟨c, hc⟩) :=
    ⟨fun hT => ⟨hT.1, hT.2 (by omega)⟩, fun hE => ⟨hE.1, fun _ => hE.2⟩⟩
  refine ⟨fun hT => ?_, fun hT => ?_, q3⟩
  · rw [q1, q2, ite_eq_left (hE.1 hT), ite_eq_left (hE.1 hT)]
    exact ⟨rfl, rfl⟩
  · rw [q1, q2, ite_eq_right fun h => hT (hE.2 h), ite_eq_right fun h => hT (hE.2 h)]
    exact ⟨rfl, rfl⟩

/-- The changes at the ordinary levels are functions of the past. -/
theorem roundHost_cmp_meas (hok : h.OK lo pr e M) (η : ℝ) (p c : ℕ) :
    Measurable[gridPast (h.R.ret p)] fun ω => (roundHost_fam h pr M η).cmp p c ω := by
  classical
  by_cases hp : p < lvJ pr M ∧ c < h.R.nc p
  swap
  · have e : (fun ω => (roundHost_fam h pr M η).cmp p c ω) = fun _ => 0 := by
      funext ω
      exact ite_eq_right fun h => hp ⟨h.1, h.2.1⟩
    rw [e]
    exact measurable_const
  obtain ⟨P, -, hP⟩ := (roundHost_idx hok (by omega : p < lvJ pr M + 499)).2 c hp.2
  have h00 : h.R.ret 0 ≤ h.R.ret p := hok.coh.1.monotone (Nat.zero_le _)
  have h1 := ord_tst_meas (pr := pr) (M := M) hok (j := p + 1) (by omega) P
  rw [Nat.add_sub_cancel] at h1
  have h2 := (ord_Δ_meas hok P).mono (gridPast_mono h00) le_rfl
  have h3 : MeasurableSet[gridPast (h.R.ret p)] h.warm := gridPast_mono h00 _ hok.warmData.2.2
  have e : (fun ω => (roundHost_fam h pr M η).cmp p c ω) = fun ω => if ω ∈ h.warm then
      (if h.Tst pr M ω (p + 1) P then (h.rs ω).Δ P else 0) else 0 := by
    funext ω
    simp only [roundHost_fam, hp.1, hp.2, true_and]
    split_ifs with q1 q2
    · exact ((hP ω).1 q2).1
    · exact ((hP ω).2.1 q2).1
    · rfl
  rw [e]
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret p)
  exact Measurable.ite h3 (Measurable.ite h1 h2 measurable_const) measurable_const

end Family

/-! ### The changes at the ordinary levels -/

section Patch

variable {L : ℕ} [NeZero L]

/-- The zero change on the empty support is an ordinary component of rank `0`. -/
private theorem roundHost_zeroComp (r : ℕ) {Kp : ℝ} (hK : 0 ≤ Kp) :
    OrdComp (0 : Matrix (Site L) (Site L) ℂ) ∅ r Kp := by
  refine ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl, fun x => ?_, ?_⟩,
    ⟨fun _ _ _ => rfl, fun x => ?_⟩, ?_⟩
  · simp
  · simpa using hK
  · simpa using hK
  · rw [Matrix.rank_zero]
    exact Nat.zero_le _

end Patch

/-- Two components tested at the same ordinary level are at distance larger than `e^{10T_j}`,
(34.3) [trn:rank]. -/
private theorem roundHost_separated {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ}
    (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hC₁ : 0 < pr.C₁)
    (hH : 1 ≤ lvJ pr M) {ω : h.Ω} (hω : ω ∈ h.warm) {j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ lvJ pr M)
    {P P' : Finset (TileIndex h.N₁ h.N₂)}
    (hP : h.Tst pr M ω j P)
    (hP' : h.Tst pr M ω j P') (hne : P ≠ P') :
    Separated ((h.rs ω).supp P) ((h.rs ω).supp P') (tN h.R j) := by
  classical
  intro x hx z hz
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨A', hA', hzA'⟩ := Finset.mem_biUnion.1 hz
  have htx : h.tile x = A := ((hok.resid ω hω).1 A).2.2.1 x hxA
  have htz : h.tile z = A' := ((hok.resid ω hω).1 A').2.2.1 z hzA'
  have hAA : A ≠ A' := by
    rintro rfl
    exact hne ((graphs_eq_compOf hP.1 hA).symm.trans (graphs_eq_compOf hP'.1 hA'))
  have hGa : ¬ (h.Ga j).Adj A A' := by
    intro hadj
    have h1 := graphs_compOf_adj (graphs_subset hP.1 hA) (graphs_subset hP'.1 hA')
      (G := (h.gdT pr M ω).act j) (Or.inl hadj)
    rw [graphs_eq_compOf hP.1 hA, graphs_eq_compOf hP'.1 hA'] at h1
    exact hne h1.symm
  rcases hj.eq_or_lt with rfl | hj2
  · rw [(hok.first A A').2] at hGa
    have h6 : (6 : ℝ) ≤ indexDist A A' := by
      have : ¬ indexDist A A' ≤ 5 := fun h => hGa ⟨hAA, h⟩
      exact_mod_cast (by omega : 6 ≤ indexDist A A')
    have h1 := (hok.tiles A A' x z htx htz).1
    have h3 : tN h.R 1 = pr.C₁ * Real.log M := by
      rw [hok.nodes.1 1 le_rfl (by omega)]
      unfold lvT
      rw [ite_eq_left hH]
      simp [levelTime]
    have hM0 : 0 < M := by linarith
    have h4 : Real.exp (10 * tN h.R 1) ≤ M ^ (30 * pr.C₁) := by
      rw [h3, Real.rpow_def_of_pos hM0]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h5 : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
    have h6' : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right h5.le (one_le_pow₀ hΛ)
    have h7 : 5 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤
        ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [hok.edges.2.2 j hj2 A A'] at hGa
    have e : tN h.R j = lvT pr M j := hok.nodes.1 j hj (by omega)
    rw [e]
    by_contra hcon
    exact hGa ⟨hAA, x, z, htx, htz, not_lt.1 hcon⟩

/-- Half the charge of the return `p + 1`: the rank `r_h` at an ordinary level and
`m d_s + 1` at a round, with `m ≤ H₃m_prev` pieces and `d_s = ⌊a_sK⌋`. -/
def roundHost_rk (pr : CenPar) (M K : ℝ) (p : ℕ) : ℕ :=
  if p < lvJ pr M then ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (p + 1)⌋₊ else
    if p < lvJ pr M + 500 then ⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊ *
      ⌊roundA M (p + 1 - lvJ pr M) * K⌋₊ + 1 else 0

/-- The sum of the charges and every charge are small multiples of `K`. -/
theorem roundHost_rk_le {pr : CenPar} {D₂ B δ M K p : ℝ} (hrow : RoundHost_Rows pr D₂ B δ M K p)
    (hH₃ : pr.H₃ ≤ B) (hB1 : 1 ≤ B) :
    ∑ i ∈ Finset.range (lvJ pr M + 500), (roundHost_rk pr M K i : ℝ) ≤ δ * K ∧
      ∀ i, (roundHost_rk pr M K i : ℝ) + 1 ≤ 2 * (δ * K) := by
  have hM0 : 0 < M := by linarith [hrow.one_le]
  have hK0 : 0 < K := by linarith [hrow.oneK]
  obtain ⟨h0, hsum⟩ := hrow.chg
  have hle : ∀ i < lvJ pr M + 500, (roundHost_rk pr M K i : ℝ) ≤ charge B pr M K (i + 1) := by
    intro i hi
    unfold roundHost_rk charge
    by_cases h : i < lvJ pr M
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      refine Nat.floor_le ?_
      have := h0 (i + 1)
      unfold charge at this
      rwa [ite_eq_left (by omega)] at this
    · rw [ite_eq_right h, ite_eq_left hi, ite_eq_right (by omega)]
      have hmP := roundHost_mPrev_nonneg hrow.one_le (i + 1 - lvJ pr M)
      have ha : 0 ≤ roundA M (i + 1 - lvJ pr M) * K :=
        mul_nonneg (roundHost_dPow_pos hM0 _).le hK0.le
      have h1 : (⌊pr.H₃ * mPrev M (i + 1 - lvJ pr M)⌋₊ : ℝ) ≤ B * mPrev M (i + 1 - lvJ pr M) := by
        have h2 := mul_le_mul_of_nonneg_right hH₃ hmP
        rcases le_or_gt 0 (pr.H₃ * mPrev M (i + 1 - lvJ pr M)) with h3 | h3
        · exact (Nat.floor_le h3).trans h2
        · rw [Nat.floor_of_nonpos h3.le, Nat.cast_zero]
          positivity
      have h4 := mul_le_mul h1 (Nat.floor_le ha) (Nat.cast_nonneg _) (by positivity)
      have h5 : 0 ≤ B * mPrev M (i + 1 - lvJ pr M) * (roundA M (i + 1 - lvJ pr M) * K) := by
        positivity
      push_cast
      linarith
  have hS : ∑ i ∈ Finset.range (lvJ pr M + 500), charge B pr M K (i + 1) ≤ δ * K := by
    refine le_trans (le_of_eq ?_) hsum
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => charge B pr M K j) 0 _ 1]
    rfl
  refine ⟨(Finset.sum_le_sum fun i hi => hle i (Finset.mem_range.1 hi)).trans hS, fun i => ?_⟩
  have h1 := hrow.oneδ
  by_cases hi : i < lvJ pr M + 500
  · have h2 := (hle i hi).trans ((Finset.single_le_sum
      (f := fun i => charge B pr M K (i + 1)) (fun j _ => h0 _) (Finset.mem_range.2 hi)).trans hS)
    linarith
  · have : roundHost_rk pr M K i = 0 := by
      unfold roundHost_rk
      rw [ite_eq_right (by omega), ite_eq_right hi]
    rw [this, Nat.cast_zero]
    linarith

section OrdComp

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M B δ : ℝ}

/-- The changes at an ordinary level: (18.1) with the rank `r_h`, supports at distance larger than
`e^{10T}`, and acceptance by the tests. -/
theorem roundHost_ordComp (hok : h.OK lo pr e M)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) (hB1 : 1 ≤ B) (hC₁ : 1 < pr.C₁)
    (hrank : ∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ lvJ pr M → ∀ P, h.Tst pr M ω j P →
      (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j ∧
        (h.rs ω).D P = (h.rs ω).Δ P) (η : ℝ) {p : ℕ} (hp : p < lvJ pr M) :
    (∀ c ω, c < (roundHost_fam h pr M η).nc p → OrdComp ((roundHost_fam h pr M η).cmp p c ω)
      ((roundHost_fam h pr M η).sup p c ω) (roundHost_rk pr M (h.K M) p)
      (h.K M ^ (2 * lo.D₂ + 4))) ∧
    ∀ c c' ω, c < (roundHost_fam h pr M η).nc p → c' < (roundHost_fam h pr M η).nc p → c ≠ c' →
      Separated ((roundHost_fam h pr M η).sup p c ω) ((roundHost_fam h pr M η).sup p c' ω)
        (tN h.R (p + 1)) := by
  classical
  have hM1 := hrow.one_le
  have hK1 := hrow.oneK
  have hnc : (roundHost_fam h pr M η).nc p = h.R.nc p := ite_eq_left hp
  obtain ⟨-, hidx⟩ := roundHost_idx hok (by omega : p < lvJ pr M + 499)
  have hKp : 0 ≤ h.K M ^ (2 * lo.D₂ + 4) := Real.rpow_nonneg (by linarith) _
  have hcase : ∀ c ω, c < h.R.nc p → ((roundHost_fam h pr M η).cmp p c ω = 0 ∧
      (roundHost_fam h pr M η).sup p c ω = ∅) ∨ (ω ∈ h.warm ∧ ∃ P, h.Tst pr M ω (p + 1) P ∧
      ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) = c ∧
      (roundHost_fam h pr M η).cmp p c ω = (h.rs ω).Δ P ∧
      (roundHost_fam h pr M η).sup p c ω = (h.rs ω).supp P) := by
    intro c ω hc
    by_cases hω : ω ∈ h.warm
    swap
    · exact Or.inl ⟨ite_eq_right fun h => hω h.2.2, ite_eq_right fun h => hω h.2.2⟩
    have e1 : (roundHost_fam h pr M η).cmp p c ω = h.R.comp p c ω := ite_eq_left ⟨hp, hc, hω⟩
    have e2 : (roundHost_fam h pr M η).sup p c ω = h.R.supp p c ω := ite_eq_left ⟨hp, hc, hω⟩
    obtain ⟨P, hPc, hP⟩ := hidx c hc
    rw [e1, e2]
    by_cases hT : h.Tst pr M ω (p + 1) P
    · exact Or.inr ⟨hω, P, hT, hPc, (hP ω).1 hT⟩
    · exact Or.inl ((hP ω).2.1 hT)
  constructor
  · intro c ω hc
    rw [hnc] at hc
    rcases hcase c ω hc with ⟨h1, h2⟩ | ⟨hω, P, hT, -, h1, h2⟩
    · rw [h1, h2]
      exact roundHost_zeroComp _ hKp
    rw [h1, h2]
    have hres := (hok.resid ω hω).1
    have hw : ∑ A ∈ P, (h.rs ω).B A ≤ pVol h.L := by
      have h3 : ∑ A ∈ P, (h.rs ω).B A ≤ lvU pr M (p + 1) := (hT.2 (by omega)).2
      have h4 := hrow.wt (p + 1) (Nat.succ_pos p) hp
      have h5 := hok.vol.2
      have h6 : 0 ≤ lastTime M := (hrow.rnd 1 le_rfl (by norm_num)).1.le.trans
        (hrow.rnd 1 le_rfl (by norm_num)).2.2.2.2.2.2.2.1
      linarith
    have hc' : (P.card : ℝ) ≤ ∑ A ∈ P, (h.rs ω).B A := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      refine Finset.sum_le_sum fun A hA => ?_
      have h3 : 0 < (h.rs ω).B A := (GraphData.graphs_mem_out_zero _ _).1
        ((h.gdT pr M ω).graphs_out_anti (h.failT pr M ω) (Nat.zero_le _) (graphs_subset hT.1 hA))
      have h4 : 1 ≤ actCost M := Real.one_le_rpow (Real.one_le_rpow hM1 (by norm_num))
        (by norm_num)
      rcases ((hok.cost.2 ω hω A).1) with h5 | h5
      · linarith
      · linarith
    have hpB : pVol h.L ≤ B * pVol h.L :=
      le_mul_of_one_le_left (by linarith [hok.range.1.2.2.2.1]) hB1
    have h3 := roundHost_patch hres hM1 hK1 (hw.trans hpB) ((hc'.trans hw).trans hpB) hrow.hop
      hrow.size
    refine ⟨h3.1, h3.2, ?_⟩
    obtain ⟨r1, r2⟩ := hrank ω hω (p + 1) (Nat.succ_pos p) hp P hT
    unfold roundHost_rk
    rw [ite_eq_left hp, ← r2]
    exact Nat.le_floor r1
  · intro c c' ω hc hc' hcc
    rw [hnc] at hc hc'
    rcases hcase c ω hc with ⟨-, h2⟩ | ⟨hω, P, hT, hPc, -, h2⟩
    · rw [h2]
      exact fun x hx => absurd hx (Finset.notMem_empty x)
    rcases hcase c' ω hc' with ⟨-, h2'⟩ | ⟨-, P', hT', hPc', -, h2'⟩
    · rw [h2']
      exact fun x _ z hz => absurd hz (Finset.notMem_empty z)
    rw [h2, h2']
    refine roundHost_separated hok hM1 (hB1.trans hrow.log) (by linarith)
      (by have := hrow.two_le; omega) hω (Nat.succ_pos p) hp hT hT' ?_
    rintro rfl
    exact hcc (hPc.symm.trans hPc')

end OrdComp

/-! ### The premises of the transfer at a round -/

section State

variable {l : ℕ} [NeZero l]

/-- The inverse tests for the zero change on the empty support. -/
private theorem roundHost_tests_zero {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l)
    {tHi tLo : ℝ} (hHi : ‖d.G x x‖ ≤ tHi) (hLo : tLo ≤ d.y x) :
    InverseTests d 0 ∅ x tHi tLo := by
  have hgB : gB d 0 = d.G := by
    rw [gB, add_zero, hG, nonsing_inv_nonsing_inv _ hν.1]
  have hGx : d.G x x = d.ν x := by rw [hν.2.1 x, ← hG]
  refine ⟨fun v => ?_, ?_⟩
  · rw [hgB, insert_empty_eq]
    have hv : ∀ a, ((projOn {x} * d.G * projOn {x}) *ᵥ v) a =
        if a = x then d.G x x * v x else 0 := by
      intro a
      simp only [projOn, Finset.mem_singleton, mulVec, dotProduct, Matrix.mul_apply,
        diagonal_apply]
      by_cases ha : a = x
      · subst ha
        simp [Finset.sum_ite_eq']
      · simp [ha]
    simp only [hv]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, norm_mul, mul_pow]
    have hx : ‖v x‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2 :=
      Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ x)
    have h1 : ‖d.G x x‖ ^ 2 ≤ tHi ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hHi 2
    exact mul_le_mul h1 hx (sq_nonneg _) (sq_nonneg _ |>.trans h1)
  · rw [hgB, hGx]
    exact hLo

end State

section Round

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M B δ : ℝ}

/-- The clusters of the family satisfy the premises of §30.4 at every round. -/
theorem roundHost_fam_ok {η : ℝ} (hok : h.OK lo pr e M)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) (hD : 10 ≤ lo.D₂) (hC₁ : 1 < pr.C₁)
    (hB : lo.Cq + 1 ≤ B) (hB1 : 1 ≤ B) (hH₃1 : 1 ≤ pr.H₃) (hH₃ : pr.H₃ ≤ B) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hη : (30 * pr.C₁ + 4 * lo.D₂ + 40) * δ ≤ η) {p : ℕ} (hp : lvJ pr M ≤ p)
    (hp5 : p < lvJ pr M + 500) (f : ℕ) {ω : h.Ω} (hω : ω ∈ h.warm) :
    ClusterOK (1 / h.K M) (roundTime pr.C₁ pr.Rs M (p + 1 - lvJ pr M)) (roundA M (p + 1 - lvJ pr M))
      η fun c => (roundHost_fam h pr M η).S p f c ω := by
  classical
  by_cases hcl : ClusterOK (1 / h.K M) (roundTime pr.C₁ pr.Rs M (p + 1 - lvJ pr M))
      (roundA M (p + 1 - lvJ pr M)) η fun c => roundHost_cl h pr M p
        ⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊ (roundHost_set h f) c ω
  · simp only [roundHost_fam, ite_eq_left hcl]
    exact hcl
  · simp only [roundHost_fam, ite_eq_right hcl]
    have h0 : 0 ≤ B * pVol h.L := mul_nonneg (by linarith) (by linarith [hok.range.1.2.2.2.1])
    have h1 := roundHost_clusterOK (P := ∅) hok hrow hD hC₁ hB hB1 hH₃ hδ0 hδ1 hη
      (by omega : 1 ≤ p + 1 - lvJ pr M) (by omega) (Nat.floor_le (mul_nonneg (by linarith)
        (roundHost_mPrev_nonneg hrow.one_le _))) hω (by simpa using h0) (by simpa using h0)
    have h2 : ∀ q m c, roundHost_cl h pr M q m ∅ c ω = ∅ := fun q m c => by
      unfold roundHost_cl
      rcases roundHost_enum_mem (comps ((h.gdT pr M ω).act q) ∅) c with h3 | h3
      · simp [comps] at h3
      · rw [h3]; simp [Resid.supp]
    simpa only [h2] using h1

set_option maxHeartbeats 800000 in
-- the change, its patches, the pieces and the tests of one round are assembled in one declaration
/-- The premises of the transfer of §30.3 at the return `t_s`, `s < 500`, when all tests pass: the
change is the sum of the residuals of the tested components, a cell meets at most one of them, and
the pieces are its clusters. -/
theorem roundHost_transfer {η cs αret Hn An ρ₀ κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    (hok : h.OK lo pr e M) (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L))
    (hD : 10 ≤ lo.D₂) (hC₁ : 1 < pr.C₁) (hB : lo.Cq + 1 ≤ B) (hB1 : 1 ≤ B)
    (hH₃1 : 1 ≤ pr.H₃) (hH₃ : pr.H₃ ≤ B) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200)
    (hη : (30 * pr.C₁ + 4 * lo.D₂ + 40) * δ ≤ η) (hcs : 0 < cs ∧ cs ≤ 1)
    (hc₃ : 0 < pr.c₃) (hS : ∀ j, 0 ≤ S j) {i : ℕ} (hi : lvJ pr M ≤ i) (hi5 : i + 1 < lvJ pr M + 500)
    {ω : h.Ω} (hω : ω ∈ h.warm) (hQ : ω ∈ roundHost_ev h pr M (i + 1)) {d : RespData h.L}
    (hd : d = h.R.datAt ω i (h.R.ret (i + 1))) {H : Matrix (Site h.L) (Site h.L) ℂ}
    (hb : RealSym H ∧ IsPositiveRoot H 0 d.β d.ν ∧ d.G = (fieldPencil H 0 d.β d.ν)⁻¹ ∧
      d.m = h.K M ∧ d.β = Real.exp (-tN h.R (i + 1)) / d.m ∧
      (h.cg (i + 1)).Comparable κm κp (ellOf d) ∧ κp * ellOf d ≤ Real.exp (tN h.R (i + 1)) ∧
      (∀ I, clo ≤ (h.cg (i + 1)).cellMass d.mass I ∧ (h.cg (i + 1)).cellMass d.mass I ≤ chi) ∧
      HopRange H (d.m ^ (2 * lo.D₂ + 4)))
    (hG : RoundCore_Good h.R (roundHost_fam h pr M η) h.cg (tN h.R) αret cs Hn An k S h.ms ρ₀ κm
      (i + 1) ω) :
    tN h.R (i + 1) = roundTime pr.C₁ pr.Rs M (i + 1 - lvJ pr M) ∧
    ∃ Δc Sc, TransferHypResp H 0 d (h.cg (i + 1)) (h.R.Δacc i ω) Δc Sc κm κp clo chi k S (1 / 8) Hn
      An (cs * roundA M (i + 1 - lvJ pr M)) (pr.c₃ * roundA M (i + 1 - lvJ pr M))
      (pr.c₃ * roundA M (i + 1 - lvJ pr M) / 100) (roundTime pr.C₁ pr.Rs M (i + 1 - lvJ pr M))
      (d.m ^ (2 * lo.D₂ + 4)) ⌊pr.H₃ * mPrev M (i + 1 - lvJ pr M)⌋₊
      ⌊roundA M (i + 1 - lvJ pr M) * d.m⌋₊ := by
  classical
  obtain ⟨hpass, hlog, hcand⟩ := hQ
  obtain ⟨hU, -, hsrc0, hclu⟩ := hG
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
  change LogCapLe (h.R.datAt ω i (h.R.ret (i + 1))) _ at hlog
  simp only [Nat.add_sub_cancel] at hU hsrc0 hclu
  rw [← hd] at hU hsrc0 hclu hlog
  have hsH : lvJ pr M + (i + 1 - lvJ pr M) = i + 1 := by omega
  have hsi : lvJ pr M + (i + 1 - lvJ pr M - 1) = i := by omega
  have h1r : 1 ≤ i + 1 - lvJ pr M := by omega
  have h5r : i + 1 - lvJ pr M ≤ 500 := by omega
  have hT : tN h.R (i + 1) = roundTime pr.C₁ pr.Rs M (i + 1 - lvJ pr M) := by
    rw [hok.nodes.1 _ (Nat.succ_pos i) (by omega), ← roundHost_lvT, hsH]
  have hθ : lvθ pr M (i + 1) = pr.c₃ * roundA M (i + 1 - lvJ pr M) := by
    unfold lvθ
    rw [ite_eq_right (by omega)]
  have hclK := fun P => roundHost_clusterOK (P := P) hok hrow hD hC₁ hB hB1 hH₃ hδ0
    (by linarith) hη h1r h5r (Nat.floor_le (mul_nonneg (by linarith : 0 ≤ pr.H₃)
      (roundHost_mPrev_nonneg hrow.one_le (i + 1 - lvJ pr M)))) hω
  rw [hsi] at hclK
  refine ⟨hT, ?_⟩
  rw [hT] at b5 b7 hU hsrc0 hclu
  obtain ⟨r1, r2, r3, -, r5, r6, -, -, r9, -⟩ := hrow.rnd _ h1r h5r
  set T := roundTime pr.C₁ pr.Rs M (i + 1 - lvJ pr M) with hTd
  set a := roundA M (i + 1 - lvJ pr M) with had
  set m := ⌊pr.H₃ * mPrev M (i + 1 - lvJ pr M)⌋₊ with hm
  have hres := (hok.resid ω hω).1
  have hM1 := hrow.one_le
  have hK1 := hrow.oneK
  have hK0 : 0 < h.K M := by linarith
  have hΛ : 1 ≤ Real.log M := hB1.trans hrow.log
  have hp0 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  have hT1 : 1 ≤ T := by
    have h2 : a * T ≤ T := mul_le_of_le_one_left r1.le (r3.trans (by linarith))
    have h3 := mul_le_of_le_one_left (mul_pos r2 r1).le (by linarith : δ ≤ 1)
    linarith
  have hcsa : cs * a ≤ 1 / 200 := by nlinarith
  -- the entries
  have hcap : ∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Real.exp (pr.c₃ * a / 100 * T) := by
    have hX : logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (i + 1 - lvJ pr M) + 1 ≤
        pr.c₃ * a / 100 * T := by
      have hstL : 0 ≤ stL pr.c₃ pr.C₁ pr.Rs M (i + 1 - lvJ pr M) := by
        unfold stL
        split_ifs with hs1
        · have h2 := roundHost_lvT pr M 0
          have h3 : roundTime pr.C₁ pr.Rs M 0 = levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) := by
            simp [roundTime, dPow]
          rw [← h3, ← h2, ← hok.nodes.1 _ (by have := hrow.two_le; omega) (by omega)]
          exact chain_time_nonneg _ _
        · have h2 := hrow.rnd (i + 1 - lvJ pr M - 1) (by omega) (by omega)
          exact mul_nonneg (mul_nonneg hc₃.le h2.2.1.le) h2.1.le
      obtain ⟨X, hXd⟩ : ∃ X, X = 1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M (i + 1 - lvJ pr M) + √T +
        T / √(h.K M) := ⟨_, rfl⟩
      have hX1 : 1 ≤ X := by
        have h2 : 0 ≤ T / √(h.K M) := div_nonneg r1.le (Real.sqrt_nonneg _)
        linarith [Real.sqrt_nonneg T]
      have e1 : ∀ C, logT C pr.c₃ pr.C₁ pr.Rs M (h.K M) (i + 1 - lvJ pr M) = C * X := fun C => by
        rw [hXd]; rfl
      rw [e1] at r9 ⊢
      have h2 : pr.H₃ * X ≤ B * X := mul_le_mul_of_nonneg_right hH₃ (by linarith)
      have h3 : B * X ≤ B * X * Real.log M := le_mul_of_one_le_right (by nlinarith) hΛ
      have h4 : 1 ≤ B * X := one_le_mul_of_one_le_of_one_le hB1 hX1
      have h5 : roundRtest pr.c₃ pr.C₁ pr.Rs M (i + 1 - lvJ pr M) = pr.c₃ * a * T / 1000 := rfl
      have h6 : 0 < pr.c₃ * a * T := mul_pos (mul_pos hc₃ r2) r1
      rw [h5] at r9
      nlinarith
    intro x x' z
    have h2 := hlog x x' z
    have h3 : ‖d.ν x‖ + 1 / d.y x ≤ _ := (le_max_left _ _).trans ((le_max_right _ _).trans h2)
    have h4 : ‖d.G x' z‖ ≤ _ := (le_max_right _ _).trans ((le_max_right _ _).trans h2)
    refine le_trans ?_ (Real.exp_le_exp.2 hX)
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos
      (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (i + 1 - lvJ pr M))]
  -- the union of the tested components
  obtain ⟨O, hO⟩ : ∃ O : Finset (TileIndex h.N₁ h.N₂), ∀ A, A ∈ O ↔
      ∃ P, h.Tst pr M ω (i + 1) P ∧ A ∈ P :=
    ⟨Finset.univ.filter fun A => ∃ P, h.Tst pr M ω (i + 1) P ∧ A ∈ P, fun A => by simp⟩
  have huniq : ∀ P P' A, h.Tst pr M ω (i + 1) P → h.Tst pr M ω (i + 1) P' → A ∈ P → A ∈ P' →
      P = P' := fun P P' A h1 h2 h3 h4 => roundHost_comps_disj h1.1 h2.1 h3 h4
  have hacc : h.R.Δacc i ω = (h.rs ω).Δ O := by
    obtain ⟨hnc, hidx⟩ := roundHost_idx hok (by omega : i < lvJ pr M + 499)
    ext x z
    rw [LegRun.Δacc, Matrix.sum_apply, roundHost_apply hres O]
    split_ifs with hx
    · obtain ⟨P, hP, hxP⟩ := (hO _).1 hx
      have hc : (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) P : ℕ) < h.R.nc i := by
        rw [hnc]; exact Fin.is_lt _
      obtain ⟨P', hPc, hP'⟩ := hidx _ hc
      have hPP : P' = P := (Fintype.equivFin _).injective (Fin.ext hPc)
      subst hPP
      obtain ⟨q1, -, q3⟩ := hP' ω
      rw [Finset.sum_eq_single (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) P' : ℕ)]
      · rw [(q1 hP).1, roundHost_apply hres P', ite_eq_left hxP]
      · intro c hc' hne
        obtain ⟨P₂, hPc₂, hP₂⟩ := hidx c (Finset.mem_range.1 (Finset.mem_filter.1 hc').1)
        by_cases hT2 : h.Tst pr M ω (i + 1) P₂
        · rw [((hP₂ ω).1 hT2).1, roundHost_apply hres P₂, ite_eq_right fun h3 => hne ?_]
          rw [← hPc₂, huniq _ _ _ hT2 hP h3 hxP]
        · rw [((hP₂ ω).2.1 hT2).1]
          rfl
      · intro hc'
        refine absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 hc, q3.2 ?_⟩) hc'
        rw [(q1 hP).1, (q1 hP).2]
        exact hpass P' hP
    · refine Finset.sum_eq_zero fun c hc' => ?_
      obtain ⟨P₂, -, hP₂⟩ := hidx c (Finset.mem_range.1 (Finset.mem_filter.1 hc').1)
      by_cases hT2 : h.Tst pr M ω (i + 1) P₂
      · rw [((hP₂ ω).1 hT2).1, roundHost_apply hres P₂,
          ite_eq_right fun h3 => hx ((hO _).2 ⟨_, hT2, h3⟩)]
      · rw [((hP₂ ω).2.1 hT2).1]
        rfl
  -- one component near a cell
  have hch : ∀ I : Fin (h.cg (i + 1)).k₁ × Fin (h.cg (i + 1)).k₂, ∃ P,
      (P = ∅ ∨ h.Tst pr M ω (i + 1) P) ∧ ∀ x : Site h.L, h.tile x ∈ O →
      (∃ u ∈ cellSet (h.cg (i + 1)) I, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) → h.tile x ∈ P := by
    intro I
    by_cases hex : ∃ x : Site h.L, h.tile x ∈ O ∧
        ∃ u ∈ cellSet (h.cg (i + 1)) I, (torusDist x u : ℝ) ≤ Real.exp (4 * T)
    swap
    · exact ⟨∅, Or.inl rfl, fun x h1 h2 => absurd ⟨x, h1, h2⟩ hex⟩
    obtain ⟨x, hx, u, hu, hxu⟩ := hex
    obtain ⟨P, hP, hxP⟩ := (hO _).1 hx
    refine ⟨P, Or.inr hP, ?_⟩
    rintro z hz ⟨v, hv, hzv⟩
    by_cases hxz : h.tile x = h.tile z
    · rwa [← hxz]
    obtain ⟨P', hP', hzP⟩ := (hO _).1 hz
    have hdist : (torusDist x z : ℝ) ≤ Real.exp (10 * lvT pr M (i + 1)) := by
      have t1 : (torusDist x z : ℝ) ≤ torusDist x u + torusDist u z := by
        exact_mod_cast transferSquares_torusDist_triangle x u z
      have t2 : (torusDist u z : ℝ) ≤ torusDist u v + torusDist v z := by
        exact_mod_cast transferSquares_torusDist_triangle u v z
      have t3 := uniform_cell_diam _ b6 I u hu v hv
      rw [transferSquares_torusDist_comm] at hzv
      have t4 : Real.exp T ≤ Real.exp (4 * T) := Real.exp_le_exp.2 (by linarith)
      have t5 : 3 * Real.exp (4 * T) ≤ Real.exp (10 * T) := by
        rw [show 10 * T = 4 * T + 6 * T by ring, Real.exp_add]
        nlinarith [Real.add_one_le_exp (6 * T), Real.exp_pos (4 * T)]
      rw [← hsH, roundHost_lvT, ← hTd]
      linarith
    have hadj : ((h.gdT pr M ω).act (i + 1)).Adj (h.tile x) (h.tile z) :=
      Or.inl ((hok.edges.2.2 _ (by have := hrow.two_le; omega) _ _).2 ⟨hxz, x, z, rfl, rfl, hdist⟩)
    have h1 := graphs_compOf_adj (graphs_subset hP.1 hxP) (graphs_subset hP'.1 hzP) hadj
    rw [graphs_eq_compOf hP.1 hxP, graphs_eq_compOf hP'.1 hzP] at h1
    rwa [← h1]
  choose Sf hSf hSloc using hch
  have hsub : ∀ I, Sf I ⊆ O := fun I A hA => by
    rcases hSf I with h1 | h1
    · rw [h1] at hA
      exact absurd hA (Finset.notMem_empty A)
    · exact (hO A).2 ⟨_, h1, hA⟩
  have hpB : pr.H₃ * pVol h.L ≤ B * pVol h.L := mul_le_mul_of_nonneg_right hH₃ (by linarith)
  have hbd : ∀ I, ∑ A ∈ Sf I, (h.rs ω).B A ≤ B * pVol h.L ∧ ((Sf I).card : ℝ) ≤ B * pVol h.L := by
    intro I
    rcases hSf I with h1 | h1
    · rw [h1, Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨-, q2, q3, -⟩ := hcand _ h1
      exact ⟨q2.trans hpB, q3.trans hpB⟩
  have hε : ∀ x : ℝ, 0 ≤ Real.exp x := fun x => (Real.exp_pos x).le
  have hn : 1 ≤ ⌊a * d.m⌋₊ := by
    refine Nat.le_floor ?_
    rw [b4, Nat.cast_one]
    have h2 : √(h.K M) ≤ h.K M := by
      nlinarith [Real.mul_self_sqrt hK0.le, Real.one_le_sqrt.2 hK1]
    have h3 := mul_le_mul_of_nonneg_left h2 r2.le
    nlinarith [mul_nonneg r2.le (Real.sqrt_nonneg (h.K M))]
  have hnγ : ⌊a / (h.R.leg 0).γ⌋₊ = ⌊a * d.m⌋₊ := by
    rw [hok.scale.2, b4, div_div_eq_mul_div, div_one]
  -- the clusters of a tested component
  have hpc : ∀ P, h.Tst pr M ω (i + 1) P → ∃ Sp : Fin m → Finset (Site h.L),
      (h.rs ω).supp P = Finset.univ.biUnion Sp ∧ (∀ c c', c ≠ c' → Disjoint (Sp c) (Sp c')) ∧
      (∀ c, SingLe d (Sp c) ⌊a * d.m⌋₊ (Real.exp (-(cs * a * T)))) ∧
      ∀ x, SourceBoundOn d (srcSpace (projOn ((h.rs ω).supp P)) x) (Real.exp (-(cs * a * T)))
        (k + 10) S := by
    intro P hP
    obtain ⟨q1, q2, q3, q4⟩ := hcand P hP
    obtain ⟨f, hf, hfP⟩ := List.getElem_of_mem (Finset.mem_toList.2 q1)
    have hset : roundHost_set h f = P := by
      unfold roundHost_set
      rw [List.getD_eq_getElem _ _ hf, hfP]
    have hnum : f < (roundHost_fam h pr M η).num i := by
      rw [Finset.length_toList] at hf
      simpa [roundHost_fam, not_lt.2 hi] using hf
    have hcl := hclK P (q2.trans hpB) (q3.trans hpB)
    have hSe : (fun c => (roundHost_fam h pr M η).S i f c ω) = fun c =>
        roundHost_cl h pr M i m P c ω := by
      funext c
      simp only [roundHost_fam, hset]
      exact ite_eq_left hcl
    obtain ⟨g1, g2⟩ : (∀ x, SourceBoundOn d (srcSpace (projOn (Finset.univ.biUnion
        fun c => (roundHost_fam h pr M η).S i f c ω)) x) (Real.exp (-(cs * a * T))) (k + 10) S) ∧
        ∀ c, SingLe d ((roundHost_fam h pr M η).S i f c ω) ⌊a / (h.R.leg 0).γ⌋₊
          (Real.exp (-(10 * cs * a * T))) := hclu f hnum
    rw [hSe] at g1
    have hun := roundHost_cl_union h (pr := pr) (M := M) (p := i) (m := m) (P := P) (ω := ω)
      (Nat.le_floor q4)
    refine ⟨fun c => roundHost_cl h pr M i m P c ω, hun.symm, hcl.2.1, fun c => ?_, fun x => ?_⟩
    · have g3 := g2 c
      rw [hnγ, congrFun hSe c] at g3
      refine le_trans g3 (Real.exp_le_exp.2 ?_)
      have : 0 ≤ cs * a * T := by have := hcs.1; positivity
      change -(10 * cs * a * T) ≤ -(cs * a * T)
      linarith
    · rw [← hun]
      exact g1 x
  have hreg : Real.exp (-(T / 200)) ≤ Real.exp (-(cs * a * T)) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [hacc]
  refine ⟨fun I => (h.rs ω).Δ (Sf I), fun I => (h.rs ω).supp (Sf I), b1, b2, b3,
    by rw [b4]; exact hK0, b5, b6, b8, ⟨hU.2.1.1, hcap, hU.2.1.2.2⟩, roundHost_sym hres _, b9,
    by rw [b4]; exact roundHost_hop hres (by linarith) _ hrow.hop, fun I => ?_,
    fun I x z hx => roundHost_local hres (hsub I) (fun _ h2 => hSloc I x h2 hx) z, fun x => ?_⟩
  · have h1 := roundHost_patch hres hM1 hK1 (hbd I).1 (hbd I).2 hrow.hop hrow.size
    rw [← b4] at h1
    refine ⟨h1.1, h1.2, ?_⟩
    rcases hSf I with h2 | h2
    · refine ⟨fun _ => ∅, by ext; simp [h2, Resid.supp], fun _ _ _ => Finset.disjoint_empty_left _,
        fun c => singLe_of_card _ _ (by rw [Finset.card_empty]; omega) (hε _)⟩
    · obtain ⟨Sp, p1, p2, p3, -⟩ := hpc _ h2
      exact ⟨Sp, p1, p2, p3⟩
  · rcases hSf ((h.cg (i + 1)).cell x) with h2 | h2
    · have e1 : (h.rs ω).Δ (Sf ((h.cg (i + 1)).cell x)) = 0 := by rw [h2]; simp [Resid.Δ]
      have e2 : (h.rs ω).supp (Sf ((h.cg (i + 1)).cell x)) = ∅ := by rw [h2]; simp [Resid.supp]
      simp only [e1, e2]
      have hc := hcap x x x
      have hy : 0 < d.y x := b2.2.2 x
      have h3 : 0 < 1 / d.y x := one_div_pos.2 hy
      have h4 : 0 < pr.c₃ * a * T := mul_pos (mul_pos hc₃ r2) r1
      have h5 := norm_nonneg (d.ν x)
      have h6 := norm_nonneg (d.G x x)
      refine ⟨roundLegs_src_mono (hsrc0 x) hreg hS (fun _ => le_rfl),
        roundHost_tests_zero d b2 b3 x ?_ ?_⟩
      · refine le_trans (by linarith) (hc.trans (Real.exp_le_exp.2 (by linarith)))
      · have h7 : Real.exp (-(pr.c₃ * a / 100 * T)) ≤ d.y x := by
          rw [Real.exp_neg, ← one_div, one_div_le (Real.exp_pos _) hy]
          linarith
        exact (Real.exp_le_exp.2 (by linarith)).trans h7
    · obtain ⟨Sp, -, -, -, p4⟩ := hpc _ h2
      refine ⟨fun j ξ hξ => ?_, ?_⟩
      · obtain ⟨h3, h4⟩ := p4 x j ξ (roundHost_src hres _ x hξ)
        exact ⟨h3, fun j' hj hj' ζ hζ => h4 j' hj hj' ζ (roundHost_src hres _ x hζ)⟩
      · have h3 := hpass _ h2 x
        rw [hθ, hT, Nat.add_sub_cancel, show h.R.datAt ω i (h.R.ret (i + 1)) = d from hd.symm] at h3
        exact h3

end Round

end Anderson2D.Trans

end

end
