module

public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Restoration.Level

/-!
# The charge of a return against the size

(31.13) [eq:R13], (31.14) [eq:R14] and (31.5) [eq:R5] as §42 [sec:restoration] reads them: the
charge of one component divided by `u` tends to zero at every level.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The maximal number of previous parts in a component that is tested at the late round `s`,
(31.13) [eq:R13], for the forest constant `C`. -/
def partMax (C u : ℝ) (s : ℕ) : ℕ :=
  ⌊if s = 1 then Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ)
    else if s < numLate then scaleD u ^ (6 / 100000 : ℝ) else C * scaleD u ^ (998 / 100000 : ℝ)⌋₊

/-- The number `d₁ = ⌊a_su⌋` of directions kept from one previous part at the late round `s`,
§42.1 [sub:restoration-1]. -/
def keepDim (u : ℝ) (s : ℕ) : ℕ := ⌊lateSlope u s * u⌋₊

/-- `partMax` is the integer part of the three bounds `g_s` of (31.13) [eq:R13], which are
nonnegative, and their sum with the factors `a_s` is small, (31.14) [eq:R14]. -/
private theorem charge_bound (C η : ℝ) (hC : 0 < C) (hη : 0 < η) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ g : ℕ → ℝ,
      (∀ s, g s = if s = 1 then Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ)
        else if s < numLate then scaleD u ^ (6 / 100000 : ℝ)
        else C * scaleD u ^ (998 / 100000 : ℝ)) ∧
      (∀ s, partMax C u s = ⌊g s⌋₊) ∧ (∀ s, 0 ≤ g s) ∧ (∀ s, 0 ≤ lateSlope u s) ∧
      ∑ s ∈ Finset.Icc 1 numLate, g s * lateSlope u s ≤ η := by
  have hM : 0 < max 1 C := lt_max_of_lt_left one_pos
  obtain ⟨u₁, h₁⟩ := prevRows_eventually (η := η / max 1 C) 0 (by positivity)
  refine ⟨max u₁ 1, le_max_right _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hD : 0 ≤ scaleD u := by unfold scaleD; exact Real.rpow_nonneg (by linarith) _
  have hp : ∀ e : ℝ, 0 ≤ scaleD u ^ e := fun e => Real.rpow_nonneg hD e
  have hslope : ∀ s, 0 ≤ lateSlope u s := fun s => by unfold lateSlope; exact hp _
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℝ, ∀ s, g s =
      if s = 1 then Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ)
      else if s < numLate then scaleD u ^ (6 / 100000 : ℝ)
      else C * scaleD u ^ (998 / 100000 : ℝ) := ⟨_, fun _ => rfl⟩
  have hfloor : ∀ s, partMax C u s = ⌊g s⌋₊ := fun s => by
    rw [hgdef]
    simp only [partMax]
  have hg : ∀ s, 0 ≤ g s := fun s => by
    rw [hgdef]
    have h1 := hp (2 / 100000)
    have h2 := hp (6 / 100000)
    have h3 := hp (998 / 100000)
    split_ifs <;> positivity
  refine ⟨g, hgdef, hfloor, hg, hslope, ?_⟩
  have V := (h₁ u ((le_max_left _ _).trans hu)).sum
  rw [pow_zero, one_mul] at V
  have h1 : 1 ≤ numLate := by unfold numLate; omega
  have h2 : 1 < numLate := by unfold numLate; omega
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top h1,
    Finset.sum_eq_sum_Ico_succ_bot h2]
  have e1 : g 1 = Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ) := by
    simp only [hgdef, ite_true]
  have e2 : ∑ s ∈ Finset.Ico (1 + 1) numLate, g s * lateSlope u s =
      ∑ s ∈ Finset.Ico 2 numLate, scaleD u ^ (6 / 100000 : ℝ) * lateSlope u s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.1 hs
    rw [hgdef, ite_eq_right (by omega : s ≠ 1), ite_eq_left hs2]
  have e3 : g numLate = C * scaleD u ^ (998 / 100000 : ℝ) := by
    rw [hgdef, ite_eq_right (by unfold numLate; omega), ite_eq_right (lt_irrefl _)]
  rw [e1, e2, e3]
  have x0 : 0 ≤ Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ) * lateSlope u 1 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hp _)) (hslope _)
  have y0 : 0 ≤ ∑ s ∈ Finset.Ico 2 numLate, scaleD u ^ (6 / 100000 : ℝ) * lateSlope u s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hp _) (hslope s)
  have z0 : 0 ≤ scaleD u ^ (998 / 100000 : ℝ) * lateSlope u numLate :=
    mul_nonneg (hp _) (hslope _)
  calc _ ≤ max 1 C * (Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ) * lateSlope u 1 +
        (∑ s ∈ Finset.Ico 2 numLate, scaleD u ^ (6 / 100000 : ℝ) * lateSlope u s) +
          scaleD u ^ (998 / 100000 : ℝ) * lateSlope u numLate) := by
        rw [mul_add, mul_add, mul_assoc C]
        exact add_le_add (add_le_add (le_mul_of_one_le_left x0 (le_max_left _ _))
          (le_mul_of_one_le_left y0 (le_max_left _ _)))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) z0)
    _ ≤ max 1 C * (η / max 1 C) := mul_le_mul_of_nonneg_left V hM.le
    _ = η := mul_div_cancel₀ _ hM.ne'

/-- **The charge at a late round**, (31.13) [eq:R13]: `2m₀d₁ + 1` is at most `ηu`, and so is the
dimension of the retained space with one more direction. -/
theorem late_charge_row (C η : ℝ) (hC : 0 < C) (hη : 0 < η) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ s : ℕ, 1 ≤ s → s ≤ numLate →
      (2 * (partMax C u s * keepDim u s) + 1 : ℝ) ≤ η * u ∧ 1 ≤ partMax C u s ∧
        1 ≤ keepDim u s := by
  obtain ⟨u₁, hu₁, h₁⟩ := charge_bound C (η / 4) hC (by positivity)
  have ht : Filter.Tendsto (fun u : ℝ => u ^ ((998 / 100000 : ℝ) / 10000)) Filter.atTop
      Filter.atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨u₂, h₂⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop (1 / C))
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  obtain ⟨u₃, h₃⟩ := Filter.eventually_atTop.1 hlog
  refine ⟨max u₁ (max u₂ (max u₃ (2 / η))), hu₁.trans (le_max_left _ _), fun u hu s hs1 hs2 => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨j1, j2, j3, j4⟩ := hu
  have hu1 : 1 ≤ u := hu₁.trans j1
  have hu0 : 0 < u := one_pos.trans_le hu1
  obtain ⟨g, hgdef, hfloor, hg, hslope, hsum⟩ := h₁ u j1
  have hD1 : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu1 (by norm_num)
  have hD0 : 0 < scaleD u := one_pos.trans_le hD1
  have hpow : ∀ e : ℝ, scaleD u ^ e = u ^ (e / 10000) := fun e => by
    unfold scaleD
    rw [← Real.rpow_mul hu0.le, one_div_mul_eq_div]
  have hone : ∀ e : ℝ, 0 ≤ e → 1 ≤ scaleD u ^ e := fun e he => Real.one_le_rpow hD1 he
  have hg1 : 1 ≤ g s := by
    rw [hgdef]
    split_ifs
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (h₃ u j3)) (hone _ (by norm_num))
    · exact hone _ (by norm_num)
    · have h := h₂ u j2
      rw [← hpow, div_le_iff₀ hC, mul_comm] at h
      exact h
  have hd1 : 1 ≤ lateSlope u s * u := by
    have hs : (s : ℝ) ≤ 500 := by
      have h : numLate = 500 := by unfold numLate; omega
      exact_mod_cast h ▸ hs2
    unfold lateSlope
    rw [hpow, ← Real.rpow_add_one hu0.ne']
    exact Real.one_le_rpow hu1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : g s * lateSlope u s ≤ η / 4 :=
      (Finset.single_le_sum (f := fun k => g k * lateSlope u k)
        (fun k _ => mul_nonneg (hg k) (hslope k)) (Finset.mem_Icc.2 ⟨hs1, hs2⟩)).trans hsum
    have h2 : (partMax C u s : ℝ) ≤ g s := by
      rw [hfloor]
      exact Nat.floor_le (hg s)
    have h3 : (keepDim u s : ℝ) ≤ lateSlope u s * u :=
      Nat.floor_le (mul_nonneg (hslope s) hu0.le)
    have h4 : (partMax C u s : ℝ) * keepDim u s ≤ η / 4 * u := by
      calc (partMax C u s : ℝ) * keepDim u s ≤ g s * (lateSlope u s * u) :=
            mul_le_mul h2 h3 (Nat.cast_nonneg _) (hg s)
        _ = g s * lateSlope u s * u := by ring
        _ ≤ η / 4 * u := mul_le_mul_of_nonneg_right h1 hu0.le
    have h5 : 2 ≤ u * η := (div_le_iff₀ hη).1 j4
    linarith
  · rw [hfloor]
    exact Nat.le_floor (by exact_mod_cast hg1)
  · exact Nat.le_floor (by exact_mod_cast hd1)

/-- `F_r(S) ≥ 0` at rounded times, §31.3. -/
private theorem failSum_rounded {kt : ℕ} [NeZero kt] {u : ℝ} (hu : 0 < u) {τ : ℕ → ℝ}
    (hτ : RoundedTimes u τ) (ds : TileIndex kt kt → TileIndex kt kt → ℝ)
    (B : TileIndex kt kt → ℝ) (r : ℕ) (S : Finset (TileIndex kt kt)) :
    0 ≤ failSum (schedLevels u τ) ds B r S := by
  unfold failSum
  refine Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) ?_
  have h1 : 0 ≤ levelScale u m := by
    have h2 : 0 < scaleD u := by unfold scaleD; exact Real.rpow_pos_of_pos hu _
    unfold levelScale lateScale ordScale
    split_ifs
    · exact (Real.rpow_pos_of_pos h2 _).le
    · exact (mul_pos (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos h2 _)).le
  have h3 : 0 ≤ τ m := h1.trans (hτ m).1
  have h4 : (schedLevels u τ).time m = τ m := by simp only [schedLevels]
  unfold LevelData.cost
  rw [h4]
  exact div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))

/-- **The parts of a late round on the path**: the number of previous parts is at most `partMax`,
and the number of tiles and the charge of a component are polynomial. -/
theorem late_parts {a b κ : ℝ} {𝒞 : SiteFam} (A₀ : ℝ) (ha : 0 < a) (hb : 0 < b) (hA : 10 ≤ A₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (ε N0 AF D : ℝ), u₀ ≤ H.u → 1 ≤ H.T → H.T ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      ∀ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (m : ℕ), numOrd < m → m ≤ lastLevel →
      ∀ ω ∈ Q.Reach K H m ∩ (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀),
      ∀ S ∈ Q.goneParts K H m ω,
        partNum (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1) S ≤
          partMax (forestRate A₀ / min a b) H.u (m - numOrd) ∧
        (S.card : ℝ) ≤ H.u ∧ ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) := by
  have hΓ : 0 < forestRate A₀ := by unfold forestRate; linarith
  obtain ⟨u₁, h₁⟩ := schedule_previous (Cw := κ) ha hb hΓ
  obtain ⟨u₂, hu₂, h₂⟩ := AsmPath.component_size (forestRate A₀ / min a b)
  refine ⟨max u₁ u₂, hu₂.trans (le_max_right _ _),
    fun H K l kt n _ _ Ωs _ Q ε N0 AF D hu hT hTu hQ 𝒩 m hm hm' ω hω S hS => ?_⟩
  have hu1 : u₁ ≤ H.u := (le_max_left _ _).trans hu
  have hu2 : u₂ ≤ H.u := (le_max_right _ _).trans hu
  have hu0 : 0 < H.u := one_pos.trans_le (hu₂.trans hu2)
  have h1m : 1 ≤ m := by omega
  have hTe : Q.Tested K H m S ω :=
    ((((Q.gone_parts K H hQ h1m hm' ω).2.2 S hS).2.2) hm).1
  have hL := AsmPath.lateComponent hQ hT hTu hm hm' hω.1.1 hω.1.2 hω.2 hTe
  have hms : numOrd + (m - numOrd) = m := by omega
  have hW : m - numOrd < numLate → ∑ x ∈ S, Q.B ω x ≤ lateCut H.u (m - numOrd) := by
    intro hs
    have hlast : m ≠ lastLevel := by
      unfold lastLevel
      omega
    have h := hTe.2.resolve_left hlast
    unfold levelCut at h
    rwa [ite_eq_right (by omega : ¬ m ≤ numOrd)] at h
  have hp := h₁ H.u hu1 kt kt H.T Q.τ Q.ds (H.u ^ κ) (Q.B ω)
    (fun k S => ω ∈ Q.Fail K H k S) (m - numOrd) S (by rw [hms]; exact hL) hW
  rw [hms] at hp
  obtain ⟨h3, h4⟩ := h₂ H.u H.T hu2 (by linarith) hTu
  have h5 := failSum_rounded hu0 hL.times Q.ds (Q.B ω) m S
  have h6 := hL.bounds.total
  refine ⟨?_, hL.bounds.size.trans h3, by linarith⟩
  unfold partMax
  exact Nat.le_floor hp

/-- The number `⌈uD^{−0.04}⌉` that bounds the columns of a part that is removed at an ordinary
level, from (31.5) [eq:R5]. -/
def ordDim (u : ℝ) : ℕ := ⌈u * scaleD u ^ (-(4 / 100) : ℝ)⌉₊

/-- The outstanding tiles have a positive charge, §31.2. -/
private theorem charge_out {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ) : ∀ x ∈ Q.out K H ω r, 0 < Q.B ω x := by
  induction r with
  | zero =>
    intro x hx
    rw [AsmPath.out] at hx
    exact (Finset.mem_filter.1 hx).2
  | succ r ih =>
    intro x hx
    rw [AsmPath.out] at hx
    simp only [Finset.mem_filter] at hx
    exact ih x hx.1

/-- The thresholds of the ordinary levels are at most that of the last one, `uD^{−0.03988}`,
(31.3) [eq:R3]. -/
private theorem cut_top {u : ℝ} (hu : 1 ≤ u) {m : ℕ} (hm : m ≤ numOrd) :
    levelCut u m ≤ u * scaleD u ^ (-(3988 / 100000) : ℝ) := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hD1 : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < scaleD u := one_pos.trans_le hD1
  obtain ⟨hr, -, htop, -⟩ := schedule_exponents hu0
  have h1 : ordScale u m ≤ ordScale u numOrd := by
    unfold ordScale
    refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
    have h2 : (m : ℝ) ≤ numOrd := by exact_mod_cast hm
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) hr.le
    linarith
  unfold levelCut
  rw [ite_eq_left hm]
  unfold ordCut
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hD0.le _)).trans (le_of_eq ?_)
  rw [htop, mul_assoc, ← Real.rpow_add hD0]
  norm_num

/-- **The parts of an ordinary level on the path**, (31.5) [eq:R5]: no tile is marked, every charge
is in the range of the small rank, and the rank bound `D^{−0.00018}B(S)` is at most `ordDim`, which
is at most `ηu`. -/
theorem ord_parts (κ η : ℝ) (hη : 0 < η) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst)
    (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → (2 * ordDim H.u + 1 : ℝ) ≤ η * H.u ∧ ∀ m, 1 ≤ m → m ≤ numOrd →
      ∀ (ω : GridSpace (Site l) n Ωs), ∀ S ∈ Q.goneParts K H m ω,
        (∀ x ∈ S, x ∉ markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) ∧
          Q.B ω x ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ))) ∧
        scaleD H.u ^ (-(0.00018 : ℝ)) * ∑ x ∈ S, Q.B ω x ≤ ordDim H.u ∧
        (S.card : ℝ) ≤ H.u ∧ ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) := by
  have ht : Filter.Tendsto (fun u : ℝ => u ^ ((4 / 100 : ℝ) / 10000)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨u₁, h₁⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop (4 / η))
  refine ⟨max u₁ (max (6 / η) 1), (le_max_right _ _).trans (le_max_right _ _),
    fun H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨j1, j2, j3⟩ := hu
  have hu0 : 0 < H.u := one_pos.trans_le j3
  have hD1 : 1 ≤ scaleD H.u := by unfold scaleD; exact Real.one_le_rpow j3 (by norm_num)
  have hD0 : 0 < scaleD H.u := one_pos.trans_le hD1
  have hsmall : scaleD H.u ^ (-(4 / 100) : ℝ) ≤ η / 4 := by
    have h1 : 4 / η ≤ scaleD H.u ^ (4 / 100 : ℝ) := by
      unfold scaleD
      rw [← Real.rpow_mul hu0.le, one_div_mul_eq_div]
      exact h₁ H.u j1
    rw [Real.rpow_neg hD0.le]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rwa [inv_div]
  refine ⟨?_, fun m hm1 hm ω S hS => ?_⟩
  · have h1 : (ordDim H.u : ℝ) ≤ H.u * scaleD H.u ^ (-(4 / 100) : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hu0.le (Real.rpow_nonneg hD0.le _))).le
    have h2 := mul_le_mul_of_nonneg_left hsmall hu0.le
    have h3 : 6 ≤ H.u * η := (div_le_iff₀ hη).1 j2
    linarith
  have hlast : m ≤ lastLevel := by
    unfold lastLevel
    omega
  have hel := ((((Q.gone_parts K H hQ hm1 hlast ω).2.2 S hS).2.1) hm).1
  have hsum : ∑ x ∈ S, Q.B ω x ≤ H.u * scaleD H.u ^ (-(3988 / 100000) : ℝ) := by
    have h := hel.2
    have e : (schedLevels H.u Q.τ).cut m = levelCut H.u m := by simp only [schedLevels]
    rw [e] at h
    exact h.trans (cut_top j3 hm)
  have hB0 : ∀ x, 0 ≤ Q.B ω x := hQ.charge.2.1 ω
  have hle : ∀ e : ℝ, e ≤ 0 → H.u * scaleD H.u ^ e ≤ H.u := fun e he =>
    mul_le_of_le_one_right hu0.le (Real.rpow_le_one_of_one_le_of_nonpos hD1 he)
  have hsumu : ∑ x ∈ S, Q.B ω x ≤ H.u := hsum.trans (hle _ (by norm_num))
  have hpos : ∀ x ∈ S, 1 ≤ Q.B ω x := by
    intro x hx
    have hSp := (Finset.mem_filter.1 hS).1
    have h1 := charge_out Q K H ω (m - 1) x (partsIn_subset hSp hx)
    refine le_trans ?_ (hQ.charge.2.2 ω x h1)
    unfold actFloor
    exact Real.one_le_rpow hD1 (by norm_num)
  refine ⟨fun x hx => ⟨Finset.disjoint_left.1 hel.1 hx, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.single_le_sum (f := Q.B ω) (fun y _ => hB0 y) hx).trans (hsum.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)) hu0.le
  · refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hD0.le _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add hD0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hu0.le) (Nat.le_ceil _)
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  · have h1 := Finset.card_nsmul_le_sum S (Q.B ω) 1 hpos
    rw [nsmul_eq_mul, mul_one] at h1
    exact h1.trans hsumu
  · refine hsumu.trans ?_
    conv_lhs => rw [← Real.rpow_one H.u]
    exact Real.rpow_le_rpow_of_exponent_le j3 (by norm_num)

end AndersonEdge
