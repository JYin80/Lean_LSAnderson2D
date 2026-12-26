module

public import AndersonEdge.Growth.Times

/-!
# The sum over the retained ranks

(38.8) [eq:L34]: the counts (31.12) [eq:R12] of the parts at the observations, the two ranges before
and after `T₁`, the geometric mean of the two members of the minimum, and the comparison with
`𝓗 = u²D^{−0.3}`.
-/

@[expose] public section

open Anderson2D Anderson2D.Forest

noncomputable section

namespace AndersonEdge

/-- The number of parts used on the interval from the observation `k`: single supertiles through
`T₁`, then the parts of the previous level of the schedule, §38.3 [sub:growth-3]. -/
def coverNum {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (Λ : Lower.LevelData)
    (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ) (B : TileIndex n₁ n₂ → ℝ)
    (S : Finset (TileIndex n₁ n₂)) (jT k : ℕ) : ℕ :=
  if k ≤ jT then S.card else Lower.partNum Λ ds B (k - jT) S

/-- The counts (31.12) [eq:R12] at the observations `1 ≤ k < K` with the constant `C_A`: at most
`C_AT/H_act` through `T₁`, and `2C_A min(T/H_act, T(log u)²/r')` with the previous time `r'` after
it. -/
structure CoverCounts (CA T u : ℝ) (jT K : ℕ) (o m : ℕ → ℝ) : Prop where
  /-- The counts are nonnegative. -/
  nonneg : ∀ k, 0 ≤ m k
  /-- The supertiles through `T₁`. -/
  early : ∀ k, 1 ≤ k → k < K → k ≤ jT → m k ≤ CA * (T / Lower.actFloor u)
  /-- The parts of the cover after `T₁`. -/
  late : ∀ k, k < K → jT < k →
    m k ≤ 2 * CA * min (T / Lower.actFloor u) (T * Real.log u ^ 2 / o (k - 1))

/-! ### The counts of a late component -/

/-- The late part of `coverCounts_of_late`, from `Lower.schedule_partNum`. -/
private theorem sum_late_counts {a b Γ Cw C₀ R : ℝ} (ha : 0 < a) (hb : 0 < b) (hΓ : 0 < Γ) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (T : ℝ) (τ : ℕ → ℝ)
      (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ) (w : ℝ)
      (B : TileIndex n₁ n₂ → ℝ) (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) (r : ℕ)
      (S : Finset (TileIndex n₁ n₂)) (jI jT : ℕ) (o : ℕ → ℝ),
      Lower.LateComponent u T Cw a b Γ τ ds w B fail r S → ObsTimes u C₀ R τ jI jT o →
      ∀ k, k < jT + r - 1 → jT < k → (coverNum (Lower.schedLevels u τ) ds B S jT k : ℝ) ≤
        2 * (Γ / min a b) * min (T / Lower.actFloor u) (T * Real.log u ^ 2 / o (k - 1)) := by
  obtain ⟨u₀, H⟩ := Lower.schedule_partNum (Cw := Cw) ha hb hΓ
  refine ⟨u₀, fun u hu n₁ n₂ _ _ T τ ds w B fail r S jI jT o hL ho k hk hjk => ?_⟩
  have h1 := H u hu n₁ n₂ T τ ds w B fail r S hL (k - jT) (by omega) (by omega)
  have h2 := ho.sched (k - jT - 1) (by have := hL.round; omega)
  rw [show jT + (k - jT - 1) = k - 1 by omega, show k - jT - 1 + 1 = k - jT by omega] at h2
  unfold coverNum
  rw [ite_eq_right (by omega), h2]
  exact h1

/-- (31.12) [eq:R12] at the observations for an incoming late component that is tested at the round
`r`, whose observation has the index `jT + r − 1`; `C_A = Γ/min(a, b)`. -/
theorem coverCounts_of_late {a b Γ Cw C₀ R : ℝ} (ha : 0 < a) (hb : 0 < b) (hΓ : 0 < Γ) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (T : ℝ) (τ : ℕ → ℝ)
      (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ) (w : ℝ)
      (B : TileIndex n₁ n₂ → ℝ) (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) (r : ℕ)
      (S : Finset (TileIndex n₁ n₂)) (jI jT : ℕ) (o : ℕ → ℝ),
      Lower.LateComponent u T Cw a b Γ τ ds w B fail r S → ObsTimes u C₀ R τ jI jT o →
        CoverCounts (Γ / min a b) T u jT (jT + r - 1) o
          (fun k => coverNum (Lower.schedLevels u τ) ds B S jT k) := by
  obtain ⟨u₀, H⟩ := sum_late_counts (Cw := Cw) (C₀ := C₀) (R := R) ha hb hΓ
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu n₁ n₂ _ _ T τ ds w B fail r S jI jT o hL ho => ?_⟩
  refine ⟨fun k => Nat.cast_nonneg _, fun k _ _ hk => ?_, fun k hk hjk =>
    H u ((le_max_left _ _).trans hu) n₁ n₂ T τ ds w B fail r S jI jT o hL ho k hk hjk⟩
  have h : coverNum (Lower.schedLevels u τ) ds B S jT k = S.card := by
    unfold coverNum
    exact ite_eq_left hk
  rw [h, ← mul_div_assoc]
  exact hL.bounds.size

/-! ### The scales and the observation times -/

private theorem sum_one_le_scaleD {u : ℝ} (hu : 1 ≤ u) : 1 ≤ Lower.scaleD u := by
  unfold Lower.scaleD
  exact Real.one_le_rpow hu (by norm_num)

/-- A power of `D` as a power of `u`. -/
private theorem sum_scaleD_rpow {u : ℝ} (hu : 0 ≤ u) (e : ℝ) :
    Lower.scaleD u ^ e = u ^ (1 / 10000 * e) := by
  unfold Lower.scaleD
  rw [← Real.rpow_mul hu]

/-- `1/H_act = D^{−1.4}`. -/
private theorem sum_actFloor {u : ℝ} (hu : 1 ≤ u) (T : ℝ) :
    T / Lower.actFloor u = T * Lower.scaleD u ^ (-(14 / 10) : ℝ) := by
  unfold Lower.actFloor
  rw [Real.rpow_neg (by linarith [sum_one_le_scaleD hu]), div_eq_mul_inv]

/-- The second time of the schedule is at most `(2D^{0.6501})²`. -/
private theorem sum_time_two {u : ℝ} (hu : 1 ≤ u) {τ : ℕ → ℝ} (hτ : Lower.RoundedTimes u τ) :
    τ 2 ≤ (2 * Lower.scaleD u ^ (6501 / 10000 : ℝ)) ^ 2 := by
  have hD := sum_one_le_scaleD hu
  have h1 : Lower.levelScale u 2 ≤ Lower.scaleD u ^ (13002 / 10000 : ℝ) := by
    unfold Lower.levelScale
    rw [ite_eq_left (by unfold Lower.numOrd; omega : 2 ≤ Lower.numOrd)]
    unfold Lower.ordScale Lower.ordRate
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have h2 : 1 ≤ Lower.scaleD u ^ (13002 / 10000 : ℝ) := Real.one_le_rpow hD (by norm_num)
  have h3 : (Lower.scaleD u ^ (6501 / 10000 : ℝ)) ^ 2 = Lower.scaleD u ^ (13002 / 10000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [mul_pow, h3]
  linarith [(hτ 2).2]

/-- Before the last time the observation times are positive and increasing. -/
private theorem sum_times {C₀ R : ℝ} (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) : ∃ u₀ : ℝ, 3 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (τ : ℕ → ℝ) (jI jT : ℕ) (o : ℕ → ℝ), Lower.RoundedTimes u τ →
      ObsTimes u C₀ R τ jI jT o → (jT : ℝ) ≤ 4 * (1 + Real.log u) ∧
        (∀ k ≤ obsLast jT, 0 < o k) ∧
        (∀ j k, j ≤ k → k ≤ obsLast jT → o j ≤ o k) ∧
        ∀ k, 1 ≤ k → k < obsLast jT →
          o (k + 1) ≤ (R ^ 2 + 2 * Lower.scaleD u ^ (1 / 10000 : ℝ)) * o k := by
  obtain ⟨u₀, -, H⟩ := obsTimes_steps C₀ R hR hC
  refine ⟨max u₀ 3, le_max_right _ _, fun u hu τ jI jT o hτ ho => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := H u ((le_max_left _ _).trans hu) τ jI jT o hτ ho
  have hu3 : 3 ≤ u := (le_max_right _ _).trans hu
  have hpos : ∀ k ≤ obsLast jT, 0 < o k := fun k hk => by
    refine lt_of_lt_of_le ?_ (h2 k hk).1
    unfold Lower.warmEnd
    have := Real.log_pos (by linarith : 1 < u)
    positivity
  refine ⟨h1, hpos, fun j k hjk hk => ?_, h4⟩
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hp := hpos k (by omega)
    refine (ih (by omega)).trans (le_trans ?_ (h3 k (by omega)))
    nlinarith

/-! ### The range before `T₁` -/

/-- One term of the first range. -/
private theorem sum_early_term {u T CA l m s G E : ℝ} (hu : 0 ≤ u) (hTu : T ≤ u) (hA : 0 ≤ CA)
    (hl : 0 ≤ l) (hs : s ≤ 2 * G) (hs0 : 0 ≤ s) (hG : 1 ≤ G) (hE : 0 ≤ E)
    (hm : m ≤ CA * (T * E)) :
    u * m * (1 + l + s) ≤ 3 * CA * (u ^ 2 * (E * G) * (1 + l)) := by
  have h1 : 1 + l + s ≤ 3 * (G * (1 + l)) := by nlinarith
  have h2 : m ≤ CA * (u * E) := hm.trans (by gcongr)
  calc u * m * (1 + l + s) ≤ u * (CA * (u * E)) * (3 * (G * (1 + l))) := by gcongr
    _ = _ := by ring

/-- The range `s ≤ T₁` of (38.8) [eq:L34]: with `√v ≤ 2D^{0.6501}` and `O(1 + log u)` intervals the
sum is at most `Cu²D^{−0.7499}(1 + log u)²`. -/
theorem early_sum (C₀ R : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) : ∃ C u₀ : ℝ, 0 < C ∧ 1 ≤ u₀ ∧
    ∀ u T CA : ℝ, u₀ ≤ u → 0 ≤ T → T ≤ u → 0 ≤ CA → ∀ (τ : ℕ → ℝ) (jI jT K : ℕ) (o m : ℕ → ℝ),
      Lower.RoundedTimes u τ → ObsTimes u C₀ R τ jI jT o → K ≤ obsLast jT →
      CoverCounts CA T u jT K o m →
      ∑ k ∈ (Finset.Ico 1 K).filter (· ≤ jT), u * m k * (1 + Real.log u + √(o (k + 1))) ≤
        C * CA * (u ^ 2 * Lower.scaleD u ^ (-(7499 / 10000) : ℝ) * (1 + Real.log u) ^ 2) := by
  obtain ⟨u₀, hu₀, H⟩ := sum_times hR hC
  refine ⟨12, u₀, by norm_num, by linarith, ?_⟩
  intro u T CA hu hT hTu hA τ jI jT K o m hτ ho hK hm
  obtain ⟨h1, h2, h3, -⟩ := H u hu τ jI jT o hτ ho
  have hu1 : 1 ≤ u := by linarith
  have hD := sum_one_le_scaleD hu1
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hjT : jT + 1 ≤ obsLast jT := by
    unfold obsLast Lower.lastLevel Lower.numOrd
    omega
  have hE : Lower.scaleD u ^ (-(14 / 10) : ℝ) * Lower.scaleD u ^ (6501 / 10000 : ℝ) =
      Lower.scaleD u ^ (-(7499 / 10000) : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hterm : ∀ k ∈ (Finset.Ico 1 K).filter (· ≤ jT),
      u * m k * (1 + Real.log u + √(o (k + 1))) ≤
        3 * CA * (u ^ 2 * Lower.scaleD u ^ (-(7499 / 10000) : ℝ) * (1 + Real.log u)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨hk3, hk4⟩ := Finset.mem_Ico.1 hk1
    have hv : √(o (k + 1)) ≤ 2 * Lower.scaleD u ^ (6501 / 10000 : ℝ) := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      refine (h3 (k + 1) (jT + 1) (by omega) hjT).trans ?_
      rw [ho.sched 1 (by unfold Lower.lastLevel Lower.numOrd; omega)]
      exact sum_time_two hu1 hτ
    have hmk := hm.early k hk3 hk4 hk2
    rw [sum_actFloor hu1] at hmk
    rw [← hE]
    exact sum_early_term (by linarith) hTu hA hl hv (Real.sqrt_nonneg _)
      (Real.one_le_rpow hD (by norm_num)) (by positivity) hmk
  have hcard : (((Finset.Ico 1 K).filter (· ≤ jT)).card : ℝ) ≤ 4 * (1 + Real.log u) := by
    refine le_trans (Nat.cast_le.2 ?_) h1
    calc ((Finset.Ico 1 K).filter (· ≤ jT)).card ≤ (Finset.Ico 1 (jT + 1)).card :=
          Finset.card_le_card fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
            omega
      _ = jT := by rw [Nat.card_Ico, Nat.add_sub_cancel]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
  ring

/-! ### The range after `T₁` -/

/-- One term of the second range, by the geometric mean of the two members of the minimum:
`P = D^{−0.7}`, `X = D^{0.0001}`, `q = √r'`. -/
private theorem sum_late_term {u T CA l m s P X q Q : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) (hTu : T ≤ u)
    (hA : 0 ≤ CA) (hl : 0 ≤ l) (hP0 : 0 ≤ P) (hP : P ≤ 1) (hX : 1 ≤ X) (hq : 0 < q) (hQ : 0 ≤ Q)
    (hs0 : 0 ≤ s) (hs : s ≤ Q * X * q)
    (hm : m ≤ 2 * CA * min (T * P ^ 2) (T * l ^ 2 / q ^ 2)) :
    u * m * (1 + l + s) ≤ 2 * (Q + 1) * CA * (u ^ 2 * (P * X) * (1 + l)) := by
  have g1 : min (T * P ^ 2) (T * l ^ 2 / q ^ 2) ≤ T * P * l / q := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have k0 : 0 ≤ min (T * P ^ 2) (T * l ^ 2 / q ^ 2) := le_min (by positivity) (by positivity)
    calc min (T * P ^ 2) (T * l ^ 2 / q ^ 2) ^ 2
        ≤ (T * P ^ 2) * (T * l ^ 2 / q ^ 2) := by
          rw [sq]
          exact mul_le_mul (min_le_left _ _) (min_le_right _ _) k0 (by positivity)
      _ = (T * P * l / q) ^ 2 := by ring
  have a1 : m * s ≤ 2 * CA * (T * (P * X) * l) * Q := by
    calc m * s ≤ (2 * CA * (T * P * l / q)) * (Q * X * q) :=
          mul_le_mul (hm.trans (by gcongr)) hs hs0 (by positivity)
      _ = _ := by field_simp
  have a2 : m ≤ 2 * CA * (T * (P * X)) := by
    refine hm.trans ?_
    have : P ^ 2 ≤ P * X := by nlinarith
    have := (min_le_left (T * P ^ 2) (T * l ^ 2 / q ^ 2)).trans
      (mul_le_mul_of_nonneg_left this hT)
    gcongr
  have hPX : 0 ≤ P * X := by positivity
  calc u * m * (1 + l + s) = u * (m * (1 + l) + m * s) := by ring
    _ ≤ u * (2 * CA * (T * (P * X)) * (1 + l) + 2 * CA * (T * (P * X) * (1 + l)) * Q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (a1.trans ?_)) hu
        · exact mul_le_mul_of_nonneg_right a2 (by linarith)
        · gcongr
          linarith
    _ ≤ u * (2 * CA * (u * (P * X)) * (1 + l) + 2 * CA * (u * (P * X) * (1 + l)) * Q) := by
        gcongr
    _ = _ := by ring

/-- The range `s ≥ T₂` of (38.8) [eq:L34]: the geometric mean of the two members of the minimum and
`√v ≤ 2D^{0.0001}√r'` give at most `Cu²D^{−0.6999}(1 + log u)²` for the fixed number of times. -/
theorem late_sum (C₀ R : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) : ∃ C u₀ : ℝ, 0 < C ∧ 1 ≤ u₀ ∧
    ∀ u T CA : ℝ, u₀ ≤ u → 0 ≤ T → T ≤ u → 0 ≤ CA → ∀ (τ : ℕ → ℝ) (jI jT K : ℕ) (o m : ℕ → ℝ),
      Lower.RoundedTimes u τ → ObsTimes u C₀ R τ jI jT o → K ≤ obsLast jT →
      CoverCounts CA T u jT K o m →
      ∑ k ∈ (Finset.Ico 1 K).filter (jT < ·), u * m k * (1 + Real.log u + √(o (k + 1))) ≤
        C * CA * (u ^ 2 * Lower.scaleD u ^ (-(6999 / 10000) : ℝ) * (1 + Real.log u) ^ 2) := by
  obtain ⟨u₀, hu₀, H⟩ := sum_times hR hC
  have hN : 0 < (Lower.lastLevel : ℝ) := by
    refine Nat.cast_pos.2 ?_
    unfold Lower.lastLevel Lower.numOrd
    omega
  refine ⟨2 * (R ^ 2 + 2 + 1) * Lower.lastLevel, u₀, by positivity, by linarith, ?_⟩
  intro u T CA hu hT hTu hA τ jI jT K o m hτ ho hK hm
  obtain ⟨-, h2, -, h4⟩ := H u hu τ jI jT o hτ ho
  have hu1 : 1 ≤ u := by linarith
  have hD := sum_one_le_scaleD hu1
  have hD0 : 0 < Lower.scaleD u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hX : 1 ≤ Lower.scaleD u ^ (1 / 10000 : ℝ) := Real.one_le_rpow hD (by norm_num)
  have hE : Lower.scaleD u ^ (-(7 / 10) : ℝ) * Lower.scaleD u ^ (1 / 10000 : ℝ) =
      Lower.scaleD u ^ (-(6999 / 10000) : ℝ) := by
    rw [← Real.rpow_add hD0]
    norm_num
  have hP2 : (Lower.scaleD u ^ (-(7 / 10) : ℝ)) ^ 2 = Lower.scaleD u ^ (-(14 / 10) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    norm_num
  have hterm : ∀ k ∈ (Finset.Ico 1 K).filter (jT < ·),
      u * m k * (1 + Real.log u + √(o (k + 1))) ≤ 2 * (R ^ 2 + 2 + 1) * CA *
        (u ^ 2 * Lower.scaleD u ^ (-(6999 / 10000) : ℝ) * (1 + Real.log u)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨-, hk4⟩ := Finset.mem_Ico.1 hk1
    have hj1 : 1 < jT := ho.insert.1.trans ho.insert.2.1
    have hr := h2 (k - 1) (by omega)
    have s1 := h4 (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at s1
    have s2 := h4 k (by omega) (by omega)
    have hF : R ^ 2 + 2 * Lower.scaleD u ^ (1 / 10000 : ℝ) ≤
        (R ^ 2 + 2) * Lower.scaleD u ^ (1 / 10000 : ℝ) := by
      nlinarith [sq_nonneg R]
    have hv : √(o (k + 1)) ≤
        (R ^ 2 + 2) * Lower.scaleD u ^ (1 / 10000 : ℝ) * √(o (k - 1)) := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      rw [mul_pow, Real.sq_sqrt hr.le, sq ((R ^ 2 + 2) * _), mul_assoc]
      refine s2.trans (mul_le_mul hF (s1.trans (mul_le_mul_of_nonneg_right hF hr.le))
        (h2 k (by omega)).le (by positivity))
    have hmk := hm.late k hk4 hk2
    rw [sum_actFloor hu1, ← hP2, ← Real.sq_sqrt hr.le] at hmk
    rw [← hE]
    exact sum_late_term (by linarith) hT hTu hA hl (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)) hX (Real.sqrt_pos.2 hr)
      (by positivity) (Real.sqrt_nonneg _) hv hmk
  have hcard : (((Finset.Ico 1 K).filter (jT < ·)).card : ℝ) ≤ Lower.lastLevel := by
    refine Nat.cast_le.2 ?_
    calc ((Finset.Ico 1 K).filter (jT < ·)).card ≤
          (Finset.Ico jT (jT + Lower.lastLevel)).card :=
          Finset.card_le_card fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
            unfold obsLast at hK
            omega
      _ = Lower.lastLevel := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hl2 : 1 + Real.log u ≤ (1 + Real.log u) ^ 2 := by nlinarith
  calc _ ≤ (Lower.lastLevel : ℝ) * (2 * (R ^ 2 + 2 + 1) * CA *
        (u ^ 2 * Lower.scaleD u ^ (-(6999 / 10000) : ℝ) * (1 + Real.log u) ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### The comparison with `𝓗` -/

/-- The two ranges of (38.8) [eq:L34] together, from `early_sum` and `late_sum`. -/
private theorem sum_ranges (C₀ R CA Cs : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) (hA : 0 ≤ CA)
    (hs : 0 ≤ Cs) :
    ∃ C u₀ : ℝ, 0 < C ∧ 1 ≤ u₀ ∧ ∀ u T : ℝ, u₀ ≤ u → 0 ≤ T → T ≤ u →
    ∀ (τ : ℕ → ℝ) (jI jT K : ℕ) (o m r ρ : ℕ → ℝ), Lower.RoundedTimes u τ →
      ObsTimes u C₀ R τ jI jT o → K ≤ obsLast jT → CoverCounts CA T u jT K o m →
      (∀ k, 1 ≤ k → k < K → 0 ≤ r k ∧ r k ≤ 2 * (u * m k) ∧ 0 ≤ ρ k ∧
        ρ k ≤ Cs * (1 + Real.log u + √(o (k + 1)))) →
      ∑ k ∈ Finset.Ico 1 K, r k * ρ k ≤ C * (u ^ 2 * (Lower.scaleD u ^ (-(7499 / 10000) : ℝ) +
        Lower.scaleD u ^ (-(6999 / 10000) : ℝ)) * (1 + Real.log u) ^ 2) := by
  obtain ⟨C₁, u₁, hC₁, hu₁, H1⟩ := early_sum C₀ R hR hC
  obtain ⟨C₂, u₂, hC₂, -, H2⟩ := late_sum C₀ R hR hC
  refine ⟨2 * Cs * (C₁ + C₂) * CA + 1, max u₁ u₂, by positivity, hu₁.trans (le_max_left _ _), ?_⟩
  intro u T hu hT hTu τ jI jT K o m r ρ hτ ho hK hm hr
  have h1 := H1 u T CA ((le_max_left _ _).trans hu) hT hTu hA τ jI jT K o m hτ ho hK hm
  have h2 := H2 u T CA ((le_max_right _ _).trans hu) hT hTu hA τ jI jT K o m hτ ho hK hm
  have hu1 : 1 ≤ u := hu₁.trans ((le_max_left _ _).trans hu)
  have hD : 0 < Lower.scaleD u := by linarith [sum_one_le_scaleD hu1]
  set S₁ := u ^ 2 * Lower.scaleD u ^ (-(7499 / 10000) : ℝ) * (1 + Real.log u) ^ 2 with hS₁
  set S₂ := u ^ 2 * Lower.scaleD u ^ (-(6999 / 10000) : ℝ) * (1 + Real.log u) ^ 2 with hS₂
  have p1 : 0 ≤ S₁ := by positivity
  have p2 : 0 ≤ S₂ := by positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 K) (· ≤ jT)
    fun k => u * m k * (1 + Real.log u + √(o (k + 1)))
  simp only [not_le] at hsplit
  have h3 : ∑ k ∈ Finset.Ico 1 K, r k * ρ k ≤ 2 * Cs * ∑ k ∈ Finset.Ico 1 K,
      u * m k * (1 + Real.log u + √(o (k + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨b1, b2, b3, b4⟩ := hr k a1 a2
    exact (mul_le_mul b2 b4 b3 (b1.trans b2)).trans (le_of_eq (by ring))
  refine h3.trans ?_
  rw [← hsplit]
  calc _ ≤ 2 * Cs * (C₁ * CA * S₁ + C₂ * CA * S₂) := by gcongr
    _ ≤ (2 * Cs * (C₁ + C₂) * CA + 1) * (S₁ + S₂) := by
        have : 0 ≤ Cs * CA := by positivity
        have e1 : 0 ≤ Cs * CA * C₂ * S₁ := by positivity
        have e2 : 0 ≤ Cs * CA * C₁ * S₂ := by positivity
        nlinarith
    _ = _ := by rw [hS₁, hS₂]; ring

/-- A term `Cu^a(log u)^q` with `a < 1.99997` is at most a quarter of `𝓗`. -/
private theorem sum_quarter (C : ℝ) (q : ℕ) {a : ℝ} (ha : a < 199997 / 100000) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
      C * Real.log u ^ q * u ^ a ≤ 1 / 4 * Lower.volCost u := by
  obtain ⟨u₀, H⟩ := Lower.log_pow_absorb (C := C) q (by norm_num : (0 : ℝ) < 1 / 4)
    (sub_pos.2 ha)
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  have hu1 : 0 < u := by linarith [(le_max_right u₀ 1).trans hu]
  have h : Lower.volCost u = u ^ (199997 / 100000 : ℝ) := by
    unfold Lower.volCost
    rw [sum_scaleD_rpow hu1.le, ← Real.rpow_natCast, ← Real.rpow_add hu1]
    norm_num
  rw [h]
  exact H u ((le_max_left _ _).trans hu) _ _ le_rfl

/-- (38.8) [eq:L34] against `𝓗 = u²D^{−0.3}`: with retained ranks `r_k ≤ 2um_k` and logarithms
`ρ_k ≤ C_*(1 + log u + √v)` the exponent in (38.8) is at most `𝓗`. The constants `C_A` and
`C_*` come before the size. -/
theorem growth_total (C₀ R CA Cs : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) (hA : 0 ≤ CA)
    (hs : 0 ≤ Cs) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u T : ℝ, u₀ ≤ u → 0 ≤ T → T ≤ u →
    ∀ (τ : ℕ → ℝ) (jI jT K : ℕ) (o m r ρ : ℕ → ℝ), Lower.RoundedTimes u τ →
      ObsTimes u C₀ R τ jI jT o → K ≤ obsLast jT → CoverCounts CA T u jT K o m →
      (∀ k, 1 ≤ k → k < K → 0 ≤ r k ∧ r k ≤ 2 * (u * m k) ∧ 0 ≤ ρ k ∧
        ρ k ≤ Cs * (1 + Real.log u + √(o (k + 1)))) →
      u + 1000 * (2 * u ^ (1.3 : ℝ) + ∑ k ∈ Finset.Ico 1 K, r k * ρ k) ≤ Lower.volCost u := by
  obtain ⟨C, u₁, hC0, hu₁, H⟩ := sum_ranges C₀ R CA Cs hR hC hA hs
  obtain ⟨u₂, -, h₂⟩ := sum_quarter 1 0 (a := 1) (by norm_num)
  obtain ⟨u₃, -, h₃⟩ := sum_quarter 2000 0 (a := 1.3) (by norm_num)
  obtain ⟨u₄, -, h₄⟩ := sum_quarter (4000 * C) 2 (a := 199992501 / 100000000) (by norm_num)
  obtain ⟨u₅, -, h₅⟩ := sum_quarter (4000 * C) 2 (a := 199993001 / 100000000) (by norm_num)
  refine ⟨max u₁ (max (max u₂ u₃) (max (max u₄ u₅) (Real.exp 1))), hu₁.trans (le_max_left _ _), ?_⟩
  intro u T hu hT hTu τ jI jT K o m r ρ hτ ho hK hm hr
  simp only [max_le_iff] at hu
  obtain ⟨g₁, ⟨g₂, g₃⟩, ⟨g₄, g₅⟩, g₆⟩ := hu
  have hu0 : 0 < u := by linarith
  have hl : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 g₆
  have k₁ := H u T g₁ hT hTu τ jI jT K o m r ρ hτ ho hK hm hr
  have k₂ := h₂ u g₂
  have k₃ := h₃ u g₃
  have k₄ := h₄ u g₄
  have k₅ := h₅ u g₅
  rw [pow_zero, mul_one, one_mul, Real.rpow_one] at k₂
  rw [pow_zero, mul_one] at k₃
  have e₄ : u ^ 2 * Lower.scaleD u ^ (-(7499 / 10000) : ℝ) =
      u ^ (199992501 / 100000000 : ℝ) := by
    rw [sum_scaleD_rpow hu0.le, ← Real.rpow_natCast, ← Real.rpow_add hu0]
    norm_num
  have e₅ : u ^ 2 * Lower.scaleD u ^ (-(6999 / 10000) : ℝ) =
      u ^ (199993001 / 100000000 : ℝ) := by
    rw [sum_scaleD_rpow hu0.le, ← Real.rpow_natCast, ← Real.rpow_add hu0]
    norm_num
  rw [mul_add, e₄, e₅] at k₁
  have hlog : (1 + Real.log u) ^ 2 ≤ 4 * Real.log u ^ 2 := by nlinarith
  have k₆ : ∑ k ∈ Finset.Ico 1 K, r k * ρ k ≤ C * ((u ^ (199992501 / 100000000 : ℝ) +
      u ^ (199993001 / 100000000 : ℝ)) * (4 * Real.log u ^ 2)) := by
    refine k₁.trans ?_
    gcongr
  linarith

end AndersonEdge
