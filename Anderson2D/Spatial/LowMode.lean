module

public import Anderson2D.Spatial.Compact

/-!
# The low-mode bound along a track

For `ξ > 0`, `⟨g, P_t g⟩_{c_t} ≤ ξ‖g‖²_t + C_ξ B_t(g)²` (6.20), from the form equivalence (6.17)
and the Poincaré and cell estimates (6.18), (6.19).
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

section LowModeMain

variable {l : ℕ} [NeZero l]

/-- The incoming moments give `∑_a c(a)D_{ab}²(1 + d(a,b)/ℓ)⁴ ≤ 16|J₀| + 8|J₆₀|` for every `b`. -/
theorem lowMode_Jbound (d : SpatialData l) (hd : d.IsMarkov) {ℓ J0 J60 : ℝ} (hℓ : 0 < ℓ)
    (h0 : d.Jmom ℓ 0 ≤ J0) (h60 : d.Jmom ℓ 60 ≤ J60) (b : Site l) :
    ∑ a, d.c a * d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ) ^ 4 ≤ 16 * |J0| + 8 * |J60| := by
  have hbdd : ∀ j, BddAbove (Set.range fun a : Site l =>
      ∑ b, d.c b * SpatialData.rho ℓ a b ^ (2 * j) * d.D a b ^ 2) :=
    fun j => (Set.finite_range _).bddAbove
  have hJ : ∀ j, ∑ a, d.c a * SpatialData.rho ℓ b a ^ (2 * j) * d.D b a ^ 2 ≤ d.Jmom ℓ j :=
    fun j => le_ciSup (hbdd j) b
  have hpt : ∀ a, d.c a * d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ) ^ 4 ≤
      16 * (d.c a * SpatialData.rho ℓ b a ^ (2 * 0) * d.D b a ^ 2) +
        8 * (d.c a * SpatialData.rho ℓ b a ^ (2 * 60) * d.D b a ^ 2) := by
    intro a
    have hs : torusDist a b = torusDist b a := by simp only [torusDist, cyclicDist, min_comm]
    rw [compact_D_symm hd a b, hs]
    set ρ := SpatialData.rho ℓ b a
    have hρ : (torusDist b a : ℝ) / ℓ = ρ := rfl
    rw [hρ]
    have hρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hℓ.le
    have h1 : (1 + ρ) ^ 4 ≤ 16 + 8 * ρ ^ 120 := by
      have h2 : (1 + ρ) ^ 4 ≤ 8 + 8 * ρ ^ 4 := by
        nlinarith [mul_nonneg (sq_nonneg (ρ - 1))
          (by positivity : (0 : ℝ) ≤ 7 * ρ ^ 2 + 10 * ρ + 7)]
      have h3 : ρ ^ 4 ≤ 1 + ρ ^ 120 := by
        rcases le_total ρ 1 with h | h
        · have := pow_le_one₀ (n := 4) hρ0 h
          have := pow_nonneg hρ0 120
          linarith
        · have := pow_le_pow_right₀ h (show 4 ≤ 120 by norm_num); linarith
      linarith
    have hw : 0 ≤ d.c a * d.D b a ^ 2 := mul_nonneg (hd.1 a).le (sq_nonneg _)
    calc d.c a * d.D b a ^ 2 * (1 + ρ) ^ 4 ≤ d.c a * d.D b a ^ 2 * (16 + 8 * ρ ^ 120) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = _ := by ring
  calc _ ≤ ∑ a, (16 * (d.c a * SpatialData.rho ℓ b a ^ (2 * 0) * d.D b a ^ 2) +
        8 * (d.c a * SpatialData.rho ℓ b a ^ (2 * 60) * d.D b a ^ 2)) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ ≤ 16 * d.Jmom ℓ 0 + 8 * d.Jmom ℓ 60 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith [hJ 0, hJ 60]
    _ ≤ _ := by linarith [le_abs_self J0, le_abs_self J60]

/-- The constant backward path `z_j ≡ Y_j` carried through the returns is admissible with
endpoint `g`. -/
theorem lowMode_path_exists (T : Track l) {k : ℕ} (g : Site l → ℝ) :
    ∃ z, T.Admissible k z ∧ T.endVal k z = g := by
  refine ⟨fun j _ => formEquiv_bwd T k g j, ⟨fun j _ => contDiffOn_const, fun j hj0 hjk => ?_⟩, ?_⟩
  · simp only
    unfold formEquiv_bwd
    have e : k - 1 - (j - 1) = (k - 1 - j) + 1 := by omega
    have e2 : k - 1 - (k - 1 - j) = j := by omega
    rw [e, formEquiv_bwdAux, e2]
  · simp only [Track.endVal, formEquiv_bwd, Nat.sub_self]
    rfl


/-- The norm comparisons (6.16) along the pull-back from a base node `p < k` with
`s_k − s_p ≤ τ`, with the loss `e^σ`. -/
def lowMode_norms (T : Track l) (k : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p, p < k → T.s k - T.s p ≤ τ →
    (∀ j, p ≤ j → j < k → ∀ x, (T.dat p).sqNorm (compact_pull T p j x) ≤
      Real.exp (σ + (T.s j - T.s p)) * (T.dat j).sqNorm x) ∧
    ∀ x, (T.pre k).sqNorm x ≤ Real.exp (σ - (T.s k - T.s p)) *
      (T.dat p).sqNorm (compact_pull T p (k - 1) x)

/-- §6.2.9 [sc-B3-5], the case of epoch at least `L`: by (6.18) from the node
where epoch `m − L` starts, `‖g‖_t ≤ (1 + δ)√A_t(z) + C B_t(g)` for an admissible `z`
ending at `g` with `A_t(z) ≤ ‖g‖²_t`. -/
theorem lowMode_case_long (T : Track l) (lam : ℕ → ℝ) (G : CellGrid l) (g : Site l → ℝ)
    (z : ℕ → ℝ → Site l → ℝ) {k n L : ℕ}
    {m η Λ σ δ CA Co Qd τ d₀ κm κp mlo mhi bin Bin J0 J60 : ℝ}
    (hk : 0 < k) (hs : ∀ j < k, T.s j < T.s (j + 1)) (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) (hmd : T.MassDrift η k)
    (hη14 : η ≤ 1 / 4)
    (hR : T.Returns m κm κp d₀ Λ lam k) (hlam0 : ∀ q ∈ T.ret, 0 < q → q ≤ k → 0 ≤ lam q)
    (hOsc : ∀ j ep, j ≤ k → ep ≤ T.epoch j → T.epoch j ≤ ep + L → ∀ G : CellGrid l,
      G.Comparable κm κp (ellAt m (T.s j)) →
        G.oscSq (T.epochField n ep (z 0 (T.s 0))) ≤ Co * (T.dat 0).energy (z 0 (T.s 0)))
    (hpc : ∑ p ∈ T.pieceStarts k, (T.pieceHsq k n p z + T.pieceQsq k p z) ≤ CA * T.action k z)
    (hnorms : lowMode_norms T k σ τ) (hexp : Real.exp σ ≤ 1 + δ / 8)
    (hexp2 : Real.exp (σ / 2) ≤ 2) (hlog : 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1)
    (hτ : τ = 2 * ((L : ℝ) + 1)) (hQd : Qd = Real.exp (3 * ((L : ℝ) + 1)))
    (hLr : 8 * Real.sqrt CA / δ + 1 ≤ (L : ℝ) - 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 32) (hΛ0 : 0 ≤ Λ)
    (hΛl : 2 * Real.sqrt (Qd * Co) * Λ ≤ δ / 8) (hCA : 0 < CA) (hCo : 0 < Co) (hmlo : 0 < mlo)
    (hG : G.Comparable κm κp (ellAt m (T.s k))) (hz : T.Admissible k z) (hzg : T.endVal k z = g)
    (hAg : T.action k z ≤ (T.pre k).sqNorm g) (hLk : L ≤ T.epoch k) :
    Real.sqrt ((T.pre k).sqNorm g) ≤ (1 + δ) * Real.sqrt (T.action k z) +
      Real.sqrt (18 / mlo + 2 * Co) * Real.sqrt (G.bnormSq (T.pre k).c g) := by
  classical
  have hM := hB.1
  have hmass := hB.2.1
  have hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a ∧ 0 < (T.pre j).c a :=
    fun j hj a => ⟨(hM j hj).1.1 a, (hM j hj).2.1 a⟩
  have hmono := compact_mono T hs
  have hQCo : 0 ≤ Qd * Co := by rw [hQd]; positivity
  have hQd0 : 0 ≤ Qd := by rw [hQd]; positivity
  have hL2 : 2 ≤ L := by
    have : 0 ≤ 8 * Real.sqrt CA / δ := by positivity
    exact_mod_cast (by linarith : (2 : ℝ) ≤ L)
  have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  set B := G.bnormSq (T.pre k).c g with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun I _ => sq_nonneg _
  set A := T.action k z with hAdef
  have hE0 := compact_energy_nonneg _ (hM 0 (Nat.zero_le _)).1 (z 0 (T.s 0))
  have hA2 : 0 ≤ ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
      (T.dat j).sqNorm (deriv (z j) u) := Finset.sum_nonneg fun j hj =>
    intervalIntegral.integral_nonneg (hs j (Finset.mem_range.1 hj)).le fun u _ =>
      compact_sqNorm_nonneg _ (hM j (Finset.mem_range.1 hj).le).1.1 _
  have hEA : (T.dat 0).energy (z 0 (T.s 0)) ≤ A := by
    simp only [hAdef, Track.action]; linarith
  have hA0 : 0 ≤ A := hE0.trans hEA
  have hsA := Real.sqrt_nonneg A
  have hsB := Real.sqrt_nonneg B
  obtain ⟨ep, hep⟩ : ∃ ep, ep + L = T.epoch k := ⟨T.epoch k - L, by omega⟩
  have hex : ∃ j, ep ≤ T.epoch j := ⟨k, by omega⟩
  obtain ⟨p, hp1, hpmin, hpk⟩ : ∃ p, ep ≤ T.epoch p ∧ (∀ j < p, ¬ ep ≤ T.epoch j) ∧ p ≤ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj,
      Nat.find_min' hex (by omega)⟩
  have hpe : T.epoch p = ep := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; rw [compact_epoch_zero] at hp1 ⊢; omega
    · have h1 := hpmin (p - 1) (by omega)
      have h2 := compact_epoch_succ T hs hmesh (show p - 1 < k by omega)
      rw [Nat.sub_add_cancel h0] at h2
      omega
  have hpk' : p < k := by
    rcases hpk.eq_or_lt with h | h
    · rw [h] at hpe; omega
    · exact h
  have hps : p ∈ T.pieceStarts k := by
    simp only [Track.pieceStarts, Finset.mem_filter, Finset.mem_range]
    refine ⟨hpk', ?_⟩
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · exact Or.inl h0
    · refine Or.inr (Or.inl ?_)
      have h1 := hpmin (p - 1) (by omega)
      omega
  obtain ⟨hsp1, hsp2⟩ := compact_epoch_spec T p (hmono 0 p (Nat.zero_le _) hpk)
  obtain ⟨hsk1, hsk2⟩ := compact_epoch_spec T k (hmono 0 k (Nat.zero_le _) le_rfl)
  rw [hpe] at hsp1 hsp2
  have hepk : (T.epoch k : ℝ) = ep + L := by rw [← hep]; push_cast; ring
  rw [hepk] at hsk1 hsk2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hgap1 : (L : ℝ) - 1 ≤ T.s k - T.s p := by
    have := mul_le_mul_of_nonneg_left hlog.1 (by linarith : (0 : ℝ) ≤ 2 * (L - 1))
    linarith
  have hgap2 : T.s k - T.s p ≤ τ := by
    have := mul_le_mul_of_nonneg_left hlog.2 (by linarith : (0 : ℝ) ≤ 2 * (L + 1))
    rw [hτ]; linarith
  obtain ⟨hup, hlow⟩ := hnorms p hpk' hgap2
  set U := T.epochField n ep (z 0 (T.s 0)) with hU
  have hH : (T.dat p).sqNorm (z p (T.s p) - U) ≤ CA * A := by
    have h1 := compact_piece_start T z hz hs hpk' (n := n) (fun a => (hpos p hpk a).1)
    rw [hpe] at h1
    refine h1.trans (le_trans ?_ hpc)
    refine le_trans ?_ (Finset.single_le_sum (fun i hi => ?_) hps)
    · have : 0 ≤ T.pieceQsq k p z := Finset.sum_nonneg fun j hj => by
        have hjk : j < k := by
          simp only [Track.pieceSteps, Finset.mem_filter, Finset.mem_range] at hj; exact hj.1
        exact intervalIntegral.integral_nonneg (hs j hjk).le fun u _ =>
          Finset.sum_nonneg fun a _ => mul_nonneg ((hpos p hpk a).1).le (sq_nonneg _)
      linarith
    · have hik : i < k := by
        simp only [Track.pieceStarts, Finset.mem_filter, Finset.mem_range] at hi; exact hi.1
      refine add_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg ((hpos i hik.le a).1).le (sq_nonneg _)) (Finset.sum_nonneg fun j hj => ?_)
      have hjk : j < k := by
        simp only [Track.pieceSteps, Finset.mem_filter, Finset.mem_range] at hj; exact hj.1
      exact intervalIntegral.integral_nonneg (hs j hjk).le fun u _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg ((hpos i hik.le a).1).le (sq_nonneg _)
  have hsrc : ∀ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ k - 1),
      (T.dat (j - 1)).sqNorm ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U) ≤
        Qd * Co * A * lam j ^ 2 := by
    intro j hj
    obtain ⟨hjr, h1, h2⟩ := Finset.mem_filter.1 hj
    have hdr : ∀ a, (T.dat (j - 1)).c a ≤ Qd * (T.pre j).c a := fun a => by
      have h := (compact_drift T (show j - 1 < j by omega) (show j ≤ k by omega) hM hmd
        (fun i _ hi => by omega) a).2
      rw [hQd]
      refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ((hpos j (by omega)
        a).2).le)
      have h4 := hmesh (j - 1) (by omega)
      have h5 := hs (j - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h4 h5
      have h6 : η * (T.s j - T.s (j - 1)) ≤ 1 / 4 * 1 :=
        mul_le_mul hη14 h4 (by linarith) (by norm_num)
      nlinarith
    have hosc := hOsc j ep (by omega)
      (hp1.trans (compact_epoch_mono T (hmono p j (by omega) (by omega))))
      (by have := compact_epoch_mono T (hmono j k (by omega) le_rfl); omega)
      (T.grid j) (hR.1 j hjr (by omega) (by omega)).1
    have hjs := (compact_jumps T lam hmlo hB hR hjr (by omega) (by omega)).2.2 U
    refine (compact_sq_mono _ _ _ hdr _).trans ?_
    have h3 : (T.pre j).sqNorm ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U) ≤
        lam j ^ 2 * (Co * A) := hjs.trans (mul_le_mul_of_nonneg_left (hosc.trans
          (mul_le_mul_of_nonneg_left hEA hCo.le)) (sq_nonneg _))
    calc _ ≤ Qd * (lam j ^ 2 * (Co * A)) := mul_le_mul_of_nonneg_left h3 hQd0
      _ = _ := by ring
  have hRf : ∀ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ k - 1), 0 ≤ lam j := fun j hj =>
    hlam0 j (Finset.mem_filter.1 hj).1 (by have := (Finset.mem_filter.1 hj).2; omega)
      (by have := (Finset.mem_filter.1 hj).2; omega)
  have hRΛ : ∑ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ k - 1), lam j ≤ Λ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      fun i hi _ => ?_) hR.2.2
    · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨h0, by omega, by omega⟩
    · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
      exact hlam0 i h0 h1 h2
  have hlong := compact_long T lam hs hpos z hz hpk' hE0 hup hlow U hH hsrc hRf hRΛ hgap1
    hCA.le hQCo
  rw [hzg] at hlong
  set D := Real.exp (σ / 2) * Real.exp (-((L : ℝ) - 1) / 2) * Real.sqrt CA + Real.exp σ +
    Real.exp σ * Real.sqrt (Qd * Co) * Λ with hD
  have hD1 : D ≤ 1 + δ := by
    have h1 : Real.exp (-((L : ℝ) - 1) / 2) * Real.sqrt CA ≤ δ / 4 := by
      have hx : 0 < ((L : ℝ) - 1) / 2 := by
        have : 0 ≤ 8 * Real.sqrt CA / δ := by positivity
        linarith
      have h2 : Real.exp (-((L : ℝ) - 1) / 2) ≤ 1 / (((L : ℝ) - 1) / 2) := by
        rw [le_div_iff₀ hx, show -((L : ℝ) - 1) / 2 = -(((L : ℝ) - 1) / 2) by ring,
          Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
        linarith [Real.add_one_le_exp (((L : ℝ) - 1) / 2)]
      have h3 : 1 / (((L : ℝ) - 1) / 2) * Real.sqrt CA ≤ δ / 4 := by
        rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have : 8 * Real.sqrt CA ≤ δ * ((L : ℝ) - 1) := by
          have h4 : 8 * Real.sqrt CA / δ ≤ (L : ℝ) - 1 := by linarith
          rw [div_le_iff₀ hδ0] at h4; linarith
        linarith
      exact (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans h3
    have h5 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (σ / 2)).le
    have h6 : Real.exp σ * Real.sqrt (Qd * Co) * Λ ≤ δ / 8 := by
      have : Real.exp σ * (Real.sqrt (Qd * Co) * Λ) ≤ 2 * (Real.sqrt (Qd * Co) * Λ) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hΛ0)
      rw [← mul_assoc] at this; linarith
    have h7 : Real.exp (σ / 2) * (δ / 4) ≤ 2 * (δ / 4) :=
      mul_le_mul_of_nonneg_right hexp2 (by linarith)
    have h8 : Real.exp (σ / 2) * Real.exp (-((L : ℝ) - 1) / 2) * Real.sqrt CA =
      Real.exp (σ / 2) * (Real.exp (-((L : ℝ) - 1) / 2) * Real.sqrt CA) := mul_assoc _ _ _
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := by
    have := mul_nonneg (mul_nonneg (Real.exp_pos σ).le (Real.sqrt_nonneg (Qd * Co))) hΛ0
    have := mul_nonneg (mul_nonneg (Real.exp_pos (σ / 2)).le
      (Real.exp_pos (-((L : ℝ) - 1) / 2)).le) (Real.sqrt_nonneg CA)
    have := Real.exp_pos σ
    rw [hD]; linarith
  have hosck := hOsc k ep le_rfl (by omega) (by omega) G hG
  have hpair := compact_pair (T.pre k) (fun a => (hpos k le_rfl a).2) G hmlo
    (fun I => (hmass k le_rfl G hG I).2.2.1) g U hD0 hAg hCo.le hlong
    (hosck.trans (mul_le_mul_of_nonneg_left hEA hCo.le))
  refine hpair.trans (add_le_add (mul_le_mul_of_nonneg_right hD1 hsA)
    (mul_le_mul_of_nonneg_right ?_ hsB))
  have h8 : Real.sqrt (2 * (1 + D) ^ 2 / mlo + 2 * Co) ≤ Real.sqrt (18 / mlo + 2 * Co) := by
    refine Real.sqrt_le_sqrt ?_
    have : (1 + D) ^ 2 ≤ 9 := by
      have : 1 + D ≤ 3 := by linarith
      rw [sq]; have := mul_le_mul this this (by linarith) (by norm_num); linarith
    have : 2 * (1 + D) ^ 2 / mlo ≤ 18 / mlo := by
      rw [div_le_div_iff_of_pos_right hmlo]; linarith
    linarith
  linarith


set_option maxHeartbeats 1000000 in
-- The proof elaborates many `linarith` and `nlinarith` steps in one declaration.
/-- §6.2.9 [sc-B3-5], the case of epoch below `L`: by (A16-16-618) of §6.2.8 [sc-A16-5] at
node `0` and the chain (6.19), `‖g‖_t ≤ (1 + δ)√A_t(z) + C B_t(g)` for an
admissible `z` ending at `g`. -/
theorem lowMode_case_short (T : Track l) (lam : ℕ → ℝ) (G : CellGrid l) (g : Site l → ℝ)
    (z : ℕ → ℝ → Site l → ℝ) {k L R₀ Kov : ℕ}
    {m η Λ σ σ₀ δ ε Kε S KJ Kb Qc C₁ CJ E Qd τ d₀ κm κp mlo mhi bin Bin J0 J60 : ℝ}
    (hk : 0 < k) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) (hmd : T.MassDrift η k)
    (hη14 : η ≤ 1 / 4) (hR : T.Returns m κm κp d₀ Λ lam k)
    (hlam0 : ∀ q ∈ T.ret, 0 < q → q ≤ k → 0 ≤ lam q)
    (hlamΛ : ∀ q ∈ T.ret, 0 < q → q ≤ k → lam q ≤ Λ)
    (hJ1 : ∀ q ∈ T.ret, 0 < q → q < k → ∀ x, (T.pre q).sqNorm
      ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) ≤ (1 + CJ * lam q) * (T.dat q).sqNorm x)
    (hnorms : lowMode_norms T k σ τ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ σ₀)
    (hexp : Real.exp σ ≤ 1 + δ / 8) (hexp2 : Real.exp (σ / 2) ≤ 2)
    (hlog : 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1) (hκm : 0 < κm) (hκ14 : κm ≤ 1 / 4)
    (hκp : 4 ≤ κp) (hmlo : 0 < mlo) (hmhi : 0 < mhi) (hd₀ : 0 < d₀) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 32) (hτ : τ = 2 * ((L : ℝ) + 1)) (hE : E = Real.exp ((L : ℝ) + 1))
    (hQd : Qd = Real.exp (3 * ((L : ℝ) + 1))) (hε : ε = δ / 16) (hε0 : 0 < ε)
    (hKε : Kε = 1 + (Real.exp ((σ₀ + τ) / 2) + 1 / (2 * ε)) / (2 * ε))
    (hS0 : S = 16 * (κp * E + 1) ^ 4 / κm ^ 2) (hKJ : KJ = 16 * |J0| + 8 * |J60|)
    (hSKJ : 0 ≤ S * KJ) (hKov : Kov = (⌊κp / (κm / E)⌋₊ + 2) ^ 2)
    (hKb : Kb = Real.sqrt Kov * Real.sqrt (2 + 2 * mhi / mlo)) (hKb0 : 0 ≤ Kb)
    (hR₀ : R₀ = ⌈τ / d₀⌉₊ + 1) (hQc : Qc = Qd ^ (2 * (R₀ + 1))) (hQc0 : 0 ≤ Qc)
    (hC₁ : C₁ = 2 * Kε * Real.sqrt (S * KJ) * Qc) (hC₁0 : 0 ≤ C₁)
    (hΛJ : CJ * Λ ≤ 1 / 2) (hCJ0 : 1 ≤ CJ) (hΛs : C₁ * Kb * Λ ≤ δ / 8)
    (hG : G.Comparable κm κp (ellAt m (T.s k))) (hz : T.Admissible k z) (hzg : T.endVal k z = g)
    (hLk : T.epoch k < L) :
    Real.sqrt ((T.pre k).sqNorm g) ≤ (1 + δ) * Real.sqrt (T.action k z) +
      2 * C₁ * Real.sqrt (G.bnormSq (T.pre k).c g) := by
  classical
  have hM := hB.1
  have hmass := hB.2.1
  have hℓ0 : 2 ≤ ellAt m (T.s 0) := hB.2.2.1
  have hℓk : ellAt m (T.s k) ≤ l := hB.2.2.2.1
  have hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a ∧ 0 < (T.pre j).c a :=
    fun j hj a => ⟨(hM j hj).1.1 a, (hM j hj).2.1 a⟩
  have hmono := compact_mono T hs
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hQd1 : 3 / 2 ≤ Qd := by
    have := Real.add_one_le_exp (3 * ((L : ℝ) + 1)); have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    rw [hQd]; linarith
  have hmm : 0 ≤ 2 + 2 * mhi / mlo := by positivity
  have hm0 : 0 < m := by
    by_contra h
    have : ellAt m (T.s 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.exp_pos _).le
    linarith
  have hell : ∀ i j, ellAt m (T.s j) = ellAt m (T.s i) * Real.exp ((T.s j - T.s i) / 2) := by
    intro i j; unfold ellAt
    rw [mul_assoc, ← Real.exp_add, show T.s i / 2 + (T.s j - T.s i) / 2 = T.s j / 2 by ring]
  have hℓ0k : ellAt m (T.s 0) ≤ ellAt m (T.s k) := by
    have h1 := hmono 0 k (Nat.zero_le _) le_rfl
    rw [hell 0 k]
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  set B := G.bnormSq (T.pre k).c g with hBdef
  set A := T.action k z with hAdef
  have hsA := Real.sqrt_nonneg A
  have hsB := Real.sqrt_nonneg B
  have hsk := compact_epoch_spec T k (hmono 0 k (Nat.zero_le _) le_rfl)
  have hΔ : T.s k - T.s 0 ≤ τ := by
    have : (T.epoch k : ℝ) + 1 ≤ L := by exact_mod_cast hLk
    have := mul_le_mul_of_nonneg_left hlog.2
      (by positivity : (0 : ℝ) ≤ 2 * ((T.epoch k : ℝ) + 1))
    rw [hτ]; linarith
  have hΔ0 : 0 ≤ T.s k - T.s 0 := by linarith [hmono 0 k (Nat.zero_le _) le_rfl]
  obtain ⟨hup, hlow⟩ := hnorms 0 hk hΔ
  have hsh := compact_short T hs hM z hz hk hσ0 hε0
    (fun j _ hj x => hup j (Nat.zero_le _) hj x) hlow
  rw [hzg] at hsh
  set h := compact_pull T 0 (k - 1) g with hh
  set Pn := Real.sqrt (∑ a, (T.dat 0).c a * (∑ b, (T.dat 0).P a b * h b) ^ 2) with hPn
  -- (A16-16-618) on the current grid
  set ℓ0 := ellAt m (T.s 0)
  set ℓk := ellAt m (T.s k)
  have hℓkE : ℓk ≤ E * ℓ0 := by
    rw [show ℓk = ℓ0 * Real.exp ((T.s k - T.s 0) / 2) from hell 0 k, mul_comm E, hE]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    rw [hτ] at hΔ; linarith
  have hKJb : ∀ b, ∑ a, (T.dat 0).c a * (T.dat 0).D a b ^ 2 *
      (1 + (torusDist a b : ℝ) / ℓ0) ^ 4 ≤ KJ := by
    rw [hKJ]
    exact lowMode_Jbound _ (hM 0 (Nat.zero_le _)).1 (by linarith) hB.2.2.2.2.2.1
      hB.2.2.2.2.2.2
  have hP := compact_P_bnorm (T.dat 0) (hM 0 (Nat.zero_le _)).1 G (K := KJ)
    (M := (κp * E + 1) * ℓ0) (N := (κm * ℓ0) ^ 2) hG hℓ0
    (by nlinarith) (pow_pos (mul_pos hκm (by linarith)) 2)
    (fun I => le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hℓ0k hκm.le)
      2) (compact_cell_card G hG hκm.le (by linarith) (by linarith) hℓk I)) hKJb h
  have hS' : 16 * ((κp * E + 1) * ℓ0) ^ 4 / (ℓ0 ^ 2 * (κm * ℓ0) ^ 2) = S := by
    have : ℓ0 ≠ 0 := by linarith
    rw [hS0]; field_simp
  rw [hS'] at hP
  have hPn' : Pn ≤ Real.sqrt (S * KJ) * Real.sqrt (G.bnormSq (T.dat 0).c h) := by
    rw [← Real.sqrt_mul hSKJ]; exact Real.sqrt_le_sqrt hP
  -- (6.19): the chain of `B` along the pull-back
  have hcard : ((T.ret.filter fun i => 0 < i ∧ i ≤ k - 1).card : ℝ) ≤ 1 + τ / d₀ := by
    refine (compact_card_le T.s hd₀ _ (fun i hi i' hi' h => hR.2.1 i (Finset.mem_filter.1
      hi).1 i' (Finset.mem_filter.1 hi').1 h) (T.s 0) (T.s k) (fun i hi => ?_)
      (by linarith)).trans ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      exact ⟨hmono 0 i (Nat.zero_le _) (by omega), hmono i k (by omega) le_rfl⟩
    · have := div_le_div_of_nonneg_right hΔ hd₀.le; linarith
  have hcardN : (T.ret.filter fun i => 0 < i ∧ i ≤ k - 1).card ≤ R₀ := by
    have := Nat.le_ceil (τ / d₀)
    have h2 : ((T.ret.filter fun i => 0 < i ∧ i ≤ k - 1).card : ℝ) ≤ (R₀ : ℝ) := by
      rw [hR₀]; push_cast; linarith
    exact_mod_cast h2
  have hchain := compact_bchain T G lam (Q := Qd) (Kb := Kb) (by linarith) hKb0
    (fun q hq h0 h1 => hlam0 q hq h0 h1.le) hpos
    (fun v w hvw hwk hr a => by
      have h := (compact_drift T hvw hwk hM hmd (fun i hi hi' => hr i hi hi'.1 hi'.2) a).2
      rw [hQd]
      refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
        ((hpos w hwk a).2).le)
      have h1 := hmono 0 v (Nat.zero_le _) (by omega)
      have h2 := hmono w k hwk le_rfl
      have h3 := hmono v w hvw.le hwk
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have h6 : η * (T.s w - T.s v) ≤ 1 / 4 * τ :=
        mul_le_mul hη14 (by linarith) (by linarith) (by norm_num)
      rw [hτ] at hΔ h6
      nlinarith)
    (fun q hq h0 h1 x => by
      obtain ⟨hGq, hamp, -⟩ := hR.1 q hq h0 h1.le
      have hmq := hmass q h1.le (T.grid q) hGq
      have hℓq : ellAt m (T.s q) ≤ ℓk := by
        have := hmono q k h1.le le_rfl
        rw [show ℓk = ellAt m (T.s q) * Real.exp ((T.s k - T.s q) / 2) from hell q k]
        exact le_mul_of_one_le_right (by unfold ellAt; positivity)
          (Real.one_le_exp (by linarith))
      have hℓq' : ℓk ≤ E * ellAt m (T.s q) := by
        rw [show ℓk = ellAt m (T.s q) * Real.exp ((T.s k - T.s q) / 2) from hell q k,
          mul_comm E, hE]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (by unfold ellAt; positivity)
        have := hmono 0 q (Nat.zero_le _) h1.le
        rw [hτ] at hΔ; linarith
      have hcnt : ∀ I', (Finset.univ.filter fun J => ∃ a, G.cell a = I' ∧
          (T.grid q).cell a = J).card ≤ Kov := fun I' => hKov ▸
        compact_meet_card (T.grid q) G (div_pos hκm (by linarith)) (by linarith)
          (compact_comparable_scale (T.grid q) (by linarith) hκm.le (by linarith) hℓq hℓq' hGq)
          (compact_comparable_scale G (by linarith) hκm.le (by linarith) le_rfl
            (le_mul_of_one_le_left (by linarith) hE1) hG) I'
      have hjb := compact_jump_bnorm (T.grid q) G (T.pre q).c (T.dat q).c
        (fun a => (hpos q h1.le a).2) (fun a => (hpos q h1.le a).1) hmlo
        (fun I => ⟨(hmq I).1, (hmq I).2.2.2⟩) hmhi.le (K := Kov)
        (fun I' => (compact_amp_cover (T.grid q) G _ (fun a => sq_nonneg _)
          (hlam0 q hq h0 h1.le) hamp I').trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hcnt I') (sq_nonneg _))) (Nat.cast_nonneg _)
        (hlam0 q hq h0 h1.le) x
      refine hjb.trans (le_of_eq ?_)
      rw [Real.sqrt_mul hmm, hKb, SpatialData.sqNorm]
      ring)
    (fun q hq h0 h1 x => by
      refine (hJ1 q hq h0 h1 x).trans (mul_le_mul_of_nonneg_right ?_
        (compact_sqNorm_nonneg _ (hM q h1.le).1.1 x))
      have := (mul_le_mul_of_nonneg_left (hlamΛ q hq h0 h1.le) (by linarith)).trans hΛJ
      linarith)
    k hk le_rfl g
  have hQcb : Qd ^ (2 * ((T.ret.filter fun i => 0 < i ∧ i ≤ k - 1).card + 1)) ≤ Qc := by
    rw [hQc]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hsumΛ : ∑ i ∈ T.ret.filter (fun i => 0 < i ∧ i ≤ k - 1), lam i ≤ Λ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      fun i hi _ => ?_) hR.2.2
    · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨h0, h1, by omega⟩
    · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
      exact hlam0 i h0 h1 h2
  set Ng := Real.sqrt ((T.pre k).sqNorm g)
  have hNg := Real.sqrt_nonneg ((T.pre k).sqNorm g)
  have hBh : Real.sqrt (G.bnormSq (T.dat 0).c h) ≤ Qc * (Real.sqrt B + Kb * Λ * Ng) := by
    refine hchain.trans (mul_le_mul hQcb (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumΛ hKb0) hNg)) (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hKb0 (Finset.sum_nonneg fun i hi => hlam0 i
          (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2.1 (by
            have := (Finset.mem_filter.1 hi).2.2; omega))) hNg)) hQc0)
  have hK' : (1 + (Real.exp ((σ + (T.s k - T.s 0)) / 2) + 1 / (2 * ε)) / (2 * ε)) ≤ Kε := by
    rw [hKε]
    have : Real.exp ((σ + (T.s k - T.s 0)) / 2) ≤ Real.exp ((σ₀ + τ) / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : 0 < 2 * ε := by linarith
    gcongr
  -- assemble
  have t1 : Real.exp (σ / 2) * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hexp2 hε0.le
  have hK'0 : 0 ≤ (1 + (Real.exp ((σ + (T.s k - T.s 0)) / 2) + 1 / (2 * ε)) / (2 * ε)) := by
    have := Real.exp_pos ((σ + (T.s k - T.s 0)) / 2)
    have : 0 < 1 / (2 * ε) := by positivity
    have : 0 ≤ (Real.exp ((σ + (T.s k - T.s 0)) / 2) + 1 / (2 * ε)) / (2 * ε) := by positivity
    linarith
  have t2 : Real.exp (σ / 2) * (1 + (Real.exp ((σ + (T.s k - T.s 0)) / 2) + 1 / (2 * ε)) /
      (2 * ε)) * Pn ≤ C₁ * (Real.sqrt B + Kb * Λ * Ng) := by
    have hPn0 : 0 ≤ Pn := Real.sqrt_nonneg _
    have hP2 := hPn'.trans (mul_le_mul_of_nonneg_left hBh (Real.sqrt_nonneg _))
    calc _ ≤ 2 * Kε * Pn := mul_le_mul (mul_le_mul hexp2 hK' hK'0 (by norm_num)) le_rfl hPn0
          (by linarith)
      _ ≤ 2 * Kε * (Real.sqrt (S * KJ) * (Qc * (Real.sqrt B + Kb * Λ * Ng))) :=
          mul_le_mul_of_nonneg_left hP2 (by linarith)
      _ = _ := by rw [hC₁]; ring
  have t3 : (Real.exp σ + Real.exp (σ / 2) * ε) * Real.sqrt A ≤ (1 + δ / 4) * Real.sqrt A := by
    refine mul_le_mul_of_nonneg_right ?_ hsA
    have : 2 * ε = δ / 8 := by rw [hε]; ring
    linarith
  have t4 : C₁ * (Kb * Λ * Ng) ≤ δ / 8 * Ng := by
    have := mul_le_mul_of_nonneg_right hΛs hNg
    have e : C₁ * (Kb * Λ * Ng) = C₁ * Kb * Λ * Ng := by ring
    linarith
  have key : Ng ≤ (1 + δ / 4) * Real.sqrt A + C₁ * Real.sqrt B + δ / 8 * Ng := by linarith
  set Y := (1 + δ / 4) * Real.sqrt A + C₁ * Real.sqrt B with hY
  have hY0 : 0 ≤ Y := by have := mul_nonneg hC₁0 hsB; rw [hY]; nlinarith
  have hY2 : Ng ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_right hδ1 hNg; linarith
  have h1 := mul_le_mul_of_nonneg_left hY2 (by linarith : (0 : ℝ) ≤ δ / 8)
  have h2 : δ * (δ * Real.sqrt A) ≤ 1 * (δ * Real.sqrt A) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ0.le hsA)
  have h3 : δ * (C₁ * Real.sqrt B) ≤ 1 * (C₁ * Real.sqrt B) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC₁0 hsB)
  rw [hY] at h1
  nlinarith

end LowModeMain

set_option maxHeartbeats 1000000 in
-- The proof elaborates many `linarith` and `nlinarith` steps in one declaration.
/-- (6.6) = (6.20): for `ξ > 0`,
`⟨g, P_t g⟩_{c_t} ≤ ξ‖g‖²_t + C_ξ B_t(g)²` once `e, η, Λ` are below thresholds depending on
the basic data, `d₀` and `ξ`, with steps of length at most one. -/
theorem spatial_lowMode (κm κp mlo mhi bin Bin J0 J60 d₀ ξ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) (hξ : 0 < ξ) :
    ∃ Cξ e₀ η₀ Λ₀ : ℝ, 0 < Cξ ∧ 0 < e₀ ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η₀ → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s k)) → ∀ g : Site l → ℝ,
        ∑ a, (T.pre k).c a * g a * ∑ b, (T.pre k).P a b * g b ≤
          ξ * (T.pre k).sqNorm g + Cξ * G.bnormSq (T.pre k).c g := by
  classical
  obtain ⟨CA, ηA, ΛA, hCA, hηA, hΛA, hAB⟩ :=
    spatial_actionBound κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨hκm, hκ14, hκp⟩ := hκ
  have hmlo := hm.1
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  obtain ⟨ξ', hξ'd⟩ : ∃ ξ', ξ' = min ξ 1 := ⟨_, rfl⟩
  have hξ' : 0 < ξ' := hξ'd ▸ lt_min hξ one_pos
  have hξ1 : ξ' ≤ 1 := hξ'd ▸ min_le_right _ _
  have hξξ : ξ' ≤ ξ := hξ'd ▸ min_le_left _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ξ' / 32 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 32 := by rw [hδ]; linarith
  obtain ⟨CJ, hCJ⟩ : ∃ CJ, CJ = 1 + (1 + 2 * Real.sqrt mhi) / mlo := ⟨_, rfl⟩
  have hCJ0 : 1 ≤ CJ := by
    have : 0 ≤ (1 + 2 * Real.sqrt mhi) / mlo := by positivity
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈8 * Real.sqrt CA / δ⌉₊ + 2 := ⟨_, rfl⟩
  have hLr : 8 * Real.sqrt CA / δ + 1 ≤ (L : ℝ) - 1 := by
    have := Nat.le_ceil (8 * Real.sqrt CA / δ)
    rw [hL]; push_cast; linarith
  obtain ⟨Co, hCo, hOsc⟩ := spatial_epochOsc κm κp mlo mhi bin ⟨hκm, hκ14, hκp⟩ hm hb.1 L
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((L : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨Qd, hQd⟩ : ∃ Qd, Qd = Real.exp (3 * ((L : ℝ) + 1)) := ⟨_, rfl⟩
  have hQd1 : 3 / 2 ≤ Qd := by
    have := Real.add_one_le_exp (3 * ((L : ℝ) + 1)); have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    rw [hQd]; linarith
  have hQCo : 0 ≤ Qd * Co := by positivity
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 * ((L : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨aL, haL⟩ : ∃ aL, aL = 2 * (1 + τ / d₀) + 1 + τ := ⟨_, rfl⟩
  have haL0 : 0 < aL := by rw [haL, hτ]; positivity
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = δ / 16 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ / 16 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hσ₀0 : 0 < σ₀ := by rw [hσ₀]; positivity
  obtain ⟨Kε, hKε⟩ : ∃ Kε, Kε = 1 + (Real.exp ((σ₀ + τ) / 2) + 1 / (2 * ε)) / (2 * ε) :=
    ⟨_, rfl⟩
  have hKε0 : 0 ≤ Kε := by rw [hKε]; positivity
  obtain ⟨S, hS0⟩ : ∃ S, S = 16 * (κp * E + 1) ^ 4 / κm ^ 2 := ⟨_, rfl⟩
  obtain ⟨KJ, hKJ⟩ : ∃ KJ, KJ = 16 * |J0| + 8 * |J60| := ⟨_, rfl⟩
  have hSKJ : 0 ≤ S * KJ := by rw [hS0, hKJ, hE]; positivity
  obtain ⟨Kov, hKov⟩ : ∃ Kov : ℕ, Kov = (⌊κp / (κm / E)⌋₊ + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb, Kb = Real.sqrt Kov * Real.sqrt (2 + 2 * mhi / mlo) := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌈τ / d₀⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc, Qc = Qd ^ (2 * (R₀ + 1)) := ⟨_, rfl⟩
  have hQc0 : 0 ≤ Qc := by rw [hQc]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 2 * Kε * Real.sqrt (S * KJ) * Qc := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ, Cβ = Real.sqrt (18 / mlo + 2 * Co) + 2 * C₁ := ⟨_, rfl⟩
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; positivity
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = min (min ηA (1 / 4)) (σ₀ / (2 * aL)) := ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, Λ₀ = min (min ΛA (1 / (2 * CJ))) (min (σ₀ / (4 * CJ))
      (min (δ / (8 * (2 * Real.sqrt (Qd * Co) + 1))) (δ / (8 * (C₁ * Kb + 1))))) := ⟨_, rfl⟩
  refine ⟨(1 + 1 / δ) * (Cβ ^ 2 + 1), ξ' / 4, η₀, Λ₀, by positivity, by positivity,
    by rw [hη₀]; exact lt_min (lt_min hηA (by norm_num)) (by positivity),
    by rw [hΛ₀]; exact lt_min (lt_min hΛA (by positivity)) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))), ?_⟩
  intro l _ T m η Λ e lam k hT hk hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he hcmp G hG g
  rw [hη₀] at hη
  rw [hΛ₀] at hΛ
  -- the thresholds
  have hηA' : η ≤ ηA := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη14 : η ≤ 1 / 4 := hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηa : η * aL ≤ σ₀ / 2 := by
    have := hη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hΛA' : Λ ≤ ΛA := hΛ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΛJ : CJ * Λ ≤ 1 / 2 := by
    have := hΛ.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hΛσ : 2 * CJ * Λ ≤ σ₀ / 2 := by
    have := hΛ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hΛl : 2 * Real.sqrt (Qd * Co) * Λ ≤ δ / 8 := by
    have := hΛ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h0 := Real.sqrt_nonneg (Qd * Co)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hΛs : C₁ * Kb * Λ ≤ δ / 8 := by
    have := hΛ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h0 := mul_nonneg hC₁0 hKb0
    rw [le_div_iff₀ (by linarith)] at this; nlinarith
  -- the data
  have hM := hB.1
  have hℓ0 : 2 ≤ ellAt m (T.s 0) := hB.2.2.1
  have hℓk : ellAt m (T.s k) ≤ l := hB.2.2.2.1
  have hmono := compact_mono T hs
  have hℓ0k : ellAt m (T.s 0) ≤ ellAt m (T.s k) := by
    have h1 := hmono 0 k (Nat.zero_le _) le_rfl
    unfold ellAt
    have hm0 : 0 < m := by
      by_contra h
      have : ellAt m (T.s 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.exp_pos _).le
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm0.le
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := interp_scale_unique l (ellAt m (T.s 0)) (by linarith)
    (by linarith)
  have hlam0 : ∀ q ∈ T.ret, 0 < q → q ≤ k → 0 ≤ lam q := fun q hq h0 h1 =>
    (compact_jumps T lam hmlo hB hR hq h0 h1).1
  have hlamΛ : ∀ q ∈ T.ret, 0 < q → q ≤ k → lam q ≤ Λ := fun q hq h0 h1 =>
    (Finset.single_le_sum (fun i hi => hlam0 i (Finset.mem_filter.1 hi).1
      (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2)
      (Finset.mem_filter.2 ⟨hq, h0, h1⟩)).trans hR.2.2
  have hJ1 : ∀ q ∈ T.ret, 0 < q → q < k → ∀ x, (T.pre q).sqNorm
      ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) ≤ (1 + CJ * lam q) * (T.dat q).sqNorm x :=
    fun q hq h0 h1 x => by
      have := (compact_jumps T lam hmlo hB hR hq h0 h1.le).2.1 x
      rw [← hCJ] at this
      linarith [(abs_le.1 this).2]
  have hJ2 : ∀ q ∈ T.ret, 0 < q → q < k → ∀ x, (T.dat q).sqNorm x ≤
      (1 + 2 * CJ * lam q) * (T.pre q).sqNorm ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) :=
    fun q hq h0 h1 x => by
      have h := (abs_le.1 ((compact_jumps T lam hmlo hB hR hq h0 h1.le).2.1 x)).1
      rw [← hCJ] at h
      have ht : CJ * lam q ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hlamΛ q hq h0 h1.le)
        (by linarith)).trans hΛJ
      have hl := hlam0 q hq h0 h1.le
      have hn := compact_sqNorm_nonneg _ (hM q h1.le).1.1 x
      have hCl : 0 ≤ CJ * lam q := mul_nonneg (by linarith) hl
      nlinarith [mul_nonneg hCl hn, mul_nonneg (mul_nonneg hCl hCl) hn]
  -- the uniform norm comparisons from a base node
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η * aL + 2 * CJ * Λ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    have := mul_nonneg hη0 haL0.le; have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * CJ) hΛ0
    linarith
  have hσ1 : σ ≤ σ₀ := by rw [hσ]; linarith
  have hnorms : lowMode_norms T k σ τ := by
    intro p hpk hτp
    obtain ⟨h1, h2⟩ := compact_norms T lam hT hs hM hmd hη0 hd₀ hR.2.1 hlam0 hR.2.2
      (by linarith) hJ1 hJ2 hpk hτp
    have e : η * (2 * (1 + τ / d₀) + 1) + η * τ + 2 * CJ * Λ = σ := by rw [hσ, haL]; ring
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  have hexp : Real.exp σ ≤ 1 + δ / 8 := by
    have := Real.abs_exp_sub_one_le (x := σ) (by rw [abs_of_nonneg hσ0]; linarith)
    rw [abs_of_nonneg (by linarith [Real.one_le_exp hσ0]), abs_of_nonneg hσ0] at this
    have : 2 * σ ≤ δ / 8 := by rw [hσ₀] at hσ1; linarith
    linarith
  have hexp2 : Real.exp (σ / 2) ≤ 2 := by
    have := Real.exp_le_exp.2 (show σ / 2 ≤ σ by linarith); linarith
  have hlog : 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  -- the per-path bound
  set B := G.bnormSq (T.pre k).c g with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun I _ => sq_nonneg _
  have hpath : ∀ z, T.Admissible k z → T.endVal k z = g → T.action k z ≤ (T.pre k).sqNorm g →
      Real.sqrt ((T.pre k).sqNorm g) ≤
        (1 + δ) * Real.sqrt (T.action k z) + Cβ * Real.sqrt B := by
    intro z hz hzg hAg
    have hsB := Real.sqrt_nonneg B
    have hAB' := hAB l T m η Λ lam k n hT hk hs hmesh hB hη0 (Or.inl hηA') hmd hΛ0 hΛA' hR hn1
      hn2 z hz
    by_cases hLk : L ≤ T.epoch k
    · refine (lowMode_case_long T lam G g z hk hs hmesh hB hmd hη14 hR hlam0
        (fun j ep h1 h2 h3 => hOsc l T m Bin J0 J60 k n hk hs hB hn1 hn2 (z 0 (T.s 0)) j ep h1 h2
          h3) hAB'.1 hnorms hexp hexp2 hlog hτ hQd hLr hδ0 hδ1 hΛ0 hΛl hCA hCo hmlo hG hz hzg hAg
        hLk).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hsB))
      rw [hCβ]; linarith
    · refine (lowMode_case_short T lam G g z (L := L) hk hs hB hmd hη14 hR hlam0 hlamΛ hJ1
        hnorms hσ0 hσ1 hexp hexp2 hlog hκm hκ14 hκp hmlo hmhi hd₀ hδ0 hδ1 hτ hE hQd hε hε0 hKε
        hS0 hKJ hSKJ hKov hKb hKb0 hR₀ hQc hQc0 hC₁ hC₁0 hΛJ hCJ0 hΛs hG hz hzg
        (by omega)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hsB))
      rw [hCβ]; linarith [Real.sqrt_nonneg (18 / mlo + 2 * Co)]
  -- Young's inequality on each path, then the infimum
  set N := (T.pre k).sqNorm g with hN
  set Cξ := (1 + 1 / δ) * (Cβ ^ 2 + 1) with hCξ
  have hsq : ∀ z, T.Admissible k z → T.endVal k z = g →
      N ≤ (1 + ξ' / 4) * T.action k z + Cξ * B := by
    intro z hz hzg
    have hA0 : 0 ≤ T.action k z := by
      have hE0 := compact_energy_nonneg _ (hM 0 (Nat.zero_le _)).1 (z 0 (T.s 0))
      have hA2 : 0 ≤ ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
          (T.dat j).sqNorm (deriv (z j) u) := Finset.sum_nonneg fun j hj =>
        intervalIntegral.integral_nonneg (hs j (Finset.mem_range.1 hj)).le fun u _ =>
          compact_sqNorm_nonneg _ (hM j (Finset.mem_range.1 hj).le).1.1 _
      simp only [Track.action]; linarith
    have hCξB : 0 ≤ Cξ * B := by rw [hCξ]; positivity
    by_cases hAg : T.action k z ≤ N
    swap
    · replace hAg := lt_of_not_ge hAg
      have : 0 ≤ ξ' / 4 * T.action k z := by positivity
      linarith
    have h := hpath z hz hzg hAg
    have hN0 : 0 ≤ N := hA0.trans hAg
    set x := (1 + δ) * Real.sqrt (T.action k z)
    set y := Cβ * Real.sqrt B
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 ≤ y := by positivity
    have hNsq : N ≤ (x + y) ^ 2 := by
      have := Real.sq_sqrt hN0
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg N) h 2
      linarith
    have hyo : (x + y) ^ 2 ≤ (1 + δ) * x ^ 2 + (1 + 1 / δ) * y ^ 2 := by
      have : 0 ≤ (δ * x - y) ^ 2 / δ := by positivity
      have e : (1 + δ) * x ^ 2 + (1 + 1 / δ) * y ^ 2 - (x + y) ^ 2 = (δ * x - y) ^ 2 / δ := by
        field_simp; ring
      linarith
    have hx2 : x ^ 2 = (1 + δ) ^ 2 * T.action k z := by
      simp only [x]; rw [mul_pow, Real.sq_sqrt hA0]
    have hy2 : y ^ 2 ≤ (Cβ ^ 2 + 1) * B := by
      simp only [y]; rw [mul_pow, Real.sq_sqrt hB0]; linarith
    have hδ3 : (1 + δ) * (1 + δ) ^ 2 ≤ 1 + ξ' / 4 := by
      have a1 : δ * δ ≤ δ * (1 / 32) := mul_le_mul_of_nonneg_left hδ1 hδ0.le
      have a2 : δ * (δ * δ) ≤ 1 * (δ * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ0.le hδ0.le)
      have e : (1 + δ) * (1 + δ) ^ 2 = 1 + 3 * δ + 3 * (δ * δ) + δ * (δ * δ) := by ring
      rw [e]; rw [hδ] at a1 a2 ⊢; linarith
    have h1 := mul_le_mul_of_nonneg_right hδ3 hA0
    have h2 := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 1 + 1 / δ)
    rw [hx2] at hyo
    have e : (1 + 1 / δ) * ((Cβ ^ 2 + 1) * B) = Cξ * B := by rw [hCξ]; ring
    linarith
  -- the infimum over paths, (6.17), and `⟨g, P g⟩ = ‖g‖² − E(g)`
  obtain ⟨z0, hz0, hz0g⟩ := lowMode_path_exists T g (k := k)
  have hF : (N - Cξ * B) / (1 + ξ' / 4) ≤ T.freeEnergy k g := by
    refine le_csInf ⟨_, z0, hz0, hz0g, rfl⟩ fun A ⟨z, hz, hzg, hA⟩ => ?_
    rw [hA, div_le_iff₀ (by positivity)]
    have := hsq z hz hzg
    linarith
  have he1 : e < 1 := by linarith
  have hend := (spatial_endpoint T hT k hk hs hM he0 he1 hcmp g).1
  have hPE : ∑ a, (T.pre k).c a * g a * ∑ b, (T.pre k).P a b * g b =
      N - (T.pre k).energy g := by
    rw [SpatialData.energy, compact_lap_eq, hN, SpatialData.sqNorm]
    simp only [SpatialData.P, sq, mul_assoc]
    ring
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => mul_nonneg ((hM k le_rfl).2.1 a).le (sq_nonneg _)
  have hθ : 0 < 1 + ξ' / 4 := by positivity
  have h1 : (1 - e) * ((N - Cξ * B) / (1 + ξ' / 4)) ≤ (T.pre k).energy g :=
    (mul_le_mul_of_nonneg_left hF (by linarith)).trans hend
  rw [hPE]
  rw [mul_div_assoc', div_le_iff₀ hθ] at h1
  have hCξB : 0 ≤ Cξ * B := by rw [hCξ]; positivity
  have h2 : ξ' * N ≤ ξ * N := mul_le_mul_of_nonneg_right hξξ hN0
  have h3 : e * N ≤ ξ' / 4 * N := mul_le_mul_of_nonneg_right he hN0
  have h4 : 0 ≤ e * (Cξ * B) := mul_nonneg he0 hCξB
  have h5 : 0 ≤ ξ' * (Cξ * B) := mul_nonneg hξ'.le hCξB
  have a3 : 0 ≤ ξ' / 4 * (ξ * N) := by have := hξ'.le; positivity
  have a4 : 0 ≤ ξ' / 4 * (Cξ * B) := by have := hξ'.le; positivity
  have a5 : 0 ≤ ξ' * N := mul_nonneg hξ'.le hN0
  have k1 : (1 + ξ' / 4) * (N - (T.pre k).energy g) ≤ (1 + ξ' / 4) * (ξ * N + Cξ * B) := by
    linarith
  exact le_of_mul_le_mul_left k1 hθ

end Anderson2D.Spatial
