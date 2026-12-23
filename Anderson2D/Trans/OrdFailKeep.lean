module

public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.PathEst
public import Anderson2D.Return.JointRun
public import Anderson2D.Unif.UnifLegGood

/-!
# Real spaces kept to the last node of a leg

(25.3) [low:A:3] along the legs for a run that is alive at a return: the floor holds at the incoming
trace of that return, one step after the last node of the guard.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.RLists

noncomputable section

namespace Anderson2D.Trans

/-! ### One step of the run -/

/-- The mean value bound of a joint cap. -/
private theorem ordKeep_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ)
    (s r K : ℝ) (hF : JointCap F Z s r K) (Z' : Site l → ℝ) (s' : ℝ) (h1 : ‖Z' - Z‖ ≤ r)
    (h2 : |s' - s| ≤ r) : |F (Z', s') - F (Z, s)| ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) r, ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ r → |s'' - s| ≤ r →
      (Z'', s'') ∈ Metric.closedBall (Z, s) r := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) r)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Real.norm_eq_abs, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

/-- The node times increase. -/
private theorem ordKeep_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ hab => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

open Classical in
/-- One step of the frozen run while alive and inside the guard moves the potential by at most
`√Δ·x`, and the clock by at most the mesh. -/
private theorem ordKeep_move {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ0 : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hx : 0 ≤ r.x) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : r.g.mesh ≤ Δ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Real.sqrt Δ * r.x ∧
      0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ Δ := by
  have hmono : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (ordKeep_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
  have hsx : 0 ≤ Real.sqrt Δ * r.x := mul_nonneg (Real.sqrt_nonneg _) hx
  by_cases hk : r.k₀ + j < n
  · have hst := i9_step r.g hk
    have hdt : r.t (j + 1) - r.t j ≤ Δ := hst.2.trans hΔ
    refine ⟨?_, hmono, hdt⟩
    have hv : r.g.stepVarN r.γ (r.k₀ + j) ≤ Δ := by
      have e1 : gridTime r.g (r.k₀ + j + 1) = r.g.time (⟨r.k₀ + j, hk⟩ : Fin n).succ := by
        unfold gridTime
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
      have e0 : gridTime r.g (r.k₀ + j) = r.g.time (⟨r.k₀ + j, hk⟩ : Fin n).castSucc := by
        unfold gridTime
        congr 1
        ext
        simp only [Fin.val_castSucc]
        omega
      have h : r.g.stepVarN r.γ (r.k₀ + j) =
          remVar r.γ (gridTime r.g (r.k₀ + j)) - remVar r.γ (gridTime r.g (r.k₀ + j + 1)) := by
        rw [e0, e1]
        simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
      rw [h]
      obtain ⟨a, ha⟩ : ∃ a, a = gridTime r.g (r.k₀ + j) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = gridTime r.g (r.k₀ + j + 1) := ⟨_, rfl⟩
      have hab : b - a ≤ Δ := by rw [ha, hb]; exact hdt
      have hab0 : 0 ≤ b - a := by rw [ha, hb]; exact hmono
      have ha0 : 0 ≤ a := ha ▸ chain_time_nonneg _ _
      rw [← ha, ← hb]
      unfold remVar
      have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.add_one_le_exp (-(b - a))
      have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
        have h5 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(b - a)) ≤ b - a by linarith)
          (Real.exp_pos (-a)).le
        have h6 := mul_le_mul_of_nonneg_right h3 hab0
        rw [h1]
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hγ0.le
      have h6 := mul_le_mul_of_nonneg_right hγ1 hab0
      linarith
    change ‖(frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 - _‖ ≤ _
    rw [frozenSeq]
    simp only
    split_ifs with hc
    · change ‖(r.st ω j).2 + _ - (r.st ω j).2‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul (Real.sqrt_le_sqrt hv) ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
        (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]
      exact hc.2.2 y
    · change ‖(r.st ω j).2 - (r.st ω j).2‖ ≤ _
      rwa [sub_self, norm_zero]
  · have hd : drawAt ω (r.k₀ + j) = 0 := dite_eq_right hk
    have h1 : (r.st ω (j + 1)).2 = (r.st ω j).2 := by
      change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
      rw [frozenSeq]
      simp only
      rw [hd]
      split_ifs <;> simp [Run.st]
    have h2 : r.t (j + 1) = r.t j := by
      unfold Run.t gridTime
      congr 1
      ext
      simp only
      omega
    refine ⟨by rwa [h1, sub_self, norm_zero], hmono, by rwa [h2, sub_self]⟩

/-- The relative increments of `R` and `F` in one step of the run are at most `σ ≤ γ/K₀`, and the
mesh is at most `1/100`. -/
private theorem ordKeep_caps (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D K₀ : ℝ) : ∃ AF1 : ℝ, ∀ AF : ℝ, AF1 ≤ AF → ∃ N1 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (r : Run l n Ωs) (Ng : ℝ), RunHyps r gp aH Ng N1 AF D →
      ∃ σ : ℝ, 0 ≤ σ ∧ K₀ * σ ≤ r.γ ∧
        (∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 100) ∧
        ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ) (v : Site l → ℂ),
          (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
          |Rq (r.dat ω (j + 1)) v - Rq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v ∧
          |Fq (r.dat ω (j + 1)) v - Fq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v ^ 2 := by
  obtain ⟨c, hc, a₀, a, Cc, hcaps⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  refine ⟨max a₀ 0 + max a 0, fun AF hAF => ⟨max 100 (max (1 / c) (max (max Cc 1) K₀)), ?_⟩⟩
  intro l _ n Ωs _ r Ng hRH
  obtain ⟨hgpr, hbase, -, hmat, ⟨hγ0, hγ1, hγV, hNN, hVN, hmesh, hx1, -, hxN⟩, hE, hT⟩ := hRH
  simp only [max_le_iff] at hNN
  obtain ⟨hN100, hNc, hNCc, hNK⟩ := hNN
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    rw [hVdef]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  rw [← hVdef] at hγV hVN
  have hN1 : 1 ≤ Ng := by linarith
  have hN0 : 0 < Ng := by linarith
  have hmono : ∀ {p q : ℝ}, p ≤ q → Ng ^ p ≤ Ng ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le hN1 h
  have hm : 0 ≤ max a₀ 0 := le_max_right _ _
  have hb : 0 ≤ max a 0 := le_max_right _ _
  have hNinv : Ng ^ (-1 : ℝ) = Ng⁻¹ := Real.rpow_neg_one Ng
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Ng ^ (-(AF + 17)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδ ▸ Real.rpow_nonneg hN0.le _
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = Ng ^ (-(2 * AF + 36)) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := hΔ ▸ Real.rpow_nonneg hN0.le _
  have hΔδ : Δ ≤ δ := by rw [hΔ, hδ]; exact hmono (by linarith)
  have hsx : Real.sqrt Δ * r.x ≤ δ := by
    have h1 : Real.sqrt Δ ≤ Ng ^ (-(AF + 18)) := by
      refine (Real.sqrt_le_left (Real.rpow_nonneg hN0.le _)).2 (hΔ.trans_le (le_of_eq ?_))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      push_cast
      ring
    have h2 : r.x ≤ Ng := (le_self_pow₀ hx1 two_ne_zero).trans hxN
    refine (mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hN0.le _)).trans_eq ?_
    rw [hδ, ← Real.rpow_add_one hN0.ne']
    congr 1
    ring
  have hδr : δ ≤ c * V ^ (-a₀) := by
    have h1 : Ng ^ (-1 : ℝ) ≤ c := by
      rw [hNinv]
      refine inv_le_of_inv_le₀ hc ?_
      rwa [one_div] at hNc
    have h2 : Ng ^ (-max a₀ 0) ≤ V ^ (-a₀) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
    refine le_trans ?_ (mul_le_mul h1 h2 (Real.rpow_nonneg hN0.le _) hc.le)
    rw [← Real.rpow_add hN0, hδ]
    exact hmono (by linarith)
  have hcc : 0 ≤ max Cc 1 := le_max_of_le_right zero_le_one
  have hmv := fun ω j => ordKeep_move r hγ0 hγ1 (by linarith) hΔ0 (hmesh.trans_eq hΔ.symm) ω j
  refine ⟨max Cc 1 * Ng ^ (max a 0) * δ,
    mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg hN0.le _)) hδ0, ?_, fun j => ?_,
    fun ω j v hG => ?_⟩
  · have h1 : max Cc 1 * Ng ^ (max a 0) * δ ≤ Ng ^ (-2 : ℝ) := by
      have h2 : max Cc 1 * Ng ^ (max a 0) ≤ Ng ^ (max a 0 + 1) := by
        rw [Real.rpow_add_one hN0.ne', mul_comm (Ng ^ (max a 0))]
        exact mul_le_mul_of_nonneg_right (max_le hNCc.1 hNCc.2) (Real.rpow_nonneg hN0.le _)
      refine (mul_le_mul_of_nonneg_right h2 hδ0).trans ?_
      rw [hδ, ← Real.rpow_add hN0]
      exact hmono (by linarith)
    have h0 : 0 ≤ max Cc 1 * Ng ^ (max a 0) * δ :=
      mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg hN0.le _)) hδ0
    refine (mul_le_mul_of_nonneg_right hNK h0).trans
      ((mul_le_mul_of_nonneg_left h1 hN0.le).trans ?_)
    have h3 : Ng * Ng ^ (-2 : ℝ) = Ng⁻¹ := by
      rw [mul_comm, ← Real.rpow_add_one hN0.ne', ← hNinv]
      norm_num
    rw [h3]
    refine inv_le_of_inv_le₀ hγ0 ?_
    rw [← one_div]
    exact hγV.trans hVN
  · have hdt : 0 ≤ r.t (j + 1) - r.t j :=
      sub_nonneg.2 (ordKeep_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
    refine ⟨hdt, ?_⟩
    have h1 : Δ ≤ 1 / 100 := by
      rw [hΔ]
      refine (hmono (show -(2 * AF + 36) ≤ -1 by linarith)).trans ?_
      rw [hNinv, one_div]
      exact inv_anti₀ (by norm_num) hN100
    by_cases hk : r.k₀ + j < n
    · exact ((i9_step r.g hk).2.trans (hmesh.trans_eq hΔ.symm)).trans h1
    · have h2 : r.t (j + 1) = r.t j := by
        unfold Run.t gridTime
        congr 1
        ext
        simp only
        omega
      rw [h2, sub_self]
      norm_num
  · have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
    have hsV : r.t j ≤ 1 + Real.log V := by
      rw [hVdef]; exact (i9_time_le_end r.g (r.k₀ + j)).trans hT
    have hpt : CappedPt (r.H0 ω) r.E r.γ gp.q V ((r.st ω j).2) (r.t j) := by
      rw [← hgpr, hVdef]
      exact ⟨hG.1, hG.2.1.1, hG.2.2⟩
    have hcp := hcaps l (r.H0 ω) r.E r.γ V (r.t j) (r.st ω j).2 v (hVdef ▸ hmat ω) hE hγ0
      hγ1 hV1 hγV hVdef.ge hs0 hsV hpt
    obtain ⟨m1, m2, m3⟩ := hmv ω j
    have m1' := m1.trans hsx
    have m2' : |r.t (j + 1) - r.t j| ≤ δ := by
      rw [abs_of_nonneg m2]; exact m3.trans hΔδ
    have hmx := max_le m1' m2'
    have hK : ∀ M : ℝ, 0 ≤ M →
        Cc * V ^ a * M * max ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ |r.t (j + 1) - r.t j| ≤
          max Cc 1 * Ng ^ (max a 0) * δ * M := by
      intro M hM
      have h3 : Cc * V ^ a ≤ max Cc 1 * Ng ^ (max a 0) :=
        mul_le_mul (le_max_left _ _) ((Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) hVN hb)) (Real.rpow_nonneg (by linarith) _) hcc
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_right h3 hM) hmx
        (le_max_of_le_left (norm_nonneg _))
        (mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg hN0.le _)) hM)
      refine h4.trans_eq ?_
      ring
    have hR0 : 0 ≤ Rq (r.dat ω j) v := dynGenR_Rq_nonneg _ _
    exact ⟨(ordKeep_lip _ _ _ _ _ hcp.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans (hK _ hR0),
      (ordKeep_lip _ _ _ _ _ hcp.2.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans
        (hK _ (sq_nonneg _))⟩

/-! ### The legs up to a return -/

section Keep

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run-level hypotheses are monotone in the threshold `N₀`. -/
private theorem ordKeep_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run alive at the next node is alive and in its guard. -/
private theorem ordKeep_alive_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : (r.st ω (j + 1)).1 = true) :
    (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := by
  unfold Run.st at h ⊢
  rw [frozenSeq] at h
  dsimp only at h
  split_ifs at h with hc
  exact ⟨hc.1, hc.2.1⟩

/-- The masses of a state of the guard are positive. -/
private theorem ordKeep_mass_pos {r : Run l n Ωs} (hB : r.BaseOK) (hγ : 0 < r.γ)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hg : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) (a : Site l) :
    0 < (r.dat ω j).mass a := by
  obtain ⟨hm, hβ, hν, -, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ (r.st ω j).2 (r.t j) (hB.2 ω) hγ hg.1
  exact mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 a) 2)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run alive through leg `J` up to the return `J + 1` is in the guard at every node of the
earlier legs, the last one included, and at every node of leg `J` but the last. -/
theorem ord_alive_guard (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    {J : ℕ}
    {ω : GridSpace (Site l) n Ωs} (h : R.AliveTo ω J (R.ret (J + 1))) :
    (∀ i < J, ∀ j ≤ legLen R i, ((R.leg i).st ω j).1 = true ∧
      ((R.leg i).st ω j).2 ∈ (R.leg i).guard ω ((R.leg i).k₀ + j)) ∧
    ∀ j < legLen R J, ((R.leg J).st ω j).1 = true ∧
      ((R.leg J).st ω j).2 ∈ (R.leg J).guard ω ((R.leg J).k₀ + j) := by
  have hlt : ∀ i, R.ret i < R.ret (i + 1) := fun i => hret (Nat.lt_succ_self i)
  refine ⟨fun i hi j hj => ?_, fun j hj => ?_⟩
  · have h1 := h i hi.le (R.ret i + j + 1) (by omega) (by
      rw [ite_eq_left hi]
      unfold legLen at hj
      have := hlt i
      omega)
    rw [show R.ret i + j + 1 - R.ret i = j + 1 by omega] at h1
    exact ordKeep_alive_succ _ ω j h1
  · have h1 := h J le_rfl (R.ret J + j + 1) (by omega) (by
      rw [ite_eq_right (lt_irrefl J), min_self]
      unfold legLen at hj
      have := hlt J
      omega)
    rw [show R.ret J + j + 1 - R.ret J = j + 1 by omega] at h1
    exact ordKeep_alive_succ _ ω j h1

/-- The scalar row of the last leg. -/
private theorem ordKeep_row {ε T b σ R L Rm : ℝ} (hε : 0 < ε) (hT : 8 * Real.log 4 ≤ ε * T)
    (hb : Real.exp (-(ε * T / 4)) ≤ b) (hσ : σ ≤ 1 / 2) (hL : 0 ≤ L) {a : ℝ} (ha : a ≤ T)
    (h1 : b / 2 * Real.exp (-(ε / 8 * a)) * L ≤ Rm) (h2 : |R - Rm| ≤ σ * Rm) :
    Real.exp (-(ε * T / 2)) * L ≤ R := by
  have hb0 : 0 < b := (Real.exp_pos _).trans_le hb
  have hRm : 0 ≤ Rm := (by positivity : 0 ≤ b / 2 * Real.exp (-(ε / 8 * a)) * L).trans h1
  have h3 : Rm / 2 ≤ R := by
    have := (abs_le.1 h2).1
    nlinarith
  have h4 : Real.exp (-(ε * T / 2)) ≤ b / 4 * Real.exp (-(ε / 8 * a)) := by
    have e4 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    calc Real.exp (-(ε * T / 2)) ≤
          Real.exp (-(ε * T / 4)) * Real.exp (-Real.log 4) * Real.exp (-(ε / 8 * a)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left ha hε.le
          linarith
      _ ≤ b * Real.exp (-Real.log 4) * Real.exp (-(ε / 8 * a)) := by gcongr
      _ = _ := by rw [← e4]; ring
  have h5 := mul_le_mul_of_nonneg_right h4 hL
  nlinarith

/-- (25.3) [low:A:3] at the incoming trace of a return: a real space that is kept at the start of
the run and close to itself across the earlier returns has the floor `e^{−εT/2}` at the last node of
leg `J`, outside probability `C(J + 1)(1 + T)e^{Cm − cK}`. The run is alive at that node; the guard
is not required there. -/
theorem ord_keep_end (hK : LegKeepStmt) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH D : ℝ) (hD : 0 < D) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ ε δ H : ℝ, 0 < ε → ε < 1 / 40 → 0 < δ → H₀ ≤ H →
    ∃ Ce ce γ₀ T₀ : ℝ, 1 ≤ Ce ∧ 0 < ce ∧ 0 < γ₀ ∧ 1 ≤ T₀ ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs) (Ng : ℝ),
    R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → (R.leg 0).γ ≤ γ₀ →
    T₀ ≤ legEnd R 0 → gridTime (R.leg 0).g (R.ret 0) + 1 ≤ legEnd R 0 →
    ∀ J : ℕ, R.ret (J + 1) ≤ n → (∀ i < J, 10 * legEnd R i ≤ legEnd R (i + 1)) →
    ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ) (b : ℝ)
      (A : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast (R.ret 0)] S →
    Real.exp (-(ε * legEnd R 0 / 8)) ≤ b →
    (∀ ω ∈ A, KeptBound ((R.leg 0).dat ω 0) (S ω) b (H / 2)) →
    gridMeasure P (A ∩ {ω | R.AliveTo ω J (R.ret (J + 1)) ∧
        (∀ i < J, JumpClose R (S ω) δ i ω) ∧
        ¬ ∀ θ, Real.exp (-(ε * legEnd R J / 2)) * l2sq (colVec (S ω) θ) ≤
          Rq ((R.leg J).dat ω (legLen R J)) (colVec (S ω) θ)}) ≤
      ENNReal.ofReal ((J + 1) * (Ce * (1 + legEnd R J) *
        Real.exp (Ce * md - ce / (R.leg 0).γ))) := by
  obtain ⟨Hk, hHk, hkeep⟩ := hK gp hgp aH D hD
  obtain ⟨Hp, hHp, hpath⟩ := path_est gp hgp aH D hD
  refine ⟨max Hk Hp, le_max_of_le_left hHk, fun ε δ H hε hε1 hδ hH => ?_⟩
  obtain ⟨Ck, ck, γk, Tk, hCk, hck, hγk, hTk, AFk, hkeep⟩ :=
    hkeep (ε / 2) δ H (by positivity) (by linarith) hδ ((le_max_left _ _).trans hH)
  obtain ⟨Cp, cp, γp, hCp, hcp, hγp, AFp, hpath⟩ :=
    hpath (ε / 8) H (by positivity) (by linarith) ((le_max_right _ _).trans hH)
  obtain ⟨Tj, hTj⟩ := keptSpace_jump H (ε / 2) δ (hHk.trans ((le_max_left _ _).trans hH))
    (by positivity) hδ
  obtain ⟨AFc, hcaps⟩ := ordKeep_caps gp hgp aH D 2
  refine ⟨max Ck Cp, min ck cp, min γk γp, max Tk (max (8 * Real.log 4 / ε) Tj),
    le_max_of_le_left hCk, lt_min hck hcp, lt_min hγk hγp, le_max_of_le_left hTk,
    max AFk (max AFp AFc), fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨Nk, hkeep⟩ := hkeep AF hAF.1
  obtain ⟨Np, hpath⟩ := hpath AF hAF.2.1
  obtain ⟨Nc, hcaps⟩ := hcaps AF hAF.2.2
  refine ⟨max Nk (max Np Nc), ?_⟩
  intro l _ n Ωs _ P _ R Ng hR hRH hγ hT₀ hlong0 J hJn hratio md S b A hS hb hstart
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure stdGauss
    infer_instance
  have hret : StrictMono R.ret := hR.1
  have hkk := hR.2.1
  have hγi : ∀ i, (R.leg i).γ = (R.leg 0).γ := fun i => (hR.2.2.1 i).2.1
  have hgi : ∀ i, (R.leg i).g = (R.leg 0).g := fun i => (hR.2.2.1 i).2.2.2.1
  have hγpos : ∀ i, 0 < (R.leg i).γ := fun i => (hRH i).2.2.2.2.1.1
  have hγ1 : (R.leg 0).γ ≤ 1 := (hRH 0).2.2.2.2.1.2.1
  have hT1 : ∀ i ≤ J, max Tk (max (8 * Real.log 4 / ε) Tj) ≤ legEnd R i := by
    intro i
    induction i with
    | zero => exact fun _ => hT₀
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hratio i (by omega)
      have h3 := hTk.trans ((le_max_left _ _).trans h1)
      linarith
  have h1T : ∀ i ≤ J, 1 ≤ legEnd R i := fun i hi => hTk.trans ((le_max_left _ _).trans (hT1 i hi))
  have hmonoT : ∀ i ≤ J, legEnd R i ≤ legEnd R J := by
    intro i hi
    unfold legEnd gridTime
    exact (R.leg 0).g.strictMono.monotone
      (Fin.mk_le_mk.2 (min_le_min_right n (hret.monotone (by omega))))
  have hlog : 8 * Real.log 4 ≤ ε * legEnd R J := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (hT1 J le_rfl)
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max Ck Cp * (1 + legEnd R J) *
      Real.exp (max Ck Cp * md - min ck cp / (R.leg 0).γ) := ⟨_, rfl⟩
  have hTJ0 : 0 ≤ legEnd R J := by linarith [h1T J le_rfl]
  have hbound : ∀ C c g : ℝ, 1 ≤ C → C ≤ max Ck Cp → min ck cp ≤ c → 0 ≤ g → g ≤ legEnd R J →
      C * (1 + g) * Real.exp (C * md - c / (R.leg 0).γ) ≤ B := by
    intro C c g h1 h2 h3 h4 h5
    rw [hB]
    have h6 : C * (md : ℝ) - c / (R.leg 0).γ ≤ max Ck Cp * md - min ck cp / (R.leg 0).γ :=
      sub_le_sub (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right h3 (hγpos 0).le)
    refine mul_le_mul (mul_le_mul h2 (by linarith) (by linarith) (by linarith))
      (Real.exp_le_exp.2 h6) (Real.exp_pos _).le (mul_nonneg (by linarith) (by linarith))
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (by linarith [hCk.trans (le_max_left Ck Cp)]) (by linarith))
      (Real.exp_pos _).le
  -- the stops of the earlier legs
  have hst : ∀ i, ∃ τ : GridSpace (Site l) n Ωs → ℕ, i < J → (R.leg i).IsStop τ ∧
      (R.leg i).AliveBefore τ ∧ ∀ ω, (∀ j ≤ legLen R i, ((R.leg i).st ω j).1 = true ∧
        ((R.leg i).st ω j).2 ∈ (R.leg i).guard ω ((R.leg i).k₀ + j)) → legLen R i < τ ω := by
    intro i
    by_cases hi : i < J
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
    have h1 : R.ret i < R.ret (i + 1) := hret (Nat.lt_succ_self _)
    have h2 : R.ret (i + 1) < R.ret (J + 1) := hret (by omega)
    obtain ⟨τ, t1, t2, -, t4⟩ := unifLegGood_stop (R.leg i)
      (fun j ω => ((R.leg i).st ω j).1 = true ∧
        ((R.leg i).st ω j).2 ∈ (R.leg i).guard ω ((R.leg i).k₀ + j)) (legLen R i + 1)
      (unifLegGood_aliveGuard_meas _ _ _ _ _ _ _ (hRH i))
      (by rw [hkk]; unfold legLen; omega) fun _ _ h => h
    exact ⟨τ, fun _ => ⟨t1, t2, fun ω hω => by rw [t4 ω fun j hj => hω j (by omega)]; omega⟩⟩
  choose τs hτs using hst
  have hkeepi : ∀ i < J, gridMeasure P (A ∩ {ω | (∀ i' ≤ i, legLen R i' < τs i' ω) ∧
      (∀ i' < i, JumpClose R (S ω) δ i' ω) ∧ (∀ i' < i, LegKept R (S ω) H (ε / 2) i' ω) ∧
      ¬ LegKept R (S ω) H (ε / 2) i ω}) ≤ ENNReal.ofReal B := by
    intro i hi
    have h := hkeep l n Ωs P R Ng τs hR
      (fun i => ordKeep_runHyps_mono (hRH i) (le_max_left _ _)) (hγ.trans (min_le_left _ _))
      ((le_max_left _ _).trans hT₀) hlong0 (J - 1)
      (fun i' hi' => ⟨(hτs i' (by omega)).1, (hτs i' (by omega)).2.1⟩)
      (fun i' hi' => hratio i' (by omega)) md S b A hS
      (le_trans (Real.exp_le_exp.2 (by linarith)) hb) hstart i (by omega)
    have h' := h Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at h'
    exact h'.trans (ENNReal.ofReal_le_ofReal (hbound Ck ck _ hCk (le_max_left _ _)
      (min_le_left _ _) (by linarith [h1T i hi.le]) (hmonoT i hi.le)))
  -- the last leg
  have hJl : R.ret J < R.ret (J + 1) := hret (Nat.lt_succ_self _)
  obtain ⟨τ, t1, t2, t3, t4⟩ := unifLegGood_stop (R.leg J)
    (fun j ω => ((R.leg J).st ω j).1 = true ∧
      ((R.leg J).st ω j).2 ∈ (R.leg J).guard ω ((R.leg J).k₀ + j)) (legLen R J)
    (unifLegGood_aliveGuard_meas _ _ _ _ _ _ _ (hRH J))
    (by rw [hkk]; unfold legLen; omega) fun _ _ h => h
  obtain ⟨σ, hσ0, hσ, -, hstep⟩ := hcaps l n Ωs (R.leg J) Ng
    (ordKeep_runHyps_mono (hRH J) ((le_max_right _ _).trans (le_max_right _ _)))
  have hσ2 : σ ≤ 1 / 2 := by
    rw [hγi] at hσ
    linarith
  have hSJ : Measurable[gridPast (R.leg J).k₀] S := by
    rw [hkk]
    exact hS.mono (gridPast_mono (hret.monotone (Nat.zero_le J))) le_rfl
  have htJ : ∀ j, (R.leg J).t j - (R.leg J).t 0 ≤ gridTime (R.leg J).g ((R.leg J).k₀ + j) :=
    fun j => by
      have : 0 ≤ (R.leg J).t 0 := chain_time_nonneg _ _
      unfold Run.t at this ⊢
      linarith
  have htJ' : ∀ j ≤ legLen R J, (R.leg J).t j - (R.leg J).t 0 ≤ legEnd R J := by
    intro j hj
    refine (htJ j).trans ?_
    rw [hgi, hkk]
    unfold legEnd gridTime
    refine (R.leg 0).g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n ?_))
    unfold legLen at hj
    omega
  have hlast : ∀ (b' : ℝ) (A' : Set (GridSpace (Site l) n Ωs)),
      Real.exp (-(ε * legEnd R J / 4)) ≤ b' →
      (∀ ω ∈ A', KeptBound ((R.leg J).dat ω 0) (S ω) b' (H / 2)) →
      gridMeasure P (A' ∩ {ω | R.AliveTo ω J (R.ret (J + 1)) ∧
        ¬ ∀ θ, Real.exp (-(ε * legEnd R J / 2)) * l2sq (colVec (S ω) θ) ≤
          Rq ((R.leg J).dat ω (legLen R J)) (colVec (S ω) θ)}) ≤ ENNReal.ofReal B := by
    intro b' A' hb' hst'
    have h := hpath l n Ωs P (R.leg J) Ng τ
      (ordKeep_runHyps_mono (hRH J) ((le_max_left _ _).trans (le_max_right _ _)))
      (by rw [hγi]; exact hγ.trans (min_le_right _ _)) t1 t2 md S b' A' hSJ
      ((Real.exp_pos _).trans_le hb') hst' (legEnd R J) hTJ0 (fun ω j hj => by
        refine htJ' j (not_lt.1 fun hcon => ?_)
        have h4 := t4 ω fun j' hj' => t3 ω j' (by omega)
        omega)
    have h' := h Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one, hγi] at h'
    refine (measure_mono ?_).trans (h'.trans (ENNReal.ofReal_le_ofReal
      (hbound Cp cp _ hCp (le_max_right _ _) (min_le_right _ _) hTJ0 le_rfl)))
    rintro ω ⟨hωA, hal, hnot⟩
    have hG := (ord_alive_guard R hret hal).2
    have hpos : 0 < legLen R J := by unfold legLen; omega
    obtain ⟨m, hm⟩ : ∃ m, legLen R J = m + 1 := ⟨legLen R J - 1, by omega⟩
    refine ⟨hωA, m, by rw [t4 ω hG]; omega, fun hgood => hnot fun θ => ?_⟩
    have h1 := (hgood.1 θ).1
    have h2 := (hstep ω m (colVec (S ω) θ) (hG m (by omega)).2).1
    rw [hm]
    exact ordKeep_row hε hlog hb' hσ2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (htJ' m (by omega)) h1 h2
  -- the start of the last leg
  have hfin : gridMeasure P ((A ∩ {ω | (∀ i < J, JumpClose R (S ω) δ i ω) ∧
        (∀ i < J, LegKept R (S ω) H (ε / 2) i ω) ∧ R.AliveTo ω J (R.ret (J + 1))}) ∩
      {ω | R.AliveTo ω J (R.ret (J + 1)) ∧
        ¬ ∀ θ, Real.exp (-(ε * legEnd R J / 2)) * l2sq (colVec (S ω) θ) ≤
          Rq ((R.leg J).dat ω (legLen R J)) (colVec (S ω) θ)}) ≤ ENNReal.ofReal B := by
    rcases J with _ | i
    · refine hlast b _ (le_trans (Real.exp_le_exp.2 ?_) hb) fun ω hω => hstart ω hω.1
      have := mul_nonneg hε.le hTJ0
      linarith
    · refine hlast (Real.exp (-(ε / 2 * legEnd R i))) _ (Real.exp_le_exp.2 ?_) fun ω hω => ?_
      · have h1 := mul_le_mul_of_nonneg_left (hratio i (Nat.lt_succ_self i)) hε.le
        have h2 := mul_nonneg hε.le hTJ0
        linarith
      · obtain ⟨-, h2, h3, hal⟩ := hω
        obtain ⟨g1, g2⟩ := ord_alive_guard R hret hal
        have ha := (g1 i (Nat.lt_succ_self i) _ le_rfl).2
        have hb := (g2 0 (by unfold legLen; omega)).2
        exact hTj (legEnd R i) (((le_max_right _ _).trans (le_max_right _ _)).trans
          (hT1 i (Nat.le_succ i))) l _ _ (S ω)
          (ordKeep_mass_pos (hRH i).2.1 (hγpos i) ha)
          (ordKeep_mass_pos (hRH (i + 1)).2.1 (hγpos (i + 1)) hb)
          (fun θ => (h2 i (Nat.lt_succ_self i) θ).1) (fun θ => (h2 i (Nat.lt_succ_self i) θ).2)
          (h3 i (Nat.lt_succ_self i)).2
  -- the union
  have hcov : A ∩ {ω | R.AliveTo ω J (R.ret (J + 1)) ∧ (∀ i < J, JumpClose R (S ω) δ i ω) ∧
        ¬ ∀ θ, Real.exp (-(ε * legEnd R J / 2)) * l2sq (colVec (S ω) θ) ≤
          Rq ((R.leg J).dat ω (legLen R J)) (colVec (S ω) θ)} ⊆
      (⋃ i ∈ Finset.range J, A ∩ {ω | (∀ i' ≤ i, legLen R i' < τs i' ω) ∧
        (∀ i' < i, JumpClose R (S ω) δ i' ω) ∧ (∀ i' < i, LegKept R (S ω) H (ε / 2) i' ω) ∧
        ¬ LegKept R (S ω) H (ε / 2) i ω}) ∪
      ((A ∩ {ω | (∀ i < J, JumpClose R (S ω) δ i ω) ∧
        (∀ i < J, LegKept R (S ω) H (ε / 2) i ω) ∧ R.AliveTo ω J (R.ret (J + 1))}) ∩
      {ω | R.AliveTo ω J (R.ret (J + 1)) ∧
        ¬ ∀ θ, Real.exp (-(ε * legEnd R J / 2)) * l2sq (colVec (S ω) θ) ≤
          Rq ((R.leg J).dat ω (legLen R J)) (colVec (S ω) θ)}) := by
    classical
    rintro ω ⟨hωA, hal, hj, hnot⟩
    by_cases hall : ∀ i < J, LegKept R (S ω) H (ε / 2) i ω
    · exact Or.inr ⟨⟨hωA, hj, hall, hal⟩, hal, hnot⟩
    · have hex : ∃ i, i < J ∧ ¬ LegKept R (S ω) H (ε / 2) i ω := by
        by_contra hcon
        push Not at hcon
        exact hall hcon
      have hfind := Nat.find_spec hex
      have hG := (ord_alive_guard R hret hal).1
      refine Or.inl (Set.mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_range.2 hfind.1, hωA,
        fun i' hi' => (hτs i' (by omega)).2.2 ω (hG i' (by omega)),
        fun i' hi' => hj i' (by omega), fun i' hi' => ?_, hfind.2⟩)
      by_contra hcon
      exact Nat.find_min hex hi' ⟨hi'.trans hfind.1, hcon⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [← hB, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    add_mul, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_natCast]
  refine add_le_add ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i hi => hkeepi i (Finset.mem_range.1 hi)).trans_eq ?_))
    hfin
  rw [Finset.card_range, nsmul_eq_mul]

end Keep

end Anderson2D.Trans
