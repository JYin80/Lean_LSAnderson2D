module

public import AndersonEdge.Growth.Interval
public import AndersonEdge.Growth.Part
public import AndersonEdge.Growth.Savings
public import AndersonEdge.Response.Schedule

/-!
# The projection at an observation

§38.3 [sub:growth-3]: Lemma 25 [lem:rank] between two consecutive observations on one leg, for every
part of the cover known at the first of them, and the direct sum of the leading projections.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

section Def

variable {l : ℕ} [NeZero l] {N m : ℕ}

/-- The columns of the labels in the part `α`, the other columns replaced by zero, §38.3
[sub:growth-3]. -/
def partCols (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m) (α : Fin m) :
    Matrix (Site l) (Fin N) ℝ :=
  Matrix.of fun y j => if pt j = α then X y j else 0

/-- The direct sum `P` of the leading projections of the parts at a state, for a rule `Pr` that is a
function of the real Gram matrix, §38.3 [sub:growth-3]. -/
def coverProj (Pr : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) (d : RespData l)
    (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  blockDiagonal fun α => Pr ((partCols X pt α)ᵀ * d.G.map Complex.im * partCols X pt α)

/-- What §38.3 [sub:growth-3] uses of the projection `P` at `s⁻`: it is a real orthogonal projection
of rank at most `ρ`, and the discarded trace `Tr(Q Im Z Q)` is at most `η`. -/
structure ProjGood (d : RespData l) (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m)
    (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) (ρ η : ℝ) : Prop where
  /-- `P` is an orthogonal projection. -/
  proj : Pᵀ = P ∧ P * P = P
  /-- The rank. -/
  rank : (P.rank : ℝ) ≤ ρ
  /-- The discarded trace. -/
  trace : sumN d (fun _ => 0) 0 (padCols X pt * (1 - P)) ≤ η

end Def

/-- Two consecutive observations `r < s` on one leg, §38.3 [sub:growth-3]: the nodes `ja ≤ jb`,
their times, and the entry scale at the start of the leg. -/
structure ObsPair (c : LegLow) (S : LegStop) (ε N0 AF Dt Cb R C₀ r₀ r s X : ℝ) {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ja jb : ℕ) :
    Prop where
  /-- The sizes of the leg. -/
  adm : L.Adm c ε N0 AF Dt
  /-- The parameters of the guard. -/
  gp_eq : L.gp = S.gp
  /-- `p = 1 + log L²`. -/
  volume : L.p = pVol l
  /-- The start of the leg and its entry scale. -/
  start : 0 ≤ X ∧ 0 ≤ r₀ ∧ L.t 0 = r₀ + X ∧ L.bi ≤ Cb * (1 + r₀)
  /-- The nodes of the two observations. -/
  nodes : ja ≤ jb ∧ jb ≤ L.nT ∧ L.t ja = r + X ∧ L.t jb = s + X
  /-- `r ≥ 60 log u`, `s ≥ Rr`, `s ≥ C₀ log u` and `s ≤ u`. -/
  times : 60 * Real.log L.uSize ≤ r ∧ R * r ≤ s ∧ C₀ * Real.log L.uSize ≤ s ∧ s ≤ L.uSize

/-! ### The sizes and the state at a node of a leg -/

section Leg

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- `u ≥ 1` for the size of a leg. -/
private theorem project_one_le {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) : 1 ≤ L.uSize := by
  unfold Leg.uSize
  rw [le_div_iff₀ h.grid.1, one_mul]
  exact h.grid.2.1

/-- The sizes of a leg are kept at a larger smallness. -/
private theorem project_adm {c : LegLow} {ε ε' N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') : L.Adm c ε' N0 AF D := by
  have hp : 0 ≤ L.p := by linarith [h.one_le_p]
  have hu : 0 ≤ L.uSize := by linarith [project_one_le h]
  exact { h with
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- A leg with `ε ≤ e^{−M}` has `e^M ≤ u` and `M ≤ εp`. -/
private theorem project_small {c : LegLow} {ε N0 AF D M : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : 0 < ε) (hM : ε * Real.exp M ≤ 1) :
    Real.exp M ≤ L.uSize ∧ M ≤ ε * L.p := by
  have h1 : Real.exp M ≤ L.uSize :=
    le_of_mul_le_mul_left (hM.trans (h.one_le_p.trans h.p_small)) hε
  exact ⟨h1, ((Real.le_log_iff_exp_le (by linarith [project_one_le h])).2 h1).trans h.log_small⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node times of a leg increase. -/
private theorem project_time_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-- The state at a node at which the guards hold. -/
private theorem project_state {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF D : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} (h : L.Adm c ε N0 AF D) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hG : RankGuard c S KV KJ Ce ν L ω j) :
    StatePt (respHam' (L.H0 ω) (L.st ω j).2) L.E (L.dat ω j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commOps_root (h.base.2 ω) h.grid.1 hG.node.guard.1
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The data of the part of a leg after the node `r`: the guard, `p` and the size are those of the
leg. -/
private theorem project_after (L : Leg l n Ωs) (r : ℕ) (A' : Set (GridSpace (Site l) n Ωs))
    (b' : ℝ) : ((L.after r A' b').gp = L.gp ∧ (L.after r A' b').p = L.p ∧
      (L.after r A' b').uSize = L.uSize) ∧ (L.after r A' b').k₀ = L.k₀ + r ∧
      (L.after r A' b').nT = L.nT - r ∧ (L.after r A' b').bi = b' ∧ (L.after r A' b').A = A' := by
  have hγ : (L.after r A' b').γ = L.γ := by simp only [Leg.after]
  refine ⟨⟨by simp only [Leg.after], by simp only [Leg.after], ?_⟩, by simp only [Leg.after],
    by simp only [Leg.after], by simp only [Leg.after], by simp only [Leg.after]⟩
  simp only [Leg.uSize, hγ]

end Leg

/-- Lemma 25 [lem:rank] for one part of the cover between two consecutive observations on one leg,
§38.3 [sub:growth-3], conditionally on an event `A'` of the past at `r⁺`. The rate `c₁` and the rule
`Pr` come first, then the stop and `a₀`, then the slope `a` and the constants of the entrance, then
`R` and `C₀`, and then the rate `c₀` of the failure. -/
theorem part_project (KV KJ : ℝ) (ν : ℕ) (hKV : 1 ≤ KV) (hν : 4 ≤ ν) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∃ Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ,
    (∀ N θ, Measurable (Pr N θ) ∧ ∀ Γ, (Pr N θ Γ)ᵀ = Pr N θ Γ ∧ Pr N θ Γ * Pr N θ Γ = Pr N θ Γ) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (CG Ce Cb : ℝ) (e : ℕ), 0 ≤ CG → 0 ≤ Ce → 0 ≤ Cb →
    ∃ c₀ R₀ C₂ : ℝ, 0 < c₀ ∧ ∀ R C₀ : ℝ, R₀ ≤ R → C₂ ≤ C₀ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (c : LegLow) (Dt : ℝ), 0 < Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (ja jb N : ℕ) (r₀ r s X : ℝ) (A' : Set (GridSpace (Site l) n Ωs))
        (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ),
        ObsPair c S ε N0 AF Dt Cb R C₀ r₀ r s X L ja jb → MeasurableSet[gridPast (L.k₀ + ja)] A' →
        Measurable[gridPast (L.k₀ + ja)] W →
      gridMeasure P (A' ∩ {ω | KernelStart (L.dat ω ja) CG r X ∧
          firstSq (W ω) ≤ L.uSize ^ e ∧
          (∀ y y' i i', W ω y i ≠ 0 → W ω y' i' ≠ 0 →
            Real.exp (-X / 2) * Anderson2D.torusDist y y' ≤ L.uSize ^ e * Real.exp (12 * r)) ∧
          (∀ j ≤ jb, RankGuard c S KV KJ Ce ν L ω j) ∧
          ¬ ((Pr N (Real.exp (-(c₁ * (a * s))))
                ((W ω)ᵀ * (L.dat ω jb).G.map Complex.im * W ω)).rank ≤ ⌊a * L.uSize⌋₊ - 1 ∧
            sumN (L.dat ω jb) (fun _ => 0) 0 (W ω * (1 - Pr N (Real.exp (-(c₁ * (a * s))))
                ((W ω)ᵀ * (L.dat ω jb).G.map Complex.im * W ω))) ≤
              Real.exp (-(c₁ * (a * s) / 2)))}) ≤
        ENNReal.ofReal (Real.exp (-(c₀ * L.uSize))) * gridMeasure P A' := by
  obtain ⟨c₁, hc₁, Pr, hPr, H⟩ := rank_proj KV KJ ν hKV hν
  refine ⟨c₁, hc₁, Pr, hPr, fun S low hS => ?_⟩
  obtain ⟨a₀, ha₀, ha₁, H⟩ := H S low hS
  refine ⟨a₀, ha₀, ha₁, fun a ha haa CG Ce Cb e hCG hCe hCb => ?_⟩
  obtain ⟨ε₁, c₀, ε, hε₁, hc₀, hε, H⟩ := H CG Ce e hCG hCe
  obtain ⟨R₀, C₂, u₀, G⟩ := growth_ratios (a := a) (a₀ := a₀) (ε₁ := ε₁) (Cb := Cb + 3)
    ⟨ha, haa⟩ hε₁ (by linarith)
  -- `R` after the smallness of the leg
  refine ⟨c₀, max R₀ (4 * (Cb + 3) / ε + 2), C₂, hc₀, fun R C₀ hR hC => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max (max u₀ 0) (Cb + 3) := ⟨_, rfl⟩
  have hM1 : u₀ ≤ M := hM ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hM3 : Cb + 3 ≤ M := hM ▸ le_max_right _ _
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min (ε / 2) (Real.exp (-M)) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := hε' ▸ lt_min (by linarith) (Real.exp_pos _)
  have hε'1 : ε' ≤ ε / 2 := hε' ▸ min_le_left _ _
  have hε'2 : ε' * Real.exp M ≤ 1 := by
    have : ε' ≤ Real.exp (-M) := hε' ▸ min_le_right _ _
    calc ε' * Real.exp M ≤ Real.exp (-M) * Real.exp M := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  refine ⟨ε', hε'0, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, H⟩ := H c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L ja jb N r₀ r s X A' W hO hA hW
  obtain ⟨hadm, hgp, hp, ⟨hX, hr0, ht0, hbi⟩, ⟨hab, hbn, hta, htb⟩, h60, hRr, hCs, hsu⟩ := hO
  obtain ⟨hM4, hM5⟩ := project_small hadm hε'0 hε'2
  have hu : 1 ≤ L.uSize := project_one_le hadm
  have hlog := Real.log_nonneg hu
  have hr : 0 ≤ r := by linarith
  have hu0 : u₀ ≤ L.uSize := by linarith [Real.add_one_le_exp M]
  have hra : r₀ ≤ r := by
    have h1 : L.t 0 ≤ L.t ja := project_time_mono L (by omega)
    rw [ht0, hta] at h1; linarith
  have hela : L.el ja = r - r₀ := by unfold Leg.el; rw [hta, ht0]; ring
  have hrs : r ≤ s := by
    have : L.t ja ≤ L.t jb := project_time_mono L (by omega)
    rw [hta, htb] at this; linarith
  -- the entry scale at the node
  obtain ⟨b', hb'⟩ : ∃ b', b' = (Cb + 3) * (1 + r) := ⟨_, rfl⟩
  have hsq : 1 ≤ √L.uSize := Real.one_le_sqrt.2 hu
  have hb1 : L.bi + √(1 + L.el ja) + (1 + L.el ja) / √L.uSize ≤ b' := by
    rw [hela, hb']
    have h1 : L.bi ≤ Cb * (1 + r) := hbi.trans (mul_le_mul_of_nonneg_left (by linarith) hCb)
    have h2 : √(1 + (r - r₀)) ≤ 1 + r := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h3 : (1 + (r - r₀)) / √L.uSize ≤ 1 + r :=
      (div_le_self (by linarith) hsq).trans (by linarith)
    nlinarith
  have hsp : s ≤ r + L.p := by
    have h1 : L.t jb ≤ L.t L.nT := project_time_mono L (by omega)
    have h2 := hadm.len
    unfold Leg.el at h2
    rw [htb] at h1; rw [ht0] at h2; linarith
  have hb2 : 0 ≤ b' ∧ b' ≤ ε * L.p := by
    refine ⟨by rw [hb']; positivity, ?_⟩
    have hR' := (le_max_right _ _).trans hR
    have h1 : (R - 1) * r ≤ L.p := by linarith
    have h2 : 4 * (Cb + 3) / ε * r ≤ L.p := by nlinarith
    have h3 : 4 * ((Cb + 3) * r) ≤ ε * L.p := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h2; linarith
    have hp0 := hadm.one_le_p
    have h4 : Cb + 3 ≤ ε / 2 * L.p := by
      have : ε' * L.p ≤ ε / 2 * L.p := by gcongr
      linarith
    rw [hb']; linarith
  have hadm' : L.Adm c ε N0 AF Dt := project_adm hadm (by linarith)
  have hA2 := after_adm L hadm' (hab.trans hbn) hA hb2
  obtain ⟨hst, hst2⟩ := after_state L ja A' b'
  obtain ⟨⟨ag, ap, au⟩, ak, an, ab, aA⟩ := project_after L ja A' b'
  have hrun : RankRun c S ε N0 AF Dt ε₁ a₀ r X s a (L.after ja A' b') (jb - ja) W := by
    refine ⟨hA2, ag.trans hgp, ap.trans hp, ⟨hX, ?_⟩,
      ⟨by rw [an]; exact Nat.sub_le_sub_right hbn _, ?_⟩, ?_, by rw [ak]; exact hW⟩
    · rw [(hst 0).1, Nat.add_zero, hta]
    · rw [(hst _).1, Nat.add_sub_cancel' hab, htb]
    · rw [au, ab]
      exact G L.uSize r s b' hu0 h60
        (((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hR) hr)).trans hRr)
        ((mul_le_mul_of_nonneg_right hC hlog).trans hCs) hsu (hb' ▸ le_rfl)
  have H1 := H l n Ωs P (L.after ja A' b') (jb - ja) N r X s a W hrun
  rw [au, aA] at H1
  refine (measure_mono ?_).trans H1
  rintro ω ⟨hω, hk, hf, hd, hg, hbad⟩
  have hal : (L.st ω ja).1 = true := (hg ja hab).node.alive
  have h0 := (hst2 ω hal 0).2
  have h1 := (hst2 ω hal (jb - ja)).2
  rw [Nat.add_zero] at h0
  rw [Nat.add_sub_cancel' hab] at h1
  refine ⟨hω, ⟨by rw [h0]; exact hk, by rw [au]; exact hf, by rw [au]; exact hd⟩,
    fun j hj => after_guard L hadm' hCe (by omega) A' hb1 fun i hi => hg i (by omega), ?_⟩
  rw [h1]
  have hs := project_state hadm (hg jb le_rfl)
  rw [(sumN_zero (ι := Fin N) hs (fun _ => 0) (W ω)).2 N _] at hbad
  exact hbad

/-! ### The columns of one part -/

section Parts

variable {l : ℕ} [NeZero l] {N m : ℕ}

/-- The discarded trace of a direct sum of projections is the sum over the parts, §38.3
[sub:growth-3]. -/
private theorem project_sum (d : RespData l) (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m)
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) :
    sumN d (fun _ => 0) 0 (padCols X pt * (1 - blockDiagonal Q)) =
      ∑ α, sumN d (fun _ => 0) 0 (partCols X pt α * (1 - Q α)) := by
  have h : ∀ (j : Fin N) (α : Fin m), colC (padCols X pt * (1 - blockDiagonal Q)) (j, α) =
      colC (partCols X pt α * (1 - Q α)) j := by
    intro j α
    funext y
    simp only [colC, Matrix.mul_apply, Fintype.sum_prod_type, padCols, partCols, Matrix.of_apply]
    refine congrArg Complex.ofReal (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_eq_single (pt i)]
    · by_cases h : pt i = α
      · subst h; simp [Matrix.one_apply, blockDiagonal_apply]
      · simp [h, Matrix.one_apply, blockDiagonal_apply]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  unfold sumN
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h]

/-- The first norms of the columns of one part. -/
private theorem project_first (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m) (α : Fin m) :
    firstSq (partCols X pt α) ≤ firstSq X := by
  unfold firstSq
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_le_sum fun y _ => ?_) 2
  unfold partCols
  simp only [Matrix.of_apply]
  split_ifs <;> simp

/-- `RG(WQ) = (RGW)Q` for a real matrix `Q`. -/
private theorem project_out (d : RespData l) (W : Matrix (Site l) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) : outMat d (W * Q) = outMat d W * toC Q := by
  have : toC (W * Q) = toC W * toC Q := by
    ext y j; simp [toC, Matrix.mul_apply]
  unfold outMat
  rw [this, Matrix.mul_assoc _ (toC W)]

omit [NeZero l] in
/-- A nonzero entry of the columns of the part `α` is at the site of a label in `α`. -/
private theorem project_ne {w : Fin N → ℝ} {x : Fin N → Site l} {pt : Fin N → Fin m} {α : Fin m}
    {y : Site l} {i : Fin N} (h : partCols (pointCols w x) pt α y i ≠ 0) : y = x i ∧ pt i = α := by
  unfold partCols pointCols at h
  simp only [Matrix.of_apply] at h
  split_ifs at h with h1 h2
  · exact ⟨h2, h1⟩
  · exact absurd rfl h
  · exact absurd rfl h

omit [NeZero l] in
/-- The columns of one part are a measurable function of the weights, the sites and the parts. -/
private theorem project_meas {Ω : Type*} {_ : MeasurableSpace Ω} {w : Ω → Fin N → ℝ}
    {x : Ω → Fin N → Site l} {pt : Ω → Fin N → Fin m} (hw : Measurable w) (hx : Measurable x)
    (hpt : Measurable pt) (α : Fin m) :
    Measurable fun ω => partCols (pointCols (w ω) (x ω)) (pt ω) α := by
  refine Measurable.of_eval fun y => Measurable.of_eval fun j => ?_
  have h1 : Measurable fun ω => w ω j := (measurable_pi_apply j).comp hw
  have h2 : Measurable fun ω => x ω j := (measurable_pi_apply j).comp hx
  have h3 : Measurable fun ω => pt ω j := (measurable_pi_apply j).comp hpt
  have e2 : MeasurableSet {ω | y = x ω j} := by
    simpa only [Set.preimage, Set.mem_singleton_iff, eq_comm] using h2 (measurableSet_singleton y)
  have e3 : MeasurableSet {ω | pt ω j = α} := h3 (measurableSet_singleton α)
  simp only [partCols, pointCols, Matrix.of_apply]
  exact Measurable.ite e3 (Measurable.ite e2 h1.sqrt measurable_const) measurable_const

end Parts

/-! ### The direct sum over the cover -/

/-- §38.3 [sub:growth-3], `rank P ≤ d'm_s` and `Tr(Q Im Z(s⁻)Q) ≤ m_se^{−c₁a's/2}`: the direct sum
over a cover with `m` parts known at the preceding observation, each of scaled diameter at most
`u^ee^{12r}`, for the labels of a candidate. The failure is `me^{−c₀u}`. -/
theorem obs_project (KV KJ : ℝ) (ν : ℕ) (hKV : 1 ≤ KV) (hν : 4 ≤ ν) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∃ Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ,
    (∀ N θ, Measurable (Pr N θ) ∧ ∀ Γ, (Pr N θ Γ)ᵀ = Pr N θ Γ ∧ Pr N θ Γ * Pr N θ Γ = Pr N θ Γ) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (CG Ce Cb : ℝ) (e : ℕ), 2 ≤ e → 0 ≤ CG → 0 ≤ Ce → 0 ≤ Cb →
    ∃ c₀ R₀ C₂ : ℝ, 0 < c₀ ∧ ∀ R C₀ : ℝ, R₀ ≤ R → C₂ ≤ C₀ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (c : LegLow) (Dt : ℝ), 0 < Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (ja jb N m : ℕ) (r₀ r s X : ℝ) (A' : Set (GridSpace (Site l) n Ωs))
        (w : GridSpace (Site l) n Ωs → Fin N → ℝ) (x : GridSpace (Site l) n Ωs → Fin N → Site l)
        (pt : GridSpace (Site l) n Ωs → Fin N → Fin m),
        ObsPair c S ε N0 AF Dt Cb R C₀ r₀ r s X L ja jb → MeasurableSet[gridPast (L.k₀ + ja)] A' →
        Measurable[gridPast (L.k₀ + ja)] w → Measurable[gridPast (L.k₀ + ja)] x →
        Measurable[gridPast (L.k₀ + ja)] pt →
      gridMeasure P (A' ∩ {ω | KernelStart (L.dat ω ja) CG r X ∧ (∀ j, 0 ≤ w ω j) ∧
          ∑ j, w ω j ≤ L.uSize ^ (1.1 : ℝ) ∧
          (∀ j j', pt ω j = pt ω j' → Real.exp (-X / 2) * Anderson2D.torusDist (x ω j) (x ω j') ≤
            L.uSize ^ e * Real.exp (12 * r)) ∧
          (∀ j ≤ jb, RankGuard c S KV KJ Ce ν L ω j) ∧
          ¬ ProjGood (L.dat ω jb) (pointCols (w ω) (x ω)) (pt ω)
            (coverProj (Pr N (Real.exp (-(c₁ * (a * s))))) (L.dat ω jb) (pointCols (w ω) (x ω))
              (pt ω)) (m * (a * L.uSize)) (m * Real.exp (-(c₁ * (a * s) / 2)))}) ≤
        ENNReal.ofReal (m * Real.exp (-(c₀ * L.uSize))) * gridMeasure P A' := by
  obtain ⟨c₁, hc₁, Pr, hPr, H⟩ := part_project KV KJ ν hKV hν
  refine ⟨c₁, hc₁, Pr, hPr, fun S low hS => ?_⟩
  obtain ⟨a₀, ha₀, ha₁, H⟩ := H S low hS
  refine ⟨a₀, ha₀, ha₁, fun a ha haa CG Ce Cb e he hCG hCe hCb => ?_⟩
  obtain ⟨c₀, R₀, C₂, hc₀, H⟩ := H a ha haa CG Ce Cb e hCG hCe hCb
  refine ⟨c₀, R₀, C₂, hc₀, fun R C₀ hR hC => ?_⟩
  obtain ⟨ε, hε, H⟩ := H R C₀ hR hC
  refine ⟨ε, hε, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, H⟩ := H c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L ja jb N m r₀ r s X A' w x pt hO hA hw hx hpt
  let W : Fin m → GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ := fun α ω =>
    partCols (pointCols (w ω) (x ω)) (pt ω) α
  have hWm : ∀ α, Measurable[gridPast (L.k₀ + ja)] (W α) := fun α =>
    project_meas hw hx hpt α
  have hb := fun α => H l n Ωs P L ja jb N r₀ r s X A' (W α) hO hA (hWm α)
  have hu : 1 ≤ L.uSize := project_one_le hO.adm
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun α _ => hb α).trans (le_of_eq ?_)))
  · rintro ω ⟨hω, hk, hw0, hws, hd, hg, hbad⟩
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    have hP : ∀ α, _ := fun α => (hPr N (Real.exp (-(c₁ * (a * s))))).2
      ((W α ω)ᵀ * (L.dat ω jb).G.map Complex.im * W α ω)
    have hpc := (pointCols_gram (L.dat ω jb) hw0 (x ω)).2
    have hgood : ∀ α, _ ∧ _ := fun α => by
      by_contra hc
      refine hno α ⟨hω, hk, ?_, ?_, hg, hc⟩
      · refine (project_first _ _ _).trans (hpc.le.trans (hws.trans ?_))
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hu ?_
        have : (2 : ℝ) ≤ e := by exact_mod_cast he
        linarith
      · intro y y' i i' h1 h2
        obtain ⟨g1, g2⟩ := project_ne h1
        obtain ⟨g3, g4⟩ := project_ne h2
        rw [g1, g3]; exact hd i i' (g2.trans g4.symm)
    have hst := project_state hO.adm (hg jb le_rfl)
    have hη : 0 ≤ Real.exp (-(c₁ * (a * s) / 2)) := (Real.exp_pos _).le
    have hpp := parts_proj (fun α => outMat (L.dat ω jb) (W α ω)) (fun α => Pr N
      (Real.exp (-(c₁ * (a * s)))) ((W α ω)ᵀ * (L.dat ω jb).G.map Complex.im * W α ω))
      (k := ⌊a * L.uSize⌋₊ - 1) (η := Real.exp (-(c₁ * (a * s) / 2))) fun α =>
        ⟨(hP α).1, (hP α).2, (hgood α).1, by
          have h1 := (hgood α).2
          rw [(sumN_zero (ι := Fin N) hst (fun _ => 0) (W α ω)).2 N _] at h1
          rw [project_out] at h1; exact h1⟩
    refine hbad ⟨⟨hpp.1, hpp.2.1⟩, ?_, ?_⟩
    · have h1 : ((coverProj (Pr N (Real.exp (-(c₁ * (a * s))))) (L.dat ω jb)
          (pointCols (w ω) (x ω)) (pt ω)).rank : ℝ) ≤ (m * (⌊a * L.uSize⌋₊ - 1) : ℕ) := by
        exact_mod_cast hpp.2.2.1
      refine h1.trans ?_
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    · unfold coverProj
      rw [project_sum]
      refine (Finset.sum_le_sum fun α _ => (hgood α).2).trans ?_
      simp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end AndersonEdge
