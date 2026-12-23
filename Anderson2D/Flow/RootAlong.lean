module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.BaseContinuation
public import Anderson2D.Flow.Entrance

/-!
# Root continuation along the alive nodes of a run

A step of the frozen run taken from a guarded state lands in the root domain of `H₀ + diag Z`
with analytic gap `(1 + q)/2` (§9.1.3).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

/-! ### Node times and step variances -/

/-- Node times are monotone on `ℕ`. -/
private theorem rootAlong_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ hab => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- The first node time is `0`. -/
private theorem rootAlong_time_zero {n : ℕ} (g : GridNodes n) : gridTime g 0 = 0 := by
  unfold gridTime
  simpa using g.time_zero

/-- Node times are nonnegative. -/
private theorem rootAlong_time_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := rootAlong_time_mono g (Nat.zero_le k)
  rw [rootAlong_time_zero] at h
  exact h

/-- Every node time is at most the last one. -/
private theorem rootAlong_time_le_last {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g k ≤ gridTime g n :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (by omega))

/-- The step variance is the drop of `β = γ e^{−s}` over the step, on all of `ℕ`. -/
private theorem rootAlong_stepVar_eq {n : ℕ} (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar gridTime
    congr 3
    · ext
      simp [min_eq_left h.le]
    · ext
      simp [min_eq_left (Nat.succ_le_of_lt h)]
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]

/-- A time step is at most the mesh. -/
private theorem rootAlong_step_le_mesh {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh := by
    unfold GridNodes.mesh
    exact Real.iSup_nonneg fun i => sub_nonneg.2 (g.strictMono.monotone Fin.castSucc_lt_succ.le)
  by_cases h : k < n
  · have e : gridTime g (k + 1) - gridTime g k =
        g.time (Fin.succ ⟨k, h⟩) - g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 2
      · ext
        simp [min_eq_left (Nat.succ_le_of_lt h)]
      · ext
        simp [min_eq_left h.le]
    rw [e]
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, h⟩
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]
    exact hnn

/-- `0 ≤ v_k ≤ γ (s_{k+1} − s_k)`. -/
private theorem rootAlong_stepVar_le {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  rw [rootAlong_stepVar_eq]
  have hmono := rootAlong_time_mono g (Nat.le_succ k)
  have h0 := rootAlong_time_nonneg g k
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have he : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - (s' - s) ≤ Real.exp (-(s' - s)) := by
    linarith [Real.add_one_le_exp (-(s' - s))]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-s) := Real.exp_pos _
  unfold remVar
  rw [he]
  constructor
  · have : 0 ≤ Real.exp (-s) * (1 - Real.exp (-(s' - s))) := mul_nonneg h4.le (by linarith)
    nlinarith
  · have : Real.exp (-s) * (1 - Real.exp (-(s' - s))) ≤ 1 * (s' - s) :=
      mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    nlinarith

/-- For `N_g ≥ 1`, `N_g ≥ 1/c` and `e ≥ A + 1`: `N_g^{−e} ≤ c N_g^{−A}`. -/
private theorem rootAlong_rpow_le {Ng c A e : ℝ} (hNg : 1 ≤ Ng) (hc : 0 < c) (hNc : 1 / c ≤ Ng)
    (he : A + 1 ≤ e) : Ng ^ (-e) ≤ c * Ng ^ (-A) := by
  have hNg0 : 0 < Ng := by linarith
  have h1 : Ng ^ (-e) ≤ Ng ^ (-A + -1) :=
    Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  have h2 : Ng ^ (-A + -1) = Ng ^ (-A) * Ng⁻¹ := by
    rw [Real.rpow_add hNg0, Real.rpow_neg_one]
  have h3 : Ng⁻¹ ≤ c := by
    rw [← one_div, div_le_iff₀ hNg0]
    rw [div_le_iff₀ hc] at hNc
    linarith
  have h4 : 0 ≤ Ng ^ (-A) := Real.rpow_nonneg hNg0.le _
  calc Ng ^ (-e) ≤ Ng ^ (-A) * Ng⁻¹ := h2 ▸ h1
    _ ≤ Ng ^ (-A) * c := mul_le_mul_of_nonneg_left h3 h4
    _ = c * Ng ^ (-A) := mul_comm _ _

/-! ### Root continuation along alive nodes -/

/-- Root continuation along alive nodes (§9.1.3, replacing the local extension at a putative
endpoint): for `‖H₀‖ ≤ V^{a_H}`, a step taken from a guarded state lands in the root domain with
gap `(1 + q)/2`. -/
theorem flow_rootAlong (gp : GuardPar) (hq : gp.q < 1) (hq0 : 0 ≤ gp.q) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ)
      (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = gp →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → 0 ≤ r.t 0 → gridTime r.g n ≤ pVol l →
      (r.st ω (j + 1)).1 = true →
      ((r.st ω (j + 1)).2, r.t (j + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
        AnalyticGap (analyticQ (stateG' (r.H0 ω) r.E r.γ ((r.st ω (j + 1)).2, r.t (j + 1)))
          (remVar r.γ (r.t (j + 1)))) ((1 + gp.q) / 2) := by
  obtain ⟨c, hc, a₀, H⟩ := rootField_continuation' gp.q hq aH
  refine ⟨max a₀ 0, fun AF hAF => ⟨1 / c, ?_⟩⟩
  intro l _ n Ωs _ r Ng D ω j hsz hE hgp hB _ hT halive
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, hx1, -, hxN⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hNg0 : 0 < Ng := by linarith
  -- an alive node `j + 1` comes from a guarded state at `j` and a truncated draw
  have hcond : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      ∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x := by
    by_contra hc'
    have e : r.st ω (j + 1) = (false, (r.st ω j).2) := by
      change frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1) = _
      exact ite_eq_right hc'
    rw [e] at halive
    exact Bool.false_ne_true halive
  obtain ⟨-, hguard, -⟩ := hcond
  obtain ⟨hdom, hRG, hcap⟩ := hguard
  -- the guarded state carries a gapped positive root with gap `q` under the field cap `L²`
  have hpos : IsPositiveRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j))
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := by
    have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    rw [e]
    exact hdom.choose_spec.choose_spec.1
  have hq' : r.gp.q = gp.q := by rw [hgp]
  have hgap := hRG.1
  rw [hq'] at hgap
  have hgr : IsGappedRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j)) gp.q
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := ⟨hpos, hq0, hq, hgap⟩
  -- the time range `0 ≤ s_k ≤ p = 1 + log L²`
  have hs0 : 0 ≤ r.t j := rootAlong_time_nonneg r.g _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) :=
    (rootAlong_time_le_last r.g _).trans hT
  -- the radius `c V^{−a₀} ≥ c N_g^{−A}` with `A = max(a₀, 0) ≤ A_F`
  have hA0 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hAF0 : 0 ≤ AF := hA0.trans hAF
  have hrad : c * Ng ^ (-max a₀ 0) ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    calc Ng ^ (-max a₀ 0) ≤ ((l : ℝ) ^ 2) ^ (-max a₀ 0) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hlN (by linarith)
      _ ≤ ((l : ℝ) ^ 2) ^ (-a₀) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [le_max_left a₀ 0])
  -- the time step is at most the mesh `N_g^{−(2A_F+36)}`
  have hΔ : gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) ≤ Ng ^ (-(2 * AF + 36)) :=
    (rootAlong_step_le_mesh r.g _).trans hmesh
  have hΔ0 : 0 ≤ gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) :=
    sub_nonneg.2 (rootAlong_time_mono r.g (Nat.le_succ _))
  have hNc : 1 / c ≤ Ng := hN0
  have hsstep : |r.t (j + 1) - r.t j| ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := by
    change |gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j)| ≤ _
    rw [abs_of_nonneg hΔ0]
    exact hΔ.trans ((rootAlong_rpow_le hNg1 hc hNc (by linarith)).trans hrad)
  -- the step in `Z` is at most `√v_k · x ≤ N_g^{−(A_F+35/2)}`
  have hx0 : 0 ≤ r.x := by linarith
  have hZstep : ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := by
    refine (frozenSeq_step_le r.g r.γ (r.guard ω) hx0 r.k₀ r.z₀ ω j).trans ?_
    obtain ⟨hv0, hv⟩ := rootAlong_stepVar_le r.g hγ.le (r.k₀ + j)
    refine le_trans ?_ hrad
    have hR0 : 0 ≤ c * Ng ^ (-max a₀ 0) := mul_nonneg hc.le (Real.rpow_nonneg hNg0.le _)
    refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hx0) hR0 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hv0]
    have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ Ng ^ (-(2 * AF + 36)) := by
      refine hv.trans ((mul_le_of_le_one_left hΔ0 hγ1).trans hΔ)
    have h1 : r.g.stepVarN r.γ (r.k₀ + j) * r.x ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Ng :=
      mul_le_mul hvΔ hxN (sq_nonneg _) (Real.rpow_nonneg hNg0.le _)
    have h2 : Ng ^ (-(2 * AF + 36)) * Ng = Ng ^ (-(2 * AF + 35)) := by
      rw [show -(2 * AF + 35) = -(2 * AF + 36) + 1 by ring, Real.rpow_add hNg0, Real.rpow_one]
    have h3 : Ng ^ (-(2 * AF + 35)) ≤ c * Ng ^ (-(2 * max a₀ 0 + 1)) :=
      rootAlong_rpow_le hNg1 hc hNc (by linarith)
    have h4 : Ng ^ (-(2 * max a₀ 0 + 1)) ≤ c * Ng ^ (-(2 * max a₀ 0)) :=
      rootAlong_rpow_le hNg1 hc hNc (by linarith)
    have h5 : (c * Ng ^ (-max a₀ 0)) ^ 2 = c * (c * Ng ^ (-(2 * max a₀ 0))) := by
      rw [mul_pow, sq, sq, show -(2 * max a₀ 0) = -max a₀ 0 + -max a₀ 0 by ring,
        Real.rpow_add hNg0]
      ring
    rw [h5]
    calc r.g.stepVarN r.γ (r.k₀ + j) * r.x ^ 2 ≤ Ng ^ (-(2 * AF + 35)) := h2 ▸ h1
      _ ≤ c * Ng ^ (-(2 * max a₀ 0 + 1)) := h3
      _ ≤ c * (c * Ng ^ (-(2 * max a₀ 0))) := mul_le_mul_of_nonneg_left h4 hc.le
  exact H l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2
    (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) hB hE hγ hγ1 hV1 hγV le_rfl hs0 hsV hgr
    (fun a => hcap a) (r.st ω (j + 1)).2 (r.t (j + 1)) hZstep hsstep

end Anderson2D.Flow
