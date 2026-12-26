module

public import AndersonEdge.Removal.Basic
public import Anderson2D.Profiles.Halving

/-!
# The scalar recursion and the scales of the iteration

The recursion of §56.5 with the index `⌊j/2⌋`, the total advance of the iteration, and the step
from the angular input of §44 to the incident bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The stage width at a free box scale `Bs` and a free width `D`. -/
def stageLen (Bs C₀ U K H D : ℝ) : ℕ :=
  ⌈5 * Real.log Bs ^ 3 + C₀ * U * D * (1 + max 0 (Real.log (K / H)))⌉₊

/-- The scalar recursion of §56.5: if `r_{j+1} ≤ L_j r_{⌊j/2⌋} + b` for `j < J` and `L_j ≤ M`, then
`r_J ≤ M^λ (r_0 + λ b)` with `λ = ⌊log₂(J + 1)⌋`, the depth of the map `j + 1 ↦ ⌊j/2⌋`. -/
theorem half_index_recursion {M b : ℝ} (hM : 1 ≤ M) (hb : 0 ≤ b) (L r : ℕ → ℝ)
    (hr : ∀ j, 0 ≤ r j) (J : ℕ) (hL : ∀ j < J, L j ≤ M)
    (hstep : ∀ j < J, r (j + 1) ≤ L j * r (j / 2) + b) :
    r J ≤ M ^ Nat.log 2 (J + 1) * (r 0 + Nat.log 2 (J + 1) * b) := by
  suffices h : ∀ n ≤ J, r n ≤ M ^ Nat.log 2 (n + 1) * (r 0 + Nat.log 2 (n + 1) * b) from h J le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | j
    · simp
    · have hlog : Nat.log 2 (j + 1 + 1) = Nat.log 2 (j / 2 + 1) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega),
          show (j + 1 + 1) / 2 = j / 2 + 1 by omega]
      have h1 := ih (j / 2) (by omega) (by omega)
      have h2 := hstep j (by omega)
      have h3 := mul_le_mul_of_nonneg_right (hL j (by omega)) (hr (j / 2))
      rw [hlog]
      set s := Nat.log 2 (j / 2 + 1)
      have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)
      have h5 : b ≤ M ^ (s + 1) * b := le_mul_of_one_le_left hb (one_le_pow₀ hM)
      calc r (j + 1) ≤ M * (M ^ s * (r 0 + s * b)) + M ^ (s + 1) * b := by linarith
        _ = M ^ (s + 1) * (r 0 + ((s + 1 : ℕ) : ℝ) * b) := by push_cast; ring

/-- The widths `D_j = K/(1+j)³` at the levels `H_j = 2 C_pad K 2^{-j}`: the total advance is `O(K)`
with a constant that does not depend on the number of steps. -/
theorem advance_sum (Cw U Cpad : ℝ) (hCw : 0 < Cw) (hU : 0 < U) (hCpad : 1 ≤ Cpad) :
    ∃ Cadv : ℝ, 0 < Cadv ∧ ∀ CJ : ℝ, 0 < CJ → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ J : ℕ,
      (J : ℝ) ≤ CJ * Real.log K →
      ∑ j ∈ Finset.range J, (stageLen (K ^ 4) Cw U K (2 * Cpad * K / 2 ^ j)
        (K / (1 + j) ^ 3) : ℝ) ≤ Cadv * K := by
  have hinv : ∀ J : ℕ, (∑ j ∈ Finset.range (J + 1), 1 / (1 + (j : ℝ)) ^ 2) ≤
      2 - 1 / ((J : ℝ) + 1) := by
    intro J
    induction J with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (n + 1) - 1 / (n + 2) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have h2 : (((n + 1 : ℕ) : ℝ) + 1) = n + 2 := by push_cast; ring
      rw [h2]
      linarith
  have hsum : ∀ J : ℕ, (∑ j ∈ Finset.range J, 1 / (1 + (j : ℝ)) ^ 2) ≤ 2 := by
    intro J
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono J.le_succ)
      fun _ _ _ => by positivity).trans ((hinv J).trans ?_)
    have : (0 : ℝ) ≤ 1 / ((J : ℝ) + 1) := by positivity
    linarith
  refine ⟨2 * (Cw * U) + 1, by positivity, fun CJ hCJ => ?_⟩
  have hl := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show (0 : ℝ) < 1 / (321 * CJ) by positivity)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.1 hl
  refine ⟨max K₁ (Real.exp 1), fun K hK J hJ => ?_⟩
  have h1 : K₁ ≤ K := (le_max_left _ _).trans hK
  have h2 : Real.exp 1 ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := (Real.exp_pos _).trans_le h2
  have hlog : 1 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 h2
  set l := Real.log K with hl_def
  have hlarge : 321 * CJ * l ^ 4 ≤ K := by
    have h := hK₁ K h1
    rw [id, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hK0.le] at h
    rw [← hl_def, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
    linarith
  have hterm : ∀ j ∈ Finset.range J, (stageLen (K ^ 4) Cw U K (2 * Cpad * K / 2 ^ j)
      (K / (1 + j) ^ 3) : ℝ) ≤ (320 * l ^ 3 + 1) + Cw * U * K * (1 / (1 + j) ^ 2) := by
    intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hratio : K / (2 * Cpad * K / 2 ^ j) = 2 ^ j / (2 * Cpad) := by
      field_simp
    have hmax : max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j))) ≤ (j : ℝ) := by
      refine max_le hj ?_
      rw [hratio]
      have h3 : (2 : ℝ) ^ j / (2 * Cpad) ≤ 2 ^ j := div_le_self (by positivity) (by linarith)
      refine (Real.log_le_log (by positivity) h3).trans ?_
      rw [Real.log_pow]
      have h4 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc (j : ℝ) * Real.log 2 ≤ j * 1 := mul_le_mul_of_nonneg_left h4 hj
        _ = j := mul_one _
    have hl4 : Real.log (K ^ 4) = 4 * l := by rw [Real.log_pow]; norm_num [hl_def]
    have hw : Cw * U * (K / (1 + j) ^ 3) * (1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j)))) ≤
        Cw * U * K * (1 / (1 + j) ^ 2) := by
      calc Cw * U * (K / (1 + j) ^ 3) * (1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j))))
          ≤ Cw * U * (K / (1 + j) ^ 3) * (1 + j) := by gcongr
        _ = Cw * U * K * (1 / (1 + j) ^ 2) := by
          have : (1 + (j : ℝ)) ≠ 0 := by positivity
          field_simp
    have h0 : 0 ≤ 5 * Real.log (K ^ 4) ^ 3 + Cw * U * (K / (1 + j) ^ 3) *
        (1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j)))) := by
      have : 0 ≤ Real.log (K ^ 4) := by rw [hl4]; linarith
      have := le_max_left (0 : ℝ) (Real.log (K / (2 * Cpad * K / 2 ^ j)))
      positivity
    have h5 := (Nat.ceil_lt_add_one h0).le
    refine h5.trans ?_
    rw [hl4] at h5 ⊢
    have h6 : 5 * (4 * l) ^ 3 = 320 * l ^ 3 := by ring
    rw [h6]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h7 : (J : ℝ) * (320 * l ^ 3 + 1) ≤ K := by
    have hl3 : (1 : ℝ) ≤ l ^ 3 := one_le_pow₀ hlog
    calc (J : ℝ) * (320 * l ^ 3 + 1) ≤ (CJ * l) * (321 * l ^ 3) :=
          mul_le_mul hJ (by linarith) (by positivity) (by positivity)
      _ = 321 * CJ * l ^ 4 := by ring
      _ ≤ K := hlarge
  have h8 := mul_le_mul_of_nonneg_left (hsum J) (show 0 ≤ Cw * U * K by positivity)
  linarith

/-- The angular input of §44 with the factor `K^{-401}` and an additive error gives the incident
bound at accuracy `K^{-400}` while the energy stays above `ε₀/2`. -/
theorem incident_of_angular (e : Removal) [e.IsRegular] {K T ε₀ : ℝ} (hε₀ : 0 < ε₀) (hK : 2 ≤ K)
    (hN : 4 * K ^ (401 : ℝ) ≤ ε₀ * (e.N : ℝ) ^ 4)
    (hlow : ∀ s ∈ Set.Icc 0 T, ε₀ / 2 ≤ e.energy s)
    (hang : ∀ s ∈ Set.Icc 0 T, e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if e.Astar * ‖e.resolvent w A y i i‖ ≤ K ^ (401 : ℝ) then 1 else 0) *
          siteEnergy (e.state w A y) i) s ≤
      K ^ (-401 : ℝ) * e.mean (fun w A y => transEnergy (e.state w A y)) s +
        (e.N : ℝ) ^ (-2 : ℝ)) :
    e.Incident e.Astar (K ^ (401 : ℝ)) (K ^ (-400 : ℝ)) T := by
  have hA := Removal.IsRegular.astar_pos (e := e)
  have hK0 : 0 < K := by linarith
  have hNR : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hP : (0 : ℝ) < K ^ (-401 : ℝ) := Real.rpow_pos_of_pos hK0 _
  have hstep : 2 * K ^ (-401 : ℝ) ≤ K ^ (-400 : ℝ) := by
    rw [show (-400 : ℝ) = 1 + -401 by norm_num, Real.rpow_add hK0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hK hP.le
  refine ⟨?_, fun s hs => (hang s hs).trans ?_⟩
  · rw [show e.Astar / (K ^ (401 : ℝ) * e.Astar) = K ^ (-401 : ℝ) by
      rw [Real.rpow_neg hK0.le]; field_simp]
    linarith
  · have h1 := hlow s hs
    set F := e.mean (fun w A y => transEnergy (e.state w A y)) s with hF
    have h2 : ε₀ / 2 * (e.N : ℝ) ^ 2 ≤ F := by
      unfold Removal.energy at h1
      rwa [← hF, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    have h3 : (e.N : ℝ) ^ (-2 : ℝ) ≤ K ^ (-401 : ℝ) * F := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hP.le)
      rw [Real.rpow_neg hNR.le, Real.rpow_neg hK0.le, Real.rpow_two]
      have hK1 : (0 : ℝ) < K ^ (401 : ℝ) := Real.rpow_pos_of_pos hK0 _
      rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) hK1]
      nlinarith
    have hF0 : 0 ≤ F := le_trans (by positivity) h2
    nlinarith

end AndersonEdge
