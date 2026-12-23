module

public import Anderson2D.Spatial.Stopped
public import Anderson2D.Spatial.EmpiricalRun
public import Anderson2D.Flow.DerivCaps
public import Anderson2D.Spatial.StoppedRunSteps

/-!
# (6.3) on the frozen process of a guard family

The track of the frozen process of a guard family without returns, and (6.3) on it inside the
order-40 guard: outside a small conditional probability the node pairing is bounded by
`C(√(pγ) + pγ)` times the square root of the two actions, for all admissible paths.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

section Family

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The track of the frozen process of the guard family from node `k₀`, no returns: step `j`
carries the data `(c, D)` of the state `(Z_j, s_{k₀+j})` of `H₀(ω) + diag Z`. -/
def respTrack (E γ : ℝ) (g : GridNodes n) (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs) :
    Track l where
  dat j := SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)
  pre j := SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)
  s j := gridTime g (k₀ + j)
  ret := ∅
  grid _ := CellGrid.single l

end Family

/-- (6.3) on the frozen process of a guard family inside the order-40 guard,
without returns: given an entrance event `A` of the past at `k₀` on which the basic data and
(6.1) at `η = 1/4` hold up to `τ`, outside conditional probability `V^{−D}`, at every
node `0 < t ≤ τ` and for all admissible paths, `|𝔐_t(w, z)| ≤ C_{*,D}(√(p/𝔪) + p/𝔪)√(A_t(w)A_t(z))`;
caps `N_g^{A_F}` on the entries of `𝓛` on the step balls of the family, and on the time increment
of their gradient in the potential. -/
theorem spatial_stoppedCompare_resp (q J Ac KV KI κm κp mlo mhi bin Bin J0 J60 D : ℝ)
    (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hD : 0 < D) :
    ∃ CD m₀ : ℝ, 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ)
      (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → m₀ ≤ 1 / γ → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 36) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 17) ≤ x → x ^ 2 ≤ Ng →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        p.2 ∈ G p.1.1 k}) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV KI ((l : ℝ) ^ 2) 40 g k) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (respTrack E γ g G x k₀ z₀ H0 ω).BasicHyp (1 / γ) κm κp mlo mhi bin Bin J0 J60
        (τ ω)) →
      (∀ ω ∈ A, (respTrack E γ g G x k₀ z₀ H0 ω).MassDrift (1 / 4) (τ ω)) →
      (∀ a b, FamCap g γ x Ng AF G H0 fun H s Z => (stateData' H E γ (Z, s)).Lap a b) →
      (∀ a b ω k, ∀ Z ∈ G (H0 ω) k,
        DifferentiableAt ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z ∧
        ‖fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
            fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      CondFail l (gridMeasure P) A {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧ ∃ w z,
        (respTrack E γ g G x k₀ z₀ H0 ω).Admissible t w ∧
        (respTrack E γ g G x k₀ z₀ H0 ω).Admissible t z ∧
        CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) + (1 + Real.log ((l : ℝ) ^ 2)) * γ) *
          Real.sqrt ((respTrack E γ g G x k₀ z₀ H0 ω).action t w *
            (respTrack E γ g G x k₀ z₀ H0 ω).action t z) <
          |(respTrack E γ g G x k₀ z₀ H0 ω).gridMart t w z|} D :=
  by
    obtain ⟨Cs, Cr, Cq, m₁, hCs, hCr, hCq, hBd⟩ :=
      stoppedRunSteps_bounds q J Ac KV KI κm κp hq hJ hA (by linarith [hκ.2.2])
    obtain ⟨η₀, Λ₀, -, hΛ₀, hmain⟩ :=
      spatial_stoppedCompare κm κp mlo mhi bin Bin J0 J60 1 hκ hm hb one_pos
    obtain ⟨CD, N0', hCD, hrest⟩ := hmain KI D hD
    set Cv := Cq * (Real.sqrt J * Ac ^ 2 + J) + 1 with hCv
    have hCv1 : 1 ≤ Cv := by
      have : 0 ≤ Cq * (Real.sqrt J * Ac ^ 2 + J) := by positivity
      linarith
    refine ⟨CD * (Real.sqrt Cv + Cs * Real.sqrt J + Cr), m₁, by positivity, fun AF hAF => ?_⟩
    refine ⟨max N0' 16, ?_⟩
    intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hm₀ hγl hN0 hlN hmesh hx1 htrunc hxN
      hz₀ hH0 hsym hGm hguard hspan hτ hτn hfam hAm hbasic hdrift hcap hB1
    have hN16 : 16 ≤ Ng := (le_max_right _ _).trans hN0
    have hN0' : 0 < Ng := by linarith
    have hN1 : 1 ≤ Ng := by linarith
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
      nlinarith
    have hcard : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := empiricalLineRun_card
    have hdom : ∀ ω k, ∀ Z ∈ G (H0 ω) k, (Z, gridTime g k) ∈ rootDomain' (H0 ω) E γ :=
      fun ω k Z hZ => (hguard ω k hZ).1
    have hK1 : 1 ≤ Ng ^ AF := Real.one_le_rpow hN1 hAF
    have hμ : Ng ^ AF * Ng ^ AF * Ng ^ (-(2 * AF + 36)) = 1 / Ng ^ 36 := stoppedRunSteps_mesh hN0'
    have hΔμ : ∀ k, gridTime g (k + 1) - gridTime g k ≤ Ng ^ (-(2 * AF + 36)) := fun k =>
      (empiricalStep_step_le_mesh g k).trans hmesh
    have hμ1 : Ng ^ (-(2 * AF + 36)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hspanN : gridTime g n - gridTime g k₀ ≤ Ng := by
      have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (l : ℝ) ^ 2)
      linarith
    have hvΔ : ∀ k, g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := fun k => by
      have h1 := (empiricalStep_stepVar_le g hγ.le k).2
      have h2 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
        sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ k))
      nlinarith
    have hdd := fun j => stoppedRunSteps_dd_props P hγ hN0'.le hx1 hsym hH0 hz₀ hGm hdom hcap hB1 j
    have hBR := fun j => stoppedRunSteps_BR_meas (x := x) hγ hsym hH0 hz₀ hGm hdom j
    have hactive : ∀ ω j, j < τ ω → frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω := fun ω j hj =>
      hfam ω j hj
    have key := hrest l n Ωs P g γ (1 / γ) x Ng (Cv * γ) (Cs * Real.sqrt (J * γ)) (Cr * γ) 0 k₀
      (fun ω => respTrack E γ g G x k₀ z₀ H0 ω) τ (fun _ _ => 0)
      (fun j ω => stoppedRunSteps_R E γ g G x k₀ z₀ H0 j ω)
      (fun j ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω)
      (fun j ω => stoppedRunSteps_ee E γ g G x k₀ z₀ H0 hsym j ω)
      (fun j y ω => stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω)
      (fun j => stoppedRunSteps_ddc g γ x ((l : ℝ) ^ 2) Ng AF k₀ j) A
      hγ hγ1 rfl ((le_max_left _ _).trans hN0) hlN
      (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))) hx1
      (by
        have h1 : 1 / Ng ≤ γ := by
          rw [div_le_iff₀ hN0']
          rw [div_le_iff₀ hγ] at hγl
          nlinarith
        rw [inv_eq_one_div]
        nlinarith)
      (by positivity) (by positivity) le_rfl hΛ₀.le hspan (fun _ _ => rfl)
      (fun _ _ => Eq.trans (b := (∅ : Finset ℕ)) rfl rfl)
      (fun _ _ _ => rfl)
      (fun j a => (stoppedRunSteps_dat_meas hγ hsym hH0 hz₀ hGm j a a).1)
      (fun j a b => (stoppedRunSteps_dat_meas hγ hsym hH0 hz₀ hGm j a b).2)
      (fun j a => (stoppedRunSteps_dat_meas hγ hsym hH0 hz₀ hGm j a a).1)
      (fun j a b => (stoppedRunSteps_dat_meas hγ hsym hH0 hz₀ hGm j a b).2)
      (fun j a b => (hBR j).2.1 a b) (fun j y a b => (hBR j).1 y a b)
      (fun _ => measurable_const) hτ hτn hAm hbasic
      (fun ω hω => ⟨1 / 4, by norm_num, Or.inr ⟨rfl, le_rfl⟩, hdrift ω hω⟩)
      (fun ω _ => ⟨fun j hj => absurd hj (Finset.notMem_empty j),
        fun j hj => absurd hj (Finset.notMem_empty j), by simp⟩)
      (fun ω _ j hj => by
        have hact := hactive ω j hj
        have hZ : (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j) := hact.2
        have hg := hguard ω (k₀ + j) hZ
        refine ⟨?_, ?_⟩
        · have h1 : (respTrack E γ g G x k₀ z₀ H0 ω).pre (j + 1) =
              SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω (j + 1)) := rfl
          have h2 : (respTrack E γ g G x k₀ z₀ H0 ω).dat j =
              SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j) := rfl
          have h3 : (respTrack E γ g G x k₀ z₀ H0 ω).s (j + 1) = gridTime g (k₀ + (j + 1)) := rfl
          have h4 : (respTrack E γ g G x k₀ z₀ H0 ω).s j = gridTime g (k₀ + j) := rfl
          unfold StepDecomp stoppedRunSteps_ee
          rw [h1, h2, h3, h4]
          abel
        · refine hBd l n g (H0 ω) E γ (respTrack E γ g G x k₀ z₀ H0 ω) k₀ j
            (famSt g γ G x k₀ z₀ H0 ω j).2 _ _ (hsym ω) hγ hm₀ hg.1 hg.2.1 rfl rfl rfl
            (fun a b => ?_) (fun a b => (hB1 a b ω (k₀ + j) _ hZ).1)
            (fun y a b => stoppedRunSteps_B_eq hact (hB1 a b ω (k₀ + j) _ hZ).1 y)
          unfold stoppedRunSteps_R
          simp only [Matrix.of_apply, hact, ↓reduceIte])
      (fun j ω => (hdd j).1 ω) (fun j a b => (hdd j).2.1 a b) (fun j a b => (hdd j).2.2.1 a b)
      (fun j ω => (hdd j).2.2.2 ω)
      (by
        have h := stoppedRunSteps_budget_dd hN16 hl1 hlN hx1 hxN hK1 hμ n
          (fun j => g.stepVarN γ (k₀ + j))
          (fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
          (fun j => (empiricalStep_stepVar_le g hγ.le (k₀ + j)).1) (fun j => hvΔ (k₀ + j))
          (fun j => hΔμ (k₀ + j)) ((stoppedRunSteps_sumΔ g k₀ n).trans hspanN)
        have e : Ng ^ (-24 : ℝ) = 1 / Ng ^ 24 := by
          rw [Real.rpow_neg hN0'.le, one_div]; norm_cast
        rw [e]
        exact h)
      (fun ω hω => by
        have hτn' : τ ω ≤ n := le_trans (Nat.le_add_left _ _) (hτn ω)
        have he : Real.exp (-x ^ 2 / 2) *
            (2 * n * (Fintype.card (Site l) : ℝ) * Ng ^ 19 * Ng ^ AF) ≤ 1 := by
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn; simp
          · exact stoppedRunSteps_tail hn Fintype.card_pos hN1 hAF htrunc
        have h := stoppedRunSteps_budget_ee hN16 (by rw [hcard]; exact hl1)
          (by rw [hcard]; exact hlN) hx1 hxN hK1 hμ hτn' he
          (fun j => g.stepVarN γ (k₀ + j))
          (fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
          (fun j => (empiricalStep_stepVar_le g hγ.le (k₀ + j)).1) (fun j => hvΔ (k₀ + j))
          (fun j => hΔμ (k₀ + j)) ((stoppedRunSteps_sumv g hγ.le k₀ (τ ω)).trans hγ1)
          ((stoppedRunSteps_sumΔ g k₀ (τ ω)).trans hspanN)
        have e : Ng ^ (-14 : ℝ) = 1 / Ng ^ 14 := by
          rw [Real.rpow_neg hN0'.le, one_div]; norm_cast
        rw [e]
        refine le_trans (Finset.sum_le_sum fun j hj => ?_) h
        have hj' : j < τ ω := Finset.mem_range.1 hj
        have hk : k₀ + j < n := lt_of_lt_of_le (by omega) (hτn ω)
        have hent := fun a b => stoppedRunSteps_ee_le hγ hγ1 hN0'.le hx1 hsym hdom hcap hB1
          (hactive ω j hj') hk ((hΔμ (k₀ + j)).trans hμ1) a b
        calc ∑ a, ∑ b, |stoppedRunSteps_ee E γ g G x k₀ z₀ H0 hsym j ω a b| ≤
              ∑ _a : Site l, ∑ _b : Site l,
                (Ng ^ AF * taylorErr (Fintype.card (Site l)) (g.stepVarN γ (k₀ + j)) x +
                  ((Fintype.card (Site l) : ℝ) + 2) * Ng ^ AF *
                    (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring)
      (fun ω _ j hj a => by
        have hZ : (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j) := (hactive ω j hj).2
        have hg := hguard ω (k₀ + j) hZ
        exact stoppedRunSteps_mass_ge hγ hg.1 hg.2.1 hg.2.2 hlN a)
    unfold CondFail at key ⊢
    refine le_trans (measure_mono (Set.inter_subset_inter_right _ ?_)) key
    intro ω hω
    obtain ⟨t, ht0, htτ, w, z, hw, hz, hlt⟩ := hω
    refine ⟨t, ht0, htτ, w, z, hw, hz, lt_of_le_of_lt ?_ hlt⟩
    have hL : 0 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
      have := Real.log_nonneg hl1
      linarith
    set Lg := 1 + Real.log ((l : ℝ) ^ 2) with hLg
    have hS : 0 ≤ Real.sqrt ((respTrack E γ g G x k₀ z₀ H0 ω).action t w *
        (respTrack E γ g G x k₀ z₀ H0 ω).action t z) := Real.sqrt_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hS
    have e1 : Real.sqrt (Cv * γ * Lg) = Real.sqrt Cv * Real.sqrt (Lg * γ) := by
      rw [← Real.sqrt_mul (by linarith)]; ring_nf
    have e2 : Cs * Real.sqrt (J * γ) * Real.sqrt Lg = Cs * Real.sqrt J * Real.sqrt (Lg * γ) := by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_mul hL]; ring
    have hq0 : 0 ≤ Real.sqrt (Lg * γ) := Real.sqrt_nonneg _
    have hq1 : 0 ≤ Lg * γ := mul_nonneg hL hγ.le
    have hsC : 0 ≤ Real.sqrt Cv := Real.sqrt_nonneg _
    have hsJ : 0 ≤ Real.sqrt J := Real.sqrt_nonneg _
    have hin : Real.sqrt Cv * Real.sqrt (Lg * γ) + Cs * Real.sqrt J * Real.sqrt (Lg * γ) +
        Cr * γ * Lg ≤ (Real.sqrt Cv + Cs * Real.sqrt J + Cr) * (Real.sqrt (Lg * γ) + Lg * γ) := by
      nlinarith [mul_nonneg hsC hq1, mul_nonneg (mul_nonneg hCs.le hsJ) hq1,
        mul_nonneg hCr hq0]
    calc CD * (Real.sqrt (Cv * γ * Lg) + Cs * Real.sqrt (J * γ) * Real.sqrt Lg + Cr * γ * Lg) =
          CD * (Real.sqrt Cv * Real.sqrt (Lg * γ) + Cs * Real.sqrt J * Real.sqrt (Lg * γ) +
            Cr * γ * Lg) := by rw [e1, e2]
      _ ≤ CD * ((Real.sqrt Cv + Cs * Real.sqrt J + Cr) * (Real.sqrt (Lg * γ) + Lg * γ)) :=
          mul_le_mul_of_nonneg_left hin hCD.le
      _ = _ := by ring


end Anderson2D.Spatial
