module

public import Anderson2D.Flow.HighClosure
public import Anderson2D.Inner.GuardMargin
public import Anderson2D.Inner.LegOrder
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Unif.NodeComp

/-!
# One leg stays in the guard

The first exit of one leg from the guard, on the event of the tracked bounds.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Inner

/-! ### The state at one node -/

section Node

variable {l : ℕ} [NeZero l]

/-- The masses of a state are nonnegative. -/
private theorem legExit_mass_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (a : Site l) : 0 ≤ (stateData' H0 E γ p).mass a := by
  change 0 ≤ remVar γ _ / (1 / γ) * _ ^ 2
  unfold remVar
  positivity

/-- The gap `‖Q‖ ≤ q`, `Q_xz = βG_xz²`, on the unit vector at `z`: `β|G_xz|² ≤ q`. -/
private theorem legExit_entry {G : Matrix (Site l) (Site l) ℂ} {β q : ℝ} (hβ : 0 ≤ β)
    (hq : 0 ≤ q) (h : OpNormLe (analyticQ G β) q) (x z : Site l) : β * ‖G x z‖ ^ 2 ≤ q := by
  classical
  have h1 := h (Pi.single z 1)
  have e2 : ∑ a, ‖(Pi.single z 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  rw [e2, mul_one] at h1
  have h2 : ‖(analyticQ G β *ᵥ Pi.single z 1) x‖ ^ 2 ≤ q ^ 2 :=
    (Finset.single_le_sum (f := fun a => ‖(analyticQ G β *ᵥ Pi.single z 1) a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h1
  have h3 : (analyticQ G β *ᵥ Pi.single z 1) x = (β : ℂ) * G x z ^ 2 := by
    rw [mulVec_single_one]
    rfl
  rw [h3, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ] at h2
  exact (pow_le_pow_iff_left₀ (by positivity) hq two_ne_zero).1 h2

/-- The node tests of a leg at the schedule of (9.18)–(9.19), after the start: `J₀ + J₆₀` is at
most the sum of the ceilings at the start and the global norm is at most `(A∘ + A₊)²`. -/
private theorem legExit_tests {k : ℕ} {δk δn Cinit i A0 Ap lamA lamOp s C₀ H env : ℝ}
    {d : RespData l} {G : Spatial.CellGrid l} {Hc Hp : ℕ → ℝ} (hA0 : 0 ≤ A0) (hAp : 0 ≤ Ap)
    (hlam : 0 ≤ lamA) (hs : i ≤ s) (hp0 : 0 ≤ Hp 0) (hp60 : 0 ≤ Hp 60) (hc : ∀ a, 0 ≤ d.mass a)
    (h : NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) d s i G C₀ {0, 60, 120} Hc
      (Function.update Hp 120 H) env) :
    d.J 0 + d.J 60 ≤ Hc 0 + Hp 0 + (Hc 60 + Hp 60) ∧ GlobalNorm d ((A0 + Ap) ^ 2) := by
  have hceil : ∀ {a b : ℝ}, 0 ≤ b → ceilH a b i s ≤ a + b := fun {a b} hb => by
    unfold ceilH
    have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [mul_le_mul_of_nonneg_left this hb]
  constructor
  · have h0 := h.1 0 (by simp)
    have h60 := h.1 60 (by simp)
    rw [Function.update_of_ne (by norm_num)] at h0 h60
    exact add_le_add (h0.trans (hceil hp0)) (h60.trans (hceil hp60))
  · refine continuationTheoremSteps_globalNorm_mono (fun S hS x => (h.2.1.2 S hS).1 x) ?_ hc
    change (A0 + Ap * Real.exp (-(lamA * (max s i - i)))) ^ 2 ≤ _
    have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ lamA * (max s i - i) := mul_nonneg hlam (by linarith [le_max_right s i])
      linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hAp
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- `1/h_s = 𝔪²e^s` at a state, `𝔪 = 1/γ`. -/
private theorem legExit_inv_h (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) :
    1 / (stateData' H0 E γ p).h = (1 / γ) ^ 2 * Real.exp p.2 := by
  change 1 / (remVar γ p.2 / (1 / γ)) = _
  unfold remVar
  rw [Real.exp_neg]
  have := Real.exp_pos p.2
  field_simp

omit [NeZero l] in
/-- The volume bounds at a time `t ≤ p/100` with `log 𝔪 ≤ t`, for `l ≥ 32`: `𝔪²e^t ≤ l²/2` and
`𝔪e^t/8 ≤ (l²/4)²`. -/
private theorem legExit_volume {γ t : ℝ} (hγ : 0 < γ) (hl : (32 : ℝ) ≤ l)
    (hlog : Real.log (1 / γ) ≤ t) (ht : t ≤ pVol l / 100) :
    (1 / γ) ^ 2 * Real.exp t ≤ (l : ℝ) ^ 2 / 2 ∧
      1 / γ * Real.exp t / 8 ≤ ((l : ℝ) ^ 2 / 4) ^ 2 := by
  have hm : 0 < 1 / γ := by positivity
  have hl0 : (0 : ℝ) < l := by linarith
  have hp : 0 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (show (1 : ℝ) ≤ (l : ℝ) ^ 2 by nlinarith)
    linarith
  have h1 : 1 / γ ≤ Real.exp t := (Real.log_le_iff_le_exp hm).1 hlog
  have he : Real.exp (pVol l) ≤ 3 * (l : ℝ) ^ 2 := by
    rw [pVol, Real.exp_add, Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (sq_nonneg _)
  have h2 : Real.exp (pVol l / 2) ≤ 2 * l := by
    have e : Real.exp (pVol l / 2) ^ 2 = Real.exp (pVol l) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e]
    nlinarith
  have h3 : (1 / γ) ^ 2 * Real.exp t ≤ Real.exp (pVol l / 2) := by
    calc (1 / γ) ^ 2 * Real.exp t ≤ Real.exp t ^ 2 * Real.exp t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h1 2) (Real.exp_pos _).le
      _ = Real.exp (3 * t) := by
          rw [← pow_succ, ← Real.exp_natCast_mul]
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : 1 / γ * Real.exp t ≤ Real.exp (pVol l / 2) := by
    calc 1 / γ * Real.exp t ≤ Real.exp t * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h5 : (32 : ℝ) * l ≤ (l : ℝ) ^ 2 := by nlinarith
  constructor
  · linarith
  · have h6 : (l : ℝ) ^ 2 ≤ ((l : ℝ) ^ 2 / 4) ^ 2 := by nlinarith
    linarith

/-- The entry cap at a node of the guard with gap `1/8` whose field is at most `l²/4`:
`log max(2, |ν| + 1/y, |G|) ≤ log(l²/4)`. -/
private theorem legExit_cap {H0 : Matrix (Site l) (Site l) ℂ} {E γ t : ℝ} {Z : Site l → ℝ}
    (hγ : 0 < γ) (hl : (32 : ℝ) ≤ l)
    (hG : 1 / γ * Real.exp t / 8 ≤ ((l : ℝ) ^ 2 / 4) ^ 2)
    (hgap : OpNormLe (analyticQ (stateData' H0 E γ (Z, t)).G (stateData' H0 E γ (Z, t)).β) (1 / 8))
    (hf : ∀ a, ‖(stateData' H0 E γ (Z, t)).ν a‖ + 1 / (stateData' H0 E γ (Z, t)).y a ≤
      (l : ℝ) ^ 2 / 4) :
    LogCapLe (stateData' H0 E γ (Z, t)) (Real.log ((l : ℝ) ^ 2 / 4)) := by
  intro x x' z
  have hl2 : (1024 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  rw [Real.exp_log (by positivity)]
  refine max_le (by linarith) (max_le (hf x) ?_)
  have hβ : 0 < (stateData' H0 E γ (Z, t)).β := by
    change 0 < remVar γ t
    unfold remVar
    positivity
  have h1 := legExit_entry hβ.le (by norm_num) hgap x' z
  have h2 : 1 / γ * Real.exp t * (stateData' H0 E γ (Z, t)).β = 1 := by
    change 1 / γ * Real.exp t * (γ * Real.exp (-t)) = 1
    rw [Real.exp_neg]
    have := Real.exp_pos t
    field_simp
  have h3 : ‖(stateData' H0 E γ (Z, t)).G x' z‖ ^ 2 ≤ 1 / γ * Real.exp t / 8 := by
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / γ * Real.exp t by positivity)
    rw [← mul_assoc, h2, one_mul] at h4
    linarith
  exact le_of_sq_le_sq (h3.trans hG) (by positivity)

/-- The bounds that put an alive node in the margin guard of the guard `(1/8, c, H, K_V, c)`: the
gap `3/32`, cell masses at most `m_hi` on a `(1/2, 2)` grid with `144m_hi ≤ K_V`,
`J₀ + J₆₀ ≤ 2S` with `8S ≤ c`, the global norm `A² + e`, `e ≤ 1`, with `A + 1 ≤ H`, the field and
`1/h` at most `l²/2`. -/
private theorem legExit_inner {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (G : Spatial.CellGrid l)
    {c H KV A mhi S e : ℝ} (hgp : r.gp = ⟨1 / 8, c, H, KV, c⟩) (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hR : RealSym (r.H0 ω)) (hdom : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ)
    (hgap : OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) (3 / 32)) (hmhi : 0 ≤ mhi)
    (hG : G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)))
    (hmass : ∀ I, G.cellMass (r.dat ω j).mass I ≤ mhi) (hKV : 144 * mhi ≤ KV)
    (hJ : (r.dat ω j).J 0 + (r.dat ω j).J 60 ≤ 2 * S) (hS : 0 ≤ S) (hSc : 8 * S ≤ c)
    (hc : 2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV / 2 * (2 * S))) ≤ c)
    (hGN : GlobalNorm (r.dat ω j) (A ^ 2 + e)) (he : e ≤ 1) (hA : 1 ≤ A) (hAH : A + 1 ≤ H)
    (hF : ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ (l : ℝ) ^ 2 / 2)
    (hh : (1 / r.γ) ^ 2 * Real.exp (r.t j) ≤ (l : ℝ) ^ 2 / 2) :
    (r.st ω j).2 ∈ innerGuard r ω (r.k₀ + j) := by
  obtain ⟨⟨hcp, -, hD0, hP⟩, hh0⟩ := uniform_state_markov hR hγ hdom
  have hcp' : ∀ a, 0 < (r.dat ω j).mass a := hcp
  have hD0' : ∀ a b, 0 ≤ (r.dat ω j).D a b := hD0
  have hP' : ∀ a, ∑ b, (r.dat ω j).P a b = 1 := fun a => by
    rw [← hP a]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hJ0 := detect_J_nonneg (r.dat ω j) hcp' 0
  have hJ60 := detect_J_nonneg (r.dat ω j) hcp' 60
  have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
    Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ _
  have hcap : MassCap (r.dat ω j) (KV / 2) := by
    have h1 := massCap_of_cells (1 / 2) 2 mhi (by norm_num) hmhi l (r.dat ω j) G hcp' hh0
      (by rw [hell]; exact i9_ell_one hγ hγ1 (chain_time_nonneg r.g _)) (by rw [hell]; exact hG)
      hmass
    exact continuationTheoremSteps_massCap_mono h1 (by linarith)
  have hinv := legExit_inv_h (r.H0 ω) r.E hγ ((r.st ω j).2, r.t j)
  have hh1 : 1 / (r.dat ω j).h ≤ (l : ℝ) ^ 2 / 2 := hinv.trans_le hh
  unfold innerGuard
  rw [hgp]
  refine ⟨⟨hdom, ⟨?_, ?_, ?_, ?_, hcap, ?_⟩, hF⟩, hh1⟩
  · exact continuationTheoremSteps_opNorm_mono hgap (by norm_num) (by norm_num)
  · change (r.dat ω j).J 0 ≤ c / 2
    linarith
  · intro x
    refine (hGN _ (Set.mem_insert _ _) x).trans (mul_le_mul_of_nonneg_right ?_
      (continuationTheoremSteps_wNorm_nonneg _ (fun a => (hcp' a).le) x))
    change A ^ 2 + e ≤ (H - 1 / 2) ^ 2
    nlinarith
  · refine (highClosure_I40 (r.dat ω j) (KV / 2) (2 * S) hcp' hD0' hP' hcap (by linarith)).trans ?_
    change _ ≤ c / 2
    linarith
  · have := sq_nonneg (l : ℝ)
    exact hh1.trans (by linarith)

end Node

/-! ### The probability -/

/-- Two events of conditional probability at most `V^{−D}` and `N_g^{−(D′+2)}`, `D ≤ D′`,
`V ≤ N_g`, cover an event of conditional probability at most `2V^{−D}`. -/
private theorem legExit_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B F₁ F₂ : Set Ω}
    {V Ng D D' : ℝ} (hV : 1 ≤ V) (hVN : V ≤ Ng) (hD : 0 ≤ D) (hDD : D ≤ D')
    (h1 : μ (A ∩ F₁) ≤ ENNReal.ofReal (V ^ (-D)) * μ A)
    (h2 : μ (A ∩ F₂) ≤ ENNReal.ofReal (Ng ^ (-(D' + 2))) * μ A)
    (hB : ∀ ω ∈ A, ω ∈ B → ω ∈ F₁ ∨ ω ∈ F₂) :
    μ (A ∩ B) ≤ ENNReal.ofReal (2 * V ^ (-D)) * μ A := by
  have hV0 : 0 < V := by linarith
  have h3 : Ng ^ (-(D' + 2)) ≤ V ^ (-D) :=
    (Real.rpow_le_rpow_of_exponent_le (hV.trans hVN) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith))
  have hsub : A ∩ B ⊆ (A ∩ F₁) ∪ (A ∩ F₂) := fun ω ⟨ha, hb⟩ =>
    (hB ω ha hb).imp (fun h => ⟨ha, h⟩) fun h => ⟨ha, h⟩
  calc μ (A ∩ B) ≤ μ (A ∩ F₁) + μ (A ∩ F₂) := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (V ^ (-D)) * μ A + ENNReal.ofReal (V ^ (-D)) * μ A :=
        add_le_add h1 (h2.trans (by gcongr))
    _ = ENNReal.ofReal (2 * V ^ (-D)) * μ A := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/-! ### The leg -/

/-- *Leg exit.* The nodes up to `N` of one leg at the guard `(1/8, c, H, K_V, c)`: as long as the
tracked bounds hold (the gap `3/32` and the masses at alive nodes, the exit node included; the
comparisons and the envelope at nodes in the guard), the leg stays alive and in the guard with the
margin of `innerGuard` outside conditional probability `2V^{−D}`. -/
theorem leg_exit (aH D κm κp mlo mhi b B Cinit C₀ Cε : ℝ) (Rst : ℝ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B)
    (hC : 2 ≤ Cinit) (hC₀ : 5 < C₀) (hCε : 0 < Cε) (hRst : ∀ w, 1 ≤ Rst w) :
    ∃ Hc : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) ∧
    ∃ (Dj : ℕ → ℝ → ℝ) (KV₀ : ℝ), ∀ KV : ℝ, KV₀ ≤ KV →
    ∀ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j) →
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 600 ≤ k → ∃ δn : ℝ, 0 < δn ∧ δn ≤ 1 ∧ ∀ H120p : ℝ, 0 ≤ H120p →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧
    ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk : ℝ, 0 < δk → δk ≤ δk0 →
    ∃ lamOp D1 lamA : ℝ, 0 < lamOp ∧ lamOp ≤ 1 ∧ 0 < lamA ∧ lamA * D1 ≤ Real.log 2 ∧
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ Cin : ℝ, ∃ Ap0 : ℝ, ∀ Ap : ℝ, Ap0 ≤ Ap →
    ∀ H : ℝ, A0 + Ap + 1 ≤ H →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i : ℝ)
      (N : ℕ) (Gs : ℕ → Spatial.CellGrid l) (env : ℕ → ℝ)
      (Trk : ℕ → GridSpace (Site l) n Ωs → Prop) (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r ⟨1 / 8, c, H, KV, c⟩ aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.k₀ + N ≤ n →
      r.t N ≤ pVol l / 100 → 1 / r.γ ≤ l → r.t 0 = i → Real.log (1 / r.γ) ≤ i →
      (∀ j, (Gs j).Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)) ∧
        ∀ I, IsRect (cellSet (Gs j) I)) →
      (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) i s) →
      (∀ j ≤ N, env j ≤ (l : ℝ) ^ 2 / 4) → MeasurableSet[gridPast r.k₀] A →
      (∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Trk j ω}) →
      (∀ ω ∈ A, (r.st ω 0).2 ∈ r.guard ω r.k₀ ∧
        NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω 0) i i (Gs 0) C₀
          {0, 60, 120} Hc (Function.update Hp 120 H120p) (env 0) ∧
        (∀ j ∈ ({0, 60, 120} : Finset ℕ),
          (r.dat ω 0).J j ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) i i / 4) ∧
        (∀ mm ∈ ({k, 4 * k} : Finset ℕ),
          (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw mm i ^ (4 * mm) *
            (r.dat ω 0).J (2 * mm) ≤ 1 / 10 ^ 12) ∧
        InitCells (legSched k δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω 0) i (Gs 0) Cin) →
      (∀ ω, ∀ j ≤ N, Trk j ω → (r.st ω j).1 = true →
        OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) (3 / 32) ∧
        (∀ G' : Spatial.CellGrid l,
          G'.Comparable κm κp (Spatial.ellAt (1 / r.γ) (r.t j)) →
          ∀ I, G'.cellMass (r.dat ω j).mass I ≤ mhi) ∧
        ((r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
          LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j)) (Gs j) κm κp mlo mhi b B Cε Rst
            W ∧ ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ env j)) →
      gridMeasure P (A ∩ {ω | ∃ j ≤ N, (∀ i ≤ j, Trk i ω) ∧
        ¬ ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ innerGuard r ω (r.k₀ + j))}) ≤
        ENNReal.ofReal (2 * ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A := by
  classical
  obtain ⟨Hc, hHc, Dj, hrec⟩ := leg_recovery_all' aH D κm κp mlo mhi b B Cinit C₀ Cε Rst hD hκ hm
    hb hC hC₀ hCε hRst
  have hmhi : 0 ≤ mhi := by linarith only [hm.1, hm.2]
  refine ⟨Hc, hHc, Dj, max 1 (144 * mhi), fun KV hKV Hp hHp => ?_⟩
  have hKVm : 144 * mhi ≤ KV := (le_max_right _ _).trans hKV
  have hKV1 : 1 ≤ KV := (le_max_left _ _).trans hKV
  have hHp0 : 0 ≤ Hp 0 := hHp 0 (by simp)
  have hHp60 : 0 ≤ Hp 60 := hHp 60 (by simp)
  set S : ℝ := max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60)) with hS_def
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSH : Hc 0 + Hp 0 + (Hc 60 + Hp 60) ≤ S := le_max_right _ _
  refine ⟨max (8 * S) (2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) *
    Real.sqrt (KV / 2 * (2 * S)))), le_max_of_le_left (by linarith only [hS1]), fun c hc => ?_⟩
  have hc1 : 8 * S ≤ c := (le_max_left _ _).trans hc
  have hc2 := (le_max_right _ _).trans hc
  have hc0 : 1 ≤ c := by linarith only [hc1, hS1]
  -- the constants of the recovery at the guard `(1/8, c, ·, K_V, c)`
  obtain ⟨k₀, hrec⟩ := hrec Hp hHp (1 / 8) c KV c (by norm_num) (by norm_num) hc0
  refine ⟨k₀, fun k hk hk600 => ?_⟩
  obtain ⟨δn, hδn0, hδn1, hrec⟩ := hrec k hk hk600
  refine ⟨δn, hδn0, hδn1, fun H120p hH120p => ?_⟩
  obtain ⟨W, hW1, hWpos, δk0, hδk0, hrec⟩ := hrec H120p hH120p
  refine ⟨W, hW1, hWpos, δk0, hδk0, fun δk hδk hδkle => ?_⟩
  obtain ⟨lamOp, D1, lamA, hl0, hl1, hlA, hlAD, A0, hA0, hrec⟩ := hrec δk hδk hδkle
  refine ⟨lamOp, D1, lamA, hl0, hl1, hlA, hlAD, A0, hA0, fun Cin => ?_⟩
  obtain ⟨Ap0, hrec⟩ := hrec Cin
  refine ⟨max 0 Ap0, fun Ap hAp H hH => ?_⟩
  have hAp0 : 0 ≤ Ap := (le_max_left _ _).trans hAp
  obtain ⟨cv, hcv, AF₁, hrec⟩ := hrec Ap ((le_max_right _ _).trans hAp) ⟨1 / 8, c, H, KV, c⟩
    rfl rfl rfl rfl (by change 1 ≤ H; linarith only [hH, hAp0, hA0])
  obtain ⟨AF₂, hSC⟩ := uniform_stepCarry (1 / 8) (by norm_num) aH 30 0
  obtain ⟨AF₃, hOS⟩ := highClosure_overshoot (1 / 8) (by norm_num) aH ((A0 + Ap) ^ 2)
  obtain ⟨AF₄, hRA⟩ := flow_rootAlong ⟨1 / 8, c, H, KV, c⟩ (by norm_num) (by norm_num) aH
  refine ⟨min cv (1 / 32), lt_min hcv (by norm_num), max AF₁ (max AF₂ (max AF₃ AF₄)),
    fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨N₁, hrec⟩ := hrec AF hAF.1
  obtain ⟨N₂, hSC⟩ := hSC AF hAF.2.1
  obtain ⟨N₃, hOS⟩ := hOS AF hAF.2.2.1
  obtain ⟨N₄, hRA⟩ := hRA AF hAF.2.2.2
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro l _ n Ωs _ P _ r Ng i N Gs env Trk A hRH hvol hNn htN hγl ht0 hlogi hGs hcompat henv hAm
    hTrk hstart htrack
  obtain ⟨hgp, hbase, hz, hbm, hsz, hE, hgn⟩ := id hRH
  obtain ⟨hγ, hγ1, hγV, hNg, hlN, hmesh, hx1, hx, hxN⟩ := hsz
  simp only [max_le_iff] at hNg
  have hsz' : ∀ N', N' ≤ Ng → GridSizes l r.γ r.g Ng r.x N' AF D := fun N' h =>
    ⟨hγ, hγ1, hγV, h, hlN, hmesh, hx1, hx, hxN⟩
  -- the sizes: `𝔪 ≥ 32`, hence `l ≥ 32`
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    linarith only [Real.log_nonneg hV1]
  have hl32 : (32 : ℝ) ≤ l := by
    have h1 : 1 ≤ 1 / 32 / r.γ := hp1.trans (hvol.trans
      (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le))
    have h2 : 1 / 32 / r.γ = 1 / 32 * (1 / r.γ) := by ring
    linarith only [h1, h2, hγl]
  have hV1024 : (1024 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith only [hl32]
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hvol' : pVol l ≤ cv / r.γ :=
    hvol.trans (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le)
  have he : 2 * Ng ^ (-(9 / 2 : ℝ)) ≤ 1 := by
    have h1 : Ng ^ (-(9 / 2) : ℝ) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : Ng⁻¹ ≤ 1 / 1024 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hV1024.trans hlN)
    linarith only [h1, h2]
  have he0 : 0 ≤ 2 * Ng ^ (-(9 / 2 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith only [hNg1]) _)
  have hti : ∀ j, i ≤ r.t j := fun j => by
    rw [← ht0]
    exact chain_time_mono r.g (by omega)
  have htp : ∀ j ≤ N, r.t j ≤ pVol l / 100 := fun j hj =>
    (chain_time_mono r.g (by omega)).trans htN
  have hvolj : ∀ j ≤ N, _ := fun j hj =>
    legExit_volume (l := l) hγ hl32 (hlogi.trans (hti j)) (htp j hj)
  have hcnn : ∀ ω j a, 0 ≤ (r.dat ω j).mass a := fun ω j a =>
    legExit_mass_nonneg (r.H0 ω) r.E hγ _ a
  have hsub : ∀ ω k', innerGuard r ω k' ⊆ r.guard ω k' := fun ω k' =>
    innerGuard_subset r hbase.2 hγ (by rw [hgp]; norm_num)
      (by rw [hgp]; change 0 ≤ c; linarith only [hc0])
      (by rw [hgp]; change 1 ≤ H; linarith only [hH, hAp0, hA0])
      (by rw [hgp]; change 0 ≤ KV; linarith only [hKV1])
      (by rw [hgp]; change 0 ≤ c; linarith only [hc0]) ω k'
  -- the first node up to `N` that is not alive, not in the guard, or not tracked
  set bad : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ¬ (((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω) with hbad_def
  set τ : GridSpace (Site l) n Ωs → ℕ := firstBad bad N with hτ_def
  have hτN : ∀ ω, τ ω ≤ N := fun ω => firstBad_le bad N ω
  have hτlt : ∀ ω j, j < τ ω → ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
      Trk j ω := by
    intro ω j hj
    by_contra hc'
    exact absurd ((firstBad_le_iff bad N ω j).2
      (Or.inr ⟨j, le_rfl, (hj.trans_le (hτN ω)).le, hc'⟩)) (not_le.2 hj)
  have hltτ : ∀ ω j, j < N → (∀ i' ≤ j, ¬ bad i' ω) → j < τ ω := by
    intro ω j hj hb'
    by_contra hc'
    rcases (firstBad_le_iff bad N ω j).1 (not_lt.1 hc') with h | ⟨i', hi', -, hbi⟩
    · omega
    · exact hb' i' hi' hbi
  have hτstop : r.IsStop τ := by
    refine ⟨fun j => firstBad_measurable gridPast gridPast_mono bad N r.k₀ (fun j' => ?_) j,
      fun ω => by have := hτN ω; omega⟩
    exact ((unifLegGood_aliveGuard_meas r _ aH Ng _ AF D hRH j').inter (hTrk j')).compl
  -- the node tests before `τ` and the future draws
  have hNT := hrec l n Ωs P r Ng i τ Gs env A ⟨hgp, hbase, hz, hbm, hsz' N₁ hNg.1, hE, hgn⟩ hvol'
    hτstop (fun ω j hj => (hτlt ω j hj).1) ht0 hlogi hGs hcompat hAm
    (fun ω hω => (hstart ω hω).2)
    (fun ω _ j hj => by
      obtain ⟨⟨hal, hgd⟩, hT⟩ := hτlt ω j hj
      exact (htrack ω j (hj.trans_le (hτN ω)).le hT hal).2.2 hgd)
  have hFut := continuationTheoremSteps_future P r.k₀ N hNg1
    (le_max_of_le_left (by linarith only [hD])) hx A hAm
  refine legExit_prob hV1 hlN hD.le (le_max_of_le_left (by linarith only)) hNT hFut ?_
  intro ω hω hbadω
  by_contra hno
  rw [not_or] at hno
  obtain ⟨n1, n2⟩ := hno
  have gNT : ∀ j < τ ω, NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω j) (r.t j)
      i (Gs j) C₀ {0, 60, 120} Hc (Function.update Hp 120 H120p) (env j) := fun j hj => by
    by_contra hc'
    exact n1 ⟨j, hj, hc'⟩
  have gDr : ∀ m < N, ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x := fun m hm' => by
    by_contra hc'
    exact n2 ⟨m, hm', hc'⟩
  -- the first node at which the assertion fails
  have hex : ∃ j, j ≤ N ∧ (∀ i ≤ j, Trk i ω) ∧
      ¬ ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ innerGuard r ω (r.k₀ + j)) := hbadω
  obtain ⟨hjN, hjT, hjbad⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (r.st ω m).1 = true ∧
      (r.st ω m).2 ∈ innerGuard r ω (r.k₀ + m) := fun m hm' => by
    by_contra hc'
    exact Nat.find_min hex hm' ⟨by omega, fun i' hi' => hjT i' (by omega), hc'⟩
  generalize Nat.find hex = j at hjN hjT hjbad hmin
  -- the bounds at that node
  have hnode : (r.st ω j).1 = true ∧ ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      (r.dat ω j).J 0 + (r.dat ω j).J 60 ≤ 2 * S ∧
      GlobalNorm (r.dat ω j) ((A0 + Ap) ^ 2 + 2 * Ng ^ (-(9 / 2 : ℝ))) ∧
      ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ (l : ℝ) ^ 2 / 2 := by
    rcases j with _ | m
    · obtain ⟨hg0, hN0, -⟩ := hstart ω hω
      obtain ⟨hJ0, hG0⟩ := legExit_tests (by linarith only [hA0]) hAp0 hlA.le le_rfl hHp0 hHp60
        (hcnn ω 0) hN0
      refine ⟨rfl, hg0.1, by linarith only [hJ0, hSH, hS1],
        continuationTheoremSteps_globalNorm_mono hG0 (by linarith only [he0]) (hcnn ω 0),
        fun a => (hN0.2.2.2 a).trans ?_⟩
      have := henv 0 (Nat.zero_le _)
      linarith only [this, hV1]
    · have hg : ∀ i' ≤ m, (r.st ω i').1 = true ∧ (r.st ω i').2 ∈ r.guard ω (r.k₀ + i') :=
        fun i' hi' => ⟨(hmin i' (by omega)).1, hsub ω _ (hmin i' (by omega)).2⟩
      have hmτ : m < τ ω := hltτ ω m (by omega) fun i' hi' =>
        not_not.2 ⟨hg i' hi', hjT i' (by omega)⟩
      obtain ⟨hal, hgd⟩ := hg m le_rfl
      have hN := gNT m hmτ
      obtain ⟨hJ0, hG0⟩ := legExit_tests (by linarith only [hA0]) hAp0 hlA.le (hti m) hHp0 hHp60
        (hcnn ω m) hN
      have hal' : (r.st ω (m + 1)).1 = true := by
        unfold Run.st
        rw [Spatial.empiricalStep_move _ _ _ _ _ _ ω m ⟨hal, hgd⟩ (gDr m (by omega))]
      have h00 : 0 ≤ r.t 0 := chain_time_nonneg r.g _
      have hq : r.gp.q = 1 / 8 := by rw [hgp]
      have hgapm : OpNormLe (analyticQ (r.dat ω m).G (r.dat ω m).β) (1 / 8) := by
        have := hgd.2.1.1
        rw [hq] at this
        exact this
      have hcapm : LogCapLe (r.dat ω m) (Real.log ((l : ℝ) ^ 2 / 4)) :=
        legExit_cap hγ hl32 (hvolj m (by omega)).2 hgapm fun a =>
          (hN.2.2.2 a).trans (henv m (by omega))
      have hlp : Real.log ((l : ℝ) ^ 2 / 4) ≤ pVol l := by
        have : Real.log ((l : ℝ) ^ 2 / 4) ≤ Real.log ((l : ℝ) ^ 2) :=
          Real.log_le_log (by linarith only [hV1]) (by linarith only [hV1])
        unfold pVol
        linarith only [this]
      obtain ⟨s1, -, s3, -⟩ := hSC l n Ωs r Ng N₂ D ω m hNg.2.1 (hsz' N₂ hNg.2.1) hE hq (hbm ω)
        hgn hgd _ hlp hcapm
      refine ⟨hal', (hRA l n Ωs r Ng D ω m (hsz' N₄ hNg.2.2.2) hE hgp (hbm ω) h00 hgn hal').1,
        s3 S hS1 (hJ0.trans hSH), hOS l n Ωs r Ng D ω m _ (hsz' N₃ hNg.2.2.1) hE hq (hbm ω) h00
          hgn hal' (sq_nonneg _) le_rfl hG0, fun a => ?_⟩
      have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans (s1 a a a))
      rw [Real.exp_add, Real.exp_log (by linarith only [hV1]), Real.exp_log two_pos] at h1
      linarith only [h1]
  obtain ⟨hal, hdom, hJ, hGN, hF⟩ := hnode
  obtain ⟨hgap, hmass, -⟩ := htrack ω j hjN (hjT j le_rfl) hal
  have hell0 : 0 ≤ Spatial.ellAt (1 / r.γ) (r.t j) :=
    zero_le_one.trans (i9_ell_one hγ hγ1 (chain_time_nonneg r.g _))
  exact hjbad ⟨hal, legExit_inner r ω j (Gs j) hgp hγ hγ1 (hbase.2 ω) hdom hgap hmhi (hGs j).1
    (hmass (Gs j) (i9_comp_mono (Gs j) hell0 (by linarith only [hκ.2.1])
      (by linarith only [hκ.2.2]) (hGs j).1)) hKVm hJ (by linarith only [hS1]) hc1 hc2 hGN he
    (by linarith only [hA0, hAp0]) hH hF (hvolj j hjN).1⟩

end Anderson2D.Inner

end

end
