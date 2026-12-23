module

public import Anderson2D.Growth.LocalEntries
public import Anderson2D.Growth.SmoothTrace
public import Anderson2D.Growth.Increment
public import Anderson2D.Growth.Exterior
public import Anderson2D.Growth.Jump
public import Anderson2D.Growth.Plateau
public import Anderson2D.Resp.Sources

/-!
# The growth of a separated patch

(32.3) [growth:required] and (32.12) [growth:final], with the sums (32.13) [growth:central] and
(32.14) [growth:transition], and the passage from §30 to §32.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss Anderson2D.Resp
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-- The arithmetic of the bridge. For fixed `E = C_ent`, `X = C_X`, `L = 1 + log c_K`, the
constants `η, C_a` of (30.1), the charge `a` and the exponents `A, A_diam` there are a ratio `R_r`
and a bound `g` for `√γ` with which the scale conditions of (30.1) hold at the restart time `t'`
in `[η₁s/2, η₁s]`, `η₁ = min(η, 1/2)`. `lK` stands for `log K`, `G` for `√γ`. -/
theorem bridge_rows {E X L Ca η a A Ad : ℝ} (hE : 1 ≤ E) (hX : 1 ≤ X) (hL : 1 ≤ L) (hCa : 0 < Ca)
    (hη : 0 < η) (ha : 0 < a) (hA : 0 ≤ A) (hAd : 0 ≤ Ad) :
    ∃ Rr g : ℝ, 1 ≤ Rr ∧ 0 < g ∧ ∀ i Lam s lK G : ℝ, 0 ≤ i → 1 ≤ Lam → Rr * i ≤ s → Rr * Lam ≤ s →
      0 ≤ G → G ≤ g → lK ≤ L * Lam →
      (2 / min η (1 / 2) ≤ s ∧ i ≤ min η (1 / 2) * s) ∧
      ∀ t' : ℝ, min η (1 / 2) / 2 * s ≤ t' → t' ≤ min η (1 / 2) * s →
        -- (H1)
        Ca * G ≤ a ∧ Ca ≤ a ^ 2 * s ∧
        -- (H2)
        t' ≤ η * s ∧ Real.log 2 + Ad * Lam + 12 * i ≤ η * s ∧
        -- (H3)
        A * Lam + lK ≤ η * a * s ∧
        (∀ t : ℝ, i ≤ t → t ≤ s → E * (1 + i + Lam) + X * (√(t - i) + (t - i) * G) ≤ η * a * s) ∧
        -- (H4)
        203 * lK ≤ t' ∧
        -- the start of the node bounds, and the envelope at the restart
        203 * i ≤ t' ∧ E * (1 + i + Lam) + X * (√(t' - i) + (t' - i) * G) ≤ 2 * t' := by
  have hE0 : 0 < E := by linarith
  have hX0 : 0 < X := by linarith
  set η₁ := min η (1 / 2) with hη₁
  have hη1 : 0 < η₁ := lt_min hη (by norm_num)
  have hη1η : η₁ ≤ η := min_le_left _ _
  have hηa : 0 < η₁ * a := by positivity
  -- the ratio: the sum of the lower bounds of the rows
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = 1 + 2 / η₁ + Ca / a ^ 2 + (Ad + 13) / η₁ + 12 * E / η₁ +
      8 * X ^ 2 / η₁ + (A + L) / (η₁ * a) + 12 * E / (η₁ * a) + (4 * X / (η₁ * a)) ^ 2 +
      406 * L / η₁ + 406 / η₁ := ⟨_, rfl⟩
  have q1 : 0 ≤ 2 / η₁ := by positivity
  have q2 : 0 ≤ Ca / a ^ 2 := by positivity
  have q3 : 0 ≤ (Ad + 13) / η₁ := by positivity
  have q4 : 0 ≤ 12 * E / η₁ := by positivity
  have q5 : 0 ≤ 8 * X ^ 2 / η₁ := by positivity
  have q6 : 0 ≤ (A + L) / (η₁ * a) := by positivity
  have q7 : 0 ≤ 12 * E / (η₁ * a) := by positivity
  have q8 : 0 ≤ (4 * X / (η₁ * a)) ^ 2 := by positivity
  have q9 : 0 ≤ 406 * L / η₁ := by positivity
  have q10 : 0 ≤ 406 / η₁ := by positivity
  have hRr1 : 1 ≤ Rr := by linarith
  have hRr0 : 0 < Rr := by linarith
  refine ⟨Rr, min (a / Ca) (min (1 / (2 * X)) (η₁ * a / (4 * X))), hRr1, by positivity, ?_⟩
  intro i Λ s lK G hi0 hΛ hi hLam hG hGg hlK
  have hsg1 : G ≤ a / Ca := hGg.trans (min_le_left _ _)
  have hsg2 : G ≤ 1 / (2 * X) := hGg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsg3 : G ≤ η₁ * a / (4 * X) := hGg.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the common unit `q = s / R_r`, above `1`, `i`, `Λ`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = s / Rr := ⟨_, rfl⟩
  have hqΛ : Λ ≤ q := by rw [hq, le_div_iff₀ hRr0]; linarith
  have hqi : i ≤ q := by rw [hq, le_div_iff₀ hRr0]; linarith
  have hq1 : 1 ≤ q := hΛ.trans hqΛ
  have hq0 : 0 < q := by linarith
  have hsq : s = Rr * q := by rw [hq]; field_simp
  have hs0 : 0 < s := by rw [hsq]; positivity
  have hdiv : ∀ c d : ℝ, 0 < d → c / d ≤ Rr → c * q ≤ d * s := fun c d hd h => by
    rw [div_le_iff₀ hd] at h
    have := mul_le_mul_of_nonneg_right h hq0.le
    rw [hsq]
    linarith
  have r1 := hdiv 2 η₁ hη1 (by linarith)
  have r2 := hdiv Ca (a ^ 2) (by positivity) (by linarith)
  have r3 := hdiv (Ad + 13) η₁ hη1 (by linarith)
  have r4 := hdiv (12 * E) η₁ hη1 (by linarith)
  have r5 := hdiv (8 * X ^ 2) η₁ hη1 (by linarith)
  have r6 := hdiv (A + L) (η₁ * a) hηa (by linarith)
  have r7 := hdiv (12 * E) (η₁ * a) hηa (by linarith)
  have r8 : (4 * X / (η₁ * a)) ^ 2 ≤ s := by
    have h1 : (4 * X / (η₁ * a)) ^ 2 ≤ Rr := by linarith
    rw [hsq]
    exact h1.trans (le_mul_of_one_le_right hRr0.le hq1)
  have r9 := hdiv (406 * L) η₁ hη1 (by linarith)
  have r10 := hdiv 406 η₁ hη1 (by linarith)
  clear hRr q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 hdiv hsq hq
  have hEq : 0 ≤ E * q := by positivity
  -- the entry terms `E(1 + i + Λ) ≤ 3Eq`
  have hent : E * (1 + i + Λ) ≤ 3 * (E * q) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + i + Λ ≤ 3 * q) hE0.le
    linarith
  have hηs : η₁ * s ≤ η * s := mul_le_mul_of_nonneg_right hη1η hs0.le
  have hηas : η₁ * a * s ≤ η * a * s := by gcongr
  refine ⟨⟨by rw [div_le_iff₀ hη1]; linarith, by linarith⟩, fun T' htj htj' => ?_⟩
  have hT'0 : 0 < T' := lt_of_lt_of_le (by positivity) htj
  refine ⟨?_, ?_, htj'.trans hηs, ?_, ?_, fun t hit hts => ?_, ?_, by linarith, ?_⟩
  · -- (H1): `C_a√γ ≤ a'`
    rw [le_div_iff₀ hCa] at hsg1
    linarith
  · -- (H1): `C_a ≤ a'²s`
    exact (le_mul_of_one_le_right hCa.le hq1).trans r2
  · -- (H2): the diameter
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : Ad * Λ ≤ Ad * q := mul_le_mul_of_nonneg_left hqΛ hAd
    linarith
  · -- (H3): the size of the patch
    have h1 : (A + L) * Λ ≤ (A + L) * q := mul_le_mul_of_nonneg_left hqΛ (by linarith)
    linarith
  · -- (H3): the entry logarithms up to the end of the leg
    have h1 : 4 * X / (η₁ * a) ≤ √s := Real.le_sqrt_of_sq_le r8
    have h2 : √s * √s = s := Real.mul_self_sqrt hs0.le
    have h3 : √(t - i) ≤ √s := Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hηa] at h1
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg s)
    have h4' : √s * (η₁ * a) * √s = η₁ * a * s := by
      linear_combination (η₁ * a) * h2
    rw [le_div_iff₀ (by positivity)] at hsg3
    have h5 : (t - i) * G ≤ s * G := mul_le_mul_of_nonneg_right (by linarith) hG
    have h6 := mul_le_mul_of_nonneg_right hsg3 hs0.le
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h3 h5) hX0.le
    linarith
  · -- (H4): `203 log K ≤ t'`
    have h1 : L * Λ ≤ L * q := mul_le_mul_of_nonneg_left hqΛ (by linarith)
    linarith
  · -- the envelope at the restart
    have h0 : 4 * X ^ 2 ≤ T' := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ 8 * X ^ 2) hq1
      linarith
    have h1 : 2 * X ≤ √T' := Real.le_sqrt_of_sq_le (by linarith)
    have h2 : √T' * √T' = T' := Real.mul_self_sqrt hT'0.le
    have h3 : √(T' - i) ≤ √T' := Real.sqrt_le_sqrt (by linarith)
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg T')
    rw [le_div_iff₀ (by positivity)] at hsg2
    have h5 : (T' - i) * G ≤ T' * G := mul_le_mul_of_nonneg_right (by linarith) hG
    have h6 := mul_le_mul_of_nonneg_right hsg2 hT'0.le
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h3 h5) hX0.le
    linarith

/-- The final form of (30.1) in §32 from the final form of (30.1) in §30 and the adapted stop. -/
theorem lowE1_of_resp
    (hS : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D) (hP : PlateauStopStmt)
    (pr : GrowPar) (hpr : pr.OK) (Amax : ℝ) (hAm : 1 ≤ Amax) (D : ℝ) (hD : 0 < D) :
    LowE1Stmt pr Amax D := by
  obtain ⟨cs, η, Ca, amax, cS, hcs, -, hη, hCa, ham, -, hcS, AF1, HS⟩ :=
    hS (pr.resp Amax) D (pr.resp_OK hpr hAm) hD
  have hE1 : 1 ≤ pr.Cent := hpr.2.2.2.2.2.2.2.2.1
  have hX1 : 1 ≤ pr.CX := hpr.2.2.2.2.2.2.2.2.2.1
  have hcK : 1 ≤ pr.cK := hpr.2.2.2.2.2.2.2.2.2.2.2.2
  set E := pr.Cent with hEd
  set X := pr.CX with hXd
  have hE0 : 0 < E := by linarith
  have hX0 : 0 < X := by linarith
  have hCa0 : 0 < Ca := by linarith
  set L := 1 + Real.log pr.cK with hL
  have hL1 : 1 ≤ L := by linarith [Real.log_nonneg hcK]
  set η₁ := min η (1 / 2) with hη₁
  have hη1 : 0 < η₁ := lt_min hη (by norm_num)
  have hη1h : η₁ ≤ 1 / 2 := min_le_right _ _
  refine ⟨amax, ham, fun a ha haM => ⟨cs * a, by positivity, fun A Ad hA hAd => ?_⟩⟩
  obtain ⟨Rr, g, hRr1, hg0, hrows⟩ := bridge_rows hE1 hX1 hL1 hCa0 hη ha hA hAd
  refine ⟨Rr, hRr1, min cS (g ^ 2), by positivity, max AF1 0, fun AF hAF => ?_⟩
  obtain ⟨N0, HS⟩ := HS AF ((le_max_left _ _).trans hAF)
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng M sc Gs je F' B hR hMK hp hjn hi hLam hsp hv hk hA' hF hB
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hNg1 : 1 ≤ Ng := by
    have h1 := hR.2.2.2.2.1.2.2.2.2.1
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    nlinarith
  have hmesh : r.g.mesh ≤ 1 :=
    hR.2.2.2.2.1.2.2.2.2.2.1.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hmono : Monotone r.t := fun a b hab =>
    r.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (by omega)))
  obtain ⟨hΛ, -, hKM⟩ := hMK
  set K := 1 / r.γ with hK
  have hK0 : 0 < K := one_div_pos.2 hγ
  set Λ := Real.log M with hΛd
  set s := r.t je with hs
  set i := r.t 0 with hid
  have hi0 : 0 ≤ i := chain_time_nonneg _ _
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  -- `log K ≤ LΛ`
  have hlogK : Real.log K ≤ L * Λ := by
    have h1 : Real.log K ≤ Real.log pr.cK + Λ := by
      rw [hΛd, ← Real.log_mul (by linarith) hM0.ne']
      exact Real.log_le_log hK0 hKM
    have := Real.log_nonneg hcK
    nlinarith
  -- the volume: `√γ ≤ g`
  have hsg : √r.γ ≤ g := by
    have hp1 : 1 ≤ pVol l := by
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
      unfold pVol
      linarith [Real.log_nonneg (one_le_pow₀ hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2)]
    have h1 : r.γ ≤ min cS (g ^ 2) := by
      have h2 := hp1.trans hp
      rw [hK, mul_one_div, le_div_iff₀ hγ, one_mul] at h2
      exact h2
    exact (Real.sqrt_le_sqrt (h1.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq hg0.le)
  obtain ⟨⟨hs2, his⟩, hrows⟩ := hrows i Λ s (Real.log K) (√r.γ) hi0 hΛ hi hLam
    (Real.sqrt_nonneg _) hsg hlogK
  -- the restart node
  obtain ⟨j', -, hj'e, htj, htj'⟩ := node_exists r.g r.k₀ 0 je hη1 hη1h (Nat.zero_le _) hmesh
    hs2 his
  change η₁ / 2 * s ≤ r.t j' at htj
  change r.t j' ≤ η₁ * s at htj'
  set T' := r.t j' with hT'
  -- the rows (H1)-(H4), the start of the node bounds and the envelope at the restart
  obtain ⟨H1a, H1b, H2a, H2b, H3a, H3b, H4, hNode, hEnv⟩ := hrows T' htj htj'
  -- the adapted stop
  obtain ⟨τ, hτ, hal, hsb, hτm, hfull⟩ := hP pr Amax hpr hAm l n Ωs r Ng N0 AF D sc Gs j' je hR
    hjn hv hk hA'
  -- the event at the restart
  set good : Finset (Site l) → Prop := fun S => (S.card : ℝ) ≤ M ^ A ∧
    ∀ x ∈ S, ∀ z ∈ S, (torusDist x z : ℝ) ≤ M ^ Ad * Real.exp (12 * i) with hgd
  have hpast : (gridPast r.k₀ : MeasurableSpace (GridSpace (Site l) n Ωs)) ≤
      gridPast (r.k₀ + j') := gridPast_mono (Nat.le_add_right _ _)
  have hFm : MeasurableSet[gridPast (r.k₀ + j')] {ω | good (F' ω)} := by
    have e : {ω | good (F' ω)} = ⋃ S ∈ {S | good S}, {ω | F' ω = S} := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.biUnion (Set.toFinite _).countable fun S _ => hpast _ (hF S)
  set A₀ := B ∩ {ω | good (F' ω)} ∩ {ω | j' < τ ω ∧ EnvLe (r.dat ω j') (2 * T') 0} with hA₀
  have hA₀m : MeasurableSet[gridPast (r.k₀ + j')] A₀ := ((hpast _ hB).inter hFm).inter hτm
  have hRI : RunInput (pr.resp Amax) D cS Ng N0 AF r τ j' Gs A₀ :=
    ⟨hR, hp.trans (by
      rw [hK, mul_one_div]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hγ.le), hτ, hal, H4, hA₀m,
      fun ω hω => hω.2, hsb⟩
  have hPatch : ∀ ω ∈ A₀, PatchOK r.γ s a η (F' ω) := by
    rintro ω ⟨⟨-, hc, hd⟩, -⟩
    refine ⟨fun x hx z hz => ?_, ?_⟩
    · refine le_trans ?_ H2b
      have h1 : (1 : ℝ) ≤ M ^ Ad * Real.exp (12 * i) := by
        have hM1 : 1 ≤ M := by
          by_contra h
          push Not at h
          linarith [Real.log_nonpos hM0.le h.le]
        exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hAd)
          (Real.one_le_exp (by positivity))
      have h2 : 1 + (torusDist x z : ℝ) ≤ 2 * (M ^ Ad * Real.exp (12 * i)) := by
        linarith [hd x hx z hz]
      refine (Real.log_le_log (by positivity) h2).trans_eq ?_
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hM0, Real.log_exp]
      ring
    · refine le_trans (add_le_add ?_ le_rfl) H3a
      rcases Nat.eq_zero_or_pos (F' ω).card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        positivity
      · rw [hΛd, ← Real.log_rpow hM0]
        exact Real.log_le_log (by exact_mod_cast h) hc
  have key := HS l n Ωs P r Ng τ j' je Gs A₀ a F' hRI ⟨hj'e, H1a, haM, H1b, H2a⟩
    (fun U => hpast _ (hF U)) hPatch
  have hA₀B : A₀ ⊆ B := fun ω hω => hω.1.1
  -- the conclusion
  unfold CondFail at key ⊢
  refine (measure_mono ?_).trans (key.trans (mul_le_mul_right (measure_mono hA₀B) _))
  rintro ω ⟨hωB, hgood, hnodes, hc, hd, hsv⟩
  obtain ⟨hτe, henv⟩ := hfull ω Λ (by linarith) hj'e hNode hEnv hgood hnodes
  refine ⟨⟨⟨hωB, hc, hd⟩, by omega, henv⟩, by omega, fun j hj _ => ?_, fun hle => ?_⟩
  · exact fun x x' z => ((hgood j hj).2.2 x x' z).trans
      (Real.exp_le_exp.2 (H3b _ (hmono (Nat.zero_le j)) (hmono hj)))
  · refine absurd hsv (not_lt.2 ?_)
    rw [hK, mul_one_div]
    exact hle

/-- `D^x = e^{xΛ/10000}` for `D = M^{.0001}` and `Λ = log M`. -/
private theorem growth_budget_dq {M : ℝ} (hM : 0 < M) (x : ℝ) :
    Dq M ^ x = Real.exp (Real.log M * x / 10000) := by
  unfold Dq
  rw [← Real.rpow_mul hM.le, Real.rpow_def_of_pos hM]
  congr 1
  ring

/-- `M D^x = e^{Λ(1 + x/10000)}`. -/
private theorem growth_budget_mul_dq {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * Dq M ^ x = Real.exp (Real.log M * (1 + x / 10000)) := by
  rw [growth_budget_dq hM, show Real.log M * (1 + x / 10000) =
    Real.log M + Real.log M * x / 10000 by ring, Real.exp_add, Real.exp_log hM]

/-- `M² D^x = e^{Λ(2 + x/10000)}`. -/
private theorem growth_budget_sq_dq {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M ^ 2 * Dq M ^ x = Real.exp (Real.log M * (2 + x / 10000)) := by
  rw [sq, mul_assoc, growth_budget_mul_dq hM, show Real.log M * (2 + x / 10000) =
    Real.log M + Real.log M * (1 + x / 10000) by ring, Real.exp_add _ (_ * _),
    Real.exp_log hM]

/-- (32.13) [growth:central]: the rank cost in the central region. -/
private theorem growth_budget_central {Cc C1 Rs K p M : ℝ} {T : ℕ → ℝ} {m : ℕ → ℕ} {ell : ℕ}
    (hCc : 1 ≤ Cc) (hC1 : 2 ≤ C1) (hRs : 2 ≤ Rs) (hM : 0 < M) (hL : 1 ≤ Real.log M) (hK : 0 ≤ K)
    (hsc : GrowthSched C1 Rs (C1 * Rs) 1 1 K p M T ell)
    (hreg : CentralRegion Cc C1 Rs K M T m ell) :
    rankCost K M T m ell ≤ 2 * Cc ^ 2 * C1 ^ 2 * Rs ^ 2 * Real.log M *
      Real.exp (Real.log M * (2 - 74 / 10 ^ 9)) := by
  have hTlog := sched_log_le hC1 hRs hL hsc
  obtain ⟨-, -, hT2, -, hlen, hsq, -⟩ := hsc
  obtain ⟨-, hKc, hT, -, -, -, hm1, hm⟩ := hreg
  set L := Real.log M with hLd
  set μ := M * Dq M ^ (-0.00074 : ℝ) with hμ
  have hμ0 : 0 < μ := mul_pos hM (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _)
  have hMμ : M * μ = Real.exp (L * (2 - 74 / 10 ^ 9)) := by
    rw [hμ, ← mul_assoc, ← sq, growth_budget_sq_dq hM, ← hLd]
    congr 1
    norm_num
  have hC1L : 1 ≤ C1 * L := by nlinarith
  have hCc0 : 0 ≤ Cc := by linarith
  -- each term of the sum
  have hterm : ∀ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (L + √(T (h + 1))) ≤
      2 * Cc * C1 * Rs * L * μ := by
    intro h hh
    obtain ⟨h2, hl⟩ := Finset.mem_Ico.1 hh
    have hTh : L ≤ T h := hTlog h (by omega) hl.le
    have hTh0 : 0 ≤ T h := by linarith
    have hsT : √(T (h + 1)) ≤ T h := by
      refine Real.sqrt_le_iff.2 ⟨hTh0, ?_⟩
      have := (hsq h h2 hl).2
      rwa [one_mul] at this
    have hlam : 0 ≤ L + √(T (h + 1)) := by
      have := Real.sqrt_nonneg (T (h + 1))
      linarith
    rcases eq_or_lt_of_le h2 with rfl | h3
    · have hT2e : T 2 = C1 * L * Rs := by
        rw [hT 2 one_le_two hl, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      have h4 : L + √(T (2 + 1)) ≤ 2 * (C1 * L * Rs) := by
        have h5 : L ≤ C1 * L * Rs := by
          rw [← hT2e]
          exact hTh
        rw [hT2e] at hsT
        linarith
      calc (m (2 - 1) : ℝ) * (L + √(T (2 + 1))) ≤ (Cc * μ) * (2 * (C1 * L * Rs)) :=
            mul_le_mul hm1 h4 hlam (mul_nonneg hCc0 hμ0.le)
        _ = _ := by ring
    · have hv := hTlog (h - 1) (by omega) (by omega)
      have hv0 : 0 < T (h - 1) := by linarith
      have hstep : T h = Rs * T (h - 1) := by
        rw [hT h (by omega) hl, hT (h - 1) (by omega) (by omega),
          show h - 1 = h - 1 - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
        ring
      have h4 : L + √(T (h + 1)) ≤ 2 * (Rs * T (h - 1)) := by
        rw [← hstep]
        linarith
      have h5 := hm (h - 1) (by omega) (by omega)
      calc (m (h - 1) : ℝ) * (L + √(T (h + 1)))
          ≤ (Cc * (μ / T (h - 1))) * (2 * (Rs * T (h - 1))) :=
            mul_le_mul h5 h4 hlam (mul_nonneg hCc0 (div_nonneg hμ0.le hv0.le))
        _ = 2 * Cc * Rs * μ := by
            field_simp
        _ ≤ 2 * Cc * Rs * μ * (C1 * L) :=
            le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by linarith) (by linarith))
              hμ0.le) hC1L
        _ = _ := by ring
  have hbound0 : 0 ≤ 2 * Cc * C1 * Rs * L * μ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith)) hμ0.le
  have hsum : ∑ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (L + √(T (h + 1))) ≤
      (C1 * Rs * L) * (2 * Cc * C1 * Rs * L * μ) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul, Nat.card_Ico]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hlen) hbound0
    exact_mod_cast Nat.sub_le ell 2
  have hS0 : 0 ≤ ∑ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (L + √(T (h + 1))) :=
    Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (by linarith) (Real.sqrt_nonneg _))
  calc rankCost K M T m ell ≤ (Cc * (M / L)) * ((C1 * Rs * L) * (2 * Cc * C1 * Rs * L * μ)) :=
        mul_le_mul hKc hsum hS0 (hK.trans hKc)
    _ = 2 * Cc ^ 2 * C1 ^ 2 * Rs ^ 2 * L * (M * μ) := by
        have hL0 : L ≠ 0 := by linarith
        field_simp
    _ = _ := by rw [hMμ]

/-- (32.14) [growth:transition]: the rank cost in the transition region, with either threshold. -/
private theorem growth_budget_transition {Cc cK C1 Rs K p M : ℝ} {T : ℕ → ℝ} {m : ℕ → ℕ}
    {H ell : ℕ} (hCc : 1 ≤ Cc) (hcK : 1 ≤ cK) (hC1 : 2 ≤ C1) (hRs : 2 ≤ Rs) (hM : 0 < M)
    (hbig : 8 * (C1 * Rs) + 8 ≤ Real.log M) (hKM : K ≤ cK * M) (hpK : p ≤ K)
    (hsc : GrowthSched C1 Rs (C1 * Rs) 1 1 K p M T ell)
    (hreg : TransitionRegion Cc C1 Rs p M T m H ell) :
    rankCost K M T m ell ≤
      cK ^ 2 * C1 * Rs * (Cc * (2 * C1 * Rs + 1 + Rs + Rs * (1 + Rs * cK))) *
        Real.log M ^ 3 * Real.exp (Real.log M * (2 - 7 / 10 ^ 5)) := by
  have hC1Rs : 4 ≤ C1 * Rs := by nlinarith
  have hL1 : 1 ≤ Real.log M := by linarith
  have hTlog := sched_log_le hC1 hRs hL1 hsc
  obtain ⟨-, -, -, -, hlen, hsq, -⟩ := hsc
  obtain ⟨hH1, hHell, hell, hT, ⟨θ, hθ, hlt, hθH⟩, hlate, hm1, hm⟩ := hreg
  set L := Real.log M with hLd
  have hMe : Real.exp L = M := Real.exp_log hM
  have hL0 : 0 < L := by linarith
  have hd : ∀ x : ℝ, Dq M ^ x = Real.exp (L * x / 10000) := fun x => growth_budget_dq hM x
  have hdpos : ∀ x : ℝ, 0 < Dq M ^ x := fun x => by rw [hd]; exact Real.exp_pos _
  have hMd : ∀ x : ℝ, M * Dq M ^ x = Real.exp (L * (1 + x / 10000)) := fun x =>
    growth_budget_mul_dq hM x
  have hCc0 : 0 ≤ Cc := by linarith
  have hRs0 : 0 ≤ Rs := by linarith
  have hRscK : 1 ≤ Rs * cK := by nlinarith
  have hp0 : 0 ≤ p := by
    have h1 : 0 ≤ Cc * (p * Dq M ^ (-1.4 : ℝ)) := (Nat.cast_nonneg _).trans hm1
    have h2 := (mul_nonneg_iff_of_pos_left (by linarith : 0 < Cc)).1 h1
    exact (mul_nonneg_iff_of_pos_right (hdpos _)).1 h2
  have hpM : p ≤ cK * M := hpK.trans hKM
  -- the threshold
  have hθlo : Real.exp (L * (1 - 8 / 10 ^ 6)) ≤ θ := by
    rcases hθ with rfl | ⟨rfl, hpθ⟩
    · rw [hMd]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by norm_num) hL0.le)
    · rw [hMd] at hpθ
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hpθ.le (hdpos _).le)
      rw [hd, ← Real.exp_add]
      congr 1
      norm_num
      ring
  have hθhi : θ ≤ cK * Real.exp (L * (1 - 4 / 10 ^ 6)) := by
    have e : cK * M * Dq M ^ (-0.04 : ℝ) = cK * Real.exp (L * (1 - 4 / 10 ^ 6)) := by
      rw [mul_assoc, hMd]
      congr 2
      norm_num
    rw [← e]
    rcases hθ with rfl | ⟨rfl, -⟩
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM.le hcK) (hdpos _).le
    · exact mul_le_mul_of_nonneg_right hpM (hdpos _).le
  -- `Λ ≤ e^{Λ/2}`, and the ordinary times stay below the threshold
  have hquad := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L / 2 by linarith)
  have hLexp : L ≤ Real.exp (L / 2) := by nlinarith [sq_nonneg (L / 2 - 1)]
  have hsmall : C1 * L * Rs < Real.exp (L * (1 - 8 / 10 ^ 6)) := by
    have h1 : (C1 * Rs) * L < Real.exp (L / 2) := by
      have h2 : (8 * (C1 * Rs) + 8) * L ≤ L * L := mul_le_mul_of_nonneg_right hbig hL0.le
      nlinarith
    have h3 : Real.exp (L / 2) ≤ Real.exp (L * (1 - 8 / 10 ^ 6)) :=
      Real.exp_le_exp.2 (by linarith)
    calc C1 * L * Rs = (C1 * Rs) * L := by ring
      _ < _ := h1.trans_le h3
  have hH3 : 3 ≤ H := by
    by_contra hcon
    have h1 : T H ≤ C1 * L * Rs := by
      rw [hT H hH1 le_rfl]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hL0.le)
      calc Rs ^ (H - 1) ≤ Rs ^ 1 := pow_le_pow_right₀ (by linarith) (by omega)
        _ = Rs := pow_one _
    linarith
  have hstep : ∀ j, 1 ≤ j → j < H → T (j + 1) = Rs * T j := fun j hj hjH => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hT (i + 1) hj hjH.le, hT (i + 1 + 1) (by omega) hjH, Nat.add_sub_cancel,
      Nat.add_sub_cancel, pow_succ]
    ring
  -- the times after `T_H`
  have hTH0 : 0 < T H := (Real.exp_pos _).trans_le (hθlo.trans hθH)
  have hlate' : ∀ i : ℕ, i ≤ 500 → T (H + i) = T H * Real.exp (L * (6 / 10 ^ 9) * i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp
    · rw [hlate i h0 hi, hd]
      congr 2
      norm_num
      ring
  have hTHθ : T H ≤ Rs * θ := by
    have h1 := hstep (H - 1) (by omega) (by omega)
    rw [show H - 1 + 1 = H by omega] at h1
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hlt (H - 1) (by omega) (by omega)).le hRs0
  set W := p * L ^ 2 * Dq M ^ (-0.7 : ℝ) with hW
  have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg hp0 (sq_nonneg _)) (hdpos _).le
  have hd14 : Dq M ^ (-1.4 : ℝ) = (Dq M ^ (-0.7 : ℝ)) ^ 2 := by
    rw [hd, hd, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hd147 : Dq M ^ (-1.4 : ℝ) ≤ Dq M ^ (-0.7 : ℝ) := by
    rw [hd, hd]
    refine Real.exp_le_exp.2 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hL0.le) (by norm_num)
  have hLL : L ≤ L ^ 2 := by nlinarith
  set B := Cc * (2 * C1 * Rs + 1 + Rs + Rs * (1 + Rs * cK)) with hB
  have hRsB : 0 ≤ Rs * (1 + Rs * cK) := mul_nonneg hRs0 (by linarith)
  have hB0 : 0 ≤ B := mul_nonneg hCc0 (by linarith)
  -- each term of the sum
  have hterm : ∀ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (L + √(T (h + 1))) ≤ B * W := by
    intro h hh
    obtain ⟨h2, hl⟩ := Finset.mem_Ico.1 hh
    have hlam : 0 ≤ L + √(T (h + 1)) := by
      have := Real.sqrt_nonneg (T (h + 1))
      linarith
    have hBW : ∀ c : ℝ, c ≤ 2 * C1 * Rs + 1 + Rs + Rs * (1 + Rs * cK) → Cc * c * W ≤ B * W :=
      fun c hc => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hCc0) hW0
    rcases eq_or_lt_of_le h2 with rfl | h3
    · -- the first level
      have hT2e : T 2 = C1 * L * Rs := by
        rw [hT 2 one_le_two (by omega), show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      have hsT : √(T (2 + 1)) ≤ T 2 := by
        refine Real.sqrt_le_iff.2 ⟨hL0.le.trans (hTlog 2 one_le_two hl.le), ?_⟩
        have := (hsq 2 le_rfl hl).2
        rwa [one_mul] at this
      have h4 : L + √(T (2 + 1)) ≤ 2 * (C1 * L * Rs) := by
        have h5 : L ≤ C1 * L * Rs := by
          rw [← hT2e]
          exact hTlog 2 one_le_two hl.le
        rw [hT2e] at hsT
        linarith
      refine le_trans ?_ (hBW (2 * C1 * Rs) (by linarith))
      calc (m (2 - 1) : ℝ) * (L + √(T (2 + 1)))
          ≤ (Cc * (p * Dq M ^ (-1.4 : ℝ))) * (2 * (C1 * L * Rs)) :=
            mul_le_mul hm1 h4 hlam (mul_nonneg hCc0 (mul_nonneg hp0 (hdpos _).le))
        _ = Cc * (2 * C1 * Rs) * (p * L * Dq M ^ (-1.4 : ℝ)) := by ring
        _ ≤ Cc * (2 * C1 * Rs) * W := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCc0 (by linarith))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hLL hp0) hd147 (hdpos _).le
              (mul_nonneg hp0 (sq_nonneg _))
    have hm' := hm (h - 1) (by omega) (by omega)
    have hv : L ≤ T (h - 1) := hTlog (h - 1) (by omega) (by omega)
    have hv0 : 0 < T (h - 1) := hL0.trans_le hv
    rcases lt_or_ge h H with hhH | hhH
    · -- the geometric part
      set v := T (h - 1) with hvd
      have hT1 : T h = Rs * v := by
        have := hstep (h - 1) (by omega) (by omega)
        rwa [show h - 1 + 1 = h by omega] at this
      have hT2' : T (h + 1) = Rs ^ 2 * v := by
        rw [hstep h (by omega) hhH, hT1]
        ring
      have hsT : √(T (h + 1)) = Rs * √v := by
        rw [hT2', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRs0]
      set c := min (Dq M ^ (-1.4 : ℝ)) (L ^ 2 / v) with hc
      have hc0 : 0 ≤ c := le_min (hdpos _).le (div_nonneg (sq_nonneg _) hv0.le)
      have hcsqrt : c * √v ≤ L * Dq M ^ (-0.7 : ℝ) := by
        refine (sq_le_sq₀ (mul_nonneg hc0 (Real.sqrt_nonneg _))
          (mul_nonneg hL0.le (hdpos _).le)).1 ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hv0.le, ← hd14]
        calc c ^ 2 * v = c * (c * v) := by ring
          _ ≤ Dq M ^ (-1.4 : ℝ) * (L ^ 2 / v * v) :=
              mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0.le)
                (mul_nonneg hc0 hv0.le) (hdpos _).le
          _ = L ^ 2 * Dq M ^ (-1.4 : ℝ) := by
              rw [div_mul_cancel₀ _ hv0.ne']
              ring
      have hcL : c * L ≤ L * Dq M ^ (-0.7 : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hd147) hL0.le
      refine le_trans ?_ (hBW (1 + Rs) (by linarith [mul_nonneg hRs0 (by linarith : 0 ≤ C1)]))
      calc (m (h - 1) : ℝ) * (L + √(T (h + 1))) ≤ (Cc * (p * c)) * (L + √(T (h + 1))) :=
            mul_le_mul_of_nonneg_right hm' hlam
        _ = Cc * p * (c * L + Rs * (c * √v)) := by
            rw [hsT]
            ring
        _ ≤ Cc * p * (L * Dq M ^ (-0.7 : ℝ) + Rs * (L * Dq M ^ (-0.7 : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hcL (mul_le_mul_of_nonneg_left hcsqrt hRs0))
              (mul_nonneg hCc0 hp0)
        _ = Cc * (1 + Rs) * (p * L * Dq M ^ (-0.7 : ℝ)) := by ring
        _ ≤ Cc * (1 + Rs) * W := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCc0 (by linarith))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hp0) (hdpos _).le
    · -- the at most `500` increments after `T_H`
      have hlo : θ ≤ Rs * T (h - 1) := by
        rcases eq_or_lt_of_le hhH with rfl | hgt
        · have h1 := hstep (H - 1) (by omega) (by omega)
          rw [show H - 1 + 1 = H by omega] at h1
          rw [← h1]
          exact hθH
        · have h1 := hlate' (h - 1 - H) (by omega)
          rw [show H + (h - 1 - H) = h - 1 by omega] at h1
          have h2 : T H ≤ T (h - 1) := by
            rw [h1]
            refine le_mul_of_one_le_right hTH0.le (Real.one_le_exp ?_)
            exact mul_nonneg (mul_nonneg hL0.le (by norm_num)) (Nat.cast_nonneg _)
          exact (hθH.trans h2).trans (le_mul_of_one_le_left hv0.le (by linarith))
      have hhi : T (h + 1) ≤ Rs * cK * Real.exp L := by
        have h1 := hlate' (h + 1 - H) (by omega)
        rw [show H + (h + 1 - H) = h + 1 by omega] at h1
        have h2 : ((h + 1 - H : ℕ) : ℝ) ≤ 500 := by
          have : h + 1 - H ≤ 500 := by omega
          exact_mod_cast this
        rw [h1]
        calc T H * Real.exp (L * (6 / 10 ^ 9) * ((h + 1 - H : ℕ) : ℝ))
            ≤ (Rs * (cK * Real.exp (L * (1 - 4 / 10 ^ 6)))) * Real.exp (L * (3 / 10 ^ 6)) := by
              refine mul_le_mul (hTHθ.trans (mul_le_mul_of_nonneg_left hθhi hRs0))
                (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
                (mul_nonneg hRs0 (mul_nonneg (by linarith) (Real.exp_pos _).le))
              refine (mul_le_mul_of_nonneg_left h2
                (mul_nonneg hL0.le (by norm_num : (0 : ℝ) ≤ 6 / 10 ^ 9))).trans_eq ?_
              ring
          _ = Rs * cK * Real.exp (L * (1 - 1 / 10 ^ 6)) := by
              rw [show L * (1 - 1 / 10 ^ 6) = L * (1 - 4 / 10 ^ 6) + L * (3 / 10 ^ 6) by ring,
                Real.exp_add]
              ring
          _ ≤ Rs * cK * Real.exp L :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)
      have hsT : √(T (h + 1)) ≤ Rs * cK * Real.exp (L / 2) := by
        refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
        refine hhi.trans ?_
        have e : Real.exp (L / 2) ^ 2 = Real.exp L := by
          rw [sq, ← Real.exp_add, add_halves]
        rw [mul_pow, e]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hRscK two_ne_zero) (Real.exp_pos _).le
      have h4 : L + √(T (h + 1)) ≤ (1 + Rs * cK) * Real.exp (L / 2) := by
        rw [add_mul, one_mul]
        exact add_le_add hLexp hsT
      have h5 : (m (h - 1) : ℝ) ≤
          Cc * (p * (L ^ 2 * (Rs * Real.exp (-(L * (1 - 8 / 10 ^ 6)))))) := by
        refine hm'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp0) hCc0)
        refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ hv0]
        have h6 : 1 ≤ Rs * Real.exp (-(L * (1 - 8 / 10 ^ 6))) * T (h - 1) := by
          have h7 := mul_le_mul_of_nonneg_left (hθlo.trans hlo)
            (Real.exp_pos (-(L * (1 - 8 / 10 ^ 6)))).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h7
          exact h7.trans_eq (by ring)
        calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
          _ ≤ L ^ 2 * (Rs * Real.exp (-(L * (1 - 8 / 10 ^ 6))) * T (h - 1)) :=
              mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
          _ = _ := by ring
      have h8 : Real.exp (-(L * (1 - 8 / 10 ^ 6))) * Real.exp (L / 2) ≤ Dq M ^ (-0.7 : ℝ) := by
        rw [hd, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        norm_num
        linarith
      refine le_trans ?_ (hBW (Rs * (1 + Rs * cK))
        (by linarith [mul_nonneg hRs0 (by linarith : 0 ≤ C1)]))
      calc (m (h - 1) : ℝ) * (L + √(T (h + 1)))
          ≤ (Cc * (p * (L ^ 2 * (Rs * Real.exp (-(L * (1 - 8 / 10 ^ 6))))))) *
              ((1 + Rs * cK) * Real.exp (L / 2)) := by
            refine mul_le_mul h5 h4 hlam (mul_nonneg hCc0 (mul_nonneg hp0 (mul_nonneg
              (sq_nonneg _) (mul_nonneg hRs0 (Real.exp_pos _).le))))
        _ = Cc * (Rs * (1 + Rs * cK)) * (p * L ^ 2 *
              (Real.exp (-(L * (1 - 8 / 10 ^ 6))) * Real.exp (L / 2))) := by ring
        _ ≤ Cc * (Rs * (1 + Rs * cK)) * W :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8
              (mul_nonneg hp0 (sq_nonneg _))) (mul_nonneg hCc0 hRsB)
  have hsum : ∑ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (L + √(T (h + 1))) ≤
      (C1 * Rs * L) * (B * W) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul, Nat.card_Ico]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hlen) (mul_nonneg hB0 hW0)
    exact_mod_cast Nat.sub_le ell 2
  have hS0 : 0 ≤ ∑ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (L + √(T (h + 1))) :=
    Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg hL0.le (Real.sqrt_nonneg _))
  have hWM : W ≤ cK * M * L ^ 2 * Dq M ^ (-0.7 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpM (sq_nonneg _)) (hdpos _).le
  have hC0 : 0 ≤ C1 * Rs * L := mul_nonneg (by linarith) hL0.le
  have hfin : M ^ 2 * Dq M ^ (-0.7 : ℝ) = Real.exp (L * (2 - 7 / 10 ^ 5)) := by
    rw [growth_budget_sq_dq hM, ← hLd]
    congr 1
    norm_num
  calc rankCost K M T m ell ≤ (cK * M) * ((C1 * Rs * L) * (B * W)) :=
        mul_le_mul hKM hsum hS0 (mul_nonneg (by linarith) hM.le)
    _ ≤ (cK * M) * ((C1 * Rs * L) * (B * (cK * M * L ^ 2 * Dq M ^ (-0.7 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hWM hB0) hC0) (mul_nonneg (by linarith) hM.le)
    _ = cK ^ 2 * C1 * Rs * B * L ^ 3 * (M ^ 2 * Dq M ^ (-0.7 : ℝ)) := by ring
    _ = _ := by rw [hfin]

/-- (32.13), (32.14) and the comparison with (32.2), in both regions. -/
theorem growth_budget (Cc cK C1 Rs Cst : ℝ) (hCc : 1 ≤ Cc) (hcK : 1 ≤ cK) (hC1 : 2 ≤ C1)
    (hRs : 2 ≤ Rs) (hCst : 0 ≤ Cst) :
    ∃ M0 : ℝ, ∀ (K p M HH : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (ell : ℕ), M0 ≤ M →
      MassRel cK M K → GrowthRegion Cc C1 Rs K p M HH T m ell → T ell ≤ p / 100 → p ≤ K →
      Cst * (K ^ (1.3 : ℝ) + rankCost K M T m ell + T ell) + K * Real.log 2 ≤ HH := by
  obtain ⟨M1, HS⟩ := growth_sched Cc cK C1 Rs 1 hCc hcK hC1 hRs one_pos
  have hC1Rs : 4 ≤ C1 * Rs := by nlinarith
  have hRsc : 0 ≤ Rs * (1 + Rs * cK) :=
    mul_nonneg (by linarith) (add_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)))
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * Cc ^ 2 * C1 ^ 2 * Rs ^ 2 +
      cK ^ 2 * C1 * Rs * (Cc * (2 * C1 * Rs + 1 + Rs + Rs * (1 + Rs * cK))) := ⟨_, rfl⟩
  have hEc : 0 ≤ 2 * Cc ^ 2 * C1 ^ 2 * Rs ^ 2 := by positivity
  have hEt : 0 ≤ cK ^ 2 * C1 * Rs * (Cc * (2 * C1 * Rs + 1 + Rs + Rs * (1 + Rs * cK))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  have hE0 : 0 ≤ E := by linarith
  have hcK2 : 0 ≤ (2 * Cst + 1) * cK ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hCE : 0 ≤ Cst * E := mul_nonneg hCst hE0
  obtain ⟨L0, hL0d⟩ : ∃ L0 : ℝ, L0 = 10 ^ 34 * (Cst * E + 1) + 8 * (C1 * Rs) + 8 +
      4 * ((2 * Cst + 1) * cK ^ 2) := ⟨_, rfl⟩
  refine ⟨max M1 (Real.exp L0), ?_⟩
  intro K p M HH T m ell hM0 hrel hreg hTp hpK
  have hM : 0 < M := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hM0)
  have hbig : L0 ≤ Real.log M :=
    (Real.le_log_iff_exp_le hM).2 ((le_max_right _ _).trans hM0)
  have hsc := HS 1 K p M HH T m ell ((le_max_left _ _).trans hM0) hrel hreg hTp le_rfl
    (by rwa [one_mul])
  obtain ⟨hL1, hML, hKM⟩ := hrel
  set L := Real.log M with hLd
  have hL34 : 10 ^ 34 * (Cst * E + 1) ≤ L := by linarith
  have hL8 : 8 * (C1 * Rs) + 8 ≤ L := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 34) (add_nonneg hCE zero_le_one)]
  have hLc : 4 * ((2 * Cst + 1) * cK ^ 2) ≤ L := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 34) (add_nonneg hCE zero_le_one)]
  have hL0 : 0 < L := by linarith
  have hK0 : 0 ≤ K := by
    have h1 : 0 < cK * K := (div_pos hM hL0).trans_le hML
    exact ((mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < cK)).1 h1).le
  -- the budget is at least `M^{1.9}`
  have hHH : Real.exp (L * (19 / 10)) ≤ HH := by
    rcases hreg with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [growth_budget_sq_dq hM, ← hLd]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by norm_num) hL0.le)
    · rw [growth_budget_sq_dq hM, ← hLd]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by norm_num) hL0.le)
  have hHH0 : 0 < HH := (Real.exp_pos _).trans_le hHH
  -- the rank cost against the budget
  have hrank : rankCost K M T m ell ≤ E * L ^ 3 * Real.exp (-(L * (14 / 10 ^ 9))) * HH := by
    have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 three_ne_zero
    have hfin : ∀ c e h : ℝ, 0 ≤ c → c ≤ E → e ≤ h - 14 / 10 ^ 9 → HH = Real.exp (L * h) →
        rankCost K M T m ell ≤ c * L ^ 3 * Real.exp (L * e) →
        rankCost K M T m ell ≤ E * L ^ 3 * Real.exp (-(L * (14 / 10 ^ 9))) * HH := by
      intro c e h _ hcE he hH hr
      have h1 : Real.exp (L * e) ≤ Real.exp (-(L * (14 / 10 ^ 9))) * HH := by
        rw [hH, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left he hL0.le
        linarith
      refine hr.trans ?_
      rw [mul_assoc (E * L ^ 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcE (by positivity)) h1 (Real.exp_pos _).le
        (mul_nonneg hE0 (by positivity))
    rcases hreg with ⟨hc, hH⟩ | ⟨⟨H, ht⟩, hH⟩
    · refine hfin _ (2 - 74 / 10 ^ 9) (2 - 6 / 10 ^ 8) hEc (by linarith) (by norm_num) ?_ ?_
      · rw [hH, growth_budget_sq_dq hM, ← hLd]
        congr 1
        norm_num
      · refine (growth_budget_central hCc hC1 hRs hM hL1 hK0 hsc hc).trans ?_
        rw [← hLd]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 hEc) (Real.exp_pos _).le
    · refine hfin _ (2 - 7 / 10 ^ 5) (2 - 3 / 10 ^ 5) hEt (by linarith) (by norm_num) ?_ ?_
      · rw [hH, growth_budget_sq_dq hM, ← hLd]
        congr 1
        norm_num
      · exact growth_budget_transition hCc hcK hC1 hRs hM hL8 hKM hpK hsc ht
  -- the rank cost takes at most half of the budget
  have hhalf1 : Cst * rankCost K M T m ell ≤ HH / 2 := by
    have h1 : 2 * (Cst * E) * L ^ 3 ≤ Real.exp (L * (14 / 10 ^ 9)) := by
      have h2 := Real.pow_div_factorial_le_exp (L * (14 / 10 ^ 9)) (by positivity) 4
      refine le_trans ?_ h2
      have h3 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h3, le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
      have h4 := mul_le_mul_of_nonneg_right hL34 (pow_nonneg hL0.le 3)
      have h5 : 0 ≤ Cst * E * L ^ 3 := mul_nonneg hCE (pow_nonneg hL0.le 3)
      have h6 : 0 ≤ L ^ 3 := pow_nonneg hL0.le 3
      nlinarith
    have h7 : 2 * (Cst * E) * L ^ 3 * Real.exp (-(L * (14 / 10 ^ 9))) ≤ 1 := by
      have h8 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(L * (14 / 10 ^ 9)))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h8
    have h9 := mul_le_mul_of_nonneg_left hrank hCst
    have h10 := mul_le_mul_of_nonneg_right h7 hHH0.le
    linarith
  -- so do the other terms
  have hhalf2 : Cst * (K ^ (1.3 : ℝ) + T ell) + K * Real.log 2 ≤ HH / 2 := by
    have hcKM : 1 ≤ cK * M := by
      have h1 : 1 ≤ M := by
        rw [← Real.exp_log hM, ← hLd]
        exact Real.one_le_exp hL0.le
      exact one_le_mul_of_one_le_of_one_le hcK h1
    have hK13 : K ^ (1.3 : ℝ) ≤ cK ^ 2 * Real.exp (L * (13 / 10)) := by
      refine (Real.rpow_le_rpow hK0 hKM (by norm_num)).trans ?_
      rw [Real.mul_rpow (by linarith) hM.le, Real.rpow_def_of_pos hM, ← hLd]
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (by norm_num)) (Real.exp_pos _).le (sq_nonneg _)
      refine (Real.rpow_le_rpow_of_exponent_le hcK (by norm_num : (1.3 : ℝ) ≤ (2 : ℕ))).trans_eq ?_
      exact Real.rpow_natCast _ _
    have hKe : cK * M ≤ cK ^ 2 * Real.exp (L * (13 / 10)) := by
      refine mul_le_mul (le_self_pow₀ hcK two_ne_zero) ?_ hM.le (sq_nonneg _)
      rw [← Real.exp_log hM, ← hLd]
      exact Real.exp_le_exp.2 (by linarith)
    have hTK : T ell ≤ cK * M := by linarith
    have hlog2 : K * Real.log 2 ≤ cK * M := by
      have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact (mul_le_of_le_one_right hK0 h1).trans hKM
    set W := cK ^ 2 * Real.exp (L * (13 / 10)) with hW
    have h1 : Cst * (K ^ (1.3 : ℝ) + T ell) + K * Real.log 2 ≤ (2 * Cst + 1) * W := by
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hK13 (hTK.trans hKe)) hCst
      have h3 := hlog2.trans hKe
      linarith
    have h4 : 2 * ((2 * Cst + 1) * cK ^ 2) ≤ Real.exp (L * (6 / 10)) := by
      linarith [Real.add_one_le_exp (L * (6 / 10))]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * (13 / 10))).le
    rw [← Real.exp_add, show L * (6 / 10) + L * (13 / 10) = L * (19 / 10) by ring] at h5
    have e : 2 * ((2 * Cst + 1) * cK ^ 2) * Real.exp (L * (13 / 10)) =
        2 * ((2 * Cst + 1) * W) := by
      rw [hW]
      ring
    linarith
  linarith

section Assembly

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The norm of the weighted compression at `T_ℓ^-`, with a further site: at most `exp(O(T_ℓ))`.
-/
theorem site_norm (pr : GrowPar) (hpr : pr.OK) (A : ℝ) (hA : 0 ≤ A) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (C1 Rs Cbar ε cvol AF N0 D : ℝ)
      (R : LegRun l n Ωs) (Ng M : ℝ)
      (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ)
      (ω : GridSpace (Site l) n Ωs) (N : ℕ) (e : Fin N → Site l) (w' : Fin N → ℝ)
      (D' : Fin N → ℂ), 2 ≤ C1 → 2 ≤ Rs → GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell →
      GrowthGood pr R ω T (Real.log M) sc Gs ell → (N : ℝ) ≤ M ^ A + 1 →
      (∀ i, 0 ≤ w' i ∧ w' i ≤ (1 / (R.leg 0).γ) ^ (1.1 : ℝ)) → (∀ i, ‖D' i‖ ≤ 4) →
      Real.log (2 + ‖diagonal D' * weightA w' (patchC (gIn R ω ell) e)‖) ≤ Cs * T ell := by
  obtain ⟨-, -, -, -, -, -, -, -, hCent, hCX, -, -, hcK⟩ := hpr
  have hlc : 0 ≤ Real.log pr.cK := Real.log_nonneg hcK
  refine ⟨3 + A + 2 * (1 + Real.log pr.cK) + 3 * pr.Cent + 2 * pr.CX, by linarith, ?_⟩
  intro l _ n Ωs _ C1 Rs Cbar ε cvol AF N0 D R Ng M T sc Gs ell ω N e w' D' hC1 hRs hG hgood hN
    hw hD
  obtain ⟨⟨hOK, hRH, hT, hretn, hsc, hM1, hMK, hKM⟩, hS⟩ := hG
  have hTl := sched_log_le hC1 hRs hM1 hS
  have h3 : 3 ≤ ell := hS.1
  have hγ : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hγ1 : (R.leg 0).γ ≤ 1 := (hRH 0).2.2.2.2.1.2.1
  set K := 1 / (R.leg 0).γ with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hγ]; linarith
  have hM0 : 1 < M := by
    by_contra hcon
    push Not at hcon
    rcases le_or_gt 0 M with h0 | h0
    · linarith [Real.log_nonpos h0 hcon]
    · have hK' : K ≤ 0 := hKM.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le)
      linarith
  -- the leg and its last node
  obtain ⟨h, rfl⟩ : ∃ h, ell = h + 1 := ⟨ell - 1, by omega⟩
  obtain ⟨hmono, hk0, hcoh, -⟩ := hOK
  have hle : R.ret h ≤ R.ret (h + 1) := (hmono (Nat.lt_succ_self h)).le
  have hcap := (hgood.1 h (Nat.lt_succ_self h) _ le_rfl).2.2
  have hγh : (R.leg h).γ = (R.leg 0).γ := (hcoh h).2.1
  have ht0 : (R.leg h).t 0 = T h := by
    rw [hT, Run.t, hk0, (hcoh h).2.2.2.1, Nat.add_zero]
  have ht1 : (R.leg h).t (R.ret (h + 1) - R.ret h) = T (h + 1) := by
    rw [hT, Run.t, hk0, (hcoh h).2.2.2.1, Nat.add_sub_cancel' hle]
  rw [ht0, ht1, hγh] at hcap
  set cap := pr.Cent * (1 + T h + Real.log M) +
    pr.CX * (√(T (h + 1) - T h) + (T (h + 1) - T h) * √(R.leg 0).γ) with hcapd
  have hTh := hTl h (by omega) (by omega)
  have hTe := hTl (h + 1) (by omega) le_rfl
  have hstep := hS.2.2.2.1 h (by omega) (Nat.lt_succ_self h)
  set t := T (h + 1) with ht
  have hTht : T h ≤ t := by nlinarith
  have ht1' : 1 ≤ t := hM1.trans hTe
  have hcapt : cap ≤ (3 * pr.Cent + 2 * pr.CX) * t := by
    have e1 : √(t - T h) ≤ t := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith
    have e2 : √(R.leg 0).γ ≤ 1 := Real.sqrt_le_one.2 hγ1
    have e3 : (t - T h) * √(R.leg 0).γ ≤ t := by
      have := Real.sqrt_nonneg (R.leg 0).γ
      nlinarith
    have e4 : pr.Cent * (1 + T h + Real.log M) ≤ pr.Cent * (3 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e5 : pr.CX * (√(t - T h) + (t - T h) * √(R.leg 0).γ) ≤ pr.CX * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hcapd]
    linarith
  -- the entries and the norm
  have hent : ∀ i j, ‖patchC (gIn R ω (h + 1)) e i j‖ ≤ Real.exp cap := fun i j =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hcap (e i) (e i) (e j))
  have hnorm := weightA_norm_le (patchC (gIn R ω (h + 1)) e) w' D' (K ^ (1.1 : ℝ))
    (Real.exp cap) hw hent hD
  have hMA : 1 ≤ M ^ A := Real.one_le_rpow hM0.le hA
  have hKp : 1 ≤ K ^ (1.1 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have hcap0 : 1 ≤ Real.exp cap := by
    refine Real.one_le_exp ?_
    have : 0 ≤ (t - T h) := by linarith
    have : 0 ≤ pr.CX * (√(t - T h) + (t - T h) * √(R.leg 0).γ) := by positivity
    have : 0 ≤ pr.Cent * (1 + T h + Real.log M) := mul_nonneg (by linarith) (by linarith)
    rw [hcapd]
    linarith
  have hY1 : 1 ≤ M ^ A * K ^ (1.1 : ℝ) := by nlinarith
  have hY : 1 ≤ M ^ A * K ^ (1.1 : ℝ) * Real.exp cap := by nlinarith
  have hbd : 2 + ‖diagonal D' * weightA w' (patchC (gIn R ω (h + 1)) e)‖ ≤
      Real.exp 3 * (M ^ A * K ^ (1.1 : ℝ) * Real.exp cap) := by
    have e10 : (10 : ℝ) ≤ Real.exp 3 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]
      have h3 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
      exact le_trans (by norm_num) h3
    have e11 : 4 * (N : ℝ) * K ^ (1.1 : ℝ) * Real.exp cap ≤
        8 * (M ^ A * K ^ (1.1 : ℝ) * Real.exp cap) := by
      have : (N : ℝ) ≤ 2 * M ^ A := by linarith
      calc 4 * (N : ℝ) * K ^ (1.1 : ℝ) * Real.exp cap
          ≤ 4 * (2 * M ^ A) * K ^ (1.1 : ℝ) * Real.exp cap := by gcongr
        _ = _ := by ring
    nlinarith
  have hlogK : Real.log K ≤ Real.log pr.cK + Real.log M := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) hKM
  have hfin := Real.log_le_log (by positivity) hbd
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith),
    Real.log_rpow (by linarith)] at hfin
  have hlK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have f1 : A * Real.log M ≤ A * t := mul_le_mul_of_nonneg_left hTe hA
  have f2 : 1.1 * Real.log K ≤ 2 * (1 + Real.log pr.cK) * t := by nlinarith
  calc _ ≤ _ := hfin
    _ ≤ (3 + A + 2 * (1 + Real.log pr.cK) + 3 * pr.Cent + 2 * pr.CX) * t := by nlinarith

/-- (32.12) on one realization, from (32.7), (32.10) and the exterior products. -/
theorem final_of_facts (pr : GrowPar) (hpr : pr.OK) (A Cn a : ℝ) (hA : 0 ≤ A) (hCn : 1 ≤ Cn)
    (ha : a ≤ 1) :
    ∃ Cst : ℝ, 1 ≤ Cst ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (C1 Rs Cbar ε cvol AF N0 D Adiam : ℝ)
      (R : LegRun l n Ωs) (Ng M : ℝ)
      (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ) (m : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (F : Finset (Site l)) (w : Site l → ℝ),
      2 ≤ C1 → 2 ≤ Rs → GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell →
      GrowthGood pr R ω T (Real.log M) sc Gs ell →
      CandOK A Adiam (1 / (R.leg 0).γ) M T m ell F w →
      TraceFact (1 / (R.leg 0).γ) R ω F w →
      IncrFact a (A + 4) Cn (1 / (R.leg 0).γ) M R ω T m ell F w →
      FinalFact (1 / (R.leg 0).γ) (Cst * ((1 / (R.leg 0).γ) ^ (1.3 : ℝ) +
        rankCost (1 / (R.leg 0).γ) M T m ell + T ell)) R ω ell F w := by
  obtain ⟨Ce, hCe, HE⟩ := exterior_growth
  obtain ⟨Cx, hCx, HX⟩ := exterior_add_site
  obtain ⟨Cs, hCs, HN⟩ := site_norm pr hpr A hA
  have hCxCs : 0 < Cx * Cs :=
    mul_pos (by linarith : (0 : ℝ) < Cx) (by linarith : (0 : ℝ) < Cs)
  refine ⟨2 * Ce * Cn + Cx * Cs, by nlinarith, ?_⟩
  intro l _ n Ωs _ C1 Rs Cbar ε cvol AF N0 D Adiam R Ng M T sc Gs ell m ω F w hC1 hRs hG hgood
    hcand htr hinc
  have hG' := hG
  obtain ⟨⟨hOK, hRH, hT, hretn, hsc, hM1, hMK, hKM⟩, hS⟩ := hG'
  have hTl := sched_log_le hC1 hRs hM1 hS
  have h3 : 3 ≤ ell := hS.1
  have hγ : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hγ1 : (R.leg 0).γ ≤ 1 := (hRH 0).2.2.2.2.1.2.1
  set K := 1 / (R.leg 0).γ with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hγ]; linarith
  have hcK : 1 ≤ pr.cK := hpr.2.2.2.2.2.2.2.2.2.2.2.2
  have hM0 : 1 < M := by
    by_contra hcon
    push Not at hcon
    rcases le_or_gt 0 M with h0 | h0
    · linarith [Real.log_nonpos h0 hcon]
    · have hK' : K ≤ 0 := hKM.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le)
      linarith
  have hX1 : 1 ≤ K ^ (1.3 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have hrc0 : 0 ≤ rankCost K M T m ell := by
    unfold rankCost
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    have := Real.sqrt_nonneg (T (h + 1))
    linarith
  have hTe : 1 ≤ T ell := hM1.trans (hTl ell (by omega) le_rfl)
  have hM4 : M ^ (-(A + 4)) * M ^ A ≤ 1 / 16 := by
    rw [← Real.rpow_add (by linarith), show -(A + 4) + A = (-4 : ℝ) by ring,
      Real.rpow_def_of_pos (by linarith)]
    have h1 : Real.exp (Real.log M * -4) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-4) = (Real.exp 1 ^ 4)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]; norm_num
    have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 4 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h4 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith
    rw [h2] at h1
    refine h1.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) h3
  have hMn : M ^ (-(A + 4)) ≤ 1 / 16 := by
    have : 1 ≤ M ^ A := Real.one_le_rpow hM0.le hA
    have h0 : 0 ≤ M ^ (-(A + 4)) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hFA : (F.card : ℝ) ≤ M ^ A := hcand.1
  -- a restricted patch
  have hsub : ∀ (N : ℕ) (e : Fin N → Site l) (w' : Fin N → ℝ), SubPatch F w e w' →
      ∀ D' : Fin N → ℂ, (∀ i, ‖D' i‖ ≤ 4) → ∀ q ≤ N,
      ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D' * weightA w' (patchC (gIn R ω ell) e)) i ≤
        2 ^ q * Real.exp (2 * Ce * Cn * (K ^ (1.3 : ℝ) + rankCost K M T m ell)) := by
    intro N e w' hsp D' hD' q hq
    obtain ⟨L, E, hLE, hEs⟩ := hinc N e w' hsp
    obtain ⟨ht1, ht2⟩ := htr N e w' hsp
    have hNF : (N : ℝ) ≤ M ^ A := by
      refine le_trans ?_ hFA
      have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := F) e
        (fun i _ => (hsp.2 i).1) (hsp.1.injOn)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hEs' : ∑ h ∈ Finset.range (ell - 2), ‖E (2 + h)‖ ≤ M ^ (-(A + 4)) := by
      rw [← Finset.sum_Ico_eq_sum_range (fun h => ‖E h‖) 2 ell]
      exact hEs
    have hE0 : 0 ≤ ∑ h ∈ Finset.range (ell - 2), ‖E (2 + h)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h := HE N (ell - 2) (fun h => weightA w' (patchC (gIn R ω (2 + h)) e))
      (fun h => L (2 + h)) (fun h => E (2 + h)) (fun h => 2 * ⌊a * K⌋₊ * m (2 + h - 1))
      (fun h => Cn * (Real.log M + √(T (2 + h + 1)))) (K ^ (1.3 : ℝ)) hX1 ht1
      (ht2.trans (Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)))
      (fun h hh => hLE (2 + h) (by omega) (by omega)) (hEs'.trans hMn)
      (le_trans (mul_le_mul hNF hEs' hE0 (by positivity)) (by rw [mul_comm]; linarith))
      D' hD' q hq
    simp only [show 2 + (ell - 2) = ell by omega] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have hsum : ∑ h ∈ Finset.range (ell - 2), ((2 * ⌊a * K⌋₊ * m (2 + h - 1) : ℕ) : ℝ) *
        (Cn * (Real.log M + √(T (2 + h + 1)))) ≤ 2 * Cn * rankCost K M T m ell := by
      rw [← Finset.sum_Ico_eq_sum_range (fun h => ((2 * ⌊a * K⌋₊ * m (h - 1) : ℕ) : ℝ) *
        (Cn * (Real.log M + √(T (h + 1))))) 2 ell]
      unfold rankCost
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      have hfl : (⌊a * K⌋₊ : ℝ) ≤ K := by
        rcases le_or_gt 0 (a * K) with h0 | h0
        · exact (Nat.floor_le h0).trans (by nlinarith)
        · rw [Nat.floor_of_nonpos h0.le]; simpa using by linarith
      have hs : 0 ≤ Real.log M + √(T (h + 1)) := by
        have := Real.sqrt_nonneg (T (h + 1)); linarith
      push_cast
      calc 2 * (⌊a * K⌋₊ : ℝ) * (m (h - 1) : ℝ) * (Cn * (Real.log M + √(T (h + 1))))
          ≤ 2 * K * (m (h - 1) : ℝ) * (Cn * (Real.log M + √(T (h + 1)))) := by gcongr
        _ = _ := by ring
    have hCe0 : 0 ≤ Ce := by linarith
    calc Ce * (K ^ (1.3 : ℝ) + _) ≤ Ce * (K ^ (1.3 : ℝ) + 2 * Cn * rankCost K M T m ell) :=
          mul_le_mul_of_nonneg_left (by linarith) hCe0
      _ ≤ Ce * (2 * Cn * (K ^ (1.3 : ℝ) + rankCost K M T m ell)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hCe0
      _ = _ := by ring
  have hCC : 0 ≤ 2 * Ce * Cn := by positivity
  have hCxs : 0 ≤ Cx * Cs := by positivity
  have hmain : 2 * Ce * Cn * (K ^ (1.3 : ℝ) + rankCost K M T m ell) + Cx * (Cs * T ell) ≤
      (2 * Ce * Cn + Cx * Cs) * (K ^ (1.3 : ℝ) + rankCost K M T m ell + T ell) := by
    nlinarith [mul_nonneg hCC (by linarith : 0 ≤ T ell),
      mul_nonneg hCxs (by linarith : 0 ≤ K ^ (1.3 : ℝ) + rankCost K M T m ell)]
  intro x₀ N e w' hep D' hD' q hq
  by_cases hall : ∀ i, e i ∈ F
  · refine (hsub N e w' ⟨hep.1, fun i => ⟨hall i, (hep.2 i).1, ?_⟩⟩ D' hD' q hq).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    · rcases (hep.2 i).2 with h | h
      · exact h.2
      · exact absurd (h.1 ▸ hall i) h.2.1
    · have : 0 ≤ Cx * (Cs * T ell) := by positivity
      linarith
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  have hi₀' : e i₀ = x₀ := by
    rcases (hep.2 i₀).2 with h | h
    · exact absurd h.1 hi₀
    · exact h.1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := i₀.pos; omega⟩
  have hsub' : SubPatch F w (e ∘ i₀.succAbove) (w' ∘ i₀.succAbove) := by
    refine ⟨hep.1.comp Fin.succAbove_right_injective, fun i => ?_⟩
    rcases (hep.2 (i₀.succAbove i)).2 with h | h
    · exact ⟨h.1, (hep.2 _).1, h.2⟩
    · exact absurd (hep.1 (h.1.trans hi₀'.symm)) (Fin.succAbove_ne i₀ i)
  have hN' : (N' : ℝ) ≤ M ^ A := by
    refine le_trans ?_ hFA
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := F) (e ∘ i₀.succAbove)
      (fun i _ => (hsub'.2 i).1) (hsub'.1.injOn)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hw' : ∀ i, 0 ≤ w' i ∧ w' i ≤ K ^ (1.1 : ℝ) := fun i => by
    refine ⟨(hep.2 i).1, ?_⟩
    rcases (hep.2 i).2 with h | h
    · exact h.2.trans ((Finset.single_le_sum (f := w) (fun x _ => hcand.2.1 x) h.1).trans
        hcand.2.2.1)
    · exact h.2.2
  have hnrm := HN l n Ωs C1 Rs Cbar ε cvol AF N0 D R Ng M T sc Gs ell ω (N' + 1) e w' D' hC1 hRs
    hG hgood (by push_cast; linarith) hw' hD'
  have hcomp : (diagonal D' * weightA w' (patchC (gIn R ω ell) e)).submatrix i₀.succAbove
      i₀.succAbove = diagonal (D' ∘ i₀.succAbove) * weightA (w' ∘ i₀.succAbove)
        (patchC (gIn R ω ell) (e ∘ i₀.succAbove)) := by
    ext i j
    simp [weightA, rdiag, patchC, diagonal_mul, mul_diagonal]
  refine (HX N' (diagonal D' * weightA w' (patchC (gIn R ω ell) e)) i₀
    (2 * Ce * Cn * (K ^ (1.3 : ℝ) + rankCost K M T m ell)) (Cs * T ell) (by positivity) hnrm
    (fun q hq => ?_) q hq).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmain) (by positivity))
  rw [hcomp]
  exact hsub N' _ _ hsub' _ (fun i => hD' _) q hq

end Assembly

/-- (32.12): on the common good event, for a surviving candidate, the exterior products of every
order at `T_ℓ^-` are at most `2^r exp(C_*(K^{1.3} + 𝓡 + T_ℓ))`, except with probability `3V^{-D}`.
-/
theorem growth_final (pr : GrowPar) (hpr : pr.OK) (Amax : ℝ) (hAm : 1 ≤ Amax)
    (hE : ∀ D' : ℝ, 0 < D' → LowE1Stmt pr Amax D')
    (D : ℝ) (hD : 0 < D) (C1 A Adiam : ℝ)
    (hC1 : 2 ≤ C1) (hA : 0 ≤ A) (hAd : 0 ≤ Adiam) :
    ∃ Rs0 : ℝ, 2 ≤ Rs0 ∧ ∀ Rs Cbar : ℝ, Rs0 ≤ Rs → ∃ Cst : ℝ, 1 ≤ Cst ∧
    ∃ ε cvol : ℝ, 0 < ε ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng M : ℝ) (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ)
      (m : ℕ → ℕ) (F : GridSpace (Site l) n Ωs → Finset (Site l))
      (w : GridSpace (Site l) n Ωs → Site l → ℝ),
      GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell →
      (∀ h s, (sc h).A s ≤ Amax) → WarmMeas R F w →
      gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
        CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω) ∧ Survives R ω T ell (F ω) ∧
        ¬ FinalFact (1 / (R.leg 0).γ) (Cst * ((1 / (R.leg 0).γ) ^ (1.3 : ℝ) +
          rankCost (1 / (R.leg 0).γ) M T m ell + T ell)) R ω ell (F ω) (w ω)} ≤
        3 * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  obtain ⟨a, ha0, ha1, HI⟩ := growth_increments pr hpr Amax hAm hE D hD
  obtain ⟨Rs0, hRs0, HI⟩ := HI C1 A Adiam (A + 4) hC1 hA hAd (by linarith)
  refine ⟨Rs0, hRs0, fun Rs Cbar hRs => ?_⟩
  have hRs2 : 2 ≤ Rs := hRs0.trans hRs
  obtain ⟨C0, hC0, HL⟩ := growth_local pr hpr C1 Rs Cbar A hC1 hRs2 hA
  obtain ⟨Cn, hCn, ε₃, c₃, hε₃, hc₃, B₃, HI⟩ := HI Rs Cbar C0 hRs hC0
  obtain ⟨Cst, hCst, HF⟩ := final_of_facts pr hpr A Cn a hA hCn ha1
  obtain ⟨ε₁, c₁, hε₁, hc₁, B₁, HL⟩ := HL D hD
  obtain ⟨ε₂, c₂, hε₂, hc₂, B₂, HT⟩ :=
    growth_trace pr hpr C1 Rs Cbar A Adiam C0 hC1 hRs2 hA hC0 D hD
  refine ⟨Cst, hCst, min ε₁ (min ε₂ ε₃), min c₁ (min c₂ c₃), by positivity, by positivity,
    max B₁ (max B₂ B₃), fun AF hAF => ?_⟩
  obtain ⟨N₁, HL⟩ := HL AF ((le_max_left _ _).trans hAF)
  obtain ⟨N₂, HT⟩ := HT AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N₃, HI⟩ := HI AF ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro l _ n Ωs _ P _ R Ng M T sc Gs ell m F w hG hA' hF
  have h1 := HL l n Ωs P R Ng M T sc Gs ell F w (growthRun_mono hC1 hRs2 (min_le_left _ _)
    (min_le_left _ _) (le_max_left _ _) hG) hF
  have h2 := HT l n Ωs P R Ng M T sc Gs ell m F w (growthRun_mono hC1 hRs2
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) hG) hF
  have h3 := HI l n Ωs P R Ng M T sc Gs ell m F w (growthRun_mono hC1 hRs2
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hG) hA' hF
  refine (measure_mono (t := _ ∪ (_ ∪ _)) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 ((measure_union_le _ _).trans (add_le_add h2 h3))).trans_eq (by ring)))
  rintro ω ⟨hgood, hcand, hsurv, hnot⟩
  by_cases hl : LocalFact C0 (Real.log M) R ω T ell (F ω)
  swap
  · exact Or.inl ⟨hgood, hcand.1, hsurv, hl⟩
  by_cases ht : TraceFact (1 / (R.leg 0).γ) R ω (F ω) (w ω)
  swap
  · exact Or.inr (Or.inl ⟨hgood, hcand, hsurv, hl, ht⟩)
  by_cases hi : IncrFact a (A + 4) Cn (1 / (R.leg 0).γ) M R ω T m ell (F ω) (w ω)
  swap
  · exact Or.inr (Or.inr ⟨hgood, hcand, hsurv, hl, hi⟩)
  exact absurd (HF l n Ωs C1 Rs Cbar _ _ AF _ D Adiam R Ng M T sc Gs ell m ω (F ω) (w ω) hC1 hRs2
    hG hgood hcand ht hi) hnot

/-- (32.12) and the budget give (32.3), that is (31.8) for every order up to `min(n, K)`. -/
private theorem growth_required_of_final {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {K X HH : ℝ} {R : LegRun l n Ωs}
    {ω : GridSpace (Site l) n Ωs} {ell : ℕ} {F : Finset (Site l)} {w : Site l → ℝ}
    (h : FinalFact K X R ω ell F w) (hX : X + K * Real.log 2 ≤ HH) :
    RequiredFact K HH R ω ell F w := by
  intro x₀ N e w' hep k hkN hkK D' hD' j hj
  refine (h x₀ N e w' hep D' hD' j (hj.trans hkN)).trans ?_
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hjK : (j : ℝ) ≤ K := le_trans (by exact_mod_cast hj) hkK
  have h2 : (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right hjK hl2
  linarith

/-- (32.3) [growth:required], simultaneously for a family of at most `e^{C_F p}` candidates and at
most `500` observation times, in the regions of §32.1 with the budgets (32.2): on the common good
event a surviving candidate has the exterior budget (31.8) for every order up to `min(n, K)`, with
any restriction of the patch, any smaller weights and any one further site, except with
probability `V^{-D₀}`. -/
theorem growth_required (pr : GrowPar) (hpr : pr.OK) (Amax : ℝ) (hAm : 1 ≤ Amax)
    (hE : ∀ D' : ℝ, 0 < D' → LowE1Stmt pr Amax D')
    (C1 A Adiam Cc D₀ CF : ℝ)
    (hC1 : 2 ≤ C1) (hA : 0 ≤ A) (hAd : 0 ≤ Adiam) (hCc : 1 ≤ Cc)
    (hD₀ : 0 < D₀) (hCF : 0 ≤ CF) :
    ∃ Rs0 : ℝ, 2 ≤ Rs0 ∧ ∀ Rs : ℝ, Rs0 ≤ Rs →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 M0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng M HH : ℝ) (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l)
      (obs : Finset ℕ) (m : ℕ → ℕ) (ι : Type) [Fintype ι]
      (F : ι → GridSpace (Site l) n Ωs → Finset (Site l))
      (w : ι → GridSpace (Site l) n Ωs → Site l → ℝ),
      M0 ≤ M → pVol l ≤ cvol * (1 / (R.leg 0).γ) → obs.card ≤ 500 →
      (∀ ell ∈ obs, RunBase pr AF N0 (D₀ + CF + 3) R Ng M T sc ell ∧
        GrowthRegion Cc C1 Rs (1 / (R.leg 0).γ) (pVol l) M HH T m ell ∧ T ell ≤ pVol l / 100) →
      (Fintype.card ι : ℝ) ≤ Real.exp (CF * pVol l) → (∀ S, WarmMeas R (F S) (w S)) →
      (∀ h s, (sc h).A s ≤ Amax) →
      gridMeasure P {ω | ∃ ell ∈ obs, GrowthGood pr R ω T (Real.log M) sc Gs ell ∧ ∃ S : ι,
        CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F S ω) (w S ω) ∧ Survives R ω T ell (F S ω) ∧
        ¬ RequiredFact (1 / (R.leg 0).γ) HH R ω ell (F S ω) (w S ω)} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D₀)) := by
  obtain ⟨Rs0, hRs0, HF⟩ := growth_final pr hpr Amax hAm hE (D₀ + CF + 3) (by linarith) C1 A Adiam
    hC1 hA hAd
  refine ⟨Rs0, hRs0, fun Rs hRs => ?_⟩
  have hRs2 : 2 ≤ Rs := hRs0.trans hRs
  have hcK : 1 ≤ pr.cK := hpr.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Cst, hCst, ε, c, hε, hc, AF0, HF⟩ := HF Rs (C1 * Rs) hRs
  obtain ⟨M1, HS⟩ := growth_sched Cc pr.cK C1 Rs ε hCc hcK hC1 hRs2 hε
  obtain ⟨M2, HB⟩ := growth_budget Cc pr.cK C1 Rs Cst hCc hcK hC1 hRs2 (by linarith)
  refine ⟨min c 1, by positivity, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, HF⟩ := HF AF hAF
  refine ⟨N0, max (max M1 M2) (Real.exp (8 + CF)), ?_⟩
  intro l _ n Ωs _ P _ R Ng M HH T sc Gs obs m ι _ F w hM hp hobs hreg hcard hmeas hA'
  rcases obs.eq_empty_or_nonempty with rfl | ⟨ell₀, hell₀⟩
  · simp
  set K := 1 / (R.leg 0).γ with hK
  have hγ : 0 < (R.leg 0).γ := ((hreg ell₀ hell₀).1.2.1 0).2.2.2.2.1.1
  have hK0 : 0 < K := one_div_pos.2 hγ
  have hpc : pVol l ≤ c * K := hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hK0.le)
  have hpK : pVol l ≤ K := hp.trans (by nlinarith [min_le_right c 1])
  have hM1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hrun : ∀ ell ∈ obs, GrowthRun pr C1 Rs (C1 * Rs) ε c AF N0 (D₀ + CF + 3) R Ng M T sc ell :=
    fun ell he => by
      obtain ⟨h1, h2, h3⟩ := hreg ell he
      exact ⟨h1, growthSched_mono hC1 hRs2 h1.2.2.2.2.2.1 hK0.le le_rfl (min_le_left _ _)
        (HS (min c 1) K (pVol l) M HH T m ell hM1 h1.2.2.2.2.2 h2 h3 (min_le_right _ _) hp)⟩
  -- one candidate at one observation time
  have hone : ∀ ell ∈ obs, ∀ S : ι, gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
      CandOK A Adiam K M T m ell (F S ω) (w S ω) ∧ Survives R ω T ell (F S ω) ∧
      ¬ RequiredFact K HH R ω ell (F S ω) (w S ω)} ≤
      3 * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D₀ + CF + 3))) := fun ell he S => by
    refine (measure_mono ?_).trans
      (HF l n Ωs P R Ng M T sc Gs ell m (F S) (w S) (hrun ell he) hA' (hmeas S))
    rintro ω ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun h5 => h4 (growth_required_of_final h5 ?_)⟩
    exact HB K (pVol l) M HH T m ell hM2 (hreg ell he).1.2.2.2.2.2 (hreg ell he).2.1
      (hreg ell he).2.2 hpK
  -- the volume pays for the candidates
  have hlogV : 8 + CF ≤ Real.log ((l : ℝ) ^ 2) := by
    have h1 : 8 + CF ≤ Real.log M := by
      rw [← Real.log_exp (8 + CF)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hM)
    have h2 := sched_log_le hC1 hRs2 (hreg ell₀ hell₀).1.2.2.2.2.2.1 (hrun ell₀ hell₀).2 ell₀
      (by have := (hrun ell₀ hell₀).2.1; omega) le_rfl
    have h3 := (hreg ell₀ hell₀).2.2
    unfold pVol at h3
    linarith
  set V := (l : ℝ) ^ 2 with hV
  have hV0 : 0 < V := by
    by_contra hcon
    have : V = 0 := le_antisymm (not_lt.1 hcon) (sq_nonneg _)
    rw [this, Real.log_zero] at hlogV
    linarith
  have hexp : ∀ x : ℝ, V ^ x = Real.exp (Real.log V * x) := fun x => Real.rpow_def_of_pos hV0 x
  have hfin : 500 * Real.exp (CF * pVol l) * (3 * V ^ (-(D₀ + CF + 3))) ≤ V ^ (-D₀) := by
    have h15 : (1500 : ℝ) ≤ Real.exp 8 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h1.le 8)
    have hpv : pVol l = 1 + Real.log V := rfl
    calc 500 * Real.exp (CF * pVol l) * (3 * V ^ (-(D₀ + CF + 3)))
        = 1500 * (Real.exp (CF * pVol l) * V ^ (-(D₀ + CF + 3))) := by ring
      _ ≤ Real.exp 8 * (Real.exp (CF * pVol l) * V ^ (-(D₀ + CF + 3))) := by gcongr
      _ = Real.exp (8 + CF - 3 * Real.log V + Real.log V * (-D₀)) := by
          rw [hexp, ← Real.exp_add, ← Real.exp_add, hpv]; ring_nf
      _ ≤ Real.exp (Real.log V * (-D₀)) := Real.exp_le_exp.2 (by linarith)
      _ = V ^ (-D₀) := (hexp _).symm
  -- the union
  calc _ ≤ gridMeasure P (⋃ ell ∈ obs, ⋃ S ∈ (Finset.univ : Finset ι),
        {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
          CandOK A Adiam K M T m ell (F S ω) (w S ω) ∧ Survives R ω T ell (F S ω) ∧
          ¬ RequiredFact K HH R ω ell (F S ω) (w S ω)}) := by
        refine measure_mono ?_
        rintro ω ⟨ell, he, h1, S, h2, h3, h4⟩
        simp only [Set.mem_iUnion]
        exact ⟨ell, he, S, Finset.mem_univ _, h1, h2, h3, h4⟩
    _ ≤ ∑ ell ∈ obs, ∑ S ∈ (Finset.univ : Finset ι),
        3 * ENNReal.ofReal (V ^ (-(D₀ + CF + 3))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun ell he =>
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S _ => hone ell he S))
    _ = ENNReal.ofReal ((obs.card : ℝ) * (Fintype.card ι : ℝ) *
          (3 * V ^ (-(D₀ + CF + 3)))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat, mul_assoc]
    _ ≤ ENNReal.ofReal (V ^ (-D₀)) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hfin)
        have h1 : (obs.card : ℝ) ≤ 500 := by exact_mod_cast hobs
        have : 0 ≤ V ^ (-(D₀ + CF + 3)) := Real.rpow_nonneg hV0.le _
        gcongr

end Anderson2D.Growth
