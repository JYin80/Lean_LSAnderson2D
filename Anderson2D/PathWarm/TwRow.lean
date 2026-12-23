module

public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TwRowRows
public import Anderson2D.PathWarm.TwRowTests

/-!
# The row lines at the transition

§20, the triangular system (14.6) [wa:triangular] from `s₀/2` and the fourth test with
`X_x = ‖Y_x‖⁴_{4,c}/B_♭`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The sizes of the errors -/

/-- `K(1 + log x)²x^{−d/200} ≤ x^{−d/400}` for large `x`. -/
private theorem TwRow_small (K : ℝ) (hK : 0 ≤ K) : ∀ᶠ x : ℝ in Filter.atTop,
    K * (1 + Real.log x) ^ 2 * x ^ (-(dExp / 200)) ≤ x ^ (-(dExp / 400)) := by
  obtain ⟨M, hM1, hM⟩ := rowNode_small (4 * K) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (M ^ 2)] with x hx
  have hx1 : 1 ≤ x := (one_le_pow₀ hM1).trans hx
  have hx0 : 0 ≤ x := by linarith
  have h := hM (Real.sqrt x) (Real.le_sqrt_of_sq_le hx)
  have e : ∀ r : ℝ, Real.sqrt x ^ (-(2 * r)) = x ^ (-r) := fun r => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]; ring_nf
  rw [show dExp / 100 = 2 * (dExp / 200) by ring, show Real.sqrt x ^ (-(dExp / 200)) =
    x ^ (-(dExp / 400)) by rw [← e]; ring_nf, e, Real.log_sqrt hx0] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)) h
  nlinarith [mul_nonneg hK (show 0 ≤ 3 + 2 * Real.log x by linarith [Real.log_nonneg hx1])]

/-- `x^{−e} ≤ r` for large `x`. -/
private theorem TwRow_pow_small {e r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ (-e) ≤ r :=
  (tendsto_rpow_neg_atTop he).eventually (ge_mem_nhds hr)

/-- The arithmetic of the row budget: with every small quantity at most `u`, `log 𝔪 ≤ aλ`,
`1 + log l ≤ (1 + ab)λ` and `N ≤ 60 log 𝔪`, the row budget is at most `K_eλ²u`. -/
private theorem TwRow_arith_row {u lam a b j R Cs Lm Ll Nn ξ p150 p200 p36 L3 L4 top : ℝ}
    (hu : 0 ≤ u) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) (hR : 0 ≤ R)
    (hCs : 0 ≤ Cs) (hLm : Lm ≤ a * lam) (hLl0 : 0 ≤ Ll)
    (hLl : 1 + Ll ≤ (1 + a * b) * lam) (hN : Nn ≤ 60 * Lm) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ u)
    (h150 : p150 ≤ u) (h200 : 0 ≤ p200) (h200' : p200 ≤ u) (h36 : 0 ≤ p36) (h36' : p36 ≤ u)
    (hL3 : 0 ≤ L3) (hL3' : L3 ≤ u) (hL4 : 0 ≤ L4) (hL4' : L4 ≤ u) (htop0 : 0 ≤ top)
    (htop : top ≤ 3 * u) :
    j * p150 + (Nn + 2) * (j * (p200 + L4 + ξ)) +
        60 * Lm * (top + 2 * R * (p200 + L4) + (Cs * (1 + Ll) * p36 + j * L3)) ≤
      (j + 3 * j * (60 * a + 2) + 60 * a * (3 + 4 * R + Cs * (1 + a * b) + j)) * lam ^ 2 * u := by
  have h1 : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ lam ^ 2 - lam := by nlinarith
  calc _ ≤ j * u + (60 * (a * lam) + 2 * lam) * (j * (u + u + u)) +
        60 * (a * lam) * (3 * u + 2 * R * (u + u) + (Cs * ((1 + a * b) * lam) * u + j * u)) := by
        have h3 : Nn + 2 ≤ 60 * (a * lam) + 2 * lam := by linarith
        gcongr
    _ ≤ _ := by
        have q1 := mul_nonneg (mul_nonneg hj hu) h1
        have q2 := mul_nonneg (mul_nonneg (mul_nonneg ha (by positivity : 0 ≤ 3 + 4 * R + j)) hu) h2
        have q3 := mul_nonneg (mul_nonneg (mul_nonneg hj (by positivity : 0 ≤ 60 * a + 2)) hu) h2
        linear_combination q1 + 60 * q2 + 3 * q3

/-- The arithmetic of the node smallness and of the barrier budget:
`K₂(1 + log 𝔪)²𝔟^{−d/36} + 𝔟^{−d/200} + (l²)^{−4} + (l²)^{−3}/B_* ≤ K_bλ²u` and
`(N + 1)(τ/5 + 𝔟^{−d/200} + (l²)^{−4} + (l²)^{−3}·60 log 𝔪/B_* + 4(T + η)(1 + T + η)³) ≤
K_dλ²u`. -/
private theorem TwRow_arith_fourth {u lam a K₂ Bs Lm Nn τ T η p200 p36 L3 L4 : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hK₂ : 0 ≤ K₂) (hBs : 0 < Bs)
    (hLm0 : 0 ≤ Lm) (hLm : Lm ≤ a * lam) (hN : Nn ≤ 60 * Lm) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ u) (hT0 : 0 ≤ T) (hT : T ≤ u) (hη0 : 0 ≤ η) (hη : η ≤ u) (h200 : 0 ≤ p200)
    (h200' : p200 ≤ u) (h36 : 0 ≤ p36) (h36' : p36 ≤ u) (hL3 : 0 ≤ L3) (hL3' : L3 ≤ u)
    (hL4 : 0 ≤ L4) (hL4' : L4 ≤ u) :
    K₂ * (1 + Lm) ^ 2 * p36 + p200 + L4 + L3 / Bs ≤
        (K₂ * (1 + a) ^ 2 + 2 + 1 / Bs) * lam ^ 2 * u ∧
      (Nn + 1) * (τ / 5 + (p200 + L4 + L3 * (60 * Lm) / Bs) + 4 * (T + η) * (1 + T + η) ^ 3) ≤
        ((60 * a + 1) * (1 / 5 + 2 + 60 * a / Bs + 216)) * lam ^ 2 * u := by
  have h1 : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ lam ^ 2 - lam := by nlinarith
  constructor
  · calc _ ≤ K₂ * (lam + a * lam) ^ 2 * u + u + u + u / Bs := by gcongr
      _ ≤ _ := by
          have q1 := mul_nonneg (by positivity : 0 ≤ (2 + 1 / Bs) * u) h1
          have e : u / Bs = 1 / Bs * u := by ring
          rw [e]
          linear_combination q1
  · calc _ ≤ (60 * (a * lam) + lam) * (u / 5 * lam + (u * lam + u * lam +
          u * (60 * (a * lam)) / Bs) + 4 * (u * lam + u * lam) * (1 + 1 + 1) ^ 3) := by
          have hul : u ≤ u * lam := le_mul_of_one_le_right hu hlam
          have h3 : Nn + 1 ≤ 60 * (a * lam) + lam := by linarith
          have h4 : τ / 5 ≤ u / 5 * lam := by linarith
          have h5 : p200 ≤ u * lam := h200'.trans hul
          have h6 : L4 ≤ u * lam := hL4'.trans hul
          have h7 : T ≤ u * lam := hT.trans hul
          have h8 : η ≤ u * lam := hη.trans hul
          have h9 : T ≤ 1 := hT.trans hu1
          have h10 : η ≤ 1 := hη.trans hu1
          gcongr
      _ = _ := by ring

/-- The budgets of the row lines for large `𝔟`: if the top power is small
(`(j_* + 1)d/10⁴ ≥ A_b(B₀ + 1) + 1`) and `ϑ ≤ d/400`, then the row budget is at most `𝔟^{−ϑ}`,
the node smallness is at most `1/100`, the barrier budget and `t_*` are at most `1/2`. -/
private theorem TwRow_numeric {Ab B₀ Bs : ℝ} {jstar : ℕ} (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀)
    (hBs : 0 < Bs) (hR : Ab * (B₀ + 1) + 1 ≤ ((jstar : ℝ) + 1) * (dExp / 10000)) :
    ∀ᶠ 𝔟 : ℝ in Filter.atTop, ∀ (l : ℕ) [NeZero l] (𝔪 ϑ τm : ℝ) (N : ℕ), 1 ≤ 𝔪 →
      𝔪 ≤ 𝔟 ^ Ab → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → 𝔟 ≤ (l : ℝ) ^ 2 → (N : ℝ) ≤ 60 * Real.log 𝔪 →
      0 ≤ τm → τm ≤ 𝔟 ^ (-(dExp / 200)) → ϑ ≤ dExp / 400 →
      (jstar : ℝ) * 𝔟 ^ (-(dExp / 150)) +
          ((N : ℝ) + 2) * (jstar * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
            𝔟 ^ (-bjExp))) +
          60 * Real.log 𝔪 * row_line_rate 𝔟 l (jstar + 1) ≤ 𝔟 ^ (-ϑ) ∧
      TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
        𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
          1 / 100 ∧
      ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
          4 * (tStar 𝔟 + 𝔟 ^ (-(3 * bjExp / 4))) *
            (1 + tStar 𝔟 + 𝔟 ^ (-(3 * bjExp / 4))) ^ 3) ≤ 1 / 2 ∧
      tStar 𝔟 ≤ 1 / 2 := by
  have hAb0 : 0 ≤ Ab := by linarith
  have hK₂ : 0 ≤ TwRowFourth_K₂ B₀ := (TwRowFourth_K₂_spec hB₀).1.le
  have hCs : 0 ≤ ∑ t ∈ Finset.range jstar, row_line_Cj (t + 1) :=
    Finset.sum_nonneg fun t _ => (wa_triangular_coeff'.choose_spec.1 (t + 1)).le
  filter_upwards [TwRow_small ((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 *
      ((jstar : ℝ) + 1) + (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) *
        (1 + Ab * (B₀ + 1)) + jstar)) (by positivity),
    TwRow_small (TwRowFourth_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) (by positivity),
    TwRow_small ((60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216)) (by positivity),
    TwRow_pow_small (e := dExp / 400) (r := 1 / 100) (by norm_num [dExp]) (by norm_num),
    Filter.eventually_gt_atTop 1] with 𝔟 k1 k2 k3 k4 h𝔟1
  intro l _ 𝔪 ϑ τm N h𝔪1 h𝔪𝔟 hlB h𝔟L hN hτ0 hτ hϑ
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set u := 𝔟 ^ (-(dExp / 200)) with hu
  set lam := 1 + Real.log 𝔟 with hlam
  have hlam1 : 1 ≤ lam := by linarith [Real.log_nonneg h𝔟1.le]
  have hp : ∀ e : ℝ, 0 ≤ 𝔟 ^ e := fun e => Real.rpow_nonneg h𝔟0.le e
  have hL0 : ∀ e : ℝ, 0 ≤ ((l : ℝ) ^ 2) ^ e := fun e => Real.rpow_nonneg (by positivity) e
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])
  have hsm : ∀ e : ℝ, dExp / 200 ≤ e → 𝔟 ^ (-e) ≤ u := fun e he =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)
  obtain ⟨-, -, hT0, hLβ⟩ := rowNode_beta h𝔟1 h𝔟L
  have h100 : 𝔟 ^ (-(dExp / 100)) ≤ u := hsm _ (by norm_num [dExp])
  have hT : tStar 𝔟 ≤ u := hsm _ (by norm_num [bcExp, kwExp, dExp])
  have hη : 𝔟 ^ (-(3 * bjExp / 4)) ≤ u := hsm _ (by norm_num [bjExp, dExp])
  have h36 : 𝔟 ^ (-(dExp / 36)) ≤ u := hsm _ (by norm_num [dExp])
  -- the logarithms
  have hLm0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hLm : Real.log 𝔪 ≤ Ab * lam := by
    have h1 := Real.log_le_log h𝔪0 h𝔪𝔟
    rw [Real.log_rpow h𝔟0] at h1
    linarith [show Ab * lam = Ab + Ab * Real.log 𝔟 by rw [hlam]; ring]
  have hLl : 1 + Real.log l ≤ (1 + Ab * (B₀ + 1)) * lam := by
    have h1 := Real.log_le_log (by linarith) hlB
    rw [Real.log_rpow h𝔪0] at h1
    have h2 := mul_le_mul_of_nonneg_left hLm (by linarith : (0 : ℝ) ≤ B₀ + 1)
    linarith [show (1 + Ab * (B₀ + 1)) * lam = lam + (B₀ + 1) * (Ab * lam) by ring]
  -- the top row
  have htop : 3 * l * (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) ≤ 3 * u := by
    have h1 : (l : ℝ) ≤ 𝔟 ^ (Ab * (B₀ + 1)) := hlB.trans (by
      rw [Real.rpow_mul h𝔟0.le]
      exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith))
    have h2 : (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) ≤ 𝔟 ^ (-(Ab * (B₀ + 1) + 1)) := by
      rw [← Real.rpow_mul_natCast h𝔟0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by push_cast; linarith)
    have h3 := mul_le_mul h1 h2 (pow_nonneg (hp _) _) (hp _)
    rw [← Real.rpow_add h𝔟0, show Ab * (B₀ + 1) + -(Ab * (B₀ + 1) + 1) = -1 by ring] at h3
    linarith [hsm 1 (by norm_num [dExp])]
  have hrow := TwRow_arith_row (R := (jstar : ℝ) + 1) (Nn := N) (hp _) hlam1 hAb0
    (by linarith : (0 : ℝ) ≤ B₀ + 1) (Nat.cast_nonneg jstar) (by positivity) hCs hLm
    (Real.log_nonneg hl1) hLl hN (hp _) (hsm bjExp (by norm_num [bjExp, dExp]))
    (hsm (dExp / 150) (by norm_num [dExp])) (hp _) le_rfl (hp _) h36 (hL0 _)
    ((hLβ (-(3 : ℝ)) (by norm_num)).trans h100) (hL0 _)
    ((hLβ (-(4 : ℝ)) (by norm_num)).trans h100) (by positivity) htop
  obtain ⟨hnode, hglob⟩ := TwRow_arith_fourth (Nn := N) (hp _) hu1 hlam1 hAb0 hK₂ hBs hLm0 hLm hN
    hτ0 hτ hT0 hT (hp _) hη (hp _) le_rfl (hp _) h36 (hL0 _)
    ((hLβ (-(3 : ℝ)) (by norm_num)).trans h100) (hL0 _)
    ((hLβ (-(4 : ℝ)) (by norm_num)).trans h100)
  refine ⟨?_, (hnode.trans k2).trans k4, by linarith, ?_⟩
  · refine le_trans (le_of_eq ?_) ((hrow.trans k1).trans
      (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)))
    unfold row_line_rate
    rw [Nat.add_sub_cancel, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  · have h1 : u ≤ 𝔟 ^ (-(dExp / 400)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    linarith

/-! ### The start of the row lines -/

/-- The start event `twStart'` gives, at the state before the first join, the root, the first
clause of (19.4) [ts:flow] at `s₀` and the rows `‖𝒬^j1‖_∞ ≤ 𝔟^{−d/150}`, `j ≥ 1`, of §19.3. -/
private theorem TwRow_start (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C)
    (B₀ Ab aρ : ℝ) (hB₀ : 31 ≤ B₀) (hAb : 1 ≤ Ab) (haρ : 19 ≤ aρ) :
    ∃ jstar : ℕ, ∀ Ca : ℝ, 0 < Ca → ∀ jmax : ℕ, jstar ≤ jmax → ∃ Ag₀ 𝔪₀ : ℝ,
    ∀ Ag 𝔪 𝔟 : ℝ, Ag₀ ≤ Ag → 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (L₀ : ℝ),
    TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ (ϑ aS bS Csp : ℝ) (Fam : Set (Site l → ℝ)) (ω : GridSpace (Site l) n Ωs),
      ω ∈ twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 c ρ Ca ϑ aS bS Csp jmax m g Fam (k 0) →
      (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome ∧
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).J 0 ≤
          𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) ∧
        ∀ j : ℕ, 1 ≤ j → ∀ x : Site l,
          ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ j *ᵥ fun _ => 1) x‖ ≤
            𝔟 ^ (-(dExp / 150)) := by
  have hCL : (7 : ℝ) ≤ B₀ + 1 := by linarith
  obtain ⟨jstar, hj⟩ := ts_row κ c C hκ hc hC (B₀ + 1) Ab aρ hCL hAb haρ
  refine ⟨jstar, fun Ca hCa jmax hjmax => ?_⟩
  obtain ⟨Ag₀, 𝔪₁, h1⟩ := hj Ca hCa jmax hjmax
  obtain ⟨_, _, 𝔪₂, -, -, h𝔪₂, hnode⟩ := tsEvent_node_caps c C (B₀ + 1) aρ hc hC hCL haρ
  refine ⟨Ag₀, max 𝔪₁ 𝔪₂, ?_⟩
  intro Ag 𝔪 𝔟 hAg h𝔪 L _ E m n Ωs _ P _ g N k L₀ hf ρ ϑ aS bS Csp Fam ω hω
  obtain ⟨h1𝔪, h2𝔪⟩ := max_le_iff.1 h𝔪
  obtain ⟨h𝔟, h𝔟𝔪, h𝔪𝔟, hev, hl32, hlB, hE, hm, hTF, hmesh, hdiv⟩ := hf
  have h𝔪2 : 2 ≤ 𝔪 := h𝔪₂.trans h2𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl7 : 𝔪 ^ 7 ≤ (L : ℝ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hl32
  have hk0 : k 0 ≤ n := (hdiv.1.monotone (Nat.zero_le N)).trans hdiv.2.1
  have hmin : min (k 0) n = k 0 := min_eq_left hk0
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  obtain ⟨⟨hst, hflow, hsplit, hprim, -, -⟩, hcl⟩ := hω
  set g' := truncNodes g (k 0) with hg'
  set ω' := truncSpace (l := L) (Ωs := Ωs) (k 0) ω with hω'
  have hT : g'.time (Fin.last (min (k 0) n)) = dExp * Real.log 𝔟 := by rw [← hks]; rfl
  have hm' : g'.MeshCond ((L : ℝ) ^ 2) Ag₀ := by
    have hne : ∀ k, Nonempty (Ωs k) := fun k => nonempty_of_isProbabilityMeasure (P k)
    have ht := (((truncSpace_law (l := L) P (k 0)).2 E (1 / 𝔪) 0 m g
      (fun k => (hne k).some, 0, 0) 0 (Nat.zero_le _)).2.2.2) g ((L : ℝ) ^ 2) Ag hmesh
    exact le_trans ht (Real.rpow_le_rpow_of_exponent_le tsEvent_V1 (neg_le_neg hAg))
  have hlog : g'.time (Fin.last (min (k 0) n)) ≤ Real.log 𝔪 := by
    rw [hT]
    have hl𝔟 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
      rw [← Real.log_mul (by norm_num) h𝔪0.ne']
      exact Real.log_le_log h𝔟 h𝔟𝔪
    have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2
    rw [show dExp = 1e-10 from rfl]
    linarith [Real.log_nonneg (by linarith : 1 ≤ 𝔪)]
  -- no node of §19.2 stops
  have hstop : min (k 0) n < tsNodeStop true E 𝔪 𝔟 c ρ m g' ω' := by
    have h := ((tsNodeStop_isStopIdx true E 𝔪 𝔟 c ρ m g').2 ω').2 fun i hi => by
      obtain ⟨hsome, hfl⟩ := hflow i hi
      have hmarg := (hnode 𝔪 h2𝔪 𝔟 L hev hl7 hlB E m (hE.2.trans (by linarith [hκ.1])) hm hTF
        (gridX g' (1 / 𝔪) i ω', gridTime g' i) ((rootPath E (1 / 𝔪) ρ m g' ω' i).getD 0) Ca _
        (tsEvent_time_nonneg g' i) ((tsEvent_time_le g' i).trans hlog)
        (tsEvent_bSum_nonneg g' _ i) (tsEventMeas_root E (1 / 𝔪) ρ m g' ω' i hsome) hfl).1
      exact ⟨hsome, tsEvent_margin_ts hmarg, hfl.1, fun _ => hmarg⟩
    omega
  have hrows := h1 𝔪 𝔟 h1𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hev hl7 hlB E hE m hm hTF (min (k 0) n) (truncΩ Ωs (k 0))
    g' hT hm' ω' hstop (fun i hi => (hflow i hi).2) hst hsplit hprim hcl
  obtain ⟨hsome, hJ, -⟩ := hflow _ le_rfl
  simp only [tsDk] at hrows
  dsimp only at hJ
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) ρ m g (k 0) ω _ le_rfl, hmin] at hrows hJ
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω _ le_rfl, hmin] at hsome
  rw [hks] at hJ
  refine ⟨hsome, fun ℰ => ?_⟩
  rw [stagePreE_zero, hks]
  rw [hks] at hrows
  exact ⟨hJ, hrows⟩

/-! ### The row lines -/

/-- The lines of (14.2) [wa:ordinary] of the row step at the node `i'` of stage `s` of the
`ℰ`-process, with a general allowance `B`, under the scalar part of (14.2) at the earlier nodes and
the scalar lines at `i'`: `‖𝒬1‖_∞ ≤ Δ` from the rows (14.6) [wa:triangular], `J₀ ≤ B` from the
fourth test, `B ≤ K𝔟^{−d/12}` from the caps and the `𝒱` line from (13.9) [cl:basic]. -/
private theorem TwRow_core {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv Bs Cob τm : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
    (H : TwRowNode_Run l E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv (rowNode_C₁ (jstar + 1))
      (rowNode_A₁ (jstar + 1)) B jstar m g ℰ k ω N j)
    (hj1 : 1 ≤ jstar) (hBs : 0 < Bs) (hBB : ∀ s, Bs ≤ B s) (h2976 : 2976 * CP ^ 2 ≤ Bs)
    (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t → B s ≤ Real.exp ((t - s) / 4) * B t)
    (hBK : ∀ s, dExp * Real.log 𝔟 ≤ s → B s ≤ 𝔪 / m.im * 𝔟 ^ (-(dExp / 12)))
    (hτ0 : 0 ≤ τm) (hτ100 : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * ((jstar : ℝ) + 1) ≤ 1)
    (hsm : TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (hT0 : 0 ≤ tStar 𝔟) (hT2 : tStar 𝔟 ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η)
    (hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤ η ^ 4 * B (gridTime g (k r)))
    (hX0 : ∀ x, wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass
      (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤ 1 / 8 * B (gridTime g (k 0)))
    (hglob : ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
        4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3) ≤ 1 / 2)
    (hJA : ∀ r ≤ j + 1, JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (𝔟 ^ (-bjExp)))
    (hpre : ∀ q, 1 ≤ q → ∀ x,
      ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)))
    (hrow : (jstar : ℝ) * 𝔟 ^ (-(dExp / 150)) + ((N : ℝ) + 2) * (jstar *
        (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + 𝔟 ^ (-bjExp))) +
          60 * Real.log 𝔪 * row_line_rate 𝔟 l (jstar + 1) ≤ Δ)
    (hob : ∀ d : RespData l, RootState d → OpNormLe (analyticQ d.G d.β) (1 / 4) →
      ∀ Δ : ℝ, Δ ≤ 1 / 2 → (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
      OpNormLe d.Vc (Cob * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)))
    (hCob : 0 ≤ Cob) (hCV : Cob * (1 + Real.log l) ≤ Cv * (1 + Real.log 𝔪))
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 𝔟 CP Cv Δ B m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (hSL : ScalarLines (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i')
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) (gridTime g i') m 𝔟 Δ) :
    RowLines (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i') 𝔟 (Real.log 𝔪) (B (gridTime g i')) Cv Δ := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := h.hc.trans_le h.hcY
  obtain ⟨-, htime, hruns⟩ := TwRowNode_runPath H s i' hsj hlo hhi hlast hOrd
  have hRS := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω H.symm H.mono h𝔪0 hY0 h.h𝔟 s i' hlo hhi
    ((hruns s le_rfl).1 i' hlo (le_min hhi le_rfl))
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · have hP := TwRowRows_path H (jstar + 1) (by omega) le_rfl le_rfl hτ (by push_cast; exact hτR)
      hJA (S₀ := (jstar : ℝ) * 𝔟 ^ (-(dExp / 150))) (fun x => by
        have h2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (jstar + 1 - 1)) =>
          (div_le_self (norm_nonneg _) (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)] :
            (1 : ℝ) ≤ t + 1)).trans (hpre (t + 1) (by omega) x)
        rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel] at h2)
      s i' hsj hlo hhi hlast hOrd x
    have hu1 : ‖((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').Qd *ᵥ fun _ => 1) x‖ ≤
        row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω s i' (jstar + 1) x := by
      unfold row_line_Psi row_line_u
      rw [Nat.add_sub_cancel]
      simpa using Finset.single_le_sum (f := fun t : ℕ =>
        ‖((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1))
        (fun t _ => by positivity) (Finset.mem_range.2 (by omega : 0 < jstar))
    have hsN : (s : ℝ) + 1 ≤ N + 2 := by
      have : (s : ℝ) ≤ N := by exact_mod_cast hsj.trans H.jN
      linarith
    have h3 := mul_le_mul_of_nonneg_right hsN (by positivity : 0 ≤ (jstar : ℝ) *
      (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + 𝔟 ^ (-bjExp)))
    have h5 : gridTime g i' - gridTime g (k 0) ≤ 60 * Real.log 𝔪 := by
      linarith [htime i' le_rfl, tsEvent_time_nonneg g (k 0)]
    have h4 := mul_le_mul_of_nonneg_right h5 (TwRowRows_rate_nonneg (l := l) h𝔟0 (jstar + 1))
    push_cast at hP
    rw [show ((jstar : ℝ) + 1 - 1) = jstar by ring] at hP
    linarith
  · have hX := TwRowFourth_path H hBs hBB h2976 h242 hcap
      hτ0 hτ100 hτ hsm hT0 hT2 hη0 hJoin hX0 hglob s i' hsj hlo hhi hlast
      hOrd
    refine rowBarrier_J_le _ fun a => ?_
    have h1 := hX a
    unfold TwRowFourth_X at h1
    rw [div_lt_one (hBs.trans_le (hBB _)), rowBarrier_w4_D _ hRS a] at h1
    exact h1.le
  · have hm : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').m = 𝔪 / m.im := by
      change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
      field_simp
    rw [hm]
    exact hBK _ (TwRowNode_slo H hlo)
  · obtain ⟨hν, -, -, hQ⟩ := hSL
    have hV := hob _ hRS (lateSteps_opNormLe_mono hQ (Real.rpow_nonneg h𝔟0.le _) h.hQ)
      Δ (h.hΔ.trans (by norm_num)) fun x => by
        have := abs_le.1 (rowNode_y hY0 hν x)
        constructor <;> linarith [this.1, this.2]
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact lateSteps_opNormLe_mono hV (mul_nonneg (mul_nonneg hCob
      (by linarith [Real.log_nonneg hl])) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hCV (Real.sqrt_nonneg _))

/-- §20 [tw:sec]: the row lines at the transition frame. -/
theorem twLines_row (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) :
    TwRowLine κ c C ϑ₁ CspF := by
  intro CP hCP
  refine ⟨2976 * CP ^ 2, by positivity, ?_⟩
  intro t2 ht2 hCPe hB₁ Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  obtain ⟨hCa, -, hBs, -, -⟩ := ht2
  have hB₀0 : 0 ≤ B₀ := by linarith
  have hL₀s : 1 ≤ t6.L₀s := by
    have h1 : 1 ≤ Real.log 16 := (Real.le_log_iff_exp_le (by norm_num)).2
      (by linarith [Real.exp_one_lt_d9])
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := ht6
    linarith
  obtain ⟨jS, hS⟩ := TwRow_start κ c C hκ hc hC B₀ Ab aρ hB₀ hAb haρ
  set jstar : ℕ := max (max jS ⌈(Ab * (B₀ + 1) + 1) * 10 ^ 14⌉₊) 1 with hjstar
  have hj1 : 1 ≤ jstar := le_max_right _ _
  have hRdim : Ab * (B₀ + 1) + 1 ≤ ((jstar : ℝ) + 1) * (dExp / 10000) := by
    have h1 : (Ab * (B₀ + 1) + 1) * 10 ^ 14 ≤ (jstar : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.2 ((le_max_right jS _).trans (le_max_left _ 1)))
    rw [show dExp / 10000 = 1 / 10 ^ 14 by norm_num [dExp], mul_one_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨jstar, fun L₀ hL₀ Cs jmax _ hjmax => ?_⟩
  obtain ⟨AgS, 𝔪S, hS'⟩ := hS t2.Ca hCa jmax
    (((le_max_left _ _).trans (le_max_left _ _)).trans hjmax)
  obtain ⟨Cob, hCob, hob⟩ := ord_basic
  refine ⟨Cob * (B₀ + 1), dExp / 400, by positivity, by norm_num [dExp], fun Cv ϑ h8 => ?_⟩
  obtain ⟨-, -, hCv, hϑ, hϑle⟩ := h8
  dsimp only at hCv hϑ hϑle
  obtain ⟨AgT, 𝔪T, hT⟩ := TwRowTests_steps κ c C Ab ϑ B₀ DS aρ L₀ t2.Bs jstar hc hC hAb hϑ hB₀0
    hDS.le haρ (by linarith) hBs
  obtain ⟨𝔪E, henv⟩ := TwRowNode_env κ c C Ab ϑ hc hC hAb hϑ
  obtain ⟨𝔪C, hcaps⟩ := twLines_caps κ c C Ab t2.Bs hc hC hAb hBs
  obtain ⟨Mb, hMb⟩ := Filter.eventually_atTop.1 ((TwRow_numeric hAb hB₀0 hBs hRdim).and
    ((TwRow_pow_small (e := dExp / 10000) (r := 1 / 242) (by norm_num [dExp]) (by norm_num)).and
      (Filter.eventually_ge_atTop 1)))
  obtain ⟨M9, hM9⟩ := Filter.eventually_atTop.1
    (TwRow_pow_small (e := 0.9) (r := 1 / 8) (by norm_num) (by norm_num))
  obtain ⟨hC₁, hA₁⟩ := rowNode_CA (jstar + 1)
  set C₁ := rowNode_C₁ (jstar + 1) with hC₁def
  set A₁ := rowNode_A₁ (jstar + 1) with hA₁def
  set K : ℝ := TwRowNode_K c with hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (TwRowNode_one_le_K hc)
  refine ⟨max (max AgS AgT) (4 * (A₁ + aρ + 40)), max (max (max 𝔪S 𝔪T) (max 𝔪E 𝔪C))
    (max (max M9 ((max Mb 1) ^ Ab)) (max (max (8000 / 3 * K ^ 18 + 1) (2 * C₁ * K ^ A₁ + 1))
      (max ((jstar : ℝ) + 1) 100))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam ρ s₀ Λ Start
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪S, h𝔪T⟩, h𝔪E, h𝔪C⟩, ⟨h𝔪9, h𝔪b⟩, ⟨h18, hAK⟩, h𝔪j, h𝔪100⟩ := h𝔪
  have hAgS : AgS ≤ max (max AgS AgT) (4 * (A₁ + aρ + 40)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hAgT : AgT ≤ max (max AgS AgT) (4 * (A₁ + aρ + 40)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h := henv B₀ L₀ _ 𝔪 𝔟 l E m n g N k h𝔪E hf
  obtain ⟨hcapH, hmar⟩ := hcaps B₀ L₀ _ 𝔪 𝔟 l E m n g N k h𝔪C hf
  have hstart := hS' _ 𝔪 𝔟 hAgS h𝔪S l E m n Ωs P g N k L₀ hf
  set B : ℝ → ℝ := twBflat t2.Bs 𝔪 𝔟 s₀ with hB
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := h.hc.trans_le h.hcY
  have hBB : ∀ s, t2.Bs ≤ B s := fun s => by
    have : 0 ≤ 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s ^ 4 := by unfold twA; positivity
    rw [hB]; unfold twBflat; linarith
  refine ⟨TwRowTests_set E 𝔪 𝔟 aρ CP Cv (𝔟 ^ (-ϑ)) B jstar m g k,
    hT _ 𝔪 𝔟 hAgT h𝔪T l E m n Ωs P g N k hf CP Cv Cc B hBB, ?_⟩
  intro ℰ hℰ A B' cx d₀ c₀ ω j hj hst hts hjn
  have hs := hℰ.1.1
  obtain ⟨-, h𝔟𝔪, h𝔪𝔟, -, hl32, hlB, -, -, -, hmesh, hk⟩ := hf
  -- the sizes of the side and of the mesh
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have h𝔪2L : 𝔪 ^ 2 ≤ L := pow_le_pow_left₀ h𝔪0.le ((le_self_pow₀ h𝔪1 (by norm_num)).trans hl32) 2
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans h𝔪2L
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have h𝔟L : 𝔟 ≤ L := h𝔟𝔪.trans (le_trans (by nlinarith) h𝔪2L)
  have hmesh4 : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40))) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_right _ _)))
  have hsteps := rowNode_steps g ω h𝔪1 hL1 hK0 (by linarith : 0 < C₁) hA₁ haρ (by linarith)
    (by linarith) hmesh4
  have hk0n : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hk.2.2.1
  have hNT : (N : ℝ) ≤ 60 * Real.log 𝔪 := by
    have h1 := rowNode_stages g k (hL₀s.trans hL₀) hk.2.2.2.2 N le_rfl
    have h3 : gridTime g (k N) = 60 * Real.log 𝔪 := hk.2.2.2.1
    linarith [tsEvent_time_nonneg g (k 0)]
  obtain ⟨hroot0, hst'⟩ := hstart _ _ _ _ _ ω hst
  obtain ⟨hJ0, hpre⟩ := hst' ℰ
  obtain ⟨hρ0, hρV⟩ := TwRowNode_rho (l := l) hc haρ (by linarith)
  have H : TwRowNode_Run l E 𝔪 𝔟 ρ c C (𝔟 ^ (-ϑ)) Ab B₀ CP Cv C₁ A₁ B jstar m g ℰ k ω N j :=
    { env := h, symm := hs, mono := hk.1, jN := hj, kN := hk.2.1, s0 := hks, sw := hk.2.2.2.1
      hρ := hρ0, hρV := hρV, root0 := hroot0, tests := fun r hr => hts r hr
      jump := fun r hr => (hjn r hr).1.1
      stepB := fun i hi hd => (hsteps i hi hd).1
      stepT := fun i hi hd => (hsteps i hi hd).2
      bL := h𝔟L, NT := hNT }
  -- the mesh and the numbers
  have hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ g.mesh := fun i _ =>
    (typicalImproveSteps_time g i).2.2.2.1
  have hτ0 : 0 ≤ g.mesh :=
    (typicalImproveSteps_time g 0).2.2.1.trans (typicalImproveSteps_time g 0).2.2.2.1
  have hτL : g.mesh ≤ L ^ (-(1 : ℝ)) :=
    hmesh4.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hτ𝔪 : g.mesh * 𝔪 ≤ 1 := by
    rw [Real.rpow_neg_one] at hτL
    exact (mul_le_mul hτL h𝔪L h𝔪0.le (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  have hτ100 : g.mesh ≤ 1 / 100 := by nlinarith
  have hτR : g.mesh * ((jstar : ℝ) + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h𝔪j hτ0).trans hτ𝔪
  obtain ⟨-, -, hT0, hLβ⟩ := rowNode_beta h𝔟1 h𝔟L
  have hMb𝔟 : Mb ≤ 𝔟 := by
    by_contra hcon
    have h1 := Real.rpow_lt_rpow h𝔟0.le ((not_le.1 hcon).trans_le (le_max_left Mb 1))
      (by linarith : 0 < Ab)
    linarith
  obtain ⟨hnum, h242, -⟩ := hMb 𝔟 hMb𝔟
  obtain ⟨hrow, hsm, hglob, hT2⟩ := hnum l 𝔪 ϑ g.mesh N h𝔪1 h𝔪𝔟 hlB h𝔟L hNT hτ0
    (hτL.trans ((hLβ _ le_rfl).trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le
      (by norm_num [dExp])))) hϑle
  -- the start of the barrier
  have hRS0 : RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) :=
    rowBarrier_preRS hs hk.1 h𝔪0 hY0 h𝔟1 0 hroot0
  have hX0 : ∀ x, wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass
      (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤ 1 / 8 * B (gridTime g (k 0)) := by
    intro x
    rw [rowBarrier_w4_D _ hRS0 x, hks]
    have h1 := le_ciSup (f := fun a => ∑ b, (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass b *
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).rho a b ^ (2 * 0) *
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).D a b ^ 2) (Finite.bddAbove_range _) x
    have h2 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) ≤ 𝔟 ^ (0.0033 : ℝ) := by
      rw [show 7 * (dExp * Real.log 𝔟) = Real.log 𝔟 * (7 * dExp) by ring,
        ← Real.rpow_def_of_pos h𝔟0, ← Real.rpow_add h𝔟0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    have h3 := mul_le_mul_of_nonneg_right (hM9 𝔪 h𝔪9) (hBs.le.trans (hBB s₀))
    refine le_trans ?_ (hJ0.trans (h2.trans (hmar.trans h3)))
    simpa [RespData.J] using h1
  -- the joins
  have hmass : ∀ i a, 0 ≤ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).mass a := fun i a => by
    have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
    unfold stageDataE
    split_ifs <;> exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le
      (Real.exp_pos _).le)) (one_div_nonneg.2 (mul_pos hγ hY0).le)) (sq_nonneg _)
  have hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).mass
      (Stage.colY (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) x -
        Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 * B (gridTime g (k r)) := by
    intro r hr x
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hmass (k r) a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
      ((hjn r hr).2 x).2 4
    have h2 := (hcapH.2.1 _ (TwRowNode_slo H (r := r) le_rfl)).2.1
    refine (h1.trans_eq ?_).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have e : (𝔟 ^ (-bjExp)) ^ 4 = (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 * 𝔟 ^ (-bjExp) := by
      rw [← Real.rpow_mul_natCast h𝔟0.le, ← Real.rpow_mul_natCast h𝔟0.le, ← Real.rpow_add h𝔟0]
      congr 1
      push_cast
      ring
    rw [mul_pow, e]
    ring
  have hCV : Cob * (1 + Real.log l) ≤ Cv * (1 + Real.log 𝔪) := by
    have h1 := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)) hlB
    rw [Real.log_rpow h𝔪0] at h1
    refine (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log l ≤ (B₀ + 1) * (1 + Real.log 𝔪))
      hCob.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCv (by linarith [Real.log_nonneg h𝔪1])
  have hcore := TwRow_core H hj1 hBs hBB hB₁ h242 (fun s t hs hst => (hcapH.1 s t hs hst).2.2)
    (fun s hs => (hcapH.2.1 s hs).2.2.2) hτ0 hτ100 hτ hτR hsm hT0 hT2 (Real.rpow_nonneg h𝔟0.le _)
    hJoin hX0 hglob (fun r hr => jumpActive'_jumpActive (hjn r hr).1.2.1) hpre hrow
    (fun d hd hQ Δ hΔ hy => (hob l d hd hQ Δ hΔ hy).2) hCob.le hCV
  refine ⟨fun i hi hik hOrd _ hSL => ?_, fun j' hj'1 hj'2 hOrd _ hSL => ?_⟩
  · set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks' : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1)
          (k := s + 1) (by omega) (by omega))
      · rw [h']
        exact lt_of_le_of_lt hik (hk.1 (Nat.lt_succ_self _))
    have e := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk.1 ω s i hks' hlt
    have hres := hcore s i hsj hks' hlt.le (fun h' => le_antisymm (h' ▸ hik) hks')
      (fun i' h1 h2 => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1
        (hCPe ▸ (hOrd i' h1 h2).1)).1) (by rw [e]; exact hSL)
    rw [e] at hres
    exact hres
  · obtain ⟨s, rfl⟩ : ∃ s, j' = s + 1 := ⟨j' - 1, by omega⟩
    have e := stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω s
    have hres := hcore s (k (s + 1)) (by omega) (hk.1.monotone (Nat.le_succ s)) le_rfl
      (fun h' => absurd h' (by omega)) (fun i' h1 h2 => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1
        (hCPe ▸ (hOrd i' h1 h2).1)).1) (by rw [e]; exact hSL)
    rw [e] at hres
    exact hres

end Anderson2D.PathWarm
