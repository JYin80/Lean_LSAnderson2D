module

public import AndersonEdge.Common.ReturnData
public import AndersonEdge.Returns.FrozenDecay

/-!
# Decay of the test resolvents

(25.6) [eq:G100] for the state before a return and the residual of any set of tiles, and its sums at
the scaled distance `e^{3t}`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- An operator bound weakens as the constant grows, (25.3) [eq:G97]. -/
private lemma testDecay_opNorm {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The signed part of a change weakens as the size grows, (25.3) [eq:G97]. -/
private lemma testDecay_signed {l : ℕ} [NeZero l] {B : Matrix (Site l) (Site l) ℂ} {K K' X : ℝ}
    (h0 : 0 ≤ K) (hK : K ≤ K') (h : SignedPart B K X) : SignedPart B K' X :=
  ⟨h.real, testDecay_opNorm (mul_nonneg h0 (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) h.norm_le,
    fun x z hxz => h.range_le x z
      ((mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le).trans_lt hxz)⟩

/-- The form bound of a potential weakens as the size grows, (22.3) [eq:G29]. -/
private lemma testDecay_pot {l : ℕ} [NeZero l] {a b : ℝ} {Z : Site l → ℝ} (hab : a ≤ b)
    (h : PotForm a Z) : PotForm b Z := fun f =>
  (h f).trans (by gcongr)

/-- A change of (25.3) [eq:G97] weakens as the size grows. -/
private lemma testDecay_form {l : ℕ} [NeZero l] {Δ : Matrix (Site l) (Site l) ℂ} {K K' X : ℝ}
    (h0 : 0 ≤ K) (hK : K ≤ K') (h : FormChange Δ K X) : FormChange Δ K' X := by
  obtain ⟨Z, B, e, hZ, hB⟩ := h
  exact ⟨Z, B, e, testDecay_pot (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hZ,
    testDecay_signed h0 hK hB⟩

/-- The change of one component weakens as the size grows, (25.3) [eq:G97]. -/
private lemma testDecay_patch {l : ℕ} [NeZero l] {Δ : Matrix (Site l) (Site l) ℂ}
    {S : Finset (Site l)} {K K' X : ℝ} (h0 : 0 ≤ K) (hK : K ≤ K') (h : PatchChange Δ S K X) :
    PatchChange Δ S K' X := by
  obtain ⟨hs, Z, B, e, hZ, hB, h1⟩ := h
  exact ⟨hs, Z, B, e, testDecay_pot (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hZ,
    testDecay_signed h0 hK hB, h1.trans hK⟩

/-- The hypotheses of a return, §25.6 [sub:common-path-6], hold for every larger size. -/
private lemma testDecay_enlarge {l : ℕ} [NeZero l] {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} {cg : CellGrid l}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {q Hn An b τ α t X K K' κ : ℝ} (h0 : 0 ≤ K) (hK : K ≤ K')
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) :
    ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K' κ :=
  { h with
    native := testDecay_form h0 hK h.native
    change_all := testDecay_form h0 hK h.change_all
    change := fun I => testDecay_patch h0 hK (h.change I)
    coeff := fun I => by
      obtain ⟨n, W, D, hP⟩ := h.coeff I
      exact ⟨n, W, D, { hP with
        factors := { hP.factors with
          coeff_le := fun v => (hP.factors.coeff_le v).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ h0 hK 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          cols_le := hP.factors.cols_le.trans hK } }⟩ }

/-- The length `ℓ = ue^{t/2}/h` of the state before a return, §25.4 [sub:common-path-4], lies
between `1` and `l`. -/
private lemma testDecay_ell {l : ℕ} [NeZero l] {p : GoodPar} {C : ℕ → ℝ} {κ ε α u h E t e : ℝ}
    {m₀ : ℂ} {m : ℕ} {H : Matrix (Site l) (Site l) ℂ} {Z : Site l → ℝ} {d : RespData l}
    (hS : RetState p m₀ e κ ε α m C u h E t H Z d) (he : ε ≤ 1) (h0 : 0 ≤ upT u) :
    1 ≤ ellOf d ∧ ellOf d ≤ l := by
  have hsc := hS.scale
  obtain ⟨hh, hh1⟩ := hsc.base.mesh
  have hu : 1 ≤ u := hsc.base.size
  have hu0 : 0 < u := by linarith
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hu0.le _).trans hS.time.1
  have hβ : d.β = Real.exp (-(t + -(2 * Real.log h))) / d.m := by
    have e1 : Real.exp (2 * Real.log h) = h ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hh, sq]
    rw [hS.size.2, hS.size.1, neg_add, neg_neg, Real.exp_add, e1, mul_comm]
  have e0 : ellOf d = u * Real.exp (t / 2) / h := by
    rw [ellOf_elapsed d (by rw [hS.size.1]; exact hu0) hβ, hS.size.1,
      show (t + -(2 * Real.log h)) / 2 = t / 2 + -Real.log h by ring, Real.exp_add, Real.exp_neg,
      Real.exp_log hh]
    ring
  rw [e0]
  have e1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  constructor
  · rw [one_le_div hh]
    exact hh1.trans (one_le_mul_of_one_le_of_one_le hu e1)
  · rw [div_le_iff₀ hh]
    have h1 : Real.log u ≤ upT u := hsc.log_small.trans (mul_le_of_le_one_left h0 he)
    have h2 : u ≤ Real.exp (upT u) := (Real.log_le_iff_le_exp hu0).1 h1
    calc u * Real.exp (t / 2) ≤ Real.exp (upT u) * Real.exp (upT u) :=
          mul_le_mul h2 (Real.exp_le_exp.2 (by linarith [hS.time.2])) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp (2 * upT u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (4 * upT u) := Real.exp_le_exp.2 (by linarith)
      _ ≤ h * l := hsc.side.1
      _ = _ := mul_comm _ _

/-- Every multiple of `1 + log u` is below `u^{.00016}`, the lower end of the times of
§25.1 [sub:common-path-1], for all large `u`. -/
private lemma testDecay_large (K : ℝ) (hK : 0 ≤ K) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    K * (1 + Real.log u) ≤ u ^ (0.00016 : ℝ) := by
  have h1 : ∀ᶠ u : ℝ in Filter.atTop, 2 * K ≤ u ^ (0.00016 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound
    (show (0 : ℝ) < 1 / (2 * K + 1) by positivity)
  obtain ⟨u₀, H⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max u₀ 2, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨a, b⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith [(le_max_right u₀ 2).trans hu]
  have hp : 0 ≤ u ^ (0.00016 : ℝ) := Real.rpow_nonneg hu0.le _
  rw [Real.norm_of_nonneg hp, one_div, ← div_eq_inv_mul] at b
  have b' := (le_abs_self _).trans b
  rw [le_div_iff₀ (by positivity)] at b'
  have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith [(le_max_right u₀ 2).trans hu])
  nlinarith

/-- The residual of any set of tiles is a change `FormChange` of (25.3) [eq:G97], with a power of
`u`. -/
theorem formChange_tiles (κ Ca : ℝ) (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 < C ∧ ∀ (l kt : ℕ) [NeZero l]
    [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    (u h T : ℝ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
    (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ),
    2 ≤ u → 0 < h → h ≤ 1 → TileSum mp μ κ Ca u h T A Fa R BA →
    ∀ (ω : Ω) (S : Finset (TileIndex kt kt)),
      FormChange (tilePt (R ω) S) (u ^ C) (-(2 * Real.log h)) := by
  refine ⟨2 * κ + 1, by linarith, ?_⟩
  intro l kt _ _ Ω mp _ μ u h T A Fa R BA hu hh _ hR ω S
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨s1, s2, s3⟩ := tilePt_size hR hu1 hκ ω S
  have e1 : Real.exp (-(-(2 * Real.log h))) = h ^ 2 := by
    rw [neg_neg, two_mul, Real.exp_add, Real.exp_log hh, sq]
  have e2 : Real.exp (-(2 * Real.log h) / 2) = 1 / h := by
    rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh, one_div]
  have hK : 0 ≤ u ^ (2 * κ + 1) := Real.rpow_nonneg hu0.le _
  refine ⟨fun _ => 0, tilePt (R ω) S, by simp, ?_, s1, ?_, fun x z hxz => ?_⟩
  · exact edgeDefs_potForm_of_le fun _ => by
      rw [abs_zero]
      exact mul_nonneg hK (Real.exp_pos _).le
  · rw [e1]
    refine testDecay_opNorm (mul_nonneg (Real.rpow_nonneg hu0.le _) (sq_nonneg _)) ?_ s2
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)) (sq_nonneg _)
  · rw [e2, mul_one_div, div_lt_iff₀ hh] at hxz
    refine s3 x z ?_
    rw [mul_comm]
    exact (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans_lt hxz

/-- (25.6) [eq:G100]: `|G_test(x, y)| ≤ e^{2t}exp(−e^{−5t/4}r(x, y))` for the inverse with the
residual of any set of tiles added, at the optical field before the return. -/
theorem return_test_decay (p : GoodPar) (hO : p.O.Holds) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1)
    (k : ℕ) (hk : 120 ≤ k ∧ 4 * k ≤ p.k) (κ Ca : ℝ) (hκ : 3 ≤ κ) (C : ℕ → ℝ) (hC : Monotone C)
    (hC1 : ∀ j, 1 ≤ C j) (τ α : ℝ) (hτ : TestExp k (1 / 200) τ α) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt : ℕ) [NeZero l] [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h E t e : ℝ) (m₀ : ℂ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X S : Finset (TileIndex kt kt)) (Z : Site l → ℝ) (d : RespData l),
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A →
      RetState p m₀ e κ ε α (k + 10) C u h E t (tileOp (R ω) X) Z d →
      ∀ x y, ‖gB d (tilePt (R ω) S) x y‖ ≤
        Real.exp (2 * t) * Real.exp (-(Real.exp (-(5 * t / 4)) * (h * torusDist x y))) := by
  obtain ⟨Cpol, Hn, An, -, hF, HT⟩ := returnHyp_tiles p hO hp hq k hk κ Ca hκ C hC hC1
  obtain ⟨CF, -, HF⟩ := formChange_tiles κ Ca (by linarith)
  have hF' : FixedConst (1 / 4) 4 p.O.mlo p.O.mhi k C p.q Hn (max Cpol CF) :=
    { hF with pol := lt_of_lt_of_le hF.pol (le_max_left _ _) }
  obtain ⟨C₀, hC₀, HD⟩ := frozen_decay hF'
  obtain ⟨ε₁, hε₁, HT⟩ := HT τ α hτ
  have hα := hτ.cap.1
  obtain ⟨u₀, h2, HL⟩ := testDecay_large (C₀ / α) (div_nonneg (by linarith) hα.le)
  obtain ⟨ε, hε, x1, x2, x3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ 1 ∧ ε ≤ 1 / u₀ :=
    ⟨min (min ε₁ 1) (1 / u₀), lt_min (lt_min hε₁ one_pos) (one_div_pos.2 (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  refine ⟨ε, hε, ?_⟩
  intro l kt _ _ Ω mp _ μ u h E t e m₀ A Fa R BA ω X S Z d hT hω hS x y
  have hUu : u₀ ≤ u := by
    have h1 := one_div_le_one_div_of_le hε x3
    rw [one_div_one_div] at h1
    exact h1.trans hS.scale.large
  have hu2 : 2 ≤ u := h2.trans hUu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := by unfold upT; positivity
  obtain ⟨hh, hh1⟩ := hS.scale.base.mesh
  obtain ⟨hell, hell'⟩ := testDecay_ell hS x2 hT0
  obtain ⟨cg, hcg, hcy⟩ := cyclicGrid_exists l hell hell'
  have hS' := { hS with scale := hS.scale.mono hε x1 hT0 }
  obtain ⟨Δc, Sc, κc, hR, -, -⟩ := HT l kt Ω mp μ u h E t e m₀ A Fa R BA ω X ∅ Z d cg hcg hcy
    hT hω hS' (fun _ h0 => absurd h0 (Finset.notMem_empty _))
  have hm : d.m = u := hS.size.1
  have hR' := testDecay_enlarge (K' := d.m ^ max Cpol CF) (Real.rpow_nonneg (by rw [hm]; exact
    hu0.le) _) (Real.rpow_le_rpow_of_exponent_le (by rw [hm]; exact hu1) (le_max_left _ _)) hR
  have hΔ : FormChange (tilePt (R ω) S) (d.m ^ max Cpol CF) (-(2 * Real.log h)) := by
    rw [hm]
    exact testDecay_form (Real.rpow_nonneg hu0.le _)
      (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _))
      (HF l kt Ω mp μ u h (upT u) A Fa R BA hu2 hh hh1 hT ω S)
  have hlog : C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t := by
    rw [hm, Real.log_mul (Real.exp_ne_zero _) hu0.ne', Real.log_exp]
    have h1 := (HL u hUu).trans hS.time.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
    linarith
  have key := HD An (1 / 200) τ α hτ l _ _ E d cg Δc Sc t _ κc (by rw [hm]; exact hu1) hlog hR'
    _ hΔ x y
  have e1 : Real.exp (-(-(2 * Real.log h) / 2)) = h := by
    rw [show -(-(2 * Real.log h) / 2) = Real.log h by ring, Real.exp_log hh]
  rw [e1, mul_assoc] at key
  exact key

end AndersonEdge
