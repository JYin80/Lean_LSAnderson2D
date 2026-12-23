module

public import Anderson2D.PathWarm.TrSetsProb
public import Anderson2D.PathWarm.TwWarmPath
public import Anderson2D.PathWarm.PathGram
public import Anderson2D.Source.Defs
public import Anderson2D.Source.PairJoin
public import Anderson2D.Stage.BorelJoinPoinc
public import Anderson2D.Stage.PropAssemblyPath
public import Anderson2D.Return.JumpRest

/-!
# The state conditions on the transition range

The conditions of the source propagation from Proposition 16 [tw:warm], and the column comparison
in the proof of Proposition 18 [tp:path].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Lines of the state conditions -/

/-- For `C⁻¹ = L − i` with `L` symmetric, the diagonal of `N_ω` is that of `ω(L² + ω²)⁻¹`. -/
theorem path_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) (x : Site l) :
    (passiveN d.C w x x).re = passive w (realL d) x x := by
  set L := realL d with hLdef
  have hsa : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; exact hL
  set N := passive w L with hN
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ L) := fun f =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn f
  have hNL : N * L = L * N := by
    have h := (cfc_commute_cfc (fun t : ℝ => w / (t ^ 2 + w ^ 2)) id L).eq
    rwa [cfc_id ℝ L hsa] at h
  have hNw : N * (L * L + (w ^ 2) • 1) = w • (1 : Matrix (Site l) (Site l) ℝ) := by
    have e1 : L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ) =
        cfc (fun t : ℝ => t ^ 2 + w ^ 2) L := by
      rw [cfc_add_const (w ^ 2) (fun t : ℝ => t ^ 2) L (hfin _) hsa, cfc_pow_id L 2 hsa,
        Algebra.algebraMap_eq_smul_one, pow_two L]
    have e2 : w • (1 : Matrix (Site l) (Site l) ℝ) = cfc (fun _ : ℝ => w) L := by
      rw [cfc_const w L hsa, Algebra.algebraMap_eq_smul_one]
    rw [e1, e2, hN, passive, ← cfc_mul _ _ L (hfin _) (hfin _)]
    refine cfc_congr fun t _ => ?_
    have : t ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp
  set Lc : Matrix (Site l) (Site l) ℂ := L.map Complex.ofReal with hLc
  set Nc : Matrix (Site l) (Site l) ℂ := N.map Complex.ofReal with hNc
  have hmm : ∀ A B : Matrix (Site l) (Site l) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hcomm : Nc * Lc = Lc * Nc := by rw [hNc, hLc, ← hmm, ← hmm, hNL]
  have hNc2 : Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) = (w : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M.map Complex.ofReal) hNw
    simp only [hmm] at h
    have e1 : (L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal =
        Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [hLc, ← hmm]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have e2 : (w • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal = (w : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rwa [e1, e2] at h
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hR : passiveC d.C w = (w : ℂ)⁻¹ • ((Lc + (Complex.I * w) • 1) * Nc) := by
    unfold passiveC
    rw [hroot]
    refine Matrix.inv_eq_right_inv ?_
    have e : Lc - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) -
        (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 = Lc - (Complex.I * w) • 1 := by
      rw [sub_sub, ← add_smul]; congr 2; push_cast; ring
    rw [e, Matrix.mul_smul, ← Matrix.mul_assoc]
    have e2 : (Lc - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) *
        (Lc + (Complex.I * w) • 1) = Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      have : Complex.I * (w : ℂ) * (Complex.I * w) = -(w : ℂ) ^ 2 := by
        linear_combination (w : ℂ) ^ 2 * hI
      rw [this, neg_smul]; abel
    have e3 : (Lc * Lc + ((w : ℂ) ^ 2) • 1) * Nc = Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← hcomm,
        Matrix.mul_assoc]
      simp
    rw [e2, e3, hNc2, smul_smul, inv_mul_cancel₀ hwc, one_smul]
  have hLh : Lcᴴ = Lc := by
    ext i j
    have h := congrFun (congrFun hL i) j
    simp only [transpose_apply] at h
    simp [hLc, h]
  have hNs : N.IsSymm := by
    have h : IsSelfAdjoint N := cfc_predicate _ _
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hNh : Ncᴴ = Nc := by
    ext i j
    have h := congrFun (congrFun hNs i) j
    simp only [transpose_apply] at h
    simp [hNc, h]
  have hfin' : passiveN d.C w = Nc := by
    unfold passiveN
    rw [hR, conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_one, hLh, hNh]
    have e1 : star ((w : ℂ)⁻¹) = (w : ℂ)⁻¹ := by simp
    have e2 : star (Complex.I * (w : ℂ)) = -(Complex.I * w) := by simp
    rw [e1, e2, ← smul_sub, Matrix.add_mul, Matrix.mul_add, hcomm]
    have e3 : Lc * Nc + ((Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) * Nc -
        (Lc * Nc + Nc * ((-(Complex.I * w)) • (1 : Matrix (Site l) (Site l) ℂ))) =
        (2 * (Complex.I * w)) • Nc := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_smul, two_mul,
        add_smul]
      abel
    rw [e3, smul_smul, smul_smul]
    have : (2 * Complex.I)⁻¹ * (w : ℂ)⁻¹ * (2 * (Complex.I * w)) = 1 := by
      have := Complex.I_ne_zero
      field_simp
    rw [this, one_smul]
  rw [hfin']
  simp [hNc]

/-- The frame of Proposition 16 [tw:warm] in base `𝔟`: `𝔟 ≤ 2𝔪`, `𝔪 ≤ 𝔟^{A_b}`, the even side
`𝔪^{32} ≤ l ≤ 𝔪^{B₀+1}`, `E` in the window (19.1) [ts:range], a free root, the mesh and the stage
division. -/
def PathFrame (κ Ab B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) {n : ℕ} (g : GridNodes n)
    (N : ℕ) (k : ℕ → ℕ) : Prop :=
  0 < 𝔟 ∧ 𝔟 ≤ 2 * 𝔪 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ Even l ∧ 𝔪 ^ 32 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) ∧
    TsWindow κ 𝔟 E ∧ FreeRoot l E (1 / 𝔪) m ∧ g.MeshCond ((l : ℝ) ^ 2) Ag ∧
    IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k

/-- `c ≤ Y ≤ C(2 + log 𝔪)`, the frame of the free estimates and `|Re m − E| ≤ C/𝔪`, from (19.2)
[ts:root]. -/
theorem path_free (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ Ab B₀ : ℝ, 1 ≤ Ab → 32 ≤ B₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 L₀ Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k ∧ c ≤ m.im ∧ m.im ≤ C * (2 + Real.log 𝔪) ∧
      |(freeZ 𝔪 E m).re - E| ≤ C / 𝔪 := by
  obtain ⟨c, C, hc, hC, h⟩ := ts_free κ hκ
  refine ⟨c, C, hc, hC, fun Ab B₀ hAb hB₀ => ?_⟩
  obtain ⟨m₀, hm₀⟩ := h (B₀ + 1) Ab (by linarith) hAb
  refine ⟨max m₀ 1, ?_⟩
  intro 𝔪 𝔟 L₀ Ag h𝔪 l _ E m n g N k hf
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hg, hk⟩ := hf
  have h1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have hfr := (hm₀ 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 hmb l hl
    ((pow_le_pow_right₀ h1 (by norm_num)).trans hl32) hlB E hE).2 m hm
  obtain ⟨-, hlo, hhi, -, hre, -, -⟩ := (hfr.2 𝔪 (TwUnitFrame_cube_root_le h1) le_rfl m hm).1
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hh2 := TwUnitFrame_heightFn_le E h1
  exact ⟨⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hfr, hg, hk⟩, by nlinarith, by nlinarith, hre⟩

/-- `RunFrame` on the window (19.1) [ts:range]: `C_Y = max(1/c, 3C, 1)` depends on `κ` only. -/
theorem path_runFrame (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ CY : ℝ, 1 ≤ CY ∧
    ∀ Ab B₀ : ℝ, 1 ≤ Ab → 32 ≤ B₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 L₀ Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k := by
  obtain ⟨c, C, hc, hC, h⟩ := path_free κ hκ
  refine ⟨max (1 / c) (max (3 * C) 1), (le_max_right _ _).trans (le_max_right _ _),
    fun Ab B₀ hAb hB₀ => ?_⟩
  obtain ⟨m₀, hm₀⟩ := h Ab B₀ hAb hB₀
  refine ⟨max m₀ (Real.exp 1), ?_⟩
  intro 𝔪 𝔟 L₀ Ag h𝔪 l _ E m n g N k hf
  obtain ⟨-, hlo, hhi, -⟩ := hm₀ 𝔪 𝔟 L₀ Ag ((le_max_left _ _).trans h𝔪) l E m n g N k hf
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hg, hk⟩ := hf
  have hΛ : 1 ≤ Real.log 𝔪 := by
    have := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans h𝔪)
    rwa [Real.log_exp] at this
  refine ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE.2.trans (by linarith [hκ.1]), ?_, ?_, hm, hg, hk⟩
  · refine le_trans ?_ hlo
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) (le_max_left _ _))]
    calc (1 : ℝ) = c * (1 / c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le
  · calc m.im ≤ C * (2 + Real.log 𝔪) := hhi
      _ ≤ 3 * C * Real.log 𝔪 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (by linarith)

/-- A power of `log 𝔪` against a power of `𝔟`: `D(1 + log 𝔪)²𝔪^{−p}` and `D(1 + log 𝔪)𝔟^{−q}`
are at most `𝔟^{−r}` for `r < p`, `r < q`, on `𝔟 ≤ 2𝔪`, `𝔪 ≤ 𝔟^{A_b}`, `𝔪` large. -/
theorem path_small (Ab D p q r : ℝ) (hAb : 1 ≤ Ab) (hD : 0 ≤ D) (hr : 0 < r) (hp : r < p)
    (hq : r < q) : ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    D * (1 + Real.log 𝔪) ^ 2 * 𝔪 ^ (-p) ≤ 𝔟 ^ (-r) ∧
      D * (1 + Real.log 𝔪) * 𝔟 ^ (-q) ≤ 𝔟 ^ (-r) := by
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ p - r ∧ t ≤ (q - r) / Ab :=
    ⟨min (p - r) ((q - r) / Ab), lt_min (by linarith) (div_pos (by linarith) hAb0),
      min_le_left _ _, min_le_right _ _⟩
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop,
      (2 : ℝ) ^ r * D * (1 + Real.log 𝔪) ^ 2 ≤ 𝔪 ^ t := by
    have h1 : (fun x : ℝ => (1 + Real.log x)) =o[Filter.atTop] fun x : ℝ => x ^ (t / 2) := by
      refine Asymptotics.IsLittleO.add ?_ (isLittleO_log_rpow_atTop (by linarith))
      exact (Asymptotics.isLittleO_const_left.2 (Or.inr
        (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by linarith)))))
    have h2 := (h1.pow (two_pos)).const_mul_left ((2 : ℝ) ^ r * D)
    filter_upwards [h2.bound one_pos, Filter.eventually_gt_atTop 0] with x hx hx0
    have e : (x ^ (t / 2)) ^ 2 = x ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [one_mul, e, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le t)] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max M 1, le_max_right _ _, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb => ?_⟩
  have h1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1
  have hMt := hM 𝔪 ((le_max_left _ _).trans h𝔪)
  have h2r : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr.le
  constructor
  · have h3 : (2 * 𝔪) ^ (-r) ≤ 𝔟 ^ (-r) := Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟2 (by linarith)
    refine le_trans ?_ h3
    rw [Real.mul_rpow (by norm_num) h0.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc D * (1 + Real.log 𝔪) ^ 2 * 𝔪 ^ (-p) * 2 ^ r
        = (2 : ℝ) ^ r * D * (1 + Real.log 𝔪) ^ 2 * 𝔪 ^ (-p) := by ring
      _ ≤ 𝔪 ^ t * 𝔪 ^ (-p) := by gcongr
      _ = 𝔪 ^ (t - p) := by rw [← Real.rpow_add h0]; ring_nf
      _ ≤ 𝔪 ^ (-r) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  · have h4 : D * (1 + Real.log 𝔪) ≤ 𝔟 ^ (q - r) := by
      have h5 : D * (1 + Real.log 𝔪) ≤ (2 : ℝ) ^ r * D * (1 + Real.log 𝔪) ^ 2 := by
        have h6 : 1 + Real.log 𝔪 ≤ (1 + Real.log 𝔪) ^ 2 := by nlinarith
        calc D * (1 + Real.log 𝔪) ≤ D * (1 + Real.log 𝔪) ^ 2 := by gcongr
          _ = 1 * (D * (1 + Real.log 𝔪) ^ 2) := by ring
          _ ≤ (2 : ℝ) ^ r * (D * (1 + Real.log 𝔪) ^ 2) := by gcongr
          _ = _ := by ring
      calc D * (1 + Real.log 𝔪) ≤ 𝔪 ^ t := h5.trans hMt
        _ ≤ 𝔪 ^ ((q - r) / Ab) := Real.rpow_le_rpow_of_exponent_le h1 ht2
        _ ≤ (𝔟 ^ Ab) ^ ((q - r) / Ab) :=
          Real.rpow_le_rpow h0.le hmb (div_nonneg (by linarith) hAb0.le)
        _ = 𝔟 ^ (q - r) := by rw [← Real.rpow_mul h𝔟.le]; congr 1; field_simp
    calc D * (1 + Real.log 𝔪) * 𝔟 ^ (-q) ≤ 𝔟 ^ (q - r) * 𝔟 ^ (-q) := by gcongr
      _ = 𝔟 ^ (-r) := by rw [← Real.rpow_add h𝔟]; ring_nf

/-- `𝔟^{−q} ≤ ε` and `1 < 𝔟` for large `𝔪 ≤ 𝔟^{A_b}`. -/
theorem path_pow (Ab q ε : ℝ) (hAb : 1 ≤ Ab) (hq : 0 < q) (hε : 0 < ε) :
    ∃ 𝔪₀ : ℝ, 1 < 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 1 < 𝔟 ∧ 𝔟 ^ (-q) ≤ ε := by
  have hAb0 : 0 < Ab := by linarith
  refine ⟨max 2 ((1 / ε) ^ (Ab / q)), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 hmb
  have h2 : 2 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hn) hAb0.le
    linarith
  refine ⟨h𝔟1, ?_⟩
  have h3 : (1 / ε) ^ (Ab / q) ≤ 𝔟 ^ Ab := ((le_max_right _ _).trans h𝔪).trans hmb
  have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ q / Ab)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul h𝔟.le] at h4
  have e1 : Ab / q * (q / Ab) = 1 := by field_simp
  have e2 : Ab * (q / Ab) = q := by field_simp
  rw [e1, e2, Real.rpow_one] at h4
  rw [Real.rpow_neg h𝔟.le]
  exact inv_le_of_inv_le₀ hε (by rwa [one_div] at h4)

/-- `SrcState` line by line at one state with the bounds (14.2) [wa:ordinary] and (21.4)
[tr:inputs]: the root, the field, the inverse, the sum `J₀/K + ‖𝒱‖² + kk/K` and the smoothing
line. -/
theorem path_srcState {d d₀ : RespData l} {c₀ s 𝔪 𝔟 A B CP C CI Cb Δ ϑ C₁ b : ℝ} {m : ℂ} {kk : ℕ}
    (hd : RootState d) (hI : TrInputs d 𝔪 𝔟 CP CI Cb ϑ)
    (hO : Ordinary d d₀ c₀ s m 𝔟 (Real.log 𝔪) A B CP C Δ) (hCI : 0 ≤ CI) (h1 : CI ≤ C₁)
    (h2 : CP ≤ C₁) (hϑ : 𝔟 ^ (-ϑ) ≤ 1 / 2) (h𝔟 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 16)
    (hsum : (1 + C ^ 2 * (1 + Real.log 𝔪) ^ 2) * 𝔪 ^ (-(0.069 : ℝ)) + kk / d.m ≤ b) :
    SrcState d C₁ b kk := by
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy, hε, -, -, -, hdet, hinv, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, -, hV, -, -, -, hP⟩ := hO
  have hy0 : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, H, E, -, hν, -⟩ := hd
    exact fun x => hν.2.2 x
  have hc : ∀ x, 0 ≤ d.mass x := fun x =>
    mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b) (by simp)) (sq_nonneg _)
  have hf : ∀ p f, 0 ≤ fieldNorm p d.mass f := fun p f =>
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x) (Real.rpow_nonneg (abs_nonneg _) _)) _
  -- the positive solution
  refine ⟨⟨hm, hβ, hy0, hdiag, hL, hroot⟩, fun x => ?_, hdet, fun f => ?_, ?_, fun f => ?_⟩
  · -- `1/2 ≤ y ≤ 2`, from (20.2) [tw:bounds]
    have := abs_le.1 ((hy x).trans hϑ)
    constructor <;> linarith
  · -- `‖(1 − Q)⁻¹‖ ≤ C₁`
    refine (hinv f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCI h1 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · -- `J₀/K + ‖𝒱‖² + kk/K`, from `B/K ≤ 𝔪^{−.069}` and the bound of `𝒱`
    have hop : opNorm d.Vc ^ 2 ≤ C ^ 2 * (1 + Real.log 𝔪) ^ 2 * (d.J 0 / d.m) := by
      have h3 : opNorm d.Vc ≤ |C * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)| :=
        csInf_le ⟨0, fun _ h => h.1⟩ ⟨abs_nonneg _, fun f => by rw [sq_abs]; exact hV f⟩
      have h4 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ h => h.1
      calc opNorm d.Vc ^ 2 ≤ |C * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)| ^ 2 :=
            pow_le_pow_left₀ h4 h3 2
        _ = _ := by rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hJ0 hm.le)]
    have h5 : d.J 0 / d.m + C ^ 2 * (1 + Real.log 𝔪) ^ 2 * (d.J 0 / d.m) ≤
        (1 + C ^ 2 * (1 + Real.log 𝔪) ^ 2) * 𝔪 ^ (-(0.069 : ℝ)) := by
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_left hε (by positivity)
    linarith
  · -- the smoothing line with the factor `1/16`, from the last line of (14.2)
    refine (hP f).trans (add_le_add (mul_le_mul_of_nonneg_right h2 (hf 1 f))
      (mul_le_mul_of_nonneg_right h𝔟 (hf 2 f)))

/-- The diagonal bound (15.7) [co:diag] at `p = 1.02` from the passive line of (14.2)
[wa:ordinary], with the constant `2^{2.02}/(1 − 2^{−.02})`. -/
theorem path_diag {d : RespData l} {𝔪 𝔟 CP CI Cb ϑ : ℝ} (hd : RootState d)
    (hI : TrInputs d 𝔪 𝔟 CP CI Cb ϑ) (x : Site l) :
    dpow 1.02 (realL d) x x ≤
      (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP * jumpW d x := by
  obtain ⟨hm, hβ, hroot, hL, -, -, -, hp, -⟩ := hI
  have hy0 : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, H, E, -, hν, -⟩ := hd
    exact fun x => hν.2.2 x
  refine diag_le (by norm_num) (by norm_num) hL (fun k z => ?_) x
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hw : d.m * d.mass z = jumpW d z := by
    simp only [RespData.mass, RespData.h, jumpW]
    field_simp
  have hw0 : 0 < jumpW d z := mul_pos hβ (pow_pos (hy0 z) 2)
  have h := hp (2 ^ k) h2 z
  rwa [hw, div_le_iff₀ hw0, path_passive d hroot hL (by positivity) z] at h

/-- `SrcJoinOK` at one join: Proposition 9 [co:jump] at the incoming state `d` gives the root at the
corrected state and the sandwich form (15.11) [co:sand]. -/
theorem path_join (Ab B₀ CP CI Cb ϑ C aS bS Cc Cg : ℝ) (hAb : 1 ≤ Ab) (hC : 0 < C) (haS : 0 < aS)
    (hbS : 0 < bS) (hb1 : bS < 1) (hCc : 0 < Cc) (hCg : 0 < Cg) (hϑ : 0 < ϑ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ R : ℝ, 1 ≤ R → R ≤ 𝔟 ^ dExp →
    ∀ (d d₀ : RespData l) (c₀ s A B C₁ : ℝ), RootState d → TrInputs d 𝔪 𝔟 CP CI Cb ϑ →
    (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP ≤ C₁ →
    JumpHyp d d₀ c₀ s 𝔪 𝔟 A B C aS bS R → 0 < A → LocalPoinc d Cg →
    ∀ (κ : Type) (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ), CellGeom d cell Cc →
    (∀ i, SymOpLe (Φ i) (𝔟 ^ (-bcExp)) ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
    JumpOk d (cellEtot cell V Φ) (tStar 𝔟) ∧
      SrcJoinOK d (jumpState d (cellEtot cell V Φ) (tStar 𝔟)) 𝔟 C₁ := by
  obtain ⟨m₁, hj⟩ := jump_rest' C aS bS (B₀ + 1) Ab Cc Cg hC haS hbS hb1 hAb hCc hCg
  obtain ⟨m₂, -, hs₂⟩ := path_pow Ab (3 * bsExp / 4) (1 / 2) hAb (by norm_num [bsExp])
    (by norm_num)
  obtain ⟨m₃, -, hs₃⟩ := path_pow Ab ϑ (1 / 2) hAb hϑ (by norm_num)
  refine ⟨max m₁ (max m₂ m₃), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl hlB R hR1 hR2 d d₀ c₀ s A B C₁ hd hI hC₁ hJ hA hP κ cell V Φ hG hAl
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔟1, hζ⟩ := hs₂ 𝔪 𝔟 h𝔪.2.1 h𝔟 hmb
  have hϑ2 := (hs₃ 𝔪 𝔟 h𝔪.2.2 h𝔟 hmb).2
  have hdg := path_diag hd hI
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy, -⟩ := hI
  have hy0 : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, H, E, -, hν, -⟩ := hd
    exact fun x => hν.2.2 x
  obtain ⟨hok, ⟨u, F, t₁, t₂, t₃, ht, ht3, hu, hr, hF, hν', hC', hRF⟩, hdiag', hβ', hroot', hL',
    -⟩ := hj 𝔪 𝔟 h𝔪.1 h𝔟 h𝔟2 hmb l hl hlB R hR1 hR2 d d₀ c₀ s A B hJ hA hβ hroot hL hdiag hP κ
      cell V Φ hG hAl
  refine ⟨hok, ?_⟩
  set d' := jumpState d (cellEtot cell V Φ) (tStar 𝔟) with hd'
  have hm' : d'.m = d.m := by rw [hd', jumpState]; split_ifs; rfl
  have hβe : d'.β = d.β := by rw [hd', jumpState]; split_ifs; rfl
  have ht1 : 0 ≤ t₁ := (norm_nonneg _).trans (hu 0)
  have ht2 : 0 ≤ t₂ := (abs_nonneg _).trans (hr 0)
  have hb1' : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(3 * bsExp / 4)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, bsExp])
  have hb2 : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-bsExp) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, bsExp])
  have hy' : ∀ x, 0 < d'.y x := fun x => by
    have e : d'.y x = d.y x * (1 + (u x).im) := by
      change (d'.ν x).im = _
      rw [hν']
      simp [RespData.y]
      ring
    have h1 := (Complex.abs_im_le_norm (u x)).trans (hu x)
    rw [e]
    exact mul_pos (hy0 x) (by linarith [(abs_le.1 h1).1])
  -- the clauses of `SrcJoinOK`: root before, root after, field, (15.7), sandwich form
  refine ⟨⟨hm, hβ, hy0, hdiag, hL, hroot⟩, ⟨hm' ▸ hm, hβ', hy', hdiag', hL', hroot'⟩, fun x => ?_,
    fun x => (hdg x).trans (mul_le_mul_of_nonneg_right hC₁ (mul_pos hβ (pow_pos (hy0 x) 2)).le), ?_⟩
  · have := abs_le.1 ((hy x).trans hϑ2)
    constructor <;> linarith
  · exact jumpSand_of_rest hm' hβe hζ ⟨u, F, _, t₂, t₃, ht3, by linarith, by linarith, hr, hF, hν',
      hC', hRF⟩

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- An incoming state with positive field is a positive solution with a root. -/
theorem path_preRoot (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hy : ∀ x, 0 < (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).y x) :
    (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome ∧ RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) := by
  rcases prop_asm_pre_state E 𝔪 𝔟 ρ m g hs hk h𝔪 hY h𝔟 ω j with h | h
  · exact ⟨h.1, h.2.1⟩
  · have := hy 0
    simp [RespData.y, h.2] at this

/-- A node state from the first join on with positive field is a positive solution. -/
theorem path_dataRoot (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hi : k 0 ≤ i)
    (hy : ∀ x, 0 < (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).y x) :
    RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := by
  rcases prop_asm_data_state E 𝔪 𝔟 ρ m g hs hk h𝔪 hY h𝔟 ω hi with h | h
  · exact h.2
  · have := hy 0
    simp [RespData.y, h.2] at this

end Run

/-- The state conditions of `SourceRunStmt` on the transition range: `C₁` depends on `κ`-constants
and `B₀`; on every history with the prefix bounds of Proposition 16 [tw:warm] at join `j`,
`SrcJoinOK` holds at the joins `j' ≤ j`, and `SrcState` with `a_b = .005` at every state of the
stages `j' < j`, for every number `kk` of sites with `kk/K ≤ C_μ(1 + log 𝔪)𝔟^{−.01}`. -/
theorem path_states (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (CP B₀ : ℝ) (hCP : 0 < CP) (hB₀ : 32 ≤ B₀) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ Cc Cμ Ab aρ Bs ϑ C aS bS L₀ : ℝ, ∀ (Mo : ℕ) (Cm : ℕ → ℝ), 0 < Cμ →
    1 ≤ Ab → 0 < ϑ → 0 < aS → 0 < bS → bS < 1 → ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ (κc : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κc),
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    ∀ (Fam : Set (Site l → ℝ)) (j : ℕ) (ω : GridSpace (Site l) n Ωs), j ≤ N →
    TwPrefix' E 𝔪 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k Fam Mo Cm j ω →
    (∀ j' ≤ j, SrcJoinOK (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (stageData' E 𝔪 𝔟 ρ m g c k ω (k j')) 𝔟
      C₁) ∧
    ∀ kk : ℕ, (kk : ℝ) / (𝔪 / m.im) ≤ Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) →
      ∀ j' < j, ∀ i ≤ k (j' + 1) - k j',
        SrcState (stageDs E 𝔪 𝔟 ρ m g c k ω j' i) C₁ (𝔟 ^ (-(0.005 : ℝ))) kk := by
  obtain ⟨CI, Cb, hCI, hCb, hI⟩ := tr_inputs CP B₀ hCP (by linarith)
  obtain ⟨cf, Cf, hcf, hCf, hfree⟩ := path_free κ hκ
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ,
      Cd = (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) := ⟨_, rfl⟩
  refine ⟨max 1 (max CI (max CP (Cd * CP))), le_max_left _ _, ?_⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max 1 (max CI (max CP (Cd * CP))) := ⟨_, rfl⟩
  rw [← hC₁]
  have hC1 : CI ≤ C₁ := hC₁ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : CP ≤ C₁ := hC₁ ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP ≤ C₁ := by
    rw [← hCd, hC₁]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  intro Cc Cμ Ab aρ Bs ϑ C aS bS L₀ Mo Cm hCμ hAb hϑ haS hbS hb1
  -- a constant `C ≤ 0` admits no history
  rcases le_or_gt C 0 with hC0 | hC
  · obtain ⟨m₀, -, hs₀⟩ := path_pow Ab ϑ (1 / 2) hAb hϑ (by norm_num)
    refine ⟨m₀, ?_⟩
    intro 𝔪 𝔟 Ag h𝔪 l _ E m n Ωs _ g N k hf ρ κc c _ _ Fam j ω _ hpre
    exfalso
    have h := ((hpre.2.2 0 (Nat.zero_le _)).2.1 0)
    have h1 : ((stagePre' E 𝔪 𝔟 ρ m g c k ω 0).ν 0) = 0 :=
      norm_le_zero_iff.1 (h.1.trans hC0)
    have h2 := (hpre.2.2 0 (Nat.zero_le _)).1.2.1.1 0
    have h3 := (hs₀ 𝔪 𝔟 h𝔪 hf.1 hf.2.2.1).2
    rw [RespData.y, h1] at h2
    norm_num at h2
    linarith
  obtain ⟨m₁, hI⟩ := hI Ab ϑ hAb hϑ
  obtain ⟨m₂, hfree⟩ := hfree Ab B₀ hAb hB₀
  obtain ⟨m₃, hjn⟩ := path_join Ab B₀ CP CI Cb ϑ C aS bS (max Cc 1) (6400 / cf + 800) hAb hC haS hbS
    hb1 (lt_max_of_lt_right one_pos) (by positivity) hϑ
  obtain ⟨m₄, hlp⟩ := BorelJoinPoinc_localPoinc (twUnitFrame κ cf Cf 0 fun _ _ _ _ _ _ _ _ => 0) hcf
    (twUnitFrame_base _ _ _ _ _) (twUnitFrame_root _ _ _ _ _ hcf hCf)
    (twUnitFrame_symbol _ _ _ _ _) Ab hAb
  obtain ⟨m₅, h15, hs₅⟩ := path_small Ab (2 * (1 + C ^ 2) + 2 * Cμ) 0.069 0.01 0.005 hAb
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m₆, h16, hs₆⟩ := path_pow Ab ϑ (1 / 2) hAb hϑ (by norm_num)
  obtain ⟨m₇, h17, hs₇⟩ := path_pow Ab (dExp / 10000) (1 / 16) hAb (by norm_num [dExp])
    (by norm_num)
  refine ⟨max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max m₆ m₇))))), ?_⟩
  intro 𝔪 𝔟 Ag h𝔪 l _ E m n Ωs _ g N k hf ρ κc c hA hG Fam j ω hj hpre
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := h𝔪
  obtain ⟨hfr, hlo, -, -⟩ := hfree 𝔪 𝔟 L₀ Ag hm2 l E m n g N k hf
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hg, hk⟩ := hf
  have h𝔪1 : 1 ≤ 𝔪 := h15.trans hm5
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hcf.trans_le hlo
  obtain ⟨h𝔟1, hy2⟩ := hs₆ 𝔪 𝔟 hm6 h𝔟 hmb
  have hs : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  obtain ⟨hkm, -, hk0, -, -⟩ := hk
  obtain ⟨-, hD, hP⟩ := hpre
  have hypos : ∀ d : RespData l, (∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) → ∀ x, 0 < d.y x := fun d h x => by
    have := (abs_le.1 ((h x).trans hy2)).1
    linarith
  have hDr : ∀ i, k 0 ≤ i → i ≤ k j → RootState (stageData' E 𝔪 𝔟 ρ m g c k ω i) := fun i h1 h2 =>
    path_dataRoot E 𝔪 𝔟 ρ m g _ k hs hkm h𝔪0 hY h𝔟1 ω i h1 (hypos _ (hD i h1 h2).2.1.1)
  have hPr : ∀ j' ≤ j, (stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j').isSome ∧
      RootState (stagePre' E 𝔪 𝔟 ρ m g c k ω j') := fun j' h1 =>
    path_preRoot E 𝔪 𝔟 ρ m g _ k hs hkm h𝔪0 hY h𝔟1 ω j' (hypos _ (hP j' h1).1.2.1.1)
  have hDI : ∀ i, k 0 ≤ i → i ≤ k j →
      TrInputs (stageData' E 𝔪 𝔟 ρ m g c k ω i) 𝔪 𝔟 CP CI Cb ϑ := fun i h1 h2 =>
    hI 𝔪 𝔟 hm1 h𝔟 h𝔟2 hmb l hlB _ _ _ _ m _ _ _ C (hDr i h1 h2) (hD i h1 h2).1 (hD i h1 h2).2.1
      (twBflat_le_twB h𝔪0)
  have hPI : ∀ j' ≤ j, TrInputs (stagePre' E 𝔪 𝔟 ρ m g c k ω j') 𝔪 𝔟 CP CI Cb ϑ := fun j' h1 =>
    hI 𝔪 𝔟 hm1 h𝔟 h𝔟2 hmb l hlB _ _ _ _ m _ _ _ C (hPr j' h1).2 (hP j' h1).1.1 (hP j' h1).1.2.1
      (twBflat_le_twB h𝔪0)
  constructor
  · intro j' hj'
    have hjN := hj'.trans hj
    have hsj : dExp * Real.log 𝔟 ≤ gridTime g (k j') :=
      hk0 ▸ stb_time_mono g (hkm.monotone (Nat.zero_le _))
    have hd1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
    have hR2 : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j')) ≤ 𝔟 ^ dExp :=
      max_le hd1 (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith)))
    have hA0 : 0 < twA 𝔪 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j')) := by unfold twA; positivity
    have hh : (stagePre' E 𝔪 𝔟 ρ m g c k ω j').h =
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).h * Real.exp (-gridTime g (k j')) :=
      BorelJoinPoinc_baseData_h _ E E (1 / 𝔪) m.im _ _ _
    have hLP := hlp B₀ L₀ Ag 𝔪 𝔟 l E m n g N k hm4 hfr (stagePre' E 𝔪 𝔟 ρ m g c k ω j')
      (gridTime g (k j')) hsj hh (hP j' hj').2.2.2.1
    obtain ⟨hok, hjo⟩ := hjn 𝔪 𝔟 hm3 h𝔟 h𝔟2 hmb l hl hlB _ (le_max_left _ _) hR2 _ _ _ _ _ _ C₁
      (hPr j' hj').2 (hPI j' hj') hC3 (hP j' hj').2 hA0 hLP κc (c.cell j') (c.V j' ω) (c.Φ j' ω)
      (twWarmPath_geom_mono (le_max_left _ _) (hG j' ω hjN)) (hA j' ω hjN)
    have hEe : stageCorrE' c j' ω = cellEtot (c.cell j') (c.V j' ω) (c.Φ j' ω) :=
      stageCorrE'_eq_cellEtot c j' ω fun i => ((hA j' ω hjN) i).1.1
    rw [← hEe] at hok hjo
    have hjoin := prop_asm_data_join E 𝔪 𝔟 ρ m g hs hkm h𝔪0 hY (hPr j' hj').1 hok
    change SrcJoinOK _ (stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω (k j')) 𝔟 C₁
    rw [hjoin]
    exact hjo
  · intro kk hkk j' hj' i hi
    have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    obtain ⟨hsa, hsb⟩ := hs₅ 𝔪 𝔟 hm5 h𝔟 h𝔟2 hmb
    have hb16 := (hs₇ 𝔪 𝔟 hm7 h𝔟 hmb).2
    have hsum : (1 + C ^ 2 * (1 + Real.log 𝔪) ^ 2) * 𝔪 ^ (-(0.069 : ℝ)) +
        kk / (1 / (1 / 𝔪 * m.im)) ≤ 𝔟 ^ (-(0.005 : ℝ)) := by
      have e : (1 : ℝ) / (1 / 𝔪 * m.im) = 𝔪 / m.im := by field_simp
      rw [e]
      have hp0 : 0 ≤ 𝔪 ^ (-(0.069 : ℝ)) := by positivity
      have hq0 : 0 ≤ 𝔟 ^ (-(0.01 : ℝ)) := by positivity
      have h1 : 1 ≤ (1 + Real.log 𝔪) ^ 2 := one_le_pow₀ (by linarith)
      have h2 : (1 + C ^ 2 * (1 + Real.log 𝔪) ^ 2) * 𝔪 ^ (-(0.069 : ℝ)) ≤
          𝔟 ^ (-(0.005 : ℝ)) / 2 := by
        have : 2 * ((1 + C ^ 2 * (1 + Real.log 𝔪) ^ 2) * 𝔪 ^ (-(0.069 : ℝ))) ≤
            (2 * (1 + C ^ 2) + 2 * Cμ) * (1 + Real.log 𝔪) ^ 2 * 𝔪 ^ (-(0.069 : ℝ)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hp0
          nlinarith [mul_nonneg hCμ.le (sq_nonneg (1 + Real.log 𝔪))]
        linarith
      have h3 : Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) ≤ 𝔟 ^ (-(0.005 : ℝ)) / 2 := by
        have : 2 * (Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ))) ≤
            (2 * (1 + C ^ 2) + 2 * Cμ) * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hq0
          nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + C ^ 2) (by linarith : 0 ≤ 1 + Real.log 𝔪)]
        linarith
      linarith
    have hkj : k (j' + 1) ≤ k j := hkm.monotone hj'
    have hk0' : k 0 ≤ k j' := hkm.monotone (Nat.zero_le _)
    unfold stageDs
    split_ifs with h
    · have h1 : k 0 ≤ k j' + i := by omega
      have h2 : k j' + i ≤ k j := by omega
      have hmm : (stageData' E 𝔪 𝔟 ρ m g c k ω (k j' + i)).m = 1 / (1 / 𝔪 * m.im) := by
        change (stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω (k j' + i)).m = _
        simp [stageDataE, not_lt.2 h1, baseData]
      exact path_srcState (hDr _ h1 h2) (hDI _ h1 h2) (hD _ h1 h2).1 hCI.le hC1 hC2 hy2 hb16
        (by rw [hmm]; exact hsum)
    · exact path_srcState (hPr _ hj').2 (hPI _ hj') (hP _ hj').1.1 hCI.le hC1 hC2 hy2 hb16 hsum

/-! ### The column comparison -/

/-- At a positive solution with `C⁻¹ = L − i`, `L` real symmetric, the resolvent `G` is
symmetric. -/
private theorem path_G_symm {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hL : (realL d).IsSymm)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (x z : Site l) : d.G x z = d.G z x := by
  have hdet : IsUnit d.C.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h] at hroot
    have h1 := congrArg Complex.im (congrFun (congrFun hroot 0) 0)
    simp at h1
  have hsymm : (d.C⁻¹)ᵀ = d.C⁻¹ := by
    rw [hroot, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hC : d.Cᵀ = d.C := by
    have h1 : (d.C⁻¹)⁻¹ = d.C := Matrix.nonsing_inv_nonsing_inv _ hdet
    conv_rhs => rw [← h1, ← hsymm]
    rw [← transpose_nonsing_inv, h1]
  have h := congrFun (congrFun hC z) x
  simp only [transpose_apply, RespData.C, of_apply] at h
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hsx : (Real.sqrt (d.y x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hsz : (Real.sqrt (d.y z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy z)).ne'
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb hsx) hsz) ?_
  linear_combination h

/-- The column identity `βΣ_x|G_xz|⁴ = (y_z²/K) Σ_x c_x D_xz²` and the bound by `J₀`:
`βΣ_x|G_xz|⁴ ≤ y_z² J₀/K`. -/
private theorem path_column {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hG : ∀ x z, d.G x z = d.G z x) (z : Site l) :
    d.β * ∑ x, ‖d.G x z‖ ^ 4 ≤ d.y z ^ 2 * d.J 0 / d.m := by
  have hC : ∀ a b : Site l, ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    intro a b
    have e : d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) :=
      rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hβ.le,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  have hterm : ∀ x, d.mass x * d.D z x ^ 2 = d.β * d.m / d.y z ^ 2 * ‖d.G x z‖ ^ 4 := by
    intro x
    have hyx := (hy x).ne'
    have hyz := (hy z).ne'
    simp only [RespData.D, RespData.mass, RespData.h, hC, hG z x]
    field_simp
  have hJ : ∑ x, d.mass x * d.D z x ^ 2 ≤ d.J 0 := by
    unfold RespData.J
    simp only [mul_zero, pow_zero, mul_one]
    exact le_ciSup (f := fun a => ∑ x, d.mass x * d.D a x ^ 2) (Set.finite_range _).bddAbove z
  simp only [hterm, ← Finset.mul_sum] at hJ
  have hyz2 : 0 < d.y z ^ 2 := pow_pos (hy z) 2
  rw [div_mul_eq_mul_div, div_le_iff₀ hyz2] at hJ
  rw [le_div_iff₀ hm]
  linarith

/-- `‖Sᵀw‖² ≤ B‖w‖²` restricted to the sites that carry `S`, from `‖S‖² ≤ B`. -/
private theorem path_transpose {kk : ℕ} (S : Matrix (Site l) (Fin kk) ℝ) (B : ℝ) (hB : 0 ≤ B)
    (P : Finset (Site l)) (hsupp : ∀ x ∉ P, ∀ j, S x j = 0)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) (w : Site l → ℝ) :
    ∑ j, (∑ z, w z * S z j) ^ 2 ≤ B * ∑ z ∈ P, w z ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin kk → ℝ, ∀ j, u j = ∑ z, w z * S z j := ⟨_, fun _ => rfl⟩
  simp only [← hu]
  obtain ⟨w', hw'⟩ : ∃ w' : Site l → ℝ, ∀ z, w' z = if z ∈ P then w z else 0 :=
    ⟨_, fun _ => rfl⟩
  have huw : ∀ j, u j = ∑ z, w' z * S z j := by
    intro j
    rw [hu]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hw']
    split_ifs with h
    · rfl
    · rw [hsupp z h, mul_zero, mul_zero]
  have hdual : ∑ j, u j ^ 2 = ∑ z, w' z * (S *ᵥ u) z := by
    calc ∑ j, u j ^ 2 = ∑ j, ∑ z, w' z * S z j * u j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, ← Finset.sum_mul, ← huw]
      _ = ∑ z, w' z * (S *ᵥ u) z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hW : ∑ z, w' z ^ 2 = ∑ z ∈ P, w z ^ 2 := by
    simp only [hw', ite_pow, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hA : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : 0 ≤ ∑ z ∈ P, w z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (∑ j, u j ^ 2) ^ 2 ≤ (∑ z ∈ P, w z ^ 2) * (B * ∑ j, u j ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w' (S *ᵥ u)
    rw [← hdual, hW] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hS u) hW0)
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hB hW0
  · refine le_of_mul_le_mul_right ?_ h0
    calc (∑ j, u j ^ 2) * ∑ j, u j ^ 2 = (∑ j, u j ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ z ∈ P, w z ^ 2) * (B * ∑ j, u j ^ 2) := h2
      _ = B * (∑ z ∈ P, w z ^ 2) * ∑ j, u j ^ 2 := by ring

/-- The column comparison `F ≤ 4μB²J₀`, `μ = kk/K`, in the proof of Proposition 18 [tp:path], for
a source on any `kk` sites with `‖S‖² ≤ B` at a positive solution with `y ≤ 2`. -/
theorem src_column (d : RespData l) {kk : ℕ} (hkk : 1 ≤ kk) (p : Fin kk → Site l)
    (S : Matrix (Site l) (Fin kk) ℝ) (B : ℝ) (hB : 0 ≤ B) (hd : SrcRoot d) (hy : ∀ x, d.y x ≤ 2)
    (hsupp : ∀ x, (∀ i, p i ≠ x) → ∀ j, S x j = 0)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) :
    srcF d S ≤ 4 * (kk / d.m) * B ^ 2 * d.J 0 := by
  obtain ⟨hm, hβ, hy0, -, hL, hroot⟩ := hd
  have hG := path_G_symm hβ hy0 hL hroot
  obtain ⟨P, hP⟩ : ∃ P : Finset (Site l), P = Finset.univ.image p := ⟨_, rfl⟩
  have hPkk : (P.card : ℝ) ≤ kk := by
    rw [hP]
    exact_mod_cast Finset.card_image_le.trans_eq (by simp)
  have hPsupp : ∀ x ∉ P, ∀ j, S x j = 0 := fun x hx =>
    hsupp x fun i hi => hx (hP ▸ Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hkk0 : (0 : ℝ) < kk := by exact_mod_cast hkk
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)) (by simp))
      (sq_nonneg _)
  -- the squared norm of a row of `U = RGS`
  have hrow : ∀ x, ∑ j, ‖srcU d S x j‖ ^ 2 ≤ B * (d.β * d.y x * ∑ z ∈ P, ‖d.G x z‖ ^ 2) := by
    intro x
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℂ, ∀ z, w z = (Real.sqrt (d.β * d.y x) : ℂ) * d.G x z :=
      ⟨_, fun _ => rfl⟩
    have hU : ∀ j, srcU d S x j = ∑ z, w z * (S z j : ℂ) := by
      intro j
      simp only [srcU, Matrix.mul_apply (M := diagonal _ * d.G), diagonal_mul, map_apply, hw]
    have hsplit : ∀ j, ‖srcU d S x j‖ ^ 2 =
        (∑ z, (w z).re * S z j) ^ 2 + (∑ z, (w z).im * S z j) ^ 2 := by
      intro j
      rw [hU, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sq, sq]
      simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    have hw2 : ∀ z, (w z).re ^ 2 + (w z).im ^ 2 = d.β * d.y x * ‖d.G x z‖ ^ 2 := by
      intro z
      have h : (w z).re ^ 2 + (w z).im ^ 2 = ‖w z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [h, hw, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg hβ.le (hy0 x).le)]
    simp only [hsplit, Finset.sum_add_distrib]
    refine (add_le_add (path_transpose S B hB P hPsupp hS fun z => (w z).re)
      (path_transpose S B hB P hPsupp hS fun z => (w z).im)).trans_eq ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp only [hw2, Finset.mul_sum]
  -- one term of `F`
  have hterm : ∀ x, (∑ j, ‖srcU d S x j‖ ^ 2) ^ 2 / (kk * jumpW d x) ≤
      B ^ 2 * P.card / kk * ∑ z ∈ P, d.β * ‖d.G x z‖ ^ 4 := by
    intro x
    have hden : (0 : ℝ) < kk * jumpW d x := mul_pos hkk0 (mul_pos hβ (pow_pos (hy0 x) 2))
    have h0 : 0 ≤ ∑ j, ‖srcU d S x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCS : (∑ z ∈ P, ‖d.G x z‖ ^ 2) ^ 2 ≤ P.card * ∑ z ∈ P, ‖d.G x z‖ ^ 4 := by
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      simp only [← pow_mul]
    rw [div_le_iff₀ hden]
    calc (∑ j, ‖srcU d S x j‖ ^ 2) ^ 2
        ≤ (B * (d.β * d.y x * ∑ z ∈ P, ‖d.G x z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ h0 (hrow x) 2
      _ = B ^ 2 * (d.β * d.y x) ^ 2 * (∑ z ∈ P, ‖d.G x z‖ ^ 2) ^ 2 := by ring
      _ ≤ B ^ 2 * (d.β * d.y x) ^ 2 * (P.card * ∑ z ∈ P, ‖d.G x z‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = B ^ 2 * P.card / kk * (∑ z ∈ P, d.β * ‖d.G x z‖ ^ 4) * (kk * jumpW d x) := by
          rw [← Finset.mul_sum, jumpW]
          field_simp
  -- one column, `y_z ≤ 2`
  have hcol : ∀ z, ∑ x, d.β * ‖d.G x z‖ ^ 4 ≤ 4 * d.J 0 / d.m := by
    intro z
    rw [← Finset.mul_sum]
    refine (path_column hm hβ hy0 hG z).trans ?_
    have h4 : d.y z ^ 2 ≤ 4 := by nlinarith [hy z, hy0 z]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hJ0) hm.le
  have hsum : ∑ x, ∑ z ∈ P, d.β * ‖d.G x z‖ ^ 4 ≤ P.card * (4 * d.J 0 / d.m) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ => hcol z
  have hr2 : B ^ 2 * P.card / kk * P.card ≤ B ^ 2 * kk := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkk0]
    have h := mul_le_mul hPkk hPkk (Nat.cast_nonneg _) hkk0.le
    calc B ^ 2 * P.card * P.card = B ^ 2 * (P.card * P.card) := by ring
      _ ≤ B ^ 2 * (kk * kk) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = B ^ 2 * kk * kk := by ring
  calc srcF d S = ∑ x, (∑ j, ‖srcU d S x j‖ ^ 2) ^ 2 / (kk * jumpW d x) := rfl
    _ ≤ ∑ x, B ^ 2 * P.card / kk * ∑ z ∈ P, d.β * ‖d.G x z‖ ^ 4 :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = B ^ 2 * P.card / kk * ∑ x, ∑ z ∈ P, d.β * ‖d.G x z‖ ^ 4 := (Finset.mul_sum _ _ _).symm
    _ ≤ B ^ 2 * P.card / kk * (P.card * (4 * d.J 0 / d.m)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B ^ 2 * P.card / kk * P.card * (4 * d.J 0 / d.m) := by ring
    _ ≤ B ^ 2 * kk * (4 * d.J 0 / d.m) :=
        mul_le_mul_of_nonneg_right hr2 (div_nonneg (mul_nonneg (by norm_num) hJ0) hm.le)
    _ = 4 * (kk / d.m) * B ^ 2 * d.J 0 := by ring

end Anderson2D.PathWarm
