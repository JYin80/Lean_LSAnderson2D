module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Host.Compare
public import Anderson2D.PathWarm.TsClean
public import Anderson2D.PathWarm.TwStartLines
public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.StartDecay
public import Anderson2D.Stage.StartJoin

/-!
# Range and rows of the installed Hamiltonian

The premise of the local comparison of §17.2 for the scaled Hamiltonian with all installed
corrections, §24.5 [rg:sources].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-- The scaled Hamiltonian `H^{sc}` before join `j`: `Y` times the hopping with the installed
corrections, the potential `X` and the energy. -/
def scaledHam {Ω κc : Type} (E Y : ℝ) (c : StageCorr' l Ω κc) (ω : Ω) (j : ℕ) (X : Site l → ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  (Y : ℂ) • (respHam' (stageBase' Y c ω j) X - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))

/-! ### Entries of the hopping and of one correction -/

/-- A torus ball of radius `T` has at most `(2T + 1)²` sites. -/
private lemma installed_card_ball (x : Site l) (T : ℕ) :
    (Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card ≤ (2 * T + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ T →
      ∃ n ∈ Finset.Icc (-(T : ℤ)) T, a + (n : ZMod l) = b := by
    intro a b h
    unfold cyclicDist at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨-((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun z : Site l => torusDist x z ≤ T) ⊆
      (Finset.Icc (-(T : ℤ)) T ×ˢ Finset.Icc (-(T : ℤ)) T).image
        (fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l))) := by
    intro z hz
    have hz' : torusDist x z ≤ T := (Finset.mem_filter.1 hz).2
    unfold torusDist at hz'
    obtain ⟨a, ha, ha'⟩ := h1 x.1 z.1 (le_of_max_le_left hz')
    obtain ⟨b, hb, hb'⟩ := h1 x.2 z.2 (le_of_max_le_right hz')
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, Prod.ext ha' hb'⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq,
    show ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 by omega]

/-- The hopping has range one. -/
private lemma installed_hopping_range {x z : Site l} (h : hopping l x z ≠ 0) :
    torusDist x z ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hp : ∀ a : ZMod l, cyclicDist a (a + 1) ≤ 1 := fun a => by
    refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  have hm : ∀ a : ZMod l, cyclicDist a (a - 1) ≤ 1 := fun a => by
    refine (min_le_left _ _).trans ?_
    rwa [sub_sub_cancel]
  have hz : z = x + (1, 0) ∨ z = x - (1, 0) ∨ z = x + (0, 1) ∨ z = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  unfold torusDist
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] <;>
    exact max_le (by first | exact h0 _ | exact hp _ | exact hm _)
      (by first | exact h0 _ | exact hp _ | exact hm _)

/-- Each row of the hopping has absolute sum at most four. -/
private lemma installed_hopping_row (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  have hite : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 :=
    fun P _ => by split_ifs <;> simp
  calc ∑ z, ‖hopping l x z‖ ≤ ∑ z : Site l,
        ((if z = x + (1, 0) then (1 : ℝ) else 0) + (if z = x - (1, 0) then 1 else 0) +
          (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        simp only [hopping, of_apply]
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans ?_) ?_)) ?_ <;> simp only [hite] <;> rfl
    _ = 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num

/-- The entries of the hopping are real. -/
private lemma installed_hopping_im (x z : Site l) : (hopping l x z).im = 0 := by
  simp only [hopping, of_apply, Complex.add_im]
  split_ifs <;> simp

/-- A real matrix of operator norm at most one has entries of modulus at most one. -/
private lemma installed_entry_le {M : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : OpNormLe (M.map Complex.ofReal) t) (ht : 0 ≤ t) (ht1 : t ≤ 1) (x z : Site l) :
    |M x z| ≤ 1 := by
  have h1 := h (Pi.single z 1)
  have e : ∑ a, ‖(Pi.single z (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e, mul_one, mulVec_single_one] at h1
  have h2 : ‖(M x z : ℂ)‖ ^ 2 ≤ t ^ 2 :=
    (Finset.single_le_sum (f := fun a => ‖(M.map Complex.ofReal).col z a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h1
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) ht two_ne_zero).1 h2 |>.trans ht1

/-- The node times are nonnegative. -/
private lemma installed_gridTime_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- One installed correction (15.1) [co:metric] at a state with small width: its entries have
modulus at most one by the norm bound (15.2) [co:rank], and it vanishes beyond the cell
diameter. -/
private lemma installed_correction {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω)
    (d : RespData l) (𝔟 C Cc : ℝ) (h𝔟 : 1 ≤ 𝔟) (hC : 1 ≤ C) (hβ : 0 < d.β) (hβ1 : d.β ≤ 1)
    (hL : (realL d).IsSymm) (hA : c.AllowedAt' (𝔟 ^ (-bcExp)) j ω d)
    (hG : CellGeom d (c.cell j) Cc) (hy : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C)
    (hGinv : OpNormLe d.G⁻¹ (𝔟 ^ dExp))
    (hsmall : 1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ) ≤ 1) :
    (∀ x z, |stageCorrE' c j ω x z| ≤ 1) ∧
      ∀ x z, stageCorrE' c j ω x z ≠ 0 → (torusDist x z : ℝ) ≤ Cc / Real.sqrt d.h := by
  let c' : StageCorr' l Unit κ := ⟨fun _ => c.cell j, fun _ _ => c.V j ω, fun _ _ => c.Φ j ω⟩
  have hn := stageCorrE'_normLe c' (fun _ _ => d) 𝔟 C 0 h𝔟 hC (fun _ _ _ => ⟨hβ, hβ1⟩)
    (fun _ _ _ => hL) (fun _ _ _ => hA) 0 () le_rfl hy hGinv
  have hr := stageCorrE'_range c' (fun _ _ => d) Cc 0 (fun _ _ _ => hG) 0 () le_rfl
  refine ⟨fun x z => installed_entry_le (M := stageCorrE' c j ω) hn ?_ ?_ x z, hr⟩
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have hC0 : 0 < C := by linarith
    positivity
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have hC0 : 0 < C := by linarith
    have h1 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
      rw [← Real.rpow_add h𝔟0]
      exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num [dExp, bcExp])
    calc 1.3 * C ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * d.β ^ (0.265 : ℝ)
        = (1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ)) *
            (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hsmall h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- The entries of `H^{sc}`: `Y` times the hopping, the corrections, and `Y (X − E)` on the
diagonal. -/
private lemma installed_apply {Ω κc : Type} (E Y : ℝ) (hY : Y ≠ 0) (c : StageCorr' l Ω κc)
    (ω : Ω) (j : ℕ) (X : Site l → ℝ) (x z : Site l) :
    scaledHam E Y c ω j X x z = (Y : ℂ) * hopping l x z +
      ((∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z : ℝ) : ℂ) +
      (if x = z then ((Y * (X x - E) : ℝ) : ℂ) else 0) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
  simp only [scaledHam, respHam', stageBase', stageBaseE, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, diagonal_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- The range and the absolute row sums of the scaled Hamiltonian with at most `60 log 𝔪`
installed corrections are at most `𝔪^{100}`, for every potential `|X| ≤ 𝔪` (§24.5 [rg:sources],
the premise of (17.4) [as:local]). -/
theorem rg_installed (Ab C Cc : ℝ) (hAb : 1 ≤ Ab) (hC : 0 < C) (hCc : 0 < Cc) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), |E| ≤ 4 → C⁻¹ ≤ m.im → m.im ≤ C * Real.log 𝔪 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (κc : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (ρ aS bS c₀ : ℝ) (d₀ : RespData l) (A B R : ℕ → ℝ) (j : ℕ),
    (j : ℝ) ≤ 60 * Real.log 𝔪 →
    (∀ j' < j, c.AllowedAt' (𝔟 ^ (-bcExp)) j' ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j') ∧
      CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (c.cell j') Cc ∧
      Stage.JumpHyp (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ c₀ (gridTime g (k j')) 𝔪 𝔟 (A j') (B j')
        C aS bS (R j')) →
    ∀ X : Site l → ℝ, (∀ x, |X x| ≤ 𝔪) →
    RealSym (scaledHam E m.im c ω j X) ∧ Host.RangeLe (scaledHam E m.im c ω j X) (𝔪 ^ 100) ∧
      Host.RowSumLe (scaledHam E m.im c ω j X) (𝔪 ^ 100) := by
  have ht : Filter.Tendsto (fun x : ℝ => C ^ 2 * (Real.log x ^ 2 / x)) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simp only [one_mul, add_zero] at h
    simpa using h.const_mul (C ^ 2)
  have ht' : Filter.Tendsto
      (fun x : ℝ => 1.3 * C ^ (1.735 : ℝ) * (C ^ 2 * (Real.log x ^ 2 / x)) ^ (0.265 : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (ht.rpow_const (p := 0.265) (Or.inr (by norm_num))).const_mul
      (1.3 * C ^ (1.735 : ℝ))
    rwa [Real.zero_rpow (by norm_num), mul_zero] at h
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x ∧ Cc ≤ x ∧ 9 * C + 60 * (2 * Cc + 1) ^ 2 ≤ x ∧
      C ^ 2 * (Real.log x ^ 2 / x) < 1 ∧
      1.3 * C ^ (1.735 : ℝ) * (C ^ 2 * (Real.log x ^ 2 / x)) ^ (0.265 : ℝ) < 1 :=
    (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (Filter.eventually_ge_atTop _).and <|
        (ht.eventually_lt_const one_pos).and (ht'.eventually_lt_const one_pos)
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 _ h𝔪𝔟 l _ E m hE hmlo hmhi n Ωs _ g κc c k ω ρ aS bS c₀ d₀ A B R j hj hjoin
    X hX
  obtain ⟨h3, hCcm, hconst, hβsmall, hnsmall⟩ := h𝔪₀ 𝔪 h𝔪
  have h1m : 1 ≤ 𝔪 := by linarith
  have h0m : 0 < 𝔪 := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1m
  have hlogm : Real.log 𝔪 ≤ 𝔪 := Real.log_le_self h0m.le
  set Y := m.im with hYdef
  have hY : 0 < Y := lt_of_lt_of_le (inv_pos.2 hC) hmlo
  have h𝔟 : 1 ≤ 𝔟 := by
    by_contra h
    have : 𝔟 ^ Ab < 1 := Real.rpow_lt_one h𝔟0.le (not_le.1 h) (by linarith)
    linarith
  -- every correction before join `j`
  set T : ℕ := ⌊Cc * 𝔪 ^ 32⌋₊ with hT
  have hcorr : ∀ j' < j, (∀ x z, |stageCorrE' c j' ω x z| ≤ 1) ∧
      ∀ x z, stageCorrE' c j' ω x z ≠ 0 → (torusDist x z : ℝ) ≤ Cc * 𝔪 ^ 32 := by
    intro j' hj'
    obtain ⟨hA, hG, hJ⟩ := hjoin j' hj'
    obtain ⟨hy, -, -, -, -, -, -, -, -, -, hGinv, -, -, hh, -, -⟩ := hJ
    set d := stagePre' E 𝔪 𝔟 ρ m g c k ω j' with hd
    have hC1 : 1 ≤ C := by
      have h := (hy 0).2.1.trans (hy 0).2.2
      have h' := mul_le_mul_of_nonneg_left h hC.le
      rw [mul_inv_cancel₀ hC.ne'] at h'
      nlinarith
    have hβ : d.β = Y ^ 2 * remVar (1 / 𝔪) (gridTime g (k j')) := rfl
    have hβ0 : 0 < d.β := by
      rw [hβ]
      unfold remVar
      positivity
    have hβle : d.β ≤ C ^ 2 * (Real.log 𝔪 ^ 2 / 𝔪) := by
      have he : Real.exp (-gridTime g (k j')) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [installed_gridTime_nonneg g (k j')])
      have hY2 : Y ^ 2 ≤ (C * Real.log 𝔪) ^ 2 := pow_le_pow_left₀ hY.le hmhi 2
      rw [hβ]
      unfold remVar
      calc Y ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k j')))
          ≤ (C * Real.log 𝔪) ^ 2 * (1 / 𝔪 * 1) := by
            exact mul_le_mul hY2 (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
              (sq_nonneg _)
        _ = C ^ 2 * (Real.log 𝔪 ^ 2 / 𝔪) := by ring
    have hsmall : 1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ) ≤ 1 := by
      refine le_trans ?_ hnsmall.le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hβ0.le hβle (by norm_num))
        (by positivity)
    have hL : (realL d).IsSymm :=
      stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g (stageCorrE' c) k (stageCorrE'_isSymm c) ω j'
    obtain ⟨hent, hran⟩ := installed_correction c j' ω d 𝔟 C Cc h𝔟 hC1 hβ0
      (hβle.trans hβsmall.le) hL hA hG (fun x => (hy x).2) hGinv hsmall
    refine ⟨hent, fun x z h => (hran x z h).trans ?_⟩
    have hh' : 1 / Real.sqrt d.h ≤ 𝔪 ^ 32 := by
      refine hh.trans ?_
      rw [← Real.rpow_natCast 𝔪 32]
      exact Real.rpow_le_rpow_of_exponent_le h1m (by norm_num [dExp])
    calc Cc / Real.sqrt d.h = Cc * (1 / Real.sqrt d.h) := by ring
      _ ≤ Cc * 𝔪 ^ 32 := mul_le_mul_of_nonneg_left hh' hCc.le
  have happ := installed_apply E Y hY.ne' c ω j X
  have h100 : ∀ a : ℕ, a ≤ 100 → 𝔪 ^ a ≤ 𝔪 ^ 100 := fun a ha => pow_le_pow_right₀ h1m ha
  refine ⟨⟨?_, fun x z => ?_⟩, fun x z hxz => ?_, fun x => ?_⟩
  · -- real symmetry
    refine Matrix.IsHermitian.ext fun x z => ?_
    have hh : hopping l z x = hopping l x z :=
      congrFun (congrFun (hopping_transpose_eq (l := l)) x) z
    have hhs : star (hopping l x z) = hopping l x z :=
      Complex.conj_eq_iff_im.2 (installed_hopping_im x z)
    have hs : ∑ j' ∈ Finset.range j, stageCorrE' c j' ω z x =
        ∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z :=
      Finset.sum_congr rfl fun j' _ => (stageCorrE'_isSymm c j' ω).apply x z
    rw [happ z x, happ x z, hh, hs]
    have hd : star (if z = x then ((Y * (X z - E) : ℝ) : ℂ) else 0) =
        if x = z then ((Y * (X x - E) : ℝ) : ℂ) else 0 := by
      by_cases h : x = z
      · subst h
        rw [ite_eq_left rfl]
        exact Complex.conj_ofReal _
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
    have hsr : ∀ r : ℝ, star ((r : ℂ)) = (r : ℂ) := fun r => Complex.conj_ofReal r
    rw [star_add, star_add, star_mul', hsr, hsr, hhs, hd]
  · rw [happ x z]
    simp only [Complex.add_im, Complex.im_ofReal_mul, installed_hopping_im, mul_zero,
      Complex.ofReal_im, add_zero, zero_add]
    split_ifs <;> simp only [Complex.ofReal_im, Complex.zero_im]
  · -- range
    by_contra hne
    apply hne
    have hxz' : x ≠ z := by
      rintro rfl
      have : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [this, Nat.cast_zero] at hxz
      exact absurd hxz (not_lt.2 (by positivity))
    have hh0 : hopping l x z = 0 := by
      by_contra h
      have h1 : (torusDist x z : ℝ) ≤ 1 := by exact_mod_cast installed_hopping_range h
      have h2 : (1 : ℝ) ≤ 𝔪 ^ 100 := one_le_pow₀ h1m
      linarith
    have hs0 : ∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z = 0 := by
      refine Finset.sum_eq_zero fun j' hj' => ?_
      by_contra h
      have h1 := (hcorr j' (Finset.mem_range.1 hj')).2 x z h
      have h2 : Cc * 𝔪 ^ 32 ≤ 𝔪 ^ 100 :=
        calc Cc * 𝔪 ^ 32 ≤ 𝔪 * 𝔪 ^ 32 := mul_le_mul_of_nonneg_right hCcm (by positivity)
          _ = 𝔪 ^ 33 := by rw [← pow_succ']
          _ ≤ 𝔪 ^ 100 := h100 33 (by norm_num)
      linarith
    rw [happ x z, hh0, hs0, ite_eq_right hxz']
    simp
  · -- row sums
    have hterm : ∀ z, ‖scaledHam E Y c ω j X x z‖ ≤ Y * ‖hopping l x z‖ +
        (∑ j' ∈ Finset.range j, |stageCorrE' c j' ω x z|) +
        (if x = z then Y * (𝔪 + 4) else 0) := by
      intro z
      rw [happ x z]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (le_of_eq ?_) ?_)) ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact Finset.abs_sum_le_sum_abs _ _
      · split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hY]
          refine mul_le_mul_of_nonneg_left ?_ hY.le
          exact (abs_sub _ _).trans (add_le_add (hX x) hE)
        · rw [norm_zero]
    have hrow : ∀ j' ∈ Finset.range j,
        ∑ z, |stageCorrE' c j' ω x z| ≤ (2 * Cc + 1) ^ 2 * 𝔪 ^ 64 := by
      intro j' hj'
      obtain ⟨hent, hran⟩ := hcorr j' (Finset.mem_range.1 hj')
      have h1 : ∀ z, |stageCorrE' c j' ω x z| ≤ if torusDist x z ≤ T then 1 else 0 := by
        intro z
        split_ifs with h
        · exact hent x z
        · rw [abs_nonpos_iff]
          by_contra h0
          exact h (Nat.le_floor (hran x z h0))
      have h2 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
          (2 * (T : ℝ) + 1) ^ 2 := by exact_mod_cast installed_card_ball x T
      have h3 : (T : ℝ) ≤ Cc * 𝔪 ^ 32 := Nat.floor_le (by positivity)
      have h4 : (1 : ℝ) ≤ 𝔪 ^ 32 := one_le_pow₀ h1m
      calc ∑ z, |stageCorrE' c j' ω x z|
          ≤ ∑ z : Site l, (if torusDist x z ≤ T then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun z _ => h1 z
        _ = ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (2 * (T : ℝ) + 1) ^ 2 := h2
        _ ≤ ((2 * Cc + 1) * 𝔪 ^ 32) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            nlinarith
        _ = (2 * Cc + 1) ^ 2 * 𝔪 ^ 64 := by ring
    have hhop : ∑ z, ‖hopping l x z‖ ≤ 4 := installed_hopping_row x
    have hYm : Y ≤ C * 𝔪 := hmhi.trans (mul_le_mul_of_nonneg_left hlogm hC.le)
    have hjm : (j : ℝ) ≤ 60 * 𝔪 := by linarith
    calc ∑ z, ‖scaledHam E Y c ω j X x z‖
        ≤ ∑ z, (Y * ‖hopping l x z‖ + (∑ j' ∈ Finset.range j, |stageCorrE' c j' ω x z|) +
            (if x = z then Y * (𝔪 + 4) else 0)) := Finset.sum_le_sum fun z _ => hterm z
      _ = Y * (∑ z, ‖hopping l x z‖) +
            (∑ j' ∈ Finset.range j, ∑ z, |stageCorrE' c j' ω x z|) + Y * (𝔪 + 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_comm, Finset.sum_ite_eq]
          simp
      _ ≤ Y * 4 + (j : ℝ) * ((2 * Cc + 1) ^ 2 * 𝔪 ^ 64) + Y * (𝔪 + 4) := by
          refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhop hY.le) ?_) le_rfl
          refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = Y * (𝔪 + 8) + (j : ℝ) * ((2 * Cc + 1) ^ 2 * 𝔪 ^ 64) := by ring
      _ ≤ (C * 𝔪) * (9 * 𝔪) + (60 * 𝔪) * ((2 * Cc + 1) ^ 2 * 𝔪 ^ 64) := by
          refine add_le_add (mul_le_mul hYm (by linarith) (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right hjm (by positivity))
      _ ≤ 9 * C * 𝔪 ^ 65 + 60 * (2 * Cc + 1) ^ 2 * 𝔪 ^ 65 := by
          refine add_le_add ?_ (le_of_eq (by ring))
          have h2 : 𝔪 ^ 2 ≤ 𝔪 ^ 65 := pow_le_pow_right₀ h1m (by norm_num)
          calc (C * 𝔪) * (9 * 𝔪) = 9 * C * 𝔪 ^ 2 := by ring
            _ ≤ 9 * C * 𝔪 ^ 65 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (9 * C + 60 * (2 * Cc + 1) ^ 2) * 𝔪 ^ 65 := by ring
      _ ≤ 𝔪 * 𝔪 ^ 65 := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 𝔪 ^ 66 := by rw [← pow_succ']
      _ ≤ 𝔪 ^ 100 := h100 66 (by norm_num)

end Anderson2D.Regrade
