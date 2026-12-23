module

public import Anderson2D.Unif.OutgoingComp

/-!
# The comparisons with the original entrance at every node of a track

The cell masses, the form bounds (9.1) and the compactness (9.7) [eq-A17-17-641] at the step
datum of every node `k` of a track (§9.2.2 [sc-B19-4]): at a return node `k > 0` from the
outgoing comparisons, at an interior node from the comparison of §6 at the incoming trace (which
is the step datum off the returns), and at node `0` from the basic data of the entrance. One set
of constants serves all nodes.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

section NodeTools

variable {l : ℕ} [NeZero l]

/-- The cell form is nonnegative for nonnegative masses. -/
private theorem nodeComp_formNonneg (G : Spatial.CellGrid l) (c f : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The window `2 ≤ ℓ_{s_k}` at node `k`. -/
private theorem nodeComp_window (T : Spatial.Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) : 2 ≤ Spatial.ellAt m (T.s k) := by
  have hs0k : T.s 0 ≤ T.s k := Spatial.compact_mono T hs 0 k (Nat.zero_le _) le_rfl
  have h2 := hB.2.2.1
  have hm0 : 0 < m := by
    by_contra h
    have : Spatial.ellAt m (T.s 0) ≤ 0 := by
      unfold Spatial.ellAt
      nlinarith [Real.exp_pos (T.s 0 / 2), not_lt.1 h]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm0.le)

/-- The comparisons of `LegComp` at a response state `d` with node data `(c, D)`, from the
masses, the form bounds, the low mode at accuracy `1/24` and the far cut at `w` written for the
node data. -/
private theorem nodeComp_legComp (d : RespData l) (dp : Spatial.SpatialData l)
    (hd : Spatial.SpatialData.ofResp d = dp) (hcp : ∀ a, 0 < dp.c a) (G : Spatial.CellGrid l)
    {κm κp mlo mhi b' B' Cε w Rs : ℝ}
    (hmass : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (ellOf d) → ∀ I,
      mlo ≤ G'.cellMass dp.c I ∧ G'.cellMass dp.c I ≤ mhi)
    (hform : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (ellOf d) → ∀ f,
      b' * G'.form dp.c f ≤ dp.energy f ∧ dp.energy f ≤ B' * G'.form dp.c f)
    (hlow : ∀ f : Site l → ℝ, ∑ a, dp.c a * f a * ∑ b, dp.P a b * f b ≤
      1 / 24 * dp.sqNorm f + Cε * G.bnormSq dp.c f)
    (hfar : ∀ R, Rs ≤ R → ∀ f : Site l → ℝ, ∑ a, dp.c a * (∑ b,
      (if R ≤ Spatial.SpatialData.rho (ellOf d) a b then dp.P a b else 0) * f b) ^ 2 ≤
        w ^ 2 * dp.sqNorm f) :
    LegComp d (ellOf d) G κm κp mlo mhi b' B' Cε (fun _ => Rs) {w} := by
  subst hd
  have eLap : (Spatial.SpatialData.ofResp d).Lap = d.Lap := by
    have hc : ∀ a, d.mass a ≠ 0 := fun a => (hcp a).ne'
    ext a e
    simp only [Spatial.SpatialData.Lap, RespData.Lap, Spatial.SpatialData.ofResp]
    rw [Matrix.sub_apply, Matrix.sub_apply]
    congr 1
    simp only [of_apply, RespData.T0, RespData.D]
    by_cases hm0 : d.m = 0
    · simp [hm0]
    · field_simp [hc a, hc e, hm0]
  have erho : ∀ a b, Spatial.SpatialData.rho (ellOf d) a b = d.rho a b := fun a b => by
    rw [Spatial.SpatialData.rho, RespData.rho, ellOf, div_div_eq_mul_div, div_one]
  have eP : ∀ a b, (Spatial.SpatialData.ofResp d).P a b = d.P a b := fun a b => by
    simp only [Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply, RespData.P, mul_comm]
  refine ⟨fun G' hG' => ⟨hmass G' hG', fun f => ?_⟩, fun w' hw' => ?_⟩
  · have e : (Spatial.SpatialData.ofResp d).energy f = lapForm d f := by
      rw [Spatial.SpatialData.energy, eLap, lapForm]
    have h := hform G' hG' f
    rw [e] at h
    exact h
  rw [Finset.mem_singleton] at hw'
  subst hw'
  refine ⟨fun f => ?_, fun R hR f => ?_⟩
  · have e1 : G.bnormSq (Spatial.SpatialData.ofResp d).c f =
        ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ Anderson2D.Probe.cellSet G I, d.mass a * |f a|) ^ 2 := by
      unfold Spatial.CellGrid.bnormSq Anderson2D.Probe.cellSet
      simp only [Finset.sum_filter]
      rfl
    have h := hlow f
    rw [e1] at h
    simp only [eP] at h
    exact h
  · have hR' := hfar R hR
    simp only [erho, eP] at hR'
    have hre := hR' (fun b => (f b).re)
    have him := hR' (fun b => (f b).im)
    have e1 : ∀ a, ‖(of (fun a b => ((if R ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 =
        (∑ b, (if R ≤ d.rho a b then d.P a b else 0) * (f b).re) ^ 2 +
          (∑ b, (if R ≤ d.rho a b then d.P a b else 0) * (f b).im) ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [mulVec, dotProduct, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    have e2 : ∀ a, ‖f a‖ ^ 2 = (f a).re ^ 2 + (f a).im ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [e1, e2, mul_add, Finset.sum_add_distrib]
    simp only [Spatial.SpatialData.sqNorm, Spatial.SpatialData.ofResp] at hre him
    linarith

/-- `LegComp` is monotone in its constants: smaller `b`, larger `B`, `C_ε` and `R_*`, with the
cell masses supplied directly. -/
private theorem nodeComp_mono (d : RespData l) (ℓ : ℝ) (G : Spatial.CellGrid l)
    {κm κp mlo mhi b B Cε Rs mlo₁ mhi₁ b₁ B₁ Cε₁ Rs₁ w : ℝ} (hpos : ∀ a, 0 ≤ d.mass a)
    (h : LegComp d ℓ G κm κp mlo₁ mhi₁ b₁ B₁ Cε₁ (fun _ => Rs₁) {w})
    (hmass : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ → ∀ I,
      mlo ≤ G'.cellMass d.mass I ∧ G'.cellMass d.mass I ≤ mhi)
    (hb : b ≤ b₁) (hB : B₁ ≤ B) (hC : Cε₁ ≤ Cε) (hR : Rs₁ ≤ Rs) :
    LegComp d ℓ G κm κp mlo mhi b B Cε (fun _ => Rs) {w} := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun G' hG' => ⟨hmass G' hG', fun f => ?_⟩, fun w' hw' => ?_⟩
  · have hF := nodeComp_formNonneg G' d.mass f hpos
    obtain ⟨hlo, hhi⟩ := (h1 G' hG').2 f
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hb hF) hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hB hF)⟩
  · obtain ⟨hlow, hfar⟩ := h2 w' hw'
    refine ⟨fun f => ?_, fun R hR' => hfar R (hR.trans hR')⟩
    have hS : 0 ≤ ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (hlow f).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC hS))

/-- The low mode at node `0` from the incoming moments (§6.1.3):
`⟨f, Pf⟩_c ≤ ξ‖f‖²_c + SK/(4ξ) · B(f)²` with `S = 16(κ₊ + 1)⁴/κ₋²` and
`K = 16|J₀| + 8|J₆₀|`, on a grid comparable to `ℓ ∈ [2, L]`. -/
private theorem nodeComp_low0 (dp : Spatial.SpatialData l) (hMp : dp.IsMarkov)
    (G : Spatial.CellGrid l) {κm κp ℓ J0 J60 ξ : ℝ} (hG : G.Comparable κm κp ℓ) (hκm : 0 < κm)
    (hκ1 : κm ≤ 1) (hℓ : 2 ≤ ℓ) (hℓl : ℓ ≤ l) (h0 : dp.Jmom ℓ 0 ≤ J0)
    (h60 : dp.Jmom ℓ 60 ≤ J60) (hξ : 0 < ξ) (f : Site l → ℝ) :
    ∑ a, dp.c a * f a * ∑ b, dp.P a b * f b ≤
      ξ * dp.sqNorm f + 16 * (κp + 1) ^ 4 / κm ^ 2 * (16 * |J0| + 8 * |J60|) / (4 * ξ) *
        G.bnormSq dp.c f := by
  have hℓ0 : 0 < ℓ := by linarith
  have hP := Spatial.compact_P_bnorm dp hMp G (K := 16 * |J0| + 8 * |J60|) (M := (κp + 1) * ℓ)
    (N := (κm * ℓ) ^ 2) hG hℓ (by linarith only) (by positivity)
    (fun I => Spatial.compact_cell_card G hG hκm.le hκ1 hℓ0.le hℓl I)
    (Spatial.lowMode_Jbound dp hMp hℓ0 h0 h60) f
  have hS : 16 * ((κp + 1) * ℓ) ^ 4 / (ℓ ^ 2 * (κm * ℓ) ^ 2) = 16 * (κp + 1) ^ 4 / κm ^ 2 := by
    field_simp
  rw [hS] at hP
  set Y : Site l → ℝ := fun a => ∑ b, dp.P a b * f b with hY
  have hpt : ∀ a, dp.c a * f a * Y a ≤
      ξ * (dp.c a * f a ^ 2) + 1 / (4 * ξ) * (dp.c a * Y a ^ 2) := by
    intro a
    have h1 : f a * Y a ≤ ξ * f a ^ 2 + 1 / (4 * ξ) * Y a ^ 2 := by
      rw [← sub_nonneg]
      have e : ξ * f a ^ 2 + 1 / (4 * ξ) * Y a ^ 2 - f a * Y a =
          (2 * ξ * f a - Y a) ^ 2 / (4 * ξ) := by
        field_simp
        ring
      rw [e]
      positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (hMp.1 a).le
    linarith only [h2]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h4 := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 1 / (4 * ξ))
  have e2 : 16 * (κp + 1) ^ 4 / κm ^ 2 * (16 * |J0| + 8 * |J60|) / (4 * ξ) * G.bnormSq dp.c f =
      1 / (4 * ξ) * (16 * (κp + 1) ^ 4 / κm ^ 2 * (16 * |J0| + 8 * |J60|) *
        G.bnormSq dp.c f) := by ring
  rw [e2, Spatial.SpatialData.sqNorm]
  linarith only [hsum, h4]

/-- The far cut (9.7) at accuracy `w` at node data with `𝓛 ≤ B'𝒟` on a grid comparable to
`ℓ ∈ [1, L]` and the low mode at accuracy `w/8` with constant `C` ((6.7)), for
`R ≥ κ₊(1 + 4·2^N)` once `128B'C_geo ≤ Nλw²` with `λ = w/(8(2C + 1))`. -/
private theorem nodeComp_far (dp : Spatial.SpatialData l) (hMp : dp.IsMarkov)
    (G : Spatial.CellGrid l) {κm κp ℓ mhi B' w C lw : ℝ} {N : ℕ} (hG : G.Comparable κm κp ℓ)
    (hκm : 0 < κm) (hκ1 : κm ≤ 1) (hℓ : 1 ≤ ℓ) (hℓl : ℓ ≤ l)
    (hmhi : ∀ I, G.cellMass dp.c I ≤ mhi) (hB : ∀ f, dp.energy f ≤ B' * G.form dp.c f)
    (hB'0 : 0 ≤ B') (hw : 0 < w) (hC : 0 ≤ C)
    (hlow : ∀ g : Site l → ℝ, ∑ a, dp.c a * g a * ∑ b, dp.P a b * g b ≤
      w / 8 * dp.sqNorm g + C * G.bnormSq dp.c g)
    (hlw : lw = w / (8 * (2 * C + 1))) (hN0 : 0 < N)
    (hNb : 128 * B' * ((mhi + (4 * κp + 1) ^ 2 / κm ^ 2) * (3776 * κp ^ 2) /
      (κm ^ 2 * Real.log 2 ^ 2)) ≤ N * (lw * w ^ 2))
    (R : ℝ) (hR : κp * (1 + 4 * 2 ^ N) ≤ R) (f : Site l → ℝ) :
    ∑ a, dp.c a * (∑ b, (if R ≤ Spatial.SpatialData.rho ℓ a b then dp.P a b else 0) * f b) ^ 2 ≤
      w ^ 2 * dp.sqNorm f := by
  have hlw0 : 0 < lw := by rw [hlw]; positivity
  have hinc := fun I => Spatial.farCut_incident dp hMp G hG hκm hκ1 hℓ hℓl hmhi hB hB'0 hN0 hR I
  refine Spatial.farCut_core dp hMp G ℓ R hlw0 (by positivity) hC hinc hlow ?_ ?_ hw.le f
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [mul_div_assoc', div_le_iff₀ hNr]
    nlinarith only [hNb]
  · have : 2 * C * lw ≤ w / 8 := by
      rw [hlw, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hw, hC]
    linarith only [this, hw]

end NodeTools

/-- The comparisons of `LegComp` at the step datum of every node `k` of a track, with
constants depending only on the basic data of the original entrance and `d₀`: the cell masses
in `[m'_lo, m'_hi]` and `b'𝒟 ≤ 𝓛 ≤ B'𝒟` on every comparable grid, and (9.7) at accuracy `1/24`
with `C_ε` and, for each `w > 0`, `R_*(w)`. -/
theorem legs_nodeComp (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin)
    (hd₀ : 0 < d₀) :
    ∃ mlo' mhi' b' B' : ℝ, 0 < mlo' ∧ mlo' ≤ mhi' ∧ 0 < b' ∧ b' ≤ B' ∧ ∃ Cε : ℝ, 0 < Cε ∧
    ∀ w : ℝ, 0 < w → ∃ Rs e₀ η₀ Λ₀ : ℝ, 1 ≤ Rs ∧ 0 < e₀ ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η₀ → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => Rs) {w} := by
  have hκm : 0 < κm := hκ.1
  have hκ1 : κm ≤ 1 := by linarith only [hκ.2.1]
  have hκp : 4 ≤ κp := hκ.2.2
  have hmlo : 0 < mlo := hm.1
  obtain ⟨mlo₁, mhi₁, b₁, B₁, -, -, hb₁, hbB₁, Cε₁, hCε₁, hO⟩ :=
    legs_outgoingComp κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨bF, BF, ηF, ΛF, hbF, hBF, hηF, hΛF, hFE⟩ :=
    Spatial.spatial_formEquiv κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨CG, hCG, hCGr⟩ :=
    Spatial.spatial_changeGrid κm κp mlo mhi ⟨hκm, by linarith only [hκ1, hκp]⟩ hm
  obtain ⟨C24, e24, η24, Λ24, hC24, he24, hη24, hΛ24, hLM24⟩ :=
    Spatial.spatial_lowMode κm κp mlo mhi bin Bin J0 J60 d₀ (1 / 24) hκ hm hb hd₀
      (by norm_num)
  obtain ⟨SK, hSK⟩ : ∃ SK : ℝ, SK = 16 * (κp + 1) ^ 4 / κm ^ 2 * (16 * |J0| + 8 * |J60|) :=
    ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = min b₁ (min bF (bin / CG)) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max B₁ (max BF (Bin * CG)) := ⟨_, rfl⟩
  obtain ⟨Cε, hCε⟩ : ∃ Cε : ℝ, Cε = max Cε₁ (max C24 (SK / (4 * (1 / 24)))) := ⟨_, rfl⟩
  have hb'0 : 0 < b' := by rw [hb']; exact lt_min hb₁ (lt_min hbF (div_pos hb.1 hCG))
  have hbB : b' ≤ B' := by
    rw [hb', hB']
    exact (min_le_left _ _).trans (hbB₁.trans (le_max_left _ _))
  have hB'0 : 0 < B' := hb'0.trans_le hbB
  have hCε0 : 0 < Cε := by rw [hCε]; exact hCε₁.trans_le (le_max_left _ _)
  refine ⟨mlo, mhi, b', B', hmlo, hm.2, hb'0, hbB, Cε, hCε0, fun w hw => ?_⟩
  obtain ⟨Rs₁, e₁, η₁, Λ₁, hRs₁, he₁, hη₁, hΛ₁, hO'⟩ := hO w hw
  obtain ⟨Cw, ew, ηw, Λw, hCw, hew, hηw, hΛw, hLMw⟩ :=
    Spatial.spatial_lowMode κm κp mlo mhi bin Bin J0 J60 d₀ (w / 8) hκ hm hb hd₀ (by positivity)
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = max Cw (SK / (4 * (w / 8))) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; exact hCw.le.trans (le_max_left _ _)
  obtain ⟨lw, hlw⟩ : ∃ lw : ℝ, lw = w / (8 * (2 * Cs + 1)) := ⟨_, rfl⟩
  have hlw0 : 0 < lw := by rw [hlw]; positivity
  obtain ⟨Cgeo, hCgeo⟩ : ∃ Cgeo : ℝ, Cgeo = (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) *
      (3776 * κp ^ 2) / (κm ^ 2 * Real.log 2 ^ 2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈128 * B' * Cgeo / (lw * w ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hNb : 128 * B' * Cgeo ≤ N * (lw * w ^ 2) := by
    have h1 := Nat.le_ceil (128 * B' * Cgeo / (lw * w ^ 2))
    have h2 : (⌈128 * B' * Cgeo / (lw * w ^ 2)⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hlw0 (pow_pos hw 2)]
  rw [hCgeo] at hNb
  refine ⟨max Rs₁ (κp * (1 + 4 * 2 ^ N)), min e₁ (min (1 / 2) (min e24 ew)),
    min η₁ (min ηF (min η24 ηw)), min Λ₁ (min ΛF (min Λ24 Λw)), hRs₁.trans (le_max_left _ _),
    lt_min he₁ (lt_min (by norm_num) (lt_min he24 hew)),
    lt_min hη₁ (lt_min hηF (lt_min hη24 hηw)), lt_min hΛ₁ (lt_min hΛF (lt_min hΛ24 hΛw)), ?_⟩
  intro l _ T m η Λ e lam k hT hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he hcmp d hd hh hell G hG
  -- the thresholds
  have hη₁' : η ≤ η₁ := hη.trans (min_le_left _ _)
  have hηF' : η ≤ ηF := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη24' : η ≤ η24 :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηw' : η ≤ ηw :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he₁' : e ≤ e₁ := he.trans (min_le_left _ _)
  have he12 : e ≤ 1 / 2 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he24' : e ≤ e24 :=
    he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hew' : e ≤ ew :=
    he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hΛ₁' : Λ ≤ Λ₁ := hΛ.trans (min_le_left _ _)
  have hΛF' : Λ ≤ ΛF := hΛ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΛ24' : Λ ≤ Λ24 :=
    hΛ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hΛw' : Λ ≤ Λw :=
    hΛ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the node data, the window and the masses
  have hMp : (T.dat k).IsMarkov := (hB.1 k le_rfl).1
  have hcd : d.mass = (T.dat k).c := by rw [← hd]; rfl
  have hℓ2 := nodeComp_window T hs hB
  have hℓl : Spatial.ellAt m (T.s k) ≤ l := hB.2.2.2.1
  have hmass : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (Spatial.ellAt m (T.s k)) →
      ∀ I, mlo ≤ G'.cellMass (T.dat k).c I ∧ G'.cellMass (T.dat k).c I ≤ mhi :=
    fun G' hG' I => ⟨(hB.2.1 k le_rfl G' hG' I).1, (hB.2.1 k le_rfl G' hG' I).2.1⟩
  have hGk : G.Comparable κm κp (Spatial.ellAt m (T.s k)) := hell ▸ hG
  -- the conclusion from the form bounds, the low mode at `1/24` and at `w/8` at the node data
  have hfin : (∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (Spatial.ellAt m (T.s k)) →
      ∀ f, b' * G'.form (T.dat k).c f ≤ (T.dat k).energy f ∧
        (T.dat k).energy f ≤ B' * G'.form (T.dat k).c f) →
      (∀ f : Site l → ℝ, ∑ a, (T.dat k).c a * f a * ∑ b, (T.dat k).P a b * f b ≤
        1 / 24 * (T.dat k).sqNorm f + Cε * G.bnormSq (T.dat k).c f) →
      (∀ g : Site l → ℝ, ∑ a, (T.dat k).c a * g a * ∑ b, (T.dat k).P a b * g b ≤
        w / 8 * (T.dat k).sqNorm g + Cs * G.bnormSq (T.dat k).c g) →
      LegComp d (ellOf d) G κm κp mlo mhi b' B' Cε
        (fun _ => max Rs₁ (κp * (1 + 4 * 2 ^ N))) {w} := by
    intro hformB hlow24 hloww
    refine nodeComp_legComp d (T.dat k) hd hMp.1 G
      (fun G' hG' I => hmass G' (hell ▸ hG') I) (fun G' hG' f => hformB G' (hell ▸ hG') f)
      hlow24 fun R hRR f => ?_
    rw [hell]
    exact nodeComp_far (T.dat k) hMp G hGk hκm hκ1 (by linarith only [hℓ2]) hℓl
      (fun I => (hmass G hGk I).2) (fun g => (hformB G hGk g).2) hB'0.le hw hCs0 hloww hlw hN0
      hNb R ((le_max_right _ _).trans hRR) f
  have hweak : ∀ (dp : Spatial.SpatialData l), (∀ a, 0 < dp.c a) → ∀ {x a c₁ c₂ : ℝ}
      (f : Site l → ℝ), x ≤ a * dp.sqNorm f + c₁ * G.bnormSq dp.c f → c₁ ≤ c₂ →
      x ≤ a * dp.sqNorm f + c₂ * G.bnormSq dp.c f := by
    intro dp _ x a c₁ c₂ f h hc
    have hS : 0 ≤ G.bnormSq dp.c f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hS))
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · -- node `0`: the basic data of the entrance
    subst hk0
    obtain ⟨G0, hG0, hFB0⟩ := hB.2.2.2.2.1
    have h0J := hB.2.2.2.2.2.1
    have h60J := hB.2.2.2.2.2.2
    have hℓ1 : (1 : ℝ) ≤ Spatial.ellAt m (T.s 0) := by linarith only [hℓ2]
    refine hfin (fun G' hG' f => ?_) (fun f => ?_) (fun g => ?_)
    · have hc1 := (hCGr l (T.dat 0).c _ G0 G' hMp.1 hℓ1 hG0 hG' (hmass G0 hG0)
        (hmass G' hG') f).1
      have hc2 := (hCGr l (T.dat 0).c _ G' G0 hMp.1 hℓ1 hG' hG0 (hmass G' hG')
        (hmass G0 hG0) f).1
      have hD' := nodeComp_formNonneg G' (T.dat 0).c f fun a => (hMp.1 a).le
      obtain ⟨hlo, hhi⟩ := hFB0 f
      have hbb : b' ≤ bin / CG := by
        rw [hb']; exact (min_le_right _ _).trans (min_le_right _ _)
      have hBB : Bin * CG ≤ B' := by
        rw [hB']; exact (le_max_right _ _).trans (le_max_right _ _)
      constructor
      · have h1 : G'.form (T.dat 0).c f / CG ≤ G0.form (T.dat 0).c f := by
          rw [div_le_iff₀ hCG]; linarith only [hc2]
        have h2 := mul_le_mul_of_nonneg_left h1 hb.1.le
        have h3 := mul_le_mul_of_nonneg_right hbb hD'
        have e : bin / CG * G'.form (T.dat 0).c f = bin * (G'.form (T.dat 0).c f / CG) := by
          ring
        linarith only [h2, h3, e, hlo]
      · have h1 := mul_le_mul_of_nonneg_left hc1 (hb.1.trans_le hb.2).le
        have h2 := mul_le_mul_of_nonneg_right hBB hD'
        nlinarith only [h1, h2, hhi]
    · have h := nodeComp_low0 (T.dat 0) hMp G hGk hκm hκ1 hℓ2 hℓl h0J h60J
        (by norm_num : (0 : ℝ) < 1 / 24) f
      rw [← hSK] at h
      exact hweak _ hMp.1 f h (by rw [hCε]; exact (le_max_right _ _).trans (le_max_right _ _))
    · have h := nodeComp_low0 (T.dat 0) hMp G hGk hκm hκ1 hℓ2 hℓl h0J h60J
        (by positivity : (0 : ℝ) < w / 8) g
      rw [← hSK] at h
      exact hweak _ hMp.1 g h (by rw [hCs]; exact le_max_right _ _)
  by_cases hkret : k ∈ T.ret
  · -- a return node: the outgoing comparisons
    have h := hO' l T m η Λ e lam k hT hk hs hmesh hB hη0 hη₁' hmd hΛ0 hΛ₁' hR he0 he₁' hcmp
      hkret d hd hh hell G hG
    refine nodeComp_mono d _ G (fun a => by rw [hcd]; exact (hMp.1 a).le) h
      (fun G' hG' I => by rw [hcd]; exact hmass G' (hell ▸ hG') I)
      (by rw [hb']; exact min_le_left _ _) (by rw [hB']; exact le_max_left _ _)
      (by rw [hCε]; exact le_max_left _ _) (le_max_left _ _)
  · -- an interior node: the comparison of §6 at the incoming trace
    have hpre : T.pre k = T.dat k := hT k hkret
    refine hfin (fun G' hG' f => ?_) (fun f => ?_) (fun g => ?_)
    · have h := hFE l T m η Λ e lam k hT hk hs hmesh hB hη0 (Or.inl hηF') hmd hΛ0 hΛF' hR he0
        he12 hcmp G' hG' f
      rw [hpre] at h
      have hD' := nodeComp_formNonneg G' (T.dat k).c f fun a => (hMp.1 a).le
      have hbb : b' ≤ bF := by rw [hb']; exact (min_le_right _ _).trans (min_le_left _ _)
      have hBB : BF ≤ B' := by rw [hB']; exact (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨(mul_le_mul_of_nonneg_right hbb hD').trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right hBB hD')⟩
    · have h := hLM24 l T m η Λ e lam k hT hk hs hmesh hB hη0 hη24' hmd hΛ0 hΛ24' hR he0 he24'
        hcmp G hGk f
      rw [hpre] at h
      exact hweak _ hMp.1 f h (by rw [hCε]; exact (le_max_left _ _).trans (le_max_right _ _))
    · have h := hLMw l T m η Λ e lam k hT hk hs hmesh hB hη0 hηw' hmd hΛ0 hΛw' hR he0 hew'
        hcmp G hGk g
      rw [hpre] at h
      exact hweak _ hMp.1 g h (by rw [hCs]; exact le_max_left _ _)

end Anderson2D.Unif
