module

public import AndersonEdge.Stage.WarmTail
public import AndersonEdge.Stage.StageStart
public import AndersonEdge.Stage.DisplacementStart
public import AndersonEdge.Stage.LocalPoincare

/-!
# The lines of the bundle before the first join (§18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The type of a line at the state before the first join: `Δ`, the side, the step-8 tier, the
context, the family, the state and the time `s₀`. -/
abbrev Line0 : Type := ℝ → ∀ (l : ℕ) [NeZero l], Tier8 → Ctx → Set (Site l → ℝ) → RespData l →
  ℝ → Prop

/-- The ordinary bounds of §17.3 [sub:warm-3] as a line at the state before the first join. -/
def ordLine (CP : ℝ) : Line0 := fun Δ l _ t8 c _ d s =>
  Ordinary d (warmRef l c) ((warmRef l c).β / (warmRef l c).m) s c.mf c.𝔟 c.Λ (c.A s)
      (c.B s) CP t8.C Δ

/-- A line at the state before the first join, on the start event intersected with `startPot`, for
the allowances `caps`. -/
def StartAt (U : UnitFrame) (caps : CapsFn) (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2)
    (t6 : Tier6) (Line : Line0) : Prop :=
  AsmTail U Ab B₀ CF t6.L₀s (fun _ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
      let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
      let A := (caps t2.Bs 𝔪 𝔟 m.im).1
      let B := (caps t2.Bs 𝔪 𝔟 m.im).2
      let c : Ctx := ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪),
        firstStart g k N (31 * Real.log 𝔪), A, B, E, m⟩
      ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot 𝔪 γ g (k 0),
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        Line (U.delta t8 𝔟 m.im) l t8 c ↑Fam
          (stagePreE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0) (gridTime g (k 0)))

/-- A line at the state before the first join for all allowances with `CapHyp`, at the histories of
the start event and `startPot` where the ordinary bounds of §17.3 [sub:warm-3] holds. -/
def StartLineF (U : UnitFrame) (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (Line : Line0) :
    Prop :=
  AsmTail U Ab B₀ CF t6.L₀s (fun _ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
      let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
      let s₀ := dExp * Real.log 𝔟
      ∀ A B : ℝ → ℝ, CapHyp A B (𝔪 / m.im) 𝔟 s₀ (Real.log 𝔪)
        ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
      let c : Ctx := ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪),
        firstStart g k N (31 * Real.log 𝔪), A, B, E, m⟩
      ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot 𝔪 γ g (k 0),
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        let d := stagePreE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0
        ordLine t2.CP (U.delta t8 𝔟 m.im) l t8 c ↑Fam d (gridTime g (k 0)) →
          Line (U.delta t8 𝔟 m.im) l t8 c ↑Fam d (gridTime g (k 0)))

/-- A line for all allowances with `CapHyp`, at allowances that have `CapHyp` and give the ordinary
bounds of §17.3 [sub:warm-3]. -/
theorem StartAt.of_lineF {U : UnitFrame} (hU : U.MeshMono) {caps : CapsFn} {Ab B₀ DS aρ CF : ℝ}
    {t2 : Tier2} {t6 : Tier6} {Line : Line0}
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (fun _ _ _ _ _ 𝔪 γ 𝔟 _ _ _ m _ _ _ _ _ _ _ _ _ =>
      CapHyp (caps t2.Bs 𝔪 𝔟 m.im).1 (caps t2.Bs 𝔪 𝔟 m.im).2 (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟)
        (Real.log 𝔪) ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2))
    (hord : StartAt U caps Ab B₀ DS aρ CF t2 t6 (ordLine t2.CP))
    (h : StartLineF U Ab B₀ DS aρ CF t2 t6 Line) :
    StartAt U caps Ab B₀ DS aρ CF t2 t6 Line := by
  refine AsmTail.weaken (AsmTail.and hU (AsmTail.and hU hcap hord) h) ?_
  intro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨hc, ho⟩, hl⟩ t8 A B c ω hω ℰ
  exact hl _ _ hc ω hω ℰ (ho ω hω ℰ)

/-! ### Conjugations, weights and large scales -/

section

open scoped Matrix.Norms.L2Operator

/-- Two diagonal conjugations of one matrix whose exponents differ by at most `a` have bounds that
differ by at most the factor `e^{2a}`. -/
private theorem warmStart_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    {φ ψ : ι → ℝ} {a t : ℝ} (ht : 0 ≤ t) (h : ∀ x, |φ x - ψ x| ≤ a)
    (hM : OpLe (diagonal (fun x => ((Real.exp (ψ x) : ℝ) : ℂ)) * M *
      diagonal (fun x => ((Real.exp (-ψ x) : ℝ) : ℂ))) t) :
    OpLe (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * M *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) (t * Real.exp (2 * a)) := by
  have hdiag : ∀ δ : ι → ℝ, (∀ x, δ x ≤ a) →
      ‖(diagonal fun x => ((Real.exp (δ x) : ℝ) : ℂ) : Matrix ι ι ℂ)‖ ≤ Real.exp a := by
    intro δ hδ
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (hδ x)
  have e : diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * M *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) =
      diagonal (fun x => ((Real.exp (φ x - ψ x) : ℝ) : ℂ)) *
        (diagonal (fun x => ((Real.exp (ψ x) : ℝ) : ℂ)) * M *
          diagonal (fun x => ((Real.exp (-ψ x) : ℝ) : ℂ))) *
        diagonal (fun x => ((Real.exp (ψ x - φ x) : ℝ) : ℂ)) := by
    ext x z
    simp only [mul_diagonal, diagonal_mul]
    have h1 : Real.exp (φ x) = Real.exp (φ x - ψ x) * Real.exp (ψ x) := by
      rw [← Real.exp_add, sub_add_cancel]
    have h2 : Real.exp (-φ z) = Real.exp (-ψ z) * Real.exp (ψ z - φ z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, h2]
    push_cast
    ring
  refine conjPassiveCol_opLe_of_norm ?_
  rw [e]
  have h3 := conjPassiveCol_norm_of_opLe ht hM
  have h1 := hdiag (fun x => φ x - ψ x) fun x => (le_abs_self _).trans (h x)
  have h2 := hdiag (fun x => ψ x - φ x) fun x =>
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (h x))
  calc _ ≤ Real.exp a * t * Real.exp a :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul h1 h3 (norm_nonneg _) (Real.exp_pos _).le)) h2 (norm_nonneg _)
          (by positivity))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

end

/-- `(λ + u)^b` has slope at most `bλ^{b−1}` on `u ≥ 0` and `(λ + u)^b − λ^b` is within `λ^b` of
`u^b`, for `0 < b ≤ 1` and `λ > 0`. -/
private theorem warmStart_shift {b lam u v : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hlam : 0 < lam)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(lam + u) ^ b - (lam + v) ^ b| ≤ b * lam ^ (b - 1) * |u - v| ∧
      |u ^ b - ((lam + u) ^ b - lam ^ b)| ≤ lam ^ b := by
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      |(lam + t) ^ b - (lam + s) ^ b| ≤ b * lam ^ (b - 1) * (t - s) := fun s t hs hst => by
    have h1 : 0 < lam + s := by linarith
    have h2 : (lam + s) ^ b ≤ (lam + t) ^ b := Real.rpow_le_rpow h1.le (by linarith) hb.le
    have h3 : 0 ≤ (t - s) / (lam + s) := div_nonneg (by linarith) h1.le
    have h4 := rpow_one_add_le_one_add_mul_self (s := (t - s) / (lam + s)) (by linarith) hb.le hb1
    have h5 : (lam + t) ^ b = (lam + s) ^ b * (1 + (t - s) / (lam + s)) ^ b := by
      rw [← Real.mul_rpow h1.le (by linarith)]
      congr 1
      field_simp
      ring
    have h6 : (lam + s) ^ b / (lam + s) ≤ lam ^ (b - 1) := by
      rw [← Real.rpow_sub_one h1.ne']
      exact Real.rpow_le_rpow_of_nonpos hlam (by linarith) (by linarith)
    rw [abs_of_nonneg (by linarith), h5]
    calc (lam + s) ^ b * (1 + (t - s) / (lam + s)) ^ b - (lam + s) ^ b
        ≤ (lam + s) ^ b * (1 + b * ((t - s) / (lam + s))) - (lam + s) ^ b :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h1.le _)) _
      _ = b * ((lam + s) ^ b / (lam + s)) * (t - s) := by ring
      _ ≤ b * lam ^ (b - 1) * (t - s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hb.le) (by linarith)
  refine ⟨?_, ?_⟩
  · rcases le_total u v with h | h
    · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 h)]
      exact key u v hu h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact key v u hv h
  · have h1 : u ^ b ≤ (lam + u) ^ b := Real.rpow_le_rpow hu (by linarith) hb.le
    have h2 := Real.rpow_add_le_add_rpow hlam.le hu hb.le hb1
    rw [abs_le]
    constructor <;> linarith [Real.rpow_nonneg hlam.le b]

/-- `𝔟 > 1` and `X ≤ 𝔟^s` for `𝔪` large, when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem warmStart_large {Ab s : ℝ} (hAb : 1 ≤ Ab) (hs : 0 < s) (X : ℝ) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 1 < 𝔟 ∧ X ≤ 𝔟 ^ s := by
  have hAb0 : 0 < Ab := by linarith
  filter_upwards [(tendsto_rpow_atTop (div_pos hs hAb0)).eventually_ge_atTop X,
    Filter.eventually_gt_atTop (1 : ℝ)] with 𝔪 h1 h2 𝔟 h𝔟 h
  have hb : 1 < 𝔟 := by
    by_contra hcon
    exact absurd (h.trans (Real.rpow_le_one h𝔟.le (not_lt.1 hcon) hAb0.le)) (not_le.2 h2)
  refine ⟨hb, h1.trans ?_⟩
  have h3 := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 𝔪) h (div_pos hs hAb0).le
  rwa [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb0.ne'] at h3

/-- A multiple of `2 + log 𝔪` is below every positive power of `𝔪`. -/
private theorem warmStart_log (K : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, K * (2 + Real.log 𝔪) ≤ 𝔪 ^ e := by
  have h := (isLittleO_log_rpow_atTop he).bound
    (show (0 : ℝ) < 1 / (2 * (|K| + 1)) by positivity)
  filter_upwards [h, (tendsto_rpow_atTop he).eventually_ge_atTop (4 * |K|),
    Filter.eventually_ge_atTop (1 : ℝ)] with 𝔪 h1 h2 h3
  have hl : 0 ≤ Real.log 𝔪 := Real.log_nonneg h3
  have hp : 0 ≤ 𝔪 ^ e := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp, one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h1
  have h4 : K * (2 + Real.log 𝔪) ≤ |K| * (2 + Real.log 𝔪) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  nlinarith [abs_nonneg K]

/-- The length factor at the start `s₀` of the stages is `𝔟^d`. -/
private theorem warmStart_cap {𝔟 : ℝ} (h𝔟 : 1 ≤ 𝔟) (s₀ : ℝ) : capLen 𝔟 s₀ s₀ = 𝔟 ^ dExp := by
  unfold capLen
  rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one,
    max_eq_right (Real.one_le_rpow h𝔟 (by norm_num [dExp]))]

/-- The conjugated `ωC_ω` as a diagonal conjugation of `ωC_ω`. -/
private theorem warmStart_T {d : RespData l} (hd : RootState d) (φ : Site l → ℝ) (r w : ℝ) :
    w • conjPassiveCol_T (realL d) φ r w =
      diagonal (fun x => ((Real.exp (r * φ x) : ℝ) : ℂ)) * ((w : ℂ) • passiveC d.C w) *
        diagonal (fun x => ((Real.exp (-(r * φ x)) : ℝ) : ℂ)) := by
  rw [(conjPassiveCol_passive d hd).1 w, mul_smul_comm, smul_mul_assoc, conjPassiveCol_T, Wz, Wz]
  ext x z
  simp only [Matrix.smul_apply, mul_diagonal, diagonal_mul, Complex.real_smul, smul_eq_mul]
  push_cast
  rw [neg_mul]

/-- The conjugated `C` of the active line is the conjugated passive matrix at width one. -/
private theorem warmStart_active_eq {d : RespData l} (hd : RootState d) (φ : Site l → ℝ) (c : ℝ) :
    conjActiveCol_T d (fun x => c * φ x) = conjPassiveCol_T (realL d) φ c 1 := by
  rw [conjActiveCol_T, conjPassiveCol_T, Wz, Wz, ← (conjPassiveCol_passive d hd).2]
  ext x z
  simp only [mul_diagonal, diagonal_mul]
  push_cast
  rw [neg_mul]

/-- The first line of the conjugation with a weight `c(F√h/R)^b` of any size, from the slope bound
R7: the weight `c((1 + F√h/R)^b − 1)` has slope at most `q` per bond and differs from it by at most
`|c|` (§18.2 [inw:12.2]). -/
private theorem warmStart_power {d : RespData l} {𝔟 s₀ Csp b c w : ℝ} (h𝔟 : 1 < 𝔟)
    (hCsp : 0 < Csp) (hs : PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp)
    {F : Site l → ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hF : LipOne F) (hc : |c| * b ≤ 𝔟 ^ (dExp / 4))
    (hw : 1 ≤ w) :
    OpNormLe (diagonal (fun x => ((Real.exp
        (c * (F x * Real.sqrt d.h / capLen 𝔟 s₀ s₀) ^ b) : ℝ) : ℂ)) *
      ((w : ℂ) • passiveC d.C w) * diagonal (fun x => ((Real.exp
        (-(c * (F x * Real.sqrt d.h / capLen 𝔟 s₀ s₀) ^ b)) : ℝ) : ℂ)))
      (Csp * Real.exp (2 * |c|)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = capLen 𝔟 s₀ s₀ := ⟨_, rfl⟩
  have hDe : D = 𝔟 ^ dExp := hD.trans (warmStart_cap h𝔟.le s₀)
  have hD0 : 0 < D := hDe ▸ Real.rpow_pos_of_pos h𝔟0 _
  rw [← hD]
  have hu : ∀ x, 0 ≤ F x * Real.sqrt d.h / D := fun x =>
    div_nonneg (mul_nonneg (hF.1 x) (Real.sqrt_nonneg _)) hD0.le
  have h1 := hs w hw (fun x => c * ((1 + F x * Real.sqrt d.h / D) ^ b - 1)) fun x z => by
    have h2 := (warmStart_shift hb hb1 one_pos (hu x) (hu z)).1
    rw [Real.one_rpow, mul_one, show F x * Real.sqrt d.h / D - F z * Real.sqrt d.h / D =
      (F x - F z) * (Real.sqrt d.h / D) by ring, abs_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hD0.le)] at h2
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
    have h3 : |F x - F z| * (Real.sqrt d.h / D) ≤ torusDist x z * (Real.sqrt d.h / D) :=
      mul_le_mul_of_nonneg_right (hF.2 x z) (div_nonneg (Real.sqrt_nonneg _) hD0.le)
    have h4 : 𝔟 ^ (dExp / 4) * (Real.sqrt d.h / D) =
        𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h := by
      rw [hDe, mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg h𝔟0.le, mul_right_comm,
        ← Real.rpow_add h𝔟0]
      congr 2
      ring
    calc _ ≤ |c| * (b * (|F x - F z| * (Real.sqrt d.h / D))) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |c| * b * (|F x - F z| * (Real.sqrt d.h / D)) := by ring
      _ ≤ 𝔟 ^ (dExp / 4) * (torusDist x z * (Real.sqrt d.h / D)) :=
          mul_le_mul hc h3 (mul_nonneg (abs_nonneg _)
            (div_nonneg (Real.sqrt_nonneg _) hD0.le)) (Real.rpow_nonneg h𝔟0.le _)
      _ = _ := by rw [mul_left_comm, h4, mul_comm]
  refine warmStart_conj hCsp.le (fun x => ?_) h1
  have h5 := (warmStart_shift hb hb1 one_pos (hu x) (hu x)).2
  rw [Real.one_rpow] at h5
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h5

/-- The Hilbert bound of the conjugated `ωC_ω` at every rate `|r| ≤ a`: three lines between the
unweighted contraction and the slope bound R7, for the weight regularized at `λ`
(§18.2 [inw:12.2]). -/
private theorem warmStart_hilbert {d : RespData l} (hd : RootState d) {𝔟 s₀ Csp b am lam : ℝ}
    (h𝔟 : 1 < 𝔟) (hCsp : 0 < Csp)
    (hs : PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp) (hb : 0 < b)
    (hb1 : b ≤ 1) (hlam : 0 < lam) (h1 : am * lam ^ b ≤ 1 / 8)
    (h2 : am * (b * lam ^ (b - 1)) ≤ 𝔟 ^ (dExp / 4))
    (h3 : 4 * (am * (b * lam ^ (b - 1))) * Real.log (max 1 Csp) ≤ 𝔟 ^ (dExp / 4))
    {F : Site l → ℝ} (hF : LipOne F) {r w : ℝ} (hr : |r| ≤ am) (hw : 1 ≤ w) :
    OpLe (w • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b (capLen 𝔟 s₀ s₀) F) r w) 2 := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = capLen 𝔟 s₀ s₀ := ⟨_, rfl⟩
  have hDe : D = 𝔟 ^ dExp := hD.trans (warmStart_cap h𝔟.le s₀)
  have hD0 : 0 < D := hDe ▸ Real.rpow_pos_of_pos h𝔟0 _
  rw [← hD, warmStart_T hd]
  obtain ⟨u, hu⟩ : ∃ u : Site l → ℝ, u = fun x => F x * Real.sqrt d.h / D := ⟨_, rfl⟩
  have hu0 : ∀ x, 0 ≤ u x := fun x => by
    rw [hu]
    exact div_nonneg (mul_nonneg (hF.1 x) (Real.sqrt_nonneg _)) hD0.le
  have hphi : ∀ x, conjPassiveCol_phi d b D F x = u x ^ b := fun x => by
    simp only [conjPassiveCol_phi, hu]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = b * lam ^ (b - 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ mul_pos hb (Real.rpow_pos_of_pos hlam _)
  rw [← hK] at h2 h3
  have ham : 0 ≤ am := (abs_nonneg r).trans hr
  have hq : 0 < 𝔟 ^ (dExp / 4) := Real.rpow_pos_of_pos h𝔟0 _
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 𝔟 ^ (dExp / 4) / K := ⟨_, rfl⟩
  have hZ0 : 0 < Z := hZ ▸ div_pos hq hK0
  have hrK : |r| * K ≤ 𝔟 ^ (dExp / 4) := (mul_le_mul_of_nonneg_right hr hK0.le).trans h2
  have hrZ : |r| ≤ Z := by rw [hZ, le_div_iff₀ hK0]; exact hrK
  obtain ⟨sg, hsg1, hsg⟩ : ∃ sg : ℝ, |sg| = 1 ∧ |r| * sg = r := by
    rcases le_total 0 r with h | h
    · exact ⟨1, abs_one, by rw [mul_one, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Site l → ℝ, χ = fun x => sg * ((lam + u x) ^ b - lam ^ b) := ⟨_, rfl⟩
  have hslope : ∀ x z, |Z * χ x - Z * χ z| ≤
      𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h * torusDist x z := fun x z => by
    have h4 := (warmStart_shift hb hb1 hlam (hu0 x) (hu0 z)).1
    rw [← hK] at h4
    have h5 : |u x - u z| ≤ torusDist x z * (Real.sqrt d.h / D) := by
      rw [hu]
      dsimp only
      rw [show F x * Real.sqrt d.h / D - F z * Real.sqrt d.h / D =
        (F x - F z) * (Real.sqrt d.h / D) by ring, abs_mul,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hD0.le)]
      exact mul_le_mul_of_nonneg_right (hF.2 x z) (div_nonneg (Real.sqrt_nonneg _) hD0.le)
    have h6 : 𝔟 ^ (dExp / 4) * (Real.sqrt d.h / D) =
        𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h := by
      rw [hDe, mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg h𝔟0.le, mul_right_comm,
        ← Real.rpow_add h𝔟0]
      congr 2
      ring
    have h7 : Z * K = 𝔟 ^ (dExp / 4) := by rw [hZ, div_mul_cancel₀ _ hK0.ne']
    rw [hχ]
    dsimp only
    rw [← mul_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hZ0, abs_mul, hsg1,
      one_mul]
    calc Z * |(lam + u x) ^ b - (lam + u z) ^ b|
        ≤ Z * (K * (torusDist x z * (Real.sqrt d.h / D))) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hK0.le)) hZ0.le
      _ = Z * K * (Real.sqrt d.h / D) * torusDist x z := by ring
      _ = _ := by rw [h7, h6]
  have h0 : OpLe ((w : ℂ) • passiveC d.C w) 1 := fun v => by
    have hw0 : 0 < w := by linarith
    have h8 := (field_markov d hd).2.2.2.2.2.2 w hw v
    have h9 : ∀ a, ‖(((w : ℂ) • passiveC d.C w) *ᵥ v) a‖ ^ 2 =
        w ^ 2 * ‖(passiveC d.C w *ᵥ v) a‖ ^ 2 := fun a => by
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hw0.le, mul_pow]
    rw [Finset.sum_congr rfl fun a _ => h9 a, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h8 (sq_nonneg w)).trans_eq ?_
    field_simp
  obtain ⟨W, hW⟩ : ∃ W : Site l → ℝ, W = fun x => Real.exp (Z * χ x) := ⟨_, rfl⟩
  have hDg : ∀ p : ℝ, Dg W p = diagonal fun x => ((Real.exp (p * Z * χ x) : ℝ) : ℂ) := fun p => by
    unfold Dg
    congr 1
    funext x
    rw [hW]
    dsimp only
    rw [← Real.exp_mul]
    congr 2
    ring
  have hDg' : ∀ (p q : ℝ), p * Z = q → Dg W p * ((w : ℂ) • passiveC d.C w) * Dg W (-p) =
      diagonal (fun x => ((Real.exp (q * χ x) : ℝ) : ℂ)) * ((w : ℂ) • passiveC d.C w) *
        diagonal (fun x => ((Real.exp (-(q * χ x)) : ℝ) : ℂ)) := fun p q hpq => by
    have e1 : (fun x => ((Real.exp (p * Z * χ x) : ℝ) : ℂ)) =
        fun x => ((Real.exp (q * χ x) : ℝ) : ℂ) := by rw [hpq]
    have e2 : (fun x => ((Real.exp (-p * Z * χ x) : ℝ) : ℂ)) =
        fun x => ((Real.exp (-(q * χ x)) : ℝ) : ℂ) := by
      funext x
      rw [← hpq]
      congr 2
      ring
    rw [hDg, hDg, e1, e2]
  have hC1 : (1 : ℝ) ≤ max 1 Csp := le_max_left _ _
  have hR : OpLe (Dg W 1 * ((w : ℂ) • passiveC d.C w) * Dg W (-1)) (max 1 Csp) := by
    rw [hDg' 1 Z (one_mul _)]
    exact conjPassiveCol_opLe_mono (hs w hw (fun x => Z * χ x) hslope) hCsp.le (le_max_right _ _)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = |r| / Z := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg (abs_nonneg _) hZ0.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hZ0]; exact hrZ
  have h3l := threeLines_conj ((w : ℂ) • passiveC d.C w) W θ 1 (max 1 Csp)
    (fun x => by rw [hW]; exact Real.exp_pos _) ⟨hθ0, hθ1⟩ zero_le_one (by linarith) h0 hR
  rw [hDg' θ |r| (by rw [hθ, div_mul_cancel₀ _ hZ0.ne']), Real.one_rpow, one_mul] at h3l
  have hpow : max 1 Csp ^ θ ≤ Real.exp (1 / 4) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    have hlog : 0 ≤ Real.log (max 1 Csp) := Real.log_nonneg hC1
    have e : θ = |r| * K / 𝔟 ^ (dExp / 4) := by rw [hθ, hZ]; field_simp
    rw [e, mul_div_assoc', div_le_iff₀ hq]
    have h4 : Real.log (max 1 Csp) * (|r| * K) ≤ Real.log (max 1 Csp) * (am * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hK0.le) hlog
    linarith
  have h4 : OpLe (diagonal (fun x => ((Real.exp (r * ((lam + u x) ^ b - lam ^ b)) : ℝ) : ℂ)) *
      ((w : ℂ) • passiveC d.C w) * diagonal (fun x => ((Real.exp
        (-(r * ((lam + u x) ^ b - lam ^ b))) : ℝ) : ℂ))) (Real.exp (1 / 4)) := by
    have e : ∀ x, |r| * χ x = r * ((lam + u x) ^ b - lam ^ b) := fun x => by
      rw [hχ]
      dsimp only
      rw [← mul_assoc, hsg]
    simp only [e] at h3l
    exact conjPassiveCol_opLe_mono h3l (Real.rpow_nonneg (by linarith) _) hpow
  simp only [hphi]
  have h5 := warmStart_conj (φ := fun x => r * u x ^ b)
    (ψ := fun x => r * ((lam + u x) ^ b - lam ^ b)) (a := 1 / 8) (Real.exp_pos _).le
    (fun x => by
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul hr (warmStart_shift hb hb1 hlam (hu0 x) (hu0 x)).2 (abs_nonneg _)
        ham).trans h1) h4
  refine conjPassiveCol_opLe_mono h5 (by positivity) ?_
  rw [← Real.exp_add, show (1 : ℝ) / 4 + 2 * (1 / 8) = 1 / 2 by norm_num]
  have h6 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

/-- The columns of the conjugated `C` at every rate `|c| ≤ a` from the row bound at a large rate
`s`: the crude `ℓ²` bound, and the two `L⁴` bounds by interpolation between `C` and the weight of
rate `s` (§18.2 [inw:12.2]). -/
private theorem warmStart_columns {d : RespData l} (hd : RootState d) {b D s am Ab 𝔪 𝔟 B₀ : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) {F : Site l → ℝ} (hF : LipOne F)
    (hrow : ∀ x, ∑ z, Real.exp (2 * s * rDist d D x z ^ b) * d.P x z ≤ 2)
    (hy : ∀ x, 3 / 4 ≤ d.y x) (h𝔟 : 1 < 𝔟) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (h𝔪 : 4 ≤ 𝔪)
    (hl4 : 4 ≤ (l : ℝ)) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (hm : Real.sqrt 𝔪 ≤ d.m)
    (hh : 1 / Real.sqrt d.h ≤ l) (hJ : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12))) (hs : am ≤ s)
    (hs0 : 0 < s) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀)
    (hsP : Ab * (3 * (B₀ + 1)) * (am / s) ≤ dExp / 288)
    (h3 : 3 ≤ 𝔟 ^ (dExp / 288 - dExp / 50000)) {c : ℝ} (hc : |c| ≤ am) :
    (∀ x, ∑ z, ‖conjPassiveCol_T (realL d) (conjPassiveCol_phi d b D F) c 1 z x‖ ^ 2 ≤
        2 ^ 2 * (d.m * d.mass x)) ∧
      ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) ∧
        (∀ v : Site l → ℂ, wNorm 4 d.mass
          (conjPassiveCol_T (realL d) (conjPassiveCol_phi d b D F) c 1 *ᵥ v) ≤
            t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
        ∀ x, wNorm 4 d.mass
          (fun z => conjPassiveCol_T (realL d) (conjPassiveCol_phi d b D F) c 1 z x) ≤
            t₂ * Real.sqrt (d.m * d.mass x) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = conjPassiveCol_phi d b D F := ⟨_, rfl⟩
  have hlip : ∀ x z, |ψ x - ψ z| ≤ rDist d D x z ^ b := fun x z => by
    rw [hψ]
    exact conjPassiveCol_phi_lip d hb hb1 hD hF x z
  rw [← hψ]
  obtain ⟨sg, hsg1, hsg⟩ : ∃ sg : ℝ, |sg| = 1 ∧ |c| * sg = c := by
    rcases le_total 0 c with h | h
    · exact ⟨1, abs_one, by rw [mul_one, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = |c| / s := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg (abs_nonneg _) hs0.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hs0]; exact hc.trans hs
  have hh0 : 0 < d.h := div_pos hd.1 hd.2.1
  have hm0 : 0 < d.m := hd.2.1
  have hc₁ : ∀ x, d.h / 2 ≤ d.mass x := fun x => by
    have h1 := hy x
    have h2 : (1 : ℝ) / 2 ≤ d.y x ^ 2 := by nlinarith
    rw [RespData.mass, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h2 hh0.le
  have hrow' : ∀ x, ∑ z, Real.exp (2 * |sg * s * ψ z - sg * s * ψ x|) * d.P x z ≤ 2 := fun x => by
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hrow x)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ((field_markov d hd).1 x z)
    rw [← mul_sub, abs_mul, abs_mul, hsg1, one_mul, abs_of_pos hs0, abs_sub_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlip x z) hs0.le) zero_le_two
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 𝔟 ^ (-(dExp / 12)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.rpow_pos_of_pos h𝔟0 _
  have hε1 : ε ≤ 1 := hε ▸ Real.rpow_le_one_of_one_le_of_nonpos h𝔟.le (by linarith)
  have core := conjActiveCol_core d hd (fun x => sg * s * ψ x) θ 2 (d.h / 2) ε ⟨hθ0, hθ1⟩
    zero_le_two (half_pos hh0) hc₁ hε0.le (by rw [hε, mul_comm]; exact hJ) hrow'
  have e : (fun x => θ * (sg * s * ψ x)) = fun x => c * ψ x := by
    funext x
    have h1 : θ * s = |c| := by rw [hθ, div_mul_cancel₀ _ hs0.ne']
    calc θ * (sg * s * ψ x) = θ * s * sg * ψ x := by ring
      _ = c * ψ x := by rw [h1, hsg]
  dsimp only at core
  rw [e, warmStart_active_eq hd] at core
  obtain ⟨h1c, h2c, h3c⟩ := core
  refine ⟨fun x => (h1c x).trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg hm0.le ((field_markov d hd).2.2.2.2.1 x).le)), _, _, ?_, h2c, h3c⟩
  · have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two hθ1
    rw [Real.rpow_one] at h1
    linarith
  have hεm : 1 ≤ ε * d.m := by
    have h1 : 𝔟 ^ (dExp / 12) ≤ d.m := by
      have h2 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      refine (Real.rpow_le_rpow h𝔟0.le h2 (by positivity)).trans (le_trans ?_ hm)
      rw [← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])
    rw [hε, Real.rpow_neg h𝔟0.le, inv_mul_eq_div,
      one_le_div (Real.rpow_pos_of_pos h𝔟0 _)]
    exact h1
  have hε3 : ε ≤ ε ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h1
  have hX2 : 1 ≤ (ε * d.m) ^ (1 / 4 : ℝ) := Real.one_le_rpow hεm (by norm_num)
  have hX1 : 1 ≤ (2 * ε ^ (1 / 3 : ℝ) * d.m) ^ (1 / 4 : ℝ) := by
    refine Real.one_le_rpow (hεm.trans (mul_le_mul_of_nonneg_right ?_ hm0.le)) (by norm_num)
    linarith
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hinv : (d.h / 2)⁻¹ ^ (1 / 4 : ℝ) ≤ l := by
    have h1 : d.h⁻¹ ≤ (l : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hh 2
      rwa [div_pow, one_pow, Real.sq_sqrt hh0.le, one_div] at h2
    have h3' : (d.h / 2)⁻¹ ≤ (l : ℝ) ^ (4 : ℕ) := by
      rw [inv_div, div_eq_mul_inv]
      calc 2 * d.h⁻¹ ≤ (l : ℝ) ^ 2 * (l : ℝ) ^ 2 :=
            mul_le_mul (by nlinarith) h1 (inv_nonneg.2 hh0.le) (sq_nonneg _)
        _ = _ := by ring
    refine (Real.rpow_le_rpow (inv_nonneg.2 (half_pos hh0).le) h3' (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs2 : Real.sqrt 2 ≤ l := by
    have h1 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    linarith
  have hb0 : 0 ≤ (d.h / 2)⁻¹ ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (inv_nonneg.2 (half_pos hh0).le) _
  have hY1 : (d.h / 2)⁻¹ ^ (1 / 4 : ℝ) * (l * Real.sqrt 2) ≤ 𝔟 ^ (Ab * (3 * (B₀ + 1))) := by
    have h1 : (d.h / 2)⁻¹ ^ (1 / 4 : ℝ) * (l * Real.sqrt 2) ≤ (l : ℝ) ^ (3 : ℕ) := by
      calc _ ≤ (l : ℝ) * (l * l) :=
            mul_le_mul hinv (mul_le_mul_of_nonneg_left hs2 (by positivity)) (by positivity)
              (by positivity)
        _ = _ := by ring
    have h2 : (l : ℝ) ^ (3 : ℕ) ≤ 𝔪 ^ (3 * (B₀ + 1)) := by
      refine (pow_le_pow_left₀ (by positivity) hl 3).trans_eq ?_
      rw [← Real.rpow_mul_natCast (by linarith)]
      congr 1
      push_cast
      ring
    rw [Real.rpow_mul h𝔟0.le]
    exact h1.trans (h2.trans (Real.rpow_le_rpow (by linarith) h𝔪𝔟 (by positivity)))
  have hY2 : (d.h / 2)⁻¹ ^ (1 / 4 : ℝ) * Real.sqrt 2 ≤ 𝔟 ^ (Ab * (3 * (B₀ + 1))) :=
    le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) hl1) hb0) hY1
  have hPθ : Ab * (3 * (B₀ + 1)) * θ ≤ dExp / 288 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))) hsP
    rw [hθ]
    exact div_le_div_of_nonneg_right hc hs0.le
  have hint : ∀ X Y : ℝ, 1 ≤ X → 0 ≤ Y → Y ≤ 𝔟 ^ (Ab * (3 * (B₀ + 1))) →
      X ^ (1 - θ) * Y ^ θ ≤ X * 𝔟 ^ (dExp / 288) := fun X Y hX hY0 hY => by
    have h1 : X ^ (1 - θ) ≤ X := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hX (show 1 - θ ≤ 1 by linarith)
      rwa [Real.rpow_one] at h2
    have h3' : Y ^ θ ≤ 𝔟 ^ (dExp / 288) := by
      refine (Real.rpow_le_rpow hY0 hY hθ0).trans ?_
      rw [← Real.rpow_mul h𝔟0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟.le hPθ
    exact mul_le_mul h1 h3' (Real.rpow_nonneg hY0 _) (by linarith)
  refine (add_le_add (hint _ _ hX1 (mul_nonneg hb0 (by positivity)) hY1)
    (hint _ _ hX2 (mul_nonneg hb0 (Real.sqrt_nonneg _)) hY2)).trans ?_
  have hm4 : 0 ≤ d.m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm0.le _
  have hq : 0 ≤ 𝔟 ^ (-(dExp / 144)) := Real.rpow_nonneg h𝔟0.le _
  have e1 : (2 * ε ^ (1 / 3 : ℝ) * d.m) ^ (1 / 4 : ℝ) ≤
      2 * 𝔟 ^ (-(dExp / 144)) * d.m ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hm0.le, Real.mul_rpow zero_le_two (by positivity),
      ← Real.rpow_mul hε0.le, hε, ← Real.rpow_mul h𝔟0.le,
      show -(dExp / 12) * (1 / 3 * (1 / 4)) = -(dExp / 144) by ring]
    have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq) hm4
  have e2 : (ε * d.m) ^ (1 / 4 : ℝ) ≤ 𝔟 ^ (-(dExp / 144)) * d.m ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hε0.le hm0.le, hε, ← Real.rpow_mul h𝔟0.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith)) hm4
  have e3 : 3 * (𝔟 ^ (-(dExp / 144)) * 𝔟 ^ (dExp / 288)) ≤ 𝔟 ^ (-(dExp / 50000)) := by
    rw [← Real.rpow_add h𝔟0]
    refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h𝔟0.le _)).trans_eq ?_
    rw [← Real.rpow_add h𝔟0]
    congr 1
    ring
  have hq' : 0 ≤ 𝔟 ^ (dExp / 288) := Real.rpow_nonneg h𝔟0.le _
  calc (2 * ε ^ (1 / 3 : ℝ) * d.m) ^ (1 / 4 : ℝ) * 𝔟 ^ (dExp / 288) +
        (ε * d.m) ^ (1 / 4 : ℝ) * 𝔟 ^ (dExp / 288)
      ≤ 2 * 𝔟 ^ (-(dExp / 144)) * d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (dExp / 288) +
        𝔟 ^ (-(dExp / 144)) * d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (dExp / 288) :=
        add_le_add (mul_le_mul_of_nonneg_right e1 hq') (mul_le_mul_of_nonneg_right e2 hq')
    _ = d.m ^ (1 / 4 : ℝ) * (3 * (𝔟 ^ (-(dExp / 144)) * 𝔟 ^ (dExp / 288))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e3 hm4

/-! ### The point before the first join -/

/-- The scales of the torus at a time `s ≤ 60 log u` (§18.2 [inw:12.2]). -/
private theorem warmStart_torus {c₀ u γ Y s : ℝ} {l : ℕ} [NeZero l] (hc₀ : 0 < c₀) (hu : 1 ≤ u)
    (hγ : 0 < γ) (hγu : γ * u ≤ 1) (hl : u ^ 63 ≤ γ * (l : ℝ) ^ 2) (hY : c₀ ≤ Y)
    (h1 : 1 ≤ c₀ ^ 2 * u) (h2 : 1 ≤ c₀ ^ 3 * u) (hs : s ≤ 60 * Real.log u) :
    1 / Real.sqrt (Y ^ 2 * remVar γ s / (u / Y)) ≤ l ∧ 1 / (Y ^ 2 * remVar γ s) ≤ (l : ℝ) ^ 2 ∧
      u ^ 32 ≤ (l : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have he : (u ^ 60)⁻¹ ≤ Real.exp (-s) := by
    have : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
      rw [Real.exp_neg, ← Real.log_rpow hu0, Real.exp_log (by positivity)]
      norm_cast
    rw [← this]
    exact Real.exp_le_exp.2 (by linarith)
  have hβ : γ * (u ^ 60)⁻¹ ≤ remVar γ s := by unfold remVar; gcongr
  have hβ0 : 0 < remVar γ s := lt_of_lt_of_le (by positivity) hβ
  have hγl : 1 ≤ γ * (u ^ 60)⁻¹ * (l : ℝ) ^ 2 / u ^ 3 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc u ^ 3 = u ^ 63 * (u ^ 60)⁻¹ := by field_simp
      _ ≤ γ * (l : ℝ) ^ 2 * (u ^ 60)⁻¹ := by gcongr
      _ = _ := by ring
  have hX : u ^ 3 ≤ remVar γ s * (l : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul] at hγl
    exact hγl.trans (by gcongr)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity)), ← div_le_iff₀' hl0]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : 1 ≤ Y ^ 3 * u := h2.trans (by gcongr)
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ Y ^ 3 * u := h3
      _ ≤ Y ^ 3 * (remVar γ s * (l : ℝ) ^ 2 / u) := by
          gcongr
          rw [le_div_iff₀ hu0]
          refine le_trans ?_ hX
          nlinarith [pow_le_pow_right₀ hu (show 2 ≤ 3 by norm_num)]
      _ = _ := by field_simp
  · rw [div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ Y ^ 2 * u := h1.trans (by gcongr)
    calc (1 : ℝ) ≤ Y ^ 2 * u := h3
      _ ≤ Y ^ 2 * (remVar γ s * (l : ℝ) ^ 2) := by
          gcongr
          refine le_trans ?_ hX
          exact le_self_pow₀ hu (by norm_num)
      _ = _ := by ring
  · have h3 : (u ^ 32) ^ 2 ≤ (l : ℝ) ^ 2 := by
      calc (u ^ 32) ^ 2 = u ^ 63 * u := by ring
        _ ≤ γ * (l : ℝ) ^ 2 * u := by gcongr
        _ = γ * u * (l : ℝ) ^ 2 := by ring
        _ ≤ 1 * (l : ℝ) ^ 2 := by gcongr
        _ = _ := one_mul _
    exact (pow_le_pow_iff_left₀ (by positivity) hl0.le (by norm_num)).1 h3

/-- At the state before the first join with `‖ν − m/Y‖ ≤ 1/4`: the root of the clean run, the
positive solution and the bounds of the density. -/
private theorem warmStart_state {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) {d : RespData l} (hd : d = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0)
    (hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) :
    (∃ ν : Site l → ℂ, d = clData E 𝔪 γ m.im (gridX g γ (k 0) ω, gridTime g (k 0)) ν ∧
      IsPositiveRoot (respHam (gridX g γ (k 0) ω)) E (remVar γ (gridTime g (k 0))) ν) ∧
    RootState d ∧ ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := by
  have hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    obtain ⟨h1, h2⟩ := abs_le.1 (rowNode_y hY hν x)
    exact ⟨by linarith, by linarith⟩
  have hpre := edgeStart_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω
  have hpre0 := edgeStart_pre E 𝔪 γ 𝔟 ρ m g (fun _ _ => 0) k ω
  have hd' : d = edgeDk E 𝔪 γ ρ m g ω (k 0) := hd.trans hpre.1
  rcases h : rootPath E γ ρ m g ω (k 0) with _ | ν
  · have h1 := (hy 0).1
    rw [hd', edgeDk, h, Option.getD_none] at h1
    norm_num [RespData.y, clData] at h1
  have hdν : d = clData E 𝔪 γ m.im (gridX g γ (k 0) ω, gridTime g (k 0)) ν := by
    rw [hd', edgeDk, h, Option.getD_some]
  refine ⟨⟨ν, hdν, typicalImproveSteps_rootPath_root _ _ _ _ _ _ _ h⟩, ?_, hy⟩
  have hR := rowBarrier_preRS (E := E) (ρ := ρ) (g := g) (ω := ω) (ℰ := fun _ _ => 0)
    (fun _ _ => Matrix.isSymm_zero) hk hγ h𝔪 hY h𝔟 0 (by rw [hpre0.2, h]; rfl)
  rwa [hpre0.1, ← hd'] at hR

/-- A line at the state before the first join follows over a frame from its proof at one point: the
base point, the root bounds, the positive solution with `3/4 ≤ y ≤ 5/4`, the slope bound R7 and the
ordinary bounds of §17.3 [sub:warm-3] with `Δ ≤ 1/4`. -/
private theorem warmStart_core {U : UnitFrame} {c₀ C₀ cf Cf cg Csp : ℝ} (hc₀ : 0 < c₀)
    (hOK : U.OK c₀ C₀ cf Cf cg Csp) {Ab B₀ DS aρ CF : ℝ} (hAb : 1 ≤ Ab) {t2 : Tier2} (ht2 : t2.OK)
    {t6 : Tier6} {Line : Line0} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h : ∀ C : ℝ, C₁ ≤ C → ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ (γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ)
      (m : ℂ), BasePt Ab B₀ 𝔪 γ 𝔟 l E m → RootPt c₀ C₀ 𝔪 m → FrameSymbol l 𝔪 γ E m cf Cf →
      1 < 𝔟 → ∀ (d : RespData l),
      (∃ (Z : Site l → ℝ) (ν : Site l → ℂ),
        d = clData E 𝔪 γ m.im (Z, dExp * Real.log 𝔟) ν ∧
        IsPositiveRoot (respHam Z) E (remVar γ (dExp * Real.log 𝔟)) ν ∧ ∀ x, |Z x| ≤ 1) →
      RootState d → d.m = 𝔪 / m.im → d.β = m.im ^ 2 * remVar γ (dExp * Real.log 𝔟) →
      (∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) →
      PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp →
      ∀ (Δ : ℝ) (t8 : Tier8) (A B : ℝ → ℝ) (j30 j31 : ℝ) (Fam : Set (Site l → ℝ)), Δ ≤ 1 / 4 →
      t8.C = C →
      CapHyp A B (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (Real.log 𝔪)
        ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
      30 * Real.log 𝔪 ≤ j30 → (∀ F ∈ Fam, LipOne F) → distFam ⊆ Fam →
      ordLine t2.CP Δ l t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Fam d
        (dExp * Real.log 𝔟) →
      Line Δ l t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Fam d (dExp * Real.log 𝔟)) :
    StartLineF U Ab B₀ DS aρ CF t2 t6 Line := by
  obtain ⟨hBase, hRoot, hSym, -, hDelta, -, hSlope⟩ := hOK
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨C₁, 1, hC₁, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ, -⟩ := hok
  have hC0 : 0 < C := hC₁.trans_le hC
  obtain ⟨M₁, h1⟩ := hBase Ab
  obtain ⟨M₂, h2⟩ := hRoot Ab
  obtain ⟨M₃, h3⟩ := hSym Ab
  obtain ⟨M₄, h4⟩ := hDelta ⟨Cs, jmax, C, ϑ⟩ hϑ hC0 (1 / 4) (by norm_num) Ab
  obtain ⟨M₅, h5⟩ := hSlope Ab
  obtain ⟨M₆, h6⟩ := Filter.eventually_atTop.1
    ((h C hC).and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨0, max M₁ (max M₂ (max M₃ (max M₄ (max M₅ M₆)))), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF t8 s₀ A B hcap c ω hω ℰ d hord
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h𝔪
  obtain ⟨hB, -, hdiv⟩ := h1 B₀ L₀ 0 𝔪 γ 𝔟 l E m n g N k m1 hf
  have hR := h2 B₀ L₀ 0 𝔪 γ 𝔟 l E m n g N k m2 hf
  have hS := h3 B₀ L₀ 0 𝔪 γ 𝔟 l E m n g N k m3 hf
  have hΔ := (h4 B₀ L₀ 0 𝔪 γ 𝔟 l E m n g N k m4 hf).2
  have hslope := h5 B₀ DS aρ CF t2 t6 t8 L₀ 0 𝔪 γ 𝔟 l E m n Ωs g N k ↑Fam ht2 m5 hf ω hω.1 ℰ
  obtain ⟨hpt, h𝔪2⟩ := h6 𝔪 m6
  have hB' := hB
  obtain ⟨hγ, -, h𝔟0, -, h𝔪𝔟, -⟩ := hB'
  have h𝔟 : 1 < 𝔟 := by
    by_contra hcon
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 hcon) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  have hY : 0 < m.im := hc₀.trans_le hR.1
  obtain ⟨hk, -, hk0, hkN, -⟩ := hdiv
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => (hord.1 x).trans hΔ
  obtain ⟨⟨ν, hdν, hroot⟩, hRS, hy⟩ := warmStart_state (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟)
    (ρ := ((l : ℝ) ^ 2) ^ (-aρ)) (m := m) (g := g) (ℰ := ℰ) (ω := ω) hk hγ (by linarith) hY h𝔟
    (d := d) rfl hν
  have hpd := conjActiveStart_pre_data E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0
  rw [hk0] at hpd hdν hroot
  have hpot : ∀ x, |gridX g γ (k 0) ω x| ≤ 1 := fun x =>
    (hω.2 x).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hj30 : 30 * Real.log 𝔪 ≤ firstStart g k N (30 * Real.log 𝔪) :=
    Anderson2D.Stage.rowExpStart_firstStart g k N (by
      rw [hkN]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 𝔪 by linarith)])
  rw [hk0] at hord ⊢
  exact hpt γ 𝔟 l E m hB hR hS h𝔟 d ⟨_, ν, hdν, hroot, hpot⟩ hRS hpd.1 hpd.2 hy hslope _ t8 A B _ _
    ↑Fam hΔ rfl hcap hj30 hF.1 hF.2.1 hord

/-- The bounds of the conjugated `ωC_ω` at every rate `|r| ≤ a` and of the columns of the conjugated
`C` at every rate `|c| ≤ a`, at the state before the first join, for `𝔪` large
(§18.2 [inw:12.2]). -/
private theorem warmStart_lines (c₀ C₀ Ab B₀ Csp b am : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCsp : 0 < Csp) (hb : 0 < b) (hb1 : b ≤ 1) (ham : 0 ≤ am) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ (γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
      BasePt Ab B₀ 𝔪 γ 𝔟 l E m → RootPt c₀ C₀ 𝔪 m → 1 < 𝔟 → ∀ d : RespData l, RootState d →
      d.m = 𝔪 / m.im → d.β = m.im ^ 2 * remVar γ (dExp * Real.log 𝔟) →
      (∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) →
      PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp →
      d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) → ∀ F : Site l → ℝ, LipOne F →
      let ψ := conjPassiveCol_phi d b (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) F
      (∀ r w : ℝ, |r| ≤ am → 1 ≤ w → OpLe (w • conjPassiveCol_T (realL d) ψ r w) 2) ∧
      ∀ c : ℝ, |c| ≤ am →
        (∀ x, ∑ z, ‖conjPassiveCol_T (realL d) ψ c 1 z x‖ ^ 2 ≤ 2 ^ 2 * (d.m * d.mass x)) ∧
        ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) ∧
          (∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) ψ c 1 *ᵥ v) ≤
            t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
          ∀ x, wNorm 4 d.mass (fun z => conjPassiveCol_T (realL d) ψ c 1 z x) ≤
            t₂ * Real.sqrt (d.m * d.mass x) := by
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 288 * Ab * (3 * (B₀ + 1)) * am / dExp + 1 + am := ⟨_, rfl⟩
  have hX : 0 ≤ 288 * Ab * (3 * (B₀ + 1)) * am / dExp :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) ham) hdE.le
  have hs0 : 0 < s := by linarith
  have hsam : am ≤ s := by linarith
  have hsP : Ab * (3 * (B₀ + 1)) * (am / s) ≤ dExp / 288 := by
    have h1 : 288 * Ab * (3 * (B₀ + 1)) * am ≤ dExp * s := by
      have h2 : dExp * s = 288 * Ab * (3 * (B₀ + 1)) * am + dExp * (1 + am) := by
        rw [hs]
        field_simp
        ring
      rw [h2]
      linarith [mul_nonneg hdE.le (show (0 : ℝ) ≤ 1 + am by linarith)]
    rw [mul_div_assoc', div_le_iff₀ hs0]
    nlinarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (1 / (8 * (am + 1))) ^ (1 / b) := ⟨_, rfl⟩
  have h8 : (0 : ℝ) < 1 / (8 * (am + 1)) := by positivity
  have hlam0 : 0 < lam := hlam ▸ Real.rpow_pos_of_pos h8 _
  have hlamb : am * lam ^ b ≤ 1 / 8 := by
    have h1 : lam ^ b = 1 / (8 * (am + 1)) := by
      rw [hlam, ← Real.rpow_mul h8.le, one_div_mul_cancel hb.ne', Real.rpow_one]
    rw [h1, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = am * (b * lam ^ (b - 1)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := rowExpStart_slope c₀ C₀ Ab B₀ Csp (2 * s) b 1 hc₀ hC₀ hAb hCsp
    (by linarith) hb hb1 one_pos
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (4 : ℝ),
    warmStart_large hAb (show 0 < dExp / 4 by positivity) (max K (4 * K * Real.log (max 1 Csp))),
    warmStart_large hAb (show 0 < dExp / 288 - dExp / 50000 by norm_num [dExp]) 3,
    warmStart_log C₀ (show (0 : ℝ) < 1 / 2 by norm_num),
    Filter.eventually_ge_atTop (1 / c₀ ^ 2), Filter.eventually_ge_atTop (1 / c₀ ^ 3)]
    with 𝔪 hMm h4 hlg h3 hsq hc2 hc3
  intro γ 𝔟 l _ E m hB hR h𝔟 d hd hdm hdβ hy hslope hJ F hF ψ
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, hl, -⟩ := hB
  have hY : 0 < m.im := hc₀.trans_le hR.1
  have hrow := hM 𝔪 γ 𝔟 hMm hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl m.im hR.1 hR.2.1 d hd hdm hdβ
    (fun x => ⟨by linarith [(hy x).1], by linarith [(hy x).2]⟩) hslope
  have hlg' := (hlg 𝔟 h𝔟0 h𝔪𝔟).2
  rw [max_le_iff] at hlg'
  have hs60 : dExp * Real.log 𝔟 ≤ 60 * Real.log 𝔪 := by
    have h1 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
      have h2 : Real.log 𝔟 ≤ Real.log (𝔪 ^ 2) := Real.log_le_log h𝔟0 (by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have h3 : dExp * Real.log 𝔟 ≤ 1 * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by norm_num [dExp]) (Real.log_pos h𝔟).le
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 𝔪 by linarith)]
  have hc2' : 1 ≤ c₀ ^ 2 * 𝔪 := by
    rwa [div_le_iff₀' (pow_pos hc₀ 2)] at hc2
  have hc3' : 1 ≤ c₀ ^ 3 * 𝔪 := by
    rwa [div_le_iff₀' (pow_pos hc₀ 3)] at hc3
  have htor := warmStart_torus (l := l) hc₀ (by linarith) hγ hγ𝔪 hlow hR.1 hc2' hc3' hs60
  have hh : 1 / Real.sqrt d.h ≤ l := by
    rw [RespData.h, hdβ, hdm]
    exact htor.1
  have hm : Real.sqrt 𝔪 ≤ d.m := by
    have h1 : m.im ≤ Real.sqrt 𝔪 := by
      rw [Real.sqrt_eq_rpow]
      exact hR.2.1.trans hsq
    rw [hdm, le_div_iff₀ hY]
    refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (by linarith)
  have hl4 : 4 ≤ (l : ℝ) := h4.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htor.2.2)
  have hD : 0 < capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨fun r w hr hw => ?_, fun c hc => ?_⟩
  · exact warmStart_hilbert hd h𝔟 hCsp hslope hb hb1 hlam0 hlamb (hK ▸ hlg'.1)
      (hK ▸ hlg'.2) hF hr hw
  · have hrow2 : ∀ x, ∑ z, Real.exp (2 * s * rDist d
        (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) x z ^ b) * d.P x z ≤ 2 := fun x => by
      have h1 := hrow x
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at h1
      rw [(field_markov d hd).2.1 x] at h1
      linarith
    exact warmStart_columns hd hb hb1 hD hF hrow2 (fun x => (hy x).1) h𝔟 hl h4 hl4 h𝔪𝔟 h𝔟2 hm hh
      hJ hsam hs0 hAb hB₀ hsP (h3 𝔟 h𝔟0 h𝔪𝔟).2 hc

/-! ### The row tests, the spatial bound and the displacement tests -/

/-- At the state before the first join, over every frame:
the first spatial bound of §18.2 [inw:12.2] at the rate `a_end`. -/
theorem warmStart_spatial : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C)) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hOK t2 ht2 Ab hAb B₀ DS aρ CF Cc _ t6 h6
  obtain ⟨haS, haE, hb0, hb1, -⟩ := h6
  have haE0 : 0 < t6.aEnd := haS.trans haE
  refine warmStart_core hc₀ hOK hAb ht2 (C₁ := max 2 (Csp * Real.exp (2 * t6.aEnd)))
    (lt_max_of_lt_left two_pos) fun C hC => ?_
  obtain ⟨M, hM⟩ := rowExpStart_slope c₀ C₀ Ab B₀ Csp t6.aEnd t6.bS 1 hc₀ hC₀ hAb hCsp haE0.le
    hb0 hb1.le one_pos
  have hdE : 0 < dExp / 4 := by norm_num [dExp]
  filter_upwards [Filter.eventually_ge_atTop M, warmStart_large hAb hdE (t6.aEnd * t6.bS)]
    with 𝔪 h1 h2
  intro γ 𝔟 l _ E m hB hR _ h𝔟 d _ hRS hdm hdβ hy hslope Δ t8 A B j30 j31 Fam _ ht8 _ _ hLip _ _
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, hl, -⟩ := hB
  have hrow := hM 𝔪 γ 𝔟 h1 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl m.im hR.1 hR.2.1 d hRS hdm hdβ
    (fun x => ⟨by linarith [(hy x).1], by linarith [(hy x).2]⟩) hslope
  simp only [Ctx.s₀, ht8]
  refine ⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩
  · have h3 := hrow x
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at h3
    rw [(field_markov d hRS).2.1 x] at h3
    linarith [le_max_left 2 (Csp * Real.exp (2 * t6.aEnd))]
  · have hσ1 : |σ * t6.aEnd| = t6.aEnd := by
      rcases hσ with h | h <;> simp [h, abs_of_pos haE0]
    have h3 := warmStart_power (s₀ := dExp * Real.log 𝔟) (c := σ * t6.aEnd) (F := F) h𝔟 hCsp
      hslope hb0 hb1.le (hLip F hF) (by rw [hσ1]; exact (h2 𝔟 h𝔟0 h𝔪𝔟).2) hw
    rw [hσ1] at h3
    have e : expWeight d t6.aEnd t6.bS (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) (-σ) F =
        diagonal (fun x => ((Real.exp (-(σ * t6.aEnd * (F x * Real.sqrt d.h /
          capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) ^ t6.bS)) : ℝ) : ℂ)) := by
      unfold expWeight
      congr 1
      funext x
      congr 2
      ring
    rw [e]
    exact lateSteps_opNormLe_mono h3 (by positivity) ((le_max_right _ _).trans hC)

/-- At the state before the first join, over every frame:
the row tests (18.1) [eq:W19], for every `τ, b, δ, ζ₋`. -/
theorem warmStart_row : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ c _ d s =>
      RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm s s) t6.bS t6.τ
        c.j30 s 1)) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hOK t2 ht2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6
  obtain ⟨-, -, hb0, hb1, -, hτ0, hδ, hζ0, hζ1, -⟩ := h6
  have ha : 0 ≤ t6.δR * t6.ζm := (mul_pos hδ hζ0).le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = max (t6.τ * (t6.δR * t6.ζm) ^ t6.bS)
      ((t6.δR * t6.ζm) ^ t6.bS) + 1 := ⟨_, rfl⟩
  have hr0 : 0 ≤ (t6.δR * t6.ζm) ^ t6.bS := Real.rpow_nonneg ha _
  have hq0 : 0 < q := by
    have := le_max_right (t6.τ * (t6.δR * t6.ζm) ^ t6.bS) ((t6.δR * t6.ζm) ^ t6.bS)
    linarith
  obtain ⟨Cr, hCr1, hfree⟩ := rowExpStart_freeRows (τ := t6.τ) (q := q) ha hb0 hb1.le hτ0.le hq0
    (by
      have := le_max_left (t6.τ * (t6.δR * t6.ζm) ^ t6.bS) ((t6.δR * t6.ζm) ^ t6.bS)
      linarith)
    (by
      have := le_max_right (t6.τ * (t6.δR * t6.ζm) ^ t6.bS) ((t6.δR * t6.ζm) ^ t6.bS)
      linarith)
  have hCr0 : 0 < Cr := by linarith
  refine warmStart_core hc₀ hOK hAb ht2 (C₁ := 1) one_pos fun C _ => ?_
  obtain ⟨M, hM⟩ := rowExpStart_slope c₀ C₀ Ab B₀ Csp (2 * q) t6.bS (1 / Cr) hc₀ hC₀ hAb hCsp
    (by linarith) hb0 hb1.le (by positivity)
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (4 : ℝ)] with 𝔪 h1 h4
  intro γ 𝔟 l _ E m hB hR _ h𝔟 d _ hRS hdm hdβ hy hslope Δ t8 A B j30 j31 Fam _ _ _ hj30 _ _ _
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, hl, -⟩ := hB
  have hrow := hM 𝔪 γ 𝔟 h1 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl m.im hR.1 hR.2.1 d hRS hdm hdβ
    (fun x => ⟨by linarith [(hy x).1], by linarith [(hy x).2]⟩) hslope
  have hD : 0 < capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hf := fun x => hfree l d _ _ hRS hD x (hrow x)
  have hCr : Cr * (1 / Cr) = 1 := by field_simp
  have h1Cr : 1 / Cr ≤ 1 := by rw [div_le_one hCr0]; exact hCr1
  simp only [Ctx.s₀, rowExpStart_ramp_self hζ1]
  refine ⟨?_, fun x => (hf x).2.trans_eq hCr, fun hj => ?_⟩
  · have hβ0 : 0 < d.β := hRS.1
    have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
    have hsymm : ∀ x z, d.C x z = d.C z x := fun x z => by
      have h2 := conjPassiveCol_Cw_symm (conjPassiveCol_lap d hRS).1 1
      rw [← (conjPassiveCol_passive d hRS).2] at h2
      exact congrFun (congrFun h2 z) x
    have hmc : ∀ x, d.m * d.mass x ≤ d.β * (25 / 16) := fun x => by
      have h2 : d.m * d.mass x = d.β * d.y x ^ 2 := by
        rw [RespData.mass, RespData.h]
        field_simp [hRS.2.1.ne']
      have h3 : d.y x ^ 2 ≤ 25 / 16 := by nlinarith [(hy x).1, (hy x).2]
      rw [h2]
      exact mul_le_mul_of_nonneg_left h3 hβ0.le
    have hx : ∀ x, ∑ z, rowH t6.δR t6.ζm t6.bS (rDist d
        (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) x z) ^ 2 * ‖d.C x z‖ ^ 2 ≤
        d.β * (25 / 8) := fun x => by
      have h2 : ∀ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z := fun z => by
        rw [hsymm x z]
        exact (conjPassiveCol_im_diag d hRS x).2.2 z
      simp only [h2]
      have h3 : ∑ z, rowH t6.δR t6.ζm t6.bS (rDist d
          (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) x z) ^ 2 *
            (d.m * d.mass x * d.P x z) = d.m * d.mass x * ∑ z, rowH t6.δR t6.ζm t6.bS (rDist d
          (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) x z) ^ 2 * d.P x z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [h3]
      have h4' : ∑ z, rowH t6.δR t6.ζm t6.bS (rDist d
          (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) x z) ^ 2 * d.P x z ≤ 2 :=
        (hf x).1.trans (by linarith)
      refine (mul_le_mul (hmc x) h4' (Finset.sum_nonneg fun z _ =>
        mul_nonneg (sq_nonneg _) ((field_markov d hRS).1 x z)) (by positivity)).trans_eq ?_
      ring
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hx x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [show Fintype.card (Site l) = l * l by
        rw [Fintype.card_prod, ZMod.card]]
      push_cast
      ring
    rw [hcard] at hsum
    have h𝔪DS : 𝔪 ≤ 𝔪 ^ (DS + 4) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 𝔪 by linarith)
        (show (1 : ℝ) ≤ DS + 4 by linarith [h5.2.1])
      rwa [Real.rpow_one] at h2
    refine le_trans ?_ (h4.trans h𝔪DS)
    rw [div_le_iff₀ (by positivity)]
    refine hsum.trans ?_
    have h6 : 0 ≤ (l : ℝ) ^ 2 * d.β := by positivity
    nlinarith
  · have h2 : dExp * Real.log 𝔟 < 30 * Real.log 𝔪 := by
      have h3 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
        have h4' : Real.log 𝔟 ≤ Real.log (𝔪 ^ 2) := Real.log_le_log h𝔟0 (by nlinarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at h4'
      have h5' : dExp * Real.log 𝔟 ≤ 1 * Real.log 𝔟 :=
        mul_le_mul_of_nonneg_right (by norm_num [dExp]) (Real.log_pos h𝔟).le
      linarith [Real.log_pos (show (1 : ℝ) < 𝔪 by linarith)]
    exact absurd (hj30.trans hj) (not_le.2 h2)

/-- At the state before the first join, over every frame:
the displacement tests of §18.2 [inw:12.2], for every `n₀ ≥ 1`, `K₀ > 0`. -/
theorem warmStart_displ : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    ∀ (n₀ : ℕ) (K₀ : ℝ), 1 ≤ n₀ → 0 < K₀ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ c _ d s =>
      DisplLine d (capLen c.𝔟 c.s₀ s) K₀ n₀ 1)) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hOK t2 ht2 Ab hAb B₀ DS aρ CF Cc _ t6 _ n₀ K₀ _
    hK₀
  refine warmStart_core hc₀ hOK hAb ht2 (C₁ := 1) one_pos fun C _ => ?_
  obtain ⟨M, hM⟩ := displacementStart_start c₀ C₀ Ab B₀ Csp K₀ n₀ hc₀ hC₀ hAb hCsp hK₀
  filter_upwards [Filter.eventually_ge_atTop M] with 𝔪 h1
  intro γ 𝔟 l _ E m hB hR _ _ d _ hRS hdm hdβ hy hslope Δ t8 A B j30 j31 Fam _ _ _ _ _ _ _
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, hl, -⟩ := hB
  have hd := hM 𝔪 γ 𝔟 h1 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl m.im hR.1 hR.2.1 d hRS hdm hdβ
    (fun x => ⟨by linarith [(hy x).1], by linarith [(hy x).2]⟩) hslope
  intro j hj hjn x
  refine (hd j hj hjn x).trans ?_
  have h2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj)
  rw [one_mul]
  exact le_mul_of_one_le_left hK₀.le h2

/-! ### The conjugations -/

/-- At the state before the first join, over every frame:
the active conjugation of §18.2 [inw:12.2], for `L₁ ≥ 2`. -/
theorem warmStart_active : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK → 2 ≤ t6.L₁ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm s s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
        t6.L₁)) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hOK t2 ht2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6 hL₁
  obtain ⟨-, -, hb0, hb1, -, -, -, hζ0, hζ1, haac, -⟩ := h6
  refine warmStart_core hc₀ hOK hAb ht2 (C₁ := 2) two_pos fun C hC => ?_
  filter_upwards [warmStart_lines c₀ C₀ Ab B₀ Csp t6.bS t6.aac hc₀ hC₀ hAb (by linarith [h5.1])
    hCsp hb0 hb1.le haac.le] with 𝔪 h
  intro γ 𝔟 l _ E m hB hR _ h𝔟 d _ hRS hdm hdβ hy hslope Δ t8 A B j30 j31 Fam _ ht8 _ _ hLip _
    hord
  have hJ : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) :=
    hord.2.2.2.2.2.1.trans hord.2.2.2.2.2.2.1
  have hlines := h γ 𝔟 l E m hB hR h𝔟 d hRS hdm hdβ hy hslope hJ
  intro a' ha' haa F hF σ hσ T
  obtain ⟨h1, h2⟩ := hlines F (hLip F hF)
  have hζb : (t6.ζm) ^ t6.bS ≤ 1 := Real.rpow_le_one hζ0.le hζ1 hb0.le
  have hζ0b : 0 ≤ (t6.ζm) ^ t6.bS := Real.rpow_nonneg hζ0.le _
  have hc : |σ * (a' * t6.ζm ^ t6.bS)| ≤ t6.aac := by
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg (mul_nonneg ha' hζ0b)]
    exact (mul_le_of_le_one_right ha' hζb).trans haa
  have hT : T = conjPassiveCol_T (realL d) (conjPassiveCol_phi d t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) F) (σ * (a' * t6.ζm ^ t6.bS)) 1 := by
    rw [← warmStart_active_eq hRS]
    simp only [T, Ctx.s₀, rowExpStart_ramp_self hζ1]
    exact conjActiveCol_conjW d d _ _ _ _ _ _
  rw [hT, ht8]
  obtain ⟨h3, t₁, t₂, ht, h4, h5'⟩ := h2 _ hc
  refine ⟨?_, fun x => ?_, t₁, t₂, ht, h4, h5'⟩
  · have h6 := h1 _ 1 hc le_rfl
    rw [one_smul] at h6
    exact conjPassiveCol_opLe_mono h6 zero_le_two hL₁
  · have h6 := Real.sqrt_le_sqrt (h3 x)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

/-- At the state before the first join, over every frame:
the passive conjugation (18.2) [eq:W22], for `L₂ > 32`. -/
theorem warmStart_passive : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK → 32 < t6.L₂ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      PassConjLine d Fam c.𝔪 c.𝔟 t6.ap (zetaRamp t6.ζm s s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
        t6.L₂)) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hOK t2 ht2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6 hL₂
  obtain ⟨-, -, hb0, hb1, -, -, -, hζ0, hζ1, -, hap, -⟩ := h6
  refine warmStart_core hc₀ hOK hAb ht2 (C₁ := 1) one_pos fun C hC => ?_
  obtain ⟨𝔟₀, -, hpass⟩ := conjPassiveCol_pass4 t6.L₂ (max 1 t2.CP) (by linarith) (le_max_left _ _)
  have hdE : 0 < dExp := by norm_num [dExp]
  filter_upwards [warmStart_lines c₀ C₀ Ab B₀ Csp t6.bS (10 * t6.ap) hc₀ hC₀ hAb
    (by linarith [h5.1]) hCsp hb0 hb1.le (by positivity), warmStart_large hAb hdE (𝔟₀ ^ dExp)]
    with 𝔪 h h0
  intro γ 𝔟 l _ E m hB hR _ h𝔟 d _ hRS hdm hdβ hy hslope Δ t8 A B j30 j31 Fam _ ht8 _ _ hLip _
    hord
  have hJ : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) :=
    hord.2.2.2.2.2.1.trans hord.2.2.2.2.2.2.1
  have hlines := h γ 𝔟 l E m hB hR h𝔟 d hRS hdm hdβ hy hslope hJ
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟₀ : 𝔟₀ ≤ 𝔟 := by
    by_contra hcon
    have h1 := (h0 𝔟 h𝔟0 hB.2.2.2.2.1).2
    exact absurd h1 (not_le.2 (Real.rpow_lt_rpow h𝔟0.le (not_le.1 hcon) hdE))
  have hdiag : PassiveDiagLine d (max 1 t2.CP) := fun w hw x =>
    (hord.2.2.2.2.2.2.2.2.2.1 w hw x).trans (le_max_right _ _)
  intro w hw a' ha' haa F hF σ hσ T
  obtain ⟨h1, h2⟩ := hlines F (hLip F hF)
  have hζb : (t6.ζm) ^ t6.bS ≤ 1 := Real.rpow_le_one hζ0.le hζ1 hb0.le
  have hζ0b : 0 ≤ (t6.ζm) ^ t6.bS := Real.rpow_nonneg hζ0.le _
  have hrate : passRate 𝔪 t6.ap w ≤ t6.ap := by
    unfold passRate
    split_ifs
    · exact le_rfl
    · linarith
  have hc : |σ * (a' * t6.ζm ^ t6.bS)| ≤ t6.ap := by
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg (mul_nonneg ha' hζ0b)]
    exact (mul_le_of_le_one_right ha' hζb).trans (haa.trans hrate)
  have hT : T = conjPassiveCol_T (realL d) (conjPassiveCol_phi d t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) F) (σ * (a' * t6.ζm ^ t6.bS)) w := by
    simp only [T, Ctx.s₀, rowExpStart_ramp_self hζ1]
    exact conjPassiveCol_T_eq d hRS _ _ _ _ _ _ _
  have hsg : ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 →
      |σ' * (σ * (a' * t6.ζm ^ t6.bS))| ≤ 10 * t6.ap ∧
      |σ' * (10 * (σ * (a' * t6.ζm ^ t6.bS)))| ≤ 10 * t6.ap := fun σ' hσ' => by
    have h3 : |σ'| = 1 := by rcases hσ' with h | h <;> simp [h]
    rw [abs_mul, abs_mul σ', h3, one_mul, one_mul, abs_mul 10,
      abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have h4 := hpass 𝔟 h𝔟₀ l d hRS (conjPassiveCol_phi d t6.bS
    (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) F) (σ * (a' * t6.ζm ^ t6.bS)) w hw hdiag
    (fun σ' hσ' => ⟨conjPassiveCol_opLe_mono (h1 _ w (hsg σ' hσ').1 hw) zero_le_two (by linarith),
      fun x => ⟨(h2 _ (hsg σ' hσ').1).1 x, (h2 _ (hsg σ' hσ').2).1 x⟩⟩)
    (h2 _ (le_trans hc (by linarith))).2
    (fun hlt => ⟨w, hw, by
      have := Real.rpow_nonneg h𝔟0.le (1e-16 : ℝ)
      linarith, le_rfl, fun σ' hσ' => conjPassiveCol_opLe_mono (h1 _ w (hsg σ' hσ').2 hw)
        zero_le_two (by linarith)⟩)
  rw [hT, ht8]
  have h6 := h1 _ w (le_trans hc (by linarith)) hw
  have hC0 : 0 ≤ C := by linarith
  have hm4 : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) :=
    mul_nonneg (Real.rpow_nonneg hRS.2.1.le _) (Real.rpow_nonneg h𝔟0.le _)
  have hle : d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) ≤
      C * d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left hm4 hC
  refine ⟨?_, fun v => (h4.1 v).trans ?_, fun x => (h4.2 x).trans ?_⟩
  · rw [Complex.coe_smul]
    exact conjPassiveCol_opLe_mono h6 zero_le_two (by linarith)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)

/-! ### The join hypotheses and the local Poincaré inequality -/

open Anderson2D.Fourier in
/-- A free root with `γ ≤ 1` and `γ|Re m| ≤ 1` has `|E| ≤ 6`. -/
private theorem warmStart_energy {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (h : FreeRoot L E γ m)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hre : γ * |m.re| ≤ 1) : |E| ≤ 6 := by
  obtain ⟨hη, hm⟩ := h
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (E : ℂ) + γ * m := ⟨_, rfl⟩
  have hzim : z.im = γ * m.im := by simp [hz]
  have hzre : z.re = E + γ * m.re := by simp [hz]
  rw [← hz] at hη hm
  have hmpos : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hsum : freeGreenAvg L z =
      ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ k : Site L, ((dispersion L k : ℂ) - z)⁻¹ := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc, freeGreenAvg, gridAvg]
    simp only [dispersion]
  have him : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im =
      z.im * Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := fun k => by
    rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub,
      neg_neg, div_eq_mul_inv]
  have h1 : γ * (((L : ℝ) ^ 2)⁻¹ *
      ∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1 := by
    have h2 := congrArg Complex.im hm
    rw [hsum, Complex.im_ofReal_mul, Complex.im_sum, Finset.sum_congr rfl fun k _ => him k,
      ← Finset.mul_sum, mul_left_comm, hzim] at h2
    refine mul_left_cancel₀ hmpos.ne' ?_
    linear_combination (-1 : ℝ) * h2
  have h5 : |z.re| ≤ 5 := by
    by_contra hcon
    have h5 := not_le.1 hcon
    have hk : ∀ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) ≤ 1 := fun k => by
      have hd : |dispersion L k| ≤ 4 := by
        unfold dispersion symbol
        dsimp only
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        linarith [Real.abs_cos_le_one (freq L k.1), Real.abs_cos_le_one (freq L k.2)]
      have h6 : 1 ≤ ‖(dispersion L k : ℂ) - z‖ := by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
        have h7 := abs_sub_abs_le_abs_sub z.re (dispersion L k)
        linarith
      rw [map_inv₀, Complex.normSq_eq_norm_sq]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h6)
    have h8 : ((L : ℝ) ^ 2)⁻¹ *
        ∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) ≤ 1 := by
      have h9 := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk k
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        show Fintype.card (Site L) = L * L by rw [Fintype.card_prod, ZMod.card]] at h9
      have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
        positivity
      rw [inv_mul_le_iff₀ hL, mul_one, sq]
      exact_mod_cast h9
    have h10 : γ = 1 := by
      have h11 := mul_le_mul_of_nonneg_left h8 hγ.le
      rw [h1, mul_one] at h11
      exact le_antisymm hγ1 h11
    have h12 : ∀ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) < 1 := fun k => by
      have hd : |dispersion L k| ≤ 4 := by
        unfold dispersion symbol
        dsimp only
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        linarith [Real.abs_cos_le_one (freq L k.1), Real.abs_cos_le_one (freq L k.2)]
      have h6 : 1 < ‖(dispersion L k : ℂ) - z‖ := by
        refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
        rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
        have h7 := abs_sub_abs_le_abs_sub z.re (dispersion L k)
        linarith
      rw [map_inv₀, Complex.normSq_eq_norm_sq]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h6 two_ne_zero)
    have h13 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      fun k _ => h12 k
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      show Fintype.card (Site L) = L * L by rw [Fintype.card_prod, ZMod.card]] at h13
    have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    rw [h10, one_mul, inv_mul_eq_div, div_eq_one_iff_eq hL.ne'] at h1
    rw [h1, sq] at h13
    exact absurd h13 (by push_cast; exact lt_irrefl _)
  have h14 := abs_sub_abs_le_abs_add E (γ * m.re)
  rw [← hzre, abs_mul, abs_of_pos hγ] at h14
  linarith

/-- The inverse of `G` at a state with a small potential: `‖G⁻¹‖ ≤ 12Y`. -/
private theorem warmStart_Ginv {l : ℕ} [NeZero l] {E u γ Y s : ℝ} {Z : Site l → ℝ}
    {ν : Site l → ℂ} (hY : 0 < Y) (hdet : IsUnit (fieldPencil (respHam Z) E (remVar γ s) ν).det)
    (hw : ∀ x, ‖((Z x : ℝ) : ℂ) - (E : ℂ) - (remVar γ s : ℂ) * ν x‖ ≤ 8) :
    IsUnit (clData E u γ Y (Z, s) ν).G.det ∧ OpNormLe (clData E u γ Y (Z, s) ν).G⁻¹ (12 * Y) := by
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil (respHam Z) E (remVar γ s) ν := ⟨_, rfl⟩
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hG : (clData E u γ Y (Z, s) ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := by
    rw [hP]
    simp only [clData]
  rw [← hP] at hdet
  have h1 : (clData E u γ Y (Z, s) ν).G * ((Y : ℂ) • P) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hdet,
      Complex.ofReal_inv, inv_mul_cancel₀ hYc, one_smul]
  refine ⟨Matrix.isUnit_det_of_right_inverse h1, ?_⟩
  rw [inv_eq_right_inv h1]
  have e : P = hopping l + diagonal (fun a => ((Z a : ℝ) : ℂ) - (E : ℂ) -
      (remVar γ s : ℂ) * ν a) := by
    rw [hP, fieldPencil, respHam]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
        one_apply_eq, smul_eq_mul]
      ring
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hab,
        one_apply_ne hab, smul_eq_mul]
      ring
  have hd : OpNormLe (diagonal (fun a => ((Z a : ℝ) : ℂ) - (E : ℂ) -
      (remVar γ s : ℂ) * ν a)) 8 := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw a) 2) (sq_nonneg _)
  open scoped Matrix.Norms.L2Operator in
  rw [lateSmoothSteps_opNormLe_iff (by positivity), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hY.le, e, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) hY.le
  have a1 := (lateSmoothSteps_opNormLe_iff (by norm_num)).1 (BorelJoinStep_hopping (l := l))
  have a2 := (lateSmoothSteps_opNormLe_iff (by norm_num)).1 hd
  linarith

/-- `R/2 ≼ L` for a positive semidefinite `L` with `(1 − t)R ≼ L`, `0 ≤ t ≤ 1/2`. -/
private theorem warmStart_half {l : ℕ} [NeZero l] {R L : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (ht : t ≤ 1 / 2) (h1 : LoewnerLe ((1 - t) • R) L) (h0 : LoewnerLe 0 L) :
    LoewnerLe ((1 / 2 : ℝ) • R) L := fun f => by
  have a1 := h1 f
  have a0 := h0 f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at a1 ⊢
  rw [zero_mulVec, dotProduct_zero] at a0
  rcases le_total 0 (f ⬝ᵥ (R *ᵥ f)) with h | h
  · exact (mul_le_mul_of_nonneg_right (by linarith) h).trans a1
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans a0

/-- A mixed bound with a larger constant. -/
private theorem warmStart_mix {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : MixLe c M s) (hst : s ≤ t) : MixLe c M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- At the state before the first join, over every frame: the hypotheses `JumpHyp` of the join
estimate of §18.2 [inw:12.2] at the rate `a_end`, from the first spatial bound at that rate; the
bound of `G⁻¹` uses the bound of the potential in `startPot`. -/
theorem warmStart_jump : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ l _ t8 c Fam d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C →
      JumpHyp d (warmRef l c) ((warmRef l c).β / (warmRef l c).m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C
        t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s))) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ _ hOK t2 ht2 Ab hAb B₀ DS aρ CF Cc _ t6 _
  have hBs : 0 < t2.Bs := ht2.2.2.1
  have hCP : 0 < t2.CP := ht2.2.2.2.1.trans_le ht2.2.2.2.2
  have hi : 0 < 1 / c₀ := by positivity
  have hi' : 0 < 2 * C₀ / c₀ := by positivity
  refine warmStart_core hc₀ hOK hAb ht2
    (C₁ := 2 * C₀ / c₀ + 3 * C₀ + 1 / c₀ + t2.Bs + t2.CP + 2) (by positivity) fun C hC => ?_
  have hAb0 : 0 < Ab := by linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), Filter.eventually_ge_atTop (1 / c₀ ^ 2),
    Filter.eventually_ge_atTop (1 / c₀ ^ 3), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    warmStart_large hAb (show 0 < dExp / 10000 by positivity) 2,
    warmStart_log (12 * C₀) (div_pos hdE hAb0), warmStart_log (3 * C₀) one_pos]
    with 𝔪 h4 hc2 hc3 hΛ hbig hlog1 hlog2
  intro γ 𝔟 l _ E m hB hR _ h𝔟 d hex hRS hdm hdβ hy _ Δ t8 A B j30 j31 Fam hΔ ht8 hcap _ _ hdist
    hord hSp
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, -, hfree⟩ := hB
  obtain ⟨Z, ν, hdν, hroot, hZ⟩ := hex
  obtain ⟨o1, o2, -, o4, -, o6, -, -, o9, o10, o11, -⟩ := hord
  have hY : 0 < m.im := hc₀.trans_le hR.1
  have hcap' := hcap.2.1 (dExp * Real.log 𝔟) le_rfl
  have hC2 : 2 ≤ C := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => ((field_markov d hRS).2.2.2.2.1 x).le
  rw [Real.rpow_one] at hlog2
  have hmn : ‖m‖ ≤ C₀ * (2 + Real.log 𝔪) + m.im := by
    have h1 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h1
    linarith [hR.2.2]
  have hdνx : ∀ x, d.ν x = ν x / (m.im : ℂ) := fun x => by
    rw [hdν]
    simp only [clData]
  have hs0 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg hdE.le (Real.log_pos h𝔟).le
  have hrem : 0 < remVar γ (dExp * Real.log 𝔟) ∧ remVar γ (dExp * Real.log 𝔟) ≤ γ := by
    unfold remVar
    exact ⟨by positivity, mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))⟩
  have hγ1 : γ ≤ 1 := by nlinarith
  have hY3 : m.im ≤ C₀ * (2 + Real.log 𝔪) := hR.2.1
  have hC₀L : 0 ≤ C₀ * (2 + Real.log 𝔪) := mul_nonneg hC₀.le (by linarith)
  have hs60 : dExp * Real.log 𝔟 ≤ 60 * Real.log 𝔪 := by
    have h1 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
      have h2 : Real.log 𝔟 ≤ Real.log (𝔪 ^ 2) := Real.log_le_log h𝔟0 (by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have h3 : dExp * Real.log 𝔟 ≤ 1 * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by norm_num [dExp]) (Real.log_pos h𝔟).le
    linarith
  have hc2' : 1 ≤ c₀ ^ 2 * 𝔪 := by rwa [div_le_iff₀' (pow_pos hc₀ 2)] at hc2
  have hc3' : 1 ≤ c₀ ^ 3 * 𝔪 := by rwa [div_le_iff₀' (pow_pos hc₀ 3)] at hc3
  have htor := warmStart_torus (l := l) hc₀ (by linarith) hγ hγ𝔪 hlow hR.1 hc2' hc3' hs60
  -- the inverse of the resolvent
  have hG : IsUnit d.G.det ∧ OpNormLe d.G⁻¹ (12 * m.im) := by
    have hν : ∀ x, ‖ν x‖ ≤ 𝔪 := fun x => by
      have h1 := (o1 x).trans hΔ
      rw [hdνx, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le,
        div_le_iff₀ hY] at h1
      have h2 := norm_le_norm_add_norm_sub' (ν x) m
      linarith
    have hre : γ * |m.re| ≤ 1 := by
      have h1 : |m.re| ≤ 𝔪 := by
        refine hR.2.2.trans (le_trans ?_ hlog2)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left h1 hγ.le).trans hγ𝔪
    have hE := warmStart_energy hfree hγ hγ1 hre
    have h := warmStart_Ginv (l := l) (E := E) (u := 𝔪) (γ := γ) (s := dExp * Real.log 𝔟) hY
      hroot.1 (fun x => by
        have h1 : ‖((Z x : ℝ) : ℂ) - (E : ℂ)‖ ≤ 7 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have := abs_sub (Z x) E
          linarith [hZ x]
        have h2 : ‖(remVar γ (dExp * Real.log 𝔟) : ℂ) * ν x‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrem.1.le]
          exact (mul_le_mul hrem.2 (hν x) (norm_nonneg _) hγ.le).trans hγ𝔪
        exact (norm_sub_le _ _).trans (by linarith))
    rw [← hdν] at h
    exact h
  have hbd : 12 * m.im ≤ 𝔟 ^ dExp := by
    have h1 : 𝔪 ^ (dExp / Ab) ≤ 𝔟 ^ dExp := by
      refine (Real.rpow_le_rpow (by linarith) h𝔪𝔟 (div_pos hdE hAb0).le).trans_eq ?_
      rw [← Real.rpow_mul h𝔟0.le, mul_div_cancel₀ _ hAb0.ne']
    have h2 : 12 * m.im ≤ 12 * C₀ * (2 + Real.log 𝔪) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hY3 (by norm_num)
    exact h2.trans (hlog1.trans h1)
  have hwn : ‖m / (m.im : ℂ)‖ ≤ 2 * C₀ / c₀ + C₀ / c₀ * Real.log 𝔪 * 2 + 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    have h1 : C₀ * (2 + Real.log 𝔪) ≤ C₀ / c₀ * (2 + Real.log 𝔪) * m.im := by
      have h2 : C₀ * (2 + Real.log 𝔪) = C₀ / c₀ * (2 + Real.log 𝔪) * c₀ := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left hR.1 (mul_nonneg (div_nonneg hC₀.le hc₀.le) (by linarith))
    have h3 : 0 ≤ C₀ / c₀ * Real.log 𝔪 * m.im :=
      mul_nonneg (mul_nonneg (div_nonneg hC₀.le hc₀.le) (by linarith)) hY.le
    have h4' : 2 * C₀ / c₀ = 2 * (C₀ / c₀) := by ring
    rw [h4']
    nlinarith
  have hθ : (t2.Bs + 2) * 𝔟 ^ (-(dExp / 20)) ≤ C := by
    have h1 : 𝔟 ^ (-(dExp / 20)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h𝔟.le (by linarith)
    exact (mul_le_of_le_one_right (by linarith) h1).trans (by linarith)
  have hB0 : 0 ≤ B (dExp * Real.log 𝔟) :=
    le_trans (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
      (pow_nonneg ((Real.rpow_nonneg h𝔟0.le _).trans hcap'.1) 4)) hcap'.2.1
  have hA4 : 0 ≤ A (dExp * Real.log 𝔟) ^ 4 :=
    pow_nonneg ((Real.rpow_nonneg h𝔟0.le _).trans hcap'.1) 4
  have hhalf : LoewnerLe ((1 / 2 : ℝ) • refL (warmRef l
      ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩).Lap
      ((warmRef l ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩).β /
        (warmRef l ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩).m) (dExp * Real.log 𝔟))
      d.Lap :=
    warmStart_half (hΔ.trans (by norm_num)) o2 (field_markov d hRS).2.2.2.2.2.1
  simp only [Ctx.s₀, ht8] at hSp ⊢
  refine ⟨fun x => ⟨?_, ?_, ?_⟩, ?_, hhalf, ?_, ?_, ?_, fun w hw x => ?_, fun w hw => ?_, ?_,
    hG.1, ?_, ?_, ?_, ?_, ?_, htor.2.2⟩
  · have h1 := norm_le_norm_add_norm_sub' (d.ν x) (m / (m.im : ℂ))
    have h2 := (o1 x).trans hΔ
    have h3 : (2 * C₀ / c₀ + 2) * (2 + Real.log 𝔪) ≤ C * (2 + Real.log 𝔪) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h5 : 2 * C₀ / c₀ = 2 * (C₀ / c₀) := by ring
    have h6 : 0 ≤ C₀ / c₀ := div_nonneg hC₀.le hc₀.le
    rw [h5] at h3 hwn
    have h7 : 0 ≤ C₀ / c₀ * Real.log 𝔪 := mul_nonneg h6 (by linarith)
    have h8 : (2 * (C₀ / c₀) + 2) * (2 + Real.log 𝔪) =
        4 * (C₀ / c₀) + 2 * (C₀ / c₀ * Real.log 𝔪) + 4 + 2 * Real.log 𝔪 := by ring
    linarith
  · exact (inv_anti₀ two_pos hC2).trans (by linarith [(hy x).1])
  · linarith [(hy x).2]
  · exact lateSteps_opNormLe_mono o4 (Real.rpow_nonneg h𝔟0.le _) (by
      rw [Real.rpow_neg h𝔟0.le, one_div]
      exact inv_anti₀ two_pos (hbig 𝔟 h𝔟0 h𝔪𝔟).2)
  · exact o6.trans (le_mul_of_one_le_left hB0 hC1)
  · exact hcap'.2.2.1.trans (mul_le_mul_of_nonneg_right hθ hA4)
  · exact warmStart_mix hmass o9 (le_mul_of_one_le_left (sq_nonneg _) hC1)
  · exact (o10 w hw x).trans (by linarith)
  · refine warmStart_mix hmass (o11 w hw) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le h𝔟.le
      (by norm_num [aExp, kwExp])) (Real.rpow_nonneg h𝔟0.le _) hC0.le
  · exact ⟨hSp.1, fun w hw F hF σ hσ => hSp.2 w hw F (hdist hF) σ hσ⟩
  · exact lateSteps_opNormLe_mono hG.2 (by positivity) hbd
  · rw [hdm, div_div_cancel₀ (by positivity : 𝔪 ≠ 0), inv_eq_one_div]
    refine le_trans ?_ hR.1
    rw [div_le_iff₀ hC0]
    have h1 : c₀ * (1 / c₀) = 1 := by field_simp
    have h2 : c₀ * (1 / c₀) ≤ c₀ * C := mul_le_mul_of_nonneg_left (by linarith) hc₀.le
    linarith
  · rw [hdm, div_div_cancel₀ (by positivity : 𝔪 ≠ 0)]
    have h1 : 3 * C₀ * Real.log 𝔪 ≤ C * Real.log 𝔪 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : C₀ * (2 + Real.log 𝔪) ≤ 3 * C₀ * Real.log 𝔪 := by
      have h3 : 0 ≤ C₀ * (Real.log 𝔪 - 1) := mul_nonneg hC₀.le (by linarith)
      linarith
    linarith
  · rw [RespData.h, hdβ, hdm]
    exact htor.1
  · rw [hdβ]
    exact htor.2.1

/-- At the state before the first join, over every frame: the local Poincaré inequality, with a
constant of the frame. -/
theorem warmStart_poinc : FrameGen (fun U => ∃ Cg₀ : ℝ, 0 < Cg₀ ∧ ∀ t2 : Tier2, t2.OK →
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ _ _ d _ => LocalPoinc d Cg₀)) := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ hcf _ _ _ hOK
  obtain ⟨Cg, hCg, hP⟩ := localPoinc_symbol cf hcf
  refine ⟨Cg, hCg, fun t2 ht2 Ab hAb B₀ DS aρ CF Cc _ t6 _ => ?_⟩
  refine warmStart_core hc₀ hOK hAb ht2 (C₁ := 1) one_pos fun C _ => ?_
  have hAb0 : 0 < Ab := by linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), warmStart_log C₀ (div_pos hdE hAb0),
    warmStart_log C₀ (show (0 : ℝ) < 1 / 3 by norm_num)] with 𝔪 h4 hlog1 hlog2
  intro γ 𝔟 l _ E m hB hR hS h𝔟 d _ hRS hdm hdβ _ _ Δ t8 A B j30 j31 Fam hΔ _ _ _ _ _ hord
  obtain ⟨hγ, hγ𝔪, h𝔟0, -, h𝔪𝔟, -, -, -, hfree⟩ := hB
  have hY : 0 < m.im := hc₀.trans_le hR.1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hs0 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg hdE.le (Real.log_pos h𝔟).le
  have hYs : m.im ≤ Real.exp (dExp * Real.log 𝔟) := by
    have h1 : 𝔪 ^ (dExp / Ab) ≤ 𝔟 ^ dExp := by
      refine (Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (div_pos hdE hAb0).le).trans_eq ?_
      rw [← Real.rpow_mul h𝔟0.le, mul_div_cancel₀ _ hAb0.ne']
    rw [mul_comm, ← Real.rpow_def_of_pos h𝔟0]
    exact hR.2.1.trans (hlog1.trans h1)
  have hdh : d.h = symScale 𝔪 γ m * Real.exp (-(dExp * Real.log 𝔟)) := by
    rw [RespData.h, hdβ, hdm, symScale, remVar]
    field_simp
  have hh1 : d.h ≤ 1 := by
    have h1 : m.im ^ 3 ≤ 𝔪 := by
      refine (pow_le_pow_left₀ hY.le (hR.2.1.trans hlog2) 3).trans_eq ?_
      rw [← Real.rpow_mul_natCast h𝔪0.le]
      norm_num
    have h2 : γ ≤ 1 := by nlinarith
    have h3 : symScale 𝔪 γ m ≤ 1 := by
      unfold symScale
      rw [div_le_one h𝔪0]
      exact (mul_le_of_le_one_right (pow_nonneg hY.le 3) h2).trans h1
    have h5 : 0 ≤ symScale 𝔪 γ m := by
      unfold symScale
      positivity
    rw [hdh]
    exact (mul_le_mul h3 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  refine hP l 𝔪 γ E Cf (dExp * Real.log 𝔟) m d h𝔪0 hγ hY hfree hS hs0 hYs hdh hh1 ?_
  exact warmStart_half (hΔ.trans (by norm_num)) hord.2.1 (field_markov d hRS).2.2.2.2.2.1

end AndersonEdge
