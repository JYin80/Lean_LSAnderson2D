module

public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.RowExpStart
public import Anderson2D.Stage.ConjActiveStart
public import Anderson2D.Stage.ConjPassiveStart
public import Anderson2D.Stage.ConjActiveCol
public import AndersonEdge.Stage.StartSlope
public import AndersonEdge.Warm.FreeFourth
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.Stage.PropAssemblyPath
public import Anderson2D.Return.RootCorrect

/-!
# The first join of the warm stage: rows and conjugations from the slope bound (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

/-! ### Diagonal conjugations, distances and weights -/

section

open scoped Matrix.Norms.L2Operator

/-- Two diagonal conjugations of one matrix whose exponents differ by at most `a` have norms that
differ by at most the factor `e^{2a}`. -/
private theorem stageStart_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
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
    rw [sub_eq_add_neg (φ x), sub_eq_add_neg (ψ z), Real.exp_add, Real.exp_add]
    have h1 : Real.exp (-ψ x) * Real.exp (ψ x) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-ψ z) * Real.exp (ψ z) = 1 := by rw [← Real.exp_add]; simp
    have h1' : ((Real.exp (-ψ x) : ℝ) : ℂ) * ((Real.exp (ψ x) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h1
    have h2' : ((Real.exp (-ψ z) : ℝ) : ℂ) * ((Real.exp (ψ z) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h2
    push_cast at h1' h2' ⊢
    linear_combination (-(Complex.exp (φ x) * M x z * Complex.exp (-φ z)) *
      (Complex.exp (-ψ z) * Complex.exp (ψ z))) * h1' -
      (Complex.exp (φ x) * M x z * Complex.exp (-φ z)) * h2'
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

section

variable {l : ℕ} [NeZero l]

/-- `(1 + u)^b` is 1-Lipschitz on `u ≥ 0` for `0 < b ≤ 1` and is within one of `u^b`. -/
private theorem stageStart_shift {b u v : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : |(1 + u) ^ b - (1 + v) ^ b| ≤ |u - v| ∧ |u ^ b - ((1 + u) ^ b - 1)| ≤ 1 := by
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |(1 + t) ^ b - (1 + s) ^ b| ≤ t - s := fun s t hs hst => by
    have h1 : 0 < 1 + s := by linarith
    have h2 : (1 + s) ^ b ≤ (1 + t) ^ b := Real.rpow_le_rpow h1.le (by linarith) hb.le
    have h3 : (1 + t) ^ b ≤ (1 + s) ^ b + (t - s) := by
      have h4 := rpow_one_add_le_one_add_mul_self (s := (t - s) / (1 + s))
        (by have : 0 ≤ (t - s) / (1 + s) := div_nonneg (by linarith) h1.le
            linarith) hb.le hb1
      have h5 : (1 + t) ^ b = (1 + s) ^ b * (1 + (t - s) / (1 + s)) ^ b := by
        rw [← Real.mul_rpow h1.le (by
          have : 0 ≤ (t - s) / (1 + s) := div_nonneg (by linarith) h1.le
          linarith)]
        congr 1
        field_simp
        ring
      have h6 : (1 + s) ^ b ≤ 1 + s := by
        have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + s by linarith) hb1
        rwa [Real.rpow_one] at this
      have h7 : 0 ≤ (t - s) / (1 + s) := div_nonneg (by linarith) h1.le
      have h8 : (1 + s) * ((t - s) / (1 + s)) = t - s := mul_div_cancel₀ _ h1.ne'
      have h9 : 0 ≤ (1 + s) ^ b := by positivity
      rw [h5]
      calc _ ≤ (1 + s) ^ b * (1 + b * ((t - s) / (1 + s))) := mul_le_mul_of_nonneg_left h4 h9
        _ ≤ (1 + s) ^ b * (1 + 1 * ((t - s) / (1 + s))) := by gcongr
        _ = (1 + s) ^ b + (1 + s) ^ b * ((t - s) / (1 + s)) := by ring
        _ ≤ (1 + s) ^ b + (1 + s) * ((t - s) / (1 + s)) := by gcongr
        _ = _ := by rw [h8]
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_total u v with h | h
    · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 h)]
      exact key u v hu h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact key v u hv h
  · have h1 : u ^ b ≤ (1 + u) ^ b := Real.rpow_le_rpow hu (by linarith) hb.le
    have h2 := Real.rpow_add_le_add_rpow zero_le_one hu hb.le hb1
    rw [Real.one_rpow] at h2
    rw [abs_le]
    constructor <;> linarith

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem stageStart_dist_comm (x z : Site l) : torusDist x z = torusDist z x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The torus distance to a site is 1-Lipschitz. -/
private theorem stageStart_dist_lip (x : Site l) : LipOne fun z => (torusDist x z : ℝ) := by
  have hcyc : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b]
    by_cases h : a - b = 0
    · simp [h]
    · have : NeZero (a - b) := ⟨h⟩
      rw [ZMod.val_neg_of_ne_zero]
  have htri : ∀ a b c : Site l, torusDist a c ≤ torusDist a b + torusDist b c := fun a b c => by
    have h : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
      rw [hcyc, hcyc, hcyc, show a - c = (a - b) + (b - c) by ring]
      exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
    exact max_le ((h _ b.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((h _ b.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  refine ⟨fun _ => Nat.cast_nonneg _, fun z z' => abs_le.2 ⟨?_, ?_⟩⟩
  · have h := htri x z z'
    have : (torusDist x z' : ℝ) ≤ torusDist x z + torusDist z z' := by exact_mod_cast h
    linarith
  · have h := htri x z' z
    rw [stageStart_dist_comm z' z] at h
    have : (torusDist x z : ℝ) ≤ torusDist x z' + torusDist z z' := by exact_mod_cast h
    linarith

/-- The length factor at the start `s₀` of the stages is `𝔟^d`. -/
private theorem stageStart_cap {𝔟 : ℝ} (h𝔟 : 1 ≤ 𝔟) (s₀ : ℝ) : capLen 𝔟 s₀ s₀ = 𝔟 ^ dExp := by
  unfold capLen
  rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one,
    max_eq_right (Real.one_le_rpow h𝔟 (by norm_num [dExp]))]

/-- The conjugation by a multiple `c(F√h/R)^b`, `|c| ≤ a ≤ 1`, of a stretched power, from the
slope bound R7: the regularized weight `c((1 + F√h/R)^b − 1)` has slope at most `√h/R` per bond and
differs from the weight by at most `a` (§18.2 [inw:12.2]). -/
private theorem stageStart_power {d : RespData l} {𝔟 s₀ Csp : ℝ} (h𝔟 : 1 < 𝔟) (hCsp : 0 < Csp)
    (hs : PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp) {b c a w : ℝ}
    {F : Site l → ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hF : LipOne F) (hca : |c| ≤ a) (ha : a ≤ 1)
    (hw : 1 ≤ w) :
    OpNormLe (diagonal (fun x => ((Real.exp
        (c * (F x * Real.sqrt d.h / capLen 𝔟 s₀ s₀) ^ b) : ℝ) : ℂ)) *
      ((w : ℂ) • passiveC d.C w) * diagonal (fun x => ((Real.exp
        (-(c * (F x * Real.sqrt d.h / capLen 𝔟 s₀ s₀) ^ b)) : ℝ) : ℂ)))
      (Csp * Real.exp (2 * a)) := by
  have hd : 0 < dExp := by norm_num [dExp]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = capLen 𝔟 s₀ s₀ := ⟨_, rfl⟩
  have hDe : D = 𝔟 ^ dExp := hD.trans (stageStart_cap h𝔟.le s₀)
  have hD0 : 0 < D := hDe ▸ Real.rpow_pos_of_pos (by linarith) _
  rw [← hD]
  have hsl : Real.sqrt d.h / D ≤ 𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h := by
    rw [div_eq_mul_inv, mul_comm, hDe, ← Real.rpow_neg (by linarith)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith))
      (Real.sqrt_nonneg _)
  have hu : ∀ x, 0 ≤ F x * Real.sqrt d.h / D := fun x =>
    div_nonneg (mul_nonneg (hF.1 x) (Real.sqrt_nonneg _)) hD0.le
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have h1 := hs w hw (fun x => c * ((1 + F x * Real.sqrt d.h / D) ^ b - 1)) fun x z => by
    have h2 := (stageStart_shift hb hb1 (hu x) (hu z)).1
    rw [show F x * Real.sqrt d.h / D - F z * Real.sqrt d.h / D = (F x - F z) * (Real.sqrt d.h / D)
      by ring, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hD0.le)] at h2
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
    have h3 : |F x - F z| * (Real.sqrt d.h / D) ≤
        torusDist x z * (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) :=
      mul_le_mul (hF.2 x z) hsl (div_nonneg (Real.sqrt_nonneg _) hD0.le) (Nat.cast_nonneg _)
    calc _ ≤ 1 * |(1 + F x * Real.sqrt d.h / D) ^ b - (1 + F z * Real.sqrt d.h / D) ^ b| :=
          mul_le_mul_of_nonneg_right (hca.trans ha) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul, mul_comm (𝔟 ^ _ * _)]; exact h2.trans h3
  refine stageStart_conj hCsp.le (fun x => ?_) h1
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_right hc0 (stageStart_shift hb hb1 (hu x) (hu x)).2).trans hca

/-- At width one the passive matrix is `C`. -/
private theorem stageStart_passive_one {d : RespData l} (hd : RootState d) :
    (((1 : ℝ) : ℂ) • passiveC d.C 1) = d.C := by
  obtain ⟨hβ, -, H, E, -, hν, hG⟩ := hd
  obtain ⟨-, h, -⟩ := conjPassiveCol_Cinv d hβ hν hG
  rw [passiveC, sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, Complex.ofReal_one,
    one_smul]
  exact inv_eq_left_inv (mul_eq_one_comm.1 h)

/-- The active conjugation at the state before the first join, from the slope bound R7: the weight
`σaζ^b(F/(ℓ_sR))^b` differs by at most `a` from a weight of slope at most `a√h/R` per bond, so the
conjugated `C` is bounded by `C_spe^{2a}` (§18.2 [inw:12.2]). -/
theorem conjActiveStart_slope {d : RespData l} (hd : RootState d) {𝔟 s₀ Csp : ℝ} (h𝔟 : 1 < 𝔟)
    (hCsp : 0 < Csp)
    (hs : PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp) {a ζ b σ : ℝ}
    {F : Site l → ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hb : 0 < b)
    (hb1 : b ≤ 1) (hF : LipOne F) (hσ : σ = 1 ∨ σ = -1) :
    OpNormLe (conjActiveCol_T d (conjActiveCol_phi d a ζ b (capLen 𝔟 s₀ s₀) σ F))
      (Csp * Real.exp (2 * a)) := by
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hc : |σ * (a * ζ ^ b)| ≤ a := by
    have h1 := Real.rpow_nonneg hζ.le b
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg (mul_nonneg ha h1)]
    exact mul_le_of_le_one_right ha (Real.rpow_le_one hζ.le hζ1 hb.le)
  have h := stageStart_power (s₀ := s₀) h𝔟 hCsp hs hb hb1 hF hc (by linarith) le_rfl
  rw [stageStart_passive_one hd] at h
  exact h

/-- The passive conjugation at the state before the first join, from the slope bound R7: at every
width `ω ≥ 1` and rate `|r| ≤ 1/2`, `‖ωe^{rφ}C_ωe^{−rφ}‖ ≤ C_spe^{2|r|}` for `φ = (F/(ℓ_sR))^b`
(§18.2 [inw:12.2]). -/
theorem conjPassiveStart_slope {d : RespData l} (hd : RootState d) {𝔟 s₀ Csp : ℝ} (h𝔟 : 1 < 𝔟)
    (hCsp : 0 < Csp)
    (hs : PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp) {b r w : ℝ}
    {F : Site l → ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hF : LipOne F) (hr : |r| ≤ 1 / 2) (hw : 1 ≤ w) :
    OpLe (w • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b (capLen 𝔟 s₀ s₀) F) r w)
      (Csp * Real.exp (2 * |r|)) := by
  have h := stageStart_power (s₀ := s₀) h𝔟 hCsp hs hb hb1 hF le_rfl (by linarith) hw (c := r)
  have hC : passiveC d.C w = Cw (realL d) w := by
    rw [passiveC, (conjPassiveCol_lap d hd).2, Cw, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  have e : w • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b (capLen 𝔟 s₀ s₀) F) r w =
      diagonal (fun x => ((Real.exp
        (r * (F x * Real.sqrt d.h / capLen 𝔟 s₀ s₀) ^ b) : ℝ) : ℂ)) *
      ((w : ℂ) • passiveC d.C w) * diagonal (fun x => ((Real.exp
        (-(r * (F x * Real.sqrt d.h / capLen 𝔟 s₀ s₀) ^ b)) : ℝ) : ℂ)) := by
    rw [hC, mul_smul_comm, smul_mul_assoc, conjPassiveCol_T, Wz, Wz]
    ext x z
    simp only [Matrix.smul_apply, mul_diagonal, diagonal_mul, conjPassiveCol_phi,
      Complex.real_smul, smul_eq_mul]
    push_cast
    rw [neg_mul]
  rw [e]
  exact h

/-- The rates of `JoinOK` depend on `A_b` and `a_end` only through their quotient. -/
theorem joinOK_scale {𝔟 Ab aEnd bS s₀ s θ : ℝ} (hθ : 0 < θ) (A : ℝ → ℝ) (dpre d : RespData l)
    (ℰ : Matrix (Site l) (Site l) ℝ) :
    JoinOK 𝔟 (Ab * θ) (aEnd * θ) bS A s₀ dpre d ℰ s ↔ JoinOK 𝔟 Ab aEnd bS A s₀ dpre d ℰ s := by
  have e : aEnd * θ * kwExp / (1600 * (Ab * θ)) = aEnd * kwExp / (1600 * Ab) := by
    rw [show aEnd * θ * kwExp = aEnd * kwExp * θ by ring, ← mul_assoc,
      mul_div_mul_right _ _ hθ.ne']
  rw [JoinOK, JoinOK, e]

/-! ### The rows before the first join -/

/-- For fixed `K, ε, L, κ` and `e > 0`: `L ≤ 𝔪^e` and `𝔪^K e^{−ε(𝔪^e − L)} ≤ κ` for `𝔪` large. -/
private theorem stageStart_large (K e ε L κ : ℝ) (he : 0 < e) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → 1 < 𝔪 ∧ L ≤ 𝔪 ^ e ∧
      𝔪 ^ K * Real.exp (-(ε * (𝔪 ^ e - L))) ≤ κ := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / e) ε hε).comp
    (tendsto_rpow_atTop he)).mul_const (Real.exp (ε * L))
  rw [zero_mul] at h1
  have h2 := (h1.eventually_le_const hκ).and (((tendsto_rpow_atTop he).eventually_ge_atTop L).and
    (eventually_gt_atTop (1 : ℝ)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  refine ⟨M, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hM 𝔪 h𝔪
  refine ⟨h5, h4, le_of_eq_of_le ?_ h3⟩
  rw [Function.comp_apply, ← Real.rpow_mul (by linarith), mul_div_cancel₀ _ he.ne', mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- The entries of `𝒫` from the slope bound R7 at width one, for the weight
`φ(z) = −q dist(x, z)`: `𝒫_xz ≤ 4C_sp²β^{−1}e^{−2q dist(x,z)}` where `y ≥ 1/2`. -/
private theorem stageStart_entry {d : RespData l} (hd : RootState d) {q Csp : ℝ} (hq : 0 ≤ q)
    (hs : PassiveSlopeLine d q Csp) {x : Site l} (hy : 1 / 2 ≤ d.y x) (z : Site l) :
    d.P x z ≤ 4 * Csp ^ 2 / d.β * Real.exp (-(2 * (q * torusDist x z))) := by
  have hself : torusDist x x = 0 := by simp [torusDist, cyclicDist]
  have h1 := hs 1 le_rfl (fun u => -(q * torusDist x u)) fun u v => by
    rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hq, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((stageStart_dist_lip x).2 u v) hq
  rw [stageStart_passive_one hd] at h1
  have h2 := h1 (Pi.single z 1)
  have h3 : ∑ a, ‖(Pi.single z 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun a _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
    simp
  rw [h3, mul_one] at h2
  have h4 := (Finset.single_le_sum (f := fun a => ‖((diagonal
      (fun u => ((Real.exp (-(q * torusDist x u)) : ℝ) : ℂ)) * d.C *
      diagonal (fun u => ((Real.exp (- -(q * torusDist x u)) : ℝ) : ℂ))) *ᵥ Pi.single z 1) a‖ ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ x)).trans h2
  simp only [mulVec_single_one, col_apply, mul_diagonal, diagonal_mul, hself, Nat.cast_zero,
    mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, neg_neg, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow] at h4
  rw [rowExpWeight_normSq hd, ← Real.exp_natCast_mul] at h4
  have h5 : d.m * d.mass x = d.β * d.y x ^ 2 := by
    rw [RespData.mass, RespData.h]
    have := hd.2.1.ne'
    field_simp
  have hP0 := (field_markov d hd).1 x z
  have h6 : d.β * (1 / 4) * d.P x z ≤ d.m * d.mass x * (d.mass z * d.D x z) := by
    rw [h5]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hd.1.le) hP0
    nlinarith
  have h7 : d.β * (1 / 4) * d.P x z ≤ Csp ^ 2 * Real.exp (-(2 * (q * torusDist x z))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans (le_of_eq_of_le ?_ h4)
    norm_num
  have hβ := hd.1
  calc d.P x z = 4 / d.β * (d.β * (1 / 4) * d.P x z) := by field_simp
    _ ≤ 4 / d.β * (Csp ^ 2 * Real.exp (-(2 * (q * torusDist x z)))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- The rows at the state before the first join, from the slope bound R7: for every fixed `Q`,
`0 < b ≤ 1` and `κ > 0`, `∑_z (exp(Q r_xz^b) − 1)𝒫_xz ≤ κ` for `𝔪` large (§18.2 [inw:12.2]). -/
theorem rowExpStart_slope (c₀ C₀ Ab B₀ Csp Q b κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hCsp : 0 < Csp) (hQ : 0 ≤ Q) (hb : 0 < b) (hb1 : b ≤ 1) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ Y : ℝ, c₀ ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
    let s₀ := dExp * Real.log 𝔟
    ∀ d : RespData l, RootState d → d.m = 𝔪 / Y → d.β = Y ^ 2 * remVar γ s₀ →
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) →
      PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp → ∀ x,
      ∑ z, (Real.exp (Q * rDist d (capLen 𝔟 s₀ s₀) x z ^ b) - 1) * d.P x z ≤ κ := by
  have hdE : 0 < dExp := by norm_num [dExp]
  have hAb0 : 0 < Ab := by linarith
  -- below `ε` the weight is within `κ/2` of one; above `ε` the exponent `Q r^b` is at most `L r`
  have hlog : 0 < Real.log (1 + κ / 2) := Real.log_pos (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (Real.log (1 + κ / 2) / (Q + 1)) ^ b⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.rpow_pos_of_pos (by positivity) _
  have hεb : ε ^ b = Real.log (1 + κ / 2) / (Q + 1) := by
    rw [hε, Real.rpow_inv_rpow (by positivity) hb.ne']
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Q * ε ^ (b - 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = dExp / (4 * Ab) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨𝔪₀, hlarge⟩ := stageStart_large (4 * (B₀ + 1)) e ε L (κ / 2 * (c₀ ^ 2 / (8 * Csp ^ 2)))
    he0 hε0 (by positivity)
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hlow hl Y hcY hYC s₀ d hd hdm hdβ hy hs x
  obtain ⟨h1𝔪, hLe, hout⟩ := hlarge 𝔪 h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have h1𝔟 : 1 ≤ 𝔟 := by
    by_contra hcon
    have h1 := Real.rpow_le_one h𝔟0.le (not_le.1 hcon).le hAb0.le
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 𝔟 ^ dExp := ⟨_, rfl⟩
  have h1D : 1 ≤ D := hD ▸ Real.one_le_rpow h1𝔟 hdE.le
  have hD0 : 0 < D := by linarith
  have hD2 : D ≤ 2 * 𝔪 := by
    refine le_trans ?_ h𝔟2
    have h2 := Real.rpow_le_rpow_of_exponent_le h1𝔟 (show dExp ≤ 1 by norm_num [dExp])
    rwa [Real.rpow_one, ← hD] at h2
  -- the rate per unit of the scaled distance
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 𝔟 ^ (dExp / 4) := ⟨_, rfl⟩
  have hTe : 𝔪 ^ e ≤ T := by
    have h1 := Real.rpow_le_rpow h0.le h𝔪𝔟 he0.le
    rwa [← Real.rpow_mul h𝔟0.le, show Ab * e = dExp / 4 by rw [he]; field_simp, ← hT] at h1
  have hR : capLen 𝔟 s₀ s₀ = D := (stageStart_cap h1𝔟 s₀).trans hD.symm
  rw [hR]
  have hq0 : 0 ≤ 𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h := by positivity
  have hrate : ∀ z, 𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h * torusDist x z =
      T * rDist d D x z := fun z => by
    have h1 : 𝔟 ^ (-(3 / 4 * dExp)) = T / D := by
      rw [hT, hD, ← Real.rpow_sub h𝔟0]
      congr 1
      ring
    rw [h1, rDist, RespData.rho]
    ring
  have hγl : 𝔪 ^ 63 / (l : ℝ) ^ 2 ≤ γ := by
    have : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
    rwa [div_le_iff₀ (by positivity)]
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hY0 : 0 < Y := hc₀.trans_le hcY
  have hβi : 1 / d.β ≤ 2 * (l : ℝ) ^ 2 / c₀ ^ 2 := by
    have hrem : remVar γ s₀ = γ / D := by
      rw [remVar, Real.exp_neg, hD, Real.rpow_def_of_pos h𝔟0, mul_comm (Real.log 𝔟), div_eq_mul_inv]
    have h1 : c₀ ^ 2 * (𝔪 ^ 63 / (l : ℝ) ^ 2 / (2 * 𝔪)) ≤ d.β := by
      rw [hdβ, hrem]
      gcongr
    have h2 : 1 ≤ 𝔪 ^ 62 := one_le_pow₀ h1𝔪.le
    have h3 : c₀ ^ 2 / (2 * (l : ℝ) ^ 2) ≤ d.β := by
      refine le_trans ?_ h1
      rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc c₀ ^ 2 * ((l : ℝ) ^ 2 * (2 * 𝔪)) = c₀ ^ 2 * (l : ℝ) ^ 2 * 2 * 𝔪 * 1 := by ring
        _ ≤ c₀ ^ 2 * (l : ℝ) ^ 2 * 2 * 𝔪 * 𝔪 ^ 62 := by gcongr
        _ = _ := by ring
    rw [one_div]
    refine (inv_anti₀ (by positivity) h3).trans_eq ?_
    rw [inv_div]
  obtain ⟨hP0, hP1, -⟩ := field_markov d hd
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 8 * Csp ^ 2 / c₀ ^ 2 * (l : ℝ) ^ 2 *
      Real.exp (-(ε * (𝔪 ^ e - L))) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hterm : ∀ z, (Real.exp (Q * rDist d D x z ^ b) - 1) * d.P x z ≤
      κ / 2 * d.P x z + W := by
    intro z
    have hr0 : 0 ≤ rDist d D x z := (rowExpWeight_ker hd hD0).r_nonneg x z
    have hentry := stageStart_entry hd hq0 hs (hy x).1 z
    rw [hrate] at hentry
    generalize rDist d D x z = r at hr0 hentry ⊢
    by_cases hcase : r ≤ ε
    · have h1 : Real.exp (Q * r ^ b) ≤ 1 + κ / 2 := by
        rw [← Real.exp_log (show 0 < 1 + κ / 2 by linarith)]
        refine Real.exp_le_exp.2 ?_
        have h2 : r ^ b ≤ ε ^ b := Real.rpow_le_rpow hr0 hcase hb.le
        calc Q * r ^ b ≤ (Q + 1) * ε ^ b :=
              mul_le_mul (by linarith) h2 (Real.rpow_nonneg hr0 _) (by linarith)
          _ = _ := by rw [hεb, mul_div_cancel₀ _ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right (show Real.exp (Q * r ^ b) - 1 ≤ κ / 2 by
        linarith) (hP0 x z)
      linarith
    · have hr : ε < r := not_le.1 hcase
      have hr1 : 0 < r := hε0.trans hr
      have hexp : Q * r ^ b ≤ L * r := by
        have h1 : r ^ b = r ^ (b - 1) * r := by
          rw [← Real.rpow_add_one hr1.ne', sub_add_cancel]
        rw [h1, hL, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hε0 hr.le (by linarith)) hr0) hQ
      have hP : d.P x z ≤ 8 * Csp ^ 2 / c₀ ^ 2 * (l : ℝ) ^ 2 * Real.exp (-(r * 𝔪 ^ e)) := by
        refine hentry.trans (mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
          (by positivity))
        · calc 4 * Csp ^ 2 / d.β = 4 * Csp ^ 2 * (1 / d.β) := by ring
            _ ≤ 4 * Csp ^ 2 * (2 * (l : ℝ) ^ 2 / c₀ ^ 2) := by gcongr
            _ = _ := by ring
        · have h1 := mul_le_mul_of_nonneg_left hTe hr0
          have h2 : 0 ≤ r * 𝔪 ^ e := mul_nonneg hr0 (Real.rpow_nonneg h0.le _)
          linarith
      have h1 : (Real.exp (Q * r ^ b) - 1) * d.P x z ≤ Real.exp (L * r) *
          (8 * Csp ^ 2 / c₀ ^ 2 * (l : ℝ) ^ 2 * Real.exp (-(r * 𝔪 ^ e))) :=
        mul_le_mul (by linarith [Real.exp_le_exp.2 hexp]) hP (hP0 x z) (Real.exp_pos _).le
      have h2 : Real.exp (L * r) *
          (8 * Csp ^ 2 / c₀ ^ 2 * (l : ℝ) ^ 2 * Real.exp (-(r * 𝔪 ^ e))) ≤ W := by
        rw [mul_left_comm, ← Real.exp_add, hW]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right hr.le (sub_nonneg.2 hLe)
        linarith
      have h4 : 0 ≤ κ / 2 * d.P x z := mul_nonneg (by linarith) (hP0 x z)
      linarith
  have hsumW : (Fintype.card (Site l) : ℝ) * W ≤ κ / 2 := by
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    have hl4 : (l : ℝ) ^ 4 ≤ 𝔪 ^ (4 * (B₀ + 1)) := by
      refine (pow_le_pow_left₀ hl0.le hl 4).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm]
      norm_num
    rw [hcard, hW]
    calc _ = 8 * Csp ^ 2 / c₀ ^ 2 * ((l : ℝ) ^ 4 * Real.exp (-(ε * (𝔪 ^ e - L)))) := by ring
      _ ≤ 8 * Csp ^ 2 / c₀ ^ 2 * (𝔪 ^ (4 * (B₀ + 1)) * Real.exp (-(ε * (𝔪 ^ e - L)))) := by gcongr
      _ ≤ 8 * Csp ^ 2 / c₀ ^ 2 * (κ / 2 * (c₀ ^ 2 / (8 * Csp ^ 2))) := by gcongr
      _ = κ / 2 := by field_simp
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP1 x, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith

end

section

variable {l : ℕ} [NeZero l]

/-- `h = β/K` between two times of one frame: `h_s = h_ie^{−(s−i)}` at equal `𝔪, Y`. -/
theorem conjActiveCol_h {di ds : RespData l} {𝔪 γ Y i s : ℝ} (hmi : di.m = 𝔪 / Y)
    (hms : ds.m = 𝔪 / Y) (hβi : di.β = Y ^ 2 * remVar γ i)
    (hβs : ds.β = Y ^ 2 * remVar γ s) : ds.h = di.h * Real.exp (-(s - i)) := by
  have h1 : Real.exp (-s) = Real.exp (-i) * Real.exp (-(s - i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [RespData.h, RespData.h, hmi, hms, hβi, hβs, remVar, remVar, h1]
  ring

/-- The state facts `ConjActiveCol_State` from the frame bounds `c₀ ≤ Y ≤ C₀(2 + log 𝔪)`,
`𝔪^{63} ≤ γl²`, `l ≤ 𝔪^{B₀+1}`, `s ≤ 60 log 𝔪` and the ordinary bounds with `Δ ≤ 1/2`, at the size
`𝔪^{(B₀+1)/32}`: every inverse mass is at most `𝔪^{2B₀+2}`, and the size `𝔪^{(B₀+1)/32}` has the
thirty-second power `𝔪^{B₀+1}`. -/
theorem conjActiveCol_env (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ (𝔪 γ 𝔟 B₀ s : ℝ) (m : ℂ), 𝔪₀ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → 0 ≤ B₀ →
    c₀ ≤ m.im →
    m.im ≤ C₀ * (2 + Real.log 𝔪) → s ≤ 60 * Real.log 𝔪 →
    ∀ (l : ℕ) [NeZero l] (d d₀ : RespData l) (cr s' Λ A B CP C Δ : ℝ),
    𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    RootState d → d.m = 𝔪 / m.im → d.β = m.im ^ 2 * remVar γ s →
    Ordinary d d₀ cr s' m 𝔟 Λ A B CP C Δ → Δ ≤ 1 / 2 →
    ConjActiveCol_State d (𝔪 ^ ((B₀ + 1) / 32)) 𝔟 31 := by
  refine ⟨max 1 (max (4 / c₀ ^ 3) (16 * C₀ ^ 2)), le_max_left _ _, ?_⟩
  intro 𝔪 γ 𝔟 B₀ s m h𝔪 hγ hγ𝔪 hB₀ hY hY2 hs l _ d d₀ cr s' Λ A B CP C Δ hlow hl hd hdm hdβ hO hΔ
  have h1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h2 : 4 / c₀ ^ 3 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h3 : 16 * C₀ ^ 2 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  refine ⟨hd, ?_, hO.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1, fun x => ?_, ?_⟩
  · rw [hdm, one_le_div hY0]
    refine hY2.trans ?_
    have hq1 : 1 ≤ Real.sqrt 𝔪 := Real.one_le_sqrt.2 h1
    have hq2 : Real.sqrt 𝔪 * Real.sqrt 𝔪 = 𝔪 := Real.mul_self_sqrt h0.le
    have hq : 4 * C₀ ≤ Real.sqrt 𝔪 := Real.le_sqrt_of_sq_le (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
    rw [Real.log_sqrt h0.le] at hlog
    calc C₀ * (2 + Real.log 𝔪) ≤ C₀ * (4 * Real.sqrt 𝔪) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = 4 * C₀ * Real.sqrt 𝔪 := by ring
      _ ≤ Real.sqrt 𝔪 * Real.sqrt 𝔪 := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
      _ = 𝔪 := hq2
  · have hy : 1 / 2 ≤ d.y x := by
      have h4 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hO.1 x))).1
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY0.ne'] at h4
      rw [RespData.y]
      linarith
    -- `h = Y³γe^{−s}/𝔪 ≥ (c₀³/4)·4·𝔪^{2}/l²`
    have he : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
      rw [← Real.exp_log h0, ← Real.exp_natCast_mul, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have hγl : 𝔪 ^ 63 / (l : ℝ) ^ 2 ≤ γ := by rwa [div_le_iff₀ (by positivity)]
    have h4 : 4 ≤ c₀ ^ 3 * 𝔪 ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at h2
      nlinarith [pow_pos hc₀ 3]
    have h5 : ((l : ℝ) ^ 2)⁻¹ ≤ d.mass x := by
      have e1 : d.mass x = m.im ^ 3 * (γ * Real.exp (-s)) * d.y x ^ 2 / 𝔪 := by
        rw [RespData.mass, RespData.h, hdm, hdβ, remVar]
        field_simp
      rw [e1]
      calc ((l : ℝ) ^ 2)⁻¹ = 4 * (1 / 4) * ((l : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ c₀ ^ 3 * 𝔪 ^ 2 * (1 / 4) * ((l : ℝ) ^ 2)⁻¹ := by gcongr
        _ = c₀ ^ 3 * (𝔪 ^ 63 / (l : ℝ) ^ 2 * (𝔪 ^ 60)⁻¹) * (1 / 2) ^ 2 / 𝔪 := by
            field_simp
            norm_num
        _ ≤ _ := by gcongr
    refine le_trans ?_ h5
    rw [← Real.rpow_mul h0.le, show (B₀ + 1) / 32 * -64 = -((B₀ + 1) * (2 : ℕ)) by push_cast; ring,
      Real.rpow_neg h0.le, Real.rpow_mul h0.le, Real.rpow_natCast]
    gcongr
  · rw [← Real.rpow_mul h0.le]
    refine hl.trans_eq ?_
    congr 1
    ring

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The constants of the state before a join: `K = 𝔪/Y` and `β = Y²γe^{−s}` at its time. -/
theorem conjActiveStart_pre_data (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ) :
    (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m = 𝔪 / m.im ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β = m.im ^ 2 * remVar γ (gridTime g (k r)) := by
  simp only [stagePreE, stagePreOfE, baseData, and_self]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A state before a join with a positive density comes from a root. -/
private theorem stageStart_isSome (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ) {x : Site l}
    (hy : 0 < (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x) :
    (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome := by
  rw [← Option.ne_none_iff_isSome]
  intro h
  simp [stagePreE, stagePreOfE, baseData, RespData.y, h] at hy

/-- The two states at a join of the process (§18 [sec:warm-widths]): if the field before the join
is within `1/2` of `m/Y` and the correction equation is solvable, then both states are positive
solutions, the state after the join is the continued state of the jump, and `K` and `β` do not
change. -/
theorem conjActiveStart_states (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hν : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2) :
    RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) ∧
      (∀ x, 1 / 2 ≤ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x) ∧
      (JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) →
        RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) ∧
        stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r) =
          jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) ∧
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).m = (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m ∧
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).β = (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β) := by
  have hy : ∀ x, 1 / 2 ≤ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x := fun x => by
    linarith [(abs_le.1 (rowNode_y hY hν x)).1]
  have hroot := stageStart_isSome E 𝔪 γ 𝔟 ρ m g ℰ k ω r (x := 0) (by linarith [hy 0])
  refine ⟨rowBarrier_preRS hs hk hγ h𝔪 hY h𝔟 r hroot, hy, fun hj => ?_⟩
  have hlt := hk (Nat.lt_add_one r)
  have hcor : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hjoin : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r) =
      jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) := by
    have h1 := stageData_join E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY ω r
      (by rwa [stagePreRoot_eq_E, hcor])
      (by rwa [← stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs, hcor])
    rwa [← stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs, ← stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs,
      hcor] at h1
  refine ⟨?_, hjoin, ?_, ?_⟩
  · rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl hlt]
    refine rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪 hY h𝔟 r (k r) le_rfl hlt.le ?_
    rw [rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hroot hj, Option.isSome_some]
  · rw [hjoin, jumpState, dite_eq_left hj]
  · rw [hjoin, jumpState, dite_eq_left hj]

end

section

variable {l : ℕ} [NeZero l]

/-! ### The tests at a stage start -/

/-- `𝔟 > 1` and `𝔟^{−s} ≤ ε` for `𝔪` large, when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem stageStart_small (Ab ε s : ℝ) (hAb : 1 ≤ Ab) (hε : 0 < ε) (hs : 0 < s) :
    ∃ M : ℝ, 3 ≤ M ∧ ∀ 𝔪 𝔟 : ℝ, M ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 1 < 𝔟 ∧ 𝔟 ^ (-s) ≤ ε := by
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_rpow_neg_atTop (div_pos hs hAb0)).eventually_le_const hε)
  refine ⟨max 3 M, le_max_left _ _, fun 𝔪 𝔟 h𝔪 h𝔟 h => ?_⟩
  have h3 : 3 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hcon) hAb0.le
    linarith
  · refine le_trans ?_ (hM 𝔪 ((le_max_right _ _).trans h𝔪))
    have h1 : 𝔪 ^ (s / Ab) ≤ 𝔟 ^ s := by
      have h2 := Real.rpow_le_rpow (by linarith) h (div_pos hs hAb0).le
      rwa [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb0.ne'] at h2
    rw [Real.rpow_neg h𝔟.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h1

/-- The densities and the masses at a jump: from a field within `1/4` of `m/Y` and a correction of
relative size at most `1/5`, the density after the jump is at most `3/2`, and the mass before the
jump is at most twice the mass after it. -/
private theorem stageStart_jump_y {d : RespData l} (hd : RootState d) {m : ℂ} (hY : 0 < m.im)
    (hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) {ℰ : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (ht : t ≤ 1 / 5) (hj : JumpOk d ℰ t) (hm : (jumpState d ℰ t).m = d.m)
    (hβ : (jumpState d ℰ t).β = d.β) (x : Site l) :
    (jumpState d ℰ t).y x ≤ 3 / 2 ∧ d.mass x ≤ 2 * (jumpState d ℰ t).mass x := by
  obtain ⟨h1, h2⟩ := abs_le.1 (rowNode_y hY hν x)
  have h3 := (Complex.abs_im_le_norm _).trans (rowNode_jump_nu d ℰ hj x)
  have hy0 : 0 ≤ d.y x := by linarith
  rw [Complex.sub_im, abs_of_nonneg hy0] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 (h3.trans (mul_le_mul_of_nonneg_left ht hy0))
  have h6 : 4 / 5 * d.y x ≤ (jumpState d ℰ t).y x := by
    rw [RespData.y, RespData.y] at *
    linarith
  refine ⟨by rw [RespData.y, RespData.y] at *; linarith, ?_⟩
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  rw [RespData.mass, RespData.mass, (state_scale_eq hm hβ).1]
  have h7 : d.y x ^ 2 ≤ 2 * (jumpState d ℰ t).y x ^ 2 := by nlinarith
  calc _ ≤ d.h * (2 * (jumpState d ℰ t).y x ^ 2) := mul_le_mul_of_nonneg_left h7 hh.le
    _ = _ := by ring

/-- The rows at the state before the first join in the form that the join reads: for a rate `q`
above `τ(δζ)^b` and `(δζ)^b`, the slope bound R7 gives `∑_z h²𝒫_xz ≤ 9` and `∑_z w²𝒫_xz ≤ 1/16`
for `𝔪` large (§18.2 [inw:12.2]). -/
private theorem stageStart_first (c₀ C₀ Ab B₀ Csp : ℝ) (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab)
    (hCsp : 0 < Csp) {δ ζ b τ q : ℝ} (ha : 0 ≤ δ * ζ) (hb : 0 < b) (hb1 : b ≤ 1) (hτ0 : 0 ≤ τ)
    (hq0 : 0 < q) (hτ : τ * (δ * ζ) ^ b < q) (hq : (δ * ζ) ^ b ≤ q) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
      BasePt Ab B₀ 𝔪 γ 𝔟 l E m → RootPt c₀ C₀ 𝔪 m → 1 < 𝔟 →
      ∀ d : RespData l, RootState d → d.m = 𝔪 / m.im →
      d.β = m.im ^ 2 * remVar γ (dExp * Real.log 𝔟) →
      (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) →
      PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp → ∀ x,
      let R := capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)
      ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * d.P x z ≤ 9 ∧
        ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1 / 16 := by
  obtain ⟨C, hC1, hC⟩ := rowExpStart_freeRows ha hb hb1 hτ0 hq0 hτ hq
  obtain ⟨M, hM⟩ := rowExpStart_slope c₀ (max C₀ 1) Ab B₀ Csp (2 * q) b (1 / (16 * C)) hc₀
    (lt_max_of_lt_right one_pos) hAb hCsp (by linarith) hb hb1 (by positivity)
  refine ⟨max 1 M, ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m hB hRt h𝔟 d hd hdm hdβ hν hs x R
  obtain ⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hlow, hl, -⟩ := hB
  have h1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have hY : 0 < m.im := hc₀.trans_le hRt.1
  have hYC : m.im ≤ max C₀ 1 * (2 + Real.log 𝔪) := hRt.2.1.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [Real.log_nonneg h1]))
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => by
    obtain ⟨h2, h3⟩ := abs_le.1 (rowNode_y hY hν x)
    constructor <;> linarith
  have hrow := hM 𝔪 γ 𝔟 ((le_max_right _ _).trans h𝔪) hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl m.im hRt.1
    hYC d hd hdm hdβ hy hs x
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨h4, h5⟩ := hC l d R _ hd hR x hrow
  have h6 : C * (1 / (16 * C)) = 1 / 16 := by field_simp
  have h7 : 1 / (16 * C) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- The three row tests before the join `r`, for the weights at the ramp start `ζ₋`: at `r = 0`
from the slope bound R7, at `r ≥ 1` from the row line of the bundle, whose ramp value is one after
a stage of length at least `16 log(1/ζ₋)`. -/
private theorem stageStart_before {n : ℕ} {g : GridNodes n} {N r : ℕ} {k : ℕ → ℕ}
    {L₀ s₀ sw 𝔪 DS j₀ : ℝ} {t6 : Tier6} (h6 : t6.OK) (hζ : t6.ζm ≤ 1 / 2)
    (hζτ : t6.ζm ^ t6.bS ≤ t6.τ) (hL : t6.L₀s ≤ L₀) (hdiv : IsStageDiv g L₀ s₀ sw N k)
    (h𝔪 : 0 ≤ 𝔪) (hr : r ≤ N) (hj₀ : s₀ < j₀) {d : RespData l} (hd : RootState d) {R : ℝ}
    (hR : 0 < R)
    (h0 : r = 0 → ∀ x, ∑ z, rowH t6.δR t6.ζm t6.bS (rDist d R x z) ^ 2 * d.P x z ≤ 9 ∧
      ∑ z, rowWt t6.δR t6.ζm t6.bS t6.τ (rDist d R x z) ^ 2 * d.P x z ≤ 1 / 16)
    (h1 : RowLine d 𝔪 l DS R t6.δR
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k (k r - 1)))) (gridTime g (k r))) t6.bS t6.τ j₀
      (gridTime g (k r)) 1) :
    (∀ x, ∑ z, rowH t6.δR t6.ζm t6.bS (rDist d R x z) ^ 2 * d.P x z ≤ 9) ∧
      (∀ x, ∑ z, rowWt t6.δR t6.ζm t6.bS t6.τ (rDist d R x z) ^ 2 * d.P x z ≤ 1 / 16) ∧
      (j₀ ≤ gridTime g (k r) → ∀ x,
        ∑ z, d.mass z * rowWt t6.δR t6.ζm t6.bS t6.τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
          rowB4 𝔪 j₀ (gridTime g (k r)) / 512) := by
  obtain ⟨-, -, hb0, -, -, -, hδ, hζ0, -, -, -, -, -, hLs, -⟩ := h6
  obtain ⟨hk, -, hk0, -, hlen⟩ := hdiv
  cases r with
  | zero =>
    refine ⟨fun x => (h0 rfl x).1, fun x => (h0 rfl x).2, fun h => ?_⟩
    rw [hk0] at h
    exact absurd h (not_le.2 hj₀)
  | succ r =>
    have hlt := hk (Nat.lt_add_one r)
    have hlast : lastJoin k (k (r + 1) - 1) = r :=
      rowExpStart_lastJoin hk (Nat.le_sub_one_of_lt hlt) (Nat.sub_one_lt_of_lt hlt)
    have hfull : zetaRamp t6.ζm (gridTime g (k r)) (gridTime g (k (r + 1))) = 1 :=
      rowExpStart_ramp_full hζ0 ((hLs.trans hL).trans (hlen r hr).1)
    rw [hlast, hfull] at h1
    exact rowExpStart_ramp hd h𝔪 hR hδ.le hζ0.le hζ hb0 hζτ h1

/-- The tests at every stage start (§18.2 [inw:12.2]) over a frame: on the stopped bundle at the
state before the join `r ≤ N` and under the join outputs of `JoinOK`, the state after the join has
`Z_h ≤ 36` and the tests (18.1) [eq:W19] at the ramp start `ζ₋` with ratio `1/4`, for `𝔪` large. At
`r = 0` the rows come from the slope bound R7; at `r ≥ 1` from the bundle, whose ramp value is one.
-/
theorem rowExpStart_node (U : UnitFrame) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hBase : U.BaseOK)
    (hRoot : U.RootOK c₀ C₀) (hDelta : U.DeltaOK) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
    (t8 : Tier8) (Ab B₀ DS : ℝ) (hAb : 1 ≤ Ab) (hDS : 0 ≤ DS) (h6 : t6.OK) (h8C : 0 < t8.C)
    (h8ϑ : 0 < t8.ϑ) (hζ : t6.ζm ≤ 1 / 2) (hζτ : t6.ζm ^ t6.bS ≤ t6.τ)
    (hq1 : t6.τ * (t6.δR * t6.ζm) ^ t6.bS < t6.aEnd * kwExp / (1600 * Ab))
    (hq2 : (t6.δR * t6.ζm) ^ t6.bS ≤ t6.aEnd * kwExp / (1600 * Ab)) {Csp : ℝ} (hCsp : 0 < Csp) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (L₀ Ag : ℝ),
    t6.L₀s ≤ L₀ → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    ∀ (Fam : Set (Site l → ℝ)) (Mo : ℕ) (ρ Cc : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ),
    CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
    let s₀ := dExp * Real.log 𝔟
    let Λ := Real.log 𝔪
    ∀ (A B : ℝ → ℝ) (θc CB : ℝ), CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ θc CB 2 →
    let c : Ctx := ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ),
      A, B, E, m⟩
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j =>
      stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j
    let t : ℕ → ℝ := fun i => gridTime g i
    let fz : ℕ → ℕ := fun i => k (lastJoin k i)
    ∀ (d₀ : RespData l) (cr : ℝ) (ω : GridSpace (Site l) n Ωs) (r : ℕ), r ≤ N →
    JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ (Pre ω r) (D ω (k r)) (ℰ r ω) (t (k r)) →
    ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) Fam Mo d₀ cr m (D ω (fz (k r - 1)))
      (t (fz (k r - 1))) (Pre ω r) (t (k r)) →
    (r = 0 → PassiveSlopeLine (Pre ω 0) (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt (Pre ω 0).h) Csp) →
    RowLine (D ω (k r)) 𝔪 l DS (capLen 𝔟 s₀ (t (k r))) t6.δR (zetaRamp t6.ζm (t (k r)) (t (k r)))
        t6.bS t6.τ c.j30 (t (k r)) (1 / 4) ∧
      rowExpHigh_Z (D ω (k r)) (fun x z => rowH t6.δR t6.ζm t6.bS
        (rDist (D ω (k r)) (capLen 𝔟 s₀ (t (k r))) x z)) ≤ 36 := by
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨haS, haE, hb0, hb1, -, hτ0, hδ, hζ0, hζ1, -⟩ := id h6
  have hδζ : 0 ≤ t6.δR * t6.ζm := (mul_pos hδ hζ0).le
  have hq0 : 0 < t6.aEnd * kwExp / (1600 * Ab) := by
    have hk : 0 < kwExp := by norm_num [kwExp]
    have := haS.trans haE
    positivity
  obtain ⟨C, hC1, hjoin⟩ := rowExpStart_join hδζ hb0 hq1 hq2
  have hC0 : 0 < C := by linarith
  obtain ⟨M₁, hM₁⟩ := hBase Ab
  obtain ⟨M₂, hM₂⟩ := hRoot Ab
  obtain ⟨M₃, hM₃⟩ := hDelta t8 h8ϑ h8C (1 / 4) (by norm_num) Ab
  obtain ⟨M₄, hM₄, hbj⟩ := stageStart_small Ab (1 / (4 * C)) bjExp hAb (by positivity)
    (by norm_num [bjExp])
  obtain ⟨M₅, -, hbja⟩ := stageStart_small Ab (1 / (8 * C)) (bjExp - aExp) hAb (by positivity)
    (by norm_num [bjExp, aExp])
  obtain ⟨M₆, -, hts⟩ := stageStart_small Ab (1 / 5) (bcExp - 50 * kwExp) hAb (by norm_num)
    (by norm_num [bcExp, kwExp])
  obtain ⟨M₇, hfirst⟩ := stageStart_first c₀ C₀ Ab B₀ Csp hc₀ hAb hCsp hδζ hb0 hb1.le hτ0.le hq0
    hq1 hq2
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max (max M₅ M₆) M₇), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ g N k L₀ Ag hL hU Fam Mo ρ Cc ℰ hcor s₀ Λ A B θc CB hcap c D Pre
    t fz d₀ cr ω r hr hJ hPr hslope
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6'⟩, h7⟩ := h𝔪
  obtain ⟨hB, -, hdiv⟩ := hM₁ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h1 hU
  have hRt := hM₂ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h2 hU
  have hΔ := (hM₃ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h3 hU).2
  obtain ⟨hγ, -, h𝔟0, h𝔟2, h𝔪𝔟, -⟩ := id hB
  obtain ⟨hk, -, hk0, hkN, -⟩ := id hdiv
  obtain ⟨h𝔟1, hξ⟩ := hbj 𝔪 𝔟 h4 h𝔟0 h𝔪𝔟
  have hξA := (hbja 𝔪 𝔟 h5 h𝔟0 h𝔪𝔟).2
  have ht : tStar 𝔟 ≤ 1 / 5 := (hts 𝔪 𝔟 h6' h𝔟0 h𝔪𝔟).2
  have h𝔪3 : 3 ≤ 𝔪 := hM₄.trans h4
  have hY : 0 < m.im := hc₀.trans_le hRt.1
  -- the two states at the join
  have hν : ∀ x, ‖(Pre ω r).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => (hPr.1.1 x).trans hΔ
  obtain ⟨hdr, -, hpost⟩ := conjActiveStart_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hcor.1.1 hk hγ
    (by linarith) hY h𝔟1 r fun x => (hν x).trans (by norm_num)
  obtain ⟨hdr', heq, hm', hβ'⟩ := hpost hJ.1
  have hjy := stageStart_jump_y hdr hY hν ht hJ.1 (by rw [← heq]; exact hm')
    (by rw [← heq]; exact hβ')
  rw [← heq] at hjy
  have hR : 0 < capLen 𝔟 s₀ (t (k r)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- the first stage start after `30Λ`
  have hΛ : 0 < Λ := Real.log_pos (by linarith)
  have hj30 : 30 * Λ ≤ c.j30 := rowExpStart_firstStart g k N (by rw [hkN]; linarith)
  have hs₀ : s₀ < c.j30 := by
    refine lt_of_lt_of_le ?_ hj30
    have h8 : Real.log 𝔟 ≤ 2 * Λ := by
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      exact Real.log_le_log h𝔟0 (by nlinarith)
    have h9 : dExp * Real.log 𝔟 ≤ 1 * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by norm_num [dExp]) (Real.log_pos h𝔟1).le
    linarith
  -- the rows before the join
  obtain ⟨hb9, hb16, hb4⟩ := stageStart_before h6 hζ hζτ hL hdiv (by linarith) hr hs₀ hdr hR
    (fun h0 x => by
      subst h0
      obtain ⟨hdm, hdβ⟩ := conjActiveStart_pre_data E 𝔪 γ 𝔟 ρ m g ℰ k ω 0
      have ht0 : t (k 0) = s₀ := hk0
      rw [ht0]
      rw [hk0] at hdβ
      exact hfirst 𝔪 γ 𝔟 h7 l E m hB hRt h𝔟1 (Pre ω 0) hdr hdm hdβ hν (hslope rfl) x)
    hPr.2.2.2.2.2.2.1
  -- the columns of the join
  obtain ⟨⟨t₁, t₂, ht12, ht1, -, hw2⟩, hw4, -⟩ := (hJ.2.2.2 _ hq0.le le_rfl).2
  have hξ0 : 0 < 𝔟 ^ (-bjExp) := Real.rpow_pos_of_pos h𝔟0 _
  have hres := hjoin l (Pre ω r) (D ω (k r)) 𝔪 DS (capLen 𝔟 s₀ (t (k r))) c.j30 (t (k r))
    (𝔟 ^ (-bjExp)) (A (t (k r))) hdr hdr' hm' hβ' hR h𝔪3 hDS (fun x => (hjy x).1)
    (fun x => (hjy x).2) (fun x => (hw2 x).trans (by linarith)) hw4
    (by
      calc C * 𝔟 ^ (-bjExp) ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hξ hC0.le
        _ = 1 / 4 := by field_simp)
    (fun h => by
      have h8 := (hcap.2.2 (t (k r)) (hj30.trans h)).2
      have h9 : 𝔟 ^ (-bjExp) * 𝔟 ^ aExp = 𝔟 ^ (-(bjExp - aExp)) := by
        rw [← Real.rpow_add h𝔟0]
        congr 1
        ring
      calc C * (𝔟 ^ (-bjExp) * A (t (k r))) ≤ C * (𝔟 ^ (-bjExp) * (2 * 𝔟 ^ aExp)) := by gcongr
        _ = 2 * C * 𝔟 ^ (-(bjExp - aExp)) := by rw [← h9]; ring
        _ ≤ 2 * C * (1 / (8 * C)) := mul_le_mul_of_nonneg_left hξA (by positivity)
        _ = 1 / 4 := by field_simp; norm_num)
    hb9 hb16 hb4
  rw [rowExpStart_ramp_self hζ1]
  exact hres

end

end AndersonEdge
