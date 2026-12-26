module

public import AndersonEdge.Response.FrameF
public import AndersonEdge.Response.FrameNoise
public import AndersonEdge.Response.Contact

/-!
# The single observable

§34.2 [sub:response-2]: the drift and the bracket of `g + K a f`, `g = d₁^{−1} log det B`,
`f = F/d₁²`, from (34.7) [eq:L20] and (34.8) [eq:L21], and its drift at the good times.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The observable `g + K a f` of §34.2 [sub:response-2], with the ratio `a = d₁/u`. -/
def respObs (κ₀ lam K : ℝ) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : ℝ :=
  frameLog κ₀ lam U d / n + K * (n / d.m) * frameFn κ₀ lam U d

/-! ### `C²` dependence on the state -/

section Smooth

variable {V 𝕂 ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedField 𝕂]
  [NormedAlgebra ℝ 𝕂] [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix with `C²` entries is `C²`. -/
private theorem observable_det {M : V → Matrix ι ι 𝕂} {p : V}
    (h : ∀ i k, ContDiffAt ℝ 2 (fun q => M q i k) p) :
    ContDiffAt ℝ 2 (fun q => (M q).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)

/-- The entries of the inverse of an invertible matrix with `C²` entries are `C²`. -/
private theorem observable_inv {M : V → Matrix ι ι 𝕂} {p : V}
    (h : ∀ i k, ContDiffAt ℝ 2 (fun q => M q i k) p) (hd : (M p).det ≠ 0) (i k : ι) :
    ContDiffAt ℝ 2 (fun q => (M q)⁻¹ i k) p := by
  have e : (fun q => (M q)⁻¹ i k) =
      fun q => ((M q).det)⁻¹ * ((M q).updateRow k (Pi.single i 1)).det := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply,
      Ring.inverse_eq_inv']
  rw [e]
  refine ((observable_det h).inv hd).mul (observable_det fun a b => ?_)
  by_cases ha : a = k
  · simp only [ha, Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact h a b

end Smooth

/-- The fields of the state `q = (Z, s)`. -/
private theorem observable_fields (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ q).m = 1 / γ ∧ (stateData' H0 E γ q).β = remVar γ q.2 ∧
      (stateData' H0 E γ q).ν = rootField' H0 E γ q ∧
      (stateData' H0 E γ q).G =
        (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (rootField' H0 E γ q))⁻¹ := by
  simp only [stateData', stateG', and_self]

/-- A state of the root domain is a frozen state. -/
private theorem observable_statePt {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    StatePt (respHam' H0 p.1) E (stateData' H0 E γ p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commOps_root (Z := p.1) (s := p.2) hH hγ hp
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

/-- At a state of the root domain the resolvent, `y = Im ν` and the width are `C²` in `(Z, s)`. -/
private theorem observable_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a b, ContDiffAt ℝ 2 (fun q => (stateData' H0 E γ q).G a b) p) ∧
      (∀ a, ContDiffAt ℝ 2 (fun q => (stateData' H0 E γ q).y a) p) ∧
      ContDiffAt ℝ 2 (fun q => (stateData' H0 E γ q).β) p := by
  have hsm := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have hν : ContDiffAt ℝ 2 (rootField' H0 E γ) p :=
    (hsm.2.contDiffAt (hsm.1.mem_nhds hp)).of_le (WithTop.coe_le_coe.2 le_top)
  have hνa := fun a => contDiffAt_pi.1 hν a
  have hβ : ContDiffAt ℝ 2 (fun q : (Site l → ℝ) × ℝ => remVar γ q.2) p := by
    unfold remVar
    exact contDiffAt_const.mul contDiffAt_snd.neg.exp
  have hM : ∀ a b, ContDiffAt ℝ 2 (fun q : (Site l → ℝ) × ℝ =>
      fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (rootField' H0 E γ q) a b) p := by
    intro a b
    simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.diagonal_apply]
    refine ((contDiffAt_const.add ?_).sub contDiffAt_const).sub
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hβ).mul ?_)
    · split
      · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.1 contDiffAt_fst a)
      · exact contDiffAt_const
    · split
      · exact hνa a
      · exact contDiffAt_const
  have hdet : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det ≠ 0 := by
    have h := (observable_statePt hH hγ hp).2.2.2.1.1
    rw [(observable_fields H0 E γ p).2.1, (observable_fields H0 E γ p).2.2.1] at h
    exact h.ne_zero
  refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
  · simp only [(observable_fields H0 E γ _).2.2.2]
    exact observable_inv hM hdet a b
  · simp only [RespData.y, (observable_fields H0 E γ _).2.2.1]
    exact Complex.imCLM.contDiff.contDiffAt.comp p (hνa a)
  · simp only [(observable_fields H0 E γ _).2.1]
    exact hβ

/-- `log det B` and `f = F/d₁²` are `C²` in `(Z, s)` at a state of the root domain. -/
private theorem observable_frame {H0 : Matrix (Site l) (Site l) ℂ} {E γ κ₀ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hκ : 0 < κ₀) (lam : ℝ) {n : ℕ}
    (U : Matrix (Site l) (Fin n) ℝ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ContDiffAt ℝ 2 (fun q => frameLog κ₀ lam U (stateData' H0 E γ q)) p ∧
      ContDiffAt ℝ 2 (fun q => frameFn κ₀ lam U (stateData' H0 E γ q)) p := by
  obtain ⟨hG, hy, hβ⟩ := observable_smooth hH hγ hp
  have hd := observable_statePt hH hγ hp
  have hβ0 : 0 < (stateData' H0 E γ p).β := hd.2.2.1
  have hy0 : ∀ a, 0 < (stateData' H0 E γ p).y a := fun a => hd.2.2.2.1.2.2 a
  have hm : ∀ q, (stateData' H0 E γ q).m = 1 / γ := fun q => (observable_fields H0 E γ q).1
  have hreg : ContDiffAt ℝ 2 (fun q => regOf κ₀ lam (stateData' H0 E γ q)) p := by
    simp only [regOf, hm]
    exact contDiffAt_const.mul ((contDiffAt_const.mul hβ).rpow_const_of_ne
      (mul_pos (one_div_pos.2 hγ) hβ0).ne')
  have hB : ∀ i k, ContDiffAt ℝ 2 (fun q => frameB κ₀ lam U (stateData' H0 E γ q) i k) p := by
    intro i k
    simp only [frameB, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    refine (ContDiffAt.sum fun b _ => ?_).add (hreg.mul contDiffAt_const)
    refine (ContDiffAt.sum fun a _ => ?_).mul contDiffAt_const
    exact contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p (hG a b))
  have hdet : (frameB κ₀ lam U (stateData' H0 E γ p)).det ≠ 0 :=
    (frame_gram (lam := lam) hd hκ U).2.1.det_pos.ne'
  refine ⟨(observable_det hB).log hdet, ?_⟩
  have hX : ∀ x k, ContDiffAt ℝ 2 (fun q => frameX U (stateData' H0 E γ q) x k) p := by
    intro x k
    simp only [frameX, Rmat, Matrix.mul_apply (N := U.map fun t => (t : ℂ)), Matrix.diagonal_mul,
      Matrix.map_apply]
    refine ContDiffAt.sum fun b _ => ContDiffAt.mul (ContDiffAt.mul ?_ (hG x b)) contDiffAt_const
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((hβ.mul (hy x)).sqrt (mul_pos hβ0 (hy0 x)).ne')
  have hBi : ∀ i k, ContDiffAt ℝ 2 (fun q => frameBi κ₀ lam U (stateData' H0 E γ q) i k) p := by
    intro i k
    simp only [frameBi, Matrix.map_apply]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (observable_inv hB hdet i k)
  have hu : ∀ x, ContDiffAt ℝ 2 (fun q => frameu κ₀ lam U (stateData' H0 E γ q) x) p := by
    intro x
    simp only [frameu, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (hX x i).mul (hBi i k)).mul (hX x k)
  have hF : ContDiffAt ℝ 2 (fun q => frameF κ₀ lam U (stateData' H0 E γ q)) p := by
    unfold frameF
    refine ContDiffAt.sum fun x _ => ((hu x).norm_sq ℝ).div ?_ (frameRate_massPos hd x).ne'
    simp only [RespData.mass, RespData.h, hm]
    exact (hβ.div_const _).mul ((hy x).pow 2)
  unfold frameFn
  exact hF.div_const _

/-! ### The generator of a linear combination -/

/-- The generator of `Φ = c₁Φ₁ + c₂Φ₂` is linear, and its bracket rate is at most twice the sum of
the squares. -/
private theorem observable_lin (H0 : Matrix (Site l) (Site l) ℂ) {E γ s : ℝ} {Z : Site l → ℝ}
    (hγ : 0 ≤ γ) (Φ Φ₁ Φ₂ : RespData l → ℝ) (c₁ c₂ : ℝ)
    (h1 : ContDiffAt ℝ 2 (fun q => Φ₁ (stateData' H0 E γ q)) (Z, s))
    (h2 : ContDiffAt ℝ 2 (fun q => Φ₂ (stateData' H0 E γ q)) (Z, s))
    (h : ∀ q, Φ (stateData' H0 E γ q) =
      c₁ * Φ₁ (stateData' H0 E γ q) + c₂ * Φ₂ (stateData' H0 E γ q)) :
    genAt H0 E γ Φ Z s = c₁ * genAt H0 E γ Φ₁ Z s + c₂ * genAt H0 E γ Φ₂ Z s ∧
      bracketAt H0 E γ Φ Z s ≤
        2 * c₁ ^ 2 * bracketAt H0 E γ Φ₁ Z s + 2 * c₂ ^ 2 * bracketAt H0 E γ Φ₂ Z s := by
  have hS : ContDiffAt ℝ 2 (fun t : ℝ => (Z, t)) s := contDiffAt_const.prodMk contDiffAt_id
  have hZ : ContDiffAt ℝ 2 (fun b : Site l → ℝ => (b, s)) Z :=
    contDiffAt_id.prodMk contDiffAt_const
  have ht1 : DifferentiableAt ℝ (fun t => fOf H0 E γ Φ₁ t Z) s :=
    (h1.comp s hS).differentiableAt two_ne_zero
  have ht2 : DifferentiableAt ℝ (fun t => fOf H0 E γ Φ₂ t Z) s :=
    (h2.comp s hS).differentiableAt two_ne_zero
  have hz1 : ContDiffAt ℝ 2 (fOf H0 E γ Φ₁ s) Z :=
    ContDiffAt.comp (g := fun q => Φ₁ (stateData' H0 E γ q)) Z h1 hZ
  have hz2 : ContDiffAt ℝ 2 (fOf H0 E γ Φ₂ s) Z :=
    ContDiffAt.comp (g := fun q => Φ₂ (stateData' H0 E γ q)) Z h2 hZ
  have eS : (fun t => fOf H0 E γ Φ t Z) =
      fun t => c₁ * fOf H0 E γ Φ₁ t Z + c₂ * fOf H0 E γ Φ₂ t Z := by
    funext t
    exact h (Z, t)
  have eZ : fOf H0 E γ Φ s = c₁ • fOf H0 E γ Φ₁ s + c₂ • fOf H0 E γ Φ₂ s := by
    funext b
    exact h (b, s)
  have hd : deriv (fun t => fOf H0 E γ Φ t Z) s =
      c₁ * deriv (fun t => fOf H0 E γ Φ₁ t Z) s +
        c₂ * deriv (fun t => fOf H0 E γ Φ₂ t Z) s := by
    rw [eS, deriv_fun_add (ht1.const_mul c₁) (ht2.const_mul c₂), deriv_const_mul c₁ ht1,
      deriv_const_mul c₂ ht2]
  have hΔ : laplacianAt (fOf H0 E γ Φ s) Z =
      c₁ * laplacianAt (fOf H0 E γ Φ₁ s) Z + c₂ * laplacianAt (fOf H0 E γ Φ₂ s) Z := by
    have hi1 : ContDiffAt ℝ (2 : ℕ) (fOf H0 E γ Φ₁ s) Z := hz1
    have hi2 : ContDiffAt ℝ (2 : ℕ) (fOf H0 E γ Φ₂ s) Z := hz2
    have hc1 : ContDiffAt ℝ (2 : ℕ) (c₁ • fOf H0 E γ Φ₁ s) Z := hi1.const_smul c₁
    have hc2 : ContDiffAt ℝ (2 : ℕ) (c₂ • fOf H0 E γ Φ₂ s) Z := hi2.const_smul c₂
    have e : iteratedFDeriv ℝ 2 (fOf H0 E γ Φ s) Z =
        c₁ • iteratedFDeriv ℝ 2 (fOf H0 E γ Φ₁ s) Z +
          c₂ • iteratedFDeriv ℝ 2 (fOf H0 E γ Φ₂ s) Z := by
      rw [eZ, iteratedFDeriv_add_apply hc1 hc2, iteratedFDeriv_const_smul_apply hi1,
        iteratedFDeriv_const_smul_apply hi2]
    unfold laplacianAt
    rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hf1 := hz1.differentiableAt two_ne_zero
  have hf2 := hz2.differentiableAt two_ne_zero
  have hD : ∀ v, fderiv ℝ (fOf H0 E γ Φ s) Z v =
      c₁ * fderiv ℝ (fOf H0 E γ Φ₁ s) Z v + c₂ * fderiv ℝ (fOf H0 E γ Φ₂ s) Z v := by
    intro v
    rw [eZ, fderiv_add (hf1.const_smul c₁) (hf2.const_smul c₂), fderiv_const_smul hf1,
      fderiv_const_smul hf2]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · unfold genAt
    rw [hd, hΔ]
    ring
  · have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
    have key : ∑ x, fderiv ℝ (fOf H0 E γ Φ s) Z (Pi.single x 1) ^ 2 ≤
        2 * c₁ ^ 2 * (∑ x, fderiv ℝ (fOf H0 E γ Φ₁ s) Z (Pi.single x 1) ^ 2) +
          2 * c₂ ^ 2 * (∑ x, fderiv ℝ (fOf H0 E γ Φ₂ s) Z (Pi.single x 1) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hD]
      refine add_sq_le.trans_eq ?_
      ring
    unfold bracketAt
    refine (mul_le_mul_of_nonneg_left key hβ).trans_eq ?_
    ring

/-! ### The statements -/

/-- The drift of `g + K a f`, `a = d₁/u`, for `K ≥ 1/4`: the loss `C₂af` with `C₂ = 1/8` is absorbed
by the damping of `f`. The state has the gap `q ≤ 1/8`, and the guard may have a larger one. -/
theorem respObs_drift (q₁ J Ac KV K40 S₀ : ℝ) (hq₁ : 0 ≤ q₁ ∧ q₁ < 1) (hJ : 1 ≤ J)
    (hAc : 1 ≤ Ac) (hS : 1 ≤ S₀) : ∃ Ce m₁ : ℝ, 1 ≤ Ce ∧ ∀ (l : ℕ) [NeZero l] (d₁ : ℕ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ₀ lam K q : ℝ) (Z : Site l → ℝ)
      (U : Matrix (Site l) (Fin d₁) ℝ) (C : ℕ → ℝ),
      RealSym H0 → 0 < γ → m₁ ≤ 1 / γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ → 0 < lam →
      lam ≤ 1 / 100 → 1 ≤ d₁ → d₁ * γ ≤ 1 → C 0 ≤ S₀ → C 1 ≤ S₀ → 1 / 4 ≤ K → K ≤ 2 →
      RespGuard (stateData' H0 E γ (Z, s)) q₁ J Ac KV K40 40 → 0 ≤ q → q ≤ 1 / 8 →
      OpNormLe (analyticQ (stateData' H0 E γ (Z, s)).G (stateData' H0 E γ (Z, s)).β) q →
      RestrAt (stateData' H0 E γ (Z, s)) (regOf κ₀ lam (stateData' H0 E γ (Z, s))) 1 C U →
      genAt H0 E γ (respObs κ₀ lam K U) Z s ≤
          Ce * √γ + Ce * (d₁ * γ) * (lam ^ 2 + d₁ * γ + 1 / d₁) -
          lam * (1 - (∑ x, framel κ₀ lam U (stateData' H0 E γ (Z, s)) x) / d₁) -
          noiseRate q * (frameD κ₀ lam U (stateData' H0 E γ (Z, s)) * γ / d₁) ∧
        bracketAt H0 E γ (respObs κ₀ lam K U) Z s ≤ Ce * γ := by
  obtain ⟨C1, m₁, hC1, H1⟩ := frameLog_drift q₁ J Ac KV K40 hq₁ hJ hAc
  obtain ⟨C2, m₂, hC2, H2⟩ := frameF_rate q₁ J Ac KV K40 S₀ hq₁ hJ hAc hS
  obtain ⟨C3, hC3, H3⟩ := frameLog_bracket q₁ J Ac KV K40 S₀ hq₁ hJ hAc hS
  refine ⟨max C1 (max (2 * C2) (2 * C3 + 8 * C2)), max m₁ m₂, hC1.trans (le_max_left _ _), ?_⟩
  intro l _ d₁ H0 E γ s κ₀ lam K q Z U C hH hγ hm hp hκ hlam hlam1 hd hdγ hS0 hS1 hK1 hK2 hg hq0
    hq8 hQ hR
  have hQ8 : OpNormLe (analyticQ (stateData' H0 E γ (Z, s)).G (stateData' H0 E γ (Z, s)).β)
      (1 / 8) := fun v => (hQ v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq8 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hR0 : RestrAt (stateData' H0 E γ (Z, s)) (regOf κ₀ lam (stateData' H0 E γ (Z, s))) 0 C U :=
    fun i rev f => ⟨fun j hj => (hR i rev f).1 j (hj.trans zero_le_one),
      fun j h1 hj g => (hR i rev f).2 j h1 (hj.trans zero_le_one) g⟩
  have h1 := H1 l d₁ H0 E γ s κ₀ lam q Z U hH hγ ((le_max_left _ _).trans hm) hp hκ hlam hg hq0
    (by linarith) hQ
  obtain ⟨h2, h2b⟩ := H2 l d₁ H0 E γ s κ₀ lam Z U C hH hγ ((le_max_right _ _).trans hm) hp hκ
    hlam hlam1 hd hdγ hS0 hS1 hg hQ8 hR
  have h3b := H3 l d₁ H0 E γ s κ₀ lam Z U C hH hγ hp hκ hlam hS0 hg hR0
  -- `g + K a f` as a linear combination of `log det B` and `f`
  have hsm := observable_frame hH hγ hκ lam U hp
  have e : ∀ q', respObs κ₀ lam K U (stateData' H0 E γ q') =
      (1 / (d₁ : ℝ)) * frameLog κ₀ lam U (stateData' H0 E γ q') +
        K * (d₁ * γ) * frameFn κ₀ lam U (stateData' H0 E γ q') := by
    intro q'
    rw [respObs, (observable_fields H0 E γ q').1, div_div_eq_mul_div, div_one,
      one_div_mul_eq_div]
  obtain ⟨hgen, hbr⟩ := observable_lin H0 hγ.le (respObs κ₀ lam K U) (frameLog κ₀ lam U)
    (frameFn κ₀ lam U) _ _ hsm.1 hsm.2 e
  have hf0 : 0 ≤ frameFn κ₀ lam U (stateData' H0 E γ (Z, s)) :=
    div_nonneg (Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _)
      (frameRate_massPos (observable_statePt hH hγ hp) y).le) (sq_nonneg _)
  have hd0 : (0 : ℝ) < d₁ := by exact_mod_cast hd
  have ha : 0 ≤ (d₁ : ℝ) * γ := mul_nonneg hd0.le hγ.le
  have hX : 0 ≤ lam ^ 2 + d₁ * γ + 1 / (d₁ : ℝ) :=
    add_nonneg (add_nonneg (sq_nonneg _) ha) (div_nonneg zero_le_one hd0.le)
  have eF : frameF κ₀ lam U (stateData' H0 E γ (Z, s)) * γ / 8 / d₁ =
      d₁ * γ * frameFn κ₀ lam U (stateData' H0 E γ (Z, s)) / 8 := by
    rw [frameFn]
    field_simp
  refine ⟨?_, ?_⟩
  · -- the drift: the loss `a f / 8` is absorbed by `K a f / 2`
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith : 0 ≤ K) ha)
    have h5 : 0 ≤ (K / 2 - 1 / 8) * (d₁ * γ * frameFn κ₀ lam U (stateData' H0 E γ (Z, s))) :=
      mul_nonneg (by linarith) (mul_nonneg ha hf0)
    have h6 : 0 ≤ (2 - K) * (d₁ * γ * (C2 * (lam ^ 2 + d₁ * γ + 1 / (d₁ : ℝ)))) :=
      mul_nonneg (by linarith) (mul_nonneg ha (mul_nonneg (by linarith) hX))
    have h7 := div_le_div_of_nonneg_right h1 hd0.le
    have e2 : (C1 * d₁ * √γ - lam * (d₁ - ∑ x, framel κ₀ lam U (stateData' H0 E γ (Z, s)) x) -
        noiseRate q * (frameD κ₀ lam U (stateData' H0 E γ (Z, s)) * γ) +
        frameF κ₀ lam U (stateData' H0 E γ (Z, s)) * γ / 8) / d₁ =
        C1 * √γ - lam * (1 - (∑ x, framel κ₀ lam U (stateData' H0 E γ (Z, s)) x) / d₁) -
          noiseRate q * (frameD κ₀ lam U (stateData' H0 E γ (Z, s)) * γ / d₁) +
          frameF κ₀ lam U (stateData' H0 E γ (Z, s)) * γ / 8 / d₁ := by
      field_simp
    rw [e2, eF] at h7
    have h8 : C1 * √γ ≤ max C1 (max (2 * C2) (2 * C3 + 8 * C2)) * √γ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have h9 : 2 * C2 * (d₁ * γ) * (lam ^ 2 + d₁ * γ + 1 / (d₁ : ℝ)) ≤
        max C1 (max (2 * C2) (2 * C3 + 8 * C2)) * (d₁ * γ) *
          (lam ^ 2 + d₁ * γ + 1 / (d₁ : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) ha) hX
    rw [hgen, one_div_mul_eq_div]
    linarith only [h4, h5, h6, h7, h8, h9]
  · -- the bracket: `(x + y)² ≤ 2x² + 2y²`
    have h4 := mul_le_mul_of_nonneg_left h3b
      (by positivity : (0 : ℝ) ≤ 2 * (1 / (d₁ : ℝ)) ^ 2)
    have h5 := mul_le_mul_of_nonneg_left h2b
      (by positivity : (0 : ℝ) ≤ 2 * (K * (d₁ * γ)) ^ 2)
    have e3 : 2 * (1 / (d₁ : ℝ)) ^ 2 * (C3 * (d₁ : ℝ) ^ 2 * γ) = 2 * C3 * γ := by
      field_simp
    have e4 : 2 * (K * (d₁ * γ)) ^ 2 * (C2 / d₁) = 2 * C2 * γ * (K ^ 2 * (d₁ * γ)) := by
      field_simp
    have h6 : K ^ 2 * ((d₁ : ℝ) * γ) ≤ 4 := by
      have hK : K ^ 2 ≤ 4 := by nlinarith
      exact (mul_le_mul hK hdγ ha (by norm_num)).trans_eq (mul_one _)
    have h7 := mul_le_mul_of_nonneg_left h6
      (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hC2)) hγ.le)
    have h8 : (2 * C3 + 8 * C2) * γ ≤ max C1 (max (2 * C2) (2 * C3 + 8 * C2)) * γ :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hγ.le
    rw [e3] at h4
    rw [e4] at h5
    linarith only [hbr, h4, h5, h7, h8]

/-- The negative part of the drift at one time: `λ/2` when `Tr W*W < d₁/2`, and `c₂c₃a` when
`D₂ ≥ c₃d₁²`; both are at least `c₂c₃a` for `a ≤ λ/(2c₂c₃)`. -/
theorem good_drift {lam c₂ c₃ a tr D₂ n u : ℝ} (hlam : 0 < lam) (hc : 0 < c₂ ∧ 0 < c₃) (hn : 0 < n)
    (hu : 0 < u) (ha : a = n / u) (hal : 2 * (c₂ * c₃) * a ≤ lam) (htr : tr ≤ n) (hD : 0 ≤ D₂)
    (h : n / 2 ≤ tr → c₃ * n ^ 2 ≤ D₂) :
    c₂ * c₃ * a ≤ lam * (1 - tr / n) + c₂ * (D₂ * (1 / u) / n) := by
  have hc2 := hc.1
  have h2 : 0 ≤ c₂ * (D₂ * (1 / u) / n) := by positivity
  rcases lt_or_ge tr (n / 2) with ht | ht
  · have h1 : tr / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn]
      linarith
    have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - tr / n) hlam.le
    linarith
  · have h1 : 0 ≤ lam * (1 - tr / n) :=
      mul_nonneg hlam.le (sub_nonneg.2 ((div_le_one hn).2 htr))
    have h3 : c₂ * c₃ * a = c₂ * (c₃ * n ^ 2 * (1 / u) / n) := by
      rw [ha]
      field_simp
    have h4 : c₂ * (c₃ * n ^ 2 * (1 / u) / n) ≤ c₂ * (D₂ * (1 / u) / n) := by
      have := h ht
      gcongr
    linarith

/-- The errors of the drift against `c₄a/100`: for `λ, a, 1/d₁` and `1/(a√u)` small after `C`. -/
theorem error_drift {Ce c₄ : ℝ} (hC : 1 ≤ Ce) (hc : 0 < c₄) : ∃ lam₀ a₀ n₀ w₀ : ℝ, 0 < lam₀ ∧
    0 < a₀ ∧ ∀ lam a n u : ℝ, 0 < lam → lam ≤ lam₀ → 0 < a → a ≤ a₀ → n₀ ≤ n → 0 < n → 0 < u →
      w₀ ≤ a * √u → Ce * √(1 / u) + Ce * a * (lam ^ 2 + a + 1 / n) ≤ c₄ * a / 100 := by
  have hC0 : 0 < Ce := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c₄ / (800 * Ce) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  refine ⟨√δ, δ, 1 / δ, 200 * Ce / c₄, Real.sqrt_pos.2 hδ0, hδ0, ?_⟩
  intro lam a n u hlam hlam1 ha ha1 hn hn0 hu hw
  have h1 : lam ^ 2 ≤ δ := (pow_le_pow_left₀ hlam.le hlam1 2).trans_eq (Real.sq_sqrt hδ0.le)
  have h2 : 1 / n ≤ δ := (one_div_le hn0 hδ0).2 hn
  have h3 : Ce * a * (lam ^ 2 + a + 1 / n) ≤ Ce * a * (3 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0.le ha.le)
  have e : Ce * a * (3 * δ) = 3 * (c₄ * a) / 800 := by
    rw [hδ]
    field_simp
  have h4 : Ce * √(1 / u) ≤ c₄ * a / 200 := by
    have hsu : 0 < √u := Real.sqrt_pos.2 hu
    rw [div_le_iff₀ hc] at hw
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, div_le_iff₀ hsu]
    linarith
  linarith [mul_pos hc ha]

end AndersonEdge
