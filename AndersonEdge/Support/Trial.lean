module

public import AndersonEdge.Decay.Crossing
public import AndersonEdge.Gap.Field
public import AndersonEdge.Support.Free
public import AndersonEdge.Support.Gauge
public import AndersonEdge.Well.Weight

/-!
# The trial state

The ground state of `K_{h,Λ} - b_h + m₁² 1_{Λ∖D}` on (71.3) [disp:support:3]: bounded energy, the
two concentration inequalities with margin `3 α`, the decay away from `D`, and the equation on the
torus with the deterministic diagonal of §71.4 [ss:support:4].
-/

@[expose] public section

open Matrix

open AndersonEdge.Packet AndersonEdge.Well

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The unit vector of a real function with mass `h²` per site. -/
def unitVec (h : ℝ) (φ : Site N → ℝ) (x : Site N) : ℂ := ((h * φ x : ℝ) : ℂ)

/-- The function `W_z` of §71.4 [ss:support:4]: `-b + m² 1_{Λ∖D} + z` on `Λ`, zero outside. The
squares `D`, `Λ` have scaled half sides `d`, `d + 4` and centre `p`. -/
def trialDiag (h b d m z : ℝ) (p x : Site N) : ℝ :=
  if torusDist x p ≤ ⌊(d + 4) / h⌋₊ then
    z - b + if torusDist x p ≤ ⌊d / h⌋₊ then 0 else m ^ 2 else 0

/-! ### Distances and elementary bounds -/

/-- One bond changes the distance from `p` by at most one. -/
private lemma trialState_step (x p e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
    |((torusDist (x + e) p : ℝ)) - torusDist x p| ≤ 1 := by
  have sym : ∀ a b : Site N, torusDist a b = torusDist b a := fun a b => by
    have c : ∀ u v : ZMod N, cyclicDist u v = cyclicDist v u := fun u v => by
      unfold cyclicDist
      exact min_comm _ _
    unfold torusDist
    rw [c a.1, c a.2]
  have c1 : cyclicDist (1 : ZMod N) 0 ≤ 1 := by
    unfold cyclicDist
    rw [sub_zero]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  have c0 : cyclicDist (0 : ZMod N) 0 = 0 := by simp [cyclicDist]
  have h3 : torusDist (x + e) x ≤ 1 := by
    have c2 : ∀ u v : ZMod N, cyclicDist (u + v) u = cyclicDist v 0 := fun u v => by
      unfold cyclicDist
      rw [add_sub_cancel_left, sub_add_cancel_left, sub_zero, zero_sub]
    rcases he with rfl | rfl <;> simp only [torusDist, Prod.fst_add, Prod.snd_add, c2, c0] <;>
      omega
  have h1 := torusDist_tri (x + e) x p
  have h2 := torusDist_tri x (x + e) p
  have h4 : torusDist x (x + e) ≤ 1 := by rwa [sym]
  have k1 : (torusDist (x + e) p : ℝ) ≤ torusDist x p + 1 := by
    exact_mod_cast (show torusDist (x + e) p ≤ torusDist x p + 1 by omega)
  have k2 : (torusDist x p : ℝ) ≤ torusDist (x + e) p + 1 := by
    exact_mod_cast (show torusDist x p ≤ torusDist (x + e) p + 1 by omega)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The square of `e^y` is at most two for `|y| ≤ 1/4`. -/
private lemma trialState_exp {y : ℝ} (hy : |y| ≤ 1 / 4) : Real.exp y ^ 2 ≤ 2 := by
  have h1 : |2 * y| ≤ 1 / 2 := by
    rw [abs_mul, abs_two]
    linarith
  have h2 := Real.abs_exp_sub_one_le (x := 2 * y) (h1.trans (by norm_num))
  have h3 : Real.exp y ^ 2 = Real.exp (2 * y) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h3]
  linarith [(abs_le.1 h2).2]

/-- On (71.3) [disp:support:3] the form of `K_h - b` on `Λ` is bounded below by `-A`. -/
private lemma trialState_low {h ε A : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (hA : 1 ≤ A)
    {D : Set (Site N)} {P Y f : Site N → ℝ} (hY : LatGauge h ε D P Y) (hf : SuppIn D f) :
    -A * latMass h f ≤ potForm h P f := by
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℝ, v = fun x => Real.exp (-Y x) * f x := ⟨_, rfl⟩
  have hvs : SuppIn D v := fun x hx => by simp [hv, hf x hx]
  have e1 : (fun x => Real.exp (Y x) * v x) = f := by
    funext x
    simp only [hv]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h1 := (abs_le.1 (hY.2 v hvs)).1
  rw [e1] at h1
  have g0 : 0 ≤ latGrad v := by
    unfold latGrad
    positivity
  have m0 : 0 ≤ latMass h f := by
    unfold latMass
    positivity
  have mv : latMass h v ≤ 2 * latMass h f := by
    unfold latMass
    rw [mul_left_comm, Finset.mul_sum Finset.univ (fun x => f x ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
    by_cases hx : x ∈ D
    · simp only [hv]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (trialState_exp (by rw [abs_neg]; exact (hY.1 x hx).trans hε')) (sq_nonneg _)
    · simp [hv, hf x hx]
  have k1 : ε * latMass h v ≤ 1 / 4 * (2 * latMass h f) :=
    (mul_le_mul_of_nonneg_left mv hε).trans (mul_le_mul_of_nonneg_right hε' (by linarith))
  have k2 : latMass h f ≤ A * latMass h f := le_mul_of_one_le_left m0 hA
  have k3 : 0 ≤ (1 - ε) * latGrad v := mul_nonneg (by linarith) g0
  linarith

/-! ### The decay away from `D` -/

/-- The decay beyond distance one from `D`, by the ground-state identity of §60.2 [ss:well:2]; the
rate `1 / 4` does not depend on the height of the barrier, §71.3 [ss:support:3]. -/
theorem ground_tail {h ε b d m a A : ℝ} (hh : 0 < h) (hd : 0 < d) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hm : 0 < m) (hmh : m * h ≤ 1) (hA : 1 ≤ A) (hmA : 16 * A ≤ m ^ 2) (ha : a ≤ A)
    {p : Site N} {U Y φ : Site N → ℝ}
    (hY : LatGauge h ε (boxSet p ⌊(d + 4) / h⌋₊) (latPot h b U) Y)
    (hφ : IsGround h (boxSet p ⌊(d + 4) / h⌋₊) (trialPot h b d m p U) a φ) :
    vecOn (unitVec h φ) (tball p ⌊(d + 1) / h⌋₊)ᶜ ≤ Real.sqrt 2 * Real.exp (-(m / 4)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊d / h⌋₊ = n := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊(d + 1) / h⌋₊ = k := ⟨_, rfl⟩
  rw [hk]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Site N → ℝ, ρ = fun x => h * max 0 ((torusDist x p : ℝ) - n) :=
    ⟨_, rfl⟩
  have hstep : ∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) → |ρ (x + e) - ρ x| ≤ h := fun x e he => by
    simp only [hρ]
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    refine mul_le_of_le_one_right hh.le ?_
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact trialState_step x p e he
  have key := trap_decay (h := h) (m := m) (a := a) (b := A) hh hm hmh hmA
    (D := boxSet p ⌊(d + 4) / h⌋₊) (I := {x | torusDist x p ≤ n}) (P := latPot h b U) (φ := φ)
    (ρ := ρ) hφ.supp (fun f hf => trialState_low hε hε' hA hY hf) ha
    (fun x hx => by
      have := hφ.eqn x hx
      unfold trialPot at this
      rw [hn] at this
      simpa only [Set.mem_ofPred_eq] using this)
    (fun x => by
      rw [hρ]
      exact mul_nonneg hh.le (le_max_left _ _))
    (fun x hx => by
      have : (torusDist x p : ℝ) ≤ n := by exact_mod_cast hx
      simp only [hρ]
      rw [max_eq_left (by linarith), mul_zero])
    (fun x => ⟨hstep x _ (Or.inl rfl), hstep x _ (Or.inr rfl)⟩)
  rw [hφ.norm, mul_one] at key
  have hout : ∀ x ∈ (tball p k)ᶜ, 1 ≤ ρ x := fun x hx => by
    have hx' : k < torusDist x p := by simpa [tball] using hx
    rw [← hk] at hx'
    have h1 : (d + 1) / h < torusDist x p := (Nat.floor_lt (by positivity)).1 hx'
    have h2 : (n : ℝ) ≤ d / h := hn ▸ Nat.floor_le (by positivity)
    rw [div_lt_iff₀ hh] at h1
    rw [le_div_iff₀ hh] at h2
    have h3 : 1 ≤ h * ((torusDist x p : ℝ) - n) := by linarith
    rw [hρ]
    exact h3.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le)
  have hsum : Real.exp (m / 2) * ∑ x ∈ (tball p k)ᶜ, ‖unitVec h φ x‖ ^ 2 ≤ 2 := by
    refine le_trans ?_ key
    unfold latMass
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (tball p k)ᶜ) fun x _ _ => by positivity)
    unfold unitVec
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : Real.exp (m / 2) ≤ Real.exp (m * ρ x / 4) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hout x hx) hm.le
      push_cast
      linarith
    calc Real.exp (m / 2) * (h * φ x) ^ 2 ≤ Real.exp (m * ρ x / 4) ^ 2 * (h * φ x) ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = _ := by ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : (Real.sqrt 2 * Real.exp (-(m / 4))) ^ 2 = 2 / Real.exp (m / 2) := by
    have e1 : Real.exp (-(m / 4)) ^ 2 = (Real.exp (m / 2))⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg, show -(m / 4) + -(m / 4) = -(m / 2) by ring]
    rw [mul_pow, Real.sq_sqrt zero_le_two, e1, ← div_eq_mul_inv]
  rw [e, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hsum

/-! ### The equation on the torus -/

/-- The matrix `K` for the zero field is `L_h + c_h` on real functions, (3.1) [gauge:units]. -/
private lemma trialState_free {h : ℝ} (hh : 0 < h) (g : Site N → ℝ) (x : Site N) :
    (scaledK 1 h 0 (0 : Site N → ℝ) *ᵥ fun y => (g y : ℂ)) x =
      ((latLap h g x + edgeShift h * g x : ℝ) : ℂ) := by
  have hop : (hopping N *ᵥ fun y => (g y : ℂ)) x = ((g (x + (1, 0)) + g (x - (1, 0)) +
      g (x + (0, 1)) + g (x - (0, 1)) : ℝ) : ℂ) := by
    simp only [hopping, mulVec, dotProduct, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    ring
  have hd : (Matrix.diagonal fun y : Site N => ((h * (0 : Site N → ℝ) y : ℝ) : ℂ)) = 0 := by
    simp
  simp only [scaledK, torusK, torusH, hd, add_zero, Complex.ofReal_one, one_smul,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, hop]
  have h0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  unfold latLap shiftedEdge invDisorder
  push_cast
  field_simp
  ring

/-- The trial vector solves the equation of the torus with the diagonal `W_z` at every site of `Λ`,
§71.4 [ss:support:4]. -/
theorem trial_transplant {h b d m z a : ℝ} (hh : 0 < h) {p : Site N} {U φ : Site N → ℝ}
    (hφ : IsGround h (boxSet p ⌊(d + 4) / h⌋₊) (trialPot h b d m p U) a φ) :
    ∑ x, ‖unitVec h φ x‖ ^ 2 = 1 ∧ ∀ x, torusDist x p ≤ ⌊(d + 4) / h⌋₊ →
      (gapK 1 h (trialDiag h b d m z p) U *ᵥ unitVec h φ) x =
        ((a + z : ℝ) : ℂ) * unitVec h φ x := by
  constructor
  · have := hφ.norm
    unfold latMass at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold unitVec
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · intro x hx
    have h1 := hφ.eqn x hx
    have h2 := trialState_free hh (fun y => h * φ y) x
    have h3 : latLap h (fun y => h * φ y) x = h * latLap h φ x := by
      unfold latLap
      ring
    have hv : unitVec h φ = fun y => ((h * φ y : ℝ) : ℂ) := by
      funext y
      simp only [unitVec]
    rw [gapK_eq 1 hh]
    unfold addDiag
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, hv, h2, h3, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_inj]
    unfold trialPot latPot at h1
    unfold trialDiag
    beta_reduce
    rw [ite_eq_left hx]
    linear_combination h * h1

/-! ### The trial state -/

/-- Two curves differ at a radius by at most their distance. -/
private lemma trialState_fn (F G : Curve) (t : ℝ) : |F.fn t - G.fn t| ≤ dist F G := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.val) (g := G.val) (ENNReal.ofReal t)

/-- The trial state of §71.3 [ss:support:3]. The square, the margin and `ε` depend on `r₁`, `r₂`
only; then the height `m` of the barrier, then the mesh. -/
theorem trial_state {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) : ∃ d α A ε M₀ : ℝ, 0 < d ∧ 0 < α ∧
    α < 1 / 8 ∧ 1 ≤ A ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < M₀ ∧ ∀ m : ℝ, M₀ ≤ m → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (N : ℕ) [NeZero N], 2 * (r₂ + d) + 3 ≤ N * h →
      ∀ (p : Site N) (b : ℝ) (U Y : Site N → ℝ),
        LatGauge h ε (boxSet p ⌊(d + 4) / h⌋₊) (latPot h b U) Y → ∀ a φ,
        IsGround h (boxSet p ⌊(d + 4) / h⌋₊) (trialPot h b d m p U) a φ →
          (-1 ≤ a ∧ a ≤ A) ∧ (torusCurve h (unitVec h φ)).fn r₁ ≤ 1 / 2 - 3 * α ∧
            1 / 2 + 3 * α ≤ (torusCurve h (unitVec h φ)).fn r₂ ∧
              vecOn (unitVec h φ) (tball p ⌊(d + 1) / h⌋₊)ᶜ ≤
                Real.sqrt 2 * Real.exp (-(m / 4)) := by
  have hr₂ := h₁.trans h₂
  obtain ⟨d, α', hd, hα', c1, c2⟩ := exists_box_side h₁ h₂
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = α' / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    positivity
  have hα8 : α < 1 / 8 := by linarith [sq_nonneg (cosMass (r₁ / d))]
  obtain ⟨A, ε₀, M₀, h₃, hA, hε₀, hε₀', hM₀, hh₃, H1⟩ :=
    trial_near hd (show 0 < (α / 4) ^ 2 by positivity)
  obtain ⟨h₄, hh₄, K1⟩ := boxState_curve hd h₁ (show 0 < α / 2 by positivity)
  obtain ⟨h₅, hh₅, K2⟩ := boxState_curve hd hr₂ (show 0 < α / 2 by positivity)
  refine ⟨d, α, A, ε₀, max M₀ (4 * A), hd, hα0, hα8, hA, hε₀, hε₀', lt_max_of_lt_left hM₀,
    fun m hm => ?_⟩
  have m1 : M₀ ≤ m := (le_max_left _ _).trans hm
  have m2 : 4 * A ≤ m := (le_max_right _ _).trans hm
  have m0 : 0 < m := by linarith
  refine ⟨min (min h₃ 1) (min (min h₄ h₅) (1 / m)),
    lt_min (lt_min hh₃ one_pos) (lt_min (lt_min hh₄ hh₅) (by positivity)), ?_⟩
  intro h hh hhh N _ hN p b U Y hY a φ hφ
  have i1 : h ≤ h₃ := hhh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have i2 : h ≤ 1 := hhh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have i3 : h ≤ h₄ :=
    hhh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have i4 : h ≤ h₅ :=
    hhh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have i5 : h ≤ 1 / m := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle : ⌊d / h⌋₊ ≤ ⌊(d + 4) / h⌋₊ := Nat.floor_le_floor (by gcongr; linarith)
  have hN' : 2 * (d + 1) + 1 ≤ N * h := by linarith
  obtain ⟨a1, a2, s, hs, near⟩ :=
    H1 h ε₀ m hh i1 hε₀.le le_rfl m1 N p _ hN' hle b U Y hY a φ hφ
  have hfit : 2 * ⌊d / h⌋₊ + 2 ≤ N := by
    have k1 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ d / h by positivity))
    have k2 : (2 * (⌊d / h⌋₊ : ℝ) + 2) * h ≤ N * h := by linarith
    exact_mod_cast le_of_mul_le_mul_right k2 hh
  obtain ⟨-, s2, -, -⟩ := boxState_spec hh p hfit
  obtain ⟨u, hu⟩ : ∃ u : Site N → ℂ, u = fun x => (boxState p ⌊d / h⌋₊ x : ℂ) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Site N → ℂ,
      u' = fun x => ((s * boxState p ⌊d / h⌋₊ x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have nu : ∀ x, ‖u' x‖ = ‖u x‖ := fun x => by
    simp only [hu, hu', Complex.norm_real, Real.norm_eq_abs, abs_mul, hs1, one_mul]
  have unit : ∑ x, ‖u' x‖ ^ 2 = 1 := by
    simp only [nu, hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact s2
  have unitf : ∑ x, ‖unitVec h φ x‖ ^ 2 = 1 := (trial_transplant (z := 0) hh hφ).1
  have hdist : dist (torusCurve h (unitVec h φ)) (torusCurve h u) ≤ α / 2 := by
    rw [← torusCurve_congr h nu]
    refine (torusCurve_dist hh unitf unit).trans ?_
    have e : ∑ y, ‖unitVec h φ y - u' y‖ ^ 2 =
        latMass h fun x => φ x - s * (h⁻¹ * boxState p ⌊d / h⌋₊ x) := by
      unfold latMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hu', unitVec]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have : h * (φ x - s * (h⁻¹ * boxState p ⌊d / h⌋₊ x)) =
          h * φ x - s * boxState p ⌊d / h⌋₊ x := by
        field_simp
      rw [← mul_pow, this]
    rw [e]
    have := Real.sqrt_le_sqrt near
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  have k1 := K1 h hh i3 N p (by linarith)
  have k2 := K2 h hh i4 N p (by linarith)
  rw [← hu] at k1 k2
  have q1 := abs_le.1 ((trialState_fn (torusCurve h (unitVec h φ)) (torusCurve h u) r₁).trans
    hdist)
  have q2 := abs_le.1 ((trialState_fn (torusCurve h (unitVec h φ)) (torusCurve h u) r₂).trans
    hdist)
  have j1 := (abs_le.1 k1).2
  have j2 := (abs_le.1 k2).1
  refine ⟨⟨a1, a2⟩, by linarith [q1.2], by linarith [q2.1], ?_⟩
  have mh : m * h ≤ 1 := by
    rw [le_div_iff₀ m0] at i5
    linarith
  have mA : 16 * A ≤ m ^ 2 := by
    have k3 : 4 * A * (4 * A) ≤ m * m := mul_le_mul m2 m2 (by linarith) m0.le
    have k4 : A ≤ A * A := le_mul_of_one_le_left (by linarith) hA
    linarith
  exact ground_tail hh hd hε₀.le hε₀' m0 mh hA mA a2 hY hφ

end AndersonEdge
