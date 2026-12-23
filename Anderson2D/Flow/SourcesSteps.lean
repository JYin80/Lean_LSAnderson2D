module

public import Anderson2D.Flow.SourceBlock

/-!
# Deterministic steps of the restricted sources

The deterministic steps behind (9.12) of §9.1.10: grid times and first violations, the sphere
tests under a change of thresholds, an a priori bound of the tested variables under the metric
comparison, the extension of net bounds to the full sphere by iteration, the source bounds from
the sphere tests, the root domain at a state reached by an alive step, and the count of the union
bound.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- Grid times are nonnegative. -/
theorem sourcesSteps_time_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- Before the first violation, no violation has occurred. -/
theorem sourcesSteps_lt_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) (j : ℕ)
    (h : j < firstBad bad jmax ω) : j < jmax ∧ ¬ bad j ω := by
  have hle := firstBad_le bad jmax ω
  refine ⟨by omega, fun hb => ?_⟩
  have := (firstBad_le_iff bad jmax ω j).2 (Or.inr ⟨j, le_rfl, by omega, hb⟩)
  omega

/-- The regularizer share `ρ` lies in `[0, 1]` when `R ≥ 0` and `κ ≥ 0`. -/
theorem sourcesSteps_srcRho_mem (d : RespData l) (κ : ℝ) (ξ : Site l → ℂ) (hR : 0 ≤ srcR d ξ)
    (hκ : 0 ≤ κ) : 0 ≤ srcRho d κ ξ ∧ srcRho d κ ξ ≤ 1 := by
  have hS : 0 ≤ κ * ∑ a, ‖ξ a‖ ^ 2 := mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold srcRho srcB
  exact ⟨div_nonneg hS (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The generator and the noise coefficients of `−F`. -/
theorem sourcesSteps_gen_neg (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun p' => ((-F p' : ℝ) : ℂ)) p = -gen γ (fun p' => ((F p' : ℝ) : ℂ)) p ∧
    ∀ x, noiseCoef γ (fun p' => ((-F p' : ℝ) : ℂ)) p x =
      -noiseCoef γ (fun p' => ((F p' : ℝ) : ℂ)) p x := by
  have e1 : (fun s => ((-F (p.1, s) : ℝ) : ℂ)) = -(fun s => ((F (p.1, s) : ℝ) : ℂ)) := by
    funext s
    simp
  have e2 : (fun Z => ((-F (Z, p.2) : ℝ) : ℂ)) = -(fun Z => ((F (Z, p.2) : ℝ) : ℂ)) := by
    funext Z
    simp
  refine ⟨?_, fun x => ?_⟩
  · change deriv (fun s => ((-F (p.1, s) : ℝ) : ℂ)) p.2 + ((remVar γ p.2 / 2 : ℝ) : ℂ) *
        ∑ j, iteratedFDeriv ℝ 2 (fun Z => ((-F (Z, p.2) : ℝ) : ℂ)) p.1
          (fun _ => Pi.single j 1) =
      -(deriv (fun s => ((F (p.1, s) : ℝ) : ℂ)) p.2 + ((remVar γ p.2 / 2 : ℝ) : ℂ) *
        ∑ j, iteratedFDeriv ℝ 2 (fun Z => ((F (Z, p.2) : ℝ) : ℂ)) p.1
          (fun _ => Pi.single j 1))
    rw [e1, e2, deriv.neg, iteratedFDeriv_neg_apply]
    simp only [neg_apply, Finset.sum_neg_distrib]
    ring
  · change (Real.sqrt (remVar γ p.2) : ℂ) *
        fderiv ℝ (fun Z => ((-F (Z, p.2) : ℝ) : ℂ)) p.1 (Pi.single x 1) =
      -((Real.sqrt (remVar γ p.2) : ℂ) *
        fderiv ℝ (fun Z => ((F (Z, p.2) : ℝ) : ℂ)) p.1 (Pi.single x 1))
    rw [e2, fderiv_neg]
    simp

/-- Joint caps of `−F` from those of `F`. -/
theorem sourcesSteps_jointCap_neg {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r K : ℝ}
    (h : JointCap F Z s r K) : JointCap (fun p => -F p) Z s r K := fun Z' s' h1 h2 => by
  obtain ⟨hc, hb⟩ := h Z' s' h1 h2
  refine ⟨hc.neg, fun i hi => ?_⟩
  have e : (fun p => -F p) = -F := rfl
  rw [e, iteratedFDeriv_neg_apply, norm_neg]
  exact hb i hi

/-- `pVol l ≥ 1`. -/
theorem sourcesSteps_pVol_ge (l : ℕ) [NeZero l] : 1 ≤ pVol l := by
  have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  unfold pVol
  linarith

/-- Grid times are monotone in the node index. -/
theorem sourcesSteps_time_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The regularizer is positive. -/
theorem sourcesSteps_kappa_pos (Cκ sr s : ℝ) : 0 < kappaReg Cκ sr s := by
  unfold kappaReg
  positivity

/-- A direction of unit regularized norm has `‖ξ‖₂² ≤ V` when `κ ≥ 1/V` (§9.1.10). -/
theorem sourcesSteps_unit_norm (d : RespData l) (κ V : ℝ) (ξ : Site l → ℂ) (hR : 0 ≤ srcR d ξ)
    (hκ : 0 < κ) (hκV : 1 ≤ κ * V) (hB : srcB d κ ξ = 1) : ∑ a, ‖ξ a‖ ^ 2 ≤ V := by
  unfold srcB at hB
  have hS : 0 ≤ ∑ a, ‖ξ a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- `κ_s ≥ 1/V` for `0 ≤ s_r`, `s ≤ p` and `C_κ ≥ 1/100` (§9.1.10). -/
theorem sourcesSteps_kappa_ge (l : ℕ) [NeZero l] (Cκ sr s : ℝ) (hC : 1 / 100 ≤ Cκ) (hsr : 0 ≤ sr)
    (hs : s ≤ pVol l) : 1 ≤ kappaReg Cκ sr s * (l : ℝ) ^ 2 := by
  have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV : 0 < (l : ℝ) ^ 2 := by positivity
  have hlog : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  unfold kappaReg pVol at *
  rw [← Real.exp_add, ← Real.exp_log hV, ← Real.exp_add]
  refine Real.one_le_exp (by nlinarith)

/-- The imaginary part is at most the modulus. -/
theorem sourcesSteps_im_le (a b : ℝ) : |b| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have := Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
  simpa using this

/-- The bracket rate is nonnegative for `γ ≥ 0`. -/
theorem sourcesSteps_bracket_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ)
    (Z : Site l → ℝ) (s : ℝ) (hγ : 0 ≤ γ) : 0 ≤ bracketAt H0 E γ Φ Z s := by
  unfold bracketAt remVar
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Grid times are at most the final time. -/
theorem sourcesSteps_time_le {n : ℕ} (g : GridNodes n) (k : ℕ) : gridTime g k ≤ gridTime g n := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (by omega))

/-- On the domain every mass `c_a = h y_a²` is positive. -/
theorem sourcesSteps_mass_pos {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    ∀ a, 0 < (stateData' H0 E γ (Z, s)).mass a := by
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hH hγ hp
  have hh : 0 < (stateData' H0 E γ (Z, s)).h := div_pos hβ hm
  exact fun a => mul_pos hh (pow_pos (hν.2.2 a) 2)


/-- Grid times increase strictly up to the last node. -/
theorem sourcesSteps_time_lt {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b := by
  unfold gridTime
  refine g.strictMono (Fin.mk_lt_mk.2 ?_)
  rw [Nat.min_eq_left (h.le.trans hb), Nat.min_eq_left hb]
  exact h

/-- Up to the last node, an order of node times is an order of node indices. -/
theorem sourcesSteps_le_of_time {n : ℕ} (g : GridNodes n) {a b : ℕ} (ha : a ≤ n)
    (h : gridTime g a ≤ gridTime g b) : a ≤ b := by
  by_contra hc
  have := sourcesSteps_time_lt g (not_le.1 hc) ha
  linarith

/-- The first violation comes no earlier than `j ≤ jmax` when no violation occurs before `j`. -/
theorem sourcesSteps_le_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) (j : ℕ)
    (hj : j ≤ jmax) (h : ∀ i < j, ¬ bad i ω) : j ≤ firstBad bad jmax ω := by
  by_contra hc
  have hlt : firstBad bad jmax ω < j := not_le.1 hc
  rcases (firstBad_le_iff bad jmax ω (firstBad bad jmax ω)).1 le_rfl with h1 | ⟨i, hi, -, hb⟩
  · omega
  · exact h i (by omega) hb

/-- The regularizer of §9.1.7 at a later time: `κ_s e^{−(s'−s)/100} = κ_{s'}`. -/
theorem sourcesSteps_kappa (Cκ sr s s' : ℝ) :
    kappaReg Cκ sr s * Real.exp (-(s' - s) / 100) = kappaReg Cκ sr s' := by
  unfold kappaReg
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The sphere tests of §9.1.10 pass to larger thresholds and to a smaller space. -/
theorem sourcesSteps_sphere_mono {d : RespData l} {κ : ℝ} {φ : Site l → ℝ} {m₀ : ℕ}
    {HN HF HA HN' HF' HA' : ℕ → ℝ} {V W : Submodule ℂ (Site l → ℂ)}
    (h : SphereTests d κ φ m₀ HN HF HA V)
    (hle : ∀ j ≤ m₀, HN j ≤ HN' j ∧ HF j ≤ HF' j ∧ HA j ≤ HA' j) (hW : W ≤ V) :
    SphereTests d κ φ m₀ HN' HF' HA' W := by
  intro ξ hξ hξ0 rev j hj
  obtain ⟨h1, h2, h3⟩ := h ξ (hW hξ) hξ0 rev j hj
  obtain ⟨e1, e2, e3⟩ := hle j hj
  refine ⟨fun hj1 => (h1 hj1).trans e1, h2.trans e2, fun η hη hη0 hj1 => ?_⟩
  obtain ⟨a1, a2⟩ := h3 η (hW hη) hη0 hj1
  exact ⟨a1.trans e3, a2.trans e3⟩

/-- The sphere tests of §9.1.10 at the thresholds `H + ε` for every `ε > 0` hold at `H`. -/
theorem sourcesSteps_sphere_eps {d : RespData l} {κ : ℝ} {φ : Site l → ℝ} {m₀ : ℕ}
    {HN HF HA : ℕ → ℝ} {V : Submodule ℂ (Site l → ℂ)}
    (h : ∀ ε : ℝ, 0 < ε → SphereTests d κ φ m₀ (fun j => HN j + ε) (fun j => HF j + ε)
      (fun j => HA j + ε) V) :
    SphereTests d κ φ m₀ HN HF HA V := by
  intro ξ hξ hξ0 rev j hj
  refine ⟨fun hj1 => le_of_forall_pos_le_add fun ε hε => (h ε hε ξ hξ hξ0 rev j hj).1 hj1,
    le_of_forall_pos_le_add fun ε hε => (h ε hε ξ hξ hξ0 rev j hj).2.1,
    fun η hη hη0 hj1 => ⟨le_of_forall_pos_le_add fun ε hε =>
      ((h ε hε ξ hξ hξ0 rev j hj).2.2 η hη hη0 hj1).1,
      le_of_forall_pos_le_add fun ε hε => ((h ε hε ξ hξ hξ0 rev j hj).2.2 η hη hη0 hj1).2⟩⟩

/-- The extension of net bounds to the full sphere of §9.1.10, iterated: if the extension turns
sphere tests at `C` into sphere tests at `h + 8rC` (`N_j/B`), `h + 16rC` (`F_j/B²`) and
`h + 8√2 rC` (`A_j/B_{η,ξ}`) with `r = 1/1000`, the net bounds are `h ≤ aH`, and some finite
bound `K` holds on the space, then the sphere tests hold at `bH` whenever `a + b/50 ≤ b`. -/
theorem sourcesSteps_boot {d : RespData l} {κ : ℝ} {φ : Site l → ℝ} {m₀ : ℕ}
    {V : Submodule ℂ (Site l → ℂ)} (HN HF HA hN hF hA : ℕ → ℝ) (a b K : ℝ) (hb : 0 ≤ b)
    (hab : a + b / 50 ≤ b) (hH : ∀ j, 0 ≤ HN j ∧ 0 ≤ HF j ∧ 0 ≤ HA j)
    (hh : ∀ j, hN j ≤ a * HN j ∧ hF j ≤ a * HF j ∧ hA j ≤ a * HA j)
    (hcap : SphereTests d κ φ m₀ (fun _ => K) (fun _ => K) (fun _ => K) V)
    (hext : ∀ CN CF CA : ℕ → ℝ, SphereTests d κ φ m₀ CN CF CA V →
      SphereTests d κ φ m₀ (fun j => hN j + 8 * (1 / 1000) * CN j)
        (fun j => hF j + 16 * (1 / 1000) * CF j)
        (fun j => hA j + 8 * Real.sqrt 2 * (1 / 1000) * CA j) V) :
    SphereTests d κ φ m₀ (fun j => b * HN j) (fun j => b * HF j) (fun j => b * HA j) V := by
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hKK : K ≤ K' := le_max_left _ _
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hstep : ∀ k : ℕ, SphereTests d κ φ m₀ (fun j => b * HN j + (1 / 50) ^ k * K')
      (fun j => b * HF j + (1 / 50) ^ k * K') (fun j => b * HA j + (1 / 50) ^ k * K') V := by
    intro k
    induction k with
    | zero =>
      refine sourcesSteps_sphere_mono hcap (fun j _ => ?_) le_rfl
      obtain ⟨h1, h2, h3⟩ := hH j
      have a1 := mul_nonneg hb h1
      have a2 := mul_nonneg hb h2
      have a3 := mul_nonneg hb h3
      simp only [pow_zero, one_mul]
      exact ⟨by linarith, by linarith, by linarith⟩
    | succ k ih =>
      refine sourcesSteps_sphere_mono (hext _ _ _ ih) (fun j _ => ?_) le_rfl
      obtain ⟨h1, h2, h3⟩ := hH j
      obtain ⟨g1, g2, g3⟩ := hh j
      have ht : 0 ≤ (1 / 50 : ℝ) ^ k * K' := by positivity
      have e : (1 / 50 : ℝ) ^ (k + 1) * K' = 1 / 50 * ((1 / 50) ^ k * K') := by ring
      have c1 := mul_le_mul_of_nonneg_right hab h1
      have c2 := mul_le_mul_of_nonneg_right hab h2
      have c3 := mul_le_mul_of_nonneg_right hab h3
      have d1 := mul_nonneg hb h1
      have d2 := mul_nonneg hb h2
      have d3 := mul_nonneg hb h3
      have f3 : Real.sqrt 2 * (b * HA j + (1 / 50) ^ k * K') ≤
          3 / 2 * (b * HA j + (1 / 50) ^ k * K') :=
        mul_le_mul_of_nonneg_right hs2 (by positivity)
      simp only [e]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine sourcesSteps_sphere_eps fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (K' + 1) by positivity)
    (show (1 / 50 : ℝ) < 1 by norm_num)
  have hkε : (1 / 50 : ℝ) ^ k * K' ≤ ε := by
    have hp : 0 ≤ (1 / 50 : ℝ) ^ k := by positivity
    have h1 : (1 / 50 : ℝ) ^ k * K' ≤ (1 / 50) ^ k * (K' + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    have h2 : (1 / 50 : ℝ) ^ k * (K' + 1) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at hk
    linarith
  exact sourcesSteps_sphere_mono (hstep k) (fun j _ => ⟨by linarith, by linarith, by linarith⟩)
    le_rfl

/-- Each entry of `Mξ` is at most `(∑_{x,y} |M_xy|)‖ξ‖₂`. -/
theorem sourcesSteps_mulVec_le (M : Matrix (Site l) (Site l) ℂ) (ξ : Site l → ℂ) (a : Site l) :
    ‖(M *ᵥ ξ) a‖ ≤ (∑ x, ∑ y, ‖M x y‖) * Real.sqrt (∑ b, ‖ξ b‖ ^ 2) := by
  have hξ : ∀ b, ‖ξ b‖ ≤ Real.sqrt (∑ b, ‖ξ b‖ ^ 2) := fun b =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b => ‖ξ b‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  calc ‖(M *ᵥ ξ) a‖ ≤ ∑ b, ‖M a b‖ * ‖ξ b‖ := by
        simp only [mulVec, dotProduct]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
    _ ≤ ∑ b, ‖M a b‖ * Real.sqrt (∑ b, ‖ξ b‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hξ b) (norm_nonneg _)
    _ = (∑ b, ‖M a b‖) * Real.sqrt (∑ b, ‖ξ b‖ ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (∑ x, ∑ y, ‖M x y‖) * Real.sqrt (∑ b, ‖ξ b‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => ∑ y, ‖M x y‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
          (Real.sqrt_nonneg _)

/-- The pairing `|η*Mξ|` is at most `|Λ| (∑_{x,y} |M_xy|)‖η‖₂‖ξ‖₂`. -/
theorem sourcesSteps_pair_le (M : Matrix (Site l) (Site l) ℂ) (η ξ : Site l → ℂ) :
    ‖star η ⬝ᵥ (M *ᵥ ξ)‖ ≤ (Fintype.card (Site l) : ℝ) * (∑ x, ∑ y, ‖M x y‖) *
      (Real.sqrt (∑ b, ‖η b‖ ^ 2) * Real.sqrt (∑ b, ‖ξ b‖ ^ 2)) := by
  have hη : ∀ b, ‖η b‖ ≤ Real.sqrt (∑ b, ‖η b‖ ^ 2) := fun b =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b => ‖η b‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  have hS0 : 0 ≤ ∑ x, ∑ y, ‖M x y‖ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖star η ⬝ᵥ (M *ᵥ ξ)‖ ≤ ∑ a, ‖η a‖ * ‖(M *ᵥ ξ) a‖ := by
        simp only [dotProduct]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ ∑ _a : Site l, Real.sqrt (∑ b, ‖η b‖ ^ 2) *
          ((∑ x, ∑ y, ‖M x y‖) * Real.sqrt (∑ b, ‖ξ b‖ ^ 2)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul (hη a) (sourcesSteps_mulVec_le M ξ a)
          (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (Fintype.card (Site l) : ℝ) * (∑ x, ∑ y, ‖M x y‖) *
          (Real.sqrt (∑ b, ‖η b‖ ^ 2) * Real.sqrt (∑ b, ‖ξ b‖ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- An a priori bound of the tested variables of §9.1.10 under the metric comparison: if
`R_{r'} ≥ 0`, `κ_{r'} > 0` and `B_s ≥ B_{r'}/2` on `V`, the variables `N_j/B`, `F_j/B²` and the
components of `A_j/B_{η,ξ}`, `j ≤ m₀`, are bounded on `V`. -/
theorem sourcesSteps_cap (dr d : RespData l) (κr κ : ℝ) (φ : Site l → ℝ) (m₀ : ℕ)
    (V : Submodule ℂ (Site l → ℂ)) (hR : ∀ ξ, 0 ≤ srcR dr ξ) (hκ : 0 < κr)
    (hBC : BlockComp dr d κr κ V) (hc : ∀ a, 0 ≤ d.mass a) :
    ∃ K : ℝ, SphereTests d κ φ m₀ (fun _ => K) (fun _ => K) (fun _ => K) V := by
  set w := lipW d φ with hw
  set Sm : ℕ → Bool → ℝ := fun j rev => ∑ x, ∑ y, ‖gj d w j rev x y‖ with hSm
  have hSm0 : ∀ j rev, 0 ≤ Sm j rev := fun j rev =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set S : ℝ := ∑ j ∈ Finset.range (m₀ + 1), (Sm j false + Sm j true) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => add_nonneg (hSm0 j false) (hSm0 j true)
  have hSle : ∀ j ≤ m₀, ∀ rev, Sm j rev ≤ S := by
    intro j hj rev
    have h1 := Finset.single_le_sum (f := fun j => Sm j false + Sm j true)
      (fun i _ => add_nonneg (hSm0 i false) (hSm0 i true))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have a1 := hSm0 j false
    have a2 := hSm0 j true
    cases rev <;> linarith
  set Y : ℝ := ∑ a, Real.sqrt (d.h * d.y a) with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hYa : ∀ a, Real.sqrt (d.h * d.y a) ≤ Y := fun a =>
    Finset.single_le_sum (f := fun a => Real.sqrt (d.h * d.y a)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ a)
  set L : ℝ := Y * S with hL
  have hL0 : 0 ≤ L := mul_nonneg hY0 hS0
  set cI : ℝ := ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) with hcI
  have hcI0 : 0 ≤ cI := Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hc a) _
  set card : ℝ := (Fintype.card (Site l) : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  -- the lower bound `B_s ≥ (κ_{r'}/2)‖ξ‖₂²` on `V`
  have hBlow : ∀ ξ ∈ V, κr / 2 * ∑ a, ‖ξ a‖ ^ 2 ≤ srcB d κ ξ := fun ξ hξ => by
    have h1 := (hBC ξ hξ).1
    have h2 := hR ξ
    unfold srcB at h1 ⊢
    linarith
  have hnrm : ∀ ξ : Site l → ℂ, ξ ≠ 0 → 0 < ∑ a, ‖ξ a‖ ^ 2 := fun ξ hξ => by
    obtain ⟨a, ha⟩ : ∃ a, ξ a ≠ 0 := by
      by_contra h
      exact hξ (funext fun a => not_not.1 fun h' => h ⟨a, h'⟩)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun a => ‖ξ a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  -- the entries of `z_j`
  have hz : ∀ j ≤ m₀, ∀ rev (ξ : Site l → ℂ) a,
      ‖zj d w j rev ξ a‖ ≤ L * Real.sqrt (∑ b, ‖ξ b‖ ^ 2) := by
    intro j hj rev ξ a
    have h1 := sourcesSteps_mulVec_le (gj d w j rev) ξ a
    have h2 : (∑ x, ∑ y, ‖gj d w j rev x y‖) ≤ S := hSle j hj rev
    have hs := Real.sqrt_nonneg (∑ b, ‖ξ b‖ ^ 2)
    unfold zj
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (d.h * d.y a) * ‖(gj d w j rev *ᵥ ξ) a‖ ≤
        Y * (S * Real.sqrt (∑ b, ‖ξ b‖ ^ 2)) :=
          mul_le_mul (hYa a) (h1.trans (mul_le_mul_of_nonneg_right h2 hs)) (norm_nonneg _) hY0
      _ = L * Real.sqrt (∑ b, ‖ξ b‖ ^ 2) := by rw [hL]; ring
  refine ⟨2 * card * L ^ 2 / κr + 4 * cI * L ^ 4 / κr ^ 2 + 2 * card * S / κr, ?_⟩
  have t1 : 0 ≤ 2 * card * L ^ 2 / κr := by positivity
  have t2 : 0 ≤ 4 * cI * L ^ 4 / κr ^ 2 := by positivity
  have t3 : 0 ≤ 2 * card * S / κr := by positivity
  intro ξ hξ hξ0 rev j hj
  set n2 := ∑ a, ‖ξ a‖ ^ 2 with hn2
  have hn2p := hnrm ξ hξ0
  have hBl := hBlow ξ hξ
  have hBp : 0 < srcB d κ ξ := lt_of_lt_of_le (by positivity) hBl
  have hsq : Real.sqrt n2 ^ 2 = n2 := Real.sq_sqrt hn2p.le
  refine ⟨fun _ => ?_, ?_, fun η hη hη0 hj1 => ?_⟩
  · -- `N_j/B`
    have hN : sqSum (zj d w j rev ξ) ≤ card * (L ^ 2 * n2) := by
      unfold sqSum
      calc ∑ x, ‖zj d w j rev ξ x‖ ^ 2 ≤ ∑ _x : Site l, L ^ 2 * n2 :=
            Finset.sum_le_sum fun x _ => by
              have h := hz j hj rev ξ x
              calc ‖zj d w j rev ξ x‖ ^ 2 ≤ (L * Real.sqrt n2) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) h 2
                _ = L ^ 2 * n2 := by rw [mul_pow, hsq]
        _ = card * (L ^ 2 * n2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : normN d κ φ j rev ξ ≤ 2 * card * L ^ 2 / κr := by
      unfold normN
      rw [div_le_iff₀ hBp]
      calc sqSum (zj d (lipW d φ) j rev ξ) ≤ card * (L ^ 2 * n2) := hN
        _ = 2 * card * L ^ 2 / κr * (κr / 2 * n2) := by field_simp
        _ ≤ 2 * card * L ^ 2 / κr * srcB d κ ξ := mul_le_mul_of_nonneg_left hBl t1
    linarith
  · -- `F_j/B²`
    have hW : wNorm 4 d.mass (zj d w j rev ξ) ^ 4 ≤ cI * (L ^ 4 * n2 ^ 2) := by
      have hsum0 : 0 ≤ ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖zj d w j rev ξ a‖ ^ (4 : ℝ) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
          (Real.rpow_nonneg (norm_nonneg _) _)
      have e : wNorm 4 d.mass (zj d w j rev ξ) ^ 4 =
          ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖zj d w j rev ξ a‖ ^ (4 : ℝ) := by
        unfold wNorm
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsum0]
        norm_num
      rw [e, hcI, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (hc a) _)
      have h := hz j hj rev ξ a
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc ‖zj d w j rev ξ a‖ ^ 4 ≤ (L * Real.sqrt n2) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
        _ = L ^ 4 * n2 ^ 2 := by
            rw [mul_pow, show Real.sqrt n2 ^ 4 = (Real.sqrt n2 ^ 2) ^ 2 by ring, hsq]
    have : normF d κ φ j rev ξ ≤ 4 * cI * L ^ 4 / κr ^ 2 := by
      unfold normF
      rw [div_le_iff₀ (by positivity)]
      have hBl2 : (κr / 2 * n2) ^ 2 ≤ srcB d κ ξ ^ 2 := pow_le_pow_left₀ (by positivity) hBl 2
      calc wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4 ≤ cI * (L ^ 4 * n2 ^ 2) := hW
        _ = 4 * cI * L ^ 4 / κr ^ 2 * (κr / 2 * n2) ^ 2 := by field_simp; ring
        _ ≤ 4 * cI * L ^ 4 / κr ^ 2 * srcB d κ ξ ^ 2 := mul_le_mul_of_nonneg_left hBl2 t2
    linarith
  · -- the components of `A_j/B_{η,ξ}`
    have hm2p := hnrm η hη0
    have hBlη := hBlow η hη
    have hBpη : 0 < srcB d κ η := lt_of_lt_of_le (by positivity) hBlη
    set m2 := ∑ a, ‖η a‖ ^ 2 with hm2
    have hs : (κr / 2) * (Real.sqrt m2 * Real.sqrt n2) ≤
        Real.sqrt (srcB d κ η * srcB d κ ξ) := by
      rw [← Real.sqrt_mul hm2p.le, show κr / 2 = Real.sqrt ((κr / 2) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul hBlη hBl (by positivity) hBpη.le
      nlinarith
    have hpos : 0 < Real.sqrt m2 * Real.sqrt n2 := mul_pos (Real.sqrt_pos.2 hm2p)
      (Real.sqrt_pos.2 hn2p)
    have hden : 0 < Real.sqrt (srcB d κ η * srcB d κ ξ) := lt_of_lt_of_le (by positivity) hs
    have hA : ‖normA d κ φ j rev η ξ‖ ≤ 2 * card * S / κr := by
      unfold normA
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, div_le_iff₀ hden]
      have hp := sourcesSteps_pair_le (gj d w j rev) η ξ
      have h2 : (∑ x, ∑ y, ‖gj d w j rev x y‖) ≤ S := hSle j hj rev
      calc ‖star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)‖ ≤
          card * S * (Real.sqrt m2 * Real.sqrt n2) :=
            hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcard0)
              hpos.le)
        _ = 2 * card * S / κr * ((κr / 2) * (Real.sqrt m2 * Real.sqrt n2)) := by field_simp
        _ ≤ 2 * card * S / κr * Real.sqrt (srcB d κ η * srcB d κ ξ) :=
            mul_le_mul_of_nonneg_left hs t3
    have h1 := Complex.abs_re_le_norm (normA d κ φ j rev η ξ)
    have h2 := Complex.abs_im_le_norm (normA d κ φ j rev η ξ)
    exact ⟨by linarith, by linarith⟩

/-- The source bounds (9.12) at one state from the sphere tests of §9.1.10 with
`H^A ≡ 1`: with `B > 0` on the nonzero vectors of `V` and `N_0/B ≤ H^N_0`, the constants are
`C_j = √H^N_j + (H^F_j)^{1/4} + √2`. -/
theorem sourcesSteps_bounds (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m₀ : ℕ)
    (V : Submodule ℂ (Site l → ℂ)) (HN HF : ℕ → ℝ) (hHN : ∀ j, 0 ≤ HN j) (hHF : ∀ j, 0 ≤ HF j)
    (hST : SphereTests d κ φ m₀ HN HF (fun _ => 1) V)
    (hB : ∀ ξ ∈ V, ξ ≠ 0 → 0 < srcB d κ ξ)
    (hN0 : ∀ ξ ∈ V, ξ ≠ 0 → ∀ rev, normN d κ φ 0 rev ξ ≤ HN 0) (hc : ∀ a, 0 ≤ d.mass a) :
    SourceBounds d κ φ m₀ (fun j => Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + Real.sqrt 2) V := by
  have hC : ∀ j, Real.sqrt 2 ≤ Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + Real.sqrt 2 := fun j => by
    have := Real.sqrt_nonneg (HN j)
    have := Real.rpow_nonneg (hHF j) (1 / 4 : ℝ)
    linarith
  have hC0 : ∀ j, 0 ≤ Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + Real.sqrt 2 := fun j =>
    (Real.sqrt_nonneg 2).trans (hC j)
  intro ξ hξ rev
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hz : ∀ j, zj d (lipW d φ) j rev 0 = 0 := fun j => by
      funext x
      simp [zj]
    have hB0 : srcB d κ 0 = 0 := by simp [srcB, srcR]
    refine ⟨fun j _ => ?_, fun η _ j _ _ => ?_⟩
    · rw [hz, hB0]
      simp [sqSum, wNorm]
    · simp [hB0]
  · have hBξ := hB ξ hξ hξ0
    refine ⟨fun j hj => ?_, fun η hη j h1 h2 => ?_⟩
    · have hNj : sqSum (zj d (lipW d φ) j rev ξ) ≤ HN j * srcB d κ ξ := by
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · have := hN0 ξ hξ hξ0 rev
          unfold normN at this
          rwa [div_le_iff₀ hBξ] at this
        · have := (hST ξ hξ hξ0 rev j hj).1 hj1
          unfold normN at this
          rwa [div_le_iff₀ hBξ] at this
      have hFj : wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4 ≤ HF j * srcB d κ ξ ^ 2 := by
        have := (hST ξ hξ hξ0 rev j hj).2.1
        unfold normF at this
        rwa [div_le_iff₀ (by positivity)] at this
      have e1 : Real.sqrt (sqSum (zj d (lipW d φ) j rev ξ)) ≤
          Real.sqrt (HN j) * Real.sqrt (srcB d κ ξ) := by
        rw [← Real.sqrt_mul (hHN j)]
        exact Real.sqrt_le_sqrt hNj
      have e2 : wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ≤
          HF j ^ (1 / 4 : ℝ) * Real.sqrt (srcB d κ ξ) := by
        have hW0 : 0 ≤ wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) :=
          Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
            (Real.rpow_nonneg (norm_nonneg _) _)) _
        have hR0 : 0 ≤ HF j ^ (1 / 4 : ℝ) * Real.sqrt (srcB d κ ξ) :=
          mul_nonneg (Real.rpow_nonneg (hHF j) _) (Real.sqrt_nonneg _)
        refine le_of_pow_le_pow_left₀ four_ne_zero hR0 ?_
        have e : (HF j ^ (1 / 4 : ℝ) * Real.sqrt (srcB d κ ξ)) ^ 4 = HF j * srcB d κ ξ ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (HF j ^ (1 / 4 : ℝ)), ← Real.rpow_mul (hHF j),
            show Real.sqrt (srcB d κ ξ) ^ 4 = (Real.sqrt (srcB d κ ξ) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hBξ.le]
          norm_num
        rw [e]
        exact hFj
      have hs := Real.sqrt_nonneg (srcB d κ ξ)
      have hs2 := Real.sqrt_nonneg 2
      calc Real.sqrt (sqSum (zj d (lipW d φ) j rev ξ)) + wNorm 4 d.mass (zj d (lipW d φ) j rev ξ)
          ≤ Real.sqrt (HN j) * Real.sqrt (srcB d κ ξ) +
              HF j ^ (1 / 4 : ℝ) * Real.sqrt (srcB d κ ξ) := add_le_add e1 e2
        _ ≤ (Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + Real.sqrt 2) * Real.sqrt (srcB d κ ξ) := by
            nlinarith
    · by_cases hη0 : η = 0
      · subst hη0
        have : srcB d κ 0 = 0 := by simp [srcB, srcR]
        simp [this]
      · have hBη := hB η hη hη0
        obtain ⟨a1, a2⟩ := (hST ξ hξ hξ0 rev j h2).2.2 η hη hη0 h1
        set s := Real.sqrt (srcB d κ η * srcB d κ ξ) with hsdef
        have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hBη hBξ)
        have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        have hA : star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ) = normA d κ φ j rev η ξ * (s : ℂ) := by
          unfold normA
          rw [div_mul_cancel₀ _ hsC]
        have hnA : ‖normA d κ φ j rev η ξ‖ ≤ Real.sqrt 2 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          refine Real.sqrt_le_sqrt ?_
          have b1 := abs_le.1 a1
          have b2 := abs_le.1 a2
          nlinarith
        rw [hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact mul_le_mul (hnA.trans (hC j)) le_rfl hs.le (hC0 j)

/-- One grid step: `0 ≤ s_{k+1} − s_k ≤ δ_g` and `v_k ≤ s_{k+1} − s_k` for `0 < γ ≤ 1`. -/
theorem sourcesSteps_step {n : ℕ} (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ g.mesh ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := by
  have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun j =>
    sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ j))
  by_cases hk : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left hk.le]
      rfl
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rfl
    have hsv : g.stepVarN γ k = remVar γ (g.time (Fin.castSucc ⟨k, hk⟩)) -
        remVar γ (g.time (Fin.succ ⟨k, hk⟩)) := by
      simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
    rw [e1, e2, hsv]
    set a := g.time (Fin.castSucc ⟨k, hk⟩)
    set b := g.time (Fin.succ ⟨k, hk⟩)
    have hab : a ≤ b := g.strictMono.monotone (Fin.castSucc_le_succ _)
    have ha : 0 ≤ a := by
      rw [← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    refine ⟨sub_nonneg.2 hab, ?_, ?_⟩
    · unfold GridNodes.mesh
      exact le_ciSup (f := fun j : Fin n => g.time j.succ - g.time j.castSucc)
        (Set.finite_range _).bddAbove ⟨k, hk⟩
    have hu1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hu0 : 0 < Real.exp (-a) := Real.exp_pos _
    have hw : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have hw0 : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hexp : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    unfold remVar
    rw [hexp]
    have h1 : γ * Real.exp (-a) ≤ 1 := by nlinarith
    have h2 : γ * Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 - Real.exp (-(b - a)) := by
      nlinarith
    nlinarith
  · have hk' : n ≤ k := not_lt.1 hk
    have e : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime, Nat.min_eq_right hk', Nat.min_eq_right (hk'.trans (Nat.le_succ k))]
    rw [e, sub_self]
    refine ⟨le_rfl, hmesh0, ?_⟩
    simp [GridNodes.stepVarN, hk]

open scoped Classical in
/-- The frozen state is alive at `j + 1` only after a step from `j` that was taken: alive and
inside the guard at `j`, every draw at most `x`, and the increment `√v · w`. -/
theorem sourcesSteps_alive_succ {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (h : (r.st ω (j + 1)).1 = true) :
    (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      (∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x) ∧
      (r.st ω (j + 1)).2 =
        (r.st ω j).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • drawAt ω (r.k₀ + j) := by
  have e : r.st ω (j + 1) =
      if (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
          ∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x then
        (true, (r.st ω j).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • drawAt ω (r.k₀ + j))
      else (false, (r.st ω j).2) := rfl
  rw [e] at h ⊢
  split_ifs at h ⊢ with hc
  exact ⟨hc.1, hc.2.1, hc.2.2, rfl⟩

/-- The state reached by an alive step lies in the root domain (§9.1.3): the step from a guard
point has size at most `√v x` in `Z` and at most the mesh in time, inside the continuation radius
of the root field for `A_F ≥ A_F⁰` and `N_g ≥ N₀`. -/
theorem sourcesSteps_dom (q aH : ℝ) (hq : 0 ≤ q ∧ q < 1) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      ∀ ω j, (r.st ω (j + 1)).1 = true →
        ((r.st ω (j + 1)).2, r.t (j + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
  obtain ⟨c, hc, a₀, hcont⟩ := rootField_continuation' q hq.2 aH
  refine ⟨max a₀ 0 + 2, fun AF hAF => ⟨max 1 (1 / c), ?_⟩⟩
  intro l _ n Ωs _ r Ng D hsz hE hq' hbase hBM hT ω j hj
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, hx1, -, hxN⟩ := hsz
  obtain ⟨-, hguard, hdraw, hstep⟩ := sourcesSteps_alive_succ r ω j hj
  set Z := (r.st ω j).2 with hZ
  set s := gridTime r.g (r.k₀ + j) with hs
  have hcp : CappedPt (r.H0 ω) r.E r.γ q ((l : ℝ) ^ 2) Z s := by
    have := derivCaps_guard_capped r ω (r.k₀ + j) Z hguard
    rwa [hq'] at this
  obtain ⟨hmem, hgap, hfcap⟩ := hcp
  obtain ⟨ν', q', hroot⟩ := hmem
  have hfe := (rootField_eq' (p := (Z, s)) (hbase.2 ω) hroot hγ).2
  have hgr : IsGappedRoot (respHam' (r.H0 ω) Z) r.E (remVar r.γ s) q
      (rootField' (r.H0 ω) r.E r.γ (Z, s)) := by
    refine ⟨?_, hq.1, hq.2, hgap⟩
    rw [hfe]
    exact hroot.1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := by nlinarith
  have hV0 : 0 < V := by linarith
  have hs0 : 0 ≤ s := sourcesSteps_time_nonneg _ _
  have hsV : s ≤ 1 + Real.log V := (sourcesSteps_time_le _ _).trans hT
  have hNg1 : 1 ≤ Ng := (le_max_left _ _).trans hN0
  have hNg0 : 0 < Ng := by linarith
  have hcN : 1 / c ≤ Ng := (le_max_right _ _).trans hN0
  set A0 := max a₀ 0 with hA0def
  have hA0 : 0 ≤ A0 := le_max_right _ _
  have ha0 : a₀ ≤ A0 := le_max_left _ _
  have hexp : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → Ng ^ e₁ ≤ Ng ^ e₂ := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le hNg1 h
  obtain ⟨hΔ0, hΔm, hv⟩ := sourcesSteps_step r.g r.γ hγ hγ1 (r.k₀ + j)
  have hΔN : gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) ≤
      Ng ^ (-(2 * AF + 36)) := hΔm.trans hmesh
  -- the radius `c V^{−a₀}` is at least `N_g^{−(a₀⁺ + 1)}`
  have hr : Ng ^ (-(A0 + 1)) ≤ c * V ^ (-a₀) := by
    have h1 : Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := by
      rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
    have h2 : Ng ^ (-A0) ≤ V ^ (-A0) := Real.rpow_le_rpow_of_nonpos hV0 hlN (by linarith)
    have h3 : V ^ (-A0) ≤ V ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h4 : Ng⁻¹ ≤ c := by
      rw [div_le_iff₀ hc] at hcN
      rw [inv_le_iff_one_le_mul₀ hNg0]
      linarith
    calc Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := h1
      _ ≤ V ^ (-a₀) * c := mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
      _ = c * V ^ (-a₀) := mul_comm _ _
  have hΔr : gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) ≤ c * V ^ (-a₀) :=
    hΔN.trans ((hexp _ _ (by linarith)).trans hr)
  have hρr : Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) * r.x ≤ c * V ^ (-a₀) := by
    have hx0 : 0 < r.x := by linarith
    have hxs : r.x ≤ Ng ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hxN
    have hvs : Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) ≤ Ng ^ (-(AF + 18)) := by
      calc Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) ≤ Real.sqrt (Ng ^ (-(2 * AF + 36))) :=
            Real.sqrt_le_sqrt (hv.trans hΔN)
        _ = Ng ^ (-(AF + 18)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNg0.le]
            ring_nf
    calc Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) * r.x ≤ Ng ^ (-(AF + 18)) * Ng ^ (1 / 2 : ℝ) :=
          mul_le_mul hvs hxs hx0.le (by positivity)
      _ = Ng ^ (-(AF + 18) + 1 / 2) := (Real.rpow_add hNg0 _ _).symm
      _ ≤ Ng ^ (-(A0 + 1)) := hexp _ _ (by linarith)
      _ ≤ c * V ^ (-a₀) := hr
  have hZ' : ‖(r.st ω (j + 1)).2 - Z‖ ≤ c * V ^ (-a₀) := by
    rw [hstep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hρr
    exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun y => by
      rw [Real.norm_eq_abs]
      exact hdraw y
  have hs' : |r.t (j + 1) - s| ≤ c * V ^ (-a₀) := by
    have e : r.t (j + 1) = gridTime r.g (r.k₀ + j + 1) := by
      simp only [Run.t, Nat.add_assoc]
    rw [e, abs_of_nonneg hΔ0]
    exact hΔr
  exact (hcont l (r.H0 ω) r.E r.γ V s Z _ (hBM ω) hE hγ hγ1 hV1 hγV le_rfl hs0 hsV hgr hfcap
    _ _ hZ' hs').1

/-- The union bound over a finite family: if each event has conditional probability at most
`c` given `B`, the union has at most `N c` for `N ≥` the number of events. -/
theorem sourcesSteps_union {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] (μ : Measure Ω)
    (S : X → Set Ω) (B : Set Ω) (c N : ℝ) (hc : 0 ≤ c) (hN : (Fintype.card X : ℝ) ≤ N)
    (h : ∀ x, μ (S x) ≤ ENNReal.ofReal c * μ B) :
    μ (⋃ x, S x) ≤ ENNReal.ofReal (N * c) * μ B := by
  refine (measure_iUnion_fintype_le μ S).trans ((Finset.sum_le_sum fun x _ => h x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN hc)

/-- The union bound for two events. -/
theorem sourcesSteps_union2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S T B : Set Ω)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : μ S ≤ ENNReal.ofReal a * μ B)
    (hT : μ T ≤ ENNReal.ofReal b * μ B) : μ (S ∪ T) ≤ ENNReal.ofReal (a + b) * μ B := by
  refine (measure_union_le S T).trans ((add_le_add hS hT).trans_eq ?_)
  rw [ENNReal.ofReal_add ha hb, add_mul]

/-- The count of the union bound of §9.1.10: at most `V^A` spaces, `K + 1 ≤ p + 1`
blocks, `12(m + 1)M²` block tests and `M` oscillation tests per block, each of probability at most
`2e^{−c𝔪}`, with `M² ≤ e^{c𝔪/5}`, `(A + D + 1)p ≤ c𝔪/3`, `p ≤ 𝔪` and `2000(m + 1) ≤ c²𝔪`, give
at most `V^{−D}`. -/
theorem sourcesSteps_count (cst y V p A D m K Mb card eB eO : ℝ) (hcst : 0 < cst) (hV : 1 ≤ V)
    (hD : 0 < D) (hA : 0 ≤ A) (hm : 0 ≤ m) (hlogV : Real.log V ≤ p) (hp1 : 1 ≤ p) (hpy : p ≤ y)
    (h1 : (A + D + 1) * p ≤ cst * y / 3) (h2 : 2000 * (m + 1) ≤ cst ^ 2 * y)
    (hcard : card ≤ V ^ A) (hK : 0 ≤ K) (hKp : K ≤ p) (hMb1 : 1 ≤ Mb)
    (hMb : Mb ^ 2 ≤ Real.exp (cst * y / 5)) (heB0 : 0 ≤ eB) (heB : eB ≤ 2 * Real.exp (-(cst * y)))
    (heO0 : 0 ≤ eO) (heO : eO ≤ 2 * Real.exp (-(cst * y))) :
    card * ((K + 1) * (12 * (m + 1) * Mb ^ 2 * eB + Mb * eO)) ≤ V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 ≤ Real.log V := Real.log_nonneg hV
  set e := 2 * Real.exp (-(cst * y)) with he
  have he0 : 0 ≤ e := by positivity
  have hMbMb : Mb ≤ Mb ^ 2 := by nlinarith
  -- the count per space
  have hc1 : (K + 1) * (12 * (m + 1) * Mb ^ 2 * eB + Mb * eO) ≤
      2 * y * (13 * (m + 1) * Mb ^ 2 * e) := by
    have a1 : 12 * (m + 1) * Mb ^ 2 * eB ≤ 12 * (m + 1) * Mb ^ 2 * e :=
      mul_le_mul_of_nonneg_left heB (by positivity)
    have a2 : Mb * eO ≤ Mb ^ 2 * e := mul_le_mul hMbMb heO heO0 (by positivity)
    have a3 : (m + 1) * Mb ^ 2 * e ≥ Mb ^ 2 * e := by nlinarith [mul_nonneg (sq_nonneg Mb) he0]
    have a4 : K + 1 ≤ 2 * y := by linarith
    have a5 : 0 ≤ 12 * (m + 1) * Mb ^ 2 * eB + Mb * eO := by positivity
    calc (K + 1) * (12 * (m + 1) * Mb ^ 2 * eB + Mb * eO) ≤
        2 * y * (12 * (m + 1) * Mb ^ 2 * eB + Mb * eO) := mul_le_mul_of_nonneg_right a4 a5
      _ ≤ 2 * y * (13 * (m + 1) * Mb ^ 2 * e) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  -- `52(m + 1)y ≤ e^{2c𝔪/5}`
  have hq : 52 * (m + 1) * y ≤ Real.exp (2 * cst * y / 5) := by
    have hz : 0 ≤ 2 * cst * y / 5 := by positivity
    have := Real.quadratic_le_exp_of_nonneg hz
    have h3 : (2 * cst * y / 5) ^ 2 / 2 = 2 / 25 * (cst ^ 2 * y) * y := by ring
    have h4 : 52 * (m + 1) * y ≤ 2 / 25 * (cst ^ 2 * y) * y := by nlinarith
    nlinarith
  have hexpA : V ^ A = Real.exp (Real.log V * A) := Real.rpow_def_of_pos hV0 A
  have hexpD : V ^ (-D) = Real.exp (Real.log V * -D) := Real.rpow_def_of_pos hV0 (-D)
  have hAD : Real.log V * A + Real.log V * D ≤ cst * y / 3 := by
    have : (A + D) * Real.log V ≤ (A + D + 1) * p :=
      mul_le_mul (by linarith) hlogV hlog0 (by linarith)
    nlinarith
  calc card * ((K + 1) * (12 * (m + 1) * Mb ^ 2 * eB + Mb * eO))
      ≤ V ^ A * (2 * y * (13 * (m + 1) * Mb ^ 2 * e)) :=
        mul_le_mul hcard hc1 (by positivity) (by positivity)
    _ = Real.exp (Real.log V * A) * (52 * (m + 1) * y) * Mb ^ 2 * Real.exp (-(cst * y)) := by
        rw [hexpA, he]
        ring
    _ ≤ Real.exp (Real.log V * A) * Real.exp (2 * cst * y / 5) * Real.exp (cst * y / 5) *
          Real.exp (-(cst * y)) := by
        gcongr
    _ = Real.exp (Real.log V * A + 2 * cst * y / 5 + cst * y / 5 + -(cst * y)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (Real.log V * -D) := Real.exp_le_exp.2 (by nlinarith)
    _ = V ^ (-D) := hexpD.symm

/-- The node time at `min k n` is the node time at `k`. -/
theorem sourcesSteps_time_min {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g (min k n) = gridTime g k := by
  unfold gridTime
  congr 2
  exact min_eq_left (min_le_right k n)

/-- `B_s(ξ) = R_s(ξ) + κ‖ξ‖₂² > 0` for `ξ ≠ 0` when `R_s(ξ) ≥ 0` and `κ > 0`. -/
theorem sourcesSteps_B_pos {d : RespData l} {κ : ℝ} {ξ : Site l → ℂ} (hR : 0 ≤ srcR d ξ)
    (hκ : 0 < κ) (hξ : ξ ≠ 0) : 0 < srcB d κ ξ := by
  obtain ⟨a, ha⟩ : ∃ a, ξ a ≠ 0 := by
    by_contra h
    exact hξ (funext fun a => not_not.1 fun h' => h ⟨a, h'⟩)
  have h1 : 0 < ‖ξ a‖ ^ 2 := by positivity
  have h2 : ‖ξ a‖ ^ 2 ≤ ∑ b, ‖ξ b‖ ^ 2 := Finset.single_le_sum (f := fun b => ‖ξ b‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  unfold srcB
  nlinarith

/-- The thresholds of the block tests of §9.1.10: `1/8 + (3/8)e^{−x/5} + 3/200` is at most
`103/200` for `x ≥ 0` and at most `181/400` for `x ≥ 1`. -/
theorem sourcesSteps_cc (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 1 / 8 + 3 / 8 * Real.exp (-x / 5) + 3 / 200 ∧
      1 / 8 + 3 / 8 * Real.exp (-x / 5) + 3 / 200 ≤ 103 / 200 ∧
      (1 ≤ x → 1 / 8 + 3 / 8 * Real.exp (-x / 5) + 3 / 200 ≤ 181 / 400) := by
  have h0 := Real.exp_pos (-x / 5)
  have h1 : Real.exp (-x / 5) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨by positivity, by linarith, fun hx1 => ?_⟩
  have h2 : Real.exp (-x / 5) ≤ Real.exp (-(1 / 5)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(1 / 5)) * Real.exp (1 / 5) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := Real.add_one_le_exp (1 / 5 : ℝ)
  have h5 := Real.exp_pos (-(1 / 5 : ℝ))
  have h6 : Real.exp (-(1 / 5)) ≤ 5 / 6 := by nlinarith
  linarith

/-- The oscillation threshold of `R` (§9.1.10): `2C_R√γ x + 1/250 + 1/N_g ≤ 1/100` for
`x ≤ 1`, `γ ≤ (1000C_R)^{−2}` and `1/N_g ≤ γ ≤ 1/1000`. -/
theorem sourcesSteps_osc (CR γ Ng x : ℝ) (hCR : 0 < CR) (hγ : 0 < γ)
    (hγR : γ ≤ (1000 * CR)⁻¹ ^ 2) (hx1 : x ≤ 1) (hNg : 1 / Ng ≤ γ)
    (hγk : γ ≤ 1 / 1000) : 2 * CR * Real.sqrt γ * x + 1 / 250 + 1 / Ng ≤ 1 / 100 := by
  have hs : Real.sqrt γ ≤ (1000 * CR)⁻¹ := by
    calc Real.sqrt γ ≤ Real.sqrt ((1000 * CR)⁻¹ ^ 2) := Real.sqrt_le_sqrt hγR
      _ = (1000 * CR)⁻¹ := Real.sqrt_sq (by positivity)
  have h1 : 2 * CR * Real.sqrt γ ≤ 1 / 500 := by
    calc 2 * CR * Real.sqrt γ ≤ 2 * CR * (1000 * CR)⁻¹ :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 / 500 := by field_simp; ring
  have h2 : 0 ≤ 2 * CR * Real.sqrt γ := by positivity
  have h3 : 2 * CR * Real.sqrt γ * x ≤ 2 * CR * Real.sqrt γ := by nlinarith
  linarith

/-- `e^{−2} ≤ 1/2` and `e^{−4} ≤ 1/2`. -/
theorem sourcesSteps_exp_small : Real.exp (-2) ≤ 1 / 2 ∧ Real.exp (-4) ≤ 1 / 2 := by
  have h2 := Real.add_one_le_exp (2 : ℝ)
  have e : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    simp
  have h0 := Real.exp_pos (-2)
  have h4 : Real.exp (-4) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by norm_num)
  constructor <;> nlinarith

/-- The net count of §9.1.10: `M = (4001²)^{c𝔪/200}` satisfies `1 ≤ M` and
`M² ≤ e^{c𝔪/5}`, `𝔪 = 1/γ`. -/
theorem sourcesSteps_Mb (cst γ : ℝ) (hcst : 0 < cst) (hγ : 0 < γ) :
    1 ≤ ((4001 : ℝ) ^ 2) ^ (cst / 200 / γ) ∧
      (((4001 : ℝ) ^ 2) ^ (cst / 200 / γ)) ^ 2 ≤ Real.exp (cst * (1 / γ) / 5) := by
  have hb : (1 : ℝ) ≤ 4001 ^ 2 := by norm_num
  refine ⟨Real.one_le_rpow hb (by positivity), ?_⟩
  have hlog : Real.log 4001 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h2]
    calc (4001 : ℝ) ≤ 2.7182818283 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h1.le 9
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_natCast_mul, Real.exp_le_exp, Real.log_pow]
  have hc : 0 ≤ cst / γ := by positivity
  have e : ((2 : ℕ) : ℝ) * ((2 : ℕ) * Real.log 4001 * (cst / 200 / γ)) =
      Real.log 4001 / 50 * (cst / γ) := by
    push_cast
    ring
  have e2 : cst * (1 / γ) / 5 = 1 / 5 * (cst / γ) := by ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_right (by linarith) hc

/-- The off-probability of a block test (§9.1.10): `2e^{−ε²/(4C_H)/γ} ≤ 2e^{−c/γ}` for
`ε = 1/200` and `c ≤ 1/(160000C_H)`. -/
theorem sourcesSteps_eB (CH γ cst : ℝ) (hCH : 0 < CH) (hγ : 0 < γ)
    (hcst : cst ≤ 1 / (160000 * CH)) :
    2 * Real.exp (-((1 / 200) ^ 2 / (4 * CH)) / γ) ≤ 2 * Real.exp (-(cst * (1 / γ))) := by
  have e : (1 / 200 : ℝ) ^ 2 / (4 * CH) = 1 / (160000 * CH) := by
    field_simp
    ring
  have h : cst * (1 / γ) ≤ (1 / 200) ^ 2 / (4 * CH) / γ := by
    rw [e, mul_one_div]
    exact div_le_div_of_nonneg_right hcst hγ.le
  have h2 : -((1 / 200) ^ 2 / (4 * CH)) / γ = -((1 / 200) ^ 2 / (4 * CH) / γ) := neg_div _ _
  rw [h2]
  gcongr

/-- The off-probability of the oscillation test of `R` (§9.1.10):
`2e^{−λ²/(4(K_bγ(L+1) + 1/N_g))} ≤ 2e^{−c/γ}` for `λ = 1/250`, `K_b = 4C_R`, `L = 1`,
`1/N_g ≤ γ` and `c ≤ 1/(250000(8C_R + 1))`. -/
theorem sourcesSteps_eO (CR γ Ng cst : ℝ) (hCR : 0 < CR) (hγ : 0 < γ) (hNg : 0 < Ng)
    (hNγ : 1 / Ng ≤ γ) (hcst : cst ≤ 1 / (250000 * (8 * CR + 1))) :
    2 * Real.exp (-((1 / 250) ^ 2) / (4 * (4 * CR * γ * (1 + 1) + 1 / Ng))) ≤
      2 * Real.exp (-(cst * (1 / γ))) := by
  have hden : 0 < 4 * (4 * CR * γ * (1 + 1) + 1 / Ng) := by positivity
  have hden2 : 4 * (4 * CR * γ * (1 + 1) + 1 / Ng) ≤ 4 * (8 * CR + 1) * γ := by nlinarith
  have h1 : cst * (1 / γ) ≤ (1 / 250) ^ 2 / (4 * (8 * CR + 1) * γ) := by
    have e : (1 / 250 : ℝ) ^ 2 / (4 * (8 * CR + 1) * γ) = 1 / (250000 * (8 * CR + 1)) / γ := by
      field_simp
      ring
    rw [e, mul_one_div]
    exact div_le_div_of_nonneg_right hcst hγ.le
  have h2 : (1 / 250 : ℝ) ^ 2 / (4 * (8 * CR + 1) * γ) ≤
      (1 / 250) ^ 2 / (4 * (4 * CR * γ * (1 + 1) + 1 / Ng)) :=
    div_le_div_of_nonneg_left (by positivity) hden hden2
  have h3 : -((1 / 250 : ℝ) ^ 2) / (4 * (4 * CR * γ * (1 + 1) + 1 / Ng)) =
      -((1 / 250) ^ 2 / (4 * (4 * CR * γ * (1 + 1) + 1 / Ng))) := neg_div _ _
  rw [h3]
  gcongr
  linarith

/-- The union bound of §9.1.10 over spaces `v`, blocks `m ≤ K`, pairs of net points with
`(j, rev, k)`, and net points: with at most `M` net points per space, each block-test event of
conditional probability at most `e_B` and each oscillation event at most `e_O`, the union has at
most `|ι|(K + 1)(12(m₀ + 1)M²e_B + Me_O)`. -/
theorem sourcesSteps_union4 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (K m₀ : ℕ) (Mn : ι → ℕ)
    (EB : ∀ v, Fin (K + 1) → (Fin (Mn v) × Fin (Mn v)) × (Fin (m₀ + 1) × Bool × Fin 6) → Set Ω)
    (EO : ∀ v, Fin (K + 1) → Fin (Mn v) → Set Ω) (B : Set Ω) (Mb eB eO : ℝ) (hMb0 : 0 ≤ Mb)
    (hMb : ∀ v, (Mn v : ℝ) ≤ Mb) (heB : 0 ≤ eB) (heO : 0 ≤ eO)
    (hB : ∀ v m x, μ (EB v m x) ≤ ENNReal.ofReal eB * μ B)
    (hO : ∀ v m p, μ (EO v m p) ≤ ENNReal.ofReal eO * μ B) :
    μ (⋃ v, ⋃ m, ((⋃ x, EB v m x) ∪ ⋃ p, EO v m p)) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) *
        ((K + 1) * (12 * (m₀ + 1) * Mb ^ 2 * eB + Mb * eO))) * μ B := by
  have ha : 0 ≤ 12 * ((m₀ : ℝ) + 1) * Mb ^ 2 * eB := by positivity
  have hb : 0 ≤ Mb * eO := mul_nonneg hMb0 heO
  refine sourcesSteps_union μ _ B _ _ (by positivity) le_rfl fun v => ?_
  refine sourcesSteps_union μ _ B _ _ (by positivity) (by simp) fun m => ?_
  refine sourcesSteps_union2 μ _ _ B _ _ ha hb ?_ ?_
  · refine sourcesSteps_union μ _ B eB _ heB ?_ (hB v m)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have h1 := hMb v
    have h0 : (0 : ℝ) ≤ Mn v := Nat.cast_nonneg _
    have h2 : (Mn v : ℝ) * Mn v ≤ Mb ^ 2 := by nlinarith
    have h3 : (0 : ℝ) ≤ m₀ + 1 := by positivity
    nlinarith
  · exact sourcesSteps_union μ _ B eO _ heO (by simpa using hMb v) (hO v m)

end Anderson2D.Flow
