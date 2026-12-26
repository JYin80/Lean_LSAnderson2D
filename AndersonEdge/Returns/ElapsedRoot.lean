module

public import AndersonEdge.Returns.PatchBlocks
public import Anderson2D.Return.AfterJump

/-!
# The root after a return in elapsed time (§§25.6, 42.3)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Facts of one state -/

section State

variable {l : ℕ} [NeZero l]

/-- A change is real symmetric. -/
private lemma elapsedRoot_rs {Δ : Matrix (Site l) (Site l) ℂ} {K X : ℝ} (h : FormChange Δ K X) :
    RealSym Δ := by
  obtain ⟨Z, B, rfl, -, hB⟩ := h
  refine transferSquares_rs_add ⟨?_, fun x z => ?_⟩ hB.real
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x
    simp
  · rw [diagonal_apply]
    split_ifs <;> simp

/-- The change of one component is real symmetric. -/
private lemma elapsedRoot_rs_patch {Δ : Matrix (Site l) (Site l) ℂ} {S : Finset (Site l)} {K X : ℝ}
    (h : PatchChange Δ S K X) : RealSym Δ := by
  obtain ⟨-, Z, B, e, h1, h2, -⟩ := h
  exact elapsedRoot_rs ⟨Z, B, e, h1, h2⟩

/-- The native operator is real symmetric. -/
private lemma elapsedRoot_rs_native {H : Matrix (Site l) (Site l) ℂ} {K X : ℝ}
    (h : FormChange (H - hopping l) K X) : RealSym H := by
  have := transferSquares_rs_add (Probe.realSym_hopping (l := l)) (elapsedRoot_rs h)
  rwa [add_sub_cancel] at this

/-- The entries beyond the distance `e^{7t/4}ℓ`, from the decay with the slope `e^{−9t/8}`. -/
private lemma elapsedRoot_far {d : RespData l} {t X : ℝ} {k : ℕ} (hm : 1 ≤ d.m)
    (hβ : d.β = Real.exp (-(t + X)) / d.m) (ht : 32 * (k : ℝ) + 144 ≤ t) {a b : Site l} {g : ℝ}
    (hab : Real.exp (7 * t / 4) < d.rho a b)
    (hg : g ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist a b))) :
    g ≤ 2 * Real.exp (Real.exp t) ^ 3 / Real.exp (Real.exp t) ^ (4 * k + 20) := by
  have hm0 : 0 < d.m := by linarith
  have hh : 0 < d.h := by rw [RespData.h, hβ]; positivity
  have hℓ := ellOf_elapsed d hm0 hβ
  have hdist : (torusDist a b : ℝ) = d.rho a b * ellOf d := by
    rw [RespData.rho, ellOf]
    have := (Real.sqrt_pos.2 hh).ne'
    field_simp
  have h1 : Real.exp (9 * t / 8) ≤
      Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist a b := by
    rw [hdist, hℓ]
    have h2 : Real.exp (9 * t / 8) = Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) *
        (Real.exp (7 * t / 4) * (1 * Real.exp ((t + X) / 2))) := by
      rw [one_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h2]
    have h5 : 0 ≤ d.rho a b := (Real.exp_pos _).le.trans hab.le
    gcongr
  have hT := Real.add_one_le_exp t
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (4 * (k : ℝ) + 19) * Real.exp t ≤ Real.exp (9 * t / 8) := by
    have h4 : Real.exp (9 * t / 8) = Real.exp (t / 8) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos t).le
    linarith [Real.add_one_le_exp (t / 8)]
  refine hg.trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_div_assoc 2, ← Real.exp_sub,
    ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_pos _).le one_le_two)
  push_cast
  linarith

/-- The scales of §25.6 at the elapsed time `t`, with `Ω = exp(e^t)`: `𝔪 ≤ e^t`, `l ≤ Ω`, `β ≤ 1`,
`y ≥ e^{−t}`, `c ≥ Ω^{−5}`, `ℓ ≥ 1` and `e^{−2τt}/2 ≥ 1/(2Ω)`. -/
private lemma elapsedRoot_scales (d : RespData l) {t X α τ : ℝ} (hm1 : 1 ≤ d.m)
    (hlog : Real.log (Real.exp 1 * d.m) ≤ α * t) (hα : α ≤ 1 / 2) (ht : 0 ≤ t)
    (hX0 : 0 ≤ X) (hX : X ≤ Real.exp (t / 2))
    (hvol : Real.log ((l : ℝ) ^ 2) ≤ Real.exp (t / 2))
    (hβT : d.β = Real.exp (-(t + X)) / d.m) (hy : ∀ a, 0 < d.y a)
    (hcap : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * t)) (hτ0 : 0 ≤ τ) (hτ2 : 2 * τ ≤ 1) :
    t + 1 ≤ Real.exp t ∧ 1 ≤ Real.exp t ∧ Real.exp t ≤ Real.exp (Real.exp t) ∧
    d.m ≤ Real.exp t ∧ (l : ℝ) ≤ Real.exp (Real.exp t) ∧
    (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp t) ^ 2 ∧ d.β ≤ 1 ∧
    (∀ a, 1 / Real.exp t ≤ d.y a) ∧ (∀ a, d.β * d.y a ≤ Real.exp (Real.exp t)) ∧ d.h ≤ 1 ∧
    (∀ a, 1 / Real.exp (Real.exp t) ^ 5 ≤ d.mass a) ∧ 1 ≤ ellOf d ∧
    1 / (2 * Real.exp (Real.exp t)) ≤ Real.exp (-(2 * τ * t)) / 2 ∧
    Real.exp (-(2 * τ * t)) / 2 ≤ 1 ∧
    Real.exp (-Real.exp (2 * t)) = Real.exp (-Real.exp t ^ 2) := by
  have hm : 0 < d.m := by linarith
  have hαt : α * t ≤ t / 2 := by
    have := mul_le_mul_of_nonneg_right hα ht
    linarith
  have hlm : Real.log d.m ≤ t / 2 := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp] at hlog
    linarith
  have hTX : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hX1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hXΩ : Real.exp t ≤ Real.exp (Real.exp t) := by
    linarith [Real.add_one_le_exp (Real.exp t)]
  have hmh : d.m ≤ Real.exp (t / 2) := by
    calc d.m = Real.exp (Real.log d.m) := (Real.exp_log hm).symm
      _ ≤ _ := Real.exp_le_exp.2 hlm
  have hmX : d.m ≤ Real.exp t := hmh.trans (Real.exp_le_exp.2 (by linarith))
  have hee : Real.exp (t / 2) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  have hlΩ : (l : ℝ) ≤ Real.exp (Real.exp t) := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    calc (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      _ = Real.exp (Real.log ((l : ℝ) ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 (hvol.trans hee)
  have hcard : (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp t) ^ 2 := by
    have : Fintype.card (Site l) = l * l := by simp [Fintype.card_prod, ZMod.card]
    rw [this]
    push_cast
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hβ1 : d.β ≤ 1 := by
    rw [hβT, div_le_one hm]
    have : Real.exp (-(t + X)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hyU : ∀ a, d.y a ≤ Real.exp t := fun a => by
    have h1 := hcap a
    have h2 : 0 < 1 / d.y a := one_div_pos.2 (hy a)
    have h3 := Complex.im_le_norm (d.ν a)
    have h4 : Real.exp (α * t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    change (d.ν a).im ≤ _
    linarith
  have hyh : ∀ a, Real.exp (-(t / 2)) ≤ d.y a := fun a => by
    have h1 : 1 / d.y a ≤ Real.exp (t / 2) := by
      have := hcap a
      have h4 : Real.exp (α * t) ≤ Real.exp (t / 2) := Real.exp_le_exp.2 hαt
      linarith [norm_nonneg (d.ν a)]
    rw [Real.exp_neg]
    refine (inv_le_comm₀ (hy a) (Real.exp_pos _)).1 ?_
    rwa [← one_div]
  have hyL : ∀ a, 1 / Real.exp t ≤ d.y a := fun a => by
    refine le_trans ?_ (hyh a)
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hRy : ∀ a, d.β * d.y a ≤ Real.exp (Real.exp t) := fun a =>
    le_trans (mul_le_of_le_one_left (hy a).le hβ1) ((hyU a).trans hXΩ)
  have hh : 0 < d.h := div_pos hβ hm
  have hh1 : d.h ≤ 1 := by
    rw [RespData.h, div_le_one hm]
    linarith
  have hhl : Real.exp (-(t + X)) * Real.exp (-t) ≤ d.h := by
    have h2 : d.m * d.m ≤ Real.exp t := by
      have := mul_le_mul hmh hmh hm.le (Real.exp_pos _).le
      rwa [← Real.exp_add, add_halves] at this
    rw [RespData.h, hβT, div_div, Real.exp_neg t, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hm hm) h2
  have hcl : ∀ a, 1 / Real.exp (Real.exp t) ^ 5 ≤ d.mass a := fun a => by
    have h2 : Real.exp (-t) ≤ d.y a ^ 2 := by
      have := pow_le_pow_left₀ (Real.exp_pos _).le (hyh a) 2
      rw [sq (Real.exp _), ← Real.exp_add] at this
      rwa [show -t = -(t / 2) + -(t / 2) by ring]
    have h3 : Real.exp (-(t + X)) * Real.exp (-t) * Real.exp (-t) ≤ d.h * d.y a ^ 2 :=
      mul_le_mul hhl h2 (Real.exp_pos _).le hh.le
    refine le_trans ?_ h3
    rw [one_div, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have hℓ1 : 1 ≤ ellOf d := by
    unfold ellOf
    rw [le_div_iff₀ (Real.sqrt_pos.2 hh), one_mul]
    calc Real.sqrt d.h ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh1
      _ = 1 := Real.sqrt_one
  have hτt : 2 * τ * t ≤ t := mul_le_of_le_one_left ht hτ2
  have hylL : 1 / (2 * Real.exp (Real.exp t)) ≤ Real.exp (-(2 * τ * t)) / 2 := by
    have h1 : Real.exp (-Real.exp t) ≤ Real.exp (-(2 * τ * t)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, ← one_div] at h1
    have : 1 / (2 * Real.exp (Real.exp t)) = 1 / Real.exp (Real.exp t) / 2 := by
      rw [div_div, mul_comm]
    rw [this]
    linarith
  have hyl1 : Real.exp (-(2 * τ * t)) / 2 ≤ 1 := by
    have : Real.exp (-(2 * τ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg (mul_nonneg zero_le_two hτ0) ht
      linarith)
    linarith
  have hεX : Real.exp (-Real.exp (2 * t)) = Real.exp (-Real.exp t ^ 2) := by
    rw [sq, ← Real.exp_add, two_mul]
  exact ⟨hTX, hX1, hXΩ, hmX, hlΩ, hcard, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX⟩

/-- The identity of Ward for the pencil of a real symmetric matrix: `β ∑_a Im ν_a |G_za|²` equals
`Im G_zz`. -/
private lemma elapsedRoot_ward {M : Matrix (Site l) (Site l) ℂ} {E β : ℝ} {ν : Site l → ℂ}
    (hM : RealSym M) (hβ : 0 < β) (hy : ∀ a, 0 < (ν a).im) (z : Site l) :
    β * ∑ a, (ν a).im * ‖(fieldPencil M E β ν)⁻¹ z a‖ ^ 2 =
      ((fieldPencil M E β ν)⁻¹ z z).im := by
  have hdet : IsUnit (fieldPencil M E β ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hM.1 hβ hy)
  have hs := transferSquares_G_symm (E := E) (β := β) (ν := ν) hM
  set G := (fieldPencil M E β ν)⁻¹ with hG
  have hsym : ∀ a, G a z = G z a := fun a => congrFun (congrFun hs z) a
  set g : Site l → ℂ := fun a => G a z with hg
  have hPg : fieldPencil M E β ν *ᵥ g = Pi.single z 1 := by
    have h1 : g = G *ᵥ Pi.single z 1 := by
      rw [mulVec_single_one]
      rfl
    rw [h1, mulVec_mulVec, hG, mul_nonsing_inv _ hdet, one_mulVec]
  have h0 : (star g ⬝ᵥ (M *ᵥ g)).im = 0 := hM.1.im_star_dotProduct_mulVec_self g
  have h1 : star g ⬝ᵥ (fieldPencil M E β ν *ᵥ g) = star (G z z) := by
    rw [hPg, dotProduct_single_one]
    rfl
  have h2 : star g ⬝ᵥ (fieldPencil M E β ν *ᵥ g) = star g ⬝ᵥ (M *ᵥ g) -
      ∑ a, ((E : ℂ) + (β : ℂ) * ν a) * ((‖g a‖ ^ 2 : ℝ) : ℂ) := by
    have e : fieldPencil M E β ν *ᵥ g =
        M *ᵥ g - fun a => ((E : ℂ) + (β : ℂ) * ν a) * g a := by
      rw [root_pencil_eq, sub_mulVec]
      congr 1
      funext a
      rw [mulVec_diagonal]
    rw [e, dotProduct_sub]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.ofReal_pow, ← Complex.mul_conj', starRingEnd_apply]
    ring
  have h3 : (∑ a, ((E : ℂ) + (β : ℂ) * ν a) * ((‖g a‖ ^ 2 : ℝ) : ℂ)).im =
      β * ∑ a, (ν a).im * ‖G z a‖ ^ 2 := by
    rw [Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.im_mul_ofReal, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      hg, mul_assoc]
    simp only [hsym]
  have h4 := congrArg Complex.im (h1.symm.trans h2)
  rw [Complex.sub_im, h0, h3, zero_sub] at h4
  have h5 : (star (G z z)).im = -(G z z).im := Complex.conj_im _
  linarith

end State

/-! ### The form comparison -/

section Form

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- §25.6, the form comparison at one restored root with error `e`, from the grid bound of
`K^# − K`, the bound of `Q^# − Q` and the cell change of `√c`. -/
private lemma elapsedRoot_form {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    {cg : CellGrid l} {κm κp chi q Hn e : ℝ} {k : ℕ} (hk : 120 ≤ k) (hκm : 0 < κm)
    (hκp : 0 ≤ κp) (hchi : 0 < chi) (hH : RealSym H) (hΔr : RealSym Δall)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hcomp : cg.Comparable κm κp (ellOf d))
    (hmass : ∀ I, cg.cellMass d.mass I ≤ chi) (hq : 0 ≤ q) (hq1 : q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (hJ : d.J 0 + d.J (2 * (4 * k)) ≤ Hn)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (he2 : e ≤ (1 - q) / 2) {ν' : Site l → ℂ}
    (hν' : IsPositiveRoot (H + Δall) E d.β ν')
    (hKgrid : GridNormLe cg (((k : ℝ) + 10) / 2) (kMat (restored H Δall E d ν') - kMat d) e)
    (hQop : OpNormLe (analyticQ (restored H Δall E d ν').G (restored H Δall E d ν').β -
      analyticQ d.G d.β) e)
    (hmassc : ∀ I, ∑ a ∈ Probe.cellSet cg I,
      (Real.sqrt ((restored H Δall E d ν').mass a) - Real.sqrt (d.mass a)) ^ 2 ≤ e ^ 2)
    (f : Site l → ℝ) :
    |f ⬝ᵥ ((restored H Δall E d ν').Lap *ᵥ f) -
        cg.jumpMap d.mass (restored H Δall E d ν').mass f ⬝ᵥ
          (d.Lap *ᵥ cg.jumpMap d.mass (restored H Δall E d ν').mass f)| ≤
      e * (16 + 64 * (Real.sqrt chi + 1 +
          (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) +
        32 * (Real.sqrt chi + 1 +
          (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) ^ 2) *
        cg.form (restored H Δall E d ν').mass f := by
  set ds := restored H Δall E d ν' with hds
  have hc₀ : 0 < κm / (2 * (κm + κp + 1)) := by positivity
  have hBK0 : 0 ≤ (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := by
    positivity
  have hA0 : 0 ≤ Real.sqrt chi + 1 := by positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hy' : ∀ a, 0 < ds.y a := hν'.2.2
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hGs' : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  -- the Markov rows of `d` and of the restored state
  obtain ⟨-, -, -, -, -, hmk, -⟩ := resp_markov hH.1 hH.2 d hm hβ hroot hG ⟨hq, hq1⟩ hQ
  have hQ' : OpNormLe (analyticQ ds.G ds.β) ((1 + q) / 2) := by
    have h := rootFixed_op_add he0 hq hQop hQ
    rw [sub_add_cancel] at h
    exact rootFixed_op_mono (add_nonneg he0 hq) (by linarith) h
  obtain ⟨-, -, -, -, -, hmk', -⟩ := resp_markov hHΔ.1 hHΔ.2 ds hm hβ hν' rfl
    (q := (1 + q) / 2) ⟨by linarith, by linarith⟩ hQ'
  -- the block bounds at the decay `p_{IJ} = (1 + dist_grid(I, J))^{−65}`
  have hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * (kMat ds - kMat d) *
      projOn (Probe.cellSet cg J)) (e * rootFixed_P cg 65 I J) := fun I J => by
    refine rootFixed_op_mono (by positivity) ?_ (hKgrid I J)
    have h0 : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
    have h1 : (1 + (cellDist cg I J : ℝ)) ^ (65 : ℕ) ≤
        (1 + (cellDist cg I J : ℝ)) ^ (((k : ℝ) + 10) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (120 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    unfold rootFixed_P
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left he0 (by positivity) h1
  have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
    rw [show 8 * k = 2 * (4 * k) by ring]
    exact hJ
  have hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) *
        Real.sqrt (chi * Hn) * rootFixed_P cg 65 I J) := fun I J => by
    have h := rootCorrect_ref_block d cg hm hβ hy hGs hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      hmass (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0 (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0) h
  -- the cell masses
  have hcm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ chi := fun I => by
    have := hmass I
    unfold CellGrid.cellMass at this
    rwa [← Finset.sum_filter] at this
  have hsq : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I =>
    (hcm I).trans (by nlinarith [Real.sq_sqrt hchi.le, Real.sqrt_nonneg chi])
  have hdm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x = ∑ x ∈ Probe.cellSet cg I,
      Real.sqrt (d.mass x) ^ 2 := fun I =>
    Finset.sum_congr rfl fun x _ => (Real.sq_sqrt (by
      have := hy x
      unfold RespData.mass
      have : 0 < d.h := div_pos hβ hm
      positivity)).symm
  have hsq' : ∀ I, ∑ x ∈ Probe.cellSet cg I, ds.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I => by
    have hmink := transferForm_mink (Probe.cellSet cg I) (fun x => Real.sqrt (d.mass x))
      (fun x => Real.sqrt (ds.mass x) - Real.sqrt (d.mass x)) (A := Real.sqrt chi)
      (B := e) (Real.sqrt_nonneg _) he0
      (by rw [← hdm I]; exact (hcm I).trans (Real.sq_sqrt hchi.le).symm.le) (hmassc I)
    have hmass' : ∀ x, 0 < ds.mass x := fun x => by
      have := hy' x
      unfold RespData.mass
      have : 0 < ds.h := div_pos hβ hm
      positivity
    have e1 : ∑ x ∈ Probe.cellSet cg I, ds.mass x = ∑ x ∈ Probe.cellSet cg I,
        (Real.sqrt (d.mass x) + (Real.sqrt (ds.mass x) - Real.sqrt (d.mass x))) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [add_sub_cancel, Real.sq_sqrt (hmass' x).le]
    rw [e1]
    refine hmink.trans ?_
    have := Real.sqrt_nonneg chi
    nlinarith
  have hcore := transferForm_core d ds cg hm hβ rfl rfl hy hy' hGs hGs' hmk hmk'
    (transferForm_surj cg.cx hcomp.1) (transferForm_surj cg.cy hcomp.2) hox hoy
    e (Real.sqrt chi + 1)
    ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) he0 hA0 hBK0 hΔ hK
    hsq hsq' hmassc f
  refine hcore.trans (le_of_eq ?_)
  ring

end Form

/-! ### The root correction -/

section Correction

open Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and every passage of the root correction in one declaration
/-- §25.6 and §42.3, the root correction with (25.11) [eq:G105]: the unique positive root of the
restored matrix, the conclusions with `ρ = κ/𝔪` and the cap `e^{7τt}`, and the grid bound of
`K(G(v d_*)) − K` on the whole segment `0 ≤ v ≤ 1`. -/
private theorem elapsedRoot_correct {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      rootCorrect_Concl H Δall E d cg k q C κ τ t ρ₀ ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' → ∀ v ∈ Set.Icc (0 : ℝ) 1,
        GridNormLe cg (((k : ℝ) + 10) / 2) (kMat ⟨d.m, d.β, gField d (gB d Δall)
          (fun x => (v : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))), d.ν⟩ - kMat d)
          (C * (κ / d.m)) := by
  obtain ⟨Cj, Cgeo, hCjg, hTP⟩ := elapsed_patch hF.grid hF.mass
  have hk := hF.order
  have hS1 := hF.sources_one
  have hq := hF.gap.1
  have hq1 := hF.gap.2
  have hHn := hF.moments
  obtain ⟨C₁₀, hC₁₀, hTPA⟩ := hTP hF
  obtain ⟨C₂, hC₂, hag⟩ := frozen_agree hF
  have hκm := hF.grid.1
  have hκp : 0 ≤ κp := by linarith [hF.grid.2]
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set a₁ : ℝ := 1 / (3 * K₀ ^ (k + 10)) with ha
  have ha0 : 0 < a₁ := by positivity
  set Y : ℝ := ((k + 10 + 15 : ℕ) : ℝ) + |Real.log a₁| + 1 with hY
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ ((k + 10 + 15 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [abs_nonneg (Real.log a₁)]
  set C₀ : ℝ := C₁₀ + C₂ + Y with hC₀def
  have hC₀1 : 1 ≤ C₀ := by linarith
  refine ⟨C₀, hC₀1, fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hP⟩ := hTPA An hAn
  have hchi : 0 < chi := lt_of_lt_of_le hF.mass.1 hF.mass.2
  have he8 : 8 ≤ k + 10 := by omega
  set c₀ : ℝ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set BK : ℝ := (2 / c₀) ^ (8 * k) * Real.sqrt (chi * Hn) with hBK
  have hBK0 : 0 < BK := by positivity
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set A₁ : ℝ := C₁ + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set D₄ : ℝ := Cj 4 * (1 + S 4) ^ (2 * 4 + 6) with hD₄
  have hD₄0 : 0 ≤ D₄ := by
    have := (hCjg 4).1
    have := hS1 4
    positivity
  set Dc : ℝ := Real.sqrt 2 * D₄ / c₀ ^ 4 + 1 with hDc
  have hDc0 : 0 < Dc := by positivity
  set Zc : ℝ := 2 ^ (k + 10) * 32 with hZc
  have hZc0 : 0 < Zc := by positivity
  set B' : ℝ := BK + A₁ with hB'
  set εd : ℝ := min 1 ((1 - q) / (448 * BK)) with hεd
  have hεd0 : 0 < εd := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεd1 : εd ≤ 1 := min_le_left _ _
  have hεq : 112 * εd * BK ≤ (1 - q) / 4 := by
    have h1 : εd ≤ (1 - q) / (448 * BK) := min_le_right _ _
    have h2 : 112 * εd * BK ≤ 112 * ((1 - q) / (448 * BK)) * BK := by gcongr
    refine h2.trans (le_of_eq ?_)
    field_simp
    norm_num
  set Kst : ℝ := 2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1 with hKst
  have hKst0 : 0 < Kst := by
    have : 0 < 1 - q := by linarith
    positivity
  have hball : 4 / εd ^ 3 * A₁ ≤ (1 - q) / 2 * Kst := by
    rw [hKst]
    have : 0 < 1 - q := by linarith
    have e1 : (1 - q) / 2 * (2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1) =
        4 / εd ^ 3 * A₁ + (1 - q) / 2 := by field_simp
    rw [e1]
    linarith
  set Csq : ℝ := 2 / κm + (2 * κp / κm + 2) / ρ₀ with hCsq
  have hCsq0 : 0 ≤ Csq := by positivity
  set Cb1 : ℝ := A₁ + 6 * L * Zc * B' * Kst with hCb1
  have hCb10 : 0 < Cb1 := by positivity
  set C : ℝ := (16 * Cb1 + Kst) * (1 + Csq) with hC
  have hC0 : 0 < C := by positivity
  set s : ℝ := min s₁ (min 1 (min (1 / (2 * L * Zc * Kst))
    (min (1 / (64 * Dc ^ 2 * Kst)) ((1 - q) / (64 * Cb1))))) with hs
  have hs0 : 0 < s := by
    have : 0 < 1 - q := by linarith
    refine lt_min hs₁ (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  refine ⟨C, s, max m₁ 1, hC0, hs0, ?_⟩
  intro b τ α hE l _ H Δall E d cg Δc Sc t X κ hm₀ hT₀ hRH hκ01 hκs
  have hτ := hE.test.1
  have hα := hE.cap.1
  have hατ := hE.cap.2
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hE.test.2).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hm : 0 < d.m := by linarith
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hαt : C₀ ≤ α * t := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT₀
  have hT0 : 0 ≤ t := by
    by_contra h'
    have := mul_neg_of_pos_of_neg hα (not_le.1 h')
    linarith
  have hα1 : α ≤ 1 / 2 := by linarith
  have hαtt : α * t ≤ t := mul_le_of_le_one_left hT0 (by linarith)
  have hτt : 100 ≤ τ * t := by
    have := mul_le_mul_of_nonneg_right hατ hT0
    linarith
  have hlogαt : Real.log (Real.exp 1 * d.m) ≤ α * t :=
    le_trans (le_mul_of_one_le_left (by linarith) hC₀1) hT₀
  have hH : RealSym H := elapsedRoot_rs_native hRH.native
  have hΔr : RealSym Δall := elapsedRoot_rs hRH.change_all
  have hroot := hRH.root
  have hG := hRH.resolvent
  have hβT := hRH.width
  have hcomp := hRH.grid
  have hmass := hRH.mass
  have hox := hRH.order_fst
  have hoy := hRH.order_snd
  have hQ := hRH.pre.1
  have hJ := hRH.pre.2.2.1
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * t) := fun x => by
    have := hRH.pre.2.1 x x x
    have := norm_nonneg (d.G x x)
    linarith
  rcases hκ01 with hκ1 | ⟨rfl, rfl⟩
  swap
  · have h0 := rootCorrect_kappa0 cg k C ρ₀ hH hroot hG hβ hq hq1 hQ hcap'
      (by linarith : α ≤ 7 * τ) hT0
    refine ⟨h0, fun ν' hν' v _ I J => ?_⟩
    have hν'd : ν' = d.ν := by
      obtain ⟨⟨ν₀, -, huniq⟩, -⟩ := h0
      have h1 : IsPositiveRoot (H + 0) E d.β d.ν := by rw [add_zero]; exact hroot
      exact (huniq ν' hν').trans (huniq d.ν h1).symm
    have hdet : IsUnit d.G.det := by
      rw [hG]
      exact isUnit_nonsing_inv_det _ hroot.1
    have hw : (fun x => (v : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))) = 0 := by
      funext x
      rw [hν'd]
      simp
    have hz : (diagonal (0 : Site l → ℂ)) = 0 := by
      ext a b
      simp [diagonal_apply]
    have hg : gField d (gB d 0) (0 : Site l → ℂ) = d.G := by
      rw [gField, hz, smul_zero, sub_zero, gB, add_zero, nonsing_inv_nonsing_inv _ hdet,
        nonsing_inv_nonsing_inv _ hdet]
    have hK0 : kMat ⟨d.m, d.β, gField d (gB d 0)
        (fun x => (v : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))), d.ν⟩ - kMat d = 0 := by
      rw [hw, hg]
      exact sub_self _
    rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
    exact rootFixed_op_zero _
  -- the restored case `κ ≥ 1`
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρs : ρ ≤ s := hκs
  have hρs₁ : ρ ≤ s₁ := hρs.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := hρs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ 1 / (2 * L * Zc * Kst) :=
    hρs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ3 : ρ ≤ 1 / (64 * Dc ^ 2 * Kst) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ4 : ρ ≤ (1 - q) / (64 * Cb1) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlogpos : 0 ≤ Real.log (Real.exp 1 * d.m) := by linarith
  have hT₁ : C₁₀ * Real.log (Real.exp 1 * d.m) ≤ α * t :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hlogpos) hT₀
  have hPx := hP b τ α hE l H Δall E d cg Δc Sc t X κ (le_trans (le_max_left _ _) hm₀) hT₁ hRH
    (Or.inl hκ1) hρs₁
  have hT₂ : C₂ * Real.log (Real.exp 1 * d.m) ≤ α * t :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hlogpos) hT₀
  have hagx := hag An b τ α hE l H Δall E d cg Δc Sc t X κ hm1 hT₂ hRH
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ := rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (elapsedRoot_rs_patch (hRH.change _)))
  have hGds : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hGν : ∀ z, d.G z z = d.ν z := fun z => by rw [hG]; exact (hroot.2.1 z).symm
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * t)) :=
    fun x u hu v => (hagx (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v).1
  -- the scales `e^t`, `Ω = exp(e^t)`, `ε = exp(−e^{2t})`
  obtain ⟨hTX, hX1, hXΩ, hmX, hlΩ, hcard, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX⟩ :=
    elapsedRoot_scales d hm1 hlogαt hα1 hT0 hRH.shift.1 hRH.shift.2 hRH.volume hβT hy hcap'
      hτ.le (by linarith : 2 * τ ≤ 1)
  set Xt : ℝ := Real.exp t with hXt
  set Ω : ℝ := Real.exp Xt with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * t)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * t)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.exp_pos (2 * t); linarith)
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hβ0 : 0 ≤ d.β := hβ.le
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hh : 0 < d.h := div_pos hβ hm
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hρL : 1 / Ω ≤ ρ := by
    calc 1 / Ω ≤ 1 / d.m := one_div_le_one_div_of_le hm (hmX.trans hXΩ)
      _ ≤ κ / d.m := div_le_div_of_nonneg_right hκ1 hm.le
  -- the patch data
  have hvi : ∀ x, yl ≤ (gB d Δall x x).im := fun x => ((hPx x).2.2.2.2.2 x).1
  have hvi' : ∀ x, ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * t) :=
    fun x => ((hPx x).2.2.2.2.2 x).2 x
  have htX : Y ≤ Xt := by linarith
  have htiny : ε * Ω ^ (k + 10 + 15) ≤ 1 / (3 * K₀ ^ (k + 10)) := by
    rw [hεX]
    exact rootCorrect_tiny Xt a₁ (k + 10 + 15) ha0 (by linarith)
  obtain ⟨hb1', hb2, hb3, hb4, hb5⟩ := rootCorrect_budget Ω ε K₀ ρ yl
    (Fintype.card (Site l) : ℝ) d.β d.h (k + 10) (by omega) hΩ1 hε0 hε1 hK₀1 htiny hcard0 hcard
    hρL hylL hyl1 hβ0 hβ1 hh.le hh1
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) :=
    fun n u v => by
      have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
      have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
        have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
        rw [hK₀]
        linarith
      have h3 := rootFixed_P_ge cg n _ _ _ h2
      rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  have hΓ : ∀ u v, ‖gB d Δall u v‖ ≤ Ω ^ 3 := fun u v => by
    refine (((hPx u).2.2.2.2.2 u).2 v).trans ?_
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hΩ, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : 5 * τ * t ≤ t := mul_le_of_le_one_left hT0 (by linarith)
    push_cast
    linarith
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  -- the passages
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hb1'
  have hploc : ∀ x, LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gp x z z - d.ν z))
      (C₁ * ρ) := fun x => by
    have h := (hPx x).2.2.1
    simp only [hGν] at h
    exact h
  have hloc0 := rootCorrect_glob_loc d cg (gB d Δall) Gp (C₁ * ρ) ρ ε (by positivity)
    hρ0.le hploc hrest hb2
  have hpQ : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => a ^ 2) (Gp x) - analyticQ d.G d.β) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P] at h
      exact h
  have hpK : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) (Gp x) - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P, rootCorrect_Fm_K ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩] at h
      exact h
  have hQb := rootCorrect_glob_F cg d.β hβ (fun a => a ^ 2) rootCorrect_phiQ
    (analyticQ d.G d.β) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpQ hrest hΓ (hP0 (k + 10)) hb3
  have hKb := rootCorrect_glob_F cg d.β hβ (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) rootCorrect_phiK
    (kMat d) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpK hrest hΓ (hP0 (k + 10)) hb3
  have hpcol : ∀ x, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ 4 : ℝ) *
      ((Rmat d * Gp x) *ᵥ Pi.single x 1) a) ≤ D₄ * Real.sqrt (Gp x x x).im :=
    fun x => (hPx x).1 4 (by omega)
  have hcol := rootCorrect_glob_col d cg hm hβ hc hox hoy hκm hκp hcomp (gB d Δall) Gp hGs hGps
    D₄ Ω ε (1 / Ω ^ 5) yl (1 / (K₀ * Ω) ^ 4) hD₄0 hε0 hcm0 hcm1 hcl hRy hpcol hrest hb5
    (fun x => hvi x) (hP0 4) (by positivity) hb4
  have hQref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * analyticQ d.G d.β *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (analyticQ d.G d.β) (fun x z => by
        simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hβ.le]
        exact le_rfl) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hKref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hyb : ∀ x, 0 < (gB d Δall x x).im := fun x =>
    lt_of_lt_of_le (by positivity) (hvi x)
  -- the smallness of `ρ`
  have hs1 : L * (Kst * ρ) * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ L * Zc * Kst)
    have h2 : L * Zc * Kst * (1 / (2 * L * Zc * Kst)) = 1 / 2 := by field_simp
    rw [h2] at h1
    calc L * (Kst * ρ) * (2 ^ (k + 10) * 32) = L * Zc * Kst * ρ := by rw [hZc]; ring
      _ ≤ 1 / 2 := h1
  have hs2 : 32 * Dc ^ 2 * (Kst * ρ) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ3 (by positivity : (0 : ℝ) ≤ 32 * Dc ^ 2 * Kst)
    have h2 : 32 * Dc ^ 2 * Kst * (1 / (64 * Dc ^ 2 * Kst)) = 1 / 2 := by field_simp; norm_num
    rw [h2] at h1
    calc 32 * Dc ^ 2 * (Kst * ρ) = 32 * Dc ^ 2 * Kst * ρ := by ring
      _ ≤ 1 / 2 := h1
  have hβ₁e : A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ) = Cb1 * ρ := by
    rw [hCb1, hB', hZc]
    ring
  have hs3 : 16 * (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) ≤
      (1 - q) / 4 := by
    rw [hβ₁e]
    have h1 := mul_le_mul_of_nonneg_left hρ4 (by positivity : (0 : ℝ) ≤ 16 * Cb1)
    have h2 : 16 * Cb1 * ((1 - q) / (64 * Cb1)) = (1 - q) / 4 := by field_simp; norm_num
    rw [h2] at h1
    linarith
  have hloc0' : LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δall z z - d.ν z))
      (A₁ * ρ) := rootCorrect_loc_mono (by positivity) (le_of_eq (by rw [hA₁]; ring)) hloc0
  have hQb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (analyticQ (gB d Δall) d.β - analyticQ d.G d.β) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J =>
    rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hQb I J)
  have hKb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, gB d Δall, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J => by
    rw [rootCorrect_Fm_K ⟨d.m, d.β, gB d Δall, d.ν⟩]
    exact rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hKb I J)
  obtain ⟨ds, hfix, hloc, hPds, hseg, hdiag, hQblk, hKblk⟩ := rootCorrect_core d cg hm hβ hy
    (gB d Δall) hGb hGs (k + 10) he8 q BK A₁ L Dc ρ εd Kst hq hq1 hBK0.le hA₁0.le hL0.le hρ0.le hρ1
    hεd0 hεd1 hεq hKst0.le hball hs1 hs2 hs3 hQ hQref hKref hCb hloc0' hQb' hKb' hcol hyb
  -- the conclusion
  have hC16 : 16 * Cb1 + Kst ≤ C := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hCsq0)
  have hCK : Kst ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) hC16
  have hCb' : 16 * Cb1 ≤ C := le_trans (le_add_of_nonneg_right hKst0.le) hC16
  have hCs : Csq * Kst ≤ C := by
    calc Csq * Kst ≤ Csq * (16 * Cb1 + Kst) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hCsq0
      _ ≤ 1 * (16 * Cb1 + Kst) + Csq * (16 * Cb1 + Kst) := le_add_of_nonneg_left (by positivity)
      _ = C := by rw [hC]; ring
  have hmain : rootCorrect_Concl H Δall E d cg k q C κ τ t ρ₀ := by
    refine rootCorrect_main cg k C ρ₀ hHΔ hm hβ hy hq hq1 hGbP hGb hox hoy hκm hκp hcomp hρ₀
      (Kst * ρ) (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) (by positivity)
      (by positivity) ?_ ?_ ?_ ?_ (mul_nonneg hτ.le hT0) hvi hvi' ds hfix hloc hPds hseg hdiag
      hQblk hKblk
    · exact mul_le_mul_of_nonneg_right hCK hρ0.le
    · rw [hβ₁e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCb' hρ0.le
    · calc (2 / κm + (2 * κp / κm + 2) / ρ₀) * (Kst * ρ) = Csq * Kst * ρ := by rw [hCsq]; ring
        _ ≤ C * ρ := mul_le_mul_of_nonneg_right hCs hρ0.le
    · have h1 := Real.add_one_le_exp (2 * τ * t)
      linarith
  refine ⟨hmain, fun ν' hν' v hv I J => ?_⟩
  -- the root is `ν + d_*/√h`
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  set νs : Site l → ℂ := fun x => d.ν x + ds x / ((Real.sqrt d.h : ℝ) : ℂ) with hνs
  have hpen : fieldPencil (H + Δall) E d.β νs = rootFixed_Pd d (gB d Δall) ds := by
    rw [hνs, rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet']
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk := rootCorrect_sqrt_hs d hm hβ
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, hk]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  have hGinv : (fieldPencil (H + Δall) E d.β νs)⁻¹ = gField d (gB d Δall) ds := by
    rw [hpen]
    rfl
  have hdiagν : ∀ x, gField d (gB d Δall) ds x x = νs x := fun x => by
    have h1 := congrFun hfix x
    simp only [corrMap] at h1
    simp only [hνs]
    rw [← h1]
    field_simp
    ring
  have hroot' : IsPositiveRoot (H + Δall) E d.β νs := by
    refine ⟨by rw [hpen]; exact hPds, fun x => by rw [hGinv]; exact (hdiagν x).symm, fun x => ?_⟩
    have h1 := hdiag x
    rw [hdiagν] at h1
    have h2 := Complex.abs_im_le_norm (νs x - gB d Δall x x)
    rw [Complex.sub_im] at h2
    have h3 := abs_le.1 (h2.trans h1)
    linarith [h3.1, hyb x]
  have hν'eq : ν' = νs := by
    obtain ⟨⟨ν₀, -, huniq⟩, -⟩ := hmain
    exact (huniq ν' hν').trans (huniq νs hroot').symm
  have hdst : (fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (ν' x - d.ν x)) = ds := by
    funext x
    rw [hν'eq]
    simp only [hνs]
    field_simp
    ring
  have hdstv : (fun x => (v : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))) =
      fun x => (v : ℂ) * ds x := by
    funext x
    rw [← congrFun hdst x]
  rw [hdstv]
  -- the blocks of `K(G(v d_*)) − K`
  have hlocv : LocLe cg (fun x => (v : ℂ) * ds x) (Kst * ρ) :=
    rootCorrect_loc_smul hv.1 hv.2 hloc
  have hZ16 : (16 : ℝ) ≤ 2 ^ (k + 10) * 32 := by
    have : (1 : ℝ) ≤ 2 ^ (k + 10) := one_le_pow₀ (by norm_num)
    linarith
  have hPv : IsUnit (rootFixed_Pd d (gB d Δall) (fun x => (v : ℂ) * ds x)).det :=
    rootFixed_unit d cg hm hβ hy (gB d Δall) hGb (k + 10) (by omega) L (Kst * ρ)
      (2 ^ (k + 10) * 32) hL0.le (by positivity) hZ16 hCb _ hlocv hs1
  have hKbb : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      kMat ⟨d.m, d.β, gB d Δall, d.ν⟩ * projOn (Probe.cellSet cg J))
      ((BK + A₁) * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hPp := (rootFixed_P_pos cg (k + 10) I J).le
    have h := rootFixed_op_add (mul_nonneg (mul_nonneg hA₁0.le hρ0.le) hPp)
      (mul_nonneg hBK0.le hPp) (hKb' I J) (hKref I J)
    rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel] at h
    refine rootFixed_op_mono (add_nonneg (mul_nonneg (mul_nonneg hA₁0.le hρ0.le) hPp)
      (mul_nonneg hBK0.le hPp)) ?_ h
    have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA₁0.le hρ1) hPp
    linarith
  have hblock := rootCorrect_blockK d cg hm hβ hy (gB d Δall) hGb hGs (k + 10) he8 L (BK + A₁)
    hL0.le (by positivity) hCb hKbb (fun x => (v : ℂ) * ds x) (Kst * ρ) (by positivity) hlocv hs1
    hPv I J
  have hPp := (rootFixed_P_pos cg (k + 10) I J).le
  have hsum := rootFixed_op_add (mul_nonneg (by positivity) hPp)
    (mul_nonneg (mul_nonneg hA₁0.le hρ0.le) hPp) hblock (hKb' I J)
  rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_sub_cancel] at hsum
  have hfin : (2 * (2 * L * (Kst * ρ) * (2 ^ (k + 10) * 32)) +
        2 * L * (Kst * ρ) * (2 ^ (k + 10) * 32)) * (BK + A₁) * rootFixed_P cg (k + 10) I J +
      A₁ * ρ * rootFixed_P cg (k + 10) I J = Cb1 * ρ * rootFixed_P cg (k + 10) I J := by
    rw [← hβ₁e]
    ring
  rw [hfin] at hsum
  have hCb1C : Cb1 ≤ C := le_trans (by linarith) hCb'
  refine rootFixed_op_mono (mul_nonneg (mul_nonneg hCb10.le hρ0.le) hPp) ?_ hsum
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb1C hρ0.le) hPp).trans
    (rootCorrect_P_half cg k _ (mul_nonneg hC0.le hρ0.le) I J)

end Correction

/-! ### The moments after the return -/

section Jump

open Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and the passages of the moment bounds in one declaration
/-- The moments and weighted operator bounds at the restored root, §25.6, with the column constants
`3 C_j`, the constants fixed before `b, τ, α`, and the tolerance `ε₁` at `e^{−2t}`. -/
private theorem elapsedRoot_jump {κm κp clo chi : ℝ} (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}, FixedConst κm κp clo chi k S q Hn Cpol →
    ∀ ε₁ : ℝ, 0 < ε₁ →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ Ak s m₀ : ℝ, 0 < Ak ∧ 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        (∀ j ≤ k, ds.J (2 * j) ≤ 4 * (Cj j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4) ∧
        (∀ U : Finset (Site l), U.Nonempty →
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) ∧
        Real.exp (-(2 * t)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ ∧
        ∀ U : Finset (Site l), U.Nonempty →
          ∀ M ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          WeightedOpLe ds U (fun a => (Real.exp (-(2 * t)) * Probe.rhoSet ds U a) ^ (4 * k)) M
            ε₁ ∧
          WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * t)) * Probe.rhoSet ds U a) ^ (4 * k))
            M (2 * Ak + 1) := by
  obtain ⟨Cj₀, Cgeo, hCjg, hTP⟩ := elapsed_patch hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  refine ⟨fun j => 3 * Cj₀ j, fun j => by have := (hCjg j).1; positivity, ?_⟩
  intro k S q Hn Cpol hF ε₁ hε₁
  have hk := hF.order
  have hS1 := hF.sources_one
  have hq := hF.gap.1
  have hq1 := hF.gap.2
  obtain ⟨Croot, hCroot, hRA⟩ := elapsedRoot_correct hF 1 one_pos
  obtain ⟨Cpatch, hCpatch, hPA⟩ := hTP hF
  obtain ⟨Cag, hCag, hag⟩ := frozen_agree hF
  obtain ⟨Cdec, hCdec, hdecay⟩ := segment_decay hF
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set D : ℕ → ℝ := fun j => Cj₀ j * (1 + S j) ^ (2 * j + 6) with hD
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have := (hCjg j).1
    have := hS1 j
    simp only [hD]
    positivity
  set J0 : ℝ := 4 * (3 * D 0 + 1) ^ 4 with hJ0
  have hJ00 : 0 ≤ J0 := by positivity
  set a₀ : ℝ := 1 / (8 * 2 ^ k * K₀ ^ (k + 10)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set Y : ℝ := (((k + 25 : ℕ) : ℝ) + |Real.log a₀|) + (32 * k + 144) + 2 ^ (4 * k + 1) with hY
  have hCl4 : 0 ≤ ((k + 25 : ℕ) : ℝ) + |Real.log a₀| := by positivity
  have hCl5 : (0 : ℝ) ≤ 32 * k + 144 := by positivity
  have hCl7 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
  set Cabs : ℝ := Croot + Cpatch + Cag + Cdec + Y with hCabs
  have hCabs1 : 1 ≤ Cabs := by linarith
  refine ⟨Cabs, hCabs1, ?_⟩
  intro An hAn
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj₀ (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set Λ : ℝ := (1 + κp) ^ k with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  set Ak : ℝ := 16 * (Λ * (2 * L)) with hAk
  have hAk0 : 0 < Ak := by positivity
  set Ebig : ℝ := J0 + 16 + Ak + 2 ^ (4 * k + 1) with hEbig
  have hEbig0 : 0 ≤ Ebig := by positivity
  obtain ⟨C₀, s₀, m₀', hC₀, hs₀, hR⟩ := hRA An hAn
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hP⟩ := hPA An hAn
  set s : ℝ := min s₀ (min s₁ (min (1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)))
    (1 / (32 * Λ * L * C₀)))) with hs
  have hs0 : 0 < s := lt_min hs₀ (lt_min hs₁ (lt_min (by positivity) (by positivity)))
  refine ⟨Ak, s, max (max m₀' m₁) (max 1 (Real.exp (Ebig / ε₁))), hAk0, hs0, ?_⟩
  have hsC₀ : s ≤ s₀ := min_le_left _ _
  have hsC₁ : s ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hsA : s ≤ 1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsB : s ≤ 1 / (32 * Λ * L * C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value L₀ L Λ Ak K₀ D J0 a₀ Ebig s
  intro b τ α hE l _ H Δall E d cg Δc Sc t X κ hm₀ hT₀ hRH hκ01 hκs ν' hν'
  have hτ := hE.test.1
  have hα := hE.cap.1
  have hατ := hE.cap.2
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hE.test.2).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  have hm1 : 1 ≤ d.m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
  have hm : 0 < d.m := by linarith
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * d.m) := by linarith
  have hαt : Cabs ≤ α * t := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT₀
  have hT0 : 0 ≤ t := by
    by_contra h'
    have := mul_neg_of_pos_of_neg hα (not_le.1 h')
    linarith
  have hα1 : α ≤ 1 / 2 := by linarith
  have hαtt : α * t ≤ t := mul_le_of_le_one_left hT0 (by linarith)
  have htC : Cabs ≤ t := hαt.trans hαtt
  have hlogαt : Real.log (Real.exp 1 * d.m) ≤ α * t :=
    le_trans (le_mul_of_one_le_left hlog0 hCabs1) hT₀
  have hCT : ∀ C', C' ≤ Cabs → C' * Real.log (Real.exp 1 * d.m) ≤ α * t := fun C' h =>
    (mul_le_mul_of_nonneg_right h hlog0).trans hT₀
  have hClt : ((k + 25 : ℕ) : ℝ) + |Real.log a₀| ≤ t := by linarith
  have hClk : 32 * (k : ℝ) + 144 ≤ t := by linarith
  have hCl2 : (2 : ℝ) ^ (4 * k + 1) ≤ t := by linarith
  have hH : RealSym H := elapsedRoot_rs_native hRH.native
  have hΔr : RealSym Δall := elapsedRoot_rs hRH.change_all
  have hroot := hRH.root
  have hG := hRH.resolvent
  have hβT := hRH.width
  have hcomp := hRH.grid
  have hox := hRH.order_fst
  have hoy := hRH.order_snd
  have hQ := hRH.pre.1
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hh : 0 < d.h := div_pos hβ hm
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * t) := fun x => by
    have := hRH.pre.2.1 x x x
    have := norm_nonneg (d.G x x)
    linarith
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρs : ρ ≤ s := hκs
  -- the root correction and the patches
  have hRx := (hR b τ α hE l H Δall E d cg Δc Sc t X κ
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm₀)
    (hCT _ (by linarith)) hRH hκ01 (hρs.trans hsC₀)).1.2 ν' hν'
  dsimp only at hRx
  obtain ⟨hfix, -, hyc, hloc, -, -, -, -, hcrude, -⟩ := hRx
  have hPx := hP b τ α hE l H Δall E d cg Δc Sc t X κ
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm₀)
    (hCT _ (by linarith)) hRH hκ01 (hρs.trans hsC₁)
  have hagx := hag An b τ α hE l H Δall E d cg Δc Sc t X κ hm1 (hCT _ (by linarith)) hRH
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ :=
    rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (elapsedRoot_rs_patch (hRH.change _)))
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * t)) :=
    fun x u hu v => (hagx (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v).1
  -- the scales `e^t`, `Ω = exp(e^t)`, `ε = exp(−e^{2t})`
  obtain ⟨hTX, hX1, hXΩ, hmX, hlΩ, hcard, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX⟩ :=
    elapsedRoot_scales d hm1 hlogαt hα1 hT0 hRH.shift.1 hRH.shift.2 hRH.volume hβT hy hcap'
      hτ.le (by linarith : 2 * τ ≤ 1)
  set Xt : ℝ := Real.exp t with hXt
  set Ω : ℝ := Real.exp Xt with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * t)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * t)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hXT : t ≤ Xt := by linarith
  -- the restoration error is negligible
  have hτX : (((k + 25 : ℕ) : ℝ)) + |Real.log a₀| + 1 ≤ Xt := by linarith
  have htiny : ε * Ω ^ (k + 25) ≤ a₀ := by
    rw [hεX]
    exact rootCorrect_tiny Xt a₀ (k + 25) ha₀0 hτX
  have htiny' : ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right htiny (by positivity : (0 : ℝ) ≤ 8 * 2 ^ k * K₀ ^ (k + 10))
    rwa [ha₀, one_div_mul_cancel (by positivity)] at this
  clear_value Xt Ω ε yl
  have hc2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ Ω ^ 4 := by
    calc _ ≤ (Ω ^ 2) ^ 2 := pow_le_pow_left₀ hcard0 hcard 2
      _ = Ω ^ 4 := by ring
  have hgC : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 ≤
      1 / (K₀ * Ω) ^ (k + 10) := by
    have e1 : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 =
        (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    have hK8 : K₀ ^ (k + 10) ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
      have : (1 : ℝ) ≤ 8 * 2 ^ k := by
        have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
        linarith
      exact le_mul_of_one_le_left (by positivity) this
    have hKΩ : 0 ≤ (K₀ * Ω) ^ (k + 10) := by positivity
    have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
    calc (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10)
        ≤ Ω ^ 4 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc2 hε0) (by positivity)) hKΩ
      _ = ε * Ω ^ (k + 25) * K₀ ^ (k + 10) := by ring
      _ ≤ ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) := mul_le_mul_of_nonneg_left hK8 hεΩ
      _ ≤ 1 := htiny'
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) := fun n u v => by
    have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
    rw [← hK₀] at h1
    have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
      have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
      linarith
    have h3 := rootFixed_P_ge cg n _ _ _ h2
    rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hgC
  -- the restored resolvent `G^# = G(d_*)`
  set Gb := gB d Δall with hGbdef
  set dst : Site l → ℂ := fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (ν' x - d.ν x) with hdst
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  have hpen : fieldPencil (H + Δall) E d.β ν' = rootFixed_Pd d Gb dst := by
    have hν'e : ν' = fun x => d.ν x + dst x / ((Real.sqrt d.h : ℝ) : ℂ) := by
      funext x
      simp only [hdst]
      field_simp
      ring
    rw [hν'e, rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet']
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk := rootCorrect_sqrt_hs d hm hβ
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, hk]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  have hPd : IsUnit (rootFixed_Pd d Gb dst).det := by rw [← hpen]; exact hν'.1
  dsimp only
  set ds := restored H Δall E d ν' with hds
  have hdsG : ds.G = gField d Gb dst := by
    change (fieldPencil (H + Δall) E d.β ν')⁻¹ = _
    rw [hpen]
    rfl
  have hys : ∀ a, 0 < ds.y a := hν'.2.2
  have hdsm : ds.m = d.m := rfl
  have hdsβ : ds.β = d.β := rfl
  have hdsGs : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  -- smallness of the correction
  set r : ℝ := C₀ * ρ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrs : r ≤ C₀ * s := mul_le_mul_of_nonneg_left hρs hC₀.le
  have hsmB : ∀ j ≤ k, 16 * ((1 + κp) ^ j * L) * r ≤ 1 / 2 := fun j hj => by
    have h1 : (1 + κp) ^ j ≤ Λ := hΛ ▸ pow_le_pow_right₀ (by linarith) hj
    have h2 : 16 * (Λ * L) * C₀ * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsB (by positivity : (0 : ℝ) ≤ 16 * (Λ * L) * C₀)
      refine this.trans (le_of_eq ?_)
      field_simp
      norm_num
    calc 16 * ((1 + κp) ^ j * L) * r ≤ 16 * (Λ * L) * (C₀ * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hL0.le)
            (by norm_num)) hrs hr0 (by positivity)
      _ = 16 * (Λ * L) * C₀ * s := by ring
      _ ≤ 1 / 2 := h2
  have hsmA : L * r * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h2 : L * C₀ * (2 ^ (k + 10) * 32) * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsA
        (by positivity : (0 : ℝ) ≤ L * C₀ * (2 ^ (k + 10) * 32))
      refine this.trans (le_of_eq ?_)
      field_simp
    calc L * r * (2 ^ (k + 10) * 32) ≤ L * (C₀ * s) * (2 ^ (k + 10) * 32) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hL0.le) (by positivity)
      _ = L * C₀ * (2 ^ (k + 10) * 32) * s := by ring
      _ ≤ 1 / 2 := h2
  -- the columns of `G^b`
  have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
  have hK8' : 2 ^ k * 8 ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
    have h2 : (1 : ℝ) ≤ K₀ ^ (k + 10) := one_le_pow₀ hK₀1
    calc (2 : ℝ) ^ k * 8 = 8 * 2 ^ k * 1 := by ring
      _ ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hε2k : ε * Ω ^ (k + 25) * 2 ^ k ≤ 1 / 8 := by
    have h := (mul_le_mul_of_nonneg_left hK8' hεΩ).trans htiny'
    have e : ε * Ω ^ (k + 25) * (2 ^ k * 8) = 8 * (ε * Ω ^ (k + 25) * 2 ^ k) := by ring
    rw [e] at h
    linarith only [h]
  have hvi : ∀ x, yl ≤ (Gb x x).im := fun x => by
    rw [hyl]
    exact ((hPx x).2.2.2.2.2 x).1
  have hεyl : ε ≤ yl := by
    have h1 : ε * Ω ≤ 1 / 8 := by
      have h5 := pow_le_pow_right₀ hΩ1 (by omega : 1 ≤ k + 25)
      have h6 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc ε * Ω = ε * Ω ^ 1 * 1 := by ring
        _ ≤ ε * Ω ^ (k + 25) * 2 ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hε0) h6 zero_le_one hεΩ
        _ ≤ 1 / 8 := hε2k
    refine le_trans ?_ hylL
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1]
  have hρΩ : ∀ a b, d.rho a b ≤ Ω := fun a b => by
    unfold RespData.rho
    have h1 := rootCorrect_torus_le a b
    have h2 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.mpr hh1
    calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ l * 1 :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ Ω := by rw [mul_one]; exact hlΩ
  have hcolb : ∀ x, ∀ j ≤ k, wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ (Real.sqrt 2 * D j + 1 / 4) *
        Real.sqrt (Gb x x).im := fun x j hj =>
    afterJump_colb d cg hc Gb Gp hGs hGps k D hD0 Ω ε yl hΩ1 hε0 hcard hcl hRy hρΩ hrest hvi
      hylL hyl1 hεyl hε2k (fun x j hj => by
        have h := (hPx x).1 j (by omega)
        rw [hD]
        exact h) x j hj
  -- the moments
  have hCb' : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg (k + 10) I K * wNorm (4 / 3) d.mass w := by
    rw [hL]
    exact hCb
  have hB0 : ∀ j, 0 ≤ Real.sqrt 2 * D j + 1 / 4 := fun j => by have := hD0 j; positivity
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrow : ∀ j ≤ k, ∀ x, ∑ b, ds.mass b * ds.rho x b ^ (2 * (2 * j)) * ds.D x b ^ 2 ≤
      4 * (3 * D j + 1) ^ 4 := fun j hj x => by
    refine (afterJump_part1 d ds cg hdsm hdsβ hm hβ hy hys hdsGs hox hoy hκp hcomp Gb hGb k L r
      hL0.le hr0 hCb' dst hloc hPd hdsG hsmB (fun x => by linarith only [(hyc x).1]) _ hB0 hcolb
      j hj x).trans ?_
    have h1 : 2 * (Real.sqrt 2 * D j + 1 / 4) ≤ 3 * D j + 1 := by
      have := mul_le_mul_of_nonneg_right hs2 (hD0 j)
      linarith only [this, hD0 j]
    have h2 : 0 ≤ 2 * (Real.sqrt 2 * D j + 1 / 4) := by have := hB0 j; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 4) (by norm_num)
  have hJ2 : ∀ j ≤ k, ds.J (2 * j) ≤ 4 * (3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4 :=
    fun j hj => by
    have e : 3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) = 3 * D j := by rw [hD]; ring
    rw [e]
    exact ciSup_le fun x => hrow j hj x
  -- the weighted operator bounds
  have hrsU : ∀ (U : Finset (Site l)) a, Probe.rhoSet ds U a = Probe.rhoSet d U a :=
    fun _ _ => rfl
  have hCs : ds.Cᵀ = ds.C := by
    ext a b
    have e : ds.G b a = ds.G a b := by
      conv_lhs => rw [← hdsGs]
      rfl
    simp only [transpose_apply, RespData.C, of_apply, e]
    ring
  have hcs : ∀ a, 0 < ds.mass a := fun a => by
    have := hys a
    unfold RespData.mass
    change 0 < d.h * ds.y a ^ 2
    positivity
  have hW2 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass (fun a => (((1 + Probe.rhoSet d U a) ^ k : ℝ) : ℂ) *
        ((Rmat d * ds.G * Rmat d) *ᵥ v) a) ≤ Ak * wNorm (4 / 3) d.mass v := fun U v hv => by
    rw [hdsG, hAk, hΛ]
    exact afterJump_part2 d cg hm hβ hy hox hoy hκp hcomp Gb hGb k L r hL0.le hr0 hCb' dst hloc hPd
      hsmA U v hv
  have hA0 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass ((Rmat d * ds.G * Rmat d) *ᵥ v) ≤ Ak * wNorm (4 / 3) d.mass v :=
    fun U v hv => by
    refine le_trans (transferSquares_w4_mono d.mass hc _ _ fun a => ?_) (hW2 U v hv)
    rw [norm_mul, Complex.norm_real]
    have h0 := afterJump_rhoSet_nonneg d U a
    have h1 : 1 ≤ (1 + Probe.rhoSet d U a) ^ k := one_le_pow₀ (by linarith only [h0])
    rw [Real.norm_of_nonneg (by linarith only [h1])]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hconc2 : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak := fun U _ => by
    have h := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Probe.rhoSet ds U a) ^ k) Ak (fun v hv => hW2 U v hv)
    exact ⟨h, afterJump_adj ds hCs U _ Ak h⟩
  -- the entries at the distances beyond `e^{7t/4}ℓ`
  have hν7 : ∀ x, Real.exp (-(7 * τ * t)) ≤ (ν' x).im ∧ ‖ν' x‖ ≤ Real.exp (7 * τ * t) :=
    fun x => by
    have h1 : ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * t) := hcrude x
    have h3 : 0 < (ν' x).im := hν'.2.2 x
    have h4 : 0 < 1 / (ν' x).im := one_div_pos.2 h3
    refine ⟨?_, by linarith only [h1, h4]⟩
    have h2 : ((ν' x).im)⁻¹ ≤ Real.exp (7 * τ * t) := by
      rw [← one_div]
      linarith only [h1, norm_nonneg (ν' x)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) h3).2 h2
  have hGfar : ∀ a b, Real.exp (7 * t / 4) < d.rho a b →
      ‖ds.G a b‖ ≤ 2 * Ω ^ 3 / Ω ^ (4 * k + 20) := fun a b' hab => by
    have h := hdecay An b τ α hE l H Δall E d cg Δc Sc t X κ hm1 (hCT _ (by linarith)) hRH ν'
      (fun x => (hν7 x).1) (fun x => (hν7 x).2) a b'
    have h2 := elapsedRoot_far (k := k) hm1 hβT hClk hab h
    rw [hΩ, hXt]
    exact h2
  have hAfar : ∀ a b, Real.exp (7 * t / 4) < d.rho a b →
      ‖(Rmat d * ds.G * Rmat d) a b‖ ≤ 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := fun a b hab => by
    refine (afterJump_farA d ds.G Ω hΩ1 hRy a b).trans ?_
    calc Ω * ‖ds.G a b‖ ≤ Ω * (2 * Ω ^ 3 / Ω ^ (4 * k + 20)) :=
          mul_le_mul_of_nonneg_left (hGfar a b hab) hΩ0.le
      _ = 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := by ring
  have hk1 : 1 ≤ k := by omega
  have hX' : Real.exp t = Xt := hXt.symm
  have hT32 : 32 * (k : ℝ) ≤ t := by linarith only [hClk]
  have hXε : Ebig ≤ ε₁ * Xt := by
    have hEm : Real.exp (Ebig / ε₁) ≤ d.m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
    have hEl : Ebig / ε₁ ≤ Real.log d.m := by
      rw [← Real.log_exp (Ebig / ε₁)]
      exact Real.log_le_log (Real.exp_pos _) hEm
    have hlT : Real.log (Real.exp 1 * d.m) ≤ t := hlogαt.trans hαtt
    have hlogm : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have h1 : Ebig / ε₁ ≤ Xt := by linarith only [hEl, hlogm, hlT, hXT]
    rw [div_le_iff₀ hε₁] at h1
    linarith only [h1]
  have hX0 : 0 < Xt := by rw [← hX']; exact Real.exp_pos t
  have hco1 : (Ak + 2 ^ (4 * k + 1)) / Xt ≤ ε₁ := by
    rw [div_le_iff₀ hX0]
    have : Ak + 2 ^ (4 * k + 1) ≤ Ebig := by rw [hEbig]; linarith only [hJ00]
    linarith only [this, hXε]
  have hco2 : 2 * Ak + 2 ^ (4 * k + 1) / Xt ≤ 2 * Ak + 1 := by
    have : (2 : ℝ) ^ (4 * k + 1) / Xt ≤ 1 := by
      rw [div_le_one hX0]
      exact hCl2.trans hXT
    linarith only [this]
  have hconc4 : ∀ U : Finset (Site l), U.Nonempty →
      ∀ M ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      WeightedOpLe ds U (fun a => (Real.exp (-(2 * t)) * Probe.rhoSet ds U a) ^ (4 * k)) M ε₁ ∧
      WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * t)) * Probe.rhoSet ds U a) ^ (4 * k)) M
        (2 * Ak + 1) := fun U hU M hM => by
    have h3 := fun v hv => afterJump_part3op d hc Ω Xt t k hk1 hΩ1 hXΩ hX' hT32 hcard hcl hρΩ
      (Rmat d * ds.G * Rmat d) Ak hAfar U hU (hA0 U) v hv
    have hw1 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (Real.exp (-(2 * t)) * Probe.rhoSet ds U a) ^ (4 * k)) ε₁ (fun v hv =>
        (h3 v hv).1.trans (mul_le_mul_of_nonneg_right hco1 (transferSquares_wp_nonneg _ _ hc _)))
    have hw2 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Real.exp (-(2 * t)) * Probe.rhoSet ds U a) ^ (4 * k)) (2 * Ak + 1)
      (fun v hv => (h3 v hv).2.trans
        (mul_le_mul_of_nonneg_right hco2 (transferSquares_wp_nonneg _ _ hc _)))
    rcases hM with rfl | hM
    · exact ⟨hw1, hw2⟩
    · rw [Set.mem_singleton_iff] at hM
      subst hM
      exact ⟨afterJump_adj ds hCs U _ ε₁ hw1, afterJump_adj ds hCs U _ _ hw2⟩
  -- the high moment
  have hJ0row : ∀ a, ∑ b, ds.mass b * ds.D a b ^ 2 ≤ J0 := fun a => by
    have h := hrow 0 (Nat.zero_le _) a
    simp only [mul_zero, pow_zero, mul_one] at h
    rw [hJ0]
    exact h
  have hyΩ : ∀ a, 1 / ds.y a ≤ Ω := fun a => by
    have h1 := hcrude a
    have h2 : Real.exp (7 * τ * t) ≤ Xt := by
      rw [← hX']
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hτ1 hT0
      linarith only [this, hT0]
    linarith only [h1, h2, hXΩ, norm_nonneg (ds.ν a)]
  have hconc3 : Real.exp (-(2 * t)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ := by
    refine (afterJump_part3J ds (fun a => (hcs a).le) Ω Xt t J0 k hk1 hΩ1 hXΩ hX' hT0 hcard hJ00
      hJ0row (fun a b hab => afterJump_farJ ds hm hβ hys Ω k hΩ1 (hmX.trans hXΩ) hβ1 hyΩ a b
        (hρΩ a b) (hGfar a b hab))).trans ?_
    rw [div_le_iff₀ hX0]
    have h2 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
    have : J0 + 16 ≤ Ebig := by rw [hEbig]; linarith only [hAk0, h2]
    linarith only [this, hXε]
  exact ⟨hJ2, hconc2, hconc3, hconc4⟩

end Jump

/-! ### The statements -/

/-- The restoration of §25.6 and §42.3 in elapsed time: `H + Δ_all` has a unique positive root, and
at it the conclusions `TransferConcl` hold with the error `κ/u`, the cap `e^{7τt}` and the
tolerance `e^{−2t}`. The constants `C, s, A'_k, m₀` and `C₀` are fixed before `b, τ, α`, and `X`
enters only through `ReturnHyp`. -/
theorem elapsed_root {κm κp clo chi : ℝ} (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}, FixedConst κm κp clo chi k S q Hn Cpol →
    ∀ ρ₀ ε₁ : ℝ, 0 < ρ₀ → 0 < ε₁ →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ Ak C s m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C (κ / d.m) ρ₀ τ t
          (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁ := by
  obtain ⟨Cj, hCj, hAJ⟩ := elapsedRoot_jump hκ hc
  refine ⟨Cj, hCj, ?_⟩
  intro k S q Hn Cpol hF ρ₀ ε₁ hρ₀ hε₁
  obtain ⟨K₁, hK₁, hRA⟩ := elapsedRoot_correct hF ρ₀ hρ₀
  obtain ⟨K₃, -, hJA⟩ := hAJ hF ε₁ hε₁
  refine ⟨max K₁ K₃, hK₁.trans (le_max_left _ _), fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hR⟩ := hRA An hAn
  obtain ⟨Ak, s₃, m₃, hAk, hs₃, hJ⟩ := hJA An hAn
  have hq1 := hF.gap.2
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 16 + 64 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) +
    32 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) ^ 2 := ⟨_, rfl⟩
  refine ⟨Ak, max C₁ (C₁ * Cf), min s₁ (min s₃ (min (1 / C₁) ((1 - q) / (2 * C₁)))),
    max m₁ (max m₃ 1), hAk, lt_max_of_lt_left hC₁,
    lt_min hs₁ (lt_min hs₃ (lt_min (one_div_pos.2 hC₁) (div_pos (by linarith) (by positivity)))),
    ?_⟩
  intro b τ α hE l _ H Δall E d cg Δc Sc t X κ hm₀ hT hRH hκ01 hκs
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm₀)
  have hm : 0 < d.m := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm1)
  have hCT : ∀ C', C' ≤ max K₁ K₃ → C' * Real.log (Real.exp 1 * d.m) ≤ α * t := fun C' h =>
    (mul_le_mul_of_nonneg_right h hlog).trans hT
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  have hρ0 : 0 ≤ κ / d.m := by positivity
  have hR' := hR b τ α hE l H Δall E d cg Δc Sc t X κ (le_trans (le_max_left _ _) hm₀)
    (hCT _ (le_max_left _ _)) hRH hκ01 (hκs.trans (min_le_left _ _))
  refine ⟨hR'.1.1, fun ν' hν' => ?_⟩
  have h1 := hR'.1.2 ν' hν'
  have h3 := hJ b τ α hE l H Δall E d cg Δc Sc t X κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm₀))
    (hCT _ (le_max_right _ _)) hRH hκ01
    (hκs.trans ((min_le_right _ _).trans (min_le_left _ _))) ν' hν'
  dsimp only at h1 h3
  obtain ⟨-, -, -, hloc, hQ, hK, hop, hsq, hcr, hsqW⟩ := h1
  obtain ⟨hJ1, hW, hJ8, hW8⟩ := h3
  have hC1 : C₁ * (κ / d.m) ≤ max C₁ (C₁ * Cf) * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0
  have hC10 : 0 ≤ C₁ * (κ / d.m) := mul_nonneg hC₁.le hρ0
  have hβ : 0 < d.β := by rw [hRH.width]; positivity
  have he1 : C₁ * (κ / d.m) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hκs.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) hC₁.le
    rwa [mul_one_div_cancel hC₁.ne'] at this
  have he2 : C₁ * (κ / d.m) ≤ (1 - q) / 2 := by
    have := mul_le_mul_of_nonneg_left (hκs.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) hC₁.le
    have h2 : C₁ * ((1 - q) / (2 * C₁)) = (1 - q) / 2 := by field_simp
    rwa [h2] at this
  have h2 := elapsedRoot_form (cg := cg) (chi := chi) (κm := κm) (κp := κp) (Hn := Hn)
    hF.order hF.grid.1 (by linarith [hF.grid.1, hF.grid.2]) (lt_of_lt_of_le hF.mass.1 hF.mass.2)
    (elapsedRoot_rs_native hRH.native) (elapsedRoot_rs hRH.change_all) hRH.root hRH.resolvent hm
    hβ hRH.grid (fun I => (hRH.mass I).2) hF.gap.1 hF.gap.2 hRH.pre.1 hRH.pre.2.2.1
    hRH.order_fst hRH.order_snd hC10 he1 he2 hν' hK hop hsq
  have hms : ∀ a, 0 ≤ (restored H Δall E d ν').mass a := fun a => by
    unfold RespData.mass RespData.h
    change 0 ≤ d.β / d.m * _
    positivity
  refine ⟨rootCorrect_loc_mono hC10 hC1 hloc, afterJump_grid_mono cg _ _ hC10 hC1 hQ,
    afterJump_grid_mono cg _ _ hC10 hC1 hK, rootFixed_op_mono hC10 hC1 hop,
    fun I => (hsq I).trans (pow_le_pow_left₀ hC10 hC1 2), hcr,
    fun x₀ y₀ R hR => (hsqW x₀ y₀ R hR).trans
      (mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg _)),
    fun f => (h2 f).trans (mul_le_mul_of_nonneg_right ?_ (afterJump_form_nonneg cg _ f hms)),
    hJ1, hW, hJ8, hW8⟩
  rw [← hCf, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0

/-- (25.11) [eq:G105]: on the segment `G(vd_*)`, `0 ≤ v ≤ 1`, from the frozen inverse to the new
one, `‖Q‖ ≤ (1+q)/2` and `K` differs from `K_C` by at most `Cκ/u` in the grid norm; the imaginary
part of the new field is comparable to the frozen one. -/
theorem elapsed_segment {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let dst : Site l → ℂ := fun x => (Real.sqrt d.h : ℂ) * (ν' x - d.ν x)
        LocLe cg dst (C * (κ / d.m)) ∧
        (∀ x, (gB d Δall x x).im / 2 ≤ (ν' x).im ∧ (ν' x).im ≤ 2 * (gB d Δall x x).im) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1,
          let dv : RespData l := ⟨d.m, d.β, gField d (gB d Δall) (fun x => (v : ℂ) * dst x), d.ν⟩
          OpNormLe (analyticQ dv.G d.β) ((1 + q) / 2) ∧
          GridNormLe cg (((k : ℝ) + 10) / 2) (kMat dv - kMat d) (C * (κ / d.m)) := by
  obtain ⟨C₀, hC₀, h⟩ := elapsedRoot_correct hF 1 one_pos
  refine ⟨C₀, hC₀, fun An hAn => ?_⟩
  obtain ⟨C, s, m₀, hC, hs, h⟩ := h An hAn
  refine ⟨C, s, m₀, hC, hs, fun b τ α hE l _ H Δall E d cg Δc Sc t X κ hm hT hR hκ01 hκs ν' hν'
    => ?_⟩
  obtain ⟨h1, h2⟩ := h b τ α hE l H Δall E d cg Δc Sc t X κ hm hT hR hκ01 hκs
  obtain ⟨-, hseg, hy, hloc, -⟩ := h1.2 ν' hν'
  exact ⟨hloc, hy, fun v hv => ⟨hseg v hv, h2 ν' hν' v hv⟩⟩

/-- The cap of all entries after the return, §42.3: the logarithm of
`|ν^#| + 1/y^# + |G^#|` is at most `18τt`, linear in the exponent `τ`. -/
theorem elapsed_cap {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        LogCapLe (restored H Δall E d ν') (18 * τ * t) := by
  obtain ⟨C₁, hC₁, h⟩ := elapsedRoot_correct hF 1 one_pos
  obtain ⟨C₂, hC₂, hFT⟩ := frozen_tests hF
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun An hAn => ?_⟩
  obtain ⟨C, s, m₀, hC, hs, h⟩ := h An hAn
  refine ⟨C, s, max m₀ 1, hC, hs, fun b τ α hE l _ H Δall E d cg Δc Sc t X κ hm₀ hp hR hκ01 hκs
    ν' hν' => ?_⟩
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hm : 0 < d.m := by linarith
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hCT : ∀ C', C' ≤ max C₁ C₂ → C' * Real.log (Real.exp 1 * d.m) ≤ α * t := fun C' h' =>
    (mul_le_mul_of_nonneg_right h' (by linarith)).trans hp
  have hroots := h b τ α hE l H Δall E d cg Δc Sc t X κ (le_trans (le_max_left _ _) hm₀)
    (hCT _ (le_max_left _ _)) hR hκ01 hκs
  obtain ⟨-, -, -, -, -, -, -, -, hcr, -⟩ := hroots.1.2 ν' hν'
  have hGbF := (hFT An b τ α hE l H Δall E d cg Δc Sc t X κ hm1 (hCT _ (le_max_right _ _)) hR).1
  have hτ := hE.test.1
  have hα := hE.cap.1
  have hατ := hE.cap.2
  have hC1 : 1 ≤ α * t := by
    have h1 : 1 ≤ max C₁ C₂ := le_max_of_le_left hC₁
    exact h1.trans ((le_mul_of_one_le_right (by linarith) hlog).trans hp)
  have ht0 : 0 < t := by
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.1 h')
    linarith
  have hτt : 100 ≤ τ * t := by
    have := mul_le_mul_of_nonneg_right hατ ht0.le
    linarith
  have hατt : α * t ≤ τ * t / 100 := by
    have := mul_le_mul_of_nonneg_right hατ ht0.le
    linarith
  -- the field before and after the return
  have hy : ∀ a, 0 < d.y a := hR.root.2.2
  have hβ : 0 < d.β := by rw [hR.width]; positivity
  have hνo : ∀ a, ‖d.ν a‖ ≤ Real.exp (α * t) ∧ Real.exp (-(α * t)) ≤ (d.ν a).im := fun a => by
    have h1 := hR.pre.2.1 a a a
    have h2 : 0 < 1 / d.y a := one_div_pos.2 (hy a)
    have h3 := norm_nonneg (d.G a a)
    refine ⟨by linarith, ?_⟩
    have h4 : (d.y a)⁻¹ ≤ Real.exp (α * t) := by
      rw [← one_div]
      linarith [norm_nonneg (d.ν a)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (hy a)).2 h4
  have hν7 : ∀ a, ‖ν' a‖ + 1 / (ν' a).im ≤ Real.exp (7 * τ * t) := fun a => hcr a
  have hy' : ∀ a, 0 < (ν' a).im := hν'.2.2
  have hyl' : ∀ a, Real.exp (-(7 * τ * t)) ≤ (ν' a).im := fun a => by
    have h2 : ((ν' a).im)⁻¹ ≤ Real.exp (7 * τ * t) := by
      rw [← one_div]
      linarith [hν7 a, norm_nonneg (ν' a)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (hy' a)).2 h2
  have hνn : ∀ a, ‖ν' a‖ ≤ Real.exp (7 * τ * t) := fun a => by
    linarith [hν7 a, one_div_pos.2 (hy' a)]
  -- the two Ward bounds
  have hH : RealSym H := elapsedRoot_rs_native hR.native
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH (elapsedRoot_rs hR.change_all)
  set Gs := (fieldPencil (H + Δall) E d.β ν')⁻¹ with hGs
  set Gb := (fieldPencil (H + Δall) E d.β d.ν)⁻¹ with hGbdef
  have hGbP : gB d Δall = Gb := rootCorrect_gB_eq hR.root.1 hR.resolvent Δall
  have hGbs : ∀ a z, Gb a z = Gb z a := fun a z =>
    congrFun (congrFun (transferSquares_G_symm (E := E) (β := d.β) (ν := d.ν) hHΔ) z) a
  have hGbn : ∀ a z, ‖Gb a z‖ ≤ 2 * Real.exp (5 * τ * t) := fun a z => by
    rw [← hGbP]
    exact (hGbF a).2 z
  have hrow : ∀ x, ∑ a, ‖Gs x a‖ ^ 2 ≤ Real.exp (14 * τ * t) / d.β := fun x => by
    have hw := elapsedRoot_ward (E := E) hHΔ hβ hy' x
    rw [← hGs] at hw
    have hxx : Gs x x = ν' x := (hν'.2.1 x).symm
    rw [hxx] at hw
    have h1 : d.β * (Real.exp (-(7 * τ * t)) * ∑ a, ‖Gs x a‖ ^ 2) ≤ Real.exp (7 * τ * t) := by
      have h2 : Real.exp (-(7 * τ * t)) * ∑ a, ‖Gs x a‖ ^ 2 ≤
          ∑ a, (ν' a).im * ‖Gs x a‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hyl' a) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h2 hβ.le).trans (hw.trans_le ?_)
      exact (Complex.im_le_norm _).trans (hνn x)
    rw [le_div_iff₀ hβ]
    have e : Real.exp (14 * τ * t) = Real.exp (7 * τ * t) * Real.exp (7 * τ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (7 * τ * t) * Real.exp (-(7 * τ * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (7 * τ * t)).le
    rw [e]
    calc (∑ a, ‖Gs x a‖ ^ 2) * d.β
        = (Real.exp (7 * τ * t) * Real.exp (-(7 * τ * t))) *
          ((∑ a, ‖Gs x a‖ ^ 2) * d.β) := by rw [e2, one_mul]
      _ = Real.exp (7 * τ * t) *
          (d.β * (Real.exp (-(7 * τ * t)) * ∑ a, ‖Gs x a‖ ^ 2)) := by ring
      _ ≤ _ := h3
  have hcol : ∀ z, ∑ a, ‖Gb a z‖ ^ 2 ≤ 2 * Real.exp ((5 * τ + α) * t) / d.β := fun z => by
    have hw := elapsedRoot_ward (E := E) hHΔ hβ hy z
    rw [← hGbdef] at hw
    have h1 : d.β * (Real.exp (-(α * t)) * ∑ a, ‖Gb z a‖ ^ 2) ≤
        2 * Real.exp (5 * τ * t) := by
      have h2 : Real.exp (-(α * t)) * ∑ a, ‖Gb z a‖ ^ 2 ≤
          ∑ a, (d.ν a).im * ‖Gb z a‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hνo a).2 (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h2 hβ.le).trans (hw.trans_le ?_)
      exact (Complex.im_le_norm _).trans (hGbn z z)
    have hsum : ∑ a, ‖Gb a z‖ ^ 2 = ∑ a, ‖Gb z a‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [hGbs]
    rw [hsum, le_div_iff₀ hβ]
    have e : Real.exp ((5 * τ + α) * t) = Real.exp (α * t) * Real.exp (5 * τ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (α * t) * Real.exp (-(α * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (α * t)).le
    rw [e]
    calc (∑ a, ‖Gb z a‖ ^ 2) * d.β
        = (Real.exp (α * t) * Real.exp (-(α * t))) * ((∑ a, ‖Gb z a‖ ^ 2) * d.β) := by
          rw [e2, one_mul]
      _ = Real.exp (α * t) * (d.β * (Real.exp (-(α * t)) * ∑ a, ‖Gb z a‖ ^ 2)) := by ring
      _ ≤ Real.exp (α * t) * (2 * Real.exp (5 * τ * t)) := h3
      _ = _ := by ring
  -- the resolvent identity between the two fields
  have hus : IsUnit (fieldPencil (H + Δall) E d.β ν').det := hν'.1
  have hub : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hdiff : fieldPencil (H + Δall) E d.β d.ν - fieldPencil (H + Δall) E d.β ν' =
      (d.β : ℂ) • diagonal (fun a => ν' a - d.ν a) := by
    have hsh := rootCorrect_pencil_shift (H + Δall) E d.β d.ν (fun a => ν' a - d.ν a)
    have e : (fun x => d.ν x + (ν' x - d.ν x)) = ν' := by
      funext x
      ring
    rw [e] at hsh
    rw [hsh, sub_sub_cancel]
  have hres : ∀ x z, Gs x z - Gb x z =
      ∑ a, Gs x a * ((d.β : ℂ) * (ν' a - d.ν a)) * Gb a z := fun x z => by
    have h1 := transferSquares_resolvent _ _ hus hub
    rw [hdiff] at h1
    have h2 := congrFun (congrFun h1 x) z
    rw [Matrix.sub_apply, ← hGs, ← hGbdef] at h2
    rw [h2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show ((d.β : ℂ) • diagonal fun a => ν' a - d.ν a) =
      diagonal (fun a => (d.β : ℂ) * (ν' a - d.ν a)) by
        rw [← diagonal_smul]; rfl, mul_diagonal]
  have hw : ∀ a, ‖ν' a - d.ν a‖ ≤ 2 * Real.exp (7 * τ * t) := fun a => by
    have h1 : Real.exp (α * t) ≤ Real.exp (7 * τ * t) := Real.exp_le_exp.2 (by linarith)
    linarith [norm_sub_le (ν' a) (d.ν a), hνn a, (hνo a).1]
  have hdiffn : ∀ x z, ‖Gs x z - Gb x z‖ ≤ 4 * Real.exp ((33 / 2 * τ + α / 2) * t) := by
    intro x z
    have hcs : (∑ a, ‖Gs x a‖ * ‖Gb a z‖) ^ 2 ≤
        (2 * Real.exp ((19 * τ + α) / 2 * t) / d.β) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine (mul_le_mul (hrow x) (hcol z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (div_nonneg (Real.exp_pos _).le hβ.le)).trans ?_
      have e : Real.exp (14 * τ * t) * Real.exp ((5 * τ + α) * t) =
          Real.exp ((19 * τ + α) / 2 * t) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [div_pow, mul_pow, ← e, div_mul_div_comm, ← sq]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have := mul_pos (Real.exp_pos (14 * τ * t)) (Real.exp_pos ((5 * τ + α) * t))
      linarith
    have hsum : ∑ a, ‖Gs x a‖ * ‖Gb a z‖ ≤ 2 * Real.exp ((19 * τ + α) / 2 * t) / d.β :=
      abs_le_of_sq_le_sq' hcs (div_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) hβ.le)
        |>.2
    rw [hres]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ a, ‖Gs x a * ((d.β : ℂ) * (ν' a - d.ν a)) * Gb a z‖ ≤
        (d.β * (2 * Real.exp (7 * τ * t))) * ∑ a, ‖Gs x a‖ * ‖Gb a z‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      have h2 := mul_le_mul_of_nonneg_left (hw a) hβ.le
      have h3 := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (norm_nonneg (Gs x a)) (norm_nonneg (Gb a z)))
      calc ‖Gs x a‖ * (d.β * ‖ν' a - d.ν a‖) * ‖Gb a z‖
          = d.β * ‖ν' a - d.ν a‖ * (‖Gs x a‖ * ‖Gb a z‖) := by ring
        _ ≤ _ := h3
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
    have e : Real.exp ((33 / 2 * τ + α / 2) * t) =
        Real.exp (7 * τ * t) * Real.exp ((19 * τ + α) / 2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    field_simp
    ring
  have hGsn : ∀ x z, ‖Gs x z‖ ≤ Real.exp (18 * τ * t) := fun x z => by
    have h1 := norm_le_norm_add_norm_sub' (Gs x z) (Gb x z)
    have h2 : Real.exp (5 * τ * t) ≤ Real.exp ((33 / 2 * τ + α / 2) * t) :=
      Real.exp_le_exp.2 (by nlinarith [mul_pos hα ht0])
    have h3 : (6 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h6 : 6 * Real.exp ((33 / 2 * τ + α / 2) * t) ≤ Real.exp (18 * τ * t) := by
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    linarith [hGbn x z, hdiffn x z]
  intro x x' z
  refine max_le ?_ (max_le ?_ (hGsn x' z))
  · have := Real.add_one_le_exp (18 * τ * t)
    linarith
  · exact (hν7 x).trans (Real.exp_le_exp.2 (by linarith))

end AndersonEdge
