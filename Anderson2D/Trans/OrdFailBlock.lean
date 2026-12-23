module

public import Anderson2D.Trans.OrdFailFloor
public import Anderson2D.Trans.OrdFailJoint
public import Anderson2D.Trans.OrdFailMeas
public import Anderson2D.Trans.PathOfFail

/-!
# Prescribed failures at one ordinary return

The tested components at one ordinary return, their neighbourhoods and their short paths satisfy the
hypotheses of Lemma 14 [re:joint], and every failed test leaves a short path on which the normalized
witness is at least `e^{−εT_h}`, `ε = τ/200`, §34.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### The last node before a time -/

/-- Between two nodes on the two sides of a time there is a node before it at distance at most the
mesh. -/
private theorem ordFail_node {n : ℕ} (g : GridNodes n) {δ s : ℝ} (hm : g.mesh ≤ δ)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (ha : gridTime g a ≤ s) (hb : s < gridTime g b) :
    ∃ k, a ≤ k ∧ k < b ∧ gridTime g k ≤ s ∧ s ≤ gridTime g k + δ := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha (not_le.2 hb)
  | succ b hab ih =>
    rcases le_or_gt (gridTime g b) s with h | h
    · refine ⟨b, hab, Nat.lt_succ_self b, h, ?_⟩
      have h1 : gridTime g (b + 1) - gridTime g b ≤ g.mesh := by
        have h2 := le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
          (Set.finite_range _).bddAbove ⟨b, by omega⟩
        refine le_trans (le_of_eq ?_) h2
        unfold gridTime
        congr 2 <;> ext <;> simp <;> omega
      linarith
    · obtain ⟨k, h1, h2, h3⟩ := ih (by omega) h
      exact ⟨k, h1, h2.trans (Nat.lt_succ_self b), h3⟩

section Site

variable {L : ℕ} [NeZero L]

/-! ### The witness of a failed test -/

/-- The two inverse tests without a change: the bounds of (34.13) [trn:logs] on `G` and on
`1/Im ν` imply them. -/
private theorem ordFail_empty {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    {ζ a b : ℝ} (hd : StatePt H 0 d) (hcap : LogCapLe d ζ) (ha : ζ ≤ a) (hb : ζ ≤ b)
    (x : Site L) : InverseTests d 0 ∅ x (Real.exp a) (Real.exp (-b)) := by
  obtain ⟨-, -, -, hroot, hG⟩ := hd
  have hgB : gB d 0 = d.G := by
    unfold gB
    rw [add_zero, hG, Matrix.nonsing_inv_nonsing_inv _ hroot.1]
  unfold InverseTests
  rw [hgB]
  constructor
  · intro w
    have h1 : ∀ a, ((projOn (insert x ∅) * d.G * projOn (insert x ∅)) *ᵥ w) a =
        if a = x then d.G x x * w x else 0 := by
      intro a
      simp only [projOn, mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [Finset.sum_eq_single x]
      · by_cases ha : a = x
        · subst ha
          simp
        · simp [ha]
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : ‖d.G x x‖ ≤ Real.exp a :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x x))).trans
        (Real.exp_le_exp.2 ha)
    calc ∑ a, ‖((projOn (insert x ∅) * d.G * projOn (insert x ∅)) *ᵥ w) a‖ ^ 2
        = ‖d.G x x * w x‖ ^ 2 := by
          rw [Finset.sum_eq_single x]
          · rw [h1, ite_eq_left rfl]
          · intro b _ hb
            rw [h1, ite_eq_right hb]
            simp
          · simp
      _ = ‖d.G x x‖ ^ 2 * ‖w x‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ Real.exp a ^ 2 * ∑ a, ‖w a‖ ^ 2 := by
          gcongr
          exact Finset.single_le_sum (f := fun a => ‖w a‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ x)
  · have h3 : d.G x x = d.ν x := by
      rw [hG]
      exact (hroot.2.1 x).symm
    rw [h3]
    have h1 : ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp ζ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    refine (Real.exp_le_exp.2 (neg_le_neg hb)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (hroot.2.2 x), ← one_div]
    linarith [norm_nonneg (d.ν x)]

/-- The witness data (18.8) [re:witness] of a failed test, for `log Z ≤ θT/10⁵`, `θT ≥ 10` and
`β ≥ Z^{−1/10} e^{−T}`: the decay and far-site rows of the witness hold at these sizes. -/
private theorem ordFail_witness {H Δ : Matrix (Site L) (Site L) ℂ} (d : RespData L) {Z θ T : ℝ}
    {F A : Finset (Site L)} (hgood : JointGood' d H Z T) (hZ : 4 ≤ Z) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθT : 10 ≤ θ * T) (hlog : Real.log Z ≤ θ * T / 10 ^ 5)
    (hβ : Z ^ (-(1 / 10) : ℝ) * Real.exp (-T) ≤ d.β) (hΔ : RealSym Δ)
    (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ (Z ^ (1 / 10 : ℝ)))
    (hF : F.Nonempty) (hFA : F ⊆ A) (hFc : (F.card : ℝ) ≤ Z ^ (1 / 10 : ℝ))
    (hAc : (A.card : ℝ) ≤ Z ^ (1 / 10 : ℝ))
    (hfail : ¬ ∀ x, InverseTests d Δ F x (Real.exp (5 * θ * T)) (Real.exp (-(2 * θ * T)))) :
    ∃ isNorm x χ, JointWitness (gB d Δ) F A Z θ T isNorm x χ := by
  obtain ⟨hH, hroot, hG, hent, hy, R₀, S₀, hR, hS, hR₀, hS₀⟩ := hgood
  have hZ0 : 0 < Z := by linarith
  have hT : 10 ≤ T := by nlinarith
  have hθTT : θ * T ≤ T := mul_le_of_le_one_left (by linarith) hθ1
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log Z := ⟨_, rfl⟩
  have hZl : Z = Real.exp l := by rw [hl, Real.exp_log hZ0]
  have hl0 : 0 ≤ l := hl ▸ Real.log_nonneg (by linarith)
  have hlθ : l ≤ θ * T / 10 ^ 5 := hl ▸ hlog
  have hlT : l ≤ T / 10 ^ 5 := by linarith
  have hβl : Real.exp (-(l / 10) - T) ≤ d.β := by
    refine le_trans (le_of_eq ?_) hβ
    rw [Real.rpow_def_of_pos hZ0, ← hl, ← Real.exp_add]
    congr 1
    ring
  have hβ0 : 0 < d.β := (Real.exp_pos _).trans_le hβl
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hS₀0 : 0 ≤ S₀ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS 0)
  -- the decay row at rate `e^{−3T/2}`
  have hCT : S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1) ≤ d.β * Z⁻¹ / 2 := by
    have ht1 : Real.exp (-(11 * T / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h1 : Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1 ≤ 2 * Real.exp (-(11 * T / 8)) := by
      have ha : Real.exp (-(3 * T / 2)) * R₀ ≤ Real.exp (-(11 * T / 8)) := by
        refine (mul_le_mul_of_nonneg_left hR₀ (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 := Real.abs_exp_sub_one_le (x := Real.exp (-(11 * T / 8)))
        (by rwa [abs_of_pos (Real.exp_pos _)])
      rw [abs_of_pos (Real.exp_pos (-(11 * T / 8)))] at h3
      exact (sub_le_sub_right (Real.exp_le_exp.2 ha) 1).trans ((le_abs_self _).trans h3)
    have h5 : 4 * Real.exp (-(5 * T / 4)) ≤ Real.exp (-(l / 10) - T) * Z⁻¹ := by
      refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
      rw [hZl, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1)
        ≤ S₀ * (2 * Real.exp (-(11 * T / 8))) := mul_le_mul_of_nonneg_left h1 hS₀0
      _ ≤ Real.exp (T / 8) * (2 * Real.exp (-(11 * T / 8))) :=
          mul_le_mul_of_nonneg_right hS₀ (by positivity)
      _ = 2 * Real.exp (-(5 * T / 4)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (-(l / 10) - T) * Z⁻¹ / 2 := by linarith
      _ ≤ d.β * Z⁻¹ / 2 := by gcongr
  -- the far-site row
  have hfar : 8 * Z ^ 2 * (1 + Z / d.β) ^ 4 ≤ Real.exp (2 * Real.exp (3 * T / 2)) := by
    have h1 : Z / d.β ≤ Real.exp (11 * l / 10 + T) := by
      rw [div_le_iff₀ hβ0]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hβl (Real.exp_pos _).le)
      rw [hZl, ← Real.exp_add]
      congr 1
      ring
    have h3 : 1 + Z / d.β ≤ Real.exp (1 + (11 * l / 10 + T)) := by
      have : 1 ≤ Real.exp (11 * l / 10 + T) := Real.one_le_exp (by linarith)
      rw [Real.exp_add 1]
      nlinarith
    have h0 : 0 ≤ 1 + Z / d.β := by have := div_nonneg hZ0.le hβ0.le; linarith
    calc 8 * Z ^ 2 * (1 + Z / d.β) ^ 4
        ≤ Real.exp 3 * Real.exp l ^ 2 * Real.exp (1 + (11 * l / 10 + T)) ^ 4 := by
          rw [← hZl]
          exact mul_le_mul (mul_le_mul_of_nonneg_right h8 (sq_nonneg _))
            (pow_le_pow_left₀ h0 h3 4) (pow_nonneg h0 4) (by positivity)
      _ = Real.exp (3 + 2 * l + 4 * (1 + (11 * l / 10 + T))) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          push_cast
          rfl
      _ ≤ Real.exp (2 * Real.exp (3 * T / 2)) := Real.exp_le_exp.2 (by
          have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * T / 2 by linarith)
          have h6 : 10 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
          nlinarith)
  have hθ₁ : 4 * Z ^ 3 ≤ Real.exp (5 * θ * T) := by
    calc 4 * Z ^ 3 ≤ Real.exp 2 * Real.exp l ^ 3 := by
          rw [← hZl]
          exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hZ0.le 3)
      _ = Real.exp (2 + 3 * l) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          norm_num
      _ ≤ Real.exp (5 * θ * T) := Real.exp_le_exp.2 (by linarith)
  have hθ₂ : Z ≤ Real.exp (2 * θ * T) / 2 := by
    rw [le_div_iff₀ two_pos]
    calc Z * 2 ≤ Real.exp l * Real.exp 1 := by
          rw [← hZl]
          exact mul_le_mul_of_nonneg_left h2 hZ0.le
      _ = Real.exp (l + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * θ * T) := Real.exp_le_exp.2 (by linarith)
  exact joint_witness_of_fail' d hH hroot hG hβ0 hZ hent hy hR hS hCT hfar hΔ hΔF hΔn hF hFA
    hFc hAc hθ (by linarith) hθ₁ hθ₂ hfail

/-- A ball of the torus has at most `(2r + 1)²` sites. -/
private theorem ordFail_ball {L : ℕ} [NeZero L] (z : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site L => torusDist x z ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun k => (z.1 + (k.1 : ZMod L), z.2 + (k.2 : ZMod L)) := by
    have key : ∀ a b : ZMod L, cyclicDist a b ≤ r →
        ∃ k : ℤ, k ∈ Finset.Icc (-(r : ℤ)) r ∧ b + (k : ZMod L) = a := by
      intro a b hab
      unfold cyclicDist at hab
      rcases min_le_iff.1 hab with h | h
      · refine ⟨((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · refine ⟨-((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    intro x hx
    have h2 : torusDist x z ≤ r := (Finset.mem_filter.1 hx).2
    unfold torusDist at h2
    obtain ⟨k, hk, hk'⟩ := key x.1 z.1 ((le_max_left _ _).trans h2)
    obtain ⟨m, hm, hm'⟩ := key x.2 z.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.2 ⟨(k, m), Finset.mem_product.2 ⟨hk, hm⟩, Prod.ext hk' hm'⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

end Site

/-! ### The scalar rows of the joint lemma -/

/-- The constant of the path extraction. -/
def ordFailBlock_Cp : ℝ := trn_path.choose

/-- A failed test at a state with (34.13)-type bounds at the exponent `αT` leaves the witness data
(18.8) [re:witness] and a short path near the support on which the normalized witness is at least
`e^{−τT/200}`. -/
private theorem ordFail_path {L : ℕ} [NeZero L] {H Δ : Matrix (Site L) (Site L) ℂ}
    {d : RespData L} {F A : Finset (Site L)} {v : Site L → ℝ} {u Y τ α T K : ℝ} {kk : ℕ}
    (hs : StatePt H 0 d) (hβ : d.β = K⁻¹ * Real.exp (-T)) (hm : d.m = K)
    (hcap : LogCapLe d (α * T)) (hgood : JointGood' d H (Real.exp (α * T)) T) (hK1 : 1 ≤ K)
    (hKZ : K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ)) (hZ4 : 4 ≤ Real.exp (α * T)) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 40000) (hα1 : 1 ≤ α * T) (hατ : 10 ^ 5 * (α * T) ≤ τ * T)
    (hCp : ordFailBlock_Cp ≤ τ * T) (hkk1 : 1 ≤ kk) (hkk : (kk : ℝ) ≤ τ * T / 800)
    (hkL : 4 * kk + 2 < L)
    (hΔ : RealSym Δ) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0)
    (hΔn : OpNormLe Δ (Real.exp (α * T) ^ (1 / 10 : ℝ))) (hF : F.Nonempty) (hFA : F ⊆ A)
    (hFc : (F.card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hAc : (A.card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ)) (hu : |u| ≤ 4) (hY0 : 0 < Y)
    (hlogY : -(α * T) ≤ Real.log Y)
    (hnat : ∀ z, (∃ y ∈ F, torusDist z y ≤ 2 * kk + 2) → |v z| ≤ 1 ∧
      ∀ z', (H + Δ) z z' = ctNative Y u v z z')
    (hfail : ¬ ∀ x, InverseTests d Δ F x (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T)))) :
    ∃ isNorm x χ, JointWitness (gB d Δ) F A (Real.exp (α * T)) τ T isNorm x χ ∧
      ∃ p : Fin kk → Site L, IsShortPath p ∧ (∀ i, ∃ y ∈ F, torusDist (p i) y ≤ 2 * kk) ∧
        ∀ i, Real.exp (-(τ / 200 * T)) ≤ ‖jointWitnessVec (gB d Δ) F χ (p i)‖ := by
  have hK0 : 0 < K := by linarith
  have hZ0 := Real.exp_pos (α * T)
  have hT0 : 0 < T := by
    have h1 : 0 < τ * T := by linarith
    exact (pos_iff_pos_of_mul_pos h1).1 hτ
  have hτT : τ * T ≤ T / 40000 := by
    have := mul_le_mul_of_nonneg_right hτ1 hT0.le
    linarith
  have hβZ : Real.exp (α * T) ^ (-(1 / 10) : ℝ) * Real.exp (-T) ≤ d.β := by
    rw [hβ, Real.rpow_neg hZ0.le]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hK0 hKZ) (Real.exp_pos _).le
  obtain ⟨b, x, χ, hJ⟩ := ordFail_witness d hgood hZ4 hτ (by linarith)
    (by linarith) (by rw [Real.log_exp, le_div_iff₀ (by norm_num)]; linarith) hβZ
    hΔ hΔF hΔn hF hFA hFc hAc hfail
  have h20 := mul_le_mul_of_nonneg_left ord_log20.le (Nat.cast_nonneg (α := ℝ) kk)
  obtain ⟨p, p1, -, p3, p4⟩ := trn_path.choose_spec.2 L H Δ d F A v u Y (α * T) τ T kk b x χ hs
    (by rw [hβ, hm]; ring) hΔ hcap hu hY0 hlogY
    (by
      rw [hβ]
      have h1 : Real.exp (-(α * T)) ≤ Y := by
        rw [← Real.exp_log hY0]
        exact Real.exp_le_exp.2 hlogY
      refine le_trans ?_ h1
      rw [mul_assoc, ← Real.exp_add]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hK1)).trans ?_
      exact Real.exp_le_exp.2 (by linarith))
    hτ (by linarith) hα1 hατ hCp hkk1 hkL (by linarith) hnat hJ
  refine ⟨b, x, χ, hJ, p, p1, p3, fun i => le_trans ?_ (p4 i)⟩
  rw [← Real.exp_log (show (0 : ℝ) < 20 by norm_num), ← Real.exp_natCast_mul, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (neg_le_neg (by linarith))

/-- The rows of Lemma 14 [re:joint] at one ordinary return, beside `OrdFailFloor_Row`. -/
structure OrdFailBlock_Row (lo : TrnLow) (pr : CenPar) (M : ℝ) : Prop where
  /-- The start is before `τT_1`. -/
  h61 : 61 ≤ pr.C₁ * pr.τ
  /-- The polynomial sizes are below `e^{αT/10}`. -/
  hα10 : 10 * (lo.D₂ + 8) ≤ pr.C₁ * pr.α
  /-- The height is above `e^{−αT}`. -/
  hcq : |Real.log lo.cq| ≤ pr.C₁ * pr.α
  /-- The paths are long. -/
  hk0 : 800 * ((⌈24 * (3 * pr.τ + 7) / (lo.d₁ / 2 * pr.τ)⌉₊ : ℝ) + 1) ≤ pr.C₁ * pr.τ
  /-- The constant of the path extraction. -/
  hCp : ordFailBlock_Cp ≤ pr.C₁ * pr.τ
  /-- A return is before the window of the next one. -/
  hRsτ : 1 ≤ pr.Rs * pr.τ
  /-- The exponent of the mesh. -/
  hAF : 0 ≤ pr.AF
  /-- The rank against the length of the paths. -/
  hd : dPow M (-(6 / 100000)) ≤ lo.d₁ / 144
  /-- `M` is large. -/
  hM4 : 8 ≤ M ^ (1 / 4 : ℝ)

/-- The rows hold in the order of the constants. -/
theorem ord_big_order (lo : TrnLow) (hlo : lo.OK) : InOrder fun pr _ M =>
    OrdFailBlock_Row lo pr M := by
  have hd₁ : 0 < lo.d₁ := hlo.2.2.2.1
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  filter_upwards [self_mem_nhdsWithin] with α hα
  replace hτ : 0 < τ := hτ
  replace hα : 0 < α := hα
  refine Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (61 / τ), eventually_ge_atTop (10 * (lo.D₂ + 8) / α),
    eventually_ge_atTop (|Real.log lo.cq| / α), eventually_ge_atTop
      (800 * ((⌈24 * (3 * τ + 7) / (lo.d₁ / 2 * τ)⌉₊ : ℝ) + 1) / τ),
    eventually_ge_atTop (ordFailBlock_Cp / τ)] with C₁ h1 h2 h3 h4 h5
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (1 / τ)] with Rs h6
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => Eventually.of_forall
    fun H₃ e _ => Eventually.of_forall fun cv => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with AF h7
  refine Eventually.of_forall fun N0 => ?_
  have h8 : Tendsto (fun M : ℝ => dPow M (-(6 / 100000))) atTop (𝓝 0) := by
    have h9 := tendsto_rpow_neg_atTop (show (0 : ℝ) < 6 / 100000 / 10000 by norm_num)
    refine h9.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM.le]
    congr 1
    ring
  filter_upwards [h8.eventually_le_const (show 0 < lo.d₁ / 144 by positivity),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 8] with M h9 h10
  exact ⟨(div_le_iff₀ hτ).1 h1, (div_le_iff₀ hα).1 h2, (div_le_iff₀ hα).1 h3, (div_le_iff₀ hτ).1 h4,
    (div_le_iff₀ hτ).1 h5, (div_le_iff₀ hτ).1 h6, h7, h9, h10⟩

/-! ### The neighbourhood of a tested component -/

section Host

variable {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}

/-- The `M²` neighbourhood of the residual cells has at most `(2M² + 1)²` sites per cell. -/
private theorem ordFail_nb_card (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) :
    ((h.nb M ω S).card : ℝ) ≤ ((h.rs ω).supp S).card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : h.nb M ω S ⊆ ((h.rs ω).supp S).biUnion fun z =>
      Finset.univ.filter fun x : Site h.L => torusDist x z ≤ ⌊M ^ 2⌋₊ := by
    intro x hx
    unfold CenHost.nb at hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hd⟩⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ordFail_ball z ⌊M ^ 2⌋₊)
  have h3 : ((h.nb M ω S).card : ℝ) ≤
      ((h.rs ω).supp S).card * (2 * (⌊M ^ 2⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (⌊M ^ 2⌋₊ : ℝ) ≤ M ^ 2 := Nat.floor_le (by positivity)
  gcongr

/-- A site belongs to the neighbourhood of a component iff it is near a residual cell. -/
private theorem ordFail_mem_nb {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} :
    x ∈ h.nb M ω S ↔ ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  unfold CenHost.nb
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- Near the residual cells of a tested component no other outstanding supertile has a cell, so the
native row is restored by the change of that component alone. -/
private theorem ordFail_native_row (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M)
    (hD₂ : 0 ≤ lo.D₂)
    {ω : h.Ω} (hω : ω ∈ h.warm) {i : ℕ} (hiJ : i + 1 ≤ lvJ pr M)
    (hnat : ctNative h.Y h.u (h.v ω (h.R.ret (i + 1))) =
      h.Href ω i (h.R.ret (i + 1)) + (h.rs ω).Δ (h.outAt pr M ω i))
    {S : Finset (TileIndex h.N₁ h.N₂)} (hS : h.Tst pr M ω (i + 1) S) {x z : Site h.L}
    (hx : x ∈ (h.rs ω).supp S) (hxz : (torusDist x z : ℝ) ≤ Real.exp (10 * tN h.R (i + 1)))
    (z' : Site h.L) :
    (h.Href ω i (h.R.ret (i + 1)) + (h.rs ω).Δ S) z z' =
      ctNative h.Y h.u (h.v ω (h.R.ret (i + 1))) z z' := by
  classical
  have hres := (ok.resid ω hω).1
  have hS' : S ∈ comps ((h.gdT pr M ω).act (i + 1)) (h.outAt pr M ω i) := hS.1
  have hsub := graphs_subset hS'
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  have hfar : ∀ A' ∈ h.outAt pr M ω i \ S, z ∉ (h.rs ω).cells A' := by
    intro A' hA' hz
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.1 hA'
    have hne : A ≠ A' := fun h' => hn (h' ▸ hA)
    refine absurd hxz (not_le.2 (ord_far ok hr.hlog (by linarith [hr.h8]) (by linarith [hr.hC₁]) ω
      (Nat.succ_pos i) hiJ hne (fun hadj => hn ?_) ((hres A).2.2.1 x hxA)
      ((hres A').2.2.1 z hz)))
    have h1 := graphs_compOf_adj (G := (h.gdT pr M ω).act (i + 1)) (hsub hA) ho hadj
    rw [graphs_eq_compOf hS' hA] at h1
    exact h1 ▸ graphs_self_mem _ ho
  have h3 : (h.rs ω).Δ (h.outAt pr M ω i) z z' = (h.rs ω).Δ S z z' := by
    unfold Resid.Δ
    rw [← Finset.sum_sdiff hsub, Matrix.add_apply, Matrix.sum_apply,
      Finset.sum_eq_zero fun A' hA' => ?_, zero_add]
    obtain ⟨-, -, -, h1, h2, -⟩ := hres A'
    rw [Matrix.add_apply, h1 z z' (Or.inl (hfar A' hA')), zero_add, rdiag, diagonal_apply]
    split_ifs
    · rw [h2 z (hfar A' hA'), Complex.ofReal_zero]
    · rfl
  rw [hnat, Matrix.add_apply, Matrix.add_apply, h3]

/-- The site sets of the short paths with `kk` sites in `A`. -/
def ordFailBlock_pairs {L : ℕ} [NeZero L] (kk : ℕ) (A : Finset (Site L)) :
    Finset (Finset (Site L) × Finset (Site L)) := by
  classical
  exact (Finset.univ.filter fun p : Fin kk → Site L => IsShortPath p ∧ ∀ i, p i ∈ A).image
    fun p => (Finset.univ.image p, Finset.univ.image p)

/-- A pair comes from a short path in `A`. -/
theorem ord_mem_pairs {L : ℕ} [NeZero L] {kk : ℕ} {A : Finset (Site L)}
    {q : Finset (Site L) × Finset (Site L)} : q ∈ ordFailBlock_pairs kk A ↔
      ∃ p : Fin kk → Site L, IsShortPath p ∧ (∀ i, p i ∈ A) ∧
        (Finset.univ.image p, Finset.univ.image p) = q := by
  classical
  simp only [ordFailBlock_pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc]

/-- No draw is truncated: an event. -/
theorem ord_untr_meas (h : TrnHost) : MeasurableSet h.Untr := by
  have e1 : h.Untr = ⋂ k ∈ Finset.range h.n, ⋂ x : Site h.L,
      {ω | |drawAt ω k x| ≤ (h.R.leg 0).x} := by
    ext ω
    simp [CenHost.Untr]
  rw [e1]
  refine Finset.measurableSet_biInter _ fun k hk => MeasurableSet.iInter fun x => ?_
  have hk' : k < h.n := Finset.mem_range.1 hk
  have h1 : Measurable fun ω : h.Ω => drawAt ω k x := by
    simp only [drawAt, dite_eq_left hk']
    exact (measurable_pi_apply x).comp ((measurable_pi_apply (⟨k, hk'⟩ : Fin h.n)).comp
      (measurable_fst.comp measurable_snd))
  exact measurableSet_le (continuous_abs.measurable.comp h1) measurable_const

set_option maxHeartbeats 1000000 in
-- the proof checks all hypotheses of the joint lemma at one return
/-- (34.7) [trn:joint] at one evolution, from the scalar rows, the ranks of the tested components
and the native identity at the ordinary returns. -/
theorem ord_fail_of_rows (hlo : lo.OK) (hr : OrdFailFloor_Row lo pr M)
    (hb : OrdFailBlock_Row lo pr M)
    (ok : h.OK lo pr e M)
    (hrk : ∀ ω ∈ h.warm, ∀ m, 1 ≤ m → m ≤ lvJ pr M → ∀ P, h.Tst pr M ω m P →
      (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M m ∧
        (h.rs ω).D P = (h.rs ω).Δ P)
    (hnat : ∀ ω ∈ h.warm ∩ h.Untr, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → h.Reach ω j →
      ctNative h.Y h.u (h.v ω (h.R.ret j)) =
        h.Href ω (j - 1) (h.R.ret j) + (h.rs ω).Δ (h.outAt pr M ω (j - 1)))
    {i : ℕ} (hiJ : i + 1 ≤ lvJ pr M) (Q : Finset (Finset (TileIndex h.N₁ h.N₂))) :
    JointFailureBound h.μ (gridPast (h.R.ret i))
      {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ (∀ x, |h.v ω (h.R.ret (i + 1)) x| ≤ 1) ∧ h.Reach ω (i + 1) ∧
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
          lo.κm (i + 1) ∧ h.OrdFloor lo pr M (i + 1) ω ∧
        ∀ P ∈ Q, h.Tst pr M ω (i + 1) P ∧ ¬ Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) P}
      (Real.exp (-(lo.d₁ * pr.τ / 100 * Q.card * lvTk pr M (i + 1)))) := by
  classical
  have hlo' := hlo
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩, hκ, -, hd₁, hd₁'⟩ :=
    hlo'
  obtain ⟨-, hH₁, hτ, hτ', hα, hα', hH₂, hC₁, hRs, -, hcv1, h8, hlog, -, -, -, -, hlogT, -⟩ := id hr
  obtain ⟨h61, hα10, hcqα, hk0, hCp, hRsτ, hAF, hdr, hM4⟩ := hb
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hlog0 : 0 < Real.log M := by linarith
  have hτ40 : pr.τ ≤ 1 / 40000 := hτ'.trans (min_le_left _ _)
  have hC₁0 : 0 < pr.C₁ := by linarith
  obtain ⟨hK34, hKM, -⟩ := ord_K ok hr hCq
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hY0 : 0 < h.Y := hcq.trans_le ok.range.2.1
  have hm1 : 1 ≤ i + 1 := by omega
  obtain ⟨hTge, hTle⟩ := ord_time_bd ok hr (by linarith) hm1 hiJ
  have hTlev := (ord_time ok hm1 hiJ).1
  have hθ : lvθ pr M (i + 1) = pr.τ := ite_eq_left hiJ
  obtain ⟨T, hT⟩ : ∃ T, T = tN h.R (i + 1) := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = pathLen (cPath pr) pr.C₁ pr.Rs M (i + 1) := ⟨_, rfl⟩
  rw [← hT] at hTge hTle hTlev
  have hLT : ∀ {a b : ℝ}, 0 ≤ b → a ≤ pr.C₁ * b → a * Real.log M ≤ b * T := by
    intro a b hb h1
    have h2 := mul_le_mul_of_nonneg_right h1 hlog0.le
    have h3 := mul_le_mul_of_nonneg_left hTge hb
    linarith
  have hC₁T : 4000 * (lo.D₂ + 1) * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right hC₁ hlog0.le).trans hTge
  have hΛT : 40000 * Real.log M ≤ T := by
    refine (mul_le_mul_of_nonneg_right ?_ hlog0.le).trans hC₁T
    linarith
  have hT1 : 40000 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hTM : T ≤ M := by
    refine hTle.trans (mul_le_of_le_one_right hM0.le ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM1 (by norm_num)) (by norm_num)
  -- the exponents
  have hτT61 : 61 * Real.log M ≤ pr.τ * T := hLT hτ.le h61
  have hαT10 : 10 * (lo.D₂ + 8) * Real.log M ≤ pr.α * T := hLT hα.le hα10
  have hαT1 : 10 * (lo.D₂ + 8) ≤ pr.α * T :=
    (le_mul_of_one_le_right (by linarith) hlog).trans hαT10
  have hcqT : |Real.log lo.cq| ≤ pr.α * T :=
    (le_mul_of_one_le_right (abs_nonneg _) hlog).trans (hLT hα.le hcqα)
  have hCpT : ordFailBlock_Cp ≤ pr.τ * T := by
    have h1 : 1 ≤ ordFailBlock_Cp := trn_path.choose_spec.1
    exact (le_mul_of_one_le_right (by linarith) hlog).trans (hLT hτ.le hCp)
  have hατT : 10 ^ 5 * (pr.α * T) ≤ pr.τ * T := by
    have := mul_le_mul_of_nonneg_right hα' hT0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)] at this
    linarith
  have hτTT : pr.τ * T ≤ T / 40000 := by
    have := mul_le_mul_of_nonneg_right hτ40 hT0.le
    linarith
  have hZpow : ∀ {x : ℝ}, x ≤ lo.D₂ + 8 → M ^ x ≤ Real.exp (pr.α * T) ^ (1 / 10 : ℝ) := by
    intro x hx
    rw [Real.rpow_def_of_pos hM0, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hx hlog0.le
    linarith
  -- the length of the paths
  have hkk0 : (⌈24 * (3 * pr.τ + 7) / (lo.d₁ / 2 * pr.τ)⌉₊ : ℝ) + 1 ≤ pr.τ * T / 800 := by
    have h1 := (le_mul_of_one_le_right (by positivity) hlog).trans (hLT hτ.le hk0)
    linarith
  have hkkT : cPath pr * levelTime pr.C₁ pr.Rs M (i + 1) = pr.τ * T / 800 := by
    rw [cPath, hTlev]
    ring
  have hkkle : (kk : ℝ) ≤ pr.τ * T / 800 := by
    rw [hkk, pathLen, hkkT]
    exact Nat.floor_le (by positivity)
  have hkkc : ⌈24 * (3 * pr.τ + 7) / (lo.d₁ / 2 * pr.τ)⌉₊ ≤ kk := by
    rw [hkk, pathLen, hkkT]
    exact Nat.le_floor (by linarith)
  have hkkc' : 24 * 7 ≤ lo.d₁ / 2 * pr.τ * kk := by
    have h1 : 24 * (3 * pr.τ + 7) / (lo.d₁ / 2 * pr.τ) ≤ kk :=
      (Nat.le_ceil _).trans (by exact_mod_cast hkkc)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hkk1 : 1 ≤ kk := by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · rw [h0] at hkkc'
      norm_num at hkkc'
    · exact h0
  have hkkM : (kk : ℝ) ≤ M := by linarith
  have hkM : (kk : ℝ) ≤ M / 8 := by linarith
  -- the sizes of the torus
  have hp : pVol h.L = 1 + 2 * Real.log h.L := by
    unfold pVol
    rw [Real.log_pow]
    norm_num
  have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
  have hLM : M ^ 4 ≤ (h.L : ℝ) := by
    have h1 := ok.vol.2
    rw [← Real.log_le_log_iff (by positivity) hL0, Real.log_pow]
    push_cast
    linarith
  have hM22 : 8 * M ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h8 hM0.le
  have hM24 : 8 * M ≤ M ^ 4 := by
    have h1 : 8 ≤ M ^ 3 := h8.trans (le_self_pow₀ hM1 (by norm_num))
    calc 8 * M ≤ M ^ 3 * M := mul_le_mul_of_nonneg_right h1 hM0.le
      _ = M ^ 4 := by ring
  -- the window
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hret : h.R.ret i < h.R.ret (i + 1) := ok.coh.1 (Nat.lt_succ_self i)
  have hretn : h.R.ret (i + 1) ≤ h.n :=
    (ok.coh.1.monotone (by omega : i + 1 ≤ lvJ pr M + 500)).trans ok.nodes.2.le
  have hmesh : (h.R.leg 0).g.mesh ≤ 1 / 8 := by
    obtain ⟨-, -, -, -, ⟨-, -, -, -, hVN, hmc, -⟩, -⟩ := hH 0
    have h1 : 8 ≤ Ng := by
      have h2 : (h.L : ℝ) ≤ (h.L : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      linarith
    refine (show (h.R.leg 0).g.mesh ≤ _ from hmc).trans ?_
    calc Ng ^ (-(2 * pr.AF + 36)) ≤ Ng ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / Ng := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h1
  have hstart : gridTime (h.R.leg 0).g (h.R.ret i) ≤ pr.τ * T := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact (show tN h.R 0 ≤ _ from ok.start.2).trans hτT61
    · have h1 : tN h.R i = levelTime pr.C₁ pr.Rs M i := (ord_time ok h0 (by omega)).1
      change tN h.R i ≤ _
      have h2 : T = levelTime pr.C₁ pr.Rs M i * pr.Rs := by
        rw [hTlev]
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        unfold levelTime
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        ring
      have h3 : 0 ≤ levelTime pr.C₁ pr.Rs M i := by unfold levelTime; positivity
      rw [h1, h2]
      have := mul_le_mul_of_nonneg_left hRsτ h3
      linarith
  have hTend : pr.τ * T < gridTime (h.R.leg 0).g (h.R.ret (i + 1)) := by
    change _ < tN h.R (i + 1)
    rw [← hT]
    linarith
  obtain ⟨kn, hkn1, hkn2, hkn3, hkn4⟩ := ordFail_node (h.R.leg 0).g hmesh hret.le hretn hstart hTend
  have hkn' : gridTime (h.R.leg 0).g kn = (h.R.leg 0).g.time ⟨kn, by omega⟩ := by
    unfold gridTime
    congr 1
    exact Fin.ext (min_eq_left (by omega))
  have hkT' : gridTime (h.R.leg 0).g (h.R.ret (i + 1)) =
      (h.R.leg 0).g.time ⟨h.R.ret (i + 1), by omega⟩ := by
    unfold gridTime
    congr 1
    exact Fin.ext (min_eq_left hretn)
  -- the event of the past
  obtain ⟨Ev, hEv⟩ : ∃ Ev : Set h.Ω, Ev = {ω | ω ∈ h.warm ∧ ∀ P : {P // P ∈ Q},
      h.Tst pr M ω (i + 1) P ∧ ((h.rs ω).supp P).Nonempty} := ⟨_, rfl⟩
  have h0i : h.R.ret 0 ≤ h.R.ret i := ok.coh.1.monotone (Nat.zero_le i)
  have h0k : h.R.ret 0 ≤ kn := h0i.trans hkn1
  have hTm : ∀ P, MeasurableSet[gridPast kn] {ω | h.Tst pr M ω (i + 1) P} := fun P =>
    gridPast_mono hkn1 _ (ord_tst_meas (pr := pr) (M := M) ok (j := i + 1) (by omega) P)
  have hFm : ∀ P s, MeasurableSet[gridPast kn] {ω | (h.rs ω).supp P = s} := fun P s =>
    gridPast_mono h0k _ (ord_supp_meas ok P s)
  have hAm : ∀ P s, MeasurableSet[gridPast kn] {ω | h.nb M ω P = s} := fun P s =>
    gridPast_mono h0k _ (ord_nb_meas ok P s)
  have hEvm : MeasurableSet[gridPast kn] Ev := by
    have hw := gridPast_mono h0k _ ok.warmData.2.2
    let _ : MeasurableSpace h.Ω := gridPast kn
    rw [hEv, Set.ofPred_and, Set.ofPred_forall]
    refine hw.inter (MeasurableSet.iInter fun P => ?_)
    rw [Set.ofPred_and]
    refine (hTm P).inter ?_
    have e1 : {ω : h.Ω | ((h.rs ω).supp P).Nonempty} = {ω | (h.rs ω).supp P = ∅}ᶜ := by
      ext ω
      exact Finset.ne_empty_iff_nonempty.symm
    rw [e1]
    exact (hFm P _).compl
  have hw : ∀ ω ∈ Ev, ω ∈ h.warm := fun ω hω => by rw [hEv] at hω; exact hω.1
  have hTs : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, h.Tst pr M ω (i + 1) P := fun P ω hω => by
    rw [hEv] at hω
    exact (hω.2 P).1
  have hne : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, ((h.rs ω).supp P).Nonempty := fun P ω hω => by
    rw [hEv] at hω
    exact (hω.2 P).2
  -- the components
  have hOC : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, OrdComp ((h.rs ω).Δ P) ((h.rs ω).supp P)
      ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ (M ^ (lo.D₂ + 2)) := fun P ω hω =>
    ord_comp ok hr (hw ω hω) hiJ (hTs P ω hω) (hrk ω (hw ω hω) _ hm1 hiJ P (hTs P ω hω))
  have hP2 : (1 : ℝ) ≤ M ^ (lo.D₂ + 2) := Real.one_le_rpow hM1 (by linarith)
  have hFc : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, (((h.rs ω).supp P).card : ℝ) ≤ M ^ (lo.D₂ + 2) := by
    intro P ω hω
    obtain ⟨⟨-, -, t, h1, -, h3⟩, -⟩ := hOC P ω hω
    linarith
  have hAc : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, ((h.nb M ω P).card : ℝ) ≤
      Real.exp (pr.α * T) ^ (1 / 10 : ℝ) := by
    intro P ω hω
    refine (ordFail_nb_card M ω P).trans (le_trans ?_ (hZpow (le_refl (lo.D₂ + 8))))
    have h1 : (2 * M ^ 2 + 1) ^ 2 ≤ M ^ (6 : ℝ) := by
      have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      have h3 : 9 ≤ M ^ 2 := by linarith
      have h4 : (2 * M ^ 2 + 1) ^ 2 ≤ (3 * M ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h5 : (3 * M ^ 2) ^ 2 = 9 * M ^ 4 := by ring
      have h6 : M ^ (6 : ℝ) = M ^ 2 * M ^ 4 := by
        rw [← pow_add]
        exact_mod_cast Real.rpow_natCast M 6
      rw [h6]
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ M ^ 4)
      linarith
    calc (((h.rs ω).supp P).card : ℝ) * (2 * M ^ 2 + 1) ^ 2
        ≤ M ^ (lo.D₂ + 2) * M ^ (6 : ℝ) :=
          mul_le_mul (hFc P ω hω) h1 (by positivity) (by linarith)
      _ = M ^ (lo.D₂ + 8) := by
          rw [← Real.rpow_add hM0]
          congr 1
          ring
  have hFA : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, (h.rs ω).supp P ⊆ h.nb M ω P := fun P ω _ x hx =>
    ordFail_mem_nb.2 ⟨x, hx, by rw [torusDist_self, Nat.cast_zero]; positivity⟩
  have hΔn : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, OpNormLe ((h.rs ω).Δ P)
      (Real.exp (pr.α * T) ^ (1 / 10 : ℝ)) := by
    intro P ω hω x
    obtain ⟨⟨-, -, t, h1, h2, h3⟩, -⟩ := hOC P ω hω
    refine (h2 x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 ?_ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine le_trans ?_ (hZpow (by linarith : lo.D₂ + 2 ≤ lo.D₂ + 8))
    have : (0 : ℝ) ≤ ((h.rs ω).supp P).card := Nat.cast_nonneg _
    linarith
  have hexp10 : 8 * M ^ 2 ≤ Real.exp (10 * T) := by
    have h1 : M ^ 3 ≤ Real.exp (10 * T) := by
      rw [← Real.exp_log (pow_pos hM0 3), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg M)
    calc 8 * M ^ 2 ≤ M * M ^ 2 := h2
      _ = M ^ 3 := by ring
      _ ≤ _ := h1
  have hsep : ∀ ω ∈ Ev, ∀ P P' : {P // P ∈ Q}, P ≠ P' → ∀ x ∈ h.nb M ω P, ∀ z ∈ h.nb M ω P',
      Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ) := by
    intro ω hω P P' hPP x hx z hz
    obtain ⟨x', hx', hxx⟩ := ordFail_mem_nb.1 hx
    obtain ⟨z', hz', hzz⟩ := ordFail_mem_nb.1 hz
    have h1 := ord_sep ok hr (by linarith) (hw ω hω) hm1 hiJ (hTs P ω hω) (hTs P' ω hω)
      (fun hc => hPP (Subtype.ext hc)) x' hx' z' hz'
    rw [← hT] at h1
    have h2 : (torusDist x' z' : ℝ) ≤ torusDist x x' + torusDist x z + torusDist z z' := by
      have h3 := transferSquares_torusDist_triangle x' x z'
      have h4 := transferSquares_torusDist_triangle x z z'
      rw [transferSquares_torusDist_comm x' x] at h3
      exact_mod_cast h3.trans (by omega)
    linarith [sq_nonneg M]
  -- the events at the return
  obtain ⟨Good, hGood⟩ : ∃ Good : Set h.Ω, Good = {ω | ω ∈ Ev ∧ ω ∈ h.Untr ∧
      (∀ x, |h.v ω (h.R.ret (i + 1)) x| ≤ 1) ∧ h.Reach ω (i + 1) ∧
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
          lo.κm (i + 1) ∧ h.OrdFloor lo pr M (i + 1) ω} := ⟨_, rfl⟩
  have hGm : MeasurableSet Good := by
    rw [hGood]
    simp only [Set.ofPred_and]
    refine (gridPast_le kn _ hEvm).inter ((ord_untr_meas h).inter (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))))
    · rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
      exact continuous_abs.measurable.comp ((measurable_pi_apply x).comp
        ((ord_v_meas ok (ok.coh.1.monotone (Nat.zero_le (i + 1)))).mono (gridPast_le _) le_rfl))
    · exact gridPast_le _ _ (uniform_reach_meas h.R ok.coh _ _ _ _ _ _ hH (i + 1))
    · exact gridPast_le _ _ (ord_retGood_meas h.R ok.coh _ _ _ _ _ _ hH _ _ _ _ _ _ _ _ _ _ _ hm1)
    · exact gridPast_le _ _ (ord_floor_meas ok (by omega))
  -- the state at the return
  have hK1' : (h.R.leg 0).γ = 1 / h.K M := ok.scale.2
  have hst : ∀ ω ∈ Good, StatePt (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)) ∧
      (h.dR ω (i + 1)).β = (h.K M)⁻¹ * Real.exp (-T) ∧ (h.dR ω (i + 1)).m = h.K M ∧
      LogCapLe (h.dR ω (i + 1)) (pr.α * T) ∧
      JointGood' (h.dR ω (i + 1)) (h.Href ω i (h.R.ret (i + 1))) (Real.exp (pr.α * T)) T := by
    intro ω hω
    rw [hGood] at hω
    obtain ⟨hE, -, -, -, hRG, -⟩ := hω
    obtain ⟨Δc, Sc, ⟨t1, t2, t3, t4, t5, -, -, -, -, t10, -⟩, -⟩ :=
      ord_state hlo hr ok (hw ω hE) (hrk ω (hw ω hE)) hiJ hRG
    have hm : (h.dR ω (i + 1)).m = h.K M := by
      rw [ord_dR ok ω i]
      exact one_div_one_div _
    rw [← hT, hm] at t5
    have hβ : (h.dR ω (i + 1)).β = (h.K M)⁻¹ * Real.exp (-T) := by
      rw [t5]
      ring
    have hcap : LogCapLe (h.dR ω (i + 1)) (pr.α * T) := by
      have h1 := hRG.1.1
      rw [← hT] at h1
      exact h1
    have hβ0 : 0 < (h.dR ω (i + 1)).β := by rw [hβ]; positivity
    refine ⟨⟨t1, t4, hβ0, t2, t3⟩, hβ, hm, hcap, t1, t2, ?_, fun x z => ?_, fun x => ?_, _, _,
      t10.1, t10.2, ?_, ?_⟩
    · rw [t3]
      rfl
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))
    · have h1 : ‖(h.dR ω (i + 1)).ν x‖ + 1 / ((h.dR ω (i + 1)).ν x).im ≤ Real.exp (pr.α * T) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
      rw [inv_le_comm₀ (Real.exp_pos _) (t2.2.2 x), ← one_div]
      linarith [norm_nonneg ((h.dR ω (i + 1)).ν x)]
    all_goals
      rw [hm]
      calc h.K M ^ (2 * lo.D₂) ≤ (M ^ (5 / 4 : ℝ)) ^ (2 * lo.D₂) :=
            Real.rpow_le_rpow hK0.le hKM (by linarith)
        _ = M ^ (5 / 4 * (2 * lo.D₂)) := (Real.rpow_mul hM0.le _ _).symm
        _ ≤ Real.exp (T / 8) := by
            rw [Real.rpow_def_of_pos hM0]
            refine Real.exp_le_exp.2 ?_
            have h1 : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) hlog0.le
            linarith
  have hnatG : ∀ ω ∈ Good, ctNative h.Y h.u (h.v ω (h.R.ret (i + 1))) =
      h.Href ω i (h.R.ret (i + 1)) + (h.rs ω).Δ (h.outAt pr M ω i) := fun ω hω => by
    rw [hGood] at hω
    exact hnat ω ⟨hw ω hω.1, hω.2.1⟩ (i + 1) hm1 (by omega) hω.2.2.2.1
  have hGE : Good ⊆ Ev := fun ω hω => by rw [hGood] at hω; exact hω.1
  -- the joint lemma
  have hrank : (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ) ≤ lo.d₁ / 2 / 72 * kk := by
    have h1 : pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1) ≤ lo.d₁ / 144 * kk := by
      rw [pathRank_eq _ _ _ hM0, ← hkk]
      exact mul_le_mul_of_nonneg_right hdr (Nat.cast_nonneg _)
    have h2 : 0 ≤ lo.d₁ / 144 * kk := by positivity
    refine (Nat.cast_le.2 (Nat.floor_le_floor h1)).trans ((Nat.floor_le h2).trans (le_of_eq ?_))
    ring
  have hcut : pr.α * T + 2 + lo.d₁ / 2 * pr.τ / 12 * T * kk ≤ h.K M ^ 3 / 4 := by
    have h1 : 8 * M ^ 2 ≤ h.K M ^ 3 := by
      calc 8 * M ^ 2 ≤ M ^ (1 / 4 : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right hM4 (sq_nonneg _)
        _ = (M ^ (3 / 4 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM0, ← Real.rpow_natCast,
              ← Real.rpow_mul hM0.le]
            norm_num
        _ ≤ h.K M ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) hK34 3
    have h2 : T * kk ≤ M * M := mul_le_mul hTM hkkM (Nat.cast_nonneg _) hM0.le
    have h3 : lo.d₁ / 2 * pr.τ / 12 ≤ 1 := by
      have : lo.d₁ * pr.τ ≤ 1 * 1 := mul_le_mul hd₁' (by linarith) hτ.le zero_le_one
      linarith
    have h4 : lo.d₁ / 2 * pr.τ / 12 * (T * kk) ≤ 1 * (M * M) :=
      mul_le_mul h3 h2 (by positivity) zero_le_one
    have h5 : M + 2 ≤ M * M := by linarith [sq M]
    have h6 : pr.α * T ≤ M := by linarith [mul_nonneg hα.le hT0.le]
    have h7 : lo.d₁ / 2 * pr.τ / 12 * T * kk = lo.d₁ / 2 * pr.τ / 12 * (T * kk) := by ring
    rw [h7]
    linarith
  have hrate : lo.d₁ * pr.τ / 100 * T * kk + 1 ≤ lo.d₁ / 2 * pr.τ / 12 * T * kk := by
    have h1 := mul_le_mul_of_nonneg_left hkkc' hT0.le
    linarith
  have hZ4 : (4 : ℝ) ≤ Real.exp (pr.α * T) := by linarith [Real.add_one_le_exp (pr.α * T)]
  have hlogV : Real.log (Fintype.card (Site h.L)) ≤ Real.exp T := by
    have h1 : ((Fintype.card (Site h.L) : ℕ) : ℝ) = (h.L : ℝ) ^ 2 := by
      have h2 : Fintype.card (Site h.L) = h.L * h.L := by
        change Fintype.card (ZMod h.L × ZMod h.L) = _
        rw [Fintype.card_prod, ZMod.card]
      rw [h2]
      push_cast
      ring
    have h2 : Real.log ((h.L : ℝ) ^ 2) ≤ pVol h.L := by unfold pVol; linarith
    have h3 : pVol h.L ≤ h.K M := ok.vol.1.trans (mul_le_of_le_one_left hK0.le hcv1)
    have h4 : M ^ (5 / 4 : ℝ) ≤ Real.exp T := by
      rw [Real.rpow_def_of_pos hM0]
      exact Real.exp_le_exp.2 (by linarith)
    rw [h1]
    linarith
  have hKZ : h.K M ≤ Real.exp (pr.α * T) ^ (1 / 10 : ℝ) := hKM.trans (hZpow (by linarith))
  have key := ord_joint_block (L := h.L) (τ := pr.τ) (d₁ := lo.d₁ / 2) (ε := pr.τ / 200)
    (α := pr.α) (T := T) (K := h.K M) (γ := (h.R.leg 0).γ) (r₀ := lo.d₁ * pr.τ / 100 * T * kk)
    (k := kk) (r := ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊) hτ (by linarith) (by linarith)
    (by linarith) (by positivity) le_rfl hα hα'
    (max_le (by rw [div_le_iff₀ hτ]; linarith) (by rw [div_le_iff₀ hα]; linarith)) hkkc hrank
    (h.R.leg 0).g hK1 hK1' hKZ ⟨kn, by omega⟩ ⟨h.R.ret (i + 1), by omega⟩ hkn2
    (by rw [← hkn']; exact hkn3) (by rw [← hkn']; exact hkn4)
    (by rw [← hkT', hT]; rfl) hcut hrate h.P (ι' := {P // P ∈ Q}) Ev hEvm
    (fun P ω => (h.rs ω).supp P) (fun P ω => h.nb M ω P) (fun P ω => (h.rs ω).Δ P)
    (fun P ω => ordFailBlock_pairs kk (h.nb M ω P)) (fun P s => hFm P s) (fun P s => hAm P s) ?_
    (fun P => (ord_Δ_meas ok P).mono (gridPast_mono h0k) le_rfl) hne hFA
    (fun P ω hω => (hFc P ω hω).trans (hZpow (by linarith))) hAc
    (fun P ω hω => (hOC P ω hω).1.2.1) (fun P ω hω => (hOC P ω hω).1.1)
    (fun P ω hω => (hOC P ω hω).2.2) hΔn hsep ?_
    (fun ω => h.Href ω i (h.R.ret (i + 1))) (ordFailMeas_prev h pr M i kn) (ord_prev_meas ok hkn1)
    (fun ω => h.dR ω (i + 1)) Good hGm hGE
    (fun P => {ω | ¬ Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) P})
    (fun P => (gridPast_le _ _ (ord_tests_meas ok _ (i + 1) P)).compl)
    (fun ω hω => ord_ref_inc hY0.ne' (hnatG ω hω))
    (fun ω hω => ⟨(hst ω hω).2.2.2.2, (hst ω hω).2.1⟩)
    ?_ ?_ hlogV
  · intro E hE
    refine le_trans (measure_mono (Set.inter_subset_inter_right E ?_))
      ((key E (gridPast_mono hkn1 _ hE)).trans (le_of_eq ?_))
    · rintro ω ⟨hω, hU, hv, hR, hRG, hFl, hPQ⟩
      have hEω : ω ∈ Ev := by
        rw [hEv]
        refine ⟨hω, fun P => ⟨(hPQ P P.property).1, ?_⟩⟩
        -- the tests pass when the support is empty
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        refine (hPQ P P.property).2 fun x => ?_
        have hT' := (hPQ P P.property).1
        obtain ⟨hc1, -⟩ := ord_comp ok hr hω hiJ hT' (hrk ω hω _ hm1 hiJ P hT')
        have hΔ : (h.rs ω).Δ P = 0 := by
          ext x z
          exact hc1.1 x z (Or.inl (by rw [hcon]; exact Finset.notMem_empty x))
        obtain ⟨Δc, Sc, ⟨t1, t2, t3, t4, t5, -⟩, -⟩ := ord_state hlo hr ok hω (hrk ω hω) hiJ hRG
        have hcap := hRG.1.1
        rw [hΔ, hcon, hθ]
        have h1 : 0 ≤ pr.τ * T := mul_nonneg hτ.le hT0.le
        have h2 : 0 ≤ pr.α * T := mul_nonneg hα.le hT0.le
        rw [← hT] at hcap ⊢
        exact ordFail_empty ⟨t1, t4, by rw [t5]; positivity, t2, t3⟩ hcap (by linarith)
          (by linarith) x
      refine ⟨by rw [hGood]; exact ⟨hEω, hU, hv, hR, hRG, hFl⟩, Set.mem_iInter.2 fun P => ?_⟩
      exact (hPQ P P.property).2
    · congr 3
      rw [Fintype.card_coe, lvTk, ← hTlev, ← hkk]
      ring
  · intro P s
    have hA := hAm P
    let _ : MeasurableSpace h.Ω := gridPast kn
    have e1 : {ω : h.Ω | ordFailBlock_pairs kk (h.nb M ω P) = s} =
        ⋃ s' ∈ {s' : Finset (Site h.L) | ordFailBlock_pairs kk s' = s}, {ω | h.nb M ω P = s'} := by
      ext ω
      simp
    change MeasurableSet {ω : h.Ω | ordFailBlock_pairs kk (h.nb M ω P) = s}
    rw [e1]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s' _ => hA s'
  · intro P ω _ q hq
    obtain ⟨p, -, hp, rfl⟩ := ord_mem_pairs.1 hq
    exact ⟨subset_rfl, Finset.image_subset_iff.2 fun i _ => hp i⟩
  · -- the protected spaces
    intro ω hω P q hq
    obtain ⟨p, hp1, hp2, rfl⟩ := ord_mem_pairs.1 hq
    obtain ⟨⟨-, -, -, hroot, hG⟩, -⟩ := hst ω hω
    have hβ0 : 0 < (h.dR ω (i + 1)).β := by rw [(hst ω hω).2.1]; positivity
    have hFl : h.OrdFloor lo pr M (i + 1) ω := by rw [hGood] at hω; exact hω.2.2.2.2.2
    unfold TrnHost.OrdFloor at hFl
    rw [← hkk, ← hT] at hFl
    obtain ⟨W, w1, w2, w3⟩ := hFl P (hTs P ω (hGE hω)) p hp1 hp2
    refine ⟨W, fun v hv => w1 hv, w2, fun v hv => (w3 v hv).trans (le_of_eq ?_)⟩
    rw [Rq, l2sq]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hy : 0 ≤ (h.dR ω (i + 1)).β * (h.dR ω (i + 1)).y x :=
      mul_nonneg hβ0.le (hroot.2.2 x).le
    rw [← mulVec_mulVec, Rmat, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hy, hG]
    rfl
  · -- every failure leaves a path
    rintro P ω ⟨hω, hfail⟩
    obtain ⟨hs, hβ, hm, hcap, hgood⟩ := hst ω hω
    have hE := hGE hω
    have hv : ∀ x, |h.v ω (h.R.ret (i + 1)) x| ≤ 1 := by rw [hGood] at hω; exact hω.2.2.1
    have hfail' : ¬ ∀ x, InverseTests (h.dR ω (i + 1)) ((h.rs ω).Δ P) ((h.rs ω).supp P) x
        (Real.exp (5 * pr.τ * T)) (Real.exp (-(2 * pr.τ * T))) := by
      have h1 : ¬ Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) P := hfail
      rw [hθ] at h1
      unfold Tests at h1
      rw [← hT] at h1
      exact h1
    have hlogY : -(pr.α * T) ≤ Real.log h.Y := by
      have h1 : Real.log lo.cq ≤ Real.log h.Y := Real.log_le_log hcq ok.range.2.1
      linarith [neg_abs_le (Real.log lo.cq)]
    obtain ⟨b, x, χ, hJ, p, p1, p3, p4⟩ := ordFail_path hs hβ hm hcap hgood hK1 hKZ hZ4 hτ hτ40
      (by linarith) hατT hCpT hkk1 hkkle (by
        have h1 : (4 * kk + 2 : ℝ) < h.L := by linarith
        exact_mod_cast h1)
      (hOC P ω hE).1.2.1 (hOC P ω hE).1.1 (hΔn P ω hE) (hne P ω hE) (hFA P ω hE)
      ((hFc P ω hE).trans (hZpow (by linarith))) (hAc P ω hE)
      (ok.energy.2.trans (by linarith)) hY0 hlogY (v := h.v ω (h.R.ret (i + 1)))
      (fun z hz => by
        obtain ⟨y, hy, hzy⟩ := hz
        refine ⟨hv z, ordFail_native_row ok hr (by linarith) (hw ω hE) hiJ (hnatG ω hω)
          (hTs P ω hE) hy ?_⟩
        rw [← hT, transferSquares_torusDist_comm]
        have h1 : (torusDist z y : ℝ) ≤ 2 * kk + 2 := by exact_mod_cast hzy
        linarith) hfail'
    refine ⟨b, x, χ, hJ, (Finset.univ.image p, Finset.univ.image p), ord_mem_pairs.2
      ⟨p, p1, fun j => ?_, rfl⟩, fun z hz => ?_⟩
    · obtain ⟨y, hy, hd⟩ := p3 j
      have hd' : (torusDist (p j) y : ℝ) ≤ 2 * kk := by exact_mod_cast hd
      exact ordFail_mem_nb.2 ⟨y, hy, by linarith⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact p4 j

end Host

end Anderson2D.Trans
