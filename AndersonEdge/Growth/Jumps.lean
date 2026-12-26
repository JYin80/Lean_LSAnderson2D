module

public import AndersonEdge.Growth.Interval
public import AndersonEdge.Growth.Labels
public import AndersonEdge.Growth.Savings
public import AndersonEdge.Jump.Scales
public import AndersonEdge.Returns.Remote

/-!
# The changes at a return and at the insertion

§38.3 [sub:growth-3]: the change of `Z` and of the fourth powers at a return, from the remote
restoration of §25.6; and (38.5) [eq:L31] at `i`, where labels keep their box and change their site.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp
  Anderson2D.TwoGauss Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {N : ℕ}

/-- The change from the state `d` at `s⁻` to the state `d'` at `s⁺` at a return, for labels that
keep their sites, §38.3 [sub:growth-3]. Without a jump both conditions are trivial. -/
structure RetStep (d d' : RespData l) (w : Fin N → ℝ) (x : Fin N → Site l) (η : ℝ) : Prop where
  /-- The change of `Z`. -/
  change : errSize (weightA w (d'.G.submatrix x x) - weightA w (d.G.submatrix x x)) ≤ η
  /-- The transfer of the fourth norms of the outputs of vectors on the label sites. -/
  fourth : ∀ v : Site l → ℂ, (∀ a ∉ Set.range x, v a = 0) →
    √(outF d' (fun _ => 0) 0 false v) ≤ 2 * √(outF d (fun _ => 0) 0 false v) + η * l2sq v

/-- The change at `i`, §38.3 [sub:growth-3]: the sites of the labels may change, the entries at `s⁺`
are at most `e^b`. -/
structure InsStep (d d' : RespData l) (w : Fin N → ℝ) (x x' : Fin N → Site l) (b η : ℝ) :
    Prop where
  /-- (38.5) [eq:L31]. -/
  change : errSize (weightA w (d'.G.submatrix x' x') - weightA w (d.G.submatrix x x)) ≤ η
  /-- The entries and `1/y` after the change. -/
  entry : ∀ y z, Real.log (2 + (‖d'.G y z‖ + 1 / d'.y y)) ≤ b

/-- Without a jump the conditions at an observation hold with every `η ≥ 0`, §38.1
[sub:growth-1]. -/
theorem retStep_refl (d : RespData l) (w : Fin N → ℝ) (x : Fin N → Site l) {η : ℝ} (hη : 0 ≤ η) :
    RetStep d d w x η := by
  refine ⟨?_, fun v _ => ?_⟩
  · have h0 : errSize (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [errSize, hsSq, diagSum]
    rw [sub_self, h0]
    exact hη
  · have h1 : 0 ≤ l2sq v := Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith [Real.sqrt_nonneg (outF d (fun _ => 0) 0 false v), mul_nonneg hη h1]

/-- The change of `Z` from an operator bound of the change of the kernel on the columns of `U`. -/
private theorem jumps_change {G G' : Matrix (Site l) (Site l) ℂ} {w : Fin N → ℝ}
    (hw : ∀ j, 0 ≤ w j) {x : Fin N → Site l} {U : Finset (Site l)} (hx : ∀ j, x j ∈ U) {η : ℝ}
    (h1 : 0 ≤ η) (hG : OpNormLe ((G' - G) * projOn U) η) :
    errSize (weightA w (G'.submatrix x x) - weightA w (G.submatrix x x)) ≤
      2 * η * ∑ j, w j := by
  have hent : ∀ a j, ‖G' a (x j) - G a (x j)‖ ≤ η := by
    intro a j
    have h := hG (Pi.single (x j) 1)
    have hr : (∑ b, ‖(Pi.single (x j) 1 : Site l → ℂ) b‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single (x j)]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    have hc : ∀ b, (((G' - G) * projOn U) *ᵥ Pi.single (x j) 1) b = G' b (x j) - G b (x j) := by
      intro b
      rw [mulVec_single_one, col_apply, projOn, mul_diagonal, ite_eq_left (hx j), mul_one,
        Matrix.sub_apply]
    rw [hr, mul_one] at h
    simp only [hc] at h
    have h2 := (Finset.single_le_sum (fun b _ => sq_nonneg ‖G' b (x j) - G b (x j)‖)
      (Finset.mem_univ a)).trans h
    exact (sq_le_sq₀ (norm_nonneg _) h1).1 h2
  obtain ⟨D, hD⟩ : ∃ D, D = weightA w (G'.submatrix x x) - weightA w (G.submatrix x x) :=
    ⟨_, rfl⟩
  have hnorm : ∀ i j, ‖D i j‖ ≤ √(w i) * √(w j) * η := by
    intro i j
    have e : D i j = (√(w i) : ℂ) * (√(w j) : ℂ) * (G' (x i) (x j) - G (x i) (x j)) := by
      rw [hD]
      simp only [weightA, rdiag, Matrix.sub_apply, mul_diagonal, diagonal_mul, submatrix_apply]
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hent _ _) (by positivity)
  have hW : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  have hhs : hsSq D ≤ (η * ∑ j, w j) ^ 2 := by
    have h : ∀ i j, ‖D i j‖ ^ 2 ≤ η ^ 2 * (w i * w j) := by
      intro i j
      refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm i j) 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
      ring
    unfold hsSq
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hdiag : diagSum D ≤ η * ∑ j, w j := by
    unfold diagSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (hnorm j j).trans_eq ?_
    rw [Real.mul_self_sqrt (hw j)]
    ring
  have hs : √(hsSq D) ≤ η * ∑ j, w j := by
    refine (Real.sqrt_le_sqrt hhs).trans_eq ?_
    exact Real.sqrt_sq (mul_nonneg h1 hW)
  rw [← hD]
  unfold errSize
  linarith

/-- At order zero the fourth power of the weighted norm of the output is the sum of the fourth
powers of the output divided by the fourth root of the mass. -/
private theorem jumps_outF (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (v : Site l → ℂ) : outF d (fun _ => 0) 0 false v =
      ∑ a, ‖((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  have h0 : srcDer d (fun _ => 0) 0 false = d.G := by simp [srcDer, derIter]
  have hs : srcOut d (fun _ => 0) 0 false v = (Rmat d * d.G) *ᵥ v := by rw [srcOut, h0]
  have hsum : 0 ≤ ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖((Rmat d * d.G) *ᵥ v) a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [outF, hs, wNorm, one_div (4 : ℝ), show (4 : ℝ)⁻¹ = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hsum (by norm_num)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have q : (d.mass a ^ (4 : ℝ)⁻¹) ^ 4 = d.mass a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hc a).le]
    norm_num
  have e4 : (((4 : ℕ) : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by norm_num
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hc a).le _), div_pow,
    e4, q, show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
    inv_mul_eq_div]

/-- A triangle inequality for the root of a sum of fourth powers, with the factor two. -/
private theorem jumps_four {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i ≤ b i + c i) :
    √(∑ i ∈ s, a i ^ 4) ≤ 2 * √(∑ i ∈ s, b i ^ 4) + 2 * √(∑ i ∈ s, c i ^ 4) := by
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  have hC : 0 ≤ ∑ i ∈ s, c i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  have hcs : ∑ i ∈ s, b i ^ 2 * c i ^ 2 ≤ √(∑ i ∈ s, b i ^ 4) * √(∑ i ∈ s, c i ^ 4) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => b i ^ 2) fun i => c i ^ 2).trans_eq ?_
    simp only [← pow_mul]
  have h1 : ∑ i ∈ s, a i ^ 4 ≤
      4 * (∑ i ∈ s, b i ^ 4) + 8 * (∑ i ∈ s, b i ^ 2 * c i ^ 2) + 4 * ∑ i ∈ s, c i ^ 4 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : a i ^ 2 ≤ 2 * b i ^ 2 + 2 * c i ^ 2 := by
      have h3 := pow_le_pow_left₀ (ha i) (h i) 2
      nlinarith [sq_nonneg (b i - c i)]
    have h4 := pow_le_pow_left₀ (sq_nonneg (a i)) h2 2
    nlinarith
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hB, Real.sq_sqrt hC]

/-- The changes at a return from the remote bounds of §25.6 for the kernel and for the outputs, for
labels near the surviving tiles, §38.3 [sub:growth-3]. -/
theorem retStep_of_remote {d d' : RespData l} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    {x : Fin N → Site l} {U : Finset (Site l)} (hx : ∀ j, x j ∈ U) {η₁ η₂ : ℝ} (h1 : 0 ≤ η₁)
    (h2 : 0 ≤ η₂) (hβ : 0 < d.β ∧ 0 < d'.β) (hy : ∀ a, 0 < d.y a ∧ 0 < d'.y a)
    (hm : 0 < d.m ∧ 0 < d'.m)
    (hG : OpNormLe ((d'.G - d.G) * projOn U) η₁)
    (hF : ∀ v : Site l → ℂ, (∀ a ∉ U, v a = 0) →
      (∑ a, ‖((Rmat d' * d'.G) *ᵥ v) a / ((d'.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
        ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤ η₂ ^ 4 * l2sq v ^ 2) :
    RetStep d d' w x (2 * η₁ * (∑ j, w j) + 2 * η₂ ^ 2) := by
  have hW : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  refine ⟨?_, fun v hv => ?_⟩
  · linarith [jumps_change hw hx h1 hG, sq_nonneg η₂]
  have hvU : ∀ a ∉ U, v a = 0 := fun a ha => hv a fun ⟨j, hj⟩ => ha (hj ▸ hx j)
  have hL : 0 ≤ l2sq v := Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [jumps_outF d' hm.2 hβ.2 (fun a => (hy a).2), jumps_outF d hm.1 hβ.1 (fun a => (hy a).1)]
  have hE : √(∑ a, ‖((Rmat d' * d'.G) *ᵥ v) a / ((d'.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
      ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤ η₂ ^ 2 * l2sq v := by
    refine (Real.sqrt_le_sqrt (hF v hvU)).trans_eq ?_
    rw [show η₂ ^ 4 * l2sq v ^ 2 = (η₂ ^ 2 * l2sq v) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (pow_nonneg h2 2) hL)
  refine (jumps_four Finset.univ _
    (fun a => ‖((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖)
    (fun a => ‖((Rmat d' * d'.G) *ᵥ v) a / ((d'.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
      ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖)
    (fun a => norm_nonneg _) fun a => norm_le_norm_add_norm_sub' _ _).trans ?_
  have h3 : 0 ≤ 2 * η₁ * (∑ j, w j) * l2sq v :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1) hW) hL
  linarith

/-- (38.5) [eq:L31] with `c₂ = 1/40`: the kernel bound and the error `e^{−L/32}` of §35
[sec:compress] in the norm of order `m`, at most `u^{C₁}` moved boxes of weight at most
`u^{C₁}e^{−L}`, and the entries `e^{o(L)}` after the change. -/
theorem insStep_of_jump (C C₁ : ℝ) (hC : 1 ≤ C) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (N m : ℕ) (u : ℝ) (d d' : RespData l) (w : Fin N → ℝ) (g : ℝ)
      (x x' : Fin N → Site l) (Mv : Finset (Fin N)), u₀ ≤ u →
      JumpPair m (jumpLog C u) (Real.exp (-(Lower.listCost u / 32))) d d' → LabelFam C₁ u w g →
      (∀ j ∉ Mv, x' j = x j) → (Mv.card : ℝ) ≤ u ^ C₁ →
      (∀ j ∈ Mv, w j ≤ u ^ C₁ * Real.exp (-Lower.listCost u)) →
        InsStep d d' w x x' (Lower.listCost u / 1000) (Real.exp (-(Lower.listCost u / 40))) := by
  obtain ⟨u₀, hu₀, h⟩ := entry_insert (C + 2 * |C₁| + 5) (1 / 1000) (by norm_num)
  refine ⟨u₀, hu₀, fun l _ N m u d d' w g x x' Mv hu J F hx' hcard hsmall => ?_⟩
  have hrow := h u hu
  have hu1 : 1 ≤ u := hu₀.trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = jumpLog C u := ⟨_, rfl⟩
  rw [← hb] at J
  obtain ⟨L, hL⟩ : ∃ L, L = Lower.listCost u := ⟨_, rfl⟩
  rw [← hL] at J hrow hsmall ⊢
  obtain ⟨lg, hlg⟩ : ∃ lg, lg = Real.log u := ⟨_, rfl⟩
  have hlg0 : 0 ≤ lg := hlg ▸ Real.log_nonneg hu1
  obtain ⟨K, hK⟩ : ∃ K, K = |C₁| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg _
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Real.rpow_nonneg hu0.le _
  -- the two rows of the scales
  have hrows : b + 3 + (2 * K + 2) * lg ≤ L / 1000 := by
    obtain ⟨i, hi⟩ : ∃ i, i = Lower.insertTime u := ⟨_, rfl⟩
    have hi0 : 0 ≤ i := by
      rw [hi]
      exact Real.rpow_nonneg hu0.le _
    have hs : √i ≤ √(i + 2) := Real.sqrt_le_sqrt (by linarith)
    have hs1 : 1 ≤ √(i + 2) := Real.le_sqrt_of_sq_le (by linarith)
    rw [← hi, ← hlg, ← hK] at hrow
    have hbT : b ≤ C * (1 + lg + √(i + 2)) := by
      rw [hb]
      unfold jumpLog
      rw [← hi, ← hlg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : 3 + (2 * K + 2) * lg ≤ (2 * K + 5) * (1 + lg + √(i + 2)) := by
      nlinarith [mul_nonneg hK0 hlg0, mul_nonneg hK0 (Real.sqrt_nonneg (i + 2))]
    linarith
  have hb1 : 1 ≤ b := J.range.1
  have h32 : b + 3 + (2 * K + 2) * lg ≤ L / 160 := by linarith
  have hKlg : 0 ≤ (2 * K + 2) * lg := mul_nonneg (by linarith) hlg0
  have hℓ : 0 < ellOf d := by linarith [J.var.2]
  have hjw : ∀ y z : Site l, jumpW (ellOf d) m y z ≤ 1 := by
    intro y z
    have h0 : 0 ≤ (torusDist y z : ℝ) / ellOf d := by positivity
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(L / 32)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.exp_pos _
  have hG : ∀ y z, ‖d.G y z‖ ≤ Real.exp b := fun y z =>
    (J.weight y z).trans (mul_le_of_le_one_right (Real.exp_pos _).le (hjw y z))
  have hd : ∀ y z, ‖d'.G y z - d.G y z‖ ≤ ε := fun y z =>
    hε ▸ (J.near y z).trans (mul_le_of_le_one_right (Real.exp_pos _).le (hjw y z))
  have hε1 : ε ≤ 1 := hε ▸ Real.exp_le_one_iff.2 (by linarith)
  have hG' : ∀ y z, ‖d'.G y z‖ ≤ Real.exp b + ε := by
    intro y z
    have := norm_le_norm_add_norm_sub' (d'.G y z) (d.G y z)
    linarith [hG y z, hd y z]
  have he1 : Real.exp b + 1 ≤ Real.exp (b + 1) := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le]
  refine ⟨?_, fun y z => ?_⟩
  · have hmv := moved_change (b := b + 1) (ε := ε) (fun j => (F.pos j).le)
      (G := d.G) (G' := d'.G) (x := x) (x' := x')
      (fun y z => (hG y z).trans (by linarith)) (fun y z => (hG' y z).trans (by linarith))
      hd Mv hx'
    refine hmv.trans ?_
    obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, w j := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = ∑ j ∈ Mv, w j := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun j _ => (F.pos j).le
    have hV0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun j _ => (F.pos j).le
    rw [← hW, ← hV]
    have hpow : ∀ n : ℝ, u ^ n = Real.exp (n * lg) := by
      intro n
      rw [Real.rpow_def_of_pos hu0, hlg, mul_comm]
    have hCK : u ^ C₁ ≤ Real.exp (K * lg) := by
      rw [← hpow]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (hK ▸ le_abs_self _)
    have hWe : W ≤ Real.exp (2 * lg) := by
      rw [hW, ← hpow]
      exact F.total.trans (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
    have hVe : V ≤ Real.exp (2 * K * lg - L) := by
      have h3 : V ≤ (Mv.card : ℝ) * (u ^ C₁ * Real.exp (-L)) := by
        rw [hV, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hsmall
      refine h3.trans ?_
      have h4 : (Mv.card : ℝ) * (u ^ C₁ * Real.exp (-L)) ≤
          Real.exp (K * lg) * (Real.exp (K * lg) * Real.exp (-L)) :=
        mul_le_mul (hcard.trans hCK) (mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le)
          (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le) (Real.exp_pos _).le
      refine h4.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (b + (2 * K + 2) * lg - L / 32) := ⟨_, rfl⟩
    have hE0 : 0 < E := hE ▸ Real.exp_pos _
    have t1 : ε * W ≤ E := by
      refine (mul_le_mul_of_nonneg_left hWe hε0.le).trans ?_
      rw [hε, hE, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hK0 hlg0])
    have hsq : √(V * W) ≤ Real.exp ((K + 1) * lg - L / 2) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le]
      refine (mul_le_mul hVe hWe hW0 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have t2 : Real.exp (b + 1) * √(V * W) ≤ Real.exp 1 * E := by
      refine (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans ?_
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hK0 hlg0])
    have t3 : Real.exp (b + 1) * V ≤ Real.exp 1 * E := by
      refine (mul_le_mul_of_nonneg_left hVe (Real.exp_pos _).le).trans ?_
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h16 : (2 + 5 * Real.exp 1) * E ≤ Real.exp (-(L / 40)) := by
      have h1 : 2 + 5 * Real.exp 1 ≤ Real.exp 3 := by
        have a := Real.exp_one_gt_d9
        have c : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_natCast_mul]
          norm_num
        have q : (2.7 : ℝ) ^ 2 * Real.exp 1 ≤ Real.exp 1 ^ 2 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
            (Real.exp_pos 1).le
        rw [c, pow_succ (Real.exp 1) 2]
        nlinarith
      refine (mul_le_mul_of_nonneg_right h1 hE0.le).trans ?_
      rw [hE, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  · have hy : Real.exp (-b) ≤ d.y y := J.low y
    have hεb : ε ≤ Real.exp (-b) / 2 := by
      have h2 : Real.exp (-b) / 2 = Real.exp (-b - Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log two_pos]
      rw [h2, hε]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    have hy' : Real.exp (-b) / 2 ≤ d'.y y := by
      have h3 : |d'.y y - d.y y| ≤ ε := by
        unfold RespData.y
        rw [← Complex.sub_im, (J.diag y).1, (J.diag y).2]
        exact (Complex.abs_im_le_norm _).trans (hd y y)
      linarith [(abs_le.1 h3).1]
    have hy'0 : 0 < d'.y y := lt_of_lt_of_le (by positivity) hy'
    have hinv : 1 / d'.y y ≤ 2 * Real.exp b := by
      rw [div_le_iff₀ hy'0]
      have h4 : Real.exp b * Real.exp (-b) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [mul_le_mul_of_nonneg_left hy' (Real.exp_pos b).le]
    have hsum : 2 + (‖d'.G y z‖ + 1 / d'.y y) ≤ Real.exp (b + 3) := by
      have h3 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
      have h6 : 6 ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have c : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_natCast_mul]
          norm_num
        rw [c]
        have := pow_le_pow_left₀ zero_le_two h2 3
        linarith
      rw [Real.exp_add]
      nlinarith [hG' y z, mul_le_mul_of_nonneg_left h6 (Real.exp_pos b).le]
    have hpos : 0 < 2 + (‖d'.G y z‖ + 1 / d'.y y) := by
      have : 0 ≤ 1 / d'.y y := (one_div_pos.2 hy'0).le
      positivity
    exact ((Real.log_le_iff_le_exp hpos).2 hsum).trans (by linarith)

/-- The sites with small jumps in §38.1 [sub:growth-1]: a change of the field and of the kernel at
two sites by at most `ε`, against `y ≥ e^{−b}`, changes `log y` and the entry by at most one. -/
theorem site_jump {d d' : RespData l} {b ε : ℝ} (hν : ∀ a, 0 < d'.y a) (hε : Real.exp b * ε ≤ 1 / 2)
    (hb : 0 ≤ b) (h0 : 0 ≤ ε) {x z : Site l} (hx : Real.exp (-b) ≤ d.y x)
    (h1 : ‖d'.ν x - d.ν x‖ ≤ ε) (h2 : ‖d'.G x z - d.G x z‖ ≤ ε) :
    |Real.log (d'.y x) - Real.log (d.y x)| ≤ 1 ∧ ‖d'.G x z - d.G x z‖ ≤ 1 := by
  have he : Real.exp (-b) * Real.exp b = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hεb : ε ≤ Real.exp (-b) / 2 := by
    have := mul_le_mul_of_nonneg_left hε (Real.exp_pos (-b)).le
    rw [← mul_assoc, he, one_mul] at this
    linarith
  have hε1 : ε ≤ 1 :=
    (le_mul_of_one_le_left h0 (Real.one_le_exp hb)).trans (hε.trans (by norm_num))
  refine ⟨?_, h2.trans hε1⟩
  have hy0 : 0 < d.y x := (Real.exp_pos _).trans_le hx
  have hy'0 := hν x
  have h3 : |d'.y x - d.y x| ≤ d.y x / 2 := by
    refine le_trans ?_ (show ε ≤ d.y x / 2 by linarith)
    unfold RespData.y
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h1
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  rw [← Real.log_div hy'0.ne' hy0.ne']
  have hq : 0 < d'.y x / d.y x := div_pos hy'0 hy0
  have hu : d'.y x / d.y x ≤ 2 := by
    rw [div_le_iff₀ hy0]
    linarith
  have hl : (d'.y x / d.y x)⁻¹ ≤ 2 := by
    rw [inv_div, div_le_iff₀ hy'0]
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [Real.one_sub_inv_le_log_of_pos hq]
  · linarith [Real.log_le_sub_one_of_pos hq]

end AndersonEdge
