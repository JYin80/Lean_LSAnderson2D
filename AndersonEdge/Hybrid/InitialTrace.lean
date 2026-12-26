module

public import AndersonEdge.Hybrid.Dyadic

/-!
# The centered observable at `s_w`

(33.4) [eq:L14]: for every finite family of weighted distinct sites of total weight at most
`u^{1.1}`, the functional `Φ` and the absolute diagonal of the centered compression are at most
`C(1 + log u + H₀)u^{1.1}`, in the fine case with `g = Re m₀` and in the literal case with `g = 0`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Stage Anderson2D.Growth

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- The centered compression `XᵗGX − g[w]` of (33.4) [eq:L14]. -/
def centM {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l) (G : Matrix (Site l) (Site l) ℂ) (g : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  compr w x G - diagonal fun j => ((g * w j : ℝ) : ℂ)

/-- The families of (33.4) [eq:L14]: distinct sites with weights of total at most `u^{1.1}`. In the
fine case `log(1/h) > H₀` the scaled distances are at least `c₁e^{−L}`, the weights at most
`u^{C₁}e^{−L}`, and `g = Re m₀` with the physical center `m₀`; in the literal case
`log(1/h) ≤ H₀` there is no other condition and `g = 0`. -/
structure TraceFam (c₁ C₁ : ℝ) (P : LiftData l l') {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l)
    (g : ℝ) : Prop where
  /-- The sites are distinct. -/
  inj : Function.Injective x
  /-- The weights are nonnegative. -/
  nonneg : ∀ j, 0 ≤ w j
  /-- The total weight. -/
  total : ∑ j, w j ≤ P.u ^ (1.1 : ℝ)
  /-- The fine case and the literal case. -/
  case : (Lower.sizeCut P.u < Real.log (1 / P.h) ∧ g = P.m.re + P.c ∧
      (∀ i j, i ≠ j → c₁ * Real.exp (-Lower.listCost P.u) ≤ P.h * torusDist (x i) (x j)) ∧
      ∀ j, w j ≤ P.u ^ C₁ * Real.exp (-Lower.listCost P.u)) ∨
    (Real.log (1 / P.h) ≤ Lower.sizeCut P.u ∧ g = 0)

/-! ### Sizes -/

/-- The logarithmic cost `L` is above every multiple of `1 + log u`, (30.2) [eq:D3]. -/
private lemma init_list {K : ℝ} (hK : 1 ≤ K) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    K * (1 + Real.log u) ≤ Lower.listCost u := by
  obtain ⟨u₀, H⟩ := Lower.scaleOrder_eventually 0
    (show (0 : ℝ) < 1 / (2 * K) by positivity)
  refine ⟨max u₀ (Real.exp 1), (Real.one_le_exp zero_le_one).trans (le_max_right _ _),
    fun u hu => ?_⟩
  have h := (H u ((le_max_left _ _).trans hu)).insert_list
  have hl : 1 ≤ Real.log u := by
    have h1 := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hu)
    rwa [Real.log_exp] at h1
  have hs := Real.sqrt_nonneg (Lower.insertTime u)
  rw [pow_zero, one_mul] at h
  have h2 : Real.log u ≤ 1 / (2 * K) * Lower.listCost u := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * K by linarith)
  have e : 2 * K * (1 / (2 * K) * Lower.listCost u) = Lower.listCost u := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_left hl (show 0 ≤ K by linarith)
  linarith

/-- `H₀ = L²`, (30.2) [eq:D3]. -/
private lemma init_cut {u : ℝ} (hu : 1 ≤ u) : Lower.sizeCut u = Lower.listCost u ^ 2 := by
  unfold Lower.sizeCut Lower.listCost
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact congrArg (fun a => u ^ a) (by push_cast; ring)

/-- The width `β_w = h²u^{−61}`, §33.5 [sub:hybrid-5]. -/
private lemma init_beta {u : ℝ} (hu : 0 < u) (h : ℝ) :
    warmBeta u h = h ^ 2 * (u ^ 61)⁻¹ := by
  have e : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) * Real.log u = Real.log (u ^ 60) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hu 60)]
  unfold warmBeta
  rw [e]
  field_simp

/-- The mesh in the fine case, `h < e^{−H₀}`, §33.5 [sub:hybrid-5]. -/
private lemma init_mesh {H h : ℝ} (hh : 0 < h) (hH : H < Real.log (1 / h)) :
    h ≤ Real.exp (-H) := by
  rw [one_div, Real.log_inv] at hH
  rw [← Real.exp_log hh]
  exact Real.exp_le_exp.2 (by linarith)

/-- A real power times a constant as an exponential. -/
private lemma init_exp {u : ℝ} (hu : 0 < u) (a : ℝ) : u ^ a = Real.exp (a * Real.log u) := by
  rw [Real.rpow_def_of_pos hu, mul_comm]

/-! ### Entries of the centered compression -/

omit [NeZero l] in
/-- The diagonal entry `w_j(G_{x_jx_j} − g)`, (33.4) [eq:L14]. -/
private lemma init_diag {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l)
    (G : Matrix (Site l) (Site l) ℂ) (g : ℝ) (j : Fin N) :
    centM w x G g j j = (w j : ℂ) * (G (x j) (x j) - (g : ℂ)) := by
  unfold centM compr
  rw [Matrix.sub_apply, of_apply, diagonal_apply_eq, Real.mul_self_sqrt (hw j)]
  push_cast
  ring

omit [NeZero l] in
/-- The squared norm of an entry of the compression. -/
private lemma init_entry {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l)
    (G : Matrix (Site l) (Site l) ℂ) (i j : Fin N) :
    ‖compr w x G i j‖ ^ 2 = w i * w j * ‖G (x i) (x j)‖ ^ 2 := by
  unfold compr
  rw [of_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow, mul_pow,
    Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]

omit [NeZero l] in
/-- The squared Hilbert–Schmidt norm of the compression of a kernel with entries at most `b`. -/
private lemma init_hs {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l)
    (G : Matrix (Site l) (Site l) ℂ) {b : ℝ} (hG : ∀ y z, ‖G y z‖ ≤ b) :
    ∑ i, ∑ j, ‖compr w x G i j‖ ^ 2 ≤ (b * ∑ j, w j) ^ 2 := by
  have e : (b * ∑ j, w j) ^ 2 = ∑ i, ∑ j, w i * w j * b ^ 2 := by
    rw [mul_pow, pow_two (∑ j, w j), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [init_entry hw]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG _ _) 2)
    (mul_nonneg (hw i) (hw j))

/-- `‖A + B‖² ≤ 2‖A‖² + 2‖B‖²` for the Hilbert–Schmidt norm. -/
private lemma init_hs_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 ≤
      2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2
  have h2 := sq_nonneg (‖A i j‖ - ‖B i j‖)
  linear_combination h1 + h2

/-! ### The constant free kernel -/

/-- The constant free kernel at `τ = e^{4L}` in the fine case, §33.5 [sub:hybrid-5]: off the
diagonal the entries are at most `Cue^{−c√τρ}`, the diagonal with `g` subtracted is `O(u)`, and
the squared Hilbert–Schmidt norm of the centered compression is at most one. -/
theorem trace_free (c₁ C₁ : ℝ) (hc : 0 < c₁) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l') (N : ℕ) (w : Fin N → ℝ)
      (x : Fin N → Site l) (g : ℝ), u₀ ≤ P.u → RestartScale l P.u P.h 4 → |P.m.re + P.c| ≤ 2 * P.u →
    TraceFam c₁ C₁ P w x g → Lower.sizeCut P.u < Real.log (1 / P.h) →
    ∀ Y : ℝ, 1 / 8 ≤ Y → Y ≤ 1 / 2 →
      ∑ i, ∑ j, ‖centM w x
        (-absKernel l (P.h ^ 2 * (Real.exp (4 * Lower.listCost P.u) * Y))) g i j‖ ^ 2 ≤ 1 := by
  obtain ⟨c, C, hc0, hC0, H⟩ := absorb_decay
  have hcc : 0 < c * c₁ := mul_pos hc0 hc
  obtain ⟨K, hKdef⟩ : ∃ K, K = (2 * C + 6) / (2 * (c * c₁)) + (2 * C + |C₁| + 10) := ⟨_, rfl⟩
  have hK1 : 0 ≤ (2 * C + 6) / (2 * (c * c₁)) := by positivity
  have hK2 := abs_nonneg C₁
  obtain ⟨u₀, hu₀, hL⟩ := init_list (K := K) (by linarith)
  refine ⟨u₀, hu₀, fun l l' _ _ P N w x g hu hs hre hF hfine Y hY hY' => ?_⟩
  have hu1 : 1 ≤ P.u := hs.size
  have hu0 : 0 < P.u := by linarith
  have hS : 0 ≤ Real.log P.u := Real.log_nonneg hu1
  have hL := hL P.u hu
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.log P.u := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = Lower.listCost P.u := ⟨_, rfl⟩
  rcases hF.case with ⟨-, hg, hdist, hmax⟩ | ⟨h, -⟩
  swap
  · exact absurd hfine (not_lt.2 h)
  rw [init_cut hu1, ← hLd] at hfine
  rw [← hSd] at hS hL
  rw [← hLd] at hL hdist hmax ⊢
  have hh := hs.mesh.1
  have hw := hF.nonneg
  have hW := hF.total
  have hW0 : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  have hLbig : 2 * C + |C₁| + 10 ≤ L ∧ (2 * C + |C₁| + 10) * (1 + S) ≤ L ∧
      (2 * C + 6) * (1 + S) ≤ 2 * (c * c₁) * L := by
    have a1 : (2 * C + |C₁| + 10) * (1 + S) ≤ K * (1 + S) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a2 : (2 * C + 6) / (2 * (c * c₁)) * (1 + S) ≤ K * (1 + S) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a3 : 0 ≤ (2 * C + |C₁| + 10) * S := mul_nonneg (by linarith) hS
    have a4 := mul_le_mul_of_nonneg_left (a2.trans hL) (show 0 ≤ 2 * (c * c₁) by positivity)
    have e : 2 * (c * c₁) * ((2 * C + 6) / (2 * (c * c₁)) * (1 + S)) = (2 * C + 6) * (1 + S) := by
      field_simp
    exact ⟨by linarith, a1.trans hL, by linarith⟩
  obtain ⟨hL1, hL2, hL3⟩ := hLbig
  have hsq : Real.sqrt (Real.exp (4 * L)) = Real.exp (2 * L) := by
    rw [show 4 * L = 2 * L + 2 * L by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hτ1 : 1 ≤ Real.exp (4 * L) := Real.one_le_exp (by linarith)
  have hhτ : P.h * Real.sqrt (Real.exp (4 * L)) ≤ 1 := by
    rw [hsq]
    refine (mul_le_mul_of_nonneg_right (init_mesh hh hfine) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have := mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith) (show 0 ≤ L by linarith)
    linear_combination this
  have hker := H l P.u P.h 4 (Real.exp (4 * L)) Y hs hτ1 hhτ hY hY'
  rw [hsq] at hker
  obtain ⟨F, hFd⟩ : ∃ F, F = absKernel l (P.h ^ 2 * (Real.exp (4 * L) * Y)) := ⟨_, rfl⟩
  rw [← hFd] at hker ⊢
  -- the entries
  obtain ⟨b, hb⟩ : ∃ b, b = C * P.u * Real.exp (-(c * c₁ * L)) := ⟨_, rfl⟩
  have hoff : ∀ i j, i ≠ j → ‖centM w x (-F) g i j‖ ^ 2 ≤ w i * w j * b ^ 2 := by
    intro i j hij
    have e : centM w x (-F) g i j = compr w x (-F) i j := by
      unfold centM
      rw [Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero]
    rw [e, init_entry hw, Matrix.neg_apply, norm_neg]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (mul_nonneg (hw i) (hw j))
    refine (hker _ _).trans ?_
    rw [hb]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (hdist i j hij)
      (show 0 ≤ c * Real.exp (2 * L) by positivity)
    refine le_trans ?_ h1
    have e2 : c * Real.exp (2 * L) * (c₁ * Real.exp (-L)) = c * c₁ * Real.exp L := by
      rw [show c * Real.exp (2 * L) * (c₁ * Real.exp (-L)) =
        c * c₁ * (Real.exp (2 * L) * Real.exp (-L)) by ring, ← Real.exp_add]
      ring_nf
    rw [e2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp L]) hcc.le
  have hon : ∀ j, ‖centM w x (-F) g j j‖ ^ 2 ≤
      w j * (P.u ^ C₁ * Real.exp (-L)) * ((C + 2) * P.u) ^ 2 := by
    intro j
    rw [init_diag hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j), mul_pow]
    have h1 : ‖(-F) (x j) (x j) - (g : ℂ)‖ ≤ (C + 2) * P.u := by
      refine (norm_sub_le _ _).trans ?_
      rw [Matrix.neg_apply, norm_neg, Complex.norm_real, Real.norm_eq_abs, hg]
      have h2 := hker (x j) (x j)
      have h3 : Real.exp (-(c * Real.exp (2 * L) * (P.h * torusDist (x j) (x j)))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have h4 := h2.trans (mul_le_of_le_one_right (by positivity) h3)
      linarith
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
      (mul_nonneg (hw j) (by positivity))
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hmax j) (hw j)
  have hall : ∀ i j, ‖centM w x (-F) g i j‖ ^ 2 ≤ w i * w j * b ^ 2 +
      if i = j then w j * (P.u ^ C₁ * Real.exp (-L)) * ((C + 2) * P.u) ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      exact (hon i).trans (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (hw i) (hw i)) (sq_nonneg _)))
    · rw [add_zero]
      exact hoff i j hij
  have hsum : ∑ i, ∑ j, ‖centM w x (-F) g i j‖ ^ 2 ≤ (b * ∑ j, w j) ^ 2 +
      (P.u ^ C₁ * Real.exp (-L)) * ((C + 2) * P.u) ^ 2 * ∑ j, w j := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hall i j).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [mul_pow, pow_two (∑ j, w j), Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  -- the two exponents
  have hCe : ∀ a : ℝ, a ≤ Real.exp a := fun a => by linarith [Real.add_one_le_exp a]
  have hue : P.u = Real.exp S := by rw [hSd, Real.exp_log hu0]
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have r1 : (b * ∑ j, w j) ^ 2 ≤ 1 / 2 := by
    have h1 : b * ∑ j, w j ≤ Real.exp (C + S - c * c₁ * L + 1.1 * S) := by
      have h2 : b ≤ Real.exp (C + S - c * c₁ * L) := by
        rw [hb, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← hue]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCe C) hu0.le)
          (Real.exp_pos _).le
      have h3 : ∑ j, w j ≤ Real.exp (1.1 * S) := by
        rwa [hSd, ← init_exp hu0]
      rw [Real.exp_add]
      exact mul_le_mul h2 h3 hW0 (Real.exp_pos _).le
    have h0 : 0 ≤ b * ∑ j, w j := mul_nonneg (by rw [hb]; positivity) hW0
    refine (pow_le_pow_left₀ h0 h1 2).trans (le_trans ?_ hexp1)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h5 : 0 ≤ C * S := mul_nonneg hC0.le hS
    push_cast
    linarith
  have r2 : (P.u ^ C₁ * Real.exp (-L)) * ((C + 2) * P.u) ^ 2 * ∑ j, w j ≤ 1 / 2 := by
    have h1 : ((C + 2) * P.u) ^ 2 ≤ Real.exp (2 * (C + 2 + S)) := by
      have h2 : (C + 2) * P.u ≤ Real.exp (C + 2 + S) := by
        rw [Real.exp_add (C + 2), ← hue]
        exact mul_le_mul_of_nonneg_right (hCe _) hu0.le
      refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 : P.u ^ C₁ * Real.exp (-L) ≤ Real.exp (|C₁| * S + -L) := by
      rw [Real.exp_add, init_exp hu0, ← hSd]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (le_abs_self _) hS)) (Real.exp_pos _).le
    have h3 : ∑ j, w j ≤ Real.exp (1.1 * S) := by
      rwa [hSd, ← init_exp hu0]
    have h4 := mul_le_mul (mul_le_mul h2 h1 (sq_nonneg _) (Real.exp_pos _).le) h3 hW0
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine h4.trans (le_trans ?_ hexp1)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : 0 ≤ C * S := mul_nonneg hC0.le hS
    linarith
  linarith

/-! ### The fine case -/

/-- (33.4) [eq:L14] in the fine case, with a constant that depends on the passive bound only. -/
theorem trace_fine : ∃ C : ℝ, 0 < C ∧ ∀ Cg Cq Cp c₁ C₁ : ℝ, 1 ≤ Cg → 0 ≤ Cq → 1 ≤ Cp → 0 < c₁ →
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l') (N : ℕ)
      (w : Fin N → ℝ) (x : Fin N → Site l) (g : ℝ), u₀ ≤ P.u → HybridPt Cg Cq P →
    PassiveDiagLine P.dat Cp → TraceFam c₁ C₁ P w x g → Lower.sizeCut P.u < Real.log (1 / P.h) →
      smoothTrace (centM w x P.dat.G g) + ∑ j, ‖centM w x P.dat.G g j j‖ ≤
        C * Cp * (1 + Real.log P.u + Lower.sizeCut P.u) * P.u ^ (1.1 : ℝ) := by
  obtain ⟨Cs, hCs, Hs⟩ := absorb_switch
  refine ⟨247 + Cs, by linarith, fun Cg Cq Cp c₁ C₁ hg hq hp hc => ?_⟩
  obtain ⟨u₁, -, Hs⟩ := Hs Cg Cq hg hq
  obtain ⟨u₂, -, Hr⟩ := width_remove Cg Cq hg hq
  obtain ⟨u₃, -, Hf⟩ := trace_free c₁ C₁ hc
  obtain ⟨u₄, hu₄, HL⟩ := init_list (K := 139) (by norm_num)
  refine ⟨max u₄ (max u₁ (max u₂ u₃)), hu₄.trans (le_max_left _ _), ?_⟩
  intro l l' _ _ P N w x g hu hP hC hF hfine
  simp only [max_le_iff] at hu
  obtain ⟨g4, g1, g2, g3⟩ := hu
  have hu1 : 1 ≤ P.u := hP.scale.size
  have hu0 : 0 < P.u := by linarith
  have hS : 0 ≤ Real.log P.u := Real.log_nonneg hu1
  have hL := HL P.u g4
  have hh := hP.scale.mesh.1
  have hw := hF.nonneg
  have hW := hF.total
  have hW0 : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  have hcut := init_cut hu1
  have hmesh := init_mesh hh hfine
  have hgv : g = P.m.re + P.c := by
    rcases hF.case with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hfine (not_lt.2 h)
  have hfree := Hf l l' P N w x g g3 hP.scale hP.center.2.2 hF hfine P.m.im hP.center.1
    hP.center.2.1
  obtain ⟨L, hLd⟩ : ∃ L, L = Lower.listCost P.u := ⟨_, rfl⟩
  have hswitch := Hs l l' P g1 hP
  have hrem := Hr l l' P g2 hP
  rw [← hLd] at hL hcut hfree hrem
  rw [hcut] at hmesh ⊢
  have hL2 : 139 * L ≤ L ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h8 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have m1 : 8 * P.h ≤ Real.exp (7 - L ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul h8 hmesh hh.le (Real.exp_pos _).le
  have m2 : 8 * P.h ≤ Real.exp (-L) := m1.trans (Real.exp_le_exp.2 (by linarith))
  have m3 : 8 * P.h ≤ P.u ^ (-(12 : ℝ)) := by
    rw [init_exp hu0]
    exact m1.trans (Real.exp_le_exp.2 (by linarith))
  have hτ : P.u ^ (139 : ℝ) ≤ Real.exp (4 * L) := by
    rw [init_exp hu0]
    exact Real.exp_le_exp.2 (by linarith)
  -- the width `ω = e^{4L}u^{61}`
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Real.exp (4 * L) * P.u ^ 61 := ⟨_, rfl⟩
  have hω1 : 1 ≤ ω := by
    rw [hω]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) (one_le_pow₀ hu1)
  have hlogω : Real.log ω = 4 * L + 61 * Real.log P.u := by
    rw [hω, Real.log_mul (Real.exp_pos _).ne' (pow_pos hu0 61).ne', Real.log_exp, Real.log_pow]
    norm_num
  have hωβ : ω * P.dat.β = P.h ^ 2 * Real.exp (4 * L) := by
    rw [hP.state.2.1, init_beta hu0, hω]
    field_simp
  have habs : (fun z => ω * P.dat.β * P.dat.y z) =
      fun z => P.h ^ 2 * (Real.exp (4 * L) * P.dat.y z) := funext fun z => by
    rw [hωβ, mul_assoc]
  have t1 := dyadic_sum hP hC hω1 hw x
  rw [habs, hlogω] at t1
  have t2 := hswitch m3 (Real.exp (4 * L)) P.m.im hτ hP.center.1 hP.center.2.1 N w x hw
  have t3 : ∀ y z : Site l,
      ‖(P.absG fun _ => P.h ^ 2 * (Real.exp (4 * L) * P.m.im)) y z -
        absKernel l (P.h ^ 2 * (Real.exp (4 * L) * P.m.im)) y z‖ ≤ P.u ^ 6 * Real.exp (-L) :=
    hrem m2 P.m.im hP.center.1 hP.center.2.1
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = P.absG fun z => P.h ^ 2 * (Real.exp (4 * L) * P.dat.y z) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = P.absG fun _ => P.h ^ 2 * (Real.exp (4 * L) * P.m.im) :=
    ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = absKernel l (P.h ^ 2 * (Real.exp (4 * L) * P.m.im)) := ⟨_, rfl⟩
  rw [← hK₁] at t1 t2
  rw [← hK₂] at t2 t3
  rw [← hFd] at t3 hfree
  have hdec : centM w x P.dat.G g = (compr w x (P.dat.G + K₁) + -compr w x (K₁ - K₂)) +
      (-compr w x (K₂ - F) + centM w x (-F) g) := by
    ext i j
    simp only [centM, compr, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, of_apply]
    ring
  -- the second part
  have hs1 : ∑ i, ∑ j, ‖(-compr w x (K₂ - F)) i j‖ ^ 2 ≤ 1 := by
    have h1 := init_hs hw x (K₂ - F) (b := P.u ^ 6 * Real.exp (-L)) fun y z => by
      rw [Matrix.sub_apply]
      exact t3 y z
    simp only [Matrix.neg_apply, norm_neg]
    refine h1.trans (pow_le_one₀ (mul_nonneg (by positivity) hW0) ?_)
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans ?_
    rw [← Real.rpow_natCast, init_exp hu0, init_exp hu0, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    push_cast
    linarith
  have hs2 := init_hs_add (-compr w x (K₂ - F)) (centM w x (-F) g)
  have hphi := phi_add (compr w x (P.dat.G + K₁) + -compr w x (K₁ - K₂))
    (-compr w x (K₂ - F) + centM w x (-F) g)
  rw [← hdec] at hphi
  have htr := (trNorm_basic (compr w x (P.dat.G + K₁)) (-compr w x (K₁ - K₂))).2.2.1
  rw [(trNorm_basic (compr w x (K₁ - K₂)) 0).2.1] at htr
  -- the diagonal
  have hdiag : ∑ j, ‖centM w x P.dat.G g j j‖ ≤ 5 / 8 * ∑ j, w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [init_diag hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hw j)
    have hν : P.dat.G (x j) (x j) = P.dat.ν (x j) := by
      rw [hP.state.2.2.1]
      exact (hP.state.2.2.2.2.1 (x j)).symm
    have e : P.dat.G (x j) (x j) - (g : ℂ) = (P.dat.ν (x j) - (P.m + (P.c : ℂ))) +
        (P.m.im : ℂ) * Complex.I := by
      rw [hν, hgv]
      push_cast
      linear_combination -Complex.re_add_im P.m
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hP.center.1])]
    linarith [hP.near (x j), hP.center.2.1]
  -- the sum
  obtain ⟨U, hU⟩ : ∃ U, U = P.u ^ (1.1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.log P.u := ⟨_, rfl⟩
  rw [← hU] at hW ⊢
  rw [← hSd] at hS t1 ⊢
  have hU1 : 1 ≤ U := by rw [hU]; exact Real.one_le_rpow hu1 (by norm_num)
  have hU0 : 0 ≤ U := by linarith
  have hp0 : 0 ≤ Cp := by linarith
  have q1 : 4 * Cp * (1 + (4 * L + 61 * S)) * ∑ j, w j ≤ 244 * (Cp * (1 + S + L ^ 2) * U) := by
    have h1 : 4 * Cp * (1 + (4 * L + 61 * S)) ≤ 244 * (Cp * (1 + S + L ^ 2)) := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 + (4 * L + 61 * S) ≤ 61 * (1 + S + L ^ 2) by
        linarith) (show 0 ≤ 4 * Cp by linarith)
      linear_combination h2
    have h3 : 0 ≤ Cp * (1 + S + L ^ 2) := by positivity
    exact (mul_le_mul h1 hW hW0 (by linarith)).trans_eq (by ring)
  have q2 : U ≤ Cp * (1 + S + L ^ 2) * U :=
    le_mul_of_one_le_left hU0 (one_le_mul_of_one_le_of_one_le hp (by linarith [sq_nonneg L]))
  have q3 := mul_le_mul_of_nonneg_left (hW.trans q2) hCs.le
  have e : (247 + Cs) * Cp * (1 + S + L ^ 2) * U =
      247 * (Cp * (1 + S + L ^ 2) * U) + Cs * (Cp * (1 + S + L ^ 2) * U) := by ring
  rw [e]
  linarith

/-! ### The literal case -/

/-- (33.4) [eq:L14] in the literal case, §33.5 [sub:hybrid-5]: the widths up to `1/β_w`, with
`log(1/β_w) = 2 log(1/h) + 61 log u`, and the tail; every mesh with `log(1/h) ≤ H₀` is allowed, in
particular the direct mesh. -/
theorem trace_literal : ∃ C : ℝ, 0 < C ∧ ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l')
    (Cg Cq Cp : ℝ) (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Site l), Real.exp 1 ≤ P.u →
    HybridPt Cg Cq P → 1 ≤ Cp → PassiveDiagLine P.dat Cp → (∀ j, 0 ≤ w j) →
    Real.log (1 / P.h) ≤ Lower.sizeCut P.u →
      smoothTrace (centM w x P.dat.G 0) + ∑ j, ‖centM w x P.dat.G 0 j j‖ ≤
        C * Cp * (1 + Real.log P.u + Lower.sizeCut P.u) * ∑ j, w j := by
  refine ⟨552, by norm_num, fun l l' _ _ P Cg Cq Cp N w x _ hP hp hC hw hlit => ?_⟩
  have hu1 : 1 ≤ P.u := hP.scale.size
  have hu0 : 0 < P.u := by linarith
  have hS : 0 ≤ Real.log P.u := Real.log_nonneg hu1
  have hh := hP.scale.mesh.1
  have hW0 : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  have hβe : P.dat.β = P.h ^ 2 * (P.u ^ 61)⁻¹ := by rw [hP.state.2.1, init_beta hu0]
  have hβ0 : 0 < P.dat.β := by rw [hβe]; positivity
  have hβ1 : P.dat.β ≤ 1 := by
    rw [hβe]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hu1))).trans
      (pow_le_one₀ hh.le hP.scale.mesh.2)
  -- the width `1/β`
  have hω1 : 1 ≤ P.dat.β⁻¹ := (one_le_inv₀ hβ0).2 hβ1
  have hlogω : Real.log P.dat.β⁻¹ = 2 * Real.log (1 / P.h) + 61 * Real.log P.u := by
    rw [Real.log_inv, hβe, Real.log_mul (pow_pos hh 2).ne' (inv_pos.2 (pow_pos hu0 61)).ne',
      Real.log_inv, Real.log_pow, Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have habs : (fun z => P.dat.β⁻¹ * P.dat.β * P.dat.y z) = P.dat.y := funext fun z => by
    rw [inv_mul_cancel₀ hβ0.ne', one_mul]
  have t1 := dyadic_sum hP hC hω1 hw x
  rw [habs, hlogω] at t1
  have t2 := compr_tail hP hw x
  have hcent : centM w x P.dat.G 0 = compr w x P.dat.G := by
    ext i j
    simp only [centM, zero_mul, Complex.ofReal_zero, diagonal_zero, sub_zero]
  have hdec : compr w x P.dat.G =
      compr w x (P.dat.G + P.absG P.dat.y) + -compr w x (P.absG P.dat.y) := by
    ext i j
    simp only [compr, Matrix.add_apply, Matrix.neg_apply, of_apply]
    ring
  have htr := (trNorm_basic (compr w x (P.dat.G + P.absG P.dat.y))
    (-compr w x (P.absG P.dat.y))).2.2.1
  rw [(trNorm_basic (compr w x (P.absG P.dat.y)) 0).2.1, ← hdec] at htr
  have hphi := phi_add (compr w x P.dat.G) 0
  simp only [add_zero, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero] at hphi
  have hdiag := (trNorm_basic (compr w x P.dat.G) 0).2.2.2
  rw [hcent]
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.log P.u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = Lower.sizeCut P.u := ⟨_, rfl⟩
  have hH : 0 ≤ H := by rw [hHd, init_cut hu1]; exact sq_nonneg _
  rw [← hSd] at hS t1 ⊢
  rw [← hHd] at hlit ⊢
  have q1 : 4 * Cp * (1 + (2 * Real.log (1 / P.h) + 61 * S)) * ∑ j, w j ≤
      244 * (Cp * (1 + S + H) * ∑ j, w j) := by
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 + (2 * Real.log (1 / P.h) + 61 * S) ≤ 61 * (1 + S + H) by linarith)
      (show 0 ≤ 4 * Cp by linarith)
    exact (mul_le_mul_of_nonneg_right h1 hW0).trans_eq (by ring)
  have q2 : ∑ j, w j ≤ Cp * (1 + S + H) * ∑ j, w j :=
    le_mul_of_one_le_left hW0 (one_le_mul_of_one_le_of_one_le hp (by linarith))
  have e : 552 * Cp * (1 + S + H) * ∑ j, w j = 552 * (Cp * (1 + S + H) * ∑ j, w j) := by ring
  rw [e]
  linarith

/-- (33.4) [eq:L14] for all families at once: the point is fixed, and the family is any finite
family of weighted sites of `TraceFam`, so one event of the past of `s_w` serves every candidate. -/
theorem hybrid_trace : ∃ C : ℝ, 0 < C ∧ ∀ Cg Cq Cp c₁ C₁ : ℝ, 1 ≤ Cg → 0 ≤ Cq → 1 ≤ Cp → 0 < c₁ →
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u →
    HybridPt Cg Cq P → PassiveDiagLine P.dat Cp →
    ∀ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Site l) (g : ℝ), TraceFam c₁ C₁ P w x g →
      smoothTrace (centM w x P.dat.G g) + ∑ j, ‖centM w x P.dat.G g j j‖ ≤
        C * Cp * (1 + Real.log P.u + Lower.sizeCut P.u) * P.u ^ (1.1 : ℝ) := by
  obtain ⟨C, hC, H⟩ := trace_fine
  obtain ⟨C', hC', H'⟩ := trace_literal
  refine ⟨max C C', lt_max_of_lt_left hC, fun Cg Cq Cp c₁ C₁ hg hq hp hc => ?_⟩
  obtain ⟨u₀, hu₀, H⟩ := H Cg Cq Cp c₁ C₁ hg hq hp hc
  refine ⟨max u₀ (Real.exp 1), hu₀.trans (le_max_left _ _), ?_⟩
  intro l l' _ _ P hu hP hC2 N w x g hF
  have hu1 : 1 ≤ P.u := hu₀.trans ((le_max_left _ _).trans hu)
  have h0 : 0 ≤ 1 + Real.log P.u + Lower.sizeCut P.u := by
    have := Real.log_nonneg hu1
    have : 0 ≤ Lower.sizeCut P.u := by unfold Lower.sizeCut; positivity
    linarith
  have h1 : 0 ≤ P.u ^ (1.1 : ℝ) := by positivity
  have hp0 : 0 ≤ Cp := by linarith
  rcases hF.case with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
  · refine (H l l' P N w x g ((le_max_left _ _).trans hu) hP hC2 hF a1).trans ?_
    gcongr
    exact le_max_left _ _
  · subst a2
    refine (H' l l' P Cg Cq Cp N w x ((le_max_right _ _).trans hu) hP hp hC2 hF.nonneg a1).trans ?_
    refine (mul_le_mul_of_nonneg_left hF.total (by positivity)).trans ?_
    gcongr
    exact le_max_right _ _

end AndersonEdge
