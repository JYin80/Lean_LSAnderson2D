module

public import Anderson2D.Assign.Frame
public import Anderson2D.Regrade.CentralExport
public import Anderson2D.Stage.Producer
public import Anderson2D.Stage.PropClosed

/-!
# The terminal state of the central run in the units of the host

A positive solution in the units of its own square, read in the units of a scale `Y_o = rY` with
`r` near `1`: the root, the analytic gap, the spatial bounds (17.2) [as:spatial], the form bounds
(17.3) [as:form] on one grid, and the passive diagonals.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-! ### The response state in a second unit -/

section Units

omit [NeZero l] in
/-- The pencil in the rescaled units: `rH − r²β diag(ν/r) = r(H − β diag ν)`. -/
private theorem cc_pencil (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) {r : ℝ} (hr : r ≠ 0)
    (ν : Site l → ℂ) :
    fieldPencil ((r : ℂ) • H) 0 (r ^ 2 * β) (fun x => ν x / (r : ℂ)) =
      (r : ℂ) • fieldPencil H 0 β ν := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, diagonal_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  split_ifs
  · field_simp
  · ring

/-- The resolvent in the rescaled units. -/
private theorem cc_green (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) {r : ℝ} (hr : r ≠ 0)
    (ν : Site l → ℂ) :
    Host.green ((r : ℂ) • H) (r ^ 2 * β) (fun x => ν x / (r : ℂ)) =
      (r : ℂ)⁻¹ • Host.green H β ν := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  unfold Host.green
  rw [cc_pencil H β hr ν]
  set P := fieldPencil H 0 β ν with hP
  by_cases h : IsUnit P.det
  · have h1 := Matrix.inv_smul' P (Units.mk0 (r : ℂ) hrc) h
    rw [show (Units.mk0 (r : ℂ) hrc) • P = (r : ℂ) • P from rfl] at h1
    rw [h1]
    ext a b
    simp [Units.smul_def]
  · have h' : ¬ IsUnit ((r : ℂ) • P).det := by
      rw [Matrix.det_smul]
      intro h1
      exact h (isUnit_of_mul_isUnit_right h1)
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]

variable (K β : ℝ) (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ) {r : ℝ}

/-- The state `(K/r, r²β, G(ν)/r, ν/r)` of the matrix `rH`. -/
def centralPrim_unit (r : ℝ) : RespData l :=
  Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) (fun x => ν x / (r : ℂ))

private theorem cc_y (r : ℝ) (x : Site l) :
    (centralPrim_unit K β H ν r).y x = (Host.resp K β H ν).y x / r := by
  change (ν x / (r : ℂ)).im = (ν x).im / r
  exact Complex.div_ofReal_im _ _

private theorem cc_h (r : ℝ) : (centralPrim_unit K β H ν r).h = r ^ 3 * (Host.resp K β H ν).h := by
  change r ^ 2 * β / (K / r) = r ^ 3 * (β / K)
  rw [div_div_eq_mul_div]
  ring

private theorem cc_mass (hr : 0 < r) (x : Site l) :
    (centralPrim_unit K β H ν r).mass x = r * (Host.resp K β H ν).mass x := by
  unfold RespData.mass
  rw [cc_h K β H ν r, cc_y]
  field_simp

private theorem cc_C (hr : 0 < r) (hy : ∀ x, 0 < (Host.resp K β H ν).y x) :
    (centralPrim_unit K β H ν r).C = (Host.resp K β H ν).C := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hs : ((Real.sqrt r : ℝ) : ℂ) * (Real.sqrt r : ℝ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  have hs0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hG : (centralPrim_unit K β H ν r).G = (r : ℂ)⁻¹ • (Host.resp K β H ν).G :=
    cc_green H β hr.ne' ν
  ext a b
  simp only [RespData.C, of_apply, cc_y, hG, Matrix.smul_apply, smul_eq_mul]
  change ((r ^ 2 * β : ℝ) : ℂ) * _ * _ * _ = (β : ℂ) * _ * _ * _
  rw [Real.sqrt_div (hy a).le, Real.sqrt_div (hy b).le]
  push_cast
  rw [show (r : ℂ) ^ 2 = r * ((Real.sqrt r : ℝ) * (Real.sqrt r : ℝ)) by rw [hs]; ring]
  field_simp

private theorem cc_D (hr : 0 < r) (hy : ∀ x, 0 < (Host.resp K β H ν).y x) (a b : Site l) :
    (centralPrim_unit K β H ν r).D a b = (Host.resp K β H ν).D a b / r := by
  unfold RespData.D
  rw [cc_C K β H ν hr hy, cc_mass K β H ν hr, cc_mass K β H ν hr]
  change _ / (K / r * _ * _) = _ / (K * _ * _) / r
  rw [div_div]
  congr 1
  field_simp

private theorem cc_J (hr : 0 < r) (hy : ∀ x, 0 < (Host.resp K β H ν).y x) (b : ℕ) :
    (centralPrim_unit K β H ν r).J b = r ^ (3 * b) / r * (Host.resp K β H ν).J b := by
  unfold RespData.J
  rw [Real.mul_iSup_of_nonneg (by positivity)]
  congr 1
  funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : (centralPrim_unit K β H ν r).rho x z ^ (2 * b) =
      r ^ (3 * b) * (Host.resp K β H ν).rho x z ^ (2 * b)
      := by
    unfold RespData.rho
    rw [cc_h K β H ν r, Real.sqrt_mul (by positivity), pow_mul, pow_mul, pow_mul, ← mul_pow]
    congr 1
    have : Real.sqrt (r ^ 3) ^ 2 = r ^ 3 := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, mul_pow, this]
    ring
  rw [e, cc_mass K β H ν hr, cc_D K β H ν hr hy]
  field_simp

private theorem cc_Q (hr : 0 < r) :
    analyticQ (centralPrim_unit K β H ν r).G (centralPrim_unit K β H ν r).β =
      analyticQ (Host.resp K β H ν).G (Host.resp K β H ν).β := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hG : (centralPrim_unit K β H ν r).G = (r : ℂ)⁻¹ • (Host.resp K β H ν).G :=
    cc_green H β hr.ne' ν
  ext a b
  simp only [analyticQ, of_apply, hG, Matrix.smul_apply, smul_eq_mul]
  change ((r ^ 2 * β : ℝ) : ℂ) * _ = (β : ℂ) * _
  push_cast
  field_simp

private theorem cc_rootS (hr : 0 < r) (h : IsPositiveRoot H 0 β ν) :
    IsPositiveRoot ((r : ℂ) • H) 0 (r ^ 2 * β) (fun x => ν x / (r : ℂ)) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [cc_pencil H β hr.ne' ν, Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 hrc)).mul h.1
  · have h1 := congrFun (congrFun (cc_green H β hr.ne' ν) x) x
    unfold Host.green at h1
    rw [h1, Matrix.smul_apply, ← h.2.1 x, smul_eq_mul]
    exact div_eq_inv_mul _ _
  · rw [Complex.div_ofReal_im]
    exact div_pos (h.2.2 x) hr

omit [NeZero l] in
private theorem cc_realSym (h : RealSym H) (r : ℝ) : RealSym ((r : ℂ) • H) := by
  refine ⟨?_, fun x z => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, h.1.eq]
    simp
  · simp [Matrix.smul_apply, h.2 x z]

end Units

/-! ### Mixed norms under a comparison of the masses -/

private theorem cc_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The mixed bound under the masses `rc`, `r ≥ 1/2`. -/
private theorem cc_mix_mass {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {r t : ℝ} (hr : 1 / 2 ≤ r)
    {M : Matrix (Site l) (Site l) ℂ} (ht : 0 ≤ t) (h : MixLe c M t) :
    MixLe (fun x => r * c x) M (4 * t) := by
  have hr0 : 0 < r := by linarith
  have key : ∀ (p s : ℝ), 1 ≤ p → 1 - p / 2 = s → ∀ x : Site l → ℂ,
      wNorm p (fun x => r * c x) x = (r ^ s) ^ (1 / p) * wNorm p c x := by
    intro p s hp hs x
    unfold wNorm
    rw [← Real.mul_rpow (Real.rpow_nonneg hr0.le _) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)),
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs, Real.mul_rpow hr0.le (hc a).le, mul_assoc]
  intro x
  rw [key 4 (-1) (by norm_num) (by norm_num), key (4 / 3) (1 / 3) (by norm_num) (by norm_num),
    ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le]
  have h1 : r ^ (-1 * (1 / 4) : ℝ) ≤ 2 * r ^ (1 / 3 * (1 / (4 / 3)) : ℝ) := by
    have e : r ^ (-1 * (1 / 4) : ℝ) = r ^ (1 / 3 * (1 / (4 / 3)) : ℝ) * r ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hr0]
      norm_num
    rw [e, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
    calc r ^ (-(1 / 2) : ℝ) ≤ (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hr (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by norm_num [Real.rpow_neg_one]
  have h2 := h x
  have h3 := cc_wNorm_nonneg (4 / 3) (fun x => (hc x).le) x
  have h4 := cc_wNorm_nonneg 4 (fun x => (hc x).le) (M *ᵥ x)
  have h5 : 0 ≤ r ^ (1 / 3 * (1 / (4 / 3)) : ℝ) := Real.rpow_nonneg hr0.le _
  calc _ ≤ 2 * r ^ (1 / 3 * (1 / (4 / 3)) : ℝ) * (t * wNorm (4 / 3) c x) :=
        mul_le_mul h1 h2 h4 (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg h5 (mul_nonneg ht h3)]

/-! ### The lower form bound from local differences -/

/-- Two points of one arc are at distance less than its length. -/
private theorem cc_arc_dist {a x y : ZMod l} {len : ℕ} (hlen : len ≤ l) (hx : (x - a).val < len)
    (hy : (y - a).val < len) : cyclicDist x y < len := by
  have key : ∀ x y : ZMod l, (x - a).val < len → (y - a).val < len → (y - a).val ≤ (x - a).val →
      (x - y).val < len := by
    intro x y hx hy hxy
    have e : x - y = (((x - a).val - (y - a).val : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hxy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  unfold cyclicDist
  rcases le_total (y - a).val (x - a).val with h | h
  · exact (min_le_left _ _).trans_lt (key x y hx hy h)
  · exact (min_le_right _ _).trans_lt (key y x hy hx h)
/-- The spread of a weighted mean: `(t − Σwf)² ≤ Σw(t − f)²` for weights of sum one. -/
private theorem cc_jensen {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∑ i ∈ s, w i * t i) ^ 2 ≤ ∑ i ∈ s, w i * t i ^ 2 := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => w i * t i) (f := w)
    (g := fun i => w i * t i ^ 2) hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    fun i _ => le_of_eq (by ring)
  rwa [h1, one_mul] at this

open scoped Classical in
/-- The grid form against the local differences: `𝒟_c(f) ≤ 6800h²Σ_{dist(x,z) ≤ 3ℓ}(f_x − f_z)²`
for `c ≤ 9h/4`, `c(I) ≥ 1/36` and cells of diameter at most `ℓ`, `ℓ = h^{−1/2} ≥ 1`. -/
private theorem cc_form_le_local (G : Spatial.CellGrid l) (c f : Site l → ℝ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hc0 : ∀ a, 0 < c a) (hc : ∀ a, c a ≤ 9 / 4 * h)
    (hI : ∀ I, 1 / 36 ≤ G.cellMass c I)
    (hdiam : ∀ a b, G.cell a = G.cell b → (torusDist a b : ℝ) ≤ 1 / Real.sqrt h) :
    G.form c f ≤ 6800 * (h ^ 2 * ∑ x, ∑ z,
      (if (torusDist x z : ℝ) ≤ 3 / Real.sqrt h then (f x - f z) ^ 2 else 0)) := by
  have hs0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hs1 : 1 ≤ 1 / Real.sqrt h := by
    rw [le_div_iff₀ hs0, one_mul]
    exact Real.sqrt_le_one.2 hh1
  have h4 : 3 / Real.sqrt h = 3 * (1 / Real.sqrt h) := by ring
  set L := 1 / Real.sqrt h with hL
  have hm0 : ∀ I, 0 < G.cellMass c I := fun I => lt_of_lt_of_le (by norm_num) (hI I)
  -- the weights of one cell
  set w : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I a =>
    if G.cell a = I then c a / G.cellMass c I else 0 with hw
  have hw0 : ∀ I a, 0 ≤ w I a := fun I a => by
    simp only [hw]
    split_ifs
    · exact (div_pos (hc0 a) (hm0 I)).le
    · exact le_rfl
  have hw1 : ∀ I, ∑ a, w I a = 1 := fun I => by
    have e : ∀ a, w I a = (if G.cell a = I then c a else 0) / G.cellMass c I := fun a => by
      simp only [hw]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_div]
    exact div_self (hm0 I).ne'
  have hwb : ∀ I a, w I a ≤ if G.cell a = I then 81 * h else 0 := fun I a => by
    simp only [hw]
    split_ifs
    · rw [div_le_iff₀ (hm0 I)]
      have h1 := mul_le_mul_of_nonneg_left (hI I) (by positivity : (0 : ℝ) ≤ 81 * h)
      linarith [hc a]
    · exact le_rfl
  have hmean : ∀ I, G.cellMean c f I = ∑ a, w I a * f a := fun I => by
    unfold Spatial.CellGrid.cellMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hw]
    split_ifs
    · ring
    · simp
  -- the variance in a cell
  have hvar : ∀ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ≤
      183 * h ^ 2 * ∑ b, if G.cell a = G.cell b then (f a - f b) ^ 2 else 0 := by
    intro a
    have e : f a - G.cellMean c f (G.cell a) = ∑ b, w (G.cell a) b * (f a - f b) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw1, one_mul, hmean]
    have h1 := cc_jensen Finset.univ (w (G.cell a)) (fun b => f a - f b) (fun b _ => hw0 _ b)
      (hw1 _)
    rw [e]
    calc c a * (∑ b, w (G.cell a) b * (f a - f b)) ^ 2
        ≤ 9 / 4 * h * ∑ b, w (G.cell a) b * (f a - f b) ^ 2 :=
          mul_le_mul (hc a) h1 (sq_nonneg _) (by positivity)
      _ ≤ 9 / 4 * h * ∑ b, 81 * h * (if G.cell a = G.cell b then (f a - f b) ^ 2 else 0) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right (hwb (G.cell a) b) (sq_nonneg (f a - f b))
          refine h2.trans (le_of_eq ?_)
          by_cases h3 : G.cell b = G.cell a
          · rw [ite_eq_left h3, ite_eq_left h3.symm]
          · rw [ite_eq_right h3, ite_eq_right (Ne.symm h3)]
            simp
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          have h3 : 0 ≤ ∑ b, (if G.cell a = G.cell b then (f a - f b) ^ 2 else 0) :=
            Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
          nlinarith [mul_nonneg (sq_nonneg h) h3]
  -- the difference of two means
  have hdiff : ∀ I I', (G.cellMean c f I - G.cellMean c f I') ^ 2 ≤ 6561 * h ^ 2 *
      ∑ a, ∑ b, if G.cell a = I ∧ G.cell b = I' then (f a - f b) ^ 2 else 0 := by
    intro I I'
    have e : G.cellMean c f I - G.cellMean c f I' =
        ∑ a, w I a * ∑ b, w I' b * (f a - f b) := by
      have e1 : ∀ a, ∑ b, w I' b * (f a - f b) = f a - G.cellMean c f I' := fun a => by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hw1, one_mul, hmean]
      simp only [e1]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw1, one_mul, hmean I]
    rw [e]
    refine (cc_jensen Finset.univ (w I) _ (fun a _ => hw0 _ a) (hw1 _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := cc_jensen Finset.univ (w I') (fun b => f a - f b) (fun b _ => hw0 _ b) (hw1 _)
    refine (mul_le_mul_of_nonneg_left h1 (hw0 I a)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h2 := hwb I a
    have h3 := hwb I' b
    by_cases h5 : G.cell a = I
    · by_cases h6 : G.cell b = I'
      · rw [ite_eq_left h5] at h2
        rw [ite_eq_left h6] at h3
        rw [ite_eq_left ⟨h5, h6⟩, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (mul_le_mul h2 h3 (hw0 _ _) (by positivity)).trans (le_of_eq (by ring))
      · rw [ite_eq_right h6] at h3
        rw [le_antisymm h3 (hw0 _ _), ite_eq_right fun h => h6 h.2]
        simp
    · rw [ite_eq_right h5] at h2
      rw [le_antisymm h2 (hw0 _ _), ite_eq_right fun h => h5 h.1]
      simp
  -- the pairs that enter
  set N : Site l → Site l → ℝ := fun x z =>
    if (torusDist x z : ℝ) ≤ 3 * L then (f x - f z) ^ 2 else 0 with hN
  have hN0 : ∀ x z, 0 ≤ N x z := fun x z => by simp only [hN]; split_ifs <;> positivity
  have hsame : ∀ a b, (if G.cell a = G.cell b then (f a - f b) ^ 2 else 0) ≤ N a b := by
    intro a b
    split_ifs with h1
    · simp only [hN]
      rw [ite_eq_left (by linarith [hdiam a b h1])]
    · exact hN0 a b
  have hadj : ∀ a b, (if G.Adj (G.cell a) (G.cell b) then (f a - f b) ^ 2 else 0) ≤ N a b := by
    intro a b
    split_ifs with h1
    · obtain ⟨-, a', b', h2, h3, h5⟩ := h1
      have h6 := hdiam a a' h2.symm
      have h7 := hdiam b' b h3
      have h8 := (transferSquares_torusDist_triangle a a' b).trans
        (add_le_add le_rfl (transferSquares_torusDist_triangle a' b' b))
      have h9 : (torusDist a b : ℝ) ≤ torusDist a a' + (torusDist a' b' + torusDist b' b) := by
        exact_mod_cast h8
      rw [h5, Nat.cast_one] at h9
      simp only [hN]
      rw [ite_eq_left (by linarith)]
    · exact hN0 a b
  have hsum2 : ∑ I, ∑ I', (if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) ≤
      6561 * h ^ 2 * ∑ a, ∑ b, N a b := by
    calc _ ≤ ∑ I, ∑ I', 6561 * h ^ 2 * ∑ a, ∑ b, (if G.cell a = I ∧ G.cell b = I' then
          (if G.Adj I I' then (f a - f b) ^ 2 else 0) else 0) := by
          refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => ?_
          split_ifs with h1
          · exact hdiff I I'
          · simp
      _ = 6561 * h ^ 2 * ∑ a, ∑ b, ∑ I, ∑ I', (if G.cell a = I ∧ G.cell b = I' then
          (if G.Adj I I' then (f a - f b) ^ 2 else 0) else 0) := by
          simp only [← Finset.mul_sum]
          congr 1
          calc _ = ∑ I, ∑ a, ∑ b, ∑ I', (if G.cell a = I ∧ G.cell b = I' then
                (if G.Adj I I' then (f a - f b) ^ 2 else 0) else 0) := by
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => le_trans (le_of_eq ?_) (hadj a b)) (by positivity)
          rw [Finset.sum_eq_single (G.cell a) (fun I _ hI => Finset.sum_eq_zero fun I' _ => by
              rw [ite_eq_right fun h => hI h.1.symm]) (by simp),
            Finset.sum_eq_single (G.cell b) (fun I' _ hI => by
              rw [ite_eq_right fun h => hI h.2.symm]) (by simp), ite_eq_left ⟨rfl, rfl⟩]
  have hsum1 : ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ≤
      183 * h ^ 2 * ∑ a, ∑ b, N a b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hvar a).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hsame a b) (by positivity))
  have hNN : 0 ≤ h ^ 2 * ∑ a, ∑ b, N a b :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hN0 a b)
  have e : G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
    ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 := by
    unfold Spatial.CellGrid.form
    rfl
  rw [e, h4]
  change _ ≤ 6800 * (h ^ 2 * ∑ a, ∑ b, N a b)
  nlinarith
/-- At a positive solution the form of `ℒ` is the pair energy of (17.3) [as:form]. -/
private theorem cc_lap_pair (d : RespData l) (hM : (Spatial.SpatialData.ofResp d).IsMarkov)
    (f : Site l → ℝ) :
    f ⬝ᵥ (d.Lap *ᵥ f) = Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
  obtain ⟨hc, hDs, -, hrow⟩ := hM
  simp only [Spatial.SpatialData.ofResp] at hc hDs hrow
  have hT : ∀ a b, d.T0 a b = d.mass a * d.D a b * d.mass b := by
    intro a b
    have ha := (hc a).ne'
    have hb := (hc b).ne'
    simp only [RespData.T0, RespData.D]
    field_simp
  have hDsym : ∀ a b, d.D a b = d.D b a := fun a b => by
    have := congrFun (congrFun hDs b) a
    simpa [Matrix.transpose_apply] using this
  have hrow' : ∀ a, ∑ b, d.D a b * d.mass b = 1 := fun a => by simpa using hrow a
  have hcol : ∀ b, ∑ a, d.mass a * d.D a b * d.mass b = d.mass b := fun b => by
    rw [← Finset.sum_mul]
    have : ∑ a, d.mass a * d.D a b = 1 := by
      rw [← hrow' b]
      exact Finset.sum_congr rfl fun a _ => by rw [hDsym]; ring
    rw [this, one_mul]
  have hrw : ∀ a, ∑ b, d.mass a * d.D a b * d.mass b = d.mass a := fun a => by
    have : ∑ b, d.mass a * d.D a b * d.mass b = d.mass a * ∑ b, d.D a b * d.mass b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hrow' a, mul_one]
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ a, d.mass a * f a ^ 2) -
      ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    simp only [RespData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT]; ring
  have e1 : ∑ a, ∑ b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
      (∑ a, d.mass a * f a ^ 2) + (∑ b, d.mass b * f b ^ 2) -
        2 * ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    have : ∀ a b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
        d.mass a * d.D a b * d.mass b * f a ^ 2 + d.mass a * d.D a b * d.mass b * f b ^ 2 -
          2 * (d.mass a * d.D a b * d.mass b * f a * f b) := fun a b => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hrw a]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, hcol b]
  rw [hL]
  simp only [Host.pairEnergy, Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply]
  rw [e1]
  ring

/-- The two descriptions of a rectangle of sides at most `l`. -/
private theorem cc_rect (s : Site l) {a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) :
    rect s a b = Host.rect s a b := by
  ext x
  simp only [rect, Host.rect, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt (h1.trans_le ha), ZMod.val_natCast_of_lt (h2.trans_le hb)]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((x.1 - s.1).val, (x.2 - s.2).val), ⟨h1, h2⟩, ?_⟩
    ext <;> simp

/-- The two distances to a set of sites. -/
private theorem cc_rhoSet (d : RespData l) (S : Finset (Site l)) (x : Site l) :
    rhoSet d x S = Host.setDist S x * Real.sqrt d.h := by
  unfold rhoSet Host.setDist
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [← Finset.inf'_eq_csInf_image S hS, ← Finset.inf'_eq_csInf_image S hS,
      Finset.apply_inf'_eq_inf'_comp hS (fun t => t * Real.sqrt d.h)
      (fun a b => min_mul_of_nonneg a b (Real.sqrt_nonneg _))]
    rfl

/-- The mixed norm of the entrywise conjugate. -/
private theorem cc_mix_conj {c : Site l → ℝ} {M M' : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : MixLe c M t) (hM : ∀ a b, M' a b = star (M a b)) : MixLe c M' t := by
  intro x
  have h1 := h (star x)
  have e1 : ∀ a, ‖(M' *ᵥ x) a‖ = ‖(M *ᵥ star x) a‖ := fun a => by
    rw [← norm_star ((M *ᵥ star x) a)]
    congr 1
    simp only [mulVec, dotProduct, star_sum, star_mul', Pi.star_apply, star_star, hM]
  have e2 : ∀ a, ‖(star x) a‖ = ‖x a‖ := fun a => norm_star _
  unfold wNorm at h1 ⊢
  simp only [e1, e2] at h1 ⊢
  exact h1

/-! ### The primary bounds in a second unit -/

section Prim

/-- `C` is symmetric at a positive solution. -/
private theorem cc_C_symm {d : RespData l} (hd : RootState d) : d.Cᵀ = d.C := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  ext a b
  simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
  ring

/-- The two halves of an arc of length `w ≤ l`. -/
private theorem cc_arc_split (t : ZMod l) {a w : ℕ} (ha : a ≤ w) (hw : w ≤ l) :
    (if t.val < w then (1 : ℂ) else 0) =
      (if t.val < a then 1 else 0) + (if (t - (a : ZMod l)).val < w - a then 1 else 0) := by
  have htl := ZMod.val_lt t
  rcases Nat.lt_or_ge t.val a with h | h
  · have h2 : ¬ (t - (a : ZMod l)).val < w - a := by
      rcases Nat.lt_or_ge a l with hal | hal
      · have hv : ((a : ZMod l)).val = a := ZMod.val_natCast_of_lt hal
        have e : ((a : ZMod l) - t).val = a - t.val := by
          rw [ZMod.val_sub (by rw [hv]; exact h.le), hv]
        have hne : (a : ZMod l) - t ≠ 0 := fun h0 => by
          rw [h0, ZMod.val_zero] at e
          omega
        rw [← neg_sub, ZMod.neg_val, ite_eq_right hne, e]
        omega
      · omega
    rw [ite_eq_left h, ite_eq_right h2, ite_eq_left (by omega), add_zero]
  · have hal : a < l := by omega
    have hv : ((a : ZMod l)).val = a := ZMod.val_natCast_of_lt hal
    have e : (t - (a : ZMod l)).val = t.val - a := by
      rw [ZMod.val_sub (by rw [hv]; exact h), hv]
    rw [e, ite_eq_right (not_lt.2 h), zero_add]
    by_cases h3 : t.val < w
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]

omit [NeZero l] in
/-- The distance to a set is at most the distance to a nonempty subset. -/
private theorem cc_setDist_anti {S S' : Finset (Site l)} (h : S' ⊆ S) (hS : S'.Nonempty)
    (x : Site l) : Host.setDist S x ≤ Host.setDist S' x := by
  unfold Host.setDist
  refine csInf_le_csInf ⟨0, ?_⟩ ?_ (Set.image_mono (by exact_mod_cast h))
  · rintro _ ⟨y, -, rfl⟩
    exact Nat.cast_nonneg _
  · exact (Finset.coe_nonempty.2 hS).image _

omit [NeZero l] in
private theorem cc_setDist_nonneg (S : Finset (Site l)) (x : Site l) : 0 ≤ Host.setDist S x := by
  unfold Host.setDist
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y, -, rfl⟩
  exact Nat.cast_nonneg _

/-- One piece of a rectangle: the weight of the rectangle in the second unit against the weight of
the piece. -/
private theorem cc_piece {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {S S' : Finset (Site l)}
    (h : S' ⊆ S) {q q' t : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (hqq : q' ≤ 2 * q) (v : ℕ)
    (M : Matrix (Site l) (Site l) ℂ)
    (hM : MixLe c (diagonal (fun x => (((1 + Host.setDist S' x * q) ^ v : ℝ) : ℂ)) * M *
      diagonal (fun x => if x ∈ S' then (1 : ℂ) else 0)) t) :
    MixLe c (diagonal (fun x => (((1 + Host.setDist S x * q') ^ v : ℝ) : ℂ)) * M *
      diagonal (fun x => if x ∈ S' then (1 : ℂ) else 0)) (2 ^ v * t) := by
  refine terminalCells_mix_dom hc (by positivity) (fun x a => ?_) hM
  have e1 := terminalCells_apply (fun z => (1 + Host.setDist S z * q') ^ v) M S' x a
  have e2 := terminalCells_apply (fun z => (1 + Host.setDist S' z * q) ^ v) M S' x a
  unfold restr at e1 e2
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, ← mul_assoc]
  rcases S'.eq_empty_or_nonempty with rfl | hS
  · have e : (M * diagonal (fun x : Site l => if x ∈ (∅ : Finset (Site l)) then (1 : ℂ) else 0)) = 0
        := by
      have : (fun x : Site l => if x ∈ (∅ : Finset (Site l)) then (1 : ℂ) else 0) = 0 := by
        funext x
        simp
      rw [this]
      simp
    rw [e]
    simp
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := cc_setDist_anti h hS a
    have h2 := cc_setDist_nonneg S a
    have h3 := cc_setDist_nonneg S' a
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ v
    have h4 : Host.setDist S a * q' ≤ Host.setDist S' a * (2 * q) :=
      mul_le_mul h1 hqq hq' h3
    linarith

/-- The weighted bound on a rectangle in the second unit from the four halves of its sides. -/
private theorem cc_four {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {q q' t : ℝ} (hq : 0 ≤ q)
    (hq' : 0 ≤ q') (hqq : q' ≤ 2 * q) (v : ℕ) (M : Matrix (Site l) (Site l) ℂ) {W : ℕ}
    (hM : ∀ (s : Site l) (a b : ℕ), a ≤ W → b ≤ W →
      MixLe c (diagonal (fun x => (((1 + Host.setDist (Host.rect s a b) x * q) ^ v : ℝ) : ℂ)) * M *
        diagonal (fun x => if x ∈ Host.rect s a b then (1 : ℂ) else 0)) t)
    (s : Site l) {w₁ w₂ : ℕ} (h1 : w₁ ≤ l) (h2 : w₂ ≤ l) (h1W : w₁ ≤ 2 * W) (h2W : w₂ ≤ 2 * W) :
    MixLe c (diagonal (fun x => (((1 + Host.setDist (Host.rect s w₁ w₂) x * q') ^ v : ℝ) : ℂ)) *
      M * diagonal (fun x => if x ∈ Host.rect s w₁ w₂ then (1 : ℂ) else 0)) (4 * (2 ^ v * t)) := by
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = w₁ / 2 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = w₂ / 2 := ⟨_, rfl⟩
  set S := Host.rect s w₁ w₂ with hS
  set S₁ := Host.rect s a₁ a₂ with hS₁
  set S₂ := Host.rect (s.1 + (a₁ : ZMod l), s.2) (w₁ - a₁) a₂ with hS₂
  set S₃ := Host.rect (s.1, s.2 + (a₂ : ZMod l)) a₁ (w₂ - a₂) with hS₃
  set S₄ := Host.rect (s.1 + (a₁ : ZMod l), s.2 + (a₂ : ZMod l)) (w₁ - a₁) (w₂ - a₂) with hS₄
  have hind : ∀ (s : Site l) (a b : ℕ) (x : Site l),
      (if x ∈ Host.rect s a b then (1 : ℂ) else 0) =
        (if (x.1 - s.1).val < a then 1 else 0) * (if (x.2 - s.2).val < b then 1 else 0) := by
    intro s a b x
    simp only [Host.rect, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  have hsum : ∀ x, (if x ∈ S then (1 : ℂ) else 0) = (if x ∈ S₁ then 1 else 0) +
      (if x ∈ S₂ then 1 else 0) + (if x ∈ S₃ then 1 else 0) + (if x ∈ S₄ then 1 else 0) := by
    intro x
    rw [hS, hS₁, hS₂, hS₃, hS₄, hind, hind, hind, hind, hind,
      cc_arc_split (x.1 - s.1) (show a₁ ≤ w₁ by omega) h1,
      cc_arc_split (x.2 - s.2) (show a₂ ≤ w₂ by omega) h2]
    simp only [sub_sub]
    ring
  have hsub : ∀ T : Finset (Site l), T = S₁ ∨ T = S₂ ∨ T = S₃ ∨ T = S₄ → T ⊆ S := by
    intro T hT x hx
    by_contra hx'
    have h3 := congrArg Complex.re (hsum x)
    rw [ite_eq_right hx'] at h3
    have hn : ∀ T : Finset (Site l), 0 ≤ (if x ∈ T then (1 : ℂ) else 0).re := fun T => by
      split_ifs <;> simp
    have h4 : (if x ∈ T then (1 : ℂ) else 0).re = 1 := by rw [ite_eq_left hx]; simp
    simp only [Complex.add_re, Complex.zero_re] at h3
    rcases hT with rfl | rfl | rfl | rfl <;>
      linarith [hn S₁, hn S₂, hn S₃, hn S₄]
  have hdiag : diagonal (fun x => if x ∈ S then (1 : ℂ) else 0) =
      diagonal (fun x => if x ∈ S₁ then (1 : ℂ) else 0) +
      diagonal (fun x => if x ∈ S₂ then (1 : ℂ) else 0) +
      diagonal (fun x => if x ∈ S₃ then (1 : ℂ) else 0) +
      diagonal (fun x => if x ∈ S₄ then (1 : ℂ) else 0) := by
    rw [diagonal_add, diagonal_add, diagonal_add]
    exact congrArg diagonal (funext hsum)
  rw [hdiag, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add]
  have p1 := cc_piece hc (hsub S₁ (by simp)) hq hq' hqq v M (hM _ _ _ (by omega) (by omega))
  have p2 := cc_piece hc (hsub S₂ (by simp)) hq hq' hqq v M (hM _ _ _ (by omega) (by omega))
  have p3 := cc_piece hc (hsub S₃ (by simp)) hq hq' hqq v M (hM _ _ _ (by omega) (by omega))
  have p4 := cc_piece hc (hsub S₄ (by simp)) hq hq' hqq v M (hM _ _ _ (by omega) (by omega))
  have := terminalCells_mix_add hc (terminalCells_mix_add hc (terminalCells_mix_add hc p1 p2) p3) p4
  convert this using 1
  ring

/-- (17.2) [as:spatial] in the second unit, from the bounds of the first: the constants grow by
`2·2^b` and `16·2^v`. -/
private theorem cc_spatial (K β : ℝ) (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ) {r : ℝ}
    (hr1 : 9 / 10 ≤ r) (hr2 : r ≤ 11 / 10) (hd : RootState (Host.resp K β H ν))
    (hKβ : 4 ≤ K / β) (hKl : 2 * Real.sqrt (K / β) ≤ l) {Mo : ℕ} {Cm Cv : ℕ → ℝ}
    (hJ : ∀ b, b ≤ Mo → (Host.resp K β H ν).J b ≤ Cm b)
    (hT : ∀ v, v ≤ Mo → TerminalEnd (Host.resp K β H ν) v (Cv v)) (𝔅 𝔙 : Finset ℕ)
    (h𝔅 : 𝔅 ⊆ Finset.range (Mo + 1)) (h𝔙 : 𝔙 ⊆ Finset.range (Mo + 1)) :
    Host.SpatialBounds (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) (fun x => ν x / (r : ℂ))) 𝔅 𝔙
      (fun b => 2 * 2 ^ b * Cm b) (fun v => 16 * 2 ^ v * Cv v) := by
  have hr : 0 < r := by linarith
  obtain ⟨-, -, -, -, hc, -, -⟩ := field_markov _ hd
  have hy : ∀ x, 0 < (Host.resp K β H ν).y x := by
    obtain ⟨-, -, H', E', -, hν, -⟩ := hd
    exact fun x => hν.2.2 x
  change Host.SpatialBounds (centralPrim_unit K β H ν r) _ _ _ _
  set d := Host.resp K β H ν with hdef
  have hh : d.h = β / K := rfl
  have hq0 : 0 < d.h := div_pos hd.1 hd.2.1
  have hq : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hq0
  have hℓ : Real.sqrt (K / β) = 1 / Real.sqrt d.h := by
    rw [hh, one_div, ← Real.sqrt_inv, inv_div]
  have hℓ2 : 2 ≤ 1 / Real.sqrt d.h := by
    rw [← hℓ]
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [hℓ] at hKl
  set ℓ := 1 / Real.sqrt d.h with hℓdef
  have hℓq : ℓ * Real.sqrt d.h = 1 := by rw [hℓdef]; field_simp
  -- the unit of length
  have hq' : Real.sqrt (centralPrim_unit K β H ν r).h = Real.sqrt (r ^ 3) * Real.sqrt d.h := by
    rw [cc_h K β H ν r, Real.sqrt_mul (by positivity)]
  have hs1 : 17 / 20 ≤ Real.sqrt (r ^ 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := pow_le_pow_left₀ (by norm_num) hr1 3
    linarith [show (17 / 20 : ℝ) ^ 2 ≤ (9 / 10) ^ 3 by norm_num]
  have hs2 : Real.sqrt (r ^ 3) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := pow_le_pow_left₀ hr.le hr2 3
    linarith [show (11 / 10 : ℝ) ^ 3 ≤ 2 ^ 2 by norm_num]
  have hqq : Real.sqrt (centralPrim_unit K β H ν r).h ≤ 2 * Real.sqrt d.h := by
    rw [hq']
    exact mul_le_mul_of_nonneg_right hs2 hq.le
  have hmass : (centralPrim_unit K β H ν r).mass = fun x => r * d.mass x :=
      funext (cc_mass K β H ν hr)
  have hCC : (centralPrim_unit K β H ν r).C = d.C := cc_C K β H ν hr hy
  have hCsym : d.Cᵀ = d.C := cc_C_symm hd
  refine ⟨fun b hb => ?_, fun v hv => ?_⟩
  · have h1 := hJ b (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h𝔅 hb)))
    have hJ0 : 0 ≤ d.J b := Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ => by
      have h1 := (hc z).le
      have h2 : 0 ≤ d.rho x z := terminalCells_rho_nonneg d x z
      positivity
    rw [cc_J K β H ν hr hy]
    refine mul_le_mul ?_ h1 hJ0 (by positivity)
    rw [div_le_iff₀ hr, pow_mul]
    have h2 : (r ^ 3) ^ b ≤ 2 ^ b := by
      refine pow_le_pow_left₀ (by positivity) ?_ b
      have := pow_le_pow_left₀ hr.le hr2 3
      linarith [show (11 / 10 : ℝ) ^ 3 ≤ 2 by norm_num]
    have h3 : (0 : ℝ) < 2 ^ b := by positivity
    nlinarith
  · obtain ⟨h1, h2⟩ := hT v (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h𝔙 hv)))
    have hCv := terminalCells_mix_nonneg hc h1
    have hp : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
    refine ⟨?_, fun s w₁ w₂ _ _ hw₁ hw₂ => ?_⟩
    · rw [hmass, hCC]
      refine terminalCells_mix_mono (fun x => mul_pos hr (hc x))
        (cc_mix_mass hc (by linarith) hCv h1) ?_
      nlinarith [mul_le_mul_of_nonneg_right hp hCv]
    · -- the pieces in the first unit
      have hW : ∀ a : ℕ, a ≤ ⌊ℓ⌋₊ → (a : ℝ) ≤ ℓ := fun a ha =>
        (Nat.le_floor_iff (by linarith)).1 ha
      have hWl : ∀ a : ℕ, a ≤ ⌊ℓ⌋₊ → a ≤ l := fun a ha => by
        have := hW a ha
        exact_mod_cast (show (a : ℝ) ≤ l by linarith)
      have hM : ∀ (s : Site l) (a b : ℕ), a ≤ ⌊ℓ⌋₊ → b ≤ ⌊ℓ⌋₊ →
          MixLe d.mass (diagonal (fun x => (((1 + Host.setDist (Host.rect s a b) x *
            Real.sqrt d.h) ^ v : ℝ) : ℂ)) * d.C *
            diagonal (fun x => if x ∈ Host.rect s a b then (1 : ℂ) else 0)) (Cv v) := by
        intro s a b ha hb
        have h3 := h2 s a b (hW a ha) (hW b hb)
        rw [cc_rect s (hWl a ha) (hWl b hb)] at h3
        simp only [cc_rhoSet] at h3
        exact h3
      have hside : ∀ w : ℕ, (w : ℝ) * Real.sqrt (centralPrim_unit K β H ν r).h ≤ 1 →
          w ≤ l ∧ w ≤ 2 * ⌊ℓ⌋₊ := by
        intro w hw
        rw [hq'] at hw
        have h3 : (w : ℝ) * (17 / 20 * Real.sqrt d.h) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 hq.le)
            (Nat.cast_nonneg w)).trans hw
        have h4 : (w : ℝ) ≤ 20 / 17 * ℓ := by
          have : (w : ℝ) * (17 / 20 * Real.sqrt d.h) ≤ ℓ * Real.sqrt d.h := by rw [hℓq]; exact h3
          have h5 : ((w : ℝ) * (17 / 20)) * Real.sqrt d.h ≤ ℓ * Real.sqrt d.h := by linarith
          have := le_of_mul_le_mul_right h5 hq
          linarith
        refine ⟨by exact_mod_cast (show (w : ℝ) ≤ l by linarith), ?_⟩
        by_contra hcon
        have h5 : 2 * ⌊ℓ⌋₊ + 1 ≤ w := by omega
        have h6 : (2 * (⌊ℓ⌋₊ : ℝ) + 1) ≤ w := by exact_mod_cast h5
        have h7 := Nat.lt_floor_add_one ℓ
        have h8 : (2 : ℝ) ≤ (⌊ℓ⌋₊ : ℝ) := by
          exact_mod_cast (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hℓ2)
        linarith
      have h4 := cc_four hc hq.le (Real.sqrt_nonneg _) hqq v d.C hM s (hside w₁ hw₁).1
        (hside w₂ hw₂).1 (hside w₁ hw₁).2 (hside w₂ hw₂).2
      have h5 := cc_mix_mass hc (r := r) (by linarith) (by positivity) h4
      have h6 : MixLe (centralPrim_unit K β H ν r).mass
          (Host.weighted (centralPrim_unit K β H ν r) v (Host.rect s w₁ w₂)
          (centralPrim_unit K β H ν r).C) (16 * 2 ^ v * Cv v) := by
        rw [hmass, hCC]
        rw [show 16 * 2 ^ v * Cv v = 4 * (4 * (2 ^ v * Cv v)) by ring]
        exact h5
      refine ⟨h6, cc_mix_conj h6 fun a b => ?_⟩
      have hsym : (centralPrim_unit K β H ν r).C b a = (centralPrim_unit K β H ν r).C a b := by
        rw [hCC]
        exact congrFun (congrFun hCsym a) b
      simp only [Host.weighted, Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply,
        hsym]
      rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]
      congr 1
      split_ifs <;> simp

/-- The bounds of a primary matrix in the unit `Y_o = rY` from those in the unit `Y`: the form
bounds (17.3) [as:form] come from the local Poincaré inequality (15.17) [co:grid] and from `J_60`.
-/
theorem centralPrim_out (Cgp J60 : ℝ) (hCgp : 0 < Cgp) : ∃ am ap : ℝ, 0 < am ∧ am ≤ ap ∧
    ∀ (l : ℕ) [NeZero l] (K β : ℝ) (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ) (r : ℝ)
      (w : ℂ) (δ CP Z : ℝ) (Mo Mo' : ℕ) (Cm Cv : ℕ → ℝ),
    9 / 10 ≤ r → r ≤ 11 / 10 → RealSym H → IsPositiveRoot H 0 β ν →
    RootState (Host.resp K β H ν) → 4 ≤ K / β → 2 * Real.sqrt (K / β) ≤ l → w.im = 1 →
    (∀ x, ‖ν x / (r : ℂ) - w‖ ≤ δ) → (∀ x, ‖ν x / (r : ℂ) - w‖ ≤ 1 / 2) →
    OpNormLe (analyticQ (Host.resp K β H ν).G (Host.resp K β H ν).β) δ →
    (∀ b, b ≤ Mo' → (Host.resp K β H ν).J b ≤ Cm b) → Mo ≤ Mo' → 60 ≤ Mo' → Cm 60 ≤ J60 →
    (∀ v, v ≤ Mo' → TerminalEnd (Host.resp K β H ν) v (Cv v)) →
    LocalPoinc (Host.resp K β H ν) Cgp →
    (∀ μ : ℝ, 1 ≤ μ → ∀ x, (passiveN (Host.resp K β H ν).C μ x x).re ≤
      CP * (K * (Host.resp K β H ν).mass x)) →
    Host.RangeLe ((r : ℂ) • H) Z → Host.RowSumLe ((r : ℂ) • H) Z →
    PrimOut Z (K / r) (r ^ 2 * β) w δ CP Mo (fun b => 2 * 2 ^ b * Cm b)
      (fun v => 16 * 2 ^ v * Cv v) am ap ((r : ℂ) • H) := by
  obtain ⟨ap, hap, hup⟩ := Host.form_upper (2 * 2 ^ 60 * J60) 9 (9 / 4)
  refine ⟨min ap (1 / (13600 * Cgp)), ap, lt_min hap (by positivity), min_le_left _ _, ?_⟩
  intro l _ K β H ν r w δ CP Z Mo Mo' Cm Cv hr1 hr2 hH hroot hd hKβ hKl hw hδ hδ2 hQ hJ hMo hMo60
    hJ60 hT hLP hpass hrange hrow
  have hr : 0 < r := by linarith
  have hβ : 0 < β := hd.1
  have hK : 0 < K := hd.2.1
  obtain ⟨-, -, -, -, hc, -, -⟩ := field_markov _ hd
  have hy : ∀ x, 0 < (Host.resp K β H ν).y x := fun x => hroot.2.2 x
  have hsp := cc_spatial K β H ν hr1 hr2 hd hKβ hKl hJ hT
  have hsub : Finset.range (Mo + 1) ⊆ Finset.range (Mo' + 1) :=
    Finset.range_subset_range.2 (by omega)
  have hCC : (centralPrim_unit K β H ν r).C = (Host.resp K β H ν).C := cc_C K β H ν hr hy
  have hm := cc_mass K β H ν hr
  have hroot' := cc_rootS β H ν hr hroot
  have hH' := cc_realSym H hH r
  have hr3 : r ^ 3 ≤ 4 / 3 := by
    have := pow_le_pow_left₀ hr.le hr2 3
    linarith [show (11 / 10 : ℝ) ^ 3 ≤ 4 / 3 by norm_num]
  have hr3' : 7 / 10 ≤ r ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hr1 3
    linarith [show (7 / 10 : ℝ) ≤ (9 / 10) ^ 3 by norm_num]
  have hβ' : 0 < r ^ 2 * β := by positivity
  have hK' : 0 < K / r := by positivity
  have hKo : K / r / (r ^ 2 * β) = K / β / r ^ 3 := by field_simp
  have hKo1 : 1 ≤ K / r / (r ^ 2 * β) := by
    rw [hKo, le_div_iff₀ (by positivity)]
    linarith
  have hKol : Real.sqrt (K / r / (r ^ 2 * β)) ≤ l := by
    refine le_trans ?_ hKl
    rw [hKo]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [div_pos hK hβ]
  have hM := Host.resp_isMarkov hH' hK' hβ' hroot'
  obtain ⟨hball, hcell⟩ := Host.resp_bounds hβ' hKo1 hKol ((r : ℂ) • H) hw hδ2
  obtain ⟨G, hG, hox, hoy⟩ := Host.grid_cyclic_exists (l := l) _ (Real.one_le_sqrt.2 hKo1)
  refine ⟨hH', hrange, hrow, fun x => ν x / (r : ℂ), hroot', hδ, ?_,
    fun 𝔅 𝔙 h𝔅 h𝔙 => hsp 𝔅 𝔙 (h𝔅.trans hsub) (h𝔙.trans hsub), ⟨G, hG, fun f => ⟨?_, ?_⟩⟩,
    fun μ hμ x => ?_⟩
  · have h1 : OpNormLe (analyticQ (centralPrim_unit K β H ν r).G (centralPrim_unit K β H ν r).β)
        δ := by
      rw [cc_Q K β H ν hr]
      exact hQ
    exact h1
  · -- the lower bound
    change min ap (1 / (13600 * Cgp)) * G.form (centralPrim_unit K β H ν r).mass f ≤ _
    set d := Host.resp K β H ν with hdef
    set d' := centralPrim_unit K β H ν r with hd'
    have hh : 0 < d.h := div_pos hβ hK
    have hh1 : d.h ≤ 1 / 4 := by
      have : d.h = (K / β)⁻¹ := (inv_div _ _).symm
      rw [this, one_div]
      exact inv_anti₀ (by norm_num) hKβ
    have hh' : d'.h = r ^ 3 * d.h := cc_h K β H ν r
    have hh0' : 0 < d'.h := by rw [hh']; positivity
    have hℓ' : Real.sqrt (K / r / (r ^ 2 * β)) = 1 / Real.sqrt d'.h := by
      rw [one_div, ← Real.sqrt_inv]
      congr 1
      exact (inv_div _ _).symm
    have hyo : ∀ x, (ν x / (r : ℂ)).im ≤ 3 / 2 ∧ 0 < (ν x / (r : ℂ)).im := fun x => by
      have h1 := (Complex.abs_im_le_norm _).trans (hδ2 x)
      rw [Complex.sub_im, hw, abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    have hmass : ∀ a, d'.mass a ≤ 9 / 4 * d'.h := fun a => by
      change d'.h * (ν a / (r : ℂ)).im ^ 2 ≤ _
      have h1 := pow_le_pow_left₀ (hyo a).2.le (hyo a).1 2
      nlinarith
    have hdiam1 : ∀ {k : ℕ} (cz : ZMod l → Fin k),
        Spatial.ArcComparable cz (1 / 3) 1 (Real.sqrt (K / r / (r ^ 2 * β))) →
        ∀ a b, cz a = cz b → (cyclicDist a b : ℝ) ≤ 1 / Real.sqrt d'.h := by
      intro k cz h a b hab
      obtain ⟨o, len, -, h1, h2, -, h4⟩ := h (cz b)
      have h5 := cc_arc_dist h1 ((h2 a).1 hab) ((h2 b).1 rfl)
      have h6 : (cyclicDist a b : ℝ) ≤ len := by exact_mod_cast h5.le
      rw [← hℓ']
      linarith
    have h1 := cc_form_le_local G d'.mass f hh0' (by rw [hh']; nlinarith) (fun a => hM.1 a) hmass
      (fun I => (hcell G hG I).1) fun a b hab => by
        have h2 := hdiam1 _ hG.1 a.1 b.1 (congrArg Prod.fst hab)
        have h3 := hdiam1 _ hG.2 a.2 b.2 (congrArg Prod.snd hab)
        unfold torusDist
        rw [Nat.cast_max]
        exact max_le h2 h3
    have hrad : 3 / Real.sqrt d'.h ≤ 4 / Real.sqrt d.h := by
      have h2 : 3 / 4 * Real.sqrt d.h ≤ Real.sqrt d'.h := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt hh.le, hh']
        nlinarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hh0') (Real.sqrt_pos.2 hh)]
      linarith
    have h2 : ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 3 / Real.sqrt d'.h then (f x - f z) ^ 2 else 0) ≤
        ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (f x - f z) ^ 2 else 0) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd (h3.trans hrad) h4
      · positivity
      · exact le_rfl
    have h3 := hLP f
    rw [cc_lap_pair d (Host.resp_isMarkov hH hK hβ hroot) f] at h3
    have hE : Host.pairEnergy (Spatial.SpatialData.ofResp d') Finset.univ f =
        r * Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
      simp only [Host.pairEnergy, Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply]
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hDab : d'.D a b = d.D a b / r := cc_D K β H ν hr hy a b
      rw [hm a, hm b, hDab]
      field_simp
    have hE0 : 0 ≤ Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
      have h5 : 0 ≤ d.h ^ 2 * ∑ x, ∑ z,
          (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (f x - f z) ^ 2 else 0) :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => by
          split_ifs <;> positivity)
      exact nonneg_of_mul_nonneg_right (h5.trans h3) hCgp
    change _ ≤ Host.pairEnergy (Spatial.SpatialData.ofResp d') Finset.univ f
    rw [hE]
    set S := ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (f x - f z) ^ 2 else 0)
      with hS
    have hform0 : 0 ≤ G.form d'.mass f := by
      classical
      unfold Spatial.CellGrid.form
      exact add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hM.1 a).le (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity)
    have h6 : G.form d'.mass f ≤ 6800 * (r ^ 6 * (Cgp *
        Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f)) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      calc d'.h ^ 2 * _ ≤ d'.h ^ 2 * S := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = r ^ 6 * (d.h ^ 2 * S) := by rw [hh']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : r ^ 6 ≤ 2 * r := by
      have h8 := pow_le_pow_left₀ hr.le hr2 5
      nlinarith [show (11 / 10 : ℝ) ^ 5 ≤ 2 by norm_num, show r ^ 6 = r ^ 5 * r by ring]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hform0).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    refine h6.trans ?_
    have h9 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hCgp.le hE0)
    linarith
  · -- the upper bound
    refine hup l _ G _ hM (Real.one_le_sqrt.2 hKo1) hG hox hoy (fun I => (hcell G hG I).2) ?_ hball
      f
    rw [Host.resp_Jmom hK' hβ']
    have h1 := (hsp {60} ∅ (by simpa using hMo60) (by simp)).1 60 (by simp)
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left hJ60 (by positivity)
  · have h1 := hpass μ hμ x
    change (passiveN (centralPrim_unit K β H ν r).C μ x x).re ≤
      CP * (K / r * (centralPrim_unit K β H ν r).mass x)
    rw [hCC, hm]
    refine h1.trans (le_of_eq ?_)
    field_simp

end Prim

end Anderson2D.Regrade
