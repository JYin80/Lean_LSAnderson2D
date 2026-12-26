module

public import AndersonEdge.Assembly.Path
public import AndersonEdge.Centers.Native

/-!
# The native pencil on the path

§41.2 [inw:35.2]: the real native pencil `E − H` of the potential at a late node, the rows of the
restored matrix `G⁻¹ + Δ_S` near the tested component, which are the native ones plus the complex
diagonal `β[ν]`, and the native pencil in the coordinates of a square.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The real native pencil `E − H`, `E = 4 − d`, at the late node of the level `r`, for the native
potential from the physical time zero on. It contains no residual and no part of the field `ν`. -/
def natPen (Q : AsmPath l kt n Ωs) (H : HostPar) (r : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℝ :=
  Matrix.of fun x z => -((respHam' (Anderson2D.hopping l)
    (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) -
      ((4 - H.d : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) x z).re

/-- An entry of `natPen` is the entry of `E − H`: the matrix is real. -/
private lemma native_real (Q : AsmPath l kt n Ωs) (H : HostPar) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) (x z : Site l) :
    (natPen Q H r ω x z : ℂ) = (((4 - H.d : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      Anderson2D.hopping l - diagonal fun y =>
        ((nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω y : ℝ) : ℂ)) x z := by
  obtain ⟨q, hop⟩ : ∃ q : ℝ, Anderson2D.hopping l x z = (q : ℂ) := by
    refine ⟨(Anderson2D.hopping l x z).re, ?_⟩
    refine Complex.ext (Complex.ofReal_re _).symm ?_
    rw [Complex.ofReal_im]
    simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_im]
    split_ifs <;> simp
  unfold natPen respHam'
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x = z
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one, Complex.sub_re,
      Complex.add_re, Complex.ofReal_re]
    rw [hop, Complex.ofReal_re]
    push_cast
    ring
  · simp only [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, mul_zero, sub_zero, add_zero,
      zero_sub]
    rw [hop, Complex.ofReal_re]
    push_cast
    ring

open Classical in
/-- The number `N` of the squares at the time `t`, which have `32N + 1` sites on a side: that of the
chart in the fine case, and `0`, so one site, in the literal case `log(1/h) ≤ H₀`. -/
def sqNum (B u h t : ℝ) : ℕ := if h < Real.exp (-sizeCut u) then locN B u h t else 0

open Classical in
/-- The reach of a square with its collar of two sites about the center; `0` in the literal case. A
label is omitted if its square with the collar contains the site of the forcing. -/
def sqRad (B u h t : ℝ) : ℕ := if h < Real.exp (-sizeCut u) then 16 * locN B u h t + 2 else 0

/-- The outer neighbour of the square of side `n` about `c` at the boundary index `e`. -/
def sqOut (c : Site l) (n : ℕ) (e : Bd n) : Site l :=
  let i : ℤ := (e.2.val : ℤ) - (n / 2 : ℕ)
  if e.1 = 0 then (c.1 + ((-1 - (n / 2 : ℕ) : ℤ) : ZMod l), c.2 + (i : ZMod l))
  else if e.1 = 1 then (c.1 + (((n : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l), c.2 + (i : ZMod l))
  else if e.1 = 2 then (c.1 + (i : ZMod l), c.2 + ((-1 - (n / 2 : ℕ) : ℤ) : ZMod l))
  else (c.1 + (i : ZMod l), c.2 + (((n : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l))

/-! ### The steps out of a square -/

/-- The site at the integer position `(i, j)` in the coordinates of the square of side `m` about
`c`; the position need not lie in the square. -/
def native_site (c : Site l) (m : ℕ) (i j : ℤ) : Site l :=
  (c.1 + ((i - (m / 2 : ℕ) : ℤ) : ZMod l), c.2 + ((j - (m / 2 : ℕ) : ℤ) : ZMod l))

omit [NeZero l] in
/-- On a torus longer than the square, a position in the square or next to it gives the same residue
as a position in the square only if the two are equal. -/
private lemma native_axis {m : ℕ} (hm : m + 1 ≤ l) (a : ZMod l) (i : Fin m) {p : ℤ} (h₀ : -1 ≤ p)
    (h₁ : p ≤ m) : a + (((i.val : ℤ) - (m / 2 : ℕ) : ℤ) : ZMod l) =
      a + ((p - (m / 2 : ℕ) : ℤ) : ZMod l) ↔ (i.val : ℤ) = p := by
  constructor
  · intro h
    have hi := i.isLt
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ l).1 (add_left_cancel h)
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  · rintro rfl
    rfl

omit [NeZero l] in
/-- The sum over the sites of the square of the values at one position in the square or next to it
is the value there, or zero if the position lies outside. -/
private lemma native_in {m : ℕ} (hm : m + 1 ≤ l) (c : Site l) (w : Site l → ℂ) {i j : ℤ}
    (hi : -1 ≤ i ∧ i ≤ m) (hj : -1 ≤ j ∧ j ≤ m) :
    ∑ y : Sq m, (if sqPt c m y = native_site c m i j then (1 : ℂ) else 0) * w (sqPt c m y) =
      if (0 ≤ i ∧ i < m) ∧ 0 ≤ j ∧ j < m then w (native_site c m i j) else 0 := by
  have key : ∀ y : Sq m, sqPt c m y = native_site c m i j ↔ (y.1.val : ℤ) = i ∧ (y.2.val : ℤ) = j :=
    fun y => by
      unfold sqPt native_site
      rw [Prod.ext_iff]
      exact and_congr (native_axis hm c.1 y.1 hi.1 hi.2) (native_axis hm c.2 y.2 hj.1 hj.2)
  split_ifs with h
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hy := (key (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)).2
      ⟨Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3⟩
    rw [Finset.sum_eq_single (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)]
    · rw [ite_eq_left hy, one_mul, hy]
    · intro y _ hne
      rw [ite_eq_right, zero_mul]
      intro h'
      obtain ⟨h5, h6⟩ := (key y).1 h'
      exact hne (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right, zero_mul]
    intro h'
    obtain ⟨h5, h6⟩ := (key y).1 h'
    have h7 := y.1.isLt
    have h8 := y.2.isLt
    exact h (by omega)

omit [NeZero l] in
/-- The boundary matrix collects the values at the outer neighbours of a site of the square, one for
each side that the site lies on. -/
private lemma native_out {m : ℕ} (c : Site l) (w : Site l → ℂ) (v : Sq m) :
    ((bdry ℝ m).map Complex.ofReal *ᵥ (w ∘ sqOut c m)) v =
      (if v.1.val = 0 then w (native_site c m (-1) v.2.val) else 0) +
      (if v.1.val + 1 = m then w (native_site c m m v.2.val) else 0) +
      (if v.2.val = 0 then w (native_site c m v.1.val (-1)) else 0) +
      (if v.2.val + 1 = m then w (native_site c m v.1.val m) else 0) := by
  have one : ∀ (p : Prop) [Decidable p] (a : Fin m) (F : Fin m → ℂ),
      ∑ i, ((if p ∧ a = i then (1 : ℝ) else 0 : ℝ) : ℂ) * F i = if p then F a else 0 := by
    intro p _ a F
    by_cases hp : p <;> simp [hp, apply_ite Complex.ofReal]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.map_apply,
    bdry, Matrix.of_apply, Function.comp_apply]
  congr 1
  · congr 1
    · congr 1
      · simpa [sqOut, native_site] using one (v.1.val = 0) v.2 fun i => w (sqOut c m (0, i))
      · simpa [sqOut, native_site] using one (v.1.val + 1 = m) v.2 fun i => w (sqOut c m (1, i))
    · simpa [sqOut, native_site] using one (v.2.val = 0) v.1 fun i => w (sqOut c m (2, i))
  · simpa [sqOut, native_site] using one (v.2.val + 1 = m) v.1 fun i => w (sqOut c m (3, i))

/-- **The native equation in a square**, §41.2 [inw:35.2]: in the coordinates of a square of side
`n < l` the native pencil is `Aw − B_∂g` with the Dirichlet pencil `A` of Proposition 23 [pr:chart]
at the parameter `M`, the standardized field `√M Z`, and the values `g` of `w` at the outer
neighbours. -/
theorem square_apply (Q : AsmPath l kt n Ωs) (H : HostPar) (r : ℕ) (ω : GridSpace (Site l) n Ωs)
    {m : ℕ} (hm : m + 1 ≤ l) (c : Site l) {M : ℝ} (hM : 0 < M) (w : Site l → ℂ) (v : Sq m) :
    ((natPen Q H r ω).map Complex.ofReal *ᵥ w) (sqPt c m v) =
      ((chartPencil M H.d m fun y =>
          √M * nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω (sqPt c m y)).map Complex.ofReal *ᵥ
            (w ∘ sqPt c m)) v -
        ((bdry ℝ m).map Complex.ofReal *ᵥ (w ∘ sqOut c m)) v := by
  have hblock := chart_block hm c hM H.d (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω)
  have hchart : (chartPencil M H.d m fun y =>
      √M * nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω (sqPt c m y)).map Complex.ofReal =
      ((natPen Q H r ω).map Complex.ofReal).submatrix (sqPt c m) (sqPt c m) := by
    have e1 : (natPen Q H r ω).map Complex.ofReal = ((4 - H.d : ℝ) : ℂ) •
        (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - diagonal fun y =>
          ((nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω y : ℝ) : ℂ) := by
      ext x z
      exact native_real Q H r ω x z
    rw [e1, ← hblock]
    ext x z
    simp only [chartPencil, Chart.dirKin, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  -- the four steps
  set x := sqPt c m v with hx
  have h1 : x + (1, 0) = native_site c m (v.1.val + 1) v.2.val := by
    refine Prod.ext ?_ ?_ <;> simp only [hx, sqPt, native_site, Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> ring
  have h2 : x - (1, 0) = native_site c m (v.1.val - 1) v.2.val := by
    refine Prod.ext ?_ ?_ <;> simp only [hx, sqPt, native_site, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  have h3 : x + (0, 1) = native_site c m v.1.val (v.2.val + 1) := by
    refine Prod.ext ?_ ?_ <;> simp only [hx, sqPt, native_site, Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> ring
  have h4 : x - (0, 1) = native_site c m v.1.val (v.2.val - 1) := by
    refine Prod.ext ?_ ?_ <;> simp only [hx, sqPt, native_site, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  set b : ℂ := ((4 - H.d : ℝ) : ℂ) - ((nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω x : ℝ) : ℂ)
  have hrow : ∀ z, (natPen Q H r ω x z : ℂ) = (if z = x then b else 0) -
      ((if z = native_site c m (v.1.val + 1) v.2.val then 1 else 0) +
        (if z = native_site c m (v.1.val - 1) v.2.val then 1 else 0) +
        (if z = native_site c m v.1.val (v.2.val + 1) then 1 else 0) +
        (if z = native_site c m v.1.val (v.2.val - 1) then 1 else 0)) := by
    intro z
    rw [native_real, ← h1, ← h2, ← h3, ← h4]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Anderson2D.hopping, Matrix.of_apply, smul_eq_mul, eq_comm (a := x) (b := z)]
    by_cases h : z = x
    · simp only [h, ite_true, b]; ring
    · simp only [h, ite_false]; ring
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  have hinj := (sqPt_inj (Nat.le_of_succ_le hm) c).1
  have hleft : ((natPen Q H r ω).map Complex.ofReal *ᵥ w) x = b * w x -
      (w (native_site c m (v.1.val + 1) v.2.val) + w (native_site c m (v.1.val - 1) v.2.val) +
        w (native_site c m v.1.val (v.2.val + 1)) + w (native_site c m v.1.val (v.2.val - 1))) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hrow, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsq : ((natPen Q H r ω).map Complex.ofReal).submatrix (sqPt c m) (sqPt c m) *ᵥ
      (w ∘ sqPt c m) = fun v' => ∑ y : Sq m, (natPen Q H r ω (sqPt c m v') (sqPt c m y) : ℂ) *
        w (sqPt c m y) := rfl
  have hdiag : ∑ y : Sq m, (if sqPt c m y = x then b else 0) * w (sqPt c m y) = b * w x := by
    simp only [hx, hinj.eq_iff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hchart, hsq, hleft, native_out]
  simp only [← hx, hrow, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hdiag, native_in hm c w (by omega) (by omega), native_in hm c w (by omega) (by omega),
    native_in hm c w (by omega) (by omega), native_in hm c w (by omega) (by omega)]
  -- each step stays in the square or leaves it through one side
  have s1 : w (native_site c m (v.1.val + 1) v.2.val) =
      (if (0 ≤ (v.1.val : ℤ) + 1 ∧ (v.1.val : ℤ) + 1 < m) ∧ 0 ≤ (v.2.val : ℤ) ∧ (v.2.val : ℤ) < m
        then w (native_site c m (v.1.val + 1) v.2.val) else 0) +
      if v.1.val + 1 = m then w (native_site c m m v.2.val) else 0 := by
    by_cases h : v.1.val + 1 = m
    · have e : (v.1.val : ℤ) + 1 = m := by omega
      rw [ite_eq_left h, ite_eq_right (by omega), zero_add, e]
    · rw [ite_eq_right h, ite_eq_left (by omega), add_zero]
  have s2 : w (native_site c m (v.1.val - 1) v.2.val) =
      (if (0 ≤ (v.1.val : ℤ) - 1 ∧ (v.1.val : ℤ) - 1 < m) ∧ 0 ≤ (v.2.val : ℤ) ∧ (v.2.val : ℤ) < m
        then w (native_site c m (v.1.val - 1) v.2.val) else 0) +
      if v.1.val = 0 then w (native_site c m (-1) v.2.val) else 0 := by
    by_cases h : v.1.val = 0
    · have e : (v.1.val : ℤ) - 1 = -1 := by omega
      rw [ite_eq_left h, ite_eq_right (by omega), zero_add, e]
    · rw [ite_eq_right h, ite_eq_left (by omega), add_zero]
  have s3 : w (native_site c m v.1.val (v.2.val + 1)) =
      (if (0 ≤ (v.1.val : ℤ) ∧ (v.1.val : ℤ) < m) ∧ 0 ≤ (v.2.val : ℤ) + 1 ∧ (v.2.val : ℤ) + 1 < m
        then w (native_site c m v.1.val (v.2.val + 1)) else 0) +
      if v.2.val + 1 = m then w (native_site c m v.1.val m) else 0 := by
    by_cases h : v.2.val + 1 = m
    · have e : (v.2.val : ℤ) + 1 = m := by omega
      rw [ite_eq_left h, ite_eq_right (by omega), zero_add, e]
    · rw [ite_eq_right h, ite_eq_left (by omega), add_zero]
  have s4 : w (native_site c m v.1.val (v.2.val - 1)) =
      (if (0 ≤ (v.1.val : ℤ) ∧ (v.1.val : ℤ) < m) ∧ 0 ≤ (v.2.val : ℤ) - 1 ∧ (v.2.val : ℤ) - 1 < m
        then w (native_site c m v.1.val (v.2.val - 1)) else 0) +
      if v.2.val = 0 then w (native_site c m v.1.val (-1)) else 0 := by
    by_cases h : v.2.val = 0
    · have e : (v.2.val : ℤ) - 1 = -1 := by omega
      rw [ite_eq_left h, ite_eq_right (by omega), zero_add, e]
    · rw [ite_eq_right h, ite_eq_left (by omega), add_zero]
  linear_combination -s1 - s2 - s3 - s4

/-- **The size of the squares**, §41.2 [inw:35.2]: with their collars they have scaled reach at most
one, so they lie within the scaled distance one of their labels, and the number of sites times the
width `β = (h²/u)e^{−t}` is at most `e^{−t}`, `n_c²β ≤ e^{−t}`. -/
theorem square_size {B : ℝ} (hB : 0 < B) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u h t : ℝ, u₀ ≤ u → 0 < h → h ≤ 1 →
    1 ≤ t → h * sqRad B u h t ≤ 1 ∧
      ((32 * sqNum B u h t + 1 : ℕ) : ℝ) ^ 2 * (h ^ 2 / u * Real.exp (-t)) ≤ Real.exp (-t) := by
  -- the scale factor tends to zero
  have hL : Filter.Tendsto listCost Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by unfold fineExp; norm_num)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (4 * fineExp)) (240 * B)
    (by positivity)).comp hL
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 256 by norm_num)))
  refine ⟨max u₁ 1, le_max_right _ _, fun u h t hu hh hh1 ht => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hsmall : √u * precU u ^ (-(24 * B)) ≤ 1 / 256 := by
    have h1 := hu₁ u ((le_max_left _ _).trans hu)
    have e1 : listCost u ^ (1 / (4 * fineExp)) = √u := by
      unfold listCost
      rw [← Real.rpow_mul hu0.le, Real.sqrt_eq_rpow]
      congr 1
      unfold fineExp
      norm_num
    have e2 : precU u ^ (-(24 * B)) = Real.exp (-(240 * B) * listCost u) := by
      unfold precU
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [Function.comp_apply, e1, ← e2] at h1
    exact h1.le
  have hU : 0 ≤ precU u ^ (-(24 * B)) := Real.rpow_nonneg (Real.exp_pos _).le _
  have het := Real.exp_pos (-t)
  -- the number of sites
  have hnum : h * ((32 * sqNum B u h t + 1 : ℕ) : ℝ) ≤ 1 ∧ h * sqRad B u h t ≤ 1 := by
    unfold sqNum sqRad
    by_cases hf : h < Real.exp (-sizeCut u)
    · rw [ite_eq_left hf, ite_eq_left hf]
      have h2 : h ≤ 3 / 8 := by
        have h3 : 1 ≤ sizeCut u := Real.one_le_rpow hu1 (by unfold fineExp; norm_num)
        have h4 : Real.exp (-sizeCut u) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        linarith [Real.exp_neg_one_lt_d9]
      have h5 : Real.exp (-t) ≤ 1 / 2 := by
        have h4 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        linarith [Real.exp_neg_one_lt_d9]
      have h6 : h * √(lateM u h t) ≤ 2 * √u := by
        rw [← Real.sqrt_sq hh.le, ← Real.sqrt_mul (sq_nonneg h), show (2 : ℝ) = √4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm,
          ← Real.sqrt_mul (by norm_num), Real.sqrt_sq hh.le]
        refine Real.sqrt_le_sqrt ?_
        unfold lateM
        have h7 : h ^ 2 * (u / (h ^ 2 * (1 - Real.exp (-t)))) = u / (1 - Real.exp (-t)) := by
          have : 1 - Real.exp (-t) ≠ 0 := by linarith
          field_simp
        rw [h7, div_le_iff₀ (by linarith)]
        nlinarith
      have h8 : h * (locN B u h t : ℝ) ≤ 1 / 128 := by
        have h9 : (locN B u h t : ℝ) ≤ √(lateM u h t) * precU u ^ (-(24 * B)) :=
          Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) hU)
        calc h * (locN B u h t : ℝ) ≤ h * (√(lateM u h t) * precU u ^ (-(24 * B))) :=
              mul_le_mul_of_nonneg_left h9 hh.le
          _ = h * √(lateM u h t) * precU u ^ (-(24 * B)) := by ring
          _ ≤ 2 * √u * precU u ^ (-(24 * B)) := mul_le_mul_of_nonneg_right h6 hU
          _ ≤ 1 / 128 := by linarith
      push_cast
      constructor <;> linarith
    · rw [ite_eq_right hf, ite_eq_right hf]
      simpa using hh1
  refine ⟨hnum.2, ?_⟩
  have h1 : (h * ((32 * sqNum B u h t + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg hh.le (Nat.cast_nonneg _)) hnum.1
  calc ((32 * sqNum B u h t + 1 : ℕ) : ℝ) ^ 2 * (h ^ 2 / u * Real.exp (-t)) =
        (h * ((32 * sqNum B u h t + 1 : ℕ) : ℝ)) ^ 2 / u * Real.exp (-t) := by ring
    _ ≤ 1 * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right ((div_le_one hu0).2 (h1.trans hu1)) het.le
    _ = Real.exp (-t) := one_mul _

end AndersonEdge
