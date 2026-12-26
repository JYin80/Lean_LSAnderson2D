module

public import AndersonEdge.Discard.Column
public import AndersonEdge.Sources.RateA

/-!
# The rates of the pairings of two maps

(37.2) [eq:L23]: the Hilbert–Schmidt norm of the drift and of the noise of `Yᵗ∂^jGX`, its diagonal
for `Y = X` at order zero, and the two scalar functions of the pairing that are tested in §§37.2 and
37.3. The noise is the same in all columns; no independence is used.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

section Aux

open Anderson2D.Grid

variable {l : ℕ} [NeZero l]

/-- A state of `SrcNode` is a state for the frame estimates. -/
private theorem pairing_node_pt {gp : GuardPar} {sc : Schedule} {KV KJ : ℝ} {ν : ℕ}
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ} {G : Spatial.CellGrid l}
    (h : SrcNode gp sc KV KJ ν H0 E γ s Z G) :
    StatePt (respHam' H0 Z) E (stateData' H0 E γ (Z, s)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := commOps_root h.sym h.width.1 h.dom
  exact ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩

/-- For real columns the outputs `N_a`, `f_a` in the reverse orientation are those in the direct
one, at a state of `SrcNode`. -/
private theorem pairing_orient {gp : GuardPar} {sc : Schedule} {KV KJ : ℝ} {ν : ℕ}
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ} {G : Spatial.CellGrid l}
    (h : SrcNode gp sc KV KJ ν H0 E γ s Z G) (φ : Site l → ℝ) (j : ℕ) {ι : Type}
    (X : Matrix (Site l) ι ℝ) (i : ι) :
    outN (stateData' H0 E γ (Z, s)) φ j true (colC X i) =
        outN (stateData' H0 E γ (Z, s)) φ j false (colC X i) ∧
      outF (stateData' H0 E γ (Z, s)) φ j true (colC X i) =
        outF (stateData' H0 E γ (Z, s)) φ j false (colC X i) :=
  sum_orient (pairing_node_pt h) φ j X i

/-- `N_a ≥ 0` for every record and column. -/
private theorem pairing_outN_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outN d φ j rev ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `f_a ≥ 0` for every record and column. -/
private theorem pairing_outF_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outF d φ j rev ξ := by
  unfold outF
  exact Even.pow_nonneg (by decide) _

/-- The entry `(k, i)` of `A_j(Y, X)` is the pairing of the two columns. -/
private theorem pairing_entry {κ ι : Type} (d : RespData l) (φ : Site l → ℝ) (j : ℕ)
    (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ) (k : κ) (i : ι) :
    pairMat d φ j Y X k i = srcPair d φ j false (colC Y k) (colC X i) := by
  simp only [pairMat, Matrix.of_apply]

/-- The bracket rate is `β_s|∇_ZΦ|²` with the gradient `gradAt`. -/
private theorem pairing_bracket (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (Φ : RespData l → ℝ) (Z : Site l → ℝ) (s : ℝ) :
    bracketAt H0 E γ Φ Z s = remVar γ s * ∑ x, gradAt H0 E γ Φ Z s x ^ 2 := rfl

/-- A sum over both parts and all entries of a product of a column term and a row term
factorizes. -/
private theorem pairing_sum_prod {κ ι : Type} [Fintype κ] [Fintype ι] (a : κ → ℝ) (b : ι → ℝ)
    (c : ℝ) : ∑ _im : Bool, ∑ k, ∑ i, c * (a k * b i) = 2 * c * ((∑ k, a k) * ∑ i, b i) := by
  have h : ∑ k, ∑ i, c * (a k * b i) = c * ((∑ k, a k) * ∑ i, b i) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- The first and second derivative of the square distance along a line. -/
private theorem pairing_line {κ : Type} [Fintype κ] (y v a : κ → ℝ) :
    deriv (fun t : ℝ => ∑ k, ((y + t • v) k - a k) ^ 2) 0 = 2 * ∑ k, (y k - a k) * v k ∧
      deriv (deriv fun t : ℝ => ∑ k, ((y + t • v) k - a k) ^ 2) 0 = 2 * ∑ k, v k ^ 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∑ k, ((y + t • v) k - a k) ^ 2)
      (∑ k, 2 * ((y k + t * v k) - a k) * v k) t := by
    intro t
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h2 : HasDerivAt (fun t : ℝ => (y + t • v) k - a k) (v k) t := by
      simpa using (((hasDerivAt_id t).mul_const (v k)).const_add (y k)).sub_const (a k)
    simpa using h2.fun_pow 2
  have h3 : deriv (fun t : ℝ => ∑ k, ((y + t • v) k - a k) ^ 2) =
      fun t => ∑ k, 2 * ((y k + t * v k) - a k) * v k := funext fun t => (h1 t).deriv
  have h4 : HasDerivAt (fun t : ℝ => ∑ k, 2 * ((y k + t * v k) - a k) * v k)
      (∑ k, 2 * v k ^ 2) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h5 := ((((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (y k)).sub_const
      (a k)).const_mul (2 : ℝ) |>.mul_const (v k)
    refine h5.congr_deriv ?_
    ring
  rw [h3]
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [h4.deriv, Finset.mul_sum]

/-- The square of the Hilbert–Schmidt norm of a difference is the sum of the squares over the two
parts of all entries. -/
private theorem pairing_hsSq_parts {κ ι : Type} [Fintype κ] [Fintype ι] (M A : Matrix κ ι ℂ) :
    hsSq (M - A) = ∑ q : Bool × κ × ι,
      (partC q.1 (M q.2.1 q.2.2) - partC q.1 (A q.2.1 q.2.2)) ^ 2 := by
  unfold hsSq partC
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im]
  ring

end Aux

/-- (37.2) [eq:L23]: `‖𝔇A_j + jA_j/2‖_HS ≤ C(N_{≤j}(Y)N_{≤j}(X)/u)^{1/2}` and
`σ(A_j) ≤ C(S_{≤j}(Y)S_{≤j}(X)/u)^{1/2}`, the sums over both parts of all entries. -/
theorem pair_rate (KV KJ : ℝ) (j ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (κ ι : Type) [Fintype κ] [Fintype ι]
      (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ),
      √(∑ im : Bool, ∑ k, ∑ i,
          (genAt H0 E γ (fun d' => partC im (pairMat d' φ j Y X k i)) Z s +
            (j : ℝ) / 2 * partC im (pairMat d φ j Y X k i)) ^ 2) ≤
          C * √γ * (√(∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
            √(∑ a ∈ Finset.range (j + 1), sumN d φ a X)) ∧
        √(∑ im : Bool, ∑ k, ∑ i,
          bracketAt H0 E γ (fun d' => partC im (pairMat d' φ j Y X k i)) Z s) ≤
          C * √γ * (√(∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
            √(∑ a ∈ Finset.range (j + 1), sumS d φ a X)) := by
  obtain ⟨C, hC, H⟩ := srcA_rate KV KJ j ν gp sc δ Amin hsc hq hk
  refine ⟨2 * C + 2, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ κ ι _ _ Y X
  have hγ := hN.width.1
  -- the sums of the outputs over the columns, in the two orders of summation
  have hNN : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ),
      ∑ i, ∑ a ∈ Finset.range (j + 1), outN d φ a false (colC W i) =
        ∑ a ∈ Finset.range (j + 1), sumN d φ a W := fun W => by
    unfold sumN
    exact Finset.sum_comm
  have hSS : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ),
      ∑ i, ∑ a ∈ Finset.range (j + 1), √(outF d φ a false (colC W i)) =
        ∑ a ∈ Finset.range (j + 1), sumS d φ a W := fun W => by
    unfold sumS
    exact Finset.sum_comm
  have hN0 : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ),
      0 ≤ ∑ a ∈ Finset.range (j + 1), sumN d φ a W := fun W =>
    Finset.sum_nonneg fun a _ => (sumSe_bounds d φ a le_rfl W).1
  have hS0 : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ),
      0 ≤ ∑ a ∈ Finset.range (j + 1), sumS d φ a W := fun W =>
    Finset.sum_nonneg fun a _ => (sumSe_bounds d φ a le_rfl W).2.1
  -- the rates of one entry, with both outputs in the direct orientation
  have key := fun (im : Bool) (k : κ) (i : ι) =>
    H l H0 E γ s Z G hN d hd φ hφ false im (colC Y k) (colC X i)
  have ho := fun (a : ℕ) (k : κ) => pairing_orient hN φ a Y k
  simp only [← hd] at ho
  simp only [Bool.not_false, (ho _ _).1, (ho _ _).2] at key
  simp only [pairing_entry]
  constructor
  · rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ ∑ _im : Bool, ∑ k, ∑ i, C ^ 2 * γ *
          ((∑ a ∈ Finset.range (j + 1), outN d φ a false (colC Y k)) *
            ∑ a ∈ Finset.range (j + 1), outN d φ a false (colC X i)) := by
          refine Finset.sum_le_sum fun im _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun i _ => ?_
          have h1 := (key im k i).1
          have h2 := sq_le_sq' (by linarith [abs_le.1 h1]) (abs_le.1 h1).2
          refine h2.trans (le_of_eq ?_)
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt
            (Finset.sum_nonneg fun a _ => pairing_outN_nonneg _ _ _ _ _), Real.sq_sqrt
            (Finset.sum_nonneg fun a _ => pairing_outN_nonneg _ _ _ _ _)]
          ring
      _ = 2 * (C ^ 2 * γ) * ((∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
            ∑ a ∈ Finset.range (j + 1), sumN d φ a X) := by
          rw [pairing_sum_prod, hNN, hNN]
      _ ≤ _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (hN0 Y),
            Real.sq_sqrt (hN0 X)]
          have h3 := mul_nonneg hγ.le (mul_nonneg (hN0 Y) (hN0 X))
          have h4 : 2 * C ^ 2 ≤ (2 * C + 2) ^ 2 := by nlinarith
          refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h4 h3).trans
            (le_of_eq (by ring)))
  · rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ ∑ _im : Bool, ∑ k, ∑ i, C * γ *
          ((∑ a ∈ Finset.range (j + 1), √(outF d φ a false (colC Y k))) *
            ∑ a ∈ Finset.range (j + 1), √(outF d φ a false (colC X i))) :=
          Finset.sum_le_sum fun im _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun i _ => (key im k i).2.trans (le_of_eq (by ring))
      _ = 2 * (C * γ) * ((∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
            ∑ a ∈ Finset.range (j + 1), sumS d φ a X) := by
          rw [pairing_sum_prod, hSS, hSS]
      _ ≤ _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (hS0 Y),
            Real.sq_sqrt (hS0 X)]
          have h3 := mul_nonneg hγ.le (mul_nonneg (hS0 Y) (hS0 X))
          have h4 : 2 * C ≤ (2 * C + 2) ^ 2 := by nlinarith
          refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h4 h3).trans
            (le_of_eq (by ring)))

/-- (37.2) [eq:L23], the diagonal for `Y = X` at order zero: the `i`-th entry has drift at most
`CN_{0i}/√u` and diffusion norm at most `Cb_{0i}/√u`. -/
theorem diag_rate (KV KJ : ℝ) (ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (i : ι) (im : Bool),
      |genAt H0 E γ (fun d' => partC im (gramMat d' X i i)) Z s| ≤
          C * √γ * outN d (fun _ => 0) 0 false (colC X i) ∧
        √(bracketAt H0 E γ (fun d' => partC im (gramMat d' X i i)) Z s) ≤
          C * √γ * √(outF d (fun _ => 0) 0 false (colC X i)) := by
  obtain ⟨C, hC, H⟩ := srcA_rate KV KJ 0 ν gp sc δ Amin hsc hq (by have := hsc.1; omega)
  refine ⟨C + 1, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd ι _ X i im
  have hγ := hN.width.1
  obtain ⟨g1, g2⟩ := H l H0 E γ s Z G hN d hd (fun _ => 0) (fun x y => by simp) false
    im (colC X i) (colC X i)
  have ho := pairing_orient hN (fun _ => 0) 0 X i
  rw [← hd] at ho
  have h0 := pairing_outN_nonneg d (fun _ => 0) 0 false (colC X i)
  simp only [zero_add, Finset.sum_range_one, Bool.not_false, ho.1, ho.2, Nat.cast_zero, zero_div,
    zero_mul, add_zero] at g1 g2
  rw [mul_assoc, Real.mul_self_sqrt h0] at g1
  rw [mul_assoc, Real.mul_self_sqrt (pairing_outF_nonneg _ _ _ _ _)] at g2
  simp only [gramMat, pairing_entry]
  constructor
  · refine g1.trans ?_
    gcongr
    linarith
  · rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hγ.le,
      Real.sq_sqrt (pairing_outF_nonneg _ _ _ _ _)]
    refine g2.trans ?_
    have := pairing_outF_nonneg d (fun _ => 0) 0 false (colC X i)
    gcongr
    nlinarith

/-- The square of the distance of `A_j(Y, X)` to a fixed matrix `A`, for `j = 0` or `A = 0`: it is
smooth, its drift is at most `−j‖A_j − A‖² + C‖A_j − A‖(NN/u)^{1/2} + CSS/u`, and its bracket at
most `C‖A_j − A‖²SS/u`, from (37.2) [eq:L23]. -/
private theorem pairing_dist_rate (KV KJ : ℝ) (j ν : ℕ) (gp : GuardPar) (sc : Schedule)
    (δ Amin : ℝ) (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (κ ι : Type) [Fintype κ] [Fintype ι]
      (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ) (A : Matrix κ ι ℂ), (j = 0 ∨ A = 0) →
      SmoothAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X - A)) Z s ∧
      genAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X - A)) Z s ≤
          -(j : ℝ) * hsSq (pairMat d φ j Y X - A) +
            C * √γ * (√(hsSq (pairMat d φ j Y X - A)) *
              √((∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
                ∑ a ∈ Finset.range (j + 1), sumN d φ a X)) +
            C * γ * ((∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
              ∑ a ∈ Finset.range (j + 1), sumS d φ a X) ∧
        bracketAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X - A)) Z s ≤
          C * γ * (hsSq (pairMat d φ j Y X - A) * ((∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
            ∑ a ∈ Finset.range (j + 1), sumS d φ a X)) := by
  obtain ⟨C, hC, H⟩ := pair_rate KV KJ j ν gp sc δ Amin hsc hq hk
  refine ⟨2 * C + 4 * C ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ κ ι _ _ Y X A hA
  have hγ := hN.width.1
  obtain ⟨g1, g2⟩ := H l H0 E γ s Z G hN d hd φ hφ κ ι Y X
  have hβ : 0 ≤ Grid.remVar γ s := (mul_pos hγ (Real.exp_pos _)).le
  -- the two parts of all entries as a finite family of functionals
  obtain ⟨F, hF⟩ : ∃ F : Bool × κ × ι → RespData l → ℝ,
      F = fun q d' => partC q.1 (pairMat d' φ j Y X q.2.1 q.2.2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Bool × κ × ι → ℝ, a = fun q => partC q.1 (A q.2.1 q.2.2) := ⟨_, rfl⟩
  have hFsm : ∀ q, SmoothAt H0 E γ (F q) Z s := fun q => by
    simp only [hF, pairing_entry]
    exact (out_smooth hN.sym hγ hN.dom φ j false q.1 (colC Y q.2.1) (colC X q.2.2) 1 1).2.2.1
  have hsum : (fun d' => hsSq (pairMat d' φ j Y X - A)) =
      fun d' => ∑ q, (F q d' - a q) ^ 2 := funext fun d' => by
    rw [pairing_hsSq_parts, hF, ha]
  have hsum0 : hsSq (pairMat d φ j Y X - A) = ∑ q, (F q d - a q) ^ 2 := congrFun hsum d
  -- the chain rule
  obtain ⟨c1, c2, c3⟩ := gen_chain (H0 := H0) (E := E) (γ := γ) (s := s) (Z := Z) F hFsm
    (fun y => ∑ q, (y q - a q) ^ 2) _ rfl (ContDiff.contDiffAt (by fun_prop))
  simp only [(pairing_line _ _ _).1, (pairing_line _ _ _).2, ← hd] at c2 c3
  rw [← hsum] at c1 c2 c3
  -- the two bounds of (37.2) for the family
  obtain ⟨NN, hNN⟩ : ∃ x, x = √(∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
      √(∑ a ∈ Finset.range (j + 1), sumN d φ a X) := ⟨_, rfl⟩
  obtain ⟨SS, hSS⟩ : ∃ x, x = √(∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
      √(∑ a ∈ Finset.range (j + 1), sumS d φ a X) := ⟨_, rfl⟩
  have hS0 : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ),
      0 ≤ ∑ a ∈ Finset.range (j + 1), sumS d φ a W := fun W =>
    Finset.sum_nonneg fun a _ => (sumSe_bounds d φ a le_rfl W).2.1
  have hN0 : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ),
      0 ≤ ∑ a ∈ Finset.range (j + 1), sumN d φ a W := fun W =>
    Finset.sum_nonneg fun a _ => (sumSe_bounds d φ a le_rfl W).1
  have hNN' : √((∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
      ∑ a ∈ Finset.range (j + 1), sumN d φ a X) = NN := by
    rw [hNN, Real.sqrt_mul (hN0 Y)]
  have hSS' : (∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
      (∑ a ∈ Finset.range (j + 1), sumS d φ a X) = SS ^ 2 := by
    rw [hSS, mul_pow, Real.sq_sqrt (hS0 Y), Real.sq_sqrt (hS0 X)]
  rw [hNN', hSS']
  rw [← hNN] at g1
  rw [← hSS] at g2
  have hNN0 : 0 ≤ NN := hNN ▸ by positivity
  have hSS0 : 0 ≤ SS := hSS ▸ by positivity
  have hrem : √(∑ q, (genAt H0 E γ (F q) Z s + (j : ℝ) / 2 * F q d) ^ 2) ≤ C * √γ * NN := by
    refine le_trans (le_of_eq ?_) g1
    simp only [hF, Fintype.sum_prod_type]
  have hbr : Grid.remVar γ s * ∑ x, ∑ q, gradAt H0 E γ (F q) Z s x ^ 2 ≤ (C * √γ * SS) ^ 2 := by
    have h1 : Grid.remVar γ s * ∑ x, ∑ q, gradAt H0 E γ (F q) Z s x ^ 2 =
        ∑ im : Bool, ∑ k, ∑ i,
          bracketAt H0 E γ (fun d' => partC im (pairMat d' φ j Y X k i)) Z s := by
      rw [Finset.sum_comm, Finset.mul_sum]
      simp only [hF, Fintype.sum_prod_type, pairing_bracket]
    rw [h1]
    exact (Real.sqrt_le_left (by positivity)).1 g2
  obtain ⟨D, hD⟩ : ∃ D, D = hsSq (pairMat d φ j Y X - A) := ⟨_, rfl⟩
  have hD' : D = ∑ q, (F q d - a q) ^ 2 := hD.trans hsum0
  have hD0 : 0 ≤ D := hD' ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hD]
  refine ⟨c1, ?_, ?_⟩
  · rw [c3]
    have h3 : ∑ q, (F q d - a q) * genAt H0 E γ (F q) Z s =
        -((j : ℝ) / 2) * D +
          ∑ q, (F q d - a q) * (genAt H0 E γ (F q) Z s + (j : ℝ) / 2 * F q d) := by
      rw [hD', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases hA with hj | hA
      · rw [hj]
        simp
      · have h0 : a q = 0 := by
          simp [ha, hA, partC]
        rw [h0]
        ring
    have h4 : ∑ q, (F q d - a q) * (genAt H0 E γ (F q) Z s + (j : ℝ) / 2 * F q d) ≤
        √D * (C * √γ * NN) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      rw [← hD']
      gcongr
    simp only [← Finset.mul_sum]
    rw [h3]
    have h5 : 0 ≤ √γ * (√D * NN) := by positivity
    have h6 : (C * √γ * SS) ^ 2 = C ^ 2 * (γ * SS ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
      ring
    have h7 : 0 ≤ γ * SS ^ 2 := by positivity
    have h8 : 0 ≤ C ^ 2 * (√γ * (√D * NN)) := by positivity
    have h9 : 0 ≤ C * (γ * SS ^ 2) := by positivity
    have h10 : 0 ≤ C ^ 2 * (γ * SS ^ 2) := by positivity
    rw [h6] at hbr
    calc _ = -(j : ℝ) * D + 2 * (∑ q, (F q d - a q) *
            (genAt H0 E γ (F q) Z s + (j : ℝ) / 2 * F q d)) +
          Grid.remVar γ s * ∑ x, ∑ q, gradAt H0 E γ (F q) Z s x ^ 2 := by ring
      _ ≤ -(j : ℝ) * D + 2 * (√D * (C * √γ * NN)) + C ^ 2 * (γ * SS ^ 2) := by linarith
      _ ≤ _ := by linarith
  · have h1 : bracketAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X - A)) Z s =
        Grid.remVar γ s * ∑ x, (2 * ∑ q, (F q d - a q) * gradAt H0 E γ (F q) Z s x) ^ 2 := by
      rw [pairing_bracket]
      simp only [c2]
    rw [h1]
    have h2 : ∑ x, (2 * ∑ q, (F q d - a q) * gradAt H0 E γ (F q) Z s x) ^ 2 ≤
        4 * D * ∑ x, ∑ q, gradAt H0 E γ (F q) Z s x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_pow]
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun q => F q d - a q) (fun q => gradAt H0 E γ (F q) Z s x)
      rw [← hD'] at h3
      linarith
    calc _ ≤ Grid.remVar γ s * (4 * D * ∑ x, ∑ q, gradAt H0 E γ (F q) Z s x ^ 2) := by gcongr
      _ = 4 * D * (Grid.remVar γ s * ∑ x, ∑ q, gradAt H0 E γ (F q) Z s x ^ 2) := by ring
      _ ≤ 4 * D * (C * √γ * SS) ^ 2 := by gcongr
      _ = 4 * C ^ 2 * (γ * (D * SS ^ 2)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
          ring
      _ ≤ _ := by
          have : 0 ≤ C * (γ * (D * SS ^ 2)) := by positivity
          linarith

/-- The root of §37.2 [sub:discard-2] for the Hilbert–Schmidt norm: for a fixed matrix `A` and
`τ > 0` the drift of `(‖XᵗGX − A‖² + τ²)^{1/2}` is at most `CN₀/√u + CS₀²/(uτ)`, and its diffusion
norm at most `CS₀/√u`. -/
theorem hsRoot_rate (KV KJ : ℝ) (ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (A : Matrix ι ι ℂ) (τ : ℝ), 0 < τ →
      genAt H0 E γ (hsRoot τ X A) Z s ≤ C * √γ * sumN d (fun _ => 0) 0 X +
          C * γ * sumS d (fun _ => 0) 0 X ^ 2 / τ ∧
        √(bracketAt H0 E γ (hsRoot τ X A) Z s) ≤ C * √γ * sumS d (fun _ => 0) 0 X := by
  obtain ⟨C, hC, H⟩ := pairing_dist_rate KV KJ 0 ν gp sc δ Amin hsc hq (by have := hsc.1; omega)
  refine ⟨C + 1, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd ι _ X A τ hτ
  have hγ := hN.width.1
  obtain ⟨h1, h2, h3⟩ := H l H0 E γ s Z G hN d hd (fun _ => 0) (fun x y => by simp) ι ι
    X X A (Or.inl rfl)
  have hpos : ∀ d' : RespData l, 0 ≤ hsSq (pairMat d' (fun _ => 0) 0 X X - A) := fun d' =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨-, r2, r3⟩ := gen_root hγ h1 hpos hτ
  have hroot : hsRoot τ X A =
      fun d' => √(hsSq (pairMat d' (fun _ => 0) 0 X X - A) + τ ^ 2) :=
    funext fun d' => by simp only [hsRoot, gramMat]
  rw [hroot]
  simp only [← hd] at r2 r3
  obtain ⟨N, hNe⟩ : ∃ N, N = sumN d (fun _ => 0) 0 X := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sumS d (fun _ => 0) 0 X := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hNe ▸ (sumSe_bounds d (fun _ => 0) 0 le_rfl X).1
  have hT0 : 0 ≤ T := hT ▸ (sumSe_bounds d (fun _ => 0) 0 le_rfl X).2.1
  simp only [zero_add, Finset.sum_range_one, ← hNe, ← hT, Nat.cast_zero, neg_zero,
    zero_mul] at h2 h3
  rw [Real.sqrt_mul_self hN0] at h2
  obtain ⟨D, hD⟩ : ∃ D, D = hsSq (pairMat d (fun _ => 0) 0 X X - A) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ hpos d
  rw [← hD] at h2 h3 r2 r3
  obtain ⟨b, hb⟩ : ∃ b, b = √(D + τ ^ 2) := ⟨_, rfl⟩
  have hb2 : b ^ 2 = D + τ ^ 2 := by rw [hb, Real.sq_sqrt (by positivity)]
  have hbτ : τ ≤ b := hb ▸ Real.le_sqrt_of_sq_le (by linarith)
  have hbD : √D ≤ b := hb ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ])
  have hb0 : 0 < b := hτ.trans_le hbτ
  rw [← hNe, ← hT]
  constructor
  · refine r2.trans ?_
    rw [← hb, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    have k1 : C * √γ * (√D * N) ≤ (C + 1) * √γ * N * (2 * b) := by
      have h : C * √D ≤ (C + 1) * (2 * b) :=
        mul_le_mul (by linarith) (by linarith) (Real.sqrt_nonneg _) (by linarith)
      calc C * √γ * (√D * N) = C * √D * (√γ * N) := by ring
        _ ≤ (C + 1) * (2 * b) * (√γ * N) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = (C + 1) * √γ * N * (2 * b) := by ring
    have k2 : C * γ * (T * T) ≤ (C + 1) * γ * T ^ 2 / τ * (2 * b) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      have h : C * τ ≤ (C + 1) * (2 * b) :=
        mul_le_mul (by linarith) (by linarith) hτ.le (by linarith)
      calc C * γ * (T * T) * τ = C * τ * (γ * T ^ 2) := by ring
        _ ≤ (C + 1) * (2 * b) * (γ * T ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = (C + 1) * γ * T ^ 2 * (2 * b) := by ring
    rw [add_mul]
    linarith
  · rw [r3, Real.sqrt_le_left (by positivity), ← hb2, div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    have k1 : D ≤ b ^ 2 := by nlinarith [sq_nonneg τ]
    have k2 : C ≤ 4 * (C + 1) ^ 2 := by nlinarith
    calc C * γ * (D * (T * T)) ≤ 4 * (C + 1) ^ 2 * γ * (b ^ 2 * (T * T)) := by gcongr
      _ = ((C + 1) * √γ * T) ^ 2 * (4 * b ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
          ring

/-- The squared Hilbert–Schmidt norm tested in §37.3 [sub:discard-3]: the drift of `‖A_j‖²` is at
most `−j‖A_j‖² + C‖A_j‖(N_{≤j}(Y)N_{≤j}(X)/u)^{1/2} + CS_{≤j}(Y)S_{≤j}(X)/u`, and its bracket at
most `C‖A_j‖²S_{≤j}(Y)S_{≤j}(X)/u`. -/
theorem hsSq_rate (KV KJ : ℝ) (j ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (κ ι : Type) [Fintype κ] [Fintype ι]
      (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ),
      genAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X)) Z s ≤
          -(j : ℝ) * hsSq (pairMat d φ j Y X) +
            C * √γ * (√(hsSq (pairMat d φ j Y X)) *
              √((∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
                ∑ a ∈ Finset.range (j + 1), sumN d φ a X)) +
            C * γ * ((∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
              ∑ a ∈ Finset.range (j + 1), sumS d φ a X) ∧
        bracketAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X)) Z s ≤
          C * γ * (hsSq (pairMat d φ j Y X) * ((∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
            ∑ a ∈ Finset.range (j + 1), sumS d φ a X)) := by
  obtain ⟨C, hC, H⟩ := pairing_dist_rate KV KJ j ν gp sc δ Amin hsc hq hk
  refine ⟨C, hC, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ κ ι _ _ Y X
  have h := (H l H0 E γ s Z G hN d hd φ hφ κ ι Y X 0 (Or.inr rfl)).2
  simpa only [sub_zero] using h

end AndersonEdge
