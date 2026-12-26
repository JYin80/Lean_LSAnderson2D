module

public import AndersonEdge.Discard.Caps
public import AndersonEdge.Discard.OneSided
public import AndersonEdge.Discard.Pairing
public import AndersonEdge.Discard.Start
public import AndersonEdge.Leg.Entries
public import AndersonEdge.Sources.Stop

/-!
# The increments of the entries on one leg

The scalar tests of the entries in §38.1 [sub:growth-1]: the drift and the bracket of one entry, the
increment of one entry stopped at a bound of `y` at its two sites, and all pairs of sites with a
deterministic envelope of `y`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The state at a node and the unit columns -/

/-- The state at a point of the root domain is a state of the response identities. -/
private theorem entries_statePt {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ s : ℝ}
    {Z : Site l → ℝ} (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    StatePt (respHam' H0 Z) E (stateData' H0 E γ (Z, s)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := commOps_root hH hγ hp
  exact ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩

/-- The resolvent of a state is symmetric. -/
private theorem entries_symm {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (a b : Site l) : d.G a b = d.G b a := by
  have h1 : Hᵀ = H := by
    ext x z
    have a1 := congrFun (congrFun hd.1.1 x) z
    rw [conjTranspose_apply] at a1
    rw [transpose_apply, ← a1]
    exact (Complex.conj_eq_iff_im.2 (hd.1.2 z x)).symm
  have h2 : d.Gᵀ = d.G := by
    rw [hd.2.2.2.2, transpose_nonsing_inv]
    refine congrArg (fun M : Matrix (Site l) (Site l) ℂ => M⁻¹) ?_
    simp only [fieldPencil, transpose_sub, transpose_smul, transpose_one, diagonal_transpose, h1]
  have h3 := congrFun (congrFun h2 b) a
  rwa [transpose_apply] at h3

omit [NeZero l] in
/-- The column of a unit column matrix is the unit vector. -/
private theorem entries_col {X : Matrix (Site l) Unit ℝ} {x : Site l}
    (hX : ∀ a, X a () = if a = x then 1 else 0) : colC X () = Pi.single x 1 := by
  funext a
  simp only [colC, hX a, Pi.single_apply]
  split_ifs <;> simp

/-- The pairing of two unit columns at order zero is the entry. -/
private theorem entries_pair (d : RespData l) (φ : Site l → ℝ) {Y X : Matrix (Site l) Unit ℝ}
    {x z : Site l} (hY : ∀ a, Y a () = if a = x then 1 else 0)
    (hX : ∀ a, X a () = if a = z then 1 else 0) : pairMat d φ 0 Y X () () = d.G x z := by
  have h1 : star (Pi.single x (1 : ℂ) : Site l → ℂ) = Pi.single x 1 := by
    funext a
    simp only [Pi.star_apply, Pi.single_apply]
    split_ifs <;> simp
  have h2 : srcDer d φ 0 false = d.G := by simp [srcDer, derIter]
  simp only [pairMat, of_apply, srcPair, entries_col hY, entries_col hX, h1, h2,
    single_dotProduct, one_mul, mulVec_single_one, Matrix.col_apply]

/-- `N₀` of a unit column is `y` at its site. -/
private theorem entries_sumN {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (φ : Site l → ℝ) {X : Matrix (Site l) Unit ℝ} {x : Site l}
    (hX : ∀ a, X a () = if a = x then 1 else 0) : sumN d φ 0 X = d.y x := by
  have hG : d.G x x = d.ν x := by
    rw [hd.2.2.2.2]
    exact (hd.2.2.2.1.2.1 x).symm
  rw [(sumN_zero hd φ X).1]
  have h : (Xᵀ * d.G.map Complex.im * X).trace = (d.G x x).im := by
    simp [trace, Matrix.mul_apply, hX]
  rw [h, hG, RespData.y]

/-- `F₀` of a unit column is `β𝔪 ∑_a |G_ax|⁴`. -/
private theorem entries_outF {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (φ : Site l → ℝ) {X : Matrix (Site l) Unit ℝ} {x : Site l}
    (hX : ∀ a, X a () = if a = x then 1 else 0) :
    outF d φ 0 false (colC X ()) = d.β * d.m * ∑ a, ‖d.G a x‖ ^ 4 := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy : ∀ a, 0 < d.y a := hd.2.2.2.1.2.2
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have h2 : srcDer d φ 0 false = d.G := by simp [srcDer, derIter]
  have hv : ∀ a, srcOut d φ 0 false (colC X ()) a =
      ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.G a x := fun a => by
    rw [srcOut, h2, entries_col hX, mulVec_single_one, Matrix.col_apply, Rmat, diagonal_mul]
  have hterm : ∀ a, d.mass a ^ (1 - (4 : ℝ) / 2) *
      ‖srcOut d φ 0 false (colC X ()) a‖ ^ (4 : ℝ) = d.β * d.m * ‖d.G a x‖ ^ 4 := fun a => by
    have e1 : (1 - (4 : ℝ) / 2) = -1 := by norm_num
    have e2 : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ 4 := fun t => by
      exact_mod_cast Real.rpow_natCast t 4
    have e3 : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mul_pos hβ (hy a)).le]
    rw [e1, e2, Real.rpow_neg_one, hv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, e3]
    have hya := (hy a).ne'
    have hβ' := hβ.ne'
    have hm' := hm.ne'
    unfold RespData.mass RespData.h
    field_simp
  have hS : (0 : ℝ) ≤ ∑ a, d.β * d.m * ‖d.G a x‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg hβ.le hm.le) (by positivity)
  unfold outF wNorm
  rw [Finset.sum_congr rfl fun a _ => hterm a, one_div,
    show ((4 : ℝ)⁻¹) = (((4 : ℕ) : ℝ))⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hS (by norm_num), Finset.mul_sum]

/-- `F₀` of a unit column is at most `y_x² J₀`. -/
private theorem entries_outF_le {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (φ : Site l → ℝ) {X : Matrix (Site l) Unit ℝ} {x : Site l}
    (hX : ∀ a, X a () = if a = x then 1 else 0) {KJ : ℝ} (hJ : d.J 0 ≤ KJ) :
    outF d φ 0 false (colC X ()) ≤ KJ * d.y x ^ 2 := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy : ∀ a, 0 < d.y a := hd.2.2.2.1.2.2
  have hh : 0 < d.h := div_pos hβ hm
  have hterm : ∀ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 =
      d.β * d.m * ‖d.G b x‖ ^ 4 / d.y x ^ 2 := fun b => by
    have hC : ‖d.C x b‖ ^ 2 = d.β ^ 2 * d.y x * ‖d.G b x‖ ^ 2 * d.y b := by
      have e : ‖d.C x b‖ = d.β * Real.sqrt (d.y x) * ‖d.G x b‖ * Real.sqrt (d.y b) := by
        simp only [RespData.C, of_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [e, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy b).le,
        entries_symm hd x b]
    have hyx := (hy x).ne'
    have hyb := (hy b).ne'
    have hβ' := hβ.ne'
    have hm' := hm.ne'
    rw [mul_zero, pow_zero, mul_one, RespData.D, hC]
    unfold RespData.mass RespData.h
    field_simp
  have h1 : ∑ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 ≤ d.J 0 := by
    unfold RespData.J
    exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div, ← Finset.mul_sum] at h1
  rw [entries_outF hd φ hX]
  exact (div_le_iff₀ (pow_pos (hy x) 2)).1 (h1.trans hJ)

/-! ### A multiple of a functional of the state -/

/-- The laplacian of a multiple of a `C²` function. -/
private theorem entries_lap {f : (Site l → ℝ) → ℝ} {Z : Site l → ℝ} (hf : ContDiffAt ℝ 2 f Z)
    (a : ℝ) : laplacianAt (fun Z' => a * f Z') Z = a * laplacianAt f Z := by
  unfold laplacianAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (fun Z' => a * f Z') = a • f := by
    funext Z'
    rw [Pi.smul_apply, smul_eq_mul]
  rw [e, iteratedFDeriv_const_smul_apply hf, _root_.smul_apply, smul_eq_mul]

/-- The generator of a multiple of a functional. -/
private theorem entries_genAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Ψ : RespData l → ℝ)
    (a : ℝ) (Z : Site l → ℝ) (s : ℝ) (h : ContDiffAt ℝ 2 (fOf H0 E γ Ψ s) Z) :
    genAt H0 E γ (fun d => a * Ψ d) Z s = a * genAt H0 E γ Ψ Z s := by
  have e1 : (fun t => fOf H0 E γ (fun d => a * Ψ d) t Z) = fun t => a * fOf H0 E γ Ψ t Z := by
    funext t
    simp only [fOf]
  have e2 : fOf H0 E γ (fun d => a * Ψ d) s = fun Z' => a * fOf H0 E γ Ψ s Z' := by
    funext Z'
    simp only [fOf]
  unfold genAt
  rw [e1, e2, deriv_const_mul_field, entries_lap h]
  ring

/-- The bracket of a multiple of a functional. -/
private theorem entries_bracket (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (Ψ : RespData l → ℝ) (a : ℝ) (Z : Site l → ℝ) (s : ℝ) :
    bracketAt H0 E γ (fun d => a * Ψ d) Z s = a ^ 2 * bracketAt H0 E γ Ψ Z s := by
  have e : fOf H0 E γ (fun d => a * Ψ d) s = a • fOf H0 E γ Ψ s := by
    funext Z'
    simp only [fOf, Pi.smul_apply, smul_eq_mul]
  unfold bracketAt
  rw [e, fderiv_const_smul_field]
  simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- A joint cap is kept under a multiplication by a number of modulus at most one. -/
private theorem entries_cap {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r K a : ℝ}
    (h : JointCap F Z s r K) (ha : |a| ≤ 1) : JointCap (fun p => a * F p) Z s r K := by
  intro Z' s' hZ hs
  obtain ⟨h1, h2⟩ := h Z' s' hZ hs
  have e : (fun p => a * F p) = a • F := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul]
  refine ⟨contDiffAt_const.mul h1, fun i hi => ?_⟩
  have hi3 : ((i : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.1 hi).2
  rw [e, iteratedFDeriv_const_smul_apply (h1.of_le hi3), norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (h2 i hi)

/-- A part of an entry is `γ` times the part of the entry of `G' = G/γ`. -/
private theorem entries_part (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (im : Bool) (x z : Site l) :
    partC im ((stateData' H0 E γ p).G x z) =
      γ * partC im (gPr (stateData' H0 E γ p) x z) := by
  have h : gPr (stateData' H0 E γ p) x z = ((γ⁻¹ : ℝ) : ℂ) * (stateData' H0 E γ p).G x z := by
    simp [gPr, stateData', one_div]
  have hγ' := hγ.ne'
  rw [h]
  cases im <;>
  · simp only [partC, Bool.false_eq_true, ite_false, ite_true, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    rw [mul_inv_cancel_left₀ hγ']

/-! ### The rates of one entry -/

/-- The rates of one entry in §38.1 [sub:growth-1]: the drift is at most `C(y_xy_z)^{1/2}/√u`, and
the bracket at most `Cy_xy_z/u`, for the real and the imaginary part. -/
theorem entry_rate (KV KJ : ℝ) (ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : 3 ≤ sc.k) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ)
      (G : Spatial.CellGrid l), SrcNode gp sc KV KJ ν H0 E γ s Z G →
    ∀ d, d = stateData' H0 E γ (Z, s) → ∀ (x z : Site l) (im : Bool),
      |genAt H0 E γ (fun d' => partC im (d'.G x z)) Z s| ≤ C * √γ * √(d.y x * d.y z) ∧
        bracketAt H0 E γ (fun d' => partC im (d'.G x z)) Z s ≤ C * γ * (d.y x * d.y z) := by
  obtain ⟨C₀, hC₀, H⟩ := pair_rate KV KJ 0 ν gp sc δ Amin hsc hq (by omega)
  have hmax : 0 ≤ C₀ ^ 2 * max KJ 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  refine ⟨1 + C₀ + C₀ ^ 2 * max KJ 0, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd x z im
  have hγ : 0 < γ := hN.width.1
  have hpt : StatePt (respHam' H0 Z) E d := hd ▸ entries_statePt hN.sym hγ hN.dom
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Site l) Unit ℝ, ∀ a, Y a () = if a = x then 1 else 0 :=
    ⟨of fun a _ => if a = x then 1 else 0, fun _ => by rw [of_apply]⟩
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Site l) Unit ℝ, ∀ a, X a () = if a = z then 1 else 0 :=
    ⟨of fun a _ => if a = z then 1 else 0, fun _ => by rw [of_apply]⟩
  obtain ⟨h1, h2⟩ := H l H0 E γ s Z G hN d hd (fun _ => 0) (fun a b => by simp) Unit Unit Y X
  have ep : ∀ d' : RespData l, pairMat d' (fun _ => 0) 0 Y X () () = d'.G x z :=
    fun d' => entries_pair d' _ hY hX
  simp only [zero_add, Finset.sum_range_one, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, ep, Nat.cast_zero, zero_div, zero_mul, add_zero] at h1 h2
  rw [entries_sumN hpt _ hY, entries_sumN hpt _ hX] at h1
  have hyx : 0 < d.y x := hpt.2.2.2.1.2.2 x
  have hyz : 0 < d.y z := hpt.2.2.2.1.2.2 z
  have hC : C₀ ≤ 1 + C₀ + C₀ ^ 2 * max KJ 0 := by linarith
  constructor
  · have h3 := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun i => genAt H0 E γ (fun d' => partC i (d'.G x z)) Z s ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ im))
    refine (h3.trans h1).trans ?_
    rw [← Real.sqrt_mul hyx.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  · have hbr : ∀ i : Bool, 0 ≤ bracketAt H0 E γ (fun d' => partC i (d'.G x z)) Z s := fun i =>
      mul_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hJ : d.J 0 ≤ KJ := by
      rw [hd]
      exact hN.moments.1
    -- the values of `S₀` at the two columns
    have hS : ∀ (W : Matrix (Site l) Unit ℝ) (w : Site l),
        (∀ a, W a () = if a = w then 1 else 0) → 0 < d.y w →
          sumS d (fun _ => 0) 0 W ≤ Real.sqrt (max KJ 0) * d.y w := fun W w hW hyw => by
      have h4 := entries_outF_le hpt (fun _ => 0) hW hJ
      have h5 : outF d (fun _ => 0) 0 false (colC W ()) ≤ max KJ 0 * d.y w ^ 2 :=
        h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      unfold sumS
      rw [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
      refine (Real.sqrt_le_sqrt h5).trans_eq ?_
      rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq hyw.le]
    have hS0 : ∀ W : Matrix (Site l) Unit ℝ, 0 ≤ sumS d (fun _ => 0) 0 W := fun W =>
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have h6 := (Real.sqrt_le_left (mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).1 h2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (hS0 Y),
      Real.sq_sqrt (hS0 X)] at h6
    have h7 := Finset.single_le_sum
      (f := fun i => bracketAt H0 E γ (fun d' => partC i (d'.G x z)) Z s)
      (fun i _ => hbr i) (Finset.mem_univ im)
    have h8 : sumS d (fun _ => 0) 0 Y * sumS d (fun _ => 0) 0 X ≤
        max KJ 0 * (d.y x * d.y z) := by
      refine (mul_le_mul (hS Y x hY hyx) (hS X z hX hyz) (hS0 X)
        (mul_nonneg (Real.sqrt_nonneg _) hyx.le)).trans_eq ?_
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (le_max_right _ _)]
    have h9 : C₀ ^ 2 * max KJ 0 ≤ 1 + C₀ + C₀ ^ 2 * max KJ 0 := by linarith
    refine (h7.trans h6).trans ?_
    calc C₀ ^ 2 * γ * (sumS d (fun _ => 0) 0 Y * sumS d (fun _ => 0) 0 X)
        ≤ C₀ ^ 2 * γ * (max KJ 0 * (d.y x * d.y z)) :=
          mul_le_mul_of_nonneg_left h8 (mul_nonneg (sq_nonneg _) hγ.le)
      _ = (C₀ ^ 2 * max KJ 0) * γ * (d.y x * d.y z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hγ.le)
          (mul_nonneg hyx.le hyz.le)

/-! ### The increment of one entry -/

/-- The increment of one entry on a leg, §38.1 [sub:growth-1]: while `y ≤ M` at the two sites, the
increment through the elapsed time `v` is at most `CM√(1 + v)`, except with probability `e^{−Du}`
relative to the start event. The power `D` comes before `C`. -/
theorem entry_pair (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (S : LegStop) (low : Finset ℕ)
    (hS : S.Ok low) (D : ℝ) (hD : 0 < D) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ),
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ), L.Adm c ε N0 AF Dt → L.p = pVol l →
        SrcStop S KV KJ ν L τ → ∀ (x z : Site l) (M v : ℝ), 1 ≤ M → 0 ≤ v →
      gridMeasure P (L.A ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ L.el j ≤ v ∧
          (∀ i < j, (L.dat ω i).y x ≤ M ∧ (L.dat ω i).y z ≤ M) ∧
          C * M * √(1 + v) < ‖(L.dat ω j).G x z - (L.dat ω 0).G x z‖}) ≤
        ENNReal.ofReal (Real.exp (-(D * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨⟨hsc, hk⟩, hcp⟩ := leg_capped hS
  have hq' : 0 ≤ S.gp.q ∧ S.gp.q < 1 := ⟨hS.guard.1.le, hS.guard.2.1⟩
  obtain ⟨C₁, hC₁, hrate⟩ := entry_rate KV KJ ν S.gp S.sc S.δ S.Amp hsc hq'
    (by rw [hk]; have := hS.order.1; omega)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 (16 * √(C₁ * (D + 1))) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ le_max_left _ _
  have hK2 : 256 * (C₁ * (D + 1)) ≤ K ^ 2 := by
    have h1 : 16 * √(C₁ * (D + 1)) ≤ K := hK ▸ le_max_right _ _
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁.le (by linarith))] at h2
    norm_num at h2
    exact h2
  have hD4 : 0 < D + 4 := by linarith
  refine ⟨2 * (C₁ + K), 1 / (D + 4), by linarith, one_div_pos.2 hD4, fun c Dt => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cd, hst⟩ := derivCaps_state' S.gp.q hq' c.aH
  obtain ⟨AF0, H⟩ := cap_max cr a₀ a₂ Cd hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ hL _ hτ x z M v hM hv => ?_⟩
  have hγ : 0 < L.γ := hL.grid.1
  have hγ1 : L.γ ≤ 1 := hL.grid.2.1
  have hM0 : 0 < M := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  obtain ⟨hu1, hu2, hel⟩ := Leg.sizes (one_div_pos.2 hD4) L hL
  rw [one_div_one_div] at hu1
  have hγu : L.γ * L.uSize = 1 := by
    unfold Leg.uSize
    rw [mul_one_div_cancel hγ.ne']
  -- the stop at the first excess of `y`
  obtain ⟨bad, hbad⟩ : ∃ bad : ℕ → GridSpace (Site l) n Ωs → Prop, ∀ j ω, bad j ω ↔
      ¬ ((L.dat ω j).y x ≤ M ∧ (L.dat ω j).y z ≤ M) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : GridSpace (Site l) n Ωs → ℕ,
      ∀ ω, σ ω = min (τ ω) (firstBad bad L.nT ω) := ⟨_, fun _ => rfl⟩
  have hbm : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | bad j ω} := fun j => by
    have h := ((leg_measurable L hγ hL.base hL.meas_z).2 j).2.1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
    have hym : ∀ a : Site l, Measurable fun ω => (L.dat ω j).y a := fun a =>
      Complex.measurable_im.comp ((measurable_pi_apply a).comp h)
    have e : {ω | bad j ω} = ({ω | (L.dat ω j).y x ≤ M} ∩ {ω | (L.dat ω j).y z ≤ M})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hbad, Set.mem_compl_iff, Set.mem_inter_iff]
    rw [e]
    exact ((measurableSet_le (hym x) measurable_const).inter
      (measurableSet_le (hym z) measurable_const)).compl
  have hstop : L.IsStop σ := by
    refine ⟨fun j => ?_, fun ω => ?_⟩
    · have e : {ω | σ ω ≤ j} = {ω | τ ω ≤ j} ∪ {ω | firstBad bad L.nT ω ≤ j} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hσ, min_le_iff, Set.mem_union]
      rw [e]
      exact (hτ.stop.1 j).union
        (firstBad_measurable gridPast gridPast_mono bad L.nT L.k₀ hbm j)
    · have h1 := hτ.stop.2 ω
      have h2 := min_le_left (τ ω) (firstBad bad L.nT ω)
      rw [hσ]
      omega
  have hσT : ∀ ω, σ ω ≤ L.nT := fun ω => by
    rw [hσ]
    exact (min_le_left _ _).trans (hτ.le_nT ω)
  have hlt : ∀ ω j, j < σ ω → j < τ ω ∧ (L.dat ω j).y x ≤ M ∧ (L.dat ω j).y z ≤ M := by
    intro ω j hj
    rw [hσ, lt_min_iff] at hj
    refine ⟨hj.1, ?_⟩
    by_contra h
    have h1 : firstBad bad L.nT ω ≤ j :=
      (firstBad_le_iff bad L.nT ω j).2
        (Or.inr ⟨j, le_rfl, (hj.1.trans_le (hτ.le_nT ω)).le, (hbad j ω).2 h⟩)
    omega
  -- the nodes before `τ`
  have hdat : ∀ ω j, L.dat ω j = stateData' (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j) :=
    fun ω j => by simp only [Run.dat]
  have hnode : ∀ ω j, j < τ ω → SrcNode S.gp S.sc KV KJ ν (L.H0 ω) L.E L.γ (L.t j)
      (L.st ω j).2 (L.Gs j) := fun ω j hj => hτ.node hL hj
  have hr := fun ω j (hj : j < τ ω) (im : Bool) =>
    hrate l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) (hnode ω j hj) _ (hdat ω j) x z im
  have hy0 : ∀ ω j, j < τ ω → ∀ a, 0 < (L.dat ω j).y a := fun ω j hj a => by
    have h := entries_statePt (hnode ω j hj).sym hγ (hnode ω j hj).dom
    rw [hdat]
    exact h.2.2.2.1.2.2 a
  have hcapG : ∀ ω j, j < τ ω → ∀ im : Bool,
      JointCap (fun p => partC im (gPr (stateData' (L.H0 ω) L.E L.γ p) x z)) (L.st ω j).2
        (L.t j) (cr * ((l : ℝ) ^ 2) ^ (-a₀)) (Cd * ((l : ℝ) ^ 2) ^ a₂) := by
    intro ω j hj im
    have hcp' := hcp l n Ωs L ω j (hτ.alive ω j hj).2
    rw [hτ.gp_eq] at hcp'
    have ht1 : L.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
      have h1 : L.k₀ + j ≤ n := by
        have := hL.nodes
        have := hτ.le_nT ω
        omega
      exact (chain_time_mono L.g h1).trans hL.time
    have h := hst l (L.H0 ω) L.E L.γ ((l : ℝ) ^ 2) (L.t j) (L.st ω j).2 (hL.norm ω) hL.energy
      hγ hγ1 hV1 hL.grid.2.2.1 le_rfl (hnode ω j hj).time ht1 hcp' x z
    cases im
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2
  have hcd : ∀ ω j, j < τ ω → ∀ im : Bool, ContDiffAt ℝ 2
      (fOf (L.H0 ω) L.E L.γ (fun d => partC im (d.G x z)) (L.t j)) (L.st ω j).2 := by
    intro ω j hj im
    have hrad : 0 ≤ cr * ((l : ℝ) ^ 2) ^ (-a₀) :=
      mul_nonneg hcr.le (Real.rpow_nonneg (sq_nonneg _) _)
    have h1 := (hcapG ω j hj im (L.st ω j).2 (L.t j) (by rw [sub_self, norm_zero]; exact hrad)
      (by rw [sub_self, abs_zero]; exact hrad)).1
    have e : fOf (L.H0 ω) L.E L.γ (fun d => partC im (d.G x z)) (L.t j) = fun Z =>
        L.γ * partC im (gPr (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)) x z) := by
      funext Z
      exact entries_part (L.H0 ω) L.E hγ (Z, L.t j) im x z
    rw [e]
    exact contDiffAt_const.mul ((h1.of_le (by norm_num)).comp (L.st ω j).2
      (contDiffAt_id.prodMk contDiffAt_const))
  -- the caps of the four functionals `±Re G_xz/M`, `±Im G_xz/M`
  have hcap : ∀ (a : ℝ) (im : Bool), |a| = 1 → CapRun cr a₀ a₂ Cd (C₁ * L.γ) L 0 σ L.A
      (fun _ => ()) (fun _ d => a / M * partC im (d.G x z)) := by
    intro a im ha
    have haM : |a / M * L.γ| ≤ 1 := by
      rw [abs_mul, abs_div, ha, abs_of_pos hM0, abs_of_pos hγ]
      exact (mul_le_mul ((div_le_one hM0).2 hM) hγ1 hγ.le zero_le_one).trans_eq (one_mul 1)
    refine ⟨hstop, hσT, by simpa only [Nat.add_zero] using hL.meas_A, measurable_const, ?_, ?_, ?_⟩
    · have hG := (leg_measurable L hγ hL.base hL.meas_z).1.2.1
      have h1 := hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd :
        Measurable fun q : (Unit × {H : Matrix (Site l) (Site l) ℂ // RealSym H}) ×
          ((Site l → ℝ) × ℝ) => (q.1.2, q.2))
      have h2 := h1.eval_matrix (i := x) (j := z)
      refine measurable_const.mul ?_
      cases im
      · exact Complex.measurable_re.comp h2
      · exact Complex.measurable_im.comp h2
    · intro ω _ j _ hj
      have h := entries_cap (hcapG ω j (hlt ω j hj).1 im) haM
      have e : (fun p => a / M * partC im ((stateData' (L.H0 ω) L.E L.γ p).G x z)) =
          fun p => a / M * L.γ * partC im (gPr (stateData' (L.H0 ω) L.E L.γ p) x z) := by
        funext p
        rw [entries_part (L.H0 ω) L.E hγ p im x z, mul_assoc]
      rw [e]
      exact h
    · intro ω _ j _ hj
      obtain ⟨hjτ, hyx, hyz⟩ := hlt ω j hj
      rw [entries_bracket (L.H0 ω) L.E L.γ (fun d => partC im (d.G x z))]
      have h := (hr ω j hjτ im).2
      have hyy : (L.dat ω j).y x * (L.dat ω j).y z ≤ M * M :=
        mul_le_mul hyx hyz (hy0 ω j hjτ z).le hM0.le
      have ha2 : (a / M) ^ 2 = 1 / M ^ 2 := by
        rw [div_pow, ← sq_abs a, ha, one_pow]
      rw [ha2]
      refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hyy
        (mul_nonneg hC₁.le hγ.le))) (by positivity)).trans_eq ?_
      field_simp
  -- the drift before the stop
  have hgen : ∀ (a : ℝ) (im : Bool), |a| = 1 → ∀ ω j, j < σ ω →
      genAt (L.H0 ω) L.E L.γ (fun d => a / M * partC im (d.G x z)) (L.st ω j).2 (L.t j) ≤
        C₁ * √L.γ := by
    intro a im ha ω j hj
    obtain ⟨hjτ, hyx, hyz⟩ := hlt ω j hj
    rw [entries_genAt (L.H0 ω) L.E L.γ (fun d => partC im (d.G x z)) _ _ _ (hcd ω j hjτ im)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, ha, abs_of_pos hM0]
    have h := (hr ω j hjτ im).1
    have hs : √((L.dat ω j).y x * (L.dat ω j).y z) ≤ M := by
      rw [Real.sqrt_le_left hM0.le, sq]
      exact mul_le_mul hyx hyz (hy0 ω j hjτ z).le hM0.le
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hs
      (mul_nonneg hC₁.le (Real.sqrt_nonneg _)))) (one_div_pos.2 hM0).le).trans_eq ?_
    field_simp
  -- the last node through the elapsed time `v`
  obtain ⟨j₂, hj₂⟩ : ∃ j₂, j₂ = Nat.findGreatest (fun j => L.el j ≤ v) L.nT := ⟨_, rfl⟩
  have hel0 : L.el 0 = 0 := sub_self _
  have hj₂T : j₂ ≤ L.nT := hj₂ ▸ Nat.findGreatest_le _
  have hj₂v : L.el j₂ ≤ v := by
    rw [hj₂]
    exact Nat.findGreatest_spec (P := fun j => L.el j ≤ v) (Nat.zero_le _) (hel0.le.trans hv)
  have hw : 0 < 1 + L.el j₂ := by
    have := (hel j₂ j₂ le_rfl hj₂T).1
    linarith
  have hNg : (l : ℝ) ^ 2 ≤ L.Ng := hL.grid.2.2.2.2.1
  have hρ : L.Ng⁻¹ ≤ K * √(1 + L.el j₂) := by
    refine (inv_le_one_of_one_le₀ (hV1.trans hNg)).trans ?_
    refine (one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_sqrt.2 ?_))
    have := (hel j₂ j₂ le_rfl hj₂T).1
    linarith
  obtain ⟨Sb, hSb⟩ : ∃ Sb : ℝ → Bool → Set (GridSpace (Site l) n Ωs), ∀ a im, Sb a im =
      {ω | ∃ i j, 0 ≤ i ∧ i ≤ j ∧ j ≤ j₂ ∧ j ≤ σ ω ∧ (L.st ω j).1 = true ∧
        (∑ k ∈ Finset.Ico i j, (L.t (k + 1) - L.t k) * genAt (L.H0 ω) L.E L.γ
            (fun d => a / M * partC im (d.G x z)) (L.st ω k).2 (L.t k)) +
          K * √(1 + L.el j₂) <
        a / M * partC im ((L.dat ω j).G x z) - a / M * partC im ((L.dat ω i).G x z)} :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * Real.exp (-((K * √(1 + L.el j₂)) ^ 2 /
      (64 * (C₁ * L.γ) * (1 + L.el j₂)))) + 2 * Real.exp (-L.Ng) := ⟨_, rfl⟩
  have key : ∀ (a : ℝ) (im : Bool), |a| = 1 →
      gridMeasure P (L.A ∩ Sb a im) ≤ ENNReal.ofReal E * gridMeasure P L.A := by
    intro a im ha
    rw [hSb, hE]
    exact H c (1 / (D + 4)) Dt l n Ωs P L 0 j₂ σ L.A Unit (fun _ => ())
      (fun _ d => a / M * partC im (d.G x z)) (C₁ * L.γ) (1 + L.el j₂) (K * √(1 + L.el j₂)) hL
      (hcap a im ha) (Nat.zero_le _) hj₂T (mul_pos hC₁ hγ) hw
      (by unfold Leg.el; linarith) hρ
  -- the two exponents
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hEle : 4 * E ≤ Real.exp (-(D * L.uSize)) := by
    have h1 : (D + 1) * L.uSize ≤ (K * √(1 + L.el j₂)) ^ 2 /
        (64 * (C₁ * L.γ) * (1 + L.el j₂)) := by
      have e : (K * √(1 + L.el j₂)) ^ 2 / (64 * (C₁ * L.γ) * (1 + L.el j₂)) =
          K ^ 2 * L.uSize / (64 * C₁) := by
        have h2 := hγ.ne'
        have h3 := hC₁.ne'
        have h4 := hw.ne'
        rw [mul_pow, Real.sq_sqrt hw.le]
        unfold Leg.uSize
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have h5 : 64 * C₁ * (D + 1) ≤ K ^ 2 := by
        have := mul_nonneg hC₁.le (by linarith : (0 : ℝ) ≤ D + 1)
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hu.le
      linarith
    have h7 : (D + 1) * L.uSize ≤ L.Ng := by
      have h8 : (D + 1) * L.uSize ≤ L.uSize * L.uSize :=
        mul_le_mul_of_nonneg_right (by linarith) hu.le
      rw [← sq] at h8
      exact h8.trans (hu2.trans hNg)
    have h9 : 16 ≤ Real.exp L.uSize := by
      have h10 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h11 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have h12 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h10 4
      refine le_trans ?_ (Real.exp_le_exp.2 (show (4 : ℝ) ≤ L.uSize by linarith))
      rw [h11]
      linarith
    have h13 : E ≤ 4 * Real.exp (-((D + 1) * L.uSize)) := by
      have h14 := Real.exp_le_exp.2 (neg_le_neg h1)
      have h15 := Real.exp_le_exp.2 (neg_le_neg h7)
      rw [hE]
      linarith
    have h16 : Real.exp (-(D * L.uSize)) =
        Real.exp (-((D + 1) * L.uSize)) * Real.exp L.uSize := by
      rw [← Real.exp_add]
      ring_nf
    have h17 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-((D + 1) * L.uSize))).le
    rw [h16]
    linarith
  obtain ⟨sg, hsg⟩ : ∃ sg : Bool → ℝ, ∀ b, sg b = if b then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hsg1 : ∀ b, |sg b| = 1 := fun b => by
    rw [hsg]
    cases b <;> simp
  have htm : Monotone L.t := fun i j hij => chain_time_mono L.g (Nat.add_le_add_left hij _)
  have hsub : L.A ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ L.el j ≤ v ∧
        (∀ i < j, (L.dat ω i).y x ≤ M ∧ (L.dat ω i).y z ≤ M) ∧
        2 * (C₁ + K) * M * √(1 + v) < ‖(L.dat ω j).G x z - (L.dat ω 0).G x z‖} ⊆
      ⋃ q : Bool × Bool, L.A ∩ Sb (sg q.1) q.2 := by
    rintro ω ⟨hA, j, hj, hal, hjv, hy, hbig⟩
    have hjT : j ≤ L.nT := hj.trans (hτ.le_nT ω)
    have hjσ : j ≤ σ ω := by
      rw [hσ]
      refine le_min hj ?_
      by_contra h
      rcases (firstBad_le_iff bad L.nT ω (firstBad bad L.nT ω)).1 le_rfl with
        h1 | ⟨i, hi, -, hib⟩
      · omega
      · exact (hbad i ω).1 hib (hy i (lt_of_le_of_lt hi (not_le.1 h)))
    have hjj : j ≤ j₂ := hj₂ ▸ Nat.le_findGreatest hjT hjv
    have hpart : ∃ (b im : Bool), (C₁ + K) * M * √(1 + v) <
        sg b * partC im ((L.dat ω j).G x z - (L.dat ω 0).G x z) := by
      by_contra h
      have h1 : ∀ b im : Bool, sg b * partC im ((L.dat ω j).G x z - (L.dat ω 0).G x z) ≤
          (C₁ + K) * M * √(1 + v) := fun b im => not_lt.1 fun h' => h ⟨b, im, h'⟩
      have h2 := h1 true false
      have h3 := h1 false false
      have h4 := h1 true true
      have h5 := h1 false true
      simp only [hsg, partC, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
        at h2 h3 h4 h5
      have h6 : |((L.dat ω j).G x z - (L.dat ω 0).G x z).re| ≤ (C₁ + K) * M * √(1 + v) :=
        abs_le.2 ⟨by linarith, h2⟩
      have h7 : |((L.dat ω j).G x z - (L.dat ω 0).G x z).im| ≤ (C₁ + K) * M * √(1 + v) :=
        abs_le.2 ⟨by linarith, h4⟩
      have h8 := Complex.norm_le_abs_re_add_abs_im ((L.dat ω j).G x z - (L.dat ω 0).G x z)
      linarith
    obtain ⟨b, im, hb⟩ := hpart
    refine Set.mem_iUnion.2 ⟨(b, im), hA, ?_⟩
    rw [hSb]
    refine ⟨0, j, le_rfl, Nat.zero_le _, hjj, hjσ, hal, ?_⟩
    obtain ⟨hej0, -, hejp, -, -⟩ := hel j j le_rfl hjT
    have hsum : ∑ k ∈ Finset.Ico 0 j, (L.t (k + 1) - L.t k) * genAt (L.H0 ω) L.E L.γ
        (fun d => sg b / M * partC im (d.G x z)) (L.st ω k).2 (L.t k) ≤
        C₁ * √L.γ * L.el j := by
      have h1 := Finset.sum_le_sum (s := Finset.Ico 0 j)
        (g := fun k => (L.t (k + 1) - L.t k) * (C₁ * √L.γ)) fun k hk =>
        mul_le_mul_of_nonneg_left
          (hgen (sg b) im (hsg1 b) ω k ((Finset.mem_Ico.1 hk).2.trans_le hjσ))
          (sub_nonneg.2 (htm (Nat.le_succ k)))
      rw [← Finset.sum_mul, Finset.sum_Ico_sub L.t (Nat.zero_le j)] at h1
      refine h1.trans_eq ?_
      unfold Leg.el
      ring
    have hsm : √L.γ * L.el j ≤ √(L.el j) := by
      have h1 : L.γ * L.el j ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_left (hejp.trans hL.p_small) hγ.le
        rw [mul_left_comm, hγu, mul_one] at h2
        exact h2.trans ((div_le_one hD4).2 (by linarith))
      have h3 : √L.γ * √(L.el j) ≤ 1 := by
        rw [← Real.sqrt_mul hγ.le]
        exact Real.sqrt_le_one.2 h1
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (L.el j))
      rwa [mul_assoc, Real.mul_self_sqrt hej0, one_mul] at h4
    have hdiff : (C₁ + K) * √(1 + v) < sg b / M * partC im ((L.dat ω j).G x z) -
        sg b / M * partC im ((L.dat ω 0).G x z) := by
      have h1 : sg b / M * partC im ((L.dat ω j).G x z) -
          sg b / M * partC im ((L.dat ω 0).G x z) =
          sg b * partC im ((L.dat ω j).G x z - (L.dat ω 0).G x z) / M := by
        have h2 : partC im ((L.dat ω j).G x z - (L.dat ω 0).G x z) =
            partC im ((L.dat ω j).G x z) - partC im ((L.dat ω 0).G x z) := by
          cases im <;> simp [partC]
        rw [h2]
        ring
      rw [h1, lt_div_iff₀ hM0, mul_right_comm]
      exact hb
    have h1 : √(L.el j) ≤ √(1 + L.el j₂) := by
      have h2 := (hel j j₂ hjj hj₂T).2.1
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : (C₁ + K) * √(1 + L.el j₂) ≤ (C₁ + K) * √(1 + v) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (hsm.trans h1) hC₁.le
    refine lt_of_le_of_lt ?_ hdiff
    have h5 : C₁ * √L.γ * L.el j = C₁ * (√L.γ * L.el j) := mul_assoc _ _ _
    linarith
  -- the union over the four functionals
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun q _ => key (sg q.1) q.2 (hsg1 q.1)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hcard : (Finset.univ : Finset (Bool × Bool)).card = 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hEle)

/-! ### All pairs of sites -/

section Join

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The sizes of a leg are kept at a larger smallness. -/
private theorem entries_adm_mono {c : LegLow} {ε ε' N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') : L.Adm c ε' N0 AF D := by
  have hp : 0 ≤ L.p := by linarith [h.one_le_p]
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  exact { h with
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

end Join

/-- The increments of all entries on a leg, §38.1 [sub:growth-1]: for a deterministic nondecreasing
envelope `M` of `y` in the elapsed time, by the union over the integer prefixes and over at most
`e^{2(p−1)}` pairs of sites. -/
theorem entry_leg (KV KJ : ℝ) (ν : ℕ) (hν : 2 ≤ ν) (S : LegStop) (low : Finset ℕ)
    (hS : S.Ok low) (D : ℝ) (hD : 0 < D) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ),
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ), L.Adm c ε N0 AF Dt → L.p = pVol l →
        SrcStop S KV KJ ν L τ → ∀ M : ℝ → ℝ, Monotone M → (∀ v, 1 ≤ M v) →
      gridMeasure P (L.A ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ∃ x z,
          (∀ i < j, (L.dat ω i).y x ≤ M (L.el i) ∧ (L.dat ω i).y z ≤ M (L.el i)) ∧
          C * M (L.el j + 1) * √(2 + L.el j) < ‖(L.dat ω j).G x z - (L.dat ω 0).G x z‖}) ≤
        ENNReal.ofReal (Real.exp (-(D * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨C, ε, hC, hε, H⟩ := entry_pair KV KJ ν hν S low hS (D + 4) (by linarith)
  refine ⟨C, min ε 1, hC, lt_min hε one_pos, fun c Dt => ?_⟩
  obtain ⟨AF0, H⟩ := H c Dt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ hL hp hτ M hM hM1
  have hL' := entries_adm_mono hL (min_le_left ε 1)
  obtain ⟨-, -, hsz⟩ := L.sizes (lt_min hε one_pos) hL
  have hu : 1 ≤ L.uSize := by
    unfold Leg.uSize
    rw [le_div_iff₀ hL.grid.1, one_mul]
    exact hL.grid.2.1
  have hpu : L.p ≤ L.uSize := by
    have := hL.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right ε 1) (by linarith))
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈L.p⌉₊ := ⟨_, rfl⟩
  have hp1 := hL.one_le_p
  obtain ⟨bad, hbadd⟩ : ∃ bad : Fin (m + 1) × Site l × Site l →
      Set (GridSpace (Site l) n Ωs), ∀ q, bad q =
        L.A ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ L.el j ≤ ((q.1 : ℕ) : ℝ) ∧
          (∀ i < j, (L.dat ω i).y q.2.1 ≤ M ((q.1 : ℕ) : ℝ) ∧
            (L.dat ω i).y q.2.2 ≤ M ((q.1 : ℕ) : ℝ)) ∧
          C * M ((q.1 : ℕ) : ℝ) * √(1 + ((q.1 : ℕ) : ℝ)) <
            ‖(L.dat ω j).G q.2.1 q.2.2 - (L.dat ω 0).G q.2.1 q.2.2‖} := ⟨_, fun _ => rfl⟩
  have hb : ∀ q, gridMeasure P (bad q) ≤
      ENNReal.ofReal (Real.exp (-((D + 4) * L.uSize))) * gridMeasure P L.A := fun q => by
    rw [hbadd]
    exact H l n Ωs P L τ hL' hp hτ q.2.1 q.2.2 (M ((q.1 : ℕ) : ℝ)) ((q.1 : ℕ) : ℝ) (hM1 _)
      (Nat.cast_nonneg _)
  refine (measure_mono (t := ⋃ q, bad q) ?_).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun q _ => hb q).trans ?_))
  · rintro ω ⟨hω, j, hj, hal, x, z, hy, hbad⟩
    obtain ⟨e1, e2, e3, -, -⟩ := hsz j j le_rfl (hj.trans (hτ.le_nT ω))
    have hv : ⌈L.el j⌉₊ < m + 1 := Nat.lt_succ_of_le (hm ▸ Nat.ceil_mono e3)
    have hc1 := Nat.le_ceil (L.el j)
    have hc2 := (Nat.ceil_lt_add_one e1).le
    refine Set.mem_iUnion.2 ⟨(⟨⌈L.el j⌉₊, hv⟩, x, z), ?_⟩
    rw [hbadd]
    refine ⟨hω, j, hj, hal, hc1, fun i hi => ?_, ?_⟩
    · have hi1 := (hsz i j hi.le (hj.trans (hτ.le_nT ω))).2.1
      exact ⟨(hy i hi).1.trans (hM (hi1.trans hc1)), (hy i hi).2.trans (hM (hi1.trans hc1))⟩
    · refine lt_of_le_of_lt ?_ hbad
      have := hM1 (⌈L.el j⌉₊ : ℝ)
      have h1 : M (⌈L.el j⌉₊ : ℝ) ≤ M (L.el j + 1) := hM hc2
      have h2 : √(1 + (⌈L.el j⌉₊ : ℝ)) ≤ √(2 + L.el j) := Real.sqrt_le_sqrt (by linarith)
      have h3 : 0 ≤ M (L.el j + 1) := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) h2 (Real.sqrt_nonneg _)
        (mul_nonneg hC.le h3)
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((Finset.univ : Finset (Fin (m + 1) × Site l × Site l)).card : ℝ) =
        (m + 1) * ((l : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Site, ZMod.card]
      push_cast
      ring
    rw [hcard]
    have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
      have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
      positivity
    have hl2 : (l : ℝ) ^ 2 ≤ Real.exp L.uSize := by
      rw [← Real.log_le_iff_le_exp hl0]
      unfold pVol at hp
      linarith
    have hm1 : (m : ℝ) + 1 ≤ Real.exp (2 * L.uSize) := by
      have h1 : (m : ℝ) < L.p + 1 := hm ▸ Nat.ceil_lt_add_one (by linarith)
      have h2 := Real.add_one_le_exp (2 * L.uSize)
      linarith
    calc _ ≤ Real.exp (2 * L.uSize) * (Real.exp L.uSize * Real.exp L.uSize) *
          Real.exp (-((D + 4) * L.uSize)) := by gcongr
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf

end AndersonEdge
