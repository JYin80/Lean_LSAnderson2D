module

public import Anderson2D.Sampling.Insertion
public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Sampling.Exposed
public import Anderson2D.Sampling.EightSite
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Screening by a two-site current, (39.13) and (39.14)

The tiles about the candidates and their distance, the cut identity of §39.3.4, the bound
(39.13) on the current across a bond between adjacent tiles, and the screening bound (39.14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The tile index of a site: tiles `o + [-P/2, P/2 - 1]²` about the candidates. -/
def tileCoord (L P : ℕ) (c₀ z : Site L) : ℕ × ℕ :=
  (((z.1 - c₀.1).val + P / 2) / P % (L / P), ((z.2 - c₀.2).val + P / 2) / P % (L / P))

/-- The max distance on the tile torus. -/
def tileDist (L P : ℕ) (c₀ z z' : Site L) : ℕ :=
  let n := L / P
  let a := tileCoord L P c₀ z
  let b := tileCoord L P c₀ z'
  max (min ((a.1 + n - b.1) % n) ((b.1 + n - a.1) % n))
    (min ((a.2 + n - b.2) % n) ((b.2 + n - a.2) % n))

/-! ### The torus Hamiltonian and the resolvent -/

section Resolvent

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem screening_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem screening_ham_transpose (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, screening_hop_transpose, Matrix.diagonal_transpose]

/-- Row `x` of `(Ĥ - E - iD - iδ) u`. -/
private theorem screening_arg_row (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E δ : ℝ)
    (u : Site N → ℂ) (x : Site N) :
    (scatArg H a E δ *ᵥ u) x =
      (∑ y, (H x y : ℂ) * u y) - ((E : ℂ) + Complex.I * ((a x + δ : ℝ) : ℂ)) * u x := by
  simp only [scatArg, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.map_apply, smul_eq_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  ring

/-- A row of the equation without source, tested against `ū_x`:
`(a_x + δ) |u_x|² = Σ_y Ĥ_{xy} Im(ū_x u_y)`. -/
private theorem screening_row_im (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E δ : ℝ)
    (u : Site N → ℂ) (x : Site N) (h : (scatArg H a E δ *ᵥ u) x = 0) :
    (a x + δ) * ‖u x‖ ^ 2 = ∑ y, H x y * (star (u x) * u y).im := by
  rw [screening_arg_row] at h
  have h2 := congrArg (fun z => (star (u x) * z).im) h
  simp only [mul_zero, Complex.zero_im] at h2
  rw [mul_sub, Finset.mul_sum, Complex.sub_im, Complex.im_sum] at h2
  have e1 : ∀ y, (star (u x) * ((H x y : ℂ) * u y)).im = H x y * (star (u x) * u y).im := by
    intro y
    rw [mul_left_comm, Complex.im_ofReal_mul]
  have e2 : (star (u x) * (((E : ℂ) + Complex.I * ((a x + δ : ℝ) : ℂ)) * u x)).im =
      (a x + δ) * ‖u x‖ ^ 2 := by
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
    norm_cast
    ring
  simp only [e1, e2] at h2
  linarith

/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem screening_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (a : Site N → ℝ) (E ξ : ℝ) (u : Site N → ℂ) :
    (star u ⬝ᵥ (scatArg H a E ξ *ᵥ u)).im = -∑ k, (a k + ξ) * ‖u k‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hH j) i
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star u ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ u).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm u u)
  have hs : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star u ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, ht]
  simp only [Complex.sub_im, him', smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The total absorption of the response to the column `√a_j e_j` is at most one:
`Σ_x (a_x + δ) |v_x|² = Im(√a_j v_j) ≤ 1` (§39.3.4). -/
private theorem screening_absorb_le (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (j : Site N) :
    ∑ x, (a x + δ) *
      ‖(scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) x‖ ^ 2 ≤ 1 := by
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ) with hu
  have hU := scatArg_isUnit (screening_ham_transpose v) ha E hδ
  have hAu : scatArg (torusHam N v) a E δ *ᵥ u = Pi.single j (Real.sqrt (a j) : ℂ) := by
    rw [hu, scatResolvent_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
      Matrix.one_mulVec]
  have h := screening_im_quad (screening_ham_transpose v) a E δ u
  rw [hAu, dotProduct_single, Pi.star_apply] at h
  set T := ∑ k, (a k + δ) * ‖u k‖ ^ 2 with hT
  have hsj : 0 ≤ Real.sqrt (a j) := Real.sqrt_nonneg _
  have h1 : T = Real.sqrt (a j) * (u j).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, zero_add] at h
    linarith
  have h2 : (u j).im ≤ ‖u j‖ := Complex.im_le_norm _
  have h3 : a j * ‖u j‖ ^ 2 ≤ T := by
    have hle : (a j + δ) * ‖u j‖ ^ 2 ≤ T :=
      Finset.single_le_sum (f := fun k => (a k + δ) * ‖u k‖ ^ 2)
        (fun k _ => mul_nonneg (by linarith [ha k]) (sq_nonneg _)) (Finset.mem_univ j)
    nlinarith [sq_nonneg ‖u j‖]
  have hs2 : Real.sqrt (a j) ^ 2 = a j := Real.sq_sqrt (ha j)
  set s := Real.sqrt (a j) * ‖u j‖ with hs
  have hs0 : 0 ≤ s := mul_nonneg hsj (norm_nonneg _)
  have hTs : T ≤ s := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 hsj
  have hsT : s ^ 2 ≤ T := by rw [hs, mul_pow, hs2]; exact h3
  nlinarith

/-- Off the diagonal, `|(S_ξ)_{ij}|² = 4 a_i |v_i|²` with `v = G_ξ √a_j e_j`. -/
private theorem screening_S_entry (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (ha : ∀ x, 0 ≤ a x) (E ξ : ℝ) {i j : Site N} (hij : i ≠ j) :
    ‖scatMatrix H a E ξ i j‖ ^ 2 =
      4 * a i * ‖(scatResolvent H a E ξ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) i‖ ^ 2 := by
  have e1 : scatMatrix H a E ξ i j = 2 * Complex.I * ((Real.sqrt (a i) : ℂ) *
      (scatResolvent H a E ξ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) i) := by
    simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  rw [e1, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, Complex.norm_I,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha i)]
  ring

end Resolvent

/-! ### Distances on the torus -/

section TorusGeom

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem screening_neg_val {L : ℕ} [NeZero L] (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem screening_add_val {L : ℕ} [NeZero L] (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

private theorem screening_cyc_comm {L : ℕ} (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

private theorem screening_cyc_triangle {L : ℕ} [NeZero L] (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := screening_neg_val (x - y)
  have h2 := screening_neg_val (y - z)
  have h3 := screening_neg_val ((x - y) + (y - z))
  have h4 := screening_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

/-- Translation invariance of the cyclic distance. -/
private theorem screening_cyc_add {L : ℕ} (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem screening_cyc_int_le {L : ℕ} (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

/-- The cyclic distance of two integers is at most their distance. -/
private theorem screening_cyc_intCast_le {L : ℕ} (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := screening_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

private theorem screening_cyc_eq_zero {L : ℕ} {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

private theorem screening_dist_comm {L : ℕ} (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, screening_cyc_comm x.1, screening_cyc_comm x.2]

private theorem screening_dist_triangle {L : ℕ} [NeZero L] (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((screening_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((screening_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

private theorem screening_dist_eq_zero {L : ℕ} {x y : Site L} (h : torusDist x y = 0) : x = y := by
  simp only [torusDist, Nat.max_eq_zero_iff] at h
  exact Prod.ext (screening_cyc_eq_zero h.1) (screening_cyc_eq_zero h.2)

/-- The centred lift of a residue difference: an integer with residue `z - o` and absolute value
the cyclic distance. -/
private theorem screening_lift {L : ℕ} [NeZero L] (z o : ZMod L) :
    ∃ d : ℤ, (o + (d : ZMod L) = z) ∧ d.natAbs = cyclicDist z o := by
  by_cases h : (z - o).val ≤ (o - z).val
  · refine ⟨((z - o).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · simp only [Int.natAbs_natCast, cyclicDist]; omega
  · refine ⟨-((o - z).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · simp only [Int.natAbs_neg, Int.natAbs_natCast, cyclicDist]; omega

/-- Every site is the image of a displacement from `o` of plane norm `torusDist z o`. -/
private theorem screening_emb_rep {L : ℕ} [NeZero L] (o z : Site L) :
    ∃ p : Plane, cellEmb L o p = z ∧ planeDist p 0 = torusDist z o := by
  obtain ⟨d₁, h₁, e₁⟩ := screening_lift z.1 o.1
  obtain ⟨d₂, h₂, e₂⟩ := screening_lift z.2 o.2
  refine ⟨(d₁, d₂), ?_, ?_⟩
  · simp only [cellEmb]
    exact Prod.ext h₁ h₂
  · simp only [planeDist, torusDist, Prod.fst_zero, Prod.snd_zero, sub_zero, e₁, e₂]

/-- The embedding of the plane about `o` does not increase distances. -/
private theorem screening_emb_dist {L : ℕ} [NeZero L] (o : Site L) (p p' : Plane) :
    torusDist (cellEmb L o p) (cellEmb L o p') ≤ planeDist p p' := by
  simp only [torusDist, cellEmb, planeDist, Prod.fst_add, Prod.snd_add, screening_cyc_add]
  exact max_le_max (screening_cyc_intCast_le _ _) (screening_cyc_intCast_le _ _)

/-- `cellEmb` turns plane translations into torus translations. -/
private theorem screening_emb_add {L : ℕ} [NeZero L] (o : Site L) (p q : Plane) :
    cellEmb L o (p + q) = cellEmb L o p + ((q.1 : ZMod L), (q.2 : ZMod L)) := by
  simp only [cellEmb, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ext <;> simp <;> ring

end TorusGeom

/-! ### Tiles -/

section Tiles

/-- The cyclic distance of two translated naturals. -/
private theorem screening_cyc_nat_le {L : ℕ} (c : ZMod L) (t X : ℕ) :
    cyclicDist (c + (t : ZMod L)) (c + (X : ZMod L)) ≤ ((t : ℤ) - X).natAbs := by
  rw [screening_cyc_add]
  have h := screening_cyc_intCast_le (L := L) (t : ℤ) (X : ℤ)
  simpa only [Int.cast_natCast] using h

/-- Every residue lies within `P/2` of the centre of its tile. -/
private theorem screening_tile1_ex {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    (u c : ZMod L) :
    ((u - c).val + P / 2) / P % (L / P) < L / P ∧
      cyclicDist u (c + (((((u - c).val + P / 2) / P % (L / P)) * P : ℕ) : ZMod L)) ≤
        P / 2 := by
  set n := L / P with hn
  have hnP : n * P = L := Nat.div_mul_cancel hPL
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hnP; omega)
  set t := (u - c).val with ht
  have htL : t < L := ZMod.val_lt _
  have hu : u = c + (t : ZMod L) := by rw [ht, ZMod.natCast_zmod_val]; ring
  refine ⟨Nat.mod_lt _ hn0, ?_⟩
  set q := (t + P / 2) / P with hq
  have hP2 : P / 2 * 2 ≤ P := Nat.div_mul_le_self P 2
  have hP2' : P ≤ P / 2 * 2 + 1 := by omega
  have hdm := Nat.div_add_mod (t + P / 2) P
  have hr := Nat.mod_lt (t + P / 2) hP
  rw [← hq] at hdm
  rw [hu]
  rcases lt_or_ge q n with hqn | hqn
  · rw [Nat.mod_eq_of_lt hqn]
    refine (screening_cyc_nat_le c t (q * P)).trans ?_
    rw [Nat.mul_comm q P]
    omega
  · have hqn' : q = n := by
      have h1 : P * q < P * (n + 1) := by
        calc P * q ≤ P * q + (t + P / 2) % P := Nat.le_add_right _ _
          _ = t + P / 2 := hdm
          _ < P * (n + 1) := by rw [Nat.mul_add, Nat.mul_comm P n]; omega
      have := Nat.lt_of_mul_lt_mul_left h1
      omega
    rw [hqn', Nat.mod_self, zero_mul]
    have h0 : (c + ((0 : ℕ) : ZMod L)) = c + ((L : ℕ) : ZMod L) := by
      rw [ZMod.natCast_self, Nat.cast_zero]
    rw [h0]
    refine (screening_cyc_nat_le c t L).trans ?_
    have h2 : P * n ≤ t + P / 2 := by
      calc P * n = P * q := by rw [hqn']
        _ ≤ P * q + (t + P / 2) % P := Nat.le_add_right _ _
        _ = t + P / 2 := hdm
    rw [Nat.mul_comm P n, hnP] at h2
    omega

/-- The tile index of the centre `c + kP` is `k`. -/
private theorem screening_tile1_ctr {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    (c : ZMod L) {k : ℕ} (hk : k < L / P) :
    (((c + ((k * P : ℕ) : ZMod L)) - c).val + P / 2) / P % (L / P) = k ∧
      ((c + ((k * P : ℕ) : ZMod L)) - c).val = k * P := by
  have hnP : L / P * P = L := Nat.div_mul_cancel hPL
  have hkP : k * P < L := by
    calc k * P < L / P * P := Nat.mul_lt_mul_of_pos_right hk hP
      _ = L := hnP
  have hv : ((c + ((k * P : ℕ) : ZMod L)) - c).val = k * P := by
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hkP]
  refine ⟨?_, hv⟩
  rw [hv]
  have : (k * P + P / 2) / P = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.div_lt_self hP one_lt_two)]
    simp
  rw [this, Nat.mod_eq_of_lt hk]

/-- A residue with `P ∣ (u - c).val` is a centre `c + kP` with `k < L/P`. -/
private theorem screening_tile1_cand {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    (u c : ZMod L) (hu : P ∣ (u - c).val) :
    (u - c).val / P < L / P ∧ u = c + ((((u - c).val / P) * P : ℕ) : ZMod L) := by
  have hnP : L / P * P = L := Nat.div_mul_cancel hPL
  refine ⟨?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hP, hnP]
    exact ZMod.val_lt _
  · rw [Nat.div_mul_cancel hu, ZMod.natCast_zmod_val]
    ring

/-- The cyclic distance of two centres `c + kP`, `c + k'P` is `P` times their distance on the
tile circle. -/
private theorem screening_tile1_dist {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    (c : ZMod L) {k k' : ℕ} (hk : k < L / P) (hk' : k' < L / P) :
    cyclicDist (c + ((k * P : ℕ) : ZMod L)) (c + ((k' * P : ℕ) : ZMod L)) =
      P * min ((k + L / P - k') % (L / P)) ((k' + L / P - k) % (L / P)) := by
  set n := L / P with hn
  have hnP : n * P = L := Nat.div_mul_cancel hPL
  have key : ∀ a b : ℕ, a < n → b < n →
      ((a * P : ℕ) : ZMod L) - ((b * P : ℕ) : ZMod L) =
          ((((a + n - b) % n) * P : ℕ) : ZMod L) ∧
        ((((a + n - b) % n) * P : ℕ) : ZMod L).val = (a + n - b) % n * P := by
    intro a b ha hb
    have hd : (a + n - b) % n < n := Nat.mod_lt _ (by omega)
    refine ⟨?_, ?_⟩
    · rw [sub_eq_iff_eq_add, ← Nat.cast_add, ← Nat.add_mul]
      rcases le_or_gt b a with hab | hab
      · have : (a + n - b) % n = a - b := by
          rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.sub_add_cancel hab]
      · have : (a + n - b) % n = a + n - b := Nat.mod_eq_of_lt (by omega)
        rw [this, show a + n - b + b = a + n by omega, Nat.add_mul, hnP, Nat.cast_add,
          ZMod.natCast_self, add_zero]
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      calc (a + n - b) % n * P < n * P := Nat.mul_lt_mul_of_pos_right hd hP
        _ = L := hnP
  rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, (key k k' hk hk').1,
    (key k k' hk hk').2, (key k' k hk' hk).1, (key k' k hk' hk).2, Nat.mul_comm P,
    Nat.mul_min_mul_right]

/-- `(kP + P/2)/P = k` modulo `n > k`. -/
private theorem screening_tile1_idx {P n k : ℕ} (hP : 0 < P) (hk : k < n) :
    (k * P + P / 2) / P % n = k := by
  have : (k * P + P / 2) / P = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.div_lt_self hP one_lt_two)]
    simp
  rw [this, Nat.mod_eq_of_lt hk]

/-- Every site lies within `P/2` of the candidate of its tile. -/
private theorem screening_ctr_ex {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    (c₀ z : Site L) :
    ∃ o ∈ candSet L P c₀, tileCoord L P c₀ o = tileCoord L P c₀ z ∧ torusDist z o ≤ P / 2 := by
  obtain ⟨hk1, hd1⟩ := screening_tile1_ex hP hPL z.1 c₀.1
  obtain ⟨hk2, hd2⟩ := screening_tile1_ex hP hPL z.2 c₀.2
  have htc : tileCoord L P c₀ z = (((z.1 - c₀.1).val + P / 2) / P % (L / P),
      ((z.2 - c₀.2).val + P / 2) / P % (L / P)) := rfl
  generalize ((z.1 - c₀.1).val + P / 2) / P % (L / P) = k₁ at hk1 hd1 htc
  generalize ((z.2 - c₀.2).val + P / 2) / P % (L / P) = k₂ at hk2 hd2 htc
  obtain ⟨-, v1⟩ := screening_tile1_ctr hP hPL c₀.1 hk1
  obtain ⟨-, v2⟩ := screening_tile1_ctr hP hPL c₀.2 hk2
  refine ⟨(c₀.1 + ((k₁ * P : ℕ) : ZMod L), c₀.2 + ((k₂ * P : ℕ) : ZMod L)), ?_, ?_, ?_⟩
  · simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [v1, v2]
    exact ⟨Dvd.intro_left _ rfl, Dvd.intro_left _ rfl⟩
  · rw [htc]
    simp only [tileCoord]
    rw [v1, v2, screening_tile1_idx hP hk1, screening_tile1_idx hP hk2]
  · simp only [torusDist]; exact max_le hd1 hd2

/-- A candidate is a centre `c₀ + (k₁P, k₂P)` with tile index `(k₁, k₂)`. -/
private theorem screening_cand_rep {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    {c₀ o : Site L} (ho : o ∈ candSet L P c₀) :
    ∃ k₁ k₂ : ℕ, k₁ < L / P ∧ k₂ < L / P ∧
      o = (c₀.1 + ((k₁ * P : ℕ) : ZMod L), c₀.2 + ((k₂ * P : ℕ) : ZMod L)) ∧
      tileCoord L P c₀ o = (k₁, k₂) := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
  obtain ⟨h1, e1⟩ := screening_tile1_cand hP hPL o.1 c₀.1 ho.1
  obtain ⟨h2, e2⟩ := screening_tile1_cand hP hPL o.2 c₀.2 ho.2
  refine ⟨_, _, h1, h2, Prod.ext e1 e2, ?_⟩
  simp only [tileCoord]
  rw [← Nat.div_mul_cancel ho.1, ← Nat.div_mul_cancel ho.2, screening_tile1_idx hP h1,
    screening_tile1_idx hP h2, Nat.div_mul_cancel ho.1, Nat.div_mul_cancel ho.2]

/-- The distance of two candidates is `P` times their distance on the tile torus. -/
private theorem screening_cand_dist {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    {c₀ o o' : Site L} (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) :
    torusDist o o' = P * tileDist L P c₀ o o' := by
  obtain ⟨k₁, k₂, h1, h2, e, t⟩ := screening_cand_rep hP hPL ho
  obtain ⟨k₁', k₂', h1', h2', e', t'⟩ := screening_cand_rep hP hPL ho'
  simp only [tileDist, t, t']
  rw [e, e']
  simp only [torusDist]
  rw [screening_tile1_dist hP hPL _ h1 h1', screening_tile1_dist hP hPL _ h2 h2',
    Nat.mul_max_mul_left]

/-- `tileDist` depends only on the tile indices. -/
private theorem screening_tileDist_congr {L P : ℕ} {c₀ z₁ z₂ z₁' z₂' : Site L}
    (h : tileCoord L P c₀ z₁ = tileCoord L P c₀ z₂)
    (h' : tileCoord L P c₀ z₁' = tileCoord L P c₀ z₂') :
    tileDist L P c₀ z₁ z₁' = tileDist L P c₀ z₂ z₂' := by
  simp only [tileDist, h, h']

private theorem screening_tileDist_self {L P : ℕ} (c₀ z : Site L) : tileDist L P c₀ z z = 0 := by
  simp [tileDist]

/-- Distinct candidates are at distance at least `P`. -/
private theorem screening_cand_sep {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    {c₀ o o' : Site L} (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) (hne : o ≠ o') :
    P ≤ torusDist o o' := by
  rw [screening_cand_dist hP hPL ho ho']
  rcases Nat.eq_zero_or_pos (tileDist L P c₀ o o') with h | h
  · exfalso
    exact hne (screening_dist_eq_zero (by rw [screening_cand_dist hP hPL ho ho', h, mul_zero]))
  · exact Nat.le_mul_of_pos_right P h

/-- A site in the tile of a candidate `o` lies within `P/2` of `o`. -/
private theorem screening_same_tile {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    {c₀ o z : Site L} (ho : o ∈ candSet L P c₀)
    (h : tileCoord L P c₀ z = tileCoord L P c₀ o) : torusDist z o ≤ P / 2 := by
  obtain ⟨o', ho', ht, hd⟩ := screening_ctr_ex hP hPL c₀ z
  have : o' = o := by
    refine screening_dist_eq_zero ?_
    rw [screening_cand_dist hP hPL ho' ho, screening_tileDist_congr (ht.trans h) rfl,
      screening_tileDist_self, mul_zero]
  rwa [← this]

/-- A site outside the tile of a candidate `o` lies at distance at least `P - P/2` from `o`. -/
private theorem screening_other_tile {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    {c₀ o z : Site L} (ho : o ∈ candSet L P c₀)
    (h : tileCoord L P c₀ z ≠ tileCoord L P c₀ o) : P - P / 2 ≤ torusDist z o := by
  obtain ⟨o', ho', ht, hd⟩ := screening_ctr_ex hP hPL c₀ z
  have hne : o' ≠ o := by rintro rfl; exact h ht.symm
  have h1 := screening_cand_sep hP hPL ho' ho hne
  have h2 := screening_dist_triangle o' z o
  rw [screening_dist_comm o' z] at h2
  omega

/-- Physical distances are at most `P` times the tile distance plus `P`. -/
private theorem screening_dist_le_tile {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    (c₀ z z' : Site L) : torusDist z z' ≤ P * tileDist L P c₀ z z' + P := by
  obtain ⟨o, ho, ht, hd⟩ := screening_ctr_ex hP hPL c₀ z
  obtain ⟨o', ho', ht', hd'⟩ := screening_ctr_ex hP hPL c₀ z'
  have h1 := screening_dist_triangle z o z'
  have h2 := screening_dist_triangle o o' z'
  rw [screening_dist_comm o' z'] at h2
  rw [screening_cand_dist hP hPL ho ho', screening_tileDist_congr ht ht'] at h2
  have : P / 2 + P / 2 ≤ P := by omega
  omega

/-- A candidate at tile distance `m` from `j` is at physical distance at least `mP - P/2`. -/
private theorem screening_cand_far {L P : ℕ} [NeZero L] (hP : 0 < P) (hPL : P ∣ L)
    {c₀ o : Site L} (ho : o ∈ candSet L P c₀) (j : Site L) :
    P * tileDist L P c₀ o j ≤ torusDist o j + P / 2 := by
  obtain ⟨o', ho', ht, hd⟩ := screening_ctr_ex hP hPL c₀ j
  have h1 := screening_dist_triangle o j o'
  rw [screening_cand_dist hP hPL ho ho', screening_tileDist_congr rfl ht] at h1
  omega

/-- Adjacent sites have tile distances to `j` differing by at most one. -/
private theorem screening_tile_adj {L P : ℕ} [NeZero L] (hP : 2 ≤ P) (hPL : P ∣ L)
    {c₀ x y : Site L} (hxy : torusDist x y ≤ 1) (j : Site L) :
    tileDist L P c₀ x j ≤ tileDist L P c₀ y j + 1 := by
  have hP0 : 0 < P := by omega
  obtain ⟨ox, hox, htx, hdx⟩ := screening_ctr_ex hP0 hPL c₀ x
  obtain ⟨oy, hoy, hty, hdy⟩ := screening_ctr_ex hP0 hPL c₀ y
  obtain ⟨oj, hoj, htj, hdj⟩ := screening_ctr_ex hP0 hPL c₀ j
  have e1 := screening_cand_dist hP0 hPL hox hoj
  have e2 := screening_cand_dist hP0 hPL hoy hoj
  have e3 := screening_cand_dist hP0 hPL hox hoy
  rw [screening_tileDist_congr htx htj] at e1
  rw [screening_tileDist_congr hty htj] at e2
  rw [screening_tileDist_congr htx hty] at e3
  have t1 := screening_dist_triangle ox oy oj
  have t2 := screening_dist_triangle ox x oy
  have t3 := screening_dist_triangle x y oy
  rw [screening_dist_comm ox x] at t2
  have hxy' : tileDist L P c₀ x y ≤ 1 := by
    by_contra hc
    have : P * 2 ≤ P * tileDist L P c₀ x y := Nat.mul_le_mul_left P (by omega)
    omega
  have : P * tileDist L P c₀ x j ≤ P * (tileDist L P c₀ y j + 1) := by
    rw [Nat.mul_add, mul_one]
    have : P * tileDist L P c₀ x y ≤ P * 1 := Nat.mul_le_mul_left P hxy'
    omega
  exact Nat.le_of_mul_le_mul_left this hP0

end Tiles

/-- The cut identity of §39.3.4: for a source at `j ∉ D`, the power absorbed in `D`
equals the current across its boundary. -/
theorem cut_identity {N : ℕ} [NeZero N] (v a : Site N → ℝ) (E δ : ℝ) (j : Site N) (c : ℂ)
    (D : Finset (Site N)) (hj : j ∉ D) :
    ∑ x ∈ D, (a x + δ) * ‖(scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c) x‖ ^ 2 =
      ∑ x ∈ D, ∑ y ∈ Finset.univ \ D, torusHam N v x y *
        (star ((scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c) x) *
          (scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c) y).im := by
  classical
  set A := scatArg (torusHam N v) a E δ with hA
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c with hu
  by_cases hdet : IsUnit A.det
  · have hAu : A *ᵥ u = Pi.single j c := by
      rw [hu, scatResolvent_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
    have hrow : ∀ x ∈ D, (a x + δ) * ‖u x‖ ^ 2 =
        ∑ y, torusHam N v x y * (star (u x) * u y).im := by
      intro x hx
      refine screening_row_im _ a E δ u x ?_
      rw [hAu, Pi.single_eq_of_ne (by rintro rfl; exact hj hx)]
    rw [Finset.sum_congr rfl hrow]
    have hsplit : ∀ x, ∑ y, torusHam N v x y * (star (u x) * u y).im =
        (∑ y ∈ D, torusHam N v x y * (star (u x) * u y).im) +
          ∑ y ∈ Finset.univ \ D, torusHam N v x y * (star (u x) * u y).im := by
      intro x
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
        (Finset.subset_univ D)]
    simp only [hsplit, Finset.sum_add_distrib]
    have hanti : ∑ x ∈ D, ∑ y ∈ D, torusHam N v x y * (star (u x) * u y).im = 0 := by
      have hsym : ∀ x y, torusHam N v y x = torusHam N v x y := fun x y => by
        have := congrFun (congrFun (screening_ham_transpose (N := N) v) x) y
        simpa [Matrix.transpose_apply] using this
      have hS := Finset.sum_comm (s := D) (t := D)
        (f := fun x y => torusHam N v x y * (star (u x) * u y).im)
      have hneg : ∑ y ∈ D, ∑ x ∈ D, torusHam N v x y * (star (u x) * u y).im =
          -∑ x ∈ D, ∑ y ∈ D, torusHam N v x y * (star (u x) * u y).im := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hsym]
        have : (star (u x) * u y).im = -(star (u y) * u x).im := by
          simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        rw [this]; ring
      linarith
    rw [hanti, zero_add]
  · have hu0 : u = 0 := by
      rw [hu, scatResolvent_eq, ← hA, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.zero_mulVec]
    simp [hu0]

section CutBound

variable {N : ℕ} [NeZero N]

/-- The cut bound of §39.3.4: for `j ∉ D` the absorption in `D` is at most the sum over the bonds
leaving `D` of `|Im(v̄_x v_y)|`. -/
private theorem screening_cut_le (v a : Site N → ℝ) (E δ : ℝ) (j : Site N) (c : ℂ)
    (D : Finset (Site N)) (hj : j ∉ D) :
    ∑ x ∈ D, (a x + δ) * ‖(scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c) x‖ ^ 2 ≤
      ∑ x ∈ D, ∑ k : Fin 4,
        if x + (![(1, 0), -(1, 0), (0, 1), -(0, 1)] : Fin 4 → Site N) k ∈ D then 0 else
          |(star ((scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c) x) *
            (scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c)
              (x + (![(1, 0), -(1, 0), (0, 1), -(0, 1)] : Fin 4 → Site N) k)).im| := by
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j c
  set e : Fin 4 → Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] with he
  rw [cut_identity v a E δ j c D hj]
  refine Finset.sum_le_sum fun x hx => ?_
  have hH : ∀ y ∈ Finset.univ \ D,
      torusHam N v x y = ∑ k : Fin 4, if y = x + e k then 1 else 0 := by
    intro y hy
    have hxy : x ≠ y := by rintro rfl; exact (Finset.mem_sdiff.1 hy).2 hx
    rw [Fin.sum_univ_four]
    simp only [torusHam, Matrix.add_apply, Matrix.map_apply, hopping, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ hxy, add_zero, he]
    simp [sub_eq_add_neg, apply_ite Complex.re]
  calc ∑ y ∈ Finset.univ \ D, torusHam N v x y * (star (u x) * u y).im
      = ∑ y ∈ Finset.univ \ D, ∑ k : Fin 4,
          if y = x + e k then (star (u x) * u y).im else 0 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hH y hy, Finset.sum_mul]
        simp only [ite_mul, one_mul, zero_mul]
    _ = ∑ k : Fin 4, ∑ y ∈ Finset.univ \ D,
          if y = x + e k then (star (u x) * u y).im else 0 := Finset.sum_comm
    _ = ∑ k : Fin 4, if x + e k ∈ Finset.univ \ D then (star (u x) * u (x + e k)).im else 0 := by
        simp only [Finset.sum_ite_eq']
    _ ≤ ∑ k : Fin 4, if x + e k ∈ D then 0 else |(star (u x) * u (x + e k)).im| := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases h : x + e k ∈ D
        · simp [h]
        · simp only [Finset.mem_sdiff, Finset.mem_univ, h, not_false_eq_true, and_self,
            ite_true, ite_false]
          exact le_abs_self _

end CutBound

/-! ### Auxiliary facts for the screening bound -/

section ScreeningAux

/-- `(M v_j)_x = M_{xj} c` for `v = c e_j`. -/
private theorem screening_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (Mt : Matrix n n ℂ) (j x : n) (c : ℂ) : (Mt *ᵥ Pi.single j c) x = Mt x j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem screening_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem screening_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (screening_meas_det hA).inv.mul (screening_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem screening_meas_arg {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ √a_j e_j` are measurable in (potential, strength). -/
private theorem screening_meas_vec {L : ℕ} [NeZero L] (γ' γ : Site L → ℝ) (E ξ : ℝ)
    (j x : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (scatResolvent (torusHam L w.1) (w.2 + γ') E ξ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x := by
  simp only [screening_mulVec_single]
  refine (screening_meas_inv (screening_meas_arg γ' E ξ) x j).mul ?_
  fun_prop

/-- Iteration of `f(m) ≤ K (f(m) - f(m+1)) + e` from `f(2) ≤ B`. -/
private theorem screening_iter (f g : ℕ → ℝ) {K e B : ℝ} (hK : 1 ≤ K) (he : 0 ≤ e)
    (hfg : ∀ m, f m = g m + f (m + 1)) (hrec : ∀ m, 2 ≤ m → f m ≤ K * g m + e)
    (h2 : f 2 ≤ B) : ∀ k, f (k + 2) ≤ B * (1 - 1 / K) ^ k + e := by
  have hK0 : 0 < K := by linarith
  have hρ : 0 ≤ 1 - 1 / K := by
    rw [sub_nonneg, div_le_one hK0]; exact hK
  intro k
  induction k with
  | zero => simpa using h2.trans (le_add_of_nonneg_right he)
  | succ k ih =>
    have h1 := hrec (k + 2) (by omega)
    have h3 := hfg (k + 2)
    have h4 : f (k + 2 + 1) ≤ (1 - 1 / K) * f (k + 2) + e / K := by
      have : g (k + 2) ≥ (f (k + 2) - e) / K := by
        rw [ge_iff_le, div_le_iff₀ hK0]; linarith
      rw [show k + 2 + 1 = k + 1 + 2 by ring] at h3 ⊢
      calc f (k + 1 + 2) = f (k + 2) - g (k + 2) := by linarith
        _ ≤ f (k + 2) - (f (k + 2) - e) / K := by linarith
        _ = (1 - 1 / K) * f (k + 2) + e / K := by field_simp; ring
    rw [show k + 1 + 2 = k + 2 + 1 by ring]
    have hE : (1 - 1 / K) * e + e / K = e := by field_simp; ring
    calc f (k + 2 + 1) ≤ (1 - 1 / K) * f (k + 2) + e / K := h4
      _ ≤ (1 - 1 / K) * (B * (1 - 1 / K) ^ k + e) + e / K := by gcongr
      _ = B * (1 - 1 / K) ^ (k + 1) + e := by rw [pow_succ]; linear_combination hE

/-- At most `(2R + 1)²` sites lie within distance `R` of a site. -/
private theorem screening_ball_card {L : ℕ} [NeZero L] (o : Site L) (R : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x o ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun x : Site L => torusDist x o ≤ R) ⊆
      (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).image (cellEmb L o) := by
    intro x hx
    obtain ⟨p, hp, hd⟩ := screening_emb_rep o x
    rw [Finset.mem_image]
    refine ⟨p, ?_, hp⟩
    have h := (Finset.mem_filter.1 hx).2
    rw [← hd] at h
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (2 * R + 1) ^ 2 := by
      rw [Finset.card_product, Int.card_Icc, sq]
      congr 1 <;> omega

/-- `Σ_{x ∈ S} h(c x) ≤ K₀ Σ_{o ∈ S} h o` when `c` maps `S` into itself with fibres of size at most
`K₀`. -/
private theorem screening_fiber_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ι)
    (hc : ∀ x ∈ S, c x ∈ S) (K₀ : ℕ) (hK : ∀ o, (S.filter (fun x => c x = o)).card ≤ K₀)
    (h : ι → ℝ≥0∞) : ∑ x ∈ S, h (c x) ≤ K₀ * ∑ o ∈ S, h o := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul]
  gcongr
  exact_mod_cast hK o

/-- Under the exposed law with relative strengths in `[0, 1]` and `σ ∈ [0, 1]`, all strengths
lie in `[0, 1]` almost surely. -/
private theorem screening_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Measure (ℝ × ℝ)) [IsProbabilityMeasure st] (hst : ∀ᵐ p ∂st, 0 ≤ p.1 ∧ p.1 ≤ 1) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ (fun _ => st), ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1 := by
  have : SigmaFinite (cellStateLaw μ st) := by unfold cellStateLaw; infer_instance
  have hcell : ∀ᵐ cs ∂cellStateLaw μ st, 0 ≤ cs.2.1 ∧ cs.2.1 ≤ 1 := by
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st)).ae hst
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae (p := fun q : ℝ × ℝ => 0 ≤ q.1 ∧ q.1 ≤ 1) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun _ : candSet L P c₀ => cellStateLaw μ st),
      ∀ i, 0 ≤ (c i).2.1 ∧ (c i).2.1 ≤ 1 :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun _ => hcell)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun _ : candSet L P c₀ =>
    cellStateLaw μ st) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      (measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)).inter
        (measurableSet_le ((measurable_pi_apply z).comp measurable_snd) measurable_const)
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact ⟨mul_nonneg hσ0 (hx _).1, (mul_le_of_le_one_right hσ0 (hx _).2).trans hσ1⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `|Im(ā b)| = |Im(b̄ a)|`. -/
private theorem screening_abs_im_swap (a b : ℂ) : |(star a * b).im| = |(star b * a).im| := by
  have : (star a * b).im = -(star b * a).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [this, abs_neg]

/-- One step of the cut estimate of §39.3.4 on the tile torus: with the bond bound (39.13) as
hypothesis, `F(m) ≤ 4 (P+1)² K (F(m) - F(m+1)) + 4 L² ε₀` for `m ≥ 2`. -/
private theorem screening_step {L P : ℕ} [NeZero L] (hP : 2 ≤ P) (hPL : P ∣ L) (c₀ j : Site L)
    (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z) (E δ : ℝ) (hδ : 0 < δ)
    (μ : Measure ((Site L → ℝ) × (Site L → ℝ))) (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z)
    (u : (Site L → ℝ) × (Site L → ℝ) → Site L → ℂ)
    (hu : ∀ w, u w = scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
      Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ))
    (K ε₀ : ℝ)
    (hcb : ∀ x y o : Site L, (y = x + (1, 0) ∨ y = x + (0, 1)) →
      tileCoord L P c₀ x ≠ tileCoord L P c₀ y → o ∈ candSet L P c₀ →
      (tileCoord L P c₀ o = tileCoord L P c₀ x ∨ tileCoord L P c₀ o = tileCoord L P c₀ y) →
      2 ≤ tileDist L P c₀ o j →
      ∫⁻ w, ENNReal.ofReal |(star (u w x) * u w y).im| ∂μ ≤
        ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2 o * ‖u w o‖ ^ 2) ∂μ + ENNReal.ofReal ε₀)
    (m : ℕ) (hm : 2 ≤ m) :
    ∫⁻ w, ∑ x ∈ Finset.univ.filter (fun x => m ≤ tileDist L P c₀ x j),
        ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (4 * (P + 1) ^ 2 * K) *
        ∫⁻ w, ∑ x ∈ Finset.univ.filter (fun x => m ≤ tileDist L P c₀ x j) \
            Finset.univ.filter (fun x => m + 1 ≤ tileDist L P c₀ x j),
          ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) ∂μ +
      ENNReal.ofReal (4 * (L : ℝ) ^ 2 * ε₀) := by
  classical
  have hP0 : 0 < P := by omega
  set Dm := Finset.univ.filter (fun x => m ≤ tileDist L P c₀ x j) with hDm
  set S := Dm \ Finset.univ.filter (fun x => m + 1 ≤ tileDist L P c₀ x j) with hS
  set e : Fin 4 → Site L := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] with he
  have hmeas : ∀ x, Measurable fun w => u w x := by
    intro x; simp only [hu]; exact screening_meas_vec γ γ E δ j x
  -- the centres of the tiles
  choose ctr hctr using fun z => screening_ctr_ex hP0 hPL c₀ z
  have hjD : j ∉ Dm := by
    simp only [hDm, Finset.mem_filter, Finset.mem_univ, true_and, screening_tileDist_self]
    omega
  -- the shifts are at distance at most one
  have hshift : ∀ x : Site L, ∀ k : Fin 4, torusDist x (x + e k) ≤ 1 := by
    intro x k
    have h1 : ∀ p : Plane, planeDist p 0 ≤ 1 →
        torusDist x (x + ((p.1 : ZMod L), (p.2 : ZMod L))) ≤ 1 := by
      intro p hp
      have h := screening_emb_dist x 0 p
      have e0 : cellEmb L x 0 = x := by simp [cellEmb]
      have e1 : cellEmb L x p = x + ((p.1 : ZMod L), (p.2 : ZMod L)) := rfl
      rw [e0, e1, screening_dist_comm] at h
      rw [screening_dist_comm]
      have : planeDist 0 p = planeDist p 0 := by
        simp only [planeDist, Prod.fst_zero, Prod.snd_zero, zero_sub, sub_zero, Int.natAbs_neg]
      omega
    fin_cases k
    · simpa [he] using h1 (1, 0) (by simp [planeDist])
    · simpa [he] using h1 (-1, 0) (by simp [planeDist])
    · simpa [he] using h1 (0, 1) (by simp [planeDist])
    · simpa [he] using h1 (0, -1) (by simp [planeDist])
  -- step 1: the cut bound pointwise
  have h1 : ∀ᵐ w ∂μ, ∑ x ∈ Dm, ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) ≤
      ∑ x ∈ Dm, ∑ k : Fin 4, ENNReal.ofReal
        (if x + e k ∈ Dm then 0 else |(star (u w x) * u w (x + e k)).im|) := by
    filter_upwards [hae] with w hw
    have hnn : ∀ x, 0 ≤ ((w.2 + γ) x + δ) * ‖u w x‖ ^ 2 := fun x =>
      mul_nonneg (by simp only [Pi.add_apply]; linarith [hw x, hγ x]) (sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x]
    have hcut := screening_cut_le w.1 (w.2 + γ) E δ j (Real.sqrt ((w.2 + γ) j) : ℂ) Dm hjD
    simp only [← hu] at hcut
    refine (ENNReal.ofReal_le_ofReal hcut).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> simp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs <;> simp]
  -- step 2: each crossing term
  have h2 : ∀ x ∈ Dm, ∀ k : Fin 4, ∫⁻ w, ENNReal.ofReal
      (if x + e k ∈ Dm then 0 else |(star (u w x) * u w (x + e k)).im|) ∂μ ≤
        (if x ∈ S then ENNReal.ofReal K *
          ∫⁻ w, ENNReal.ofReal (w.2 (ctr x) * ‖u w (ctr x)‖ ^ 2) ∂μ else 0) +
        ENNReal.ofReal ε₀ := by
    intro x hx k
    by_cases hk : x + e k ∈ Dm
    · simp [hk]
    simp only [hk, ite_false]
    have hxm : m ≤ tileDist L P c₀ x j := (Finset.mem_filter.1 hx).2
    have hym : tileDist L P c₀ (x + e k) j < m := by
      simpa [hDm] using hk
    have hadj := screening_tile_adj hP hPL (c₀ := c₀) (hshift x k) j
    have hxeq : tileDist L P c₀ x j = m := by omega
    have hxS : x ∈ S := by
      simp only [hS, Finset.mem_sdiff, hx, true_and, Finset.mem_filter, Finset.mem_univ]
      omega
    simp only [hxS, ite_true]
    obtain ⟨hoc, hot, -⟩ := hctr x
    have hod : 2 ≤ tileDist L P c₀ (ctr x) j := by
      rw [screening_tileDist_congr hot rfl]; omega
    have hne : tileCoord L P c₀ x ≠ tileCoord L P c₀ (x + e k) := by
      intro h
      have := screening_tileDist_congr (P := P) (c₀ := c₀) (z₁' := j) (z₂' := j) h rfl
      omega
    fin_cases k
    · exact hcb x (x + e 0) (ctr x) (Or.inl (by simp [he])) hne hoc (Or.inl hot) hod
    · have hx' : x = (x + e 1) + (1, 0) := by simp [he, Prod.ext_iff]
      have h := hcb (x + e 1) x (ctr x) (Or.inl hx') (Ne.symm hne) hoc (Or.inr hot) hod
      simp only [screening_abs_im_swap (u _ (x + e 1)) (u _ x)] at h
      simpa using h
    · exact hcb x (x + e 2) (ctr x) (Or.inr (by simp [he])) hne hoc (Or.inl hot) hod
    · have hx' : x = (x + e 3) + (0, 1) := by simp [he, Prod.ext_iff]
      have h := hcb (x + e 3) x (ctr x) (Or.inr hx') (Ne.symm hne) hoc (Or.inr hot) hod
      simp only [screening_abs_im_swap (u _ (x + e 3)) (u _ x)] at h
      simpa using h
  -- measurability of the integrands
  have hmI : ∀ x y : Site L, Measurable fun w => ENNReal.ofReal |(star (u w x) * u w y).im| :=
    fun x y => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (Complex.measurable_im.comp
        ((continuous_star.measurable.comp (hmeas x)).mul (hmeas y))))
  have hmT : ∀ x, ∀ k : Fin 4, Measurable fun w => ENNReal.ofReal
      (if x + e k ∈ Dm then 0 else |(star (u w x) * u w (x + e k)).im|) := by
    intro x k
    by_cases hk : x + e k ∈ Dm
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]; exact hmI x (x + e k)
  have hmA : ∀ x, Measurable fun w => ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) := by
    intro x
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ((hmeas x).norm.pow_const 2))
    exact (((measurable_pi_apply x).comp measurable_snd).add measurable_const).add
      measurable_const
  -- the fibres of the centre map
  have hfib : ∀ o, (S.filter (fun x => ctr x = o)).card ≤ (P + 1) ^ 2 := by
    intro o
    refine (Finset.card_le_card ?_).trans ((screening_ball_card o (P / 2)).trans ?_)
    · intro x hx
      obtain ⟨-, hxo⟩ := Finset.mem_filter.1 hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hxo]; exact (hctr x).2.2
    · exact Nat.pow_le_pow_left (by omega) 2
  have hctrS : ∀ x ∈ S, ctr x ∈ S := by
    intro x hx
    have h := (hctr x).2.1
    simp only [hS, Finset.mem_sdiff, hDm, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [screening_tileDist_congr h rfl]; exact hx
  have hIle : ∀ o, ∫⁻ w, ENNReal.ofReal (w.2 o * ‖u w o‖ ^ 2) ∂μ ≤
      ∫⁻ w, ENNReal.ofReal (((w.2 + γ) o + δ) * ‖u w o‖ ^ 2) ∂μ := by
    intro o
    refine lintegral_mono_ae ?_
    filter_upwards with w
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    simp only [Pi.add_apply]; linarith [hγ o]
  have hcard : (Dm.card : ℝ≥0∞) ≤ (L : ℝ≥0∞) ^ 2 := by
    have : Dm.card ≤ L ^ 2 := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp [ZMod.card, sq]
    exact_mod_cast this
  have hε₀ : ∑ x ∈ Dm, ∑ _k : Fin 4, ENNReal.ofReal ε₀ ≤ ENNReal.ofReal (4 * (L : ℝ) ^ 2 * ε₀) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hε : 0 ≤ ε₀
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc (Dm.card : ℝ≥0∞) * (4 * ENNReal.ofReal ε₀) ≤ (L : ℝ≥0∞) ^ 2 * (4 * ENNReal.ofReal ε₀) :=
            by gcongr
        _ = ENNReal.ofReal 4 * (L : ℝ≥0∞) ^ 2 * ENNReal.ofReal ε₀ := by
            rw [ENNReal.ofReal_ofNat]; ring
    · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 hε))]; simp
  calc ∫⁻ w, ∑ x ∈ Dm, ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) ∂μ
      ≤ ∫⁻ w, ∑ x ∈ Dm, ∑ k : Fin 4, ENNReal.ofReal
          (if x + e k ∈ Dm then 0 else |(star (u w x) * u w (x + e k)).im|) ∂μ :=
        lintegral_mono_ae h1
    _ = ∑ x ∈ Dm, ∑ k : Fin 4, ∫⁻ w, ENNReal.ofReal
          (if x + e k ∈ Dm then 0 else |(star (u w x) * u w (x + e k)).im|) ∂μ := by
        rw [lintegral_finsetSum _ fun x _ => Finset.measurable_sum _ fun k _ => hmT x k]
        exact Finset.sum_congr rfl fun x _ =>
          lintegral_finsetSum _ fun k _ => hmT x k
    _ ≤ ∑ x ∈ Dm, ∑ _k : Fin 4, ((if x ∈ S then ENNReal.ofReal K *
          ∫⁻ w, ENNReal.ofReal (w.2 (ctr x) * ‖u w (ctr x)‖ ^ 2) ∂μ else 0) +
          ENNReal.ofReal ε₀) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun k _ => h2 x hx k
    _ = 4 * ENNReal.ofReal K * ∑ x ∈ S,
          ∫⁻ w, ENNReal.ofReal (w.2 (ctr x) * ‖u w (ctr x)‖ ^ 2) ∂μ +
          ∑ x ∈ Dm, ∑ _k : Fin 4, ENNReal.ofReal ε₀ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_ite, mul_zero]
        congr 1
        rw [← Finset.sum_filter, Finset.mul_sum]
        have : Dm.filter (· ∈ S) = S := by
          ext x; simp only [Finset.mem_filter, hS, Finset.mem_sdiff]; tauto
        rw [this]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ 4 * ENNReal.ofReal K * ((P + 1) ^ 2 : ℕ) * ∑ o ∈ S,
          ∫⁻ w, ENNReal.ofReal (((w.2 + γ) o + δ) * ‖u w o‖ ^ 2) ∂μ +
          ENNReal.ofReal (4 * (L : ℝ) ^ 2 * ε₀) := by
        gcongr ?_ + ?_
        · rw [mul_assoc (4 * ENNReal.ofReal K)]
          gcongr
          refine (screening_fiber_sum S ctr hctrS _ hfib
            (fun o => ∫⁻ w, ENNReal.ofReal (w.2 o * ‖u w o‖ ^ 2) ∂μ)).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => hIle o) bot_le
    _ = ENNReal.ofReal (4 * (P + 1) ^ 2 * K) *
        ∫⁻ w, ∑ x ∈ S, ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) ∂μ +
        ENNReal.ofReal (4 * (L : ℝ) ^ 2 * ε₀) := by
        have hconst : ENNReal.ofReal (4 * ((P : ℝ) + 1) ^ 2 * K) =
            4 * ENNReal.ofReal K * ((P + 1) ^ 2 : ℕ) := by
          have : (4 * ((P : ℝ) + 1) ^ 2 * K) = ((4 * (P + 1) ^ 2 : ℕ) : ℝ) * K := by
            push_cast; ring
          rw [this, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          push_cast; ring
        rw [lintegral_finsetSum _ fun x _ => hmA x, hconst]

/-- The iterated cut estimate of §39.3.4: under the bond bound (39.13) and total mass at most
`2`, the weighted mass at tile distance at least `m ≥ 2` decays like `(1 - 1/K')^{m-2}`. -/
private theorem screening_decay {L P : ℕ} [NeZero L] (hP : 2 ≤ P) (hPL : P ∣ L)
    (c₀ j : Site L) (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z) (E δ : ℝ) (hδ : 0 < δ)
    (μ : Measure ((Site L → ℝ) × (Site L → ℝ))) (hμ : μ Set.univ ≤ 2)
    (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z) (K ε₀ : ℝ) (hK : 1 ≤ 4 * (P + 1) ^ 2 * K) (hε₀ : 0 ≤ ε₀)
    (hcb : ∀ x y o : Site L, (y = x + (1, 0) ∨ y = x + (0, 1)) →
      tileCoord L P c₀ x ≠ tileCoord L P c₀ y → o ∈ candSet L P c₀ →
      (tileCoord L P c₀ o = tileCoord L P c₀ x ∨ tileCoord L P c₀ o = tileCoord L P c₀ y) →
      2 ≤ tileDist L P c₀ o j →
      ∫⁻ w, ENNReal.ofReal |(star ((scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
        (scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im| ∂μ ≤
        ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2 o *
          ‖(scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
            Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2) ∂μ + ENNReal.ofReal ε₀)
    (m : ℕ) (hm : 2 ≤ m) :
    ∫⁻ w, ∑ x ∈ Finset.univ.filter (fun x => m ≤ tileDist L P c₀ x j),
        ENNReal.ofReal (((w.2 + γ) x + δ) *
          ‖(scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
            Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * (1 - 1 / (4 * (P + 1) ^ 2 * K)) ^ (m - 2) +
        4 * (L : ℝ) ^ 2 * ε₀) := by
  classical
  set u : (Site L → ℝ) × (Site L → ℝ) → Site L → ℂ := fun w =>
    scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
      Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ) with hu
  set D : ℕ → Finset (Site L) := fun m => Finset.univ.filter (fun x => m ≤ tileDist L P c₀ x j)
    with hD
  set h : (Site L → ℝ) × (Site L → ℝ) → Site L → ℝ≥0∞ := fun w x =>
    ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) with hh
  have hmA : ∀ x, Measurable fun w => h w x := by
    intro x
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_
      ((screening_meas_vec γ γ E δ j x).norm.pow_const 2))
    exact (((measurable_pi_apply x).comp measurable_snd).add measurable_const).add
      measurable_const
  set F : ℕ → ℝ≥0∞ := fun m => ∫⁻ w, ∑ x ∈ D m, h w x ∂μ with hF
  set G : ℕ → ℝ≥0∞ := fun m => ∫⁻ w, ∑ x ∈ D m \ D (m + 1), h w x ∂μ with hG
  have hsub : ∀ m, D (m + 1) ⊆ D m := by
    intro m x hx
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  have hFG : ∀ m, F m = G m + F (m + 1) := by
    intro m
    simp only [hF, hG]
    rw [← lintegral_add_left (Finset.measurable_sum _ fun x _ => hmA x)]
    refine lintegral_congr fun w => ?_
    rw [Finset.sum_sdiff (hsub m)]
  have hF2 : ∀ m, F m ≤ 2 := by
    intro m
    refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans ?_
    · filter_upwards [hae] with w hw
      have ha : ∀ x, 0 ≤ (w.2 + γ) x := fun x => by
        simp only [Pi.add_apply]; linarith [hw x, hγ x]
      have hnn : ∀ x, 0 ≤ ((w.2 + γ) x + δ) * ‖u w x‖ ^ 2 := fun x =>
        mul_nonneg (by linarith [ha x]) (sq_nonneg _)
      calc ∑ x ∈ D m, h w x ≤ ∑ x, h w x :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ENNReal.ofReal (∑ x, ((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x).symm
        _ ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (screening_absorb_le w.1 (w.2 + γ) ha E hδ j)
        _ = 1 := ENNReal.ofReal_one
    · rw [lintegral_const, one_mul]; exact hμ
  have hfin : ∀ m, F m ≠ ⊤ := fun m => ne_top_of_le_ne_top (by norm_num) (hF2 m)
  have hGfin : ∀ m, G m ≠ ⊤ := fun m => by
    have := hFG m
    intro hG'; rw [hG', top_add] at this; exact hfin m this
  have hK0 : 0 ≤ 4 * ((P : ℝ) + 1) ^ 2 * K := by linarith
  have hstep := fun m hm => screening_step hP hPL c₀ j γ hγ E δ hδ μ hae u (fun w => rfl) K ε₀
    hcb m hm
  have hiter := screening_iter (fun m => (F m).toReal) (fun m => (G m).toReal) hK
    (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2 * ε₀) (B := 2)
    (fun m => by
      rw [hFG m, ENNReal.toReal_add (hGfin m) (hfin (m + 1))])
    (fun m hm => by
      have h1 := hstep m hm
      have h2 := ENNReal.toReal_mono (by
        exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGfin m),
          ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGfin m))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0,
        ENNReal.toReal_ofReal (by positivity)] at h2
      exact h2)
    (by
      have := ENNReal.toReal_mono (by norm_num) (hF2 2)
      simpa using this)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk := hiter k
  change F (k + 2) ≤ _
  rw [show k + 2 - 2 = k by omega, ← ENNReal.ofReal_toReal (hfin (k + 2))]
  exact ENNReal.ofReal_le_ofReal hk

/-- The weighted mass `Σ_{x ∈ D} (a_x + δ) |v_x|²` has expectation at most `2` when the law has
mass at most `2`. -/
private theorem screening_total {L : ℕ} [NeZero L] (j : Site L) (γ : Site L → ℝ)
    (hγ : ∀ z, 0 ≤ γ z) (E δ : ℝ) (hδ : 0 < δ)
    (μ : Measure ((Site L → ℝ) × (Site L → ℝ))) (hμ : μ Set.univ ≤ 2)
    (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z) (D : Finset (Site L)) :
    ∫⁻ w, ∑ x ∈ D, ENNReal.ofReal (((w.2 + γ) x + δ) *
          ‖(scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
            Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x‖ ^ 2) ∂μ ≤ 2 := by
  refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans ?_
  · filter_upwards [hae] with w hw
    have ha : ∀ x, 0 ≤ (w.2 + γ) x := fun x => by
      simp only [Pi.add_apply]; linarith [hw x, hγ x]
    have hnn : ∀ x, 0 ≤ ((w.2 + γ) x + δ) *
        ‖(scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x‖ ^ 2 := fun x =>
      mul_nonneg (by linarith [ha x]) (sq_nonneg _)
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ D)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (screening_absorb_le w.1 (w.2 + γ) ha E hδ j)
  · rw [lintegral_const, one_mul]; exact hμ

/-- `(1 - 1/K)^k ≤ e^4 e^{-r λ}` when `r < (k + 4) P` and `P K λ ≤ 1`. -/
private theorem screening_geom {K lam : ℝ} {P r k : ℕ} (hK : 1 ≤ K) (hlam : 0 ≤ lam)
    (hPK : P * K * lam ≤ 1) (hr : (r : ℝ) ≤ (k + 4) * P) :
    (1 - 1 / K) ^ k ≤ Real.exp 4 * Real.exp (-(r * lam)) := by
  have hK0 : 0 < K := by linarith
  have hρ : 0 ≤ 1 - 1 / K := by rw [sub_nonneg, div_le_one hK0]; exact hK
  have h1 : (1 - 1 / K) ^ k ≤ Real.exp (-(k / K)) := by
    calc (1 - 1 / K) ^ k ≤ Real.exp (-(1 / K)) ^ k :=
          pow_le_pow_left₀ hρ (Real.one_sub_le_exp_neg _) k
      _ = Real.exp (-(k / K)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : (r : ℝ) * lam ≤ (k + 4) / K := by
    have hPl : (P : ℝ) * lam ≤ 1 / K := by
      rw [le_div_iff₀ hK0]; linarith
    calc (r : ℝ) * lam ≤ (k + 4) * P * lam := mul_le_mul_of_nonneg_right hr hlam
      _ = (k + 4) * (P * lam) := by ring
      _ ≤ (k + 4) * (1 / K) := mul_le_mul_of_nonneg_left hPl (by positivity)
      _ = (k + 4) / K := by ring
  have h3 : (4 : ℝ) / K ≤ 4 := by rw [div_le_iff₀ hK0]; linarith
  refine h1.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have : ((k : ℝ) + 4) / K = k / K + 4 / K := by ring
  linarith

/-- The screening bound (39.14) at `ξ = δ`, from the bond bound (39.13) at every bond. -/
private theorem screening_delta {L P : ℕ} [NeZero L] (hP : 2 ≤ P) (hPL : P ∣ L)
    (c₀ j : Site L) (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z) (E δ : ℝ) (hδ : 0 < δ)
    (μ : Measure ((Site L → ℝ) × (Site L → ℝ))) (hμ : μ Set.univ ≤ 2)
    (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z) (K ε₀ lam : ℝ) (hK : 1 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hlam : 0 ≤ lam) (hPK : 4 * P * (P + 1) ^ 2 * K * lam ≤ 1)
    (hcb : ∀ x y o : Site L, (y = x + (1, 0) ∨ y = x + (0, 1)) →
      tileCoord L P c₀ x ≠ tileCoord L P c₀ y → o ∈ candSet L P c₀ →
      (tileCoord L P c₀ o = tileCoord L P c₀ x ∨ tileCoord L P c₀ o = tileCoord L P c₀ y) →
      2 ≤ tileDist L P c₀ o j →
      ∫⁻ w, ENNReal.ofReal |(star ((scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
        (scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im| ∂μ ≤
        ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2 o *
          ‖(scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
            Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2) ∂μ + ENNReal.ofReal ε₀)
    (r : ℕ) (hr : 1 ≤ r) :
    ∫⁻ w, ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
        ‖scatMatrix (torusHam L w.1) (w.2 + γ) E δ i j‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (8 * Real.exp 4 * Real.exp (-(r * lam)) + 16 * (L : ℝ) ^ 2 * ε₀) := by
  classical
  have hP0 : 0 < P := by omega
  set u : (Site L → ℝ) × (Site L → ℝ) → Site L → ℂ := fun w =>
    scatResolvent (torusHam L w.1) (w.2 + γ) E δ *ᵥ
      Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ) with hu
  set m := r / P - 1 with hm
  set D := Finset.univ.filter (fun x => m ≤ tileDist L P c₀ x j) with hD
  have hDsub : Finset.univ.filter (fun i => r ≤ torusDist i j) ⊆ D := by
    intro i hi
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h1 := screening_dist_le_tile hP0 hPL c₀ i j
    have : r / P ≤ tileDist L P c₀ i j + 1 :=
      Nat.div_le_of_le_mul (by rw [mul_add, mul_one]; exact hi.trans h1)
    omega
  have hmA : ∀ x, Measurable fun w => ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) := by
    intro x
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_
      ((screening_meas_vec γ γ E δ j x).norm.pow_const 2))
    exact (((measurable_pi_apply x).comp measurable_snd).add measurable_const).add
      measurable_const
  have hpt : ∀ᵐ w ∂μ, ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
      ‖scatMatrix (torusHam L w.1) (w.2 + γ) E δ i j‖ ^ 2) ≤
        4 * ∑ x ∈ D, ENNReal.ofReal (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) := by
    filter_upwards [hae] with w hw
    have ha : ∀ x, 0 ≤ (w.2 + γ) x := fun x => by
      simp only [Pi.add_apply]; linarith [hw x, hγ x]
    have hnn : ∀ x, 0 ≤ ((w.2 + γ) x + δ) * ‖u w x‖ ^ 2 := fun x =>
      mul_nonneg (by linarith [ha x]) (sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
          ‖scatMatrix (torusHam L w.1) (w.2 + γ) E δ i j‖ ^ 2
        = ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
            4 * (w.2 + γ) i * ‖u w i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := by
            rintro rfl
            have h := (Finset.mem_filter.1 hi).2
            simp [torusDist, cyclicDist] at h
            omega
          exact screening_S_entry _ _ ha E δ hij
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
            4 * (((w.2 + γ) i + δ) * ‖u w i‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := mul_le_mul_of_nonneg_right (by linarith : (w.2 + γ) i ≤ (w.2 + γ) i + δ)
            (sq_nonneg ‖u w i‖)
          linarith
      _ ≤ ∑ x ∈ D, 4 * (((w.2 + γ) x + δ) * ‖u w x‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hDsub fun x _ _ => by
            have := hnn x; positivity
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => hmA x)]
  have hK' : 1 ≤ 4 * ((P : ℝ) + 1) ^ 2 * K := by
    have : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)])
    nlinarith
  have hPK' : (P : ℝ) * (4 * ((P : ℝ) + 1) ^ 2 * K) * lam ≤ 1 := by linarith
  have hr' : (r : ℝ) < ((r / P : ℕ) + 1 : ℝ) * P := by
    have := Nat.lt_div_mul_add (a := r) hP0
    exact_mod_cast (by linarith : r < (r / P + 1) * P)
  by_cases hm2 : 2 ≤ m
  · have hF := screening_decay hP hPL c₀ j γ hγ E δ hδ μ hμ hae K ε₀ hK' hε₀ hcb m hm2
    refine (mul_le_mul_of_nonneg_left hF bot_le).trans ?_
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : (r / P : ℕ) = (m - 2) + 3 := by omega
    have hr'' : (r : ℝ) ≤ ((m - 2 : ℕ) + 4) * P := by
      rw [hk] at hr'; push_cast at hr' ⊢; linarith
    have := screening_geom hK' hlam hPK' hr''
    nlinarith
  · have hF := screening_total j γ hγ E δ hδ μ hμ hae D
    refine (mul_le_mul_of_nonneg_left hF bot_le).trans ?_
    rw [show (4 : ℝ≥0∞) * 2 = ENNReal.ofReal 8 by
      rw [ENNReal.ofReal_ofNat]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr'' : (r : ℝ) ≤ ((0 : ℕ) + 4) * P := by
      have : r / P ≤ 2 := by omega
      have : ((r / P : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
      push_cast; nlinarith
    have := screening_geom (k := 0) hK' hlam hPK' hr''
    simp only [pow_zero] at this
    have : 0 ≤ 16 * (L : ℝ) ^ 2 * ε₀ := by positivity
    nlinarith [Real.exp_pos 4]

/-- The entries of `S_ξ` are measurable in (potential, strength). -/
private theorem screening_meas_S {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatMatrix (torusHam L w.1) (w.2 + γ) E ξ i j := by
  have e : ∀ w : (Site L → ℝ) × (Site L → ℝ), scatMatrix (torusHam L w.1) (w.2 + γ) E ξ i j =
      (1 : Matrix (Site L) (Site L) ℂ) i j + 2 * Complex.I *
        ((Real.sqrt ((w.2 + γ) i) : ℂ) * scatResolvent (torusHam L w.1) (w.2 + γ) E ξ i j *
          (Real.sqrt ((w.2 + γ) j) : ℂ)) := fun w => by
    simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [e]
  refine measurable_const.add (measurable_const.mul (Measurable.mul (Measurable.mul ?_
    (screening_meas_inv (screening_meas_arg γ E ξ) i j)) ?_)) <;>
  · fun_prop

/-- `C_c ≤ 2M` for `M ≥ 1`. -/
private theorem screening_side_le {M : ℝ} (hM : 1 ≤ M) : (cellSide M : ℝ) ≤ 2 * M := by
  have h1 : (cellSide M : ℝ) < M ^ (1 / 5 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  have h2 : M ^ (1 / 5 : ℝ) ≤ M := by
    calc M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M := Real.rpow_one M
  linarith

/-- `K M⁴ ≤ e^{εT/2}` for large `M`, `T = M^{1 - 5·10⁻⁹}`. -/
private theorem screening_poly_exp (ε K : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → K * M ^ 4 ≤ Real.exp (ε * transP M / 2) := by
  refine ⟨max 1 (K * (Nat.factorial 10 : ℝ) / (ε / 2) ^ 10), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_of_max_le_left hM
  have hMK : K * (Nat.factorial 10 : ℝ) / (ε / 2) ^ 10 ≤ M := le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have hsq : Real.sqrt M ≤ transP M := by
    rw [transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hy : ε * Real.sqrt M / 2 ≤ ε * transP M / 2 := by gcongr
  have hy0 : 0 ≤ ε * Real.sqrt M / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy0 10
  have h10 : (ε * Real.sqrt M / 2) ^ 10 = (ε / 2) ^ 10 * M ^ 5 := by
    have : Real.sqrt M ^ 10 = M ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hM0.le]
    rw [show ε * Real.sqrt M / 2 = ε / 2 * Real.sqrt M by ring, mul_pow, this]
  rw [h10] at h1
  have hf : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have he : (0 : ℝ) < (ε / 2) ^ 10 := by positivity
  have h2 : K * (Nat.factorial 10 : ℝ) ≤ (ε / 2) ^ 10 * M := by
    rw [div_le_iff₀ he] at hMK; linarith
  have h3 : K * M ^ 4 ≤ (ε / 2) ^ 10 * M ^ 5 / (Nat.factorial 10 : ℝ) := by
    rw [le_div_iff₀ hf]
    have hM4 : 0 ≤ M ^ 4 := by positivity
    calc K * M ^ 4 * (Nat.factorial 10 : ℝ) = (K * (Nat.factorial 10 : ℝ)) * M ^ 4 := by ring
      _ ≤ ((ε / 2) ^ 10 * M) * M ^ 4 := mul_le_mul_of_nonneg_right h2 hM4
      _ = (ε / 2) ^ 10 * M ^ 5 := by ring
  exact h3.trans (h1.trans (Real.exp_le_exp.2 hy))

/-- The polynomial errors: `32 L² L^{-98} + 24 √M L² L^{-300} ≤ L^{-80}` for `L ≥ 1000`,
`1 ≤ M ≤ L⁵`. -/
private theorem screening_tail {L M : ℝ} (hL : 1000 ≤ L) (hM : 1 ≤ M) (hML : M ≤ L ^ 5) :
    32 * L ^ 2 * L ^ (-(98 : ℝ)) + 24 * Real.sqrt M * L ^ 2 * L ^ (-(300 : ℝ)) ≤
      L ^ (-(80 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have e1 : L ^ 2 * L ^ (-(98 : ℝ)) = L ^ (-(80 : ℝ)) * L ^ (-(16 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
  have e2 : L ^ 5 * L ^ 2 * L ^ (-(300 : ℝ)) = L ^ (-(80 : ℝ)) * L ^ (-(213 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
      ← Real.rpow_add hL0]
    norm_num
  have hinv : L ^ (-(1 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  have hs1 : L ^ (-(16 : ℝ)) ≤ 1 / 1000 :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans hinv
  have hs2 : L ^ (-(213 : ℝ)) ≤ 1 / 1000 :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans hinv
  have hsq : Real.sqrt M ≤ L ^ 5 := by
    have : Real.sqrt M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have h80 : 0 < L ^ (-(80 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have h300 : 0 ≤ L ^ 2 * L ^ (-(300 : ℝ)) := by positivity
  have hb : Real.sqrt M * L ^ 2 * L ^ (-(300 : ℝ)) ≤ L ^ 5 * L ^ 2 * L ^ (-(300 : ℝ)) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hsq h300
  have hc : 32 * L ^ 2 * L ^ (-(98 : ℝ)) = 32 * (L ^ (-(80 : ℝ)) * L ^ (-(16 : ℝ))) := by
    rw [mul_assoc, e1]
  have hd : 24 * Real.sqrt M * L ^ 2 * L ^ (-(300 : ℝ)) =
      24 * (Real.sqrt M * L ^ 2 * L ^ (-(300 : ℝ))) := by ring
  rw [hc, hd]
  rw [e2] at hb
  have := mul_le_mul_of_nonneg_left hs1 h80.le
  have := mul_le_mul_of_nonneg_left hs2 h80.le
  nlinarith

end ScreeningAux

/-! ### Elimination of the exterior (§39.2.2) -/

section Schur

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Extension by zero along an injective map preserves the quadratic form and the norm. -/
private theorem screening_ext_quad (A : Matrix ι ι ℂ) {g : κ → ι} (hg : Function.Injective g)
    (v : κ → ℂ) :
    star (fun z => ∑ a, if g a = z then v a else 0) ⬝ᵥ
        (A *ᵥ fun z => ∑ a, if g a = z then v a else 0) =
      star v ⬝ᵥ (A.submatrix g g *ᵥ v) ∧
    vecSq (fun z => ∑ a, if g a = z then v a else 0) = vecSq v := by
  have hW : ∀ a, (∑ b, if g b = g a then v b else 0) = v a := by
    intro a
    rw [Finset.sum_eq_single a (fun b _ hb => by
      simp only [ite_eq_right_iff]; exact fun h => absurd (hg h) hb) (by simp)]
    simp
  have hW0 : ∀ z, z ∉ Set.range g → (∑ b, if g b = z then v b else 0) = 0 := by
    intro z hz
    exact Finset.sum_eq_zero fun b _ => by
      simp only [ite_eq_right_iff]; exact fun h => absurd ⟨b, h⟩ hz
  constructor
  · have h1 : ∀ z, (∑ z', A z z' * ∑ b, if g b = z' then v b else 0) =
        ∑ b, A z (g b) * v b := by
      intro z
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, h1, star_sum,
      apply_ite star, star_zero, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  · unfold vecSq
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun z _ hz => by
      dsimp only
      rw [hW0 z (fun ⟨a, ha⟩ => hz (by
        rw [← ha]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)))]; simp),
      Finset.sum_image (fun a _ b _ h => hg h)]
    simp only [hW]

omit [DecidableEq κ] [DecidableEq ι] in
/-- An absorbing matrix restricts to an absorbing matrix along an injective map. -/
private theorem screening_sub_absorb {A : Matrix ι ι ℂ} {δ : ℝ}
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) {g : κ → ι}
    (hg : Function.Injective g) (v : κ → ℂ) :
    δ * vecSq v ≤ -(star v ⬝ᵥ (A.submatrix g g *ᵥ v)).im := by
  classical
  obtain ⟨h1, h2⟩ := screening_ext_quad A hg v
  rw [← h1, ← h2]
  exact hA _

omit [DecidableEq κ] in
/-- Cauchy–Schwarz: `|v* w|² ≤ ‖v‖² ‖w‖²`. -/
private theorem screening_cs (v w : κ → ℂ) :
    ‖star v ⬝ᵥ w‖ ^ 2 ≤ vecSq v * vecSq w := by
  have h1 : ‖star v ⬝ᵥ w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)
  calc ‖star v ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖v i‖ * ‖w i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- An absorbing matrix (`δ > 0`) is invertible and `δ² ‖A⁻¹ f‖² ≤ ‖f‖²`. -/
private theorem screening_absorb_inv {A : Matrix κ κ ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : κ → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) :
    IsUnit A.det ∧ ∀ f : κ → ℂ, δ ^ 2 * vecSq (A⁻¹ *ᵥ f) ≤ vecSq f := by
  have hinj : ∀ v, A *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h := hA v
    rw [hv, dotProduct_zero, Complex.zero_im, neg_zero] at h
    have hv0 : 0 ≤ vecSq v := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h0 : vecSq v = 0 := le_antisymm (by nlinarith) hv0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).1 h0 i
      (Finset.mem_univ i)
    simpa using this
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    exact hv0 (hinj v hv)
  refine ⟨hdet, fun f => ?_⟩
  set u := A⁻¹ *ᵥ f with hu
  have hAu : A *ᵥ u = f := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 := hA u
  rw [hAu] at h1
  have h2 : -(star u ⬝ᵥ f).im ≤ ‖star u ⬝ᵥ f‖ := by
    have := Complex.abs_im_le_norm (star u ⬝ᵥ f)
    linarith [neg_abs_le (star u ⬝ᵥ f).im, le_abs_self (-(star u ⬝ᵥ f).im), abs_neg
      (star u ⬝ᵥ f).im]
  have h3 := screening_cs u f
  have hu0 : 0 ≤ vecSq u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hf0 : 0 ≤ vecSq f := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : (δ * vecSq u) ^ 2 ≤ vecSq u * vecSq f := by
    have h5 : 0 ≤ δ * vecSq u := by positivity
    calc (δ * vecSq u) ^ 2 ≤ ‖star u ⬝ᵥ f‖ ^ 2 := pow_le_pow_left₀ h5 (h1.trans h2) 2
      _ ≤ _ := h3
  rcases hu0.lt_or_eq with hpos | hzero
  · have : δ ^ 2 * vecSq u * vecSq u ≤ vecSq f * vecSq u := by nlinarith
    nlinarith
  · rw [← hzero]; simpa using hf0

omit [DecidableEq κ] in
/-- The Schur correction `A_{ℬe} A_{ee}⁻¹ A_{eℬ}` has nonnegative imaginary quadratic form when
`A_{ℬe}` is real and `A_{ee}` is absorbing. -/
private theorem screening_schur_im {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Abe : Matrix κ μ ℂ) (Aee : Matrix μ μ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hreal : ∀ q e, star (Abe q e) = Abe q e)
    (hA : ∀ v : μ → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (Aee *ᵥ v)).im) (v : κ → ℂ) :
    0 ≤ (star v ⬝ᵥ ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ v)).im := by
  obtain ⟨hdet, -⟩ := screening_absorb_inv hδ hA
  set y := Abeᵀ *ᵥ v with hy
  set w := Aee⁻¹ *ᵥ y with hw
  have hAw : Aee *ᵥ w = y := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have e1 : (Abe * Aee⁻¹ * Abeᵀ) *ᵥ v = Abe *ᵥ w := by
    rw [hw, hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e2 : star v ⬝ᵥ (Abe *ᵥ w) = star y ⬝ᵥ w := by
    simp only [hy, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply, star_sum,
      star_mul', hreal, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have e3 : star y ⬝ᵥ w = star (star w ⬝ᵥ (Aee *ᵥ w)) := by
    rw [hAw]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [e1, e2, e3, Complex.star_def, Complex.conj_im]
  have h := hA w
  have : 0 ≤ vecSq w := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

end Schur

section SchurMain

variable {ι D B : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype B]

/-- Splitting a sum over the torus into the image of `emb` and its complement. -/
private theorem screening_split_sum {emb : D ⊕ B → ι} (hemb : Function.Injective emb)
    (F : ι → ℂ) :
    ∑ z, F z = (∑ a, F (emb a)) + ∑ e : {z // z ∉ Finset.univ.image emb}, F e := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.image emb) F,
    Finset.sum_image (fun a _ b _ h => hemb h)]
  congr 1
  exact Finset.sum_subtype _ (fun x => Finset.mem_compl) F

/-- Elimination of the exterior: the restriction of `A⁻¹ f` to `𝒟 ⊕ ℬ` solves the local system
with the Schur-corrected `ℬ` block and source `k = -A_{ℬe} A_{ee}⁻¹ f_e`. -/
private theorem screening_schur {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) (hsym : Aᵀ = A)
    {emb : D ⊕ B → ι} (hemb : Function.Injective emb)
    (hD : ∀ d, ∀ e : {z // z ∉ Finset.univ.image emb}, A (emb (Sum.inl d)) e = 0)
    (f : ι → ℂ) (hf : ∀ a, f (emb a) = 0)
    (Lm : Matrix (D ⊕ B) (D ⊕ B) ℂ)
    (hL1 : ∀ d a, Lm (Sum.inl d) a = A (emb (Sum.inl d)) (emb a))
    (hL2 : ∀ q d, Lm (Sum.inr q) (Sum.inl d) = A (emb (Sum.inr q)) (emb (Sum.inl d)))
    (hL3 : ∀ q q', Lm (Sum.inr q) (Sum.inr q') = A (emb (Sum.inr q)) (emb (Sum.inr q')) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *
        (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix B B ℂ) q q')) :
    Lm *ᵥ (fun a => (A⁻¹ *ᵥ f) (emb a)) = Sum.elim (0 : D → ℂ)
      (-((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *ᵥ
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *ᵥ
            fun e : {z // z ∉ Finset.univ.image emb} => f e))) := by
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  obtain ⟨hdetA, -⟩ := screening_absorb_inv hδ hA
  obtain ⟨hdetE, -⟩ := screening_absorb_inv hδ
    (screening_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
  set u := A⁻¹ *ᵥ f with hu
  have hAu : A *ᵥ u = f := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
  have hrow : ∀ z, (∑ a, A z (emb a) * u (emb a)) + ∑ e : Ex, A z e * u e = f z := by
    intro z
    rw [← screening_split_sum hemb (fun z' => A z z' * u z')]
    exact congrFun hAu z
  have hsymm : ∀ x y, A x y = A y x := fun x y => by
    rw [← Matrix.transpose_apply A y x, hsym]
  -- the exterior rows
  set uB : B → ℂ := fun q => u (emb (Sum.inr q)) with huB
  set ue : Ex → ℂ := fun e => u e with hue
  have hext : Aee *ᵥ ue = (fun e : Ex => f e) - Abeᵀ *ᵥ uB := by
    funext e
    have h := hrow e
    rw [Fintype.sum_sum_type] at h
    have h0 : ∑ d, A e (emb (Sum.inl d)) * u (emb (Sum.inl d)) = 0 :=
      Finset.sum_eq_zero fun d _ => by rw [hsymm, hD d e, zero_mul]
    rw [h0, zero_add] at h
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hAee, hAbe, Matrix.submatrix_apply,
      Matrix.transpose_apply, Matrix.of_apply, huB, hue]
    have h1 : ∑ q, A (emb (Sum.inr q)) e * u (emb (Sum.inr q)) =
        ∑ q, A e (emb (Sum.inr q)) * u (emb (Sum.inr q)) :=
      Finset.sum_congr rfl fun q _ => by rw [hsymm]
    rw [h1]
    linear_combination h
  have hue' : ue = Aee⁻¹ *ᵥ ((fun e : Ex => f e) - Abeᵀ *ᵥ uB) := by
    rw [← hext, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetE, Matrix.one_mulVec]
  funext a
  rcases a with d | q
  · have h := hrow (emb (Sum.inl d))
    have h0 : ∑ e : Ex, A (emb (Sum.inl d)) e * u e = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [hD d e, zero_mul]
    rw [h0, add_zero, hf] at h
    simp only [Matrix.mulVec, dotProduct, hL1, Sum.elim_inl, Pi.zero_apply]
    exact h
  · have h := hrow (emb (Sum.inr q))
    rw [hf] at h
    have hBe : ∑ e : Ex, A (emb (Sum.inr q)) e * u e = (Abe *ᵥ ue) q := rfl
    rw [hBe, hue'] at h
    have hS : (Abe *ᵥ (Aee⁻¹ *ᵥ ((fun e : Ex => f e) - Abeᵀ *ᵥ uB))) q =
        (Abe *ᵥ (Aee⁻¹ *ᵥ fun e : Ex => f e)) q - ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ uB) q := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply]
    have hL : (Lm *ᵥ fun a => u (emb a)) (Sum.inr q) =
        (∑ a, A (emb (Sum.inr q)) (emb a) * u (emb a)) - ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ uB) q := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hL2, hL3, sub_mul,
        Finset.sum_sub_distrib, huB]
      ring
    rw [hL]
    simp only [Sum.elim_inr, Pi.neg_apply]
    linear_combination h - hS

/-- The local matrix of the elimination is absorbing: `-Im w* L w ≥ δ ‖w‖²`. -/
private theorem screening_Lm_absorb {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im)
    (hreal : ∀ x y, x ≠ y → star (A x y) = A x y)
    {emb : D ⊕ B → ι} (hemb : Function.Injective emb)
    (Lm : Matrix (D ⊕ B) (D ⊕ B) ℂ)
    (hL1 : ∀ d a, Lm (Sum.inl d) a = A (emb (Sum.inl d)) (emb a))
    (hL2 : ∀ q d, Lm (Sum.inr q) (Sum.inl d) = A (emb (Sum.inr q)) (emb (Sum.inl d)))
    (hL3 : ∀ q q', Lm (Sum.inr q) (Sum.inr q') = A (emb (Sum.inr q)) (emb (Sum.inr q')) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *
        (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix B B ℂ) q q'))
    (w : D ⊕ B → ℂ) : δ * vecSq w ≤ -(star w ⬝ᵥ (Lm *ᵥ w)).im := by
  classical
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  have hLm : Lm = A.submatrix emb emb - Matrix.fromBlocks 0 0 0 (Abe * Aee⁻¹ * Abeᵀ) := by
    ext a b
    rcases a with d | q <;> rcases b with d' | q' <;>
      simp [hL1, hL2, hL3, Matrix.fromBlocks]
  have hsplit : star w ⬝ᵥ (Lm *ᵥ w) = star w ⬝ᵥ (A.submatrix emb emb *ᵥ w) -
      star (fun q => w (Sum.inr q)) ⬝ᵥ ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ fun q => w (Sum.inr q)) := by
    rw [hLm, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, Function.comp_def]
  have h1 := screening_sub_absorb hA hemb w
  have hreal' : ∀ q e, star (Abe q e) = Abe q e := by
    intro q e
    refine hreal _ _ fun h => e.property ?_
    rw [← h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
  have h2 := screening_schur_im Abe Aee hδ hreal'
    (screening_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
    (fun q => w (Sum.inr q))
  rw [hsplit, Complex.sub_im]
  linarith

/-- The Schur-corrected `ℬ` block is symmetric and absorbing. -/
private theorem screening_T_props {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) (hsym : Aᵀ = A)
    (hreal : ∀ x y, x ≠ y → star (A x y) = A x y)
    {emb : D ⊕ B → ι} (hemb : Function.Injective emb) [DecidableEq B] (β : B → ℝ)
    (T : Matrix B B ℂ)
    (hT : ∀ q q', T q q' = A (emb (Sum.inr q)) (emb (Sum.inr q')) -
      (if q = q' then (β q : ℂ) else 0) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *
        (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix B B ℂ) q q')) :
    Tᵀ = T ∧ AbsorbsOn T 1 δ := by
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  have hsymm : ∀ x y, A x y = A y x := fun x y => by
    rw [← Matrix.transpose_apply A y x, hsym]
  have hAeeT : Aeeᵀ = Aee := by
    ext e e'; simp only [hAee, Matrix.transpose_apply, Matrix.submatrix_apply, hsymm]
  have hST : (Abe * Aee⁻¹ * Abeᵀ)ᵀ = Abe * Aee⁻¹ * Abeᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hAeeT, Matrix.mul_assoc]
  constructor
  · ext q q'
    rw [Matrix.transpose_apply, hT, hT, hsymm (emb (Sum.inr q')),
      ← Matrix.transpose_apply (Abe * Aee⁻¹ * Abeᵀ) q' q, hST]
    by_cases h : q = q'
    · subst h; rfl
    · simp [h, Ne.symm h]
  · intro v
    rw [Matrix.one_mulVec]
    have hreal' : ∀ q e, star (Abe q e) = Abe q e := by
      intro q e
      refine hreal _ _ fun h => e.property ?_
      rw [← h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
    have h2 := screening_schur_im Abe Aee hδ hreal'
      (screening_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
      v
    have hB : Function.Injective (fun q : B => emb (Sum.inr q)) :=
      fun q q' h => Sum.inr_injective (hemb h)
    have h1 := screening_sub_absorb hA hB v
    have hsplit : star v ⬝ᵥ (T *ᵥ v) =
        star v ⬝ᵥ (A.submatrix (fun q => emb (Sum.inr q)) (fun q => emb (Sum.inr q)) *ᵥ v) -
        (∑ q, star (v q) * ((β q : ℂ) * v q)) -
        star v ⬝ᵥ ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, hT, Matrix.submatrix_apply, sub_mul,
        Finset.sum_sub_distrib, mul_sub, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Pi.star_apply]
    have h3 : (∑ q, star (v q) * ((β q : ℂ) * v q)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      have : star (v q) * ((β q : ℂ) * v q) = ((β q * ‖v q‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
      rw [this, Complex.ofReal_im]
    rw [hsplit, Complex.sub_im, Complex.sub_im, h3]
    linarith

/-- The source of the eliminated system: `δ² ‖k‖² ≤ |ℬ| R² ‖f‖²` when the rows of `A_{ℬe}` have
`ℓ¹` norm at most `R`. -/
private theorem screening_k_bound {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im)
    {emb : D ⊕ B → ι} {R : ℝ}
    (hR : ∀ q, ∑ e : {z // z ∉ Finset.univ.image emb}, ‖A (emb (Sum.inr q)) e‖ ≤ R)
    (f : ι → ℂ) :
    δ ^ 2 * vecSq (-((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
        A (emb (Sum.inr q)) e) *ᵥ
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *ᵥ
            fun e : {z // z ∉ Finset.univ.image emb} => f e))) ≤
      Fintype.card B * R ^ 2 * vecSq f := by
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  obtain ⟨-, hinv⟩ := screening_absorb_inv hδ
    (screening_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
  set w := Aee⁻¹ *ᵥ fun e : Ex => f e with hw
  have hw1 : δ ^ 2 * vecSq w ≤ vecSq f := by
    refine (hinv _).trans ?_
    unfold vecSq
    rw [← Finset.sum_subtype (Finset.univ.image emb)ᶜ (fun x => Finset.mem_compl)
      (fun z => ‖f z‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => sq_nonneg _
  have hw0 : 0 ≤ vecSq w := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hent : ∀ e, ‖w e‖ ≤ Real.sqrt (vecSq w) := by
    intro e
    rw [Real.le_sqrt (norm_nonneg _) hw0]
    exact Finset.single_le_sum (f := fun e => ‖w e‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ e)
  have hq : ∀ q, ‖(Abe *ᵥ w) q‖ ^ 2 ≤ R ^ 2 * vecSq w := by
    intro q
    have h1 : ‖(Abe *ᵥ w) q‖ ≤ R * Real.sqrt (vecSq w) := by
      calc ‖(Abe *ᵥ w) q‖ ≤ ∑ e, ‖Abe q e‖ * ‖w e‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun e _ => norm_mul _ _
        _ ≤ ∑ e, ‖Abe q e‖ * Real.sqrt (vecSq w) :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hent e) (norm_nonneg _)
        _ = (∑ e, ‖Abe q e‖) * Real.sqrt (vecSq w) := by rw [Finset.sum_mul]
        _ ≤ R * Real.sqrt (vecSq w) :=
            mul_le_mul_of_nonneg_right (hR q) (Real.sqrt_nonneg _)
    calc ‖(Abe *ᵥ w) q‖ ^ 2 ≤ (R * Real.sqrt (vecSq w)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = R ^ 2 * vecSq w := by rw [mul_pow, Real.sq_sqrt hw0]
  have hk : vecSq (-(Abe *ᵥ w)) ≤ Fintype.card B * (R ^ 2 * vecSq w) := by
    change ∑ q, ‖(-(Abe *ᵥ w)) q‖ ^ 2 ≤ _
    simp only [Pi.neg_apply, norm_neg]
    calc ∑ q, ‖(Abe *ᵥ w) q‖ ^ 2 ≤ ∑ _q : B, R ^ 2 * vecSq w := Finset.sum_le_sum fun q _ => hq q
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  calc δ ^ 2 * vecSq (-(Abe *ᵥ w)) ≤ δ ^ 2 * (Fintype.card B * (R ^ 2 * vecSq w)) :=
        mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    _ = Fintype.card B * R ^ 2 * (δ ^ 2 * vecSq w) := by ring
    _ ≤ Fintype.card B * R ^ 2 * vecSq f :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)

end SchurMain


/-! ### The matrix `Ĥ - E - iD - iδ` on the torus -/

section TorusArg

variable {L : ℕ} [NeZero L]

/-- The entries of `Ĥ - E - iD - iδ`. -/
private theorem screening_arg_apply (v a : Site L → ℝ) (E δ : ℝ) (x y : Site L) :
    scatArg (torusHam L v) a E δ x y = ((hopping L x y).re : ℂ) +
      if x = y then (v x : ℂ) - E - Complex.I * a x - Complex.I * δ else 0 := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- No site is its own neighbour on a torus of side at least `2`. -/
private theorem screening_hop_diag (hL : 2 ≤ L) (x : Site L) : hopping L x x = 0 := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero
  have e1 : x ≠ x + (1, 0) := fun h => h1 (by
    have := congrArg Prod.fst (add_eq_left.1 h.symm); simpa using this)
  have e2 : x ≠ x - (1, 0) := fun h => h1 (by
    have := congrArg Prod.fst (sub_eq_self.1 h.symm); simpa using this)
  have e3 : x ≠ x + (0, 1) := fun h => h1 (by
    have := congrArg Prod.snd (add_eq_left.1 h.symm); simpa using this)
  have e4 : x ≠ x - (0, 1) := fun h => h1 (by
    have := congrArg Prod.snd (sub_eq_self.1 h.symm); simpa using this)
  simp [hopping, e1, e2, e3, e4]

/-- The hopping entries are nonnegative reals with row sums `4`. -/
private theorem screening_hop_row (x : Site L) :
    (∀ z, ((hopping L x z).re : ℂ) = hopping L x z ∧ 0 ≤ (hopping L x z).re) ∧
      ∑ z, (hopping L x z).re = 4 := by
  refine ⟨fun z => ?_, ?_⟩
  · simp only [hopping, Matrix.of_apply]
    constructor
    · split_ifs <;> simp
    · split_ifs <;> simp <;> norm_num
  · simp only [hopping, Matrix.of_apply, Complex.add_re, Finset.sum_add_distrib]
    simp only [apply_ite Complex.re, Complex.one_re, Complex.zero_re, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    norm_num

/-- `Ĥ - E - iD - iδ` is symmetric, real off the diagonal, and absorbing with rate `δ` when
`D ≥ 0`; its exterior rows have `ℓ¹` norm at most `4`. -/
private theorem screening_arg_props (hL : 2 ≤ L) (v a : Site L → ℝ) (ha : ∀ z, 0 ≤ a z)
    (E δ : ℝ) :
    (scatArg (torusHam L v) a E δ)ᵀ = scatArg (torusHam L v) a E δ ∧
    (∀ x y, x ≠ y → star (scatArg (torusHam L v) a E δ x y) = scatArg (torusHam L v) a E δ x y) ∧
    (∀ u : Site L → ℂ, δ * vecSq u ≤ -(star u ⬝ᵥ (scatArg (torusHam L v) a E δ *ᵥ u)).im) ∧
    (∀ x y, x ≠ y → scatArg (torusHam L v) a E δ x y = ((hopping L x y).re : ℂ)) ∧
    (∀ x, scatArg (torusHam L v) a E δ x x =
      (v x : ℂ) - E - Complex.I * a x - Complex.I * δ) ∧
    (∀ x (p : Site L → Prop) [DecidablePred p], (∀ z, p z → z ≠ x) →
      ∑ e : {z // p z}, ‖scatArg (torusHam L v) a E δ x e‖ ≤ 4) := by
  have hoff : ∀ x y, x ≠ y → scatArg (torusHam L v) a E δ x y = ((hopping L x y).re : ℂ) :=
    fun x y h => by rw [screening_arg_apply]; simp [h]
  refine ⟨?_, fun x y h => ?_, fun u => ?_, hoff, fun x => ?_, fun x p _ hp => ?_⟩
  · ext x y
    rw [Matrix.transpose_apply, screening_arg_apply, screening_arg_apply]
    by_cases h : x = y
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
      have := congrFun (congrFun (screening_hop_transpose (N := L)) x) y
      simp only [Matrix.transpose_apply, Matrix.map_apply] at this
      rw [this]
  · rw [hoff x y h, Complex.star_def, Complex.conj_ofReal]
  · have h := screening_im_quad (screening_ham_transpose v) a E δ u
    rw [h, neg_neg]
    unfold vecSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith [ha k])
      (sq_nonneg _)
  · rw [screening_arg_apply, screening_hop_diag hL]
    simp
  · obtain ⟨hre, hsum⟩ := screening_hop_row (L := L) x
    calc ∑ e : {z // p z}, ‖scatArg (torusHam L v) a E δ x e‖
        = ∑ e : {z // p z}, (hopping L x e).re := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hoff x e (hp e e.property).symm, Complex.norm_real, Real.norm_of_nonneg (hre e).2]
      _ = ∑ z ∈ Finset.univ.filter p, (hopping L x z).re :=
          (Finset.sum_subtype (Finset.univ.filter p) (fun z => by simp)
            (fun z => (hopping L x z).re)).symm
      _ ≤ ∑ z, (hopping L x z).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ => (hre z).2
      _ = 4 := hsum

end TorusArg

/-! ### The window `𝒟 ∪ ℬ` about a candidate (§39.2.2) -/

/-- The lattice points of `𝒟 ∪ ℬ` (§39.2.2) about the origin: the clipped square of radius
`80 L_c` and its outer layer. -/
def screening_locPlane (Lc : ℕ) : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12) → Plane :=
  Sum.elim (sqPlane (8 * Lc)) (layerSite (8 * Lc))

section LocGeom

private theorem screening_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    x.1.natAbs ≤ 10 * L ∧ x.2.natAbs ≤ 10 * L ∧ ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The layer of `cellSet L` lies at max distance `10L` or `10L + 1` from the origin. -/
private theorem screening_layer_bd {L : ℕ} (hL : 1 ≤ L) (q : LayerIdx (80 * L - 12)) :
    layerSite L q ∉ cellSet L ∧ 10 * L ≤ planeDist (layerSite L q) 0 ∧
      planeDist (layerSite L q) 0 ≤ 10 * L + 1 := by
  have hL' := layerSite_spec L hL
  have : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
  rw [hL'.2] at this
  obtain ⟨hy, x, hxc, hadj⟩ := this
  rw [screening_mem_cell] at hy hxc
  unfold planeAdj at hadj
  refine ⟨by rw [screening_mem_cell]; exact hy, ?_, ?_⟩ <;>
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] <;> omega

/-- The plane points of the cell slots are distinct. -/
private theorem screening_slotPlane_inj (Lc : ℕ) (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have hL := layerSite_spec Lc hLc
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    rw [screening_mem_cell]; simp; omega
  have hlay : ∀ q, layerSite Lc q ∉ cellSet Lc := fun q => (screening_layer_bd hLc q).1
  have hx : ∀ x : punctSet Lc, (x : Plane) ∈ cellSet Lc ∧ (x : Plane) ≠ 0 := fun x =>
    ⟨(Finset.mem_erase.1 x.property).2, (Finset.mem_erase.1 x.property).1⟩
  rintro (_ | (x | q)) (_ | (x' | q')) h <;> simp only [slotPlane] at h
  · rfl
  · exact absurd h.symm (hx x').2
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (hx x).2
  · exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext h)
  · exact absurd (h ▸ (hx x).1) (hlay q')
  · exact absurd (h ▸ h0 : layerSite Lc q ∈ cellSet Lc) (hlay q)
  · exact absurd (h.symm ▸ (hx x').1) (hlay q)
  · exact congrArg (fun z => some (Sum.inr z)) (hL.1 h)

/-- The cell slots lie within max distance `10 L_c + 1` of the candidate. -/
private theorem screening_slot_dist (Lc : ℕ) (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    planeDist (slotPlane Lc s) 0 ≤ 10 * Lc + 1 := by
  rcases s with _ | (x | q)
  · simp [slotPlane, planeDist]
  · have hc := (Finset.mem_erase.1 x.property).2
    rw [screening_mem_cell] at hc
    simp only [slotPlane, planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · exact (screening_layer_bd hLc q).2.2

/-- The points of `𝒟 ∪ ℬ` are distinct. -/
private theorem screening_loc_inj (Lc : ℕ) (hLc : 1 ≤ Lc) :
    Function.Injective (screening_locPlane Lc) := by
  have h8 : 1 ≤ 8 * Lc := by omega
  have hL := layerSite_spec (8 * Lc) h8
  have hne : ∀ y : punctSet (8 * Lc), (y : Plane) ≠ 0 := fun y h => by
    have := y.property; rw [h] at this; simp [punctSet] at this
  have hsq : ∀ i, sqPlane (8 * Lc) i ∈ cellSet (8 * Lc) := by
    rintro (_ | x)
    · simp only [sqPlane]; rw [screening_mem_cell]; simp; omega
    · exact (Finset.mem_erase.1 x.property).2
  rintro (i | q) (i' | q') h <;> simp only [screening_locPlane, Sum.elim_inl, Sum.elim_inr] at h
  · congr 1
    rcases i with _ | a <;> rcases i' with _ | b
    · rfl
    · exact absurd h.symm (hne b)
    · exact absurd h (hne a)
    · exact congrArg some (Subtype.ext h)
  · exact absurd (h ▸ hsq i) (screening_layer_bd h8 q').1
  · exact absurd (h.symm ▸ hsq i') (screening_layer_bd h8 q).1
  · exact congrArg Sum.inr (hL.1 h)

/-- Bounds on `𝒟 ∪ ℬ`: `𝒟` within `80 L_c`, `ℬ` at distance `80 L_c` or `80 L_c + 1`. -/
private theorem screening_loc_dist (Lc : ℕ) (hLc : 1 ≤ Lc) :
    (∀ i, sqPlane (8 * Lc) i ∈ cellSet (8 * Lc) ∧ planeDist (sqPlane (8 * Lc) i) 0 ≤ 80 * Lc) ∧
    (∀ q, 80 * Lc ≤ planeDist (layerSite (8 * Lc) q) 0 ∧
      planeDist (layerSite (8 * Lc) q) 0 ≤ 80 * Lc + 1) := by
  have h8 : 1 ≤ 8 * Lc := by omega
  refine ⟨fun i => ?_, fun q => ?_⟩
  · have hc : sqPlane (8 * Lc) i ∈ cellSet (8 * Lc) := by
      rcases i with _ | x
      · simp only [sqPlane]; rw [screening_mem_cell]; simp; omega
      · exact (Finset.mem_erase.1 x.property).2
    refine ⟨hc, ?_⟩
    rw [screening_mem_cell] at hc
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · have := screening_layer_bd h8 q
    omega

/-- Every point of `𝒟 ∪ ℬ` lies in `cellSet (8 L_c + 1)`. -/
private theorem screening_loc_mem (Lc : ℕ) (hLc : 1 ≤ Lc) (a) :
    screening_locPlane Lc a ∈ cellSet (8 * Lc + 1) := by
  obtain ⟨h1, h2⟩ := screening_loc_dist Lc hLc
  rw [screening_mem_cell]
  rcases a with i | q
  · have := (h1 i).2
    simp only [screening_locPlane, Sum.elim_inl, planeDist, Prod.fst_zero, Prod.snd_zero,
      sub_zero] at this ⊢
    omega
  · have := (h2 q).2
    simp only [screening_locPlane, Sum.elim_inr, planeDist, Prod.fst_zero, Prod.snd_zero,
      sub_zero] at this ⊢
    omega

/-- A plane neighbour of a point of `𝒟` lies in `𝒟 ∪ ℬ`. -/
private theorem screening_loc_closed (Lc : ℕ) (hLc : 1 ≤ Lc) (i : SqIdx (8 * Lc)) (p : Plane)
    (hp : planeAdj (sqPlane (8 * Lc) i) p) : ∃ b, screening_locPlane Lc b = p := by
  have h8 : 1 ≤ 8 * Lc := by omega
  have hL := layerSite_spec (8 * Lc) h8
  have hi := ((screening_loc_dist Lc hLc).1 i).1
  by_cases hpc : p ∈ cellSet (8 * Lc)
  · by_cases hp0 : p = 0
    · exact ⟨Sum.inl none, by simp [screening_locPlane, sqPlane, hp0]⟩
    · exact ⟨Sum.inl (some ⟨p, Finset.mem_erase.2 ⟨hp0, hpc⟩⟩), rfl⟩
  · have : p ∈ Set.range (layerSite (8 * Lc)) := by
      rw [hL.2]; exact ⟨hpc, _, hi, hp⟩
    obtain ⟨q, hq⟩ := this
    exact ⟨Sum.inr q, hq⟩

/-- Every cell slot of the candidate is a point of `𝒟`. -/
private theorem screening_slot_in (Lc : ℕ) (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    ∃ i, sqPlane (8 * Lc) i = slotPlane Lc s := by
  have hd := screening_slot_dist Lc hLc s
  by_cases h0 : slotPlane Lc s = 0
  · exact ⟨none, by simp [sqPlane, h0]⟩
  · refine ⟨some ⟨slotPlane Lc s, Finset.mem_erase.2 ⟨h0, ?_⟩⟩, rfl⟩
    rw [screening_mem_cell]
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd
    omega

/-- On a torus of side `L ≥ 160 L_c + 23` the window embeds injectively about any site. -/
private theorem screening_locEmb_inj {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) :
    Function.Injective fun a => cellEmb L o (screening_locPlane Lc a) := by
  intro a b h
  exact screening_loc_inj Lc hLc (cellEmb_injOn L (8 * Lc + 1) hL o
    (screening_loc_mem Lc hLc a) (screening_loc_mem Lc hLc b) h)

/-- The torus hopping inside the window is the plane adjacency. -/
private theorem screening_locEmb_hop {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) (a b) :
    hopping L (cellEmb L o (screening_locPlane Lc a)) (cellEmb L o (screening_locPlane Lc b)) =
      if planeAdj (screening_locPlane Lc a) (screening_locPlane Lc b) then 1 else 0 :=
  hopping_cellEmb L (8 * Lc + 1) hL o _ _ (screening_loc_mem Lc hLc a)
    (screening_loc_mem Lc hLc b)

/-- `𝒟` has no torus neighbour outside the window. -/
private theorem screening_locEmb_closed {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (o : Site L) (i : SqIdx (8 * Lc)) (z : Site L)
    (hz : z ∉ Finset.univ.image fun a => cellEmb L o (screening_locPlane Lc a)) :
    hopping L (cellEmb L o (sqPlane (8 * Lc) i)) z = 0 := by
  have key : ∀ e : Plane, (e.1 - 0).natAbs + (e.2 - 0).natAbs = 1 →
      z ≠ cellEmb L o (sqPlane (8 * Lc) i) + ((e.1 : ZMod L), (e.2 : ZMod L)) := by
    intro e he hze
    obtain ⟨b, hb⟩ := screening_loc_closed Lc hLc i (sqPlane (8 * Lc) i + e) (by
      unfold planeAdj; simp only [Prod.fst_add, Prod.snd_add]
      have : ∀ x y : ℤ, (x - (x + y)).natAbs = y.natAbs := fun x y => by
        rw [sub_add_cancel_left, Int.natAbs_neg]
      rw [this, this]; simpa using he)
    apply hz
    rw [Finset.mem_image]
    exact ⟨b, Finset.mem_univ _, by rw [hb, screening_emb_add, hze]⟩
  have k1 := key (1, 0) (by norm_num)
  have k2 := key (-1, 0) (by norm_num)
  have k3 := key (0, 1) (by norm_num)
  have k4 := key (0, -1) (by norm_num)
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at k1 k2 k3 k4
  have e2 : ((-1 : ZMod L), (0 : ZMod L)) = -(1, 0) := by simp
  have e4 : ((0 : ZMod L), (-1 : ZMod L)) = -(0, 1) := by simp
  rw [e2, ← sub_eq_add_neg] at k2
  rw [e4, ← sub_eq_add_neg] at k4
  simp [hopping, k1, k2, k3, k4]

/-- The window entries of `Ĥ - E - iD - iδ` are those of the local matrix of §39.2.2. -/
private theorem screening_localMat_match {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) (v a : Site L → ℝ) (ha : ∀ z, 0 ≤ a z)
    (E δ : ℝ) (x D : SqIdx (8 * Lc) → ℝ) (β : LayerIdx (80 * (8 * Lc) - 12) → ℝ)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (hx : ∀ i, v (cellEmb L o (sqPlane (8 * Lc) i)) = x i)
    (hD : ∀ i, a (cellEmb L o (sqPlane (8 * Lc) i)) + δ = D i) :
    (∀ i b, localMat (8 * Lc) x E D T β (Sum.inl i) b =
      scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inl i)))
        (cellEmb L o (screening_locPlane Lc b))) ∧
    (∀ q i, localMat (8 * Lc) x E D T β (Sum.inr q) (Sum.inl i) =
      scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q)))
        (cellEmb L o (screening_locPlane Lc (Sum.inl i)))) ∧
    (∀ q q', localMat (8 * Lc) x E D T β (Sum.inr q) (Sum.inr q') =
      T q q' + if q = q' then (β q : ℂ) else 0) := by
  have hL2 : 2 ≤ L := by omega
  obtain ⟨-, -, -, hoff, hdiag, -⟩ := screening_arg_props hL2 v a ha E δ
  have hinj := screening_locEmb_inj hLc hL o
  have hoff' : ∀ b b', b ≠ b' → scatArg (torusHam L v) a E δ
      (cellEmb L o (screening_locPlane Lc b)) (cellEmb L o (screening_locPlane Lc b')) =
        if planeAdj (screening_locPlane Lc b) (screening_locPlane Lc b') then 1 else 0 := by
    intro b b' h
    rw [hoff _ _ (fun h' => h (hinj h')), screening_locEmb_hop hLc hL o]
    split_ifs <;> simp
  have hsymm : ∀ p p' : Plane, planeAdj p p' ↔ planeAdj p' p := by
    intro p p'; unfold planeAdj; omega
  have hlay0 : ∀ q, ¬ planeAdj 0 (layerSite (8 * Lc) q) := by
    intro q h
    have := ((screening_loc_dist Lc hLc).2 q).1
    unfold planeAdj at h
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_sub,
      Int.natAbs_neg] at h this
    omega
  refine ⟨fun i b => ?_, fun q i => ?_, fun q q' => ?_⟩
  · rcases b with i' | q
    · by_cases h : i = i'
      · subst h
        rw [hdiag]
        simp only [localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
          Matrix.diagonal_apply_eq, sqAdj, screening_locPlane, Sum.elim_inl]
        have hp : ¬ planeAdj (sqPlane (8 * Lc) i) (sqPlane (8 * Lc) i) := by
          unfold planeAdj; simp
        simp only [hp, ↓reduceIte, hx, ← hD]
        push_cast; ring
      · rw [hoff' _ _ (fun h' => h (Sum.inl_injective h'))]
        simp only [localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
          Matrix.diagonal_apply_ne _ h, add_zero, sqAdj, screening_locPlane, Sum.elim_inl]
        split_ifs with hh <;> simp [hh]
    · rw [hoff' _ _ Sum.inl_ne_inr]
      simp only [localMat, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, sqCoupling,
        screening_locPlane, Sum.elim_inl, Sum.elim_inr]
      rcases i with _ | p
      · simp [sqPlane, hlay0 q]
      · simp only [Option.elim, layerCoupling, sqPlane]
        split_ifs with hh <;> simp [hh]
  · rw [hoff' _ _ Sum.inr_ne_inl]
    simp only [localMat, Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.transpose_apply,
      sqCoupling, screening_locPlane, Sum.elim_inl, Sum.elim_inr]
    rcases i with _ | p
    · have : ¬ planeAdj (layerSite (8 * Lc) q) 0 := fun h => hlay0 q ((hsymm _ _).1 h)
      simp [sqPlane, this]
    · simp only [Option.elim, layerCoupling, sqPlane, hsymm (layerSite (8 * Lc) q)]
      split_ifs <;> simp
  · simp only [localMat, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply]

/-- Elimination of the exterior on the torus (§39.2.2): for a source vanishing on `𝒟 ∪ ℬ`, the
window values of `G_δ f` are the local solution with the Schur-corrected `T` and source `k`;
`T` is symmetric and absorbing and `δ² ‖k‖² ≤ 16 |ℬ| ‖f‖²`. -/
private theorem screening_local_sol {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) (v a : Site L → ℝ) (ha : ∀ z, 0 ≤ a z)
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (x D : SqIdx (8 * Lc) → ℝ)
    (β : LayerIdx (80 * (8 * Lc) - 12) → ℝ)
    (hx : ∀ i, v (cellEmb L o (sqPlane (8 * Lc) i)) = x i)
    (hD : ∀ i, a (cellEmb L o (sqPlane (8 * Lc) i)) + δ = D i)
    (f : Site L → ℂ) (hf : ∀ b, f (cellEmb L o (screening_locPlane Lc b)) = 0)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (hT : ∀ q q', T q q' =
      scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q)))
        (cellEmb L o (screening_locPlane Lc (Sum.inr q'))) - (if q = q' then (β q : ℂ) else 0) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (screening_locPlane Lc b)}) =>
            scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) *
        ((scatArg (torusHam L v) a E δ).submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
            {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (screening_locPlane Lc b)}) =>
            scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e)ᵀ :
          Matrix _ _ ℂ) q q'))
    (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ)
    (hk : k = -((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (screening_locPlane Lc b)}) =>
            scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) *ᵥ
        (((scatArg (torusHam L v) a E δ).submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
            {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ)⁻¹ *ᵥ
          fun e => f e))) :
    (∀ b, (scatResolvent (torusHam L v) a E δ *ᵥ f) (cellEmb L o (screening_locPlane Lc b)) =
      localSol (8 * Lc) x E D T β k b) ∧ Tᵀ = T ∧ AbsorbsOn T 1 δ ∧
    δ ^ 2 * vecSq k ≤ Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * 4 ^ 2 * vecSq f := by
  have hL2 : 2 ≤ L := by omega
  obtain ⟨hsym, hreal, habs, hoff, -, hrow⟩ := screening_arg_props hL2 v a ha E δ
  set A := scatArg (torusHam L v) a E δ with hA
  set emb : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12) → Site L :=
    fun b => cellEmb L o (screening_locPlane Lc b) with hemb_def
  have hemb : Function.Injective emb := screening_locEmb_inj hLc hL o
  obtain ⟨hM1, hM2, hM3⟩ := screening_localMat_match hLc hL o v a ha E δ x D β T hx hD
  have hDe : ∀ i, ∀ e : {z // z ∉ Finset.univ.image emb}, A (emb (Sum.inl i)) e = 0 := by
    intro i e
    have hne : emb (Sum.inl i) ≠ e := fun h => e.property (by
      rw [← h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _))
    rw [hoff _ _ hne]
    have := screening_locEmb_closed hLc o i e e.property
    simp only [hemb_def, screening_locPlane, Sum.elim_inl] at this ⊢
    rw [this, Complex.zero_re, Complex.ofReal_zero]
  have hL3 : ∀ q q', localMat (8 * Lc) x E D T β (Sum.inr q) (Sum.inr q') = A (emb (Sum.inr q))
      (emb (Sum.inr q')) - (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
        A (emb (Sum.inr q)) e) * (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix _ _ ℂ) q q') := by
    intro q q'
    rw [hM3, hT]
    ring
  have hsol := screening_schur hδ habs hsym hemb hDe f hf _ hM1 hM2 hL3
  have hLabs := screening_Lm_absorb hδ habs hreal hemb _ hM1 hM2 hL3
  obtain ⟨hLdet, -⟩ := screening_absorb_inv hδ hLabs
  obtain ⟨hTs, hTa⟩ := screening_T_props hδ habs hsym hreal hemb β T hT
  rw [← hk] at hsol
  refine ⟨fun b => ?_, hTs, hTa, ?_⟩
  · rw [localSol, ← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLdet,
      Matrix.one_mulVec, scatResolvent_eq]
  · have hR : ∀ q, ∑ e : {z // z ∉ Finset.univ.image emb}, ‖A (emb (Sum.inr q)) e‖ ≤ 4 := by
      intro q
      refine hrow _ (fun z => z ∉ Finset.univ.image emb) fun z hz h => hz ?_
      rw [h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
    have := screening_k_bound hδ habs hR f
    rw [← hk] at this
    exact this

end LocGeom

/-! ### The placement map near a candidate -/

section Placement

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- A slot point is within `10 L_c + 1` of its candidate on the torus. -/
private theorem screening_slot_near (hLc : 1 ≤ Lc) (c : Site L) (s : CellSlot Lc) :
    torusDist (cellEmb L c (slotPlane Lc s)) c ≤ 10 * Lc + 1 := by
  have h := screening_emb_dist c (slotPlane Lc s) 0
  have e0 : cellEmb L c 0 = c := by simp [cellEmb]
  rw [e0] at h
  exact h.trans (screening_slot_dist Lc hLc s)

/-- Slots of distinct candidates are disjoint, and the slots of a candidate are distinct. -/
private theorem screening_slot_unique (hLc : 1 ≤ Lc) (hP : 22 * Lc + 3 ≤ P) (hPL : P ∣ L)
    (hL : 20 * (Lc + 1) + 3 ≤ L) {c c' : Site L} (hc : c ∈ candSet L P c₀)
    (hc' : c' ∈ candSet L P c₀) {s s' : CellSlot Lc}
    (h : cellEmb L c (slotPlane Lc s) = cellEmb L c' (slotPlane Lc s')) : c = c' ∧ s = s' := by
  have hcc : c = c' := by
    by_contra hne
    have h1 := screening_cand_sep (by omega) hPL hc hc' hne
    have h2 := screening_dist_triangle c (cellEmb L c (slotPlane Lc s)) c'
    have h3 := screening_slot_near hLc c s
    have h4 := screening_slot_near hLc c' s'
    rw [screening_dist_comm] at h3
    rw [h] at h2 h3
    omega
  subst hcc
  have hmem : ∀ s : CellSlot Lc, slotPlane Lc s ∈ cellSet (Lc + 1) := by
    intro s
    have := screening_slot_dist Lc hLc s
    rw [screening_mem_cell]
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at this
    omega
  exact ⟨rfl, screening_slotPlane_inj Lc hLc (cellEmb_injOn L (Lc + 1) hL c (hmem s) (hmem s') h)⟩

/-- The potential of the placement at a slot point. -/
private theorem screening_em_slot (hLc : 1 ≤ Lc) (hP : 22 * Lc + 3 ≤ P) (hPL : P ∣ L)
    (hL : 20 * (Lc + 1) + 3 ≤ L) (σ : ℝ)
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ))
    (c : candSet L P c₀) (s : CellSlot Lc) :
    (exposedMap L Lc P c₀ σ w).1 (cellEmb L c (slotPlane Lc s)) =
      (w.1 c).1.2 s + if s = none ∧ (w.1 c).1.1 = true then (w.1 c).2.2 else 0 := by
  have key : ∀ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L c (slotPlane Lc s) →
      (w.1 p.1).1.2 p.2 + (if p.2 = none ∧ (w.1 p.1).1.1 = true then (w.1 p.1).2.2 else 0) =
        (w.1 c).1.2 s + if s = none ∧ (w.1 c).1.1 = true then (w.1 c).2.2 else 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := screening_slot_unique hLc hP hPL hL p.1.property c.property hp
    have : p = (c, s) := Prod.ext (Subtype.ext h1) h2
    rw [this]
  unfold exposedMap
  simp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨(c, s), rfl⟩)]
  exact key _ (Exists.choose_spec (p := fun p : candSet L P c₀ × CellSlot Lc =>
    cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L c (slotPlane Lc s)) ⟨(c, s), rfl⟩)

/-- The potential of the placement off the slot points is the street value. -/
private theorem screening_em_street (σ : ℝ)
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) (z : Site L)
    (hz : ¬ ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z) :
    (exposedMap L Lc P c₀ σ w).1 z = w.2 z := by
  unfold exposedMap
  simp only
  rw [dite_eq_right_of_eq_false (eq_false hz)]

/-- A slot point in the window about the candidate `o` is a slot of `o` itself. -/
private theorem screening_window_slot (hLc : 1 ≤ Lc) (hP : 90 * Lc + 3 ≤ P) (hPL : P ∣ L)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) {o c : Site L} (ho : o ∈ candSet L P c₀)
    (hc : c ∈ candSet L P c₀) {p : Plane} (hp : p ∈ cellSet (8 * Lc + 1))
    (hpd : planeDist p 0 ≤ 80 * Lc + 1) {s : CellSlot Lc}
    (h : cellEmb L c (slotPlane Lc s) = cellEmb L o p) : c = o ∧ slotPlane Lc s = p := by
  have hco : c = o := by
    by_contra hne
    have h1 := screening_cand_sep (by omega) hPL hc ho hne
    have h2 := screening_dist_triangle c (cellEmb L o p) o
    have h3 := screening_slot_near hLc c s
    rw [h, screening_dist_comm] at h3
    have h4 : torusDist (cellEmb L o p) o ≤ planeDist p 0 := by
      have := screening_emb_dist o p 0
      have e0 : cellEmb L o 0 = o := by simp [cellEmb]
      rwa [e0] at this
    omega
  subst hco
  refine ⟨rfl, cellEmb_injOn L (8 * Lc + 1) hL c ?_ hp h⟩
  have := screening_slot_dist Lc hLc s
  rw [Finset.mem_coe, screening_mem_cell]
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at this
  omega

end Placement

/-- The configuration with its window values replaced (§39.2.2): potential `x` on `𝒟`, `β` on
`ℬ` and strength `a` at the centre `o`; all other values are those of `w`. -/
def screening_place (L Lc : ℕ) [NeZero L] (o : Site L) (w : (Site L → ℝ) × (Site L → ℝ))
    (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ) :
    (Site L → ℝ) × (Site L → ℝ) := by
  classical
  exact (fun z => if h : ∃ b, cellEmb L o (screening_locPlane Lc b) = z then
      Sum.elim ℓ.1 ℓ.2.1 h.choose else w.1 z,
    fun z => if z = o then ℓ.2.2 else w.2 z)

/-- The local data of a cell state and window streets (the maps of `insertLaw`): potential
`sqPot` on `𝒟` (root shifted on the marked branch), streets on `ℬ`, strength `σ t` or `0`. -/
def screening_local (Lc : ℕ) (σ : ℝ) (t : (Bool × CellCoord Lc) × (ℝ × ℝ))
    (g : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ)) :
    (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ :=
  if t.1.1 = true then (sqPot Lc (rootShift Lc t.2.2 t.1.2) g.1, g.2, σ * t.2.1)
  else (sqPot Lc t.1.2 g.1, g.2, 0)

section PlaceLemmas

variable {L Lc : ℕ} [NeZero L]

private theorem screening_place_loc (hLc : 1 ≤ Lc) (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L)
    (w : (Site L → ℝ) × (Site L → ℝ))
    (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ) (b) :
    (screening_place L Lc o w ℓ).1 (cellEmb L o (screening_locPlane Lc b)) =
      Sum.elim ℓ.1 ℓ.2.1 b := by
  have hinj := screening_locEmb_inj hLc hL o
  unfold screening_place
  simp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨b, rfl⟩)]
  congr 1
  exact hinj (Exists.choose_spec (p := fun b' => cellEmb L o (screening_locPlane Lc b') =
    cellEmb L o (screening_locPlane Lc b)) ⟨b, rfl⟩)

private theorem screening_place_out (o : Site L) (w : (Site L → ℝ) × (Site L → ℝ))
    (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ) (z : Site L)
    (hz : z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)) :
    (screening_place L Lc o w ℓ).1 z = w.1 z := by
  unfold screening_place
  simp only
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨b, hb⟩ => hz (by
    rw [Finset.mem_image]; exact ⟨b, Finset.mem_univ _, hb⟩))]

private theorem screening_upd_pos {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (y : S → ℝ) {i : ι} (h : i ∈ S) : Function.updateFinset x S y i = y ⟨i, h⟩ := by
  rw [Function.updateFinset, dite_eq_left_of_eq_true (eq_true h)]

private theorem screening_upd_neg {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (y : S → ℝ) {i : ι} (h : i ∉ S) : Function.updateFinset x S y i = x i := by
  rw [Function.updateFinset, dite_eq_right_of_eq_false (eq_false h)]

/-- The potential on `𝒟` at a cell slot is the cell coordinate. -/
private theorem screening_sqPot_slot (hLc : 1 ≤ Lc) (y : CellCoord Lc)
    (g : SqIdx (8 * Lc) → ℝ) (s : CellSlot Lc) (i : SqIdx (8 * Lc))
    (h : slotPlane Lc s = sqPlane (8 * Lc) i) : sqPot Lc y g i = y s := by
  have hinj := screening_slotPlane_inj Lc hLc
  unfold sqPot
  split_ifs with h'
  · exact congrArg y (hinj (h'.choose_spec.trans h.symm))
  · exact absurd ⟨s, h⟩ h'

/-- The potential on `𝒟` off the cell slots is the street value. -/
private theorem screening_sqPot_street (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ)
    (i : SqIdx (8 * Lc)) (h : ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i) :
    sqPot Lc y g i = g i := by
  unfold sqPot
  split_ifs
  rfl

/-- Resampling the cell of `o` and the window streets changes the placement only in the window
(§39.2.2): the result is `screening_place` of the local data. -/
private theorem screening_em_window {P : ℕ} {c₀ : Site L} (hLc : 1 ≤ Lc)
    (hP : 90 * Lc + 3 ≤ P) (hPL : P ∣ L) (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (σ : ℝ)
    (o : candSet L P c₀) (c : candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ))
    (s : Site L → ℝ) (t : (Bool × CellCoord Lc) × (ℝ × ℝ))
    (y : ↥(Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)) → ℝ) :
    exposedMap L Lc P c₀ σ (Function.update c o t, Function.updateFinset s _ y) =
      screening_place L Lc o (exposedMap L Lc P c₀ σ (c, s))
        (screening_local Lc σ t
          (fun i => y ⟨cellEmb L o (screening_locPlane Lc (Sum.inl i)),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
          fun q => y ⟨cellEmb L o (screening_locPlane Lc (Sum.inr q)),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)) := by
  classical
  have hP' : 22 * Lc + 3 ≤ P := by omega
  have hL' : 20 * (Lc + 1) + 3 ≤ L := by omega
  have hdist := screening_loc_dist Lc hLc
  have hmem := screening_loc_mem Lc hLc
  have hpd : ∀ b, planeDist (screening_locPlane Lc b) 0 ≤ 80 * Lc + 1 := by
    rintro (i | q)
    · exact ((hdist.1 i).2).trans (by omega)
    · exact (hdist.2 q).2
  have hupd : ∀ c' : candSet L P c₀, c' ≠ o → Function.update c o t c' = c c' :=
    fun c' h => Function.update_of_ne h _ _
  ext z
  · -- the potential
    by_cases hzw : z ∈ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hzw
      rw [screening_place_loc hLc hL]
      have hslot : ∀ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L o (screening_locPlane Lc b) →
          p.1 = o ∧ slotPlane Lc p.2 = screening_locPlane Lc b := by
        intro p hp
        obtain ⟨h1, h2⟩ := screening_window_slot hLc hP hPL hL o.property p.1.property (hmem b)
          (hpd b) hp
        exact ⟨Subtype.ext h1, h2⟩
      by_cases hs : ∃ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L o (screening_locPlane Lc b)
      · obtain ⟨p, hp⟩ := hs
        obtain ⟨h1, h2⟩ := hslot p hp
        rcases b with i | q
        · rw [← hp, screening_em_slot hLc hP' hPL hL']
          simp only [h1, Function.update_self, Sum.elim_inl, screening_local]
          have h2' : slotPlane Lc p.2 = sqPlane (8 * Lc) i := h2
          rcases ht : t.1.1 with _ | _
          · simp only [Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
            rw [screening_sqPot_slot hLc _ _ p.2 i h2']
          · simp only [↓reduceIte]
            rw [screening_sqPot_slot hLc _ _ p.2 i h2']
            rcases hp2 : p.2 with _ | s'
            · simp [rootShift]
            · simp [rootShift]
        · exfalso
          have := (screening_layer_bd (by omega : 1 ≤ 8 * Lc) q).2.1
          have h3 := screening_slot_dist Lc hLc p.2
          have h2' : slotPlane Lc p.2 = layerSite (8 * Lc) q := h2
          rw [h2'] at h3
          omega
      · rw [screening_em_street σ _ _ hs]
        dsimp only
        rw [screening_upd_pos s _ y hzw]
        rcases b with i | q
        · have hns : ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i := by
            rintro ⟨s₁, hs₁⟩
            exact hs ⟨(o, s₁), by rw [hs₁]; rfl⟩
          unfold screening_local
          split_ifs
          · dsimp only [Sum.elim_inl]; rw [screening_sqPot_street _ _ i hns]
          · dsimp only [Sum.elim_inl]; rw [screening_sqPot_street _ _ i hns]
        · unfold screening_local
          split_ifs
          · dsimp only [Sum.elim_inr]
          · dsimp only [Sum.elim_inr]
    · rw [screening_place_out (Lc := Lc) (o : Site L) (exposedMap L Lc P c₀ σ (c, s)) _ z hzw]
      by_cases hs : ∃ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z
      · obtain ⟨p, hp⟩ := hs
        have hpo : p.1 ≠ o := by
          intro h
          obtain ⟨i, hi⟩ := screening_slot_in Lc hLc p.2
          apply hzw
          rw [← hp, h, Finset.mem_image]
          exact ⟨Sum.inl i, Finset.mem_univ _, by simp [screening_locPlane, hi]⟩
        rw [← hp, screening_em_slot hLc hP' hPL hL', screening_em_slot hLc hP' hPL hL']
        simp only [hupd _ hpo]
      · rw [screening_em_street σ _ _ hs, screening_em_street σ _ _ hs]
        exact screening_upd_neg s _ y hzw
  · -- the strength
    simp only [exposedMap, screening_place]
    by_cases hz : z = o
    · subst hz
      simp only [↓reduceIte, Subtype.coe_eta, o.property, dite_true, Function.update_self,
        screening_local]
      split_ifs <;> rfl
    · simp only [hz, ↓reduceIte]
      by_cases h1 : z ∈ candSet L P c₀
      · have hne : (⟨z, h1⟩ : candSet L P c₀) ≠ o := fun h => hz (congrArg Subtype.val h)
        simp only [h1, dite_true, hupd _ hne]
      · simp only [h1, dite_false]

end PlaceLemmas


/-! ### The bond neighbourhood (§39.3.4) -/

section BondGeom

variable {L : ℕ} [NeZero L]

private theorem screening_near (x : Site L) (p : Plane) :
    torusDist (cellEmb L x p) x ≤ planeDist p 0 := by
  have h := screening_emb_dist x p 0
  have e0 : cellEmb L x 0 = x := by simp [cellEmb]
  rwa [e0] at h

private theorem screening_near' (x : Site L) (a b : ℤ) (z : Site L)
    (hz : z = x + ((a : ZMod L), (b : ZMod L))) : torusDist z x ≤ max a.natAbs b.natAbs := by
  have h := screening_near x (a, b)
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  rw [hz]; exact h

/-- The sites of `bondNbhd` lie within `2` of `x` and within `3` of `y`. -/
private theorem screening_bnd_near {x y z : Site L} (hy : y = x + (1, 0) ∨ y = x + (0, 1))
    (hz : z ∈ bondNbhd L x y) : torusDist z x ≤ 2 ∧ torusDist z y ≤ 3 := by
  have hxy : torusDist y x ≤ 1 := by
    rcases hy with rfl | rfl
    · exact (screening_near' x 1 0 _ (by simp)).trans (by simp)
    · exact (screening_near' x 0 1 _ (by simp)).trans (by simp)
  have hzx : torusDist z x ≤ 2 := by
    have key : ∀ a b : ℤ, max a.natAbs b.natAbs ≤ 2 →
        z = x + ((a : ZMod L), (b : ZMod L)) → torusDist z x ≤ 2 :=
      fun a b hab h => (screening_near' x a b z h).trans hab
    simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hy with hy | hy <;> subst hy
    · rcases hz with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key (-1) 0 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 0 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 2 0 (by decide) (by ext <;> simp; ring)
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 1 1 (by decide) (by ext <;> simp)
      · exact key 1 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
    · rcases hz with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key (-1) 0 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 0 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 1 1 (by decide) (by ext <;> simp)
      · exact key (-1) 1 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 2 (by decide) (by ext <;> simp; ring)
      · exact key 0 0 (by decide) (by ext <;> simp)
  refine ⟨hzx, ?_⟩
  have := screening_dist_triangle z x y
  rw [screening_dist_comm x y] at this
  omega

/-- A site within `60 L_c` of `o` is a site of the square `𝒟` about `o`. -/
private theorem screening_win_rep {Lc : ℕ} (hLc : 1 ≤ Lc) (o z : Site L)
    (h : torusDist z o ≤ 60 * Lc) :
    ∃ i : SqIdx (8 * Lc), cellEmb L o (screening_locPlane Lc (Sum.inl i)) = z ∧
      planeDist (sqPlane (8 * Lc) i) 0 = torusDist z o := by
  obtain ⟨p, hp, hd⟩ := screening_emb_rep o z
  by_cases h0 : p = 0
  · refine ⟨none, ?_, ?_⟩
    · rw [← hp, h0]; rfl
    · rw [← hd, h0]; rfl
  · have hmem : p ∈ punctSet (8 * Lc) := by
      refine Finset.mem_erase.2 ⟨h0, (screening_mem_cell _ p).2 ?_⟩
      have h' : planeDist p 0 ≤ 60 * Lc := hd ▸ h
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h'
      omega
    exact ⟨some ⟨p, hmem⟩, hp, hd⟩

/-- Bond geometry (§39.3.4): for a bond across a tile side and
the centre `o` of an incident tile, `bondNbhd` lies within `50 L_c + 3` of `o` and at distance
at least `50 L_c - 3` from every candidate. -/
private theorem screening_bnd_tile {Lc : ℕ} {c₀ x y o : Site L} (hLc : 1 ≤ Lc)
    (hPL : 100 * Lc ∣ L) (hy : y = x + (1, 0) ∨ y = x + (0, 1))
    (hxy : tileCoord L (100 * Lc) c₀ x ≠ tileCoord L (100 * Lc) c₀ y)
    (ho : o ∈ candSet L (100 * Lc) c₀)
    (hot : tileCoord L (100 * Lc) c₀ o = tileCoord L (100 * Lc) c₀ x ∨
      tileCoord L (100 * Lc) c₀ o = tileCoord L (100 * Lc) c₀ y)
    {z : Site L} (hz : z ∈ bondNbhd L x y) :
    torusDist z o ≤ 50 * Lc + 3 ∧
      ∀ c ∈ candSet L (100 * Lc) c₀, 50 * Lc ≤ torusDist z c + 3 := by
  have hP : 0 < 100 * Lc := by omega
  have h2 : 100 * Lc / 2 = 50 * Lc := by omega
  obtain ⟨hzx, hzy⟩ := screening_bnd_near hy hz
  refine ⟨?_, fun c hc => ?_⟩
  · rcases hot with h | h
    · have := screening_same_tile hP hPL ho h.symm
      have := screening_dist_triangle z x o
      omega
    · have := screening_same_tile hP hPL ho h.symm
      have := screening_dist_triangle z y o
      omega
  · by_cases h : tileCoord L (100 * Lc) c₀ x = tileCoord L (100 * Lc) c₀ c
    · have h' : tileCoord L (100 * Lc) c₀ y ≠ tileCoord L (100 * Lc) c₀ c := fun h' =>
        hxy (h.trans h'.symm)
      have := screening_other_tile hP hPL hc h'
      have := screening_dist_triangle y z c
      rw [screening_dist_comm y z] at this
      omega
    · have := screening_other_tile hP hPL hc h
      have := screening_dist_triangle x z c
      rw [screening_dist_comm x z] at this
      omega

end BondGeom

/-! ### Product laws and marginals -/

section Marginals

/-- Resampling the coordinates in `B` of a fixed vector `w₀` from `ν`: the law is the product of
`ν` on `B` and Dirac masses off `B`. -/
private theorem screening_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (B : Finset ι) (w₀ : ι → ℝ) :
    Measure.map (fun y => Function.updateFinset w₀ B y) (Measure.pi fun _ : B => ν) =
      Measure.pi fun z => if z ∈ B then ν else Measure.dirac (w₀ z) := by
  classical
  have : ∀ z, SigmaFinite (if z ∈ B then ν else Measure.dirac (w₀ z)) := fun z => by
    split_ifs <;> infer_instance
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_updateFinset (MeasurableSet.univ_pi hs)]
  have hprod : ∏ z, (if z ∈ B then ν else Measure.dirac (w₀ z)) (s z) =
      (∏ i : B, ν (s i)) * if ∀ z ∉ B, w₀ z ∈ s z then 1 else 0 := by
    have e : ∀ z, (if z ∈ B then ν else Measure.dirac (w₀ z)) (s z) =
        if z ∈ B then ν (s z) else Measure.dirac (w₀ z) (s z) := fun z => by
      split_ifs <;> rfl
    rw [Finset.prod_congr rfl fun z _ => e z, Finset.prod_ite]
    congr 1
    · rw [Finset.filter_univ_mem, Finset.prod_coe_sort B (fun z => ν (s z))]
    · split_ifs with h
      · exact Finset.prod_eq_one fun z hz => by
          rw [Measure.dirac_apply' _ (hs z), Set.indicator_of_mem
            (h z (Finset.mem_filter.1 hz).2)]
          rfl
      · obtain ⟨z, hzB, hz⟩ : ∃ z, z ∉ B ∧ w₀ z ∉ s z := by
          by_contra h'
          exact h fun z hz => by_contra fun h'' => h' ⟨z, hz, h''⟩
        exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ z, hzB⟩) (by
          rw [Measure.dirac_apply' _ (hs z), Set.indicator_of_notMem hz])
  rw [hprod]
  split_ifs with h
  · have hpre : (fun y => Function.updateFinset w₀ B y) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : B => s i := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hy i
        have := hy i
        rwa [screening_upd_pos w₀ B y i.property] at this
      · intro hy z
        by_cases hz : z ∈ B
        · rw [screening_upd_pos w₀ B y hz]; exact hy ⟨z, hz⟩
        · rw [screening_upd_neg w₀ B y hz]; exact h z hz
    rw [hpre, Measure.pi_pi, mul_one]
  · obtain ⟨z, hzB, hz⟩ : ∃ z, z ∉ B ∧ w₀ z ∉ s z := by
      by_contra h'
      exact h fun z hz => by_contra fun h'' => h' ⟨z, hz, h''⟩
    have hpre : (fun y => Function.updateFinset w₀ B y) ⁻¹' Set.univ.pi s = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
      intro hy
      have := hy z
      rw [screening_upd_neg w₀ B y hzB] at this
      exact hz this
    rw [hpre, measure_empty, mul_zero]

/-- Integrating out the coordinates in `S` of a probability product does not change the
integral. -/
private theorem screening_lint_marg {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (S : Finset ι) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂Measure.pi (fun _ : ι => ν) =
      ∫⁻ s, ∫⁻ y, f (Function.updateFinset s S y) ∂Measure.pi (fun _ : S => ν)
        ∂Measure.pi (fun _ : ι => ν) := by
  have hg : Measurable (∫⋯∫⁻_S, f ∂fun _ => ν) := hf.lmarginal _
  refine lintegral_eq_of_lmarginal_eq S hf hg ?_
  funext x
  change (∫⋯∫⁻_S, f ∂fun _ => ν) x = ∫⁻ y, (∫⋯∫⁻_S, f ∂fun _ => ν)
    (Function.updateFinset x S y) ∂Measure.pi (fun _ : S => ν)
  have hc : ∀ y : S → ℝ, (∫⋯∫⁻_S, f ∂fun _ => ν) (Function.updateFinset x S y) =
      (∫⋯∫⁻_S, f ∂fun _ => ν) x := fun y =>
    lmarginal_congr _ _ fun i hi => by rw [screening_upd_neg x S y hi]
  simp only [hc, lintegral_const, measure_univ, mul_one]

/-- Integrating out the street coordinates in `S` inside a product with the cells. -/
private theorem screening_marg_eq {κ α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] (Mc : Measure (κ → α)) [SigmaFinite Mc] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (S : Finset ι)
    {G : (κ → α) × (ι → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : (κ → α) × (ι → ℝ) =>
      ∫⁻ y, G (p.1, Function.updateFinset p.2 S y) ∂Measure.pi (fun _ : S => ν)) ∧
    ∫⁻ p, G p ∂Mc.prod (Measure.pi fun _ : ι => ν) = ∫⁻ p, ∫⁻ y,
      G (p.1, Function.updateFinset p.2 S y) ∂Measure.pi (fun _ : S => ν)
        ∂Mc.prod (Measure.pi fun _ : ι => ν) := by
  have hm : Measurable (fun p : (κ → α) × (ι → ℝ) =>
      ∫⁻ y, G (p.1, Function.updateFinset p.2 S y) ∂Measure.pi (fun _ : S => ν)) := by
    refine Measurable.lintegral_prod_right' (f := fun q : ((κ → α) × (ι → ℝ)) × (S → ℝ) =>
      G (q.1.1, Function.updateFinset q.1.2 S q.2)) ?_
    exact hG.comp (measurable_fst.fst.prodMk
      (measurable_updateFinset'.comp (measurable_fst.snd.prodMk measurable_snd)))
  refine ⟨hm, ?_⟩
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun c => ?_
  exact screening_lint_marg ν S (hG.comp (measurable_const.prodMk measurable_id))

/-- Comparison through the marginal in one cell `o` and the street coordinates `S`. -/
private theorem screening_dm_le {κ α ι : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] (m : Measure α) [SigmaFinite m] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (o : κ) (S : Finset ι)
    {H H' : (κ → α) × (ι → ℝ) → ℝ≥0∞} (hH : Measurable H) (hH' : Measurable H')
    (hle : ∀ c s, ∫⁻ t, ∫⁻ y, H (Function.update c o t, Function.updateFinset s S y)
        ∂Measure.pi (fun _ : S => ν) ∂m ≤
      ∫⁻ t, ∫⁻ y, H' (Function.update c o t, Function.updateFinset s S y)
        ∂Measure.pi (fun _ : S => ν) ∂m) :
    ∫⁻ p, H p ∂(Measure.pi fun _ : κ => m).prod (Measure.pi fun _ : ι => ν) ≤
      ∫⁻ p, H' p ∂(Measure.pi fun _ : κ => m).prod (Measure.pi fun _ : ι => ν) := by
  obtain ⟨hm, e⟩ := screening_marg_eq (Measure.pi fun _ : κ => m) ν S hH
  obtain ⟨hm', e'⟩ := screening_marg_eq (Measure.pi fun _ : κ => m) ν S hH'
  rw [e, e', lintegral_prod_symm _ hm.aemeasurable, lintegral_prod_symm _ hm'.aemeasurable]
  refine lintegral_mono fun s => ?_
  refine lintegral_le_of_lmarginal_le {o} (hm.comp (measurable_id.prodMk measurable_const))
    (hm'.comp (measurable_id.prodMk measurable_const)) ?_
  intro c
  rw [lmarginal_singleton, lmarginal_singleton]
  exact hle c s

/-- The product law on the image of an injective `emb : D ⊕ B → ι`, read through `emb`, is the
product of the laws on `D` and on `B`. -/
private theorem screening_pi_window {ι D B : Type*} [DecidableEq ι] [Fintype D]
    [Fintype B] (ν : Measure ℝ) [IsProbabilityMeasure ν] {emb : D ⊕ B → ι}
    (hemb : Function.Injective emb) (F : (D → ℝ) × (B → ℝ) → ℝ≥0∞) :
    ∫⁻ y, F (fun i => y ⟨emb (Sum.inl i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        fun q => y ⟨emb (Sum.inr q), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ∂Measure.pi (fun _ : ↥(Finset.univ.image emb) => ν) =
      ∫⁻ p, F p ∂(Measure.pi fun _ : D => ν).prod (Measure.pi fun _ : B => ν) := by
  let e : D ⊕ B ≃ ↥(Finset.univ.image emb) := Equiv.ofBijective
    (fun a => ⟨emb a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hemb (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨a, rfl⟩⟩
  have h1 := measurePreserving_piCongrLeft (fun _ : ↥(Finset.univ.image emb) => ν) e
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : D ⊕ B => ν)
  rw [← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun z => ?_
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e z (Sum.inl i)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e z (Sum.inr q)

end Marginals

section Transfer

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- Resampling street values off the cell slots changes only the potential there. -/
private theorem screening_em_bnd (σ : ℝ) (B : Finset (Site L))
    (hB : ∀ z ∈ B, ¬ ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z)
    (c : candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) (s : Site L → ℝ) (y : B → ℝ) :
    exposedMap L Lc P c₀ σ (c, Function.updateFinset s B y) =
      (Function.updateFinset (exposedMap L Lc P c₀ σ (c, s)).1 B y,
        (exposedMap L Lc P c₀ σ (c, s)).2) := by
  refine Prod.ext (funext fun z => ?_) rfl
  dsimp only
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z
  · have hzB : z ∉ B := fun h => hB z h hz
    rw [screening_upd_neg _ B y hzB]
    unfold exposedMap
    simp only
    rw [dite_eq_left_of_eq_true (eq_true hz), dite_eq_left_of_eq_true (eq_true hz)]
  · rw [screening_em_street σ _ z hz]
    dsimp only
    by_cases hzB : z ∈ B
    · rw [screening_upd_pos _ B y hzB, screening_upd_pos _ B y hzB]
    · rw [screening_upd_neg _ B y hzB, screening_upd_neg _ B y hzB,
        screening_em_street σ _ z hz]

/-- Transfer of a bound in the street values on `B` (off the cell slots) to the exposed law. -/
private theorem screening_transfer (σ : ℝ) (m : Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)))
    [SigmaFinite m] (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : Finset (Site L))
    (hB : ∀ z ∈ B, ¬ ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z)
    {H H' : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞} (hH : Measurable H) (hH' : Measurable H')
    (K : ℝ≥0∞)
    (hle : ∀ w : (Site L → ℝ) × (Site L → ℝ),
      ∫⁻ v, H (v, w.2) ∂Measure.pi (fun z => if z ∈ B then ν else Measure.dirac (w.1 z)) ≤
        K * ∫⁻ v, H' (v, w.2) ∂Measure.pi (fun z => if z ∈ B then ν else Measure.dirac (w.1 z))) :
    ∫⁻ w, H w ∂((Measure.pi fun _ : candSet L P c₀ => m).prod
        (Measure.pi fun _ : Site L => ν)).map (exposedMap L Lc P c₀ σ) ≤
      K * ∫⁻ w, H' w ∂((Measure.pi fun _ : candSet L P c₀ => m).prod
        (Measure.pi fun _ : Site L => ν)).map (exposedMap L Lc P c₀ σ) := by
  have hem := exposedMap_measurable L Lc P c₀ σ
  rw [lintegral_map hH hem, lintegral_map hH' hem]
  obtain ⟨hm, e⟩ := screening_marg_eq (Measure.pi fun _ : candSet L P c₀ => m) ν B (hH.comp hem)
  obtain ⟨hm', e'⟩ := screening_marg_eq (Measure.pi fun _ : candSet L P c₀ => m) ν B
    (hH'.comp hem)
  simp only [Function.comp_def] at e e' hm'
  rw [e, e', ← lintegral_const_mul _ hm']
  refine lintegral_mono fun p => ?_
  have key : ∀ G : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ y, G (exposedMap L Lc P c₀ σ (p.1, Function.updateFinset p.2 B y))
        ∂Measure.pi (fun _ : B => ν) =
      ∫⁻ v, G (v, (exposedMap L Lc P c₀ σ p).2) ∂Measure.pi (fun z => if z ∈ B then ν else
        Measure.dirac ((exposedMap L Lc P c₀ σ p).1 z)) := by
    intro G hG
    rw [← screening_pi_update, lintegral_map
      (f := fun v => G (v, (exposedMap L Lc P c₀ σ p).2))
      (hG.comp (measurable_id.prodMk measurable_const)) measurable_updateFinset]
    refine lintegral_congr fun y => ?_
    rw [screening_em_bnd σ B hB p.1 p.2 y]
  rw [key H hH, key H' hH']
  exact hle _

end Transfer

section WindowSol

variable {L : ℕ} [NeZero L] {Lc : ℕ}

/-- Entries of `Ĥ - E - iD - iδ` depend on the potential and damping only on the diagonal. -/
private theorem screening_arg_congr {v v' a a' : Site L → ℝ} {E δ : ℝ} {z z' : Site L}
    (h : z = z' → v z = v' z ∧ a z = a' z) :
    scatArg (torusHam L v) a E δ z z' = scatArg (torusHam L v') a' E δ z z' := by
  rw [screening_arg_apply, screening_arg_apply]
  by_cases hz : z = z'
  · obtain ⟨h1, h2⟩ := h hz
    simp only [hz, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
  · simp only [hz, ↓reduceIte]

/-- The exterior blocks of `Ĥ - E - iD - iδ` (§39.2.2) depend only on the exterior data. -/
private theorem screening_sdata_congr (o : Site L) {v v' a a' : Site L → ℝ} (E δ : ℝ)
    (hv : ∀ z, z ∉ Finset.univ.image (fun b => cellEmb L o (screening_locPlane Lc b)) →
      v z = v' z ∧ a z = a' z) :
    (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
        fun b => cellEmb L o (screening_locPlane Lc b)}) =>
      scatArg (torusHam L v) a E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) =
      (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (screening_locPlane Lc b)}) =>
        scatArg (torusHam L v') a' E δ (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) ∧
    ((scatArg (torusHam L v) a E δ).submatrix Subtype.val Subtype.val :
      Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
        {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ) =
      (scatArg (torusHam L v') a' E δ).submatrix Subtype.val Subtype.val := by
  constructor
  · ext q e
    simp only [Matrix.of_apply]
    refine screening_arg_congr fun h => absurd ?_ e.property
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · ext e e'
    simp only [Matrix.submatrix_apply]
    exact screening_arg_congr fun h => hv e e.property

/-- The window values of `G_δ` for the placement of local data into a fixed exterior `w₀`
(§39.2.2): they are the local solutions with `T` and `k` fixed by the exterior. -/
private theorem screening_window_sol (hLc : 1 ≤ Lc) (hL : 20 * (8 * Lc + 1) + 3 ≤ L)
    (o : Site L) (w₀ : (Site L → ℝ) × (Site L → ℝ)) (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z)
    (hw₀ : ∀ z, z ≠ o → 0 ≤ w₀.2 z)
    (hw₀' : ∀ i, i ≠ none → w₀.2 (cellEmb L o (sqPlane (8 * Lc) i)) = 0)
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : Site L)
    (hj : ∀ b, cellEmb L o (screening_locPlane Lc b) ≠ j) :
    ∃ (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
      (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ), Tᵀ = T ∧ AbsorbsOn T 1 δ ∧
      δ ^ 2 * vecSq k ≤ Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * 4 ^ 2 *
        (w₀.2 j + γ j) ∧
      ∀ (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ)
        (Z : Finset (Site L)), 0 ≤ ℓ.2.2 →
        (∀ z ∈ Z, ∃ i, cellEmb L o (sqPlane (8 * Lc) i) = z) → ∀ b,
        (scatResolvent (torusHam L (screening_place L Lc o w₀ ℓ).1)
          ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ *ᵥ
          Pi.single j (Real.sqrt (w₀.2 j + γ j) : ℂ)) (cellEmb L o (screening_locPlane Lc b)) =
        localSol (8 * Lc) ℓ.1 E (fun i => δ + γ (cellEmb L o (sqPlane (8 * Lc) i)) +
          (if i = none then ℓ.2.2 else 0) +
          (if cellEmb L o (sqPlane (8 * Lc) i) ∈ Z then 1 else 0)) T ℓ.2.1 k b := by
  classical
  have hinj := screening_locEmb_inj hLc hL o
  have ho : cellEmb L o (screening_locPlane Lc (Sum.inl none)) = o := by
    simp [screening_locPlane, sqPlane, cellEmb]
  have hjo : j ≠ o := fun h => hj (Sum.inl none) (ho.trans h.symm)
  have hWmem : ∀ b, cellEmb L o (screening_locPlane Lc b) ∈
      Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b) :=
    fun b => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hoW' : o ∈ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b) := by
    have := hWmem (Sum.inl none)
    rwa [ho] at this
  have hoW : ∀ z, z ∉ (Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)) →
      z ≠ o := fun z hz h => hz (by subst h; exact hoW')
  have hpl2 : ∀ ℓ z, (screening_place L Lc o w₀ ℓ).2 z = if z = o then ℓ.2.2 else w₀.2 z :=
    fun ℓ z => rfl
  have hf : ∀ b, Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ)
      (cellEmb L o (screening_locPlane Lc b)) = 0 := fun b => Pi.single_eq_of_ne (hj b) _
  set ℓ₀ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ := (0, 0, 0)
    with hℓ₀
  -- the step for given `T`, `k` built from the reference placement `ℓ₀`
  have gen : ∀ (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ)
      (Z : Finset (Site L)), 0 ≤ ℓ.2.2 →
      (∀ z ∈ Z, ∃ i, cellEmb L o (sqPlane (8 * Lc) i) = z) →
      ∀ (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
        (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ),
      (∀ q q', T q q' =
        scatArg (torusHam L (screening_place L Lc o w₀ ℓ₀).1)
          ((screening_place L Lc o w₀ ℓ₀).2 + γ) E δ
          (cellEmb L o (screening_locPlane Lc (Sum.inr q)))
          (cellEmb L o (screening_locPlane Lc (Sum.inr q'))) -
          (if q = q' then ((ℓ₀.2.1 q : ℝ) : ℂ) else 0) -
        (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (screening_locPlane Lc b)}) =>
              scatArg (torusHam L (screening_place L Lc o w₀ ℓ₀).1)
                ((screening_place L Lc o w₀ ℓ₀).2 + γ) E δ
                (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) *
          ((scatArg (torusHam L (screening_place L Lc o w₀ ℓ₀).1)
              ((screening_place L Lc o w₀ ℓ₀).2 + γ) E δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ)⁻¹ *
          (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (screening_locPlane Lc b)}) =>
              scatArg (torusHam L (screening_place L Lc o w₀ ℓ₀).1)
                ((screening_place L Lc o w₀ ℓ₀).2 + γ) E δ
                (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e)ᵀ : Matrix _ _ ℂ) q q')) →
      k = -((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (screening_locPlane Lc b)}) =>
              scatArg (torusHam L (screening_place L Lc o w₀ ℓ₀).1)
                ((screening_place L Lc o w₀ ℓ₀).2 + γ) E δ
                (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) *ᵥ
          (((scatArg (torusHam L (screening_place L Lc o w₀ ℓ₀).1)
              ((screening_place L Lc o w₀ ℓ₀).2 + γ) E δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ)⁻¹ *ᵥ
            fun e => Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ) e)) →
      (∀ b, (scatResolvent (torusHam L (screening_place L Lc o w₀ ℓ).1)
          ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ *ᵥ
          Pi.single j (Real.sqrt (w₀.2 j + γ j) : ℂ)) (cellEmb L o (screening_locPlane Lc b)) =
        localSol (8 * Lc) ℓ.1 E (fun i => δ + γ (cellEmb L o (sqPlane (8 * Lc) i)) +
          (if i = none then ℓ.2.2 else 0) +
          (if cellEmb L o (sqPlane (8 * Lc) i) ∈ Z then 1 else 0)) T ℓ.2.1 k b) ∧
      Tᵀ = T ∧ AbsorbsOn T 1 δ ∧
      δ ^ 2 * vecSq k ≤ Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * 4 ^ 2 *
        vecSq (Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ)) := by
    intro ℓ Z hℓ hZ T k hT hk
    have hZW : ∀ z ∈ Z, z ∈ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b) := by
      intro z hz
      obtain ⟨i, rfl⟩ := hZ z hz
      exact hWmem (Sum.inl i)
    have ha : ∀ z, 0 ≤ ((screening_place L Lc o w₀ ℓ).2 + γ +
        fun z => if z ∈ Z then (1 : ℝ) else 0) z := by
      intro z
      simp only [Pi.add_apply, hpl2]
      have h1 : 0 ≤ if z = o then ℓ.2.2 else w₀.2 z := by
        split_ifs with h
        · exact hℓ
        · exact hw₀ z h
      have h2 : (0 : ℝ) ≤ if z ∈ Z then 1 else 0 := by split_ifs <;> norm_num
      linarith [hγ z]
    have hv : ∀ z, z ∉ Finset.univ.image (fun b => cellEmb L o (screening_locPlane Lc b)) →
        (screening_place L Lc o w₀ ℓ).1 z = (screening_place L Lc o w₀ ℓ₀).1 z ∧
        ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then (1 : ℝ) else 0) z =
          ((screening_place L Lc o w₀ ℓ₀).2 + γ) z := by
      intro z hz
      refine ⟨by rw [screening_place_out o w₀ ℓ z hz, screening_place_out o w₀ ℓ₀ z hz], ?_⟩
      have hzZ : z ∉ Z := fun h => hz (hZW z h)
      simp only [Pi.add_apply, hpl2, hoW z hz, hzZ, ↓reduceIte, add_zero]
    obtain ⟨e1, e2⟩ := screening_sdata_congr (Lc := Lc) o E δ hv
    have hT' : ∀ q q', T q q' =
        scatArg (torusHam L (screening_place L Lc o w₀ ℓ).1)
          ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
          (cellEmb L o (screening_locPlane Lc (Sum.inr q)))
          (cellEmb L o (screening_locPlane Lc (Sum.inr q'))) -
          (if q = q' then ((ℓ.2.1 q : ℝ) : ℂ) else 0) -
        (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (screening_locPlane Lc b)}) =>
              scatArg (torusHam L (screening_place L Lc o w₀ ℓ).1)
                ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
                (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) *
          ((scatArg (torusHam L (screening_place L Lc o w₀ ℓ).1)
              ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E
                δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ)⁻¹ *
          (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (screening_locPlane Lc b)}) =>
              scatArg (torusHam L (screening_place L Lc o w₀ ℓ).1)
                ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
                (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e)ᵀ : Matrix _ _ ℂ) q q') := by
      intro q q'
      rw [hT q q', e1, e2]
      refine congrArg (fun t : ℂ => t - _) ?_
      have hq : ∀ q, cellEmb L o (screening_locPlane Lc (Sum.inr q)) ≠ o := by
        intro q h
        have := hinj (h.trans ho.symm)
        exact Sum.inr_ne_inl this
      have hqZ : ∀ q, cellEmb L o (screening_locPlane Lc (Sum.inr q)) ∉ Z := by
        intro q h
        obtain ⟨i, hi⟩ := hZ _ h
        exact Sum.inl_ne_inr (hinj hi)
      by_cases hqq : q = q'
      · subst hqq
        rw [screening_arg_apply, screening_arg_apply]
        simp only [↓reduceIte, Pi.add_apply, hpl2, hq, hqZ, add_zero,
          screening_place_loc hLc hL, Sum.elim_inr, hℓ₀, Pi.zero_apply]
        push_cast
        ring
      · simp only [hqq, ↓reduceIte, sub_zero]
        exact screening_arg_congr fun h => absurd (Sum.inr_injective (hinj h)) hqq
    have hk' : k = -((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (screening_locPlane Lc b)}) =>
              scatArg (torusHam L (screening_place L Lc o w₀ ℓ).1)
                ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
                (cellEmb L o (screening_locPlane Lc (Sum.inr q))) e) *ᵥ
          (((scatArg (torusHam L (screening_place L Lc o w₀ ℓ).1)
              ((screening_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E
                δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (screening_locPlane Lc b)} ℂ)⁻¹ *ᵥ
            fun e => Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ) e)) := by
      rw [hk, e1, e2]
    have hx : ∀ i, (screening_place L Lc o w₀ ℓ).1 (cellEmb L o (sqPlane (8 * Lc) i)) = ℓ.1 i :=
      fun i => screening_place_loc hLc hL o w₀ ℓ (Sum.inl i)
    have hD : ∀ i, ((screening_place L Lc o w₀ ℓ).2 + γ +
        fun z => if z ∈ Z then (1 : ℝ) else 0) (cellEmb L o (sqPlane (8 * Lc) i)) + δ =
        δ + γ (cellEmb L o (sqPlane (8 * Lc) i)) + (if i = none then ℓ.2.2 else 0) +
          (if cellEmb L o (sqPlane (8 * Lc) i) ∈ Z then 1 else 0) := by
      intro i
      simp only [Pi.add_apply, hpl2]
      rcases i with _ | i
      · have : cellEmb L o (sqPlane (8 * Lc) none) = o := ho
        simp only [this, ↓reduceIte]
        ring
      · have hne : cellEmb L o (sqPlane (8 * Lc) (some i)) ≠ o := by
          intro h
          have h' : cellEmb L o (screening_locPlane Lc (Sum.inl (some i))) =
              cellEmb L o (screening_locPlane Lc (Sum.inl none)) := h.trans ho.symm
          have := hinj h'
          simp at this
        simp only [hne, ↓reduceIte, hw₀' (some i) (by simp), reduceCtorEq]
        ring
    exact screening_local_sol hLc hL o _ _ ha E hδ ℓ.1 _ ℓ.2.1 hx hD _ hf T hT' k hk'
  obtain ⟨-, hTs, hTa, hkb⟩ := gen ℓ₀ ∅ le_rfl (by simp) _ _ (fun q q' => rfl) rfl
  refine ⟨_, _, hTs, hTa, ?_, fun ℓ Z hℓ hZ b => (gen ℓ Z hℓ hZ _ _ (fun q q' => rfl) rfl).1 b⟩
  have hx0 : 0 ≤ w₀.2 j + γ j := add_nonneg (hw₀ j hjo) (hγ j)
  have hv : vecSq (Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ)) =
      w₀.2 j + γ j := by
    unfold vecSq
    rw [Finset.sum_eq_single j (fun z _ hz => by simp [Pi.single_eq_of_ne hz])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp only [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt hx0
  rwa [hv] at hkb

end WindowSol

section CellIns

/-- The potential on `𝒟` is measurable jointly in the cell and the streets. -/
private theorem screening_sqPot_comp {α : Type*} [MeasurableSpace α] (Lc : ℕ)
    {y : α → CellCoord Lc} {g : α → SqIdx (8 * Lc) → ℝ} (hy : Measurable y)
    (hg : Measurable g) : Measurable fun a => sqPot Lc (y a) (g a) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun a => sqPot Lc (y a) (g a) i) = fun a => y a h.choose := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hy
  · have : (fun a => sqPot Lc (y a) (g a) i) = fun a => g a i := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hg

/-- The local data of a cell state and window streets are measurable in both. -/
private theorem screening_local_meas (Lc : ℕ) (σ : ℝ) :
    Measurable fun x : ((Bool × CellCoord Lc) × (ℝ × ℝ)) ×
        ((SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ)) =>
      screening_local Lc σ x.1 x.2 := by
  unfold screening_local
  refine Measurable.ite ?_ ?_ ?_
  · exact measurable_fst.fst.fst (measurableSet_singleton true)
  · exact (screening_sqPot_comp Lc ((density_rootShift_meas Lc).comp
      (measurable_fst.fst.snd.prodMk measurable_fst.snd.snd)) measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk (measurable_fst.snd.fst.const_mul σ))
  · exact (screening_sqPot_comp Lc measurable_fst.fst.snd measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk measurable_const)

/-- The restriction of a cell law `δ_b ⊗ W + δ_{¬b} ⊗ W'` to the branch `b`. -/
private theorem screening_restrict_branch {X : Type*} [MeasurableSpace X] (W W' : Measure X)
    [SFinite W] [SFinite W'] (b : Bool) :
    ((Measure.dirac b).prod W + (Measure.dirac (!b)).prod W').restrict {p | p.1 = b} =
      W.map (Prod.mk b) := by
  have hs : MeasurableSet {p : Bool × X | p.1 = b} :=
    measurable_fst (measurableSet_singleton b)
  rw [Measure.restrict_add, Measure.dirac_prod, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left hs,
    Measure.restrict_map measurable_prodMk_left hs]
  have h1 : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b} = Set.univ := by ext; simp
  have h2 : Prod.mk (!b) ⁻¹' {p : Bool × X | p.1 = b} = ∅ := by ext; simp
  rw [h1, h2, Measure.restrict_univ, Measure.restrict_empty, Measure.map_zero, add_zero]

/-- The exposed cell of `o` with i.i.d. window streets has, through `screening_local`, the
law `insertLaw` of §39.2.2. -/
private theorem screening_cell_ins {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ} {cc : CellChoice (cellSide M)}
    {st : Measure (ℝ × ℝ)} [IsProbabilityMeasure st]
    {F : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
      ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ g, F (screening_local (cellSide M) (markProb M) t g)
        ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
          (gaussLayer (80 * (8 * cellSide M) - 12) M)
        ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) st =
      ∫⁻ ℓ, F ℓ ∂insertLaw χ M D₁ D₂ Db cc st := by
  have : IsProbabilityMeasure (gaussLayer (80 * (8 * (cellSide M)) - 12) M) := by
    unfold gaussLayer; infer_instance
  have hloc := screening_local_meas (cellSide M) (markProb M)
  have hΦ : Measurable fun t => ∫⁻ g, F (screening_local (cellSide M) (markProb M) t g)
      ∂(Measure.pi fun _ : SqIdx (8 * (cellSide M)) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
        (gaussLayer (80 * (8 * (cellSide M)) - 12) M) :=
    (hF.comp hloc).lintegral_prod_right'
  set W₁ := volume.withDensity fun y : CellCoord (cellSide M) =>
    ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y) with hW₁
  set W₀ := volume.withDensity fun y : CellCoord (cellSide M) => ENNReal.ofReal (gaussDens M y -
    markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y) with hW₀
  have hstd : stdCellLaw χ M D₁ D₂ Db cc =
      (Measure.dirac true).prod W₁ + (Measure.dirac (!true)).prod W₀ := rfl
  have hstd' : stdCellLaw χ M D₁ D₂ Db cc =
      (Measure.dirac false).prod W₀ + (Measure.dirac (!false)).prod W₁ := by
    rw [hstd, add_comm]; rfl
  have hφ₁ : Measurable fun p : ((CellCoord (cellSide M) × (ℝ × ℝ)) ×
      ((SqIdx (8 * (cellSide M)) → ℝ) × (LayerIdx (80 * (8 * (cellSide M)) - 12) → ℝ))) =>
      (sqPot (cellSide M) (rootShift (cellSide M) p.1.2.2 p.1.1) p.2.1, p.2.2,
        markProb M * p.1.2.1) :=
    (screening_sqPot_comp (cellSide M) ((density_rootShift_meas (cellSide M)).comp
      (measurable_fst.fst.prodMk measurable_fst.snd.snd)) measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk (measurable_fst.snd.fst.const_mul _))
  have hφ₀ : Measurable fun p : CellCoord (cellSide M) ×
      ((SqIdx (8 * (cellSide M)) → ℝ) × (LayerIdx (80 * (8 * (cellSide M)) - 12) → ℝ)) =>
      (sqPot (cellSide M) p.1 p.2.1, p.2.2, (0 : ℝ)) :=
    (screening_sqPot_comp (cellSide M) measurable_fst measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk measurable_const)
  rw [cellStateLaw, lintegral_add_measure, insertLaw, lintegral_add_measure]
  congr 1
  · conv_lhs => rw [hstd, screening_restrict_branch]
    have hm : (W₁.map (Prod.mk true)).prod st = (W₁.prod st).map (Prod.map (Prod.mk true) id) := by
      rw [← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id, Measure.map_id]
    rw [hm, lintegral_map hΦ (measurable_prodMk_left.prodMap measurable_id),
      lintegral_map hF hφ₁]
    exact (lintegral_prod _ (hF.comp hφ₁).aemeasurable).symm
  · conv_lhs => rw [hstd', screening_restrict_branch]
    rw [Measure.prod_dirac, Measure.map_map measurable_prodMk_right
      measurable_prodMk_left, lintegral_map hΦ (measurable_prodMk_right.comp
      measurable_prodMk_left), lintegral_map hF hφ₀]
    exact (lintegral_prod _ (hF.comp hφ₀).aemeasurable).symm

/-- The local solution is measurable in the local data when the damping is. -/
private theorem screening_meas_lsol (Lc : ℕ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ)
    (D : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ → SqIdx (8 * Lc) → ℝ)
    (hD : ∀ i, Measurable fun ℓ => D ℓ i) (b : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12)) :
    Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ =>
      localSol (8 * Lc) ℓ.1 E (D ℓ) T ℓ.2.1 k b := by
  have hA : ∀ i j, Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) ×
      (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ => localMat (8 * Lc) ℓ.1 E (D ℓ) T ℓ.2.1 i j := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
        Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        have h1 : Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) ×
            (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ => ℓ.1 i := by fun_prop
        exact measurable_const.add ((Complex.measurable_ofReal.comp (h1.sub_const E)).sub
          (measurable_const.mul (Complex.measurable_ofReal.comp (hD i))))
      · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · simp only [localMat, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        have h1 : Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) ×
            (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ => ℓ.2.1 i := by fun_prop
        exact measurable_const.add (Complex.measurable_ofReal.comp h1)
      · exact measurable_const
  unfold localSol
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun b' _ => (screening_meas_inv hA b b').mul_const _

end CellIns

section BondIns

/-- The sites of `𝒟 ∪ ℬ` lie within `80 L_c + 1` of the centre. -/
private theorem screening_loc_near {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc) (o : Site L)
    (b : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12)) :
    torusDist (cellEmb L o (screening_locPlane Lc b)) o ≤ 80 * Lc + 1 := by
  refine (screening_near o _).trans ?_
  have hdist := screening_loc_dist Lc hLc
  rcases b with i | q
  · exact ((hdist.1 i).2).trans (by omega)
  · exact (hdist.2 q).2

/-- The insertion step of (39.13) (§39.3.4): under the exposed law, the mass on `B` of the
response with extra damping on `B` is at most `K E a_o |v_o|²` plus twice the error of (39.5),
given the conditional bound (39.5) at the centre `o`. -/
private theorem screening_bond_ins {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ} {cc : CellChoice (cellSide M)}
    (hLc : 1 ≤ cellSide M) {L : ℕ} [NeZero L] (hPL : candPeriod M ∣ L)
    (hL : 1000 * cellSide M ≤ L) (c₀ : Site L) (st : Measure (ℝ × ℝ)) [IsProbabilityMeasure st]
    (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z ∧ γ z ≤ 1) (j o : Site L)
    (ho : o ∈ candSet L (candPeriod M) c₀) (hoj : 150 * cellSide M ≤ torusDist o j)
    (B : Finset (Site L)) (hB : ∀ z ∈ B, torusDist z o ≤ 60 * cellSide M) (K : ℝ)
    (hins : ∀ X : Finset (SqIdx (8 * cellSide M)),
      (∀ i ∈ X, planeDist (sqPlane _ i) 0 ≤ 60 * cellSide M) →
      ∀ T : Matrix (LayerIdx (80 * (8 * cellSide M) - 12))
        (LayerIdx (80 * (8 * cellSide M) - 12)) ℂ, Tᵀ = T →
      AbsorbsOn T 1 ((L : ℝ) ^ (-(300 : ℝ))) →
      ∀ k : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ,
        ∫⁻ w, ENNReal.ofReal (∑ i ∈ X, ‖localSol (8 * cellSide M) w.1 cc.E
            (fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
              (if i = none then w.2.2 else 0) + (if i ∈ X then 1 else 0)) T w.2.1 k
              (Sum.inl i)‖ ^ 2) ∂insertLaw χ M D₁ D₂ Db cc st ≤
          ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2.2 * ‖localSol (8 * cellSide M) w.1 cc.E
              (fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
                (if i = none then w.2.2 else 0)) T w.2.1 k (Sum.inl none)‖ ^ 2)
              ∂insertLaw χ M D₁ D₂ Db cc st +
          ENNReal.ofReal ((L : ℝ) ^ (-(1000 : ℝ)) * vecSq k))
    (hμ2 : stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) Set.univ ≤ 2) :
    ∫⁻ w, Set.indicator {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1}
        (fun w => ENNReal.ofReal (∑ z ∈ B, ‖(scatResolvent (torusHam L w.1)
          (w.2 + γ + fun z => if z ∈ B then 1 else 0) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2)) w
        ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) ≤
      ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2 o * ‖(scatResolvent (torusHam L w.1)
          (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2)
        ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) +
      2 * ENNReal.ofReal ((L : ℝ) ^ (-(1000 : ℝ)) *
        (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 * 2 /
          ((L : ℝ) ^ (-(300 : ℝ))) ^ 2)) := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hδ : (0 : ℝ) < (L : ℝ) ^ (-(300 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hP : candPeriod M = 100 * cellSide M := rfl
  have hP90 : 90 * cellSide M + 3 ≤ candPeriod M := by rw [hP]; omega
  have hPL' : 0 < candPeriod M := by rw [hP]; omega
  have hL' : 20 * (8 * cellSide M + 1) + 3 ≤ L := by omega
  have hinj := screening_locEmb_inj hLc hL' o
  have ho_emb : cellEmb L o (screening_locPlane (cellSide M) (Sum.inl none)) = o := by
    simp [screening_locPlane, sqPlane, cellEmb]
  have hjw : ∀ b, cellEmb L o (screening_locPlane (cellSide M) b) ≠ j := by
    intro b h
    have h1 := screening_loc_near hLc o b
    rw [h, screening_dist_comm] at h1
    omega
  have hjo : j ≠ o := fun h => hjw (Sum.inl none) (ho_emb.trans h.symm)
  -- measurability
  set m := cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) st with hm
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by unfold stdCellLaw cellLaw; infer_instance
  have : SigmaFinite m := by rw [hm]; unfold cellStateLaw; infer_instance
  have hem := exposedMap_measurable L (cellSide M) (candPeriod M) c₀ (markProb M)
  have hGset : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} := by
    have : {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} =
        ⋂ z, {w | 0 ≤ w.2 z ∧ w.2 z ≤ 1} := by ext; simp
    rw [this]
    have hz : ∀ z, Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z := fun z =>
      (measurable_pi_apply z).comp measurable_snd
    exact MeasurableSet.iInter fun z => (measurableSet_le measurable_const (hz z)).inter
      (measurableSet_le (hz z) measurable_const)
  have hHg : Measurable (Set.indicator {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} (fun w => ENNReal.ofReal (∑ z ∈ B,
        ‖(scatResolvent (torusHam L w.1) (w.2 + γ + fun z => if z ∈ B then 1 else 0) cc.E
          ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2))) := by
    refine Measurable.indicator ?_ hGset
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun z _ => ?_)
    have := screening_meas_vec (γ + fun z => if z ∈ B then (1 : ℝ) else 0) γ cc.E
      ((L : ℝ) ^ (-(300 : ℝ))) j z
    simp only [← add_assoc] at this
    exact this.norm.pow_const 2
  have hH' : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => ENNReal.ofReal (w.2 o *
      ‖(scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply o).comp measurable_snd).mul
      ((screening_meas_vec γ γ cc.E _ j o).norm.pow_const 2))
  -- the mass of one cell
  set a := m Set.univ with ha
  set n := Fintype.card (candSet L (candPeriod M) c₀) with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨⟨o, ho⟩⟩
  have hmass : (((Measure.pi fun _ : candSet L (candPeriod M) c₀ => m).prod
      (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))) Set.univ) = a ^ n := by
    rw [← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹)),
      mul_one, ← Set.pi_univ, Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  have hμu : stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) Set.univ = a ^ n := by
    rw [← hmass]
    exact Measure.map_apply hem MeasurableSet.univ
  have han : a ^ n ≤ 2 := hμu ▸ hμ2
  have hatop : a ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_pow (by omega)] at han
    exact absurd han (by simp)
  have hpow : a ^ (n - 1) ≤ 2 := by
    by_cases ha1 : a ≤ 1
    · exact (pow_le_one₀ zero_le ha1).trans (by norm_num)
    · exact (pow_le_pow_right₀ (le_of_lt (not_le.1 ha1)) (Nat.sub_le n 1)).trans han
  set e₀ : ℝ := (L : ℝ) ^ (-(1000 : ℝ)) *
    (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 * 2 /
      ((L : ℝ) ^ (-(300 : ℝ))) ^ 2) with he₀
  set E₁ : ℝ≥0∞ := ENNReal.ofReal e₀ * a⁻¹ with hE₁
  have hE₁a : E₁ * a ^ n ≤ 2 * ENNReal.ofReal e₀ := by
    by_cases ha0 : a = 0
    · rw [ha0, zero_pow (by omega), mul_zero]; exact zero_le
    · have : a ^ n = a * a ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this, hE₁, mul_assoc, ← mul_assoc a⁻¹, ENNReal.inv_mul_cancel ha0 hatop, one_mul,
        mul_comm]
      gcongr
  -- the comparison in the cell of `o` and the window streets
  set Hg : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞ := Set.indicator {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} (fun w => ENNReal.ofReal (∑ z ∈ B,
        ‖(scatResolvent (torusHam L w.1) (w.2 + γ + fun z => if z ∈ B then 1 else 0) cc.E
          ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2))
    with hHgdef
  set Hp : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (w.2 o *
      ‖(scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2) with hHpdef
  rw [show stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) =
    ((Measure.pi fun _ : candSet L (candPeriod M) c₀ => m).prod
      (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)) from rfl,
    lintegral_map hHg hem, lintegral_map hH' hem]
  refine (screening_dm_le m (gaussianReal 0 (Real.toNNReal M⁻¹)) ⟨o, ho⟩
    (Finset.univ.image fun b => cellEmb L o (screening_locPlane (cellSide M) b))
    (H := fun p => Hg (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M) p))
    (H' := fun p => ENNReal.ofReal K *
      Hp (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M) p) + E₁)
    (hHg.comp hem) (((hH'.comp hem).const_mul (ENNReal.ofReal K)).add measurable_const)
    ?_).trans ?_
  · intro c s
    set w₀ := exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M) (c, s) with hw₀def
    have hwin := fun t y => screening_em_window (L := L) hLc hP90 hPL hL' (markProb M)
      (⟨o, ho⟩ : candSet L (candPeriod M) c₀) c s t y
    by_cases ha0 : a = 0
    · have hm0 : m = 0 := Measure.measure_univ_eq_zero.1 ha0
      rw [hm0, lintegral_zero_measure]
      exact zero_le
    by_cases hext : ∀ z, z ≠ o → 0 ≤ w₀.2 z ∧ w₀.2 z ≤ 1
    swap
    · obtain ⟨z, hzo, hz⟩ : ∃ z, z ≠ o ∧ ¬ (0 ≤ w₀.2 z ∧ w₀.2 z ≤ 1) := by
        by_contra h
        exact hext fun z hzo => by_contra fun h' => h ⟨z, hzo, h'⟩
      have h0 : ∀ t y, Hg (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)
          (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (screening_locPlane (cellSide M) b)) y)) =
            0 := by
        intro t y
        rw [hwin t y, hHgdef]
        refine Set.indicator_of_notMem (fun hg => hz ?_) _
        have := hg z
        simpa [screening_place, hzo] using this
      simp only [h0, lintegral_const, zero_mul]
      exact zero_le
    -- the exterior data
    have hw₀' : ∀ i, i ≠ none → w₀.2 (cellEmb L o (sqPlane (8 * cellSide M) i)) = 0 := by
      intro i hi
      have hne : cellEmb L o (sqPlane (8 * cellSide M) i) ≠ o := by
        intro h
        have h' : cellEmb L o (screening_locPlane (cellSide M) (Sum.inl i)) =
            cellEmb L o (screening_locPlane (cellSide M) (Sum.inl none)) := h.trans ho_emb.symm
        exact hi (Sum.inl_injective (hinj h'))
      have hnc : cellEmb L o (sqPlane (8 * cellSide M) i) ∉ candSet L (candPeriod M) c₀ := by
        intro hc
        have h1 := screening_cand_sep hPL' hPL hc ho hne
        have h2 : torusDist (cellEmb L o (sqPlane (8 * cellSide M) i)) o ≤ 80 * cellSide M + 1 :=
          screening_loc_near hLc o (Sum.inl i)
        rw [hP] at h1
        omega
      simp [hw₀def, exposedMap, hnc]
    obtain ⟨T, k, hTs, hTa, hkb, hsol⟩ := screening_window_sol hLc hL' o w₀ γ
      (fun z => (hγ z).1) (fun z hz => (hext z hz).1) hw₀' cc.E hδ j hjw
    set X : Finset (SqIdx (8 * cellSide M)) :=
      Finset.univ.filter fun i => cellEmb L o (sqPlane (8 * cellSide M) i) ∈ B with hXdef
    have hZB : ∀ z ∈ B, ∃ i, cellEmb L o (sqPlane (8 * cellSide M) i) = z := fun z hz => by
      obtain ⟨i, hi, -⟩ := screening_win_rep hLc o z (hB z hz)
      exact ⟨i, hi⟩
    have hX : ∀ i ∈ X, planeDist (sqPlane _ i) 0 ≤ 60 * cellSide M := by
      intro i hi
      have hiB := (Finset.mem_filter.1 hi).2
      obtain ⟨i', hi', hd⟩ := screening_win_rep hLc o _ (hB _ hiB)
      have : i' = i := Sum.inl_injective (@hinj (Sum.inl i') (Sum.inl i) hi')
      subst this
      rw [hd]; exact hB _ hiB
    have hBX : B = X.image fun i => cellEmb L o (sqPlane (8 * cellSide M) i) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi⟩ := hZB z hz
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ hz⟩, hi⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hi).2
    have hsumB : ∀ f : Site L → ℝ, ∑ z ∈ B, f z =
        ∑ i ∈ X, f (cellEmb L o (sqPlane (8 * cellSide M) i)) := by
      intro f
      rw [hBX, Finset.sum_image (g := fun i => cellEmb L o (sqPlane (8 * cellSide M) i))
        fun i _ i' _ h => Sum.inl_injective (@hinj (Sum.inl i) (Sum.inl i') h)]
    have hsrc : ∀ ℓ : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)
        × ℝ, ((screening_place L (cellSide M) o w₀ ℓ).2 + γ) j = w₀.2 j + γ j := fun ℓ => by
      simp [screening_place, hjo]
    have hpo : ∀ ℓ : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)
        × ℝ, (screening_place L (cellSide M) o w₀ ℓ).2 o = ℓ.2.2 := fun ℓ => by
      simp [screening_place]
    have hins' := hins X hX T hTs hTa k
    set FX : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
        ℝ≥0∞ := fun w => ENNReal.ofReal (∑ i ∈ X, ‖localSol (8 * cellSide M) w.1 cc.E
          (fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then w.2.2 else 0) + (if i ∈ X then 1 else 0)) T w.2.1 k
            (Sum.inl i)‖ ^ 2) with hFXdef
    set F' : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
        ℝ≥0∞ := fun w => ENNReal.ofReal (w.2.2 * ‖localSol (8 * cellSide M) w.1 cc.E
          (fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then w.2.2 else 0)) T w.2.1 k (Sum.inl none)‖ ^ 2) with hF'def
    have hins'' : ∫⁻ w, FX w ∂insertLaw χ M D₁ D₂ Db cc st ≤
        ENNReal.ofReal K * ∫⁻ w, F' w ∂insertLaw χ M D₁ D₂ Db cc st +
          ENNReal.ofReal ((L : ℝ) ^ (-(1000 : ℝ)) * vecSq k) := hins'
    have hFX : Measurable FX := by
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => ?_)
      refine (screening_meas_lsol (cellSide M) cc.E T k _ (fun i => ?_)
        (Sum.inl i)).norm.pow_const 2
      split_ifs <;> fun_prop
    have hF' : Measurable F' := by
      refine ENNReal.measurable_ofReal.comp ((measurable_snd.snd).mul ?_)
      refine (screening_meas_lsol (cellSide M) cc.E T k _ (fun i => ?_)
        (Sum.inl none)).norm.pow_const 2
      split_ifs <;> fun_prop
    -- the pointwise comparisons
    have ptw1 : ∀ ℓ, Hg (screening_place L (cellSide M) o w₀ ℓ) ≤ FX ℓ := by
      intro ℓ
      by_cases hℓ : 0 ≤ ℓ.2.2
      · rw [hHgdef]
        refine (Set.indicator_le_self _ _ _).trans (le_of_eq ?_)
        rw [hFXdef]
        dsimp only
        congr 1
        rw [hsumB]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := hsol ℓ B hℓ hZB (Sum.inl i)
        have eD : (fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) +
            (if cellEmb L o (sqPlane (8 * cellSide M) i) ∈ B then 1 else 0)) =
            fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) + (if i ∈ X then 1 else 0) := by
          funext i
          simp [hXdef]
        rw [eD] at h
        rw [hsrc ℓ]
        exact congrArg (fun u => ‖u‖ ^ 2) h
      · rw [hHgdef]
        refine (le_of_eq (Set.indicator_of_notMem (fun hg => hℓ ?_) _)).trans zero_le
        have := (hg o).1
        rwa [hpo] at this
    have ptw2 : ∀ ℓ, F' ℓ ≤ Hp (screening_place L (cellSide M) o w₀ ℓ) := by
      intro ℓ
      by_cases hℓ : 0 ≤ ℓ.2.2
      · refine le_of_eq ?_
        have h := hsol ℓ ∅ hℓ (by simp) (Sum.inl none)
        have e1 : (screening_place L (cellSide M) o w₀ ℓ).2 + γ +
            (fun z => if z ∈ (∅ : Finset (Site L)) then (1 : ℝ) else 0) =
            (screening_place L (cellSide M) o w₀ ℓ).2 + γ := by
          funext z; simp
        have eD : (fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) +
            (if cellEmb L o (sqPlane (8 * cellSide M) i) ∈ (∅ : Finset (Site L)) then 1 else 0)) =
            fun i => (L : ℝ) ^ (-(300 : ℝ)) + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) := by
          funext i; simp
        rw [e1, eD, ho_emb] at h
        rw [hHpdef, hF'def]
        dsimp only
        rw [hpo, hsrc ℓ, h]
      · rw [hF'def]
        dsimp only
        rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hℓ)
          (sq_nonneg _))]
        exact zero_le
    -- the window integrals
    have hwinI : ∀ (G : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞) t,
        ∫⁻ y, G (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)
          (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (screening_locPlane (cellSide M) b)) y))
          ∂Measure.pi (fun _ : ↥(Finset.univ.image
            fun b => cellEmb L o (screening_locPlane (cellSide M) b)) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)) =
        ∫⁻ p, G (screening_place L (cellSide M) o w₀
            (screening_local (cellSide M) (markProb M) t p))
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod
              (gaussLayer (80 * (8 * cellSide M) - 12) M) := by
      intro G t
      rw [lintegral_congr fun y => congrArg G (hwin t y)]
      exact screening_pi_window _ hinj (fun p => G (screening_place L (cellSide M) o w₀
        (screening_local (cellSide M) (markProb M) t p)))
    have hE₁a' : E₁ * a = ENNReal.ofReal e₀ := by
      rw [hE₁, mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, mul_one]
    have hvk : (L : ℝ) ^ (-(1000 : ℝ)) * vecSq k ≤ e₀ := by
      rw [he₀]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL0.le _)
      rw [le_div_iff₀ (pow_pos hδ 2), mul_comm]
      refine hkb.trans ?_
      have hj1 : w₀.2 j + γ j ≤ 2 := by linarith [(hext j hjo).2, (hγ j).2]
      gcongr
    calc ∫⁻ t, ∫⁻ y, Hg (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)
          (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (screening_locPlane (cellSide M) b)) y))
          ∂Measure.pi (fun _ : ↥(Finset.univ.image
            fun b => cellEmb L o (screening_locPlane (cellSide M) b)) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)) ∂m
        = ∫⁻ t, ∫⁻ p, Hg (screening_place L (cellSide M) o w₀
            (screening_local (cellSide M) (markProb M) t p))
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussLayer (80 * (8 * cellSide M) - 12) M)
            ∂m := lintegral_congr fun t => hwinI Hg t
      _ ≤ ∫⁻ t, ∫⁻ p, FX (screening_local (cellSide M) (markProb M) t p)
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussLayer (80 * (8 * cellSide M) - 12) M)
            ∂m := lintegral_mono fun t => lintegral_mono fun p => ptw1 _
      _ = ∫⁻ ℓ, FX ℓ ∂insertLaw χ M D₁ D₂ Db cc st := screening_cell_ins hFX
      _ ≤ ENNReal.ofReal K * ∫⁻ w, F' w ∂insertLaw χ M D₁ D₂ Db cc st +
          ENNReal.ofReal ((L : ℝ) ^ (-(1000 : ℝ)) * vecSq k) := hins''
      _ ≤ ENNReal.ofReal K * ∫⁻ t, ∫⁻ p, Hp (screening_place L (cellSide M) o w₀
            (screening_local (cellSide M) (markProb M) t p))
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussLayer (80 * (8 * cellSide M) - 12) M)
            ∂m + E₁ * a := by
        rw [← screening_cell_ins hF', hE₁a']
        gcongr with t p
        exact ptw2 _
      _ = ∫⁻ t, ∫⁻ y, (ENNReal.ofReal K * Hp (exposedMap L (cellSide M) (candPeriod M) c₀
            (markProb M) (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (screening_locPlane (cellSide M) b)) y)) + E₁)
          ∂Measure.pi (fun _ : ↥(Finset.univ.image
            fun b => cellEmb L o (screening_locPlane (cellSide M) b)) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)) ∂m := by
        have hR : ∀ t, ∫⁻ y, (ENNReal.ofReal K * Hp (exposedMap L (cellSide M) (candPeriod M) c₀
            (markProb M) (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (screening_locPlane (cellSide M) b)) y)) + E₁)
            ∂Measure.pi (fun _ : ↥(Finset.univ.image
              fun b => cellEmb L o (screening_locPlane (cellSide M) b)) =>
                gaussianReal 0 (Real.toNNReal M⁻¹)) =
            ENNReal.ofReal K * ∫⁻ p, Hp (screening_place L (cellSide M) o w₀
              (screening_local (cellSide M) (markProb M) t p))
            ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)).prod
                (gaussLayer (80 * (8 * cellSide M) - 12) M) + E₁ := by
          intro t
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const, measure_univ, mul_one, hwinI Hp t]
        rw [lintegral_congr hR, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, hmass]
  gcongr

/-- `K Mⁿ ≤ e^{εT/2}` for large `M`, `T = M^{1 - 5·10⁻⁹}`. -/
private theorem screening_poly_exp' (ε K : ℝ) (n : ℕ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → K * M ^ n ≤ Real.exp (ε * transP M / 2) := by
  refine ⟨max 1 (K * (Nat.factorial (2 * n + 2) : ℝ) / (ε / 2) ^ (2 * n + 2)), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_of_max_le_left hM
  have hMK : K * (Nat.factorial (2 * n + 2) : ℝ) / (ε / 2) ^ (2 * n + 2) ≤ M :=
    le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have hsq : Real.sqrt M ≤ transP M := by
    rw [transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hy : ε * Real.sqrt M / 2 ≤ ε * transP M / 2 := by gcongr
  have hy0 : 0 ≤ ε * Real.sqrt M / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy0 (2 * n + 2)
  have h10 : (ε * Real.sqrt M / 2) ^ (2 * n + 2) = (ε / 2) ^ (2 * n + 2) * M ^ (n + 1) := by
    have : Real.sqrt M ^ (2 * n + 2) = M ^ (n + 1) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, Real.sq_sqrt hM0.le]
    rw [show ε * Real.sqrt M / 2 = ε / 2 * Real.sqrt M by ring, mul_pow, this]
  rw [h10] at h1
  have hf : (0 : ℝ) < (Nat.factorial (2 * n + 2) : ℝ) := by positivity
  have he : (0 : ℝ) < (ε / 2) ^ (2 * n + 2) := by positivity
  have h2 : K * (Nat.factorial (2 * n + 2) : ℝ) ≤ (ε / 2) ^ (2 * n + 2) * M := by
    rw [div_le_iff₀ he] at hMK; linarith
  have h3 : K * M ^ n ≤ (ε / 2) ^ (2 * n + 2) * M ^ (n + 1) /
      (Nat.factorial (2 * n + 2) : ℝ) := by
    rw [le_div_iff₀ hf]
    have hMn : 0 ≤ M ^ n := by positivity
    calc K * M ^ n * (Nat.factorial (2 * n + 2) : ℝ) =
        (K * (Nat.factorial (2 * n + 2) : ℝ)) * M ^ n := by ring
      _ ≤ ((ε / 2) ^ (2 * n + 2) * M) * M ^ n := mul_le_mul_of_nonneg_right h2 hMn
      _ = (ε / 2) ^ (2 * n + 2) * M ^ (n + 1) := by ring
  exact h3.trans (h1.trans (Real.exp_le_exp.2 hy))

/-- The error of (39.13): with `δ = L^{-300}`, `|ℬ| ≤ L`, `M ≤ L⁵`
and `64·301⁸ C ≤ L`, `C M⁴ (1 + 300 log L)⁸ · 2 L^{-1000} · 32 |ℬ| δ⁻² ≤ L^{-98}`. -/
private theorem screening_bond_err {C M L c : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M) (hML : M ≤ L ^ 5)
    (hL : 1000 ≤ L) (hCL : 64 * 301 ^ 8 * C ≤ L) (hc0 : 0 ≤ c) (hc : c ≤ L) :
    C * M ^ 4 * (1 + 300 * Real.log L) ^ 8 *
      (2 * (L ^ (-(1000 : ℝ)) * (c * 4 ^ 2 * 2 / (L ^ (-(300 : ℝ))) ^ 2))) ≤
        L ^ (-(98 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hX : 1 + 300 * Real.log L ≤ 301 * L := by linarith
  have hM4 : M ^ 4 ≤ L ^ 20 := by
    calc M ^ 4 ≤ (L ^ 5) ^ 4 := pow_le_pow_left₀ (by linarith) hML 4
      _ = L ^ 20 := by ring
  have e1 : L ^ (-(1000 : ℝ)) * (c * 4 ^ 2 * 2 / (L ^ (-(300 : ℝ))) ^ 2) =
      32 * c * L ^ (-(400 : ℝ)) := by
    have : (L ^ (-(300 : ℝ))) ^ 2 = L ^ (-(600 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    rw [this, div_eq_mul_inv, ← Real.rpow_neg hL0.le]
    have h2 : L ^ (-(1000 : ℝ)) * L ^ (-(-(600 : ℝ))) = L ^ (-(400 : ℝ)) := by
      rw [← Real.rpow_add hL0]; norm_num
    calc L ^ (-(1000 : ℝ)) * (c * 4 ^ 2 * 2 * L ^ (-(-(600 : ℝ)))) =
        32 * c * (L ^ (-(1000 : ℝ)) * L ^ (-(-(600 : ℝ)))) := by ring
      _ = 32 * c * L ^ (-(400 : ℝ)) := by rw [h2]
  rw [e1]
  have h400 : 0 ≤ L ^ (-(400 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hpow : L ^ 20 * L ^ 8 * L * L ^ (-(400 : ℝ)) = L ^ (-(371 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hL0,
      ← Real.rpow_add_one hL0.ne', ← Real.rpow_add hL0]
    norm_num
  calc C * M ^ 4 * (1 + 300 * Real.log L) ^ 8 * (2 * (32 * c * L ^ (-(400 : ℝ)))) ≤
      C * L ^ 20 * (301 * L) ^ 8 * (2 * (32 * L * L ^ (-(400 : ℝ)))) := by
        gcongr
    _ = 64 * 301 ^ 8 * C * (L ^ 20 * L ^ 8 * L * L ^ (-(400 : ℝ))) := by ring
    _ = 64 * 301 ^ 8 * C * L ^ (-(371 : ℝ)) := by rw [hpow]
    _ ≤ L * L ^ (-(371 : ℝ)) := by gcongr
    _ = L ^ (-(370 : ℝ)) := by
        rw [← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
    _ ≤ L ^ (-(98 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)

/-- The current is bounded by `1/δ`: `|Im(v̄_x v_y)| ≤ δ⁻¹` for the response to `√a_j e_j`. -/
private theorem screening_im_le {N : ℕ} [NeZero N] (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (j x y : Site N) :
    |(star ((scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) x) *
      (scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) y).im| ≤
        1 / δ := by
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ) with hu
  have h := screening_absorb_le v a ha E hδ j
  rw [← hu] at h
  have hz : ∀ z, ‖u z‖ ^ 2 ≤ 1 / δ := by
    intro z
    have h1 := Finset.single_le_sum (f := fun z => (a z + δ) * ‖u z‖ ^ 2)
      (fun z _ => mul_nonneg (by linarith [ha z]) (sq_nonneg _)) (Finset.mem_univ z)
    rw [le_div_iff₀ hδ]
    nlinarith [ha z, sq_nonneg ‖u z‖]
  calc |(star (u x) * u y).im| ≤ ‖star (u x) * u y‖ := Complex.abs_im_le_norm _
    _ = ‖u x‖ * ‖u y‖ := by rw [norm_mul, norm_star]
    _ ≤ (‖u x‖ ^ 2 + ‖u y‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u x‖ - ‖u y‖)]
    _ ≤ (1 / δ + 1 / δ) / 2 := by gcongr <;> exact hz _
    _ = 1 / δ := by ring

/-- `ofReal ∫ g ≤ ∫⁻ ofReal g` for nonnegative `g`. -/
private theorem screening_ofReal_int_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  calc ENNReal.ofReal (∫ x, g x ∂μ) ≤ ‖∫ x, g x ∂μ‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x, ‖g x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm g
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := lintegral_congr fun x => by
        rw [← ofReal_norm, Real.norm_of_nonneg (hg x)]

end BondIns

/-- (39.13): for a bond between adjacent tiles and the centre `o` of an incident tile at
tile distance at least `2` from the input,
`E |Im(v̄_x v_y)| ≤ e^{εP}/q E a_o |v_o|² + L^{-98}`, `δ = L^{-300}`, `q = p σ E t`. -/
theorem cut_bond {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db A : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (hA : 0 < A) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ (L : ℕ) [NeZero L], candPeriod M ∣ L →
      1000 * cellSide M ≤ L → Real.log L ≤ M ^ A → ∀ (c₀ : Site L) (st : Measure (ℝ × ℝ)),
      IsProbabilityMeasure st → (∀ᵐ p ∂st, 0 ≤ p.1 ∧ p.1 ≤ 1) → 0 < ∫ p, p.1 ∂st →
      (∫ p, p.1 ∂st) / 2 ≤ ∫ p, (if |p.2| ≤ 1 then p.1 else 0) ∂st →
      ∀ γ : Site L → ℝ, (∀ z, 0 ≤ γ z ∧ γ z ≤ 1) →
      (∀ z o, o ∈ candSet L (candPeriod M) c₀ → torusDist z o ≤ 10 * cellSide M + 1 → γ z = 0) →
      ∀ j x y o : Site L, (y = x + (1, 0) ∨ y = x + (0, 1)) →
      tileCoord L (candPeriod M) c₀ x ≠ tileCoord L (candPeriod M) c₀ y →
      o ∈ candSet L (candPeriod M) c₀ →
      (tileCoord L (candPeriod M) c₀ o = tileCoord L (candPeriod M) c₀ x ∨
        tileCoord L (candPeriod M) c₀ o = tileCoord L (candPeriod M) c₀ y) →
      2 ≤ tileDist L (candPeriod M) c₀ o j →
        ∫⁻ w, ENNReal.ofReal |(star ((scatResolvent (torusHam L w.1) (w.2 + γ) cc.E
              ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
            (scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
              Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im|
            ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) ≤
          ENNReal.ofReal (Real.exp (ε * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st)) *
            ∫⁻ w, ENNReal.ofReal (w.2 o * ‖(scatResolvent (torusHam L w.1) (w.2 + γ) cc.E
              ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2)
              ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) +
          ENNReal.ofReal ((L : ℝ) ^ (-(98 : ℝ))) := by
  intro ε hε
  obtain ⟨C₈, hC₈, h8⟩ := eight_site
  obtain ⟨M₁, hM₁⟩ := insertion hχ κ C₀ C c D₁ D₂ Db A 300 1000 hκ hC₀ hC hc hD₁ hD₂ hDb hA
    (by norm_num) (by norm_num) (ε / 2) (by positivity)
  obtain ⟨M₂, hdom⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₃, hpoly⟩ := screening_poly_exp' ε (C₈ * 301 ^ 8) (4 + 8 * ⌈A⌉₊) hε
  refine ⟨max (max M₁ M₂) (max M₃ (max ((64 * 301 ^ 8 * C₈) ^ 5) 1)),
    fun M hM cc hadm L _ hPL hLc hlog c₀ st hst hst01 hmean hhalf γ hγ hγ0 j x y o hy hxy ho
      hot hj => ?_⟩
  have hM1' : M₁ ≤ M := le_trans (le_max_left _ _) (le_of_max_le_left hM)
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_of_max_le_left hM)
  have hM3 : M₃ ≤ M := le_trans (le_max_left _ _) (le_of_max_le_right hM)
  have hM4 : (64 * 301 ^ 8 * C₈) ^ 5 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hM))
  have hM1 : 1 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hM))
  have hM0 : 0 < M := by linarith
  have hcell : 1 ≤ cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hP : candPeriod M = 100 * cellSide M := rfl
  have hP0 : 0 < candPeriod M := by rw [hP]; omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1000 : (1000 : ℝ) ≤ L := by
    have : (1000 : ℝ) * cellSide M ≤ L := by exact_mod_cast hLc
    have h1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hcell
    nlinarith
  have hML : M ≤ (L : ℝ) ^ 5 := by
    have h1 : M ^ (1 / 5 : ℝ) ≤ cellSide M := Nat.le_ceil _
    have h2 : (cellSide M : ℝ) ≤ L := by
      have : cellSide M ≤ L := by omega
      exact_mod_cast this
    have h3 : (M ^ (1 / 5 : ℝ)) ^ 5 = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    rw [← h3]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) (h1.trans h2) 5
  have hCL : 64 * 301 ^ 8 * C₈ ≤ (L : ℝ) := by
    have h0 : 0 ≤ 64 * 301 ^ 8 * C₈ := by positivity
    have h1 : 64 * 301 ^ 8 * C₈ ≤ M ^ (1 / 5 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hM4 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num,
        Real.rpow_one] at this
    have h2 : M ^ (1 / 5 : ℝ) ≤ cellSide M := Nat.le_ceil _
    have h3 : (cellSide M : ℝ) ≤ L := by
      have : cellSide M ≤ L := by omega
      exact_mod_cast this
    linarith
  -- geometry of the bond
  have hoj : 150 * cellSide M ≤ torusDist o j := by
    have h1 := screening_cand_far hP0 hPL ho j
    have h2 : candPeriod M * 2 ≤ candPeriod M * tileDist L (candPeriod M) c₀ o j :=
      Nat.mul_le_mul_left _ hj
    rw [hP] at h1 h2
    omega
  have hbt := fun z (hz : z ∈ bondNbhd L x y) =>
    screening_bnd_tile (c₀ := c₀) hcell hPL hy hxy ho hot hz
  have hB60 : ∀ z ∈ bondNbhd L x y, torusDist z o ≤ 60 * cellSide M :=
    fun z hz => (hbt z hz).1.trans (by omega)
  have hBslot : ∀ z ∈ bondNbhd L x y, ¬ ∃ p : candSet L (candPeriod M) c₀ ×
      CellSlot (cellSide M), cellEmb L (p.1 : Site L) (slotPlane (cellSide M) p.2) = z := by
    rintro z hz ⟨p, hp⟩
    have h1 := (hbt z hz).2 p.1 p.1.property
    have h2 := screening_slot_near (L := L) hcell (p.1 : Site L) p.2
    rw [hp] at h2
    omega
  have hBcand : ∀ z ∈ bondNbhd L x y, z ∉ candSet L (candPeriod M) c₀ := by
    intro z hz hc
    have h1 := (hbt z hz).2 z hc
    have h2 : torusDist z z = 0 := by simp [torusDist, cyclicDist]
    omega
  have hjB : j ∉ bondNbhd L x y := by
    intro h
    have h1 := (hbt j h).1
    rw [screening_dist_comm] at h1
    omega
  -- the law
  have hT : 0 ≤ transP M := by rw [transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hσ1 : markProb M ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hT)
  obtain ⟨-, hdomx⟩ := hdom M hM2 cc hadm L hPL c₀ (fun _ => st) (fun _ => hst)
  have hμ2 : stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) Set.univ ≤ 2 := by
    obtain ⟨ν, hνf, hν, hle⟩ := hdomx j
    refine (hle Set.univ).trans ?_
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := gaussianReal (0 : ℝ) (Real.toNNReal M⁻¹)), mul_one]
    exact hν.trans (by norm_num)
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have hm : SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) st) := by
    unfold cellStateLaw; infer_instance
  have hae := screening_ae_str (P := candPeriod M) c₀ M (markProb M) hσ0.le hσ1
    (stdCellLaw χ M D₁ D₂ Db cc) st hst01
  have hem := exposedMap_measurable L (cellSide M) (candPeriod M) c₀ (markProb M)
  set Gs : Set ((Site L → ℝ) × (Site L → ℝ)) := {w | (∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1) ∧
    ∀ z ∈ bondNbhd L x y, w.2 z = 0} with hGs
  have hw2 : ∀ z, Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z := fun z =>
    (measurable_pi_apply z).comp measurable_snd
  have hGsm : MeasurableSet Gs := by
    have : Gs = (⋂ z, {w : (Site L → ℝ) × (Site L → ℝ) | 0 ≤ w.2 z ∧ w.2 z ≤ 1}) ∩
        ⋂ z ∈ bondNbhd L x y, {w | w.2 z = 0} := by
      ext w; simp [hGs]
    rw [this]
    refine (MeasurableSet.iInter fun z => (measurableSet_le measurable_const (hw2 z)).inter
      (measurableSet_le (hw2 z) measurable_const)).inter ?_
    exact MeasurableSet.biInter (Set.toFinite _).countable fun z _ =>
      measurableSet_eq_fun (hw2 z) measurable_const
  have haeGs : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st), w ∈ Gs := by
    have h2 : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st),
        ∀ z ∈ bondNbhd L x y, w.2 z = 0 := by
      rw [show stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) =
        ((Measure.pi fun _ : candSet L (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) st).prod
          (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
            (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)) from rfl]
      have hset : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
          ∀ z ∈ bondNbhd L x y, w.2 z = 0} := by
        have : {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z ∈ bondNbhd L x y, w.2 z = 0} =
            ⋂ z ∈ bondNbhd L x y, {w | w.2 z = 0} := by ext w; simp
        rw [this]
        exact MeasurableSet.biInter (Set.toFinite _).countable fun z _ =>
          measurableSet_eq_fun (hw2 z) measurable_const
      rw [ae_map_iff hem.aemeasurable hset]
      refine Filter.Eventually.of_forall fun p z hz => ?_
      simp [exposedMap, hBcand z hz]
    filter_upwards [hae, h2] with w hw1 hw2' using ⟨hw1, hw2'⟩
  -- the constants
  have hδ : (0 : ℝ) < (L : ℝ) ^ (-(300 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hδ1 : (L : ℝ) ^ (-(300 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hE4 : |cc.E| ≤ 4 := hadm.energy.trans (by linarith)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogδ : Real.log ((L : ℝ) ^ (-(300 : ℝ)))⁻¹ = 300 * Real.log L := by
    rw [Real.log_inv, Real.log_rpow hL0]; ring
  set K₈ : ℝ := C₈ * M ^ 4 * (1 + Real.log ((L : ℝ) ^ (-(300 : ℝ)))⁻¹) ^ 8 with hK₈
  have hK₈0 : 0 ≤ K₈ := by rw [hK₈, hlogδ]; positivity
  -- step (39.12): the current is bounded by the mass on `bondNbhd` with extra damping
  have hmI : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      |(star ((scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
        (scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im| :=
    continuous_abs.measurable.comp (Complex.measurable_im.comp
      ((continuous_star.measurable.comp (screening_meas_vec γ γ cc.E _ j x)).mul
        (screening_meas_vec γ γ cc.E _ j y)))
  have hmS : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => ENNReal.ofReal
      (∑ z ∈ bondNbhd L x y, ‖(scatResolvent (torusHam L w.1)
        (w.2 + γ + fun z => if z ∈ bondNbhd L x y then 1 else 0) cc.E
        ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun z _ => ?_)
    have := screening_meas_vec (γ + fun z => if z ∈ bondNbhd L x y then (1 : ℝ) else 0) γ cc.E
      ((L : ℝ) ^ (-(300 : ℝ))) j z
    simp only [← add_assoc] at this
    exact this.norm.pow_const 2
  have hstepE : ∫⁻ w, Gs.indicator (fun w => ENNReal.ofReal
        |(star ((scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
          (scatResolvent (torusHam L w.1) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
            Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im|) w
        ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) ≤
      ENNReal.ofReal K₈ * ∫⁻ w, Gs.indicator (fun w => ENNReal.ofReal
        (∑ z ∈ bondNbhd L x y, ‖(scatResolvent (torusHam L w.1)
          (w.2 + γ + fun z => if z ∈ bondNbhd L x y then 1 else 0) cc.E
          ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2)) w
        ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) := by
    refine screening_transfer (markProb M) (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) st)
      (gaussianReal 0 (Real.toNNReal M⁻¹)) (bondNbhd L x y) hBslot
      ((ENNReal.measurable_ofReal.comp hmI).indicator hGsm) (hmS.indicator hGsm) _ ?_
    intro w
    by_cases hw : w ∈ Gs
    · have hmem : ∀ v : Site L → ℝ, ((v, w.2) : (Site L → ℝ) × (Site L → ℝ)) ∈ Gs := fun v => hw
      rw [lintegral_congr fun v => Set.indicator_of_mem (hmem v) _,
        lintegral_congr fun v => Set.indicator_of_mem (hmem v) _]
      have : ∀ z, IsProbabilityMeasure (if z ∈ bondNbhd L x y then
          gaussianReal (0 : ℝ) (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) := fun z => by
        split_ifs <;> infer_instance
      have ha : ∀ z, 0 ≤ (w.2 + γ) z := fun z => add_nonneg (hw.1 z).1 (hγ z).1
      have haQ : ∀ z ∈ bondNbhd L x y, (w.2 + γ) z ≤ 1 := fun z hz => by
        simp only [Pi.add_apply, hw.2 z hz, zero_add]; exact (hγ z).2
      have hfQ : ∀ z ∈ bondNbhd L x y,
          (Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ) : Site L → ℂ) z = 0 := fun z hz =>
        Pi.single_eq_of_ne (fun h : z = j => hjB (h ▸ hz)) _
      have h8' := h8 L (by omega) x y hy M _ cc.E hM1 hδ hδ1 hE4 w.1 (w.2 + γ) ha haQ _ hfQ
      have hint : Integrable (fun v : Site L → ℝ =>
          |(star ((scatResolvent (torusHam L v) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
            Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
            (scatResolvent (torusHam L v) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
              Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im|)
          (Measure.pi fun z => if z ∈ bondNbhd L x y then
            gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) := by
        refine (integrable_const (1 / (L : ℝ) ^ (-(300 : ℝ)))).mono'
          (hmI.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        exact screening_im_le v (w.2 + γ) ha cc.E hδ j x y
      calc ∫⁻ v, ENNReal.ofReal
            |(star ((scatResolvent (torusHam L v) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
              Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
              (scatResolvent (torusHam L v) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
                Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im|
            ∂(Measure.pi fun z => if z ∈ bondNbhd L x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) =
          ENNReal.ofReal (∫ v,
            |(star ((scatResolvent (torusHam L v) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
              Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x) *
              (scatResolvent (torusHam L v) (w.2 + γ) cc.E ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ
                Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) y).im|
            ∂(Measure.pi fun z => if z ∈ bondNbhd L x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z))) :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall fun v => abs_nonneg _)).symm
        _ ≤ ENNReal.ofReal (K₈ * ∫ v, ∑ z ∈ bondNbhd L x y, ‖(scatResolvent (torusHam L v)
              (w.2 + γ + fun z => if z ∈ bondNbhd L x y then 1 else 0) cc.E
              ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2
            ∂(Measure.pi fun z => if z ∈ bondNbhd L x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z))) :=
            ENNReal.ofReal_le_ofReal h8'
        _ = ENNReal.ofReal K₈ * ENNReal.ofReal (∫ v, ∑ z ∈ bondNbhd L x y,
              ‖(scatResolvent (torusHam L v)
              (w.2 + γ + fun z => if z ∈ bondNbhd L x y then 1 else 0) cc.E
              ((L : ℝ) ^ (-(300 : ℝ))) *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2
            ∂(Measure.pi fun z => if z ∈ bondNbhd L x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z))) :=
            ENNReal.ofReal_mul hK₈0
        _ ≤ _ := by
            gcongr
            exact screening_ofReal_int_le _ _ fun v => Finset.sum_nonneg fun z _ => sq_nonneg _
    · have hnmem : ∀ v : Site L → ℝ, ((v, w.2) : (Site L → ℝ) × (Site L → ℝ)) ∉ Gs :=
        fun v => hw
      rw [lintegral_congr fun v => Set.indicator_of_notMem (hnmem v) _, lintegral_zero]
      exact zero_le
  -- step (39.5): the mass on `bondNbhd` by the insertion bound at `o`
  have hstepI := screening_bond_ins (χ := χ) (D₁ := D₁) (D₂ := D₂) (Db := Db) (cc := cc) hcell
    hPL hLc c₀ st γ hγ j o ho hoj (bondNbhd L x y) hB60
    (Real.exp (ε / 2 * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st))
    (fun X hX T hT hTa k => hM₁ M hM1' cc hadm L (by exact_mod_cast hLc) hlog st hst hst01 hmean
      hhalf (fun i => γ (cellEmb L o (sqPlane (8 * cellSide M) i))) (fun i => hγ _)
      (fun i hi => hγ0 _ o ho ((screening_near o _).trans hi)) X hX T hT hTa k) hμ2
  -- the constants
  have hm1 : ∫ p, p.1 ∂st ≤ 1 := by
    have h := integral_mono_of_nonneg (hst01.mono fun p hp => hp.1) (integrable_const (1 : ℝ))
      (hst01.mono fun p hp => hp.2)
    simpa using h
  have hq0 : 0 < markProb M * markProb M * ∫ p, p.1 ∂st := by positivity
  have hK8le : K₈ ≤ Real.exp (ε * transP M / 2) := by
    rw [hK₈, hlogδ]
    have hMA : M ^ A ≤ M ^ ⌈A⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hM1 (Nat.le_ceil A)
    have h1 : 1 ≤ M ^ ⌈A⌉₊ := one_le_pow₀ hM1
    calc C₈ * M ^ 4 * (1 + 300 * Real.log L) ^ 8 ≤ C₈ * M ^ 4 * (301 * M ^ ⌈A⌉₊) ^ 8 := by
          gcongr; linarith
      _ = C₈ * 301 ^ 8 * M ^ (4 + 8 * ⌈A⌉₊) := by ring
      _ ≤ Real.exp (ε * transP M / 2) := hpoly M hM3
  have hKK : K₈ * (Real.exp (ε / 2 * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st)) ≤
      Real.exp (ε * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st) := by
    calc K₈ * (Real.exp (ε / 2 * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st)) ≤
        Real.exp (ε * transP M / 2) *
          (Real.exp (ε / 2 * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st)) :=
          mul_le_mul_of_nonneg_right hK8le (by positivity)
      _ = Real.exp (ε * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st) := by
          rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have hcard : (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) ≤ L := by
    have : Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) ≤ L := by
      simp only [LayerIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      omega
    exact_mod_cast this
  have herr := screening_bond_err hC₈.le hM1 hML hL1000 hCL (Nat.cast_nonneg _) hcard
  have hGsub : Gs ⊆ {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1} :=
    fun w hw => hw.1
  refine (le_of_eq ?_).trans (hstepE.trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [haeGs] with w hw
    rw [Set.indicator_of_mem hw]
  refine (mul_le_mul_of_nonneg_left (lintegral_mono fun w =>
    Set.indicator_le_indicator_of_subset hGsub (fun _ => zero_le) w) zero_le).trans ?_
  refine (mul_le_mul_of_nonneg_left hstepI zero_le).trans ?_
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK₈0]
  have h2 : ENNReal.ofReal K₈ * (2 * ENNReal.ofReal ((L : ℝ) ^ (-(1000 : ℝ)) *
      (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 * 2 /
        ((L : ℝ) ^ (-(300 : ℝ))) ^ 2))) =
      ENNReal.ofReal (K₈ * (2 * ((L : ℝ) ^ (-(1000 : ℝ)) *
        (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 * 2 /
          ((L : ℝ) ^ (-(300 : ℝ))) ^ 2)))) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hK₈0]
  rw [h2]
  gcongr
  rw [hK₈, hlogδ]
  exact herr

/-- (39.14) with `B_M = e^{εP}`: for `ξ ∈ {0, L^{-300}}` and every `r ≥ 1`,
`E Σ_{d(i,j) ≥ r} |(S_ξ)_{ij}|² ≤ C exp(-r q e^{-εP}) + L^{-80}`. -/
theorem screening {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db A : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (hA : 0 < A) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc → ∀ (L : ℕ) [NeZero L],
      candPeriod M ∣ L → 1000 * cellSide M ≤ L → Real.log L ≤ M ^ A →
      ∀ (c₀ : Site L) (st : Measure (ℝ × ℝ)),
      IsProbabilityMeasure st → (∀ᵐ p ∂st, 0 ≤ p.1 ∧ p.1 ≤ 1) → 0 < ∫ p, p.1 ∂st →
      (∫ p, p.1 ∂st) / 2 ≤ ∫ p, (if |p.2| ≤ 1 then p.1 else 0) ∂st →
      ∀ γ : Site L → ℝ, (∀ z, 0 ≤ γ z ∧ γ z ≤ 1) →
      (∀ z o, o ∈ candSet L (candPeriod M) c₀ → torusDist z o ≤ 10 * cellSide M + 1 → γ z = 0) →
      ∀ (j : Site L) (r : ℕ), 1 ≤ r → ∀ ξ ∈ ({0, (L : ℝ) ^ (-(300 : ℝ))} : Set ℝ),
        ∫⁻ w, ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
            ‖scatMatrix (torusHam L w.1) (w.2 + γ) cc.E ξ i j‖ ^ 2)
            ∂stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) ≤
          ENNReal.ofReal (Cs * Real.exp (-(r * (markProb M * markProb M * ∫ p, p.1 ∂st) *
            Real.exp (-(ε * transP M))))) + ENNReal.ofReal ((L : ℝ) ^ (-(80 : ℝ))) := by
  obtain ⟨M₁, hav⟩ := exposed_average hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₂, hdom⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨16 * Real.exp 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨M₃, hcb⟩ := cut_bond hχ κ C₀ C c D₁ D₂ Db A hκ hC₀ hC hc hD₁ hD₂ hDb hA (ε / 2)
    (by positivity)
  obtain ⟨M₄, hpoly⟩ := screening_poly_exp ε (4 * 201 ^ 3) hε
  refine ⟨max (max M₁ M₂) (max M₃ (max M₄ 1)), fun M hM cc hadm L _ hPL hLc hlog c₀ st hst
    hst01 hmean hhalf γ hγ hγ0 j r hr ξ hξ => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_of_max_le_left hM)
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_of_max_le_left hM)
  have hM3 : M₃ ≤ M := le_trans (le_max_left _ _) (le_of_max_le_right hM)
  have hM4 : M₄ ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hM))
  have hM5 : 1 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hM))
  have hM0 : 0 < M := by linarith
  set P := candPeriod M with hPdef
  set μ := stdExposed χ M D₁ D₂ Db cc L c₀ (fun _ => st) with hμdef
  set T := transP M with hTdef
  set q := markProb M * markProb M * ∫ p, p.1 ∂st with hqdef
  set δ := (L : ℝ) ^ (-(300 : ℝ)) with hδdef
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hT : 0 ≤ T := by rw [hTdef, transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hσ1 : markProb M ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hT)
  have hm1 : ∫ p, p.1 ∂st ≤ 1 := by
    have h := integral_mono_of_nonneg (hst01.mono fun p hp => hp.1) (integrable_const (1 : ℝ))
      (hst01.mono fun p hp => hp.2)
    simpa using h
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    have : markProb M * markProb M ≤ 1 := by nlinarith
    calc q ≤ 1 * 1 := mul_le_mul this hm1 hmean.le zero_le_one
      _ = 1 := by ring
  have hcell : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hP2 : 2 ≤ P := by simp only [hPdef, candPeriod]; omega
  have hPM : (P : ℝ) ≤ 200 * M := by
    have := screening_side_le hM5
    simp only [hPdef, candPeriod, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hP3 : 4 * (P : ℝ) * (P + 1) ^ 2 ≤ Real.exp (ε * T / 2) := by
    refine le_trans ?_ (hpoly M hM4)
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h1 : (P : ℝ) + 1 ≤ 201 * M := by linarith
    have h2 : ((P : ℝ) + 1) ^ 2 ≤ (201 * M) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have hM34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM5 (by norm_num)
    calc 4 * (P : ℝ) * (P + 1) ^ 2 ≤ 4 * (200 * M) * (201 * M) ^ 2 := by gcongr
      _ = 4 * 200 * 201 ^ 2 * M ^ 3 := by ring
      _ ≤ 4 * 201 ^ 3 * M ^ 4 := by nlinarith [pow_nonneg hM0.le 3]
  -- the law
  obtain ⟨-, hdomx⟩ := hdom M hM2 cc hadm L hPL c₀ (fun _ => st) (fun _ => hst)
  have hμ2 : μ Set.univ ≤ 2 := by
    obtain ⟨ν, hνf, hν, hle⟩ := hdomx j
    refine (hle Set.univ).trans ?_
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := gaussianReal (0 : ℝ) (Real.toNNReal M⁻¹)), mul_one]
    exact hν.trans (by norm_num)
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have hae := screening_ae_str (P := candPeriod M) c₀ M (markProb M) hσ0.le hσ1
    (stdCellLaw χ M D₁ D₂ Db cc) st
    hst01
  have hae' : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z := hae.mono fun w hw z => (hw z).1
  have hγ' : ∀ z, 0 ≤ γ z := fun z => (hγ z).1
  -- the bond bound
  have hcb' := hcb M hM3 cc hadm L hPL hLc hlog c₀ st hst hst01 hmean hhalf γ hγ hγ0 j
  set K := Real.exp (ε / 2 * T) / q with hKdef
  set lam := q * Real.exp (-(ε * T)) with hlamdef
  have hK1 : 1 ≤ K := by
    rw [hKdef, le_div_iff₀ hq0, one_mul]
    exact hq1.trans (Real.one_le_exp (by positivity))
  have hlam : 0 ≤ lam := by positivity
  have hPK : 4 * (P : ℝ) * (P + 1) ^ 2 * K * lam ≤ 1 := by
    have e : K * lam = Real.exp (-(ε * T / 2)) := by
      rw [hKdef, hlamdef, div_mul_eq_mul_div, mul_comm q, ← mul_assoc, mul_div_assoc,
        div_self hq0.ne', mul_one, ← Real.exp_add]
      ring_nf
    rw [mul_assoc, e]
    calc 4 * (P : ℝ) * (P + 1) ^ 2 * Real.exp (-(ε * T / 2)) ≤
        Real.exp (ε * T / 2) * Real.exp (-(ε * T / 2)) :=
          mul_le_mul_of_nonneg_right hP3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hdel := screening_delta hP2 hPL c₀ j γ hγ' cc.E δ hδ μ hμ2 hae' K
    ((L : ℝ) ^ (-(98 : ℝ))) lam hK1 (Real.rpow_pos_of_pos hL0 _).le hlam hPK hcb' r hr
  -- the polynomial errors
  have hLc' : (1000 : ℝ) ≤ L := by
    have : (1000 : ℝ) * cellSide M ≤ L := by exact_mod_cast hLc
    have h1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hcell
    nlinarith
  have hML : M ≤ (L : ℝ) ^ 5 := by
    have h1 : M ^ (1 / 5 : ℝ) ≤ cellSide M := Nat.le_ceil _
    have h2 : (cellSide M : ℝ) ≤ L := by
      have : cellSide M ≤ L := by omega
      exact_mod_cast this
    have h3 : (M ^ (1 / 5 : ℝ)) ^ 5 = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    rw [← h3]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) (h1.trans h2) 5
  have htail := screening_tail hLc' hM5 hML
  have hX : Real.exp (-(r * lam)) = Real.exp (-(r * q * Real.exp (-(ε * T)))) := by
    rw [hlamdef]; ring_nf
  have h96 : 0 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ (-(98 : ℝ)) := by positivity
  have h300 : 0 ≤ Real.sqrt M * (L : ℝ) ^ 2 * (L : ℝ) ^ (-(300 : ℝ)) := by positivity
  have hE0 : 0 ≤ Real.exp 4 * Real.exp (-(r * lam)) := by positivity
  rcases hξ with rfl | hξ
  · -- `ξ = 0`
    have hpt : ∀ w : (Site L → ℝ) × (Site L → ℝ),
        ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
          ‖scatMatrix (torusHam L w.1) (w.2 + γ) cc.E 0 i j‖ ^ 2) ≤
        2 * ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
          ‖scatMatrix (torusHam L w.1) (w.2 + γ) cc.E δ i j‖ ^ 2) +
        2 * ENNReal.ofReal (∑ i, ∑ j, ‖(scatMatrix (torusHam L w.1) (w.2 + γ) cc.E δ -
            scatMatrix (torusHam L w.1) (w.2 + γ) cc.E 0) i j‖ ^ 2) := by
      intro w
      set S₀ := scatMatrix (torusHam L w.1) (w.2 + γ) cc.E 0
      set S₁ := scatMatrix (torusHam L w.1) (w.2 + γ) cc.E δ
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∀ i, ‖S₀ i j‖ ^ 2 ≤ 2 * ‖S₁ i j‖ ^ 2 + 2 * ‖(S₁ - S₀) i j‖ ^ 2 := by
        intro i
        have e : S₀ i j = S₁ i j - (S₁ - S₀) i j := by simp
        have h := norm_sub_le (S₁ i j) ((S₁ - S₀) i j)
        rw [← e] at h
        nlinarith [norm_nonneg (S₀ i j), norm_nonneg (S₁ i j), norm_nonneg ((S₁ - S₀) i j),
          sq_nonneg (‖S₁ i j‖ - ‖(S₁ - S₀) i j‖)]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), ‖(S₁ - S₀) i j‖ ^ 2 ≤
          ∑ i, ∑ j, ‖(S₁ - S₀) i j‖ ^ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => sq_nonneg _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.single_le_sum (f := fun j' => ‖(S₁ - S₀) i j'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      calc ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), ‖S₀ i j‖ ^ 2
          ≤ ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
              (2 * ‖S₁ i j‖ ^ 2 + 2 * ‖(S₁ - S₀) i j‖ ^ 2) := Finset.sum_le_sum fun i _ => h1 i
        _ = 2 * (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j), ‖S₁ i j‖ ^ 2) +
              2 * ∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
                ‖(S₁ - S₀) i j‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by linarith
    have hm1 : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => 2 * ENNReal.ofReal
        (∑ i ∈ Finset.univ.filter (fun i => r ≤ torusDist i j),
          ‖scatMatrix (torusHam L w.1) (w.2 + γ) cc.E δ i j‖ ^ 2) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _
        fun i _ => (screening_meas_S γ cc.E δ i j).norm.pow_const 2))
    have hav' := (hav M hM1 cc hadm L hPL c₀ (fun _ => st) (fun _ => hst)
      (fun _ => hst01.mono fun p hp => hp.1) γ hγ' cc.E 0 δ le_rfl hδ).2
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left hm1, lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hdel bot_le)
      (mul_le_mul_of_nonneg_left hav' bot_le)).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hX]
    have : 12 * Real.sqrt M * (L : ℝ) ^ 2 * δ = 12 * (Real.sqrt M * (L : ℝ) ^ 2 *
        (L : ℝ) ^ (-(300 : ℝ))) := by rw [hδdef]; ring
    rw [this]
    linarith
  · -- `ξ = δ`
    rw [Set.mem_singleton_iff] at hξ
    subst hξ
    refine hdel.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hX]
    linarith

end Anderson2D.Sampling
