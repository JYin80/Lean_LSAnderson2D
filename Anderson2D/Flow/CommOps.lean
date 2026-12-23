module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.SourceObjects
public import Anderson2D.SiteTest.Feedback
public import Anderson2D.Spatial.CellGrid

/-!
# The operator estimates of the source norms

The commutators `∂^rC` and `∂^bV₁` of §9.1.8 in the `2 → 2`, `4/3,c → 4,c` and `2 → 4,c`
norms, and the kernel moments `I_{2b}` that they use, at a guarded state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- `C_r^{op} = ∂^rC`, direct (`rev = false`) or reverse orientation (the commutator taken after
the adjoint), §9.1.8. -/
def cOp (d : RespData l) (φ : Site l → ℝ) (r : ℕ) (rev : Bool) :
    Matrix (Site l) (Site l) ℂ := (commW (lipW d φ))^[r] (if rev then d.Cᴴ else d.C)

/-- `∂^bV₁` of the drift multiplier `V₁ = diag v + B₁` of (7.5), either orientation,
§9.1.8. -/
def vOp (d : RespData l) (φ : Site l → ℝ) (b : ℕ) (rev : Bool) :
    Matrix (Site l) (Site l) ℂ := (commW (lipW d φ))^[b] (if rev then d.Vcᴴ else d.Vc)

/-! ### Entries, distances and the state on the domain -/

/-- The iterated commutator multiplies the entries by powers of `w_x − w_y`. -/
private theorem commOps_iter_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (x y : Site l) : ((commW w)^[j] M) x y = ((w x - w y : ℝ) : ℂ) ^ j * M x y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [commW, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

private theorem commOps_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private theorem commOps_rho_symm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  unfold RespData.rho torusDist cyclicDist
  rw [min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

/-- The triangle inequality for the cyclic distance. -/
private theorem commOps_cyclic_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for the scaled distance `ρ`. -/
private theorem commOps_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((commOps_cyclic_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((commOps_cyclic_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- Two points of a cyclic arc of length `len` are at cyclic distance at most `len`. -/
private theorem commOps_arc {a s t : ZMod l} {len : ℕ} (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t ≤ len := by
  rcases le_total (t - a).val (s - a).val with h | h
  · have e : s - t = (s - a) - (t - a) := by ring
    exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  · have e : t - s = (t - a) - (s - a) := by ring
    exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)

/-- For a 1-Lipschitz `φ`, `|w_x − w_y| ≤ ρ_xy` with `w = √h φ`. -/
private theorem commOps_lip {d : RespData l} {φ : Site l → ℝ} (hφ : IsLip φ) (x y : Site l) :
    |lipW d φ x - lipW d φ y| ≤ d.rho x y := by
  have e : lipW d φ x - lipW d φ y = Real.sqrt d.h * (φ x - φ y) := by unfold lipW; ring
  rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), RespData.rho, mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ x y) (Real.sqrt_nonneg _)

private theorem commOps_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with h
  · exact Finset.le_inf' _ _ fun b _ => commOps_rho_nonneg d x b
  · exact le_rfl

private theorem commOps_rhoSet_le (d : RespData l) {B : Finset (Site l)} {b : Site l}
    (hb : b ∈ B) (x : Site l) : rhoSet d B x ≤ d.rho x b := by
  unfold rhoSet
  rw [dite_eq_left ⟨b, hb⟩]
  exact Finset.inf'_le _ hb

private theorem commOps_rhoSet_eq (d : RespData l) {B : Finset (Site l)} (hB : B.Nonempty)
    (x : Site l) : ∃ b ∈ B, rhoSet d B x = d.rho x b := by
  obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (d.rho x)
  exact ⟨b, hb, by unfold rhoSet; rw [dite_eq_left hB, e]⟩

/-- At a state `(Z, s)` of the domain `𝒰'` of a real symmetric `H₀` (§9.1.1), the inputs of the
response identities of §5: `H₀ + diag Z` is Hermitian with real entries, `𝔪 > 0`, `β > 0`, the
field `ν` is a positive root of (4.2) [eq:field] at `β`, and `G` is the inverse of its
pencil. -/
theorem commOps_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    (respHam' H0 Z).IsHermitian ∧ (∀ x z, (respHam' H0 Z x z).im = 0) ∧
      0 < (stateData' H0 E γ (Z, s)).m ∧ 0 < (stateData' H0 E γ (Z, s)).β ∧
      IsPositiveRoot (respHam' H0 Z) E (stateData' H0 E γ (Z, s)).β
        (stateData' H0 E γ (Z, s)).ν ∧
      (stateData' H0 E γ (Z, s)).G = (fieldPencil (respHam' H0 Z) E
        (stateData' H0 E γ (Z, s)).β (stateData' H0 E γ (Z, s)).ν)⁻¹ := by
  have hherm : (respHam' H0 Z).IsHermitian :=
    hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))
  have hreal : ∀ x z, (respHam' H0 Z x z).im = 0 := by
    intro x z
    rw [respHam', Matrix.add_apply, Complex.add_im]
    have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
      by_cases h : x = z
      · subst h
        simp
      · simp [diagonal_apply_ne _ h]
    rw [hH.2 x z, h2, add_zero]
  obtain ⟨ν, q, hνq⟩ := hp
  have hroot := (rootField_eq' (p := (Z, s)) hH hνq hγ).2
  refine ⟨hherm, hreal, one_div_pos.2 hγ, mul_pos hγ (Real.exp_pos _), ?_, rfl⟩
  change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s))
  rw [hroot]
  exact hνq.1

/-- On the domain, `h > 0` and every mass `c_a = h y_a²` is positive. -/
private theorem commOps_mass_pos {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ}
    {Z : Site l → ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ (Z, s)).h ∧ ∀ a, 0 < (stateData' H0 E γ (Z, s)).mass a := by
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hH hγ hp
  have hh : 0 < (stateData' H0 E γ (Z, s)).h := div_pos hβ hm
  exact ⟨hh, fun a => mul_pos hh (pow_pos (hν.2.2 a) 2)⟩

/-! ### Weighted norms -/

private theorem commOps_wNorm_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖x‖_{p,c}` is the `ℓᵖ` norm of `c^{1/p−1/2}|x|`. -/
private theorem commOps_wNorm_eq {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) :
    wNorm p c x = (∑ a, (c a ^ (1 / p - 1 / 2) * ‖x a‖) ^ p) ^ (1 / p) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a) _) (norm_nonneg _), ← Real.rpow_mul (hc a)]
  congr 2
  rw [sub_mul, one_div_mul_cancel hp.ne']
  ring

/-- Minkowski's inequality for a finite family of nonnegative vectors. -/
private theorem commOps_lp_sum {ι κ : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (s : Finset κ)
    (f : κ → ι → ℝ) (hf : ∀ j a, 0 ≤ f j a) :
    (∑ a, (∑ j ∈ s, f j a) ^ p) ^ (1 / p) ≤ ∑ j ∈ s, (∑ a, f j a ^ p) ^ (1 / p) := by
  classical
  have hp0 : p ≠ 0 := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Real.zero_rpow hp0, Finset.sum_const_zero, Real.zero_rpow (one_div_ne_zero hp0)]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (Real.Lp_add_le_of_nonneg _ hp (fun a _ => hf j a)
      (fun a _ => Finset.sum_nonneg fun i _ => hf i a)).trans (add_le_add_right ih _)

private theorem commOps_lp_mono {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) {f g : ι → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) :
    (∑ a, f a ^ p) ^ (1 / p) ≤ (∑ a, g a ^ p) ^ (1 / p) :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hf a) _)
    (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (hf a) (hfg a) hp.le) (by positivity)

private theorem commOps_lp_smul {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) {t : ℝ}
    (ht : 0 ≤ t) {f : ι → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑ a, (t * f a) ^ p) ^ (1 / p) = t * (∑ a, f a ^ p) ^ (1 / p) := by
  simp_rw [Real.mul_rpow ht (hf _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg ht _)
    (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hf a) _), ← Real.rpow_mul ht,
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- A pointwise bound `|u| ≤ ∑ t_j|v_j|` gives `‖u‖_{p,c} ≤ ∑ t_j‖v_j‖_{p,c}` for `p ≥ 1`. -/
private theorem commOps_wNorm_dom {κ : Type*} {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (s : Finset κ) (t : κ → ℝ) (ht : ∀ j, 0 ≤ t j)
    (v : κ → Site l → ℂ) (u : Site l → ℂ) (hu : ∀ a, ‖u a‖ ≤ ∑ j ∈ s, t j * ‖v j a‖) :
    wNorm p c u ≤ ∑ j ∈ s, t j * wNorm p c (v j) := by
  have hp0 : 0 < p := by linarith
  have hw : ∀ a (z : Site l → ℂ), 0 ≤ c a ^ (1 / p - 1 / 2) * ‖z a‖ := fun a z =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (norm_nonneg _)
  rw [commOps_wNorm_eq hp0 hc]
  calc (∑ a, (c a ^ (1 / p - 1 / 2) * ‖u a‖) ^ p) ^ (1 / p)
      ≤ (∑ a, (∑ j ∈ s, t j * (c a ^ (1 / p - 1 / 2) * ‖v j a‖)) ^ p) ^ (1 / p) := by
        refine commOps_lp_mono hp0 (fun a => hw a u) fun a => ?_
        calc c a ^ (1 / p - 1 / 2) * ‖u a‖
            ≤ c a ^ (1 / p - 1 / 2) * ∑ j ∈ s, t j * ‖v j a‖ :=
              mul_le_mul_of_nonneg_left (hu a) (Real.rpow_nonneg (hc a) _)
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ s, (∑ a, (t j * (c a ^ (1 / p - 1 / 2) * ‖v j a‖)) ^ p) ^ (1 / p) :=
        commOps_lp_sum hp s _ fun j a => mul_nonneg (ht j) (hw a (v j))
    _ = ∑ j ∈ s, t j * wNorm p c (v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [commOps_lp_smul hp0 (ht j) fun a => hw a (v j), commOps_wNorm_eq hp0 hc]

private theorem commOps_wNorm_le_mul {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {t : ℝ} (ht : 0 ≤ t) {u v : Site l → ℂ} (h : ∀ a, ‖u a‖ ≤ t * ‖v a‖) :
    wNorm p c u ≤ t * wNorm p c v := by
  have := commOps_wNorm_dom hp hc (Finset.univ : Finset Unit) (fun _ => t) (fun _ => ht)
    (fun _ => v) u (fun a => by simpa using h a)
  simpa using this

private theorem commOps_wNorm_dom2 {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) {u v₁ v₂ : Site l → ℂ}
    (h : ∀ a, ‖u a‖ ≤ t₁ * ‖v₁ a‖ + t₂ * ‖v₂ a‖) :
    wNorm p c u ≤ t₁ * wNorm p c v₁ + t₂ * wNorm p c v₂ := by
  have := commOps_wNorm_dom hp hc (Finset.univ : Finset Bool) (fun i => if i then t₁ else t₂)
    (fun i => by cases i <;> simp [h₁, h₂]) (fun i => if i then v₁ else v₂) u
    (fun a => by simpa using h a)
  simpa using this

/-- The `p`-th power of `‖x‖_{p,c}` is the sum of those of the restrictions to the cells. -/
private theorem commOps_wNorm_cells {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (G : Spatial.CellGrid l) (x : Site l → ℂ) :
    wNorm p c x = (∑ J, wNorm p c (restrictTo (cellSet G J) x) ^ p) ^ (1 / p) := by
  have hpow : ∀ y : Site l → ℂ, wNorm p c y ^ p = ∑ a, c a ^ (1 - p / 2) * ‖y a‖ ^ p :=
    fun y => by
      unfold wNorm
      rw [← Real.rpow_mul (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hJ : ∀ J, wNorm p c (restrictTo (cellSet G J) x) ^ p =
      ∑ a, if G.cell a = J then c a ^ (1 - p / 2) * ‖x a‖ ^ p else 0 := fun J => by
    rw [hpow]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [restrictTo, cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp [Real.zero_rpow hp.ne']
  simp_rw [hJ]
  rw [Finset.sum_comm]
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- `‖x‖_{2,c} = ‖x‖₂`. -/
private theorem commOps_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (sqSum x) := by
  unfold wNorm sqSum
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]

/-- Hölder on a set `U` carrying `x`: `‖x‖_{p,c} ≤ c(U)^{1/p−1/q}‖x‖_{q,c}` for `p ≤ q`. -/
private theorem commOps_holder {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {c : Site l → ℝ}
    (hc : ∀ a, 0 < c a) (U : Finset (Site l)) (x : Site l → ℂ) (hx : ∀ a ∉ U, x a = 0) :
    wNorm p c x ≤ (∑ a ∈ U, c a) ^ (1 / p - 1 / q) * wNorm q c x := by
  have hq : 0 < q := hp.trans_le hpq
  set w : Site l → ℝ := fun a => if a ∈ U then c a else 0 with hwdef
  set g : Site l → ℝ := fun a => ‖x a‖ / Real.sqrt (c a) with hgdef
  have hw : ∀ a, 0 ≤ w a := fun a => by
    simp only [hwdef]
    split_ifs
    · exact (hc a).le
    · exact le_rfl
  have hg : ∀ a, 0 ≤ g a := fun a => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hterm : ∀ r : ℝ, 0 < r → ∀ a, c a ^ (1 - r / 2) * ‖x a‖ ^ r = w a * g a ^ r := by
    intro r hr a
    by_cases ha : a ∈ U
    · simp only [hwdef, hgdef, ite_eq_left ha]
      rw [Real.div_rpow (norm_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hc a).le, Real.rpow_sub (hc a), Real.rpow_one,
        show (1 / 2 * r : ℝ) = r / 2 by ring]
      ring
    · simp only [hwdef, ite_eq_right ha, hx a ha, norm_zero, Real.zero_rpow hr.ne', mul_zero,
        zero_mul]
  have hW : ∀ r : ℝ, 0 < r → wNorm r c x = (∑ a, w a * g a ^ r) ^ (1 / r) := fun r hr => by
    unfold wNorm
    rw [Finset.sum_congr rfl fun a _ => hterm r hr a]
  have hsum : ∑ a, w a = ∑ a ∈ U, c a := by
    simp only [hwdef]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hW p hp, hW q hq, ← hsum]
  have ht : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hJ := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ ht w (fun a => g a ^ p) hw
    (fun a => Real.rpow_nonneg (hg a) _)
  have e1 : ∀ a, (g a ^ p) ^ (q / p) = g a ^ q := fun a => by
    rw [← Real.rpow_mul (hg a), mul_div_cancel₀ _ hp.ne']
  simp_rw [e1] at hJ
  have hW0 : 0 ≤ ∑ a, w a := Finset.sum_nonneg fun a _ => hw a
  have hSp : 0 ≤ ∑ a, w a * g a ^ p :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Real.rpow_nonneg (hg a) _)
  have hSq : 0 ≤ ∑ a, w a * g a ^ q :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Real.rpow_nonneg (hg a) _)
  calc (∑ a, w a * g a ^ p) ^ (1 / p)
      ≤ ((∑ a, w a) ^ (1 - (q / p)⁻¹) * (∑ a, w a * g a ^ q) ^ (q / p)⁻¹) ^ (1 / p) :=
        Real.rpow_le_rpow hSp hJ (by positivity)
    _ = (∑ a, w a) ^ (1 / p - 1 / q) * (∑ a, w a * g a ^ q) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg hSq _), ← Real.rpow_mul hW0,
          ← Real.rpow_mul hSq]
        congr 2
        · field_simp
        · field_simp

/-- Hölder on a set of mass at most `M ≥ 1`, with exponent gap `1/p − 1/q ≤ 1`. -/
private theorem commOps_holder_le {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hpq1 : 1 / p - 1 / q ≤ 1)
    {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (U : Finset (Site l)) (hU : ∑ a ∈ U, c a ≤ M)
    (hM : 1 ≤ M) (x : Site l → ℂ) (hx : ∀ a ∉ U, x a = 0) :
    wNorm p c x ≤ M * wNorm q c x := by
  refine (commOps_holder hp hpq hc U x hx).trans
    (mul_le_mul_of_nonneg_right ?_ (commOps_wNorm_nonneg (fun a => (hc a).le) _))
  have he : 0 ≤ 1 / p - 1 / q := sub_nonneg.2 (one_div_le_one_div_of_le hp hpq)
  calc (∑ a ∈ U, c a) ^ (1 / p - 1 / q) ≤ M ^ (1 / p - 1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => (hc a).le) hU he
    _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM hpq1
    _ = M := Real.rpow_one M

/-- `‖f‖_{ℓ^q} ≤ ‖f‖_{ℓ^p}` for `0 < p ≤ q`. -/
private theorem commOps_lp_anti {ι : Type*} [Fintype ι] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i ^ q) ^ (1 / q) ≤ (∑ i, f i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  have ht : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hβ : ∀ i, 0 ≤ f i ^ p := fun i => Real.rpow_nonneg (hf i) _
  have hB : 0 ≤ ∑ i, f i ^ p := Finset.sum_nonneg fun i _ => hβ i
  have e : ∀ i, f i ^ q = (f i ^ p) ^ (q / p) := fun i => by
    rw [← Real.rpow_mul (hf i), mul_div_cancel₀ _ hp.ne']
  have hsplit : ∀ z : ℝ, 0 ≤ z → z ^ (q / p) = z * z ^ (q / p - 1) := fun z hz => by
    rw [← Real.rpow_one_add' hz (by linarith)]
    congr 1
    ring
  have hsum : ∑ i, (f i ^ p) ^ (q / p) ≤ (∑ i, f i ^ p) ^ (q / p) := by
    calc ∑ i, (f i ^ p) ^ (q / p) ≤ ∑ i, f i ^ p * (∑ j, f j ^ p) ^ (q / p - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hsplit _ (hβ i)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hβ i)
            (Finset.single_le_sum (fun j _ => hβ j) (Finset.mem_univ i)) (by linarith)) (hβ i)
      _ = (∑ i, f i ^ p) ^ (q / p) := by rw [← Finset.sum_mul, ← hsplit _ hB]
  rw [Finset.sum_congr rfl fun i _ => e i]
  calc (∑ i, (f i ^ p) ^ (q / p)) ^ (1 / q) ≤ ((∑ i, f i ^ p) ^ (q / p)) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hβ i) _) hsum
          (by positivity)
    _ = (∑ i, f i ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hB]
        congr 1
        field_simp

/-- Schur's test in `ℓᵖ`: row and column sums of a nonnegative kernel at most `P`. -/
private theorem commOps_schur {ι : Type*} [Fintype ι] {p P : ℝ} (hp : 1 ≤ p) (hP : 0 ≤ P)
    (K : ι → ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j ≤ P)
    (hcol : ∀ j, ∑ i, K i j ≤ P) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hab : ∀ i, a i ≤ ∑ j, K i j * b j) :
    (∑ i, a i ^ p) ^ (1 / p) ≤ P * (∑ j, b j ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : ∀ i, a i ^ p ≤ P ^ (p - 1) * ∑ j, K i j * b j ^ p := fun i => by
    have hJ := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp (K i) b (hK i) hb
    have hKs : 0 ≤ ∑ j, K i j := Finset.sum_nonneg fun j _ => hK i j
    have hS : 0 ≤ ∑ j, K i j * b j ^ p :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (Real.rpow_nonneg (hb j) _)
    calc a i ^ p ≤ (∑ j, K i j * b j) ^ p := Real.rpow_le_rpow (ha i) (hab i) hp0.le
      _ ≤ ((∑ j, K i j) ^ (1 - p⁻¹) * (∑ j, K i j * b j ^ p) ^ p⁻¹) ^ p :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (hb j)) hJ hp0.le
      _ = (∑ j, K i j) ^ (p - 1) * ∑ j, K i j * b j ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg hKs _) (Real.rpow_nonneg hS _), ← Real.rpow_mul hKs,
            ← Real.rpow_mul hS, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
          congr 2
          field_simp
      _ ≤ P ^ (p - 1) * ∑ j, K i j * b j ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hKs (hrow i) (by linarith)) hS
  have hPp : P ^ (p - 1) * P = P ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add' hP (by linarith), Real.rpow_one]
  have hB : 0 ≤ ∑ j, b j ^ p := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _
  have h2 : ∑ i, a i ^ p ≤ P ^ p * ∑ j, b j ^ p := by
    calc ∑ i, a i ^ p ≤ ∑ i, P ^ (p - 1) * ∑ j, K i j * b j ^ p :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = P ^ (p - 1) * ∑ j, b j ^ p * ∑ i, K i j := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ P ^ (p - 1) * ∑ j, b j ^ p * P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hcol j) (Real.rpow_nonneg (hb j) _))
            (Real.rpow_nonneg hP _)
      _ = P ^ p * ∑ j, b j ^ p := by
          rw [← Finset.sum_mul, ← hPp]
          ring
  calc (∑ i, a i ^ p) ^ (1 / p) ≤ (P ^ p * ∑ j, b j ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) h2
          (by positivity)
    _ = P * (∑ j, b j ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hP _) hB, ← Real.rpow_mul hP,
          mul_one_div_cancel hp0.ne', Real.rpow_one]

/-! ### The kernel moments `I_{2b}` (§9.1.7) -/

private theorem commOps_mass_nonneg {d : RespData l} (hh : 0 ≤ d.h) (a : Site l) :
    0 ≤ d.mass a :=
  mul_nonneg hh (sq_nonneg _)

private theorem commOps_D_nonneg {d : RespData l} (hm : 0 < d.m) (hh : 0 ≤ d.h) (a b : Site l) :
    0 ≤ d.D a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (commOps_mass_nonneg hh a))
    (commOps_mass_nonneg hh b))

/-- `∑_{n<N} (n+1)^{−10} ≤ 2`. -/
private theorem commOps_zeta (N : ℕ) : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 10 ≤ 2 := by
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 10 ≤ 2 - 2 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 : 1 / ((N : ℝ) + 1) ^ 10 ≤ 1 / ((N : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h2 : 1 / ((N : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) := by
        have e : 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) =
            2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
          push_cast
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  exact (h N).trans (by linarith [show 0 ≤ 2 / ((N : ℝ) + 1) by positivity])

/-- Layer cake with the mass bound `c(B_{Rℓ}) ≤ K_V R²`: `∫ (1 + ρ_{a·})^{−12} ≤ 2K_V`. -/
private theorem commOps_layer {d : RespData l} (hh : 0 ≤ d.h) {KV : ℝ}
    (hKV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (a : Site l) : ∑ x, d.mass x / (1 + d.rho a x) ^ 12 ≤ 2 * max KV 0 := by
  have hc := commOps_mass_nonneg hh (d := d)
  set N : ℕ := ∑ x, ⌊d.rho a x⌋₊ + 1 with hN
  have hpt : ∀ x, d.mass x / (1 + d.rho a x) ^ 12 ≤ ∑ n ∈ Finset.range N,
      (if d.rho a x ≤ (n : ℝ) + 1 then d.mass x else 0) / ((n : ℝ) + 1) ^ 12 := fun x => by
    have hn0 : ⌊d.rho a x⌋₊ ∈ Finset.range N :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.single_le_sum
        (f := fun x => ⌊d.rho a x⌋₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)))
    have hle : d.rho a x ≤ (⌊d.rho a x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hge : (⌊d.rho a x⌋₊ : ℝ) ≤ d.rho a x := Nat.floor_le (commOps_rho_nonneg d a x)
    refine le_trans ?_ (Finset.single_le_sum (f := fun n : ℕ =>
      (if d.rho a x ≤ (n : ℝ) + 1 then d.mass x else 0) / ((n : ℝ) + 1) ^ 12)
      (fun n _ => div_nonneg (by split_ifs; exacts [hc x, le_rfl]) (by positivity)) hn0)
    simp only [ite_eq_left hle]
    exact div_le_div_of_nonneg_left (hc x) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 12)
  calc ∑ x, d.mass x / (1 + d.rho a x) ^ 12
      ≤ ∑ x, ∑ n ∈ Finset.range N,
          (if d.rho a x ≤ (n : ℝ) + 1 then d.mass x else 0) / ((n : ℝ) + 1) ^ 12 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ n ∈ Finset.range N,
          (∑ x, if d.rho a x ≤ (n : ℝ) + 1 then d.mass x else 0) / ((n : ℝ) + 1) ^ 12 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_div]
    _ ≤ ∑ n ∈ Finset.range N, max KV 0 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 12 := by
        refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ (by positivity)
        exact (hKV a _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    _ = max KV 0 * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 10 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp
    _ ≤ max KV 0 * 2 := mul_le_mul_of_nonneg_left (commOps_zeta N) (le_max_right _ _)
    _ = 2 * max KV 0 := mul_comm _ _

/-- `(1 + t)^n ≤ 2^n(1 + t^n)` for `t ≥ 0`. -/
private theorem commOps_onePlus_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have htn : 0 ≤ t ^ n := pow_nonneg ht n
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + t ^ n) := le_mul_of_one_le_right h2.le (by linarith)
  · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * t ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + t ^ n) := mul_le_mul_of_nonneg_left (by linarith) h2.le

/-- The moment `J_n` is bounded by `J₀ + J_N` for `n ≤ N`. -/
private theorem commOps_J_split {d : RespData l} (hh : 0 ≤ d.h) {n N : ℕ}
    (hnN : n ≤ N) : d.J n ≤ d.J 0 + d.J N := by
  refine ciSup_le fun a => ?_
  have hb0 := le_ciSup (Finite.bddAbove_range
    (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)) a
  have hbN := le_ciSup (Finite.bddAbove_range
    (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * N) * d.D a b ^ 2)) a
  refine le_trans ?_ (add_le_add hb0 hbN)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := commOps_rho_nonneg d a b
  have hpow : d.rho a b ^ (2 * n) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * N) := by
    rcases le_total (d.rho a b) 1 with h | h
    · have := pow_le_one₀ (n := 2 * n) hρ h
      have := pow_nonneg hρ (2 * N)
      simp only [mul_zero, pow_zero]
      linarith
    · have := pow_le_pow_right₀ h (by omega : 2 * n ≤ 2 * N)
      simp only [mul_zero, pow_zero]
      linarith
  have hw : 0 ≤ d.mass b * d.D a b ^ 2 :=
    mul_nonneg (commOps_mass_nonneg hh b) (sq_nonneg _)
  nlinarith

/-- §9.1.7, the dyadic annuli bound in the form of a Cauchy–Schwarz against `ρ^{4k}D²`:
`I_{2b} ≤ (2K_V)^{1/2}(2^{4k}(J₀ + J_{2k}))^{1/2}` for `b + 3 ≤ k`. -/
theorem commOps_moment {d : RespData l} (hm : 0 < d.m) (hh : 0 ≤ d.h) {KV J0 J2 : ℝ}
    {k b : ℕ} (hbk : b + 3 ≤ k)
    (hKV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (hJ0 : d.J 0 ≤ J0) (hJ2 : d.J (2 * k) ≤ J2) :
    d.I (2 * b) ≤ Real.sqrt (2 * max KV 0) * Real.sqrt (2 ^ (4 * k) * (J0 + J2)) := by
  have hc := commOps_mass_nonneg hh (d := d)
  have hD := commOps_D_nonneg hm hh (d := d)
  refine ciSup_le fun a => ?_
  have hρ : ∀ x, 0 < 1 + d.rho a x := fun x => by linarith [commOps_rho_nonneg d a x]
  set T := ∑ x, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x with hTdef
  have hT : 0 ≤ T := Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hc x) (pow_nonneg (hρ x).le _)) (hD a x)
  set u : Site l → ℝ := fun x => Real.sqrt (d.mass x) / (1 + d.rho a x) ^ 6 with hu
  set v : Site l → ℝ := fun x => Real.sqrt (d.mass x) * (1 + d.rho a x) ^ (2 * b + 6) * d.D a x
    with hv
  have huv : T = ∑ x, u x * v x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs : Real.sqrt (d.mass x) * Real.sqrt (d.mass x) = d.mass x := Real.mul_self_sqrt (hc x)
    have h6 : ((1 + d.rho a x) ^ 6) ≠ 0 := (pow_pos (hρ x) 6).ne'
    calc d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x
        = (Real.sqrt (d.mass x) * Real.sqrt (d.mass x)) * (1 + d.rho a x) ^ (2 * b) * d.D a x *
          ((1 + d.rho a x) ^ 6 * ((1 + d.rho a x) ^ 6)⁻¹) := by
          rw [hs, mul_inv_cancel₀ h6]
          ring
      _ = u x * v x := by
          simp only [hu, hv, pow_add]
          ring
  have hu2 : ∑ x, u x ^ 2 ≤ 2 * max KV 0 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (commOps_layer hh hKV a)
    simp only [hu]
    rw [div_pow, Real.sq_sqrt (hc x), ← pow_mul]
  have hv2 : ∑ x, v x ^ 2 ≤ 2 ^ (4 * k) * (J0 + J2) := by
    have hb0 := le_ciSup (Finite.bddAbove_range
      (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)) a
    have hbk' := le_ciSup (Finite.bddAbove_range
      (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) * d.D a b ^ 2)) a
    change ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 at hb0
    change ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) * d.D a b ^ 2 ≤ d.J (2 * k) at hbk'
    calc ∑ x, v x ^ 2 ≤ ∑ x, 2 ^ (4 * k) * (d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2 +
          d.mass x * d.rho a x ^ (2 * (2 * k)) * d.D a x ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : (1 + d.rho a x) ^ (2 * (2 * b + 6)) ≤ (1 + d.rho a x) ^ (4 * k) :=
            pow_le_pow_right₀ (by linarith [hρ x, commOps_rho_nonneg d a x]) (by omega)
          have h2 := commOps_onePlus_pow (commOps_rho_nonneg d a x) (4 * k)
          have hw : 0 ≤ d.mass x * d.D a x ^ 2 := mul_nonneg (hc x) (sq_nonneg _)
          have e : v x ^ 2 = d.mass x * d.D a x ^ 2 * (1 + d.rho a x) ^ (2 * (2 * b + 6)) := by
            simp only [hv]
            rw [mul_pow, mul_pow, Real.sq_sqrt (hc x), ← pow_mul]
            ring
          rw [e, show 2 * (2 * k) = 4 * k by ring]
          simp only [mul_zero, pow_zero, mul_one]
          calc d.mass x * d.D a x ^ 2 * (1 + d.rho a x) ^ (2 * (2 * b + 6))
              ≤ d.mass x * d.D a x ^ 2 * (2 ^ (4 * k) * (1 + d.rho a x ^ (4 * k))) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) hw
            _ = _ := by ring
      _ = 2 ^ (4 * k) * ((∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2) +
          ∑ x, d.mass x * d.rho a x ^ (2 * (2 * k)) * d.D a x ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 ^ (4 * k) * (J0 + J2) :=
          mul_le_mul_of_nonneg_left (add_le_add (hb0.trans hJ0) (hbk'.trans hJ2)) (by positivity)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← huv] at hCS
  have hv0 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hT2 : T ^ 2 ≤ 2 * max KV 0 * (2 ^ (4 * k) * (J0 + J2)) :=
    hCS.trans (mul_le_mul hu2 hv2 hv0 (by positivity))
  rw [← Real.sqrt_mul (by positivity)]
  calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT).symm
    _ ≤ _ := Real.sqrt_le_sqrt hT2

/-! ### Operator norms -/

private theorem commOps_star_dot (z : Site l → ℂ) :
    star z ⬝ᵥ z = ((∑ a, ‖z a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

private theorem commOps_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (h : OpNormLe M t) (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The adjoint has the same `2 → 2` bound. -/
private theorem commOps_opNorm_adj {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : OpNormLe M t) : OpNormLe Mᴴ t := by
  intro x
  have e : star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) = star (M *ᵥ (Mᴴ *ᵥ x)) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← star_mulVec]
  have hS : ((∑ a, ‖(Mᴴ *ᵥ x) a‖ ^ 2 : ℝ) : ℂ) = star (M *ᵥ (Mᴴ *ᵥ x)) ⬝ᵥ x := by
    rw [← e, commOps_star_dot]
  have hz0 : 0 ≤ ∑ a, ‖(Mᴴ *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hle : ∑ a, ‖(Mᴴ *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖(M *ᵥ (Mᴴ *ᵥ x)) a‖ * ‖x a‖ := by
    have h1 := congrArg norm hS
    rw [Complex.norm_real, Real.norm_of_nonneg hz0] at h1
    rw [h1]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖(M *ᵥ (Mᴴ *ᵥ x)) a‖)
    (fun a => ‖x a‖)
  have hM := h (Mᴴ *ᵥ x)
  set Sz := ∑ a, ‖(Mᴴ *ᵥ x) a‖ ^ 2
  set Sx := ∑ a, ‖x a‖ ^ 2
  have hx0 : 0 ≤ Sx := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 : Sz ^ 2 ≤ t ^ 2 * Sz * Sx := by
    calc Sz ^ 2 ≤ (∑ a, ‖(M *ᵥ (Mᴴ *ᵥ x)) a‖ * ‖x a‖) ^ 2 := pow_le_pow_left₀ hz0 hle 2
      _ ≤ (∑ a, ‖(M *ᵥ (Mᴴ *ᵥ x)) a‖ ^ 2) * Sx := hCS
      _ ≤ t ^ 2 * Sz * Sx := mul_le_mul_of_nonneg_right hM hx0
  rcases hz0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

/-- A unimodular multiple keeps the `2 → 2` bound. -/
private theorem commOps_opNorm_unit {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} {u : ℂ}
    (hu : ‖u‖ = 1) (h : OpNormLe M t) : OpNormLe (u • M) t := by
  intro x
  have e : ∀ a, ‖((u • M) *ᵥ x) a‖ = ‖(M *ᵥ x) a‖ := fun a => by
    have : ((u • M) *ᵥ x) a = u * (M *ᵥ x) a := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, hu, one_mul]
  simp_rw [e]
  exact h x

/-- The reverse orientation of `∂^bV₁` is `(−1)^b` times the adjoint of the direct one. -/
private theorem commOps_vOp_rev (d : RespData l) (φ : Site l → ℝ) (b : ℕ) :
    vOp d φ b true = ((-1 : ℂ) ^ b) • (vOp d φ b false)ᴴ := by
  ext x y
  simp only [vOp, ↓reduceIte, Bool.false_eq_true, Matrix.smul_apply, conjTranspose_apply,
    commOps_iter_apply, smul_eq_mul, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [show ((lipW d φ x - lipW d φ y : ℝ) : ℂ) = (-1) * ((lipW d φ y - lipW d φ x : ℝ) : ℂ) by
    push_cast; ring, mul_pow]
  ring

/-- For `b ≥ 1`, `∂^bV₁` acts row by row as `B₁` on `(w_a − w_·)^b x`. -/
private theorem commOps_vOp_apply (d : RespData l) (φ : Site l → ℝ) {b : ℕ} (hb : 1 ≤ b)
    (x : Site l → ℂ) (a : Site l) :
    (vOp d φ b false *ᵥ x) a =
      (d.B *ᵥ fun y => ((lipW d φ a - lipW d φ y : ℝ) : ℂ) ^ b * x y) a := by
  simp only [vOp, Bool.false_eq_true, ↓reduceIte, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [commOps_iter_apply, RespData.Vc, Matrix.add_apply, diagonal_apply]
  split_ifs with h
  · subst h
    simp [zero_pow (by omega : b ≠ 0)]
  · ring

/-- §9.1.7: the moment bound `I_{2b} ≤ C`, `b + 3 ≤ k`, under the guard and the matrix bounds. -/
private theorem commOps_kernel :
    ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (b : ℕ) (G : Spatial.CellGrid l), 0 < γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      b + 3 ≤ sc.k →
      (stateData' H0 E γ (Z, s)).I (2 * b) ≤ C :=
  by
  intro gp sc δ Amin hv
  obtain ⟨-, horders, hδ, hdk, -⟩ := hv
  refine ⟨Real.sqrt (2 * max gp.KV 0) *
    Real.sqrt (2 ^ (4 * sc.k) * (|gp.J| + 4 / δ ^ (4 * sc.k))) + 1, by positivity, ?_⟩
  intro l _ H0 E γ s Z b G hγ hg hM hbk
  have hk : sc.k ∈ sc.orders := by
    rcases horders with h | h <;> rw [h] <;> simp
  have hJ2 : (stateData' H0 E γ (Z, s)).J (2 * sc.k) ≤ 4 / δ ^ (4 * sc.k) := by
    have h1 := hM.1 sc.k hk
    rw [hdk] at h1
    rw [le_div_iff₀ (pow_pos hδ _)]
    linarith
  have hh : 0 ≤ (stateData' H0 E γ (Z, s)).h := by
    change 0 ≤ remVar γ s / (1 / γ)
    unfold remVar
    positivity
  have := commOps_moment (d := stateData' H0 E γ (Z, s)) (one_div_pos.2 hγ) hh hbk
    hg.2.2.2.2.1 (hg.2.1.trans (le_abs_self _)) hJ2
  linarith


/-! ### The commutators of `C` on the cells of a comparable grid (§9.1.8) -/

/-- Each cell of a grid comparable to `ℓ_s` is nonempty and has `ρ`-diameter at most `κ₊`. -/
private theorem commOps_cell_facts {d : RespData l} (hh : 0 < d.h) {G : Spatial.CellGrid l}
    {κm κp : ℝ} (hcomp : G.Comparable κm κp (ellOf d)) (I : Fin G.k₁ × Fin G.k₂) :
    (cellSet G I).Nonempty ∧ ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ κp := by
  obtain ⟨a₁, n₁, hn₁, -, hm₁, -, hup₁⟩ := hcomp.1 I.1
  obtain ⟨a₂, n₂, hn₂, -, hm₂, -, hup₂⟩ := hcomp.2 I.2
  have hmem : ∀ a, a ∈ cellSet G I ↔ G.cx a.1 = I.1 ∧ G.cy a.2 = I.2 := fun a => by
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Spatial.CellGrid.cell,
      Prod.ext_iff]
  refine ⟨⟨(a₁, a₂), (hmem _).2 ⟨(hm₁ a₁).2 (by simpa using hn₁), (hm₂ a₂).2 (by simpa using hn₂)⟩⟩,
    fun a ha b hb => ?_⟩
  obtain ⟨ha1, ha2⟩ := (hmem a).1 ha
  obtain ⟨hb1, hb2⟩ := (hmem b).1 hb
  have h1 : cyclicDist a.1 b.1 ≤ n₁ := commOps_arc ((hm₁ a.1).1 ha1) ((hm₁ b.1).1 hb1)
  have h2 : cyclicDist a.2 b.2 ≤ n₂ := commOps_arc ((hm₂ a.2).1 ha2) ((hm₂ b.2).1 hb2)
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hd : (torusDist a b : ℝ) ≤ κp * ellOf d := by
    rcases le_total (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h
    · have e : torusDist a b = cyclicDist a.2 b.2 := max_eq_right h
      rw [e]
      exact ((Nat.cast_le (α := ℝ)).2 h2).trans hup₂
    · have e : torusDist a b = cyclicDist a.1 b.1 := max_eq_left h
      rw [e]
      exact ((Nat.cast_le (α := ℝ)).2 h1).trans hup₁
  calc d.rho a b = (torusDist a b : ℝ) * Real.sqrt d.h := rfl
    _ ≤ κp * ellOf d * Real.sqrt d.h := mul_le_mul_of_nonneg_right hd hs.le
    _ = κp := by rw [ellOf, mul_assoc, one_div_mul_cancel hs.ne', mul_one]

/-- A cell of `ρ`-diameter at most `κ₊` has mass at most `max(1, K_V max(1, κ₊)²)`. -/
private theorem commOps_cell_mass {d : RespData l} (hc : ∀ a, 0 ≤ d.mass a) {KV κp : ℝ}
    (hKV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    {U : Finset (Site l)} (hne : U.Nonempty) (hdiam : ∀ a ∈ U, ∀ b ∈ U, d.rho a b ≤ κp) :
    ∑ a ∈ U, d.mass a ≤ max 1 (KV * max 1 κp ^ 2) := by
  obtain ⟨a0, ha0⟩ := hne
  calc ∑ a ∈ U, d.mass a = ∑ a, if a ∈ U then d.mass a else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ a, if d.rho a0 a ≤ max 1 κp then d.mass a else 0 := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases h1 : a ∈ U
        · rw [ite_eq_left h1, ite_eq_left ((hdiam a0 ha0 a h1).trans (le_max_right _ _))]
        · rw [ite_eq_right h1]
          split_ifs
          · exact hc a
          · exact le_rfl
    _ ≤ KV * max 1 κp ^ 2 := hKV a0 _ (le_max_left _ _)
    _ ≤ _ := le_max_right _ _

/-- (7.17) [eq-A17-17-635] on a cell `U` with the weight `(1 + ρ_{·U})^k`, from the global bound
and the weighted bound at the order `k` with `d_k = δ`, after Hölder on `U`. -/
private theorem commOps_block0 {d : RespData l} {sc : Schedule} {s δ Ab M₁ : ℝ}
    {G : Spatial.CellGrid l} {S : Matrix (Site l) (Site l) ℂ} (hc : ∀ a, 0 < d.mass a)
    (hδ : 0 < δ) (hdk : sc.dw sc.k s = δ) (hk : sc.k ∈ sc.orders)
    (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) (hM : MatrixBounds sc d s G)
    (hA1 : 1 ≤ sc.A s) (hAb : sc.A s ≤ Ab) (hlam : 0 < sc.lamOp ∧ sc.lamOp ≤ 1)
    (I : Fin G.k₁ × Fin G.k₂) (hmass : ∑ a ∈ cellSet G I, d.mass a ≤ M₁) (hM1 : 1 ≤ M₁)
    (x : Site l → ℂ) :
    wNorm 4 d.mass (fun y => (((1 + rhoSet d (cellSet G I) y) ^ sc.k : ℝ) : ℂ) *
        (S *ᵥ restrictTo (cellSet G I) x) y) ≤
      2 ^ sc.k * (Ab ^ 2 + (δ ^ sc.k)⁻¹ * (Ab ^ (2 + dExp) * (M₁ + 1))) *
        wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  have hW : 0 ≤ wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := commOps_wNorm_nonneg hc0 _
  have hvU : ∀ a ∉ cellSet G I, restrictTo (cellSet G I) x a = 0 := fun a ha => by
    simp only [restrictTo, ite_eq_right ha]
  have hA0 : 0 ≤ sc.A s := by linarith
  have h1 : wNorm 4 d.mass (S *ᵥ restrictTo (cellSet G I) x) ≤
      Ab ^ 2 * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) :=
    ((hM.2 S hS).1 _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAb 2) hW)
  have hLam : sc.Lam d.mass s (restrictTo (cellSet G I) x) ≤
      (M₁ + 1) * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
    unfold Schedule.Lam
    have hb : wNorm bStar d.mass (restrictTo (cellSet G I) x) ≤
        M₁ * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) :=
      commOps_holder_le (by unfold bStar dExp; norm_num) (by unfold bStar dExp; norm_num)
        (by unfold bStar dExp; norm_num) hc (cellSet G I) hmass hM1 _ hvU
    have hA : sc.A s ^ (-dExp) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA1 (by unfold dExp; norm_num)
    have := mul_le_mul_of_nonneg_right hA hW
    linarith
  have hL : sc.Lfun s ≤ Ab ^ (2 + dExp) := by
    unfold Schedule.Lfun
    have h2 : sc.A s ^ (2 + dExp) ≤ Ab ^ (2 + dExp) :=
      Real.rpow_le_rpow hA0 hAb (by unfold dExp; norm_num)
    have h3 : 0 ≤ sc.A s ^ (2 + dExp) := Real.rpow_nonneg hA0 _
    nlinarith [hlam.1, hlam.2]
  have hLam0 : 0 ≤ sc.Lam d.mass s (restrictTo (cellSet G I) x) :=
    add_nonneg (commOps_wNorm_nonneg hc0 _) (mul_nonneg (Real.rpow_nonneg hA0 _) hW)
  have h2 := ((hM.2 S hS).2 I x sc.k hk).trans
    (mul_le_mul hL hLam hLam0 (Real.rpow_nonneg (by linarith) _))
  rw [hdk] at h2
  have hδk : 0 < δ ^ sc.k := pow_pos hδ _
  refine (commOps_wNorm_dom2 (by norm_num) hc0 (t₁ := 2 ^ sc.k)
    (t₂ := 2 ^ sc.k * (δ ^ sc.k)⁻¹) (v₁ := S *ᵥ restrictTo (cellSet G I) x)
    (v₂ := fun y => (((δ * rhoSet d (cellSet G I) y) ^ sc.k : ℝ) : ℂ) *
      (S *ᵥ restrictTo (cellSet G I) x) y) (by positivity) (by positivity) fun y => ?_).trans ?_
  · have hρ := commOps_rhoSet_nonneg d (cellSet G I) y
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hp := commOps_onePlus_pow hρ sc.k
    have e : rhoSet d (cellSet G I) y ^ sc.k =
        (δ ^ sc.k)⁻¹ * (δ * rhoSet d (cellSet G I) y) ^ sc.k := by
      rw [mul_pow, inv_mul_cancel_left₀ hδk.ne']
    calc (1 + rhoSet d (cellSet G I) y) ^ sc.k * ‖(S *ᵥ restrictTo (cellSet G I) x) y‖
        ≤ 2 ^ sc.k * (1 + rhoSet d (cellSet G I) y ^ sc.k) *
            ‖(S *ᵥ restrictTo (cellSet G I) x) y‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = _ := by rw [e]; ring
  · have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ sc.k))
      (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ sc.k * (δ ^ sc.k)⁻¹))
    refine h3.trans (le_of_eq ?_)
    ring

/-- The binomial expansion of `∂^r` around a point `a₀`:
`(w_y − w_b)^r = ∑_j binom(r, j)(w_y − w_{a₀})^j(w_{a₀} − w_b)^{r−j}`. -/
private theorem commOps_expand (w : Site l → ℝ) (S : Matrix (Site l) (Site l) ℂ)
    (U : Finset (Site l)) (x : Site l → ℂ) (a0 y : Site l) (r : ℕ) :
    (((commW w)^[r] S) *ᵥ restrictTo U x) y =
      ∑ j ∈ Finset.range (r + 1), ((w y - w a0 : ℝ) : ℂ) ^ j * (r.choose j : ℂ) *
        (S *ᵥ restrictTo U (fun b => ((w a0 - w b : ℝ) : ℂ) ^ (r - j) * x b)) y := by
  simp only [mulVec, dotProduct, commOps_iter_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((w y - w b : ℝ) : ℂ) = ((w y - w a0 : ℝ) : ℂ) + ((w a0 - w b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [restrictTo]
  split_ifs <;> ring

/-- The cell block of `∂^r S` with the weight `(1 + ρ_{·U})³`, `r + 3 ≤ k`:
`‖(1 + ρ_{·U})³ ∂^rS P_U x‖_{4,c} ≤ (1 + 2κ₊)^k K₀ ‖P_U x‖_{4/3,c}`. -/
private theorem commOps_block {d : RespData l} {sc : Schedule} {s δ Ab M₁ κp : ℝ}
    {G : Spatial.CellGrid l} {S : Matrix (Site l) (Site l) ℂ} {φ : Site l → ℝ} {r : ℕ}
    (hc : ∀ a, 0 < d.mass a) (hδ : 0 < δ) (hdk : sc.dw sc.k s = δ) (hk : sc.k ∈ sc.orders)
    (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) (hM : MatrixBounds sc d s G)
    (hA1 : 1 ≤ sc.A s) (hAb : sc.A s ≤ Ab) (hlam : 0 < sc.lamOp ∧ sc.lamOp ≤ 1)
    (hM1 : 1 ≤ M₁) (hκp : 0 ≤ κp) (hφ : IsLip φ) (hr : r + 3 ≤ sc.k)
    (I : Fin G.k₁ × Fin G.k₂) (hmass : ∑ a ∈ cellSet G I, d.mass a ≤ M₁)
    (hne : (cellSet G I).Nonempty)
    (hdiam : ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ κp) (x : Site l → ℂ) :
    wNorm 4 d.mass (fun y => (((1 + rhoSet d (cellSet G I) y) ^ 3 : ℝ) : ℂ) *
        (((commW (lipW d φ))^[r] S) *ᵥ restrictTo (cellSet G I) x) y) ≤
      (1 + 2 * κp) ^ sc.k *
        (2 ^ sc.k * (Ab ^ 2 + (δ ^ sc.k)⁻¹ * (Ab ^ (2 + dExp) * (M₁ + 1)))) *
        wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  set U := cellSet G I with hU
  set w := lipW d φ with hw
  set K₀ := 2 ^ sc.k * (Ab ^ 2 + (δ ^ sc.k)⁻¹ * (Ab ^ (2 + dExp) * (M₁ + 1))) with hK₀
  have hAb0 : 0 ≤ Ab := by linarith
  have hK₀0 : 0 ≤ K₀ := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
    (mul_nonneg (inv_nonneg.2 (pow_nonneg hδ.le _))
      (mul_nonneg (Real.rpow_nonneg hAb0 _) (by linarith))))
  obtain ⟨a0, ha0⟩ := hne
  set W := wNorm (4 / 3) d.mass (restrictTo U x) with hWdef
  have hW : 0 ≤ W := commOps_wNorm_nonneg hc0 _
  set vj : ℕ → Site l → ℂ := fun j =>
    restrictTo U (fun b => ((w a0 - w b : ℝ) : ℂ) ^ (r - j) * x b) with hvj
  have hvjW : ∀ j, wNorm (4 / 3) d.mass (vj j) ≤ κp ^ (r - j) * W := fun j =>
    commOps_wNorm_le_mul (by norm_num) hc0 (pow_nonneg hκp _) fun b => by
      simp only [hvj, restrictTo]
      split_ifs with hb
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
          ((commOps_lip hφ a0 b).trans (hdiam a0 ha0 b hb)) _) (norm_nonneg _)
      · simp
  refine (commOps_wNorm_dom (by norm_num) hc0 (Finset.range (r + 1))
    (fun j => (r.choose j : ℝ) * (1 + κp) ^ j) (fun j => by positivity)
    (fun j y => (((1 + rhoSet d U y) ^ sc.k : ℝ) : ℂ) * (S *ᵥ vj j) y) _ fun y => ?_).trans ?_
  · have hρ := commOps_rhoSet_nonneg d U y
    have hwy : |w y - w a0| ≤ (1 + κp) * (1 + rhoSet d U y) := by
      obtain ⟨b, hb, e⟩ := commOps_rhoSet_eq d ⟨a0, ha0⟩ y
      have h1 := commOps_lip (d := d) hφ y a0
      have h2 := commOps_rho_triangle d y b a0
      have h3 := hdiam b hb a0 ha0
      nlinarith
    rw [commOps_expand w S U x a0 y r, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc (1 + rhoSet d U y) ^ 3 * ‖∑ j ∈ Finset.range (r + 1), ((w y - w a0 : ℝ) : ℂ) ^ j *
          (r.choose j : ℂ) * (S *ᵥ vj j) y‖
        ≤ (1 + rhoSet d U y) ^ 3 * ∑ j ∈ Finset.range (r + 1),
            ‖((w y - w a0 : ℝ) : ℂ) ^ j * (r.choose j : ℂ) * (S *ᵥ vj j) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 + κp) ^ j *
            ‖(((1 + rhoSet d U y) ^ sc.k : ℝ) : ℂ) * (S *ᵥ vj j) y‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjr : j + 3 ≤ sc.k := by
            have := Finset.mem_range.1 hj
            omega
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Complex.norm_natCast]
          have h1 : |w y - w a0| ^ j ≤ ((1 + κp) * (1 + rhoSet d U y)) ^ j :=
            pow_le_pow_left₀ (abs_nonneg _) hwy j
          have h2 : (1 + rhoSet d U y) ^ (3 + j) ≤ (1 + rhoSet d U y) ^ sc.k :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hn : 0 ≤ ‖(S *ᵥ vj j) y‖ := norm_nonneg _
          have hch : (0 : ℝ) ≤ r.choose j := Nat.cast_nonneg _
          have hκj : 0 ≤ (1 + κp) ^ j := by positivity
          calc (1 + rhoSet d U y) ^ 3 * (|w y - w a0| ^ j * (r.choose j : ℝ) *
                ‖(S *ᵥ vj j) y‖)
              ≤ (1 + rhoSet d U y) ^ 3 * (((1 + κp) * (1 + rhoSet d U y)) ^ j *
                  (r.choose j : ℝ) * ‖(S *ᵥ vj j) y‖) := by gcongr
            _ = (r.choose j : ℝ) * (1 + κp) ^ j *
                  ((1 + rhoSet d U y) ^ (3 + j) * ‖(S *ᵥ vj j) y‖) := by
                rw [mul_pow, pow_add]
                ring
            _ ≤ (r.choose j : ℝ) * (1 + κp) ^ j *
                  ((1 + rhoSet d U y) ^ sc.k * ‖(S *ᵥ vj j) y‖) := by gcongr
  · calc ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 + κp) ^ j *
          wNorm 4 d.mass (fun y => (((1 + rhoSet d U y) ^ sc.k : ℝ) : ℂ) * (S *ᵥ vj j) y)
        ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 + κp) ^ j * (K₀ * (κp ^ (r - j) * W)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            ((commOps_block0 hc hδ hdk hk hS hM hA1 hAb hlam I hmass hM1
              (fun b => ((w a0 - w b : ℝ) : ℂ) ^ (r - j) * x b)).trans
              (mul_le_mul_of_nonneg_left (hvjW j) hK₀0)) (by positivity)
      _ = K₀ * W * (1 + κp + κp) ^ r := by
          rw [add_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K₀ * W * (1 + 2 * κp) ^ sc.k := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK₀0 hW)
          rw [show 1 + κp + κp = 1 + 2 * κp by ring]
          exact pow_le_pow_right₀ (by linarith) (by omega)
      _ = _ := by ring

/-- Schur's test on the cells, with the cell packing (7.9) [eq-A8-8-278] at `b' = 3`, turns the
cell blocks into the `2 → 2`, `4/3,c → 4,c` and `2 → 4,c` bounds. -/
private theorem commOps_assemble {d : RespData l} {G : Spatial.CellGrid l}
    {T : Matrix (Site l) (Site l) ℂ} {κp P M₁ K₁ : ℝ} (hc : ∀ a, 0 < d.mass a) (hP0 : 0 ≤ P)
    (hP : ∀ B : Finset (Site l), B.Nonempty → (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ κp) →
      ∑ I, (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d B x)) ^ (-(3 : ℝ)) ≤ P)
    (hcell : ∀ I, (cellSet G I).Nonempty ∧
      ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ κp)
    (hM1 : 1 ≤ M₁) (hmass : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ M₁) (hK1 : 0 ≤ K₁)
    (hblock : ∀ I x, wNorm 4 d.mass (fun y => (((1 + rhoSet d (cellSet G I) y) ^ 3 : ℝ) : ℂ) *
      (T *ᵥ restrictTo (cellSet G I) x) y) ≤
        K₁ * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x)) :
    OpNormLe T (P * K₁ * M₁ ^ 2) ∧ ∀ x : Site l → ℂ,
      wNorm 4 d.mass (T *ᵥ x) ≤ P * K₁ * M₁ ^ 2 * wNorm (4 / 3) d.mass x ∧
      wNorm 4 d.mass (T *ᵥ x) ≤ P * K₁ * M₁ ^ 2 * Real.sqrt (sqSum x) := by
  classical
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  have hmemJ : ∀ J y, y ∈ cellSet G J ↔ G.cell y = J := fun J y => by
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨KK, hKKdef⟩ : ∃ KK : (Fin G.k₁ × Fin G.k₂) → (Fin G.k₁ × Fin G.k₂) → ℝ,
      KK = fun J I =>
        min ((⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d (cellSet G J) x)) ^ (-(3 : ℝ)))
          ((⨅ x : {x // G.cell x = J}, (1 + 1 * rhoSet d (cellSet G I) x)) ^ (-(3 : ℝ))) :=
    ⟨_, rfl⟩
  have hinf1 : ∀ (B : Finset (Site l)) (I : Fin G.k₁ × Fin G.k₂) (y : Site l), G.cell y = I →
      1 ≤ (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d B x)) := by
    intro B I y hy
    have : Nonempty {x // G.cell x = I} := ⟨⟨y, hy⟩⟩
    refine le_ciInf fun x => ?_
    have := commOps_rhoSet_nonneg d B x.val
    linarith
  have hinf2 : ∀ (B : Finset (Site l)) (I : Fin G.k₁ × Fin G.k₂) (y : Site l), G.cell y = I →
      (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d B x)) ≤ 1 + 1 * rhoSet d B y :=
    fun B I y hy => ciInf_le (Finite.bddBelow_range
      (fun x : {x // G.cell x = I} => 1 + 1 * rhoSet d B x)) ⟨y, hy⟩
  have hinf0 : ∀ (B : Finset (Site l)) (I : Fin G.k₁ × Fin G.k₂),
      0 ≤ (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d B x)) := by
    intro B I
    refine Real.iInf_nonneg fun x => ?_
    have := commOps_rhoSet_nonneg d B x.val
    linarith
  have hKK0 : ∀ J I, 0 ≤ KK J I := fun J I => by
    rw [hKKdef]
    exact le_min (Real.rpow_nonneg (hinf0 _ _) _) (Real.rpow_nonneg (hinf0 _ _) _)
  have hneg : ∀ t : ℝ, 0 < t → (t ^ 3)⁻¹ = t ^ (-(3 : ℝ)) := fun t ht => by
    rw [Real.rpow_neg ht.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hKK : ∀ J I y, G.cell y = J →
      ((1 + rhoSet d (cellSet G I) y) ^ 3)⁻¹ ≤ KK J I := by
    intro J I y hy
    have hρ := commOps_rhoSet_nonneg d (cellSet G I) y
    rw [hneg _ (by linarith), hKKdef]
    refine le_min ?_ ?_
    · obtain ⟨b, hb, e⟩ := commOps_rhoSet_eq d (hcell I).1 y
      have h1 := hinf1 (cellSet G J) I b ((hmemJ I b).1 hb)
      have h2 := hinf2 (cellSet G J) I b ((hmemJ I b).1 hb)
      refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by norm_num)
      have h3 := commOps_rhoSet_le d ((hmemJ J y).2 hy) b
      rw [e, commOps_rho_symm d y b]
      linarith
    · have h1 := hinf1 (cellSet G I) J y hy
      have h2 := hinf2 (cellSet G I) J y hy
      refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by norm_num)
      linarith
  have hrow : ∀ J, ∑ I, KK J I ≤ P := fun J => by
    rw [hKKdef]
    exact (Finset.sum_le_sum fun I _ => min_le_left _ _).trans (hP _ (hcell J).1 (hcell J).2)
  have hcol : ∀ I, ∑ J, KK J I ≤ P := fun I => by
    rw [hKKdef]
    exact (Finset.sum_le_sum fun J _ => min_le_right _ _).trans (hP _ (hcell I).1 (hcell I).2)
  have hdecomp : ∀ x : Site l → ℂ, T *ᵥ x = ∑ I, T *ᵥ restrictTo (cellSet G I) x := fun x => by
    rw [← mulVec_sum]
    congr 1
    funext a
    simp only [Finset.sum_apply, restrictTo, hmemJ]
    rw [Finset.sum_ite_eq]
    simp
  have hsupp : ∀ J (z : Site l → ℂ), ∀ a ∉ cellSet G J, restrictTo (cellSet G J) z a = 0 :=
    fun J z a ha => by simp only [restrictTo, ite_eq_right ha]
  have hhold : ∀ J (z : Site l → ℂ) {p q : ℝ}, 0 < p → p ≤ q → 1 / p - 1 / q ≤ 1 →
      wNorm p d.mass (restrictTo (cellSet G J) z) ≤
        M₁ * wNorm q d.mass (restrictTo (cellSet G J) z) := fun J z p q hp hpq h1 =>
    commOps_holder_le hp hpq h1 hc (cellSet G J) (hmass J) hM1 _ (hsupp J z)
  have ha : ∀ (x : Site l → ℂ) J, wNorm 4 d.mass (restrictTo (cellSet G J) (T *ᵥ x)) ≤
      ∑ I, KK J I * (K₁ * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x)) := by
    intro x J
    refine (commOps_wNorm_dom (by norm_num) hc0 Finset.univ (KK J) (hKK0 J)
      (fun I y => (((1 + rhoSet d (cellSet G I) y) ^ 3 : ℝ) : ℂ) *
        (T *ᵥ restrictTo (cellSet G I) x) y) _ fun y => ?_).trans
      (Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hblock I x) (hKK0 J I))
    by_cases hy : y ∈ cellSet G J
    · change ‖(if y ∈ cellSet G J then (T *ᵥ x) y else 0)‖ ≤ _
      rw [ite_eq_left hy, hdecomp x, Finset.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [norm_mul, Complex.norm_real]
      have hρ := commOps_rhoSet_nonneg d (cellSet G I) y
      have hpos : 0 < (1 + rhoSet d (cellSet G I) y) ^ 3 := by positivity
      rw [Real.norm_of_nonneg hpos.le]
      have h1 := hKK J I y ((hmemJ J y).1 hy)
      calc ‖(T *ᵥ restrictTo (cellSet G I) x) y‖
          = ((1 + rhoSet d (cellSet G I) y) ^ 3)⁻¹ * ((1 + rhoSet d (cellSet G I) y) ^ 3 *
              ‖(T *ᵥ restrictTo (cellSet G I) x) y‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ KK J I * ((1 + rhoSet d (cellSet G I) y) ^ 3 *
              ‖(T *ᵥ restrictTo (cellSet G I) x) y‖) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    · change ‖(if y ∈ cellSet G J then (T *ᵥ x) y else 0)‖ ≤ _
      rw [ite_eq_right hy, norm_zero]
      exact Finset.sum_nonneg fun I _ => mul_nonneg (hKK0 J I) (norm_nonneg _)
  have hWV : ∀ (x : Site l → ℂ) I, wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) ≤
      M₁ * wNorm 2 d.mass (restrictTo (cellSet G I) x) := fun x I =>
    hhold I x (by norm_num) (by norm_num) (by norm_num)
  have ha2 : ∀ (x : Site l → ℂ) J, wNorm 4 d.mass (restrictTo (cellSet G J) (T *ᵥ x)) ≤
      ∑ I, KK J I * (K₁ * M₁ * wNorm 2 d.mass (restrictTo (cellSet G I) x)) := fun x J =>
    (ha x J).trans (Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hWV x I) hK1) (hKK0 J I))
  have hn : ∀ (p : ℝ) (z : Site l → ℂ), 0 ≤ wNorm p d.mass z := fun p z =>
    commOps_wNorm_nonneg hc0 z
  have hKM : 0 ≤ K₁ * M₁ := mul_nonneg hK1 (by linarith)
  -- the `2 → 4,c` bound before the factor `M₁`
  have h24 : ∀ x : Site l → ℂ, wNorm 4 d.mass (T *ᵥ x) ≤ P * (K₁ * M₁) * wNorm 2 d.mass x := by
    intro x
    rw [commOps_wNorm_cells (by norm_num) hc0 G (T *ᵥ x), commOps_wNorm_cells (by norm_num) hc0 G x]
    refine (commOps_lp_anti (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) fun J => hn _ _).trans ?_
    refine (commOps_schur (by norm_num) hP0 KK hKK0 hrow hcol _ _ (fun J => hn _ _)
      (fun I => mul_nonneg hKM (hn _ _)) (ha2 x)).trans (le_of_eq ?_)
    rw [commOps_lp_smul (by norm_num) hKM fun I => hn _ _]
    ring
  have hM2 : M₁ ≤ M₁ ^ 2 := by nlinarith
  refine ⟨fun x => ?_, fun x => ⟨?_, ?_⟩⟩
  · -- `2 → 2`
    have key : wNorm 2 d.mass (T *ᵥ x) ≤ P * K₁ * M₁ ^ 2 * wNorm 2 d.mass x := by
      rw [commOps_wNorm_cells (by norm_num) hc0 G (T *ᵥ x)]
      have h1 : (∑ J, wNorm 2 d.mass (restrictTo (cellSet G J) (T *ᵥ x)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (∑ J, (M₁ * wNorm 4 d.mass (restrictTo (cellSet G J) (T *ᵥ x))) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) :=
        commOps_lp_mono (by norm_num) (fun J => hn _ _) fun J =>
          hhold J _ (by norm_num) (by norm_num) (by norm_num)
      rw [commOps_lp_smul (by norm_num) (by linarith) fun J => hn _ _] at h1
      refine h1.trans ?_
      have h2 := commOps_schur (by norm_num : (1 : ℝ) ≤ 2) hP0 KK hKK0 hrow hcol _ _
        (fun J => hn _ _) (fun I => mul_nonneg hKM (hn _ _)) (ha2 x)
      rw [commOps_lp_smul (by norm_num) hKM fun I => hn _ _,
        ← commOps_wNorm_cells (by norm_num) hc0 G x] at h2
      calc M₁ * (∑ J, wNorm 4 d.mass (restrictTo (cellSet G J) (T *ᵥ x)) ^ (2 : ℝ)) ^
            (1 / (2 : ℝ)) ≤ M₁ * (P * (K₁ * M₁ * wNorm 2 d.mass x)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = P * K₁ * M₁ ^ 2 * wNorm 2 d.mass x := by ring
    rw [commOps_wNorm_two, commOps_wNorm_two] at key
    have hC : 0 ≤ P * K₁ * M₁ ^ 2 := by positivity
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2
    have hsq : ∀ z : Site l → ℂ, 0 ≤ sqSum z := fun z => Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [Real.sq_sqrt (hsq _), mul_pow, Real.sq_sqrt (hsq _)] at h3
    exact h3
  · -- `4/3,c → 4,c`
    rw [commOps_wNorm_cells (by norm_num) hc0 G (T *ᵥ x)]
    refine (commOps_lp_anti (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 4) fun J => hn _ _).trans ?_
    refine (commOps_schur (by norm_num) hP0 KK hKK0 hrow hcol _ _ (fun J => hn _ _)
      (fun I => mul_nonneg hK1 (hn _ _)) (ha x)).trans ?_
    rw [commOps_lp_smul (by norm_num) hK1 fun I => hn _ _,
      ← commOps_wNorm_cells (by norm_num) hc0 G x]
    have := hn (4 / 3) x
    calc P * (K₁ * wNorm (4 / 3) d.mass x) = P * K₁ * 1 * wNorm (4 / 3) d.mass x := by ring
      _ ≤ P * K₁ * M₁ ^ 2 * wNorm (4 / 3) d.mass x := by gcongr; nlinarith
  · -- `2 → 4,c`
    refine (h24 x).trans ?_
    rw [commOps_wNorm_two]
    have := Real.sqrt_nonneg (sqSum x)
    calc P * (K₁ * M₁) * Real.sqrt (sqSum x) = P * K₁ * M₁ * Real.sqrt (sqSum x) := by ring
      _ ≤ P * K₁ * M₁ ^ 2 * Real.sqrt (sqSum x) := by gcongr

/-- §9.1.8: at a guarded state with a comparable grid, the matrix bounds of (7.17)
[eq-A17-17-635] and `0 ≤ q < 1`, the commutators `C_r^{op}`, `r ≤ k − 3`, of either orientation
have `2 → 2`, `4/3,c → 4,c` and `2 → 4,c` norms at most `C`, fixed after the guard, the schedule
and the comparability constants and uniform in the side and in `r`. -/
theorem comm_opBound (κm κp : ℝ) :
    ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin → 0 ≤ gp.q → gp.q < 1 →
      0 < κm → κm ≤ κp →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (r : ℕ) (G : Spatial.CellGrid l),
      RealSym H0 → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 0 ≤ s → IsLip φ →
      (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      r + 3 ≤ sc.k →
      OpNormLe (cOp (stateData' H0 E γ (Z, s)) φ r rev) C ∧
        ∀ x : Site l → ℂ,
          wNorm 4 (stateData' H0 E γ (Z, s)).mass (cOp (stateData' H0 E γ (Z, s)) φ r rev *ᵥ x) ≤
              C * wNorm (4 / 3) (stateData' H0 E γ (Z, s)).mass x ∧
            wNorm 4 (stateData' H0 E γ (Z, s)).mass
                (cOp (stateData' H0 E γ (Z, s)) φ r rev *ᵥ x) ≤
              C * Real.sqrt (sqSum x) :=
  by
  intro gp sc δ Amin hv hq0 hq1 hκm hκmp
  obtain ⟨-, horders, hδ, hdk, -, -, -, -, ⟨Ab, hAb⟩, hAmin1, hAmin, hlam0, hlam1⟩ := hv
  have hAb' : ∀ t, sc.A t ≤ Ab := fun t => hAb ⟨t, rfl⟩
  have hAb1 : 1 ≤ Ab := hAmin1.trans ((hAmin 0).trans (hAb' 0))
  obtain ⟨P, hP0, hP⟩ := probe_cellPacking κm κp κp 3 ⟨hκm, hκmp⟩ (by norm_num)
  have hκp : 0 ≤ κp := hκm.le.trans hκmp
  have hM1 : 1 ≤ max 1 (gp.KV * max 1 κp ^ 2) := le_max_left _ _
  have hK₀ : 0 < 2 ^ sc.k * (Ab ^ 2 + (δ ^ sc.k)⁻¹ *
      (Ab ^ (2 + dExp) * (max 1 (gp.KV * max 1 κp ^ 2) + 1))) := by
    have h1 : 0 ≤ (δ ^ sc.k)⁻¹ * (Ab ^ (2 + dExp) * (max 1 (gp.KV * max 1 κp ^ 2) + 1)) :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg hδ.le _))
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
    have h2 : 0 < Ab ^ 2 := by positivity
    positivity
  have hK₁ : 0 < (1 + 2 * κp) ^ sc.k * (2 ^ sc.k * (Ab ^ 2 + (δ ^ sc.k)⁻¹ *
      (Ab ^ (2 + dExp) * (max 1 (gp.KV * max 1 κp ^ 2) + 1)))) :=
    mul_pos (pow_pos (by linarith) _) hK₀
  refine ⟨P * ((1 + 2 * κp) ^ sc.k * (2 ^ sc.k * (Ab ^ 2 + (δ ^ sc.k)⁻¹ *
      (Ab ^ (2 + dExp) * (max 1 (gp.KV * max 1 κp ^ 2) + 1))))) *
      max 1 (gp.KV * max 1 κp ^ 2) ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ s Z φ rev r G hH hE hγ hγ1 hs hφ hp hg hcomp hM hr
  obtain ⟨hh, hc⟩ := commOps_mass_pos hH hγ hp
  have hk : sc.k ∈ sc.orders := by
    rcases horders with h | h <;> rw [h] <;> simp
  have hcell := fun I => commOps_cell_facts hh hcomp I
  have hmass : ∀ I, ∑ a ∈ cellSet G I, (stateData' H0 E γ (Z, s)).mass a ≤
      max 1 (gp.KV * max 1 κp ^ 2) := fun I =>
    commOps_cell_mass (fun a => (hc a).le) hg.2.2.2.2.1 (hcell I).1 (hcell I).2
  have hS : (if rev then (stateData' H0 E γ (Z, s)).Cᴴ else (stateData' H0 E γ (Z, s)).C) ∈
      ({(stateData' H0 E γ (Z, s)).C, (stateData' H0 E γ (Z, s)).Cᴴ} :
        Set (Matrix (Site l) (Site l) ℂ)) := by
    cases rev <;> simp
  exact commOps_assemble hc hP0.le (fun B hB hdiam => by
      have := hP l (stateData' H0 E γ (Z, s)) G B 1 hh hB one_pos le_rfl hcomp
        (fun a ha b hb => by rw [_root_.one_zpow, mul_one]; exact hdiam a ha b hb)
      rwa [_root_.one_zpow, mul_one] at this) hcell hM1 hmass hK₁.le
    (fun I x => commOps_block hc hδ (hdk s) hk hS hM (hAmin1.trans (hAmin s)) (hAb' s)
      ⟨hlam0, hlam1⟩ hM1 hκp hφ hr I (hmass I) (hcell I).1 (hcell I).2 x)

/-- §9.1.8: under the hypotheses of `comm_opBound`, the commutators `∂^bV₁`,
`b ≤ k − 3`, of the drift multiplier of (7.5), either orientation, have `ℓ²`
norm at most `C/√𝔪 = C√γ`, with `C` fixed after the guard, the schedule and the comparability
constants. -/
theorem comm_driftBound (κm κp : ℝ) :
    ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin → 0 ≤ gp.q → gp.q < 1 →
      0 < κm → κm ≤ κp →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (b : ℕ) (G : Spatial.CellGrid l),
      RealSym H0 → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 0 ≤ s → IsLip φ →
      (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      b + 3 ≤ sc.k →
      OpNormLe (vOp (stateData' H0 E γ (Z, s)) φ b rev) (C * Real.sqrt γ) :=
  by
  intro gp sc δ Amin hv hq0 hq1 hκm hκmp
  obtain ⟨C3, hC3, h3⟩ := commOps_kernel gp sc δ Amin hv
  obtain ⟨hk600, horders, hδ, hdk, -⟩ := hv
  obtain ⟨Cf, hCf, hf⟩ := probe_feedback gp.q (max 1 gp.J) (max 1 gp.J + 4 / δ ^ (4 * sc.k))
    gp.KV ⟨hq0, hq1⟩ (le_max_left _ _)
  have hKJ : 0 < max 1 gp.J := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨Cf + Real.sqrt (Cf * max 1 gp.J * C3), by positivity, ?_⟩
  intro l _ H0 E γ s Z φ rev b G hH hE hγ hγ1 hs hφ hp hg hcomp hM hbk
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH hγ hp
  have hh : 0 ≤ (stateData' H0 E γ (Z, s)).h := (div_pos hβ hm).le
  have hk : sc.k ∈ sc.orders := by
    rcases horders with h | h <;> rw [h] <;> simp
  have hJ2 : (stateData' H0 E γ (Z, s)).J (2 * sc.k) ≤ 4 / δ ^ (4 * sc.k) := by
    have h1 := hM.1 sc.k hk
    rw [hdk] at h1
    rw [le_div_iff₀ (pow_pos hδ _)]
    linarith
  have hJ0 : (stateData' H0 E γ (Z, s)).J 0 ≤ max 1 gp.J := hg.2.1.trans (le_max_right _ _)
  have hJ60 : (stateData' H0 E γ (Z, s)).J 60 ≤ max 1 gp.J + 4 / δ ^ (4 * sc.k) :=
    (commOps_J_split hh (by omega : 60 ≤ 2 * sc.k)).trans (add_le_add hJ0 hJ2)
  obtain ⟨-, h76, ⟨t₁, t₂, ht₂, ht, hv1, hV⟩, -⟩ := hf l (respHam' H0 Z) E
    (stateData' H0 E γ (Z, s)) hherm hreal hβ hm hν hG hg.1 hJ0 hJ60 hg.2.2.2.2.1
  obtain ⟨hCT, -, -, -, -, -, hmass, -⟩ := resp_markov hherm hreal (stateData' H0 E γ (Z, s))
    hm hβ hν hG ⟨hq0, hq1⟩ hg.1
  have hI := h3 l H0 E γ s Z b G hγ hg hM hbk
  have hsγ : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hmγ : Real.sqrt (stateData' H0 E γ (Z, s)).m = (Real.sqrt γ)⁻¹ := by
    change Real.sqrt (1 / γ) = _
    rw [one_div, Real.sqrt_inv]
  have hdir : OpNormLe (vOp (stateData' H0 E γ (Z, s)) φ b false)
      ((Cf + Real.sqrt (Cf * max 1 gp.J * C3)) * Real.sqrt γ) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have ht1 : 0 ≤ t₁ := (norm_nonneg _).trans (hv1 (0, 0))
      refine commOps_opNorm_mono hV ht₂ ?_
      rw [hmγ, div_inv_eq_mul] at ht
      have := Real.sqrt_nonneg (Cf * max 1 gp.J * C3)
      nlinarith
    · intro x
      set d := stateData' H0 E γ (Z, s) with hd
      have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
      have hD : ∀ a y, d.D a y = d.D y a := fun a y => by
        unfold RespData.D
        rw [← transpose_apply d.C a y, hCT]
        ring
      have hJ00 : 0 ≤ d.J 0 := (Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hc y).le (pow_nonneg (commOps_rho_nonneg d (0, 0) y) _))
          (sq_nonneg _)).trans (le_ciSup (Finite.bddAbove_range
            (fun a => ∑ y, d.mass y * d.rho a y ^ (2 * 0) * d.D a y ^ 2)) (0, 0))
      have hrow : ∀ a, ‖(vOp d φ b false *ᵥ x) a‖ ^ 2 ≤ Cf * max 1 gp.J * γ *
          (d.mass a * ∑ y, d.D a y * (1 + d.rho a y) ^ (2 * b) * ‖x y‖ ^ 2) := fun a => by
        rw [commOps_vOp_apply d φ hb x a]
        have h1 := h76 (fun y => ((lipW d φ a - lipW d φ y : ℝ) : ℂ) ^ b * x y) a
        rw [div_le_iff₀ (hc a)] at h1
        refine h1.trans ?_
        have hmd : d.m = 1 / γ := rfl
        rw [hmd, div_div_eq_mul_div, div_one]
        have hsum : ∑ y, d.D a y * ‖((lipW d φ a - lipW d φ y : ℝ) : ℂ) ^ b * x y‖ ^ 2 ≤
            ∑ y, d.D a y * (1 + d.rho a y) ^ (2 * b) * ‖x y‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
            mul_comm b 2]
          have hD0 : 0 ≤ d.D a y := commOps_D_nonneg hm hh a y
          have hw : |lipW d φ a - lipW d φ y| ^ (2 * b) ≤ (1 + d.rho a y) ^ (2 * b) :=
            pow_le_pow_left₀ (abs_nonneg _)
              ((commOps_lip hφ a y).trans (by linarith [commOps_rho_nonneg d a y])) _
          have := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖x y‖)
          nlinarith
        have hS0 : 0 ≤ ∑ y, d.D a y * ‖((lipW d φ a - lipW d φ y : ℝ) : ℂ) ^ b * x y‖ ^ 2 :=
          Finset.sum_nonneg fun y _ => mul_nonneg (commOps_D_nonneg hm hh a y) (sq_nonneg _)
        have hCJ : Cf * d.J 0 * γ ≤ Cf * max 1 gp.J * γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ0 hCf.le) hγ.le
        calc Cf * d.J 0 * γ * (∑ y, d.D a y *
              ‖((lipW d φ a - lipW d φ y : ℝ) : ℂ) ^ b * x y‖ ^ 2) * d.mass a
            ≤ Cf * max 1 gp.J * γ * (∑ y, d.D a y * (1 + d.rho a y) ^ (2 * b) * ‖x y‖ ^ 2) *
                d.mass a := by
              gcongr
              exact (hc a).le
          _ = _ := by ring
      have hcol : ∀ y, ∑ a, d.mass a * d.D a y * (1 + d.rho a y) ^ (2 * b) ≤ C3 := fun y => by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
          ((le_ciSup (Finite.bddAbove_range
            (fun a => ∑ c, d.mass c * (1 + d.rho a c) ^ (2 * b) * d.D a c)) y).trans hI)
        rw [hD a y, commOps_rho_symm d a y]
        ring
      calc ∑ a, ‖(vOp d φ b false *ᵥ x) a‖ ^ 2
          ≤ ∑ a, Cf * max 1 gp.J * γ *
              (d.mass a * ∑ y, d.D a y * (1 + d.rho a y) ^ (2 * b) * ‖x y‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => hrow a
        _ = Cf * max 1 gp.J * γ * ∑ y, ‖x y‖ ^ 2 *
              ∑ a, d.mass a * d.D a y * (1 + d.rho a y) ^ (2 * b) := by
            rw [← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
        _ ≤ Cf * max 1 gp.J * γ * ∑ y, ‖x y‖ ^ 2 * C3 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hcol y) (sq_nonneg _))
              (mul_pos (mul_pos hCf hKJ) hγ).le
        _ = (Real.sqrt (Cf * max 1 gp.J * C3) * Real.sqrt γ) ^ 2 * ∑ y, ‖x y‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ.le, ← Finset.sum_mul]
            ring
        _ ≤ ((Cf + Real.sqrt (Cf * max 1 gp.J * C3)) * Real.sqrt γ) ^ 2 * ∑ y, ‖x y‖ ^ 2 := by
            gcongr
            linarith
  cases rev
  · exact hdir
  · rw [commOps_vOp_rev]
    exact commOps_opNorm_unit (by simp) (commOps_opNorm_adj hdir)

/-- §9.1.7 (the dyadic annuli argument for `I_{2b}`): under the guard of order 40
and the matrix bounds, `I_{2b} ≤ C` for `b ≤ k − 3`, with `C` fixed after the guard and the
schedule. -/
theorem comm_kernelMoment :
    ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (b : ℕ) (G : Spatial.CellGrid l), 0 < γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      b + 3 ≤ sc.k →
      (stateData' H0 E γ (Z, s)).I (2 * b) ≤ C :=
  commOps_kernel

end Anderson2D.Flow
