module

public import AndersonEdge.Jump.Cells
public import AndersonEdge.Jump.Form
public import AndersonEdge.Jump.Frozen
public import AndersonEdge.Jump.Kernel
public import AndersonEdge.Jump.Pairing
public import AndersonEdge.Jump.Root
public import AndersonEdge.Jump.Scales
public import AndersonEdge.Jump.State
public import AndersonEdge.Response.Record
public import AndersonEdge.Restart.Record

/-!
# The output of the change and the next leg

The conclusion of §35 [sec:compress] as one record at the node of the time `i`, and its use as the
start of the leg from `i` of §34.1 [sub:response-1].
-/

@[expose] public section

open Matrix Finset MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- **The conclusion of §35 [sec:compress]** at the state `(Z, s)`, `s = r + X`, of the matrix `H₀`,
for the diagonal `U = d − Pd`: the start record of the next leg for `H₀ + diag(U)` with the low
data `c`
and the order `k`; the pair of states with (35.5) [eq:I5] and (35.14) [eq:I15] in the norm of order
`m` with the error `ε`; the uniqueness of the root; (35.20) [eq:I21]; and `|U| ≤ 1`. -/
structure JumpOut {l : ℕ} [NeZero l] (c : LegLow) (k m : ℕ) (Ck bi e b ε CG r X : ℝ) (m₀ : ℂ)
    (G : Spatial.CellGrid l) (H0 : Matrix (Site l) (Site l) ℂ) (U : Site l → ℝ) (E γ : ℝ)
    (Z : Site l → ℝ) : Prop where
  /-- The start record for the new matrix at the same potential and the same time. -/
  start : StartState c k Ck bi e m₀ G (H0 + diagonal fun x => (U x : ℂ)) E γ (r + X) Z
  /-- (35.5) [eq:I5] and (35.14) [eq:I15]. -/
  pair : JumpPair m b ε (stateData' H0 E γ (Z, r + X))
    (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ (Z, r + X))
  /-- The root is the only positive root of the new matrix. -/
  unique : ∀ ν' : Site l → ℂ,
    IsPositiveRoot (respHam' (H0 + diagonal fun x => (U x : ℂ)) Z) E (remVar γ (r + X)) ν' →
      ν' = (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ (Z, r + X)).ν
  /-- (35.20) [eq:I21]. -/
  kernel : KernelStart (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ (Z, r + X)) CG r X
  /-- The change of the matrix is at most one at every site. -/
  small : ∀ x, |U x| ≤ 1

/-! ### The low data with the loss -/

/-- The gap constant of the low data with the loss `τ`. -/
private theorem output_marked_qin (c : LegLow) (τ : ℝ) : (c.marked τ).qin = c.qin + τ := rfl

/-- The form constants of the low data with the loss `τ`. -/
private theorem output_marked_form (c : LegLow) (τ : ℝ) :
    (c.marked τ).b = c.b - τ ∧ (c.marked τ).B = c.B + τ := ⟨rfl, rfl⟩

/-- The bounds of the moments of the low data with the loss `τ`. -/
private theorem output_marked_K (c : LegLow) (τ : ℝ) (j : ℕ) : (c.marked τ).K j = c.K j + τ := rfl

/-- The comparison constants of the partition do not change. -/
private theorem output_marked_part (c : LegLow) (τ : ℝ) :
    (c.marked τ).κm = c.κm ∧ (c.marked τ).κp = c.κp := ⟨rfl, rfl⟩

/-! ### Real symmetric matrices, weights and the root step -/

/-- The weight decreases with its order. -/
private theorem output_jumpW_anti {l : ℕ} [NeZero l] {ℓ : ℝ} (hℓ : 0 < ℓ) {m m' : ℕ} (h : m ≤ m')
    (x y : Site l) : jumpW ℓ m' x y ≤ jumpW ℓ m x y := by
  unfold jumpW
  have h1 : 1 ≤ 1 + (torusDist x y : ℝ) / ℓ := by
    have : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
    linarith
  gcongr

/-- A weighted bound of one order gives the bounds of lower orders. -/
private theorem output_wBound_anti {l : ℕ} [NeZero l] {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) {m m' : ℕ}
    (h : m ≤ m')
    {K : Matrix (Site l) (Site l) ℂ} (hK : WBound ℓ m' K t) : WBound ℓ m K t := fun x y =>
  (hK x y).trans (mul_le_mul_of_nonneg_left (output_jumpW_anti hℓ h x y) ht)

/-- A constant `C ≥ 0` is at most `e^{Cb}` for `b ≥ 1`. -/
private theorem output_exp_absorb {C b : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b) : C ≤ Real.exp (C * b) := by
  have h2 := Real.add_one_le_exp (C * b)
  have h3 : C * 1 ≤ C * b := mul_le_mul_of_nonneg_left hb hC
  linarith

/-- A real diagonal is real symmetric. -/
private theorem output_real_diag {l : ℕ} [NeZero l] (V : Site l → ℝ) :
    RealSym (diagonal fun x => (V x : ℂ) : Matrix (Site l) (Site l) ℂ) := by
  refine ⟨?_, fun x z => ?_⟩
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x
    simp
  · by_cases h : x = z
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h]

/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem output_real_add {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by simp [hA.2 x z, hB.2 x z]⟩

/-- The difference of two real symmetric matrices is real symmetric. -/
private theorem output_real_sub {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A - B) :=
  ⟨hA.1.sub hB.1, fun x z => by simp [hA.2 x z, hB.2 x z]⟩

/-- A finite sum of real symmetric matrices is real symmetric. -/
private theorem output_real_sum {l : ℕ} [NeZero l] {n : ℕ} {B : Fin n → Matrix (Site l) (Site l) ℂ}
    (hB : ∀ j, RealSym (B j)) : RealSym (∑ j, B j) := by
  classical
  exact Finset.sum_induction _ RealSym (fun _ _ => output_real_add)
    ⟨Matrix.isHermitian_zero, by simp⟩ fun j _ => hB j

/-- The root of the new matrix, §35.3 [sub:compress-4]: from the change of the quadratic term and
the frozen inverse to the pair of states with the error `e^{−L/16 + C₀b}`. The constant `C₀` depends
on `κ` and `m` only. -/
private theorem output_root (κ : ℝ) (m : ℕ) (hκ : 0 ≤ κ) (hm : 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h E r b Lc q : ℝ) (Z₁ e Pe : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l)
    (H0 : Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ),
    JumpIn κ (2 * m) u h E r b Z₁ (fun x => -e x) cg B d → 3 ≤ Lc → JumpMoved h Lc e Pe →
    (∀ x, ∑ z with (torusDist x z : ℝ) ≤ ellOf d, |e z| ≤ u ^ κ) → RealSym H0 →
    p ∈ rootDomain' H0 E (1 / u) → d = stateData' H0 E (1 / u) p →
    Real.log l ≤ Real.exp b → 0 ≤ q → Real.exp (-b) ≤ 1 - q →
    AnalyticGap (analyticQ d.G d.β) q → C₀ * b ≤ Lc / 32 →
      p ∈ rootDomain' (H0 + diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) E (1 / u) ∧
      JumpPair m b (Real.exp (-(Lc / 16) + C₀ * b)) d
        (stateData' (H0 + diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) E (1 / u) p) := by
  obtain ⟨C₁, h1, H1⟩ := jump_quad κ m hκ hm
  obtain ⟨C₂, h2, H2⟩ := moved_mass κ m hκ hm
  obtain ⟨C₃, h3, H3⟩ := jump_root m hm
  set A : ℝ := 2 ^ (m + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  refine ⟨C₁ + C₂ + C₃ + 2 * A + 3 + C₁, by nlinarith, ?_⟩
  intro l _ u h E r b Lc q Z₁ e Pe nl cg B d H0 p HI hL hM hball hH hp hd hl hq hqb hgap hsm
  obtain ⟨hdm, hdβ, hhl, -, -, -, -, hG, -⟩ := jumpIn_basic HI
  obtain ⟨hu, hr, hb, hlu⟩ := HI.range
  have hh := HI.scale.mesh
  have hu0 : 0 < u := by linarith
  have hhl1 : 1 ≤ h * ellOf d := by
    rw [hhl]
    have : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith)
    nlinarith
  have hℓ1 : 1 ≤ ellOf d := by
    have h0 : 0 < ellOf d := by
      by_contra hc
      have : h * ellOf d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.1.le (not_lt.1 hc)
      linarith
    nlinarith
  have hℓ0 : 0 < ellOf d := by linarith
  have hq1 := H1 l u h E r b Lc Z₁ e Pe nl cg B d HI hL hM hball
  have hm1 := (H2 l u h (ellOf d) b Lc e Pe hu hb hlu hh.1 hh.2 hhl1 (by linarith) hM hball).2.2
  have hw : WBound (ellOf d) m d.G (Real.exp b) :=
    output_wBound_anti hℓ0 (Real.exp_pos _).le (by omega) HI.weight
  have hmU : WMass (ellOf d) m (fun z => ‖((e z - Pe z : ℝ) : ℂ)‖) (Real.exp (C₂ * b)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hm1
  set t : ℝ := Real.exp (-(Lc / 16) + C₁ * b) with ht
  set J : ℝ := Real.exp (C₂ * b) with hJ
  have hAe : A ≤ Real.exp (A * b) := output_exp_absorb (by linarith) hb
  have hb0 : 0 ≤ b := by linarith
  have hsmall : A * J * t ≤ 1 := by
    calc A * J * t ≤ Real.exp (A * b) * J * t := by gcongr
      _ = Real.exp (A * b + C₂ * b + (-(Lc / 16) + C₁ * b)) := by
          rw [hJ, ht, ← Real.exp_add, ← Real.exp_add]
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith
  have hs2 : 2 ^ (m + 1) * J * t ≤ 1 / 2 := by
    have : A = 2 * 2 ^ (m + 1) := by rw [hA, pow_succ]; ring
    rw [this] at hsmall
    linarith
  obtain ⟨hdet, hfr⟩ := frozen_inverse hℓ0 hG (Real.exp_pos b).le (Real.exp_pos _).le
    (Real.exp_pos _).le hw hmU hq1 hs2
  -- the error of the frozen inverse is one exponential
  have ht1 : t ≤ Real.exp b := by
    rw [ht]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  set n : ℝ := Lc / 16 - (C₁ + C₂ + 2 * A + 3) * b with hn
  have herr : t * (1 + 2 ^ (m + 2) * J * (Real.exp b + t)) ≤ Real.exp (-n) := by
    have hJ1 : 1 ≤ J := Real.one_le_exp (by positivity)
    have hE1 : 1 ≤ Real.exp b := Real.one_le_exp hb0
    have hAJ : 1 ≤ A * J := by nlinarith
    calc t * (1 + A * J * (Real.exp b + t)) ≤ t * (3 * (A * J) * Real.exp b) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have h5 : A * J * (Real.exp b + t) ≤ A * J * (2 * Real.exp b) := by gcongr; linarith
          nlinarith [mul_le_mul hAJ hE1 zero_le_one (by linarith)]
      _ ≤ t * (Real.exp (2 * b) * (Real.exp (A * b) * J) * Real.exp b) := by
          have h3e : 3 ≤ Real.exp (2 * b) := by
            have := Real.add_one_le_exp (2 * b); linarith
          gcongr
      _ = Real.exp (-(Lc / 16) + C₁ * b + (2 * b + (A * b + C₂ * b) + b)) := by
          rw [ht, hJ]; simp only [Real.exp_add]
      _ ≤ Real.exp (-n) := by
          refine Real.exp_le_exp.2 ?_
          rw [hn]
          nlinarith
  have hfr' : WBound (ellOf d) m ((d.G⁻¹ + diagonal fun x => ((e x - Pe x : ℝ) : ℂ))⁻¹ - d.G)
      (Real.exp (-n)) := fun x y =>
    (hfr x y).trans (mul_le_mul_of_nonneg_right herr (by unfold jumpW; positivity))
  have hγ : 0 < 1 / u := by positivity
  have hγ1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; linarith
  obtain ⟨g1, g2⟩ := H3 l E (1 / u) b n q H0 (fun x => e x - Pe x) p d hγ hγ1 hb hl hH hp hd
    (by rw [hdm]; exact hlu) hℓ1 hq hqb hgap HI.low hw hdet hfr' (by rw [hn]; nlinarith)
  refine ⟨g1, ?_⟩
  have hle : Real.exp (-n + C₃ * b) ≤
      Real.exp (-(Lc / 16) + (C₁ + C₂ + C₃ + 2 * A + 3 + C₁) * b) := by
    refine Real.exp_le_exp.2 ?_
    rw [hn]
    nlinarith
  exact { g2 with
    range := ⟨hb, (Real.exp_pos _).le⟩
    near := fun x y => (g2.near x y).trans
      (mul_le_mul_of_nonneg_right hle (by unfold jumpW; positivity)) }

/-- One constant above a finite family of constants. -/
private theorem output_common {s : Finset ℕ} (C : ℕ → ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ j ∈ s, C j ≤ K := by
  refine ⟨1 + ∑ j ∈ s, |C j|, by have := Finset.sum_nonneg fun j (_ : j ∈ s) => abs_nonneg (C j)
                                 linarith, fun j hj => ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j)) hj
  have h2 := le_abs_self (C j)
  linarith

/-- The two states of a pair have the same length `ℓ`: it is a function of the size and of the
variance, which are equal by the record of the pair. -/
private theorem output_ell {l : ℕ} [NeZero l] {m : ℕ} {b ε : ℝ} {d d' : RespData l}
    (H : JumpPair m b ε d d') : ellOf d' = ellOf d := by
  have h : d'.h = d.h := by
    unfold RespData.h
    rw [H.size_eq, H.var_eq]
  unfold ellOf
  rw [h]

/-- The weight at the length of a state is nonnegative. -/
private theorem output_jumpW_ell_nonneg {l : ℕ} [NeZero l] (d : RespData l) (m : ℕ) (x y : Site l) :
    0 ≤ jumpW (ellOf d) m x y := by
  unfold jumpW ellOf
  positivity

/-- The weight on the diagonal is at most one. -/
private theorem output_jumpW_diag_le {l : ℕ} [NeZero l] (d : RespData l) (m : ℕ) (x : Site l) :
    jumpW (ellOf d) m x x ≤ 1 := by
  unfold jumpW
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have : 0 ≤ (torusDist x x : ℝ) / ellOf d := by
    unfold ellOf
    positivity
  linarith

/-- `4 ≤ e²`. -/
private theorem output_four_le_exp : (4 : ℝ) ≤ Real.exp 2 := by
  have h43 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have := Real.exp_one_gt_d9
  rw [h43]
  nlinarith

/-- The bound of the new field and of `1/y⁺` from the pair of states:
`|ν⁺_x| + 1/y⁺_x ≤ e^{b+2}`. -/
private theorem output_node_cap {l : ℕ} [NeZero l] {κ u h E r b ε : ℝ} {m m' : ℕ}
    {Z₁ Z₂ : Site l → ℝ} {nl : ℕ}
    {cg : Fin nl → Spatial.CellGrid l} {B : Fin nl → Matrix (Site l) (Site l) ℂ} {d d' : RespData l}
    (HI : JumpIn κ m' u h E r b Z₁ Z₂ cg B d) (hP : JumpPair m b ε d d')
    (hε : Real.exp b * ε ≤ 1 / 4) (x : Site l) :
    ‖d'.ν x‖ + 1 / d'.y x ≤ Real.exp (b + 2) := by
  obtain ⟨-, -, -, -, hdiag, hy, -, -, -⟩ := jumpIn_basic HI
  obtain ⟨-, -, q3, -⟩ := HI.range
  obtain ⟨f1, f2, -⟩ := jump_field hP (by linarith) x
  have hyx := hy x
  have hylow := HI.low x
  have hE1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  have g1 : ‖d.ν x‖ ≤ Real.exp b := by
    rw [hdiag x]
    refine (HI.weight x x).trans ?_
    have := output_jumpW_diag_le d m' x
    nlinarith
  have g2 : 3 / 4 * d.y x ≤ d'.y x := by
    have := (abs_le.1 f2).1
    have h44 : 3 / 4 ≤ d'.y x / d.y x := by linarith
    rwa [le_div_iff₀ hyx] at h44
  have g3 : 1 / d'.y x ≤ 2 * Real.exp b := by
    have h45 : 3 / 4 * Real.exp (-b) ≤ d'.y x := by linarith
    have h46 : 0 < 3 / 4 * Real.exp (-b) := by positivity
    refine (one_div_le_one_div_of_le h46 h45).trans ?_
    rw [Real.exp_neg, one_div, mul_inv, inv_inv]
    norm_num
    linarith
  have g4 : ‖d'.ν x‖ ≤ Real.exp b + 1 := by
    have h47 : ‖d'.ν x‖ ≤ ‖d'.ν x - d.ν x‖ + ‖d.ν x‖ := by
      simpa using norm_add_le (d'.ν x - d.ν x) (d.ν x)
    have h48 : ε ≤ 1 := by nlinarith [hP.range.2]
    linarith
  rw [Real.exp_add]
  have := output_four_le_exp
  nlinarith

/-- The bound of `|U|` in terms of the scales is at most one. -/
private theorem output_node_small {κ u b C₄ L : ℝ} (hκ : 0 ≤ κ) (hu : 1 ≤ u) (hb : 1 ≤ b)
    (hub : Real.log u ≤ b) (h4 : 1 ≤ C₄) (hL : (C₄ + κ + 3) * b ≤ L) :
    C₄ * Real.exp (-L) * (3 * √(u ^ κ)) ≤ 1 := by
  have hu0 : 0 < u := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hpow : √(u ^ κ) ≤ Real.exp (κ * b) := by
    have h61 : u ^ κ ≤ Real.exp (κ * b) := by
      rw [Real.rpow_def_of_pos hu0]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have h62 : 1 ≤ Real.exp (κ * b) := Real.one_le_exp (by positivity)
    calc √(u ^ κ) ≤ √(Real.exp (κ * b) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by positivity)
  have e4 : C₄ ≤ Real.exp (C₄ * b) := output_exp_absorb (by linarith) hb
  have e5 : (3 : ℝ) ≤ Real.exp (3 * b) := output_exp_absorb (by norm_num) hb
  calc C₄ * Real.exp (-L) * (3 * √(u ^ κ)) ≤
        Real.exp (C₄ * b) * Real.exp (-L) * (Real.exp (3 * b) * Real.exp (κ * b)) := by gcongr
    _ = Real.exp (C₄ * b + -L + (3 * b + κ * b)) := by simp only [Real.exp_add]
    _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith

/-- The persistence of (A), (B), of the moments and of the mixed bounds, §35.4 [sub:compress-5]: a
start record at `H₀` gives one at `H₀ + diag(U)` with the loss `τ` in every constant and with
`a_H + 1`. -/
theorem jump_record (c : LegLow) (hc : c.Ok) (τ : ℝ) (hτ : 0 < τ ∧ τ < c.b) (m k : ℕ)
    (hm : 2 * k + 20 ≤ m) (hlow : ∀ j ∈ c.low, j + 3 ≤ m) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l]
    (Ck bi e E γ s b ε : ℝ) (m₀ : ℂ) (G : Spatial.CellGrid l) (H0 : Matrix (Site l) (Site l) ℂ)
    (U Z : Site l → ℝ), 0 < γ → RealSym H0 → StartState c k Ck bi e m₀ G H0 E γ s Z →
    (Z, s) ∈ rootDomain' (H0 + diagonal fun x => (U x : ℂ)) E γ →
    JumpPair m b ε (stateData' H0 E γ (Z, s))
      (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ (Z, s)) →
    ellOf (stateData' H0 E γ (Z, s)) ≤ l → 0 ≤ Ck → Ck ≤ Real.exp b → c.B ≤ Real.exp b →
    C₀ * ε * Real.exp (C₀ * b) ≤ min τ 1 →
      StartState (c.marked τ) k (Ck + τ) (bi + τ) (e + τ) m₀ G
        (H0 + diagonal fun x => (U x : ℂ)) E γ s Z := by
  obtain ⟨C₁, h1, H1⟩ := jump_gap m (by omega)
  obtain ⟨C₂, h2, H2⟩ := jump_cap
  obtain ⟨C₃, h3, H3⟩ := jump_emp
  obtain ⟨C₄, h4, H4⟩ := jump_form m (by omega) c.κm c.κp hc.part.1 hc.part.2
  obtain ⟨C₅, h5, H5⟩ := jump_high m k hm c.κm c.κp hc.part.1 hc.part.2
  have hmom : ∀ j, ∃ C : ℝ, 1 ≤ C ∧ (j ∈ c.low → ∀ (l : ℕ) [NeZero l] (b ε : ℝ)
      (d d' : RespData l), JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 →
        d'.J j ≤ d.J j + C * ε * Real.exp (C * b)) := by
    intro j
    by_cases hj : j ∈ c.low
    · obtain ⟨C, hC, H⟩ := jump_moment m j (hlow j hj)
      exact ⟨C, hC, fun _ => H⟩
    · exact ⟨1, le_rfl, fun h => absurd h hj⟩
  choose CJ hCJ HJ using hmom
  obtain ⟨C₆, h6, H6⟩ := output_common (s := c.low) CJ
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆, by linarith, ?_⟩
  intro l _ Ck bi e E γ s b ε m₀ G H0 U Z hγ hH hS hdom hP hℓ hCk hCkb hB hsm
  have hb : 0 ≤ b := by linarith [hP.range.1]
  have hε := hP.range.2
  set C₀ := C₁ + C₂ + C₃ + C₄ + C₅ + C₆ with hC₀
  have key : ∀ C : ℝ, 1 ≤ C → C ≤ C₀ → C * ε * Real.exp (C * b) ≤ min τ 1 := by
    intro C hC hCC
    refine le_trans ?_ hsm
    have : 0 ≤ C := by linarith
    gcongr
  have kτ : ∀ C : ℝ, 1 ≤ C → C ≤ C₀ → C * ε * Real.exp (C * b) ≤ τ := fun C a a' =>
    (key C a a').trans (min_le_left _ _)
  have k1 : ∀ C : ℝ, 1 ≤ C → C ≤ C₀ → C * ε * Real.exp (C * b) ≤ 1 := fun C a a' =>
    (key C a a').trans (min_le_right _ _)
  have kε : ∀ C : ℝ, 1 ≤ C → C ≤ C₀ → C * ε ≤ τ := by
    intro C a a'
    refine le_trans ?_ (kτ C a a')
    have : 1 ≤ Real.exp (C * b) := Real.one_le_exp (by positivity)
    have h0 : 0 ≤ C * ε := by positivity
    nlinarith
  have hε1 : ε ≤ 1 := by
    have h7 := k1 C₁ h1 (by linarith)
    have h8 : 1 ≤ Real.exp (C₁ * b) := Real.one_le_exp (by positivity)
    have h9 : ε ≤ C₁ * ε := by nlinarith
    have h10 : C₁ * ε ≤ C₁ * ε * Real.exp (C₁ * b) := by
      have : 0 ≤ C₁ * ε := by positivity
      nlinarith
    linarith
  have hSym' : RealSym (H0 + diagonal fun x => (U x : ℂ)) := output_real_add hH (output_real_diag U)
  have hmass : ∀ a, 0 ≤ (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ (Z, s)).mass a := by
    intro a
    have e1 := hP.size_eq
    have e2 := hP.var_eq
    have e3 := hP.size.1
    have e4 := hP.var.1
    unfold RespData.mass RespData.h
    rw [e1, e2]
    positivity
  refine { root := hdom, gap := ?_, cap := ?_, center := hS.center, emp := ?_, part_cmp := ?_,
           form := ?_, moments := ?_, high := ?_ }
  · intro x
    refine (H1 l b ε c.qin _ _ hP hε1 hc.gap.1 hS.gap x).trans ?_
    have := kτ C₁ h1 (by linarith)
    have h0 : 0 ≤ C₁ * ε * Real.exp (C₁ * b) := by positivity
    have hq := hc.gap.1
    rw [output_marked_qin]
    gcongr
  · intro x z
    refine (H2 m l b ε bi _ _ hP (k1 C₂ h2 (by linarith)) hS.cap x z).trans ?_
    linarith [kτ C₂ h2 (by linarith)]
  · intro x₀ y₀ R hR
    refine (H3 m l b ε c.ρ₀ e m₀ _ _ hP hc.side.1 hS.emp x₀ y₀ R hR).trans ?_
    have := kε C₃ h3 (by linarith)
    gcongr
  · rw [(output_marked_part c τ).1, (output_marked_part c τ).2, output_ell hP]
    exact hS.part_cmp
  · intro f
    have h9 := H4 l b ε c.b c.B _ _ G hP (pairForm_state hH hγ hS.root)
      (pairForm_state hSym' hγ hdom) (k1 C₄ h4 (by linarith)) hℓ hS.part_cmp hc.form.1.le hB
      hc.form.2 hS.form f
    have h10 := kτ C₄ h4 (by linarith)
    have hf : 0 ≤ G.form
        (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ (Z, s)).mass f := by
      unfold Spatial.CellGrid.form
      refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hmass a) (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    refine ⟨le_trans ?_ h9.1, h9.2.trans ?_⟩
    · rw [(output_marked_form c τ).1]
      exact mul_le_mul_of_nonneg_right (by linarith) hf
    · rw [(output_marked_form c τ).2]
      exact mul_le_mul_of_nonneg_right (by linarith) hf
  · intro j hj
    have h7 := h6
    have h8 := HJ j hj l b ε _ _ hP (k1 (CJ j) (hCJ j) ((H6 j hj).trans (by linarith)))
    refine h8.trans ?_
    rw [output_marked_K]
    linarith [hS.moments j hj, kτ (CJ j) (hCJ j) ((H6 j hj).trans (by linarith))]
  · have h7 := H5 l b ε Ck _ _ G hP (k1 C₅ h5 (by linarith)) hℓ hS.part_cmp hCk hCkb hS.high
    have h8 := kτ C₅ h5 (by linarith)
    refine ⟨h7.1.trans (by linarith), fun S hSS I x => (h7.2 S hSS I x).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    unfold wNorm
    refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => ?_) _
    exact mul_nonneg (Real.rpow_nonneg (hmass a) _) (Real.rpow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 400000 in
-- the losses of all steps of the change are compared with one exponential in one proof
/-- **§35 [sec:compress]**: at the node of the time `i`, up to an error one, the inputs give the
record `JumpOut` with `c₁ = 1/32`, the error `e^{−L/32}` and the low data with the loss `τ`. The
constant `C_G` of (35.20) [eq:I21] comes before the constant `C` of the logarithm and before the
orders `k` and `m`, and `u₀` comes last. -/
theorem jump_node (κ : ℝ) (hκ : 0 ≤ κ) (c : LegLow) (hc : c.Ok) (τ : ℝ)
    (hτ : 0 < τ ∧ τ < c.b ∧ c.qin + τ < 1) : ∃ CG : ℝ, 1 ≤ CG ∧ ∀ C : ℝ, 3 ≤ C →
    ∀ m k : ℕ, 2 * k + 20 ≤ m → (∀ j ∈ c.low, j + 3 ≤ m) → ∀ Ck : ℝ, 0 ≤ Ck →
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (l : ℕ) [NeZero l]
    (u h E r bi ee : ℝ) (m₀ : ℂ) (G : Spatial.CellGrid l) (Z₁ e Pe : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ), u₀ ≤ u →
    let H0 := Anderson2D.hopping l - ((∑ j, B j) + diagonal fun x => (e x : ℂ))
    let d := stateData' H0 E (1 / u) (Z₁, r + -(2 * Real.log h))
    JumpIn κ (2 * m) u h E r (jumpLog C u) Z₁ (fun x => -e x) cg B d →
    JumpRule h (listCost u) (sizeCut u) e Pe →
    (∀ x, ∑ z with (torusDist x z : ℝ) ≤ ellOf d, |e z| ≤ u ^ κ) → |r - insertTime u| ≤ 1 →
    Real.log l ≤ 14 * u → ellOf d ≤ l →
    StartState c k Ck bi ee m₀ G H0 E (1 / u) (r + -(2 * Real.log h)) Z₁ →
      JumpOut (c.marked τ) k m (Ck + τ) (bi + τ) (ee + τ) (jumpLog C u)
        (Real.exp (-(listCost u / 32))) CG r (-(2 * Real.log h)) m₀ G H0 (fun x => e x - Pe x) E
        (1 / u) Z₁ := by
  obtain ⟨CG, u₁, hCG, HK⟩ := jump_kernelStart κ 1 hκ zero_le_one
  refine ⟨CG, hCG, fun C hC m k hm hlow Ck hCk => ?_⟩
  obtain ⟨C₁, h1, H1⟩ := output_root κ m hκ (by omega)
  obtain ⟨C₂, h2, H2⟩ := jump_record c hc τ ⟨hτ.1, hτ.2.1⟩ m k hm hlow
  obtain ⟨C₃, h3, H3⟩ := jump_gap m (by omega)
  obtain ⟨C₄, h4, H4⟩ := moved_le
  -- the constants of the problem, below one exponential of `b`
  set η : ℝ := min (min τ 1) (min (1 - (c.qin + τ)) 1) with hη
  have hη0 : 0 < η := lt_min (lt_min hτ.1 one_pos) (lt_min (by linarith [hτ.2.2]) one_pos)
  set K : ℝ := C₁ + C₂ + C₃ + C₄ + 3 * κ + Ck + |c.B| + 1 / η + 3 with hK
  have hKpos : ∀ x : ℝ, 0 ≤ |x| := abs_nonneg
  have hηi : 0 < 1 / η := by positivity
  have hK1 : 1 ≤ K := by linarith [hKpos c.B]
  obtain ⟨u₂, hu₂, H5⟩ := jump_scales C (4 * K) (by linarith) (by linarith)
  refine ⟨max u₁ (max u₂ (Real.exp K)), le_trans hu₂ ((le_max_left _ _).trans (le_max_right _ _)),
    ?_⟩
  intro l _ u h E r bi ee m₀ G Z₁ e Pe nl cg B hu H0 d HI hP hball hr hl hℓ hS
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : u₂ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu3 : Real.exp K ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  obtain ⟨s1, s2, s3, s4, -, -, -, s8⟩ := H5 u hu2
  obtain ⟨q1, q2, q3, q4⟩ := HI.range
  have hu0 : 0 < u := by linarith
  set b := jumpLog C u with hb
  set L := listCost u with hL
  have hb0 : 0 ≤ b := by linarith
  have hub : u ≤ Real.exp b := by
    calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ _ := Real.exp_le_exp.2 q4
  have hKb : ∀ x : ℝ, x ≤ K → x * b ≤ K * b := fun x hx => mul_le_mul_of_nonneg_right hx hb0
  -- `log l ≤ e^b`
  have hlogl : Real.log l ≤ Real.exp b := by
    have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have hb3 : 3 + Real.log u ≤ b := by
      have h0 : 0 ≤ √(insertTime u) := Real.sqrt_nonneg _
      rw [hb]
      unfold jumpLog
      nlinarith
    have h20 : (14 : ℝ) ≤ Real.exp 3 := by
      have h27 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      have h28 := Real.exp_one_gt_d9
      rw [h27]
      have : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at this ⊢
      linarith
    calc Real.log l ≤ 14 * u := hl
      _ ≤ Real.exp 3 * Real.exp (Real.log u) := by
          rw [Real.exp_log hu0]
          gcongr
      _ = Real.exp (3 + Real.log u) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 hb3
  have hM : JumpMoved h L e Pe := jumpRule_moved HI.scale.mesh.1 (by linarith) hP
  have hH : RealSym H0 :=
    output_real_sub Anderson2D.Probe.realSym_hopping
        (output_real_add (output_real_sum HI.blocks.real) (output_real_diag e))
  have hqb : Real.exp (-b) ≤ 1 - c.qin := by
    have h9 : 1 / η ≤ Real.exp b := by
      refine le_trans ?_ hub
      refine le_trans ?_ hu3
      have := Real.add_one_le_exp K
      have : 1 / η ≤ K := by linarith [hKpos c.B]
      linarith
    have h10 : Real.exp (-b) ≤ η := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hη0, ← one_div]
      exact h9
    have h11 : η ≤ 1 - (c.qin + τ) := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hτ.1]
  have hsm : C₁ * b ≤ L / 32 := by
    have := hKb C₁ (by linarith [hKpos c.B])
    nlinarith
  obtain ⟨hdom, hpair⟩ := H1 l u h E r b L c.qin Z₁ e Pe nl cg B d H0 (Z₁, r + -(2 * Real.log h))
    HI s3 hM hball hH hS.root rfl hlogl hc.gap.1 hqb hS.gap hsm
  -- the error `e^{−L/32}`
  have hε : Real.exp (-(L / 16) + C₁ * b) ≤ Real.exp (-(L / 32)) := Real.exp_le_exp.2 (by linarith)
  have hpair' : JumpPair m b (Real.exp (-(L / 32))) d
      (stateData' (H0 + diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) E (1 / u)
        (Z₁, r + -(2 * Real.log h))) :=
    { hpair with
      range := ⟨hpair.range.1, (Real.exp_pos _).le⟩
      near := fun x y => (hpair.near x y).trans
        (mul_le_mul_of_nonneg_right hε (output_jumpW_ell_nonneg d m x y)) }
  -- every loss is at most `η`
  have loss : ∀ A : ℝ, 1 ≤ A → A ≤ C₁ + C₂ + C₃ + C₄ + 3 * κ →
      A * Real.exp (-(L / 32)) * Real.exp (A * b) ≤ η := by
    intro A hA hA2
    have hAK : A + A + 1 / η ≤ 2 * K := by linarith [hKpos c.B]
    have e1 : A ≤ Real.exp (A * b) := output_exp_absorb (by linarith) q3
    have e2 : 1 / η ≤ Real.exp (1 / η * b) := output_exp_absorb hηi.le q3
    have e3 : A * Real.exp (-(L / 32)) * Real.exp (A * b) * (1 / η) ≤ 1 := by
      calc _ ≤ Real.exp (A * b) * Real.exp (-(L / 32)) * Real.exp (A * b) *
            Real.exp (1 / η * b) := by gcongr
        _ = Real.exp (A * b + -(L / 32) + A * b + 1 / η * b) := by simp only [Real.exp_add]
        _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := mul_le_mul_of_nonneg_right hAK hb0
          nlinarith
    rw [mul_one_div, div_le_one hη0] at e3
    exact e3
  have hητ : η ≤ min τ 1 := min_le_left _ _
  have hCkb : Ck ≤ Real.exp b := by
    refine le_trans ?_ (hu3.trans hub)
    have := Real.add_one_le_exp K
    linarith [hKpos c.B]
  have hBb : c.B ≤ Real.exp b := by
    refine le_trans ?_ (hu3.trans hub)
    have := Real.add_one_le_exp K
    linarith [hKpos c.B, le_abs_self c.B]
  have hγ : 0 < 1 / u := by positivity
  have hstart := H2 l Ck bi ee E (1 / u) (r + -(2 * Real.log h)) b (Real.exp (-(L / 32))) m₀ G H0
    (fun x => e x - Pe x) Z₁ hγ hH hS hdom hpair' hℓ hCk hCkb hBb
    ((loss C₂ h2 (by linarith)).trans hητ)
  -- the gap, for the uniqueness
  have hgap := H3 l b (Real.exp (-(L / 32))) c.qin _ _ hpair' (Real.exp_le_one_iff.2 (by linarith))
    hc.gap.1 hS.gap
  have hgl : C₃ * Real.exp (-(L / 32)) * Real.exp (C₃ * b) ≤ τ :=
    ((loss C₃ h3 (by linarith)).trans hητ).trans (min_le_left _ _)
  have hSym' : RealSym (H0 + diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) :=
    output_real_add hH (output_real_diag fun x => e x - Pe x)
  have hD : LocalDiag h (u ^ κ) e := by
    intro x q hq1 hq2 hq3
    have := HI.marked x q hq1 hq2 hq3
    simpa using this
  have hE4 : Real.exp b * Real.exp (-(L / 32)) ≤ 1 / 4 := by
    rw [← Real.exp_add]
    have h40 : b + -(L / 32) ≤ -(3 * b) := by nlinarith [hKb 1 hK1]
    have h41 : Real.exp (b + -(L / 32)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h42 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [output_four_le_exp]
    linarith
  have hL4 : (C₄ + κ + 3) * b ≤ L := by
    have := hKb (C₄ + κ + 3) (by linarith [hKpos c.B])
    nlinarith
  refine { start := hstart, pair := hpair', unique := ?_, kernel := ?_, small := ?_ }
  · intro ν' hν
    refine jump_unique (U := fun x => e x - Pe x) (p := (Z₁, r + -(2 * Real.log h))) hγ hH hdom
      (q := c.qin + C₃ * Real.exp (-(L / 32)) * Real.exp (C₃ * b)) ⟨?_, ?_⟩ hgap hν
    · have := hc.gap.1
      positivity
    · linarith [hτ.2.2]
  · -- (35.20)
    have hr2 : 60 * Real.log u ≤ r := by
      have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      linarith [(abs_le.1 hr).1]
    have hcapν : ∀ x, _ := output_node_cap HI hpair' hE4
    have hLg : b + 2 ≤ 1 * (1 + r) := by linarith [(abs_le.1 hr).1]
    have hcap2 := fun x => (hcapν x).trans (Real.exp_le_exp.2 hLg)
    have e6 : r + -(2 * Real.log h) = r - 2 * Real.log h := (sub_eq_add_neg _ _).symm
    rw [e6] at hcap2 ⊢
    have hdom2 := hdom
    rw [e6] at hdom2
    exact HK l u h E r Z₁ e Pe nl cg B _ hu1 HI.scale hr2 HI.native hD hP HI.blocks hdom2 rfl hcap2
  · -- `|U| ≤ 1`
    intro x
    have hSq := localSq_of_diag HI.scale.mesh HI.scale.side (Real.rpow_nonneg hu0.le κ) hD
    have h60 := H4 l h L (3 * √(u ^ κ)) e Pe HI.scale.mesh.1 HI.scale.mesh.2 (by positivity)
      (by linarith) hSq hM x
    exact h60.trans (output_node_small hκ (by linarith) q3 q4 h4 hL4)

end AndersonEdge
