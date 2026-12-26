module

public import AndersonEdge.Restart.Decay
public import AndersonEdge.Restart.Diagonal

/-!
# The sizes and one state on the physical lattice

§24.1 [sub:native-legs-1]: the ranges of `u, h, E, T`, the spacing of the labels, the perturbation
after the residual blocks or the marks, the kernel at the height `h²`, one state, and the
coefficients of the row comparison (24.4) [eq:G34].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-- The ranges of §24.1 [sub:native-legs-1] with one smallness `ε`: `u ≥ 1/ε`, `log u ≤ εT`,
`T ≤ εu` and `e^{4T} ≤ hL ≤ e^{6T}`. Both clocks `T = 32u^{9/10}` and `T = c_*u` are included. -/
structure NatScale (ε : ℝ) (l : ℕ) (u h E T : ℝ) : Prop where
  /-- The size, the mesh and the energy. -/
  base : RestartScale l u h E
  /-- `u ≥ 1/ε`. -/
  large : 1 / ε ≤ u
  /-- `log u ≤ εT`. -/
  log_small : Real.log u ≤ ε * T
  /-- `T ≤ εu`. -/
  clock : T ≤ ε * u
  /-- `e^{4T} ≤ hL ≤ e^{6T}`. -/
  side : Real.exp (4 * T) ≤ h * l ∧ h * l ≤ Real.exp (6 * T)

/-- The spacing `δ = e^{−BT}` of the labels, §24.1 [sub:native-legs-1]. -/
def labSpace (B T : ℝ) : ℝ := Real.exp (-(B * T))

variable {l : ℕ} [NeZero l]

/-- The map `x ↦ o(x)` to the labels, §24.1 [sub:native-legs-1]: all sites if `h > δ²`, and
otherwise a representative at scaled distance at most `3δ`. -/
structure LabelMap (h δ : ℝ) (o : Site l → Site l) : Prop where
  /-- All sites are labels if `h > δ²`. -/
  all : δ ^ 2 < h → o = id
  /-- The representative is near if `h ≤ δ²`. -/
  near : h ≤ δ ^ 2 → ∀ x, h * torusDist x (o x) ≤ 3 * δ

/-- The perturbation of the native operator in §24.1 [sub:native-legs-1]: a real symmetric part `U`
with the masses of (24.1) [eq:G59] and a real diagonal `D` of size `σ` with at most one point at
scaled distance one. Before the marks `U = −T_*` and `D = 0`; after them `U = diag Δ` and `D` is the
point part `zD`. -/
structure RowPert (κ u h T σ : ℝ) (U : Matrix (Site l) (Site l) ℂ) (D : Site l → ℝ) : Prop where
  /-- `U` is real symmetric. -/
  real : RealSym U
  /-- The total mass of `U`. -/
  total : ∑ x, ∑ y, ‖U x y‖ ≤ Real.exp (13 * T)
  /-- The mass of the rows of `U` in a square of scaled side `hm ≤ 1`. -/
  rows : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
    ∑ y ∈ latBox x m m, ∑ z, ‖U y z‖ ≤ Real.exp T * (h * m)
  /-- The scaled range of `U`. -/
  range : ∀ x y, u ^ κ < h * torusDist x y → U x y = 0
  /-- The size of the points. -/
  point : ∀ x, |D x| ≤ σ
  /-- The points are at scaled distance more than one. -/
  apart : ∀ x y, D x ≠ 0 → D y ≠ 0 → h * torusDist x y ≤ 1 → x = y

/-- The matrix `W = ih² − β[ν] + U` of §24.1 [sub:native-legs-1] without the point part. -/
def pertW (h β : ℝ) (ν : Site l → ℂ) (U : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  (diagonal fun x => ((h ^ 2 : ℝ) : ℂ) * Complex.I - (β : ℂ) * ν x) + U

/-- The native resolvent `G⁰ = (H⁰ − E − ih²)⁻¹` of §24.1 [sub:native-legs-1]. -/
def natG0 (h E : ℝ) (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z

/-- One state of the evolution on the physical lattice, §24.1 [sub:native-legs-1]: the native
potential `Z` satisfies (22.2) [eq:G28] and (22.3) [eq:G29] with powers of `u`, the operator is
`A + diag Z + U + diag D`, and the entries and `1/y` are at most `2e^T`. -/
structure NatState (κ ε u h E T σ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) : Prop where
  /-- The ranges of the parameters. -/
  scale : NatScale ε l u h E T
  /-- The event of the native potential. -/
  native : LocalGood h (u ^ κ) 0 (u ^ κ) Z
  /-- The perturbation. -/
  pert : RowPert κ u h T σ U D
  /-- The points are smaller than every fixed power of `1/u`. -/
  small : 0 ≤ σ ∧ σ ≤ u ^ (-(1 / ε))
  /-- The size of the state is `u`. -/
  mass : d.m = u
  /-- `0 < β ≤ h²/u`. -/
  width : 0 < d.β ∧ d.β ≤ h ^ 2 / u
  /-- The field is a positive root. -/
  root : IsPositiveRoot (respHam Z + U + diagonal fun x => ((D x : ℝ) : ℂ)) E d.β d.ν
  /-- `G` is the resolvent at the root. -/
  res : d.G = (fieldPencil (respHam Z + U + diagonal fun x => ((D x : ℝ) : ℂ)) E d.β d.ν)⁻¹
  /-- The caps of the entries and of `1/y`. -/
  cap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ 2 * Real.exp T

open Classical in
/-- The coefficients `a_x` of (24.4) [eq:G34]: if a point `b` lies within `2√δ` of `x`, the ratio of
the two coefficients of `G(b, y)` in the rows `x` and `o(x)`; otherwise one. -/
def rowCoef (h E δ : ℝ) (Z D : Site l → ℝ) (o : Site l → Site l) (x : Site l) : ℂ :=
  if hb : ∃ b, D b ≠ 0 ∧ h * torusDist x b ≤ 2 * Real.sqrt δ then
    (1 - (D hb.choose : ℂ) * (natG0 h E Z x hb.choose - natG0 h E Z hb.choose hb.choose)) /
      (1 - (D hb.choose : ℂ) * (natG0 h E Z (o x) hb.choose - natG0 h E Z hb.choose hb.choose))
  else 1

/-- The ranges weaken as `ε` grows. -/
theorem NatScale.mono {ε ε' : ℝ} (hε : 0 < ε) (h' : ε ≤ ε') {l : ℕ} {u h E T : ℝ} (hT : 0 ≤ T)
    (hs : NatScale ε l u h E T) : NatScale ε' l u h E T := by
  have hu : 0 ≤ u := by linarith [hs.base.size]
  exact ⟨hs.base, (one_div_le_one_div_of_le hε h').trans hs.large,
    hs.log_small.trans (mul_le_mul_of_nonneg_right h' hT),
    hs.clock.trans (mul_le_mul_of_nonneg_right h' hu), hs.side⟩

/-- The sizes of §24.1 [sub:native-legs-1] with `X = −2 log h`: `T ≤ 1 + log L²`, the diffusion
length at the end is at most `L`, `log(2 + L/ℓ_r) ≤ 8T`, and `log L ≤ 14u`. -/
theorem natScale_sizes : ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℕ) [NeZero l] (u h E T r : ℝ),
    NatScale ε l u h E T → 0 ≤ r → r ≤ T →
      1 ≤ T ∧ T ≤ pVol l ∧ T - 2 * Real.log h ≤ pVol l ∧
      ellAt u (T - 2 * Real.log h) ≤ l ∧ 1 ≤ ellAt u (r - 2 * Real.log h) ∧
      Real.log (2 + l / ellAt u (r - 2 * Real.log h)) ≤ 8 * T ∧ Real.log l ≤ 14 * u := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro l _ u h E T r hs hr hrT
  obtain ⟨⟨hu1, ⟨hh0, hh1⟩, hside, hlog, -⟩, hlarge, hlogu, hclock, hs1, hs2⟩ := hs
  have hu3 : 3 ≤ u := by norm_num at hlarge; exact hlarge
  have hu0 : 0 < u := by linarith
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hT3 : 3 ≤ T := by linarith
  have hS0 : 0 < h * l := mul_pos hh0 hl
  have eS : Real.log (h * l) = Real.log h + Real.log l := Real.log_mul hh0.ne' hl.ne'
  have a1 : 4 * T ≤ Real.log h + Real.log l := by
    rw [← eS, Real.le_log_iff_exp_le hS0]; exact hs1
  have a2 : Real.log h + Real.log l ≤ 6 * T := by
    rw [← eS, Real.log_le_iff_le_exp hS0]; exact hs2
  have a3 : Real.log h ≤ 0 := Real.log_nonpos hh0.le hh1
  rw [one_div, Real.log_inv] at hlog
  have eV : pVol l = 1 + 2 * Real.log l := by
    rw [pVol, Real.log_pow]; norm_num
  have eE : ∀ s, ellAt u (s - 2 * Real.log h) = u * Real.exp (s / 2) / h := fun s => by
    rw [ellAt, show (s - 2 * Real.log h) / 2 = s / 2 - Real.log h by ring, Real.exp_sub,
      Real.exp_log hh0, mul_div_assoc]
  have b1 : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith)
  have b2 : 1 ≤ u * Real.exp (r / 2) := one_le_mul_of_one_le_of_one_le hu1 b1
  refine ⟨by linarith, by rw [eV]; linarith, by rw [eV]; linarith, ?_, ?_, ?_, by linarith⟩
  · rw [eE, div_le_iff₀ hh0, mul_comm (l : ℝ) h]
    refine le_trans ?_ hs1
    calc u * Real.exp (T / 2) = Real.exp (Real.log u + T / 2) := by
          rw [Real.exp_add, Real.exp_log hu0]
      _ ≤ Real.exp (4 * T) := Real.exp_le_exp.2 (by linarith)
  · rw [eE, le_div_iff₀ hh0]
    linarith
  · have c1 : (l : ℝ) / ellAt u (r - 2 * Real.log h) ≤ Real.exp (6 * T) := by
      rw [eE, div_div_eq_mul_div, mul_comm (l : ℝ) h]
      exact (div_le_self hS0.le b2).trans hs2
    have c0 : 0 ≤ (l : ℝ) / ellAt u (r - 2 * Real.log h) := by
      rw [eE]; positivity
    rw [Real.log_le_iff_le_exp (by linarith)]
    have c2 : 1 ≤ Real.exp (6 * T) := Real.one_le_exp (by linarith)
    have c3 : 3 ≤ Real.exp (2 * T) := by linarith [Real.add_one_le_exp (2 * T)]
    calc 2 + (l : ℝ) / ellAt u (r - 2 * Real.log h) ≤ 3 * Real.exp (6 * T) := by linarith
      _ ≤ Real.exp (2 * T) * Real.exp (6 * T) :=
        mul_le_mul_of_nonneg_right c3 (Real.exp_pos _).le
      _ = Real.exp (8 * T) := by rw [← Real.exp_add]; ring_nf

/-- The spectral term `ih²` has real part zero. -/
private lemma natScale_height_re (h : ℝ) : (((h ^ 2 : ℝ) : ℂ) * Complex.I).re = 0 := by
  rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]

/-- The spectral term `ih²` has imaginary part `h²`. -/
private lemma natScale_height_im (h : ℝ) : (((h ^ 2 : ℝ) : ℂ) * Complex.I).im = h ^ 2 := by
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]

/-- The native pencil at the height `h²` is invertible. -/
private lemma natG0_isUnit {u h E K : ℝ} {Z : Site l → ℝ} (hs : RestartScale l u h E)
    (hZ : PotForm (K * h ^ 2) Z) :
    IsUnit (fieldPencil (respHam Z) E 1 (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I)).det := by
  obtain ⟨_, _, H⟩ := restart_decay
  refine (H l u h E (max K 1) 1 1 Z _ hs (le_max_right _ _) le_rfl one_pos le_rfl (fun f => ?_)
    (fun _ => by rw [natScale_height_re, abs_zero]; positivity)
    (fun _ => by rw [natScale_height_im, one_mul])).1
  refine (hZ f).trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)

/-- (22.7) [eq:G40] at the unit height for the native kernel of §24.1 [sub:native-legs-1]: with
powers of `u` in the bounds of the potential, `|G⁰(x, y)| ≤ u^C exp(−u^{−C}h|x − y|)`. -/
theorem natG0_decay (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T : ℝ) (Z : Site l → ℝ), NatScale ε l u h E T →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z → ∀ x y,
      ‖natG0 h E Z x y‖ ≤ u ^ C * Real.exp (-(u ^ (-C) * (h * torusDist x y))) := by
  obtain ⟨C₀, hC₀, H⟩ := restart_decay
  refine ⟨C₀ * (2 + κ), 1 / 3, by positivity, by norm_num, ?_⟩
  intro l _ u h E T Z hs hZ x y
  have hu3 : 3 ≤ u := by have := hs.large; norm_num at this; exact this
  have hu0 : 0 < u := by linarith
  have hh0 : 0 < h := hs.base.mesh.1
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have h1 := (H l u h E (u ^ κ) 1 1 Z (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) hs.base
    (Real.one_le_rpow hs.base.size hκ) le_rfl one_pos le_rfl hZ.full
    (fun _ => by rw [natScale_height_re, abs_zero]; positivity)
    (fun _ => by rw [natScale_height_im, one_mul])).2 x y
  rw [Real.log_rpow hu0, div_one, Real.log_one, add_zero, add_zero] at h1
  have hb : C₀ * (1 + Real.log u + κ * Real.log u) ≤ Real.log u * (C₀ * (2 + κ)) := by
    have := mul_nonneg (show 0 ≤ C₀ by linarith) (sub_nonneg.2 hΛ)
    linarith
  have hr : 0 ≤ h * (torusDist x y : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos hu0, mul_neg]
  refine h1.trans (mul_le_mul (Real.exp_le_exp.2 hb) (Real.exp_le_exp.2 (neg_le_neg ?_))
    (Real.exp_pos _).le (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hb)) hr

/-- The physical equation `G = G⁰ − G⁰WG` of §24.1 [sub:native-legs-1], with the point part
separate. -/
theorem natState_resolvent {κ ε u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) :
    d.G = natG0 h E Z -
      natG0 h E Z * (pertW h d.β d.ν U + diagonal fun x => ((D x : ℝ) : ℂ)) * d.G := by
  obtain ⟨X, hX⟩ : ∃ X, X = fieldPencil
    (respHam Z + U + diagonal fun x => ((D x : ℝ) : ℂ)) E d.β d.ν := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = fieldPencil (respHam Z) E 1
    (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have uX : IsUnit X.det := hX ▸ hd.root.1
  have uY : IsUnit Y.det := hY ▸ natG0_isUnit hd.scale.base hd.native.full
  have eG : d.G = X⁻¹ := hX ▸ hd.res
  have eG0 : natG0 h E Z = Y⁻¹ := by rw [natG0, unitG, hY]
  have eW : pertW h d.β d.ν U + (diagonal fun x => ((D x : ℝ) : ℂ)) = X - Y := by
    rw [hX, hY]
    ext x y
    simp only [pertW, fieldPencil, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.diagonal_apply]
    split_ifs <;> push_cast <;> ring
  rw [eG, eG0, eW, mul_sub, sub_mul, Matrix.nonsing_inv_mul _ uY, one_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ uX, mul_one, sub_sub_cancel]

end AndersonEdge
