module

public import AndersonEdge.Restart.Scale

/-!
# The parameters of the two grids

§23 [sec:warm-lift] and §23.1 [sub:warm-lift-1]: the two grids of the edge family at the same `u,
T`, the constant `c = −(2π)⁻¹log(h'/h)`, the relation (23.2) [eq:G41], the scalar (23.10) [eq:G49],
the variances at the warm endpoint, the spectral term, and the choice of the primed grid.
-/

@[expose] public section

open Anderson2D Anderson2D.Grid Filter

noncomputable section

namespace AndersonEdge

/-- One grid of the edge family of §23 [sec:warm-lift]: `u = Md + (log M)/(4π)`, `d ≥ 0`, and the
mesh `h = e^{−X/2}`, that is `h² = uγ` with `γ = 1/(M(1 − e^{−T}))`. -/
structure EdgeGrid (u T M d h : ℝ) : Prop where
  /-- `M ≥ 1`. -/
  one_le : 1 ≤ M
  /-- `d ≥ 0`. -/
  nonneg : 0 ≤ d
  /-- The definition of the size `u`. -/
  size : u = M * d + Real.log M / (4 * Real.pi)
  /-- The mesh. -/
  mesh : h = Real.exp (-(edgeLog u (edgeVar M T) / 2))

/-- The constant `c = −(2π)⁻¹log(h'/h)` of §23.1 [sub:warm-lift-1]. -/
def liftShift (h h' : ℝ) : ℝ := -(Real.log (h' / h) / (2 * Real.pi))

/-- The variance `h²v_w = γ(1 − e^{−s_w})` of the potential at `s_w = 60 log u`, §23
[sec:warm-lift]. -/
def warmVar (u h : ℝ) : ℝ := h ^ 2 / u * (1 - Real.exp (-(60 * Real.log u)))

/-- The remaining variance `β_w = h²b_w = γe^{−s_w}` at `s_w = 60 log u`, §23 [sec:warm-lift]. -/
def warmBeta (u h : ℝ) : ℝ := h ^ 2 / u * Real.exp (-(60 * Real.log u))

/-- The scalar `a_* = d/h² − b_wc` of §23.2 [sub:warm-lift-2]. -/
def liftScalar (u d h c : ℝ) : ℝ := d / h ^ 2 - c / u * Real.exp (-(60 * Real.log u))

/-- The constant spectral term `h²(iH − a)` of the pencils of §23.2 [sub:warm-lift-2] and §23.4
[sub:warm-lift-4], at the energy `4`. -/
def stdHt {l : ℕ} (h H a : ℝ) (_ : Site l) : ℂ :=
  ((h ^ 2 : ℝ) : ℂ) * ((H : ℂ) * Complex.I - (a : ℂ))

/-- The ranges of the two grids of §23.1 [sub:warm-lift-1] when the mesh is not polynomial:
`√u ≤ T ≤ c_Tu`, `e^{4T} ≤ hL ≤ e^{6T}`, `h' ≍ u^{−B}`, `h ≤ 2u^{−B}h'`, and the squares of side
`δ ≍ u^{−b}`. The clocks `T = 32u^{0.9}` and `T = c_*u` are included for large `u`. -/
structure LiftScale (cT b B u T M d h M' d' h' δ : ℝ) (l l' : ℕ) : Prop where
  /-- The clock. -/
  clock : Real.sqrt u ≤ T ∧ T ≤ cT * u
  /-- The physical grid. -/
  fine : EdgeGrid u T M d h
  /-- The primed grid. -/
  coarse : EdgeGrid u T M' d' h'
  /-- The scaled side. -/
  side : Real.exp (4 * T) ≤ h * l ∧ h * l ≤ Real.exp (6 * T) ∧ h * l = h' * l'
  /-- The primed mesh. -/
  mesh : u ^ (-B) / 2 ≤ h' ∧ h' ≤ 2 * u ^ (-B)
  /-- The ratio of the meshes. -/
  ratio : 0 < h ∧ h ≤ 2 * u ^ (-B) * h'
  /-- The side of the squares. -/
  square : u ^ (-b) / 2 ≤ δ ∧ δ ≤ 2 * u ^ (-b)

/-- The values of `h²`, of `d/h²` and of `log h` on an edge grid of §23 [sec:warm-lift], with
`0 ≤ (log M)/(4π) ≤ u`. -/
private lemma scale_grid {u T M d h : ℝ} (hu : 1 ≤ u) (hT : 0 < T) (hg : EdgeGrid u T M d h) :
    0 < h ∧ h ^ 2 = u / (M * (1 - Real.exp (-T))) ∧
      d / h ^ 2 = (1 - Real.exp (-T)) * (u - Real.log M / (4 * Real.pi)) / u ∧
      Real.log h = (Real.log u - Real.log M - Real.log (1 - Real.exp (-T))) / 2 ∧
      0 ≤ Real.log M / (4 * Real.pi) ∧ Real.log M / (4 * Real.pi) ≤ u := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hu0 : 0 < u := by linarith
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu0 (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hsize : M * d = u - Real.log M / (4 * Real.pi) := by linarith [hg.size]
  have hlog0 : 0 ≤ Real.log M / (4 * Real.pi) :=
    div_nonneg (Real.log_nonneg hg.one_le) (by positivity)
  refine ⟨hh0, hsq, ?_, ?_, hlog0, ?_⟩
  · rw [← hsize, hsq]
    field_simp
  · have h1 := Real.log_pow h 2
    rw [hsq, Real.log_div hu0.ne' (mul_pos hM0 hq).ne', Real.log_mul hM0.ne' hq.ne'] at h1
    push_cast at h1
    linarith
  · have := mul_nonneg hM0.le hg.nonneg
    linarith

/-- `c ≤ 0` and `−c ≤ (log M)/(4π)` for the constant of §23.1 [sub:warm-lift-1] when
`h ≤ h' ≤ 1`. -/
private lemma scale_shift {u T M d h h' : ℝ} (hu : 1 ≤ u) (hT : 0 < T)
    (hg : EdgeGrid u T M d h) (hh : h ≤ h') (h1 : h' ≤ 1) :
    liftShift h h' ≤ 0 ∧ -(Real.log M / (4 * Real.pi)) ≤ liftShift h h' := by
  obtain ⟨hh0, -, -, hlogh, -, -⟩ := scale_grid hu hT hg
  have hh'0 : 0 < h' := lt_of_lt_of_le hh0 hh
  have hπ := Real.pi_pos
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have hlq : Real.log (1 - Real.exp (-T)) ≤ 0 :=
    Real.log_nonpos hq.le (by linarith [Real.exp_pos (-T)])
  have hlu := Real.log_nonneg hu
  have hlh' : Real.log h' ≤ 0 := Real.log_nonpos hh'0.le h1
  have hmono : Real.log h ≤ Real.log h' := Real.log_le_log hh0 hh
  unfold liftShift
  rw [Real.log_div hh'0.ne' hh0.ne']
  refine ⟨neg_nonpos.2 (div_nonneg (by linarith) (by positivity)), neg_le_neg ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left
    (show 2 * (Real.log h' - Real.log h) ≤ Real.log M by linarith)
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  linarith

/-- (23.2) [eq:G41] for the meshes `h² = u/(M(1 − e^{−T}))`:
`d'/(h')² − d/h² = −(1 − e^{−T})c/u`, with `c ≤ 0` and `|c| ≤ u` for `h ≤ h' ≤ 1`. -/
theorem lift_relation {u T M d h M' d' h' : ℝ} (hu : 1 ≤ u) (hT : 0 < T) (hg : EdgeGrid u T M d h)
    (hg' : EdgeGrid u T M' d' h') :
    d' / h' ^ 2 - d / h ^ 2 = -((1 - Real.exp (-T)) * liftShift h h' / u) ∧
      (h ≤ h' → h' ≤ 1 → liftShift h h' ≤ 0 ∧ |liftShift h h'| ≤ u) := by
  obtain ⟨hh0, -, hd, hlogh, -, hlM⟩ := scale_grid hu hT hg
  obtain ⟨hh'0, -, hd', hlogh', -, -⟩ := scale_grid hu hT hg'
  refine ⟨?_, fun hh h1 => ?_⟩
  · have hπ := Real.pi_pos
    have hu0 : u ≠ 0 := by linarith
    rw [hd, hd', liftShift, Real.log_div hh'0.ne' hh0.ne', hlogh, hlogh']
    field_simp
    ring
  · obtain ⟨c0, c1⟩ := scale_shift hu hT hg hh h1
    refine ⟨c0, ?_⟩
    rw [abs_of_nonpos c0]
    linarith

/-- (23.10) [eq:G49]: the scalar after the shift of the variance is `d'/(h')²` up to the exact
residual `−ce^{−T}/u`; and `0 ≤ a_* ≤ 1`. -/
theorem lift_scalar {u T M d h M' d' h' : ℝ} (hu : 1 ≤ u) (hT : 0 < T) (hg : EdgeGrid u T M d h)
    (hg' : EdgeGrid u T M' d' h') (hh : h ≤ h') (h1 : h' ≤ 1) :
    liftScalar u d h (liftShift h h') - liftShift h h' * (warmVar u h' / h' ^ 2) =
        d' / h' ^ 2 - liftShift h h' * Real.exp (-T) / u ∧
      0 ≤ liftScalar u d h (liftShift h h') ∧ liftScalar u d h (liftShift h h') ≤ 1 ∧
      0 ≤ d' / h' ^ 2 ∧ d' / h' ^ 2 ≤ 1 := by
  have hrel := (lift_relation hu hT hg hg').1
  obtain ⟨c0, c1⟩ := scale_shift hu hT hg hh h1
  obtain ⟨-, -, hd, -, hl0, hlM⟩ := scale_grid hu hT hg
  obtain ⟨hh'0, -, hd', -, hl0', hlM'⟩ := scale_grid hu hT hg'
  have hu0 : 0 < u := by linarith
  have hq : 0 ≤ 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have hq1 : 1 - Real.exp (-T) ≤ 1 := by linarith [Real.exp_pos (-T)]
  have hε0 := Real.exp_pos (-(60 * Real.log u))
  have hε1 : Real.exp (-(60 * Real.log u)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu])
  have hcu : liftShift h h' / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg c0 hu0.le
  have hda : 0 ≤ d / h ^ 2 := by
    rw [hd]
    exact div_nonneg (mul_nonneg hq (by linarith)) hu0.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hw : warmVar u h' / h' ^ 2 = (1 - Real.exp (-(60 * Real.log u))) / u := by
      rw [warmVar]
      field_simp
    rw [hw, sub_eq_iff_eq_add.1 hrel, liftScalar]
    ring
  · unfold liftScalar
    have := mul_nonpos_of_nonpos_of_nonneg hcu hε0.le
    linarith
  · unfold liftScalar
    have h2 : -(liftShift h h' / u) * Real.exp (-(60 * Real.log u)) ≤
        Real.log M / (4 * Real.pi) / u := by
      refine (mul_le_of_le_one_right (neg_nonneg.2 hcu) hε1).trans ?_
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hu0.le
    have h3 : d / h ^ 2 ≤ (u - Real.log M / (4 * Real.pi)) / u := by
      rw [hd]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by linarith) hq1) hu0.le
    have h4 : (u - Real.log M / (4 * Real.pi)) / u + Real.log M / (4 * Real.pi) / u = 1 := by
      rw [← add_div, sub_add_cancel, div_self hu0.ne']
    linarith
  · rw [hd']
    exact div_nonneg (mul_nonneg hq (by linarith)) hu0.le
  · rw [hd', div_le_one hu0]
    exact (mul_le_of_le_one_left (by linarith) hq1).trans (by linarith)

/-- The ranges of §22 for both grids, at the energy `4` of the pencils of §23.2 [sub:warm-lift-2],
with `log L, log L' ≤ (6c_T + 7)u`. -/
theorem lift_restart (cT b B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (u T M d h M' d' h' δ : ℝ) (l l' : ℕ), u₀ ≤ u →
    LiftScale cT b B u T M d h M' d' h' δ l l' →
      RestartScale l u h 4 ∧ RestartScale l' u h' 4 ∧ Real.log l ≤ (6 * cT + 7) * u ∧
        Real.log l' ≤ (6 * cT + 7) * u := by
  refine ⟨2, le_rfl, fun u T M d h M' d' h' δ l l' hu S => ?_⟩
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hT1 : 1 ≤ T := (Real.one_le_sqrt.2 hu1).trans S.clock.1
  have hT0 : 0 < T := by linarith
  have hhalf : u ^ (-B) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg hB)).trans ?_
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hu
  have h'1 : h' ≤ 1 := by linarith [S.mesh.2]
  have h'0 : 0 < h' := (scale_grid hu1 hT0 S.coarse).1
  have hh1 : h ≤ 1 := S.ratio.2.trans ((mul_le_of_le_one_left h'0.le (by linarith)).trans h'1)
  have side2 : 2 ≤ h * l := le_trans (by linarith [Real.add_one_le_exp (4 * T)]) S.side.1
  have key : ∀ (M d h : ℝ) (l : ℕ), EdgeGrid u T M d h → h ≤ 1 → 2 ≤ h * l →
      h * l ≤ Real.exp (6 * T) → RestartScale l u h 4 ∧ Real.log l ≤ (6 * cT + 7) * u := by
    intro M d h l hg h1 h2 h6
    obtain ⟨h0, hsq, -, -, -, -⟩ := scale_grid hu1 hT0 hg
    have hγ : edgeVar M T * u ≤ 1 := by
      have e : edgeVar M T * u = h ^ 2 := by
        rw [hsq, edgeVar]
        ring
      rw [e]
      exact pow_le_one₀ h0.le h1
    have R := (restartScale_edge hu1 hg.one_le hg.nonneg hT1 hg.size hγ hg.mesh h2).1
    refine ⟨⟨R.size, R.mesh, R.side, R.log_le, by linarith [sq_nonneg h], le_rfl⟩, ?_⟩
    have hl0 : (0 : ℝ) < l := by
      rcases Nat.eq_zero_or_pos l with hl | hl
      · rw [hl, Nat.cast_zero, mul_zero] at h2
        linarith
      · exact_mod_cast hl
    have a1 : Real.log (h * l) ≤ 6 * T := (Real.log_le_iff_le_exp (by positivity)).2 h6
    rw [Real.log_mul h0.ne' hl0.ne'] at a1
    obtain ⟨-, -, -, hlogh, -, -⟩ := scale_grid hu1 hT0 hg
    have a2 : -Real.log h ≤ 7 * u := by
      have hq : 0 < 1 - Real.exp (-T) := by
        have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
        linarith
      have a3 : Real.log (1 - Real.exp (-T)) ≤ 0 :=
        Real.log_nonpos hq.le (by linarith [Real.exp_pos (-T)])
      have a4 : Real.log M ≤ 4 * Real.pi * u := by
        have := (scale_grid hu1 hT0 hg).2.2.2.2.2
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      have a5 : Real.pi * u ≤ 3.15 * u :=
        mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hu0.le
      have a6 := Real.log_nonneg hu1
      linarith
    have := mul_le_mul_of_nonneg_left S.clock.2 (show (0 : ℝ) ≤ 6 by norm_num)
    linarith
  have F := key M d h l S.fine hh1 side2 S.side.2.1
  have C := key M' d' h' l' S.coarse h'1 (S.side.2.2 ▸ side2) (S.side.2.2 ▸ S.side.2.1)
  exact ⟨F.1, C.1, F.2, C.2⟩

/-- The choice of `l, δ, p, L', h'` in §23.1 [sub:warm-lift-1]: on a physical grid with `h <
u^{−2B}/2` there are an even `p`, a side `L'` divisible by `p`, `L' ≤ L`, and an edge grid `M', d',
h'` with `0 < d'` and all ranges, once `B ≥ b + 2`; the inverse mesh is at most `2u^{2B}`. -/
theorem lift_choice (cT b B : ℝ) (hcT : 0 < cT) (hb : 1 ≤ b) (hB : b + 2 ≤ B) : ∃ u₀ : ℝ,
    ∀ (u T M d h : ℝ) (l : ℕ), u₀ ≤ u → Real.sqrt u ≤ T → T ≤ cT * u → EdgeGrid u T M d h →
    Real.exp (4 * T) ≤ h * l → h * l ≤ Real.exp (6 * T) → h < u ^ (-(2 * B)) / 2 →
      ∃ (M' d' h' : ℝ) (l' p : ℕ), LiftScale cT b B u T M d h M' d' h' (h' * p) l l' ∧
        1 ≤ p ∧ Even p ∧ p ∣ l' ∧ 1 ≤ l' ∧ l' ≤ l ∧ 0 < d' ∧ h'⁻¹ ≤ 2 * u ^ (2 * B) := by
  refine ⟨(B + 1) ^ 2, fun u T M d h l hu hTu hTc hg h4 h6 hhu => ?_⟩
  have hB3 : 3 ≤ B := by linarith
  have hu16 : 16 ≤ u := le_trans (by nlinarith) hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hsu : B + 1 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le hu
  have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  have hT1 : 1 ≤ T := (Real.one_le_sqrt.2 hu1).trans hTu
  have hT0 : 0 < T := by linarith
  have hh0 : 0 < h := (scale_grid hu1 hT0 hg).1
  have he : Real.exp (-T) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp T])
  have he0 := Real.exp_pos (-T)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - Real.exp (-T) := ⟨_, rfl⟩
  have hq0 : 1 / 2 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  -- the number of squares on a side and their side
  obtain ⟨S, hS⟩ : ∃ S, S = h * l := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ (Real.one_le_exp (by linarith)).trans h4
  have hS0 : 0 < S := by linarith
  have hub : 1 ≤ u ^ b := Real.one_le_rpow hu1 (by linarith)
  have hx1 : 1 ≤ S * u ^ b := one_le_mul_of_one_le_of_one_le hS1 hub
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈S * u ^ b⌉₊ := ⟨_, rfl⟩
  have hn1 : S * u ^ b ≤ n := hn ▸ Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 * (S * u ^ b) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ S * u ^ b by positivity)
    rw [hn]
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = S / n := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ div_pos hS0 hn0
  have hinv : u ^ (-b) * u ^ b = 1 := by
    rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
  have hmb := Real.rpow_pos_of_pos hu0 (-b)
  have hSn : u ^ (-b) * (S * u ^ b) = S := by
    rw [mul_left_comm, hinv, mul_one]
  have hδ2 : δ ≤ u ^ (-b) := by
    rw [hδ, div_le_iff₀ hn0]
    exact hSn.symm.trans_le (mul_le_mul_of_nonneg_left hn1 hmb.le)
  have hδ1 : u ^ (-b) / 2 ≤ δ := by
    rw [hδ, le_div_iff₀ hn0]
    have := mul_le_mul_of_nonneg_left hn2 hmb.le
    rw [mul_left_comm, hSn] at this
    linarith
  -- the number of primed sites on a side of a square
  have huB0 := Real.rpow_pos_of_pos hu0 B
  have hy4 : 4 ≤ δ * u ^ B := by
    have h1 : u ^ (2 : ℝ) ≤ u ^ (-b) * u ^ B := by
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_two] at h1
    have h2 := mul_le_mul_of_nonneg_right hδ1 huB0.le
    have h3 : 8 ≤ u ^ 2 := by nlinarith
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈δ * u ^ B / 2⌉₊ := ⟨_, rfl⟩
  have hm1 : δ * u ^ B / 2 ≤ m := hm ▸ Nat.le_ceil _
  have hm2 : (m : ℝ) < δ * u ^ B / 2 + 1 := hm ▸ Nat.ceil_lt_add_one (by positivity)
  have hmN : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 * m := ⟨_, rfl⟩
  have hpR : (p : ℝ) = 2 * m := by
    rw [hp]
    push_cast
    ring
  have hp1 : δ * u ^ B ≤ p := by linarith
  have hp2 : (p : ℝ) ≤ 2 * (δ * u ^ B) := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hpN : 0 < p := by omega
  -- the primed mesh
  obtain ⟨h', hh'⟩ : ∃ h', h' = δ / p := ⟨_, rfl⟩
  have h'0 : 0 < h' := hh' ▸ div_pos hδ0 hp0
  have hinvB : u ^ (-B) * u ^ B = 1 := by
    rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
  have hmB := Real.rpow_pos_of_pos hu0 (-B)
  have hδB : u ^ (-B) * (δ * u ^ B) = δ := by
    rw [mul_left_comm, hinvB, mul_one]
  have h'2 : h' ≤ u ^ (-B) := by
    rw [hh', div_le_iff₀ hp0]
    exact hδB.symm.trans_le (mul_le_mul_of_nonneg_left hp1 hmB.le)
  have h'1 : u ^ (-B) / 2 ≤ h' := by
    rw [hh', le_div_iff₀ hp0]
    have := mul_le_mul_of_nonneg_left hp2 hmB.le
    rw [mul_left_comm, hδB] at this
    linarith
  have h'le1 : h' ≤ 1 :=
    h'2.trans (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
  have hδp : h' * p = δ := by
    rw [hh', div_mul_cancel₀ _ hp0.ne']
  have hside : h' * ((n * p : ℕ) : ℝ) = S := by
    have e : h' * ((n * p : ℕ) : ℝ) = h' * p * n := by
      push_cast
      ring
    rw [e, hδp, hδ, div_mul_cancel₀ _ hn0.ne']
  -- the primed grid
  obtain ⟨M', hM'⟩ : ∃ M', M' = u / (h' ^ 2 * q) := ⟨_, rfl⟩
  have k0 : 0 < h' ^ 2 * q := by
    have : 0 < q := by linarith
    positivity
  have k1 : h' ^ 2 * q ≤ 1 :=
    (mul_le_of_le_one_left (by linarith) (pow_le_one₀ h'0.le h'le1)).trans hq1
  have hM'1 : 1 ≤ M' := by
    rw [hM', le_div_iff₀ k0]
    linarith
  have hM'0 : 0 < M' := by linarith
  have hlog : Real.log M' < 4 * Real.pi * u := by
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
    have a1 : Real.log u ≤ 2 * Real.sqrt u := by
      have := Real.log_le_self (Real.sqrt_nonneg u)
      rw [Real.log_sqrt hu0.le] at this
      linarith
    have a2 : -(B * Real.log u) - Real.log 2 ≤ Real.log h' := by
      have := Real.log_le_log (by positivity) h'1
      rw [Real.log_div hmB.ne' two_ne_zero, Real.log_rpow hu0] at this
      linarith
    have a3 : -Real.log 2 ≤ Real.log q := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    have a4 : Real.log M' = Real.log u - (2 * Real.log h' + Real.log q) := by
      rw [hM', Real.log_div hu0.ne' k0.ne',
        Real.log_mul (pow_ne_zero 2 h'0.ne') (by linarith), Real.log_pow]
      push_cast
      ring
    have a5 := Real.log_two_lt_d9
    have a6 : (2 * B + 1) * Real.log u ≤ 4 * u := by
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * B + 1 by linarith)
      have b2 := mul_le_mul_of_nonneg_right
        (show 2 * B + 1 ≤ 2 * Real.sqrt u by linarith) (Real.sqrt_nonneg u)
      linarith
    have a7 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hu0.le
    linarith
  obtain ⟨d', hd'⟩ : ∃ d', d' = (u - Real.log M' / (4 * Real.pi)) / M' := ⟨_, rfl⟩
  have hd'0 : 0 < d' := by
    rw [hd']
    refine div_pos (sub_pos.2 ?_) hM'0
    have := Real.pi_pos
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hg' : EdgeGrid u T M' d' h' := by
    refine ⟨hM'1, hd'0.le, ?_, ?_⟩
    · rw [hd', mul_div_cancel₀ _ hM'0.ne']
      ring
    · have e1 : u * edgeVar M' T = h' ^ 2 := by
        have : q ≠ 0 := by linarith
        rw [edgeVar, ← hq, hM']
        field_simp
      have e2 : edgeLog u (edgeVar M' T) = -Real.log (h' ^ 2) := by rw [edgeLog, e1]
      rw [e2, Real.log_pow]
      push_cast
      rw [show -(-(2 * Real.log h') / 2) = Real.log h' by ring, Real.exp_log h'0]
  -- the ranges
  have h2B : u ^ (-(2 * B)) = u ^ (-B) * u ^ (-B) := by
    rw [← Real.rpow_add hu0]
    ring_nf
  have hmB1 : u ^ (-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have hhh' : h ≤ h' := by
    have : u ^ (-(2 * B)) ≤ u ^ (-B) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    linarith
  have hratio : h ≤ 2 * u ^ (-B) * h' := by
    have := mul_le_mul_of_nonneg_left h'1 (show 0 ≤ 2 * u ^ (-B) by positivity)
    have e : 2 * u ^ (-B) * (u ^ (-B) / 2) = u ^ (-(2 * B)) := by
      rw [h2B]
      ring
    have := Real.rpow_pos_of_pos hu0 (-(2 * B))
    linarith
  have hll : n * p ≤ l := by
    have h1 : h * ((n * p : ℕ) : ℝ) ≤ h * l := by
      rw [← hS, ← hside]
      exact mul_le_mul_of_nonneg_right hhh' (Nat.cast_nonneg _)
    exact_mod_cast le_of_mul_le_mul_left h1 hh0
  refine ⟨M', d', h', n * p, p, ⟨⟨hTu, hTc⟩, hg, hg', ⟨h4, h6, by rw [hside, hS]⟩,
    ⟨h'1, by linarith⟩, ⟨hh0, hratio⟩, ?_⟩, hpN, ⟨m, by omega⟩, dvd_mul_left p n,
    Nat.mul_pos hnN hpN, hll, hd'0, ?_⟩
  · rw [hδp]
    exact ⟨hδ1, by linarith⟩
  · have h1 : h'⁻¹ ≤ 2 * u ^ B := by
      rw [inv_le_iff_one_le_mul₀ h'0]
      have := mul_le_mul_of_nonneg_left h'1 (show 0 ≤ 2 * u ^ B by positivity)
      have e : 2 * u ^ B * (u ^ (-B) / 2) = 1 := by
        rw [← hinvB]
        ring
      linarith
    have h2 : u ^ B ≤ u ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    linarith

end AndersonEdge
