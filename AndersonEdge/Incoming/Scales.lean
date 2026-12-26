module

public import AndersonEdge.Common.Clock
public import AndersonEdge.Lift.Scale
public import AndersonEdge.Native.Scale
public import AndersonEdge.Removal.TileInputs

/-!
# The scales of §53

The regularizer, the two meshes, the short radius, the additional height, the side of the auxiliary
square and the side of the box of §53.
-/

@[expose] public section

open Anderson2D

noncomputable section

namespace AndersonEdge.Incoming

/-- The regularizer `ε = e^{−u²}` of §53.2. -/
def regEps (u : ℝ) : ℝ := Real.exp (-u ^ 2)

/-- The mesh `e^{−X/2}` of the evolution, `h² = u/(M(1 − e^{−T}))`, (15.4) [eq:dictionary]. -/
def gridMesh (M E : ℝ) : ℝ :=
  Real.exp (-(edgeLog (edgeU M E) (edgeVar M (upT (edgeU M E))) / 2))

/-- The radius `R_* = h^{−1}e^{T/4}` of §53.3. -/
def shortRad (M E : ℝ) : ℝ := (edgeMesh M E)⁻¹ * Real.exp (upT (edgeU M E) / 4)

/-- The additional height `a = h²e^{−3T/4}` of §53.3. -/
def topHeight (M E : ℝ) : ℝ := edgeMesh M E ^ 2 * Real.exp (-(3 / 4 * upT (edgeU M E)))

/-- The number of tiles on a side of the auxiliary square, of scaled side `hL ∼ e^{5T}`. -/
def auxCount (M E : ℝ) (P : ℕ) : ℕ :=
  ⌈Real.exp (5 * upT (edgeU M E)) / (edgeMesh M E * P)⌉₊ + 2

/-- The auxiliary square has at least one tile. -/
instance auxCount_neZero (M E : ℝ) (P : ℕ) : NeZero (auxCount M E P) := ⟨Nat.succ_ne_zero _⟩

/-- The side `l₀ = ⌈h^{−1}e^u⌉` of the box in (53.5) [eq:G110]. -/
def boxSide (M E : ℝ) : ℕ := ⌈(edgeMesh M E)⁻¹ * Real.exp (edgeU M E)⌉₊

/-- The size `u` in the range `E ∈ [0, 4]`, without the absolute value (§44.1). -/
private lemma scales_size {M E : ℝ} (hE : 0 ≤ E) :
    edgeU M E = M * (4 - E) + Real.log M / (4 * Real.pi) := by
  unfold edgeU
  rw [abs_of_nonneg hE]

/-- `u ≤ (7/12) M` on the energy window of §44.1, so that `h² < 1`. -/
private lemma scales_size_le {M E : ℝ} (hM : 1 < M) (hE : 7 / 2 ≤ E) :
    edgeU M E ≤ 7 / 12 * M := by
  rw [scales_size (by linarith)]
  have hM0 : 0 < M := by linarith
  have h1 : M * (4 - E) ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hM0.le
  have h2 : Real.log M / (4 * Real.pi) ≤ M / 12 := by
    have h3 : Real.log M ≤ M := Real.log_le_self hM0.le
    exact div_le_div₀ hM0.le h3 (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

/-- The size of the clock `T = 32u^{9/10}` of §53. -/
private lemma scales_clock (B : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    B ≤ upT u ∧ B * upT u ≤ u ∧ B * Real.log u ≤ upT u ∧ B ≤ Real.log u ∧
      upT u / 32 = u ^ (9 / 10 : ℝ) := by
  have h1 : ∀ᶠ u : ℝ in Filter.atTop, B ≤ u ^ (9 / 10 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h2 : ∀ᶠ u : ℝ in Filter.atTop, B * 32 ≤ u ^ (1 / 10 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h3 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / (|B| + 1) by positivity)
  have h4 : ∀ᶠ u : ℝ in Filter.atTop, B ≤ Real.log u :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and ((h3.and h4).and (Filter.eventually_ge_atTop (1 : ℝ))))
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨⟨a1, a2⟩, ⟨a3, a5⟩, a4⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hp : 0 ≤ u ^ (9 / 10 : ℝ) := Real.rpow_nonneg hu0.le _
  have hlog : 0 ≤ Real.log u := Real.log_nonneg a4
  have hT : upT u = 32 * u ^ (9 / 10 : ℝ) := by
    rw [upT, show (0.9 : ℝ) = 9 / 10 by norm_num]
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hp] at a3
  refine ⟨by rw [hT]; linarith, ?_, ?_, a5, by rw [hT]; ring⟩
  · have e : u ^ (1 / 10 : ℝ) * u ^ (9 / 10 : ℝ) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    calc B * upT u = B * 32 * u ^ (9 / 10 : ℝ) := by rw [hT]; ring
      _ ≤ u ^ (1 / 10 : ℝ) * u ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_right a2 hp
      _ = u := e
  · have hB : B / (|B| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_abs_self B]
    calc B * Real.log u ≤ |B| * Real.log u :=
          mul_le_mul_of_nonneg_right (le_abs_self B) hlog
      _ ≤ |B| * (1 / (|B| + 1) * u ^ (9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left a3 (abs_nonneg B)
      _ = |B| / (|B| + 1) * u ^ (9 / 10 : ℝ) := by ring
      _ ≤ 1 * u ^ (9 / 10 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hp
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ upT u := by rw [hT]; linarith

/-- The auxiliary square of §53.1 is in the range of Proposition 22 [pr:common]
for every smallness `ε`, and its scaled side lies between `e^{5T}` and `2e^{5T}`. -/
theorem aux_scales (ε : ℝ) (hε : 0 < ε) : ∃ u₀ : ℝ, ∀ (M E : ℝ) (P : ℕ) [NeZero P], 1 < M →
    7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E → IsPitch M P →
    3 ≤ auxCount M E P ∧
      NatScale ε (P * auxCount M E P * 1) (edgeU M E) (gridMesh M E) E (upT (edgeU M E)) ∧
      EdgeGrid (edgeU M E) (upT (edgeU M E)) M (4 - E) (gridMesh M E) ∧
      (Real.exp (5 * upT (edgeU M E)) ≤ edgeMesh M E * (P * auxCount M E P : ℕ) ∧
        edgeMesh M E * (P * auxCount M E P : ℕ) ≤ 2 * Real.exp (5 * upT (edgeU M E))) ∧
      edgeMesh M E ≤ gridMesh M E ∧ gridMesh M E ≤ 2 * edgeMesh M E := by
  obtain ⟨u₁, hu₁, H⟩ := scales_clock (max (1 / ε) 1000)
  refine ⟨u₁, fun M E P _ hM hE hE4 hu hP => ?_⟩
  obtain ⟨c1, c2, c3, -, -⟩ := H _ hu
  have hu1 : 1 ≤ edgeU M E := hu₁.trans hu
  have hsize := scales_size (M := M) (E := E) (by linarith)
  have huM := scales_size_le hM hE
  have hM0 : 0 < M := by linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  set u := edgeU M E with hudef
  set T := upT u with hTdef
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hT : 1000 ≤ T := (le_max_right _ _).trans c1
  have hinv : 1 / ε ≤ max (1 / ε) 1000 := le_max_left _ _
  have hB1 : 1 ≤ max (1 / ε) 1000 := le_trans (by norm_num) (le_max_right _ _)
  -- the three smallness rows
  have hlarge : 1 / ε ≤ u := by
    have := le_mul_of_one_le_right (le_trans zero_le_one hB1) (show (1 : ℝ) ≤ T by linarith)
    linarith
  have hsmall : Real.log u ≤ ε * T := by
    have h := (mul_le_mul_of_nonneg_right hinv hlog).trans c3
    rw [one_div, inv_mul_le_iff₀ hε] at h
    exact h
  have hclock : T ≤ ε * u := by
    have h := (mul_le_mul_of_nonneg_right hinv (show 0 ≤ T by linarith)).trans c2
    rw [one_div, inv_mul_le_iff₀ hε] at h
    exact h
  have hlogT : Real.log u ≤ T :=
    (le_mul_of_one_le_left hlog hB1).trans c3
  -- the two meshes
  set h := edgeMesh M E with hhdef
  set g := gridMesh M E with hgdef
  have huM0 : 0 < u / M := div_pos hu0 hM0
  have hh0 : 0 < h := Real.sqrt_pos.2 huM0
  have hh2 : h ^ 2 = u / M := Real.sq_sqrt huM0.le
  have hh7 : h ^ 2 ≤ 7 / 12 := by
    rw [hh2, div_le_iff₀ hM0]; exact huM
  have he : Real.exp (-T) ≤ 1 / 1001 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp T])
  have he0 := Real.exp_pos (-T)
  have hden : 0 < 1 - Real.exp (-T) := by linarith
  have hg0 : 0 < g := Real.exp_pos _
  have hγ : 0 < u * edgeVar M T := by
    unfold edgeVar
    exact mul_pos hu0 (one_div_pos.2 (mul_pos hM0 hden))
  have hg2 : g ^ 2 = h ^ 2 / (1 - Real.exp (-T)) := by
    have h1 : g ^ 2 = u * edgeVar M T := by
      rw [hgdef, gridMesh, ← hudef, ← hTdef, ← Real.exp_natCast_mul, edgeLog]
      conv_rhs => rw [← Real.exp_log hγ]
      congr 1
      push_cast
      ring
    rw [h1, hh2, edgeVar]
    field_simp
  have hg2' : g ^ 2 * (1 - Real.exp (-T)) = h ^ 2 := by
    rw [hg2, div_mul_cancel₀ _ hden.ne']
  have hhg : h ≤ g := by
    have h1 : h ^ 2 ≤ g ^ 2 := by
      rw [← hg2']
      exact mul_le_of_le_one_right (sq_nonneg g) (by linarith)
    exact (sq_le_sq₀ hh0.le hg0.le).1 h1
  have hg2h : g ≤ 2 * h := by
    have h1 : g ^ 2 ≤ (2 * h) ^ 2 := by
      nlinarith [sq_nonneg g, sq_nonneg h]
    exact (sq_le_sq₀ hg0.le (by positivity)).1 h1
  have hg1 : g ≤ 1 := by
    have h1 : g ^ 2 ≤ 1 ^ 2 := by
      nlinarith [sq_nonneg g]
    exact (sq_le_sq₀ hg0.le zero_le_one).1 h1
  have hinvh : h⁻¹ ≤ Real.exp (7 * u) := by
    have h1 : h⁻¹ ≤ Real.sqrt M := by
      rw [hhdef, edgeMesh, ← hudef, ← Real.sqrt_inv, inv_div]
      exact Real.sqrt_le_sqrt (div_le_self hM0.le hu1)
    have h2 : Real.log M ≤ 4 * Real.pi * u := by
      have h3 : Real.log M / (4 * Real.pi) ≤ u := by
        rw [hsize]
        linarith [mul_nonneg hM0.le (show (0 : ℝ) ≤ 4 - E by linarith)]
      rw [div_le_iff₀ (by positivity)] at h3
      linarith
    have h4 : Real.sqrt M ≤ Real.exp (7 * u) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      conv_lhs => rw [← Real.exp_log hM0]
      refine Real.exp_le_exp.2 (h2.trans ?_)
      push_cast
      nlinarith [Real.pi_lt_d2]
    exact h1.trans h4
  -- the side
  have hhP : h * P ≤ 102 * u := by
    have h1 : h * Real.sqrt M = Real.sqrt u := by
      rw [hhdef, edgeMesh, ← hudef, ← Real.sqrt_mul huM0.le, div_mul_cancel₀ _ hM0.ne']
    have h2 : (P : ℝ) ≤ 100 * Real.sqrt M + 2 := by
      have := (abs_le.1 hP.2).2
      linarith
    have h3 : h ≤ 1 := hhg.trans hg1
    have h4 : Real.sqrt u ≤ u := by
      rw [Real.sqrt_le_left hu0.le]
      exact le_self_pow₀ hu1 two_ne_zero
    calc h * P ≤ h * (100 * Real.sqrt M + 2) := mul_le_mul_of_nonneg_left h2 hh0.le
      _ = 100 * Real.sqrt u + 2 * h := by rw [← h1]; ring
      _ ≤ 102 * u := by linarith
  have h306 : 3 * (h * P) ≤ Real.exp (5 * T) := by
    have h1 : (306 : ℝ) ≤ Real.exp 305 := by
      have := Real.add_one_le_exp (305 : ℝ)
      linarith
    calc 3 * (h * P) ≤ 306 * u := by linarith
      _ ≤ Real.exp 305 * Real.exp (Real.log u) := by
          rw [Real.exp_log hu0]
          exact mul_le_mul_of_nonneg_right h1 hu0.le
      _ = Real.exp (305 + Real.log u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (5 * T) := Real.exp_le_exp.2 (by linarith)
  set n := auxCount M E P with hndef
  set X := Real.exp (5 * T) / (h * P) with hXdef
  have hhP0 : 0 < h * P := mul_pos hh0 hP0
  have hX0 : 0 < X := div_pos (Real.exp_pos _) hhP0
  have hn : n = ⌈X⌉₊ + 2 := rfl
  have hnR : (n : ℝ) = (⌈X⌉₊ : ℝ) + 2 := by rw [hn]; push_cast; ring
  have hXP : X * (h * P) = Real.exp (5 * T) := div_mul_cancel₀ _ hhP0.ne'
  have hlow : Real.exp (5 * T) ≤ h * ((P * n : ℕ) : ℝ) := by
    have h1 : X ≤ (n : ℝ) := by
      rw [hnR]; linarith [Nat.le_ceil X]
    calc Real.exp (5 * T) = X * (h * P) := hXP.symm
      _ ≤ n * (h * P) := mul_le_mul_of_nonneg_right h1 hhP0.le
      _ = _ := by push_cast; ring
  have hup : h * ((P * n : ℕ) : ℝ) ≤ 2 * Real.exp (5 * T) := by
    have h1 : (n : ℝ) ≤ X + 3 := by
      rw [hnR]; linarith [(Nat.ceil_lt_add_one hX0.le)]
    calc h * ((P * n : ℕ) : ℝ) = n * (h * P) := by push_cast; ring
      _ ≤ (X + 3) * (h * P) := mul_le_mul_of_nonneg_right h1 hhP0.le
      _ = Real.exp (5 * T) + 3 * (h * P) := by rw [add_mul, hXP]
      _ ≤ 2 * Real.exp (5 * T) := by linarith
  have hl : ((P * n * 1 : ℕ) : ℝ) = ((P * n : ℕ) : ℝ) := by rw [mul_one]
  have hgl : Real.exp (5 * T) ≤ g * ((P * n : ℕ) : ℝ) :=
    hlow.trans (mul_le_mul_of_nonneg_right hhg (Nat.cast_nonneg _))
  have hgl' : g * ((P * n : ℕ) : ℝ) ≤ 4 * Real.exp (5 * T) := by
    have h1 := mul_le_mul_of_nonneg_right hg2h (Nat.cast_nonneg (α := ℝ) (P * n))
    linarith
  refine ⟨?_, ?_, ?_, ⟨hlow, hup⟩, hhg, hg2h⟩
  · have := Nat.ceil_pos.2 hX0
    omega
  · refine ⟨⟨hu1, ⟨hg0, hg1⟩, ?_, ?_, ?_, hE4⟩, hlarge, hsmall, hclock, ?_, ?_⟩
    · rw [hl]
      refine le_trans ?_ hgl
      linarith [Real.add_one_le_exp (5 * T)]
    · have h1 : Real.log (1 / g) ≤ 7 * u := by
        rw [Real.log_le_iff_le_exp (one_div_pos.2 hg0), one_div]
        exact (inv_anti₀ hh0 hhg).trans hinvh
      linarith
    · have h1 : h ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hh0.le hhg 2
      have h2 : 4 - E ≤ h ^ 2 := by
        rw [hh2, le_div_iff₀ hM0, hsize]
        have : 0 ≤ Real.log M / (4 * Real.pi) :=
          div_nonneg (Real.log_nonneg hM.le) (by positivity)
        linarith
      linarith
    · rw [hl]
      exact (Real.exp_le_exp.2 (by linarith)).trans hgl
    · rw [hl]
      refine hgl'.trans ?_
      have h1 : (4 : ℝ) ≤ Real.exp T := by
        have := Real.add_one_le_exp T
        linarith
      calc 4 * Real.exp (5 * T) ≤ Real.exp T * Real.exp (5 * T) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (6 * T) := by rw [← Real.exp_add]; ring_nf
  · exact ⟨hM.le, by linarith, hsize, by rw [hgdef, gridMesh]⟩

/-- The elementary ranges of §44.1: `98√u ≤ hP_* ≤ 102√u`, `h ≤ 1`, `h^{−1} ≤ e^{7u}`,
`h² = u/M` and `u ≤ K ≤ 4πu`. -/
theorem pitch_rows : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (M E : ℝ) (P : ℕ), 1 < M → 7 / 2 ≤ E → E ≤ 4 →
    u₀ ≤ edgeU M E → IsPitch M P →
    98 * Real.sqrt (edgeU M E) ≤ edgeMesh M E * P ∧
      edgeMesh M E * P ≤ 102 * Real.sqrt (edgeU M E) ∧
      0 < edgeMesh M E ∧ edgeMesh M E ≤ 1 ∧ (edgeMesh M E)⁻¹ ≤ Real.exp (7 * edgeU M E) ∧
      edgeMesh M E ^ 2 * M = edgeU M E ∧ 4 - edgeMesh M E ^ 2 ≤ E ∧
      edgeU M E ≤ edgeScale M E ∧ edgeScale M E ≤ 4 * Real.pi * edgeU M E := by
  refine ⟨1, le_rfl, fun M E P hM hE hE4 hu1 hP => ?_⟩
  have hsize := scales_size (M := M) (E := E) (by linarith)
  have huM := scales_size_le hM hE
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < edgeU M E := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM.le
  have huM0 : 0 < edgeU M E / M := div_pos hu0 hM0
  have hh0 : 0 < edgeMesh M E := Real.sqrt_pos.2 huM0
  have hh2 : edgeMesh M E ^ 2 = edgeU M E / M := Real.sq_sqrt huM0.le
  have hh1 : edgeMesh M E ≤ 1 := by
    rw [edgeMesh, Real.sqrt_le_one, div_le_one hM0]
    linarith
  have h1 : edgeMesh M E * Real.sqrt M = Real.sqrt (edgeU M E) := by
    rw [edgeMesh, ← Real.sqrt_mul huM0.le, div_mul_cancel₀ _ hM0.ne']
  have hsq1 : 1 ≤ Real.sqrt (edgeU M E) := Real.one_le_sqrt.2 hu1
  have hPup : (P : ℝ) ≤ 100 * Real.sqrt M + 2 := by
    have := (abs_le.1 hP.2).2
    linarith
  have hPlow : 100 * Real.sqrt M - 2 ≤ (P : ℝ) := by
    have := (abs_le.1 hP.2).1
    linarith
  have hA : 0 ≤ M * (4 - E) := mul_nonneg hM0.le (by linarith)
  have hlog4 : Real.log M ≤ 4 * Real.pi * edgeU M E := by
    have h3 : Real.log M / (4 * Real.pi) ≤ edgeU M E := by linarith
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have hK : edgeScale M E = M * (4 - E) + Real.log M := by
    unfold edgeScale
    rw [abs_of_nonneg (show (0 : ℝ) ≤ E by linarith)]
  have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨?_, ?_, hh0, hh1, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left hPlow hh0.le
    have h3 : edgeMesh M E * (100 * Real.sqrt M - 2) =
        100 * Real.sqrt (edgeU M E) - 2 * edgeMesh M E := by rw [← h1]; ring
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hPup hh0.le
    have h3 : edgeMesh M E * (100 * Real.sqrt M + 2) =
        100 * Real.sqrt (edgeU M E) + 2 * edgeMesh M E := by rw [← h1]; ring
    linarith
  · have h2 : (edgeMesh M E)⁻¹ ≤ Real.sqrt M := by
      rw [edgeMesh, ← Real.sqrt_inv, inv_div]
      exact Real.sqrt_le_sqrt (div_le_self hM0.le hu1)
    refine h2.trans ?_
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    conv_lhs => rw [← Real.exp_log hM0]
    refine Real.exp_le_exp.2 (hlog4.trans ?_)
    push_cast
    nlinarith [Real.pi_lt_d2]
  · rw [hh2, div_mul_cancel₀ _ hM0.ne']
  · have h2 : 4 - E ≤ edgeMesh M E ^ 2 := by
      rw [hh2, le_div_iff₀ hM0, hsize]
      have : 0 ≤ Real.log M / (4 * Real.pi) := div_nonneg hlogM (by positivity)
      linarith
    linarith
  · have h2 := div_le_self hlogM hpi
    rw [hK]
    linarith
  · rw [hK]
    have h2 := le_mul_of_one_le_left hA hpi
    have h3 : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
      rw [hsize]
      field_simp
    linarith

/-- The size of the clock `T = 32u^{9/10}`: it is large, below any multiple of `u`, and above any
multiple of `log u`. -/
theorem clock_rows (B : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    B ≤ upT u ∧ B * upT u ≤ u ∧ B * Real.log u ≤ upT u ∧ B ≤ Real.log u ∧
      upT u / 32 = u ^ (9 / 10 : ℝ) := by
  exact scales_clock B

end AndersonEdge.Incoming
