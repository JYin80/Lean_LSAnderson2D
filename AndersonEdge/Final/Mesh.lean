module

public import AndersonEdge.Final.Cover
public import AndersonEdge.Final.Block
public import AndersonEdge.Mesh.Derived

/-!
# The return to the physical mesh

§65.5 [ss:last-scale:5]: the blocks at the comparison mesh and (8.2) [disp:proxy:2] give the
periodic test (10.1) [disp:two-cuts:1] with `p = 1/16`, `B = 40` at the physical mesh.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open MeasureTheory Anderson2D.Grid

private theorem msh_hs_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) :
    0 ≤ hsOn G X Y := Real.sqrt_nonneg _

/-- `N^{-200}`, twice, is at most `(N')^{-40}` for `N' ≤ 2N`. -/
private theorem msh_power_row {N N' : ℝ} (hN : 100 ≤ N) (h0 : 0 < N') (h : N' ≤ 2 * N) :
    2 * N ^ (-200 : ℝ) ≤ N' ^ (-(40 * (1 / 16) / (1 / 16)) : ℝ) := by
  have h1 : (2 * N) ^ (-40 : ℝ) ≤ N' ^ (-40 : ℝ) := Real.rpow_le_rpow_of_nonpos h0 h (by norm_num)
  have h2 : 2 * N ^ (-200 : ℝ) ≤ (2 * N) ^ (-40 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith), show (-200 : ℝ) = -160 + -40 by norm_num,
      Real.rpow_add (by linarith), ← mul_assoc]
    gcongr
    have h3 : N ^ (-160 : ℝ) ≤ 100 ^ (-160 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by norm_num)
    have h4 : 2 * (100 : ℝ) ^ (-160 : ℝ) ≤ 2 ^ (-40 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
        div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      norm_num
    linarith
  have h5 : (-(40 * (1 / 16) / (1 / 16)) : ℝ) = -40 := by norm_num
  rw [h5]
  exact h2.trans h1

/-- The matrix of the periodic test (10.1) [disp:two-cuts:1] with sign `+1` is the matrix `D` of the
mesh, §8.1 [ss:proxy:1]. -/
private theorem msh_scaledK {l : ℕ} [NeZero l] (lam u : ℝ) (V : Site l → ℝ) :
    scaledK 1 lam u V = meshK lam u V := by
  simp only [scaledK, meshK, invDisorder]

/-- §65.5 [ss:last-scale:5]: the change from the mesh `1/q` with period `N` to a finer mesh `λ` with
a period `m`, `|m λ - N| ≤ λ`. The constant `a_c` of (8.2) [disp:proxy:2] precedes the clock and the
mesh exponent `A`. -/
theorem mesh_return : ∃ ac : ℝ, 0 < ac ∧ ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ac * (C + 1) ≤ A →
    ∃ κ₀ : ℝ, ∀ κ lam u : ℝ, κ₀ ≤ κ → |u| ≤ A * κ → ∀ (q m : ℕ) [NeZero q] [NeZero m],
      Real.exp (A * κ) ≤ q → 0 < lam → lam ≤ 1 / q →
      |m * lam - (100 * lastTiles C κ : ℕ)| ≤ lam →
      ProxyBlock (1 / q) u (100 * lastTiles C κ) q → PeriodTest lam u (1 / 16) 40 m := by
  obtain ⟨ac, hac, hcompare⟩ := mesh_compare_moment (A := 16) (p := 1 / 16) (J := 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ac, hac, fun A C hA hC hAC => ⟨max 2048 A,
    fun κ lam u hκ hu q m _ _ hq hlam hlam' hm hB => ?_⟩⟩
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  set M := 100 * lastTiles C κ with hM
  have hM1 : (100 : ℝ) ≤ M := by exact_mod_cast (lastTiles_size C κ).2.1
  have hCκ : κ ≤ C * κ := by nlinarith
  have hMe : Real.exp (C * κ) ≤ M := (lastTiles_size C κ).1
  have hMe' : (M : ℝ) ≤ 2 * Real.exp (C * κ) := (lastTiles_size C κ).2.2 (by linarith)
  have hM2 : (2049 : ℝ) ≤ M := by
    have h2 := Real.add_one_le_exp (C * κ)
    linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hq5 : (5 : ℝ) ≤ q := by
    have h2 := Real.add_one_le_exp (A * κ)
    nlinarith
  have hq5' : 5 ≤ q := by exact_mod_cast hq5
  have h1q : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hq0]; linarith
  have hm' := abs_le.1 hm
  have hl1 : lam ≤ 1 := hlam'.trans h1q
  have hside : ((M * q : ℕ) : ℝ) * (1 / q) = M := by push_cast; field_simp
  have hpair : IsMeshPair 16 M lam (1 / q) m (M * q) := by
    refine ⟨⟨by linarith, hlam, hl1, by linarith, by linarith⟩,
      ⟨by linarith, by positivity, h1q, by rw [hside]; linarith, by rw [hside]; linarith⟩,
      hlam', ?_⟩
    rw [hside]
    refine hm.trans (hlam'.trans ?_)
    have : 0 < 1 / (q : ℝ) := by positivity
    nlinarith
  have hfine : 1 / (q : ℝ) ≤ (M : ℝ) ^ (-ac) := by
    rw [Real.rpow_neg (by linarith), one_div]
    refine inv_anti₀ (by positivity) (le_trans ?_ hq)
    have h1 : (M : ℝ) ≤ Real.exp ((C + 1) * κ) := by
      refine hMe'.trans ?_
      rw [add_mul, Real.exp_add, one_mul, mul_comm]
      have : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
      gcongr
    calc (M : ℝ) ^ ac ≤ Real.exp ((C + 1) * κ) ^ ac := by gcongr
      _ = Real.exp (ac * (C + 1) * κ) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by gcongr)
  have hu' : |u| ≤ 16 * (1 + Real.log M) ^ 2 := by
    have h1 : κ ≤ Real.log M := hCκ.trans ((Real.le_log_iff_exp_le (by linarith)).2 hMe)
    refine hu.trans ?_
    nlinarith
  obtain ⟨n, k, S, c, c', tile, hS, hc, hc', hT, hν⟩ :=
    exists_refTiling (R := M) (by linarith) m (M * q)
  have hdiff := hcompare M lam (1 / q) u m (M * q) hpair hfine hu' S c c' tile _ hS hc hc' hT hν
  obtain ⟨f, hf1, hf2⟩ := exists_cover (N := M) (q := q) hS hc hc' (lastTiles_size C κ).2.1 hq5'
    hlam hlam' hm
  refine periodTest_of_hs (q := 1 / 16) hlam (by norm_num) le_rfl (by linarith) fun a b hab _ => ?_
  have hcard : ∀ x : Site (M * q), ((tball x q).card : ℝ) ≤ 9 * (q : ℝ) ^ 2 := by
    intro x
    have h3 : ((tball x q).card : ℝ) ≤ (2 * q + 1) ^ 2 := by exact_mod_cast card_tball_le x q
    have h4 : (2 * q + 1 : ℝ) ^ 2 ≤ (3 * q) ^ 2 := by gcongr; linarith
    linarith
  have hblock := hB (tball (f a) q) (tball (f b) q) (hcard _) (hcard _) (hf2 a b hab)
  have hmeas : ∀ (l : ℕ) [NeZero l] (h : ℝ) (X Y : Finset (Site l)),
      Measurable fun V : Site l → ℝ => ENNReal.ofReal (hsOn (meshK h u V)⁻¹ X Y ^ (1 / 16 : ℝ)) :=
    fun l _ h X Y => ((measurable_meshBlock h u X Y).pow_const _).ennreal_ofReal
  simp only [msh_scaledK]
  rw [← (meshField_measurePreserving hS hc).lintegral_comp (hmeas m lam _ _)]
  rw [← (meshField_measurePreserving hS hc').lintegral_comp (hmeas (M * q) (1 / q) _ _)] at hblock
  calc _ ≤ ∫⁻ g, (ENNReal.ofReal (hsOn (meshK (1 / q) u (meshField S c' g))⁻¹ (tball (f a) q)
          (tball (f b) q) ^ (1 / 16 : ℝ)) +
        ENNReal.ofReal (hsOn (meshDiff S c c' lam (1 / q) u g) Finset.univ Finset.univ ^
          (1 / 16 : ℝ))) ∂stdGauss (Fin n) := by
        refine lintegral_mono fun g => ?_
        dsimp only
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (msh_hs_nonneg _ _ _) _)
          (Real.rpow_nonneg (msh_hs_nonneg _ _ _) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (Real.rpow_le_rpow (msh_hs_nonneg _ _ _) (hsOn_cover hS hc hc'
          (meshK lam u (meshField S c g))⁻¹ (meshK (1 / q) u (meshField S c' g))⁻¹
          (hf1 a) (hf1 b)) (by norm_num)).trans ?_
        exact Real.rpow_add_le_add_rpow (msh_hs_nonneg _ _ _) (msh_hs_nonneg _ _ _)
          (by norm_num) (by norm_num)
    _ ≤ ENNReal.ofReal ((M : ℝ) ^ (-200 : ℝ)) + ENNReal.ofReal ((M : ℝ) ^ (-200 : ℝ)) := by
        have hme : Measurable fun g => ENNReal.ofReal (hsOn (meshK (1 / (q : ℝ)) u
            (meshField S c' g))⁻¹ (tball (f a) q) (tball (f b) q) ^ (1 / 16 : ℝ)) :=
          (hmeas (M * q) (1 / q) _ _).comp (meshField_measurePreserving hS hc').measurable
        rw [lintegral_add_left hme]
        exact add_le_add hblock hdiff
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := msh_power_row hM1 (N' := m * lam) (by linarith) (by linarith)
        linarith

/-- §66.3 [ss:growing:3] without a change of mesh: at `a = λ` the blocks on the torus of
`N ⌈1/λ⌉` sites are the periodic test on this period. -/
theorem direct_return (C : ℝ) (hC : 1 ≤ C) : ∃ κ₀ : ℝ, ∀ κ lam u : ℝ, κ₀ ≤ κ → 0 < lam →
    lam ≤ 1 / 4 → ∀ (q : ℕ) [NeZero q], q = ⌈1 / lam⌉₊ →
      ProxyBlock lam u (100 * lastTiles C κ) q →
        PeriodTest lam u (1 / 16) 40 (100 * lastTiles C κ * q) := by
  refine ⟨2048, fun κ lam u hκ hlam hlam' q _ hq hB => ?_⟩
  set M := 100 * lastTiles C κ with hM
  have hM1 : (100 : ℝ) ≤ M := by exact_mod_cast (lastTiles_size C κ).2.1
  have hM2 : (2048 : ℝ) ≤ M := by
    have h1 : Real.exp (C * κ) ≤ M := (lastTiles_size C κ).1
    have h2 := Real.add_one_le_exp (C * κ)
    have h3 : κ ≤ C * κ := by nlinarith
    linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hq1 : 1 / lam ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) < 1 / lam + 1 := hq ▸ Nat.ceil_lt_add_one (by positivity)
  have h1 : 1 ≤ (q : ℝ) * lam := by rwa [div_le_iff₀ hlam] at hq1
  have h2 : (q : ℝ) * lam ≤ 2 := by
    calc _ ≤ (1 / lam + 1) * lam := by gcongr
      _ = 1 + lam := by field_simp
      _ ≤ 2 := by linarith
  have hr : (unitRad lam : ℝ) ≤ q / 2 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc 1 / (2 * lam) = 1 / lam / 2 := by field_simp
      _ ≤ _ := by gcongr
  have hq4 : (4 : ℝ) ≤ q := by
    refine le_trans ?_ hq1
    rw [le_div_iff₀ hlam]; linarith
  have hside : ((M * q : ℕ) : ℝ) * lam = M * (q * lam) := by push_cast; ring
  refine periodTest_of_hs (q := 1 / 16) hlam (by norm_num) le_rfl (by rw [hside]; nlinarith)
    fun a b hab _ => ?_
  have hcard : ∀ x : Site (M * q), ((tball x (unitRad lam)).card : ℝ) ≤ 9 * (q : ℝ) ^ 2 := by
    intro x
    have h3 : ((tball x (unitRad lam)).card : ℝ) ≤ (2 * unitRad lam + 1) ^ 2 := by
      exact_mod_cast card_tball_le x (unitRad lam)
    have h4 : (2 * unitRad lam + 1 : ℝ) ^ 2 ≤ (3 * q) ^ 2 := by gcongr; linarith
    linarith
  simp only [msh_scaledK]
  refine (hB (tball a (unitRad lam)) (tball b (unitRad lam)) (hcard a) (hcard b) ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx y hy
    have h3 : (torusDist a b : ℝ) ≤ torusDist x y + 2 * unitRad lam := by
      exact_mod_cast torusDist_ball_le hx hy
    have h4 : (M : ℝ) * q / 5 ≤ torusDist a b := by
      have : ((M : ℝ) * q / 5) * lam ≤ torusDist a b * lam := by
        rw [hside] at hab; linarith
      exact le_of_mul_le_mul_right this hlam
    rw [le_div_iff₀ hq0]
    nlinarith
  · have h5 := msh_power_row hM1 (N' := ((M * q : ℕ) : ℝ) * lam) (by rw [hside]; positivity)
      (by rw [hside]; nlinarith)
    have h6 : (0 : ℝ) ≤ (M : ℝ) ^ (-200 : ℝ) := by positivity
    linarith

end AndersonEdge
