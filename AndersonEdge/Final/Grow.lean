module

public import AndersonEdge.Final.Gauss
public import AndersonEdge.Final.Mesh
public import AndersonEdge.Final.Period
public import AndersonEdge.Shift.GrowDecay

/-!
# The last periodic test at growing shifted energy

§66.3 [ss:growing:3]: the blocks at every mesh in the range of §66, the periodic test on the
physical mesh up to the energy four, and its two consequences.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- §66.3 [ss:growing:3]: the blocks at every mesh `a` with `2πv ≤ log(1/a) ≤ Av + 1` on the torus
of `100 ⌈e^{Cv}/100⌉` units. The exponent `A` is above any given multiple of `C + 1`. -/
theorem grow_block (ac : ℝ) :
    ∃ A C : ℝ, 2 * Real.pi + 1 ≤ A ∧ 500 ≤ C ∧ ac * (C + 1) ≤ A ∧ ∃ v₀ : ℝ,
      ∀ (a v : ℝ) [NeZero ⌈1 / a⌉₊], v₀ ≤ v → 0 < a → 2 * Real.pi * v ≤ Real.log (1 / a) →
        Real.log (1 / a) ≤ A * v + 1 → ProxyBlock a v (100 * lastTiles C v) ⌈1 / a⌉₊ := by
  -- (65.4) on the completed law, the return to the Gaussian field, then the blocks
  obtain ⟨χ, hχ⟩ := exists_shiftCutoff
  obtain ⟨CT, C, Cs, Cout, hCT, hC, hCs, hCout, hcomp⟩ := grow_complete hχ
  have hC1 : 1 ≤ C := by linarith
  have hπ := Real.pi_gt_three
  set A := max (2 * Real.pi + 1) (ac * (C + 1)) with hA
  have hAπ : 2 * Real.pi + 1 ≤ A := le_max_left _ _
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨D, Bch, CΘ, C₀, u₀, hBch, hC₀, hcomp⟩ := hcomp A 1 (1 / 4) 2 hAπ one_pos (by norm_num)
    le_rfl (by norm_num)
  obtain ⟨k₁, hhalf⟩ := gauss_half hχ Cout (A + 1) C 2 (by linarith) hC1 (by norm_num)
  obtain ⟨k₂, hblock⟩ := proxy_block (Cout + 1) (A + 1) C (by linarith) hC1
  obtain ⟨k₃, hsm⟩ := strength_small C₀
  have hCsp : 0 < Cs := by rw [hCs]; linarith
  refine ⟨A, C, hAπ, by linarith, le_max_right _ _, max (max u₀ k₁) (max (max k₂ k₃) 1), ?_⟩
  intro a v _ hv ha h1 h2
  simp only [max_le_iff] at hv
  obtain ⟨⟨hv0, hv1⟩, ⟨hv2, hv3⟩, hv4⟩ := hv
  have ha1 : a ≤ 1 := by
    by_contra h
    push Not at h
    have h3 : Real.log (1 / a) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one ha]; exact h.le)
    nlinarith
  have hlog : Real.log (1 / a) ≤ (A + 1) * v := by linarith
  obtain ⟨t, ht, n₀, h⟩ := hcomp a v hv0 ⟨ha, h1, h2⟩
  set c : GrowPar := ⟨A, C + 1, Cs, D, 1, 1 / 4, 2, Bch, CΘ, C₀⟩ with hc
  set s : TileScale := c.scale a v with hs
  have hsg : s = growTile a v (1 / 4) 2 Bch CΘ C₀ := by simp only [hs, hc, GrowPar.scale]
  have hrc : s.rc ≤ 8 * ⌈1 / a⌉₊ := by
    have h : s.rc = ⌈8 / a⌉₊ := by simp only [hsg, growTile]
    rw [h]
    refine Nat.ceil_le.2 ?_
    have := Nat.le_ceil (1 / a)
    push_cast
    calc 8 / a = 8 * (1 / a) := by ring
      _ ≤ _ := by gcongr
  have hsmall : 4 * s.p ≤ v ^ (-C₀) := by
    refine le_trans ?_ (hsm v hv3)
    have h9 : 0 ≤ v ^ (9 / 10 : ℝ) := by positivity
    have hp : s.p = Real.exp (-(100 * v ^ (9 / 10 : ℝ))) := by simp only [hsg, growTile]
    have : s.p ≤ Real.exp (-v ^ (9 / 10 : ℝ)) := hp ▸ Real.exp_le_exp.2 (by linarith)
    linarith
  have hcut : c.cut v = v ^ (-C₀) := by simp only [hc, GrowPar.cut]
  rw [hcut] at h
  have key := hhalf v a v hv1 ha ha1 hlog ⌈1 / a⌉₊ s C₀ (Real.exp (-(Cs * v))) (max n₀ 1) rfl
    (by simp only [hsg, growTile]) (by simp only [hsg, growTile]) (by simp only [hsg, growTile])
    hrc (by simp only [hsg, growTile]) (by simp only [hsg, growTile])
    (by simp only [hsg, growTile]) (by simp only [hsg, growTile, Real.exp_pos]) hsmall
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith)) (le_max_right _ _) t ht
    (fun i j hi hj hij => h _ i j (le_max_left _ _) hi hj hij)
  exact hblock v a v hv2 ha ha1 hlog (by rw [abs_of_pos (by linarith)]; nlinarith) ⌈1 / a⌉₊ rfl key

/-- A side `x` with `N - 1 ≤ x ≤ 2N`, where `N` is within a factor two of `e^{Cv}`, has
`|log x - Cv| ≤ 2` (§66.3). -/
private theorem grow_log_side {N x C v : ℝ} (hN1 : Real.exp (C * v) ≤ N)
    (hN2 : N ≤ 2 * Real.exp (C * v)) (hN : 4 ≤ N) (h1 : N - 1 ≤ x) (h2 : x ≤ 2 * N) :
    |Real.log x - C * v| ≤ 2 := by
  have hx : 0 < x := by linarith
  have he : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h3 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg, one_div]
    gcongr
  have he' : (4 : ℝ) ≤ Real.exp 2 := by
    have h3 := Real.add_one_le_exp (1 : ℝ)
    have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  rw [abs_le]
  constructor
  · have : C * v + (-2) ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx, Real.exp_add]
      nlinarith [Real.exp_pos (C * v)]
    linarith
  · have : Real.log x ≤ C * v + 2 := by
      rw [Real.log_le_iff_le_exp hx, Real.exp_add]
      nlinarith [Real.exp_pos (C * v)]
    linarith

/-- The statement `ProxyBlock` at two equal numbers of sites per unit (§65.4). -/
private theorem grow_proxy_sites {a u : ℝ} {N q r : ℕ} [NeZero (N * q)] [NeZero (N * r)]
    (h : r = q) (H : ProxyBlock a u N r) : ProxyBlock a u N q := by
  subst h
  exact H

/-- **The periodic test of §66.3 [ss:growing:3]** at growing shifted energy, up to the energy
four. -/
theorem growPeriod : GrowPeriod := by
  obtain ⟨ac, -, hreturn⟩ := mesh_return
  obtain ⟨A, C, hAπ, hC, hAC, w₀, hblocks⟩ := grow_block ac
  have hC1 : 1 ≤ C := by linarith
  have hπ := Real.pi_gt_three
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨κ₀, hreturn⟩ := hreturn A C hA1 hC1 hAC
  obtain ⟨κ₁, hdirect⟩ := direct_return C hC1
  refine ⟨C, 2, max (max κ₀ κ₁) (max w₀ 1), hC1, by norm_num, ?_⟩
  intro v lam hv hlam hl
  obtain ⟨hv', hvB'⟩ := max_le_iff.1 hv
  obtain ⟨hvB, hv2⟩ := max_le_iff.1 hvB'
  obtain ⟨hv0, hv1⟩ := max_le_iff.1 hv'
  obtain ⟨hN1, hN2, -⟩ := last_side (CN := C) (κ := v) (by linarith) hv2
  set N : ℝ := ((100 * lastTiles C v : ℕ) : ℝ) with hN
  have hNe : 4 ≤ N := by have := Real.add_one_le_exp (C * v); nlinarith
  have hlam1 : lam ≤ 1 / 4 := by
    have h1 : Real.log 4 ≤ Real.log (1 / lam) := by
      refine le_trans ?_ hl
      have : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      nlinarith
    have h2 := (Real.log_le_log_iff (by norm_num) (by positivity)).1 h1
    rw [le_div_iff₀ hlam] at h2
    linarith
  -- the comparison mesh is `1 / q` with `q = ⌈e^{Av}⌉`
  set q := meshInv A v with hq
  have hqe : Real.exp (A * v) ≤ q := Nat.le_ceil _
  have hq0 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hqe
  have hq2 : (q : ℝ) ≤ Real.exp (A * v + 1) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (A * v)).le
    have h2 := Real.add_one_le_exp (1 : ℝ)
    have h3 : 1 ≤ Real.exp (A * v) := Real.one_le_exp (by nlinarith)
    rw [Real.exp_add]
    have : (q : ℝ) < Real.exp (A * v) + 1 := h1
    nlinarith
  by_cases hc : lam ≤ 1 / q
  · -- a mesh below the comparison mesh: the change of mesh of §65.5
    obtain ⟨m, hm0, -, hm⟩ := nearest_even_period (N := N) hlam (by linarith)
    have hm' := abs_le.1 hm
    refine ⟨m, hm0, grow_log_side hN1 hN2 hNe (by linarith) (by linarith), ?_⟩
    have hqq : ⌈1 / (1 / (q : ℝ))⌉₊ = q := by rw [one_div_one_div, Nat.ceil_natCast]
    have hne : NeZero ⌈1 / (1 / (q : ℝ))⌉₊ := by rw [hqq]; infer_instance
    have hb := hblocks (1 / q) v hvB (by positivity) (by
        rw [one_div_one_div, Real.le_log_iff_exp_le hq0]
        exact (Real.exp_le_exp.2 (by nlinarith)).trans hqe)
      (by rw [one_div_one_div, Real.log_le_iff_le_exp hq0]; exact hq2)
    exact hreturn v lam v hv0 (by rw [abs_of_pos (by linarith)]; nlinarith) q m hqe hlam hc hm
      (grow_proxy_sites hqq hb)
  · -- a mesh above it: the blocks at the physical mesh itself
    push Not at hc
    have hne : NeZero ⌈1 / lam⌉₊ := ⟨(Nat.ceil_pos.2 (by positivity)).ne'⟩
    have h1 : 1 / lam < q := by rwa [div_lt_iff₀ hq0, ← div_lt_iff₀' hlam] at hc
    have hb := hblocks lam v hvB hlam hl (by
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact h1.le.trans hq2)
    refine ⟨100 * lastTiles C v * ⌈1 / lam⌉₊, inferInstance, ?_,
      hdirect v lam v hv1 hlam hlam1 _ rfl hb⟩
    have h2 := Nat.le_ceil (1 / lam)
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ 1 / lam by positivity)
    have h4 : 1 ≤ (⌈1 / lam⌉₊ : ℝ) * lam := by rwa [div_le_iff₀ hlam] at h2
    have h5 : (⌈1 / lam⌉₊ : ℝ) * lam ≤ 2 := by
      calc _ ≤ (1 / lam + 1) * lam := by gcongr
        _ = 1 + lam := by field_simp
        _ ≤ 2 := by linarith
    have h6 : ((100 * lastTiles C v * ⌈1 / lam⌉₊ : ℕ) : ℝ) * lam = N * (⌈1 / lam⌉₊ * lam) := by
      rw [Nat.cast_mul, mul_assoc]
    rw [h6]
    exact grow_log_side hN1 hN2 hNe (by nlinarith) (by nlinarith)

/-- The premise of §67 [unified-test] at growing shifted energy holds. -/
theorem growTest : GrowTest :=
  growTest_of_period growPeriod

end AndersonEdge
