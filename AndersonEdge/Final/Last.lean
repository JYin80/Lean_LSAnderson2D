module

public import AndersonEdge.Final.Gauss
public import AndersonEdge.Final.Mesh
public import AndersonEdge.Join.Premise
public import AndersonEdge.Shift.NearDecay

/-!
# The last periodic test at bounded shifted energy

§65.5 [ss:last-scale:5]: the blocks at the comparison mesh at every large level, and the periodic
test on the physical mesh.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- §65.4 [ss:last-scale:4] at bounded shifted energy: the blocks at the mesh `1/⌈e^{Ak}⌉` on the
torus of `100 ⌈e^{Ck}/100⌉` units. The mesh exponent `A` is above any given multiple of `C + 1`, and
both precede the bound `U` of the shifted energy and the level `k`. -/
theorem near_block (ac : ℝ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ ac * (C + 1) ≤ A ∧ ∀ U : ℝ, ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k →
      |u| ≤ U → ProxyBlock (1 / meshInv A k) u (100 * lastTiles C k) (meshInv A k) := by
  obtain ⟨χ, hχ⟩ := exists_shiftCutoff
  obtain ⟨CT, C, Cs, Cout, hCT, hC, hCs, hCout, Hcomplete⟩ := near_complete hχ
  have hC1 : 1 ≤ C := by linarith
  set A := max 1 (ac * (C + 1)) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨A, C, hA1, hC1, le_max_right _ _, fun U => ?_⟩
  obtain ⟨D, Bch, CΘ, C₀, k₀, hBch, hC₀, Hcomplete⟩ :=
    Hcomplete A U 1 (1 / 4) 2 hA1 one_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k₁, Hgauss⟩ := gauss_half hχ Cout (A + 1) C 2 (by linarith) hC1 (by norm_num)
  obtain ⟨k₂, Hblock⟩ := proxy_block (Cout + 1) (A + 1) C (by linarith) hC1
  obtain ⟨k₃, hsm⟩ := strength_small C₀
  refine ⟨max (max k₀ k₁) (max (max k₂ k₃) (max 1 U)), fun k u hk hu => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk0, hk1⟩, ⟨hk2, hk3⟩, hk4, hk5⟩ := hk
  obtain ⟨t, ht, n₀, h⟩ := Hcomplete k u hk0 hu
  obtain ⟨ha0, ha1, -, hlog, hq, hM⟩ := mesh_facts (A := A) (k := k) (by linarith) hk4
  have hCsp : 0 < Cs := by rw [hCs]; linarith
  have huA : |u| ≤ (A + 1) * k := by nlinarith
  have key := Hgauss k ((meshInv A k : ℝ)⁻¹) u hk1 ha0 ha1 hlog (meshInv A k)
    (NearPar.scale ⟨A, C + 1, Cs, D, 1, 1 / 4, 2, Bch, CΘ, C₀⟩ k u)
    C₀ (Real.exp (-(Cs * k))) (max n₀ 1) hq hM rfl rfl le_rfl rfl rfl rfl (Real.exp_pos _)
    (hsm k hk3) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith)) (le_max_right _ _) t ht
    (fun i j hi hj hij => h _ i j (le_max_left _ _) hi hj hij)
  have := Hblock k ((meshInv A k : ℝ)⁻¹) u hk2 ha0 ha1 hlog huA (meshInv A k) hq key
  rw [one_div]
  exact this

/-- **The periodic test of §65.5 [ss:last-scale:5]** at bounded shifted energy. -/
theorem lastTest : LastTest := by
  obtain ⟨ac, -, Hreturn⟩ := mesh_return
  obtain ⟨A, C, hA, hC, hAC, Hblock⟩ := near_block ac
  obtain ⟨κ₀, Hreturn⟩ := Hreturn A C hA hC hAC
  intro U N₀ hU
  obtain ⟨k₀, Hblock⟩ := Hblock U
  set k := max (max k₀ κ₀) (max (max 1 U) N₀) with hk
  have h1 : k₀ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : κ₀ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : 1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h4 : U ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h5 : N₀ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  set q := meshInv A k with hq
  have hqe : Real.exp (A * k) ≤ q := Nat.le_ceil _
  have hq0 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hqe
  set N : ℝ := ((100 * lastTiles C k : ℕ) : ℝ) with hN
  have hNe : Real.exp (C * k) ≤ N := (lastTiles_size C k).1
  have hNk : k + 1 ≤ N := by
    have := Real.add_one_le_exp (C * k)
    nlinarith
  refine ⟨N + 1, min (1 / q) (1 / 4), lt_min (by positivity) (by norm_num), ?_⟩
  intro lam v hlam hlam' hv
  have hl1 : lam ≤ 1 / q := hlam'.trans (min_le_left _ _)
  have hl2 : lam ≤ 1 / 4 := hlam'.trans (min_le_right _ _)
  obtain ⟨m, hm0, -, hm⟩ := nearest_even_period (N := N) hlam (by linarith)
  have hm' := abs_le.1 hm
  exact ⟨m, hm0, by linarith, by linarith, Hreturn k lam v h2 (by nlinarith) q m hqe hlam hl1 hm
    (Hblock k v h1 hv)⟩

end AndersonEdge
