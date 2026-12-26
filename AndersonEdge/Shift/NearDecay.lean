module

public import AndersonEdge.Removal.Decay
public import AndersonEdge.Shift.Recursion
public import AndersonEdge.Shift.Closing

/-!
# The end of the clock at bounded shifted energy

Proposition 29 [pr:decay] for the law of §65, with the order of the constants of the text: the clock
and the side precede the mesh exponent, which precedes the chart powers, the threshold, the tile and
the number of pieces. The completed law then has (65.4) [disp:last-scale:4].
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-- §65.2: the energy at the end of the clock at bounded shifted energy. `C_T`, `C_N`, `C_*` depend
on `ε₀` only and precede `A`; the tile keeps the properties of §§60–61, and `F_c` is defined by the
total shift of the same number `n` of pieces. -/
theorem near_decay {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (ε₀ : ℝ) (hε : 0 < ε₀) :
    ∃ CT CN Cs : ℝ, 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN ∧ Cs = 1000 * 10 ^ 6 * (CT + 2 * CN + 1) ∧
    ∀ A U D ξ η a₀ : ℝ, 0 < A → 9 * CN ≤ D → 0 < ξ → 0 < η → η ≤ 1 / 2 → 1 < a₀ →
    ∃ Bch CΘ C₀ k₀ : ℝ, 0 < Bch ∧ 13 ≤ C₀ ∧
    let c : NearPar := ⟨A, CN + 1, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩
    ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U → ∃ t : Tile 100 (meshInv A k), c.Good χ k u t ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        let s := c.scale k u
        let τ := Real.exp (-(Cs * k))
        (tileRemoval χ s (c.cut k) τ t (cutShift χ (c.cut k) s.p τ n s.R)
          (lastTiles CN k) n).energy (CT * k) ≤ ε₀ := by
  obtain ⟨CT, CN, hCT, hCN, Hdecay⟩ :=
    removal_decay hχ 1 1 1 ε₀ one_pos one_pos one_pos hε
  obtain ⟨K₁, Hdecay⟩ := Hdecay CN le_rfl
  set Cs : ℝ := 1000 * 10 ^ 6 * (CT + 2 * CN + 1) with hCs
  obtain ⟨K₂, Hinputs⟩ := near_inputs hχ CT CN Cs hCT hCN le_rfl
  have hCN5 : 500 ≤ CN := by linarith
  have hCspos : 0 < Cs := by positivity
  have hCsT : 2 * CT ≤ Cs := by rw [hCs]; nlinarith
  refine ⟨CT, CN, Cs, hCT, hCN, rfl, fun A U D ξ η a₀ hA hD hξ hη hη' ha₀ => ?_⟩
  obtain ⟨D₁, Hstart⟩ := near_start hχ A (CN + 1) hA (by linarith)
  have hD0 : 0 < D := by linarith
  obtain ⟨Bch, CΘ, C₀, k₁, hBch, hC₀, Htile⟩ :=
    near_tile_exists hχ A U (CN + 1) Cs (max D D₁) ξ η a₀ hA (by linarith) hCspos
      (lt_max_of_lt_left hD0) hξ hη hη' ha₀
  set c' : NearPar := ⟨A, CN + 1, Cs, max D D₁, ξ, η, a₀, Bch, CΘ, C₀⟩ with hc'
  have hval : c'.Valid := ⟨hA, by change 1 ≤ CN + 1; linarith, hCspos, lt_max_of_lt_left hD0, hξ,
    ⟨hη, hη'⟩, ha₀, hBch, hC₀⟩
  obtain ⟨k₂, Hstart⟩ := Hstart c' U k₁ rfl rfl (le_max_right _ _) hval Htile
  obtain ⟨k₃, Hterm⟩ := terminal_bound hχ (A + 1) CT (by linarith) hCT
  obtain ⟨k₄, hsm⟩ := strength_small C₀
  refine ⟨Bch, CΘ, C₀, max (max (max k₁ k₂) (max k₃ k₄)) (max (max K₁ K₂) (max U 2)), hBch, hC₀,
    ?_⟩
  intro c k u hk hu
  simp only [max_le_iff] at hk
  obtain ⟨⟨⟨hk1, hk2⟩, hk3, hk4⟩, ⟨hK1, hK2⟩, hkU, hk22⟩ := hk
  obtain ⟨t, ht⟩ := Htile k u hk1 hu
  refine ⟨t, IsGoodTile.mono_exp (by linarith) (le_max_left _ _) ht, ?_⟩
  have hk0 : 0 < k := by linarith
  have hkone : 1 ≤ k := by linarith
  obtain ⟨hA0, hR4, hR10, hR3⟩ := cut_facts hk22 hC₀
  obtain ⟨ha0, ha1, -, halog, haq, haM⟩ := mesh_facts hA hkone
  obtain ⟨-, -, hN3, hN4, hN5⟩ := last_side hCN5 hkone
  set s := c.scale k u with hs
  set τ := Real.exp (-(Cs * k)) with hτ
  have hsmall : 4 * s.p ≤ c.cut k := hsm k hk4
  obtain ⟨n₀, Hdecay⟩ := Hdecay k hK1 (100 * lastTiles CN k) s.p (c.cut k) τ
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hτT : τ ≤ Real.exp (-(2 * (CT * k))) := Real.exp_le_exp.2 (by nlinarith)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  intro s' τ'
  have hν := cutShift_isCentralShift hχ (A := c.cut k) (σ := s.p) (τ := τ) (R := s.R) (n := n)
    (Real.exp_pos _) hsmall (Real.exp_pos _) hτ1 hn1 hR4
  obtain ⟨h1, h2, h3⟩ := Hstart k u hk2 hu t ht _ hν (lastTiles CN k) hN4 hN3
  have hterm := Hterm k _ u hk3 ha0 ha1 halog (by nlinarith) (meshInv A k) (lastTiles CN k) n s
    (c.cut k) τ t _ haq haM rfl rfl le_rfl hR10 hR3 hA0 hsmall (Real.exp_pos _) hτT hn1 ht.law
    hν.prob hν.support
  have htb : TimeBounds (tileRemoval χ s (c.cut k) τ t (cutShift χ (c.cut k) s.p τ n s.R)
      (lastTiles CN k) n) k 1 1 1 (CT * k) ⌈Real.exp k⌉₊ :=
    timeBounds_of_start ht.law rfl hn1 (by rw [one_mul]; exact h1)
      (fun z => by have h := h2 hN5 z; rw [one_mul]; exact h) h3 hterm
  exact Hdecay _ rfl rfl rfl rfl ((le_max_left _ _).trans hn)
    (Hinputs k hK2 A u 1 (max D D₁) ξ a₀ Bch CΘ C₀ (lastTiles CN k) n rfl
      (hD.trans (le_max_left _ _)) hξ hn1 t _ ht.law hν (ht.incident τ le_rfl hτ1 n hn1) htb)

/-- (65.4) [disp:last-scale:4] with `B₀ = 10⁶` on the completed law of §65, for two probes of
strength `N⁻²` whose squares of radius four units meet no core. -/
theorem near_complete {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CT CN Cs Cout : ℝ, 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN ∧
      Cs = 1000 * 10 ^ 6 * (CT + 2 * CN + 1) ∧ 0 < Cout ∧
    ∀ A U ξ η a₀ : ℝ, 1 ≤ A → 0 < ξ → 0 < η → η ≤ 1 / 2 → 1 < a₀ →
    ∃ D Bch CΘ C₀ k₀ : ℝ, 0 < Bch ∧ 13 ≤ C₀ ∧
    let c : NearPar := ⟨A, CN + 1, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩
    ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
    let s := c.scale k u
    let τ := Real.exp (-(Cs * k))
    let q := meshInv A k
    let m := lastTiles CN k
    let N : ℝ := (100 * m : ℕ)
    ∃ t : Tile 100 q, t.IsTileLaw s ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (i j : Site (100 * m * q)), n₀ ≤ n →
      tilePos 100 q m i ∉ tileSquare 100 q (s.rc + 4 * q) →
      tilePos 100 q m j ∉ tileSquare 100 q (s.rc + 4 * q) → N / 20 ≤ unitDist i j →
      ∫ ω, ‖maskState s τ t (probeStr (N ^ (-2 : ℝ)) {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
          ∂fullLaw χ s (c.cut k) τ t (cutShift χ (c.cut k) s.p τ n s.R) m n ≤
        Cout * N ^ (-(10 ^ 6 + 1) : ℝ) := by
  obtain ⟨ε₀, Cout, hε, hCout, Hclose⟩ := closing hχ
  obtain ⟨CT, CN, Cs, hCT, hCN, rfl, Hdecay⟩ := near_decay hχ ε₀ hε
  refine ⟨CT, CN, 1000 * 10 ^ 6 * (CT + 2 * CN + 1), Cout, hCT, hCN, rfl, hCout,
    fun A U ξ η a₀ hA hξ hη hη' ha₀ => ?_⟩
  obtain ⟨D₀, K₀, Hclose⟩ := Hclose CT CN ξ (A + 1) hCT hCN hξ (by linarith)
  obtain ⟨Bch, CΘ, C₀, k₁, hBch, hC₀, Hdecay⟩ := Hdecay A U (max D₀ (9 * CN)) ξ η a₀
    (by linarith) (le_max_right _ _) hξ hη hη' ha₀
  obtain ⟨k₂, hsm⟩ := strength_small C₀
  refine ⟨max D₀ (9 * CN), Bch, CΘ, C₀, max (max K₀ k₁) (max k₂ (max U 1)), hBch, hC₀, ?_⟩
  intro c k u hk hu
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk0, hk1⟩, hk2, hkU, hkone⟩ := hk
  obtain ⟨t, ht, hdec⟩ := Hdecay k u hk1 hu
  refine ⟨t, ht.law, ?_⟩
  obtain ⟨ha0, ha1, -, halog, haq, haM⟩ := mesh_facts (show 0 < A by linarith) hkone
  have hP : 0 ≤ k ^ (9 / 10 : ℝ) := by positivity
  have hP1 : k ^ (9 / 10 : ℝ) ≤ k := by
    calc k ^ (9 / 10 : ℝ) ≤ k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hkone (by norm_num)
      _ = k := Real.rpow_one k
  exact Hclose (max D₀ (9 * CN)) k _ u (le_max_left _ _) hk0 ha0 ha1 halog (by nlinarith)
    (meshInv A k) (c.scale k u) C₀ (k ^ (9 / 10 : ℝ)) η haq haM rfl rfl le_rfl rfl hC₀ (hsm k hk2)
    (Real.exp_le_exp.2 (by linarith)) hP (by linarith) hη' t ht hdec

end AndersonEdge
