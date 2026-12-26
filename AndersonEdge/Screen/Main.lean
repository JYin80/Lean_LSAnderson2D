module

public import AndersonEdge.Screen.Layers

/-!
# Initial decay on the marked torus

Lemma 28 [lem:screen] for the tile with pins, for every law of the central shifts, and the bound
(44.3) [eq:A4] of the fourth moments, §51.4 [sub:screen-4].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Screen Anderson2D.Transmission

/-! ### The edge tile -/

section Edge

open Readings Packet

/-- Elementary bounds of the parameters near the edge. -/
private theorem main_edge_facts {M E : ℝ} (hM : 1 < M) (hE : 7 / 2 ≤ E) (hE4 : E ≤ 4) :
    edgeScale M E ≤ 4 * Real.pi * edgeU M E ∧ edgeU M E ≤ M ∧
      Real.log M ≤ 4 * Real.pi * edgeU M E ∧ |4 - E| * M ≤ 2 * edgeU M E ∧ 0 ≤ edgeU M E ∧
      Real.log M ≤ edgeScale M E := by
  have h0 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have h1 : 0 < Real.log M := Real.log_pos hM
  have hpi := Real.pi_gt_three
  have h2 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h3 : 0 < Real.log M / (4 * Real.pi) := by positivity
  have h4 : 4 * Real.pi * (Real.log M / (4 * Real.pi)) = Real.log M := by field_simp
  have h5 : Real.log M / (4 * Real.pi) ≤ M / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  unfold edgeScale edgeU
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ E), abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 - E)]
  refine ⟨?_, by nlinarith, ?_, by nlinarith, by linarith, by linarith⟩
  · rw [mul_add, h4]; nlinarith
  · rw [mul_add, h4]; nlinarith

/-- The number of tiles is large. -/
private theorem main_tiles_five {CN M E : ℝ} {P m : ℕ} [NeZero P] (hCN : 1 ≤ CN) (hM : 1 < M)
    (hE : 7 / 2 ≤ E)
    (hE4 : E ≤ 4) (hK : 20 ≤ edgeScale M E) (hP : IsPitch M P)
    (hm : m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊) : 5 ≤ m := by
  have hf := (main_edge_facts hM hE hE4).2.2.2.2.2
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  set K := edgeScale M E
  have h1 : Real.sqrt M ≤ Real.exp (K / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    have : M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    rw [this]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  have h2 : (P : ℝ) ≤ 102 * Real.exp (K / 2) := by
    have := (abs_le.1 hP.2).2
    have := Real.one_le_exp (show (0 : ℝ) ≤ K / 2 by linarith)
    linarith
  have h3 : (510 : ℝ) ≤ Real.exp (K / 2) := by
    have h4 : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := by
      gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.exp_natCast_mul] at h4
    have h5 : Real.exp (((10 : ℕ) : ℝ) * 1) ≤ Real.exp (K / 2) :=
      Real.exp_le_exp.2 (by push_cast; linarith)
    have h6 := h4.trans h5
    norm_num at h6
    linarith
  have h4 : 4 < Real.exp (CN * K) / P := by
    rw [lt_div_iff₀ hP0]
    have h5 : Real.exp (K / 2) * Real.exp (K / 2) ≤ Real.exp (CN * K) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  have : 4 < m := by rw [hm]; exact Nat.lt_ceil.2 (by exact_mod_cast h4)
  omega

/-- When all core sites are pins, `√M` is at most the number of pins. -/
private theorem main_core_card {P : ℕ} [NeZero P] {s : TileScale} {D' a' c' C₁ Cn W : ℝ}
    {p : PinTile P 1}
    (hp : IsPinned s D' a' c' C₁ Cn W p) (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊)
    (h : Set.range p.pos = tileSquare P 1 s.rc) : Real.sqrt s.M ≤ s.v ^ Cn := by
  classical
  refine le_trans ?_ hp.card_le
  have hroom := hp.tile.room
  set o := tileCtr P 1
  have ho : (o.1 : ℕ) = P / 2 * 1 := by
    simp only [o, tileCtr, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  let g : Fin (s.rc + 1) → Fin (P * 1) × Fin (P * 1) := fun i =>
    (⟨P / 2 * 1 + i, by omega⟩, o.2)
  have hg : ∀ i, g i ∈ Set.range p.pos := fun i => by
    rw [h]
    refine ⟨?_, by simp [g, o]⟩
    change |((P / 2 * 1 + i : ℕ) : ℤ) - ((o.1 : ℕ) : ℤ)| ≤ _
    rw [ho, abs_le]; omega
  choose f hf using hg
  have hinj : Function.Injective f := fun i j hij => by
    have h1 : g i = g j := by rw [← hf i, ← hf j, hij]
    have h2 := congrArg (fun x => (x.1 : ℕ)) h1
    simp only [g] at h2
    exact Fin.ext (by omega)
  have h1 := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at h1
  have h2 : 8 * Real.sqrt s.M ≤ s.rc := by rw [hrc]; exact Nat.le_ceil _
  have h3 : ((s.rc + 1 : ℕ) : ℝ) ≤ Fintype.card p.J := by exact_mod_cast h1
  push_cast at h3
  linarith [Real.sqrt_nonneg s.M]

/-- The net of the pins of the edge tile. -/
private theorem main_edge_net {M E η a₀ Bch CΘ C₀ D' a' c' C₁ Cn W : ℝ} {P : ℕ} [NeZero P]
    {p : PinTile P 1}
    (hM : 1 < M) (hu : 1 ≤ edgeU M E)
    (hp : IsPinned (edgeTile M E η a₀ Bch CΘ C₀) D' a' c' C₁ Cn W p) :
    IsCoreNet (edgeU M E) Cn (Real.sqrt (edgeU M E / M))
      (cellScale (edgeTile M E η a₀ Bch CΘ C₀) p) (edgeTile M E η a₀ Bch CΘ C₀).rc p.pos := by
  set s := edgeTile M E η a₀ Bch CΘ C₀ with hs
  have hroom := hp.tile.room
  have hM0 : 0 < Real.sqrt M := Real.sqrt_pos.2 (by linarith)
  by_cases hr : Set.range p.pos = tileSquare P 1 s.rc
  · refine Or.inl ⟨?_, ?_, hr⟩
    · unfold cellScale
      exact ite_eq_left hr
    · have h1 : Real.sqrt M ≤ edgeU M E ^ Cn := main_core_card hp rfl hr
      rw [Real.sqrt_div (by linarith), Real.rpow_neg (by linarith), ← one_div]
      have h2 : 1 ≤ Real.sqrt (edgeU M E) := Real.one_le_sqrt.2 hu
      gcongr
  · have hnet := hp.net.resolve_left hr
    have h21 := hnet.2.1
    simp only [packH, sub_sub_cancel] at h21
    refine Or.inr ⟨?_, h21, hnet.1, s.M, 4 - s.E, coreSide s.M, inferInstance, coreSite P, rfl, ?_,
      ?_, ?_⟩
    · unfold cellScale
      exact ite_eq_right hr
    · simp only [packH, sub_sub_cancel]
      rfl
    · intro z
      have hz : ∀ w : ZMod (coreSide s.M), |w.valMinAbs| ≤ s.rc := fun w => by
        have h := ZMod.natAbs_valMinAbs_le w
        have h' : coreSide s.M / 2 = s.rc := by
          change (2 * s.rc + 1) / 2 = s.rc
          omega
        rw [h'] at h
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h
      have key : ∀ w : ZMod (coreSide s.M),
          (((Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + w.valMinAbs).toNat :
            Fin (P * 1)) : ℕ) : ℤ) =
            (P / 2 * 1 : ℕ) + w.valMinAbs := fun w => by
        have h := abs_le.1 (hz w)
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact ⟨key _, key _⟩
    · have e : cellScale s p = s.v ^ (-20 : ℝ) := ite_eq_right hr
      rw [e]
      exact hnet.2

/-- The setting of §51 at the size `κ = u`: the exponents of the mesh and of the volume, and the
regimes of the auxiliary pins. -/
private theorem main_edge_setting {CN κ₀ M E η a₀ B CΘ C₀ D' a' c' C₁ Cn W : ℝ} {P m : ℕ}
    [NeZero P]
    [NeZero m] {p : PinTile P 1} {ν : Measure ℝ} (hCN : 1 ≤ CN)
    (h : ScreenSetting CN (max 60 (4 * Real.pi * max κ₀ 4)) M E η a₀ B CΘ C₀ D' a' c' C₁ Cn W P m
      p ν) :
    let s := edgeTile M E η a₀ B CΘ C₀
    TileSetting κ₀ (4 * Real.pi) (4 * Real.pi * CN + 2 * Real.pi + 5) 1 D' a' Cn W (edgeU M E)
        (cellScale s p) m s p ν ∧
      AuxRegime B (max Cn (1200024 * B + 1)) (edgeU M E) (cellScale s p) M E ∧ 5 ≤ m := by
  intro s
  have hM := h.M_gt
  obtain ⟨hE, hE4⟩ := h.energy
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := main_edge_facts hM hE hE4
  have hpi := Real.pi_gt_three
  set u := edgeU M E with hu
  have hK := h.size
  have hK60 : 60 ≤ edgeScale M E := (le_max_left _ _).trans hK
  have huv : max κ₀ 4 ≤ u :=
    le_of_mul_le_mul_left (((le_max_right _ _).trans hK).trans f1) (by positivity)
  have u4 : 4 ≤ u := (le_max_right _ _).trans huv
  have u0 : 0 < u := by linarith
  have hM0 : 0 < M := by linarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hhM : Real.sqrt (u / M) * Real.sqrt M = Real.sqrt u := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hM0.ne']
  have hh0 : 0 < Real.sqrt (u / M) := Real.sqrt_pos.2 (div_pos u0 hM0)
  have hh1 : Real.sqrt (u / M) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hM0]; exact f2
  have hL2 : 2 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hP := abs_le.1 h.pitch.2
  have hnet := main_edge_net hM (by linarith) h.pinned
  refine ⟨⟨(le_max_left _ _).trans huv, ⟨hM, f2⟩, ⟨f3, f4.trans ?_⟩, ?_, ⟨h.pitch.1, ⟨hh0, hh1⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, pinned_tilePins h.pinned, hnet, h.prob, h.range⟩, ?_, ?_⟩
  · nlinarith
  · change Real.exp (-edgeP M E) = _
    rw [one_mul]; rfl
  · change _ ≤ Real.sqrt (u / M) * _
    push_cast
    nlinarith
  · change Real.sqrt (u / M) * _ ≤ _
    push_cast
    nlinarith
  · have h1 : 8 * Real.sqrt M ≤ (⌈8 * Real.sqrt M⌉₊ : ℝ) := Nat.le_ceil _
    change _ ≤ Real.sqrt (u / M) * (⌈8 * Real.sqrt M⌉₊ : ℝ)
    nlinarith
  · have h1 : (⌈8 * Real.sqrt M⌉₊ : ℝ) ≤ 8 * Real.sqrt M + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    change Real.sqrt (u / M) * (⌈8 * Real.sqrt M⌉₊ : ℝ) ≤ _ + 2 * Real.sqrt (u / M)
    nlinarith
  · rcases hnet with h1 | h1
    exacts [Or.inl h1.1, Or.inr ⟨h1.1, h1.2.1⟩]
  · -- the number of sites
    have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    have h1 : (m : ℝ) ≤ Real.exp (CN * edgeScale M E) / P + 1 := by
      rw [h.tiles]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (P : ℝ) * m ≤ Real.exp (CN * edgeScale M E) + P := by
      have := mul_le_mul_of_nonneg_left h1 hP0.le
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hP0.ne'] at this
    have h3 : Real.sqrt M ≤ Real.exp (2 * Real.pi * u) := by
      rw [← Real.exp_log hsM, Real.log_sqrt hM0.le]
      refine Real.exp_le_exp.2 ?_
      linarith
    have h4 : Real.exp (CN * edgeScale M E) ≤ Real.exp (4 * Real.pi * CN * u) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h5 : (P : ℝ) ≤ 102 * Real.exp (2 * Real.pi * u) := by
      have := Real.one_le_exp (show 0 ≤ 2 * Real.pi * u by positivity)
      linarith [hP.2]
    set X := Real.exp ((4 * Real.pi * CN + 2 * Real.pi) * u) with hX
    have h6 : Real.exp (4 * Real.pi * CN * u) ≤ X := Real.exp_le_exp.2 (by nlinarith)
    have h7 : Real.exp (2 * Real.pi * u) ≤ X := Real.exp_le_exp.2 (by
      have : 0 ≤ 4 * Real.pi * CN * u := by positivity
      nlinarith)
    have h8 : (103 : ℝ) ≤ Real.exp (5 * u) := by
      have h9 : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := by
        gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [← Real.exp_natCast_mul] at h9
      refine le_trans (by norm_num) (h9.trans (Real.exp_le_exp.2 ?_))
      push_cast; linarith
    have hX0 : 0 < X := Real.exp_pos _
    have e : Real.exp ((4 * Real.pi * CN + 2 * Real.pi + 5) * u) = X * Real.exp (5 * u) := by
      rw [hX, ← Real.exp_add]; congr 1; ring
    rw [e]
    push_cast
    nlinarith
  · -- the regimes of the auxiliary pins
    by_cases hr : Set.range p.pos = tileSquare P 1 s.rc
    · exact Or.inl ((main_core_card h.pinned rfl hr).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ u) (le_max_left _ _)))
    have hK2 : s.chartN = ⌊Real.sqrt M * u ^ (-(24 * B))⌋₊ := by
      unfold TileScale.chartN TileScale.chartK
      change ⌊Real.sqrt M * (u ^ (12 * B)) ^ (-2 : ℝ)⌋₊ = _
      rw [← Real.rpow_mul u0.le]; congr 3; ring
    have hK1 : s.chartK ^ (100000 : ℝ) = u ^ (1200000 * B) := by
      unfold TileScale.chartK
      change (u ^ (12 * B)) ^ (100000 : ℝ) = _
      rw [← Real.rpow_mul u0.le]; congr 1; ring
    by_cases hf : s.IsFine
    · unfold TileScale.IsFine at hf
      rw [hK1, hK2] at hf
      refine Or.inr ⟨ite_eq_right hr, u, le_rfl, by nlinarith, f3.trans ?_, f4, hf⟩
      have := Real.pi_lt_d2; nlinarith
    · unfold TileScale.IsFine at hf
      rw [hK1, hK2, not_le] at hf
      refine Or.inl ?_
      have h1 := Nat.lt_floor_add_one (Real.sqrt M * u ^ (-(24 * B)))
      have hB : 0 ≤ B ∨ B < 0 := le_or_gt 0 B
      have h4 : 0 < u ^ (24 * B) := by positivity
      rcases hB with hB | hB
      · have h2 : 1 ≤ u ^ (1200000 * B) := Real.one_le_rpow (by linarith) (by linarith)
        have h3 : Real.sqrt M * u ^ (-(24 * B)) ≤ 2 * u ^ (1200000 * B) := by linarith
        calc Real.sqrt M = Real.sqrt M * u ^ (-(24 * B)) * u ^ (24 * B) := by
              rw [mul_assoc, ← Real.rpow_add u0]; simp
          _ ≤ 2 * u ^ (1200000 * B) * u ^ (24 * B) := by gcongr
          _ ≤ u * (u ^ (1200000 * B) * u ^ (24 * B)) := by
              rw [mul_assoc]; gcongr; linarith
          _ = u ^ (1200024 * B + 1) := by
              rw [← Real.rpow_add u0, ← Real.rpow_one_add' u0.le (by nlinarith)]; congr 1; ring
          _ ≤ u ^ (max Cn (1200024 * B + 1)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
      · -- a negative power is never fine only when the floor is zero
        exfalso
        have h2 : u ^ (1200000 * B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          (by linarith)
        have h3 : (1 : ℝ) ≤ Real.sqrt M * u ^ (-(24 * B)) := by
          have h5 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM.le
          have h6 : 1 ≤ u ^ (-(24 * B)) := Real.one_le_rpow (by linarith) (by linarith)
          nlinarith
        have h5 : (1 : ℝ) ≤ (⌊Real.sqrt M * u ^ (-(24 * B))⌋₊ : ℝ) := by
          exact_mod_cast Nat.one_le_floor_iff _ |>.2 h3
        linarith
  · exact main_tiles_five hCN hM hE hE4 (by linarith) h.pitch h.tiles

/-- The decay over the layers for the edge tile, in the form of §51.4 [sub:screen-4], from
`layer_decay` at a free size. -/
private theorem main_decay_edge : ∀ CN D₁ η' : ℝ, 1 ≤ CN → 0 < D₁ → 0 < η' →
    ∃ D a₁ : ℝ, 0 < D ∧ 0 < a₁ ∧
    ∀ D' a' : ℝ, D ≤ D' → a₁ ≤ a' → ∃ B₁ : ℝ, ∀ Bch : ℝ, B₁ ≤ Bch → ∀ c' C₁ Cn : ℝ, 7 ≤ Cn →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ, ∀ (M E η a₀ CΘ C₀ : ℝ) (P m : ℕ) [NeZero P] [NeZero m]
    (p : PinTile P 1) (ν : Measure ℝ),
    ScreenSetting CN K₀ M E η a₀ Bch CΘ C₀ D' a' c' C₁ Cn W P m p ν →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    ∀ (pr : Site (P * m * 1) → ℝ) (x₀ y₀ : Site (P * m * 1)), IsSource P 1 m pr x₀ y₀ →
    ∀ k : ℕ, 3 ≤ k → (y₀ = x₀ ∨ k + 1 ≤ torusDist (tileOf P 1 m y₀) (tileOf P 1 m x₀)) →
    farPower p.toTile s ν pr x₀ k ≤
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η') * edgeP M E)))) +
        Real.exp (-(D₁ * edgeU M E)) := by
  intro CN D₁ η' hCN hD₁ hη'
  have hpi := Real.pi_pos
  obtain ⟨D, a₁, hD, ha, H⟩ := layer_decay (4 * Real.pi) (4 * Real.pi * CN + 2 * Real.pi + 5) 1 D₁
    η' (by positivity) one_pos hD₁ hη'
  refine ⟨D, a₁, hD, ha, fun D' a' hD' ha' => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  refine ⟨B₁, fun B hB c' C₁ Cn hCn => ?_⟩
  obtain ⟨W₀, H⟩ := H B hB (max Cn (1200024 * B + 1)) Cn hCn
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₀, H⟩ := H W hW
  refine ⟨max 60 (4 * Real.pi * max κ₀ 4), ?_⟩
  intro M E η a₀ CΘ C₀ P m _ _ p ν hS s pr x₀ y₀ hsrc k hk hy
  obtain ⟨h1, h2, h3⟩ := main_edge_setting hCN hS
  have h4 := H _ _ P 1 m s p ν h1 h2 h3 pr x₀ y₀ hsrc k hk hy
  rw [one_mul] at h4
  exact h4

end Edge

/-! ### Distances of sites and of tiles -/

/-- The cyclic distance is at most the size of an integer representative of the difference. -/
private theorem main_cyc_le {N : ℕ} [NeZero N] {x y : ZMod N} {z : ℤ}
    (h : x - y = (z : ZMod N)) : cyclicDist x y ≤ z.natAbs := by
  have h1 : cyclicDist x y = (x - y).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [h1]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

/-- Twice the distance on the torus is at most the side. -/
private theorem main_dist_le {N : ℕ} [NeZero N] (x y : Site N) : 2 * torusDist x y ≤ N := by
  have key : ∀ u v : ZMod N, 2 * cyclicDist u v ≤ N := fun u v => by
    unfold cyclicDist
    have h1 : (u - v).val + (v - u).val ≤ N := by
      rw [← neg_sub u v, ZMod.neg_val]
      have := ZMod.val_lt (u - v)
      split_ifs with h
      · simp [h]
      · omega
    omega
  have h1 := key x.1 y.1
  have h2 := key x.2 y.2
  unfold torusDist
  omega

/-- The distance of a site from itself is zero. -/
private theorem main_dist_self {N : ℕ} (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

section Tiles

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- One coordinate: sites in tiles at distance `j` have distance less than `j + 1` pitches. -/
private theorem main_coord (u v : ZMod (b * m * q)) :
    cyclicDist u v < (cyclicDist ((v.val / (b * q) : ℕ) : ZMod m) ((u.val / (b * q) : ℕ) : ZMod m)
      + 1) * (b * q) := by
  have hP : 0 < b * q := Nat.pos_of_neZero _
  have hN : ((b * m * q : ℕ) : ℤ) = m * (b * q : ℕ) := by push_cast; ring
  set P := b * q
  set α := u.val / P with hα
  set β := v.val / P with hβ
  have hu : (u.val : ℤ) = P * α + (u.val % P : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
  have hv : (v.val : ℤ) = P * β + (v.val % P : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
  set δ : ZMod m := ((β : ℕ) : ZMod m) - ((α : ℕ) : ZMod m) with hδ
  have h1 : cyclicDist ((β : ℕ) : ZMod m) ((α : ℕ) : ZMod m) = δ.valMinAbs.natAbs := by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, hδ, ← neg_sub ((β : ℕ) : ZMod m), ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (β : ℤ) - α - δ.valMinAbs = m * j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 ?_
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.coe_valMinAbs,
      hδ, sub_self]
  have h2 : (u.val : ℤ) - v.val = -(δ.valMinAbs * P) + ((u.val % P : ℕ) - (v.val % P : ℕ) : ℤ) +
      ((b * m * q : ℕ) : ℤ) * (-j) := by
    linear_combination hu - hv - (P : ℤ) * hj + j * hN
  have h3 : u - v = ((-(δ.valMinAbs * P) + ((u.val % P : ℕ) - (v.val % P : ℕ) : ℤ) : ℤ) :
      ZMod (b * m * q)) := by
    have h4 : u - v = (((u.val : ℤ) - v.val : ℤ) : ZMod (b * m * q)) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    rw [h4, h2, Int.cast_add _ (((b * m * q : ℕ) : ℤ) * (-j)), Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
  refine (main_cyc_le h3).trans_lt ?_
  have h5 := Int.natAbs_add_le (-(δ.valMinAbs * P)) ((u.val % P : ℕ) - (v.val % P : ℕ) : ℤ)
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h5
  have h6 := Nat.mod_lt u.val hP
  have h7 := Nat.mod_lt v.val hP
  rw [h1, add_mul, one_mul]
  omega

/-- Sites in tiles at distance `j` have distance less than `j + 1` pitches. -/
private theorem main_dist_tile {P : ℕ} (hP : b * q = P) (x y : Site (b * m * q)) :
    torusDist x y < (torusDist (tileOf b q m y) (tileOf b q m x) + 1) * P := by
  subst hP
  unfold torusDist tileOf
  refine max_lt ((main_coord x.1 y.1).trans_le (Nat.mul_le_mul_right _ ?_))
    ((main_coord x.2 y.2).trans_le (Nat.mul_le_mul_right _ ?_))
  exacts [Nat.succ_le_succ (le_max_left _ _), Nat.succ_le_succ (le_max_right _ _)]

/-- Sites at distance at least `k + 1` pitches are in tiles at distance at least `k + 1`. -/
private theorem main_layer {P : ℕ} (hP : b * q = P) {x y : Site (b * m * q)} {k : ℕ}
    (h : (k + 1) * P ≤ torusDist x y) :
    k + 1 ≤ torusDist (tileOf b q m y) (tileOf b q m x) :=
  Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_right (h.trans_lt (main_dist_tile hP x y)) (Nat.zero_le _))

/-! ### The experiment on the sites and the absorbed power -/

variable {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ} {n : ℕ}

omit [NeZero m] in
/-- The potential in terms of the standardized field. -/
private theorem main_potential (w : Site m → t.Sample) :
    (fun x : Site (b * m * q) => glueField (fun c => (w c).2.2) x / Real.sqrt s.M) =
      gluePot b q m s.M fun c => (w c).2.2 := by
  funext x
  simp only [glueField, gluePot]

/-- The absorbed power at a sample of the tiles. -/
private theorem main_absorbed {pr : Site (b * m * q) → ℝ} (w : Site m → t.Sample)
    (x₀ y : Site (b * m * q)) :
    absorbed s pr x₀ (fun c => (w c).1, glueField fun c => (w c).2.2) y =
      markStr b q s.p pr (fun c => (w c).1) y * ‖srcCol s.E (gluePot b q m s.M
        fun c => (w c).2.2) (markStr b q s.p pr fun c => (w c).1) x₀ y‖ ^ 2 := by
  simp only [absorbed, main_potential]

omit [NeZero m] in
/-- The strengths of the marks are nonnegative. -/
private theorem main_mark_nonneg (hp : 0 ≤ s.p) (z : Site m → Fin 3) (x : Site (b * m * q)) :
    0 ≤ atCentres b q m (fun c => if z c = 1 then s.p else 0) x := by
  unfold atCentres
  beta_reduce
  split_ifs
  exacts [hp, le_rfl, le_rfl]

/-- The matrix of the experiment on the sites at time zero. -/
private theorem main_initial (w : Site m → t.Sample) :
    (tileSites χ s A τ t ν m n).initial w =
      scatMatrix (Anderson2D.Sampling.torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
        (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) s.E 0 := by
  simp only [Removal.initial, tileSites]

/-- Off the diagonal the squared entries of a column are four times the absorbed powers. -/
private theorem main_entry (hp : 0 ≤ s.p) (w : Site m → t.Sample)
    {S : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ}
    (hS : S = scatMatrix
      (Anderson2D.Sampling.torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
      (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) s.E 0)
    {y o : Site (b * m * q)} (hy : y ≠ o) :
    ‖S y o‖ ^ 2 = 4 * absorbed s 0 o (fun c => (w c).1, glueField fun c => (w c).2.2) y := by
  have ha : markStr b q s.p (0 : Site (b * m * q) → ℝ) (fun c => (w c).1) =
      atCentres b q m fun c => if (w c).1 = 1 then s.p else 0 := by
    funext x
    simp only [markStr, Pi.zero_apply, add_zero]
  rw [hS, entry_sq s.E _ (main_mark_nonneg hp fun c => (w c).1) hy]
  rw [main_absorbed, ha]

/-- The terms of the fourth moment of a column are multiples of the absorbed powers. -/
private theorem main_term (hp : 0 ≤ s.p) (w : Site m → t.Sample)
    {S : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ}
    (hS : S = scatMatrix
      (Anderson2D.Sampling.torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
      (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) s.E 0) (h : ℝ)
    (y o : Site (b * m * q)) : (h * torusDist o y) ^ 4 * ‖(S - 1) y o‖ ^ 2 =
      4 * (h * torusDist o y) ^ 4 *
        absorbed s 0 o (fun c => (w c).1, glueField fun c => (w c).2.2) y := by
  rcases eq_or_ne y o with rfl | hy
  · rw [main_dist_self]
    simp
  · rw [Matrix.sub_apply, Matrix.one_apply_ne hy, sub_zero, main_entry hp w hS hy]
    ring

/-- Averages over the samples of the tiles of weighted sums of absorbed powers. -/
private theorem main_transfer (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {pr : Site (b * m * q) → ℝ} (hpr : ∀ x, 0 ≤ pr x)
    (x₀ : Site (b * m * q)) (f : Site (b * m * q) → ℝ) :
    Integrable (fun w : Site m → t.Sample => ∑ y, f y *
        absorbed s pr x₀ (fun c => (w c).1, glueField fun c => (w c).2.2) y)
        (Measure.pi fun _ : Site m => t.law s ν) ∧
      ∫ w : Site m → t.Sample, ∑ y, f y *
        absorbed s pr x₀ (fun c => (w c).1, glueField fun c => (w c).2.2) y
          ∂(Measure.pi fun _ : Site m => t.law s ν) =
        ∑ y, f y * ∫ r, absorbed s pr x₀ r y ∂markField t s ν m := by
  have hΦ : Measurable fun w : Site m → t.Sample =>
      ((fun c => (w c).1, glueField fun c => (w c).2.2) :
        (Site m → Fin 3) × (Site (b * m * q) → ℝ)) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun c =>
      measurable_fst.comp (measurable_pi_apply c)) (measurable_pi_iff.2 fun x => ?_)
    unfold glueField
    exact (measurable_pi_apply (tilePos b q m x)).comp (measurable_snd.comp
      (measurable_snd.comp (measurable_pi_apply (tileOf b q m x))))
  have hi := (farPower_bounds (m := m) h hν hR hpr x₀).1
  have hs : Integrable (fun r => ∑ y, f y * absorbed s pr x₀ r y) (markField t s ν m) :=
    integrable_finsetSum _ fun y _ => (hi y).const_mul _
  have e : ∫ r, ∑ y, f y * absorbed s pr x₀ r y ∂markField t s ν m =
      ∑ y, f y * ∫ r, absorbed s pr x₀ r y ∂markField t s ν m := by
    rw [integral_finsetSum _ fun y _ => (hi y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  rw [← e]
  unfold markField at hs ⊢
  exact ⟨hs.comp_measurable hΦ, (integral_map hΦ.aemeasurable hs.aestronglyMeasurable).symm⟩

/-- The power beyond a layer as a sum over the sites. -/
private theorem main_farPower (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {pr : Site (b * m * q) → ℝ} (hpr : ∀ x, 0 ≤ pr x)
    (x₀ : Site (b * m * q)) (k : ℕ) : farPower t s ν pr x₀ k =
      ∑ y, (if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then (1 : ℝ) else 0) *
        ∫ r, absorbed s pr x₀ r y ∂markField t s ν m := by
  have hi := (farPower_bounds (m := m) h hν hR hpr x₀).1
  unfold farPower
  rw [integral_finsetSum _ fun y _ => ?_]
  · refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [one_mul]
    · rw [integral_zero, zero_mul]
  · split_ifs
    exacts [hi y, integrable_zero _ _ _]

/-- The absorbed powers are nonnegative. -/
private theorem main_absorbed_nonneg (hp : 0 ≤ s.p) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ x, 0 ≤ pr x) (x₀ : Site (b * m * q))
    (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ)) (y : Site (b * m * q)) :
    0 ≤ absorbed s pr x₀ r y := by
  unfold absorbed markStr
  exact mul_nonneg (add_nonneg (main_mark_nonneg hp _ _) (hpr _)) (sq_nonneg _)

end Tiles

/-! ### Units and sites for one site per unit -/

/-- For one site per unit the map of the units into the sites is a bijection and keeps the
distance. -/
private theorem main_unit_site (N : ℕ) [NeZero N] : Function.Bijective (contactSite N 1) ∧
    ∀ i j, torusDist (contactSite N 1 i) (contactSite N 1 j) = torusDist i j := by
  have key : ∀ L : ℕ, L = N → Function.Bijective (fun z : Site N =>
      (((z.1.val : ℕ), (z.2.val : ℕ)) : Site L)) ∧ ∀ i j : Site N, torusDist
        (((i.1.val : ℕ), (i.2.val : ℕ)) : Site L) (((j.1.val : ℕ), (j.2.val : ℕ)) : Site L) =
          torusDist i j := by
    rintro L rfl
    simp only [ZMod.natCast_zmod_val, implies_true, and_true]
    exact Function.bijective_id
  have e : contactSite N 1 = fun z : Site N => (((z.1.val : ℕ), (z.2.val : ℕ)) : Site (N * 1)) := by
    funext z
    simp only [contactSite, mul_one]
  rw [e]
  exact key (N * 1) (mul_one N)

/-- For one site per unit the entries in units are the entries on the sites. -/
private theorem main_unit_entry {N : ℕ} [NeZero N] (E : ℝ)
    (H : Matrix (Site (N * 1)) (Site (N * 1)) ℝ) (a : Site (N * 1) → ℝ) (i j : Site N) :
    (scatMatrix (contactHam (contactSite N 1) E H) (fun z => a (contactSite N 1 z)) E 0 - 1) i j =
      (scatMatrix H a E 0 - 1) (contactSite N 1 i) (contactSite N 1 j) := by
  classical
  obtain ⟨hκ, -⟩ := main_unit_site N
  have : IsEmpty ↥(Set.range (contactSite N 1))ᶜ := by
    rw [hκ.2.range_eq, Set.compl_univ]
    infer_instance
  have h := (scatMatrix_contactHam (contactSite N 1) hκ.1 E H a
    (fun x hx => absurd (hκ.2 x) hx) (by rw [Matrix.det_isEmpty]; exact isUnit_one) i j).2
  rw [Matrix.sub_apply, Matrix.sub_apply, ← h]
  simp only [Matrix.one_apply, hκ.1.eq_iff, Function.comp_def]

/-- The chord energy of fourth order, by the fourth moments of the columns at the sites which
absorb. -/
private theorem main_fourth_point {N : ℕ} [NeZero N] {C : Type*} [Fintype C] (E : ℝ)
    (H : Matrix (Site (N * 1)) (Site (N * 1)) ℝ) {a : Site (N * 1) → ℝ} {o : C → Site (N * 1)}
    (ha : ∀ x, (∀ c, x ≠ o c) → a x = 0) (h : ℝ) :
    h ^ 4 * fourthEnergy (scatMatrix (contactHam (contactSite N 1) E H)
        (fun z => a (contactSite N 1 z)) E 0) ≤
      64 * ∑ c, ∑ y, (h * torusDist (o c) y) ^ 4 * ‖(scatMatrix H a E 0 - 1) y (o c)‖ ^ 2 := by
  classical
  obtain ⟨hκ, hd⟩ := main_unit_site N
  set S := scatMatrix H a E 0 with hS
  set G : Site (N * 1) → ℝ := fun x => ∑ y, (h * torusDist x y) ^ 4 * ‖(S - 1) y x‖ ^ 2 with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun y _ =>
    mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _)
  have h1 : h ^ 4 * fourthEnergy (scatMatrix (contactHam (contactSite N 1) E H)
      (fun z => a (contactSite N 1 z)) E 0) ≤ 64 * ∑ x, G x := by
    unfold fourthEnergy scatW
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← hκ.sum_comp fun x => 64 * G x]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hG]
    rw [Finset.mul_sum, Finset.mul_sum, ← hκ.sum_comp fun y => 64 *
      ((h * torusDist (contactSite N 1 j) y) ^ 4 * ‖(S - 1) y (contactSite N 1 j)‖ ^ 2)]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : 0 ≤ chordSq N j i := by unfold chordSq; positivity
    have h3 : chordSq N j i ^ 2 ≤ (8 * (torusDist j i : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h2 (chordSq_le_torusDist j i) 2
    have h4 : chordSq N i j = chordSq N j i := by
      rw [chordSq_eq_sum, chordSq_eq_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hd, main_unit_entry, h4]
    have h6 : 0 ≤ h ^ 4 * ‖(S - 1) (contactSite N 1 i) (contactSite N 1 j)‖ ^ 2 :=
      mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3 h6).trans (le_of_eq ?_)) <;> ring
  have h2 : ∀ x ∉ Finset.univ.image o, G x = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun y _ => ?_
    have h3 : a x = 0 := ha x fun c hc => hx (Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc.symm⟩)
    rcases eq_or_ne y x with rfl | hy
    · rw [main_dist_self]
      simp
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hy, hS, masked_scat_off _ _ _ hy (Or.inr h3)]
      simp
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image o)) fun x _ hx => h2 x hx]
  exact Finset.sum_image_le_of_nonneg fun x _ => hG0 x

/-- The fourth moments of the columns at the centres bound the mean chord energy of fourth order. -/
private theorem main_fourth_sum {χ : ℝ → ℝ} {P m n : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    {A τ : ℝ} {t : Tile P 1} {ν : Measure ℝ} (ht : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {h X : ℝ}
    (hF : ∀ c : Site m, ∫ w, ∑ y, (h * torusDist (centreSite P 1 m c) y) ^ 4 *
      ‖((tileSites χ s A τ t ν m n).initial w - 1) y (centreSite P 1 m c)‖ ^ 2
        ∂(tileSites χ s A τ t ν m n).law ≤ X) :
    h ^ 4 * ∫ w, fourthEnergy ((tileRemoval χ s A τ t ν m n).initial w)
      ∂(tileRemoval χ s A τ t ν m n).law ≤ 64 * ((m : ℝ) ^ 2 * X) := by
  have hp := ht.p_pos.le
  have h0 : ∀ z : Site (P * m * 1), 0 ≤ (0 : Site (P * m * 1) → ℝ) z := fun _ => le_rfl
  have hh : 0 ≤ h ^ 4 := Even.pow_nonneg (by decide) _
  set H : (Site m → t.Sample) → Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℝ := fun w =>
    Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M fun c => (w c).2.2) with hH
  set a : (Site m → t.Sample) → Site (P * m * 1) → ℝ := fun w =>
    atCentres P 1 m fun c => if (w c).1 = 1 then s.p else 0 with ha
  set F : Site m → (Site m → t.Sample) → ℝ := fun c w =>
    ∑ y, (h * torusDist (centreSite P 1 m c) y) ^ 4 *
      ‖(scatMatrix (H w) (a w) s.E 0 - 1) y (centreSite P 1 m c)‖ ^ 2 with hFdef
  set U : (Site m → t.Sample) → ℝ := fun w => fourthEnergy (scatMatrix
    (contactHam (contactSite (P * m) 1) s.E (H w)) (fun z => a w (contactSite (P * m) 1 z)) s.E 0)
    with hU
  have hFi : ∀ c, Integrable (F c) (Measure.pi fun _ : Site m => t.law s ν) := fun c => by
    refine (main_transfer (m := m) ht hν hR h0 (centreSite P 1 m c) fun y =>
      4 * (h * torusDist (centreSite P 1 m c) y) ^ 4).1.congr (ae_of_all _ fun w => ?_)
    exact Finset.sum_congr rfl fun y _ => (main_term hp w rfl h y _).symm
  have hFm : ∀ c, ∫ w, F c w ∂(Measure.pi fun _ : Site m => t.law s ν) ≤ X := fun c => hF c
  have hU0 : ∀ w, 0 ≤ U w := fun w => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpt : ∀ w, h ^ 4 * U w ≤ 64 * ∑ c, F c w := fun w =>
    main_fourth_point s.E (H w) (a := a w) (o := centreSite P 1 m) (fun x hx =>
      masked_atCentres_off _ fun h' => hx _ ((masked_centre_iff x).1 h')) h
  have hint : ∫ w, h ^ 4 * U w ∂(Measure.pi fun _ : Site m => t.law s ν) ≤
      64 * ((m : ℝ) ^ 2 * X) := by
    have h1 := integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg hh (hU0 w))
      ((integrable_finsetSum Finset.univ fun c _ => hFi c).const_mul 64) (ae_of_all _ hpt)
    refine h1.trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun c _ => hFi c]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c _ => hFm c).trans_eq ?_)
      (by norm_num)
    have hcard : Fintype.card (Site m) = m * m := by rw [Fintype.card_prod, ZMod.card]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [integral_const_mul] at hint
  simp only [Removal.initial, tileRemoval]
  exact hint

/-! ### Statements -/

/-- The integrals of Lemma 28 [lem:screen] in terms of the power beyond a layer: a contact column
and two unit probes, with the distance measured in sites and in tiles. -/
theorem screen_farPower {χ : ℝ → ℝ} {P m n : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    {A τ : ℝ} {t : Tile P 1} {ν : Measure ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (k : ℕ) :
    let e := tileSites χ s A τ t ν m n
    (∀ o ∈ Set.range (centreSite P 1 m), 1 ≤ k →
      ∫ w, ∑ y, (if (k + 1) * P ≤ torusDist o y then ‖e.initial w y o‖ ^ 2 else 0) ∂e.law ≤
        4 * farPower t s ν 0 o k) ∧
    ∀ x y : Site (P * m * 1), 1 ≤ k → (k + 1) * P ≤ torusDist x y →
      let pr : Site (P * m * 1) → ℝ := Pi.single x 1 + Pi.single y 1
      k + 1 ≤ torusDist (tileOf P 1 m y) (tileOf P 1 m x) ∧
      ∫ w, ‖scatResolvent (e.ham w) (fun z => e.str w z + pr z) e.E 0 x y‖ ^ 2 ∂e.law ≤
        farPower t s ν pr x k := by
  intro e
  have hp := h.p_pos.le
  refine ⟨fun o _ _ => ?_, fun x y _ hxy => ?_⟩
  · have h0 : ∀ z : Site (P * m * 1), 0 ≤ (0 : Site (P * m * 1) → ℝ) z := fun _ => le_rfl
    set f : Site (P * m * 1) → ℝ := fun y => 4 *
      (if k ≤ torusDist (tileOf P 1 m y) (tileOf P 1 m o) then (1 : ℝ) else 0) with hf
    obtain ⟨i1, i2⟩ := main_transfer (m := m) h hν hR h0 o f
    have e1 : 4 * farPower t s ν 0 o k =
        ∑ y, f y * ∫ r, absorbed s 0 o r y ∂markField t s ν m := by
      rw [main_farPower h hν hR h0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [hf]; ring
    rw [e1, ← i2]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => Finset.sum_nonneg fun y _ => ?_) i1
      (ae_of_all _ fun w => Finset.sum_le_sum fun y _ => ?_)
    · split_ifs
      exacts [sq_nonneg _, le_rfl]
    · have hf0 : 0 ≤ f y * absorbed s 0 o (fun c => (w c).1, glueField fun c => (w c).2.2) y := by
        refine mul_nonneg ?_ (main_absorbed_nonneg hp h0 _ _ _)
        simp only [hf]
        split_ifs <;> norm_num
      by_cases hd : (k + 1) * P ≤ torusDist o y
      · have h1 : k + 1 ≤ torusDist (tileOf P 1 m y) (tileOf P 1 m o) :=
          main_layer (mul_one P) hd
        have hy : y ≠ o := by
          rintro rfl
          rw [main_dist_self] at hd
          exact absurd hd (Nat.not_le.2 (Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_neZero P)))
        have h2 : f y = 4 := by
          simp only [hf]
          rw [ite_eq_left ((Nat.le_succ k).trans h1), mul_one]
        rw [ite_eq_left hd, h2]
        exact (main_entry hp w (main_initial w) hy).le
      · rw [ite_eq_right hd]
        exact hf0
  · intro pr
    have h1 : k + 1 ≤ torusDist (tileOf P 1 m y) (tileOf P 1 m x) := main_layer (mul_one P) hxy
    have hs : ∀ x z : Site (P * m * 1), 0 ≤ (Pi.single x 1 : Site (P * m * 1) → ℝ) z :=
      fun x z => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
    have hpr : ∀ z, 0 ≤ pr z := fun z => add_nonneg (hs x z) (hs y z)
    refine ⟨h1, ?_⟩
    set f : Site (P * m * 1) → ℝ := fun z =>
      if k ≤ torusDist (tileOf P 1 m z) (tileOf P 1 m x) then (1 : ℝ) else 0 with hf
    obtain ⟨i1, i2⟩ := main_transfer (m := m) h hν hR hpr x f
    rw [main_farPower h hν hR hpr, ← i2]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) i1 (ae_of_all _ fun w => ?_)
    have ha : ∀ z, 0 ≤ markStr P 1 s.p pr (fun c => (w c).1) z := fun z => by
      unfold markStr
      exact add_nonneg (main_mark_nonneg hp _ _) (hpr z)
    have hx : 1 ≤ markStr P 1 s.p pr (fun c => (w c).1) x := by
      have h2 := main_mark_nonneg hp (fun c => (w c).1) x
      have h3 := hs y x
      simp only [markStr, pr, Pi.add_apply, Pi.single_eq_same]
      linarith
    have hy : 1 ≤ markStr P 1 s.p pr (fun c => (w c).1) y := by
      have h2 := main_mark_nonneg hp (fun c => (w c).1) y
      have h3 := hs x y
      simp only [markStr, pr, Pi.add_apply, Pi.single_eq_same]
      linarith
    have h2 := probe_sq s.E (gluePot P 1 m s.M fun c => (w c).2.2) ha hx hy
    have h3 : f y * absorbed s pr x (fun c => (w c).1, glueField fun c => (w c).2.2) y ≤
        ∑ z, f z * absorbed s pr x (fun c => (w c).1, glueField fun c => (w c).2.2) z := by
      refine Finset.single_le_sum (f := fun z => f z *
        absorbed s pr x (fun c => (w c).1, glueField fun c => (w c).2.2) z) (fun z _ => ?_)
        (Finset.mem_univ y)
      refine mul_nonneg ?_ (main_absorbed_nonneg hp hpr _ _ _)
      simp only [hf]
      split_ifs <;> norm_num
    refine le_trans ?_ h3
    have h4 : f y = 1 := by
      simp only [hf]
      rw [ite_eq_left ((Nat.le_succ k).trans h1)]
    rw [h4, one_mul]
    exact h2.trans_eq (main_absorbed w x y).symm

/-- (51.1) [eq:P76] from the layer profile of a contact column. The profile is measured in tiles, so
that each layer is counted at its own distance. -/
theorem screen_moment {χ : ℝ → ℝ} {P m n : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    {A τ h L Λ δ : ℝ} {t : Tile P 1} {ν : Measure ℝ} (ht : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hh : 0 ≤ h) (hL : h * P ≤ 102 * L)
    (hΛ : 1 ≤ Λ) (hδ : 0 ≤ δ) {o : Site (P * m * 1)} (ho : o ∈ Set.range (centreSite P 1 m))
    (hF : ∀ k : ℕ, 4 ≤ k → farPower t s ν 0 o k ≤ Real.exp (-((k - 3 : ℝ) / Λ)) + δ) :
    let e := tileSites χ s A τ t ν m n
    ∫ w, ∑ y, (h * torusDist o y) ^ 4 * ‖(e.initial w - 1) y o‖ ^ 2 ∂e.law ≤
      4 * (102 * L) ^ 4 * (256 + 346 * Λ ^ 4 + (m + 1 : ℝ) ^ 4 * δ) := by
  intro e
  have hp := ht.p_pos.le
  have h0 : ∀ z : Site (P * m * 1), 0 ≤ (0 : Site (P * m * 1) → ℝ) z := fun _ => le_rfl
  have hP : (0 : ℝ) ≤ h * P := mul_nonneg hh (Nat.cast_nonneg _)
  obtain ⟨-, hb, -⟩ := farPower_bounds (m := m) ht hν hR h0 o
  set d : Site (P * m * 1) → ℕ := fun y => torusDist (tileOf P 1 m y) (tileOf P 1 m o) with hd
  set g : Site (P * m * 1) → ℝ := fun y => ∫ r, absorbed s 0 o r y ∂markField t s ν m with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => integral_nonneg fun r => main_absorbed_nonneg hp h0 _ _ _
  have hfar : ∀ k, farPower t s ν 0 o k = ∑ y, (if k ≤ d y then (1 : ℝ) else 0) * g y :=
    main_farPower ht hν hR h0 o
  have hdm : ∀ y, d y < m + 1 := fun y => by
    have := main_dist_le (tileOf P 1 m y) (tileOf P 1 m o)
    simp only [hd]
    omega
  -- the mean power absorbed at each distance of the tiles
  set a : ℕ → ℝ := fun j => ∑ y with d y = j, g y with ha
  have hφ : ∀ φ : ℕ → ℝ, ∑ j ∈ Finset.range (m + 1), φ j * a j = ∑ y, φ (d y) * g y := fun φ => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1)) (g := d)
      fun y _ => Finset.mem_range.2 (hdm y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
  have ha0 : ∀ j, 0 ≤ a j := fun j => Finset.sum_nonneg fun y _ => hg0 y
  have ha1 : ∑ j ∈ Finset.range (m + 1), a j ≤ 1 := by
    have h1 := hφ fun _ => 1
    have h2 := hfar 0
    simp only [one_mul, Nat.zero_le, ite_true] at h1 h2
    rw [h1, ← h2]
    exact (hb 0).2
  have haF : ∀ k, 4 ≤ k → k < m + 1 → ∑ j ∈ Finset.Ico k (m + 1), a j ≤
      Real.exp (-((k - 3 : ℝ) / Λ)) + δ := fun k hk _ => by
    refine le_of_eq_of_le ?_ (hF k hk)
    have h1 := hφ fun j => if k ≤ j then 1 else 0
    have h2 : Finset.Ico k (m + 1) = (Finset.range (m + 1)).filter fun j => k ≤ j := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      exact and_comm
    rw [h2, Finset.sum_filter, hfar]
    simp only [ite_mul, one_mul, zero_mul] at h1 ⊢
    exact h1
  have hab := layer_abel hΛ hδ ha0 ha1 haF
  rw [hφ] at hab
  obtain ⟨i1, i2⟩ := main_transfer (m := m) ht hν hR h0 o
    fun y => 4 * (102 * L) ^ 4 * ((d y : ℝ) + 1) ^ 4
  calc ∫ w, ∑ y, (h * torusDist o y) ^ 4 * ‖(e.initial w - 1) y o‖ ^ 2 ∂e.law
      ≤ ∑ y, 4 * (102 * L) ^ 4 * ((d y : ℝ) + 1) ^ 4 * g y := by
        rw [← i2]
        refine integral_mono_of_nonneg (ae_of_all _ fun w => Finset.sum_nonneg fun y _ =>
          mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _)) i1
          (ae_of_all _ fun w => Finset.sum_le_sum fun y _ => ?_)
        refine (main_term hp w (main_initial w) h y o).trans_le
          (mul_le_mul_of_nonneg_right ?_ (main_absorbed_nonneg hp h0 _ _ _))
        rw [mul_assoc 4, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg hh (Nat.cast_nonneg _)) ?_ 4) (by norm_num)
        have h1 := main_dist_tile (b := P) (q := 1) (m := m) (mul_one P) o y
        have h2 : (torusDist o y : ℝ) ≤ ((d y : ℝ) + 1) * P := by exact_mod_cast h1.le
        calc h * torusDist o y ≤ h * (((d y : ℝ) + 1) * P) := mul_le_mul_of_nonneg_left h2 hh
          _ = h * P * ((d y : ℝ) + 1) := by ring
          _ ≤ 102 * L * ((d y : ℝ) + 1) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = 4 * (102 * L) ^ 4 * ∑ y, ((d y : ℝ) + 1) ^ 4 * g y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 4 * (102 * L) ^ 4 * (256 + 346 * Λ ^ 4 + (m + 1 : ℝ) ^ 4 * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num)
          (Even.pow_nonneg (by decide) _))
        push_cast at hab
        exact hab

/-- Lemma 28 [lem:screen]: (51.1) [eq:P76] and (51.2) [eq:P77] with the layer profile, for every
tile with pins and every law of central shifts on `[-R, R]`. The order of the constants: `C_N`,
`L₀`, `η`, then lower bounds for the exceptional order `D'` and the accuracy `a'`, then for `B_ch`,
then for `W`, then the threshold. The other powers of the tile are arbitrary. -/
theorem pinned_screen : ∀ CN L₀ η : ℝ, 500 ≤ CN → 0 < η → η ≤ 1 / 2 → ∃ D₁ a₁ : ℝ,
    ∀ D' a' : ℝ, D₁ ≤ D' → a₁ ≤ a' → ∃ B₁ : ℝ, ∀ Bch : ℝ, B₁ ≤ Bch → ∀ c' C₁ Cn : ℝ, 7 ≤ Cn →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ, ∀ (M E a₀ CΘ C₀ : ℝ) (P m : ℕ) [NeZero P] [NeZero m]
    (p : PinTile P 1) (ν : Measure ℝ),
    ScreenSetting CN K₀ M E η a₀ Bch CΘ C₀ D' a' c' C₁ Cn W P m p ν →
    ∀ (χ : ℝ → ℝ) (A τ : ℝ) (n : ℕ),
      ScreenBounds (tileSites χ (edgeTile M E η a₀ Bch CΘ C₀) A τ p.toTile ν m n)
        (Set.range (centreSite P 1 m)) P (edgeMesh M E) (edgeP M E) η L₀
        (((P * m : ℕ) : ℝ) ^ (-L₀)) := by
  intro CN L₀ η hCN hη hη'
  set L := max L₀ 0 with hL
  set D₁ := max (4 * Real.pi * CN * L + 1) (16 * Real.pi * CN + 2) with hD₁
  have hpi := Real.pi_pos
  have hD1 : 0 < D₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨D, a₁, -, -, H⟩ := main_decay_edge CN D₁ (η / 16) (by linarith) hD1 (by positivity)
  refine ⟨D, a₁, fun D' a' hD' ha' => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  refine ⟨B₁, fun B hB c' C₁ Cn hCn => ?_⟩
  obtain ⟨W₀, H⟩ := H B hB c' C₁ Cn hCn
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨K₁, H⟩ := H W hW
  obtain ⟨K₂, HC⟩ := layer_count CN L η hCN hη
  obtain ⟨K₃, HE⟩ := layer_error CN L D₁ (by linarith) (le_max_right _ _) (le_max_left _ _)
    (le_max_right _ _)
  obtain ⟨K₄, HM⟩ := layer_moment η hη hη'
  refine ⟨max (max K₁ K₂) (max K₃ K₄), ?_⟩
  intro M E a₀ CΘ C₀ P m _ _ p ν hS χ A τ n
  have hK := hS.size
  have k1 : K₁ ≤ edgeScale M E := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have k2 : K₂ ≤ edgeScale M E := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have k3 : K₃ ≤ edgeScale M E := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k4 : K₄ ≤ edgeScale M E := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hM := hS.M_gt
  obtain ⟨hE, hE4⟩ := hS.energy
  obtain ⟨-, -, -, -, u0, -⟩ := main_edge_facts hM hE hE4
  have hP0 : 0 ≤ edgeP M E := Real.rpow_nonneg u0 _
  set s := edgeTile M E η a₀ B CΘ C₀ with hs
  have ht : p.toTile.IsTileLaw s := hS.pinned.tile
  have H := H M E η a₀ CΘ C₀ P m p ν { hS with size := k1 }
  obtain ⟨e1, e2⟩ := HE M E hM hE hE4 k3 P m hS.pitch hS.tiles
  obtain ⟨m1, -⟩ := HM M E hM hE hE4 k4 P hS.pitch
  have hN1 : (1 : ℝ) ≤ ((P * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne P) (NeZero.ne m))
  have hLL : ((P * m : ℕ) : ℝ) ^ (-L) ≤ ((P * m : ℕ) : ℝ) ^ (-L₀) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (le_max_left _ _))
  have hNL : 0 < ((P * m : ℕ) : ℝ) ^ (-L) := by positivity
  have he0 := Real.exp_pos (-(D₁ * edgeU M E))
  -- the weaker rate
  have rate : ∀ (k : ℕ) (θ : ℝ), 3 ≤ k → θ ≤ η →
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + θ) * edgeP M E)))) ≤
        Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η) * edgeP M E)))) := fun k θ hk hθ => by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hP0))
  -- one column of a contact
  have col : ∀ o ∈ Set.range (centreSite P 1 m), ∀ k : ℕ, 3 ≤ k → farPower p.toTile s ν 0 o k ≤
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η / 16) * edgeP M E)))) +
        Real.exp (-(D₁ * edgeU M E)) := fun o ho k hk =>
    H 0 o o (Or.inl ⟨rfl, rfl, by obtain ⟨c, hc⟩ := ho; exact ⟨c, hc.symm⟩⟩) k hk (Or.inl rfl)
  -- two probes
  have prb : ∀ (x y : Site (P * m * 1)) (k : ℕ), 4 ≤ k → (k + 1) * P ≤ torusDist x y →
      let e := tileSites χ s A τ p.toTile ν m n
      let pr : Site (P * m * 1) → ℝ := Pi.single x 1 + Pi.single y 1
      ∫ w, ‖scatResolvent (e.ham w) (fun z => e.str w z + pr z) e.E 0 x y‖ ^ 2 ∂e.law ≤
        Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η) * edgeP M E)))) +
          Real.exp (-(D₁ * edgeU M E)) := fun x y k hk hxy => by
    obtain ⟨h1, h2⟩ := (screen_farPower (χ := χ) (A := A) (τ := τ) (n := n) ht hS.prob hS.range
      k).2 x y (by omega) hxy
    have hne : x ≠ y := by
      intro h0
      have h4 : torusDist x y = 0 := by rw [h0]; simp [torusDist, cyclicDist]
      have h5 := Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_ne_zero (NeZero.ne P))
      exact absurd (h5.trans_le (hxy.trans h4.le)) (lt_irrefl 0)
    have h3 := H _ x y (Or.inr ⟨hne, rfl⟩) k (by omega) (Or.inr h1)
    exact h2.trans (h3.trans (add_le_add_left (rate k (η / 16) (by omega) (by linarith)) _))
  have str : ∀ (x y : Site (P * m * 1)) w, let e := tileSites χ s A τ p.toTile ν m n
      let x' : Anderson2D.Site e.N := x
      let y' : Anderson2D.Site e.N := y
      let pr : Site (P * m * 1) → ℝ := Pi.single x 1 + Pi.single y 1
      e.str w + Pi.single x' 1 + Pi.single y' 1 = fun z => e.str w z + pr z := fun x y w => by
    funext z
    exact add_assoc _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o ho
    refine le_trans (screen_moment (L := Real.sqrt (edgeU M E))
      (Λ := Real.exp ((2 + η / 8) * edgeP M E)) (δ := Real.exp (-(D₁ * edgeU M E)))
      ht hS.prob hS.range (Real.sqrt_nonneg _) ?_ (Real.one_le_exp (by positivity)) he0.le ho
      fun k hk => ?_) ?_
    · have h1 := (abs_le.1 hS.pitch.2).2
      have h2 : edgeMesh M E * Real.sqrt M = Real.sqrt (edgeU M E) := by
        unfold edgeMesh
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
      have h3 : edgeMesh M E ≤ Real.sqrt (edgeU M E) :=
        Real.sqrt_le_sqrt (div_le_self u0 hM.le)
      have h4 : 0 ≤ edgeMesh M E := Real.sqrt_nonneg _
      have h5 := mul_le_mul_of_nonneg_left h1 h4
      change edgeMesh M E * P ≤ _
      nlinarith
    · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
      refine (col o ho k (by omega)).trans (add_le_add_left (Real.exp_le_exp.2 ?_) _)
      have e3 : (k - 3 : ℝ) / Real.exp ((2 + η / 8) * edgeP M E) =
          (k - 3 : ℝ) * Real.exp (-((2 + η / 8) * edgeP M E)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
      rw [e3]
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hP0))
    · refine le_trans ?_ m1
      gcongr
  · intro x y hxy
    have hxy' : ((P * m : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ torusDist (l := P * m * 1) x y := by
      have : ((tileSites χ s A τ p.toTile ν m n).N : ℝ) = ((P * m : ℕ) : ℝ) := by
        change ((P * m * 1 : ℕ) : ℝ) = _
        rw [mul_one]
      rw [← this]; exact hxy
    obtain ⟨k, hk, hkD, -, hk2⟩ := HC M E hM hE hE4 k2 P m hS.pitch hS.tiles _ hxy'
    simp only [str x y]
    refine (prb x y k hk hkD).trans ?_
    have : ((tileSites χ s A τ p.toTile ν m n).N : ℝ) = ((P * m : ℕ) : ℝ) := by
      change ((P * m * 1 : ℕ) : ℝ) = _
      rw [mul_one]
    rw [this]
    linarith
  · intro o ho k hk
    refine ((screen_farPower (χ := χ) (A := A) (τ := τ) (n := n) ht hS.prob hS.range k).1 o ho
      (by omega)).trans ?_
    have h1 := col o ho k (by omega)
    have h2 := rate k (η / 16) (by omega) (by linarith)
    linarith
  · intro x y k hk hxy
    simp only [str x y]
    refine (prb x y k hk hxy).trans ?_
    linarith

/-- (44.3) [eq:A4] from (51.1) [eq:P76], for the experiment on the torus of contacts with one site
per unit. -/
theorem screen_fourth : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ K₀ : ℝ, ∀ M E a₀ Bch CΘ C₀ : ℝ, 1 < M →
    7 / 2 ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E → ∀ (P m n : ℕ) [NeZero P] [NeZero m], IsPitch M P →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    ∀ (t : Tile P 1) (ν : Measure ℝ), t.IsTileLaw s → IsProbabilityMeasure ν →
    (∀ᵐ y ∂ν, |y| ≤ s.R) → ∀ (χ : ℝ → ℝ) (A τ L₀ δ : ℝ),
    ScreenBounds (tileSites χ s A τ t ν m n) (Set.range (centreSite P 1 m)) P (edgeMesh M E)
      (edgeP M E) η L₀ δ →
    let e := tileRemoval χ s A τ t ν m n
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤
      Real.exp (2 * edgeScale M E) := by
  intro η hη hη'
  obtain ⟨K₀, H⟩ := layer_moment η hη hη'
  refine ⟨K₀, ?_⟩
  intro M E a₀ Bch CΘ C₀ hM hE hE4 hK P m n _ _ hP s t ν ht hν hR χ A τ L₀ δ hB e
  obtain ⟨-, h2⟩ := H M E hM hE hE4 hK P hP
  have hu : 0 < edgeU M E := by
    unfold edgeU
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ E)]
    have h3 := Real.log_pos hM
    have h4 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
    have h5 := Real.pi_pos
    positivity
  have hh : 0 < edgeMesh M E := Real.sqrt_pos.2 (div_pos hu (by linarith))
  set h := edgeMesh M E with hhdef
  set X := Real.exp ((8 + η) * edgeP M E) with hX
  have hint : h ^ 4 * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ 64 * ((m : ℝ) ^ 2 * X) :=
    main_fourth_sum ht hν hR fun c => hB.moment _ ⟨c, rfl⟩
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_neZero P
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  have hN : (e.N : ℝ) = P * m := by
    have : e.N = P * m := by simp only [e, tileRemoval]
    rw [this, Nat.cast_mul]
  refine le_trans ?_ h2
  rw [hN]
  set I := ∫ w, fourthEnergy (e.initial w) ∂e.law
  have h3 : I ≤ (h ^ 4)⁻¹ * (64 * ((m : ℝ) ^ 2 * X)) := by
    rwa [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp

end AndersonEdge
