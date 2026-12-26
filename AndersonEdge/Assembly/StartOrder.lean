module

public import AndersonEdge.Assembly.StartJoin

/-!
# The order of the constants at `s_w` for the construction of the path

§33 [sec:hybrid] with the width of the supertiles before the power of the path.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Assign Anderson2D.Return Anderson2D.Trans AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The start at `s_w` with the powers of the tiles before the power `κ` of the path, §33
[sec:hybrid] and §36.1 [inw:30.1]: the scaled width `u^{C_d}` of the supertiles, the constant of the
kernel and the low data are chosen first, then `κ` with the constants `w`, then the high order, the
empirical error, the lists and `c_*`. -/
theorem start_order (hE : EdgeListsStmt) (A₀ acap N₀ : ℝ) (hA : 0 < A₀) (ha : 0 < acap)
    (hN : 0 < N₀) (low : Finset ℕ) (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ (C₀ B d₀ Cd b' B' CP : ℝ) (c : LegLow) (Ckw : ℕ → ℝ), 0 < C₀ ∧ 1 ≤ B ∧ 0 < d₀ ∧ c.Ok ∧
      c.qin ≤ 1 / 16 ∧ c.low = low ∧ (1 ≤ c.Clab ∧ 1 ≤ c.aH ∧ c.κm = 1 / 6 ∧ c.κp = 46) ∧
      ∀ κ : ℝ, ∃ w : WarmConst, w.Ok κ ∧ ∀ k : ℕ, ∃ q₁ : ℝ, 0 < q₁ ∧ ∀ e₀ : ℝ, 0 < e₀ → e₀ ≤ q₁ →
        ∀ cs Cs CL Cl : ℝ, 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
        ∃ cw Cw : ℝ, 0 < cw ∧ 0 < Cw ∧ ∀ cst : ℝ, 0 < cst → cst ≤ 1 →
        cst < acap / (128 * (A₀ + 20)) → ∃ (C : ℝ) (Mo : ℕ) (Ck : ℕ → ℝ) (u₀ : ℝ),
        ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u → T = cst * u →
        PhysScale 1 d₀ u T M d h l →
        ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
          ListFam h u B cs Cs CL Cl kk S →
        ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)] (P : ∀ i, Measure (Ωs i))
          [∀ i, IsProbabilityMeasure (P i)] (k₀ : ℕ) (X : GridSpace (Site l) n Ωs → Site l → ℝ)
          (S₁ : GridSpace (Site l) n Ωs → ℕ → ℝ),
        SeededPast (gridPast k₀) (gridMeasure P) (warmVar u h) X S₁ →
          ∃ (l' : ℕ) (_ : NeZero l') (W : SelObj (GridSpace (Site l) n Ωs) l l'),
            (W.u = u ∧ W.d = d ∧ W.h = h) ∧ (W.A.Nonempty → 1 / 8 ≤ W.m.im) ∧
            HybGeom (u ^ Cd) T W ∧ SelOut (gridPast k₀) (gridMeasure P) (gluePar 1 (4 * acap)) b' B'
              e₀ CP acap (A₀ + 1) T C Mo Ck X W ∧
            ∀ (mk : GridSpace (Site l) n Ωs → Finset (Tl W.k)) (L : Leg l n Ωs),
              L.AtMask X W mk C₀ e₀ → L.Low c ∧ L.High k (Ckw k) ∧
                (L.m₀ = W.m + (liftShift W.h W.h' : ℂ) →
                  ∀ ω ∈ L.A, WarmState w u h L.m₀ (L.dat ω 0)) ∧
                ∀ ω ∈ L.A, KernelStart (L.dat ω 0) (C₀ / 60) (60 * Real.log u)
                    (-(2 * Real.log h)) ∧ ∀ i, ListOut (L.dat ω 0) (S i) cw Cw := by
  obtain ⟨C₀, B, d₀, CP, CP', Cd, Cg, Ct, hC₀, hB, hd₀, -, -, -, hCt, Ck₀, b', B', hb', -, h⟩ :=
    hybrid_out hE A₀ acap N₀ hA ha hN low hlow
  have hη : 0 < min (1 / 32) (b' / 2) := lt_min (by norm_num) (half_pos hb')
  obtain ⟨hok, h⟩ := h (1 / 32) (1 / 32) 1 (min (1 / 32) (b' / 2)) (by norm_num) (by norm_num)
    le_rfl one_pos hη (lt_min ((min_le_left _ _).trans_lt (by norm_num))
      ((min_le_right _ _).trans_lt (half_lt_self hb')))
  choose Mo Ck hCk hCl h using h
  refine ⟨C₀, B, d₀, Cd, b', B', CP, _, fun k => Ck {k} k + 1, hC₀, hB, hd₀, hok, ?_, rfl,
    ⟨le_rfl, le_rfl, ?_, ?_⟩, fun κ => ⟨⟨Real.log 32, Ct, 1 / 16, κ⟩,
      ⟨Real.log_nonneg (by norm_num), hCt, by norm_num, le_rfl, le_rfl⟩, fun k =>
    ⟨1 / 32, by norm_num, fun e₀ he he' cs Cs CL Cl hcs hCs hCL hCl => ?_⟩⟩⟩
  · have h1 : min (1 / 32) (b' / 2) ≤ 1 / 32 := min_le_left _ _
    have h2 : ((selLow (1 / 32) (1 / 32) b' B' 1 low fun j => max 1 (Ck₀ j)).lifted
        (min (1 / 32) (b' / 2))).qin = min (1 / 32) (1 / 2) + min (1 / 32) (b' / 2) := rfl
    have h3 : min (1 / 32 : ℝ) (1 / 2) ≤ 1 / 32 := min_le_left _ _
    rw [h2]; linarith
  · norm_num [LegLow.lifted, selLow, glueLow]
  · norm_num [LegLow.lifted, selLow, glueLow]
  · obtain ⟨cw, Cw, C, hcw, hCw, -, h⟩ := h {k} e₀ cs Cs CL Cl (1 / 16) κ he he' hcs hCs hCL hCl
      (by norm_num)
    refine ⟨cw, Cw, hcw, hCw, fun cst hc hc1 hc2 => ?_⟩
    obtain ⟨u₀, h⟩ := h cst hc hc1 hc2
    refine ⟨C, Mo {k}, Ck {k}, max u₀ 1, ?_⟩
    intro u T M d h' l _ hu hT hP ι _ kk S hS n Ωs _ P _ k₀ X S₁ hX
    obtain ⟨l', hl', W, ⟨e1, e2, e3, -⟩, h1, h2, h3, h4⟩ := h u T M d h' l ((le_max_left _ _).trans
      hu) hT hP ι kk
      S hS n Ωs P k₀ X S₁ hX
    refine ⟨l', hl', W, ⟨e1, e2, e3⟩, fun ⟨ω, hω⟩ => (h3 ω hω ∅).1.point.center.1, h1, h2,
      fun mk L hL => ⟨(h4 mk L hL).1, (h4 mk L hL).2 k (by simp),
      fun hm ω hω => ?_, fun ω hω => ?_⟩⟩
    swap
    · have hA : ω ∈ W.A := by rw [← hL.event.1]; exact hω
      obtain ⟨hat, hlist⟩ := h3 ω hA (mk ω)
      rw [dat_of_mask hL hA]
      refine ⟨?_, hlist⟩
      have hh' : (W.pt X ω (mk ω)).h = h' := e3
      have hu' : (W.pt X ω (mk ω)).u = u := e1
      have hh0 : 0 < h' := by rw [← hh']; exact hat.point.scale.mesh.1
      have h5 := hat.decay
      rw [hu', hh'] at h5
      exact kernel_of_decay hC₀.le ((le_max_right _ _).trans hu) hh0 h5 hat.point.range
    have hA : ω ∈ W.A := by rw [← hL.event.1]; exact hω
    have hat := (h3 ω hA (mk ω)).1
    have hdat := dat_of_mask hL hA
    have hu' : (W.pt X ω (mk ω)).u = u := e1
    have hh' : (W.pt X ω (mk ω)).h = h' := e3
    have em : (W.pt X ω (mk ω)).m = W.m := by simp only [SelObj.pt, GluePar.point]
    have ec : (W.pt X ω (mk ω)).c = liftShift W.h W.h' := by
      simp only [LiftData.c, SelObj.pt, GluePar.point]
    have hre : L.m₀.re = (W.pt X ω (mk ω)).m.re + (W.pt X ω (mk ω)).c := by
      rw [hm, Complex.add_re, Complex.ofReal_re, em, ec]
    rw [hdat]
    refine ⟨fun x => ?_, ?_, fun N v x g hF => ?_⟩
    · obtain ⟨r1, r2⟩ := hat.point.range x
      exact abs_log_le r1 r2
    · rw [hre, ← hu']; exact hat.point.center.2.2
    · have h5 := hat.trace N v x g ⟨hF.inj, hF.nonneg, by rw [hu']; exact hF.total, by
        rw [hu', hh', ← hre]; exact hF.case⟩
      rwa [hu'] at h5

end AndersonEdge
