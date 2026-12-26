module

public import AndersonEdge.Restoration.Return

/-!
# The columns near the surviving tiles through a return

§§25.6, 42.3 [sub:restoration-3]: the remote bounds of a return on the path, in the form in which
(43.1) [eq:L43] and §38.3 [sub:growth-3] read them.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- **The change at the level `m` near the surviving tiles**, §25.6: within `e^{8t}/8` scaled units
of a tile that stays outstanding the columns of the resolvent, the field, and the second and fourth
norms of the outputs change by at most `e^{−e^t/20}`. The state is the one before the change. -/
structure AsmPath.NearAt {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The columns. -/
  column : OpNormLe (((Q.newSt K H m ω).G - (Q.endSt K H m ω).G) *
    projOn (nearTiles (tileReg Q.Fa (Q.left K H ω (m + 1))) (1 / 8) (Q.t H (m + 1))
      (-(2 * Real.log H.h)))) (Real.exp (-(Real.exp (Q.t H (m + 1)) / 10)))
  /-- The field. -/
  field : ∀ x ∈ nearTiles (tileReg Q.Fa (Q.left K H ω (m + 1))) (1 / 8) (Q.t H (m + 1))
    (-(2 * Real.log H.h)), ‖(Q.newSt K H m ω).ν x - (Q.endSt K H m ω).ν x‖ ≤
      Real.exp (-(Real.exp (Q.t H (m + 1)) / 6))
  /-- The outputs of a vector near the tiles. -/
  output : ∀ v : Site l → ℂ, (∀ x ∉ nearTiles (tileReg Q.Fa (Q.left K H ω (m + 1))) (1 / 8)
    (Q.t H (m + 1)) (-(2 * Real.log H.h)), v x = 0) →
      |l2sq ((Rmat (Q.newSt K H m ω) * (Q.newSt K H m ω).G) *ᵥ v) -
          l2sq ((Rmat (Q.endSt K H m ω) * (Q.endSt K H m ω).G) *ᵥ v)| ≤
        Real.exp (-(Real.exp (Q.t H (m + 1)) / 20)) * l2sq v ∧
      (∑ x, ‖((Rmat (Q.newSt K H m ω) * (Q.newSt K H m ω).G) *ᵥ v) x /
            (((Q.newSt K H m ω).mass x ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
          ((Rmat (Q.endSt K H m ω) * (Q.endSt K H m ω).G) *ᵥ v) x /
            (((Q.endSt K H m ω).mass x ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤
        Real.exp (-(Real.exp (Q.t H (m + 1)) / 20)) ^ 4 * l2sq v ^ 2

/-- The size parameter of the state before the change at a level is `u`. -/
private theorem near_size {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) : (Q.endSt K H m ω).m = H.u := by
  simp only [AsmPath.endSt, nodeSt, stateData', one_div_one_div]

/-- The neighbourhood of the surviving tiles grows with its radius. -/
private theorem near_tiles_mono {l : ℕ} [NeZero l] (Un : Finset (Site l)) {v v' : ℝ} (h : v ≤ v')
    (t X : ℝ) : nearTiles Un v t X ⊆ nearTiles Un v' t X := by
  classical
  intro x hx
  unfold nearTiles at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  obtain ⟨h1, u, hu, h2⟩ := hx
  exact ⟨h1, u, hu, h2.trans (by gcongr)⟩

/-- Finitely many bounds of the relative charge and constants `M` have a common choice. -/
private theorem near_common_bounds (N : ℕ) (s M : ℕ → ℝ) (hs : ∀ m, 0 < s m) :
    ∃ s₀ M₀ : ℝ, 0 < s₀ ∧ 1 ≤ M₀ ∧ ∀ m ≤ N, s₀ ≤ s m ∧ M m ≤ M₀ := by
  have hne : (Finset.range (N + 1)).Nonempty := Finset.nonempty_range_add_one
  obtain ⟨M₁, hM⟩ := ((Finset.range (N + 1)).image M).exists_le
  refine ⟨(Finset.range (N + 1)).inf' hne s, max M₁ 1, (Finset.lt_inf'_iff hne).2 fun m _ => hs m,
    le_max_right _ _, fun m hm => ?_⟩
  have hm' : m ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hm)
  exact ⟨Finset.inf'_le s hm', (hM _ (Finset.mem_image_of_mem M hm')).trans (le_max_left _ _)⟩

/-- The remote bounds from the hypotheses of the return, §25.6: the bound of the relative charge and
the constant `M` read the constants of the return only. -/
theorem near_of_ret {r : RetConst} (hr : r.Ok) : ∃ s₀ M : ℝ, 0 < s₀ ∧ ∀ (K : StageConst)
    (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀ κ a ε N0 AF D b₀ : ℝ) (𝒞 : SiteFam)
    (m : ℕ), Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → 1 ≤ m → m ≤ lastLevel →
    ∀ ω : GridSpace (Site l) n Ωs, Q.RetAt K H r b₀ s₀ M m ω → Q.NearAt K H m ω := by
  obtain ⟨Cj, -, h⟩ := next_record hr.1.mass 1 one_pos
  obtain ⟨Ck, CJ, C, C₀, s, M₀, -, -, hC₀, hs, h⟩ := h r rfl rfl hr
  obtain ⟨C₁, -, h₁⟩ := remote_field hr.1
  obtain ⟨s₁, M₁, hs₁, h₁⟩ := h₁ r.An hr.2
  obtain ⟨C₂, -, h₂⟩ := remote_column hr.1
  obtain ⟨s₂, M₂, hs₂, h₂⟩ := h₂ r.An hr.2
  obtain ⟨C₃, -, h₃⟩ := remote_outputs hr.1
  obtain ⟨s₃, M₃, hs₃, h₃⟩ := h₃ r.An hr.2
  -- one bound of the relative charge and one constant for the four statements
  obtain ⟨s₀, hs₀, e0, e1, e2, e3⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ s ∧ s₀ ≤ s₁ ∧ s₀ ≤ s₂ ∧ s₀ ≤ s₃ :=
    ⟨min (min s s₁) (min s₂ s₃), lt_min (lt_min hs hs₁) (lt_min hs₂ hs₃),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨M, g0, g1, g2, g3, k0, k1, k2, k3⟩ : ∃ M : ℝ, M₀ ≤ M ∧ M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧
      C₀ ≤ M ∧ C₁ ≤ M ∧ C₂ ≤ M ∧ C₃ ≤ M := by
    obtain ⟨M, hM⟩ := ({M₀, M₁, M₂, M₃, C₀, C₁, C₂, C₃} : Finset ℝ).exists_le
    exact ⟨M, hM _ (by simp), hM _ (by simp), hM _ (by simp), hM _ (by simp), hM _ (by simp),
      hM _ (by simp), hM _ (by simp), hM _ (by simp)⟩
  refine ⟨s₀, M, hs₀, ?_⟩
  intro K H l kt n _ _ Ωs _ Q A₀ κ a ε N0 AF D b₀ 𝒞 m hQ hm1 hm2 ω hret
  obtain ⟨hexp, hMu, hlog, Δc, Sc, κc, hκc, hsm, hyp⟩ := hret
  have hdm : (Q.endSt K H m ω).m = H.u := near_size Q K H m ω
  have hu1 : 1 ≤ H.u := hC₀.trans (k0.trans hMu)
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * H.u) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hu1)
  have hsize : ∀ c, c ≤ M → c ≤ (Q.endSt K H m ω).m := fun c hc => by
    rw [hdm]; exact hc.trans hMu
  have hl : ∀ c, c ≤ M → c * Real.log (Real.exp 1 * (Q.endSt K H m ω).m) ≤
      retT K.θ H.u m / 100 * Q.t H (m + 1) := fun c hc => by
    rw [hdm]; exact (mul_le_mul_of_nonneg_right hc hlog0).trans hlog
  have hs' : ∀ s', s₀ ≤ s' → κc / (Q.endSt K H m ω).m ≤ s' := fun s' h' => by
    rw [hdm]; exact hsm.trans h'
  have hyp' : ReturnHyp (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω) (Q.G (m + 1))
      (tilePt (Q.R 1 ω) (Q.gone K H m ω)) Δc Sc (1 / 4) 4 r.clo r.chi r.k r.S
      r.q r.Hn r.An (retB b₀ H.u m) (retT K.θ H.u m) (retT K.θ H.u m / 100)
      (Q.t H (m + 1)) (-(2 * Real.log H.h)) ((Q.endSt K H m ω).m ^ r.Cpol) κc := by
    rw [hdm]; exact hyp
  -- the root of the restored operator and the state after the change
  obtain ⟨ν', hν⟩ := h _ _ _ hexp l _ _ _ _ _ Δc Sc _ _ κc (hsize _ g0) (hl _ k0) hyp' hκc
    (hs' _ e0)
  obtain ⟨q, hq, hroot⟩ := hν.root
  obtain ⟨-, hnew⟩ := Q.newSt_restored K H hQ hu1 hm1 hm2 hq hroot
  have hsep := Q.gone_separated K H hQ hm1 hm2 ω
  refine ⟨?_, fun x hx => ?_, fun v hv => ?_⟩
  · rw [hnew]
    exact h₂ _ _ _ hexp l _ _ _ _ _ Δc Sc _ _ κc (hsize _ g2) (hl _ k2) hyp' hκc (hs' _ e2) _
      hsep ν' hroot.1
  · have h4 := h₁ _ _ _ hexp l _ _ _ _ _ Δc Sc _ _ κc (hsize _ g1) (hl _ k1) hyp' hκc (hs' _ e1) _
      hsep ν' hroot.1 x (near_tiles_mono _ (by norm_num) _ _ hx)
    rw [hnew]
    simpa only [restored] using h4
  · rw [hnew]
    exact h₃ _ _ _ hexp l _ _ _ _ _ Δc Sc _ _ κc (hsize _ g3) (hl _ k3) hyp' hκc (hs' _ e3) _
      hsep ν' hroot.1 v hv

/-- **The columns through every return on the path**, the input of (43.1) [eq:L43] at a change: at
every level `m ≥ 1`, inside the event of the selected sites, the bounds of `NearAt` fail with
probability at most `3e^{−(A₀+8)T}`. -/
theorem columns_on_path : ∀ A₀ J : ℝ, LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H b _ _ _ _ _ _ _ _ Q =>
      ∀ St, Q.Centers K H A₀ κ 𝒞 St → ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ m, 1 ≤ m → m ≤ lastLevel →
        gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧
          (numOrd < m → Q.LateRec K H m ω) ∧ ¬ Q.NearAt K H m ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
            Q.Forest K H 𝒩 a b (forestRate A₀)) ≤
          3 * ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))) := by
  intro A₀ J
  refine (path_data A₀ J).imp fun hA a κ 𝒞 w D up R CG y ha hκ h => ?_
  obtain ⟨CV, p, e, r, R₀, K₀, Ck, hdat, -, -⟩ := h
  obtain ⟨b₀, -, hret⟩ := ret_on_path hdat
  -- the constants of the remote bounds at each level
  have h1 : ∀ m, ∃ s M : ℝ, 0 < s ∧ (1 ≤ m → m ≤ lastLevel → ∀ (K : StageConst) (H : HostPar)
      (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀ κ a ε N0 AF D b₀ : ℝ)
      (𝒞 : SiteFam) (i : ℕ), Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → 1 ≤ i → i ≤ lastLevel →
      ∀ ω : GridSpace (Site l) n Ωs, Q.RetAt K H (r m) b₀ s M i ω → Q.NearAt K H i ω) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ lastLevel
    · obtain ⟨s, M, g4, g5⟩ := near_of_ret (hdat.fit m hm.1 hm.2).ok
      exact ⟨s, M, g4, fun _ _ => g5⟩
    · exact ⟨1, 1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  choose s M hs hsM using h1
  obtain ⟨s₀, M₀, h2, h3, h4⟩ := near_common_bounds lastLevel s M hs
  refine (hret (fun _ => s₀) (fun _ => M₀) fun _ => h2).imp fun x _ b _ => ⟨0, ?_⟩
  intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ _ hQ hall St hSt 𝒩 h𝒩 m i1 i2
  -- a failure of `NearAt` is a failure of `RetAt`
  refine (measure_mono ?_).trans (hall.2 m i1 i2 St hSt 𝒩 h𝒩)
  rintro ω ⟨⟨⟨⟨a1, a2, a3, a4⟩, a5⟩, a6⟩, a7⟩
  refine ⟨⟨⟨⟨a1, a2, a3, fun c => a4 ?_⟩, a5⟩, a6⟩, a7⟩
  exact hsM m i1 i2 _ H l kt n Ωs Q A₀ κ a ε N0 AF D b₀ 𝒞 m hQ i1 i2 ω
    (AsmPath.RetAt.mono Q _ H (h4 m i2).1 (h4 m i2).2 h3 c)

end AndersonEdge
