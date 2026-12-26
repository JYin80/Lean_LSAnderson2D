module

public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Restoration.LateCharge
public import AndersonEdge.Restoration.Ordinary

/-!
# The return at every level of the path

§42 [sec:restoration]: the hypotheses of the return hold at every level `m ≥ 1`, except with the
joint probability `3e^{−(A₀+8)T}`, and they give the start of the next leg.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The diffusion length reads the size and the width only, which the restoration keeps. -/
private theorem return_ellOf {l : ℕ} [NeZero l] (H Δ : Matrix (Site l) (Site l) ℂ) (E : ℝ)
    (d : RespData l) (ν' : Site l → ℂ) : ellOf (restored H Δ E d ν') = ellOf d := by
  have hm : (restored H Δ E d ν').m = d.m := by simp only [restored]
  have hβ : (restored H Δ E d ν').β = d.β := by simp only [restored]
  unfold ellOf RespData.h
  rw [hm, hβ]

/-- A bound below for finitely many levels. -/
private theorem return_finite_bound {P : ℕ → ℝ → Prop} (N : ℕ)
    (hP : ∀ m x y, 0 < x → x ≤ y → P m y → P m x)
    (h : ∀ m, ∃ θ, 0 < θ ∧ P m θ) : ∃ θ, 0 < θ ∧ ∀ m ≤ N, P m θ := by
  induction N with
  | zero => obtain ⟨θ, h1, h2⟩ := h 0; exact ⟨θ, h1, fun m hm => by rwa [Nat.le_zero.1 hm]⟩
  | succ N ih =>
    obtain ⟨θ, h1, h2⟩ := ih
    obtain ⟨θ', h3, h4⟩ := h (N + 1)
    refine ⟨min θ θ', lt_min h1 h3, fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (N + 1) with h5 | h5
    · exact hP _ _ _ (lt_min h1 h3) (min_le_left _ _) (h2 m (by omega))
    · rw [le_antisymm hm h5]; exact hP _ _ _ (lt_min h1 h3) (min_le_right _ _) h4

/-- Finitely many bounds of the relative charge and constants `M` have a common choice. -/
private theorem return_common_bounds (N : ℕ) (s M : ℕ → ℝ) (hs : ∀ m, 0 < s m) :
    ∃ s₀ M₀ : ℝ, 0 < s₀ ∧ 1 ≤ M₀ ∧ ∀ m ≤ N, s₀ ≤ s m ∧ M m ≤ M₀ := by
  induction N with
  | zero => exact ⟨s 0, max 1 (M 0), hs 0, le_max_left _ _, fun m hm => by
      rw [Nat.le_zero.1 hm]; exact ⟨le_rfl, le_max_right _ _⟩⟩
  | succ N ih =>
    obtain ⟨s₀, M₀, h1, h2, h3⟩ := ih
    refine ⟨min s₀ (s (N + 1)), max M₀ (M (N + 1)), lt_min h1 (hs _), h2.trans (le_max_left _ _),
      fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (N + 1) with h5 | h5
    · obtain ⟨h6, h7⟩ := h3 m (by omega)
      exact ⟨(min_le_left _ _).trans h6, h7.trans (le_max_left _ _)⟩
    · rw [le_antisymm hm h5]; exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- **The constants of all returns in the prefix of the gates**, §43.1 [sub:joint-1]: the powers of
the path and the guards come after `κ`, the kernel after them, and the lower bound of the rule after
`C_G`; for every rule above it there are constants of the return at each level, whose record is in
the constants of the rule. -/
theorem path_data (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    ∃ (CV p : ℝ) (e : ℕ) (r : ℕ → RetConst) (R₀ : LegRule) (K₀ : ℕ → ℕ → ℝ) (Ck : ℕ → ℝ),
      PathData A₀ J a κ 𝒞 w D up R CG CV p e y r ∧ R₀.Le R ∧ ∀ m, 1 ≤ m → m ≤ lastLevel →
        RecTail (r m) (y m).O (y m).c.ρ₀ (K₀ m) (Ck m) ∧
        (∀ j ∈ lowOrders (returnsLeft (m + 1)), K₀ m j ≤ R₀.low m (y m).c (y m).O j) ∧
        Ck m ≤ R₀.high m (y (m + 1)).k (y m).c (y m).O (y m).k (y m).S (y m).Ch := by
  obtain ⟨CV, hCV⟩ := guard_const
  have h1 : ∀ κ : ℝ, ∃ (p : ℝ) (e : ℕ) (g : ℝ), 0 < κ → PathPow κ p e ∧
      ∀ CG, g ≤ CG → KernelConst p CG := by
    intro κ
    by_cases hκ : 0 < κ
    · obtain ⟨p, e, hp⟩ := path_pow κ hκ
      obtain ⟨g, hg⟩ := kernel_const p hp.forms.1.le
      exact ⟨p, e, g, fun _ => ⟨hp, hg⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hκ⟩
  choose p e g hpow using h1
  intro hA hJ
  obtain ⟨D₀, up₀, h⟩ := level_prefix A₀ J CV p g (fun κ hκ => (hpow κ hκ).1.forms.1) e hA hJ
  refine ⟨D₀, up₀, fun D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO => ?_⟩
  obtain ⟨CG₀, h⟩ := h D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨R₁, h⟩ := h CG hCG
  refine ⟨R₁, fun R hR y hyc hyO hy => ?_⟩
  obtain ⟨k1, k2, k3, R₀, k4, k5⟩ := h R hR y hyc hyO hy
  obtain ⟨x, hx⟩ := hy 1 one_pos
  have hroom := order_room k1 hx
  have hex : ∀ m, ∃ (r : RetConst) (K₀ : ℕ → ℝ) (Ck : ℝ), 1 ≤ m → m ≤ lastLevel →
      RetFit CV CG (p κ) (e κ) m (y (m + 1)).k (y m).O (y m).k (y m).S.δ (y m).Ch r ∧
      RecTail r (y m).O (y m).c.ρ₀ K₀ Ck ∧
      (∀ j ∈ lowOrders (returnsLeft (m + 1)), K₀ j ≤ R₀.low m (y m).c (y m).O j) ∧
      Ck ≤ R₀.high m (y (m + 1)).k (y m).c (y m).O (y m).k (y m).S (y m).Ch := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ lastLevel
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hroom m hm.1 hm.2
      obtain ⟨-, r, K₀, Ck, h1, h2, h3, h4⟩ := (k5 m hm.1 hm.2).2 (y (m + 1)).k (y m).k (y m).S
        (y m).Ch (by omega) g2 g3 g4 g5.weight.1
      exact ⟨r, K₀, Ck, fun _ _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  choose r K₀ Ck hr using hex
  exact ⟨CV, p κ, e κ, r, R₀, K₀, Ck, ⟨⟨hA, hJ, ha, hκ⟩, ⟨h𝒞, hw⟩, ⟨k2, k1⟩, hyc ▸ hc, hy,
    (hpow κ hκ).1, hCV, (hpow κ hκ).2 CG k3, fun m h1 h2 => (hr m h1 h2).1⟩, k4,
    fun m h1 h2 => (hr m h1 h2).2⟩

/-- **The hypotheses of the return on the path at every level**, §42 [sec:restoration]: with one
`b₀`, and for every bound `s₀` of the relative charge and every constant `M`, both chosen after the
legs. The constant of the entries is at least `19`. -/
theorem ret_on_path {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ b₀ : ℝ, 0 < b₀ ∧
    ∀ s₀ M : (ℕ → LegPar) → ℝ, (∀ x, 0 < s₀ x) → AfterLegs A₀ J κ 𝒞 w a D up R CG y
      (@fun x K H b _ _ _ _ _ _ _ _ Q => 19 ≤ K.Cb ∧ ∀ m, 1 ≤ m → m ≤ lastLevel →
        Q.RetBound K H A₀ κ a b 𝒞 (r m) b₀ (s₀ x) (M x) m) := by
  obtain ⟨b₀, hb₀, hb₁, hlate⟩ := late_coeff h
  refine ⟨b₀, hb₀, fun s₀ M hs₀ => ?_⟩
  -- the rows, one deterministic statement on every path
  have hrow : AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H b _ l kt n _ _ Ωs _ Q =>
      19 ≤ K.Cb ∧ ∀ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (m : ℕ), 1 ≤ m → m ≤ lastLevel →
        ∀ ω ∈ Q.Reach K H m ∩ (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀),
        Q.LeftRec K H m ω → (numOrd < m → Q.LateRec K H m ω) → Q.EndGood K H κ (r m) b₀ m ω →
        (m ≤ numOrd → ∀ S ∈ Q.goneParts K H m ω,
          Q.CoeffAt K H (r m) b₀ (2 * ordDim H.u + 1) m S ω) →
        (numOrd < m → ∀ S ∈ Q.goneParts K H m ω, Q.CoeffAt K H (r m) b₀
          (lateCharge (forestRate A₀ / min a b) H.u (m - numOrd)) m S ω) →
        Q.RetAt K H (r m) b₀ (s₀ x) (M x) m ω) := by
    refine AfterLegs.of_rows ?_
    obtain ⟨θ₀, hθ₀, hexp⟩ := return_finite_bound (P := fun m θ₀ => θ₀ ≤ 1 ∧ ∀ θ : ℝ, 0 < θ →
      θ ≤ θ₀ → ∀ u : ℝ, 1 ≤ u → ∀ i, TestExp (r m).k (retB b₀ u i) (retT θ u i) (retT θ u i / 100))
      lastLevel (fun m x' y' _ h1 h2 => ⟨h1.trans h2.1, fun θ g1 g2 => h2.2 θ g1 (g2.trans h1)⟩)
      fun m => by
        obtain ⟨θ₀, h1, h2, h3⟩ := level_exp (r m).k b₀ ⟨hb₀, hb₁⟩
        exact ⟨θ₀, h1, h2, h3⟩
    refine ⟨θ₀, hθ₀, fun θ hθ hθ' => ⟨19, fun Cb hCb x hx b hb => ?_⟩⟩
    obtain ⟨Cl, hCl⟩ := ((Finset.range (lastLevel + 1)).image fun m => (x m).O.C).exists_le
    obtain ⟨Cd, hCd⟩ := ((Finset.range (lastLevel + 1)).image fun m => (x m).CD).exists_le
    obtain ⟨u₁, hu₁, h₁⟩ := start_row θ Cb (max 0 Cl) (max 0 Cd) (M x) hθ (by linarith)
      (le_max_left _ _) (le_max_left _ _)
    obtain ⟨u₂, hu₂, h₂⟩ := ret_assemble h
    obtain ⟨u₃, hu₃, h₃⟩ := ord_parts κ (s₀ x) (hs₀ x)
    obtain ⟨u₄, hu₄, h₄⟩ := late_parts (κ := κ) (𝒞 := 𝒞) A₀ h.size.2.2.1 hb h.size.1
    have hC : 0 < forestRate A₀ / min a b := by
      have := h.size.1
      refine div_pos (by unfold forestRate; linarith) (lt_min h.size.2.2.1 hb)
    obtain ⟨u₅, hu₅, h₅⟩ := late_charge_row _ (s₀ x) hC (hs₀ x)
    obtain ⟨u₆, hu₆, h₆⟩ := path_ranges J κ h.size.2.1
    refine ⟨max (M x) (max u₁ (max u₂ (max u₃ (max u₄ (max u₅ u₆))))), ?_⟩
    intro 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT1 hTu hcs hH hQ
    simp only [max_le_iff] at hu
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := hu
    have hu0 : 0 < H.u := by linarith
    refine ⟨hCb, fun 𝒩 m h1 h2 ω hω hL hlt hE ho hl => ?_⟩
    obtain ⟨k1, k2⟩ := h₁ H.u Q.τ (stageOf w x CG θ Cb 𝒲 cV CL C4) m g1 hQ.times.2.2.1 rfl rfl h1 h2
      ((hx.1.2.1 m (by omega)).out.entry.le) ((hCl _ (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (by omega)))).trans (le_max_right _ _))
      ((hx.1.2.1 m (by omega)).pos.1.le) ((hCd _ (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (by omega)))).trans (le_max_right _ _))
    have htτ : Q.t H (m + 1) = Q.τ m := hQ.times.2.2.2 m h1 h2
    have hexpm := (hexp m h2).2 θ hθ hθ' H.u (by linarith) m
    have hlog0 : 0 ≤ Real.log (Real.exp 1 * H.u) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (by linarith))
    have hhalf : retT θ H.u m / 200 * Q.τ m ≤ retT θ H.u m / 100 * Q.τ m := by
      have h6 : 0 ≤ Q.τ m := by
        have h7 := ((h₆ H _ l kt n Ωs Q cs 1 A₀ a ε N0 AF D 𝒞 g6 hT1 hTu hcs le_rfl hH hQ).2.2.2 m
          h1 h2).2.1
        rw [← htτ]; linarith
      have := hexpm.test.1
      nlinarith [mul_nonneg this.le h6]
    have hassm : ∀ κc : ℝ, 1 ≤ κc → κc / H.u ≤ s₀ x → (∀ S ∈ Q.goneParts _ H m ω,
        (S.card : ℝ) ≤ H.u ∧ ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) ∧ ω ∉ Q.Fail _ H m S ∧
          Q.CoeffAt _ H (r m) b₀ κc m S ω) → Q.RetAt _ H (r m) b₀ (s₀ x) (M x) m ω :=
      fun κc a1 a2 a3 => h₂ x hx θ Cb cV CL 𝒲 C4 H l kt n Ωs Q cs ε N0 AF g2 hT1 hTu hcs hH hQ m h1
        h2 b₀ (s₀ x) (M x) κc ω hexpm g0 (by rw [htτ]; exact k2.trans hhalf)
        (by rw [htτ]; linarith) a1 a2 hL.state hE a3
    obtain ⟨-, -, hparts⟩ := Q.gone_parts _ H hQ h1 h2 ω
    rcases Nat.lt_or_ge numOrd m with hm | hm
    · obtain ⟨a1, a2, a3⟩ := h₅ H.u g5 (m - numOrd) (by omega) (by
        have : lastLevel = numOrd + numLate := by unfold lastLevel; rfl
        omega)
      have hc1 : 1 ≤ lateCharge (forestRate A₀ / min a b) H.u (m - numOrd) := by
        unfold lateCharge
        have : (0 : ℝ) ≤ partMax (forestRate A₀ / min a b) H.u (m - numOrd) *
          keepDim H.u (m - numOrd) := by positivity
        linarith
      refine hassm _ hc1 ((div_le_iff₀ hu0).2 a1) fun S hS => ?_
      obtain ⟨-, b2, b3⟩ := h₄ H _ l kt n Ωs Q ε N0 AF D g4 hT1 hTu hQ 𝒩 m hm h2 ω hω S hS
      exact ⟨b2, b3, ((hparts S hS).2.2 hm).2 (hlt hm), hl hm S hS⟩
    · obtain ⟨a1, a2⟩ := h₃ H _ l kt n Ωs Q A₀ a ε N0 AF D 𝒞 g3 hQ
      refine hassm _ (by have : (0 : ℝ) ≤ ordDim H.u := by positivity
                         linarith) ((div_le_iff₀ hu0).2 a1) fun S hS => ?_
      obtain ⟨-, -, b2, b3⟩ := a2 m h1 hm ω S hS
      exact ⟨b2, b3, ((hparts S hS).2.1 hm).2, ho hm S hS⟩
  -- the three units
  refine (((end_good h b₀ ⟨hb₀, hb₁⟩).and (ord_coeff h b₀ ⟨hb₀, hb₁⟩)).and
    ((hlate b₀ hb₀ le_rfl).and hrow)).imp fun x _ b _ => ⟨0, ?_⟩
  intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ _ _ hall
  obtain ⟨⟨hE, hO⟩, hLt, hCb, hD⟩ := hall
  refine ⟨hCb, fun m h1 h2 St hSt 𝒩 h𝒩 => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hE hO hLt hD hSt ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T))) := ⟨_, rfl⟩
  have key : ∀ X : Set (GridSpace (Site l) n Ωs), gridMeasure Q.P X ≤ F →
      Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧ (numOrd < m → Q.LateRec K H m ω) ∧
        ¬ Q.RetAt K H (r m) b₀ (s₀ x) (M x) m ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
          Q.Forest K H 𝒩 a b (forestRate A₀) ⊆
        (Q.Reach K H m ∩ {ω | ¬ Q.EndGood K H κ (r m) b₀ m ω}) ∪ X →
      gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧
        (numOrd < m → Q.LateRec K H m ω) ∧ ¬ Q.RetAt K H (r m) b₀ (s₀ x) (M x) m ω} ∩ St ∩
          (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀)) ≤ 3 * F := by
    intro X hX hsub
    have h3 := hE m h1 h2
    rw [← hF] at h3
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h3 hX).trans
      (le_of_eq (by ring))))
  rw [← hF]
  rcases Nat.lt_or_ge numOrd m with hm | hm
  · refine key _ (by rw [hF]; exact hLt St hSt 𝒩 h𝒩 m hm h2) ?_
    rintro ω ⟨⟨⟨⟨a1, a2, a3, a4⟩, a5⟩, a6⟩, a7⟩
    by_cases c1 : Q.EndGood K H κ (r m) b₀ m ω
    · refine Or.inr ⟨⟨⟨⟨a1, a2, a3 hm, c1, fun c2 => a4 ?_⟩, a5⟩, a6⟩, a7⟩
      exact hD 𝒩 m h1 h2 ω ⟨⟨a1, a6⟩, a7⟩ a2 a3 c1 (fun c => absurd c (by omega)) fun _ => c2
    · exact Or.inl ⟨a1, c1⟩
  · refine key _ (by rw [hF]; exact hO m h1 hm) ?_
    rintro ω ⟨⟨⟨⟨a1, a2, a3, a4⟩, a5⟩, a6⟩, a7⟩
    by_cases c1 : Q.EndGood K H κ (r m) b₀ m ω
    · refine Or.inr ⟨a1, a2, c1, fun c2 => a4 ?_⟩
      exact hD 𝒩 m h1 h2 ω ⟨⟨a1, a6⟩, a7⟩ a2 a3 c1 (fun _ => c2) fun c => absurd c (by omega)
    · exact Or.inl ⟨a1, c1⟩

/-- **The next leg starts after the return**, §42.3 [sub:restoration-3]: on every path the left
limit and the hypotheses of the return give the record `StartRec` of the stage `m + 1` in the
constants of the rule, for a bound of the relative charge and a constant `M` that read the legs
only. -/
theorem start_of_ret {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) {R₀ : LegRule}
    (hR : R₀.Le R) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) {K₀ : ℕ → ℝ} {Ck : ℝ}
    (hT : RecTail (r m) (y m).O (y m).c.ρ₀ K₀ Ck)
    (hK : ∀ j ∈ lowOrders (returnsLeft (m + 1)), K₀ j ≤ R₀.low m (y m).c (y m).O j)
    (hC : Ck ≤ R₀.high m (y (m + 1)).k (y m).c (y m).O (y m).k (y m).S (y m).Ch)
    {x : ℕ → LegPar} (hx : LegsFit up R J D y 1 x) : ∃ s₀ M : ℝ, 0 < s₀ ∧
    ∀ (θ Cb cV CL b₀ : ℝ) (𝒲 : ListRule) (C4 : ℕ → ℝ) (H : HostPar) (l kt n : ℕ) [NeZero l]
      [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (cs ε N0 AF : ℝ), 19 ≤ Cb → 1 ≤ H.T → H.T ≤ H.u → 0 < cs →
      HostParams cs J 1 H.u H.T H.M H.d l →
      let K := stageOf w x CG θ Cb 𝒲 cV CL C4
      Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ ω : GridSpace (Site l) n Ωs, Q.LeftRec K H m ω →
        Q.RetAt K H (r m) b₀ s₀ M m ω → Q.StartRec K H (m + 1) ω := by
  obtain ⟨hxs, hxy, hxt⟩ := hx
  have hfit := h.fit m h1 h2
  have hstep := hxs.2.2 m (by omega)
  have hleg := hxs.2.1 m (by omega)
  have hη : 0 < min (x m).eM (legLoss (y m).O) := by
    refine lt_min hleg.pos.2.2.2 (lt_min (by norm_num) (half_pos ?_))
    have := hleg.out.form.1
    rwa [hxy m] at this
  obtain ⟨s₀, M₁, hs₀, hT⟩ := hT _ hη
  obtain ⟨u₀, hu₀, hrange⟩ := path_ranges J κ h.size.2.1
  have hp : 0 < p := h.pow.forms.1
  refine ⟨s₀, max (max M₁ 1) (max u₀ 2), hs₀, ?_⟩
  intro θ Cb cV CL b₀ 𝒲 C4 H l kt n _ _ Ωs _ Q cs ε N0 AF hCb hT1 hTu hcs hH K hQ ω hL hret
  obtain ⟨hexp, hMu, hlog, Δc, Sc, κc, hκc, hsm, hyp⟩ := hret
  simp only [max_le_iff] at hMu
  obtain ⟨⟨hM1, hu1⟩, hu2, hu3⟩ := hMu
  obtain ⟨hrs, -, -, ht⟩ :=
    hrange H K l kt n Ωs Q cs 1 A₀ a ε N0 AF D 𝒞 hu2 hT1 hTu hcs le_rfl hH hQ
  obtain ⟨ht60, ht1, -⟩ := ht m h1 h2
  have hu0 : 0 < H.u := by linarith
  have hγ : 0 < 1 / H.u := one_div_pos.2 hu0
  have hdm : (Q.endSt K H m ω).m = H.u := one_div_one_div H.u
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * H.u) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hu1)
  have hcl : K.cl m = nextLow (y m).c (y m).O (1 / 32) := by
    change nextLow (x m).c (x m).O (1 / 32) = _
    rw [← hxy m]
  have hst : StartState (K.cl m) (K.k m) (K.Chl m) (K.bl H.u Q.τ m (Q.t H (m + 1))) (K.el m) Q.m₀
      (Q.G (m + 1)) (Q.op K H m ω) (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd (m + 1)))
      (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1 := hL.state
  rw [hcl] at hst
  have hyp' : ReturnHyp (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω) (Q.G (m + 1))
      (tilePt (Q.R 1 ω) (Q.gone K H m ω)) Δc Sc (1 / 4) 4 (r m).clo (r m).chi (r m).k (r m).S
      (r m).q (r m).Hn (r m).An (retB b₀ H.u m) (retT K.θ H.u m) (retT K.θ H.u m / 100)
      (Q.t H (m + 1)) (-(2 * Real.log H.h)) ((Q.endSt K H m ω).m ^ (r m).Cpol) κc := by
    rw [hdm]; exact hyp
  have hsm' : κc / (Q.endSt K H m ω).m ≤ s₀ := by rw [hdm]; exact hsm
  obtain ⟨ν', ⟨q, hq, hroot⟩, hfield, hgap, hcap, hemp, hform, hmom, hhigh⟩ := hT _ _ _ hexp l _ _ _
    (Q.endSt K H m ω) (Q.G (m + 1)) Δc Sc _ _ κc (K.el m) Q.m₀ (by rw [hdm]; exact hM1)
    (by rw [hdm]; exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      hlog0).trans hlog) hyp' hκc hsm' hst.emp hst.form
  obtain ⟨hdom, hnew⟩ := Q.newSt_restored K H hQ hu1 h1 h2 hq hroot
  -- the constants of the next leg
  have hm0 : m ≠ 0 := by omega
  have hc' : K.c (m + 1) = R.back m (y m).c (y m).O := by
    change (x (m + 1)).c = _
    rw [hstep.low, LegRule.next, ite_eq_right hm0, ← hxy m]
  have hC' : K.Ck (m + 1) = R.high m (y (m + 1)).k (y m).c (y m).O (y m).k (y m).S (y m).Ch := by
    change (x (m + 1)).Ck = _
    rw [hstep.high, LegRule.nextHigh, ite_eq_right hm0, hxy m, ← hxy (m + 1)]
  have hk' : K.k (m + 1) = (r m).k := by
    rw [hfit.order, ← hxy (m + 1)]; rfl
  have hmass : ∀ a, 0 ≤ (Q.newSt K H m ω).mass a := fun a =>
    Trans.ordLegs_mass_nonneg _ _ hγ _ a
  have hell : ellOf (Q.newSt K H m ω) = ellOf (Q.endSt K H m ω) := by
    rw [hnew, return_ellOf]
  have hθ : 0 < θ * levelSlope H.u m ∧ θ * levelSlope H.u m ≤ 1 := by
    have h3 := hexp.test
    refine ⟨h3.1, h3.2.trans ((min_le_left _ _).trans ?_)⟩
    have := hexp.reg
    linarith
  have htτ : Q.t H (m + 1) = Q.τ m := hQ.times.2.2.2 m h1 h2
  have hb : K.b H.u Q.τ (m + 1) = Cb * (1 + θ * levelSlope H.u m * Q.t H (m + 1)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [htτ]; rfl
  have hpt : (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).2 = gridTime Q.g (Q.nd (m + 1)) := rfl
  rw [hfit.gap] at hgap
  rw [← hnew] at hgap hcap hemp hform hmom hhigh
  refine ⟨?_, ?_⟩
  · rw [hc', hC', hk']
    refine ⟨hdom, ?_, fun a z => (hcap a z).trans ?_, hst.center, ?_, ?_, ?_, fun j hj => ?_, ?_⟩
    · exact opNormLe_mono hgap (by have := hη.le; linarith)
        (add_le_add le_rfl (min_le_right _ _))
    · rw [hb]
      change 18 * (θ * levelSlope H.u m) * _ + 1 ≤ _
      have : 0 ≤ θ * levelSlope H.u m * Q.t H (m + 1) := mul_nonneg hθ.1.le (by linarith)
      nlinarith
    · intro x₀ y₀ R' hR'
      refine (hemp x₀ y₀ R' hR').trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      change (x m).e + (x m).eM + _ ≤ (x (m + 1)).e
      have := hstep.emp
      have := min_le_left (x m).eM (legLoss (y m).O)
      linarith
    · have := hst.part_cmp
      change (Q.G (m + 1)).Comparable _ _ (ellOf (Q.newSt K H m ω))
      rw [hell]; exact this
    · intro f
      have hf := afterJump_form_nonneg (Q.G (m + 1)) _ f hmass
      have hle := min_le_right (x m).eM (legLoss (y m).O)
      refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hf) (hform f).1,
        (hform f).2.trans (mul_le_mul_of_nonneg_right ?_ hf)⟩
      · change (y m).O.bf - legLoss (y m).O ≤ _; linarith
      · change _ ≤ (y m).O.Bf + legLoss (y m).O; linarith
    · obtain ⟨i, hi, rfl⟩ := (lowOrders_step _).1 j hj
      refine (hmom i ?_).trans ((hK _ hj).trans (hR.1 _ _ _ _))
      have hord := order_room h.legs.2 ⟨hxs, hxy, hxt⟩ m h1 h2
      rw [hfit.order]; omega
    · exact high_const hmass (hC.trans (hR.2 _ _ _ _ _ _ _)) hhigh
  · -- (34.4) [eq:L17] at the restored state
    have htm : gridTime Q.g (Q.nd (m + 1)) = Q.t H (m + 1) - 2 * Real.log H.h := by
      change _ = gridTime Q.g (Q.nd (m + 1)) + 2 * Real.log H.h - 2 * Real.log H.h
      ring
    have hop : respHam' (Q.op K H (m + 1) ω) (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1 =
        Anderson2D.hopping l + (Q.endOp K H m ω - Anderson2D.hopping l) +
          tilePt (Q.R 1 ω) (Q.gone K H m ω) := by
      rw [(Q.gone_parts K H hQ h1 h2 ω).1]
      unfold AsmPath.endOp respHam'
      abel
    have g1 := hyp.native
    have g2 := hyp.change_all
    rw [hfit.pol] at g1 g2
    have hdom' : ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, Q.t H (m + 1) - 2 * Real.log H.h) ∈
        rootDomain' (Q.op K H (m + 1) ω) (4 - H.d) (1 / H.u) := by
      rw [← htm]; exact hdom
    have hker := h.kernel.2 l H.u H.h (4 - H.d) (Q.t H (m + 1)) (Q.op K H (m + 1) ω) _ _
      (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1 hu3 hrs ht60 hop g1 g2 hdom'
    rw [← htm] at hker
    refine hker fun a => ?_
    change ‖(Q.newSt K H m ω).ν a‖ + 1 / (Q.newSt K H m ω).y a ≤ _
    rw [hnew]
    refine (hfield a).trans (Real.exp_le_exp.2 ?_)
    change 7 * (θ * levelSlope H.u m) * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hθ.2 (by linarith : 0 ≤ Q.t H (m + 1))]

/-- **The gate of §42** [sec:restoration]: the restoration at every level, with the three units of
`RestoreClaim`. One of them pays for the event of the selected sites. -/
theorem restore_gate : GateStmt RestoreClaim := by
  intro A₀ J hA hJ
  obtain ⟨D₀, up₀, h⟩ := path_data A₀ J hA hJ
  refine ⟨D₀, up₀, fun D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO => ?_⟩
  obtain ⟨CG₀, h⟩ := h D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨R₁, h⟩ := h CG hCG
  refine ⟨R₁, fun R hR y hyc hyO hy => ?_⟩
  obtain ⟨CV, p, e, r, R₀, K₀, Ck, hdat, hR₀, htail⟩ := h R hR y hyc hyO hy
  obtain ⟨b₀, hb₀, hret⟩ := ret_on_path hdat
  have hsel : ∀ x : ℕ → LegPar, ∃ s₀ M : ℝ, 0 < s₀ ∧ 1 ≤ M ∧ (LegsFit up R J D y 1 x →
      ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ (θ Cb cV CL b₀ : ℝ) (𝒲 : ListRule) (C4 : ℕ → ℝ) (H : HostPar)
        (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (cs ε N0 AF : ℝ), 19 ≤ Cb →
        1 ≤ H.T → H.T ≤ H.u → 0 < cs → HostParams cs J 1 H.u H.T H.M H.d l →
        Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
        ∀ ω : GridSpace (Site l) n Ωs, Q.LeftRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H m ω →
          Q.RetAt (stageOf w x CG θ Cb 𝒲 cV CL C4) H (r m) b₀ s₀ M m ω →
            Q.StartRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H (m + 1) ω) := by
    intro x
    by_cases hx : LegsFit up R J D y 1 x
    swap
    · exact ⟨1, 1, one_pos, le_rfl, fun h => absurd h hx⟩
    have h1 : ∀ m, ∃ s M : ℝ, 0 < s ∧ (1 ≤ m → m ≤ lastLevel → ∀ (θ Cb cV CL b₀ : ℝ)
        (𝒲 : ListRule) (C4 : ℕ → ℝ) (H : HostPar)
        (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (cs ε N0 AF : ℝ), 19 ≤ Cb →
        1 ≤ H.T → H.T ≤ H.u → 0 < cs → HostParams cs J 1 H.u H.T H.M H.d l →
        Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
        ∀ ω : GridSpace (Site l) n Ωs, Q.LeftRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H m ω →
          Q.RetAt (stageOf w x CG θ Cb 𝒲 cV CL C4) H (r m) b₀ s M m ω →
            Q.StartRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H (m + 1) ω) := by
      intro m
      by_cases hm : 1 ≤ m ∧ m ≤ lastLevel
      · obtain ⟨g1, g2, g3⟩ := htail m hm.1 hm.2
        obtain ⟨s, M, g4, g5⟩ := start_of_ret hdat hR₀ hm.1 hm.2 g1 g2 g3 hx
        exact ⟨s, M, g4, fun _ _ => g5⟩
      · exact ⟨1, 1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
    choose s M hs hsM using h1
    obtain ⟨s₀, M₀, h2, h3, h4⟩ := return_common_bounds lastLevel s M hs
    refine ⟨s₀, M₀, h2, h3, fun _ m h5 h6 => ?_⟩
    intro θ Cb cV CL b₀ 𝒲 C4 H l kt n _ _ Ωs _ Q cs ε N0 AF i1 i2 i3 i4 i5 i6 ω i7 i8
    exact hsM m h5 h6 θ Cb cV CL b₀ 𝒲 C4 H l kt n Ωs Q cs ε N0 AF i1 i2 i3 i4 i5 i6 ω i7
      (AsmPath.RetAt.mono Q _ H (h4 m h6).1 (h4 m h6).2 h3 i8)
  choose s₀ M hs₀ hM hstart using hsel
  refine (hret s₀ M hs₀).imp fun x hx b _ => ⟨0, ?_⟩
  intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF _ hT1 hTu hcs hH hQ hall
  obtain ⟨hCb, hbound⟩ := hall
  intro 𝒩 h𝒩 m h1 h2
  obtain ⟨St, hSt⟩ := hQ.centers
  have hA0 := hdat.size.1
  -- the set is inside the failure of the sites and the failure of the return
  refine (measure_mono (t := Stᶜ ∪ (Q.Reach (stageOf w x CG θ Cb 𝒲 cV CL C4) H m ∩
    {ω | Q.LeftRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H m ω ∧
      (numOrd < m → Q.LateRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H m ω) ∧
      ¬ Q.RetAt (stageOf w x CG θ Cb 𝒲 cV CL C4) H (r m) b₀ (s₀ x) (M x) m ω} ∩ St ∩
        (⋂ r, 𝒩 r) ∩ Q.Forest (stageOf w x CG θ Cb 𝒲 cV CL C4) H 𝒩 a b (forestRate A₀))) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hSt.fail (hbound m h1 h2 St hSt 𝒩 h𝒩)).trans ?_))
  · rintro ω ⟨⟨⟨a1, a2, a3, a4⟩, a5⟩, a6⟩
    by_cases c : ω ∈ St
    · refine Or.inr ⟨⟨⟨⟨a1, a2, a3, fun c2 => a4 ?_⟩, c⟩, a5⟩, a6⟩
      exact hstart x hx m h1 h2 θ Cb cV CL b₀ 𝒲 C4 H l kt n Ωs Q cs ε N0 AF hCb hT1 hTu hcs hH hQ ω
        a2 c2
    · exact Or.inl c
  · unfold failUnit
    rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-((A₀ + 6) * H.T)) = Real.exp (-H.T) * Real.exp (-((A₀ + 5) * H.T)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-((A₀ + 8) * H.T)) =
        Real.exp (-H.T) ^ 3 * Real.exp (-((A₀ + 5) * H.T)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
    have e3 : Real.exp (-H.T) ≤ 1 / 2 := by
      have h3 : Real.exp (-H.T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h4 := Real.exp_neg_one_lt_d9
      linarith
    have e4 := Real.exp_pos (-H.T)
    have e5 := Real.exp_pos (-((A₀ + 5) * H.T))
    rw [e1, e2]
    have e6 : Real.exp (-H.T) ^ 3 ≤ 1 / 8 := by
      calc Real.exp (-H.T) ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
        _ = 1 / 8 := by norm_num
    nlinarith

end AndersonEdge
