module

public import AndersonEdge.Leg.Record

/-!
# The caps at the first contact

§24.1 [sub:native-legs-1]: the comparison (15.2) [eq:labels] holds up to and including the first
contact of the common stop. The caps there follow from the node before and one step of the grid,
with a factor two for the entries and one unit for the moments.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-! ### One step of the grid -/

/-- The node times lie between `0` and the last time. -/
private theorem contact_time {n : ℕ} (g : GridNodes n) (k : ℕ) :
    0 ≤ gridTime g k ∧ gridTime g k ≤ gridTime g n := by
  refine ⟨?_, g.strictMono.monotone (Fin.mk_le_mk.2 (by simp))⟩
  have h := g.strictMono.monotone (Fin.zero_le ⟨min k n, by omega⟩)
  rwa [g.time_zero] at h

/-- One step in time is at most the mesh, and the variance of the step is at most the step. -/
private theorem contact_mesh {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) {M : ℝ}
    (hM : g.mesh ≤ M) (hM0 : 0 ≤ M) (k : ℕ) :
    0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ M ∧
      g.stepVarN γ k ≤ M := by
  by_cases hk : k < n
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, i = ⟨k, hk⟩ := ⟨_, rfl⟩
    have e1 : gridTime g k = g.time i.castSucc := by
      unfold gridTime; exact congrArg g.time (Fin.ext (by rw [hi]; simp [hk.le]))
    have e2 : gridTime g (k + 1) = g.time i.succ := by
      unfold gridTime
      exact congrArg g.time (Fin.ext (by rw [hi]; simp [Nat.succ_le_of_lt hk]))
    have h1 : g.time i.succ - g.time i.castSucc ≤ M :=
      (le_ciSup (f := fun i : Fin n => g.time i.succ - g.time i.castSucc)
        (Set.finite_range _).bddAbove i).trans hM
    have h2 : g.time i.castSucc ≤ g.time i.succ := g.strictMono.monotone (Fin.castSucc_le_succ i)
    have h3 : 0 ≤ g.time i.castSucc := e1 ▸ (contact_time g k).1
    have h4 : g.stepVarN γ k = γ * (Real.exp (-g.time i.castSucc) - Real.exp (-g.time i.succ)) := by
      unfold GridNodes.stepVarN GridNodes.stepVar remVar
      rw [dite_eq_left hk, ← hi]; ring
    rw [e1, e2, h4]
    refine ⟨sub_nonneg.2 h2, h1, ?_⟩
    have h5 : Real.exp (-g.time i.castSucc) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h6 : Real.exp (-g.time i.succ) = Real.exp (-g.time i.castSucc) *
        Real.exp (-(g.time i.succ - g.time i.castSucc)) := by
      rw [← Real.exp_add]; ring_nf
    have h7 := Real.add_one_le_exp (-(g.time i.succ - g.time i.castSucc))
    have h8 : Real.exp (-g.time i.castSucc) - Real.exp (-g.time i.succ) ≤
        g.time i.succ - g.time i.castSucc := by
      rw [h6]; nlinarith [Real.exp_pos (-g.time i.castSucc)]
    have h9 : Real.exp (-g.time i.succ) ≤ Real.exp (-g.time i.castSucc) :=
      Real.exp_le_exp.2 (by linarith)
    nlinarith
  · have e : gridTime g (k + 1) = gridTime g k := by
      unfold gridTime; exact congrArg g.time (Fin.ext (by dsimp only; omega))
    unfold GridNodes.stepVarN
    rw [e, sub_self, dite_eq_right hk]
    exact ⟨le_rfl, hM0, hM0⟩

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run that is alive after a step was inside the guard before it, with a truncated draw, and the
potential moved by the draw. -/
private theorem contact_alive (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : (r.st ω (j + 1)).1 = true) : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      (∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x) ∧ (r.st ω (j + 1)).2 =
        (r.st ω j).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • drawAt ω (r.k₀ + j) := by
  unfold Run.st at h ⊢
  rw [frozenSeq] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1
  exact ⟨h1.2.1, h1.2.2, rfl⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The potential and the time move by at most `N_g^{−(A_F+17)}` in one step. -/
private theorem contact_move (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    {Ng N0 AF D : ℝ} (hsz : GridSizes l r.γ r.g Ng r.x N0 AF D) (hAF : 0 ≤ AF)
    (h : (r.st ω (j + 1)).1 = true) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Ng ^ (-(AF + 17)) ∧
      |r.t (j + 1) - r.t j| ≤ Ng ^ (-(AF + 17)) := by
  obtain ⟨hγ, hγ1, -, -, hlN, hmesh, hx1, -, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hN1 : 1 ≤ Ng := le_trans (by nlinarith) hlN
  have hN0 : 0 < Ng := by linarith
  obtain ⟨-, hdr, hZ⟩ := contact_alive r ω j h
  obtain ⟨h1, h2, h3⟩ := contact_mesh r.g ⟨hγ.le, hγ1⟩ hmesh (Real.rpow_nonneg hN0.le _) (r.k₀ + j)
  constructor
  · have hx0 : 0 ≤ r.x := by linarith
    have h4 : ‖drawAt ω (r.k₀ + j)‖ ≤ Ng ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact ((pi_norm_le_iff_of_nonneg hx0).2 hdr).trans (Real.le_sqrt_of_sq_le hx2)
    have h5 : Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) ≤ Ng ^ (-(AF + 18)) := by
      refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
      ring_nf
    rw [hZ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ Ng ^ (-(AF + 18)) * Ng ^ (1 / 2 : ℝ) := by gcongr
      _ = Ng ^ (-(AF + 18) + 1 / 2) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · have e : r.t (j + 1) = gridTime r.g (r.k₀ + j + 1) := rfl
    rw [e]
    unfold Run.t
    rw [abs_of_nonneg h1]
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node before an alive node is a capped point with the given gap. -/
private theorem contact_capped (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) {q : ℝ}
    (hq : r.gp.q = q) (h : (r.st ω (j + 1)).1 = true) :
    CappedPt (r.H0 ω) r.E r.γ q ((l : ℝ) ^ 2) (r.st ω j).2 (r.t j) := by
  obtain ⟨h1, h2, h3⟩ := (contact_alive r ω j h).1
  exact ⟨h1, hq ▸ h2.1, h3⟩

/-- The mean value bound of a functional with a joint cap. -/
private theorem contact_mean {F : (Site l → ℝ) × ℝ → ℝ} {Z Z' : Site l → ℝ}
    {s s' ρ K δ : ℝ} (hF : JointCap F Z s ρ K) (hδ : δ ≤ ρ) (h1 : ‖Z' - Z‖ ≤ δ)
    (h2 : |s' - s| ≤ δ) : |F (Z', s') - F (Z, s)| ≤ |K| * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  have hball : ∀ p ∈ Metric.closedBall (Z, s) δ, ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := fun p hp => by
    have h3 : ‖p - (Z, s)‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hp
    exact ⟨((norm_fst_le _).trans h3).trans hδ, ((norm_snd_le (p - (Z, s))).trans h3).trans hδ⟩
  have hmem : (Z', s') ∈ Metric.closedBall (Z, s) δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact max_le h1 h2
  have h := (convex_closedBall (Z, s) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (C := |K|) (fun p hp => ((hF p.1 p.2 (hball p hp).1 (hball p hp).2).1).differentiableAt
      (by simp)) (fun p hp => by
        rw [← norm_iteratedFDeriv_one]
        exact ((hF p.1 p.2 (hball p hp).1 (hball p hp).2).2 1 (by simp)).trans (le_abs_self K))
    (Metric.mem_closedBall_self hδ0) hmem
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K))
  rwa [Metric.mem_closedBall, dist_eq_norm] at hmem

end Step

/-- One step stays inside the radius `cV^{−a₀}`, and a functional with the cap `CV^{a₂}` on that
radius changes by at most `1/8`, if `A_F` is large after `a₀, a₂` and `N₀` after `c, C`. -/
private theorem contact_small (c a₀ a₂ C : ℝ) (hc : 0 < c) : ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ) (ω : GridSpace (Site l) n Ωs)
      (j : ℕ), GridSizes l r.γ r.g Ng r.x N0 AF D → (r.st ω (j + 1)).1 = true →
        ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) ∧
        |r.t (j + 1) - r.t j| ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) ∧
        ∀ F : (Site l → ℝ) × ℝ → ℝ, JointCap F (r.st ω j).2 (r.t j)
            (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂) →
          |F ((r.st ω (j + 1)).2, r.t (j + 1)) - F ((r.st ω j).2, r.t j)| ≤ 1 / 8 := by
  obtain ⟨A, hA0, hA1, hA2⟩ : ∃ A : ℝ, 0 ≤ A ∧ a₀ ≤ A ∧ a₂ ≤ A :=
    ⟨max 0 (max a₀ a₂), by simp, by simp, by simp⟩
  refine ⟨A, fun AF hAF => ⟨max 8 (max (1 / c) |C|), ?_⟩⟩
  intro l _ n Ωs _ r Ng D ω j hsz hal
  obtain ⟨hN8, hNc, hNC⟩ : 8 ≤ Ng ∧ 1 / c ≤ Ng ∧ |C| ≤ Ng := by
    have h := hsz.2.2.2.1
    exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  have hlN := hsz.2.2.2.2.1
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hV1 : 1 ≤ V := by rw [hV]; nlinarith
  rw [← hV] at hlN ⊢
  have hV0 : 0 < V := by linarith
  have hN0 : 0 < Ng := by linarith
  have hN1 : 1 ≤ Ng := by linarith
  obtain ⟨h1, h2⟩ := contact_move r ω j hsz (hA0.trans hAF) hal
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Ng ^ (-(AF + 17)) := ⟨_, rfl⟩
  rw [← hδ] at h1 h2
  have hAp : 0 < Ng ^ A := Real.rpow_pos_of_pos hN0 _
  have hδ0 : 0 < δ := hδ ▸ Real.rpow_pos_of_pos hN0 _
  -- `N_g^A · δ ≤ N_g^{−2}`
  have hδ1 : Ng ^ A * δ ≤ (Ng ^ 2)⁻¹ := by
    rw [hδ, ← Real.rpow_add hN0, ← Real.rpow_natCast Ng 2, ← Real.rpow_neg hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hδ2 : Ng ^ A * δ * Ng ≤ 1 / 8 := by
    calc _ ≤ (Ng ^ 2)⁻¹ * Ng := by gcongr
      _ = 1 / Ng := by field_simp
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hN8
  have hVA : ∀ a ≤ A, V ^ a ≤ Ng ^ A := fun a ha =>
    (Real.rpow_le_rpow_of_exponent_le hV1 ha).trans (Real.rpow_le_rpow hV0.le hlN hA0)
  have hrad : δ ≤ c * V ^ (-a₀) := by
    have hVp : 0 < V ^ a₀ := Real.rpow_pos_of_pos hV0 _
    rw [Real.rpow_neg hV0.le, ← div_eq_mul_inv, le_div_iff₀ hVp]
    rw [div_le_iff₀ hc] at hNc
    have h3 : δ * V ^ a₀ ≤ Ng ^ A * δ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hVA a₀ hA1) hδ0.le
    have h4 : (0 : ℝ) < Ng ^ A * δ := by positivity
    nlinarith
  refine ⟨h1.trans hrad, h2.trans hrad, fun F hF => (contact_mean hF hrad h1 h2).trans ?_⟩
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hV0 _)]
  calc |C| * V ^ a₂ * δ ≤ Ng * Ng ^ A * δ := by gcongr; exact hVA a₂ hA2
    _ = Ng ^ A * δ * Ng := by ring
    _ ≤ _ := hδ2

/-- The size conditions of the grid at a threshold imply those at a smaller one. -/
private theorem contact_grid {l : ℕ} [NeZero l] {n : ℕ} {γ Ng x N0 N1 AF D : ℝ} {g : GridNodes n}
    (h : GridSizes l γ g Ng x N1 AF D) (hN : N0 ≤ N1) : GridSizes l γ g Ng x N0 AF D := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, hN.trans h4, h5⟩

/-! ### The root and the symmetry of the resolvent -/

/-- At a point of the root domain the root field is a positive root, and `G` is symmetric. -/
private theorem contact_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
      ∀ a b, stateG' H0 E γ p a b = stateG' H0 E γ p b a := by
  obtain ⟨ν, q, hν⟩ := hp
  have h1 : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
    rw [(rootField_eq' hH hν hγ).2]; exact hν.1
  refine ⟨h1, fun a b => ?_⟩
  have hreal : ∀ x z, (respHam' H0 p.1 x z).im = 0 := fun x z => by
    unfold respHam'
    rw [Matrix.add_apply, Complex.add_im, hH.2, zero_add, diagonal_apply]
    split_ifs
    · exact Complex.ofReal_im _
    · exact Complex.zero_im
  have hherm : (respHam' H0 p.1).IsHermitian :=
    hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))
  unfold stateG'
  exact root_resolvent_symm hherm hreal h1.1 b a

/-- `dist(a, b) = dist(b, a)` on the torus. -/
private theorem contact_dist {l : ℕ} [NeZero l] (a b : Site l) :
    torusDist a b = torusDist b a := by
  unfold torusDist cyclicDist
  rw [min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

/-- `J_i` is the largest row functional of order `i` if `G` is symmetric. -/
private theorem contact_rows {l : ℕ} [NeZero l] (d : RespData l) (i : ℕ)
    (hG : ∀ a b, d.G a b = d.G b a) : d.J i = ⨆ a, rowF d i a := by
  have hC : ∀ a b, ‖d.C a b‖ = ‖d.C b a‖ := fun a b => by
    unfold RespData.C
    rw [of_apply, of_apply, hG a b]
    exact congrArg norm (by ring)
  unfold RespData.J rowF
  refine iSup_congr fun a => Finset.sum_congr rfl fun b _ => ?_
  have hD : d.D a b = d.D b a := by
    unfold RespData.D
    rw [hC a b, mul_right_comm]
  have hρ : d.rho a b = d.rho b a := by
    unfold RespData.rho
    rw [contact_dist a b]
  rw [hD, hρ]

/-- The root domain one step after a capped point, for `A_F` and `N₀` large. -/
private theorem contact_next (q aH : ℝ) (hq : 0 ≤ q ∧ q < 1) : ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ) (ω : GridSpace (Site l) n Ωs)
      (j : ℕ), GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → gridTime r.g n ≤ pVol l →
      (r.st ω (j + 1)).1 = true →
        ((r.st ω (j + 1)).2, r.t (j + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
  obtain ⟨c, hc, a₀, H⟩ := rootField_continuation' q hq.2 aH
  obtain ⟨AF0, hs⟩ := contact_small c a₀ 0 0 hc
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hs⟩ := hs AF hAF
  refine ⟨N0, fun l _ n Ωs _ r Ng D ω j hsz hE hgp hB hT hal => ?_⟩
  obtain ⟨h1, h2, -⟩ := hs l n Ωs r Ng D ω j hsz hal
  obtain ⟨hdom, hQ, hcap⟩ := contact_capped r ω j hgp hal
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have ht := contact_time r.g (r.k₀ + j)
  have hroot : IsGappedRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j)) q
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) :=
    ⟨(contact_root hB.1 hsz.1 hdom).1, hq.1, hq.2, hQ⟩
  exact (H l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 _ hB hE hsz.1 hsz.2.1
    (by nlinarith) hsz.2.2.1 le_rfl ht.1 (ht.2.trans hT) hroot hcap _ _ h1 h2).1

/-! ### The caps after one step -/

/-- One step of the grid from a node with entries and `1/y` at most `e^p`: the next alive state has
a root and the caps `2e^p`, §24.1 [sub:native-legs-1]. -/
theorem natContact_entry (q aH : ℝ) (hq : 0 ≤ q ∧ q < 1) : ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D p : ℝ) (ω : GridSpace (Site l) n Ωs)
      (j : ℕ), GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → gridTime r.g n ≤ pVol l → 1 ≤ p → p ≤ pVol l →
      (r.st ω (j + 1)).1 = true →
      (∀ x z, ‖(r.dat ω j).G x z‖ + 1 / (r.dat ω j).y x ≤ Real.exp p) →
        ((r.st ω (j + 1)).2, r.t (j + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
          ∀ x z, ‖(r.dat ω (j + 1)).G x z‖ + 1 / (r.dat ω (j + 1)).y x ≤ 2 * Real.exp p := by
  obtain ⟨c, hc, a₀, a₂, C, H⟩ := derivCaps_state' q hq aH
  obtain ⟨AF1, hs⟩ := contact_small c a₀ a₂ C hc
  obtain ⟨AF2, hr⟩ := contact_next q aH hq
  refine ⟨max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, hs⟩ := hs AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hr⟩ := hr AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, fun l _ n Ωs _ r Ng D p ω j hsz hE hgp hB hT hp _ hal hcap => ?_⟩
  have hdom' := hr l n Ωs r Ng D ω j (contact_grid hsz (le_max_right _ _)) hE hgp hB hT hal
  refine ⟨hdom', fun x z => ?_⟩
  obtain ⟨-, -, hs⟩ := hs l n Ωs r Ng D ω j (contact_grid hsz (le_max_left _ _)) hal
  have hcp := contact_capped r ω j hgp hal
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have ht := contact_time r.g (r.k₀ + j)
  have hγ := hsz.1
  obtain ⟨hlog, -, -, -, -, hre, him⟩ := H l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2
    hB hE hγ hsz.2.1 (by nlinarith) hsz.2.2.1 le_rfl ht.1 (ht.2.trans hT) hcp x z
  have h1 := hs _ hlog
  have h2 := hs _ hre
  have h3 := hs _ him
  have h4 := hcap x z
  have hy : 0 < (r.dat ω j).y x := (contact_root hB.1 hγ hcp.1).1.2.2 x
  have hy' : 0 < (r.dat ω (j + 1)).y x := (contact_root hB.1 hγ hdom').1.2.2 x
  -- the entries
  have hm : ∀ i, gPr (r.dat ω i) x z = ((1 / r.γ : ℝ) : ℂ) * (r.dat ω i).G x z := fun i => by
    unfold gPr
    rw [Matrix.smul_apply, smul_eq_mul]
    rfl
  have h5 : ‖(r.dat ω (j + 1)).G x z - (r.dat ω j).G x z‖ ≤ 1 / 4 := by
    have h6 : ‖gPr (r.dat ω (j + 1)) x z - gPr (r.dat ω j) x z‖ ≤ 1 / 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      exact (add_le_add h2 h3).trans (by norm_num)
    rw [hm, hm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h6
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) h6
    rw [le_div_iff₀ hγ]; linarith [hsz.2.1]
  have h7 : ‖(r.dat ω (j + 1)).G x z‖ ≤ ‖(r.dat ω j).G x z‖ + 1 / 4 := by
    have := norm_le_norm_add_norm_sub' ((r.dat ω (j + 1)).G x z) ((r.dat ω j).G x z)
    linarith
  -- the reciprocal
  have h8 : 1 / (r.dat ω (j + 1)).y x ≤ 8 / 7 * (1 / (r.dat ω j).y x) := by
    have hyi : ∀ i, (r.dat ω i).y x =
        (rootField' (r.H0 ω) r.E r.γ ((r.st ω i).2, r.t i) x).im := fun _ => rfl
    have h9 : Real.log ((r.dat ω j).y x) - Real.log ((r.dat ω (j + 1)).y x) ≤ 1 / 8 := by
      have := (abs_le.1 h1).1
      rw [hyi, hyi]
      linarith
    have h10 : (r.dat ω j).y x ≤ Real.exp (1 / 8) * (r.dat ω (j + 1)).y x := by
      rw [← Real.log_le_log_iff hy (by positivity), Real.log_mul (Real.exp_pos _).ne' hy'.ne',
        Real.log_exp]
      linarith
    have h11 : Real.exp (1 / 8) ≤ 8 / 7 := by
      have h12 := Real.add_one_le_exp (-(1 / 8) : ℝ)
      rw [Real.exp_neg] at h12
      have h13 := inv_anti₀ (by norm_num) h12
      rw [inv_inv] at h13
      exact h13.trans (by norm_num)
    have h14 : (r.dat ω j).y x ≤ 8 / 7 * (r.dat ω (j + 1)).y x :=
      h10.trans (mul_le_mul_of_nonneg_right h11 hy'.le)
    rw [← div_eq_mul_one_div, div_le_div_iff₀ hy' hy]
    linarith
  have h15 : 1 ≤ Real.exp p := Real.one_le_exp (by linarith)
  linarith [norm_nonneg ((r.dat ω j).G x z)]

/-- One step of the grid changes the moment `J_i` of a fixed order by at most one, if it is at most
`K` before, §24.1 [sub:native-legs-1]. -/
theorem natContact_moment (q aH K : ℝ) (hq : 0 ≤ q ∧ q < 1) (i : ℕ) : ∃ AF0 : ℝ, ∀ AF : ℝ,
    AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ) (ω : GridSpace (Site l) n Ωs)
      (j : ℕ), GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → gridTime r.g n ≤ pVol l →
      (r.st ω (j + 1)).1 = true → (r.dat ω j).J i ≤ K → (r.dat ω (j + 1)).J i ≤ K + 1 := by
  obtain ⟨c, hc, a₀, a₂, C, H⟩ := derivCaps_rowF' q hq aH i
  obtain ⟨AF1, hs⟩ := contact_small c a₀ a₂ C hc
  obtain ⟨AF2, hr⟩ := contact_next q aH hq
  refine ⟨max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, hs⟩ := hs AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hr⟩ := hr AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, fun l _ n Ωs _ r Ng D ω j hsz hE hgp hB hT hal hK => ?_⟩
  have hdom' := hr l n Ωs r Ng D ω j (contact_grid hsz (le_max_right _ _)) hE hgp hB hT hal
  obtain ⟨-, -, hs⟩ := hs l n Ωs r Ng D ω j (contact_grid hsz (le_max_left _ _)) hal
  have hcp := contact_capped r ω j hgp hal
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have ht := contact_time r.g (r.k₀ + j)
  have hγ := hsz.1
  rw [contact_rows _ i (contact_root hB.1 hγ hcp.1).2] at hK
  rw [contact_rows _ i (contact_root hB.1 hγ hdom').2]
  refine ciSup_le fun a => ?_
  have h1 := hs _ (H l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 hB hE hγ hsz.2.1
    (by nlinarith) hsz.2.2.1 le_rfl ht.1 (ht.2.trans hT) hcp i a le_rfl)
  have h2 : rowF (r.dat ω j) i a ≤ K :=
    (le_ciSup (f := fun a => rowF (r.dat ω j) i a) (Set.finite_range _).bddAbove a).trans hK
  have h3 : rowF (r.dat ω (j + 1)) i a - rowF (r.dat ω j) i a ≤ 1 / 8 := (abs_le.1 h1).2
  linarith

/-- The caps on one interval at every alive node up to and including the first contact: entries and
`1/y` at most `2e^p`, and the listed moments and `J_{2k}` at most a constant, as needed for
(15.2) [eq:labels]. -/
theorem natContact_caps (c : LegLow) (hc : c.Ok) (S : LegStop) (hS : S.Ok c.low) (Ck : ℝ) :
    ∃ KJ ε : ℝ, 1 ≤ KJ ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (L : Leg l n Ωs) (Dt : ℝ), L.gp = S.gp → L.Adm c ε N0 AF Dt → L.Low c → L.High S.k Ck →
        ∀ ω ∈ L.A, ∀ j ≤ L.tau c S ω, (L.st ω j).1 = true →
          L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ ∧
          (∀ x z, ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x ≤ 2 * Real.exp L.p) ∧
          ∀ i ∈ insert (2 * S.k) c.low, (L.dat ω j).J i ≤ KJ := by
  classical
  have _ := hc
  have hq : 0 ≤ S.gp.q ∧ S.gp.q < 1 := ⟨hS.guard.1.le, hS.guard.2.1⟩
  -- one bound for the entrance, the ceilings and the high test
  obtain ⟨M, hM⟩ := Finset.exists_le (c.low.image fun i => max (c.K i) (S.Hc i))
  obtain ⟨K, hK1, hKC, hKδ, hKM⟩ : ∃ K : ℝ, 1 ≤ K ∧ Ck ≤ K ∧ 4 / S.δ ^ (4 * S.k) ≤ K ∧ M ≤ K :=
    ⟨max (max 1 Ck) (max (4 / S.δ ^ (4 * S.k)) M), by simp, by simp, by simp, by simp⟩
  have hlow : ∀ i ∈ c.low, c.K i ≤ K ∧ S.Hc i ≤ K := fun i hi => by
    have h := (hM _ (Finset.mem_image_of_mem _ hi)).trans hKM
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  refine ⟨K + 1, 1, by linarith, one_pos, ?_⟩
  obtain ⟨AF1, he⟩ := natContact_entry S.gp.q c.aH hq
  choose AFm hm using fun i => natContact_moment S.gp.q c.aH K hq i
  obtain ⟨AF2, hAF2⟩ := Finset.exists_le ((insert (2 * S.k) c.low).image AFm)
  refine ⟨max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, he⟩ := he AF ((le_max_left _ _).trans hAF)
  have hm' : ∀ i : ℕ, ∃ N0 : ℝ, i ∈ insert (2 * S.k) c.low → ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ)
      (ω : GridSpace (Site l) n Ωs) (j : ℕ), GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 →
      r.gp.q = S.gp.q → BaseMat (r.H0 ω) c.aH ((l : ℝ) ^ 2) → gridTime r.g n ≤ pVol l →
      (r.st ω (j + 1)).1 = true → (r.dat ω j).J i ≤ K → (r.dat ω (j + 1)).J i ≤ K + 1 := by
    intro i
    by_cases hi : i ∈ insert (2 * S.k) c.low
    · obtain ⟨N0, h⟩ := hm i AF ((hAF2 _ (Finset.mem_image_of_mem _ hi)).trans
        ((le_max_right _ _).trans hAF))
      exact ⟨N0, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Nm hm' using hm'
  obtain ⟨N2, hN2⟩ := Finset.exists_le ((insert (2 * S.k) c.low).image Nm)
  refine ⟨max N1 N2, fun l _ n Ωs _ L Dt hgp hA hL hH ω hω j hj hal => ?_⟩
  rcases j with _ | j
  · -- the entrance
    have h0 : (L.st ω 0).2 = L.z₀ ω := rfl
    refine ⟨?_, fun x z => ?_, fun i hi => ?_⟩
    · unfold Leg.pt
      rw [h0]
      exact hL.root ω hω
    · have h1 := (hL.cap ω hω x z).trans (hA.bi_small.2.trans_eq (one_mul _))
      have h2 := Real.exp_pos L.p
      by_cases h3 : 0 < 2 + (‖(L.dat ω 0).G x z‖ + 1 / (L.dat ω 0).y x)
      · have h4 := (Real.log_le_iff_le_exp h3).1 h1
        linarith
      · linarith
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · linarith [(hH ω hω).1]
      · linarith [hL.moments ω hω i hi, (hlow i hi).1]
  · -- one step after a node where every test holds
    have hN := (L.tau_stop S hA).2.2.1 ω j hj
    have hgq : L.gp.q = S.gp.q := by rw [hgp]
    obtain ⟨h1, h2⟩ := he l n Ωs L.toRun L.Ng Dt L.p ω j (contact_grid hA.grid (le_max_left _ _))
      hA.energy hgq (hA.norm ω) hA.time hA.one_le_p hA.p_le hal hN.cap
    refine ⟨h1, h2, fun i hi => ?_⟩
    refine hm' i hi l n Ωs L.toRun L.Ng Dt ω j (contact_grid hA.grid
      ((hN2 _ (Finset.mem_image_of_mem _ hi)).trans (le_max_right _ _))) hA.energy hgq
      (hA.norm ω) hA.time hal ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have h3 : S.δ ^ (4 * S.k) * (L.dat ω j).J (2 * S.k) ≤ 4 :=
        hN.matrix.1 S.k (Finset.mem_singleton_self _)
      refine le_trans ?_ hKδ
      rw [le_div_iff₀ (pow_pos hS.weight.1 _)]
      linarith
    · exact (hN.ceil i hi).trans (hlow i hi).2

end AndersonEdge
