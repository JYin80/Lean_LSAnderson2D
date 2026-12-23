module

public import Anderson2D.PathWarm.TwRowNode

/-!
# The rows `𝒬^q1` along the stages at the transition

§20 [tw:sec], the row line of (14.2) [wa:ordinary] at the transition frame: the triangular system
(14.6) [wa:triangular] of the rows `(𝒬^q1)_x`, `1 ≤ q < R`, at a node, along a stage, across a
join and along a prefix of the `ℰ`-process, through the weighted sum `Ψ = ∑_{1 ≤ q < R}|u_q|/q`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

open Filter Topology in
/-- One node of the run of stage `r` for the row `q ≥ 1` (14.6) [wa:triangular]:
`u_q(i+1) − u_q(i) − τ_i q(u_{q+1}(i) − u_q(i)) − (primitive + second-order term)` is at most
`τ_i(C_q(1 + log l)𝔟^{−d/36} + (l²)^{−3})`. -/
theorem TwRowRows_node {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv (rowNode_C₁ J) (rowNode_A₁ J) B jstar m g ℰ k
      ω N j)
    (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1)) (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : TwRowNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (q : ℕ) (hq1 : 1 ≤ q) (hqJ : q ≤ J) (x : Site l) :
    ‖row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) q x - row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) * ((q : ℂ) *
          (row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (q + 1) x - row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x)) -
        row_line_noise E 𝔪 𝔟 ρ m g ℰ k ω r i q x‖ ≤
      (gridTime g (i + 1) - gridTime g i) *
        (row_line_Cj q * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) := by
  obtain ⟨-, hwa⟩ := wa_triangular_coeff'.choose_spec
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  set X : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => diagonal (d.Qd ^ q *ᵥ fun _ => 1) with hXdef
  have hX : X ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hqJ, rfl⟩))))
  have hn := TwRowNode_step H r i hri hir hin ht hord hdraw X hX x x
  obtain ⟨hst, hbd, hstep, -, -, hQ, hy, hε, hε0, -⟩ :=
    TwRowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir (TwRowNode_slo H hri) ht
        H.hρ H.hρV hord
  obtain ⟨hRS, -, -, -, hbr, hpU, -, -⟩ := hst
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
  have hbd' : baseData H0 E (1 / 𝔪) m.im p (ν p) = d := hbd
  have h12 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le (by norm_num [dExp])
  have hQ' : OpNormLe (analyticQ (baseData H0 E (1 / 𝔪) m.im p (ν p)).G
      (baseData H0 E (1 / 𝔪) m.im p (ν p)).β) (1 / 4) := by rw [hbd']; exact hQ
  have hy' : ∀ x, 1 / 2 ≤ (baseData H0 E (1 / 𝔪) m.im p (ν p)).y x ∧
      (baseData H0 E (1 / 𝔪) m.im p (ν p)).y x ≤ 3 / 2 := by rw [hbd']; exact hy
  have hε1 : (baseData H0 E (1 / 𝔪) m.im p (ν p)).J 0 /
      (baseData H0 E (1 / 𝔪) m.im p (ν p)).m ≤ 1 := by rw [hbd']; exact hε.trans h12
  have hW := (hwa l H0 E (1 / 𝔪) m.im ν
    (stepTestBound_U (TwRowNode_K c * (l : ℝ) ^ 2) ρ p) p hRS hγ hY hbr.1 hbr.2.1 hbr.2.2 hpU hQ'
    hy' hε1 q hq1).1 x
  simp only [hbd'] at hW
  have hev : (fun q' => baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ q' x x) =ᶠ[𝓝 p]
      fun q' => diagonal ((baseData H0 E (1 / 𝔪) m.im q' (ν q')).Qd ^ q *ᵥ fun _ => 1) x x := by
    filter_upwards [hbr.1.mem_nhds hpU] with q' hq'
    simp only [baseObsFn, hstep q' hq', Option.getD_some, hXdef]
  have hgen : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x =
      genM (1 / 𝔪) (fun q' => diagonal ((baseData H0 E (1 / 𝔪) m.im q' (ν q')).Qd ^ q *ᵥ
        fun _ => 1)) p x x := by
    simp only [genM, Matrix.of_apply]
    exact loc_gen_congr _ hev
  have hε3 : (d.J 0 / d.m) ^ (1 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 36)) := by
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔟0.le]
    congr 1
    ring
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl
  have hCj : 0 ≤ row_line_Cj q := (wa_triangular_coeff'.choose_spec.1 q).le
  have hW' : ‖genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x -
      (q : ℂ) * (row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (q + 1) x -
        row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x)‖ ≤
      row_line_Cj q * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) := by
    rw [hgen]
    have e : (q : ℂ) * (row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (q + 1) x -
        row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x) =
        (q : ℂ) * (-(diagonal (d.Qd ^ q *ᵥ fun _ => 1) x x) +
          diagonal (d.Qd ^ (q + 1) *ᵥ fun _ => 1) x x) := by
      simp only [row_line_u, diagonal_apply_eq, ← hd]
      ring
    rw [e]
    refine hW.trans ?_
    exact mul_le_mul_of_nonneg_left hε3 (mul_nonneg hCj (by linarith))
  set τ := gridTime g (i + 1) - gridTime g i with hτ
  have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hsplit : row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) q x - row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x -
      ((τ : ℝ) : ℂ) * ((q : ℂ) * (row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (q + 1) x -
        row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x)) - row_line_noise E 𝔪 𝔟 ρ m g ℰ k ω r i q x =
      (X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)) x x -
        X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x x -
        ((τ : ℝ) : ℂ) * genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x -
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω i (i + 1)
          x x -
        ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
              (fun _ d => X d) i) (gridX g (1 / 𝔪) i ω) x x *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
              (gridX g (1 / 𝔪) i ω) x x).trace)) +
      ((τ : ℝ) : ℂ) * (genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x -
        (q : ℂ) * (row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (q + 1) x -
          row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x)) := by
    simp only [row_line_u, row_line_noise, hXdef, diagonal_apply_eq]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0, mul_add]
  have := mul_le_mul_of_nonneg_left hW' hτ0
  linarith [hn]


/-- The diagonal of the row `q` belongs to the row observables for `q ≤ j_* + 1`. -/
theorem TwRowRows_mem (𝔪 : ℝ) (B : ℝ → ℝ) (m : ℂ) (jstar q : ℕ) (hq : q ≤ jstar + 1) :
    (fun (_ : RespData l) (d : RespData l) => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) ∈
      TwRowNode_obs (l := l) 𝔪 B m jstar :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 (by omega), rfl⟩)

/-- The rows along the run of stage `r` (14.6) [wa:triangular] with the row tests: on the nodes
`k_r ≤ e' ≤ e` before the stop, `Ψ(e') ≤ Ψ(k_r) + (s_{e'} − s_{k_r})·rate + (R − 1)σ`,
`σ = 𝔟^{−d/200} + (l²)^{−4}`. -/
theorem TwRowRows_stage {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv (rowNode_C₁ J) (rowNode_A₁ J) B jstar m g ℰ k
      ω N j)
    (R : ℕ) (hR : 2 ≤ R) (hRJ : R ≤ J) (hRj : R ≤ jstar + 1) {τm : ℝ}
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * R ≤ 1)
    (r e : ℕ) (hr : r ≤ j) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (heb : e - k r ≤ stageStop (TwRowNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r)
    (ht : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : ∀ i, k r ≤ i → i < e → TwRowNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i) (x : Site l)
    (e' : ℕ) (he'1 : k r ≤ e') (he'2 : e' ≤ e) :
    row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r e' R x ≤ row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x +
      (gridTime g e' - gridTime g (k r)) * row_line_rate 𝔟 l R +
      (R - 1) * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  set σ := 𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hσ
  have hσ0 : 0 ≤ σ := add_nonneg (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg (by positivity) _)
  set Tt := 3 * l * (𝔟 ^ (-(dExp / 10000))) ^ R with hTt
  have hTt0 : 0 ≤ Tt := by positivity
  have heb' : e ≤ k r + stageStop (TwRowNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by omega
  obtain ⟨hdrawT, hprimT, hchaosT⟩ := H.tests r hr
  set u := fun i q => row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i q x with hu
  set S : ℕ → ℕ → ℂ := fun q i => gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω (k r) i x x +
    ∑ i' ∈ Finset.Ico (k r) i, ((g.stepVarN (1 / 𝔪) i' / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω i' y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i') (gridX g (1 / 𝔪) i' ω) x x *ᵥ
          fun y => ((drawAt ω i' y : ℝ) : ℂ)) -
        (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i') (gridX g (1 / 𝔪) i' ω) x x).trace)
    with hS
  have hSb : ∀ q, q ≤ jstar + 1 → ∀ i, k r ≤ i → i ≤ e → ‖S q i‖ ≤ σ := by
    intro q hq i hi1 hi2
    have hb := hi2.trans heb'
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (rowNode_entry_le_opNorm _ x x).trans
        (hprimT _ (TwRowRows_mem 𝔪 B m jstar q hq) (k r) i le_rfl hi1 hb)
    · exact hchaosT _ (TwRowRows_mem 𝔪 B m jstar q hq) (k r) i le_rfl hi1 hb x x
  have hS0 : ∀ q, S q (k r) = 0 := fun q => by simp [hS, gridPrimitive]
  have hSs : ∀ q i, k r ≤ i → S q (i + 1) = S q i + row_line_noise E 𝔪 𝔟 ρ m g ℰ k ω r i q x := by
    intro q i hi
    have hP : gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
        (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω (k r) (i + 1) =
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω (k r) i +
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω i (i + 1) := by
      simp only [gridPrimitive]
      rw [Finset.sum_Ico_succ_top hi, Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp only [hS, row_line_noise]
    rw [hP, Finset.sum_Ico_succ_top hi, Matrix.add_apply]
    ring
  set v : ℕ → ℕ → ℂ := fun q i => u i q - S q i with hv
  set Φ : ℕ → ℝ := fun i => ∑ t ∈ Finset.range (R - 1), ‖v (t + 1) i‖ / (t + 1) with hΦ
  set κ : ℕ → ℝ := fun q =>
    row_line_Cj q * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) with hκ
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hκ0 : ∀ q, 0 ≤ κ q := fun q => add_nonneg (mul_nonneg (mul_nonneg
    (wa_triangular_coeff'.choose_spec.1 q).le (by linarith [Real.log_nonneg hl]))
    (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg (by positivity) _)
  have hrate : row_line_rate 𝔟 l R = Tt + 2 * R * σ + ∑ t ∈ Finset.range (R - 1), κ (t + 1) := rfl
  -- one node
  have hnode : ∀ i, k r ≤ i → i < e →
      Φ (i + 1) ≤ Φ i + (gridTime g (i + 1) - gridTime g i) * row_line_rate 𝔟 l R := by
    intro i hri hie
    have hir : i < k (r + 1) := lt_of_lt_of_le hie her
    have hin : i < n := lt_of_lt_of_le hie hen
    have hti := ht i hie.le
    have hordi := hord i hri hie
    have hdi := hdrawT i hri (lt_of_lt_of_le hie heb') hin
    set τ := gridTime g (i + 1) - gridTime g i with hτdef
    have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    -- the top row
    have hO : TwRowNode_Ord E 𝔪 𝔟 CP Cv Δ B m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)
        (gridTime g i) := by
      rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.2
    obtain ⟨-, -, -, -, -, -, hy, -, -, -⟩ :=
      TwRowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir (TwRowNode_slo H hri) hti
        H.hρ H.hρV hordi
    have htop : ‖u i R‖ ≤ Tt :=
      rowClean_pow_dim _ (Real.rpow_nonneg h𝔟0.le _) hO.2.2.2.1 hy R x
    -- the rows
    set A : ℕ → ℝ := fun q => if q < R then ‖v q i‖ else Tt with hA
    have hq : ∀ t ∈ Finset.range (R - 1), ‖v (t + 1) (i + 1)‖ / (t + 1) ≤
        ‖v (t + 1) i‖ / (t + 1) + τ * (A (t + 1 + 1) - A (t + 1)) + τ * (2 * σ + κ (t + 1)) := by
      intro t ht'
      have htR : t + 1 < R := by have := Finset.mem_range.1 ht'; omega
      have hq1 : (1 : ℕ) ≤ t + 1 := by omega
      have hN := TwRowRows_node H r i hri hir hin hti hordi hdi (t + 1) hq1 (by omega) x
      set Err := row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) (t + 1) x -
        row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (t + 1) x -
        ((τ : ℝ) : ℂ) * (((t + 1 : ℕ) : ℂ) * (row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (t + 1 + 1) x -
          row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (t + 1) x)) -
        row_line_noise E 𝔪 𝔟 ρ m g ℰ k ω r i (t + 1) x with hErr
      have hid : v (t + 1) (i + 1) = ((1 - τ * (t + 1) : ℝ) : ℂ) * v (t + 1) i +
          ((τ * (t + 1) : ℝ) : ℂ) * u i (t + 1 + 1) - ((τ * (t + 1) : ℝ) : ℂ) * S (t + 1) i +
          Err := by
        simp only [hv, hu, hSs (t + 1) i hri, hErr]
        push_cast
        ring
      have hτq : τ * (t + 1) ≤ 1 := by
        have h1 : τ ≤ τm := hτ i hin
        have h2 : ((t : ℝ) + 1) ≤ R := by exact_mod_cast htR.le
        have h3 : 0 ≤ (t : ℝ) + 1 := by positivity
        nlinarith
      have hτq0 : 0 ≤ τ * (t + 1) := by positivity
      have hSb' := hSb (t + 1) (by omega) i hri (le_of_lt hie)
      have hu1 : ‖u i (t + 1 + 1)‖ ≤ A (t + 1 + 1) + σ := by
        by_cases h2 : t + 1 + 1 < R
        · simp only [hA, h2, ite_true]
          have : u i (t + 1 + 1) = v (t + 1 + 1) i + S (t + 1 + 1) i := by
            simp only [hv, sub_add_cancel]
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (hSb _ (by omega) i hri hie.le))
        · have h3 : t + 1 + 1 = R := by omega
          simp only [hA, h2, ite_false]
          rw [h3]
          linarith
      have hA1 : A (t + 1) = ‖v (t + 1) i‖ := by simp [hA, htR]
      have hnorm : ‖v (t + 1) (i + 1)‖ ≤ (1 - τ * (t + 1)) * ‖v (t + 1) i‖ +
          τ * (t + 1) * (A (t + 1 + 1) + σ) + τ * (t + 1) * σ + τ * κ (t + 1) := by
        rw [hid]
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ?_ hN
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτq0]
          exact mul_le_mul_of_nonneg_left hu1 hτq0
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτq0]
          exact mul_le_mul_of_nonneg_left hSb' hτq0
      have ht1 : (0 : ℝ) < t + 1 := by positivity
      rw [div_le_iff₀ ht1]
      have e : (‖v (t + 1) i‖ / (t + 1) + τ * (A (t + 1 + 1) - A (t + 1)) +
          τ * (2 * σ + κ (t + 1))) * (t + 1) = ‖v (t + 1) i‖ +
          τ * (t + 1) * (A (t + 1 + 1) - A (t + 1)) + τ * (t + 1) * (2 * σ) +
          τ * (t + 1) * κ (t + 1) := by
        field_simp
        ring
      rw [e, hA1]
      have h4 : τ * κ (t + 1) ≤ τ * (t + 1) * κ (t + 1) := by
        have := mul_nonneg hτ0 (hκ0 (t + 1))
        have h5 : (t : ℝ) ≥ 0 := Nat.cast_nonneg t
        nlinarith
      nlinarith
    have hsum := Finset.sum_le_sum hq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have htel : ∑ t ∈ Finset.range (R - 1), (A (t + 1 + 1) - A (t + 1)) = A R - A 1 := by
      have := Finset.sum_range_sub (fun t => A (t + 1)) (R - 1)
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ R)] using this
    have hAR : A R = Tt := by simp [hA]
    have hA10 : 0 ≤ A 1 := by
      simp only [hA]
      split_ifs
      · exact norm_nonneg _
      · exact hTt0
    rw [htel, hAR] at hsum
    have hconst : ∑ t ∈ Finset.range (R - 1), (2 * σ + κ (t + 1)) =
        (R - 1 : ℕ) * (2 * σ) + ∑ t ∈ Finset.range (R - 1), κ (t + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst] at hsum
    have hR1 : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    have h6 : τ * ((R - 1 : ℕ) * (2 * σ)) ≤ τ * (2 * R * σ) := by
      have := mul_le_mul_of_nonneg_right hR1 (by positivity : (0 : ℝ) ≤ 2 * σ)
      nlinarith
    change Φ (i + 1) ≤ Φ i + τ * row_line_rate 𝔟 l R
    rw [hrate]
    simp only [hΦ]
    nlinarith
  -- along the stage
  have hΦe : ∀ e'', k r ≤ e'' → e'' ≤ e →
      Φ e'' ≤ Φ (k r) + (gridTime g e'' - gridTime g (k r)) * row_line_rate 𝔟 l R := by
    clear_value Φ
    intro e'' he1
    induction e'', he1 using Nat.le_induction with
    | base => intro _; simp
    | succ e'' he1 ih =>
      intro he2
      have h1 := ih (by omega)
      have h2 := hnode e'' he1 (by omega)
      have e3 : (gridTime g (e'' + 1) - gridTime g (k r)) * row_line_rate 𝔟 l R =
          (gridTime g (e'' + 1) - gridTime g e'') * row_line_rate 𝔟 l R +
            (gridTime g e'' - gridTime g (k r)) * row_line_rate 𝔟 l R := by ring
      linarith
  have hΦ0 : Φ (k r) = row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x := by
    simp only [hΦ, hv, hS0, sub_zero, row_line_Psi, hu]
  have hPsi : row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r e' R x =
      ∑ t ∈ Finset.range (R - 1), ‖u e' (t + 1)‖ / (t + 1) := by
    simp only [row_line_Psi, hu]
  have hΦe' := hΦe e' he'1 he'2
  have hSb' : ∀ t ∈ Finset.range (R - 1), ‖S (t + 1) e'‖ ≤ σ := fun t ht' =>
    hSb (t + 1) (by have := Finset.mem_range.1 ht'; omega) e' he'1 he'2
  rw [hΦ0] at hΦe'
  rw [hPsi]
  clear_value Φ u v S
  have hΨ : ∑ t ∈ Finset.range (R - 1), ‖u e' (t + 1)‖ / (t + 1) ≤ Φ e' + (R - 1) * σ := by
    have h1 : ∀ t ∈ Finset.range (R - 1), ‖u e' (t + 1)‖ / (t + 1) ≤
        ‖v (t + 1) e'‖ / (t + 1) + σ := by
      intro t ht'
      have ht0 := Nat.cast_nonneg (α := ℝ) t
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith only [ht0]
      have hm : u e' (t + 1) = v (t + 1) e' + S (t + 1) e' := by simp only [hv, sub_add_cancel]
      have h2 := hSb' t ht'
      have h3 := norm_add_le (v (t + 1) e') (S (t + 1) e')
      rw [hm, div_le_iff₀ ht1, add_mul, div_mul_cancel₀ _ (ne_of_gt ht1)]
      have h4 : σ ≤ σ * ((t : ℝ) + 1) := by nlinarith only [hσ0, ht0]
      linarith only [h2, h3, h4]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have hR1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hR1] at h2
    rw [hΦ]
    exact h2
  linarith only [hΨ, hΦe']

end Node

/-! ### The rows across the joins -/

/-- The powers of two kernels that differ by `t₁` in the sup norm: if `𝒬'` is a sup contraction
and `‖𝒬^q1‖_∞ ≤ 1`, then `‖𝒬'^q1 − 𝒬^q1‖_∞ ≤ q t₁`. -/
private theorem TwRowRows_powDiff (d d' : RespData l) {t₁ : ℝ}
    (hd' : ∀ x, ∑ b, ‖d'.Qd x b‖ ≤ 1) (hd : ∀ q x, ‖(d.Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 1)
    (h : CFieldSupLe (d'.Qd - d.Qd) t₁) (q : ℕ) (x : Site l) :
    ‖(d'.Qd ^ q *ᵥ fun _ => 1) x - (d.Qd ^ q *ᵥ fun _ => 1) x‖ ≤ q * t₁ := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    set w := d.Qd ^ q *ᵥ fun _ => (1 : ℂ) with hw
    set w' := d'.Qd ^ q *ᵥ fun _ => (1 : ℂ) with hw'
    have e1 : (d'.Qd ^ (q + 1) *ᵥ fun _ => (1 : ℂ)) = d'.Qd *ᵥ w' := by
      rw [pow_succ', ← mulVec_mulVec]
    have e2 : (d.Qd ^ (q + 1) *ᵥ fun _ => (1 : ℂ)) = d.Qd *ᵥ w := by
      rw [pow_succ', ← mulVec_mulVec]
    have e3 : (d'.Qd *ᵥ w') x - (d.Qd *ᵥ w) x =
        (d'.Qd *ᵥ (w' - w)) x + ((d'.Qd - d.Qd) *ᵥ w) x := by
      rw [mulVec_sub, sub_mulVec]
      simp only [Pi.sub_apply]
      ring
    rw [e1, e2, e3]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(d'.Qd *ᵥ (w' - w)) x‖ ≤ q * t₁ := by
      calc ‖(d'.Qd *ᵥ (w' - w)) x‖ ≤ ∑ b, ‖d'.Qd x b‖ * ‖(w' - w) b‖ := by
            simp only [mulVec, dotProduct]
            exact (norm_sum_le _ _).trans (le_of_eq (by simp))
        _ ≤ ∑ b, ‖d'.Qd x b‖ * (q * t₁) := Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (by simpa [hw, hw'] using ih b) (norm_nonneg _)
        _ = (∑ b, ‖d'.Qd x b‖) * (q * t₁) := by rw [Finset.sum_mul]
        _ ≤ 1 * (q * t₁) := by
            have hqt : 0 ≤ (q : ℝ) * t₁ := (norm_nonneg _).trans (by simpa [hw, hw'] using ih x)
            exact mul_le_mul_of_nonneg_right (hd' x) hqt
        _ = q * t₁ := one_mul _
    have h2 : ‖((d'.Qd - d.Qd) *ᵥ w) x‖ ≤ t₁ := by
      refine (h w x).trans ?_
      have ht₁ : 0 ≤ t₁ := by
        have := (h (fun _ => 1) x).trans' (norm_nonneg _)
        have hs : (⨆ _ : Site l, ‖(1 : ℂ)‖) = 1 := by simp
        rw [hs, mul_one] at this
        exact this
      have hs : (⨆ z, ‖w z‖) ≤ 1 := ciSup_le fun z => hd q z
      calc t₁ * ⨆ z, ‖w z‖ ≤ t₁ * 1 := mul_le_mul_of_nonneg_left hs ht₁
        _ = t₁ := mul_one _
    push_cast
    linarith

/-- The jump at join `r` moves every row by `|𝒬⁺^q1 − 𝒬^q1| ≤ qξ` (line 4 of (15.3)
[co:active]), so `Ψ(k_r) ≤ ∑_{1 ≤ q < R} |𝒬^q1(Pre_r)|/q + (R − 1)ξ`. -/
theorem TwRowRows_join {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
    (H : TwRowNode_Run l E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ B jstar m g ℰ k ω N j)
    (r : ℕ) (hr : r ≤ j + 1) (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome) {ξ : ℝ}
    (hJA : JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ξ) (R : ℕ) (hR : 1 ≤ R) (x : Site l) :
    row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x ≤
      (∑ t ∈ Finset.range (R - 1),
        ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1)) +
      (R - 1) * ξ := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hkr : k r < k (r + 1) := H.mono (Nat.lt_succ_self r)
  have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot (H.jump r hr)
  set d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r with hd
  set d' := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) with hd'
  have hd'D : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r) = d' :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k H.mono ω r (k r) le_rfl hkr).symm
  have hRS' : RootState d' := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω H.symm H.mono h𝔪0 hY h.h𝔟 r
    (k r) le_rfl hkr.le (by rw [hpost]; rfl)
  have hRS : RootState d := rowBarrier_preRS H.symm H.mono h𝔪0 hY h.h𝔟 r hroot
  rw [hd'D] at hJA
  obtain ⟨-, -, ⟨t₁, t₂, ht, hQ, hP⟩, -⟩ := hJA
  have ht₂ : 0 ≤ t₂ := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Site l))
    have := (hP (fun _ => 1) z).trans' (abs_nonneg _)
    have hs : (⨆ _ : Site l, |(1 : ℝ)|) = 1 := by simp
    rw [hs, mul_one] at this
    exact this
  have hd'1 : ∀ x, ∑ b, ‖d'.Qd x b‖ ≤ 1 := by
    obtain ⟨-, hrow, -, hnorm, -⟩ := field_markov d' hRS'
    intro x
    simp only [hnorm, hrow x, le_refl]
  have hdpow : ∀ q x, ‖(d.Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 1 := by
    obtain ⟨hβ, hm, H', E', -, hν, -⟩ := id hRS
    exact rowClean_pow_le_one d hβ hm (fun a => hν.2.2 a) (field_markov d hRS).2.1
  have hξ : ∀ q : ℕ, (q : ℝ) * t₁ ≤ q * ξ := fun q =>
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)
  unfold row_line_Psi row_line_u
  rw [← hd']
  have h1 : ∀ t ∈ Finset.range (R - 1), ‖(d'.Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) ≤
      ‖(d.Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) + ξ := by
    intro t _
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have h2 := TwRowRows_powDiff d d' hd'1 hdpow hQ (t + 1) x
    have h3 := norm_sub_norm_le ((d'.Qd ^ (t + 1) *ᵥ fun _ => 1) x)
      ((d.Qd ^ (t + 1) *ᵥ fun _ => 1) x)
    have h4 := hξ (t + 1)
    push_cast at h2 h4
    rw [div_le_iff₀ ht1, add_mul, div_mul_cancel₀ _ (ne_of_gt ht1)]
    nlinarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hR1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
  rw [hR1] at h2
  exact h2


/-- The error rate of the rows is nonnegative. -/
theorem TwRowRows_rate_nonneg {𝔟 : ℝ} (h𝔟 : 0 < 𝔟) (R : ℕ) : 0 ≤ row_line_rate 𝔟 l R := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have h1 : 0 ≤ (3 : ℝ) * l * (𝔟 ^ (-(dExp / 10000))) ^ R := by positivity
  have h2 : 0 ≤ 2 * (R : ℝ) * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) := by positivity
  have h3 : 0 ≤ ∑ t ∈ Finset.range (R - 1),
      (row_line_Cj (t + 1) * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) +
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) :=
    Finset.sum_nonneg fun t _ => add_nonneg (mul_nonneg (mul_nonneg
      (wa_triangular_coeff'.choose_spec.1 (t + 1)).le (by linarith [Real.log_nonneg hl]))
      (Real.rpow_nonneg h𝔟.le _)) (Real.rpow_nonneg (by positivity) _)
  unfold row_line_rate
  linarith

/-- The rows along a path of stages (14.6) [wa:triangular]: from a start bound `Ψ(Pre₀) ≤ S₀`,
at every node `i'` of stage `s ≤ j + 1` before the stops,
`Ψ(i') ≤ S₀ + (s + 1)(R − 1)(σ + ξ) + (s_{i'} − s_{k₀})·rate`. -/
theorem TwRowRows_path {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j J : ℕ}
    (H : TwRowNode_Run l E 𝔪 𝔟 ρ c C Δ Ab B₀ CP Cv (rowNode_C₁ J) (rowNode_A₁ J) B jstar m g ℰ k
      ω N j)
    (R : ℕ) (hR : 2 ≤ R) (hRJ : R ≤ J) (hRj : R ≤ jstar + 1) {τm : ℝ}
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * R ≤ 1) {ξ S₀ : ℝ}
    (hJA : ∀ r ≤ j + 1, JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ξ)
    (hstart : ∀ x, ∑ t ∈ Finset.range (R - 1),
        ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) ≤ S₀)
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 𝔟 CP Cv Δ B m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (x : Site l) :
    row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω s i' R x ≤
      S₀ + ((s : ℝ) + 1) * ((R - 1) * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ξ)) +
        (gridTime g i' - gridTime g (k 0)) * row_line_rate 𝔟 l R := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hin', htime, hruns⟩ := TwRowNode_runPath H s i' hsj hlo hhi hlast hOrd
  set σ := 𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hσ
  set rate := row_line_rate 𝔟 l R with hrate
  set inc := ((R : ℝ) - 1) * (σ + ξ) with hinc
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hrate0 : 0 ≤ rate := TwRowRows_rate_nonneg h𝔟0 R
  have hσ0 : 0 ≤ σ := add_nonneg (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg (by positivity) _)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hstage : ∀ r ≤ s, r ≤ j → ∀ e', k r ≤ e' → e' ≤ min (k (r + 1)) i' →
      row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r e' R x ≤ row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x +
        (gridTime g e' - gridTime g (k r)) * rate + (R - 1) * σ := by
    intro r hrs hrj e' he1 he2
    obtain ⟨-, hord, hstop⟩ := hruns r hrs
    have hkr : k r ≤ i' := (H.mono.monotone hrs).trans hlo
    exact TwRowRows_stage H R hR hRJ hRj hτ hτR r (min (k (r + 1)) i') hrj
      (le_min (H.mono.monotone (Nat.le_succ r)) hkr) (min_le_left _ _)
      ((min_le_right _ _).trans hin') hstop (fun i hi => htime i (hi.trans (min_le_right _ _)))
      hord x e' he1 he2
  have hU : ∀ r ≤ s, row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x ≤
      S₀ + ((r : ℝ) + 1) * inc - (R - 1) * σ + (gridTime g (k r) - gridTime g (k 0)) * rate := by
    intro r
    induction r with
    | zero =>
      intro _
      have h1 := TwRowRows_join H 0 (Nat.zero_le _) H.root0 (hJA 0 (Nat.zero_le _)) R (by omega) x
      have h2 := hstart x
      simp only [hinc, CharP.cast_eq_zero, zero_add, one_mul, sub_self, zero_mul, add_zero]
      linarith
    | succ r ih =>
      intro hr1
      have hrs : r ≤ s := by omega
      have hrj : r ≤ j := by omega
      have hk1 : k (r + 1) ≤ i' := (H.mono.monotone hr1).trans hlo
      have hmin : min (k (r + 1)) i' = k (r + 1) := min_eq_left hk1
      have hb := hstage r hrs hrj (k (r + 1)) (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hU1 := ih hrs
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact (hruns r hrs).1 _ (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hj := TwRowRows_join H (r + 1) (by omega) hroot (hJA (r + 1) (by omega)) R (by omega) x
      have hpre : row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k (r + 1)) R x =
          ∑ t ∈ Finset.range (R - 1),
            ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) := by
        simp only [row_line_Psi, row_line_u, stageRunDataE_eq_pre]
      rw [← hpre] at hj
      push_cast
      have e : ((r : ℝ) + 1 + 1) * inc = ((r : ℝ) + 1) * inc + (R - 1) * σ + (R - 1) * ξ := by
        simp only [hinc]; ring
      rw [e]
      linarith
  have hUs := hU s le_rfl
  have hfin : row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω s i' R x ≤
      row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω s (k s) R x + (gridTime g i' - gridTime g (k s)) * rate +
        (R - 1) * σ := by
    rcases Nat.lt_or_ge j s with hjs | hsj'
    · have hs' : s = j + 1 := by omega
      rw [hlast hs', sub_self, zero_mul, add_zero]
      have : 0 ≤ ((R : ℝ) - 1) * σ := mul_nonneg (by linarith) hσ0
      linarith
    · exact hstage s le_rfl hsj' i' hlo (le_min hhi le_rfl)
  have e : (gridTime g (k s) - gridTime g (k 0)) * rate + (gridTime g i' - gridTime g (k s)) * rate
      = (gridTime g i' - gridTime g (k 0)) * rate := by ring
  linarith

end Anderson2D.PathWarm
