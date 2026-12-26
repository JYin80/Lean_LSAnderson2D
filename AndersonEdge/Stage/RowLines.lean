module

public import AndersonEdge.Stage.RowFourth
public import AndersonEdge.Stage.StartOrdinary
public import AndersonEdge.Stage.EdgeCaps
public import Anderson2D.PathWarm.TwRow

/-!
# The row lines of the warm stage (§17.4)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The row `(𝒬^q1)_x` of the run of stage `r` at the node `i`. -/
def row_line_u {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i q : ℕ) (x : Site l) : ℂ :=
  ((stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).Qd ^ q *ᵥ fun _ => 1) x

/-- The primitive and the second-order term of the row `q` at the node `i` of stage `r`. -/
def row_line_noise {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i q : ℕ) (x : Site l) : ℂ :=
  gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω i (i + 1) x x +
    ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i) (gridX g γ i ω) x x *ᵥ
          fun y => ((drawAt ω i y : ℝ) : ℂ)) -
        (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i) (gridX g γ i ω) x x).trace)

/-- The weighted sum `Ψ = ∑_{1 ≤ q < R} |u_q|/q` of the rows `1 ≤ q < R` of the run of stage `r`
at the node `i`. -/
def row_line_Psi {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i R : ℕ) (x : Site l) : ℝ :=
  ∑ t ∈ Finset.range (R - 1), ‖row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (t + 1) x‖ / (t + 1)

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- One node of the run of stage `r` for the row `q ≥ 1` of §17.4 [sub:warm-4]:
`u_q(i+1) − u_q(i) − τ_i q(u_{q+1}(i) − u_q(i)) − (primitive + second-order term)` is at most
`τ_i(C_q(1 + log l)𝔟^{−dExp/36} + (l²)^{−3})`. -/
theorem TwRowRows_node {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1)) (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)))
    (q : ℕ) (hq1 : 1 ≤ q) (hqJ : q ≤ J) (x : Site l) :
    ‖row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) q x - row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) * ((q : ℂ) *
          (row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (q + 1) x - row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x)) -
        row_line_noise E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x‖ ≤
      (gridTime g (i + 1) - gridTime g i) *
        (row_line_Cj q * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) := by
  obtain ⟨-, hwa⟩ := wa_triangular_coeff'.choose_spec
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  set X : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => diagonal (d.Qd ^ q *ᵥ fun _ => 1) with hXdef
  have hX : X ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hqJ, rfl⟩))))
  have hn := TwRowNode_step H r i hri hir hin ht hord hdraw X hX x x
  have hslo : dExp * Real.log 𝔟 ≤ gridTime g i :=
    H.s0 ▸ stb_time_mono g ((H.mono.monotone (Nat.zero_le r)).trans hri)
  obtain ⟨hst, hbd, hstep, -, -, hQ, hy, hε, hε0, -⟩ :=
    TwRowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir hslo ht H.hρ H.hρV hord
  obtain ⟨hRS, -, -, -, hbr, hpU, -, -⟩ := hst
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
  have hbd' : Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p) = d := hbd
  have h12 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le (by norm_num [dExp])
  have hQ' : OpNormLe (analyticQ (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p)).G
      (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p)).β) (1 / 4) := by rw [hbd']; exact hQ
  have hy' : ∀ x, 1 / 2 ≤ (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p)).y x ∧
      (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p)).y x ≤ 3 / 2 := by rw [hbd']; exact hy
  have hε1 : (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p)).J 0 /
      (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p)).m ≤ 1 := by
    rw [hbd']; exact hε.trans h12
  have hW := (hwa l H0 E (1 / 𝔪) m.im ν
    (stepTestBound_U (TwRowNode_K c * (l : ℝ) ^ 2) ρ p) p hRS hγ' hY hbr.1 hbr.2.1 hbr.2.2 hpU
    hQ' hy' hε1 q hq1).1 x
  simp only [hbd'] at hW
  have hev : (fun q' => baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ q' x x) =ᶠ[𝓝 p]
      fun q' => diagonal ((Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im q' (ν q')).Qd ^ q *ᵥ
        fun _ => 1) x x := by
    filter_upwards [hbr.1.mem_nhds hpU] with q' hq'
    simp only [baseObsFn, hstep q' hq', Option.getD_some, hXdef]
  have hgen : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x =
      genM (1 / 𝔪) (fun q' => diagonal
        ((Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im q' (ν q')).Qd ^ q *ᵥ fun _ => 1)) p x x := by
    simp only [genM, Matrix.of_apply]
    exact loc_gen_congr _ hev
  have hε3 : (d.J 0 / d.m) ^ (1 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 36)) := by
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔟0.le]
    exact congrArg (fun t : ℝ => 𝔟 ^ t) (by ring)
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl
  have hCj : 0 ≤ row_line_Cj q := (wa_triangular_coeff'.choose_spec.1 q).le
  have hW' : ‖genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x -
      (q : ℂ) * (row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (q + 1) x -
        row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x)‖ ≤
      row_line_Cj q * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) := by
    rw [hgen]
    have e : (q : ℂ) * (row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (q + 1) x -
        row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x) =
        (q : ℂ) * (-(diagonal (d.Qd ^ q *ᵥ fun _ => 1) x x) +
          diagonal (d.Qd ^ (q + 1) *ᵥ fun _ => 1) x x) := by
      simp only [row_line_u, diagonal_apply_eq, ← hd]
      ring
    rw [e]
    refine hW.trans ?_
    exact mul_le_mul_of_nonneg_left hε3 (mul_nonneg hCj (by linarith))
  set τ := gridTime g (i + 1) - gridTime g i with hτ
  have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hsplit : row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) q x -
      row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x -
      ((τ : ℝ) : ℂ) * ((q : ℂ) * (row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (q + 1) x -
        row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x)) - row_line_noise E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x =
      (X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) x x -
        X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x x -
        ((τ : ℝ) : ℂ) * genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x -
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω i (i + 1)
          x x -
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
              (fun _ d => X d) i) (gridX g γ i ω) x x *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
              (gridX g γ i ω) x x).trace)) +
      ((τ : ℝ) : ℂ) * (genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p x x -
        (q : ℂ) * (row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (q + 1) x -
          row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x)) := by
    simp only [row_line_u, row_line_noise, hXdef, diagonal_apply_eq]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0, mul_add]
  have := mul_le_mul_of_nonneg_left hW' hτ0
  linarith [hn]

/-- The diagonal of the row `q` belongs to the row observables for `q ≤ j_* + 1`. -/
private theorem rowLines_mem (γ : ℝ) (B : ℝ → ℝ) (m : ℂ) (jstar q : ℕ) (hq : q ≤ jstar + 1) :
    (fun (_ : RespData l) (d : RespData l) => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) ∈
      TwRowNode_obs (l := l) γ B m jstar :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 (by omega), rfl⟩)

/-- The rows along the run of stage `r` of §17.4 [sub:warm-4] with the row tests: on the nodes
`k_r ≤ e' ≤ e` before the stop, `Ψ(e') ≤ Ψ(k_r) + (s_{e'} − s_{k_r})·rate + (R − 1)σ`,
`σ = 𝔟^{−dExp/200} + (l²)^{−4}`. -/
theorem TwRowRows_stage {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (R : ℕ) (hR : 2 ≤ R) (hRJ : R ≤ J) (hRj : R ≤ jstar + 1) {τm : ℝ}
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * R ≤ 1)
    (r e : ℕ) (hr : r ≤ j) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (heb : e - k r ≤ stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r)
    (ht : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : ∀ i, k r ≤ i → i < e → TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) (x : Site l)
    (e' : ℕ) (he'1 : k r ≤ e') (he'2 : e' ≤ e) :
    row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' R x ≤ row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) R x +
      (gridTime g e' - gridTime g (k r)) * row_line_rate 𝔟 l R +
      (R - 1) * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  set σ := 𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hσ
  have hσ0 : 0 ≤ σ := add_nonneg (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg (by positivity) _)
  set Tt := 3 * l * (𝔟 ^ (-(dExp / 10000))) ^ R with hTt
  have hTt0 : 0 ≤ Tt := by positivity
  have heb' : e ≤ k r + stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by omega
  obtain ⟨hdrawT, hprimT, hchaosT⟩ := H.tests r hr
  set u := fun i q => row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x with hu
  set S : ℕ → ℕ → ℂ := fun q i => gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω (k r) i x x +
    ∑ i' ∈ Finset.Ico (k r) i, ((g.stepVarN γ i' / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω i' y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i') (gridX g γ i' ω) x x *ᵥ
          fun y => ((drawAt ω i' y : ℝ) : ℂ)) -
        (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i') (gridX g γ i' ω) x x).trace)
    with hS
  have hSb : ∀ q, q ≤ jstar + 1 → ∀ i, k r ≤ i → i ≤ e → ‖S q i‖ ≤ σ := by
    intro q hq i hi1 hi2
    have hb := hi2.trans heb'
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (rowNode_entry_le_opNorm _ x x).trans
        (hprimT _ (rowLines_mem γ B m jstar q hq) (k r) i le_rfl hi1 hb)
    · exact hchaosT _ (rowLines_mem γ B m jstar q hq) (k r) i le_rfl hi1 hb x x
  have hS0 : ∀ q, S q (k r) = 0 := fun q => by
    simp only [hS, gridPrimitive, Finset.Ico_self, Finset.sum_empty, Matrix.zero_apply, add_zero]
  have hSs : ∀ q i, k r ≤ i → S q (i + 1) = S q i + row_line_noise E 𝔪 γ 𝔟 ρ m g ℰ k ω r i q x := by
    intro q i hi
    have hP : gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
        (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω (k r) (i + 1) =
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω (k r) i +
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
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
    have hO : TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
        (gridTime g i) := by
      rw [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.2
    have hslo : dExp * Real.log 𝔟 ≤ gridTime g i :=
      H.s0 ▸ stb_time_mono g ((H.mono.monotone (Nat.zero_le r)).trans hri)
    obtain ⟨-, -, -, -, -, -, hy, -, -, -⟩ :=
      TwRowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir hslo hti H.hρ H.hρV hordi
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
      set Err := row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) (t + 1) x -
        row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (t + 1) x -
        ((τ : ℝ) : ℂ) * (((t + 1 : ℕ) : ℂ) * (row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (t + 1 + 1) x -
          row_line_u E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (t + 1) x)) -
        row_line_noise E 𝔪 γ 𝔟 ρ m g ℰ k ω r i (t + 1) x with hErr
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
        exact (mul_le_mul h1 h2 h3 (hτ0.trans h1)).trans hτR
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
        have h5 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hτ0 (by linarith only [h5])) (hκ0 (t + 1))
      linarith only [hnorm, h4]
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
      exact mul_le_mul_of_nonneg_left (this.trans_eq (by ring)) hτ0
    rw [hrate]
    simp only [hΦ]
    linarith only [hsum, h6, mul_nonneg hτ0 hA10]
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
  have hΦ0 : Φ (k r) = row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) R x := by
    simp only [hΦ, hv, hS0, sub_zero, row_line_Psi, hu]
  have hPsi : row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' R x =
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

end

section

variable {l : ℕ} [NeZero l]

/-- The powers of two kernels that differ by `t₁` in the sup norm: if `𝒬'` is a sup contraction
and `‖𝒬^q1‖_∞ ≤ 1`, then `‖𝒬'^q1 − 𝒬^q1‖_∞ ≤ q t₁`. -/
private theorem rowLines_powDiff (d d' : RespData l) {t₁ : ℝ}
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

/-- The jump at join `r` moves every row by `|𝒬⁺^q1 − 𝒬^q1| ≤ qξ` (§18.2 [inw:12.2]), so `Ψ(k_r) ≤
∑_{1 ≤ q < R} |𝒬^q1(Pre_r)|/q + (R − 1)ξ`. -/
theorem TwRowRows_join {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ B jstar m g ℰ k ω N j)
    (r : ℕ) (hr : r ≤ j + 1) (hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome) {ξ : ℝ}
    (hJA : JumpActive (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) ξ) (R : ℕ) (hR : 1 ≤ R) (x : Site l) :
    row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) R x ≤
      (∑ t ∈ Finset.range (R - 1),
        ‖((stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1)) +
      (R - 1) * ξ := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hkr : k r < k (r + 1) := H.mono (Nat.lt_succ_self r)
  have hpost := rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hroot (H.jump r hr)
  set d := stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r with hd
  set d' := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) with hd'
  have hd'D : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r) = d' :=
    (stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k H.mono ω r (k r) le_rfl hkr).symm
  have hRS' : RootState d' := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω H.symm H.mono h.hγ h𝔪0 hY
    h.h𝔟 r (k r) le_rfl hkr.le (by rw [hpost]; rfl)
  have hRS : RootState d := rowBarrier_preRS H.symm H.mono h.hγ h𝔪0 hY h.h𝔟 r hroot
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
    have h2 := rowLines_powDiff d d' hd'1 hdpow hQ (t + 1) x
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

/-- The rows along a path of stages of §17.4 [sub:warm-4]: from a start bound `Ψ(Pre₀) ≤ S₀`,
at every node `i'` of stage `s ≤ j + 1` before the stops,
`Ψ(i') ≤ S₀ + (s + 1)(R − 1)(σ + ξ) + (s_{i'} − s_{k₀})·rate`. -/
theorem TwRowRows_path {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (R : ℕ) (hR : 2 ≤ R) (hRJ : R ≤ J) (hRj : R ≤ jstar + 1) {τm : ℝ}
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * R ≤ 1) {ξ S₀ : ℝ}
    (hJA : ∀ r ≤ j + 1, JumpActive (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) ξ)
    (hstart : ∀ x, ∑ t ∈ Finset.range (R - 1),
        ‖((stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) ≤ S₀)
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (x : Site l) :
    row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω s i' R x ≤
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
      row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' R x ≤ row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) R x +
        (gridTime g e' - gridTime g (k r)) * rate + (R - 1) * σ := by
    intro r hrs hrj e' he1 he2
    obtain ⟨-, hord, hstop⟩ := hruns r hrs
    have hkr : k r ≤ i' := (H.mono.monotone hrs).trans hlo
    exact TwRowRows_stage H R hR hRJ hRj hτ hτR r (min (k (r + 1)) i') hrj
      (le_min (H.mono.monotone (Nat.le_succ r)) hkr) (min_le_left _ _)
      ((min_le_right _ _).trans hin') hstop (fun i hi => htime i (hi.trans (min_le_right _ _)))
      hord x e' he1 he2
  have hU : ∀ r ≤ s, row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) R x ≤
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
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact (hruns r hrs).1 _ (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hj := TwRowRows_join H (r + 1) (by omega) hroot (hJA (r + 1) (by omega)) R (by omega) x
      have hpre : row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k (r + 1)) R x =
          ∑ t ∈ Finset.range (R - 1),
            ‖((stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) := by
        simp only [row_line_Psi, row_line_u, stageRunDataE_eq_pre]
      rw [← hpre] at hj
      push_cast
      have e : ((r : ℝ) + 1 + 1) * inc = ((r : ℝ) + 1) * inc + (R - 1) * σ + (R - 1) * ξ := by
        simp only [hinc]; ring
      rw [e]
      linarith
  have hUs := hU s le_rfl
  have hfin : row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω s i' R x ≤
      row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω s (k s) R x + (gridTime g i' - gridTime g (k s)) * rate +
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

/-! ### The sizes of the errors -/

/-- `K(1 + log x)²x^{−dExp/200} ≤ x^{−dExp/400}` for large `x`. -/
private theorem rowLines_small (K : ℝ) (hK : 0 ≤ K) : ∀ᶠ x : ℝ in atTop,
    K * (1 + Real.log x) ^ 2 * x ^ (-(dExp / 200)) ≤ x ^ (-(dExp / 400)) := by
  obtain ⟨M, hM1, hM⟩ := rowNode_small (4 * K) (by positivity)
  filter_upwards [eventually_ge_atTop (M ^ 2)] with x hx
  have hx1 : 1 ≤ x := (one_le_pow₀ hM1).trans hx
  have hx0 : 0 ≤ x := by linarith
  have h := hM (Real.sqrt x) (Real.le_sqrt_of_sq_le hx)
  have e : ∀ r : ℝ, Real.sqrt x ^ (-(2 * r)) = x ^ (-r) := fun r => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]; ring_nf
  rw [show dExp / 100 = 2 * (dExp / 200) by ring, show Real.sqrt x ^ (-(dExp / 200)) =
    x ^ (-(dExp / 400)) by rw [← e]; ring_nf, e, Real.log_sqrt hx0] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)) h
  nlinarith [mul_nonneg hK (show 0 ≤ 3 + 2 * Real.log x by linarith [Real.log_nonneg hx1])]

/-- `x^{−e} ≤ r` for large `x`. -/
private theorem rowLines_pow_small {e r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, x ^ (-e) ≤ r :=
  (tendsto_rpow_neg_atTop he).eventually (ge_mem_nhds hr)

/-- The arithmetic of the row budget: with every small quantity at most `u`, `log 𝔪 ≤ aλ`,
`1 + log l ≤ (1 + ab)λ` and `N ≤ 60 log 𝔪`, the row budget is at most `K_eλ²u`. -/
private theorem rowLines_arith_row {u lam a b j R Cs Lm Ll Nn ξ p150 p200 p36 L3 L4 top : ℝ}
    (hu : 0 ≤ u) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) (hR : 0 ≤ R)
    (hCs : 0 ≤ Cs) (hLm : Lm ≤ a * lam) (hLl0 : 0 ≤ Ll)
    (hLl : 1 + Ll ≤ (1 + a * b) * lam) (hN : Nn ≤ 60 * Lm) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ u)
    (h150 : p150 ≤ u) (h200 : 0 ≤ p200) (h200' : p200 ≤ u) (h36 : 0 ≤ p36) (h36' : p36 ≤ u)
    (hL3 : 0 ≤ L3) (hL3' : L3 ≤ u) (hL4 : 0 ≤ L4) (hL4' : L4 ≤ u) (htop0 : 0 ≤ top)
    (htop : top ≤ 3 * u) :
    j * p150 + (Nn + 2) * (j * (p200 + L4 + ξ)) +
        60 * Lm * (top + 2 * R * (p200 + L4) + (Cs * (1 + Ll) * p36 + j * L3)) ≤
      (j + 3 * j * (60 * a + 2) + 60 * a * (3 + 4 * R + Cs * (1 + a * b) + j)) * lam ^ 2 * u := by
  have h1 : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ lam ^ 2 - lam := by nlinarith
  calc _ ≤ j * u + (60 * (a * lam) + 2 * lam) * (j * (u + u + u)) +
        60 * (a * lam) * (3 * u + 2 * R * (u + u) + (Cs * ((1 + a * b) * lam) * u + j * u)) := by
        have h3 : Nn + 2 ≤ 60 * (a * lam) + 2 * lam := by linarith
        gcongr
    _ ≤ _ := by
        have q1 := mul_nonneg (mul_nonneg hj hu) h1
        have q2 := mul_nonneg (mul_nonneg (mul_nonneg ha (by positivity : 0 ≤ 3 + 4 * R + j)) hu) h2
        have q3 := mul_nonneg (mul_nonneg (mul_nonneg hj (by positivity : 0 ≤ 60 * a + 2)) hu) h2
        linear_combination q1 + 60 * q2 + 3 * q3

/-- The arithmetic of the node smallness and of the barrier budget:
`K₂(1 + log 𝔪)²𝔟^{−dExp/36} + 𝔟^{−dExp/200} + (l²)^{−4} + (l²)^{−3}/B_* ≤ K_bλ²u` and
`(N + 1)(τ/5 + 𝔟^{−dExp/200} + (l²)^{−4} + (l²)^{−3}·60 log 𝔪/B_* + 4(T + η)(1 + T + η)³) ≤
K_dλ²u`. -/
private theorem rowLines_arith_fourth {u lam a K₂ Bs Lm Nn τ T η p200 p36 L3 L4 : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hK₂ : 0 ≤ K₂) (hBs : 0 < Bs)
    (hLm0 : 0 ≤ Lm) (hLm : Lm ≤ a * lam) (hN : Nn ≤ 60 * Lm) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ u) (hT0 : 0 ≤ T) (hT : T ≤ u) (hη0 : 0 ≤ η) (hη : η ≤ u) (h200 : 0 ≤ p200)
    (h200' : p200 ≤ u) (h36 : 0 ≤ p36) (h36' : p36 ≤ u) (hL3 : 0 ≤ L3) (hL3' : L3 ≤ u)
    (hL4 : 0 ≤ L4) (hL4' : L4 ≤ u) :
    K₂ * (1 + Lm) ^ 2 * p36 + p200 + L4 + L3 / Bs ≤
        (K₂ * (1 + a) ^ 2 + 2 + 1 / Bs) * lam ^ 2 * u ∧
      (Nn + 1) * (τ / 5 + (p200 + L4 + L3 * (60 * Lm) / Bs) + 4 * (T + η) * (1 + T + η) ^ 3) ≤
        ((60 * a + 1) * (1 / 5 + 2 + 60 * a / Bs + 216)) * lam ^ 2 * u := by
  have h1 : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ lam ^ 2 - lam := by nlinarith
  constructor
  · calc _ ≤ K₂ * (lam + a * lam) ^ 2 * u + u + u + u / Bs := by gcongr
      _ ≤ _ := by
          have q1 := mul_nonneg (by positivity : 0 ≤ (2 + 1 / Bs) * u) h1
          have e : u / Bs = 1 / Bs * u := by ring
          rw [e]
          linear_combination q1
  · calc _ ≤ (60 * (a * lam) + lam) * (u / 5 * lam + (u * lam + u * lam +
          u * (60 * (a * lam)) / Bs) + 4 * (u * lam + u * lam) * (1 + 1 + 1) ^ 3) := by
          have hul : u ≤ u * lam := le_mul_of_one_le_right hu hlam
          have h3 : Nn + 1 ≤ 60 * (a * lam) + lam := by linarith
          have h4 : τ / 5 ≤ u / 5 * lam := by linarith
          have h5 : p200 ≤ u * lam := h200'.trans hul
          have h6 : L4 ≤ u * lam := hL4'.trans hul
          have h7 : T ≤ u * lam := hT.trans hul
          have h8 : η ≤ u * lam := hη.trans hul
          have h9 : T ≤ 1 := hT.trans hu1
          have h10 : η ≤ 1 := hη.trans hu1
          gcongr
      _ = _ := by ring

/-- The budgets of the row lines for large `𝔟`: if the top power is small
(`(j_* + 1)dExp/10⁴ ≥ A_b(B₀ + 1) + 1`) and `ϑ ≤ dExp/400`, then the row budget is at most
`𝔟^{−ϑ}`, the node smallness is at most `1/100`, the barrier budget and `t_*` are at most `1/2`. -/
private theorem rowLines_numeric {Ab B₀ Bs : ℝ} {jstar : ℕ} (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀)
    (hBs : 0 < Bs) (hR : Ab * (B₀ + 1) + 1 ≤ ((jstar : ℝ) + 1) * (dExp / 10000)) :
    ∀ᶠ 𝔟 : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (𝔪 ϑ τm : ℝ) (N : ℕ), 1 ≤ 𝔪 →
      𝔪 ≤ 𝔟 ^ Ab → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → 𝔟 ≤ (l : ℝ) ^ 2 → (N : ℝ) ≤ 60 * Real.log 𝔪 →
      0 ≤ τm → τm ≤ 𝔟 ^ (-(dExp / 200)) → ϑ ≤ dExp / 400 →
      (jstar : ℝ) * 𝔟 ^ (-(dExp / 150)) +
          ((N : ℝ) + 2) * (jstar * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
            𝔟 ^ (-bjExp))) +
          60 * Real.log 𝔪 * row_line_rate 𝔟 l (jstar + 1) ≤ 𝔟 ^ (-ϑ) ∧
      TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
        𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
          1 / 100 ∧
      ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
          4 * (tStar 𝔟 + 𝔟 ^ (-(3 * bjExp / 4))) *
            (1 + tStar 𝔟 + 𝔟 ^ (-(3 * bjExp / 4))) ^ 3) ≤ 1 / 2 ∧
      tStar 𝔟 ≤ 1 / 2 := by
  have hAb0 : 0 ≤ Ab := by linarith
  have hK₂ : 0 ≤ TwRowFourth_K₂ B₀ := (TwRowFourth_K₂_spec hB₀).1.le
  have hCs : 0 ≤ ∑ t ∈ Finset.range jstar, row_line_Cj (t + 1) :=
    Finset.sum_nonneg fun t _ => (wa_triangular_coeff'.choose_spec.1 (t + 1)).le
  filter_upwards [rowLines_small ((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 *
      ((jstar : ℝ) + 1) + (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) *
        (1 + Ab * (B₀ + 1)) + jstar)) (by positivity),
    rowLines_small (TwRowFourth_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) (by positivity),
    rowLines_small ((60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216)) (by positivity),
    rowLines_pow_small (e := dExp / 400) (r := 1 / 100) (by norm_num [dExp]) (by norm_num),
    eventually_gt_atTop 1] with 𝔟 k1 k2 k3 k4 h𝔟1
  intro l _ 𝔪 ϑ τm N h𝔪1 h𝔪𝔟 hlB h𝔟L hN hτ0 hτ hϑ
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set u := 𝔟 ^ (-(dExp / 200)) with hu
  set lam := 1 + Real.log 𝔟 with hlam
  have hlam1 : 1 ≤ lam := by linarith [Real.log_nonneg h𝔟1.le]
  have hp : ∀ e : ℝ, 0 ≤ 𝔟 ^ e := fun e => Real.rpow_nonneg h𝔟0.le e
  have hL0 : ∀ e : ℝ, 0 ≤ ((l : ℝ) ^ 2) ^ e := fun e => Real.rpow_nonneg (by positivity) e
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])
  have hsm : ∀ e : ℝ, dExp / 200 ≤ e → 𝔟 ^ (-e) ≤ u := fun e he =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)
  obtain ⟨-, -, hT0, hLβ⟩ := rowNode_beta h𝔟1 h𝔟L
  have h100 : 𝔟 ^ (-(dExp / 100)) ≤ u := hsm _ (by norm_num [dExp])
  have hT : tStar 𝔟 ≤ u := hsm _ (by norm_num [bcExp, kwExp, dExp])
  have hη : 𝔟 ^ (-(3 * bjExp / 4)) ≤ u := hsm _ (by norm_num [bjExp, dExp])
  have h36 : 𝔟 ^ (-(dExp / 36)) ≤ u := hsm _ (by norm_num [dExp])
  -- the logarithms
  have hLm0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hLm : Real.log 𝔪 ≤ Ab * lam := by
    have h1 := Real.log_le_log h𝔪0 h𝔪𝔟
    rw [Real.log_rpow h𝔟0] at h1
    linarith [show Ab * lam = Ab + Ab * Real.log 𝔟 by rw [hlam]; ring]
  have hLl : 1 + Real.log l ≤ (1 + Ab * (B₀ + 1)) * lam := by
    have h1 := Real.log_le_log (by linarith) hlB
    rw [Real.log_rpow h𝔪0] at h1
    have h2 := mul_le_mul_of_nonneg_left hLm (by linarith : (0 : ℝ) ≤ B₀ + 1)
    linarith [show (1 + Ab * (B₀ + 1)) * lam = lam + (B₀ + 1) * (Ab * lam) by ring]
  -- the top row
  have htop : 3 * l * (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) ≤ 3 * u := by
    have h1 : (l : ℝ) ≤ 𝔟 ^ (Ab * (B₀ + 1)) := hlB.trans (by
      rw [Real.rpow_mul h𝔟0.le]
      exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith))
    have h2 : (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) ≤ 𝔟 ^ (-(Ab * (B₀ + 1) + 1)) := by
      rw [← Real.rpow_mul_natCast h𝔟0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by push_cast; linarith)
    have h3 := mul_le_mul h1 h2 (pow_nonneg (hp _) _) (hp _)
    rw [← Real.rpow_add h𝔟0, show Ab * (B₀ + 1) + -(Ab * (B₀ + 1) + 1) = -1 by ring] at h3
    linarith [hsm 1 (by norm_num [dExp])]
  have hrow := rowLines_arith_row (R := (jstar : ℝ) + 1) (Nn := N) (hp _) hlam1 hAb0
    (by linarith : (0 : ℝ) ≤ B₀ + 1) (Nat.cast_nonneg jstar) (by positivity) hCs hLm
    (Real.log_nonneg hl1) hLl hN (hp _) (hsm bjExp (by norm_num [bjExp, dExp]))
    (hsm (dExp / 150) (by norm_num [dExp])) (hp _) le_rfl (hp _) h36 (hL0 _)
    ((hLβ (-(3 : ℝ)) (by norm_num)).trans h100) (hL0 _)
    ((hLβ (-(4 : ℝ)) (by norm_num)).trans h100) (by positivity) htop
  obtain ⟨hnode, hglob⟩ := rowLines_arith_fourth (Nn := N) (hp _) hu1 hlam1 hAb0 hK₂ hBs hLm0 hLm
    hN hτ0 hτ hT0 hT (hp _) hη (hp _) le_rfl (hp _) h36 (hL0 _)
    ((hLβ (-(3 : ℝ)) (by norm_num)).trans h100) (hL0 _)
    ((hLβ (-(4 : ℝ)) (by norm_num)).trans h100)
  refine ⟨?_, (hnode.trans k2).trans k4, by linarith, ?_⟩
  · refine le_trans (le_of_eq ?_) ((hrow.trans k1).trans
      (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)))
    unfold row_line_rate
    rw [Nat.add_sub_cancel, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  · have h1 : u ≤ 𝔟 ^ (-(dExp / 400)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    linarith

/-! ### The row lines -/

/-- The row lines at the node `i'` of stage `s` of the `ℰ`-process, with a general allowance `B`,
under the scalar part of the ordinary bounds at the earlier nodes and the scalar lines at `i'`:
`‖𝒬1‖_∞ ≤ Δ` from the rows, `J₀ ≤ B` from the fourth test, `B ≤ K𝔟^{−dExp/12}` from the caps and
the `𝒱` line from the basic bounds of a positive solution. -/
private theorem rowLines_core {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv Bs Cob τm : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ}
    {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ (jstar + 1))
      (edgeRow_A₁ (jstar + 1)) B jstar m g ℰ k ω N j)
    (hj1 : 1 ≤ jstar) (hBs : 0 < Bs) (hBB : ∀ s, Bs ≤ B s) (h2976 : 2976 * CP ^ 2 ≤ Bs)
    (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t → B s ≤ Real.exp ((t - s) / 4) * B t)
    (hBK : ∀ s, dExp * Real.log 𝔟 ≤ s → B s ≤ 𝔪 / m.im * 𝔟 ^ (-(dExp / 12)))
    (hτ0 : 0 ≤ τm) (hτ100 : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * ((jstar : ℝ) + 1) ≤ 1)
    (hsm : TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (hT0 : 0 ≤ tStar 𝔟) (hT2 : tStar 𝔟 ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η)
    (hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤ η ^ 4 * B (gridTime g (k r)))
    (hX0 : ∀ x, wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).mass
      (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤ 1 / 8 * B (gridTime g (k 0)))
    (hglob : ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
        4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3) ≤ 1 / 2)
    (hJA : ∀ r ≤ j + 1, JumpActive (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (𝔟 ^ (-bjExp)))
    (hpre : ∀ q, 1 ≤ q → ∀ x,
      ‖((stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)))
    (hrow : (jstar : ℝ) * 𝔟 ^ (-(dExp / 150)) + ((N : ℝ) + 2) * (jstar *
        (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + 𝔟 ^ (-bjExp))) +
          60 * Real.log 𝔪 * row_line_rate 𝔟 l (jstar + 1) ≤ Δ)
    (hob : ∀ d : RespData l, RootState d → OpNormLe (analyticQ d.G d.β) (1 / 4) →
      ∀ Δ : ℝ, Δ ≤ 1 / 2 → (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
      OpNormLe d.Vc (Cob * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)))
    (hCob : 0 ≤ Cob) (hCV : Cob * (1 + Real.log l) ≤ Cv * (1 + Real.log 𝔪))
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (hSL : ScalarLines (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i')
      (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m) (gridTime g i') m 𝔟 Δ) :
    RowLines (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i') 𝔟 (Real.log 𝔪) (B (gridTime g i')) Cv
      Δ := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := h.hc.trans_le h.hcY
  have hslo : dExp * Real.log 𝔟 ≤ gridTime g i' :=
    H.s0 ▸ stb_time_mono g ((H.mono.monotone (Nat.zero_le s)).trans hlo)
  obtain ⟨-, htime, hruns⟩ := TwRowNode_runPath H s i' hsj hlo hhi hlast hOrd
  have hRS := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω H.symm H.mono h.hγ h𝔪0 hY0 h.h𝔟 s i' hlo hhi
    ((hruns s le_rfl).1 i' hlo (le_min hhi le_rfl))
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · have hP := TwRowRows_path H (jstar + 1) (by omega) le_rfl le_rfl hτ (by push_cast; exact hτR)
      hJA (S₀ := (jstar : ℝ) * 𝔟 ^ (-(dExp / 150))) (fun x => by
        have h2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (jstar + 1 - 1)) =>
          (div_le_self (norm_nonneg _) (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)] :
            (1 : ℝ) ≤ t + 1)).trans (hpre (t + 1) (by omega) x)
        rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel] at h2)
      s i' hsj hlo hhi hlast hOrd x
    have hu1 : ‖((stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').Qd *ᵥ fun _ => 1) x‖ ≤
        row_line_Psi E 𝔪 γ 𝔟 ρ m g ℰ k ω s i' (jstar + 1) x := by
      unfold row_line_Psi row_line_u
      rw [Nat.add_sub_cancel]
      simpa using Finset.single_le_sum (f := fun t : ℕ =>
        ‖((stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1))
        (fun t _ => by positivity) (Finset.mem_range.2 (by omega : 0 < jstar))
    have hsN : (s : ℝ) + 1 ≤ N + 2 := by
      have : (s : ℝ) ≤ N := by exact_mod_cast hsj.trans H.jN
      linarith
    have h3 := mul_le_mul_of_nonneg_right hsN (by positivity : 0 ≤ (jstar : ℝ) *
      (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + 𝔟 ^ (-bjExp)))
    have h5 : gridTime g i' - gridTime g (k 0) ≤ 60 * Real.log 𝔪 := by
      linarith [htime i' le_rfl, stb_time_nonneg g (k 0)]
    have h4 := mul_le_mul_of_nonneg_right h5 (TwRowRows_rate_nonneg (l := l) h𝔟0 (jstar + 1))
    push_cast at hP
    rw [show ((jstar : ℝ) + 1 - 1) = jstar by ring] at hP
    linarith
  · have hX := TwRowFourth_path H hBs hBB h2976 h242 hcap
      hτ0 hτ100 hτ hsm hT0 hT2 hη0 hJoin hX0 hglob s i' hsj hlo hhi hlast
      hOrd
    refine rowBarrier_J_le _ fun a => ?_
    have h1 := hX a
    unfold TwRowFourth_X at h1
    rw [div_lt_one (hBs.trans_le (hBB _)), rowBarrier_w4_D _ hRS a] at h1
    exact h1.le
  · have hm : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').m = 𝔪 / m.im := by
      simp only [stageRunDataE, baseData]
    rw [hm]
    exact hBK _ hslo
  · obtain ⟨hν, -, -, hQ⟩ := hSL
    have hV := hob _ hRS (lateSteps_opNormLe_mono hQ (Real.rpow_nonneg h𝔟0.le _) h.hQ)
      Δ (h.hΔ.trans (by norm_num)) fun x => by
        have := abs_le.1 (rowNode_y hY0 hν x)
        constructor <;> linarith [this.1, this.2]
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact lateSteps_opNormLe_mono hV (mul_nonneg (mul_nonneg hCob
      (by linarith [Real.log_nonneg hl])) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hCV (Real.sqrt_nonneg _))

end

/-- The row lines of the ordinary bounds hold on `[s₀, 60 log u]` at the frame of the warm stage
(§17.4 [sub:warm-4], (17.9) [eq:W9]). -/
theorem edgeLines_row (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) : EdgeRowLine c C ϑ₁ CspF := by
  intro CP hCP
  refine ⟨2976 * CP ^ 2, by positivity, ?_⟩
  intro t2 ht2 hCPe hB₁ Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  obtain ⟨hCa, -, hBs, -, -⟩ := ht2
  have hB₀0 : 0 ≤ B₀ := by linarith
  have hL₀s : 1 ≤ t6.L₀s := by
    have h1 : 1 ≤ Real.log 16 := (Real.le_log_iff_exp_le (by norm_num)).2
      (by linarith [Real.exp_one_lt_d9])
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := ht6
    linarith
  set jstar : ℕ := max ⌈(Ab * (B₀ + 1) + 1) * 10 ^ 14⌉₊ 1 with hjstar
  have hj1 : 1 ≤ jstar := le_max_right _ _
  have hRdim : Ab * (B₀ + 1) + 1 ≤ ((jstar : ℝ) + 1) * (dExp / 10000) := by
    have h1 : (Ab * (B₀ + 1) + 1) * 10 ^ 14 ≤ (jstar : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ 1))
    rw [show dExp / 10000 = 1 / 10 ^ 14 by norm_num [dExp], mul_one_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨jstar, fun L₀ hL₀ Cs jmax _ _ => ?_⟩
  obtain ⟨Cob, hCob, hob⟩ := ord_basic
  obtain ⟨CPs, C₀s, ϑs, -, -, hϑs, hord⟩ :=
    edgeStart_ordinary c C ϑ₁ B₀ t2.Ca hc hC hϑ₁ hB₀0 hCa
  obtain ⟨u₁, hstartE⟩ := hord CPs t2.Bs Ab aρ C₀s ϑs le_rfl hBs hAb haρ le_rfl hϑs le_rfl
  refine ⟨Cob * (B₀ + 1), dExp / 400, by positivity, by norm_num [dExp], fun Cv ϑ h8 => ?_⟩
  obtain ⟨-, -, hCv, hϑ, hϑle⟩ := h8
  dsimp only at hCv hϑ hϑle
  obtain ⟨AgT, 𝔪T, hT⟩ := TwRowTests_steps c C Ab ϑ B₀ DS aρ L₀ t2.Bs jstar hc hC hAb hϑ hB₀0
    hDS.le haρ (by linarith) hBs
  obtain ⟨𝔪E, henv⟩ := TwRowNode_env c C Ab ϑ hc hC hAb hϑ
  obtain ⟨uC, hcaps⟩ := edgeCaps_clean c C Ab t2.Bs hc hC hAb hBs
  obtain ⟨Mb, hMb⟩ := eventually_atTop.1 ((rowLines_numeric hAb hB₀0 hBs hRdim).and
    ((rowLines_pow_small (e := dExp / 10000) (r := 1 / 242) (by norm_num [dExp]) (by norm_num)).and
      (eventually_ge_atTop 1)))
  obtain ⟨M9, hM9⟩ := eventually_atTop.1
    (rowLines_pow_small (e := 0.9) (r := 1 / 8) (by norm_num) (by norm_num))
  obtain ⟨hC₁, hA₁⟩ := edgeRow_CA (jstar + 1)
  set C₁ := edgeRow_C₁ (jstar + 1) with hC₁def
  set A₁ := edgeRow_A₁ (jstar + 1) with hA₁def
  set K : ℝ := TwRowNode_K c with hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (TwRowNode_one_le_K hc)
  refine ⟨max AgT (4 * (A₁ + aρ + 40)), max (max (max 𝔪T 𝔪E) (max uC u₁))
    (max (max M9 ((max Mb 1) ^ Ab)) (max (max (8000 / 3 * K ^ 18 + 1) (2 * C₁ * K ^ A₁ + 1))
      (max ((jstar : ℝ) + 1) 100))), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam ρ s₀ Λ Start
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪T, h𝔪E⟩, h𝔪C, h𝔪u⟩, ⟨h𝔪9, h𝔪b⟩, ⟨h18, hAK⟩, h𝔪j, h𝔪100⟩ := h𝔪
  have hAgT : AgT ≤ max AgT (4 * (A₁ + aρ + 40)) := le_max_left _ _
  have h := henv B₀ L₀ _ 𝔪 γ 𝔟 l E m n g N k h𝔪E hf
  obtain ⟨-, hclean, hmesh, hk⟩ := hf
  have hcapH := (hcaps B₀ 𝔪 γ 𝔟 h𝔪C l E m hclean).1
  set B : ℝ → ℝ := twBflat t2.Bs 𝔪 𝔟 s₀ with hB
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ0 : 0 < γ := h.hγ
  have hY0 : 0 < m.im := h.hc.trans_le h.hcY
  have hBB : ∀ s, t2.Bs ≤ B s := fun s => by
    have : 0 ≤ 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s ^ 4 := by unfold twA; positivity
    rw [hB]; unfold twBflat; linarith
  refine ⟨TwRowTests_set E 𝔪 γ 𝔟 aρ CP Cv (𝔟 ^ (-ϑ)) B jstar m g k,
    hT _ 𝔪 γ 𝔟 hAgT h𝔪T l E m n Ωs P g N k
      ⟨hAb, hclean, hmesh, hk⟩ CP Cv Cc B hBB, ?_⟩
  intro ℰ hℰ A B' cx d₀ c₀ ω j hj hst hts hjn
  have hs := hℰ.1.1
  -- the sizes of the side and of the mesh
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)) 2
  have h64 : 𝔪 ^ 64 ≤ L := by
    calc 𝔪 ^ 64 = 𝔪 ^ 63 * 𝔪 := pow_succ _ _
      _ ≤ γ * L * 𝔪 := mul_le_mul_of_nonneg_right h.hl h𝔪0.le
      _ = (γ * 𝔪) * L := by ring
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right h.hγ𝔪 hL0.le
      _ = L := one_mul _
  have h𝔪2L : 𝔪 ^ 2 ≤ L := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans h64
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans h𝔪2L
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have h𝔟2 : 𝔟 ≤ 𝔪 ^ 2 := by
    obtain ⟨-, -, -, h2, -⟩ := hclean.base
    refine h2.trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) h𝔪0.le
  have h𝔟L : 𝔟 ≤ L := h𝔟2.trans h𝔪2L
  have hmesh4 : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40))) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_right _ _)))
  have hsteps := rowNode_steps g ω h𝔪1 hγ0 h.hγ𝔪 hL1 hK0 (by linarith : 0 < C₁) hA₁ haρ
    (by linarith) (by linarith) hmesh4
  have hk0n : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hk.2.2.1
  have hNT : (N : ℝ) ≤ 60 * Real.log 𝔪 := by
    have h1 := rowNode_stages g k (hL₀s.trans hL₀) hk.2.2.2.2 N le_rfl
    have h3 : gridTime g (k N) = 60 * Real.log 𝔪 := hk.2.2.2.1
    linarith [stb_time_nonneg g (k 0)]
  -- the start
  have hclean0 := (edgeStart_node hk0n hst).1 (k 0) le_rfl
  have hroot0 := hclean0.1
  have hpre : ∀ q, 1 ≤ q → ∀ x,
      ‖((stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)) := by
    intro q hq x
    rw [(edgeStart_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω).1]
    refine (hclean0.2.2.1 q hq x).trans ?_
    rw [Real.rpow_neg h𝔪0.le, Real.rpow_neg h𝔟0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos h𝔟0 _) ?_
    refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 (by norm_num [dExp])).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])
  have hJ0 : (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).J 0 ≤
      𝔪 ^ (-(0.9 : ℝ)) * twBflat t2.Bs 𝔪 𝔟 s₀ s₀ :=
    (hstartE 𝔪 γ 𝔟 h𝔪u l E m hclean n Ωs g k hk0n hks t6.aS t6.bS
      (CspF Ab B₀ DS aρ t6.aS t6.bS CF jmax) jmax ↑Fam ω hst ℰ).2
  obtain ⟨hρ0, hρV⟩ := TwRowNode_rho (l := l) hc haρ (by linarith)
  have H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C (𝔟 ^ (-ϑ)) Ab B₀ CP Cv C₁ A₁ B jstar m g ℰ k ω N j :=
    { env := h, symm := hs, mono := hk.1, jN := hj, kN := hk.2.1, s0 := hks, sw := hk.2.2.2.1
      hρ := hρ0, hρV := hρV, root0 := hroot0, tests := fun r hr => hts r hr
      jump := fun r hr => (hjn r hr).1.1
      stepB := fun i hi hd => (hsteps i hi hd).1
      stepT := fun i hi hd => (hsteps i hi hd).2
      bL := h𝔟L, NT := hNT }
  -- the mesh and the numbers
  have hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ g.mesh := fun i _ =>
    (typicalImproveSteps_time g i).2.2.2.1
  have hτ0 : 0 ≤ g.mesh :=
    (typicalImproveSteps_time g 0).2.2.1.trans (typicalImproveSteps_time g 0).2.2.2.1
  have hτL : g.mesh ≤ L ^ (-(1 : ℝ)) :=
    hmesh4.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hτ𝔪 : g.mesh * 𝔪 ≤ 1 := by
    rw [Real.rpow_neg_one] at hτL
    exact (mul_le_mul hτL h𝔪L h𝔪0.le (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  have hτ100 : g.mesh ≤ 1 / 100 := by nlinarith
  have hτR : g.mesh * ((jstar : ℝ) + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h𝔪j hτ0).trans hτ𝔪
  obtain ⟨-, -, hT0, hLβ⟩ := rowNode_beta h𝔟1 h𝔟L
  have hMb𝔟 : Mb ≤ 𝔟 := by
    by_contra hcon
    have h1 := Real.rpow_lt_rpow h𝔟0.le ((not_le.1 hcon).trans_le (le_max_left Mb 1))
      (by linarith : 0 < Ab)
    linarith [h.h𝔪𝔟]
  obtain ⟨hnum, h242, -⟩ := hMb 𝔟 hMb𝔟
  obtain ⟨hrow, hsm, hglob, hT2⟩ := hnum l 𝔪 ϑ g.mesh N h𝔪1 h.h𝔪𝔟 h.hlB h𝔟L hNT hτ0
    (hτL.trans ((hLβ _ le_rfl).trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le
      (by norm_num [dExp])))) hϑle
  -- the start of the barrier
  have hRS0 : RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) :=
    rowBarrier_preRS hs hk.1 hγ0 h𝔪0 hY0 h𝔟1 0
      (by rw [(edgeStart_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω).2]; exact hroot0)
  have hX0 : ∀ x, wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).mass
      (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤ 1 / 8 * B (gridTime g (k 0)) := by
    intro x
    rw [rowBarrier_w4_D _ hRS0 x, hks]
    have h1 := le_ciSup (f := fun a => ∑ b, (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).mass b *
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).rho a b ^ (2 * 0) *
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).D a b ^ 2) (Finite.bddAbove_range _) x
    have h3 := mul_le_mul_of_nonneg_right (hM9 𝔪 h𝔪9) (hBs.le.trans (hBB s₀))
    refine le_trans ?_ (hJ0.trans h3)
    simpa [RespData.J] using h1
  -- the joins
  have hmass : ∀ i a, 0 ≤ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).mass a := fun i a => by
    have hh : 0 ≤ m.im ^ 2 * remVar γ (gridTime g i) / (𝔪 / m.im) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hγ0.le (Real.exp_pos _).le))
        (div_nonneg h𝔪0.le hY0.le)
    unfold stageDataE
    split_ifs <;> exact mul_nonneg hh (sq_nonneg _)
  have hsk : ∀ r, dExp * Real.log 𝔟 ≤ gridTime g (k r) := fun r =>
    hks ▸ stb_time_mono g (hk.1.monotone (Nat.zero_le r))
  have hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).mass
      (Stage.colY (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) x -
        Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 * B (gridTime g (k r)) := by
    intro r hr x
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hmass (k r) a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
      ((hjn r hr).2 x).2 4
    have h2 := (hcapH.2.1 _ (hsk r)).2.1
    refine (h1.trans_eq ?_).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have e : (𝔟 ^ (-bjExp)) ^ 4 = (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 * 𝔟 ^ (-bjExp) := by
      rw [← Real.rpow_mul_natCast h𝔟0.le, ← Real.rpow_mul_natCast h𝔟0.le, ← Real.rpow_add h𝔟0]
      exact congrArg (fun t : ℝ => 𝔟 ^ t) (by push_cast; ring)
    rw [mul_pow, e]
    ring
  have hCV : Cob * (1 + Real.log l) ≤ Cv * (1 + Real.log 𝔪) := by
    have h1 := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)) h.hlB
    rw [Real.log_rpow h𝔪0] at h1
    refine (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log l ≤ (B₀ + 1) * (1 + Real.log 𝔪))
      hCob.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCv (by linarith [Real.log_nonneg h𝔪1])
  have hcore := rowLines_core H hj1 hBs hBB hB₁ h242 (fun s t hs hst => (hcapH.1 s t hs hst).2.2)
    (fun s hs => (hcapH.2.1 s hs).2.2.2) hτ0 hτ100 hτ hτR hsm hT0 hT2 (Real.rpow_nonneg h𝔟0.le _)
    hJoin hX0 hglob (fun r hr => jumpActive'_jumpActive (hjn r hr).1.2.1) hpre hrow
    (fun d hd hQ Δ hΔ hy => (hob l d hd hQ Δ hΔ hy).2) hCob.le hCV
  refine ⟨fun i hi hik hOrd _ hSL => ?_, fun j' hj'1 hj'2 hOrd _ hSL => ?_⟩
  · set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks' : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1)
          (k := s + 1) (by omega) (by omega))
      · rw [h']
        exact lt_of_le_of_lt hik (hk.1 (Nat.lt_succ_self _))
    have e := stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk.1 ω s i hks' hlt
    have hres := hcore s i hsj hks' hlt.le (fun h' => le_antisymm (h' ▸ hik) hks')
      (fun i' h1 h2 => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1
        (hCPe ▸ (hOrd i' h1 h2).1)).1) (by rw [e]; exact hSL)
    rw [e] at hres
    exact hres
  · obtain ⟨s, rfl⟩ : ∃ s, j' = s + 1 := ⟨j' - 1, by omega⟩
    have e := stageRunDataE_eq_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω s
    have hres := hcore s (k (s + 1)) (by omega) (hk.1.monotone (Nat.le_succ s)) le_rfl
      (fun h' => absurd h' (by omega)) (fun i' h1 h2 => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1
        (hCPe ▸ (hOrd i' h1 h2).1)).1) (by rw [e]; exact hSL)
    rw [e] at hres
    exact hres

end AndersonEdge
