module

public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.RowTestsE
public import Anderson2D.Stage.RowClean
public import Anderson2D.Stage.RowNode
public import Anderson2D.Stage.RowBarrier

/-!
# The row step of a stage

The row lines of (14.2) [wa:ordinary] at every node of a stage and at the incoming state of the
next join, over per-join cell families with causal row tests, on the start event with the clean
tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The rows `𝒬^q1` at a node of a stage -/

/-- The coefficients `C_j` of (14.6) [wa:triangular] (`wa_triangular_coeff'`). -/
def row_line_Cj : ℕ → ℝ := wa_triangular_coeff'.choose

/-- The row `(𝒬^q1)_x` of the run of stage `r` at the node `i`. -/
def row_line_u {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i q : ℕ) (x : Site l) : ℂ :=
  ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).Qd ^ q *ᵥ fun _ => 1) x

/-- The primitive and the second-order term of the row `q` at the node `i` of stage `r`. -/
def row_line_noise {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i q : ℕ) (x : Site l) : ℂ :=
  gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1))) ω i (i + 1) x x +
    ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i) (gridX g (1 / 𝔪) i ω) x x *ᵥ
          fun y => ((drawAt ω i y : ℝ) : ℂ)) -
        (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) i) (gridX g (1 / 𝔪) i ω) x x).trace)

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

open Filter Topology in
/-- One node of the run of stage `r` for the row `q ≥ 1` (14.6) [wa:triangular]:
`u_q(i+1) − u_q(i) − τ_i q(u_{q+1}(i) − u_q(i)) − (primitive + second-order term)` is at most
`τ_i(C_q(1 + log l)𝔟^{−d/36} + (l²)^{−3})`. -/
theorem row_line_node {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1)) (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i)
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
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  set X : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => diagonal (d.Qd ^ q *ᵥ fun _ => 1) with hXdef
  have hX : X ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hqJ, rfl⟩))))
  have hn := rowNode_node H r i hri hir hin ht hord hdraw X hX x x
  obtain ⟨hst, hbd, hstep, -, -, hQ, hy, hε, hε0, -⟩ :=
    rowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir ht hord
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
  have hW := (hwa l H0 E (1 / 𝔪) m.im ν (stepTestBound_U V ρ p) p hRS hγ hY hbr.1 hbr.2.1
    hbr.2.2 hpU hQ' hy' hε1 q hq1).1 x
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


/-- The weighted sum `Ψ = ∑_{1 ≤ q < R} |u_q|/q` of the rows `1 ≤ q < R` of the run of stage `r`
at the node `i`. -/
def row_line_Psi {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i R : ℕ) (x : Site l) : ℝ :=
  ∑ t ∈ Finset.range (R - 1), ‖row_line_u E 𝔪 𝔟 ρ m g ℰ k ω r i (t + 1) x‖ / (t + 1)

/-- The error rate of the rows along a stage: the top row `T = 3l𝔟^{−Rd/10⁴}`, twice the
tolerances for each row, and the coefficients `C_q(1 + log l)𝔟^{−d/36} + (l²)^{−3}` of the rows
`1 ≤ q < R`. -/
def row_line_rate (𝔟 : ℝ) (l R : ℕ) : ℝ :=
  3 * l * (𝔟 ^ (-(dExp / 10000))) ^ R +
    2 * R * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
    ∑ t ∈ Finset.range (R - 1),
      (row_line_Cj (t + 1) * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)))

/-- The diagonal of the row `q` belongs to the row observables for `q ≤ j_* + 1`. -/
theorem row_line_mem (𝔪 Bs 𝔟 : ℝ) (m : ℂ) (jstar q : ℕ) (hq : q ≤ jstar + 1) :
    (fun (_ : RespData l) (d : RespData l) => diagonal (d.Qd ^ q *ᵥ fun _ => 1)) ∈
      rowObs' (l := l) 𝔪 Bs 𝔟 m jstar :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 (by omega), rfl⟩)

/-- The rows along the run of stage `r` (14.6) [wa:triangular] with the row tests: on the nodes
`k_r ≤ e' ≤ e` before the stop, `Ψ(e') ≤ Ψ(k_r) + (s_{e'} − s_{k_r})·rate + (R − 1)σ`,
`σ = 𝔟^{−d/200} + (l²)^{−4}`. -/
theorem row_line_stage {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (R : ℕ) (hR : 2 ≤ R) (hRJ : R ≤ J) (hRj : R ≤ jstar + 1) {τm : ℝ}
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * R ≤ 1)
    (r e : ℕ) (hr : r ≤ j) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (heb : e - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r)
    (ht : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : ∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) (x : Site l)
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
  have heb' : e ≤ k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by omega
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
        (hprimT _ (row_line_mem 𝔪 Bs 𝔟 m jstar q hq) (k r) i le_rfl hi1 hb)
    · exact hchaosT _ (row_line_mem 𝔪 Bs 𝔟 m jstar q hq) (k r) i le_rfl hi1 hb x x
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
    have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)
        (gridTime g i) := by
      rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.2
    obtain ⟨-, -, -, -, -, -, hy, -, -, -⟩ :=
      rowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir hti hordi
    have htop : ‖u i R‖ ≤ Tt :=
      rowClean_pow_dim _ (Real.rpow_nonneg h𝔟0.le _) hO.2.2.2.1 hy R x
    -- the rows
    set A : ℕ → ℝ := fun q => if q < R then ‖v q i‖ else Tt with hA
    have hq : ∀ t ∈ Finset.range (R - 1), ‖v (t + 1) (i + 1)‖ / (t + 1) ≤
        ‖v (t + 1) i‖ / (t + 1) + τ * (A (t + 1 + 1) - A (t + 1)) + τ * (2 * σ + κ (t + 1)) := by
      intro t ht'
      have htR : t + 1 < R := by have := Finset.mem_range.1 ht'; omega
      have hq1 : (1 : ℕ) ≤ t + 1 := by omega
      have hN := row_line_node H r i hri hir hin hti hordi hdi (t + 1) hq1 (by omega) x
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
private theorem row_line_powDiff (d d' : RespData l) {t₁ : ℝ}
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
theorem row_line_join {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs C₁ A₁ : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs C₁ A₁ jstar m g ℰ k ω N j)
    (r : ℕ) (hr : r ≤ j + 1) (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome) {ξ : ℝ}
    (hJA : JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ξ) (R : ℕ) (hR : 1 ≤ R) (x : Site l) :
    row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x ≤
      (∑ t ∈ Finset.range (R - 1),
        ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1)) +
      (R - 1) * ξ := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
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
    have h2 := row_line_powDiff d d' hd'1 hdpow hQ (t + 1) x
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


/-- The rows along a path of stages (14.6) [wa:triangular]: from a start bound `Ψ(Pre₀) ≤ S₀`,
at every node `i'` of stage `s ≤ j + 1` before the stops,
`Ψ(i') ≤ S₀ + (s + 1)(R − 1)(σ + ξ) + (s_{i'} − s_{k₀})·rate`. -/
theorem row_line_path {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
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
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (x : Site l) :
    row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω s i' R x ≤
      S₀ + ((s : ℝ) + 1) * ((R - 1) * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ξ)) +
        (gridTime g i' - gridTime g (k 0)) * row_line_rate 𝔟 l R := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hin', htime, hruns⟩ := rowNode_runPath H s i' hsj hlo hhi hlast hOrd
  set σ := 𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hσ
  set rate := row_line_rate 𝔟 l R with hrate
  set inc := ((R : ℝ) - 1) * (σ + ξ) with hinc
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hrate0 : 0 ≤ rate := by
    have h1 : 0 ≤ (3 : ℝ) * l * (𝔟 ^ (-(dExp / 10000))) ^ R := by positivity
    have h2 : 0 ≤ 2 * (R : ℝ) * σ := by positivity
    have h3 : 0 ≤ ∑ t ∈ Finset.range (R - 1),
        (row_line_Cj (t + 1) * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) +
          ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) :=
      Finset.sum_nonneg fun t _ => add_nonneg (mul_nonneg (mul_nonneg
        (wa_triangular_coeff'.choose_spec.1 (t + 1)).le (by linarith [Real.log_nonneg hl]))
        (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg (by positivity) _)
    simp only [hrate, row_line_rate]
    linarith
  have hσ0 : 0 ≤ σ := add_nonneg (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg (by positivity) _)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hstage : ∀ r ≤ s, r ≤ j → ∀ e', k r ≤ e' → e' ≤ min (k (r + 1)) i' →
      row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r e' R x ≤ row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x +
        (gridTime g e' - gridTime g (k r)) * rate + (R - 1) * σ := by
    intro r hrs hrj e' he1 he2
    obtain ⟨-, hord, hstop⟩ := hruns r hrs
    have hkr : k r ≤ i' := (H.mono.monotone hrs).trans hlo
    exact row_line_stage H R hR hRJ hRj hτ hτR r (min (k (r + 1)) i') hrj
      (le_min (H.mono.monotone (Nat.le_succ r)) hkr) (min_le_left _ _)
      ((min_le_right _ _).trans hin') hstop (fun i hi => htime i (hi.trans (min_le_right _ _)))
      hord x e' he1 he2
  have hU : ∀ r ≤ s, row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω r (k r) R x ≤
      S₀ + ((r : ℝ) + 1) * inc - (R - 1) * σ + (gridTime g (k r) - gridTime g (k 0)) * rate := by
    intro r
    induction r with
    | zero =>
      intro _
      have h1 := row_line_join H 0 (Nat.zero_le _) H.root0 (hJA 0 (Nat.zero_le _)) R (by omega) x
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
      have hj := row_line_join H (r + 1) (by omega) hroot (hJA (r + 1) (by omega)) R (by omega) x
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


/-- The error rate of the rows is nonnegative. -/
private theorem row_line_rate_nonneg {𝔟 : ℝ} (h𝔟 : 0 < 𝔟) (R : ℕ) : 0 ≤ row_line_rate 𝔟 l R := by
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

/-- `‖M‖ ≤ t` and `t ≤ t'` give `‖M‖ ≤ t'` for `t ≥ 0`. -/
private theorem row_line_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The mass scale of every state of the run of a stage is `K = 𝔪/Y`. -/
private theorem row_line_m {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (h𝔪 : 0 < 𝔪) (r i : ℕ) :
    (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im := by
  change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
  field_simp


/-! ### The sizes of the errors -/

/-- `K(1 + log x)²x^{−2e} ≤ x^{−e}` for large `x`. -/
private theorem row_line_small (K e : ℝ) (hK : 0 ≤ K) (he : 0 < e) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → K * (1 + Real.log x) ^ 2 * x ^ (-(2 * e)) ≤ x ^ (-e) := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := max 1 (Real.sqrt K))
    (e := e / 2) zero_le_one zero_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))
    (by linarith)
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hM1.trans hx
  have hx0 : 0 < x := by linarith
  have h1 := hM x hx
  rw [one_mul] at h1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  set c : ℝ := max 1 (Real.sqrt K) with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc : K ≤ c ^ 2 := by
    calc K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h2 : c * (1 + Real.log x) ≤ x ^ (e / 2) := by
    rw [le_div_iff₀ hc0] at h1
    linarith
  have h3 : K * (1 + Real.log x) ^ 2 ≤ x ^ e := by
    have h4 : (c * (1 + Real.log x)) ^ 2 ≤ (x ^ (e / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le (by linarith)) h2 2
    have h5 : (x ^ (e / 2)) ^ 2 = x ^ e := by
      rw [sq, ← Real.rpow_add hx0]
      ring_nf
    rw [h5, mul_pow] at h4
    exact (mul_le_mul_of_nonneg_right hKc (sq_nonneg _)).trans h4
  refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [← Real.rpow_add hx0]
  congr 1
  ring

/-- `x^{−e} ≤ c` for large `x`. -/
private theorem row_line_pow_small (e c : ℝ) (he : 0 < e) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → x ^ (-e) ≤ c := by
  refine ⟨max 1 (c ^ (-(1 / e))), le_max_left _ _, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
  have h1 : c ^ (-(1 / e)) ≤ x := (le_max_right _ _).trans hx
  have h2 : x ^ (-e) ≤ (c ^ (-(1 / e))) ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hc _) h1 (by linarith)
  refine h2.trans (le_of_eq ?_)
  rw [← Real.rpow_mul hc.le]
  have : -(1 / e) * -e = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- `x^{−e} ≤ x^{−e'}` for `x ≥ 1` and `e' ≤ e`. -/
private theorem row_line_rpow_le {x e e' : ℝ} (hx : 1 ≤ x) (h : e' ≤ e) : x ^ (-e) ≤ x ^ (-e') :=
  Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-! ### The start of the barrier -/

/-- The start event gives `J₀/K` of the state before the first join: `J₀/K ≤ C_ae^{−s}/Y²` for
`s ≤ s₁ = 3 log Y` and `J₀/K ≤ B_c/K + 4Y^{−4}e^{−(s−s₁)/4}` for `s ≥ s₁` ((13.4) of
Proposition 7 [cl:out]), at `s = s_{k₀}`. -/
private theorem row_line_startJ {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk0 : k 0 ≤ n)
    (hst : ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0)) :
    (gridTime g (k 0) ≤ 3 * Real.log m.im →
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).J 0 / (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).m ≤
        Ca * Real.exp (-gridTime g (k 0)) / m.im ^ 2) ∧
    (3 * Real.log m.im ≤ gridTime g (k 0) →
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).J 0 / (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).m ≤
        envPlus Bc (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).m m.im (3 * Real.log m.im)
          (gridTime g (k 0))) := by
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  have hst' : truncSpace (k 0) ω ∈
      ClGood' (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 ρ Ca Cs Bc m (truncNodes g (k 0)) ∩
        startTests E 𝔪 𝔟 ρ jmax m (truncNodes g (k 0)) := hst
  have hLG := hst'.1.1.1 (k 0) hmin
  obtain ⟨-, -, -, -, -, -, hJ1, hJ2⟩ := hLG
  dsimp only at hJ1 hJ2
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin, trunc_X g (k 0) (1 / 𝔪) ω (k 0) hmin,
    trunc_time g (k 0) (k 0) hmin] at hJ1 hJ2
  have hPre0 : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 =
      clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) := by
    have e : stageBaseE (l := l) m.im ℰ ω 0 = hopping l := by
      simp [stageBaseE]
    change baseData (stageBaseE m.im ℰ ω 0) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) = _
    rw [e]
    rfl
  rw [hPre0]
  exact ⟨fun h => (hJ1 h).1, fun h => (hJ2 h).1⟩


/-- The start of the barrier from (13.4) at `s₀ = d log 𝔟`: if `J₀/K` obeys the two ranges of
`row_line_startJ`, `Y ≥ 1`, `8C_a𝔟^{−9d/10} ≤ 1`, `16B_c ≤ K𝔟^{−d/10}` and `64𝔟^{−3d/20} ≤ 1`,
then `J₀ ≤ B(s₀)/8`. -/
private theorem row_line_startB {J K Y 𝔟 Bs Ca Bc : ℝ} (hK : 0 < K) (hY : 1 ≤ Y) (h𝔟 : 1 < 𝔟)
    (hBs : 0 ≤ Bs)
    (h1 : dExp * Real.log 𝔟 ≤ 3 * Real.log Y → J / K ≤ Ca * Real.exp (-(dExp * Real.log 𝔟)) / Y ^ 2)
    (h2 : 3 * Real.log Y ≤ dExp * Real.log 𝔟 →
      J / K ≤ envPlus Bc K Y (3 * Real.log Y) (dExp * Real.log 𝔟))
    (hCa : 8 * Ca * 𝔟 ^ (-(9 * dExp / 10)) ≤ 1) (hBc : 16 * Bc ≤ K * 𝔟 ^ (-(dExp / 10)))
    (h64 : 64 * 𝔟 ^ (-(3 * dExp / 20)) ≤ 1) (hCa0 : 0 < Ca) :
    J ≤ 1 / 8 * capB Bs K 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY0 : 0 < Y := by linarith
  set lb := Real.log 𝔟 with hlb
  have hlb0 : 0 < lb := Real.log_pos h𝔟
  have hr : ∀ e : ℝ, 𝔟 ^ (-e) = Real.exp (-(e * lb)) := fun e => by
    rw [Real.rpow_def_of_pos h𝔟0, hlb]; ring_nf
  have hcap : K * Real.exp (-(dExp / 10 * lb)) ≤ capB Bs K 𝔟 (dExp * lb) (dExp * lb) := by
    unfold capB
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, hr]
    have : 0 ≤ 𝔟 ^ (-bjExp) * capA K 𝔟 (dExp * lb) (dExp * lb) ^ 4 :=
      mul_nonneg (Real.rpow_nonneg h𝔟0.le _) (by
        unfold capA
        have := Real.rpow_nonneg h𝔟0.le aExp
        have := Real.rpow_nonneg hK.le (1 / 4 : ℝ)
        have := Real.rpow_nonneg h𝔟0.le (-(dExp / 1000))
        positivity)
    linarith
  rw [hr] at hCa hBc h64
  have hd : 0 < dExp := by norm_num [dExp]
  have hJ : J = J / K * K := by field_simp
  rcases le_total (dExp * lb) (3 * Real.log Y) with hc | hc
  · have h := h1 hc
    have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have h3 : Ca * Real.exp (-(dExp * lb)) / Y ^ 2 ≤ Ca * Real.exp (-(dExp * lb)) :=
      div_le_self (by positivity) hY2
    have e : Real.exp (-(dExp * lb)) =
        Real.exp (-(9 * dExp / 10 * lb)) * Real.exp (-(dExp / 10 * lb)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Ca * Real.exp (-(dExp * lb)) ≤ 1 / 8 * Real.exp (-(dExp / 10 * lb)) := by
      rw [e]
      have := Real.exp_pos (-(dExp / 10 * lb))
      nlinarith
    rw [hJ]
    have h5 := mul_le_mul_of_nonneg_right (h.trans (h3.trans h4)) hK.le
    nlinarith
  · have h := h2 hc
    unfold envPlus at h
    have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
    have hY4 : Y ^ (-4 : ℝ) = Real.exp (-(4 * Real.log Y)) := by
      rw [Real.rpow_def_of_pos hY0]; ring_nf
    have e : Y ^ (-4 : ℝ) * Real.exp (-(dExp * lb - 3 * Real.log Y) / 4) =
        Real.exp (-(13 / 4 * Real.log Y)) * Real.exp (-(dExp / 4 * lb)) := by
      rw [hY4, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h3 : Real.exp (-(13 / 4 * Real.log Y)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 : Real.exp (-(dExp / 4 * lb)) =
        Real.exp (-(3 * dExp / 20 * lb)) * Real.exp (-(dExp / 10 * lb)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : 4 * Real.exp (-(dExp / 4 * lb)) ≤ 1 / 16 * Real.exp (-(dExp / 10 * lb)) := by
      rw [e2]
      have := Real.exp_pos (-(dExp / 10 * lb))
      nlinarith
    have h5 : J / K * K ≤ Bc + 4 * K * Real.exp (-(dExp / 4 * lb)) := by
      have h8 := mul_le_mul_of_nonneg_right h hK.le
      have e3 : (Bc / K + 4 * Y ^ (-4 : ℝ) * Real.exp (-(dExp * lb - 3 * Real.log Y) / 4)) * K =
          Bc + 4 * K * (Y ^ (-4 : ℝ) * Real.exp (-(dExp * lb - 3 * Real.log Y) / 4)) := by
        field_simp
      rw [e3, e] at h8
      have h6 : Real.exp (-(13 / 4 * Real.log Y)) * Real.exp (-(dExp / 4 * lb)) ≤
          Real.exp (-(dExp / 4 * lb)) := by
        have := Real.exp_pos (-(dExp / 4 * lb))
        nlinarith
      have h9 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ 4 * K)
      linarith
    rw [hJ]
    have h7 := mul_le_mul_of_nonneg_left h4 hK.le
    nlinarith


/-- The arithmetic of the row budget: with every small quantity at most `u`, `log 𝔪 ≤ aλ`,
`log l ≤ abλ` and `N ≤ 60 log 𝔪`, the row budget is at most `K_eλ²u`. -/
private theorem row_line_arith_row {u lam a b j R Cs Lm Ll Nn ξ p150 p200 p36 L3 L4 top : ℝ}
    (hu : 0 ≤ u) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hR : 0 ≤ R) (hCs : 0 ≤ Cs)
    (hLm : Lm ≤ a * lam) (hLl0 : 0 ≤ Ll) (hLl : Ll ≤ a * b * lam) (hN : Nn ≤ 60 * Lm)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ u) (h150' : p150 ≤ u) (h200 : 0 ≤ p200)
    (h200' : p200 ≤ u) (h36 : 0 ≤ p36) (h36' : p36 ≤ u) (hL3 : 0 ≤ L3) (hL3' : L3 ≤ u)
    (hL4 : 0 ≤ L4) (hL4' : L4 ≤ u) (htop0 : 0 ≤ top) (htop : top ≤ 3 * u) :
    j * p150 + (Nn + 2) * (j * (p200 + L4 + ξ)) +
        60 * Lm * (top + 2 * R * (p200 + L4) + (Cs * (1 + Ll) * p36 + j * L3)) ≤
      (j + 3 * j * (60 * a + 2) + 60 * a * (3 + 4 * R + Cs * (1 + a * b) + j)) * lam ^ 2 * u := by
  have hl0 : 0 ≤ lam := by linarith
  have hl2 : lam ≤ lam ^ 2 := by nlinarith
  have hlu : u ≤ lam * u := le_mul_of_one_le_left hu hlam
  have hl2u : lam * u ≤ lam ^ 2 * u := mul_le_mul_of_nonneg_right hl2 hu
  have e1 : j * p150 ≤ j * (lam ^ 2 * u) :=
    mul_le_mul_of_nonneg_left (h150'.trans (hlu.trans hl2u)) hj
  have hN2 : Nn + 2 ≤ (60 * a + 2) * lam := by
    have : a * lam * 60 = 60 * (a * lam) := by ring
    nlinarith
  have hs3 : j * (p200 + L4 + ξ) ≤ j * (3 * u) :=
    mul_le_mul_of_nonneg_left (by linarith) hj
  have e2 : (Nn + 2) * (j * (p200 + L4 + ξ)) ≤ (60 * a + 2) * lam * (j * (3 * u)) :=
    mul_le_mul hN2 hs3 (by positivity) (by positivity)
  have e2' : (60 * a + 2) * lam * (j * (3 * u)) = 3 * j * (60 * a + 2) * (lam * u) := by ring
  have e2'' : 3 * j * (60 * a + 2) * (lam * u) ≤ 3 * j * (60 * a + 2) * (lam ^ 2 * u) :=
    mul_le_mul_of_nonneg_left hl2u (by positivity)
  have h1 : 2 * R * (p200 + L4) ≤ 2 * R * (2 * u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 1 + Ll ≤ (1 + a * b) * lam := by
    have : (1 + a * b) * lam = lam + a * b * lam := by ring
    linarith
  have h2 : (1 + Ll) * p36 ≤ (1 + a * b) * lam * u :=
    mul_le_mul h3 h36' h36 (by positivity)
  have h5 : Cs * ((1 + Ll) * p36) ≤ Cs * ((1 + a * b) * lam * u) :=
    mul_le_mul_of_nonneg_left h2 hCs
  have h6 : j * L3 ≤ j * u := mul_le_mul_of_nonneg_left hL3' hj
  have h7 : (3 + 4 * R + j) * u ≤ (3 + 4 * R + j) * (lam * u) :=
    mul_le_mul_of_nonneg_left hlu (by positivity)
  have hrate : top + 2 * R * (p200 + L4) + (Cs * (1 + Ll) * p36 + j * L3) ≤
      (3 + 4 * R + Cs * (1 + a * b) + j) * lam * u := by
    have q1 : Cs * (1 + Ll) * p36 = Cs * ((1 + Ll) * p36) := by ring
    have q2 : (3 + 4 * R + Cs * (1 + a * b) + j) * lam * u =
        (3 + 4 * R + j) * (lam * u) + Cs * ((1 + a * b) * lam * u) := by ring
    have q3 : 2 * R * (2 * u) = 4 * R * u := by ring
    have q4 : (3 + 4 * R + j) * u = 3 * u + 4 * R * u + j * u := by ring
    linarith
  have hrate0 : 0 ≤ top + 2 * R * (p200 + L4) + (Cs * (1 + Ll) * p36 + j * L3) := by positivity
  have e3 : 60 * Lm * (top + 2 * R * (p200 + L4) + (Cs * (1 + Ll) * p36 + j * L3)) ≤
      60 * a * lam * ((3 + 4 * R + Cs * (1 + a * b) + j) * lam * u) :=
    mul_le_mul (by linarith) hrate hrate0 (by positivity)
  have e3' : 60 * a * lam * ((3 + 4 * R + Cs * (1 + a * b) + j) * lam * u) =
      60 * a * (3 + 4 * R + Cs * (1 + a * b) + j) * (lam ^ 2 * u) := by ring
  have e4 : (j + 3 * j * (60 * a + 2) + 60 * a * (3 + 4 * R + Cs * (1 + a * b) + j)) * lam ^ 2 * u
      = j * (lam ^ 2 * u) + 3 * j * (60 * a + 2) * (lam ^ 2 * u) +
        60 * a * (3 + 4 * R + Cs * (1 + a * b) + j) * (lam ^ 2 * u) := by ring
  linarith

/-- The arithmetic of the node smallness: `K₂(1 + log 𝔪)²𝔟^{−d/36} + 𝔟^{−d/200} + (l²)^{−4} +
(l²)^{−3}/B_* ≤ K_bλ²u`. -/
private theorem row_line_arith_sm {u lam a K₂ Bs Lm p200 p36 L3 L4 : ℝ}
    (hu : 0 ≤ u) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hK₂ : 0 ≤ K₂) (hBs : 0 < Bs)
    (hLm0 : 0 ≤ Lm) (hLm : Lm ≤ a * lam) (h200' : p200 ≤ u) (h36 : 0 ≤ p36) (h36' : p36 ≤ u)
    (hL3' : L3 ≤ u) (hL4' : L4 ≤ u) :
    K₂ * (1 + Lm) ^ 2 * p36 + p200 + L4 + L3 / Bs ≤
      (K₂ * (1 + a) ^ 2 + 2 + 1 / Bs) * lam ^ 2 * u := by
  have hl0 : 0 ≤ lam := by linarith
  have hl2 : lam ≤ lam ^ 2 := by nlinarith
  have hlu : u ≤ lam * u := le_mul_of_one_le_left hu hlam
  have hl2u : lam * u ≤ lam ^ 2 * u := mul_le_mul_of_nonneg_right hl2 hu
  have h2 : 1 + Lm ≤ (1 + a) * lam := by
    have : (1 + a) * lam = lam + a * lam := by ring
    linarith
  have h1 : (1 + Lm) ^ 2 ≤ ((1 + a) * lam) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h5 : (1 + Lm) ^ 2 * p36 ≤ ((1 + a) * lam) ^ 2 * u := mul_le_mul h1 h36' h36 (by positivity)
  have h6 : K₂ * ((1 + Lm) ^ 2 * p36) ≤ K₂ * (((1 + a) * lam) ^ 2 * u) :=
    mul_le_mul_of_nonneg_left h5 hK₂
  have h7 : L3 / Bs ≤ 1 / Bs * (lam ^ 2 * u) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (hL3'.trans (hlu.trans hl2u)) (by positivity)
  have q1 : K₂ * (1 + Lm) ^ 2 * p36 = K₂ * ((1 + Lm) ^ 2 * p36) := by ring
  have q2 : (K₂ * (1 + a) ^ 2 + 2 + 1 / Bs) * lam ^ 2 * u =
      K₂ * (((1 + a) * lam) ^ 2 * u) + 2 * (lam ^ 2 * u) + 1 / Bs * (lam ^ 2 * u) := by ring
  linarith

/-- The arithmetic of the barrier budget:
`(N + 1)(τ/5 + 𝔟^{−d/200} + (l²)^{−4} + (l²)^{−3}·60 log 𝔪/B_* + 4(T + η)(1 + T + η)³) ≤
K_dλ²u`. -/
private theorem row_line_arith_glob {u lam a Bs Lm Nn τ T η p200 L3 L4 : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hBs : 0 < Bs)
    (hLm0 : 0 ≤ Lm) (hLm : Lm ≤ a * lam) (hN : Nn ≤ 60 * Lm)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ u) (hT0 : 0 ≤ T) (hT : T ≤ u) (hη0 : 0 ≤ η) (hη : η ≤ u)
    (h200 : 0 ≤ p200) (h200' : p200 ≤ u) (hL3 : 0 ≤ L3) (hL3' : L3 ≤ u)
    (hL4 : 0 ≤ L4) (hL4' : L4 ≤ u) :
    (Nn + 1) * (τ / 5 + (p200 + L4 + L3 * (60 * Lm) / Bs) + 4 * (T + η) * (1 + T + η) ^ 3) ≤
      ((60 * a + 1) * (1 / 5 + 2 + 60 * a / Bs + 216)) * lam ^ 2 * u := by
  have hl0 : 0 ≤ lam := by linarith
  have hlu : u ≤ lam * u := le_mul_of_one_le_left hu hlam
  have hN1 : Nn + 1 ≤ (60 * a + 1) * lam := by
    have : (60 * a + 1) * lam = 60 * (a * lam) + lam := by ring
    linarith
  have hTe : (1 + T + η) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hTj : 4 * (T + η) * (1 + T + η) ^ 3 ≤ 4 * (T + η) * 3 ^ 3 :=
    mul_le_mul_of_nonneg_left hTe (by positivity)
  have hL : L3 * (60 * Lm) / Bs ≤ 60 * a / Bs * (lam * u) := by
    have h1 : L3 * (60 * Lm) ≤ u * (60 * (a * lam)) :=
      mul_le_mul hL3' (by linarith) (by positivity) hu
    have h2 : 60 * a / Bs * (lam * u) = u * (60 * (a * lam)) / Bs := by ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hBs.le
  have hin : τ / 5 + (p200 + L4 + L3 * (60 * Lm) / Bs) + 4 * (T + η) * (1 + T + η) ^ 3 ≤
      (1 / 5 + 2 + 60 * a / Bs + 216) * (lam * u) := by
    have h1 : (1 / 5 + 2 + 216) * u ≤ (1 / 5 + 2 + 216) * (lam * u) :=
      mul_le_mul_of_nonneg_left hlu (by norm_num)
    have q : (1 / 5 + 2 + 60 * a / Bs + 216) * (lam * u) =
        (1 / 5 + 2 + 216) * (lam * u) + 60 * a / Bs * (lam * u) := by ring
    linarith
  have hin0 : 0 ≤ τ / 5 + (p200 + L4 + L3 * (60 * Lm) / Bs) + 4 * (T + η) * (1 + T + η) ^ 3 := by
    positivity
  have h2 := mul_le_mul hN1 hin hin0 (by positivity)
  have h3 : (60 * a + 1) * lam * ((1 / 5 + 2 + 60 * a / Bs + 216) * (lam * u)) =
      ((60 * a + 1) * (1 / 5 + 2 + 60 * a / Bs + 216)) * lam ^ 2 * u := by ring
  linarith


/-- The constant `K_e + K_b + K_d` of the three budgets of the row step, for `a = A_b`,
`b = B₀ + 1`, `R = j_* + 1` and `C_s = ∑_{q ≤ j_*} C_q`. -/
def row_line_Kbig (Ab B₀ Bs : ℝ) (jstar : ℕ) : ℝ :=
  ((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 * ((jstar : ℝ) + 1) +
      (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Ab * (B₀ + 1)) + jstar)) +
    (rowBarrier_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) +
    (60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216)

/-- The three budgets of the row step and `t_* ≤ 1/2` for large `𝔟`: if
`K(1 + log 𝔟)²𝔟^{−d/200} ≤ 𝔟^{−d/400} ≤ 1/100` for `K = row_line_Kbig`, the top power is small
(`(j_* + 1)d/10⁴ ≥ A_b(B₀ + 1) + 1`) and `ϑ ≤ d/400`, then the row budget is at most `𝔟^{−ϑ}`
and the node smallness and the barrier budget are at most `1/100`. -/
private theorem row_line_numeric {𝔪 𝔟 Ab B₀ Bs ϑ τm : ℝ} {jstar N : ℕ}
    (h𝔟1 : 1 < 𝔟) (h𝔪1 : 1 ≤ 𝔪) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (h𝔟L : 𝔟 ≤ (l : ℝ) ^ 2) (hBs : 0 < Bs)
    (hN : (N : ℝ) ≤ 60 * Real.log 𝔪) (hτm0 : 0 ≤ τm) (hτm : τm ≤ 𝔟 ^ (-(dExp / 200)))
    (hR : Ab * (B₀ + 1) + 1 ≤ ((jstar : ℝ) + 1) * (dExp / 10000)) (hϑ : ϑ ≤ dExp / 400)
    (hM1 : row_line_Kbig Ab B₀ Bs jstar * (1 + Real.log 𝔟) ^ 2 * 𝔟 ^ (-(2 * (dExp / 400))) ≤
      𝔟 ^ (-(dExp / 400)))
    (hM2 : 𝔟 ^ (-(dExp / 400)) ≤ 1 / 100) :
    (jstar : ℝ) * 𝔟 ^ (-(dExp / 150)) +
        ((N : ℝ) + 2) * (jstar * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
          𝔟 ^ (-bjExp))) +
        60 * Real.log 𝔪 * row_line_rate 𝔟 l (jstar + 1) ≤ 𝔟 ^ (-ϑ) ∧
    rowBarrier_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100 ∧
    ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
        4 * (tStar 𝔟 + 𝔟 ^ (-(3 * bjExp / 4))) * (1 + tStar 𝔟 + 𝔟 ^ (-(3 * bjExp / 4))) ^ 3) ≤
      1 / 2 ∧
    tStar 𝔟 ≤ 1 / 2 := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟1' := h𝔟1.le
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  set u := 𝔟 ^ (-(dExp / 200)) with hu
  set lam := 1 + Real.log 𝔟 with hlam
  have hlb : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1'
  have hlam1 : 1 ≤ lam := by linarith
  have hu0 : 0 ≤ u := Real.rpow_nonneg h𝔟0.le _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1' (by norm_num [dExp])
  -- the small quantities
  have hsm : ∀ e : ℝ, dExp / 200 ≤ e → 𝔟 ^ (-e) ≤ u := fun e he => row_line_rpow_le h𝔟1' he
  obtain ⟨-, -, -, hLβ⟩ := rowNode_beta h𝔟1 h𝔟L
  have h100 : 𝔟 ^ (-(dExp / 100)) ≤ u := hsm _ (by norm_num [dExp])
  have hL4 : ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) ≤ u := (hLβ _ (by norm_num)).trans h100
  have hL3 : ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) ≤ u := (hLβ _ (by norm_num)).trans h100
  have hL40 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hL30 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hT : tStar 𝔟 ≤ u := hsm _ (by norm_num [bcExp, kwExp, dExp])
  have hT0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟0.le _
  have hη : 𝔟 ^ (-(3 * bjExp / 4)) ≤ u := hsm _ (by norm_num [bjExp, dExp])
  have hξ : 𝔟 ^ (-bjExp) ≤ u := hsm _ (by norm_num [bjExp, dExp])
  -- the logarithms
  have hLm0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hLm' : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟0]; exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hLm : Real.log 𝔪 ≤ Ab * lam := by nlinarith
  have hLl' : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
    rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log (by linarith) hlB
  have hLl : Real.log l ≤ Ab * (B₀ + 1) * lam := by
    have := mul_le_mul_of_nonneg_left hLm (by linarith : (0 : ℝ) ≤ B₀ + 1)
    nlinarith
  have hLl0 : 0 ≤ Real.log l := Real.log_nonneg hl1
  -- the top row
  have htop : 3 * l * (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) ≤ 3 * u := by
    have e1 : (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) =
        𝔟 ^ (-(((jstar : ℝ) + 1) * (dExp / 10000))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
      push_cast
      ring_nf
    have hlb' : (l : ℝ) ≤ 𝔟 ^ (Ab * (B₀ + 1)) := by
      refine hlB.trans ?_
      rw [Real.rpow_mul h𝔟0.le]
      exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
    have h2 : 𝔟 ^ (-(((jstar : ℝ) + 1) * (dExp / 10000))) ≤ 𝔟 ^ (-(Ab * (B₀ + 1) + 1)) :=
      row_line_rpow_le h𝔟1' hR
    have h3 : (l : ℝ) * 𝔟 ^ (-(Ab * (B₀ + 1) + 1)) ≤ 𝔟 ^ (-(1 : ℝ)) := by
      have e2 : 𝔟 ^ (-(Ab * (B₀ + 1) + 1)) = 𝔟 ^ (-(Ab * (B₀ + 1))) * 𝔟 ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add h𝔟0]; ring_nf
      rw [e2, ← mul_assoc]
      have h4 : (l : ℝ) * 𝔟 ^ (-(Ab * (B₀ + 1))) ≤ 1 := by
        rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟0 _)]
        exact hlb'
      have := Real.rpow_nonneg h𝔟0.le (-(1 : ℝ))
      nlinarith
    have h5 : 𝔟 ^ (-(1 : ℝ)) ≤ u := hsm _ (by norm_num [dExp])
    rw [e1]
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ l)
    nlinarith
  have htop0 : 0 ≤ 3 * l * (𝔟 ^ (-(dExp / 10000))) ^ (jstar + 1) := by positivity
  -- the sum of the coefficients
  have hCs : 0 ≤ ∑ t ∈ Finset.range jstar, row_line_Cj (t + 1) :=
    Finset.sum_nonneg fun t _ => (wa_triangular_coeff'.choose_spec.1 (t + 1)).le
  have hsum : ∑ t ∈ Finset.range (jstar + 1 - 1),
      (row_line_Cj (t + 1) * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) =
      (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Real.log l) * 𝔟 ^ (-(dExp / 36)) +
        jstar * ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) := by
    rw [Nat.add_sub_cancel, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK₂ : 0 ≤ rowBarrier_K₂ B₀ := (rowBarrier_K₂_spec hB₀).1.le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hp36 : 𝔟 ^ (-(dExp / 36)) ≤ u := hsm _ (by norm_num [dExp])
  have hp150 : 𝔟 ^ (-(dExp / 150)) ≤ u := hsm _ (by norm_num [dExp])
  have hrow := row_line_arith_row (lam := lam) (a := Ab) (b := B₀ + 1) (R := (jstar : ℝ) + 1)
    (Cs := ∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) (Nn := N) hu0 hlam1 (by linarith)
    (by linarith) (Nat.cast_nonneg jstar) (by positivity) hCs hLm hLl0 hLl hN
    (Real.rpow_nonneg h𝔟0.le _) hξ hp150 hu0 le_rfl (Real.rpow_nonneg h𝔟0.le _) hp36 hL30 hL3
    hL40 hL4 htop0 htop
  have hsm' := row_line_arith_sm (lam := lam) (a := Ab) (K₂ := rowBarrier_K₂ B₀) (Bs := Bs)
    hu0 hlam1 (by linarith) hK₂ hBs hLm0 hLm le_rfl (Real.rpow_nonneg h𝔟0.le _) hp36 hL3 hL4
  have hglob := row_line_arith_glob (lam := lam) (a := Ab) (Bs := Bs) (Nn := N) hu0 hu1 hlam1
    (by linarith) hBs hLm0 hLm hN hτm0 hτm hT0 hT (Real.rpow_nonneg h𝔟0.le _) hη hu0 le_rfl
    hL30 hL3 hL40 hL4
  have hlu : 0 ≤ lam ^ 2 * u := by positivity
  have e2 : 𝔟 ^ (-(2 * (dExp / 400))) = u := by rw [hu]; congr 1; ring
  rw [e2] at hM1
  have hKb : row_line_Kbig Ab B₀ Bs jstar * lam ^ 2 * u ≤ 𝔟 ^ (-(dExp / 400)) := hM1
  have hKe0 : 0 ≤ (jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 * ((jstar : ℝ) + 1) +
      (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Ab * (B₀ + 1)) + jstar) := by
    have : 0 ≤ Ab := by linarith
    positivity
  have hKb0 : 0 ≤ rowBarrier_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs := by positivity
  have hKd0 : 0 ≤ (60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216) := by
    have : 0 ≤ Ab := by linarith
    positivity
  unfold row_line_Kbig at hKb
  have q1 := mul_nonneg hKe0 hlu
  have q2 := mul_nonneg hKb0 hlu
  have q3 := mul_nonneg hKd0 hlu
  have hsplit : (((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 * ((jstar : ℝ) + 1) +
      (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Ab * (B₀ + 1)) + jstar)) +
      (rowBarrier_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) +
      (60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216)) * lam ^ 2 * u =
      ((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 * ((jstar : ℝ) + 1) +
        (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Ab * (B₀ + 1)) + jstar)) *
        (lam ^ 2 * u) + (rowBarrier_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) * (lam ^ 2 * u) +
      (60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216) * (lam ^ 2 * u) := by ring
  rw [hsplit] at hKb
  have hϑ' : 𝔟 ^ (-(dExp / 400)) ≤ 𝔟 ^ (-ϑ) := row_line_rpow_le h𝔟1' hϑ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold row_line_rate
    rw [hsum]
    push_cast
    have r1 : ((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 * ((jstar : ℝ) + 1) +
        (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Ab * (B₀ + 1)) + jstar)) *
        lam ^ 2 * u = ((jstar : ℝ) + 3 * jstar * (60 * Ab + 2) + 60 * Ab * (3 + 4 * ((jstar : ℝ) +
        1) + (∑ t ∈ Finset.range jstar, row_line_Cj (t + 1)) * (1 + Ab * (B₀ + 1)) + jstar)) *
        (lam ^ 2 * u) := by ring
    rw [r1] at hrow
    linarith only [hrow, hKb, q2, q3, hϑ']
  · have r2 : (rowBarrier_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) * lam ^ 2 * u =
        (rowBarrier_K₂ B₀ * (1 + Ab) ^ 2 + 2 + 1 / Bs) * (lam ^ 2 * u) := by ring
    rw [r2] at hsm'
    linarith only [hsm', hKb, q1, q3, hM2]
  · have r3 : (60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216) * lam ^ 2 * u =
        (60 * Ab + 1) * (1 / 5 + 2 + 60 * Ab / Bs + 216) * (lam ^ 2 * u) := by ring
    rw [r3] at hglob
    linarith only [hglob, hKb, q1, q2, hM2]
  · have : 𝔟 ^ (-(dExp / 200)) ≤ 𝔟 ^ (-(dExp / 400)) :=
      row_line_rpow_le (e := dExp / 200) (e' := dExp / 400) h𝔟1' (by norm_num [dExp])
    rw [← hu] at this
    linarith only [this, hT, hM2]


/-- The weighted 4-norm at a node of the `ℰ`-process is nonnegative: the masses `c = h y²` have
`h = β/𝔪 ≥ 0`. -/
private theorem row_line_wNorm_nonneg {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (i : ℕ) (x : Site l → ℂ) :
    0 ≤ wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).mass x := by
  have hh : 0 ≤ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).h := by
    have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
    unfold stageDataE
    split_ifs
    · change 0 ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) / (1 / (1 / 𝔪 * m.im))
      unfold remVar
      exact div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le))
        (by positivity)
    · change 0 ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) / (1 / (1 / 𝔪 * m.im))
      unfold remVar
      exact div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le))
        (by positivity)
  unfold wNorm
  refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg ?_ _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _
  exact mul_nonneg hh (sq_nonneg _)


/-- `16B_c ≤ K𝔟^{−d/10}` for `K ≥ 𝔪^{1/2}`, `𝔟 ≤ 2𝔪` and `𝔪 ≥ max(2, (16B_c)⁴)`. -/
private theorem row_line_Bc {𝔪 𝔟 K Bc : ℝ} (h𝔪2 : 2 ≤ 𝔪) (h𝔟0 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪)
    (hBc : (16 * Bc) ^ 4 ≤ 𝔪) (hK : 𝔪 ^ (1 / 2 : ℝ) ≤ K) :
    16 * Bc ≤ K * 𝔟 ^ (-(dExp / 10)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h4 : 16 * Bc ≤ 𝔪 ^ (1 / 4 : ℝ) := by
    by_contra hc
    have hc : 𝔪 ^ (1 / 4 : ℝ) < 16 * Bc := not_le.1 hc
    have e : (𝔪 ^ (1 / 4 : ℝ)) ^ 4 = 𝔪 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
    have := pow_lt_pow_left₀ hc (Real.rpow_nonneg h𝔪0.le _) (by norm_num : (4 : ℕ) ≠ 0)
    rw [e] at this
    linarith
  have h5 : 𝔪 ^ (-(1 / 4 : ℝ)) ≤ 𝔟 ^ (-(dExp / 10)) := by
    have h6 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have : 2 * 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
      linarith
    have h7 : (𝔪 ^ (2 : ℝ)) ^ (-(dExp / 10)) ≤ 𝔟 ^ (-(dExp / 10)) :=
      Real.rpow_le_rpow_of_nonpos h𝔟0 h6 (by norm_num [dExp])
    rw [← Real.rpow_mul h𝔪0.le] at h7
    refine le_trans ?_ h7
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])
  have h8 : 𝔪 ^ (1 / 4 : ℝ) = 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add h𝔪0]; norm_num
  have hK0 : 0 ≤ K := (Real.rpow_nonneg h𝔪0.le _).trans hK
  have h9 : 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (-(1 / 4 : ℝ)) ≤ K * 𝔟 ^ (-(dExp / 10)) :=
    mul_le_mul hK h5 (Real.rpow_nonneg h𝔪0.le _) hK0
  linarith

/-- The column lines of the joins in the form of the barrier: from
`‖Y(D_{k_r}) − Y(Pre_r)‖_{4,c} ≤ ξA` and `𝔟^{−b_j}A⁴ ≤ B` of (14.1) [wa:caps],
`‖Y(D_{k_r}) − Y(Pre_r)‖⁴_{4,c} ≤ η⁴B` with `η = 𝔟^{−3b_j/4}`. -/
private theorem row_line_joinB {𝔟 A B w : ℝ} (h𝔟0 : 0 < 𝔟) (hw0 : 0 ≤ w)
    (hw : w ≤ 𝔟 ^ (-bjExp) * A) (hAB : 𝔟 ^ (-bjExp) * A ^ 4 ≤ B) :
    w ^ 4 ≤ (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 * B := by
  have h1 := pow_le_pow_left₀ hw0 hw 4
  have e1 : ∀ a : ℝ, (𝔟 ^ a) ^ 4 = 𝔟 ^ (a * 4) := fun a => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]; norm_num
  have e2 : 𝔟 ^ (-bjExp * 4) = 𝔟 ^ (-(3 * bjExp / 4) * 4) * 𝔟 ^ (-bjExp) := by
    rw [← Real.rpow_add h𝔟0]; ring_nf
  have e3 : (𝔟 ^ (-bjExp) * A) ^ 4 = (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 * (𝔟 ^ (-bjExp) * A ^ 4) := by
    rw [mul_pow, e1, e1, e2]
    ring
  rw [e3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hAB (by positivity))

/-- `C_ob(1 + log l) ≤ C(1 + log 𝔪)` for `C ≥ C_ob(B₀ + 1)` and `l ≤ 𝔪^{B₀+1}`. -/
private theorem row_line_CV {𝔪 C Cob B₀ : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hB₀ : 0 ≤ B₀) (hCob : 0 ≤ Cob)
    (hC : Cob * (B₀ + 1) ≤ C) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) :
    Cob * (1 + Real.log l) ≤ C * (1 + Real.log 𝔪) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hLm0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hLl : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
    rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)) hlB
  have h1 : 1 + Real.log l ≤ (B₀ + 1) * (1 + Real.log 𝔪) := by
    have : (B₀ + 1) * (1 + Real.log 𝔪) = B₀ + 1 + (B₀ + 1) * Real.log 𝔪 := by ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hCob
  have h3 := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ 1 + Real.log 𝔪)
  have e : Cob * ((B₀ + 1) * (1 + Real.log 𝔪)) = Cob * (B₀ + 1) * (1 + Real.log 𝔪) := by ring
  linarith

/-- The lines of (14.2) [wa:ordinary] proved by the row step at the node `i'` of stage `s` of the
`ℰ`-process, under the ordinary condition at the earlier nodes and the scalar lines at `i'`:
`‖𝒬1‖_∞ ≤ Δ` from the rows (14.6) [wa:triangular], `J₀ ≤ B` from the barrier of the column
moments, `B ≤ K𝔟^{−d/12}` from (14.1) [wa:caps] and the `𝒱` line from the Ward bound. -/
theorem row_line_core {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs Cob : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ (jstar + 1))
      (rowNode_A₁ (jstar + 1)) jstar m g ℰ k ω N j)
    (hj1 : 1 ≤ jstar) (hBs : 0 < Bs) (h2976 : 2976 * CP ^ 2 ≤ Bs)
    (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t →
      capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s ≤
        Real.exp ((t - s) / 4) * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) t)
    (hBK : ∀ s, dExp * Real.log 𝔟 ≤ s →
      capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s ≤ 𝔪 / m.im * 𝔟 ^ (-(dExp / 12)))
    {τm : ℝ} (hτm0 : 0 ≤ τm) (hτm : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm) (hτR : τm * (jstar + 1) ≤ 1)
    (hsm : rowBarrier_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (hT0 : 0 ≤ tStar 𝔟) (hT : tStar 𝔟 ≤ 1 / 2) {η ξ : ℝ} (hη0 : 0 ≤ η) (hξ0 : 0 ≤ ξ)
    (hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      η ^ 4 * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r)))
    (hstart : ∀ x, wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass
        (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤
      1 / 8 * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k 0)))
    (hglob : ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
        4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3) ≤ 1 / 2)
    (hJA : ∀ r ≤ j + 1, JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ξ)
    (hpre : ∀ q, 1 ≤ q → ∀ x,
      ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)))
    (hrow : (jstar : ℝ) * 𝔟 ^ (-(dExp / 150)) +
        ((N : ℝ) + 2) * (jstar * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ξ)) +
        60 * Real.log 𝔪 * row_line_rate 𝔟 l (jstar + 1) ≤ 𝔟 ^ (-ϑ))
    (hob : ∀ d : RespData l, RootState d → OpNormLe (analyticQ d.G d.β) (1 / 4) →
      ∀ Δ : ℝ, Δ ≤ 1 / 2 → (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
      OpNormLe d.Vc (Cob * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)))
    (hCob : 0 ≤ Cob) (hC : 0 ≤ C) (hCV : Cob * (1 + Real.log l) ≤ C * (1 + Real.log 𝔪))
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (hSL : ScalarLines (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i')
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m)
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) (gridTime g i') m 𝔟
      (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))) :
    RowLines (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i') 𝔟 (Real.log 𝔪)
      (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i')) C
      (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hC0 : 0 ≤ C * m.im ^ (-(0.15 : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hY.le _)
  obtain ⟨hin', htime, hruns⟩ := rowNode_runPath H s i' hsj hlo hhi hlast hOrd
  have hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω s i').isSome :=
    (hruns s le_rfl).1 i' hlo (le_min hhi le_rfl)
  have hRS := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω H.symm H.mono h𝔪0 hY h.h𝔟 s i' hlo hhi hsome
  have hk0 : gridTime g (k 0) = dExp * Real.log 𝔟 := H.s0
  have hs0 : dExp * Real.log 𝔟 ≤ gridTime g i' := by
    rw [← hk0]
    exact stb_time_mono g ((H.mono.monotone (Nat.zero_le s)).trans hlo)
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · -- the row line
    have hR2 : 2 ≤ jstar + 1 := by omega
    have hP := row_line_path H (jstar + 1) hR2 le_rfl le_rfl hτ (by push_cast; linarith) hJA
      (S₀ := (jstar : ℝ) * 𝔟 ^ (-(dExp / 150))) (fun x => by
        have h1 : ∀ t ∈ Finset.range (jstar + 1 - 1),
            ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1) ≤
              𝔟 ^ (-(dExp / 150)) := fun t _ => by
          have ht1 : (1 : ℝ) ≤ t + 1 := by have := Nat.cast_nonneg (α := ℝ) t; linarith
          exact (div_le_self (norm_nonneg _) ht1).trans (hpre (t + 1) (by omega) x)
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel] at h2
        exact h2) s i' hsj hlo hhi hlast hOrd x
    have hu1 : ‖((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').Qd *ᵥ fun _ => 1) x‖ ≤
        row_line_Psi E 𝔪 𝔟 ρ m g ℰ k ω s i' (jstar + 1) x := by
      unfold row_line_Psi row_line_u
      rw [Nat.add_sub_cancel]
      have hmem : 0 ∈ Finset.range jstar := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun t : ℕ =>
        ‖((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').Qd ^ (t + 1) *ᵥ fun _ => 1) x‖ / (t + 1))
        (fun t _ => by positivity) hmem
      simpa using this
    have hrate0 := row_line_rate_nonneg (l := l) h𝔟0 (jstar + 1)
    have hsN : (s : ℝ) + 1 ≤ N + 2 := by
      have : s ≤ N := hsj.trans H.jN
      have : (s : ℝ) ≤ N := by exact_mod_cast this
      linarith
    have htt : gridTime g i' - gridTime g (k 0) ≤ 60 * Real.log 𝔪 := by
      have h1 := htime i' le_rfl
      have h2 : 0 ≤ gridTime g (k 0) := by
        rw [hk0]; exact mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h.h𝔟.le)
      linarith
    have hσ0 : 0 ≤ (jstar : ℝ) * (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ξ) := by
      have : 0 ≤ 𝔟 ^ (-(dExp / 200)) := Real.rpow_nonneg h𝔟0.le _
      have : 0 ≤ ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      positivity
    have h3 := mul_le_mul_of_nonneg_right hsN hσ0
    have h4 := mul_le_mul_of_nonneg_right htt hrate0
    push_cast at hP
    have e : ((jstar : ℝ) + 1 - 1) = jstar := by ring
    rw [e] at hP
    linarith
  · -- `J₀ ≤ B`
    have hX := rowBarrier_path H hBs h2976 h242 hcap hτm0 hτm hτ hsm hT0 hT hη0 hJoin hstart hglob
      s i' hsj hlo hhi hlast hOrd
    have hB0 : 0 < capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i') :=
      hBs.trans_le (rowBarrier_capB_ge (div_pos h𝔪0 hY) h𝔟0)
    refine rowBarrier_J_le _ fun a => ?_
    have h1 := hX a
    unfold rowBarrier_X at h1
    rw [div_lt_one hB0, rowBarrier_w4_D _ hRS a] at h1
    exact h1.le
  · rw [row_line_m h𝔪0]
    exact hBK _ hs0
  · -- the `𝒱` line
    obtain ⟨hν, -, -, hQ⟩ := hSL
    have hQ4 : OpNormLe (analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').G
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').β) (1 / 4) :=
      row_line_opNorm_mono hQ (Real.rpow_nonneg h𝔟0.le _) h.hQ
    have hy : ∀ x, 1 - (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) ≤
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').y x ∧
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').y x ≤ 1 + (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) :=
      fun x => by
        have := abs_le.1 (rowNode_y hY hν x)
        constructor <;> linarith [this.1, this.2]
    have hV := hob _ hRS hQ4 _ h.hΔ hy
    have hJ0 : 0 ≤ Real.sqrt ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').J 0 /
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').m) := Real.sqrt_nonneg _
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    have hob0 : 0 ≤ Cob * (1 + Real.log l) :=
      mul_nonneg hCob (by linarith [Real.log_nonneg hl])
    exact row_line_opNorm_mono hV (mul_nonneg hob0 hJ0) (mul_le_mul_of_nonneg_right hCV hJ0)


/-! ### The row step -/

/-- The pathwise piece of the row step (normalized row tests) on the start event with the clean
tests holds for every symmetric adapted correction sequence. -/
theorem rowPathE'_holds (aE cg Cg : ℝ) : RowPathStmtE' aE cg Cg := by
  intro haE hcg hCg CP hCP
  refine ⟨2976 * CP ^ 2, by positivity, fun Bs hBs B₀ DS Ab aρ hB₀ _ hAb haρ => ?_⟩
  have hBs0 : 0 < Bs := lt_of_lt_of_le (by positivity) hBs
  have hB₀0 : 0 ≤ B₀ := by linarith
  have hAb0 : 0 ≤ Ab := by linarith
  obtain ⟨jRC, hRC⟩ := rowClean_pre aE cg Cg haE hcg hCg B₀ Ab aρ hB₀ hAb haρ
  set jstar : ℕ := max (max jRC ⌈(Ab * (B₀ + 1) + 1) * 10 ^ 14⌉₊) 1 with hjstar
  have hj1 : 1 ≤ jstar := le_max_right _ _
  have hRdim : Ab * (B₀ + 1) + 1 ≤ ((jstar : ℝ) + 1) * (dExp / 10000) := by
    have h1 : (Ab * (B₀ + 1) + 1) * 10 ^ 14 ≤ (jstar : ℝ) := by
      have hc : ⌈(Ab * (B₀ + 1) + 1) * 10 ^ 14⌉₊ ≤ jstar :=
        (le_max_right jRC _).trans (le_max_left _ _)
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hc
    have h2 : (dExp / 10000) = 1 / 10 ^ 14 := by norm_num [dExp]
    rw [h2]
    have h3 : (Ab * (B₀ + 1) + 1) * 10 ^ 14 ≤ ((jstar : ℝ) + 1) := by linarith
    have h4 : (0 : ℝ) < 10 ^ 14 := by positivity
    rw [mul_one_div, le_div_iff₀ h4]
    exact h3
  refine ⟨jstar, fun Ca Cs Bc hCa hCs hBc jmax hjmax => ?_⟩
  obtain ⟨AgRC, 𝔪RC, hRC'⟩ := hRC Ca Cs Bc hCa hCs hBc jmax
    (((le_max_left _ _).trans (le_max_left _ _)).trans hjmax)
  obtain ⟨Cob, hCob, hob⟩ := ord_basic
  refine ⟨Cob * (B₀ + 1), dExp / 400, by positivity, by norm_num [dExp],
    fun C ϑ hC hϑ hϑle L₀ hL₀ => ?_⟩
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  obtain ⟨𝔪₁, -, henv⟩ := rowNode_env_ex aE cg Cg haE hcg B₀ Ab aρ C ϑ hB₀0 hAb haρ hCpos hϑ
  obtain ⟨𝔪c, hcapH⟩ := caps_capHyp Bs Ab hBs0 hAb
  obtain ⟨𝔪L, hLs⟩ := late_scales aE haE
  obtain ⟨Mlog, -, hMlog⟩ := stb_log_large (K0 := 0) (K1 := 1) (K2 := 1) (e := 1 / 2) le_rfl
    zero_le_one one_pos (by norm_num)
  obtain ⟨hC₁, hA₁⟩ := rowNode_CA (jstar + 1)
  set C₁ := rowNode_C₁ (jstar + 1) with hC₁def
  set A₁ := rowNode_A₁ (jstar + 1) with hA₁def
  set K : ℝ := 4 / cg + 1 with hK
  have hK0 : 0 < K := by
    rw [hK]; linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hcg]
  have hKbig : 0 ≤ row_line_Kbig Ab B₀ Bs jstar := by
    have hCs : 0 ≤ ∑ t ∈ Finset.range jstar, row_line_Cj (t + 1) :=
      Finset.sum_nonneg fun t _ => (wa_triangular_coeff'.choose_spec.1 (t + 1)).le
    have := (rowBarrier_K₂_spec hB₀0).1.le
    unfold row_line_Kbig
    positivity
  have hd400 : (0 : ℝ) < dExp / 400 := by norm_num [dExp]
  obtain ⟨M1, -, hM1⟩ := row_line_small _ _ hKbig hd400
  obtain ⟨M2, -, hM2⟩ := row_line_pow_small (dExp / 400) (1 / 100) hd400 (by norm_num)
  obtain ⟨M3, -, hM3⟩ := row_line_pow_small (dExp / 10000) (1 / 242) (by norm_num [dExp])
    (by norm_num)
  obtain ⟨M4, -, hM4⟩ := row_line_pow_small (9 * dExp / 10) (1 / (8 * Ca)) (by norm_num [dExp])
    (by positivity)
  obtain ⟨M5, hM51, hM5⟩ := row_line_pow_small (3 * dExp / 20) (1 / 64) (by norm_num [dExp])
    (by norm_num)
  set Mb := max (max (max M1 M2) (max M3 M4)) M5 with hMb
  refine ⟨max AgRC (4 * (A₁ + aρ + 40)),
    max (max (max 𝔪₁ 𝔪RC) (max 𝔪c 𝔪L))
      (max (max Mlog (Real.exp (16 / min aE 1)))
        (max ((16 * Bc) ^ 4) (max (max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1)
          (max (Mb ^ Ab) ((jstar : ℝ) + 1))))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ _ hl32 hlB E hE m hm hgap n Ωs _ P _ g hmesh N k hk ℰ hs _
    ρ Δ s₀ K_ A B d₀ c₀ ξ Ord D Pre Join ω j hj hst hts hjn
  -- the thresholds
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))) h𝔪
  have h𝔪RC : 𝔪RC ≤ 𝔪 := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))) h𝔪
  have h𝔪L : 𝔪L ≤ 𝔪 := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))) h𝔪
  have h𝔪log : Mlog ≤ 𝔪 :=
    le_trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) h𝔪
  have h𝔪e : Real.exp (16 / min aE 1) ≤ 𝔪 :=
    le_trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) h𝔪
  have h𝔪Bc : (16 * Bc) ^ 4 ≤ 𝔪 :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) h𝔪
  have h𝔪big : max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1 ≤ 𝔪 :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_left _ _)))) h𝔪
  have h𝔪Mb : Mb ^ Ab ≤ 𝔪 :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))) h𝔪
  have h𝔪j : (jstar : ℝ) + 1 ≤ 𝔪 :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))) h𝔪
  obtain ⟨h, h𝔪L2, h𝔟L, h𝔟low, hYlow⟩ :=
    henv 𝔪 𝔟 h𝔪₁ h𝔟 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgap
  have h𝔪2 : 2048 ≤ 𝔪 := h.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L2
  have hMb𝔟 : Mb ≤ 𝔟 := by
    refine le_trans ?_ h𝔟low
    have hMb0 : 0 ≤ Mb := le_trans (by linarith) (le_trans hM51 (le_max_right _ _))
    have h2 : (Mb ^ Ab) ^ (1 / Ab) = Mb := by
      rw [← Real.rpow_mul hMb0, mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [← h2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hMb0 _) h𝔪Mb (div_nonneg zero_le_one hAb0)
  have h𝔟M : ∀ M, M ≤ Mb → M ≤ 𝔟 := fun M hM => hM.trans hMb𝔟
  have h𝔟0 : 0 < 𝔟 := h𝔟
  -- the scales `Y` and `K = 𝔪/Y`
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) :=
    (pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 32)).trans hl32
  have hYup : m.im ≤ Real.log 𝔪 := (hLs 𝔪 h𝔪L l hl4 E hE m hm).2
  have hY1 : 1 ≤ m.im := by
    have ha : 0 < min aE 1 := lt_min haE one_pos
    have h1 : 16 / min aE 1 ≤ Real.log 𝔪 := by
      rw [← Real.log_exp (16 / min aE 1)]
      exact Real.log_le_log (Real.exp_pos _) h𝔪e
    have h2 : 16 ≤ min aE 1 * Real.log 𝔪 := by
      rw [div_le_iff₀ ha] at h1; linarith
    linarith
  have hYs : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    have := hMlog 𝔪 h𝔪log
    simp only [zero_add, one_mul, div_one] at this
    linarith
  have hKlo : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 / m.im := by
    rw [le_div_iff₀ hY0]
    have e : 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) = 𝔪 := by
      rw [← Real.rpow_add h𝔪0]; norm_num
    have := mul_le_mul_of_nonneg_left hYs (Real.rpow_nonneg h𝔪0.le (1 / 2 : ℝ))
    linarith
  have hKhi : 𝔪 / m.im ≤ 𝔪 := div_le_self h𝔪0.le hY1
  have hKpos : 0 < 𝔪 / m.im := div_pos h𝔪0 hY0
  obtain ⟨hcap1, hcap2, -⟩ := hcapH 𝔪 𝔟 (𝔪 / m.im) h𝔪c h𝔟 h𝔟2 h𝔪𝔟 hKlo hKhi
  -- the division of the stages and the grid
  have hk0n : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hk.2.2.1
  have hstE := startEvent'_sub _ _ _ _ _ _ _ _ _ _ _ _ hst
  have hroot0 := (rowNode_start (𝔟 := 𝔟) (ρ := ρ) g ℰ k ω hk0n hstE).1
  have hmeshA : g.mesh ≤ L ^ (-(max AgRC (4 * (A₁ + aρ + 40)))) := hmesh
  have hmesh4 : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40))) :=
    hmeshA.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_right _ _)))
  have hmeshRC : g.MeshCond L AgRC :=
    hmeshA.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _)))
  have h1big : 8000 / 3 * K ^ 18 < L := by
    have := le_max_left (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁)
    linarith
  have h2big : 2 * C₁ * K ^ A₁ < L := by
    have := le_max_right (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁)
    linarith
  have hsteps := rowNode_steps g ω h𝔪1 hL1 hK0 (by linarith : 0 < C₁) hA₁ haρ h1big h2big hmesh4
  have hNT : (N : ℝ) ≤ 60 * Real.log 𝔪 := by
    have h1 := rowNode_stages g k hL₀ hk.2.2.2.2 N le_rfl
    have h2 : 0 ≤ gridTime g (k 0) := by
      rw [hks]; exact mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟1.le)
    have h3 : gridTime g (k N) = 60 * Real.log 𝔪 := hk.2.2.2.1
    linarith
  have H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ (K * L) CP Bs C₁ A₁ jstar m g ℰ k ω N j :=
    { env := h, symm := hs, mono := hk.1, jN := hj, kN := hk.2.1, s0 := hks,
      sw := hk.2.2.2.1, root0 := hroot0, tests := fun r hr => hts r hr,
      jump := fun r hr => (hjn r hr).1,
      stepB := fun i hi hd => (hsteps i hi hd).1,
      stepT := fun i hi hd => (hsteps i hi hd).2,
      bL := h𝔟L, NT := hNT }
  -- the mesh
  set τm := g.mesh with hτm
  have hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm := fun i _ =>
    (typicalImproveSteps_time g i).2.2.2.1
  have hτm0 : 0 ≤ τm :=
    (typicalImproveSteps_time g 0).2.2.1.trans (typicalImproveSteps_time g 0).2.2.2.1
  have hτL : τm ≤ L ^ (-(1 : ℝ)) :=
    hmesh4.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hL𝔪 : L ^ (-(1 : ℝ)) ≤ 1 / 𝔪 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ h𝔪0 h𝔪L2
  have hτR : τm * ((jstar : ℝ) + 1) ≤ 1 := by
    have h1 : τm ≤ 1 / 𝔪 := hτL.trans hL𝔪
    have h2 := mul_le_mul h1 h𝔪j (by positivity) (by positivity)
    rw [one_div, inv_mul_cancel₀ h𝔪0.ne'] at h2
    exact h2
  have hτ100 : τm ≤ 1 / 100 := by
    have h1 : τm ≤ 1 / 𝔪 := hτL.trans hL𝔪
    have h2 : 1 / 𝔪 ≤ 1 / 2048 := one_div_le_one_div_of_le (by norm_num) h𝔪2
    linarith
  have hτu : τm ≤ 𝔟 ^ (-(dExp / 200)) := by
    obtain ⟨-, -, -, hLβ⟩ := rowNode_beta h𝔟1 h𝔟L
    exact hτL.trans ((hLβ _ le_rfl).trans (row_line_rpow_le h𝔟1.le (by norm_num [dExp])))
  -- the numbers
  have hM1' := hM1 𝔟 (h𝔟M _ (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
  have hM2' := hM2 𝔟 (h𝔟M _ (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
  have hM3' := hM3 𝔟 (h𝔟M _ (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))))
  have hM4' := hM4 𝔟 (h𝔟M _ (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))))
  have hM5' := hM5 𝔟 (h𝔟M _ (le_max_right _ _))
  obtain ⟨hrow, hsm, hglob, hT⟩ := row_line_numeric (l := l) (N := N) (τm := τm) (ϑ := ϑ)
    h𝔟1 h𝔪1 h𝔪𝔟 hAb hB₀0 hlB h𝔟L hBs0 hNT hτm0 hτu hRdim hϑle hM1' hM2'
  -- the start of the barrier
  have hRS0 : RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) :=
    rowBarrier_preRS H.symm H.mono h𝔪0 hY0 h𝔟1 0 hroot0
  have hm0 : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).m = 𝔪 / m.im := by
    change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  obtain ⟨hJ1, hJ2⟩ := row_line_startJ (ρ := ρ) (𝔟 := 𝔟) g ℰ k ω hk0n hstE
  rw [hm0, hks] at hJ1 hJ2
  have hCa' : 8 * Ca * 𝔟 ^ (-(9 * dExp / 10)) ≤ 1 := by
    calc 8 * Ca * 𝔟 ^ (-(9 * dExp / 10)) ≤ 8 * Ca * (1 / (8 * Ca)) :=
          mul_le_mul_of_nonneg_left hM4' (by positivity)
      _ = 1 := by field_simp
  have h64 : 64 * 𝔟 ^ (-(3 * dExp / 20)) ≤ 1 := by
    calc 64 * 𝔟 ^ (-(3 * dExp / 20)) ≤ 64 * (1 / 64) :=
          mul_le_mul_of_nonneg_left hM5' (by norm_num)
      _ = 1 := by norm_num
  have hBc' : 16 * Bc ≤ 𝔪 / m.im * 𝔟 ^ (-(dExp / 10)) :=
    row_line_Bc (by linarith) h𝔟0 h𝔟2 h𝔪Bc hKlo
  have hJ0 := row_line_startB (J := (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).J 0) (Bs := Bs) hKpos hY1
    h𝔟1 hBs0.le hJ1 hJ2 hCa' hBc' h64 hCa
  have hstart : ∀ x, wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass
      (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤
      1 / 8 * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k 0)) := by
    intro x
    rw [rowBarrier_w4_D _ hRS0 x, hks]
    refine le_trans ?_ hJ0
    have := le_ciSup (f := fun a => ∑ b, (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass b *
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).rho a b ^ (2 * 0) *
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).D a b ^ 2) (Finite.bddAbove_range _) x
    simpa [RespData.J] using this
  -- the joins
  have hη0 : 0 ≤ 𝔟 ^ (-(3 * bjExp / 4)) := Real.rpow_nonneg h𝔟0.le _
  have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
  have hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).mass
      (Stage.colY (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) x -
        Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      (𝔟 ^ (-(3 * bjExp / 4))) ^ 4 *
        capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r)) := by
    intro r hr x
    have ht : dExp * Real.log 𝔟 ≤ gridTime g (k r) := by
      rw [← hks]; exact stb_time_mono g (hk.1.monotone (Nat.zero_le r))
    exact row_line_joinB h𝔟0 (row_line_wNorm_nonneg h𝔪0 hY0 (k r) _) ((hjn r hr).2.2 x).2
      (hcap2 _ ht).2.1
  have hpre : ∀ q, 1 ≤ q → ∀ x,
      ‖((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Qd ^ q *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-(dExp / 150)) :=
    fun q hq x => hRC' 𝔪 𝔟 h𝔪RC h𝔟 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgap n Ωs g hmeshRC k hk0n hks
      ℰ ω hst q hq x
  have hob' : ∀ d : RespData l, RootState d → OpNormLe (analyticQ d.G d.β) (1 / 4) →
      ∀ Δ : ℝ, Δ ≤ 1 / 2 → (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
      OpNormLe d.Vc (Cob * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)) :=
    fun d hd hQ Δ hΔ hy => (hob l d hd hQ Δ hΔ hy).2
  have hCV : Cob * (1 + Real.log l) ≤ C * (1 + Real.log 𝔪) :=
    row_line_CV h𝔪1 hB₀0 hCob.le hC hlB
  have hcore := fun s i' hsj hlo hhi hlast hOrd hSL =>
    row_line_core H hj1 hBs0 hBs hM3' (fun s t hs hst => (hcap1 s t hs hst).2.2)
      (fun s hs => (hcap2 s hs).2.2.2) hτm0 hτ100 hτ hτR hsm
      (Real.rpow_nonneg h𝔟0.le _) hT hη0 hξ0 hJoin hstart hglob (fun r hr => (hjn r hr).2.1)
      hpre hrow hob' hCob.le hCpos.le hCV s i' hsj hlo hhi hlast hOrd hSL
  refine ⟨fun i hi hik hOrd _ hSL => ?_, fun j' hj'1 hj'2 hOrd _ hSL => ?_⟩
  · set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks' : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1) (k := s + 1)
          (by omega) (by omega) (not_lt.1 hc)
      · rw [h']
        exact lt_of_le_of_lt hik (hk.1 (Nat.lt_succ_self _))
    have hlast : s = j + 1 → i = k s := fun h' => le_antisymm (h' ▸ hik) hks'
    have e := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk.1 ω s i hks' hlt
    have hres := hcore s i hsj hks' hlt.le hlast hOrd (by rw [e]; exact hSL)
    rw [e] at hres
    exact hres
  · obtain ⟨s, rfl⟩ : ∃ s, j' = s + 1 := ⟨j' - 1, by omega⟩
    have e := stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω s
    have hres := hcore s (k (s + 1)) (by omega) (hk.1.monotone (Nat.le_succ s)) le_rfl
      (fun h' => absurd h' (by omega)) hOrd (by rw [e]; exact hSL)
    rw [e] at hres
    exact hres


end Anderson2D.Stage
