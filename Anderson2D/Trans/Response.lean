module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.LastResponse
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.PathEst
public import Anderson2D.Resp.Sources
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Trans.LegEntries
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdFail
public import Anderson2D.Trans.OrdRun
public import Anderson2D.Trans.Prefix
public import Anderson2D.Trans.RoundHost
public import Anderson2D.Trans.Rounds
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.Run

/-!
# The sources of the tested parts

The bounds (34.14) [trn:source] for every tested part and each of its pieces at the preceding
return.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-! ### The envelope on the tail of a leg -/

/-- The envelope is monotone in its two exponents. -/
private theorem response_env_mono {l : ℕ} [NeZero l] {d : RespData l} {t c t' c' : ℝ}
    (h : EnvLe d t c) (h1 : t ≤ t') (h2 : t + c ≤ t' + c') : EnvLe d t' c' := fun x =>
  ⟨(h x).1.trans (Real.exp_le_exp.2 h1), (h x).2.trans (Real.exp_le_exp.2 h2)⟩

/-- The exponents of the envelope from the start `s` of a leg, with the starting exponent
`E ≤ 3C_Xs`, against those from the later node `s + u`: `u ≥ 36C_X²`, `u ≥ 12C_Xs` and
`4C_X√γ ≤ 1`. -/
private theorem response_env_row {cx E s u v g : ℝ} (hcx : 1 ≤ cx) (hs : 0 ≤ s)
    (hE : E ≤ 3 * cx * s) (hu : 36 * cx ^ 2 ≤ u) (hu2 : 12 * cx * s ≤ u) (hv : 0 ≤ v)
    (hg : 4 * cx * g ≤ 1) :
    E + cx * (√(1 + (u + v)) + (u + v) * g) ≤ 2 * (s + u) + cx * (√(1 + v) + v * g) ∧
      E + cx * (√(1 + (u + v)) + (u + v) * g) + cx * (1 + Real.log (2 + (u + v))) ≤
        2 * (s + u) + cx * (√(1 + v) + v * g) + cx * (1 + Real.log (2 + v)) ∧
      E + cx * (√(1 + u) + u * g) + cx * (1 + Real.log (2 + u)) ≤ 2 * (s + u) + 0 := by
  have hcx0 : 0 < cx := by linarith
  have hu0 : 0 < u := by nlinarith
  have hucx : 36 * cx ≤ u := by nlinarith
  have hq : 0 ≤ √u := Real.sqrt_nonneg u
  have hqq := Real.sq_sqrt hu0.le
  have h1 : 6 * cx ≤ √u := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : cx * √u ≤ u / 6 := by nlinarith
  have h3 : cx * (u * g) ≤ u / 4 := by nlinarith [mul_le_mul_of_nonneg_right hg hu0.le]
  have h4 : ∀ w : ℝ, 0 ≤ w → √(1 + (u + w)) ≤ √u + √(1 + w) := fun w hw => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have q2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + w)
    nlinarith [mul_nonneg hq (Real.sqrt_nonneg (1 + w))]
  have h5 : Real.log (1 + u) ≤ 2 * √u := by
    have e : Real.log (1 + u) = 2 * Real.log √(1 + u) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have q := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < 1 + u))
    have q2 := h4 0 le_rfl
    rw [add_zero, add_zero, Real.sqrt_one] at q2
    rw [e]; linarith
  have h6 : ∀ w : ℝ, 0 ≤ w → Real.log (2 + (u + w)) ≤ Real.log (2 + w) + 2 * √u := fun w hw => by
    refine le_trans ?_ (add_le_add le_rfl h5)
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left (h4 v hv) hcx0.le
  have m2 := mul_le_mul_of_nonneg_left (h6 v hv) hcx0.le
  have m3 := mul_le_mul_of_nonneg_left (h4 0 le_rfl) hcx0.le
  have m4 := mul_le_mul_of_nonneg_left (h6 0 le_rfl) hcx0.le
  have h7 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have m5 := mul_le_mul_of_nonneg_left h7 hcx0.le
  rw [add_zero, add_zero, Real.sqrt_one] at m3
  rw [add_zero, add_zero] at m4
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ### Events of the past with finitely many values -/

/-- A function of a finite-valued variable with measurable fibres has measurable events. -/
private theorem response_factor {Ω β : Type*} {m : MeasurableSpace Ω} [Finite β] {f : Ω → β}
    (hf : ∀ b, MeasurableSet[m] {ω | f ω = b}) {p : Ω → Prop}
    (hp : ∀ ω ω', f ω = f ω' → p ω → p ω') : MeasurableSet[m] {ω | p ω} := by
  have e : {ω | p ω} = ⋃ b ∈ f '' {ω | p ω}, {ω | f ω = b} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨f ω, ⟨ω, h, rfl⟩, rfl⟩, fun ⟨_, ⟨ω', h, h1⟩, h2⟩ =>
      hp ω' ω (h1.trans h2.symm) h⟩
  rw [e]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun b _ => hf b

/-- The static selection is a function of the costs: its values are events of the past. -/
private theorem response_static_meas {Ω α : Type*} {m : MeasurableSpace Ω} [Fintype α]
    (G : ℕ → SimpleGraph α) (B : Ω → α → ℝ) (θ : ℕ → ℝ) (hB : ∀ x, Measurable[m] fun ω => B ω x)
    (h : ℕ) (U : Finset α) : MeasurableSet[m] {ω | staticSel G (B ω) θ h = U} := by
  classical
  have key : ∀ q : Ω → α → Prop, (∀ x, MeasurableSet[m] {ω | q ω x}) → ∀ X U : Finset α,
      MeasurableSet[m] {ω | ∀ x, (x ∈ X ∧ q ω x) ↔ x ∈ U} := by
    intro q hq X U
    have e : {ω | ∀ x, (x ∈ X ∧ q ω x) ↔ x ∈ U} =
        ⋂ x, {ω | (x ∈ X ∧ q ω x) ↔ x ∈ U} := by ext; simp
    rw [e]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ X <;> by_cases hU : x ∈ U
    · simpa [hx, hU] using hq x
    · simp only [hx, hU, true_and, iff_false]
      exact (hq x).compl
    · simp [hx, hU]
    · simp [hx, hU]
  induction h generalizing U with
  | zero =>
    have e : {ω | staticSel G (B ω) θ 0 = U} =
        {ω | ∀ x, (x ∈ (Finset.univ : Finset α) ∧ 0 < B ω x) ↔ x ∈ U} := by
      ext ω
      simp only [Set.mem_ofPred_eq, staticSel, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    exact key _ (fun x => measurableSet_lt measurable_const (hB x)) _ _
  | succ h ih =>
    have e : {ω | staticSel G (B ω) θ (h + 1) = U} = ⋃ X : Finset α,
        {ω | staticSel G (B ω) θ h = X} ∩
          {ω | ∀ x, (x ∈ X ∧ θ (h + 1) < compWeight (G (h + 1)) X (B ω) x) ↔ x ∈ U} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_eq_left']
      simp only [staticSel, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    refine MeasurableSet.iUnion fun X => MeasurableSet.inter ?_ (key _ (fun x => ?_) X U)
    · exact ih X
    · refine measurableSet_lt measurable_const ?_
      unfold compWeight
      exact Finset.measurable_fun_sum _ fun y _ => hB y

/-! ### The stop of a leg -/

section Stop

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The common stop of a leg at the data `p`: the first node at which the run is dead or outside
the guard or, from the node `j'` on, one of the bounds of `StopBounds` fails. It is after the last
node `je` where all of them hold. -/
private theorem response_stop (p : RespPar) (r : Run l n Ωs) {gp : GuardPar}
    {aH Ng N0 AF D : ℝ} (hR : RunHyps r gp aH Ng N0 AF D) (Gs : ℕ → Spatial.CellGrid l)
    (j' je : ℕ) (hjn : r.k₀ + je < n) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ r.AliveBefore τ ∧ StopBounds p r τ j' Gs ∧
      ∀ ω, (∀ j ≤ je, ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (j' ≤ j → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ p.K0 ∧
          (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
          (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
          EnvLe (r.dat ω j) (2 * r.t j' + p.CX * (√(1 + (r.t j - r.t j')) +
            (r.t j - r.t j') * √r.γ)) (p.CX * (1 + Real.log (2 + (r.t j - r.t j')))))) →
        τ ω = je + 1 := by
  let e1 : ℕ → ℝ := fun j => 2 * r.t j' + p.CX * (√(1 + (r.t j - r.t j')) +
    (r.t j - r.t j') * √r.γ)
  let e2 : ℕ → ℝ := fun j => p.CX * (1 + Real.log (2 + (r.t j - r.t j')))
  let Q : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
      (j' ≤ j → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ p.K0 ∧
        (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
        (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (e1 j) (e2 j))
  have hQm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω} := by
    intro j
    have m0 := unifLegGood_aliveGuard_meas r gp aH Ng N0 AF D hR j
    have m1 := fun (a : ℕ) (b : ℝ) =>
      unifLegGood_nt_meas r gp aH Ng N0 AF D hR j p.sc (Gs j) {a} fun _ => b
    have m2 := unifLegGood_envLe_meas r gp aH Ng N0 AF D hR j (e1 j) (e2 j)
    have m3 : MeasurableSet[gridPast (r.k₀ + j)]
        {ω : GridSpace (Site l) n Ωs | (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j))} :=
      @MeasurableSet.const _ (gridPast (r.k₀ + j))
        ((Gs j).Comparable p.κm p.κp (1 / √(remVar r.γ (r.t j) / (1 / r.γ))))
    by_cases hj : j' ≤ j
    · have e : {ω | Q j ω} = {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
          ({ω | (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j))} ∩
          ({ω | (∀ jj ∈ ({0} : Finset ℕ), (r.dat ω j).J jj ≤ p.K0) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({60} : Finset ℕ), (r.dat ω j).J jj ≤ p.K60) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({120} : Finset ℕ), (r.dat ω j).J jj ≤ p.K120) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({2 * p.sc.k} : Finset ℕ), (r.dat ω j).J jj ≤ p.Ck) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          {ω | EnvLe (r.dat ω j) (e1 j) (e2 j)}))))) := by
        ext ω
        simp only [Q, hj, true_imp_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Finset.mem_singleton, forall_eq]
        constructor
        · rintro ⟨a, b, c0, c1, c2, c3, c4, c5⟩
          exact ⟨a, b, ⟨c0, c4⟩, ⟨c1, c4⟩, ⟨c2, c4⟩, ⟨c3, c4⟩, c5⟩
        · rintro ⟨a, b, ⟨c0, c4⟩, ⟨c1, -⟩, ⟨c2, -⟩, ⟨c3, -⟩, c5⟩
          exact ⟨a, b, c0, c1, c2, c3, c4, c5⟩
      rw [e]
      exact m0.inter (m3.inter ((m1 0 _).inter ((m1 60 _).inter ((m1 120 _).inter
        ((m1 (2 * p.sc.k) _).inter m2)))))
    · have e : {ω | Q j ω} =
          {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} := by
        ext ω
        simp [Q, hj]
      rw [e]
      exact m0
  obtain ⟨τ, hτ, hal, hbef, hfull⟩ :=
    unifLegGood_stop r Q (je + 1) hQm (by omega) fun j ω h => h.1
  exact ⟨τ, hτ, hal, fun ω j hj hjτ => (hbef ω j hjτ).2 hj, fun ω h =>
    hfull ω fun j hj => h j (by omega)⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first node of a leg from `C` times its start time on, on a grid of mesh at most one. -/
private theorem response_node (r : Run l n Ωs) {jT : ℕ} {C : ℝ} (hC : 1 < C)
    (hmesh : r.g.mesh ≤ 1) (h0 : 0 < r.t 0) (hT : C * r.t 0 ≤ r.t jT) :
    ∃ j' ≤ jT, C * r.t 0 ≤ r.t j' ∧ r.t j' ≤ C * r.t 0 + 1 := by
  classical
  have hex : ∃ j, C * r.t 0 ≤ r.t j := ⟨jT, hT⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hT, Nat.find_spec hex, ?_⟩
  have h1 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    nlinarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h1
  have h2 := Nat.find_min hex (m := i) (by omega)
  have h3 := step_le_mesh r.g (r.k₀ + i)
  rw [hi]
  change r.t (i + 1) - r.t i ≤ _ at h3
  change r.t (i + 1) ≤ _
  linarith [not_le.1 h2]

end Stop

/-! ### The run on the leg before a round -/

section Host

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M B δ : ℝ}

/-- The conditions on the large constant `B` and the small constant `δ` of the rows that the
sources at the rounds read, for the constants `η, C_a, a_max` of the source bounds. -/
structure Response_Const (lo : TrnLow) (pr : CenPar) (B δ η Ca amax : ℝ) : Prop where
  /-- `1 ≤ C_X`. -/
  cx : 1 ≤ lo.CX
  /-- `0 ≤ C_q`. -/
  cq : 0 ≤ lo.Cq
  /-- `10 ≤ D₂`. -/
  d2 : 10 ≤ lo.D₂
  /-- `C_q + 2 ≤ C₁`. -/
  c1 : lo.Cq + 2 ≤ pr.C₁
  /-- `1 ≤ R_*`. -/
  rs : 1 ≤ pr.Rs
  /-- `0 < c₃ ≤ 1`. -/
  c3 : 0 < pr.c₃ ∧ pr.c₃ ≤ 1
  /-- `1 ≤ H₃`. -/
  h3 : 1 ≤ pr.H₃
  /-- `B` is at least one, `C_q + 1`, `H₃` and `C_F`. -/
  large : 1 ≤ B ∧ lo.Cq + 1 ≤ B ∧ pr.H₃ ≤ B ∧ lo.CF ≤ B
  /-- `0 < δ ≤ 1` and `4C_Xδ ≤ 1`. -/
  small : 0 < δ ∧ δ ≤ 1 ∧ 4 * lo.CX * δ ≤ 1
  /-- `0 < η` and `δ ≤ η`. -/
  eta : 0 < η ∧ δ ≤ η
  /-- The restart at `(203 + 36C_X²)t_{s−1}` is before `min(η, 1)T`. -/
  restart : (204 + 36 * lo.CX ^ 2) * δ ≤ min η 1
  /-- The clusters. -/
  cluster : (30 * pr.C₁ + 4 * lo.D₂ + 40) * δ ≤ η
  /-- `0 ≤ C_a` and `C_aδ ≤ 1`. -/
  ca : 0 ≤ Ca ∧ Ca * δ ≤ 1
  /-- `δ ≤ a_max`. -/
  amax : δ ≤ amax

/-- The start of the leg before `t_s`: `t_{s−1} ≥ C₁Λ`, and the starting logarithm `L_{s−1}` is at
most `t_{s−1}`. -/
private theorem response_start (hok : h.OK lo pr e M) {η Ca amax : ℝ}
    (hc : Response_Const lo pr B δ η Ca amax)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) {s : ℕ} (h1 : 1 ≤ s) (h5 : s ≤ 500) :
    tN h.R (lvJ pr M + s - 1) = roundTime pr.C₁ pr.Rs M (s - 1) ∧
      tN h.R (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s ∧
      pr.C₁ * Real.log M ≤ roundTime pr.C₁ pr.Rs M (s - 1) ∧
      stL pr.c₃ pr.C₁ pr.Rs M s ≤ roundTime pr.C₁ pr.Rs M (s - 1) ∧
      0 ≤ stL pr.c₃ pr.C₁ pr.Rs M s := by
  have hH := hrow.two_le
  have hM1 := hrow.one_le
  have hΛ : 1 ≤ Real.log M := hc.large.1.trans hrow.log
  have hC1 : 1 ≤ pr.C₁ := by linarith [hc.c1, hc.cq]
  have hCΛ : 1 ≤ pr.C₁ * Real.log M := one_le_mul_of_one_le_of_one_le hC1 hΛ
  have hlev : pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ hc.rs)
  have hD1 : 1 ≤ Transmission.transD M := Real.one_le_rpow hM1 (by norm_num)
  have h0 : levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) ≤ roundTime pr.C₁ pr.Rs M (s - 1) := by
    unfold roundTime
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hD1 (by positivity))
  refine ⟨?_, ?_, hlev.trans h0, ?_, ?_⟩
  · rw [hok.nodes.1 _ (by omega) (by omega), show lvJ pr M + s - 1 = lvJ pr M + (s - 1) by omega,
      roundHost_lvT]
  · rw [hok.nodes.1 _ (by omega) (by omega), roundHost_lvT]
  · unfold stL
    split_ifs with hs
    · exact h0
    · obtain ⟨q1, q2, q3, -⟩ := hrow.rnd (s - 1) (by omega) (by omega)
      refine mul_le_of_le_one_left q1.le ?_
      exact (mul_le_of_le_one_left q2.le hc.c3.2).trans (q3.trans hc.small.2.1)
  · unfold stL
    split_ifs with hs
    · linarith
    · obtain ⟨q1, q2, -⟩ := hrow.rnd (s - 1) (by omega) (by omega)
      exact mul_nonneg (mul_nonneg hc.c3.1.le q2.le) q1.le

/-- (34.13) [trn:logs] at the constant `H₃` is at most `ηa_st_s`. -/
private theorem response_cap (hok : h.OK lo pr e M) {η Ca amax : ℝ}
    (hc : Response_Const lo pr B δ η Ca amax)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) {s : ℕ} (h1 : 1 ≤ s) (h5 : s ≤ 500) :
    logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s ≤ η * roundA M s * roundTime pr.C₁ pr.Rs M s := by
  obtain ⟨-, -, -, -, hst⟩ := response_start hok hc hrow h1 h5
  obtain ⟨hT, ha, -, -, -, -, -, -, r9, -⟩ := hrow.rnd s h1 h5
  have hΛ : 1 ≤ Real.log M := hc.large.1.trans hrow.log
  have haT : 0 < roundA M s * roundTime pr.C₁ pr.Rs M s := mul_pos ha hT
  have hbase : 0 ≤ 1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M s + √(roundTime pr.C₁ pr.Rs M s) +
      roundTime pr.C₁ pr.Rs M s / √(h.K M) := by positivity
  have q1 : logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s ≤ logT B pr.c₃ pr.C₁ pr.Rs M (h.K M) s :=
    mul_le_mul_of_nonneg_right hc.large.2.2.1 hbase
  have q2 : 0 ≤ logT B pr.c₃ pr.C₁ pr.Rs M (h.K M) s :=
    mul_nonneg (by linarith [hc.large.1]) hbase
  have q3 : roundRtest pr.c₃ pr.C₁ pr.Rs M s ≤ roundA M s * roundTime pr.C₁ pr.Rs M s := by
    unfold roundRtest
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right hc.c3.2 haT.le
    linarith
  calc _ ≤ logT B pr.c₃ pr.C₁ pr.Rs M (h.K M) s * Real.log M :=
        q1.trans (le_mul_of_one_le_right q2 hΛ)
    _ ≤ δ * (roundA M s * roundTime pr.C₁ pr.Rs M s) :=
        r9.trans (mul_le_mul_of_nonneg_left q3 hc.small.1.le)
    _ ≤ η * (roundA M s * roundTime pr.C₁ pr.Rs M s) :=
        mul_le_mul_of_nonneg_right hc.eta.2 haT.le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- one stop and the bounds of the run, the scale and the leg are proved together
/-- The run on the leg from `t_{s−1}` to `t_s`, restarted at the first node `j'` after
`(203 + 36C_X²)t_{s−1}`: there is one stop such that, for every event `W` of the past at the start
of the evolution, the premises of the source bounds on the run and on the scale `a_s` hold, and on
`W` the bounds (34.13) [trn:logs] of the leg put the history in the start event, with its stop
after the node of `t_s` and the entries below `ηa_st_s`. -/
private theorem response_run (hok : h.OK lo pr e M) {η Ca amax cv N0 : ℝ}
    (hc : Response_Const lo pr B δ η Ca amax)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L))
    (hcv : pr.cv ≤ cv) (hN : N0 ≤ pr.N0) (hAF : 0 ≤ pr.AF) {s : ℕ} (h1 : 1 ≤ s) (h5 : s ≤ 500) :
    ∃ (Ng : ℝ) (σ : h.Ω → ℕ) (j' jT : ℕ), jT = h.R.ret (lvJ pr M + s) - h.R.ret (lvJ pr M + s - 1) ∧
      (h.R.leg (lvJ pr M + s - 1)).t jT = roundTime pr.C₁ pr.Rs M s ∧
      (h.R.leg (lvJ pr M + s - 1)).t 0 = roundTime pr.C₁ pr.Rs M (s - 1) ∧
      (h.R.leg (lvJ pr M + s - 1)).γ = 1 / h.K M ∧
      h.R.ret 0 ≤ (h.R.leg (lvJ pr M + s - 1)).k₀ + j' ∧
      (h.R.leg (lvJ pr M + s - 1)).t j' < (h.R.leg (lvJ pr M + s - 1)).t jT ∧
      ScaleOK (h.R.leg (lvJ pr M + s - 1)) j' jT (roundA M s) η Ca amax ∧
      ∀ W : Set h.Ω, MeasurableSet[gridPast (h.R.ret 0)] W →
        RunInput ⟨lo.gp, lo.aH, lo.CX, lo.Kt, lo.Kt, lo.Kt, lo.κm, lo.κp,
          refSched (4 * pr.k) (1 / pr.H₂) pr.H₂, 1 / pr.H₂, pr.H₂, pr.H₂⟩ lo.pow cv Ng N0 pr.AF
          (h.R.leg (lvJ pr M + s - 1)) σ j' (h.Gl (lvJ pr M + s - 1))
          (W ∩ ({ω | j' < σ ω} ∩ {ω | EnvLe ((h.R.leg (lvJ pr M + s - 1)).dat ω j')
            (2 * (h.R.leg (lvJ pr M + s - 1)).t j') 0})) ∧
        ∀ ω ∈ W, h.Ent lo pr M s ω →
          ω ∈ W ∩ ({ω | j' < σ ω} ∩ {ω | EnvLe ((h.R.leg (lvJ pr M + s - 1)).dat ω j')
            (2 * (h.R.leg (lvJ pr M + s - 1)).t j') 0}) ∧ jT < σ ω ∧
          ∀ θ, CapOn (h.R.leg (lvJ pr M + s - 1)) ω jT θ
            (η * roundA M s * (h.R.leg (lvJ pr M + s - 1)).t jT) := by
  classical
  obtain ⟨Ng, hhyp⟩ := hok.hyps
  obtain ⟨ht0, htT, hC1, hst, hst0⟩ := response_start hok hc hrow h1 h5
  have hcap := response_cap hok hc hrow h1 h5
  obtain ⟨hT, ha, ha1, r4, r5, r6, r7, r8, -, -⟩ := hrow.rnd s h1 h5
  obtain ⟨hδ0, hδ1, hδx⟩ := hc.small
  have hCX := hc.cx
  have hCq := hc.cq
  have hM0 : 0 < M := by linarith [hrow.one_le]
  have hΛ : 1 ≤ Real.log M := hc.large.1.trans hrow.log
  have hK1 := hrow.oneK
  have hK0 : 0 < h.K M := by linarith
  have hH := hrow.two_le
  obtain ⟨i, hi⟩ : ∃ i, i = lvJ pr M + s - 1 := ⟨_, rfl⟩
  have hi1 : lvJ pr M + s = i + 1 := by omega
  rw [← hi] at ht0 ⊢
  rw [hi1] at htT ⊢
  -- the leg
  obtain ⟨r, hr⟩ : ∃ r, r = h.R.leg i := ⟨_, rfl⟩
  obtain ⟨jT, hjT⟩ : ∃ jT, jT = h.R.ret (i + 1) - h.R.ret i := ⟨_, rfl⟩
  have hcoh := hok.coh
  have hk0 : r.k₀ = h.R.ret i := by rw [hr]; exact hcoh.2.1 _
  have hg : r.g = (h.R.leg 0).g := by rw [hr]; exact (hcoh.2.2.1 i).2.2.2.1
  have hγ : r.γ = 1 / h.K M := by rw [hr]; exact (hcoh.2.2.1 i).2.1.trans hok.scale.2
  have hret : h.R.ret i < h.R.ret (i + 1) := hcoh.1 (Nat.lt_succ_self _)
  have hkT : r.k₀ + jT = h.R.ret (i + 1) := by omega
  have ht0' : r.t 0 = tN h.R i := by
    unfold Run.t tN
    rw [hg, hk0, add_zero]
  have htT' : r.t jT = tN h.R (i + 1) := by
    unfold Run.t tN
    rw [hg, hkT]
  have hRH := hhyp i
  rw [← hr] at hRH ⊢
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hmono : Monotone r.t := fun a b hab => chain_time_mono _ (by omega)
  -- the scales
  obtain ⟨t₀, htd⟩ : ∃ t₀, t₀ = roundTime pr.C₁ pr.Rs M (s - 1) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = roundTime pr.C₁ pr.Rs M s := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a, a = roundA M s := ⟨_, rfl⟩
  rw [← htd] at ht0 hC1 hst r7 ⊢
  rw [← hTd] at htT hT r4 r6 r7 r8 hcap ⊢
  rw [← had] at ha ha1 r4 r5 r6 hcap ⊢
  rw [ht0] at ht0'
  rw [htT] at htT'
  have hC₁ : 2 ≤ pr.C₁ := by linarith [hc.c1]
  have hCΛ : (lo.Cq + 2) * Real.log M ≤ t₀ :=
    (mul_le_mul_of_nonneg_right hc.c1 (by linarith)).trans hC1
  have hΛt : Real.log M ≤ t₀ := by nlinarith
  have ht1 : 1 ≤ t₀ := hΛ.trans hΛt
  have hlogK : Real.log (h.K M) ≤ t₀ := by
    obtain ⟨⟨-, -, hK2, -, -⟩, -⟩ := hok.range
    have h2 := Real.log_le_log hK0 hK2
    rw [Real.log_mul (by linarith) hM0.ne'] at h2
    have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < lo.Cq + 1)
    nlinarith
  obtain ⟨Cr, hCr⟩ : ∃ Cr, Cr = 203 + 36 * lo.CX ^ 2 := ⟨_, rfl⟩
  have hCr0 : 203 ≤ Cr := by nlinarith [sq_nonneg lo.CX]
  have hrest : Cr * t₀ + 1 ≤ min η 1 * T := by
    have q1 : (Cr + 1) * t₀ ≤ (Cr + 1) * (δ * T) := mul_le_mul_of_nonneg_left r7 (by linarith)
    have q2 := mul_le_mul_of_nonneg_right hc.restart hT.le
    have q3 : Cr + 1 = 204 + 36 * lo.CX ^ 2 := by rw [hCr]; ring
    rw [q3] at q1
    calc Cr * t₀ + 1 ≤ (204 + 36 * lo.CX ^ 2) * t₀ := by rw [← q3]; linarith
      _ ≤ (204 + 36 * lo.CX ^ 2) * δ * T := by linarith
      _ ≤ _ := q2
  have hrestη : Cr * t₀ + 1 ≤ η * T :=
    hrest.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le)
  have ht2 : 2 ≤ t₀ := by nlinarith
  have hrestT : Cr * t₀ + 1 < T := by
    have q1 : (Cr + 1) * t₀ ≤ (Cr + 1) * (δ * T) := mul_le_mul_of_nonneg_left r7 (by linarith)
    have q2 := mul_le_mul_of_nonneg_right (hc.restart.trans (min_le_right _ _)) hT.le
    have q3 : Cr + 1 = 204 + 36 * lo.CX ^ 2 := by rw [hCr]; ring
    rw [← q3] at q2
    linarith
  -- `√γ ≤ δa`
  have hsK : √r.γ ≤ δ * a := by
    have q1 : 0 < √(h.K M) := Real.sqrt_pos.2 hK0
    rw [hγ, Real.sqrt_div zero_le_one, Real.sqrt_one, div_le_iff₀ q1, mul_assoc]
    exact r5
  have hsK0 : 0 ≤ √r.γ := Real.sqrt_nonneg _
  have hg4 : 4 * lo.CX * √r.γ ≤ 1 := by
    have q1 : √r.γ ≤ δ := hsK.trans (mul_le_of_le_one_right hδ0.le (ha1.trans hδ1))
    exact (mul_le_mul_of_nonneg_left q1 (by linarith)).trans hδx
  -- the restart
  have hNg : 1 ≤ Ng := by
    obtain ⟨-, -, -, -, h5, -⟩ := hRH.2.2.2.2.1
    refine le_trans ?_ h5
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L))
  have hmesh : r.g.mesh ≤ 1 := by
    obtain ⟨-, -, -, -, -, h6, -⟩ := hRH.2.2.2.2.1
    exact h6.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg (by linarith))
  obtain ⟨j', hj', hj1, hj2⟩ := response_node r (C := Cr) (by linarith) hmesh
    (by rw [ht0']; linarith) (jT := jT) (by rw [ht0', htT']; linarith)
  rw [ht0'] at hj1 hj2
  -- the stop
  obtain ⟨σ, hσ, hal, hsb, hfull⟩ := response_stop
    ⟨lo.gp, lo.aH, lo.CX, lo.Kt, lo.Kt, lo.Kt, lo.κm, lo.κp,
      refSched (4 * pr.k) (1 / pr.H₂) pr.H₂, 1 / pr.H₂, pr.H₂, pr.H₂⟩ r hRH (h.Gl i) j' jT
    (by
      rw [hkT]
      exact (hcoh.1.monotone (by omega : i + 1 ≤ lvJ pr M + 500)).trans_lt hok.nodes.2)
  have h0k : h.R.ret 0 ≤ r.k₀ + j' := by
    have := hcoh.1.monotone (Nat.zero_le i)
    omega
  have h203 : 203 * t₀ ≤ r.t j' :=
    (mul_le_mul_of_nonneg_right hCr0 (by linarith)).trans hj1
  refine ⟨Ng, σ, j', jT, hjT, htT', ht0', hγ, h0k, by rw [htT']; linarith,
    ⟨hj', ?_, ha1.trans hc.amax, ?_, ?_⟩, fun W hW => ⟨?_, fun ω hω hent => ?_⟩⟩
  · calc Ca * √r.γ ≤ Ca * (δ * a) := mul_le_mul_of_nonneg_left hsK hc.ca.1
      _ = Ca * δ * a := by ring
      _ ≤ a := mul_le_of_le_one_left ha.le hc.ca.2
  · rw [htT']
    calc Ca ≤ Ca * (δ * (a ^ 2 * T)) := le_mul_of_one_le_right hc.ca.1 r4
      _ = Ca * δ * (a ^ 2 * T) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hc.ca.2
  · rw [htT']; linarith
  · -- the input of the run
    have hAm : MeasurableSet[gridPast (r.k₀ + j')]
        (W ∩ ({ω | j' < σ ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0})) :=
      (gridPast_mono h0k _ hW).inter ((unifLegGood_lt_meas r hσ j').inter
        (unifLegGood_envLe_meas r lo.gp lo.aH Ng pr.N0 pr.AF lo.pow hRH j' _ _))
    refine RunInput.mono (N0 := pr.N0) (cv := pr.cv) (D := lo.pow)
      ⟨hRH, ?_, hσ, hal, ?_, hAm, fun ω hω => hω.2, hsb⟩ subset_rfl hAm hN hcv le_rfl
    · rw [hγ, div_div_eq_mul_div, div_one]
      exact hok.vol.1
    · rw [hγ, one_div_one_div]
      linarith
  · -- the bounds of the leg
    unfold TrnHost.Ent at hent
    simp only [hi1, Nat.add_sub_cancel] at hent
    rw [← hr, ← hjT] at hent
    obtain ⟨hlc, henv, hln, hgg⟩ := hent
    have hleg := hgg.1 i (Nat.lt_succ_self _)
    rw [← hr, ← hjT] at hleg
    obtain ⟨E, hE⟩ : ∃ E, E = lo.CX * (1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M s) := ⟨_, rfl⟩
    rw [← hE] at henv
    have hE3 : E ≤ 3 * lo.CX * t₀ := by
      rw [hE]
      calc _ ≤ lo.CX * (3 * t₀) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by ring
    obtain ⟨u, hu⟩ : ∃ u, u = r.t j' - t₀ := ⟨_, rfl⟩
    have hut : (202 + 36 * lo.CX ^ 2) * t₀ ≤ u := by
      rw [hu]
      rw [hCr] at hj1
      linarith
    have hx2 : lo.CX ≤ lo.CX ^ 2 := by nlinarith
    have hu1 : 36 * lo.CX ^ 2 ≤ u := by nlinarith [sq_nonneg lo.CX]
    have hu2 : 12 * lo.CX * t₀ ≤ u :=
      (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)).trans hut
    have e2 : r.t j' = t₀ + u := by rw [hu]; ring
    have hσ1 : σ ω = jT + 1 := by
      refine hfull ω fun j hj => ⟨⟨(hleg j hj).1, (hleg j hj).2.1⟩, fun hjj => ?_⟩
      have hjj' := hmono hjj
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hln j hj (by rw [ht0]; exact h203.trans hjj')
      rw [hok.sched.1] at n6
      refine ⟨n1, n2, n3, n4, n5, n6, ?_⟩
      have hv : 0 ≤ r.t j - r.t j' := by linarith
      have e : r.t j - r.t 0 = u + (r.t j - r.t j') := by rw [hu, ht0']; ring
      have q := henv j hj
      rw [e] at q
      obtain ⟨w1, w2, -⟩ := response_env_row (s := t₀) (g := √r.γ) hCX (by linarith) hE3 hu1 hu2 hv
        hg4
      rw [← e2] at w1 w2
      exact response_env_mono q w1 w2
    have hen0 : EnvLe (r.dat ω j') (2 * r.t j') 0 := by
      have e : r.t j' - r.t 0 = u := by rw [hu, ht0']
      have q := henv j' hj'
      rw [e] at q
      obtain ⟨-, -, w3⟩ := response_env_row (s := t₀) (g := √r.γ) hCX (by linarith) hE3 hu1 hu2
        le_rfl hg4
      rw [← e2] at w3
      refine response_env_mono q ?_ w3
      have : 0 ≤ lo.CX * (1 + Real.log (2 + u)) := by
        have := Real.log_nonneg (by nlinarith : 1 ≤ 2 + u)
        exact mul_nonneg (by linarith) (by linarith)
      linarith
    refine ⟨⟨hω, by change j' < σ ω; omega, hen0⟩, by omega, fun θ j hj _ => ?_⟩
    rw [htT']
    exact roundLegs_logCap_mono (hlc j hj) hcap

/-! ### One deterministic set -/

/-- An event that depends only on the marked set and on the residual cells is an event of the past
at the start. -/
private theorem response_warm_meas (hok : h.OK lo pr e M) {p : h.Ω → Prop}
    (hp : ∀ ω ω', (∀ j, (h.gdT pr M ω).act j = (h.gdT pr M ω').act j) →
      (h.rs ω).cells = (h.rs ω').cells → p ω → p ω') :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | p ω} := by
  have hw := hok.warmData.1
  refine response_factor (f := fun ω => ((h.gdT pr M ω).marked, (h.rs ω).cells)) ?_
    fun ω ω' he => ?_
  · rintro ⟨U, V⟩
    have e : {ω | ((h.gdT pr M ω).marked, (h.rs ω).cells) = (U, V)} =
        {ω | (h.gdT pr M ω).marked = U} ∩ ⋂ A, {ω | (h.rs ω).cells A = V A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_iInter,
        funext_iff]
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun A => (hw A).2.2.2 (V A))
    exact response_static_meas h.Gs (fun ω => (h.rs ω).B)
      (fun j => (Real.log M)⁻¹ ^ 2 * lvU pr M j) (fun A => (hw A).1) (lvJ pr M) U
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    refine hp ω ω' (fun j => ?_) h2
    ext x y
    change ((h.Ga j).Adj x y ∨ ((h.Gs j).Adj x y ∧ x ∈ (h.gdT pr M ω).marked ∧
      y ∈ (h.gdT pr M ω).marked)) ↔ ((h.Ga j).Adj x y ∨ ((h.Gs j).Adj x y ∧
        x ∈ (h.gdT pr M ω').marked ∧ y ∈ (h.gdT pr M ω').marked))
    rw [h1]

/-- The clusters cover the residual cells of the set, and every part is a cluster. -/
private theorem response_cl_all {p m : ℕ} {S : Finset (TileIndex h.N₁ h.N₂)} {ω : h.Ω}
    (hc : (comps ((h.gdT pr M ω).act p) S).card ≤ m) :
    (Finset.univ.biUnion fun c => roundHost_cl h pr M p m S c ω) = (h.rs ω).supp S ∧
      ∀ Q ∈ comps ((h.gdT pr M ω).act p) S, ∃ c, roundHost_cl h pr M p m S c ω =
        (h.rs ω).supp Q := by
  classical
  have hsurj : ∀ Q ∈ comps ((h.gdT pr M ω).act p) S, ∃ c, roundHost_cl h pr M p m S c ω =
      (h.rs ω).supp Q := by
    intro Q hQ
    obtain ⟨i, hi, hQi⟩ := List.getElem_of_mem (Finset.mem_toList.2 hQ)
    refine ⟨⟨i, by rw [Finset.length_toList] at hi; omega⟩, ?_⟩
    unfold roundHost_cl lastResponse_enum
    rw [List.getD_eq_getElem _ _ hi, hQi]
  refine ⟨?_, hsurj⟩
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, -, hx⟩
    obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.1 hx
    unfold lastResponse_enum at hA
    by_cases hl : (c : ℕ) < (comps ((h.gdT pr M ω).act p) S).toList.length
    · rw [List.getD_eq_getElem _ _ hl] at hA
      exact Finset.mem_biUnion.2
        ⟨A, graphs_subset (Finset.mem_toList.1 (List.getElem_mem hl)) hA, hx⟩
    · rw [List.getD_eq_default _ _ (not_lt.1 hl)] at hA
      exact absurd hA (Finset.notMem_empty A)
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨c, hc⟩ := hsurj _ (graphs_mem_comps.2 ⟨A, hA, rfl⟩)
    exact ⟨c, Finset.mem_univ _, by
      rw [hc]; exact Finset.mem_biUnion.2 ⟨A, graphs_self_mem _ hA, hxA⟩⟩

/-- The source bounds of §30.4 at the constants of the order: for every run with its premises, the
scale `a` and at most `V` clusters with `ma ≤ a₁`, outside conditional probability `V^{−D}` the
bounds hold at the end node with the regularizer `e^{−c_*aT}`. -/
def Response_Src (lo : TrnLow) (pr : CenPar) (θ a1 cs η Ca amax cv N0 : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
      (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput ⟨lo.gp, lo.aH, lo.CX, lo.Kt, lo.Kt, lo.Kt, lo.κm, lo.κp,
        refSched (4 * pr.k) (1 / pr.H₂) pr.H₂, 1 / pr.H₂, pr.H₂, pr.H₂⟩ lo.pow cv Ng N0 pr.AF r τ
        j' Gs A →
      ScaleOK r j' jT a η Ca amax → (M : ℝ) * a ≤ a1 → (M : ℝ) ≤ (l : ℝ) ^ 2 →
      (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
      (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ CapOn r ω jT θ (η * a * r.t jT) ∧
        ¬ ((∀ x, SourceBoundOn (r.dat ω jT)
            (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
            (Real.exp (-(cs * a * r.t jT))) (pr.k + 10) (srcOf lo.Sl pr.Hs)) ∧
          ∀ c, SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊
            (Real.exp (-(10 * cs * a * r.t jT))))} lo.pow

/-- The failure of the source bounds at one deterministic set `S`, with the bounds (34.11)
[trn:prev] on its parts, has probability at most `V^{−D}` with `D` the power of the run. -/
private theorem response_one (hok : h.OK lo pr e M) {η Ca amax a1 cs cv N0 θ : ℝ}
    (hc : Response_Const lo pr B δ η Ca amax)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L))
    (hcv : pr.cv ≤ cv) (hN : N0 ≤ pr.N0) (hAF : 0 ≤ pr.AF) (hδa : δ ≤ a1) (hcs : 0 < cs)
    (hc₂ : pr.c₂ ≤ cs) (hSl : 0 ≤ lo.Sl) (hHs : 0 ≤ pr.Hs)
    (hsrc : Response_Src lo pr θ a1 cs η Ca amax cv N0)
    {s : ℕ} (h1 : 1 ≤ s) (h5 : s ≤ 500) (S : Finset (TileIndex h.N₁ h.N₂)) :
    h.μ {ω | ω ∈ h.warm ∧ h.Ent lo pr M s ω ∧ h.TrnCand pr M ω s S ∧ ¬ h.RespS lo pr M s ω S} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-lo.pow)) := by
  classical
  by_cases hS : (S.card : ℝ) ≤ B * pVol h.L
  swap
  · refine le_of_eq_of_le ?_ zero_le
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro ω ⟨-, -, ⟨-, -, -, -, hcard, -⟩, -⟩
    refine hS (hcard.trans ?_)
    have q1 : dPow M (-(14 / 10)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_rpow hrow.one_le (by norm_num)) (by norm_num)
    have q2 : 0 ≤ pVol h.L := by linarith [hok.range.1.2.2.2.1]
    exact mul_le_mul hc.large.2.2.1 (mul_le_of_le_one_right q2 q1)
      (mul_nonneg q2 (Real.rpow_nonneg (Real.rpow_nonneg (by linarith [hrow.one_le]) _) _))
      (by linarith [hc.large.1])
  obtain ⟨Ng, σ, j', jT, hjT, htT, ht0, hγ, h0k, -, i2, hrun⟩ :=
    response_run hok hc hrow hcv hN hAF h1 h5
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊pr.H₃ * mPrev M s⌋₊ := ⟨_, rfl⟩
  have hm0 : 0 ≤ pr.H₃ * mPrev M s :=
    mul_nonneg (by linarith [hc.h3]) (roundHost_mPrev_nonneg hrow.one_le s)
  have hmle : (m : ℝ) ≤ pr.H₃ * mPrev M s := by rw [hm]; exact Nat.floor_le hm0
  obtain ⟨-, hma, hmK⟩ := roundHost_parts hrow hc.small.2.1 hc.large.2.2.1 h1 h5 hmle
  have hi : lvJ pr M + s - 1 = lvJ pr M + (s - 1) := by omega
  have hwd := hok.warmData
  obtain ⟨W, hW⟩ : ∃ W : Set h.Ω, W = h.warm ∩ {ω | ∑ A ∈ S, (h.rs ω).B A ≤ pr.H₃ * pVol h.L} :=
    ⟨_, rfl⟩
  have hWm : MeasurableSet[gridPast (h.R.ret 0)] W := by
    rw [hW]
    exact hwd.2.2.inter (measurableSet_le
      (Finset.measurable_fun_sum _ fun A _ => (hwd.1 A).1) measurable_const)
  obtain ⟨i1, hin⟩ := hrun W hWm
  have hp0 : 0 ≤ pVol h.L := by linarith [hok.range.1.2.2.2.1]
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
    unfold gridMeasure stdGauss; infer_instance
  have hKV : h.K M ≤ (h.L : ℝ) ^ 2 := by
    obtain ⟨-, -, -, -, ⟨-, -, q, -⟩, -⟩ := i1.1
    rwa [hγ, one_div_one_div] at q
  have key := hsrc h.L h.n h.Ωs h.P _ Ng σ j' jT _ _ (roundA M s) m
    (roundHost_cl h pr M (lvJ pr M + (s - 1)) m S) i1 i2 (hma.trans hδa) (hmK.trans hKV)
    (fun c U => ?_) (fun ω hω => ?_)
  rotate_left
  · refine gridPast_mono h0k _ (response_warm_meas (pr := pr) hok fun ω ω' q1 q2 q3 => ?_)
    unfold roundHost_cl Resid.supp at q3 ⊢
    rw [← q1, ← q2]
    exact q3
  · have hω1 := hω.1
    rw [hW] at hω1
    rw [hγ, htT]
    exact roundHost_clusterOK hok hrow hc.d2 (by linarith [hc.c1, hc.cq]) hc.large.2.1 hc.large.1
      hc.large.2.2.1 hc.small.1 hc.small.2.1 hc.cluster h1 h5 hmle hω1.1
      (hω1.2.trans (mul_le_mul_of_nonneg_right hc.large.2.2.1 hp0)) hS
  refine (measure_mono ?_).trans (key.trans (mul_le_of_le_one_right' prob_le_one))
  rintro ω ⟨hwarm, hent, hcand, hbad⟩
  obtain ⟨-, -, -, hBS, -, -, -, -, hcomp⟩ := hcand
  obtain ⟨g1, g2, g3⟩ := hin ω (by rw [hW]; exact ⟨hwarm, hBS⟩) hent
  refine ⟨g1, g2, g3 θ, ?_⟩
  rintro ⟨f1, f2⟩
  refine hbad ?_
  rw [hi] at hcomp
  obtain ⟨u1, u2⟩ := response_cl_all (h := h) (pr := pr) (M := M) (m := m)
    (by rw [hm]; exact Nat.le_floor hcomp)
  rw [u1, htT] at f1
  rw [htT] at f2
  obtain ⟨hT, ha, -⟩ := hrow.rnd s h1 h5
  have hreg : ∀ b : ℝ, pr.c₂ ≤ b → Real.exp (-(b * roundA M s * roundTime pr.C₁ pr.Rs M s)) ≤
      Real.exp (-(pr.c₂ * roundA M s * roundTime pr.C₁ pr.Rs M s)) := fun b hb => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (mul_pos ha hT).le
  have hdat : h.dR ω (lvJ pr M + s) = (h.R.leg (lvJ pr M + s - 1)).dat ω jT := by
    rw [hjT]
    rfl
  unfold TrnHost.RespS
  dsimp only
  rw [hdat]
  refine ⟨fun x => roundLegs_src_mono (f1 x) (hreg cs hc₂) (fun j => ?_) fun _ => le_rfl,
    fun Q hQ => ?_⟩
  · unfold srcOf
    split_ifs <;> assumption
  · rw [hi] at hQ
    obtain ⟨c, hc'⟩ := u2 Q hQ
    have g4 := f2 c
    rw [hc', hγ, div_div_eq_mul_div, div_one] at g4
    exact g4.trans (hreg _ (by linarith))

end Host

/-! ### The number of sets -/

/-- A union over at most `e^{C_Fp}` sets, each of failure at most `V^{−(91 + C_F)}`, with
`p = 1 + log V` and `C_F ≤ 30 log V`. -/
private theorem response_count {L : ℕ} [NeZero L] {CF p N : ℝ}
    (hp : p = pVol L) (hV : CF ≤ 30 * (p - 1)) (hN : N ≤ Real.exp (CF * p)) :
    N * ((L : ℝ) ^ 2) ^ (-(88 + CF + 3)) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have h1 : Real.log ((L : ℝ) ^ 2) = p - 1 := by rw [hp]; unfold pVol; ring
  have h2 : ∀ x : ℝ, ((L : ℝ) ^ 2) ^ x = Real.exp ((p - 1) * x) := fun x => by
    rw [Real.rpow_def_of_pos hL, h1]
  rw [h2, h2]
  refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-! ### The constants -/

/-- The constants `B`, `δ` of the rows exist beyond the constants of the run and of the source
bounds. -/
private theorem response_const_exists {lo : TrnLow} {pr : CenPar} {η Ca amax a1 : ℝ}
    (cx : 1 ≤ lo.CX) (cq : 0 ≤ lo.Cq) (d2 : 10 ≤ lo.D₂) (cF : 0 ≤ lo.CF) (c1 : lo.Cq + 2 ≤ pr.C₁)
    (rs : 1 ≤ pr.Rs) (c3 : 0 < pr.c₃ ∧ pr.c₃ ≤ 1) (h3 : 1 ≤ pr.H₃) (hη : 0 < η) (hCa : 0 < Ca)
    (ham : 0 < amax) (ha1 : 0 < a1) :
    ∃ B δ : ℝ, Response_Const lo pr B δ η Ca amax ∧ 2 * δ ≤ a1 := by
  have hle : ∀ {x y z : ℝ}, 0 < x → y ≤ z / x → x * y ≤ z := fun hx hy => by
    rwa [le_div_iff₀ hx, mul_comm] at hy
  have hm : 0 < min η 1 := lt_min hη one_pos
  have p1 : 0 < 204 + 36 * lo.CX ^ 2 := by positivity
  have p2 : 0 < 30 * pr.C₁ + 4 * lo.D₂ + 40 := by linarith
  have p3 : 0 < 4 * lo.CX := by linarith
  have q1 : 0 < min η 1 / (204 + 36 * lo.CX ^ 2) := by positivity
  have q2 : 0 < η / (30 * pr.C₁ + 4 * lo.D₂ + 40) := by positivity
  have q3 : 0 < 1 / (4 * lo.CX) := by positivity
  have q4 : 0 < 1 / Ca := by positivity
  obtain ⟨δ, h0, d1, e2, e3, e4, e5, e6⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ ≤ min η 1 / (204 + 36 * lo.CX ^ 2) ∧ δ ≤ η / (30 * pr.C₁ + 4 * lo.D₂ + 40) ∧
      δ ≤ 1 / (4 * lo.CX) ∧ δ ≤ 1 / Ca ∧ δ ≤ amax ∧ δ ≤ min (a1 / 2) (min η 1) :=
    ⟨min (min η 1 / (204 + 36 * lo.CX ^ 2)) (min (η / (30 * pr.C₁ + 4 * lo.D₂ + 40))
      (min (1 / (4 * lo.CX)) (min (1 / Ca) (min amax (min (a1 / 2) (min η 1)))))),
      lt_min q1 (lt_min q2 (lt_min q3 (lt_min q4 (lt_min ham (lt_min (half_pos ha1) hm))))),
      min_le_left _ _, by simp, by simp, by simp, by simp, by simp⟩
  have e7 := e6.trans (min_le_right _ _)
  exact ⟨1 + lo.Cq + pr.H₃ + lo.CF, δ, ⟨cx, cq, d2, c1, rs, c3, h3,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨h0, e7.trans (min_le_right _ _), hle p3 e3⟩, ⟨hη, e7.trans (min_le_left _ _)⟩, hle p1 d1,
    hle p2 e2, ⟨hCa.le, hle hCa e4⟩, e5⟩, by linarith [e6.trans (min_le_left _ _)]⟩

/-- The range of `K` and `p` at a larger constant. -/
private theorem response_range {C B M K p : ℝ} (h : TrnRange C M K p) (hC : 0 < C) (hCB : C ≤ B)
    (hM : 0 < M) : TrnRange B M K p := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  have hK0 : 0 ≤ K := (mul_nonneg_iff_of_pos_left hC).1
    ((div_nonneg hM.le (by linarith : 0 ≤ Real.log M)).trans r2)
  exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_right hCB hK0),
    r3.trans (mul_le_mul_of_nonneg_right hCB hM.le), r4,
    r5.trans (mul_le_mul_of_nonneg_right hCB hM.le)⟩

/-! ### The sources at the rounds -/

/-- In the order of the constants: the rows of the size `M` with the constants of the source bounds,
and the source bounds themselves, for every evolution at the low data of the outputs. -/
private theorem response_setup (lo : TrnLow) (hlo : lo.OK)
    (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) :
    ForTrn' lo fun lo pr e M h => h.OK lo pr e M ∧ ∃ B δ θ a1 cs η Ca amax cv N0 : ℝ,
      Response_Const lo pr B δ η Ca amax ∧ RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L) ∧
      (0 < cv ∧ pr.cv ≤ cv) ∧ N0 ≤ pr.N0 ∧ 0 ≤ pr.AF ∧ 2 * δ ≤ a1 ∧ (0 < cs ∧ pr.c₂ ≤ cs) ∧
      0 ≤ lo.Sl ∧ 0 ≤ pr.Hs ∧ Response_Src lo pr θ a1 cs η Ca amax cv N0 := by
  refine run_of_out hlo ?_
  have hlow := fun kt => inner_sources_low' hR lo.toLowPar hlo.1 kt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, hCF, -⟩ := hlo.1
  unfold InLow
  refine Eventually.of_forall fun kt => ?_
  filter_upwards [hlow kt, eventually_ge_atTop (0 : ℝ)] with sl hlow hsl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  have hlow := hlow c hc cx hcx
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  obtain ⟨θ, -, -, hlow⟩ := hlow k hk
  refine Eventually.of_forall fun H₁ => ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  refine Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlow H₂ hH₂] with Hs hHs hsrc
  obtain ⟨a1, cs, η, Ca, amax, cvol, ha1, hcs, -, hη, hCa, hamax, -, hcvol, AF0, hsrc⟩ := hsrc
  filter_upwards [eventually_ge_atTop (lo.Cq + 2)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  filter_upwards [Ioc_mem_nhdsGT hcs] with c₂ hc₂
  filter_upwards [Ioc_mem_nhdsGT one_pos] with c₃ hc₃
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  filter_upwards [Ioc_mem_nhdsGT hcvol] with cv hcv
  filter_upwards [eventually_ge_atTop AF0, eventually_ge_atTop (0 : ℝ)] with AF hAF hAF0
  obtain ⟨N0', hsrc⟩ := hsrc AF hAF
  filter_upwards [eventually_ge_atTop N0'] with N0 hN0
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar,
    pr = ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ := ⟨_, rfl⟩
  obtain ⟨lo', hlo'⟩ : ∃ lo' : TrnLow, lo' = lo.out kt sl c cx H₂ := ⟨_, rfl⟩
  obtain ⟨B, δ, hconst, hδa⟩ := response_const_exists (lo := lo') (pr := pr) (η := η) (Ca := Ca)
    (amax := amax) (a1 := a1) (by rw [hlo']; exact hcx) (by rw [hlo']; exact zero_le_one.trans hCq)
    (by rw [hlo']; exact hD₂) (by rw [hlo']; exact hCF) (by rw [hlo', hpr]; exact hC₁)
    (by rw [hpr]; exact one_le_two.trans hRs) (by rw [hpr]; exact hc₃) (by rw [hpr]; exact hH₃) hη
    (by linarith) hamax ha1
  filter_upwards [roundHost_rows pr (D₂ := lo'.D₂) (B := B) (δ := δ)
    (by linarith [hconst.c1, hconst.cq]) (by rw [hpr]; change 1 < Rs; linarith)
    (by rw [hpr]; exact hτ) hconst.c3.1 hconst.d2 hconst.large.1 hconst.small.1,
    eventually_gt_atTop (0 : ℝ)] with M hrows hM0 h hok
  rw [← hpr] at hok ⊢
  refine ⟨hok, B, δ, θ, a1, cs, η, Ca, amax, cvol, N0', ?_⟩
  rw [← hlo'] at hok ⊢
  exact ⟨hconst, hrows _ _ (response_range hok.range.1 (by linarith [hconst.cq])
    hconst.large.2.1 hM0), ⟨hcvol, hcv.2⟩, hN0, hAF0, hδa, ⟨hcs, hc₂.2⟩,
    by rw [hlo']; exact hsl, hHs, by rw [hlo', hpr]; exact hsrc⟩

/-- The constant `B` against the volume: `B ≤ Λ ≤ t_1` and `100t_1 ≤ p` give `B ≤ 30(p − 1)`. -/
private theorem response_volume {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M B δ : ℝ}
    (hok : h.OK lo pr e M) (hδ : 0 < δ ∧ δ ≤ 1) (hB : 1 ≤ B)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) : B ≤ 30 * (pVol h.L - 1) := by
  obtain ⟨hT, ha, ha1', -, -, r6, -, r8, -⟩ := hrow.rnd 1 le_rfl (by norm_num)
  have q1 : roundA M 1 * roundTime pr.C₁ pr.Rs M 1 ≤ roundTime pr.C₁ pr.Rs M 1 :=
    mul_le_of_le_one_left hT.le (ha1'.trans hδ.2)
  have q2 : Real.log M ≤ roundA M 1 * roundTime pr.C₁ pr.Rs M 1 :=
    r6.trans (mul_le_of_le_one_left (mul_pos ha hT).le hδ.2)
  linarith [hok.vol.2, hrow.log]

/-- (34.14) [trn:source] for every tested component, on the parts of the preceding return. -/
theorem trn_response' (lo : TrnLow) (hlo : lo.OK)
    (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) :
    ForTrn' lo fun lo pr e M h => ∀ s, 1 ≤ s → s ≤ 500 →
    h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Ent lo pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.RespS lo pr M s ω S} ≤ h.small := by
  classical
  have hcount : ForTrn' lo fun lo' _ _ _ _ => lo'.CF = lo.CF :=
    inLow_range.mono fun _ _ _ _ _ _ _ _ _ _ => rfl
  refine ((response_setup lo hlo hR).and hcount).mono ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcount⟩ := hlo.1
  rintro lo' pr e M h ⟨⟨hok, B, δ, θ, a1, cs, η, Ca, amax, cv, N0, hconst, hrow, hcv, hN0, hAF, hδa,
    hcs, hSl, hHs, hsrc⟩, hCFe⟩ s h1 h5
  have hone : ∀ S : Finset (TileIndex h.N₁ h.N₂), h.μ {ω | ω ∈ h.warm ∧ h.Ent lo' pr M s ω ∧
      h.TrnCand pr M ω s S ∧ ¬ h.RespS lo' pr M s ω S} ≤
        ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-lo'.pow)) := fun S =>
    response_one hok hconst hrow hcv.2 hN0 hAF (by linarith [hconst.small.1]) hcs.1 hcs.2 hSl hHs
      hsrc h1 h5 S
  -- the volume
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (h.L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hpV : pVol h.L = 1 + Real.log V := by rw [hVdef]; rfl
  have hp1 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  have hCFp : lo'.CF ≤ 30 * (pVol h.L - 1) := hconst.large.2.2.2.trans
    (response_volume hok ⟨hconst.small.1, hconst.small.2.1⟩ hconst.large.1 hrow)
  -- the union over the sets
  have hcard := hcount h.N₁ h.N₂ (pVol h.L) (by
    have q1 : (0 : ℝ) < (h.N₁ : ℝ) * h.N₂ := by
      have := Nat.pos_of_ne_zero (NeZero.ne h.N₁)
      have := Nat.pos_of_ne_zero (NeZero.ne h.N₂)
      positivity
    rw [hpV]
    have := Real.log_le_log q1 (hok.count.trans_eq hVdef.symm)
    linarith) (by linarith)
  obtain ⟨F, hF⟩ : ∃ F, F = {S : Finset (TileIndex h.N₁ h.N₂) |
    S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} := ⟨_, rfl⟩
  have hFin : F.Finite := Set.toFinite F
  rw [← hF, Set.ncard_eq_toFinset_card F hFin] at hcard
  have hsub : {ω | ω ∈ h.Base lo' pr M ∧ h.Prev lo' pr e M s ω ∧ h.Arr lo' pr e M s ω ∧
      h.Ent lo' pr M s ω ∧ ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.RespS lo' pr M s ω S} ⊆
      ⋃ S ∈ hFin.toFinset, {ω | ω ∈ h.warm ∧ h.Ent lo' pr M s ω ∧ h.TrnCand pr M ω s S ∧
        ¬ h.RespS lo' pr M s ω S} := by
    rintro ω ⟨⟨w1, -, -, -, w2⟩, w3, -, w4, S, w5, w6⟩
    have w7 := w2 s (Finset.mem_Icc.2 ⟨h1, h5⟩) (fun s' g1 g2 => (w3 s' g1 g2).2.2) S w5
    refine Set.mem_iUnion₂.2 ⟨S, ?_, w1, w4, w7, w6⟩
    rw [Set.Finite.mem_toFinset, hF]
    exact ⟨w7.1, w7.2.2.1⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun S _ => hone S).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (response_count rfl hCFp (by rw [hCFe]; exact hcard))

end Anderson2D.Trans

end

end
