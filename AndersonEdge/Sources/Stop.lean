module

public import AndersonEdge.Sources.Net
public import AndersonEdge.Sources.Quot
public import AndersonEdge.Leg.Smooth

/-!
# The stop of the source estimates and families of coefficient spaces

§16.1 [sub:sources-1]: the bounds that the sources use before the stop of an interval, a finite
family of coefficient spaces with maps measurable at their start nodes, and the stop of one space
on one unit of time, §16.3 [sub:sources-3].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The hypotheses of the sources on a stopping index `τ` of an interval, §16.1 [sub:sources-1]: the
guard and the high tests before `τ`, the mass constant `K_V`, and `J₀, J_ν ≤ K_J` before `τ`. -/
structure SrcStop (S : LegStop) (KV KJ : ℝ) (ν : ℕ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (τ : GridSpace (Site l) n Ωs → ℕ) : Prop where
  /-- The parameters of the guard. -/
  gp_eq : L.gp = S.gp
  /-- `τ` is a stopping index. -/
  stop : L.IsStop τ
  /-- `τ` is at most the length of the interval. -/
  le_nT : ∀ ω, τ ω ≤ L.nT
  /-- The run is alive and inside the guard before `τ`. -/
  alive : L.AliveBefore τ
  /-- The high tests on the partition of the node before `τ`. -/
  matrix : ∀ ω j, j < τ ω → MatrixBounds S.sc (L.dat ω j) (L.t j) (L.Gs j)
  /-- The masses of balls of radius `Rℓ` before `τ`. -/
  mass : ∀ ω j, j < τ ω → ∀ a, ∀ R : ℝ, 1 ≤ R →
    ∑ b, (if (L.dat ω j).rho a b ≤ R then (L.dat ω j).mass b else 0) ≤ KV * R ^ 2
  /-- The low moments before `τ`. -/
  moments : ∀ ω j, j < τ ω → (L.dat ω j).J 0 ≤ KJ ∧ (L.dat ω j).J ν ≤ KJ

/-- A finite family of coefficient spaces of Proposition 18 [pr:sources]: dimensions, start nodes,
random coefficient maps and the amplitudes of the regularizers. -/
structure SrcFam (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The number of spaces. -/
  card : ℕ
  /-- The complex dimension of each space. -/
  dim : Fin card → ℕ
  /-- The start node of each space, relative to the start of the interval. -/
  js : Fin card → ℕ
  /-- The coefficient map of each space. -/
  map : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℂ
  /-- The amplitude `K₀` of the regularizer of each space at its start. -/
  K₀ : Fin card → ℝ

section Defs

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The conditions on a family on the interval `L`, Proposition 18 [pr:sources]: the start nodes are
nodes of the interval, the maps are functions of the past at the start, and
`e^{p/100}‖Df‖₂² ≤ K₀L²|f|²`. -/
structure SrcFam.Ok (F : SrcFam l n Ωs) (L : Leg l n Ωs) : Prop where
  /-- The start nodes are nodes of the interval. -/
  start_le : ∀ v, F.js v ≤ L.nT
  /-- The maps are functions of the past at the start. -/
  meas : ∀ v, Measurable[gridPast (L.k₀ + F.js v)] (F.map v)
  /-- The amplitudes are positive. -/
  pos : ∀ v, 0 < F.K₀ v
  /-- The size of the maps against the regularizer at the end of the interval. -/
  size : ∀ v ω f, Real.exp (L.p / 100) * l2sq (F.map v ω *ᵥ f) ≤
    F.K₀ v * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2

/-- The regularizer `κ_s` of the space `v` at the relative node `j`, Proposition 18 [pr:sources]. -/
def SrcFam.kap (F : SrcFam l n Ωs) (L : Leg l n Ωs) (v : Fin F.card) (j : ℕ) : ℝ :=
  srcKap (F.K₀ v) (L.t (F.js v)) (L.t j)

/-- The violation of the stop of one space on one unit of time, §16.3 [sub:sources-3], at the
relative index `j`: the stop `τ` is reached or, from the reset index `jb` on, a ceiling on the whole
coefficient space or the comparison with the metric at the reset fails. -/
def mapStopBad (L : Leg l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (K₀ r : ℝ) (φ : Site l → ℝ)
    (m : ℕ) (HN HF HA : ℕ → ℝ) {dim : ℕ}
    (D : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin dim) ℂ) (jb j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  τ ω ≤ j ∨ (jb ≤ j ∧ ¬ (MapTests (L.dat ω j) (srcKap K₀ r (L.t j)) φ m HN HF HA (D ω) ∧
    ∀ f, 19 / 20 * mapForm (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω) f ≤
        mapForm (L.dat ω j) (srcKap K₀ r (L.t j)) (D ω) f ∧
      mapForm (L.dat ω j) (srcKap K₀ r (L.t j)) (D ω) f ≤
        21 / 20 * mapForm (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω) f))

/-- The first contact of the common stop together with the two low bounds that the leading constants
of §16.1 [sub:sources-1] use: the mass constant `K_V` and `J₀, J_ν ≤ K_J`. -/
def Leg.srcTau (L : Leg l n Ωs) (c : LegLow) (S : LegStop) (KV KJ : ℝ) (ν : ℕ) :
    GridSpace (Site l) n Ωs → ℕ :=
  firstBad (fun j ω => ¬ (L.NodeOK c S ω j ∧
    (∀ a, ∀ R : ℝ, 1 ≤ R →
      ∑ b, (if (L.dat ω j).rho a b ≤ R then (L.dat ω j).mass b else 0) ≤ KV * R ^ 2) ∧
    (L.dat ω j).J 0 ≤ KJ ∧ (L.dat ω j).J ν ≤ KJ)) L.nT

/-! ### Measurability of the state and of the tested variables -/

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem stop_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run is adapted: the potential and the alive event at the relative index `m` are
measurable at the node `k₀ + m`. -/
private theorem stop_st (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  have hguard := stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV
    r.gp.K40 ((l : ℝ) ^ 2) 40 r.g
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      stop_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

/-- The state at the relative index `j` is measurable at its node. -/
private theorem stop_dat {c : LegLow} {ε N0 AF Dt : ℝ} (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) (j : ℕ) :
    Measurable[gridPast (L.k₀ + j)] (fun ω => (L.dat ω j).m) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => (L.dat ω j).β) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => (L.dat ω j).G) ∧
      Measurable[gridPast (L.k₀ + j)] fun ω => (L.dat ω j).ν := by
  have hγ : 0 < L.γ := hL.grid.1
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) L.E L.γ hγ
  have hbase := hL.base
  have hZ := (stop_st L.toRun hγ hbase hL.meas_z j).1
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨L.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨L.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((L.st ω j).2, L.t j)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hroot.comp hq
  simp only [Function.comp_def] at h1 h2
  simp only [Run.dat, stateData']
  exact ⟨measurable_const, measurable_const, h1, h2⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scaled distances of a state of the run depend only on the node. -/
private theorem stop_rho (r : Run l n Ωs) (j : ℕ) (ω : GridSpace (Site l) n Ωs) (x z : Site l) :
    (r.dat ω j).rho x z = (torusDist x z : ℝ) * Real.sqrt (remVar r.γ (r.t j) / (1 / r.γ)) := by
  simp only [Run.dat, stateData', RespData.rho, RespData.h]

section State

variable {α : Type*} [MeasurableSpace α] {d : α → RespData l}

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem stop_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- The masses of a measurable state are measurable. -/
private theorem stop_mass (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
    Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) (x : Site l) :
    Measurable fun a => (d a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hd
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The moments `J_k` of a measurable state are measurable. -/
private theorem stop_J (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
    Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) (k : ℕ) :
    Measurable fun a => (d a).J k := by
  have hc := stop_mass hd
  obtain ⟨hm, hβ, hG, hν⟩ := hd
  simp only [RespData.J, RespData.D, RespData.C, RespData.rho, RespData.h, RespData.y,
    Matrix.of_apply]
  refine Measurable.iSup fun x => ?_
  have := fun z => hG.eval_matrix (i := x) (j := z)
  fun_prop

/-- The mass constant of the balls of radius `Rℓ` is a closed condition on the masses. -/
private theorem stop_massCap (KV : ℝ) {ρ : Site l → Site l → ℝ}
    (hρ : ∀ a x z, (d a).rho x z = ρ x z)
    (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
      Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) :
    Measurable fun a => ∀ x, ∀ R : ℝ, 1 ≤ R →
      ∑ b, (if (d a).rho x b ≤ R then (d a).mass b else 0) ≤ KV * R ^ 2 := by
  have hcl : IsClosed {c : Site l → ℝ | ∀ x, ∀ R : ℝ, 1 ≤ R →
      ∑ b, (if ρ x b ≤ R then c b else 0) ≤ KV * R ^ 2} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun R => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum _ fun b _ => ?_) continuous_const
    split_ifs
    · exact continuous_apply b
    · exact continuous_const
  have hc : Measurable fun a b => (d a).mass b := Measurable.of_eval (stop_mass hd)
  have h := hc hcl.measurableSet
  simp only [hρ]
  exact measurableSet_setOfPred.1 h

/-- The entries of `∂^jG` and `∂^j(G*)` are measurable in a measurable state. -/
private theorem stop_der (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
      Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) (x z : Site l) :
    Measurable fun a => srcDer (d a) φ j rev x z := by
  obtain ⟨hm, hβ, hG, -⟩ := hd
  have hw : ∀ x, Measurable fun a => lipW (d a) φ x := fun x => by
    simp only [lipW, RespData.h]
    fun_prop
  have key : ∀ (j : ℕ) (M : α → Matrix (Site l) (Site l) ℂ),
      (∀ x z, Measurable fun a => M a x z) →
      ∀ x z, Measurable fun a => derIter (lipW (d a) φ) j (M a) x z := by
    intro j
    induction j with
    | zero => exact fun M hM => hM
    | succ j ih =>
      intro M hM
      simp only [derIter, Function.iterate_succ_apply]
      refine ih (fun a => der (lipW (d a) φ) (M a)) fun x z => ?_
      simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact ((Complex.measurable_ofReal.comp (hw x)).mul (hM x z)).sub
        ((hM x z).mul (Complex.measurable_ofReal.comp (hw z)))
  refine key j _ (fun x z => ?_) x z
  cases rev
  · exact hG.eval_matrix
  · simp only [↓reduceIte, Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp hG.eval_matrix

/-- `M(a)ξ(a)` is measurable for a matrix and a vector with measurable entries. -/
private theorem stop_mulVec {ι κ : Type*} [Fintype κ] {M : α → Matrix ι κ ℂ}
    (hM : ∀ x z, Measurable fun a => M a x z) {ξ : α → κ → ℂ}
    (hξ : ∀ z, Measurable fun a => ξ a z) (x : ι) : Measurable fun a => (M a *ᵥ ξ a) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun z _ => (hM x z).mul (hξ z)

/-- The coordinates of the output `Z_j` are measurable. -/
private theorem stop_out (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
      Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) {ξ : α → Site l → ℂ}
    (hξ : ∀ z, Measurable fun a => ξ a z) (x : Site l) :
    Measurable fun a => srcOut (d a) φ j rev (ξ a) x := by
  have h := stop_der φ j rev hd
  obtain ⟨-, hβ, -, hν⟩ := hd
  refine stop_mulVec (fun x z => ?_) hξ x
  simp only [Rmat, Matrix.diagonal_mul, RespData.y]
  have := h x z
  fun_prop

/-- `N_j`, `F_j`, the pairing and the form `B_s` are measurable in a measurable state and a
measurable coefficient map, at fixed coefficients. -/
private theorem stop_vars (φ : Site l → ℝ) (κ : ℝ) {dim : ℕ}
    {D : α → Matrix (Site l) (Fin dim) ℂ} (hD : Measurable D)
    (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
      Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) (j : ℕ) (rev : Bool)
    (g f : Fin dim → ℂ) :
    Measurable (fun a => outN (d a) φ j rev (D a *ᵥ f)) ∧
      Measurable (fun a => outF (d a) φ j rev (D a *ᵥ f)) ∧
      Measurable (fun a => srcPair (d a) φ j rev (D a *ᵥ g) (D a *ᵥ f)) ∧
      Measurable fun a => mapForm (d a) κ (D a) f := by
  have hv : ∀ (f : Fin dim → ℂ) (z : Site l), Measurable fun a => (D a *ᵥ f) z := fun f =>
    stop_mulVec (fun _ _ => hD.eval_matrix) fun _ => measurable_const
  have ho := stop_out φ j rev hd (hv f)
  have hc := stop_mass hd
  have hp : ∀ {M : α → Matrix (Site l) (Site l) ℂ}, (∀ x z, Measurable fun a => M a x z) →
      ∀ g f : Fin dim → ℂ,
        Measurable fun a => star (D a *ᵥ g) ⬝ᵥ (M a *ᵥ (D a *ᵥ f)) := fun hM g f => by
    simp only [dotProduct, Pi.star_apply]
    exact Finset.measurable_sum _ fun x _ =>
      (continuous_star.measurable.comp (hv g x)).mul (stop_mulVec hM (hv f) x)
  refine ⟨?_, ?_, hp (stop_der φ j rev hd) g f, ?_⟩
  · unfold outN l2sq
    fun_prop
  · unfold outF wNorm
    fun_prop
  · unfold mapForm
    exact (Complex.measurable_im.comp (hp (fun _ _ => hd.2.2.1.eval_matrix) f f)).add
      measurable_const

end State

/-- `N_j`, `F_j`, the pairing and the form `B_s` are continuous in the coefficients. -/
private theorem stop_cont (d : RespData l) (φ : Site l → ℝ) (κ : ℝ) {dim : ℕ}
    (D : Matrix (Site l) (Fin dim) ℂ) (j : ℕ) (rev : Bool) :
    Continuous (fun f => outN d φ j rev (D *ᵥ f)) ∧
      Continuous (fun f => outF d φ j rev (D *ᵥ f)) ∧
      (∀ g, Continuous fun f => srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) ∧
      (∀ f, Continuous fun g => srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) ∧
      Continuous fun f => mapForm d κ D f := by
  have hv : Continuous fun f : Fin dim → ℂ => D *ᵥ f :=
    continuous_const.matrix_mulVec continuous_id
  have hm : ∀ M : Matrix (Site l) (Site l) ℂ, Continuous fun f : Fin dim → ℂ => M *ᵥ (D *ᵥ f) :=
    fun M => continuous_const.matrix_mulVec hv
  have ho : Continuous fun f : Fin dim → ℂ => srcOut d φ j rev (D *ᵥ f) := hm _
  refine ⟨?_, ?_, fun g => ?_, fun f => ?_, ?_⟩
  · unfold outN l2sq
    fun_prop
  · unfold outF wNorm
    refine ((Real.continuous_rpow_const (by norm_num)).comp
      (continuous_finsetSum _ fun a _ => continuous_const.mul
        ((Real.continuous_rpow_const (by norm_num)).comp (continuous_norm.comp
          ((continuous_apply a).comp ho))))).pow 4
  · exact continuous_const.dotProduct (hm _)
  · exact hv.star.dotProduct continuous_const
  · unfold mapForm
    exact (Complex.continuous_im.comp (hv.star.dotProduct (hm _))).add (by fun_prop)

/-- The tests on the whole coefficient space are measurable in a measurable state and a measurable
coefficient map. -/
private theorem stop_tests {α : Type*} [MeasurableSpace α] {d : α → RespData l} (φ : Site l → ℝ)
    (κ : ℝ) (m : ℕ) (HN HF HA : ℕ → ℝ) {dim : ℕ} {D : α → Matrix (Site l) (Fin dim) ℂ}
    (hD : Measurable D) (hd : Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
      Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν) :
    Measurable fun a => MapTests (d a) κ φ m HN HF HA (D a) := by
  have hpc : ∀ im, Continuous (partC im) := fun im => by
    unfold partC
    cases im
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  unfold MapTests
  refine Measurable.forall fun rev => stop_forall (fun a => ?_) fun f => ?_
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    obtain ⟨h1, h2, h3, -, h5⟩ := stop_cont (d a) φ κ (D a) j rev
    refine (isClosed_iInter fun _ => isClosed_le h1 (continuous_const.mul h5)).inter
      ((isClosed_le h2 (continuous_const.mul (h5.pow 2))).inter
        (isClosed_iInter fun _ => isClosed_iInter fun g => isClosed_iInter fun im =>
          isClosed_le (continuous_abs.comp ((hpc im).comp (h3 g))) ?_))
    exact continuous_const.mul (Real.continuous_sqrt.comp h5)
  · refine Measurable.forall fun j => Measurable.forall fun _ => ?_
    obtain ⟨h1, h2, -, h4⟩ := stop_vars φ κ hD hd j rev f f
    refine (Measurable.forall fun _ => measurableSet_setOfPred.1
      (measurableSet_le h1 (measurable_const.mul h4))).and
      ((measurableSet_setOfPred.1 (measurableSet_le h2 (measurable_const.mul (h4.pow_const 2)))).and
        (Measurable.forall fun _ => stop_forall (fun a => ?_) fun g =>
          Measurable.forall fun im => measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)))
    · obtain ⟨-, -, -, c4, c5⟩ := stop_cont (d a) φ κ (D a) j rev
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun im => isClosed_le
        (continuous_abs.comp ((hpc im).comp (c4 f)))
        ((continuous_const.mul (Real.continuous_sqrt.comp c5)).mul continuous_const)
    · exact continuous_abs.measurable.comp ((hpc im).measurable.comp
        (stop_vars φ κ hD hd j rev g f).2.2.1)
    · exact (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (stop_vars φ κ hD hd j rev g g).2.2.2)).mul (Real.continuous_sqrt.measurable.comp h4)

/-! ### The stop -/

/-- `Leg.srcTau` satisfies the hypotheses on the stop of §16.1 [sub:sources-1]. -/
theorem Leg.srcTau_stop {c : LegLow} {S : LegStop} (hS : S.Ok c.low) {ε N0 AF Dt : ℝ}
    (L : Leg l n Ωs) (hL : L.Adm c ε N0 AF Dt) (hgp : L.gp = S.gp) (KV KJ : ℝ) (ν : ℕ) :
    SrcStop S KV KJ ν L (L.srcTau c S KV KJ ν) := by
  have hle : ∀ ω, L.srcTau c S KV KJ ν ω ≤ L.nT := fun ω => firstBad_le _ _ ω
  have hok : ∀ ω j, j < L.srcTau c S KV KJ ν ω → L.NodeOK c S ω j ∧
      (∀ a, ∀ R : ℝ, 1 ≤ R →
        ∑ b, (if (L.dat ω j).rho a b ≤ R then (L.dat ω j).mass b else 0) ≤ KV * R ^ 2) ∧
      (L.dat ω j).J 0 ≤ KJ ∧ (L.dat ω j).J ν ≤ KJ := fun ω j hj => by
    by_contra hbad
    have h1 : L.srcTau c S KV KJ ν ω ≤ j :=
      (firstBad_le_iff _ _ ω j).2 (Or.inr ⟨j, le_rfl, (hj.trans_le (hle ω)).le, hbad⟩)
    omega
  refine ⟨hgp, ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (hle ω) _).trans hL.nodes⟩, hle,
    fun ω j hj => ⟨(hok ω j hj).1.alive, (hok ω j hj).1.guard⟩,
    fun ω j hj => (hok ω j hj).1.matrix, fun ω j hj => (hok ω j hj).2.1,
    fun ω j hj => (hok ω j hj).2.2⟩
  refine firstBad_measurable gridPast gridPast_mono _ L.nT L.k₀ (fun i => ?_) j
  have h1 := L.nodeOK_measurable S hL i
  have hd := stop_dat L hL i
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + i)
  have h2 : Measurable fun ω => L.NodeOK c S ω i := by
    simpa only [not_not] using (measurableSet_setOfPred.1 h1).not
  exact measurableSet_setOfPred.2 (h2.and ((stop_massCap KV (stop_rho L.toRun i) hd).and
    ((measurableSet_setOfPred.1 (measurableSet_le (stop_J hd 0) measurable_const)).and
      (measurableSet_setOfPred.1 (measurableSet_le (stop_J hd ν) measurable_const))))).not

/-- The mass constant of balls from the masses of the cells of a partition with sides in
`[ℓ/4, 4ℓ]`, as in the conclusions of Proposition 17 [pr:continuation]. -/
theorem mass_of_cells : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
    (Gr : Spatial.CellGrid l) (mhi : ℝ), 0 < d.h → 1 / d.h ≤ (l : ℝ) ^ 2 →
    Gr.Comparable (1 / 4) 4 (ellOf d) → (∀ I, Gr.cellMass d.mass I ≤ mhi) →
    ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ C * mhi * R ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := detect_cell_count (1 / 4) 4 2 ⟨by norm_num, by norm_num⟩
  refine ⟨C, hC, fun l _ d Gr mhi hh _ hG hm a R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hc0 : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh.le (sq_nonneg _)
  have hm0 : 0 ≤ mhi := (Finset.sum_nonneg fun b _ => by
    split_ifs
    exacts [hc0 b, le_rfl]).trans (hm (Gr.cell a))
  obtain ⟨B, hB⟩ : ∃ B, B = Finset.univ.filter fun b => d.rho a b ≤ R := ⟨_, rfl⟩
  have hBm : ∀ b, b ∈ B ↔ d.rho a b ≤ R := fun b => by simp [hB]
  have haB : a ∈ B := by
    rw [hBm]
    have h0 : d.rho a a = 0 := by simp [RespData.rho, torusDist, cyclicDist]
    rw [h0]
    exact hR0.le
  obtain ⟨α, hα⟩ : ∃ α, α = (Real.sqrt R)⁻¹ := ⟨_, rfl⟩
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
  have hs1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.2 hR
  have hα2 : α ^ (-2 : ℤ) = R := by
    rw [hα, _root_.inv_zpow', neg_neg]
    exact_mod_cast Real.sq_sqrt hR0.le
  have hα4 : α ^ (-4 : ℤ) = R ^ 2 := by
    rw [show (-4 : ℤ) = -2 * 2 by norm_num, _root_.zpow_mul, hα2]
    exact_mod_cast rfl
  obtain ⟨T, hT⟩ : ∃ T, T = Finset.univ.filter fun I : Fin Gr.k₁ × Fin Gr.k₂ =>
    ∃ b ∈ B, Gr.cell b = I := ⟨_, rfl⟩
  have hTc : (T.card : ℝ) ≤ C * R ^ 2 := by
    have h := hcount l d Gr B α hh ⟨a, haB⟩ (hα ▸ inv_pos.2 hs)
      (hα ▸ inv_le_one_of_one_le₀ hs1) hG fun x hx y hy => by
        rw [hα2]
        have h1 := detect_rho_triangle d x a y
        rw [detect_rho_comm d x a] at h1
        linarith [(hBm x).1 hx, (hBm y).1 hy]
    rwa [hα4, ← hT] at h
  calc ∑ b, (if d.rho a b ≤ R then d.mass b else 0)
      ≤ ∑ b, ∑ I ∈ T, (if Gr.cell b = I then d.mass b else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hT ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, b, (hBm b).2 h1, rfl⟩) h2
        · exact hc0 b
        · exact le_rfl
    _ = ∑ I ∈ T, Gr.cellMass d.mass I := by
        rw [Finset.sum_comm]
        simp only [Spatial.CellGrid.cellMass]
    _ ≤ ∑ _I ∈ T, mhi := Finset.sum_le_sum fun I _ => hm I
    _ = T.card * mhi := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * R ^ 2 * mhi := mul_le_mul_of_nonneg_right hTc hm0
    _ = C * mhi * R ^ 2 := by ring

/-- Before the stop every node satisfies the hypotheses of §16 at one state. -/
theorem SrcStop.node {S : LegStop} {KV KJ : ℝ} {ν : ℕ} {c : LegLow} {ε N0 AF Dt : ℝ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (h : SrcStop S KV KJ ν L τ)
    (hL : L.Adm c ε N0 AF Dt) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hj : j < τ ω) :
    SrcNode S.gp S.sc KV KJ ν (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) := by
  have hγ : 0 < L.γ := hL.grid.1
  have hjT : j ≤ L.nT := (hj.trans_le (h.le_nT ω)).le
  have hg := (h.alive ω j hj).2
  have h1 := h.matrix ω j hj
  have h2 := h.mass ω j hj
  have h3 := h.moments ω j hj
  have ht : 0 ≤ L.t j := by
    have h4 := L.g.strictMono.monotone (Fin.zero_le ⟨min (L.k₀ + j) n, by omega⟩)
    rwa [L.g.time_zero] at h4
  have hc : (L.Gs j).Comparable (1 / 2) 2
      (ellOf (stateData' (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j))) := by
    rw [Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hγ]
    exact hL.cells j hjT
  simp only [Run.guard, respGuardSet', Set.mem_ofPred_eq, h.gp_eq] at hg
  simp only [Run.dat] at h1 h2 h3
  exact ⟨hL.base.2 ω, hL.energy, ⟨hγ, hL.grid.2.1⟩, ht, hg.1, hg.2.1, hc, h1, h2, h3⟩

/-- The stop of one space on one unit of time, §16.3 [sub:sources-3], is a stopping index. -/
theorem mapStop_isStop {c : LegLow} {ε N0 AF Dt : ℝ} (L : Leg l n Ωs) (hL : L.Adm c ε N0 AF Dt)
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : L.IsStop τ) (K₀ r : ℝ) (φ : Site l → ℝ) (m : ℕ)
    (HN HF HA : ℕ → ℝ) {dim : ℕ} {D : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin dim) ℂ}
    (jb : ℕ) (hD : Measurable[gridPast (L.k₀ + jb)] D) :
    L.IsStop (firstBad (mapStopBad L τ K₀ r φ m HN HF HA D jb) L.nT) := by
  refine ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (firstBad_le _ _ ω) _).trans hL.nodes⟩
  refine firstBad_measurable gridPast gridPast_mono _ L.nT L.k₀ (fun i => ?_) j
  have h1 := hτ.1 i
  unfold mapStopBad
  by_cases hi : jb ≤ i
  · have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (L.k₀ + jb) ≤ gridPast (L.k₀ + i) :=
      gridPast_mono (Nat.add_le_add_left hi _)
    have hd := stop_dat L hL i
    obtain ⟨b1, b2, b3, b4⟩ := stop_dat L hL jb
    have hb := And.intro (b1.mono hle le_rfl) (And.intro (b2.mono hle le_rfl)
      (And.intro (b3.mono hle le_rfl) (b4.mono hle le_rfl)))
    have hDi := hD.mono hle le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + i)
    simp only [hi, true_and]
    refine measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h1).or
      ((stop_tests φ _ m HN HF HA hDi hd).and (stop_forall (fun ω => ?_) fun f => ?_)).not)
    · have c1 := (stop_cont (L.dat ω jb) φ (srcKap K₀ r (L.t jb)) (D ω) 0 false).2.2.2.2
      have c2 := (stop_cont (L.dat ω i) φ (srcKap K₀ r (L.t i)) (D ω) 0 false).2.2.2.2
      exact (isClosed_le (continuous_const.mul c1) c2).inter
        (isClosed_le c2 (continuous_const.mul c1))
    · have m1 := (stop_vars φ (srcKap K₀ r (L.t jb)) hDi hb 0 false f f).2.2.2
      have m2 := (stop_vars φ (srcKap K₀ r (L.t i)) hDi hd 0 false f f).2.2.2
      exact (measurableSet_setOfPred.1 (measurableSet_le (measurable_const.mul m1) m2)).and
        (measurableSet_setOfPred.1 (measurableSet_le m2 (measurable_const.mul m1)))
  · simpa only [hi, false_and, or_false] using h1

end Defs

end AndersonEdge
