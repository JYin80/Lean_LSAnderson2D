module

public import AndersonEdge.Discard.First
public import AndersonEdge.Discard.LateNumbers

/-!
# The sums of positive order

§37.3 [sub:discard-3]: `N_l/H` and `S_l/H` for the comparison function `H = κ₀(uβ_s)^{1/100} + h`,
with ceilings chosen by increasing order and one common exit.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-! ### The sums at one state -/

section State

variable {l : ℕ} [NeZero l]

private theorem high_firstSq_nonneg {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ) :
    0 ≤ firstSq X := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem high_firstSq_zero {κ : Type} [Fintype κ] :
    firstSq (0 : Matrix (Site l) κ ℝ) = 0 := by
  simp [firstSq]

/-- `f_j` of the zero column vanishes for every record. -/
private theorem high_outF_zero (d : RespData l) (φ : Site l → ℝ) (j : ℕ) :
    outF d φ j false 0 = 0 := by
  have h : srcOut d φ j false 0 = 0 := by
    unfold srcOut
    simp
  unfold outF
  rw [h]
  simp [wNorm]

/-- `f_j ≥ 0` for every record. -/
private theorem high_outF_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (ξ : Site l → ℂ) :
    0 ≤ outF d φ j false ξ := by
  unfold outF
  exact Even.pow_nonneg (by decide) _

/-- A column is zero or has a positive first norm. -/
private theorem high_col_cases {ι : Type} (X : Matrix (Site l) ι ℝ) (i : ι) :
    (colC X i = 0 ∧ (∑ y, |X y i|) = 0) ∨ 0 < ∑ y, |X y i| := by
  rcases (Finset.sum_nonneg fun y _ => abs_nonneg (X y i)).eq_or_lt with h | h
  · left
    refine ⟨funext fun y => ?_, h.symm⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (X y i)).1 h.symm y
      (Finset.mem_univ y)
    simp only [colC, Pi.zero_apply, abs_eq_zero.1 this, Complex.ofReal_zero]
  · exact Or.inr h

/-- `N_j(X)` and `S_j(X)` with floors are smooth at a state of `SrcNode`. -/
private theorem high_smooth_sums {gp : GuardPar} {sc : Schedule} {KV KJ : ℝ} {ν : ℕ}
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ} {G : Spatial.CellGrid l}
    (hN : SrcNode gp sc KV KJ ν H0 E γ s Z G) (φ : Site l → ℝ) (j : ℕ) {ι : Type} [Fintype ι]
    (X : Matrix (Site l) ι ℝ) {e : ℝ} (he : 0 < e) :
    SmoothAt H0 E γ (fun d => sumN d φ j X) Z s ∧
      SmoothAt H0 E γ (fun d => sumSe e d φ j X) Z s := by
  have hγ := hN.width.1
  refine ⟨(gen_sum hγ _ fun i =>
    (out_smooth hN.sym hγ hN.dom φ j false false 0 (colC X i) 1 1).1).1,
    (gen_sum hγ _ fun i => ?_).1⟩
  rcases high_col_cases X i with ⟨h1, h2⟩ | h1
  · simp only [h1, h2, high_outF_zero _ φ]
    exact contDiffAt_const
  · exact (gen_root hγ (out_smooth hN.sym hγ hN.dom φ j false false 0 (colC X i) 1 1).2.1
        (fun d => high_outF_nonneg d φ j _)
        (by positivity : 0 < e * (∑ y, |X y i|) ^ 2)).1

/-- `N_j ≥ 0` and `0 ≤ S_j ≤ S_j` with floors, for every record. -/
private theorem high_sums_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) {ι : Type}
    [Fintype ι] (X : Matrix (Site l) ι ℝ) (e : ℝ) :
    0 ≤ sumN d φ j X ∧ 0 ≤ sumS d φ j X ∧ 0 ≤ sumSe e d φ j X ∧ sumS d φ j X ≤ sumSe e d φ j X :=
  ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    Finset.sum_le_sum fun _ _ => Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- A bound of the diffusion norm squares to a bound of the bracket rate. -/
private theorem high_sqrt_scale {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (h : √y ≤ C * √γ * x) : y ≤ C ^ 2 * γ * x ^ 2 := by
  have h1 := (Real.sqrt_le_left (by positivity)).1 h
  rwa [mul_pow, mul_pow, Real.sq_sqrt hγ] at h1

/-- `h ≤ H` for the comparison function at a state. -/
private theorem high_compH_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) {κ₀ lam h : ℝ} (hκ : 0 < κ₀) :
    h ≤ compH κ₀ lam h (stateData' H0 E γ p) := by
  have h1 : 0 < (stateData' H0 E γ p).m := by
    simp only [stateData']; exact one_div_pos.2 hγ
  have h2 : 0 < (stateData' H0 E γ p).β := by
    simp only [stateData']; exact mul_pos hγ (Real.exp_pos _)
  unfold compH regOf
  have : 0 ≤ κ₀ * ((stateData' H0 E γ p).m * (stateData' H0 E γ p).β) ^ lam := by positivity
  linarith

/-- One of the two sums of order `o`: `N_o` for `true`, `S_o` with floors for `false`. -/
def high_sum (b : Bool) (fl : ℝ) (d : RespData l) (φ : Site l → ℝ) (o : ℕ) {ι : Type} [Fintype ι]
    (X : Matrix (Site l) ι ℝ) : ℝ :=
  match b with
  | true => sumN d φ o X
  | false => sumSe fl d φ o X

/-- The ceiling of `high_sum`. -/
def high_ceil (b : Bool) (KN KS : ℕ → ℝ) (o : ℕ) : ℝ :=
  match b with
  | true => KN o
  | false => KS o

end State

/-! ### Exits along a leg -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The first exit from a list of tests, together with a given stop. -/
private theorem high_exit (L : Leg l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : L.IsStop τ)
    (hle : ∀ ω, τ ω ≤ L.nT) (js : ℕ) (bad : ℕ → GridSpace (Site l) n Ωs → Prop)
    (hb : ∀ j, js ≤ j → MeasurableSet[gridPast (L.k₀ + j)] {ω | bad j ω}) :
    ∃ σ : GridSpace (Site l) n Ωs → ℕ, L.IsStop σ ∧ (∀ ω, σ ω ≤ τ ω) ∧
      (∀ ω j, js ≤ j → j < σ ω → ¬ bad j ω) ∧
      ∀ ω j, j ≤ τ ω → (∀ i, js ≤ i → i < j → ¬ bad i ω) → j ≤ σ ω := by
  have hm := firstBad_measurable (gridPast (ι := Site l) (Ωs := Ωs)) gridPast_mono
    (fun j ω => js ≤ j ∧ bad j ω) L.nT L.k₀ (fun j => by
      by_cases h : js ≤ j
      · simpa [h] using hb j h
      · simp [h])
  refine ⟨fun ω => min (τ ω) (firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω),
    ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hτ.2 ω)⟩,
    fun ω => min_le_left _ _, fun ω j h1 h2 h3 => ?_, fun ω j h1 h2 => ?_⟩
  · have h : {ω | min (τ ω) (firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω) ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω ≤ j} := by
      ext ω; simp [min_le_iff]
    rw [h]
    exact MeasurableSet.union (hτ.1 j) (hm j)
  · have h4 := (firstBad_le_iff (fun j ω => js ≤ j ∧ bad j ω) L.nT ω j).2
      (Or.inr ⟨j, le_rfl, (h2.le.trans (min_le_left _ _)).trans (hle ω), h1, h3⟩)
    have h5 := lt_of_lt_of_le h2 (min_le_right _ _)
    omega
  · refine le_min h1 ?_
    by_contra h3
    rcases (firstBad_le_iff (fun j ω => js ≤ j ∧ bad j ω) L.nT ω _).1 le_rfl with
      h4 | ⟨i, h4, -, h5⟩
    · have := hle ω
      omega
    · exact h2 i h5.1 (by omega) h5.2

/-- The first node of a test. -/
private theorem high_first {p : ℕ → Prop} {js j : ℕ} (h1 : js ≤ j) (h2 : p j) :
    ∃ i, js ≤ i ∧ i ≤ j ∧ p i ∧ ∀ i', js ≤ i' → i' < i → ¬ p i' := by
  classical
  have h : ∃ i, js ≤ i ∧ p i := ⟨j, h1, h2⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, Nat.find_min' h ⟨h1, h2⟩, (Nat.find_spec h).2,
    fun i' h3 h4 h5 => Nat.find_min h h4 ⟨h3, h5⟩⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The alive flag at an earlier node, from the stop. -/
private theorem high_alive_le {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ}
    (h : L.AliveBefore τ) {ω : GridSpace (Site l) n Ωs} {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ τ ω)
    (h3 : (L.st ω j).1 = true) : (L.st ω i).1 = true := by
  rcases h1.lt_or_eq with h4 | h4
  · exact (h ω i (h4.trans_le h2)).1
  · rw [h4]; exact h3

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem high_time_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-! ### The facts at a node before the stop -/

/-- The hypotheses of the rates, the capped state and the time at a node before the stop. -/
private theorem high_node {c : LegLow} {S : LegStop} {low : Finset ℕ} (hS : S.Ok low)
    {KV KJ ε N0 AF Dt : ℝ} {ν : ℕ} {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt)
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : SrcStop S KV KJ ν L τ) {ω : GridSpace (Site l) n Ωs}
    {j : ℕ} (hj : j < τ ω) :
    SrcNode S.gp S.sc KV KJ ν (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) ∧
      CappedPt (L.H0 ω) L.E L.γ S.gp.q ((l : ℝ) ^ 2) (L.st ω j).2 (L.t j) ∧
      0 ≤ L.t j ∧ L.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
  have h1 := hτ.node hL hj
  have h2 := (leg_capped hS).2 l n Ωs L ω j (hτ.alive ω j hj).2
  rw [hτ.gp_eq] at h2
  refine ⟨h1, h2, h1.time, le_trans ?_ hL.time⟩
  exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data at a node are the data of the matrix, the potential and the time there. -/
private theorem high_dat (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    L.dat ω j = stateData' (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j) := by
  rw [Run.dat]

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem high_compH_ge (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) {κ₀ lam h : ℝ} (hκ : 0 < κ₀) : h ≤ compH κ₀ lam h (L.dat ω j) := by
  rw [high_dat]
  exact high_compH_state hγ _ hκ

/-- The sizes of the leg in the form of the caps. -/
private theorem high_sizes {c : LegLow} {ε N0 AF Dt : ℝ} (hε : 0 < ε) {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (hp : L.p = pVol l) : 0 < L.γ ∧ L.γ ≤ 1 ∧ L.γ * L.uSize = 1 ∧
      1 ≤ L.uSize ∧ 1 / L.γ ≤ (l : ℝ) ^ 2 ∧ 1 ≤ (l : ℝ) ^ 2 ∧ L.uSize ≤ (l : ℝ) ^ 2 ∧
      Real.exp (L.p - 1) = (l : ℝ) ^ 2 ∧ L.uSize ≤ Real.exp L.p ∧ N0 ≤ L.Ng ∧
      (l : ℝ) ^ 2 ≤ L.Ng := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hL.grid
  have hu : 1 ≤ L.uSize := by
    unfold Leg.uSize
    rw [le_div_iff₀ g1]
    linarith
  obtain ⟨-, h2, -⟩ := Leg.sizes hε L hL
  have h3 : L.uSize ≤ (l : ℝ) ^ 2 := le_trans (by nlinarith) h2
  have h4 : 1 ≤ (l : ℝ) ^ 2 := hu.trans h3
  have h5 : Real.exp (L.p - 1) = (l : ℝ) ^ 2 := by
    rw [hp]
    unfold pVol
    rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  refine ⟨g1, g2, mul_one_div_cancel g1.ne', hu, h3, h4, h3, h5, ?_, g4, ?_⟩
  · refine h3.trans (h5 ▸ Real.exp_le_exp.2 (by linarith))
  · exact g5.1

private theorem high_adm {c : LegLow} {ε N0 N0' AF Dt : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF Dt) (hN : N0' ≤ N0) : L.Adm c ε N0' AF Dt := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with grid := ⟨g1, g2, g3, hN.trans g4, g5⟩ }

/-! ### Numbers -/

private theorem high_floorE_le_one (e : ℕ) {p : ℝ} (hp : 0 ≤ p) : floorE e p ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- `e^p = eV` for `e^{p−1} = V`. -/
private theorem high_exp_p {p V : ℝ} (hp : Real.exp (p - 1) = V) :
    Real.exp p = Real.exp 1 * V := by
  rw [← hp, ← Real.exp_add, add_sub_cancel]

/-- `e^{−x} ≥ 1/(3V)` for `x ≤ p` and `e^{p−1} = V`. -/
private theorem high_floor_ge {p V x : ℝ} (hV : 0 < V) (hp : Real.exp (p - 1) = V) (hx : x ≤ p) :
    1 / (3 * V) ≤ Real.exp (-x) := by
  have h1 : Real.exp (-p) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ h1
  rw [Real.exp_neg, high_exp_p hp, ← one_div]
  have h4 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  gcongr

/-- The amplitude `κ₀ ≤ e^{C_rp}` is at most `(3V)^{C_r}`. -/
private theorem high_amp_le {p V Cr κ₀ : ℝ} (hV : 0 < V) (hp : Real.exp (p - 1) = V)
    (hCr : 0 ≤ Cr) (h : κ₀ ≤ Real.exp (Cr * p)) : κ₀ ≤ (3 * V) ^ Cr := by
  have h2 : Real.exp p ≤ 3 * V := by
    rw [high_exp_p hp]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hV.le
  refine h.trans ?_
  rw [mul_comm, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos _).le h2 hCr

/-- The failure of one damped test with oscillation `ρ ≥ 1/8` and bracket `C/u`. -/
private theorem high_fail {C g u ρ Ng v : ℝ} (hC : 0 < C) (hg : 0 < g) (hgu : g * u = 1)
    (hρ : 1 / 8 ≤ ρ) (hN : u ≤ Ng) (hv : 0 ≤ v) (hu : 0 < u) :
    (2 + 2 * v) * (2 * Real.exp (-(ρ ^ 2 / (64 * (C * g)))) + 2 * Real.exp (-Ng)) ≤
      8 * (1 + v) * Real.exp (-(min (1 / (4096 * C)) 1 * u)) := by
  have h1 : Real.exp (-(ρ ^ 2 / (64 * (C * g)))) ≤
      Real.exp (-(min (1 / (4096 * C)) 1 * u)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 1 / (4096 * C) * u * (64 * (C * g)) = 1 / 64 * (g * u) := by field_simp; norm_num
      _ ≤ _ := by rw [hgu]; nlinarith
  have h2 : Real.exp (-Ng) ≤ Real.exp (-(min (1 / (4096 * C)) 1 * u)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact (mul_le_of_le_one_left hu.le (min_le_right _ _)).trans hN
  calc _ ≤ (2 + 2 * v) * (2 * Real.exp (-(min (1 / (4096 * C)) 1 * u)) +
        2 * Real.exp (-(min (1 / (4096 * C)) 1 * u))) := by gcongr
    _ = _ := by ring

/-- `C√γ ≤ 1/k` for `γu = 1` and `u ≥ (Ck)²`. -/
private theorem high_sqrt_small {C g u : ℝ} (hC : 0 < C) (hg : 0 < g) (hgu : g * u = 1) {k : ℝ}
    (hk : 0 < k) (h : (C * k) ^ 2 ≤ u) : C * √g ≤ 1 / k := by
  have h1 : g * (C * k) ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left h hg.le).trans_eq hgu
  have h2 : √g * (C * k) ≤ 1 := by
    have h3 : (√g * (C * k)) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hg.le]; exact h1
    exact (sq_le_one_iff₀ (by positivity)).1 h3
  rw [le_div_iff₀ hk]
  linarith

/-- The union of finitely many failures relative to one event. -/
private theorem high_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A bad : Set Ω)
    {Q : Type} [Fintype Q] (T : Q → Set Ω) (f : Q → ℝ) (hf : ∀ q, 0 ≤ f q) (hT : bad ⊆ ⋃ q, T q)
    (h : ∀ q, μ (T q) ≤ ENNReal.ofReal (f q) * μ A) :
    μ bad ≤ ENNReal.ofReal (∑ q, f q) * μ A := by
  refine (measure_mono hT).trans ((measure_iUnion_le _).trans ((tsum_le_tsum h).trans ?_))
  rw [tsum_fintype, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun q _ => hf q]

/-! ### Measurability -/

/-- The sums and the comparison function are measurable in the map, the matrix at the start and the
state. -/
private theorem high_meas_aux (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) (φ : Site l → ℝ) (j : ℕ) {ι : Type} [Fintype ι]
    (fl κ₀ lam h : ℝ) :
    (Measurable fun q : First_Pts l ι => sumN (stateData' q.1.2.val L.E L.γ q.2) φ j q.1.1) ∧
      (Measurable fun q : First_Pts l ι =>
        sumSe fl (stateData' q.1.2.val L.E L.γ q.2) φ j q.1.1) ∧
      Measurable fun q : First_Pts l ι => compH κ₀ lam h (stateData' q.1.2.val L.E L.γ q.2) := by
  obtain ⟨m1, m2, m3⟩ := (leg_measurable L hγ hB hz).1
  have hq : Measurable fun q : First_Pts l ι => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 := m1.comp hq
  have h2 := m2.comp hq
  have h3 := m3.comp hq
  have h4 : Measurable fun q : First_Pts l ι => (stateData' q.1.2.val L.E L.γ q.2).m := by
    simp only [stateData']; exact measurable_const
  have hX : Measurable fun q : First_Pts l ι => q.1.1 := measurable_fst.comp measurable_fst
  have hA : Measurable fun _ : First_Pts l ι => (0 : Matrix ι ι ℂ) := measurable_const
  obtain ⟨-, k1, -, k2, -, -, -, -, k3⟩ :=
    disc_measurable h4 h1 h2 h3 φ j hX hX hA fl 1 κ₀ lam h
  exact ⟨k1, k2, k3⟩

/-- Along the leg the sums and the comparison function at a node are known there. -/
private theorem high_meas_node (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) (φ : Site l → ℝ) (o : ℕ) {ι : Type} [Fintype ι]
    {js j : ℕ} (hj : js ≤ j) {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ}
    (hX : Measurable[gridPast (L.k₀ + js)] X) (fl κ₀ lam h : ℝ) :
    Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => sumN (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => sumS (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => sumSe fl (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] fun ω => compH κ₀ lam h (L.dat ω j) := by
  obtain ⟨m1, m2, -⟩ := (leg_measurable L hγ hB hz).2 j
  have hX' : Measurable[gridPast (L.k₀ + j)] X := hX.mono (gridPast_mono (by omega)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
  have hβ : Measurable fun ω => (L.dat ω j).β := by
    simp only [high_dat, stateData']; exact measurable_const
  have hu : Measurable fun ω => (L.dat ω j).m := by
    simp only [high_dat, stateData']; exact measurable_const
  obtain ⟨k0, k1, k2, k3, -, -, -, -, k6⟩ := disc_measurable (d := fun ω => L.dat ω j)
    hu hβ m1 m2 φ o hX' hX' (A := fun _ => (0 : Matrix ι ι ℂ))
    measurable_const fl 1 κ₀ lam h
  exact ⟨k0, k1, k2, k3, k6⟩

private theorem high_ms_le {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ} (hf : Measurable[m] f)
    (c : ℝ) : MeasurableSet[m] {ω | f ω ≤ c} := measurableSet_le hf measurable_const

private theorem high_ms_lt {Ω : Type*} (m : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) (c : ℝ) :
    MeasurableSet[m] {ω | c * f ω < g ω} := measurableSet_lt (hf.const_mul c) hg

private theorem high_ms_le2 {Ω : Type*} (m : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : MeasurableSet[m] {ω | f ω ≤ g ω} :=
  measurableSet_le hf hg

end Tools

/-! ### The three statements -/

/-- The ceilings of §37.3 [sub:discard-3], "successively `N_l/H` then `S_l/H` for increasing
positive orders": the lower orders are at most `1/32` of the new ceiling. They depend on the
leading constants `C_l` only. -/
theorem ceil_exists (C1 : ℕ → ℝ) (hC : ∀ j, 0 ≤ C1 j) : ∃ KN KS : ℕ → ℝ,
    (∀ j, 8 ≤ KN j ∧ 8 ≤ KS j) ∧ ∀ j, 1 ≤ j →
      C1 j * ∑ a ∈ Finset.range j, KN a ≤ KN j / 32 ∧
      C1 j * ∑ a ∈ Finset.range (j + 1), KN a ≤ KS j / 32 := by
  obtain ⟨f, hf0, hf⟩ : ∃ f : ℕ → ℝ × ℝ, f 0 = (8, 0) ∧ ∀ j, f (j + 1) =
      (8 + 32 * (C1 (j + 1) * ((f j).2 + (f j).1)), (f j).2 + (f j).1) :=
    ⟨fun j => Nat.rec (8, 0) (fun i p => (8 + 32 * (C1 (i + 1) * (p.2 + p.1)), p.2 + p.1)) j,
      rfl, fun _ => rfl⟩
  have hs : ∀ j, (f j).2 = ∑ a ∈ Finset.range j, (f a).1 := fun j => by
    induction j with
    | zero => simp [hf0]
    | succ i ih => rw [hf, Finset.sum_range_succ, ← ih]
  have h8 : ∀ j, 8 ≤ (f j).1 ∧ 0 ≤ (f j).2 := fun j => by
    induction j with
    | zero => simp [hf0]
    | succ i ih =>
      have h1 := mul_nonneg (hC (i + 1)) (add_nonneg ih.2 (by linarith [ih.1] : 0 ≤ (f i).1))
      simp only [hf]
      exact ⟨by linarith, by linarith [ih.1, ih.2]⟩
  refine ⟨fun j => (f j).1, fun j => 8 + 32 * (C1 j * (f (j + 1)).2),
    fun j => ⟨(h8 j).1, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · have := mul_nonneg (hC j) (h8 (j + 1)).2
    linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [← hs, hf]
    linarith
  · simp only [← hs]
    linarith

set_option maxHeartbeats 1000000 in
-- many positivity and monotonicity goals
/-- The drifts of `N_j/H` and `S_j/H` under the common ceilings, §37.3 [sub:discard-3]: the damping
is at least `.49` for `N_j/H` and `1.49` for `S_j/H`, `j ≥ 1`, the lower orders cost `1/32` of the
ceiling, and both brackets are at most `C/u`. The ceilings depend on `K_V`, `K_J` and the orders
only; `C` depends also on the stop. -/
theorem high_drift (KV KJ : ℝ) (m ν : ℕ) (hν : 2 * m + 2 ≤ ν) : ∃ KN KS : ℕ → ℝ,
    (∀ j, 8 ≤ KN j ∧ 8 ≤ KS j) ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ),
    sc.Valid δ Amin → 0 ≤ gp.q → gp.q < 1 → m + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ)
      (fl κ₀ h : ℝ), 0 < fl → 0 < κ₀ → 0 < h → (m + 1) * (fl * firstSq X) ≤ h →
      (∀ a ≤ m, sumN d φ a X ≤ KN a * compH κ₀ (1 / 100) h d ∧
        sumSe fl d φ a X ≤ KS a * compH κ₀ (1 / 100) h d) → ∀ j, 1 ≤ j → j ≤ m →
      (genAt H0 E γ (fun d' => sumN d' φ j X / compH κ₀ (1 / 100) h d') Z s ≤
          -(49 / 100) * (sumN d φ j X / compH κ₀ (1 / 100) h d) + KN j / 32 + C * √γ ∧
        bracketAt H0 E γ (fun d' => sumN d' φ j X / compH κ₀ (1 / 100) h d') Z s ≤ C * γ) ∧
      (genAt H0 E γ (fun d' => sumSe fl d' φ j X / compH κ₀ (1 / 100) h d') Z s ≤
          -(149 / 100) * (sumSe fl d φ j X / compH κ₀ (1 / 100) h d) + KS j / 32 + 1 +
            C * √γ ∧
        bracketAt H0 E γ (fun d' => sumSe fl d' φ j X / compH κ₀ (1 / 100) h d') Z s ≤
          C * γ) := by
  have HN : ∀ j : ℕ, ∃ C1 : ℝ, 0 < C1 ∧ (∀ hj : 1 ≤ j, ∀ hm : j ≤ m, ∀ (gp : GuardPar)
      (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → m + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ),
      genAt H0 E γ (fun d' => sumN d' φ j X) Z s ≤
          -((j : ℝ) / 2) * sumN d φ j X + C1 * (∑ a ∈ Finset.range j, sumN d φ a X) +
            C * √γ * ∑ a ∈ Finset.range (j + 1), sumN d φ a X ∧
        √(bracketAt H0 E γ (fun d' => sumN d' φ j X) Z s) ≤
          C * √γ * (sumN d φ j X + ∑ a ∈ Finset.range (j + 1), sumS d φ a X)) := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨C1, hC1, H⟩ := sumN_rate KV KJ j ν h.1 (by omega)
      exact ⟨C1, hC1, fun _ _ gp sc δ Amin a b c e => H gp sc δ Amin a b c (by omega)⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have HS : ∀ j : ℕ, ∃ C1 : ℝ, 0 < C1 ∧ (∀ hm : j ≤ m, ∀ (gp : GuardPar)
      (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → m + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (e : ℝ),
      0 < e →
      genAt H0 E γ (fun d' => sumSe e d' φ j X) Z s ≤
          -((j : ℝ) + 1 / 2) * sumSe e d φ j X + ((j : ℝ) + 1 / 2) * (e * firstSq X) +
            C1 * (∑ a ∈ Finset.range (j + 1), sumN d φ a X) +
            C * √γ * ((∑ a ∈ Finset.range (j + 1), sumN d φ a X) + sumSe e d φ j X) ∧
        √(bracketAt H0 E γ (fun d' => sumSe e d' φ j X) Z s) ≤
          C * √γ * ∑ a ∈ Finset.range (j + 1), sumS d φ a X) := by
    intro j
    by_cases h : j ≤ m
    · obtain ⟨C1, hC1, H⟩ := sumS_rate KV KJ j ν (by omega)
      exact ⟨C1, hC1, fun _ gp sc δ Amin a b c e => H gp sc δ Amin a b c (by omega)⟩
    · exact ⟨1, one_pos, fun h2 => absurd h2 h⟩
  choose cN hcN HN using HN
  choose cS hcS HS using HS
  obtain ⟨KN, KS, hK8, hK⟩ := ceil_exists (fun j => cN j + cS j)
    fun j => add_nonneg (hcN j).le (hcS j).le
  refine ⟨KN, KS, hK8, fun gp sc δ Amin hsc hq0 hq1 hk => ?_⟩
  have HN' : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ (∀ (hj : 1 ≤ j) (hm : j ≤ m), _) := fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨C, hC, H⟩ := HN j h.1 h.2 gp sc δ Amin hsc hq0 hq1 hk
      exact ⟨C, hC, fun _ _ => H⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have HS' : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ (∀ (hm : j ≤ m), _) := fun j => by
    by_cases h : j ≤ m
    · obtain ⟨C, hC, H⟩ := HS j h gp sc δ Amin hsc hq0 hq1 hk
      exact ⟨C, hC, fun _ => H⟩
    · exact ⟨1, one_pos, fun h2 => absurd h2 h⟩
  choose dN hdN HN' using HN'
  choose dS hdS HS' using HS'
  obtain ⟨Kt, hKt⟩ : ∃ K, K = ∑ a ∈ Finset.range (m + 1), (KN a + KS a) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ j ∈ Finset.range (m + 1), (dN j + dS j) := ⟨_, rfl⟩
  have hKt1 : 1 ≤ Kt := by
    rw [hKt]
    exact le_trans (by linarith [hK8 0]) (Finset.single_le_sum (f := fun a => KN a + KS a)
      (fun a _ => by linarith [hK8 a]) (Finset.mem_range.2 (Nat.succ_pos m)))
  have hdj : ∀ j ≤ m, dN j ≤ D ∧ dS j ≤ D := fun j hj => by
    have h1 : dN j + dS j ≤ D := hD ▸ Finset.single_le_sum (f := fun j => dN j + dS j)
      (fun a _ => add_nonneg (hdN a).le (hdS a).le) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))
    exact ⟨by linarith [hdS j], by linarith [hdN j]⟩
  have hD0 : 0 < D := (hdN 0).trans_le (hdj 0 (Nat.zero_le _)).1
  refine ⟨2 * D * Kt + 4 * D ^ 2 * Kt ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ ι _ X fl κ₀ h hfl hκ hh hflo hcl j hj1 hj2
  have hγ := hN.width
  have hγ0 := hγ.1
  obtain ⟨g1, g2⟩ := HN' j hj1 hj2 l H0 E γ s Z G hN d hd φ hφ ι X
  obtain ⟨f1, f2⟩ := HS' j hj2 l H0 E γ s Z G hN d hd φ hφ ι X fl hfl
  obtain ⟨hs1, hs2⟩ := high_smooth_sums hN φ j X hfl
  obtain ⟨q1, q2, -, -⟩ := quot_rate (κ₀ := κ₀) (lam := 1 / 100) (h := h) hγ0 hs1
    (fun d' => (high_sums_nonneg d' φ j X fl).1) hκ (by norm_num) hh d hd
  obtain ⟨r1, r2, -, -⟩ := quot_rate (κ₀ := κ₀) (lam := 1 / 100) (h := h) hγ0 hs2
    (fun d' => (high_sums_nonneg d' φ j X fl).2.2.1) hκ (by norm_num) hh d hd
  obtain ⟨K1, K2⟩ := hK j hj1
  obtain ⟨Hc, hHc⟩ : ∃ x, x = compH κ₀ (1 / 100) h d := ⟨_, rfl⟩
  have hhH : h ≤ Hc := by
    have a1 : 0 < d.m := by rw [hd]; exact one_div_pos.2 hγ0
    have a2 : 0 < d.β := by rw [hd]; exact mul_pos hγ0 (Real.exp_pos _)
    rw [hHc]; unfold compH regOf
    have : 0 ≤ κ₀ * (d.m * d.β) ^ (1 / 100 : ℝ) := by positivity
    linarith
  have hH0 : 0 < Hc := hh.trans_le hhH
  rw [← hHc] at q1 q2 r1 r2 ⊢
  simp only [← hHc] at hcl
  have nn := fun a => high_sums_nonneg d φ a X fl
  -- the lower sums
  have lowN : ∀ i ≤ m + 1, ∑ a ∈ Finset.range i, sumN d φ a X ≤
      (∑ a ∈ Finset.range i, KN a) * Hc := by
    intro i hi
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha => (hcl a (by have := Finset.mem_range.1 ha; omega)).1
  have KNle : ∀ i ≤ m + 1, ∑ a ∈ Finset.range i, KN a ≤ Kt := by
    intro i hi
    rw [hKt]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun a _ _ => by linarith [hK8 a]).trans (Finset.sum_le_sum fun a _ => by linarith [hK8 a])
  have Kj : KN j + KS j ≤ Kt := hKt ▸ Finset.single_le_sum (f := fun a => KN a + KS a)
      (fun a _ => by linarith [hK8 a]) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj2))
  have lowS : ∑ a ∈ Finset.range (j + 1), sumS d φ a X ≤ Kt * Hc := by
    rw [hKt, Finset.sum_mul]
    refine (Finset.sum_le_sum fun a ha => ((nn a).2.2.2.trans
      (hcl a (by have := Finset.mem_range.1 ha; omega)).2)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : j + 1 ≤ m + 1))
      fun a _ _ => mul_nonneg (by linarith [hK8 a]) hH0.le).trans (Finset.sum_le_sum fun a _ => ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [hK8 a]) hH0.le
  obtain ⟨hcN1, hcS1⟩ := hcl j hj2
  have hsg0 : 0 ≤ √γ := Real.sqrt_nonneg _
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ m := by exact_mod_cast hj2
  obtain ⟨n1, -, n3, -⟩ := nn j
  have hC' : 2 * D * Kt ≤ 2 * D * Kt + 4 * D ^ 2 * Kt ^ 2 := by
    have : 0 ≤ 4 * D ^ 2 * Kt ^ 2 := by positivity
    linarith
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (j + 1), sumS d φ a X := Finset.sum_nonneg fun a _ => (nn a).2.1
  have hC4 : 0 < 4 * D ^ 2 * Kt ^ 2 := by positivity
  have hC2 : 0 < 2 * D * Kt := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine q1.trans ?_
    have a1 : genAt H0 E γ (fun d' => sumN d' φ j X) Z s / Hc ≤
        -((j : ℝ) / 2) * (sumN d φ j X / Hc) + KN j / 32 + D * √γ * Kt := by
      rw [div_le_iff₀ hH0]
      refine g1.trans ?_
      have b1 : cN j * ∑ a ∈ Finset.range j, sumN d φ a X ≤ KN j / 32 * Hc := by
        calc _ ≤ (cN j + cS j) * ((∑ a ∈ Finset.range j, KN a) * Hc) := by
              have := lowN j (by omega)
              have h0 : 0 ≤ ∑ a ∈ Finset.range j, sumN d φ a X :=
                Finset.sum_nonneg fun a _ => (nn a).1
              have := (hcN j).le
              have := (hcS j).le
              gcongr
              linarith
          _ = (cN j + cS j) * (∑ a ∈ Finset.range j, KN a) * Hc := by ring
          _ ≤ _ := by gcongr
      have b2 : dN j * √γ * ∑ a ∈ Finset.range (j + 1), sumN d φ a X ≤ D * √γ * Kt * Hc := by
        have := lowN (j + 1) (by omega)
        have h0 : 0 ≤ ∑ a ∈ Finset.range (j + 1), sumN d φ a X :=
          Finset.sum_nonneg fun a _ => (nn a).1
        have h1 := KNle (j + 1) (by omega)
        have h2 := (hdj j hj2).1
        calc _ ≤ D * √γ * ((∑ a ∈ Finset.range (j + 1), KN a) * Hc) := by gcongr
          _ ≤ D * √γ * (Kt * Hc) := by gcongr
          _ = _ := by ring
      have b3 : -((j : ℝ) / 2) * (sumN d φ j X / Hc) * Hc = -((j : ℝ) / 2) * sumN d φ j X := by
        field_simp
      rw [add_mul, add_mul, b3]
      linarith
    have a2 : 0 ≤ sumN d φ j X / Hc := by positivity
    have a3 : 1 * (sumN d φ j X / Hc) ≤ j * (sumN d φ j X / Hc) := by gcongr
    have a4 : D * √γ * Kt ≤ (2 * D * Kt + 4 * D ^ 2 * Kt ^ 2) * √γ := by
      have : D * Kt ≤ 2 * D * Kt + 4 * D ^ 2 * Kt ^ 2 := by nlinarith
      calc _ = D * Kt * √γ := by ring
        _ ≤ _ := by gcongr
    linarith
  · rw [q2, div_le_iff₀ (by positivity)]
    have a1 : √(bracketAt H0 E γ (fun d' => sumN d' φ j X) Z s) ≤ D * √γ * (2 * (Kt * Hc)) := by
      refine g2.trans ?_
      have h2 := (hdj j hj2).1
      have h3 : sumN d φ j X ≤ Kt * Hc := hcN1.trans
        (mul_le_mul_of_nonneg_right (by linarith [hK8 j]) hH0.le)
      gcongr
      linarith
    refine (high_sqrt_scale hD0.le hγ0.le (by positivity) a1).trans ?_
    calc _ = 4 * D ^ 2 * Kt ^ 2 * γ * Hc ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · refine r1.trans ?_
    have a1 : genAt H0 E γ (fun d' => sumSe fl d' φ j X) Z s / Hc ≤
        -((j : ℝ) + 1 / 2) * (sumSe fl d φ j X / Hc) + 1 + KS j / 32 + D * √γ * (2 * Kt) := by
      rw [div_le_iff₀ hH0]
      refine f1.trans ?_
      have h0 : 0 ≤ ∑ a ∈ Finset.range (j + 1), sumN d φ a X :=
          Finset.sum_nonneg fun a _ => (nn a).1
      have b1 : cS j * ∑ a ∈ Finset.range (j + 1), sumN d φ a X ≤ KS j / 32 * Hc := by
        calc _ ≤ (cN j + cS j) * ((∑ a ∈ Finset.range (j + 1), KN a) * Hc) := by
              have := lowN (j + 1) (by omega)
              have := (hcN j).le
              have := (hcS j).le
              gcongr
              linarith
          _ = (cN j + cS j) * (∑ a ∈ Finset.range (j + 1), KN a) * Hc := by ring
          _ ≤ _ := by gcongr
      have b2 : dS j * √γ * ((∑ a ∈ Finset.range (j + 1), sumN d φ a X) + sumSe fl d φ j X) ≤
          D * √γ * (2 * Kt) * Hc := by
        have h3 := lowN (j + 1) (by omega)
        have h1 := KNle (j + 1) (by omega)
        have h2 := (hdj j hj2).2
        have h4 : (∑ a ∈ Finset.range (j + 1), sumN d φ a X) + sumSe fl d φ j X ≤ 2 * Kt * Hc := by
          have h5 := mul_le_mul_of_nonneg_right h1 hH0.le
          have h6 : KS j * Hc ≤ Kt * Hc :=
            mul_le_mul_of_nonneg_right (by linarith [hK8 j]) hH0.le
          linarith
        calc _ ≤ D * √γ * (2 * Kt * Hc) := by gcongr
          _ = _ := by ring
      have b4 : ((j : ℝ) + 1 / 2) * (fl * firstSq X) ≤ 1 * Hc := by
        have h1 : 0 ≤ fl * firstSq X :=
          mul_nonneg hfl.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h2 : ((j : ℝ) + 1 / 2) * (fl * firstSq X) ≤ (m + 1) * (fl * firstSq X) := by
          gcongr; linarith
        linarith
      have b3 : -((j : ℝ) + 1 / 2) * (sumSe fl d φ j X / Hc) * Hc =
          -((j : ℝ) + 1 / 2) * sumSe fl d φ j X := by
        field_simp
      calc _ ≤ -((j : ℝ) + 1 / 2) * (sumSe fl d φ j X / Hc) * Hc + 1 * Hc + KS j / 32 * Hc +
            D * √γ * (2 * Kt) * Hc := by rw [b3]; linarith
        _ = _ := by ring
    have a2 : 0 ≤ sumSe fl d φ j X / Hc := by positivity
    have a3 : 1 * (sumSe fl d φ j X / Hc) ≤ j * (sumSe fl d φ j X / Hc) := by gcongr
    have a4 : D * √γ * (2 * Kt) ≤ (2 * D * Kt + 4 * D ^ 2 * Kt ^ 2) * √γ := by
      calc _ = 2 * D * Kt * √γ := by ring
        _ ≤ _ := by gcongr
    linarith
  · rw [r2, div_le_iff₀ (by positivity)]
    have a1 : √(bracketAt H0 E γ (fun d' => sumSe fl d' φ j X) Z s) ≤ D * √γ * (Kt * Hc) := by
      refine f2.trans ?_
      have h2 := (hdj j hj2).2
      gcongr
    refine (high_sqrt_scale hD0.le hγ0.le (by positivity) a1).trans ?_
    calc _ = D ^ 2 * Kt ^ 2 * γ * Hc ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        have : 0 < D ^ 2 * Kt ^ 2 := by positivity
        linarith

set_option maxHeartbeats 1000000 in
-- the common exit, the capped runs and the damped inequality are one argument
/-- The preliminary bound `N_l + S_l ≤ C_*H` of §37.3 [sub:discard-3] through the order `m`, along
one coordinate: if it holds at the start node with constant one, and at order zero with constant one
along the leg, then it holds with the constant `K` at every node up to the stop, except with
probability `C(1 + v)e^{−cu}` relative to `A`. `K` depends on `K_V`, `K_J`, `m` only. The amplitude
`κ₀ ≤ e^{C_rp}` and `h ≥ e^{−p}` are free. -/
theorem high_run (KV KJ : ℝ) (m ν : ℕ) (hν : 2 * m + 2 ≤ ν) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → m + 3 ≤ S.k →
    ∃ C cs ε : ℝ, 0 < C ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ) (e : ℕ) (Cr : ℝ), 0 ≤ Cr →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js : ℕ) (A : Set (GridSpace (Site l) n Ωs))
        (v κ₀ h : ℝ) (φ : Site l → ℝ) (ι : Type) [Fintype ι]
        (X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ),
        DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X → L.t L.nT - L.t js ≤ v → IsLip φ →
        0 < κ₀ → κ₀ ≤ Real.exp (Cr * L.p) → Real.exp (-L.p) ≤ h →
      gridMeasure P (A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e ∧
          (∀ j ≤ m, sumN (L.dat ω js) φ j (X ω) + sumS (L.dat ω js) φ j (X ω) ≤
            compH κ₀ (1 / 100) h (L.dat ω js)) ∧
          ∃ j, js ≤ j ∧ j ≤ τ ω ∧ (L.st ω j).1 = true ∧
            (∀ i, js ≤ i → i ≤ j → zeroOut (L.dat ω i) (X ω) ≤
              compH κ₀ (1 / 100) h (L.dat ω i)) ∧
            ∃ o ≤ m, K * compH κ₀ (1 / 100) h (L.dat ω j) <
              sumN (L.dat ω j) φ o (X ω) + sumS (L.dat ω j) φ o (X ω)}) ≤
        ENNReal.ofReal (C * (1 + v) * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨KN, KS, hK8, HD⟩ := high_drift KV KJ m ν hν
  have hcl8 : ∀ b o, 8 ≤ high_ceil b KN KS o := fun b o => by
    cases b
    · exact (hK8 o).2
    · exact (hK8 o).1
  refine ⟨∑ a ∈ Finset.range (m + 1), (KN a + KS a), ?_, fun S low hS hk => ?_⟩
  · refine le_trans (by linarith [hK8 0]) (Finset.single_le_sum (f := fun a => KN a + KS a)
      (fun a _ => by linarith [hK8 a]) (Finset.mem_range.2 (Nat.succ_pos m)))
  obtain ⟨⟨hV, hVk⟩, -⟩ := leg_capped hS
  have hq := hS.guard
  obtain ⟨C, hC, HD⟩ := HD S.gp S.sc S.δ S.Amp hV hq.1.le hq.2.1 (hVk ▸ hk)
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  refine ⟨16 * (m + 1), min (1 / (4096 * C)) 1, 1 / ((C * 1) ^ 2 + (m + 1)), by positivity,
    lt_min (by positivity) one_pos, by positivity, fun c Dt e Cr hCr => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr', HC⟩ := high_caps S.gp.q ⟨hq.1.le, hq.2.1⟩ c.aH Cr hCr m e
  obtain ⟨AF0, HM⟩ := damped_max cr a₀ a₂ Cr' hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N1, HM⟩ := HM AF hAF
  refine ⟨max N1 8, ?_⟩
  intro l _ n Ωs _ P _ L τ js A v κ₀ h φ ι _ X hR hv hφ hκ hκ' hh
  have hε : 0 < 1 / ((C * 1) ^ 2 + ((m : ℝ) + 1)) := by positivity
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := high_sizes hε hR.adm hR.volume
  have hu1 := (Leg.sizes hε L hR.adm).1
  rw [one_div_one_div] at hu1
  have hNg8 : 8 ≤ L.Ng := (le_max_right _ _).trans s10
  have hu0 : 0 < L.uSize := by linarith
  have hB' := hR.adm.base
  have hz := hR.adm.meas_z
  have hv0 : 0 ≤ v := le_trans (sub_nonneg.2 (high_time_mono L hR.start)) hv
  have hh0 : 0 < h := (Real.exp_pos _).trans_le hh
  have hh1 : 1 / (3 * (l : ℝ) ^ 2) ≤ h := (high_floor_ge (by linarith) s8 le_rfl).trans hh
  have hsq : C * √L.γ ≤ 1 := by
    have := high_sqrt_small hC s1 s3 one_pos (le_trans (by linarith) hu1)
    rwa [div_one] at this
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  obtain ⟨f1, -, f2⟩ := floor_numeric e L.uSize L.p 0 hu0 s9 (by positivity)
  have f3 : ∀ ω, firstSq (X ω) ≤ L.uSize ^ e → (m + 1) * (fl * firstSq (X ω)) ≤ h := by
    intro ω hω
    have g1 := (floor_numeric e L.uSize L.p _ hu0 s9 hω).2.1
    rw [← hfl] at g1
    refine le_trans ?_ hh
    calc _ ≤ Real.exp L.p * Real.exp (-(2 * L.p)) := by
          refine mul_le_mul ?_ g1 (mul_nonneg (hfl ▸ f1.le) (high_firstSq_nonneg _))
            (Real.exp_pos _).le
          exact le_trans (by nlinarith [sq_nonneg (C * 1)]) (hu1.trans s9)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have f4 : ∀ ω, firstSq (X ω) ≤ L.uSize ^ e → fl * firstSq (X ω) ≤ h := by
    intro ω hω
    refine le_trans ?_ (f3 ω hω)
    refine le_mul_of_one_le_left (mul_nonneg (hfl ▸ f1.le) (high_firstSq_nonneg _)) ?_
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← hfl] at f1 f2
  rw [s8] at f2
  have hfl1 : fl ≤ 1 := hfl ▸ high_floorE_le_one e (zero_le_one.trans hR.adm.one_le_p)
  obtain ⟨Hd, hHd⟩ : ∃ Hd : RespData l → ℝ, Hd = compH κ₀ (1 / 100) h := ⟨_, rfl⟩
  have hHge : ∀ ω j, h ≤ Hd (L.dat ω j) := fun ω j => hHd ▸ high_compH_ge L s1 ω j hκ
  have hH0 : ∀ ω j, 0 < Hd (L.dat ω j) := fun ω j => hh0.trans_le (hHge ω j)
  have hmeas : ∀ (b : Bool) (o j : ℕ), js ≤ j →
      Measurable[gridPast (L.k₀ + j)] (fun ω => high_sum b fl (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => Hd (L.dat ω j)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => sumN (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => sumS (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (X ω)) := by
    intro b o j hj
    obtain ⟨k0, k1, k2, k3, k6⟩ :=
      high_meas_node L s1 hB' hz φ o hj hR.map fl κ₀ (1 / 100) h
    refine ⟨?_, hHd ▸ k6, k1, k2, k0⟩
    cases b
    · simpa only [high_sum] using k3
    · simpa only [high_sum] using k1
  have hnum0 : ∀ b (d : RespData l) o (Z : Matrix (Site l) ι ℝ), 0 ≤ high_sum b fl d φ o Z := by
    intro b d o Z
    obtain ⟨g1, g2, g3, -⟩ := sumSe_bounds d φ o f1.le Z
    cases b
    · simp only [high_sum]
      exact g2.trans g3
    · simpa only [high_sum] using g1
  -- the common exit
  obtain ⟨σ, hσ, hστ, hσ1, hσ2⟩ := high_exit L hR.stop.stop hR.stop.le_nT js
    (fun j ω => ∃ (b : Bool) (a : Fin (m + 1)), high_ceil b KN KS a * Hd (L.dat ω j) <
      high_sum b fl (L.dat ω j) φ a (X ω)) (fun j hj => by
      rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun b => ?_
      rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun a => ?_
      obtain ⟨k1, k2, -⟩ := hmeas b a j hj
      exact high_ms_lt _ k2 k1 _)
  have hbelow : ∀ ω j, js ≤ j → j < σ ω → ∀ b, ∀ a ≤ m,
      high_sum b fl (L.dat ω j) φ a (X ω) ≤ high_ceil b KN KS a * Hd (L.dat ω j) := by
    intro ω j h1 h2 b a ha
    by_contra h3
    exact hσ1 ω j h1 h2 ⟨b, ⟨a, Nat.lt_succ_iff.2 ha⟩, not_le.1 h3⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = A ∩ ({ω | firstSq (X ω) ≤ L.uSize ^ e} ∩ ⋂ a : Fin (m + 1),
    {ω | sumN (L.dat ω js) φ a (X ω) + sumS (L.dat ω js) φ a (X ω) ≤ Hd (L.dat ω js)}) :=
    ⟨_, rfl⟩
  have hAm : MeasurableSet[gridPast (L.k₀ + js)] A' := by
    rw [hA']
    refine MeasurableSet.inter hR.event (MeasurableSet.inter
      (high_ms_le _ (hmeas true 0 js le_rfl).2.2.2.2 _) (MeasurableSet.iInter fun a => ?_))
    obtain ⟨-, k2, k3, k4, -⟩ := hmeas true a js le_rfl
    exact high_ms_le2 _ (k3.add k4) k2
  have hAF : ∀ ω ∈ A', firstSq (X ω) ≤ L.uSize ^ e := fun ω hω => by rw [hA'] at hω; exact hω.2.1
  have hstart : ∀ ω ∈ A', ∀ b, ∀ a ≤ m,
      high_sum b fl (L.dat ω js) φ a (X ω) / Hd (L.dat ω js) ≤ 2 := by
    intro ω hω b a ha
    have g5 := f4 ω (hAF ω hω)
    rw [hA'] at hω
    have g4 := Set.mem_iInter.1 hω.2.2 ⟨a, Nat.lt_succ_iff.2 ha⟩
    simp only [Set.mem_ofPred_eq] at g4
    obtain ⟨g1, g2, -, g3⟩ := sumSe_bounds (L.dat ω js) φ a f1.le (X ω)
    have g6 := hHge ω js
    rw [div_le_iff₀ (hH0 ω js)]
    cases b <;> simp only [high_sum] <;> linarith
  -- one test
  have test : ∀ q : Bool × Fin m, gridMeasure P (A' ∩ {ω | ∃ j, js ≤ j ∧ j ≤ σ ω ∧
      (L.st ω j).1 = true ∧ Real.exp (-(49 / 100 * (L.t j - L.t js))) *
        (high_sum q.1 fl (L.dat ω js) φ (q.2 + 1) (X ω) / Hd (L.dat ω js)) +
        (high_ceil q.1 KN KS (q.2 + 1) / 32 + 2) / (49 / 100) +
        4 * (high_ceil q.1 KN KS (q.2 + 1) / 64) <
        high_sum q.1 fl (L.dat ω j) φ (q.2 + 1) (X ω) / Hd (L.dat ω j)}) ≤
      ENNReal.ofReal (8 * (1 + v) * Real.exp (-(min (1 / (4096 * C)) 1 * L.uSize))) *
        gridMeasure P A' := by
    intro q
    have hc := hcl8 q.1 (q.2 + 1)
    have ho : (q.2 : ℕ) + 1 ≤ m := q.2.isLt
    have hdr : ∀ ω ∈ A', ∀ j, js ≤ j → j < σ ω →
        genAt (L.H0 ω) L.E L.γ (fun d => high_sum q.1 fl d φ (q.2 + 1) (X ω) / Hd d) (L.st ω j).2
          (L.t j) ≤ -(49 / 100) * (high_sum q.1 fl (L.dat ω j) φ (q.2 + 1) (X ω) / Hd (L.dat ω j)) +
            (high_ceil q.1 KN KS (q.2 + 1) / 32 + 2) ∧
        bracketAt (L.H0 ω) L.E L.γ (fun d => high_sum q.1 fl d φ (q.2 + 1) (X ω) / Hd d)
          (L.st ω j).2 (L.t j) ≤ C * L.γ := by
      intro ω hω j h1 h2
      have hf := high_node hS hR.adm hR.stop (h2.trans_le (hστ ω))
      have hb := hbelow ω j h1 h2
      have g := HD l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hf.1 _ (high_dat L ω j) φ hφ ι
        (X ω) fl κ₀ h f1 hκ hh0 (f3 ω (hAF ω hω))
        (fun a ha => by
          have h3 := hb true a ha
          have h4 := hb false a ha
          simp only [high_sum, high_ceil, hHd] at h3 h4
          exact ⟨h3, h4⟩) (q.2 + 1) (by omega) ho
      rw [← hHd] at g
      have g0 : 0 ≤ high_sum q.1 fl (L.dat ω j) φ (q.2 + 1) (X ω) / Hd (L.dat ω j) :=
        div_nonneg (hnum0 _ _ _ _) (hH0 ω j).le
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g
      rcases q with ⟨b, o⟩
      cases b <;> simp only [high_sum, high_ceil] at g0 ⊢
      · exact ⟨g3.trans (by linarith), g4⟩
      · exact ⟨g1.trans (by linarith), g2⟩
    have hrun : CapRun cr a₀ a₂ Cr' (C * L.γ) L js σ A' X
        (fun θ d => high_sum q.1 fl d φ (q.2 + 1) θ / Hd d) := by
      refine ⟨hσ, fun ω => (hστ ω).trans (hR.stop.le_nT ω), hAm, hR.map, ?_,
        fun ω hω j h1 h2 => ?_, fun ω hω j h1 h2 => (hdr ω hω j h1 h2).2⟩
      · obtain ⟨k1, k2, k3⟩ := high_meas_aux (ι := ι) L s1 hB' hz φ (q.2 + 1) fl κ₀ (1 / 100) h
        rw [hHd]
        rcases q with ⟨b, o⟩
        cases b <;> simp only [high_sum]
        · exact k2.div k3
        · exact k1.div k3
      · have hf := high_node hS hR.adm hR.stop (h2.trans_le (hστ ω))
        have g := HC l (L.H0 ω) L.E L.γ _ (L.t j) (L.st ω j).2 (hR.adm.norm ω) hR.adm.energy s1 s2
          s6 s5 le_rfl hf.2.2.1 hf.2.2.2 hf.2.1 Unit ι 0 (X ω) φ (q.2 + 1) fl h κ₀ (1 / 100)
          hφ ho ((hAF ω hω).trans (pow_le_pow_left₀ hu0.le s7 e))
          (by rw [high_firstSq_zero]; positivity) f2 hfl1 hh1 hκ
          (high_amp_le (by linarith) s8 hCr hκ')
          (by norm_num) (by norm_num)
        rw [← hHd] at g
        rcases q with ⟨b, o⟩
        cases b <;> simp only [high_sum]
        · exact g.2.1
        · exact g.1
    have key := HM c _ Dt l n Ωs P L js σ A' (Matrix (Site l) ι ℝ) X
      (fun θ d => high_sum q.1 fl d φ (q.2 + 1) θ / Hd d) (C * L.γ) v
      (high_ceil q.1 KN KS (q.2 + 1) / 64) (49 / 100) (high_ceil q.1 KN KS (q.2 + 1) / 32 + 2)
      (high_adm hR.adm (le_max_left _ _)) hrun hR.start (by positivity) hv (by
        have : L.Ng⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) hNg8
        linarith) le_rfl (by linarith) (by linarith)
      (fun ω _ => div_nonneg (hnum0 _ _ _ _) (hH0 ω js).le)
      (fun ω hω j h1 h2 => (hdr ω hω j h1 h2).1)
    refine key.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact high_fail hC s1 s3 (by linarith) (s7.trans s11) hv0 hu0
  have hU := high_union (gridMeasure P) A' _ _ _ (fun q => by positivity) subset_rfl test
  refine (measure_mono ?_).trans (hU.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (measure_mono (by rw [hA']; exact Set.inter_subset_left))))
  · rintro ω ⟨hA, h2, h3, j, h4, h5, h6, h7, o, ho, h8⟩
    have hω : ω ∈ A' := by
      rw [hA']
      refine ⟨hA, h2, Set.mem_iInter.2 fun a => ?_⟩
      rw [hHd]
      exact h3 a (Nat.lt_succ_iff.1 a.isLt)
    obtain ⟨g1, g2, g3, g4⟩ := sumSe_bounds (L.dat ω j) φ o f1.le (X ω)
    have hbad : ∃ (b : Bool) (a : Fin (m + 1)), high_ceil b KN KS a * Hd (L.dat ω j) <
        high_sum b fl (L.dat ω j) φ a (X ω) := by
      by_contra hn
      simp only [not_exists, not_lt] at hn
      have e1 : sumN (L.dat ω j) φ o (X ω) ≤ KN o * Hd (L.dat ω j) :=
        by simpa only [high_sum, high_ceil] using hn true ⟨o, Nat.lt_succ_iff.2 ho⟩
      have e2 : sumSe fl (L.dat ω j) φ o (X ω) ≤ KS o * Hd (L.dat ω j) :=
        by simpa only [high_sum, high_ceil] using hn false ⟨o, Nat.lt_succ_iff.2 ho⟩
      have e3 : KN o + KS o ≤ ∑ a ∈ Finset.range (m + 1), (KN a + KS a) :=
        Finset.single_le_sum (f := fun a => KN a + KS a) (fun a _ => by linarith [hK8 a])
          (Finset.mem_range.2 (Nat.lt_succ_iff.2 ho))
      have e4 := mul_le_mul_of_nonneg_right e3 (hH0 ω j).le
      rw [← hHd] at h8
      linarith
    obtain ⟨i, i1, i2, ⟨b, a, i3⟩, i4⟩ := high_first (p := fun j => ∃ (b : Bool) (a : Fin (m + 1)),
      high_ceil b KN KS a * Hd (L.dat ω j) < high_sum b fl (L.dat ω j) φ a (X ω)) h4 hbad
    have i5 := hσ2 ω i (i2.trans h5) i4
    have hal := high_alive_le hR.stop.alive i2 h5 h6
    have hK := hcl8 b a
    have hHi := hH0 ω i
    have ha0 : (a : ℕ) ≠ 0 := by
      intro ha
      have g5 := h7 i i1 i2
      rw [zeroOut_coord _ φ, ← hHd] at g5
      obtain ⟨g1, g2, -, g6⟩ := sumSe_bounds (L.dat ω i) φ 0 f1.le (X ω)
      have g7 := f4 ω h2
      have g8 := hHge ω i
      have g9 : 8 * Hd (L.dat ω i) ≤ high_ceil b KN KS a * Hd (L.dat ω i) :=
        mul_le_mul_of_nonneg_right hK hHi.le
      rw [ha] at i3 g9
      cases b <;> simp only [high_sum] at i3 <;> linarith
    obtain ⟨a', ha'⟩ : ∃ a' : Fin m, (a : ℕ) = a' + 1 :=
      ⟨⟨a - 1, by omega⟩, by simp only; omega⟩
    refine Set.mem_iUnion.2 ⟨(b, a'), hω, i, i1, i5, hal, ?_⟩
    simp only [← ha']
    have j1 := hstart ω hω b a (Nat.lt_succ_iff.1 a.isLt)
    have j0 : 0 ≤ high_sum b fl (L.dat ω js) φ a (X ω) / Hd (L.dat ω js) :=
      div_nonneg (hnum0 _ _ _ _) (hH0 ω js).le
    have j2 : Real.exp (-(49 / 100 * (L.t i - L.t js))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [high_time_mono L i1])
    have j3 := mul_le_of_le_one_left j0 j2
    have j4 : high_ceil b KN KS a < high_sum b fl (L.dat ω i) φ a (X ω) / Hd (L.dat ω i) := by
      rwa [lt_div_iff₀ hHi]
    refine lt_trans ?_ j4
    have j5 : (high_ceil b KN KS a / 32 + 2) / (49 / 100) =
        100 / 49 * (high_ceil b KN KS a / 32 + 2) := by ring
    rw [j5]
    linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have e0 := Real.exp_pos (-(min (1 / (4096 * C)) 1 * L.uSize))
    have e1 : 0 ≤ (1 + v) * Real.exp (-(min (1 / (4096 * C)) 1 * L.uSize)) := by positivity
    nlinarith

end AndersonEdge
