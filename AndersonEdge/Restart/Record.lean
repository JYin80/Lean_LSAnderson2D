module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Restart.TransferForm

/-!
# The entrance record after the marks

§22.3 [sub:restart-5]: the interval whose base matrix carries the marks, and the entrance record of
Proposition 17 [pr:continuation] for it, from the same record of the native state at the same time.
Every constant changes by at most a loss `η`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- The constants of the low data with the loss `η`, §22.3 [sub:restart-5]. -/
def LegLow.marked (c : LegLow) (η : ℝ) : LegLow :=
  { c with qin := c.qin + η, b := c.b - η, B := c.B + η, aH := c.aH + 1, K := fun j => c.K j + η }

/-- The interval after the marks, §22.3 [sub:restart-5]: the base matrix is `H₀ + diag(U)`, and the
entrance scales `b_i`, `e_i` have the loss `η`. -/
def Leg.marked {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} (L : Leg l n Ωs)
    (U : GridSpace (Site l) n Ωs → Site l → ℝ) (η : ℝ) : Leg l n Ωs :=
  { L with
    H0 := fun ω => L.H0 ω + diagonal fun x => (U ω x : ℂ)
    bi := L.bi + η
    ei := L.ei + η }

/-- The native state of §22.3 [sub:restart-5] on the entrance event, in the terms of (22.7)
[eq:G40]: `b` bounds the logarithms of all polynomial and exponential costs in `i`. -/
structure Leg.Native {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (c : LegLow) (h b : ℝ) : Prop where
  /-- The mesh. -/
  mesh : 0 < h ∧ h ≤ 1 ∧ 2 ≤ h * l
  /-- `0 < γ ≤ 1`. -/
  size : 0 < L.γ ∧ L.γ ≤ 1
  /-- `β ≤ h²` and `uβ ≤ 2h²` at the entrance. -/
  var : remVar L.γ (L.t 0) ≤ h ^ 2 ∧ 1 / L.γ * remVar L.γ (L.t 0) ≤ 2 * h ^ 2
  /-- `ℓ_i ≤ L`, `hℓ_i ≤ e^b` and `log L ≤ e^b`. -/
  length : ∀ ω ∈ L.A, ellOf (L.dat ω 0) ≤ l ∧ h * ellOf (L.dat ω 0) ≤ Real.exp b
  /-- `b ≥ 1` and `log L ≤ e^b`. -/
  range : 1 ≤ b ∧ Real.log l ≤ Real.exp b
  /-- `e^{−b} ≤ 1 − q_i` and `B ≤ e^b`. -/
  consts : Real.exp (-b) ≤ 1 - c.qin ∧ c.B ≤ Real.exp b
  /-- `y ≥ e^{−b}`. -/
  low : ∀ ω ∈ L.A, ∀ x, Real.exp (-b) ≤ (L.dat ω 0).y x
  /-- The decay (22.7) [eq:G40]. -/
  decay : ∀ ω ∈ L.A, ExpKernel h b (L.dat ω 0).G

/-- The ranges of the constants survive a small loss. -/
theorem LegLow.marked_ok {c : LegLow} {η : ℝ} (hc : c.Ok) (h0 : 0 ≤ η) (h1 : c.qin + η < 1)
    (h2 : η < c.b) : (c.marked η).Ok := by
  have hq : 0 ≤ c.qin + η := add_nonneg hc.gap.1 h0
  have hb : 0 < c.b - η := sub_pos.2 h2
  have hbB : c.b - η ≤ c.B + η := by linarith [hc.form.2]
  exact ⟨⟨hq, h1⟩, hc.side, ⟨hb, hbB⟩, hc.part, hc.center, hc.lab, hc.orders⟩

/-! ### One state -/

/-- The loss of one transfer, with the constant `C`, is at most the common loss. -/
private lemma record_absorb {C C₁ b m : ℝ} (hC : 1 ≤ C) (hb : 1 ≤ b) :
    C * Real.exp (-m + C₁ * b) * Real.exp (C * (C₁ * b)) ≤
      Real.exp (-m + (C₁ + C * C₁ + C) * b) := by
  have h1 : C ≤ Real.exp (C * b) := by
    have h2 := Real.add_one_le_exp (C * b)
    have h3 : C * 1 ≤ C * b := mul_le_mul_of_nonneg_left hb (by linarith)
    linarith
  calc C * Real.exp (-m + C₁ * b) * Real.exp (C * (C₁ * b))
      ≤ Real.exp (C * b) * Real.exp (-m + C₁ * b) * Real.exp (C * (C₁ * b)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- The two states of a marked pair have the same length `ℓ`. -/
private lemma record_ell {l : ℕ} [NeZero l] {h b ε : ℝ} {d d' : RespData l}
    (hp : MarkedPair h b ε d d') : ellOf d' = ellOf d := by
  unfold ellOf RespData.h
  rw [hp.size_eq, hp.var_eq]

/-- The masses of the second state of a marked pair are nonnegative. -/
private lemma record_mass_nonneg {l : ℕ} [NeZero l] {h b ε : ℝ} {d d' : RespData l}
    (hp : MarkedPair h b ε d d') (a : Site l) : 0 ≤ d'.mass a := by
  have h8 := hp.var.1
  have h9 := hp.one_le
  unfold RespData.mass RespData.h
  rw [hp.var_eq, hp.size_eq]
  positivity

/-- The state of a run at the entrance is the state at the start potential and the start time. -/
private lemma record_dat {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) :
    r.dat ω 0 = stateData' (r.H0 ω) r.E r.γ (r.z₀ ω, r.t 0) := by
  simp only [Run.dat, Run.st, frozenSeq]

/-- The state of the interval after the marks at the entrance. -/
private lemma record_marked_dat {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (U : GridSpace (Site l) n Ωs → Site l → ℝ) (η : ℝ) (ω : GridSpace (Site l) n Ωs) :
    (L.marked U η).dat ω 0 =
      stateData' (L.H0 ω + diagonal fun x => (U ω x : ℂ)) L.E L.γ (L.z₀ ω, L.t 0) := by
  rw [record_dat (L.marked U η).toRun ω]
  simp only [Leg.marked, Run.t]

/-- A real symmetric matrix with a real diagonal added is real symmetric. -/
private lemma record_realSym {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (U : Site l → ℝ) : RealSym (H0 + diagonal fun x => (U x : ℂ)) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (U x))), fun x z => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hH.2, zero_add]
  by_cases hxz : x = z
  · rw [hxz, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ hxz, Complex.zero_im]

/-- All transfers of §22.3 [sub:restart-5] at one entrance history, with one constant `C₀`. -/
private lemma record_pair (c : LegLow) (hc : c.Ok) (k : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (L : Leg l n Ωs) (h b m : ℝ) (U : GridSpace (Site l) n Ωs → Site l → ℝ) (η : ℝ),
    L.BaseOK → L.Native c h b → L.Low c → C₀ * b ≤ m → η = Real.exp (-m + C₀ * b) →
    (∀ ω ∈ L.A, UnitMass h (fun x => (U ω x : ℂ)) (Real.exp (-m))) → ∀ ω ∈ L.A,
      let d := L.dat ω 0
      let d' := (L.marked U η).dat ω 0
      (L.z₀ ω, L.t 0) ∈ rootDomain' (L.H0 ω + diagonal fun x => (U ω x : ℂ)) L.E L.γ ∧
      OpNormLe (analyticQ d'.G d'.β) (c.qin + η) ∧
      (∀ x z, Real.log (2 + (‖d'.G x z‖ + 1 / d'.y x)) ≤ L.bi + η) ∧
      EmpErr d' L.m₀ c.ρ₀ (L.ei + η) ∧ ellOf d' = ellOf d ∧
      FormBounds d' L.part (c.b - η) (c.B + η) ∧ (∀ j ∈ c.low, d'.J j ≤ c.K j + η) ∧
      ∀ Ck, 0 ≤ Ck → Ck ≤ Real.exp b → EntranceHigh d k Ck L.part →
        EntranceHigh d' k (Ck + η) L.part := by
  obtain ⟨A, hA, HA⟩ := marked_state
  obtain ⟨C1, h1, H1⟩ := marked_gap
  obtain ⟨C2, h2, H2⟩ := marked_cap
  obtain ⟨C3, h3, H3⟩ := marked_emp
  obtain ⟨C4, h4, H4⟩ := marked_form c.κm c.κp hc.part.1 hc.part.2
  obtain ⟨C5, h5, H5⟩ := marked_high k c.κm c.κp hc.part.1 hc.part.2
  choose Cj hj Hj using marked_moment
  obtain ⟨C, hC, hC1, hC2, hC3, hC4, hC5, hCj⟩ : ∃ C : ℝ, 1 ≤ C ∧ C1 ≤ C ∧ C2 ≤ C ∧ C3 ≤ C ∧
      C4 ≤ C ∧ C5 ≤ C ∧ ∀ j ∈ c.low, Cj j ≤ C := by
    have hs : ∀ j ∈ c.low, Cj j ≤ ∑ j ∈ c.low, Cj j := fun j hj' =>
      Finset.single_le_sum (f := Cj) (fun i _ => zero_le_one.trans (hj i)) hj'
    have h0 : 0 ≤ ∑ j ∈ c.low, Cj j := Finset.sum_nonneg fun i _ => zero_le_one.trans (hj i)
    refine ⟨C1 + C2 + C3 + C4 + C5 + ∑ j ∈ c.low, Cj j, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj' => ?_⟩
    all_goals first | linarith | (have := hs j hj'; linarith)
  refine ⟨A + C * A + C, by nlinarith, ?_⟩
  intro l _ n Ωs _ L h b m U η hB hN hL hm hη hU ω hω
  have hb := hN.range.1
  have hb0 : 0 ≤ b := by linarith
  have hAm : A * b ≤ m := by nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ C * A + C) hb0]
  have hε : 0 < Real.exp (-m + A * b) := Real.exp_pos _
  have hε1 : Real.exp (-m + A * b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hη1 : η ≤ 1 := hη ▸ Real.exp_le_one_iff.2 (by linarith)
  have hloss : ∀ C', 1 ≤ C' → C' ≤ C →
      C' * Real.exp (-m + A * b) * Real.exp (C' * (A * b)) ≤ η := fun C' h0 h1 => by
    rw [hη]
    refine le_trans ?_ (record_absorb hC hb)
    gcongr
  intro d d'
  have hd : d = stateData' (L.H0 ω) L.E L.γ (L.z₀ ω, L.t 0) := record_dat L.toRun ω
  have hd' : d' = stateData' (L.H0 ω + diagonal fun x => (U ω x : ℂ)) L.E L.γ
      (L.z₀ ω, L.t 0) := record_marked_dat L U η ω
  obtain ⟨hr, hp⟩ := HA l h L.E L.γ b m c.qin (L.H0 ω) (U ω) (L.z₀ ω, L.t 0) d hN.mesh.1
    hN.mesh.2.1 hN.mesh.2.2 hN.size.1 hN.size.2 hb hN.range.2 (hB.2 ω) (hL.root ω hω) hd
    (hd ▸ hN.var.1) (hd ▸ hN.var.2) (hN.length ω hω).2 hc.gap.1 hN.consts.1 (hL.gap ω hω)
    (hN.low ω hω) (hN.decay ω hω) (hU ω hω) hAm
  rw [← hd'] at hp
  have hBb : c.B ≤ Real.exp (A * b) := hN.consts.2.trans (Real.exp_le_exp.2 (by nlinarith))
  have hRS := record_realSym (hB.2 ω) (U ω)
  have hell := record_ell hp
  refine ⟨hr, ?_, ?_, ?_, hell, ?_, ?_, ?_⟩
  · have hq := hc.gap.1
    refine fun v => (H1 l h _ _ c.qin d d' hp hε1 hq (hL.gap ω hω) v).trans ?_
    have h0 := hloss C1 h1 hC1
    gcongr
  · intro x z
    exact (H2 l h _ _ L.bi d d' hp ((hloss C2 h2 hC2).trans hη1) (hL.cap ω hω) x z).trans
      (by linarith [hloss C2 h2 hC2])
  · intro x₀ y₀ R hR
    refine (H3 l h _ _ c.ρ₀ L.ei L.m₀ d d' hp hc.side.1 (hL.emp ω hω) x₀ y₀ R hR).trans ?_
    have h0 := hloss C3 h3 hC3
    have h6 : 1 ≤ Real.exp (C3 * (A * b)) := Real.one_le_exp (by positivity)
    have h7 : C3 * Real.exp (-m + A * b) ≤ η :=
      (le_mul_of_one_le_right (by positivity) h6).trans h0
    gcongr
  · have h0 := hloss C4 h4 hC4
    have hF := H4 l h _ _ c.b c.B d d' L.part hp
      (hd ▸ pairForm_state (hB.2 ω) hN.size.1 (hL.root ω hω))
      (hd' ▸ pairForm_state hRS hN.size.1 hr)
      (h0.trans hη1) (hN.length ω hω).1 (hL.part_cmp ω hω) hc.form.1.le hBb hc.form.2
      (hL.form ω hω)
    have hfm : ∀ f, 0 ≤ L.part.form d'.mass f := fun f => by
      unfold Spatial.CellGrid.form
      refine add_nonneg
        (Finset.sum_nonneg fun a _ => mul_nonneg (record_mass_nonneg hp a) (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
      split_ifs <;> positivity
    refine fun f => ⟨le_trans ?_ (hF f).1, (hF f).2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (hfm f)
    · exact mul_le_mul_of_nonneg_right (by linarith) (hfm f)
  · intro j hj'
    have h0 := hloss (Cj j) (hj j) (hCj j hj')
    have := Hj j l h _ _ d d' hp (h0.trans hη1)
    have hm := hL.moments ω hω j hj'
    linarith
  · intro Ck hk0 hk1 hH
    have h0 := hloss C5 h5 hC5
    have := H5 l h _ _ Ck d d' L.part hp (h0.trans hη1) (hN.length ω hω).1 (hL.part_cmp ω hω) hk0
      (hk1.trans (Real.exp_le_exp.2 (by nlinarith))) hH
    refine ⟨this.1.trans (by linarith), fun S hS I x => (this.2 S hS I x).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (record_mass_nonneg hp a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-! ### The record -/

/-- The entrance record after the marks, §22.3 [sub:restart-5]: if the native interval has the low
data with constants `c` and the decay (22.7) [eq:G40] with parameter `b`, and `U` is real with mass
at most `e^{−m}`, `C₀b ≤ m`, then the marked interval has the low data with every constant changed
by at most `η = e^{−m+C₀b}`. -/
theorem marked_low (c : LegLow) (hc : c.Ok) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (L : Leg l n Ωs) (h b m : ℝ) (U : GridSpace (Site l) n Ωs → Site l → ℝ),
    L.BaseOK → L.Native c h b → L.Low c → C₀ * b ≤ m →
    (∀ ω ∈ L.A, UnitMass h (fun x => (U ω x : ℂ)) (Real.exp (-m))) →
      (L.marked U (Real.exp (-m + C₀ * b))).Low (c.marked (Real.exp (-m + C₀ * b))) := by
  obtain ⟨C₀, h0, H⟩ := record_pair c hc 0
  refine ⟨C₀, h0, ?_⟩
  intro l _ n Ωs _ L h b m U hB hN hL hm hU
  have K := H l n Ωs L h b m U _ hB hN hL hm rfl hU
  refine ⟨fun ω hω => (K ω hω).1, fun ω hω => (K ω hω).2.1, fun ω hω => (K ω hω).2.2.1,
    hL.center, fun ω hω => (K ω hω).2.2.2.1, fun ω hω => ?_,
    fun ω hω => (K ω hω).2.2.2.2.2.1, fun ω hω => (K ω hω).2.2.2.2.2.2.1⟩
  have hcmp := hL.part_cmp ω hω
  rw [← (K ω hω).2.2.2.2.1] at hcmp
  exact hcmp

/-- The high data (15.1) [eq:F35] after the marks, §22.3 [sub:restart-5], at the order `k`. -/
theorem marked_highLeg (c : LegLow) (hc : c.Ok) (k : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (L : Leg l n Ωs) (h b m Ck : ℝ) (U : GridSpace (Site l) n Ωs → Site l → ℝ),
    L.BaseOK → L.Native c h b → L.Low c → 0 ≤ Ck → Ck ≤ Real.exp b → C₀ * b ≤ m →
    (∀ ω ∈ L.A, UnitMass h (fun x => (U ω x : ℂ)) (Real.exp (-m))) → L.High k Ck →
      (L.marked U (Real.exp (-m + C₀ * b))).High k (Ck + Real.exp (-m + C₀ * b)) := by
  obtain ⟨C₀, h0, H⟩ := record_pair c hc k
  refine ⟨C₀, h0, ?_⟩
  intro l _ n Ωs _ L h b m Ck U hB hN hL hk0 hk1 hm hU hH ω hω
  exact (H l n Ωs L h b m U _ hB hN hL hm rfl hU ω hω).2.2.2.2.2.2.2 Ck hk0 hk1 (hH ω hω)

end AndersonEdge
