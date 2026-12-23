module

public import Anderson2D.Unif.Legs
public import Anderson2D.Flow.Entrance
public import Anderson2D.Spatial.Empirical
public import Anderson2D.Spatial.EmpiricalStep
public import Anderson2D.Spatial.EmpiricalLineRun
public import Anderson2D.Return.AfterJump

/-!
# One empirical event across returns, (18.3) and (18.4)

The continuous part of the empirical process across returns, line 1 of (6.23) for it along all
legs by one comparison from the first return, and the empirical error (9.2) at every alive node of
every leg on the events where the jump bounds hold.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

section Track

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
/-- Alive through leg `i` up to the absolute node `j`: every earlier leg `i' < i` is alive at
every node of `[ret i', ret(i'+1) + 1]`, so its state at the incoming trace `ret(i'+1)` lies in its
own guard (the stop at the incoming trace), and leg `i` is alive at every node of
`[ret i, min(ret(i+1), j)]`. -/
def LegRun.AliveTo (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i j : ℕ) : Prop :=
  ∀ i' ≤ i, ∀ j', R.ret i' ≤ j' →
    j' ≤ (if i' < i then R.ret (i' + 1) + 1 else min (R.ret (i' + 1)) j) →
    ((R.leg i').st ω (j' - R.ret i')).1 = true

/-- The continuous part `X` of (B3-3-78) across returns at the node `j` of leg `i`:
`ν^i_j − ν^0_{ret 0}` minus the jumps `ν^{i'+1} − ν^{i'}` at the returns `ret(i'+1)`, `i' < i`. -/
def LegRun.legX (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i j : ℕ) : Site l → ℂ :=
  fun a => (R.datAt ω i j).ν a - (R.datAt ω 0 (R.ret 0)).ν a -
    ∑ i' ∈ Finset.range i,
      ((R.datAt ω (i' + 1) (R.ret (i' + 1))).ν a - (R.datAt ω i' (R.ret (i' + 1))).ν a)

end Track

/-! ### The legs as one frozen process

The jump-subtracted process (B3-3-78) across returns as a process of the absolute node, its
increments and its measurability, for line 1 of (6.23) by one comparison from the
first return (§10.3.2 [sc-B22-2]). -/

open Anderson2D.Spatial

/-- Legs of one frozen process on a common grid: energy `E`, `γ = 1/𝔪`, grid, guard family,
truncation level, return nodes, and the base matrix and start of each leg. -/
structure returns_Fam (l : ℕ) (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The energy. -/
  E : ℝ
  /-- `γ = 1/𝔪`. -/
  γ : ℝ
  /-- The grid. -/
  g : GridNodes n
  /-- The guard family. -/
  G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)
  /-- The truncation level. -/
  x : ℝ
  /-- The return nodes. -/
  ret : ℕ → ℕ
  /-- The base matrix of each leg. -/
  Hs : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ
  /-- The start of each leg. -/
  zs : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ

/-- The leg in force at the absolute node `k`: the least `i` with `k < ret (i + 1)`. -/
def returns_idx (ret : ℕ → ℕ) (k : ℕ) : ℕ := sInf {i | k < ret (i + 1)}

section Fam

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The frozen state of leg `i` at the absolute node `k`. -/
def returns_st (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (i k : ℕ) :
    Bool × (Site l → ℝ) :=
  famSt F.g F.γ F.G F.x (F.ret i) (F.zs i) (F.Hs i) ω (k - F.ret i)

/-- The real and imaginary parts `F_c` of `ν` of leg `i` at the absolute node `k`. -/
def returns_F (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (i k : ℕ)
    (c : Site l × Bool) : ℝ :=
  empiricalStep_F (F.Hs i ω) F.E F.γ (gridTime F.g k) c (returns_st F ω i k).2

/-- The parts of the continuous part (B3-3-78) at the node `k` of leg `i`: `ν^i_k − ν^0_{ret 0}`
minus the jumps at the returns `ret (i' + 1)`, `i' < i`. -/
def returns_Xa (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (i k : ℕ)
    (c : Site l × Bool) : ℝ :=
  returns_F F ω i k c - returns_F F ω 0 (F.ret 0) c -
    ∑ i' ∈ Finset.range i, (returns_F F ω (i' + 1) (F.ret (i' + 1)) c -
      returns_F F ω i' (F.ret (i' + 1)) c)

/-- The parts of the continuous part at the offset `t` from the first return, along the leg in
force. -/
def returns_Xr (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (t : ℕ)
    (c : Site l × Bool) : ℝ :=
  returns_Xa F ω (returns_idx F.ret (F.ret 0 + t)) (F.ret 0 + t) c

/-- The continuous part at the offset `t` from the first return. -/
def returns_Xc (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (t : ℕ) (b : Site l) :
    ℂ :=
  (returns_Xr F ω t (b, true) : ℂ) + (returns_Xr F ω t (b, false) : ℂ) * Complex.I

/-- The active test at the absolute node `k`: every leg `i` with `ret i ≤ k ≤ ret (i + 1)` is
alive at `k` with its state in its guard. -/
def returns_test (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  ∀ i, F.ret i ≤ k → k ≤ F.ret (i + 1) →
    frozenActive F.g F.γ (F.G (F.Hs i ω)) F.x (F.ret i) (F.zs i) (k - F.ret i) ω

/-- Active at the offset `t`: the active test at `ret 0 + t` and the parts of the continuous part
at most `2L²`. -/
def returns_act (F : returns_Fam l n Ωs) (t : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  returns_test F ω (F.ret 0 + t) ∧ ∀ c, |returns_Xr F ω t c| ≤ 2 * (l : ℝ) ^ 2

/-- The base matrix of the leg in force at the offset `t`. -/
def returns_H (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (t : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  F.Hs (returns_idx F.ret (F.ret 0 + t)) ω

/-- The state of the leg in force at the offset `t`. -/
def returns_ζ (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (t : ℕ) : Site l → ℝ :=
  (returns_st F ω (returns_idx F.ret (F.ret 0 + t)) (F.ret 0 + t)).2

/-- The square sum `Z_t = Σ_{c ∈ U × {Re, Im}} X_c²` on the square `U = sqrW o R`. -/
def returns_Z (F : returns_Fam l n Ωs) (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) :
    ℝ :=
  ∑ c ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool), returns_Xr F ω t c ^ 2

/-- The coefficients `A_y = Σ_c 2 X_c ∂_y F_c(ζ_t)` of the linear term of one step. -/
def returns_Apd (F : returns_Fam l n Ωs) (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) : ℝ :=
  ∑ c ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool),
    2 * returns_Xr F ω t c *
      empiricalStep_pd (empiricalStep_F (returns_H F ω t) F.E F.γ (gridTime F.g (F.ret 0 + t + 1)) c)
        (returns_ζ F ω t) y

/-- The coefficients of the linear term, kept on the active steps of the window where the
variance bound holds and set to `0` elsewhere. -/
def returns_a (Cs ρ₀ : ℝ) (F : returns_Fam l n Ωs) (o : Site l) (R t : ℕ)
    (ω : GridSpace (Site l) n Ωs) (y : Site l) : ℝ := by
  classical
  exact
    if empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t ∧ returns_act F t ω ∧
      F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
        Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
          (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t))
    then returns_Apd F o R t ω y else 0

/-- The `ℱ_{ret 0 + t}`-measurable input `((H, ζ_t, X_t), 1_{active})` of the centered step. -/
def returns_Y (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω)) (t : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) × (Site l × Bool → ℝ)) × ℝ := by
  classical
  exact ((⟨returns_H F ω t, hsym _ ω⟩, returns_ζ F ω t, returns_Xr F ω t),
    if returns_act F t ω then 1 else 0)

/-- The centered step `W(ξ_{ret 0 + t}) − 𝔼 W` on the window, `0` elsewhere. -/
def returns_dd (ρ₀ : ℝ) (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω))
    (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact
    if empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t then
      empiricalLineRun_fW F.E F.γ F.g F.x (F.ret 0) o R t (returns_Y F hsym t ω)
          (drawAt ω (F.ret 0 + t)) -
        ∫ w, empiricalLineRun_fW F.E F.γ F.g F.x (F.ret 0) o R t (returns_Y F hsym t ω) w
          ∂stdGauss (Site l)
    else 0

/-- The rest `Z_{t+1} − Z_t − (linear term) − (centered step)` of one step. -/
def returns_Q (Cs ρ₀ : ℝ) (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω))
    (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  returns_Z F o R (t + 1) ω - returns_Z F o R t ω -
    boxInd F.x (drawAt ω (F.ret 0 + t)) * Real.sqrt (F.g.stepVarN F.γ (F.ret 0 + t)) *
      (∑ y, returns_a Cs ρ₀ F o R t ω y * drawAt ω (F.ret 0 + t) y) -
    returns_dd ρ₀ F hsym o R t ω

/-- The drift rate `max(−r, min(r, Q/Δ))`, `r = C_s(R² + √Z_t R)/𝔪`, on the window. -/
def returns_dr (Cs ρ₀ : ℝ) (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω))
    (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact
    if empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t then
      max (-(Cs * ((R : ℝ) ^ 2 + Real.sqrt (returns_Z F o R t ω) * R) / (1 / F.γ)))
        (min (Cs * ((R : ℝ) ^ 2 + Real.sqrt (returns_Z F o R t ω) * R) / (1 / F.γ))
          (returns_Q Cs ρ₀ F hsym o R t ω /
            (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t))))
    else 0

/-- The error `Q − Δ · (drift rate)` of one step, on the window. -/
def returns_ee (Cs ρ₀ : ℝ) (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω))
    (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact
    if empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t then
      returns_Q Cs ρ₀ F hsym o R t ω -
        (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t)) *
          returns_dr Cs ρ₀ F hsym o R t ω
    else 0

end Fam

/-! ### The leg in force and the increments of the continuous part -/

/-- The leg in force at `k ≥ ret 0` started at or before `k` and ends after `k`. -/
private theorem returns_idx_spec {ret : ℕ → ℕ} (hret : StrictMono ret) {k : ℕ} (hk : ret 0 ≤ k) :
    ret (returns_idx ret k) ≤ k ∧ k < ret (returns_idx ret k + 1) := by
  have hne : ({i | k < ret (i + 1)} : Set ℕ).Nonempty :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hret.id_le (k + 1))⟩
  have hmem : k < ret (returns_idx ret k + 1) := Nat.sInf_mem hne
  refine ⟨?_, hmem⟩
  rcases Nat.eq_zero_or_pos (returns_idx ret k) with h0 | hpos
  · rw [h0]
    exact hk
  · obtain ⟨i, hi⟩ : ∃ i, returns_idx ret k = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hnot : i ∉ {i | k < ret (i + 1)} := Nat.notMem_of_lt_sInf (by unfold returns_idx at hi; omega)
    rw [hi]
    simpa only [Set.mem_ofPred_eq, not_lt] using hnot

/-- The leg in force at `k` is the leg `i` with `ret i ≤ k < ret (i + 1)`. -/
private theorem returns_idx_eq {ret : ℕ → ℕ} (hret : StrictMono ret) {i k : ℕ} (h1 : ret i ≤ k)
    (h2 : k < ret (i + 1)) : returns_idx ret k = i := by
  refine le_antisymm (Nat.sInf_le h2) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hmem : k < ret (returns_idx ret k + 1) :=
    Nat.sInf_mem (s := {i | k < ret (i + 1)}) ⟨i, h2⟩
  have : ret (returns_idx ret k + 1) ≤ ret i := hret.monotone (by omega)
  omega

section Incr

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- At a shared node the two legs give the same parts of the continuous part. -/
private theorem returns_Xa_ret (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (c : Site l × Bool) :
    returns_Xa F ω (i + 1) (F.ret (i + 1)) c = returns_Xa F ω i (F.ret (i + 1)) c := by
  simp only [returns_Xa, Finset.sum_range_succ]
  ring

/-- Along one leg the continuous part moves by the step of the leg. -/
private theorem returns_Xa_step (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs)
    (i k : ℕ) (c : Site l × Bool) :
    returns_Xa F ω i (k + 1) c =
      returns_Xa F ω i k c + (returns_F F ω i (k + 1) c - returns_F F ω i k c) := by
  simp only [returns_Xa]
  ring

/-- The continuous part at the offset `t + 1` is that of the leg in force at `ret 0 + t`. -/
private theorem returns_Xr_succ (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    (ω : GridSpace (Site l) n Ωs) (t : ℕ) (c : Site l × Bool) :
    returns_Xr F ω (t + 1) c =
      returns_Xa F ω (returns_idx F.ret (F.ret 0 + t)) (F.ret 0 + t + 1) c := by
  obtain ⟨h1, h2⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  set i := returns_idx F.ret (F.ret 0 + t) with hi
  unfold returns_Xr
  rw [show F.ret 0 + (t + 1) = F.ret 0 + t + 1 by ring]
  by_cases hk : F.ret 0 + t + 1 < F.ret (i + 1)
  · rw [returns_idx_eq hret (h1.trans (Nat.le_succ _)) hk]
  · have he : F.ret 0 + t + 1 = F.ret (i + 1) := by omega
    have hj : returns_idx F.ret (F.ret 0 + t + 1) = i + 1 :=
      returns_idx_eq hret he.ge (by rw [he]; exact hret (Nat.lt_succ_self _))
    rw [hj, he, returns_Xa_ret]

/-- The continuous part starts at `0`. -/
private theorem returns_Xr_zero (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    (ω : GridSpace (Site l) n Ωs) (c : Site l × Bool) : returns_Xr F ω 0 c = 0 := by
  unfold returns_Xr
  rw [add_zero, returns_idx_eq hret le_rfl (hret (Nat.lt_succ_self 0))]
  simp [returns_Xa]

/-- At the node `j` of leg `i` the continuous part is that of the offset `j − ret 0`. -/
private theorem returns_Xr_eq (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    (ω : GridSpace (Site l) n Ωs) {i j : ℕ} (h1 : F.ret i ≤ j) (h2 : j ≤ F.ret (i + 1))
    (c : Site l × Bool) : returns_Xr F ω (j - F.ret 0) c = returns_Xa F ω i j c := by
  have h0 : F.ret 0 ≤ j := (hret.monotone (Nat.zero_le i)).trans h1
  unfold returns_Xr
  rw [Nat.add_sub_cancel' h0]
  rcases h2.lt_or_eq with h2 | h2
  · rw [returns_idx_eq hret h1 h2]
  · rw [h2, returns_idx_eq hret le_rfl (hret (Nat.lt_succ_self _)), returns_Xa_ret]

/-- After the last node the frozen states and node times stay put, so does the continuous part. -/
private theorem returns_Xr_stay (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    (ω : GridSpace (Site l) n Ωs) {t : ℕ} (ht : n ≤ F.ret 0 + t) (c : Site l × Bool) :
    returns_Xr F ω (t + 1) c = returns_Xr F ω t c := by
  classical
  obtain ⟨h1, -⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  set i := returns_idx F.ret (F.ret 0 + t) with hi
  rw [returns_Xr_succ F hret, returns_Xa_step]
  have hT : gridTime F.g (F.ret 0 + t + 1) = gridTime F.g (F.ret 0 + t) := by
    unfold gridTime
    congr 2
    omega
  have hS : (returns_st F ω i (F.ret 0 + t + 1)).2 = (returns_st F ω i (F.ret 0 + t)).2 := by
    unfold returns_st famSt
    rw [show F.ret 0 + t + 1 - F.ret i = F.ret 0 + t - F.ret i + 1 by omega]
    have hd : drawAt ω (F.ret i + (F.ret 0 + t - F.ret i)) = 0 := by
      have : ¬ F.ret i + (F.ret 0 + t - F.ret i) < n := by omega
      simp [drawAt, this]
    simp only [frozenSeq, hd, smul_zero, add_zero]
    split_ifs <;> rfl
  have hF : returns_F F ω i (F.ret 0 + t + 1) c = returns_F F ω i (F.ret 0 + t) c := by
    unfold returns_F
    rw [hT, hS]
  rw [hF, sub_self, add_zero]
  rfl

/-- From the offset `t₁` with `n ≤ ret 0 + t₁` on, the continuous part is constant. -/
private theorem returns_Xr_const (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    (ω : GridSpace (Site l) n Ωs) {t₁ : ℕ} (ht : n ≤ F.ret 0 + t₁) (d : ℕ) (c : Site l × Bool) :
    returns_Xr F ω (t₁ + d) c = returns_Xr F ω t₁ c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, returns_Xr_stay F hret ω (by omega), ih]

/-- `‖X_c‖²` in real and imaginary parts. -/
private theorem returns_normsq (F : returns_Fam l n Ωs) (ω : GridSpace (Site l) n Ωs) (t : ℕ)
    (U : Finset (Site l)) :
    ∑ b ∈ U, ‖returns_Xc F ω t b‖ ^ 2 =
      ∑ c ∈ U ×ˢ (Finset.univ : Finset Bool), returns_Xr F ω t c ^ 2 := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.sq_norm, returns_Xc, Complex.normSq_add_mul_I, Fintype.sum_bool]

end Incr

/-! ### Measurability along the legs -/

section Meas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The base matrix and the state of leg `i` at `k ≥ ret i`, and its active event, are
`ℱ_k`-measurable. -/
private theorem returns_st_meas (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω))
    (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) {i k : ℕ} (hik : F.ret i ≤ k) :
    Measurable[gridPast k]
        (fun ω => (⟨F.Hs i ω, hsym i ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H})) ∧
      Measurable[gridPast k] (fun ω => (returns_st F ω i k).2) ∧
      MeasurableSet[gridPast k]
        {ω | frozenActive F.g F.γ (F.G (F.Hs i ω)) F.x (F.ret i) (F.zs i) (k - F.ret i) ω} := by
  obtain ⟨h1, h2, -, h4⟩ := empiricalLineRun_state_meas (g := F.g) (γ := F.γ) (x := F.x)
    (hsym i) (hH i) (hz i) hGm (k - F.ret i)
  rw [Nat.add_sub_cancel' hik] at h1 h2 h4
  exact ⟨h1, h2, h4⟩

/-- The parts `F_c` of `ν` of leg `i` at `k ≥ ret i` are `ℱ_k`-measurable. -/
private theorem returns_F_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) {i k : ℕ} (hik : F.ret i ≤ k) (c : Site l × Bool) :
    Measurable[gridPast k] fun ω => returns_F F ω i k c := by
  obtain ⟨hθ, hζ, -⟩ := returns_st_meas F hsym hH hz hGm hik
  have h := (empiricalStep_F_meas (E := F.E) hγ (gridTime F.g k) c).comp (hθ.prodMk hζ)
  unfold returns_F
  exact h

/-- The parts of the continuous part at the offset `t` are `ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_Xr_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (t : ℕ) (c : Site l × Bool) :
    Measurable[gridPast (F.ret 0 + t)] fun ω => returns_Xr F ω t c := by
  obtain ⟨h1, -⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  have hm : ∀ i' k', F.ret i' ≤ k' → k' ≤ F.ret 0 + t →
      Measurable[gridPast (F.ret 0 + t)] fun ω => returns_F F ω i' k' c :=
    fun i' k' h h' => (returns_F_meas F hγ hsym hH hz hGm h c).mono (gridPast_mono h') le_rfl
  unfold returns_Xr returns_Xa
  refine ((hm _ _ h1 le_rfl).sub (hm 0 _ le_rfl (Nat.le_add_right _ _))).sub
    (Finset.measurable_sum _ fun i' hi' => ?_)
  have hi : i' + 1 ≤ returns_idx F.ret (F.ret 0 + t) := Finset.mem_range.1 hi'
  have hle : F.ret (i' + 1) ≤ F.ret 0 + t := (hret.monotone hi).trans h1
  exact (hm _ _ le_rfl hle).sub (hm _ _ (hret.monotone (Nat.le_succ i')) hle)

/-- The continuous part at the offset `t` is `ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_Xc_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (t : ℕ) (b : Site l) :
    Measurable[gridPast (F.ret 0 + t)] fun ω => returns_Xc F ω t b := by
  unfold returns_Xc
  exact (Complex.measurable_ofReal.comp (returns_Xr_meas F hγ hret hsym hH hz hGm t _)).add
    ((Complex.measurable_ofReal.comp (returns_Xr_meas F hγ hret hsym hH hz hGm t _)).mul_const _)

/-- The active test at `k` is an `ℱ_k`-event. -/
private theorem returns_test_meas (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω))
    (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (k : ℕ) :
    MeasurableSet[gridPast k] {ω | returns_test F ω k} := by
  have e : {ω | returns_test F ω k} = ⋂ i, {ω | F.ret i ≤ k → k ≤ F.ret (i + 1) →
      frozenActive F.g F.γ (F.G (F.Hs i ω)) F.x (F.ret i) (F.zs i) (k - F.ret i) ω} := by
    ext ω
    simp only [returns_test, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : F.ret i ≤ k ∧ k ≤ F.ret (i + 1)
  · simp only [h.1, h.2, true_implies]
    exact (returns_st_meas F hsym hH hz hGm h.1).2.2
  · have e2 : {ω | F.ret i ≤ k → k ≤ F.ret (i + 1) →
        frozenActive F.g F.γ (F.G (F.Hs i ω)) F.x (F.ret i) (F.zs i) (k - F.ret i) ω} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ h
    rw [e2]
    exact MeasurableSet.univ

/-- Being active at the offset `t` is an `ℱ_{ret 0 + t}`-event. -/
private theorem returns_act_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (t : ℕ) :
    MeasurableSet[gridPast (F.ret 0 + t)] {ω | returns_act F t ω} := by
  have e : {ω | returns_act F t ω} = {ω | returns_test F ω (F.ret 0 + t)} ∩
      ⋂ c, {ω | |returns_Xr F ω t c| ≤ 2 * (l : ℝ) ^ 2} := by
    ext ω
    simp only [returns_act, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  exact (returns_test_meas F hsym hH hz hGm _).inter (MeasurableSet.iInter fun c =>
    measurableSet_le (continuous_abs.measurable.comp (returns_Xr_meas F hγ hret hsym hH hz hGm t c))
      measurable_const)

/-- The base matrix and the state of the leg in force at the offset `t` are
`ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_Hζ_meas (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (t : ℕ) :
    Measurable[gridPast (F.ret 0 + t)]
        (fun ω => (⟨returns_H F ω t, hsym _ ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H})) ∧
      Measurable[gridPast (F.ret 0 + t)] (fun ω => returns_ζ F ω t) := by
  obtain ⟨h1, -⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  obtain ⟨hθ, hζ, -⟩ := returns_st_meas F hsym hH hz hGm h1
  exact ⟨hθ, hζ⟩

/-- The square sums `Z_t` are `ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_Z_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (o : Site l) (R t : ℕ) :
    Measurable[gridPast (F.ret 0 + t)] fun ω => returns_Z F o R t ω := by
  unfold returns_Z
  exact Finset.measurable_sum _ fun c _ =>
    (returns_Xr_meas F hγ hret hsym hH hz hGm t c).pow_const 2

/-- The coefficients `A_y` are `ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_Apd_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (o : Site l) (R t : ℕ) (y : Site l) :
    Measurable[gridPast (F.ret 0 + t)] fun ω => returns_Apd F o R t ω y := by
  obtain ⟨hθ, hζ⟩ := returns_Hζ_meas F hret hsym hH hz hGm t
  have h : ∀ c, Measurable[gridPast (F.ret 0 + t)] fun ω =>
      2 * returns_Xr F ω t c *
        empiricalStep_pd (empiricalStep_F (returns_H F ω t) F.E F.γ
          (gridTime F.g (F.ret 0 + t + 1)) c) (returns_ζ F ω t) y := fun c => by
    have h2 := (empiricalStep_pd_meas (fun (s : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) Z =>
      empiricalStep_F s.val F.E F.γ (gridTime F.g (F.ret 0 + t + 1)) c Z)
      (empiricalStep_F_meas (E := F.E) hγ (gridTime F.g (F.ret 0 + t + 1)) c) y).comp
      (hθ.prodMk hζ)
    exact ((returns_Xr_meas F hγ hret hsym hH hz hGm t c).const_mul 2).mul h2
  unfold returns_Apd
  exact Finset.measurable_sum _ fun c _ => h c

/-- The kept coefficients are `ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_a_meas (Cs ρ₀ : ℝ) (F : returns_Fam l n Ωs) (hγ : 0 < F.γ)
    (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (o : Site l) (R t : ℕ) (y : Site l) :
    Measurable[gridPast (F.ret 0 + t)] fun ω => returns_a Cs ρ₀ F o R t ω y := by
  classical
  have hA2 : Measurable[gridPast (F.ret 0 + t)] fun ω => F.g.stepVarN F.γ (F.ret 0 + t) *
      ∑ y', returns_Apd F o R t ω y' ^ 2 :=
    (Finset.measurable_sum _ fun y' _ =>
      (returns_Apd_meas F hγ hret hsym hH hz hGm o R t y').pow_const 2).const_mul _
  have hZ := returns_Z_meas F hγ hret hsym hH hz hGm o R t
  have hB : Measurable[gridPast (F.ret 0 + t)] fun ω =>
      Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
        (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t)) :=
    (((hZ.const_mul Cs).mul_const _).div_const _).mul_const _
  have hset : MeasurableSet[gridPast (F.ret 0 + t)] {ω |
      empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t ∧ returns_act F t ω ∧
      F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
        Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
          (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t))} :=
    (MeasurableSet.const _).inter
      ((returns_act_meas F hγ hret hsym hH hz hGm t).inter (measurableSet_le hA2 hB))
  unfold returns_a
  exact Measurable.ite hset (returns_Apd_meas F hγ hret hsym hH hz hGm o R t y) measurable_const

/-- The input `Y_t` of the centered step is `ℱ_{ret 0 + t}`-measurable. -/
private theorem returns_Y_meas (F : returns_Fam l n Ωs) (hγ : 0 < F.γ) (hret : StrictMono F.ret)
    (hsym : ∀ i ω, RealSym (F.Hs i ω)) (hH : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i))
    (hz : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i))
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ F.G p.1.val k}) (t : ℕ) :
    Measurable[gridPast (F.ret 0 + t)] (returns_Y F hsym t) := by
  classical
  obtain ⟨hθ, hζ⟩ := returns_Hζ_meas F hret hsym hH hz hGm t
  have hX : Measurable[gridPast (F.ret 0 + t)] (fun ω => returns_Xr F ω t) :=
    (@measurable_pi_iff _ _ _ (gridPast (F.ret 0 + t)) _ _).2 fun c =>
      returns_Xr_meas F hγ hret hsym hH hz hGm t c
  have hI : Measurable[gridPast (F.ret 0 + t)]
      (fun ω => if returns_act F t ω then (1 : ℝ) else 0) :=
    Measurable.ite (returns_act_meas F hγ hret hsym hH hz hGm t) measurable_const measurable_const
  unfold returns_Y
  exact (hθ.prodMk (hζ.prodMk hX)).prodMk hI

end Meas

/-! ### One step along the legs -/

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- At an active offset the state of the leg in force lies in its guard family. -/
private theorem returns_act_guard (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    {ω : GridSpace (Site l) n Ωs} {t : ℕ} (hact : returns_act F t ω) :
    frozenActive F.g F.γ (F.G (returns_H F ω t)) F.x
        (F.ret (returns_idx F.ret (F.ret 0 + t)))
        (F.zs (returns_idx F.ret (F.ret 0 + t)))
        (F.ret 0 + t - F.ret (returns_idx F.ret (F.ret 0 + t))) ω ∧
      returns_ζ F ω t ∈ F.G (returns_H F ω t) (F.ret 0 + t) := by
  obtain ⟨h1, h2⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  have h := hact.1 _ h1 h2.le
  refine ⟨h, ?_⟩
  have h3 := h.2
  rw [Nat.add_sub_cancel' h1] at h3
  exact h3

/-- At an active offset `t + 1`, the state of the leg in force at `ret 0 + t` lies in its guard
family at `ret 0 + t + 1` (the stop at the incoming trace when `ret 0 + t + 1` is a return). -/
private theorem returns_act_next (F : returns_Fam l n Ωs) (hret : StrictMono F.ret)
    {ω : GridSpace (Site l) n Ωs} {t : ℕ} (hact : returns_act F (t + 1) ω) :
    (returns_st F ω (returns_idx F.ret (F.ret 0 + t)) (F.ret 0 + t + 1)).2 ∈
      F.G (returns_H F ω t) (F.ret 0 + t + 1) := by
  obtain ⟨h1, h2⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  have h := (hact.1 (returns_idx F.ret (F.ret 0 + t)) (h1.trans (Nat.le_succ _)) h2).2
  rw [show F.ret (returns_idx F.ret (F.ret 0 + t)) + (F.ret 0 + (t + 1) -
    F.ret (returns_idx F.ret (F.ret 0 + t))) = F.ret 0 + t + 1 by omega] at h
  exact h

set_option maxHeartbeats 1000000 in
-- one proof term expands a step and closes all bounds of the step in a single context
/-- One step at an active offset of the window (§6.2.11, along the leg in force): the centered
integrand is bounded, and the error `Q − Δ · (drift rate)` of the step is within the budget of
the step, from the expansion of one step of (6.23) and the rates (5.32),
(5.36); the extra `9/N_g^{17}` is dropped when the next state of the leg is in its family. -/
private theorem returns_step (q J Ac KV C8 ρ₀ : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) :
    ∃ Cs C₁ : ℝ, 0 < Cs ∧ 0 < C₁ ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      (F : returns_Fam l n Ωs) (hsym : ∀ i ω, RealSym (F.Hs i ω)) (Ng AF : ℝ) (o : Site l)
      (R t : ℕ) (ω : GridSpace (Site l) n Ωs),
      0 < F.γ → F.γ ≤ 1 → 0 ≤ AF → 34 ≤ Ng → 2 * C₁ ^ 2 ≤ Ng → 4 * C₁ ≤ Ng →
      (l : ℝ) ^ 2 ≤ Ng → F.g.MeshCond Ng (4 * AF + 41) → 1 ≤ F.x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ F.x → F.x ^ 2 ≤ Ng →
      StrictMono F.ret →
      (∀ H k, F.G H k ⊆ respGuardSet' H F.E F.γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 F.g k) →
      (∀ i a, FamCap F.g F.γ F.x Ng AF F.G (F.Hs i)
        fun H s Z => (rootField' H F.E F.γ (Z, s) a).re) →
      (∀ i a, FamCap F.g F.γ F.x Ng AF F.G (F.Hs i)
        fun H s Z => (rootField' H F.E F.γ (Z, s) a).im) →
      empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t → returns_act F t ω →
      (∀ w, |empiricalLineRun_fW F.E F.γ F.g F.x (F.ret 0) o R t (returns_Y F hsym t ω) w| ≤
        2 * ((Fintype.card (Site l) : ℕ) : ℝ) * (2 * (2 * Ng) * Ng ^ AF + (Ng ^ AF) ^ 2) *
          (F.g.stepVarN F.γ (F.ret 0 + t) * F.x ^ 2)) ∧
      |returns_ee Cs ρ₀ F hsym o R t ω| ≤
        14 * (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t)) / Ng ^ 18 +
          11 * F.g.stepVarN F.γ (F.ret 0 + t) / Ng ^ 17 + 1 / (n * Ng ^ 17) + 9 / Ng ^ 17 ∧
      ((returns_st F ω (returns_idx F.ret (F.ret 0 + t)) (F.ret 0 + t + 1)).2 ∈
          F.G (returns_H F ω t) (F.ret 0 + t + 1) →
        |returns_ee Cs ρ₀ F hsym o R t ω| ≤
          14 * (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t)) / Ng ^ 18 +
            11 * F.g.stepVarN F.γ (F.ret 0 + t) / Ng ^ 17 + 1 / (n * Ng ^ 17)) := by
  obtain ⟨Cs, C₁, hCs, hC₁, hone⟩ := empiricalStep_one q J Ac KV C8 ρ₀ hq hJ hA hρ₀ (by linarith)
  refine ⟨Cs, C₁, hCs, hC₁, ?_⟩
  intro l _ n Ωs F hsym Ng AF o R t ω hγ hγ1 hAF hN34 hC1 hC2 hlN hmesh hx hxt hxN hret hG hRe
    hIm hwin hact
  classical
  have hkn : (F.ret 0 + t) < n := hwin.1
  obtain ⟨hik, -⟩ := returns_idx_spec hret (Nat.le_add_right (F.ret 0) t)
  set i := returns_idx F.ret (F.ret 0 + t) with hidef
  -- sizes
  have hN1 : 1 ≤ Ng := by linarith
  have hNpos : 0 < Ng := by linarith
  set d : ℝ := ((Fintype.card (Site l) : ℕ) : ℝ) with hd
  have hdl : d = (l : ℝ) ^ 2 := empiricalLineRun_card
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hd1 : 1 ≤ d := by rw [hdl]; exact one_le_pow₀ hl1
  have hdN : d ≤ Ng := by rw [hdl]; exact hlN
  set Pw : ℝ := Ng ^ AF with hPw
  have hP : 1 ≤ Pw := Real.one_le_rpow hN1 hAF
  set Δ := gridTime F.g ((F.ret 0 + t) + 1) - gridTime F.g (F.ret 0 + t) with hΔ
  set v := F.g.stepVarN F.γ (F.ret 0 + t) with hv
  have hΔpos : 0 < Δ := sub_pos.2 (empiricalStep_time_lt F.g (Nat.lt_succ_self _) hkn)
  have hmesh' : Δ * (Ng ^ 41 * Pw ^ 4) ≤ 1 := by
    have h1 := empiricalStep_step_le_mesh F.g (F.ret 0 + t)
    have h2 : F.g.mesh ≤ Ng ^ (-(4 * AF + 41)) := hmesh
    calc Δ * (Ng ^ 41 * Pw ^ 4) ≤ Ng ^ (-(4 * AF + 41)) * (Ng ^ 41 * Pw ^ 4) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 := empiricalLineRun_mesh hNpos
  have hvΔ : 0 ≤ v ∧ v ≤ Δ := by
    obtain ⟨h1, h2⟩ := empiricalStep_stepVar_le F.g hγ.le (F.ret 0 + t)
    exact ⟨h1, h2.trans (mul_le_of_le_one_left hΔpos.le hγ1)⟩
  obtain ⟨hΔ12, hs1, hs2, hs3⟩ := empiricalStep_small hN34 hP hd1 hdN hx hxN hvΔ.1 hvΔ.2 hmesh'
    hC₁ hC1 hC2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hcard1 : 1 ≤ Fintype.card (Site l) := Nat.one_le_cast.1 hd1
  have htail := empiricalLineRun_tail (show 1 ≤ n by omega) hcard1 hN1 hAF hxt
  obtain ⟨herr1, herr2⟩ := empiricalStep_err hN34 hP hd1 hdN hx hxN hvΔ.1 hvΔ.2 hmesh' hn1 htail
  -- the state of the leg in force and its caps
  obtain ⟨hfa, hζG⟩ := returns_act_guard F hret hact
  set ζ := returns_ζ F ω t with hζ
  set w := drawAt ω (F.ret 0 + t) with hw
  set S := sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool) with hS
  set X := returns_Xr F ω t with hX
  set F1 := empiricalStep_F (F.Hs i ω) F.E F.γ (gridTime F.g ((F.ret 0 + t) + 1)) with hF1
  set F0 := empiricalStep_F (F.Hs i ω) F.E F.γ (gridTime F.g (F.ret 0 + t)) with hF0
  have hcapall := empiricalLineRun_caps (hRe i) (hIm i) ω (F.ret 0 + t) hζG
  have hXb : ∀ c ∈ S, |X c| ≤ 2 * Ng := fun c _ =>
    (hact.2 c).trans (by linarith)
  have hζg := hG _ (F.ret 0 + t) hζG
  have H := hone l (F.Hs i ω) (hsym i ω) F.E F.γ n F.g (F.ret 0 + t) F.x Pw (2 * Ng) ((l : ℝ) ^ 2) ((l : ℝ) ^ 2)
    o R ζ w X hγ hγ1 hkn hΔ12 hx (by linarith) hs1 hs2 hs3 hζg hXb (fun c => (hcapall c).1)
    (fun c => (hcapall c).2.1) (fun c => (hcapall c).2.2) hwin.2
  obtain ⟨hWb, hLin, hQ⟩ := H
  dsimp only at hQ
  obtain ⟨hQ1, hQ2⟩ := hQ
  -- the coefficients and the centered step
  have hdiff : ∀ c, DifferentiableAt ℝ (F1 c) ζ := fun c =>
    (((hcapall c).1 ζ (Metric.mem_closedBall_self (by positivity))).1).differentiableAt
      (by norm_num)
  have hApdA : ∀ y, returns_Apd F o R t ω y = empiricalStep_A S F1 ζ X y := fun y => by
    unfold returns_Apd empiricalStep_A
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← empiricalStep_pd_eq (hdiff c)]
    rfl
  have hY : returns_Y F hsym t ω = ((⟨F.Hs i ω, hsym i ω⟩, ζ, X), 1) := by
    simp only [returns_Y, hact, ite_true]
    rfl
  have hfW : ∀ w', empiricalLineRun_fW F.E F.γ F.g F.x (F.ret 0) o R t (returns_Y F hsym t ω) w' =
      empiricalStep_W S F1 ζ X (empiricalStep_A S F1 ζ X) v F.x w' := fun w' => by
    rw [hY]
    have e : (fun y => empiricalStep_A S F1 ζ X y) = empiricalStep_A S F1 ζ X := rfl
    rw [← e]
    simp only [empiricalLineRun_fW, one_mul]
    have e2 : (fun y => ∑ c ∈ S, 2 * X c *
        empiricalStep_pd (empiricalStep_F (F.Hs i ω) F.E F.γ (gridTime F.g (F.ret 0 + t + 1)) c) ζ y) =
        fun y => empiricalStep_A S F1 ζ X y := by
      funext y
      unfold empiricalStep_A
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [empiricalStep_pd_eq (hdiff c)]
    rw [e2]
  refine ⟨fun w' => by rw [hfW]; exact hWb w', ?_⟩
  -- the rest of the step
  set ζ' := empiricalStep_st v F.x ζ w with hζ'
  have hnext : (returns_st F ω i ((F.ret 0 + t) + 1)).2 = ζ' := by
    have h := empiricalLineRun_next hfa
    rw [Nat.add_sub_cancel' hik] at h
    unfold returns_st
    rw [show (F.ret 0 + t) + 1 - F.ret i = (F.ret 0 + t) - F.ret i + 1 by omega]
    exact h
  set Zc := ∑ c ∈ S, X c ^ 2 with hZc
  set Wf := fun w' => empiricalStep_W S F1 ζ X (empiricalStep_A S F1 ζ X) v F.x w' with hWf
  set LA := boxInd F.x w * Real.sqrt v * ∑ y, empiricalStep_A S F1 ζ X y * w y with hLA
  set La := boxInd F.x w * Real.sqrt v *
    ∑ y, returns_a Cs ρ₀ F o R t ω y * w y with hLa
  set Qr := (∑ c ∈ S, (X c + (F1 c ζ' - F0 c ζ)) ^ 2) - Zc - LA -
    (Wf w - ∫ w', Wf w' ∂stdGauss (Site l)) with hQr
  set rr := Cs * ((R : ℝ) ^ 2 + Real.sqrt Zc * R) / (1 / F.γ) with hrr
  set errG := 4 * d * (2 * Ng) * (Pw * taylorErr d v F.x + (d + 2) * Pw * Δ ^ 2) +
    4 * d * (d + 2) ^ 2 * Pw ^ 2 * Δ ^ 2 + 4 * d * Pw ^ 2 * Real.sqrt v * F.x * (d + 2) * Δ +
    8 * d ^ 2 * Pw ^ 2 * v ^ 2 * F.x ^ 2 + 4 * d * Pw ^ 2 * (v * F.x ^ 2) ^ 2 with herrG
  set e := 14 * Δ / Ng ^ 18 + 11 * v / Ng ^ 17 + 1 / (n * Ng ^ 17) with he
  have hQ1' : |Qr| ≤ Δ * rr + errG + 4 * d ^ 2 * Pw ^ 2 * v := hQ1
  have hLin' : |LA| ≤ 4 * d ^ 2 * (2 * Ng) * Pw * Real.sqrt v * F.x := hLin
  have hZ1 : returns_Z F o R (t + 1) ω = ∑ c ∈ S, (X c + (F1 c ζ' - F0 c ζ)) ^ 2 := by
    unfold returns_Z
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [returns_Xr_succ F hret, returns_Xa_step]
    have e1 : returns_F F ω i ((F.ret 0 + t) + 1) c = F1 c ζ' := by
      unfold returns_F
      rw [hnext]
    rw [e1]
    rfl
  have hdd : returns_dd ρ₀ F hsym o R t ω = Wf w - ∫ w', Wf w' ∂stdGauss (Site l) := by
    simp only [returns_dd, hwin, ite_true, hfW]
    rfl
  have hQeq : returns_Q Cs ρ₀ F hsym o R t ω = Qr + LA - La := by
    have hZ0 : returns_Z F o R t ω = Zc := rfl
    unfold returns_Q
    rw [hZ1, hdd, hZ0]
    ring
  have hee : returns_ee Cs ρ₀ F hsym o R t ω =
      returns_Q Cs ρ₀ F hsym o R t ω - Δ * max (-rr)
        (min rr (returns_Q Cs ρ₀ F hsym o R t ω / Δ)) := by
    simp only [returns_ee, returns_dr, hwin, ite_true]
    rfl
  have hrr : 0 ≤ rr := by positivity
  have he0 : 0 ≤ e := by
    have h1 : 0 ≤ 14 * Δ / Ng ^ 18 := div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ 11 * v / Ng ^ 17 := div_nonneg (by linarith [hvΔ.1]) (by positivity)
    have h3 : 0 ≤ 1 / ((n : ℝ) * Ng ^ 17) := by positivity
    linarith
  have hok_a : (F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
      Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
        (gridTime F.g ((F.ret 0 + t) + 1) - gridTime F.g (F.ret 0 + t))) → La = LA := fun hok => by
    have ha : ∀ y, returns_a Cs ρ₀ F o R t ω y = empiricalStep_A S F1 ζ X y := fun y => by
      unfold returns_a
      rw [ite_eq_left ⟨hwin, hact, hok⟩]
      exact hApdA y
    simp only [hLa, hLA, ha]
  have hnok_a : ¬ (F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
      Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
        (gridTime F.g ((F.ret 0 + t) + 1) - gridTime F.g (F.ret 0 + t))) → La = 0 := fun hok => by
    have ha : ∀ y, returns_a Cs ρ₀ F o R t ω y = 0 := fun y => by
      unfold returns_a
      exact ite_eq_right fun h => hok h.2.2
    simp only [hLa, ha, zero_mul, Finset.sum_const_zero, mul_zero]
  have h9a : 0 ≤ 4 * d ^ 2 * (2 * Ng) * Pw * Real.sqrt v * F.x := by positivity
  have h9b : 0 ≤ 4 * d ^ 2 * Pw ^ 2 * v := by have := hvΔ.1; positivity
  refine ⟨?_, fun hng => ?_⟩
  · rw [hee]
    refine empiricalStep_clip hΔpos hrr (by positivity) ?_
    rw [hQeq]
    by_cases hok : F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
        Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
          (gridTime F.g ((F.ret 0 + t) + 1) - gridTime F.g (F.ret 0 + t))
    · rw [hok_a hok, add_sub_cancel_right]
      linarith
    · rw [hnok_a hok, sub_zero]
      calc |Qr + LA| ≤ |Qr| + |LA| := abs_add_le _ _
        _ ≤ _ := by linarith
  · have hg' : ζ' ∈ respGuardSet' (F.Hs i ω) F.E F.γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 F.g ((F.ret 0 + t) + 1) := by
      rw [← hnext]
      exact hG _ _ hng
    obtain ⟨hok, hQ3⟩ := hQ2 hg'
    have hok' : F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
        Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
          (gridTime F.g ((F.ret 0 + t) + 1) - gridTime F.g (F.ret 0 + t)) := by
      simp only [hApdA]
      exact hok
    have hQ3' : |Qr| ≤ Δ * rr + errG := hQ3
    rw [hee]
    refine empiricalStep_clip hΔpos hrr he0 ?_
    rw [hQeq, hok_a hok', add_sub_cancel_right]
    linarith

/-- The kept coefficients obey the variance bound of the generic line:
`v Σ_y a_y² ≤ C_s Z_t ℓ_t²/𝔪 · Δ`. -/
private theorem returns_a_ok {Cs ρ₀ : ℝ} (F : returns_Fam l n Ωs) (hCs : 0 ≤ Cs) (hγ : 0 < F.γ)
    (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) :
    F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y, returns_a Cs ρ₀ F o R t ω y ^ 2 ≤
      Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
        (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t)) := by
  classical
  by_cases hC : empiricalLineRun_win F.γ ρ₀ F.g (F.ret 0) R t ∧ returns_act F t ω ∧
      F.g.stepVarN F.γ (F.ret 0 + t) * ∑ y', returns_Apd F o R t ω y' ^ 2 ≤
        Cs * returns_Z F o R t ω * ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 / (1 / F.γ) *
          (gridTime F.g (F.ret 0 + t + 1) - gridTime F.g (F.ret 0 + t))
  · have ha : ∀ y, returns_a Cs ρ₀ F o R t ω y = returns_Apd F o R t ω y := fun y => by
      unfold returns_a
      exact ite_eq_left hC
    simp only [ha]
    exact hC.2.2
  · have ha : ∀ y, returns_a Cs ρ₀ F o R t ω y = 0 := fun y => by
      unfold returns_a
      exact ite_eq_right hC
    simp only [ha, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    have hZ : 0 ≤ returns_Z F o R t ω := Finset.sum_nonneg fun c _ => sq_nonneg _
    have hΔ := sub_nonneg.2 (empiricalStep_time_mono F.g (Nat.le_succ (F.ret 0 + t)))
    have : 0 ≤ ellAt (1 / F.γ) (gridTime F.g (F.ret 0 + t)) ^ 2 := sq_nonneg _
    have : 0 ≤ 1 / F.γ := by positivity
    positivity

end Step

/-! ### Line 1 of (6.23) along the legs -/

/-- The square of side `L` with any corner is the whole torus. -/
private theorem returns_sqrW_full {l : ℕ} [NeZero l] (x₀ y₀ : ZMod l) :
    sqrW x₀ y₀ l = Finset.univ := by
  ext a
  simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

/-- Before the first bad index there is no bad index, and when the first bad index is below the
cap it is bad. -/
private theorem returns_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) :
    (∀ j < firstBad bad jmax ω, ¬ bad j ω) ∧
      (firstBad bad jmax ω < jmax → bad (firstBad bad jmax ω) ω) := by
  refine ⟨fun j hj hb => ?_, fun hlt => ?_⟩
  · have h := (firstBad_le_iff bad jmax ω j).2
      (Or.inr ⟨j, le_rfl, (hj.trans_le (firstBad_le bad jmax ω)).le, hb⟩)
    omega
  · rcases (firstBad_le_iff bad jmax ω _).1 le_rfl with h | ⟨i, hi, -, hb⟩
    · omega
    · have h := (firstBad_le_iff bad jmax ω i).2 (Or.inr ⟨i, le_rfl, by omega, hb⟩)
      rwa [show firstBad bad jmax ω = i by omega]

set_option maxHeartbeats 1000000 in
-- one proof term assembles all hypotheses of the generic line in a single context
/-- Line 1 of (6.23) along the legs (§10.3.2 [sc-B22-2]): one comparison from the first return
`ret 0` for the continuous part (B3-3-78), stopped at the first node where the active test fails
or a part of the continuous part exceeds `2L²`; outside conditional probability `V^{−D₀}`, at every
node `j ≥ ret 0` before which the active test holds and every square of side `R ≥ ρ₀ℓ_j`,
`‖1_U X_j‖₂ ≤ C_D√(pγ) R`. -/
private theorem returns_line (q J Ac KV C8 ρ₀ D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) (hD0 : 0 < D0) :
    ∃ CD cvol : ℝ, 0 < CD ∧ 0 < cvol ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (F : returns_Fam l n Ωs)
      (_ : ∀ i ω, RealSym (F.Hs i ω)) (Ng : ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      0 < F.γ → F.γ ≤ 1 → 1 / F.γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      F.g.MeshCond Ng (4 * AF + 41) → 1 ≤ F.x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ F.x → F.x ^ 2 ≤ Ng →
      StrictMono F.ret →
      (∀ i, Measurable[gridPast (F.ret i)] (F.Hs i)) →
      (∀ i, Measurable[gridPast (F.ret i)] (F.zs i)) →
      (∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        p.2 ∈ F.G p.1.val k}) →
      (∀ H k, F.G H k ⊆ respGuardSet' H F.E F.γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 F.g k) →
      1 + Real.log ((l : ℝ) ^ 2) ≤ cvol * (1 / F.γ) →
      gridTime F.g n ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      MeasurableSet[gridPast (F.ret 0)] A →
      (∀ i a, FamCap F.g F.γ F.x Ng AF F.G (F.Hs i)
        fun H s Z => (rootField' H F.E F.γ (Z, s) a).re) →
      (∀ i a, FamCap F.g F.γ F.x Ng AF F.G (F.Hs i)
        fun H s Z => (rootField' H F.E F.γ (Z, s) a).im) →
      CondFail l (gridMeasure P) A {ω | ∃ j, F.ret 0 ≤ j ∧
        (∀ k, F.ret 0 ≤ k → k < j → returns_test F ω k) ∧
        ∃ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₀ * ellAt (1 / F.γ) (gridTime F.g j) ≤ Rr ∧
          CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * F.γ) * Rr <
            Real.sqrt (∑ b ∈ sqrW x₀ y₀ Rr, ‖returns_Xc F ω (j - F.ret 0) b‖ ^ 2)} D0 := by
  obtain ⟨Cs, C₁, hCs, hC₁, hstep⟩ := returns_step q J Ac KV C8 ρ₀ hq hJ hA hρ₀ hρ₁
  obtain ⟨CD, cvol, N0g, hCD, hcvol, hgen⟩ :=
    spatial_empiricalLine Cs ρ₀ D0 hCs hρ₀ (by linarith) hD0
  refine ⟨CD, min cvol (4 / CD ^ 2), hCD, lt_min hcvol (by positivity),
    fun AF hAF => ⟨max N0g (max 35 (max (2 * C₁ ^ 2) (4 * C₁))), ?_⟩⟩
  intro l _ n Ωs _ P _ F hsym Ng A hγ hγ1 hγl hN0 hlN hmesh hx hxt hxN hret hH hz hGm hGsub hcv
    hspan hA hcapRe hcapIm
  classical
  set E := F.E with hEdef
  set γ := F.γ with hγdef
  set g := F.g with hgdef
  set x := F.x with hxdef
  set k₀ := F.ret 0 with hk₀
  -- sizes
  have hN35 : 35 ≤ Ng := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hN34 : 34 ≤ Ng := by linarith
  have hN1 : 1 ≤ Ng := by linarith
  have hNpos : 0 < Ng := by linarith
  have hC1 : 2 * C₁ ^ 2 ≤ Ng :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hC2 : 4 * C₁ ≤ Ng :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hN0g : N0g ≤ Ng := (le_max_left _ _).trans hN0
  set d : ℝ := ((Fintype.card (Site l) : ℕ) : ℝ) with hd
  have hdl : d = (l : ℝ) ^ 2 := empiricalLineRun_card
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hd1 : 1 ≤ d := by rw [hdl]; exact one_le_pow₀ hl1
  have hdN : d ≤ Ng := by rw [hdl]; exact hlN
  set Pw : ℝ := Ng ^ AF with hPw
  have hP : 1 ≤ Pw := Real.one_le_rpow hN1 hAF
  have hmesh' : ∀ k, (gridTime g (k + 1) - gridTime g k) * (Ng ^ 41 * Pw ^ 4) ≤ 1 := fun k => by
    have h1 := empiricalStep_step_le_mesh g k
    have h2 : g.mesh ≤ Ng ^ (-(4 * AF + 41)) := hmesh
    calc (gridTime g (k + 1) - gridTime g k) * (Ng ^ 41 * Pw ^ 4)
        ≤ Ng ^ (-(4 * AF + 41)) * (Ng ^ 41 * Pw ^ 4) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 := empiricalLineRun_mesh hNpos
  have hvΔ : ∀ k, 0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := fun k => by
    obtain ⟨h1, h2⟩ := empiricalStep_stepVar_le g hγ.le k
    refine ⟨h1, h2.trans (mul_le_of_le_one_left ?_ hγ1)⟩
    exact sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ k))
  have hΔ12 : ∀ k, gridTime g (k + 1) - gridTime g k ≤ 1 / 2 := fun k =>
    (empiricalStep_small hN34 hP hd1 hdN hx hxN (hvΔ k).1 (hvΔ k).2 (hmesh' k) hC₁ hC1 hC2).1
  have hstep' := fun (o : Site l) (R t : ℕ) (ω : GridSpace (Site l) n Ωs) =>
    hstep l n Ωs F hsym Ng AF o R t ω hγ hγ1 hAF hN34 hC1 hC2 hlN hmesh hx hxt hxN hret hGsub
      hcapRe hcapIm
  -- the bad event when the run starts at or after the last node
  by_cases hk₀n : n ≤ k₀
  · have hempty : {ω | ∃ j, k₀ ≤ j ∧ (∀ k, k₀ ≤ k → k < j → returns_test F ω k) ∧
        ∃ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₀ * ellAt (1 / γ) (gridTime g j) ≤ Rr ∧
          CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) * Rr <
            Real.sqrt (∑ b ∈ sqrW x₀ y₀ Rr, ‖returns_Xc F ω (j - k₀) b‖ ^ 2)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro j _ _ x₀ y₀ Rr _
      have h0 : ∀ b, returns_Xc F ω (j - k₀) b = 0 := fun b => by
        have h1 := fun c => returns_Xr_const F hret ω (t₁ := 0) (by omega) (j - k₀) c
        simp only [zero_add] at h1
        simp only [returns_Xc, h1, returns_Xr_zero F hret, Complex.ofReal_zero, zero_mul,
          add_zero]
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      positivity
    unfold CondFail
    rw [hempty, Set.inter_empty, measure_empty]
    exact bot_le
  push Not at hk₀n
  -- the stop: the first offset where the run is not active, capped at `n − ret 0`
  set T := n - k₀ with hT
  set τ : GridSpace (Site l) n Ωs → ℕ := firstBad (fun t ω => ¬ returns_act F t ω) T with hτ
  have hτT : ∀ ω, τ ω ≤ T := fun ω => firstBad_le _ _ _
  have hτn : ∀ ω, k₀ + τ ω ≤ n := fun ω => by have := hτT ω; omega
  have hτm : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j} :=
    firstBad_measurable _ gridPast_mono _ T k₀ fun j =>
      (returns_act_meas F hγ hret hsym hH hz hGm j).compl
  have hrun : ∀ ω t, t < τ ω → returns_act F t ω := fun ω t ht => by
    by_contra h
    exact (returns_firstBad _ T ω).1 t ht h
  -- the continuous part
  set X : GridSpace (Site l) n Ωs → ℕ → Site l → ℂ := fun ω t b => returns_Xc F ω t b with hXdef
  have hZX : ∀ ω t (o : Site l) (R : ℕ), ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2 =
      returns_Z F o R t ω := fun ω t o R => returns_normsq F ω t _
  -- the bound of the centered integrand
  set B : ℕ → ℝ := fun j =>
    2 * d * (2 * (2 * Ng) * Pw + Pw ^ 2) * (g.stepVarN γ (k₀ + j) * x ^ 2) with hB
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    have := (hvΔ (k₀ + j)).1
    have : 0 ≤ d := by linarith
    simp only [hB]
    positivity
  have hfWb : ∀ (o : Site l) (R j : ℕ) ω w, empiricalLineRun_win γ ρ₀ g k₀ R j →
      |empiricalLineRun_fW E γ g x k₀ o R j (returns_Y F hsym j ω) w| ≤ B j := by
    intro o R j ω w hw
    by_cases hact : returns_act F j ω
    · exact (hstep' o R j ω hw hact).1 w
    · have h0 : (returns_Y F hsym j ω).2 = 0 := by
        simp [returns_Y, hact]
      simp only [empiricalLineRun_fW, h0, zero_mul, abs_zero]
      exact hB0 j
  have hcent := fun (o : Site l) (R j : ℕ) (hw : empiricalLineRun_win γ ρ₀ g k₀ R j) =>
    empiricalStep_center P hw.1 (returns_Y F hsym j)
      (returns_Y_meas F hγ hret hsym hH hz hGm j) (empiricalLineRun_fW E γ g x k₀ o R j)
      (empiricalLineRun_fW_meas hγ o R j) (fun ω w => hfWb o R j ω w hw)
  have hddw : ∀ (o : Site l) (R j : ℕ), empiricalLineRun_win γ ρ₀ g k₀ R j →
      returns_dd ρ₀ F hsym o R j = fun ω =>
        empiricalLineRun_fW E γ g x k₀ o R j (returns_Y F hsym j ω) (drawAt ω (k₀ + j)) -
          ∫ w, empiricalLineRun_fW E γ g x k₀ o R j (returns_Y F hsym j ω) w
            ∂stdGauss (Site l) := by
    intro o R j hw
    funext ω
    simp only [returns_dd, ← hEdef, ← hγdef, ← hgdef, ← hxdef, ← hk₀, hw, ite_true]
  have hddn : ∀ (o : Site l) (R j : ℕ), ¬ empiricalLineRun_win γ ρ₀ g k₀ R j →
      returns_dd ρ₀ F hsym o R j = fun _ => 0 := by
    intro o R j hw
    funext ω
    simp only [returns_dd, ← hγdef, ← hgdef, ← hk₀, hw, ite_false]
  -- the error budget of the run
  set e : ℕ → ℝ := fun j => 14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 +
    11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 + 1 / (n * Ng ^ 17) with he
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    have h0 := (hvΔ (k₀ + j)).1
    have h1 : 0 ≤ 14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 :=
      div_nonneg (by linarith [(hvΔ (k₀ + j)).2]) (by positivity)
    have h2 : 0 ≤ 11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 := div_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ 1 / ((n : ℝ) * Ng ^ 17) := by positivity
    simp only [he]
    linarith
  have heew : ∀ (o : Site l) (R j : ℕ) ω, ¬ empiricalLineRun_win γ ρ₀ g k₀ R j →
      returns_ee Cs ρ₀ F hsym o R j ω = 0 := fun o R j ω hw => by
    simp only [returns_ee, ← hγdef, ← hgdef, ← hk₀, hw, ite_false]
  have hee : ∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∑ j ∈ Finset.range (τ ω),
      |returns_ee Cs ρ₀ F hsym o R j ω| ≤ Ng ^ (-16 : ℝ) := by
    intro ω _ o R
    have hτn' := hτn ω
    refine empiricalLineRun_budget (n := n) (t := τ ω) hN35 (by omega)
      (fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
      (fun j => g.stepVarN γ (k₀ + j)) _ ?_ ?_ ?_ ?_
    · have h1 := Finset.sum_range_sub (fun j => gridTime g (k₀ + j)) (τ ω)
      simp only [← add_assoc] at h1
      rw [h1]
      have h2 := empiricalStep_time_mono g (show k₀ + τ ω ≤ n by omega)
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)
      have h4 := empiricalStep_time_nonneg g k₀
      simp only [add_zero]
      linarith
    · have h1 := empiricalStep_sum_stepVar g hγ.le (Nat.le_add_right k₀ (τ ω))
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
      linarith
    · intro j hj
      by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
      · have hact := hrun ω j (by omega)
        have hnext := returns_act_next F hret (hrun ω (j + 1) hj)
        exact (hstep' o R j ω hw hact).2.2 hnext
      · rw [heew o R j ω hw, abs_zero]
        exact he0 j
    · intro j hj
      by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
      · exact (hstep' o R j ω hw (hrun ω j hj)).2.1
      · rw [heew o R j ω hw, abs_zero]
        have h1 : 0 ≤ e j := he0 j
        simp only [he] at h1
        have : (0 : ℝ) ≤ 9 / Ng ^ 17 := by positivity
        linarith
  -- the hypotheses of the generic line
  have hellL : ∀ ω t, returns_test F ω (k₀ + t) →
      ellAt (1 / γ) (gridTime g (k₀ + t)) ≤ l ∧
        ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + t + 1)) ≤ l := by
    intro ω t ht
    obtain ⟨h1, h2⟩ := returns_idx_spec hret (Nat.le_add_right k₀ t)
    have hG := (ht _ h1 h2.le).2
    rw [Nat.add_sub_cancel' h1] at hG
    exact empiricalLineRun_win_le (hGsub _ _ hG) hγ (hΔ12 _) hρ₁
  have hwin : ∀ ω ∈ A, ∀ j < τ ω, ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + j + 1)) ≤ l :=
    fun ω _ j hj => (hellL ω j (hrun ω j hj).1).2
  have hX0 : ∀ ω, X ω 0 = 0 := fun ω => by
    funext b
    simp [hXdef, returns_Xc, returns_Xr_zero F hret]
  have hXm : ∀ j b, Measurable[gridPast (k₀ + j)] fun ω => X ω j b :=
    fun j b => returns_Xc_meas F hγ hret hsym hH hz hGm j b
  have ham := fun (o : Site l) (R j : ℕ) (y : Site l) =>
    returns_a_meas Cs ρ₀ F hγ hret hsym hH hz hGm o R j y
  have hddm : ∀ (o : Site l) (R j : ℕ), Measurable[gridPast (k₀ + j + 1)]
      (returns_dd ρ₀ F hsym o R j) := by
    intro o R j
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]; exact (hcent o R j hw).2.2.1
    · rw [hddn o R j hw]; exact measurable_const
  have hdd0 : ∀ (o : Site l) (R j : ℕ),
      (gridMeasure P)[returns_dd ρ₀ F hsym o R j | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0 := by
    intro o R j
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]; exact (hcent o R j hw).2.2.2
    · rw [hddn o R j hw]
      rw [show (fun _ => (0 : ℝ)) = (0 : GridSpace (Site l) n Ωs → ℝ) from rfl, condExp_zero]
  have hddc : ∀ (o : Site l) (R j : ℕ) ω,
      |returns_dd ρ₀ F hsym o R j ω| ≤ 2 * B j := by
    intro o R j ω
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]
      have h1 := hfWb o R j ω (drawAt ω (k₀ + j)) hw
      have h2 := (hcent o R j hw).2.1 ω
      calc _ ≤ _ := abs_sub _ _
        _ ≤ B j + B j := add_le_add h1 h2
        _ = 2 * B j := by ring
    · rw [hddn o R j hw, abs_zero]
      linarith [hB0 j]
  have hsumv : ∑ j ∈ Finset.range n, g.stepVarN γ (k₀ + j) ≤ 1 := by
    have h1 := empiricalStep_sum_stepVar g hγ.le (Nat.le_add_right k₀ n)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
    linarith
  have hddsum : ∑ j ∈ Finset.range n, (2 * B j) ^ 2 ≤ Ng ^ (-16 : ℝ) :=
    empiricalStep_ddc hN34 hP hd1 hdN hx hxN (fun j => g.stepVarN γ (k₀ + j)) n
      (fun j => (hvΔ _).1)
      (fun j => (mul_le_mul_of_nonneg_right (hvΔ _).2 (by positivity)).trans (hmesh' _)) hsumv
  have hstepg : ∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∀ j < τ ω,
      ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + j + 1)) ≤ R →
      (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
              returns_dr Cs ρ₀ F hsym o R j ω +
            boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
              (∑ y, returns_a Cs ρ₀ F o R j ω y * drawAt ω (k₀ + j) y) +
            returns_dd ρ₀ F hsym o R j ω + returns_ee Cs ρ₀ F hsym o R j ω ∧
        |returns_dr Cs ρ₀ F hsym o R j ω| ≤
          Cs * ((R : ℝ) ^ 2 + Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R) / (1 / γ) ∧
        g.stepVarN γ (k₀ + j) * ∑ y, returns_a Cs ρ₀ F o R j ω y ^ 2 ≤
          Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) *
            ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) := by
    intro ω _ o R j hj hR
    have hw : empiricalLineRun_win γ ρ₀ g k₀ R j := ⟨by have := hτn ω; omega, hR⟩
    simp only [hZX]
    refine ⟨?_, ?_, returns_a_ok F hCs.le hγ o R j ω⟩
    · simp only [returns_ee, ← hγdef, ← hgdef, ← hk₀, hw, ite_true, returns_Q, ← hxdef]
      ring
    · simp only [returns_dr, ← hγdef, ← hgdef, ← hk₀, hw, ite_true]
      have hr : 0 ≤ Cs * ((R : ℝ) ^ 2 + Real.sqrt (returns_Z F o R j ω) * R) / (1 / γ) := by
        positivity
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have key := hgen l n Ωs P g γ (1 / γ) x Ng k₀ X τ
    (returns_dr Cs ρ₀ F hsym) (returns_dd ρ₀ F hsym) (returns_ee Cs ρ₀ F hsym)
    (returns_a Cs ρ₀ F) (fun j => 2 * B j) A hγ hγ1 rfl
    (hγl.trans hlN) hN0g hlN hx (hcv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)))
    (by have := empiricalStep_time_nonneg g k₀; linarith) hwin hτm hτn hA hX0 hXm ham hddm hdd0
    hddc hddsum hstepg hee
  -- the event of the statement lies in the event of the generic line
  unfold CondFail at key ⊢
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ ?_)) key
  rintro ω ⟨j, hj0, htest, x₀, y₀, Rr, hR, hlt⟩
  set t₀ := j - k₀ with ht₀
  have hpm : (1 + Real.log ((l : ℝ) ^ 2)) / (1 / γ) = (1 + Real.log ((l : ℝ) ^ 2)) * γ := by
    field_simp
  by_cases hle : t₀ ≤ τ ω
  · refine ⟨t₀, hle, (x₀, y₀), Rr, ?_, ?_⟩
    · rw [ht₀, Nat.add_sub_cancel' hj0]
      exact hR
    · rw [hpm]
      exact hlt
  push Not at hle
  by_cases hτlt : τ ω < T
  · -- the self-stop: a part of the continuous part exceeds `2L²`, so the whole torus is bad
    have hbad := (returns_firstBad _ T ω).2 hτlt
    have htk : returns_test F ω (k₀ + τ ω) := htest _ (Nat.le_add_right _ _) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, 2 * (l : ℝ) ^ 2 < |returns_Xr F ω (τ ω) c| := by
      by_contra h
      push Not at h
      exact hbad ⟨htk, h⟩
    refine ⟨τ ω, le_rfl, (x₀, y₀), l, (hellL ω _ htk).1.trans' ?_, ?_⟩
    · have hel : 0 ≤ ellAt (1 / γ) (gridTime g (k₀ + τ ω)) := by
        unfold ellAt
        positivity
      nlinarith
    · rw [hpm, returns_sqrW_full]
      have hp0 : 0 ≤ (1 + Real.log ((l : ℝ) ^ 2)) * γ := by
        have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
        positivity
      have hpc : (1 + Real.log ((l : ℝ) ^ 2)) * γ ≤ 4 / CD ^ 2 := by
        have h1 := hcv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        have h2 : 4 / CD ^ 2 * (1 / γ) * γ = 4 / CD ^ 2 := by field_simp
        calc (1 + Real.log ((l : ℝ) ^ 2)) * γ ≤ 4 / CD ^ 2 * (1 / γ) * γ :=
              mul_le_mul_of_nonneg_right h1 hγ.le
          _ = 4 / CD ^ 2 := h2
      have hlhs : CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) * l ≤ 2 * (l : ℝ) ^ 2 := by
        have hs : Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) ≤ 2 / CD := by
          rw [Real.sqrt_le_left (by positivity)]
          calc (1 + Real.log ((l : ℝ) ^ 2)) * γ ≤ 4 / CD ^ 2 := hpc
            _ = (2 / CD) ^ 2 := by ring
        calc CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) * l ≤ CD * (2 / CD) * l :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hCD.le) (by positivity)
          _ = 2 * l := by field_simp
          _ ≤ 2 * (l : ℝ) ^ 2 := by nlinarith
      have hrhs : 2 * (l : ℝ) ^ 2 < Real.sqrt (∑ b ∈ Finset.univ, ‖X ω (τ ω) b‖ ^ 2) := by
        refine hc.trans_le (Real.abs_le_sqrt ?_)
        have h1 : ‖X ω (τ ω) c.1‖ ^ 2 ≤ ∑ b ∈ Finset.univ, ‖X ω (τ ω) b‖ ^ 2 :=
          Finset.single_le_sum (f := fun b => ‖X ω (τ ω) b‖ ^ 2)
            (fun b _ => sq_nonneg _) (Finset.mem_univ _)
        have h2 : returns_Xr F ω (τ ω) c ^ 2 ≤ ‖X ω (τ ω) c.1‖ ^ 2 := by
          simp only [hXdef, returns_Xc, Complex.sq_norm, Complex.normSq_add_mul_I]
          rcases c with ⟨b, s⟩
          cases s
          · nlinarith [sq_nonneg (returns_Xr F ω (τ ω) (b, true))]
          · nlinarith [sq_nonneg (returns_Xr F ω (τ ω) (b, false))]
        linarith
      linarith
  · -- the cap: from the last node on the continuous part and the node times stay put
    have hτe : τ ω = T := le_antisymm (hτT ω) (by omega)
    have hjn : n ≤ j := by omega
    refine ⟨τ ω, le_rfl, (x₀, y₀), Rr, ?_, ?_⟩
    · have e : gridTime g (k₀ + τ ω) = gridTime g j := by
        unfold gridTime
        congr 2
        omega
      rw [e]
      exact hR
    · have e : ∀ b, X ω (τ ω) b = returns_Xc F ω t₀ b := fun b => by
        have h := fun c => returns_Xr_const F hret ω (t₁ := τ ω) (by omega) (t₀ - τ ω) c
        rw [Nat.add_sub_cancel' hle.le] at h
        simp only [hXdef, returns_Xc, h]
      simp only [e]
      rw [hpm]
      exact hlt

/-! ### The legs of a multi-leg run as one frozen process -/

/-- The legs of a multi-leg run as one frozen process: the energy, clock, grid and truncation
level of leg `0`, the order-40 guard family at the guard parameters `gp`, the return nodes, and
the base matrix and start of each leg. -/
def returns_ofLeg {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} (R : LegRun l n Ωs)
    (gp : GuardPar) : returns_Fam l n Ωs where
  E := (R.leg 0).E
  γ := (R.leg 0).γ
  g := (R.leg 0).g
  G := runFam (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g
  x := (R.leg 0).x
  ret := R.ret
  Hs i := (R.leg i).H0
  zs i := (R.leg i).z₀

section Bridge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The real and imaginary parts of `ν` at a state. -/
private theorem returns_nu (H : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ)
    (a : Site l) :
    (stateData' H E γ (Z, s)).ν a = (empiricalStep_F H E γ s (a, true) Z : ℂ) +
      (empiricalStep_F H E γ s (a, false) Z : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [empiricalStep_F, stateData']

/-- The frozen state of leg `i` of a coherent multi-leg run is that of the one frozen process. -/
private theorem returns_leg_st (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) (i : ℕ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (R.leg i).st ω j = famSt (returns_ofLeg R gp).g (returns_ofLeg R gp).γ
      (returns_ofLeg R gp).G (returns_ofLeg R gp).x ((returns_ofLeg R gp).ret i)
      ((returns_ofLeg R gp).zs i) ((returns_ofLeg R gp).Hs i) ω j := by
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨h1, h2, -, h4, h5⟩ := hc i
  unfold Run.st Run.guard
  rw [h1, h2, h4, h5, hk i, hgp i]
  rfl

/-- The state data of leg `i` at a node `k ≥ ret i`. -/
private theorem returns_datAt (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) {i k : ℕ} (hik : R.ret i ≤ k) (ω : GridSpace (Site l) n Ωs) :
    R.datAt ω i k = stateData' ((returns_ofLeg R gp).Hs i ω) (returns_ofLeg R gp).E
      (returns_ofLeg R gp).γ ((returns_st (returns_ofLeg R gp) ω i k).2,
        gridTime (returns_ofLeg R gp).g k) := by
  have hst := returns_leg_st R gp hR hgp i ω (k - R.ret i)
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨h1, h2, -, h4, -⟩ := hc i
  unfold LegRun.datAt Run.dat Run.t
  rw [hst, h1, h2, h4, hk i, Nat.add_sub_cancel' hik]
  rfl

/-- `ν` of leg `i` at a node `k ≥ ret i` in real and imaginary parts. -/
private theorem returns_datAt_nu (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) {i k : ℕ} (hik : R.ret i ≤ k) (ω : GridSpace (Site l) n Ωs)
    (a : Site l) :
    (R.datAt ω i k).ν a = (returns_F (returns_ofLeg R gp) ω i k (a, true) : ℂ) +
      (returns_F (returns_ofLeg R gp) ω i k (a, false) : ℂ) * Complex.I := by
  rw [returns_datAt R gp hR hgp hik ω, returns_nu]
  rfl

/-- The continuous part across returns is that of the one frozen process. -/
private theorem returns_legX (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) {i j : ℕ} (h1 : R.ret i ≤ j) (h2 : j ≤ R.ret (i + 1))
    (ω : GridSpace (Site l) n Ωs) (a : Site l) :
    R.legX ω i j a = returns_Xc (returns_ofLeg R gp) ω (j - R.ret 0) a := by
  have hret : StrictMono (returns_ofLeg R gp).ret := hR.1
  have hnu := fun {i k : ℕ} (h : R.ret i ≤ k) => returns_datAt_nu R gp hR hgp h ω a
  have e1 : ∀ c, returns_Xr (returns_ofLeg R gp) ω (j - R.ret 0) c =
      returns_Xa (returns_ofLeg R gp) ω i j c := fun c => returns_Xr_eq _ hret ω h1 h2 c
  rw [returns_Xc, e1, e1]
  unfold LegRun.legX
  rw [hnu h1, hnu le_rfl]
  have hs : ∀ i' ∈ Finset.range i,
      (R.datAt ω (i' + 1) (R.ret (i' + 1))).ν a - (R.datAt ω i' (R.ret (i' + 1))).ν a =
        ((returns_F (returns_ofLeg R gp) ω (i' + 1) (R.ret (i' + 1)) (a, true) -
          returns_F (returns_ofLeg R gp) ω i' (R.ret (i' + 1)) (a, true) : ℝ) : ℂ) +
        ((returns_F (returns_ofLeg R gp) ω (i' + 1) (R.ret (i' + 1)) (a, false) -
          returns_F (returns_ofLeg R gp) ω i' (R.ret (i' + 1)) (a, false) : ℝ) : ℂ) *
          Complex.I := fun i' _ => by
    rw [hnu le_rfl, hnu (hR.1.monotone (Nat.le_succ i'))]
    push_cast
    ring
  rw [Finset.sum_congr rfl hs]
  apply Complex.ext <;> simp [returns_Xa, Complex.re_sum, Complex.im_sum] <;> rfl

/-- The node scale of leg `i` at a node `k ≥ ret i` is `ℓ_k = 𝔪 e^{s_k/2}`. -/
private theorem returns_ellOf (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) (hγ : 0 < (R.leg 0).γ) {i k : ℕ} (hik : R.ret i ≤ k)
    (ω : GridSpace (Site l) n Ωs) :
    ellOf (R.datAt ω i k) = ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g k) := by
  rw [returns_datAt R gp hR hgp hik ω]
  exact empiricalLineRun_ellOf _ _ hγ _

/-- Alive through leg `i` up to `j` gives the active test at every node of `[ret 0, j)`. -/
private theorem returns_alive_test (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) {ω : GridSpace (Site l) n Ωs} {i j : ℕ}
    (hj2 : j ≤ R.ret (i + 1)) (hal : R.AliveTo ω i j) :
    ∀ k, R.ret 0 ≤ k → k < j → returns_test (returns_ofLeg R gp) ω k := by
  intro k _ hkj i'' h1 h2
  have hret : StrictMono R.ret := hR.1
  have hi'' : i'' ≤ i := by
    by_contra h
    have : R.ret (i + 1) ≤ R.ret i'' := hret.monotone (by omega)
    change R.ret i'' ≤ k at h1
    omega
  change R.ret i'' ≤ k at h1
  change k ≤ R.ret (i'' + 1) at h2
  -- a node of leg `i''` after `k` at which it is alive
  obtain ⟨j', hj'1, hj'2, hal'⟩ : ∃ j', k < j' ∧ R.ret i'' ≤ j' ∧
      ((R.leg i'').st ω (j' - R.ret i'')).1 = true := by
    rcases hi''.lt_or_eq with hlt | heq
    · refine ⟨k + 1, Nat.lt_succ_self k, by omega, hal i'' hi'' (k + 1) (by omega) ?_⟩
      simp only [hlt, ↓reduceIte]
      omega
    · subst heq
      refine ⟨j, hkj, by omega, hal i'' le_rfl j (by omega) ?_⟩
      simp only [lt_irrefl, ↓reduceIte]
      exact le_min hj2 le_rfl
  rw [returns_leg_st R gp hR hgp] at hal'
  exact (empiricalStep_alive _ _ _ _ _ _ ω _ hal' (k - R.ret i'') (by omega)).1

end Bridge

/-! ### The norm on a square -/

/-- Minkowski's inequality for the `ℓ²` norm over a finite set of sites. -/
private theorem returns_l2_triangle {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖u a + v a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖u a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2) := by
  have h := Real.Lp_add_le_of_nonneg (p := 2) s (f := fun a => ‖u a‖) (g := fun a => ‖v a‖)
    (by norm_num) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_two, Real.sqrt_eq_rpow] at h ⊢
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_
    (by norm_num)) h
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- Minkowski's inequality for a finite sum of fields. -/
private theorem returns_l2_sum {ι : Type*} (s : Finset ι) (v : ℕ → ι → ℂ) (N : ℕ) :
    Real.sqrt (∑ a ∈ s, ‖∑ i ∈ Finset.range N, v i a‖ ^ 2) ≤
      ∑ i ∈ Finset.range N, Real.sqrt (∑ a ∈ s, ‖v i a‖ ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (returns_l2_triangle s _ _).trans (add_le_add_left ih _)

/-- A square of side `R` has at most `R²` sites. -/
private theorem returns_card_sqrW {l : ℕ} [NeZero l] (x₀ y₀ : ZMod l) (R : ℕ) :
    ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ha
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (sub_left_inj.1 (ZMod.val_injective l hab.1))
        (sub_left_inj.1 (ZMod.val_injective l hab.2))
  rw [Finset.card_product, Finset.card_range] at h
  have h' : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]
  push_cast at h'
  exact h'

/-- A field within `e` at every site has `ℓ²` norm at most `e R` on a square of side `R`. -/
private theorem returns_l2_const {l : ℕ} [NeZero l] (x₀ y₀ : ZMod l) (R : ℕ) (u : Site l → ℂ)
    {e : ℝ} (he : 0 ≤ e) (hu : ∀ a, ‖u a‖ ≤ e) :
    Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖u a‖ ^ 2) ≤ e * R := by
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ a ∈ sqrW x₀ y₀ R, ‖u a‖ ^ 2 ≤ ∑ _a ∈ sqrW x₀ y₀ R, e ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hu a) 2
    _ = (sqrW x₀ y₀ R).card * e ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) ^ 2 * e ^ 2 :=
        mul_le_mul_of_nonneg_right (returns_card_sqrW x₀ y₀ R) (sq_nonneg _)
    _ = (e * R) ^ 2 := by ring


/-- Line 1 of (6.23) across returns: one
comparison from `ret 0`; outside conditional probability `V^{−D}`, at every alive node `j` of
every leg `i ≤ J` and every square of side `R ≥ ρ₀ℓ_j`, `‖1_U X‖₂ ≤ C_E√(p/K) R` for the
jump-free part `X`, with `C_E` independent of `J` and the schedule. -/
theorem legs_empLine (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D ρ₀ : ℝ) (hD : 0 < D) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) :
    ∃ CE : ℝ, 0 < CE ∧ ∃ cvE : ℝ, 0 < cvE ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng : ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → pVol l ≤ cvE / (R.leg 0).γ →
      MeasurableSet[gridPast (R.ret 0)] A →
      CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        R.AliveTo ω i j ∧ ∃ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₀ * ellOf (R.datAt ω i j) ≤ Rr ∧
          CE * Real.sqrt (pVol l * (R.leg 0).γ) * Rr <
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖R.legX ω i j a‖ ^ 2)} D := by
  obtain ⟨hq0, hq1, hJ, hAc⟩ := hgp
  obtain ⟨CD, cvol, hCD, hcvol, hEL⟩ :=
    returns_line gp.q gp.J gp.Ac gp.KV gp.K40 ρ₀ D ⟨hq0, hq1⟩ hJ hAc hρ.1 hρ.2 hD
  obtain ⟨cS, hcS, a₀S, a₂S, CS, hDS⟩ := derivCaps_state' gp.q ⟨hq0.le, hq1⟩ aH
  obtain ⟨AF7, hDC⟩ := flow_derivCap gp aH cS a₀S a₂S CS hcS
  refine ⟨CD, hCD, cvol, hcvol, max (2 * AF7 + 15) 15, fun AF hAF => ?_⟩
  have hA1 : 2 * AF7 + 15 ≤ AF := le_trans (le_max_left _ _) hAF
  have hA3 : 15 ≤ AF := le_trans (le_max_right _ _) hAF
  obtain ⟨N1, h1⟩ := hEL ((AF - 15) / 2) (by linarith)
  obtain ⟨N2, h2⟩ := hDC ((AF - 15) / 2) (by linarith)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ R Ng A hR hH hvol hA
  classical
  have hgpi : ∀ i, (R.leg i).gp = gp := fun i => (hH i).1
  obtain ⟨-, -, -, -, hsz, hE, hgn⟩ := hH 0
  obtain ⟨hγ, hγ1, hγV, hN, hlN, hmesh, hx, -, hxN⟩ := id hsz
  obtain ⟨hNg1, -, htr4⟩ := i9_probeSizes hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  set F := returns_ofLeg R gp with hF
  have hret : StrictMono F.ret := hR.1
  have hk : ∀ i, (R.leg i).k₀ = R.ret i := hR.2.1
  have hHm : ∀ i, Measurable[gridPast (F.ret i)] (F.Hs i) := fun i => by
    have h := (hH i).2.1.1
    rw [hk i] at h
    exact h
  have hzm : ∀ i, Measurable[gridPast (F.ret i)] (F.zs i) := fun i => by
    have h := (hH i).2.2.1
    rw [hk i] at h
    exact h
  have hsym : ∀ i ω, RealSym (F.Hs i ω) := fun i => (hH i).2.1.2
  have hcap : ∀ i (f : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ),
      (∀ (H0' : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ),
        BaseMat H0' aH ((l : ℝ) ^ 2) → 0 ≤ s → s ≤ pVol l →
        CappedPt H0' F.E F.γ gp.q ((l : ℝ) ^ 2) Z s →
        JointCap (fun p => f H0' p.2 p.1) Z s (cS * ((l : ℝ) ^ 2) ^ (-a₀S))
          (CS * ((l : ℝ) ^ 2) ^ a₂S)) →
      FamCap F.g F.γ F.x Ng ((AF - 15) / 2) F.G (F.Hs i) f := fun i f hf =>
    h2 l n Ωs ⟨F.E, F.γ, gp, F.g, F.x, R.ret i, F.zs i, F.Hs i⟩ Ng D f
      (i9_sizesAF hsz ((le_max_right _ _).trans hN) (by linarith)) rfl (hH i).2.2.2.1 hgn hf
  have hJC := fun (H0' : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ)
      (hB : BaseMat H0' aH ((l : ℝ) ^ 2)) (hs : 0 ≤ s) (hsp : s ≤ pVol l)
      (hcp : CappedPt H0' F.E F.γ gp.q ((l : ℝ) ^ 2) Z s) =>
    hDS l H0' F.E F.γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγV le_rfl hs hsp hcp
  have hcvol : 1 + Real.log ((l : ℝ) ^ 2) ≤ cvol * (1 / F.γ) := by
    have h := hvol
    unfold pVol at h
    rwa [div_eq_mul_one_div] at h
  have hspan : gridTime F.g n ≤ 1 + Real.log ((l : ℝ) ^ 2) := hgn
  have key := h1 l n Ωs P F hsym Ng A hγ hγ1 hγV ((le_max_left _ _).trans hN) hlN
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hx
    ((i9_truncCap_mono _ _ hNg1 (by linarith)).trans htr4) hxN hret hHm hzm
    (fun k => stopRun_guard_measurable F.E F.γ hγ gp.q gp.J gp.Ac gp.KV gp.K40
      ((l : ℝ) ^ 2) 40 F.g k)
    (fun H k => i9_guard_order H F.E F.γ gp.q gp.J gp.Ac gp.KV gp.K40 _ hγ F.g k) hcvol hspan hA
    (fun i a => hcap i (fun H s Z => (rootField' H F.E F.γ (Z, s) a).re)
      fun H0' s Z hB hs hsp hcp => by
        simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcp a a).2.1)
    (fun i a => hcap i (fun H s Z => (rootField' H F.E F.γ (Z, s) a).im)
      fun H0' s Z hB hs hsp hcp => by
        simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcp a a).2.2.1)
  -- the event of the statement lies in the event of the line along the legs
  unfold CondFail at key ⊢
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ ?_)) key
  rintro ω ⟨i, -, j, hj1, hj2, hal, x₀, y₀, Rr, hRr, hlt⟩
  refine ⟨j, (hR.1.monotone (Nat.zero_le i)).trans hj1,
    returns_alive_test R gp hR hgpi hj2 hal, x₀, y₀, Rr, ?_, ?_⟩
  · rw [returns_ellOf R gp hR hgpi hγ hj1 ω] at hRr
    exact hRr
  · have e : ∀ a, R.legX ω i j a = returns_Xc F ω (j - F.ret 0) a := fun a =>
      returns_legX R gp hR hgpi hj1 hj2 ω a
    simp only [e] at hlt
    exact hlt

/-- (18.4) [re:masses] conditional on (10.9) at the
returns: from `‖ν_{ret 0} − m‖ ≤ e₀`, with the jump bound of leg `i` on an event `Gj i` adapted at
`ret(i+1)`, on `⋂_{i'<i} Gj i'` the empirical error (9.2) at every alive node of leg `i` is at most
`e₀ + C_*(√(p/K) + Σ_{i'<i} r_{i'}/K)`, with `C_*` and `c_vol` independent of `J`. -/
theorem masses_returns' (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D ρ₀ Cj : ℝ) (hD : 0 < D) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng e₀ : ℝ) (m : ℂ) (rk : ℕ → ℕ) (Gj : ℕ → Set (GridSpace (Site l) n Ωs))
      (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → pVol l ≤ cvol / (R.leg 0).γ →
      (∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i)) →
      (∀ i, ∀ ω ∈ Gj i, ∀ (x₀ y₀ : ZMod l) (Rr : ℕ),
        ρ₀ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
        Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
          (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (R.leg 0).γ) * Rr) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ e₀) →
      CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
        ¬ EmpErr (R.datAt ω i j) m ρ₀ (e₀ + Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
          (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))} D := by
  obtain ⟨CE, hCE, cvE, hcvE, AF0, hL⟩ := legs_empLine gp hgp aH D ρ₀ hD hρ
  refine ⟨max (max CE Cj) 1, by positivity, cvE, hcvE, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hL AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng e₀ m rk Gj A hR hH hvol _ hGj hA he₀
  have key := hN0 l n Ωs P R Ng A hR hH hvol hA
  have hgpi : ∀ i, (R.leg i).gp = gp := fun i => (hH i).1
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  set γ := (R.leg 0).γ with hγdef
  set Cs := max (max CE Cj) 1 with hCs
  have hCE : CE ≤ Cs := (le_max_left _ _).trans (le_max_left _ _)
  have hCj : Cj ≤ Cs := (le_max_right _ _).trans (le_max_left _ _)
  unfold CondFail at key ⊢
  refine le_trans (measure_mono ?_) key
  rintro ω ⟨hωA, i, hiJ, j, hj1, hj2, hGi, hal, hbad⟩
  refine ⟨hωA, ?_⟩
  by_contra hnot
  apply hbad
  intro x₀ y₀ Rr hRr
  have hR0 : (0 : ℝ) ≤ Rr := Nat.cast_nonneg _
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans (he₀ ω hωA (0, 0))
  set U := sqrW x₀ y₀ Rr with hU
  -- the continuous part
  have hX : Real.sqrt (∑ a ∈ U, ‖R.legX ω i j a‖ ^ 2) ≤ CE * Real.sqrt (pVol l * γ) * Rr := by
    by_contra h
    push Not at h
    exact hnot ⟨i, hiJ, j, hj1, hj2, hal, x₀, y₀, Rr, hRr, h⟩
  -- the jumps
  set Δ : ℕ → Site l → ℂ := fun i' a =>
    (R.datAt ω (i' + 1) (R.ret (i' + 1))).ν a - (R.datAt ω i' (R.ret (i' + 1))).ν a with hΔ
  have hJ : ∀ i' ∈ Finset.range i, Real.sqrt (∑ a ∈ U, ‖Δ i' a‖ ^ 2) ≤
      Cs * ((rk i' : ℝ) * γ) * Rr := by
    intro i' hi'
    have hi'i : i' < i := Finset.mem_range.1 hi'
    have hle : R.ret (i' + 1) ≤ j := (hR.1.monotone hi'i).trans hj1
    have hel : ρ₀ * ellOf (R.datAt ω i' (R.ret (i' + 1))) ≤ Rr := by
      refine le_trans ?_ hRr
      rw [returns_ellOf R gp hR hgpi hγ (hR.1.monotone (Nat.le_succ i')) ω,
        returns_ellOf R gp hR hgpi hγ hj1 ω]
      refine mul_le_mul_of_nonneg_left ?_ hρ.1.le
      unfold ellAt
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := empiricalStep_time_mono (R.leg 0).g hle
      linarith
    refine (hGj i' ω (hGi i' hi'i) x₀ y₀ Rr hel).trans ?_
    have : 0 ≤ (rk i' : ℝ) * γ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCj this) hR0
  -- the decomposition `ν − m = (ν_{ret 0} − m) + X + Σ jumps`
  have hdec : ∀ a, (R.datAt ω i j).ν a - m =
      ((R.datAt ω 0 (R.ret 0)).ν a - m + R.legX ω i j a) + ∑ i' ∈ Finset.range i, Δ i' a :=
    fun a => by simp only [LegRun.legX, hΔ]; ring
  simp only [hdec]
  have h1 := returns_l2_triangle U (fun a => (R.datAt ω 0 (R.ret 0)).ν a - m + R.legX ω i j a)
    (fun a => ∑ i' ∈ Finset.range i, Δ i' a)
  have h2 := returns_l2_triangle U (fun a => (R.datAt ω 0 (R.ret 0)).ν a - m) (R.legX ω i j)
  have h3 := returns_l2_sum U Δ i
  have h4 := returns_l2_const x₀ y₀ Rr (fun a => (R.datAt ω 0 (R.ret 0)).ν a - m) he0
    (he₀ ω hωA)
  have h5 := Finset.sum_le_sum hJ
  have h6 : ∑ i' ∈ Finset.range i, Cs * ((rk i' : ℝ) * γ) * Rr =
      Cs * ((∑ i' ∈ Finset.range i, (rk i' : ℝ)) * γ) * Rr := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have h7 : CE * Real.sqrt (pVol l * γ) * Rr ≤ Cs * Real.sqrt (pVol l * γ) * Rr :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE (Real.sqrt_nonneg _)) hR0
  have h8 : (e₀ + Cs * (Real.sqrt (pVol l * γ) +
      (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * γ)) * Rr =
      e₀ * Rr + Cs * Real.sqrt (pVol l * γ) * Rr +
        Cs * ((∑ i' ∈ Finset.range i, (rk i' : ℝ)) * γ) * Rr := by ring
  rw [h8]
  linarith


end Anderson2D.Unif
