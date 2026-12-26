module

public import AndersonEdge.Growth.Centered
public import AndersonEdge.Growth.Evolution
public import AndersonEdge.Growth.TraceLeg
public import AndersonEdge.Hybrid.Output

/-!
# The initial trace

(38.4) [eq:L30]: the centered compression of a candidate starts from (33.4) [eq:L14] at `s_w`, and
at `s₀ = C₀ log u` its smooth trace and its absolute diagonal are at most `2u^{1.3}`. -/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Growth Anderson2D.Return
  Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The numbers of §38.2 [sub:growth-2]: with the entries of (38.1) [eq:L28] through
`s₀ ≤ C₀ log u + 1` the weighted mass `∑w_jy_j` is at most `u^{1.12}`, and the exponent of
`trace_labels` at the threshold `u^{1.3}/2` is at most `−u^{1.2}`. -/
theorem initial_numbers (Cs C₀ CV q J : ℝ) (hq : 0 < q ∧ q < 1) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u t : ℝ, u₀ ≤ u → 0 ≤ t → t ≤ C₀ * Real.log u + 1 →
      Real.exp (Cs * (1 + √t)) * u ^ (1.1 : ℝ) ≤ u ^ (1.12 : ℝ) ∧
      u ^ (1.2 : ℝ) + u ^ (1.12 : ℝ) + u ^ (1.3 : ℝ) / 2 ≤ 2 * u ^ (1.3 : ℝ) ∧
      -(u ^ (1.3 : ℝ) / 2) + smoothTraceLeg_rate CV q J (1 / u) (u ^ (1.12 : ℝ)) 1 * t ≤
        -(u ^ (1.2 : ℝ)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = max Cs 0 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = max C₀ 0 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ le_max_right _ _
  have hT0 : 0 ≤ T := hT ▸ le_max_right _ _
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  obtain ⟨B, hB⟩ : ∃ B, B = |CV * J| + 32 * |J| / (1 - q) ^ 2 + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 32 * |J| / (1 - q) ^ 2 := by positivity
    have := abs_nonneg (CV * J)
    linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * B * (T / 0.03 + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have : 0 ≤ T / 0.03 := div_nonneg hT0 (by norm_num)
    rw [hK]
    exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = max (200 * S) (10 ^ 4 * S ^ 2 * T) := ⟨_, rfl⟩
  refine ⟨max (Real.exp A) (max (4 ^ 10) (K ^ (1 / 0.03 : ℝ))),
    le_trans (le_trans (by norm_num) (le_max_left _ _)) (le_max_right _ _),
    fun u t hu ht0 ht => ?_⟩
  have h410 : (4 : ℝ) ^ 10 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := le_trans (by norm_num) h410
  have hu0 : 0 < u := by linarith
  obtain ⟨La, hLa⟩ : ∃ La, La = Real.log u := ⟨_, rfl⟩
  have hLa0 : 0 ≤ La := hLa ▸ Real.log_nonneg hu1
  have hAL : A ≤ La := by
    rw [hLa, Real.le_log_iff_exp_le hu0]
    exact (le_max_left _ _).trans hu
  have htT : t ≤ T * La + 1 := by
    have : C₀ * La ≤ T * La := mul_le_mul_of_nonneg_right (hT ▸ le_max_left _ _) hLa0
    rw [← hLa] at ht
    linarith
  have h13 : 0 ≤ u ^ (1.3 : ℝ) := Real.rpow_nonneg hu0.le _
  -- `u^{0.1} ≥ 4`
  have h01 : 4 ≤ u ^ (0.1 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) h410 (show (0 : ℝ) ≤ 0.1 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, Real.rpow_one] at h1
  have h12 : 4 * u ^ (1.2 : ℝ) ≤ u ^ (1.3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h01 (Real.rpow_nonneg hu0.le (1.2 : ℝ))
    rwa [← Real.rpow_add hu0, show (0.1 : ℝ) + 1.2 = 1.3 by norm_num] at h1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Cs * (1 + √t) ≤ 0.02 * La := by
      have h2 : √t ≤ √(T * La) + 1 := by
        have h3 : 0 ≤ T * La := mul_nonneg hT0 hLa0
        refine (Real.sqrt_le_sqrt htT).trans ?_
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg (T * La)]
      have h4 : S * √(T * La) ≤ 0.01 * La := by
        have h5 : 10 ^ 4 * S ^ 2 * T ≤ La := (hA ▸ le_max_right _ _).trans hAL
        have h6 : S * √(T * La) = √(S ^ 2 * (T * La)) := by
          rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS0]
        rw [h6, Real.sqrt_le_left (by positivity)]
        have h7 := mul_le_mul_of_nonneg_right h5 hLa0
        nlinarith
      have h8 : 200 * S ≤ La := (hA ▸ le_max_left _ _).trans hAL
      calc Cs * (1 + √t) ≤ S * (1 + √t) :=
            mul_le_mul_of_nonneg_right (hS ▸ le_max_left _ _) (by positivity)
        _ ≤ S * (2 + √(T * La)) := mul_le_mul_of_nonneg_left (by linarith) hS0
        _ ≤ 0.02 * La := by linarith
    have h9 : Real.exp (Cs * (1 + √t)) ≤ u ^ (0.02 : ℝ) := by
      rw [Real.rpow_def_of_pos hu0, ← hLa, mul_comm La]
      exact Real.exp_le_exp.2 h1
    refine (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hu0.le _)).trans_eq ?_
    rw [← Real.rpow_add hu0]
    norm_num
  · have h1 : u ^ (1.12 : ℝ) ≤ u ^ (1.3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    linarith
  · have h62 : √(1 / u) * u ^ (1.12 : ℝ) = u ^ (0.62 : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le,
        ← Real.rpow_add hu0]
      norm_num
    have h124 : 1 / u * (u ^ (1.12 : ℝ)) ^ 2 = u ^ (1.24 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast (u ^ (1.12 : ℝ)),
        ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      norm_num
    have h24 : 1 ≤ u ^ (1.24 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hrate : smoothTraceLeg_rate CV q J (1 / u) (u ^ (1.12 : ℝ)) 1 ≤ B * u ^ (1.24 : ℝ) := by
      have e : smoothTraceLeg_rate CV q J (1 / u) (u ^ (1.12 : ℝ)) 1 =
          CV * J * u ^ (0.62 : ℝ) + 32 * J / (1 - q) ^ 2 * u ^ (1.24 : ℝ) + 1 := by
        unfold smoothTraceLeg_rate
        rw [← h62, ← h124]
        ring
      have a1 : CV * J * u ^ (0.62 : ℝ) ≤ |CV * J| * u ^ (1.24 : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hu0.le _)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
            (abs_nonneg _))
      have a2 : 32 * J / (1 - q) ^ 2 * u ^ (1.24 : ℝ) ≤
          32 * |J| / (1 - q) ^ 2 * u ^ (1.24 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
          (Real.rpow_nonneg hu0.le _)
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      rw [e, hB, add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add a1 a2) h24
    have hK3 : K ≤ u ^ (0.03 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK0 _)
        ((le_max_right _ _).trans ((le_max_right _ _).trans hu)) (show (0 : ℝ) ≤ 0.03 by norm_num)
      rwa [← Real.rpow_mul hK0, show (1 / 0.03 : ℝ) * 0.03 = 1 by norm_num, Real.rpow_one] at h1
    have h3 : 1 ≤ u ^ (0.03 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hlin : T * La + 1 ≤ (T / 0.03 + 1) * u ^ (0.03 : ℝ) := by
      have h4 : La ≤ u ^ (0.03 : ℝ) / 0.03 :=
        hLa ▸ Real.log_le_rpow_div hu0.le (by norm_num)
      have h5 := mul_le_mul_of_nonneg_left h4 hT0
      have h6 : T * (u ^ (0.03 : ℝ) / 0.03) = T / 0.03 * u ^ (0.03 : ℝ) := by ring
      linarith
    have h4B : 4 * B * (T * La + 1) ≤ u ^ (0.06 : ℝ) := by
      calc 4 * B * (T * La + 1) ≤ 4 * B * ((T / 0.03 + 1) * u ^ (0.03 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlin (by linarith)
        _ = K * u ^ (0.03 : ℝ) := by rw [hK]; ring
        _ ≤ u ^ (0.03 : ℝ) * u ^ (0.03 : ℝ) :=
            mul_le_mul_of_nonneg_right hK3 (Real.rpow_nonneg hu0.le _)
        _ = u ^ (0.06 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
    have hdrift : smoothTraceLeg_rate CV q J (1 / u) (u ^ (1.12 : ℝ)) 1 * t ≤
        u ^ (1.3 : ℝ) / 4 := by
      have h5 := mul_le_mul_of_nonneg_right h4B (Real.rpow_nonneg hu0.le (1.24 : ℝ))
      rw [← Real.rpow_add hu0, show (0.06 : ℝ) + 1.24 = 1.3 by norm_num] at h5
      have h6 : B * u ^ (1.24 : ℝ) * t ≤ B * u ^ (1.24 : ℝ) * (T * La + 1) :=
        mul_le_mul_of_nonneg_left htT
          (mul_nonneg (by linarith) (Real.rpow_nonneg hu0.le _))
      refine (mul_le_mul_of_nonneg_right hrate ht0).trans (h6.trans ?_)
      linarith
    linarith

/-- Times increase with the nodes of a leg, (15.4) [eq:dictionary]. -/
private theorem initial_mono {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-- `Im ν > 0` at a node at which the guards hold, (38.1) [eq:L28]. -/
private theorem initial_pos {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF Dt : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (h : RankGuard c S KV KJ Ce ν L ω j) (x : Site l) : 0 < (L.dat ω j).y x :=
  (commOps_root (hL.base.2 ω) hL.grid.1 h.node.guard.1).2.2.2.2.1.2.2 x

/-- The diagonal of `Z − g[w]`, §38.2 [sub:growth-2]. -/
private theorem initial_diag {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    (C : Matrix (Fin N) (Fin N) ℂ) (g : ℝ) (j : Fin N) :
    cenA w C g j j = (w j : ℂ) * C j j - (g * w j : ℝ) := by
  have h : ((√(w j) : ℝ) : ℂ) * ((√(w j) : ℝ) : ℂ) = (w j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
  simp only [cenA, Anderson2D.TwoGauss.weightA, Anderson2D.TwoGauss.rdiag, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
  rw [← h]
  ring

/-- The increment of the absolute diagonal of `Z − g[w]` between two kernels is at most the bound
of the increments of the diagonal entries times the total weight, (38.4) [eq:L30]. -/
private theorem initial_incr {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    (C C' : Matrix (Fin N) (Fin N) ℂ) (g M : ℝ) (h : ∀ i, ‖C' i i - C i i‖ ≤ M) :
    diagSum (cenA w C' g) ≤ diagSum (cenA w C g) + M * ∑ i, w i := by
  have q : ∀ i, ‖cenA w C' g i i‖ ≤ ‖cenA w C g i i‖ + M * w i := fun i => by
    have e : cenA w C' g i i = cenA w C g i i + (w i : ℂ) * (C' i i - C i i) := by
      rw [initial_diag hw, initial_diag hw]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i), mul_comm]
    exact mul_le_mul_of_nonneg_right (h i) (hw i)
  unfold diagSum
  refine (Finset.sum_le_sum fun i _ => q i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The smooth trace `Φ` of (33.4) [eq:L14] is nonnegative. -/
private theorem initial_phi_nonneg {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ smoothTrace Z := by
  refine Finset.sum_nonneg fun i _ => sub_nonneg.2 (Real.one_le_sqrt.2 ?_)
  nlinarith [sq_nonneg (Anderson2D.TwoGauss.sv Z i)]

/-- (38.4) [eq:L30]: on the first interval, from the bound at `s_w` and (38.1) [eq:L28] on the label
sites, `Φ(Z − g[w]) ≤ 2u^{1.3}` and `∑_j|(Z − g[w])_jj| ≤ 2u^{1.3}` at `s₀`, except with probability
`e^{−u^{1.2}}`. The family of labels is a function of the history at `s_w`, of any size. -/
theorem initial_trace (Q : EvoPar) (hQ : Q.Ok) (Cs C₀ C₁ : ℝ) (hC : 0 ≤ Cs ∧ 0 ≤ C₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Dt : ℝ, 0 < Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (V : Evo l n Ωs) (cst u : ℝ),
        V.Ok Q ε N0 AF Dt cst u → V.o 1 ≤ C₀ * Real.log u + 1 → 60 * Real.log u ≤ V.o 0 →
        ∀ (N : ℕ) (w : GridSpace (Site l) n Ωs → Fin N → ℝ)
          (x : GridSpace (Site l) n Ωs → Fin N → Site l) (g : ℝ),
        Measurable[gridPast (V.node 0)] w → Measurable[gridPast (V.node 0)] x →
      gridMeasure P {ω | V.Run Q ω 0 ∧ LabelFam C₁ u (w ω) g ∧ Function.Injective (x ω) ∧
          smoothTrace (cenA (w ω) ((V.dp ω 0).G.submatrix (x ω) (x ω)) g) +
            diagSum (cenA (w ω) ((V.dp ω 0).G.submatrix (x ω) (x ω)) g) ≤ u ^ (1.2 : ℝ) ∧
          (∀ i, ∀ j ≤ V.b 0, SiteBound Cs u ((V.L (V.lg 0)).t j - V.X) (V.dp ω 0)
            ((V.L (V.lg 0)).dat ω j) (x ω i) (x ω i)) ∧
          ¬ (smoothTrace (cenA (w ω) ((V.dm ω 0).G.submatrix (x ω) (x ω)) g) ≤
              2 * u ^ (1.3 : ℝ) ∧
            diagSum (cenA (w ω) ((V.dm ω 0).G.submatrix (x ω) (x ω)) g) ≤ 2 * u ^ (1.3 : ℝ))} ≤
        ENNReal.ofReal (Real.exp (-(u ^ (1.2 : ℝ)))) := by
  obtain ⟨-, hS0⟩ := hQ.legs 0 (Nat.zero_le _)
  obtain ⟨CV, -, F, H⟩ := trace_labels (Q.S 0).gp hS0.guard (Q.c 0).aH
  obtain ⟨u₀, -, H2⟩ := initial_numbers Cs C₀ CV (Q.S 0).gp.q (Q.S 0).gp.J
    ⟨hS0.guard.1, hS0.guard.2.1⟩
  refine ⟨Real.exp (-u₀), Real.exp_pos _, fun Dt _ => ⟨F, fun AF hAF => ?_⟩⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ V cst u hV h1 h60 N w x g hw hx
  have hK := hV.first.1
  have hl0 : V.lg 0 = 0 := hV.first.2.1
  have ha0 : V.a 0 = 0 := hV.first.2.2
  obtain ⟨hadm, hgp, huS, -⟩ := hV.adm 0 hK
  obtain ⟨-, -, hbn, hta, htb⟩ := hV.interval 0 hK
  rw [ha0] at hta
  -- the size is large
  have hu1 : 1 ≤ u := by
    rw [← huS, Leg.uSize, le_div_iff₀ hadm.grid.1, one_mul]
    exact hadm.grid.2.1
  have hu0 : 0 < u := by linarith
  have hut : u₀ ≤ u := by
    have h2 := hadm.one_le_p.trans hadm.p_small
    rw [huS, Real.exp_neg, inv_mul_eq_div, one_le_div (Real.exp_pos _)] at h2
    linarith [Real.add_one_le_exp u₀]
  have hγ : (V.L (V.lg 0)).γ = 1 / u := by
    rw [← huS, Leg.uSize, one_div_one_div]
  have ho0 : 0 ≤ V.o 0 := by linarith [Real.log_nonneg hu1]
  have hstep : V.o 0 ≤ V.o 1 := by
    have : 2 * V.o 0 ≤ V.o 1 := hV.times.1 0 hK
    linarith
  have hrun : Anderson2D.Unif.RunHyps (V.L (V.lg 0)).toRun (Q.S 0).gp (Q.c 0).aH
      (V.L (V.lg 0)).Ng N0 AF Dt := by
    refine ⟨?_, hadm.base, hadm.meas_z, ?_, hadm.grid, hadm.energy, hadm.time⟩
    · rw [hgp, hl0]
    · simpa only [hl0] using hadm.norm
  have hnode : V.node 0 = (V.L (V.lg 0)).k₀ := by
    unfold Evo.node
    rw [ha0, Nat.add_zero]
  rw [hnode] at hw hx
  obtain ⟨t, ht⟩ : ∃ t, t = V.o 1 - V.o 0 := ⟨_, rfl⟩
  have htt : (V.L (V.lg 0)).t (V.b 0) - (V.L (V.lg 0)).t 0 = t := by
    have htb' : (V.L (V.lg 0)).t (V.b 0) = V.o 1 + V.X := htb
    rw [htb', hta, ht]
    ring
  obtain ⟨-, -, n3⟩ := H2 u t hut (by rw [ht]; linarith) (by rw [ht]; linarith)
  have hP := H l n Ωs P (V.L (V.lg 0)).toRun (V.L (V.lg 0)).Ng Dt N w x g (u ^ (1.12 : ℝ))
    (u ^ (1.3 : ℝ) / 2) (V.b 0) hrun hw hx ((Nat.add_le_add_left hbn _).trans hadm.nodes)
  refine (measure_mono ?_).trans (hP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  swap
  · rw [htt, hγ]
    exact n3
  rintro ω ⟨hr, hfam, hinj, hin, hs, hbad⟩
  have hw0 : ∀ j, 0 ≤ w ω j := fun j => (hfam.pos j).le
  have hdp : V.dp ω 0 = (V.L (V.lg 0)).dat ω 0 := by
    unfold Evo.dp
    rw [ha0]
  have hdm : V.dm ω 0 = (V.L (V.lg 0)).dat ω (V.b 0) := by
    unfold Evo.dm
    rfl
  have hS : ∀ j ≤ V.b 0, 0 ≤ (V.L (V.lg 0)).t j - V.X ∧
      (V.L (V.lg 0)).t j - V.X ≤ C₀ * Real.log u + 1 := fun j hj => by
    have q1 : (V.L (V.lg 0)).t j ≤ (V.L (V.lg 0)).t (V.b 0) :=
      initial_mono _ hj
    have q2 : (V.L (V.lg 0)).t 0 ≤ (V.L (V.lg 0)).t j :=
      initial_mono _ (Nat.zero_le j)
    have htb' : (V.L (V.lg 0)).t (V.b 0) = V.o 1 + V.X := htb
    exact ⟨by linarith, by linarith⟩
  -- the entries of `y` on the label sites
  have hmass : ∀ j ≤ V.b 0, Real.exp (Cs * (1 + √((V.L (V.lg 0)).t j - V.X))) * ∑ i, w ω i ≤
      u ^ (1.12 : ℝ) := fun j hj => by
    obtain ⟨p1, p2⟩ := hS j hj
    exact (mul_le_mul_of_nonneg_left hfam.total (Real.exp_pos _).le).trans (H2 u _ hut p1 p2).1
  have hy : ∀ j ≤ V.b 0, ∑ i, w ω i * ((V.L (V.lg 0)).dat ω j).y (x ω i) ≤ u ^ (1.12 : ℝ) := by
    intro j hj
    refine le_trans ?_ (hmass j hj)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 i)
    have hpos := initial_pos hadm (hr.upto j hj) (x ω i)
    exact (Real.log_le_iff_le_exp hpos).1 ((le_abs_self _).trans (hs i j hj).logy.1)
  have hd0 : 0 ≤ diagSum (cenA (w ω) ((V.dp ω 0).G.submatrix (x ω) (x ω)) g) :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h12 : 0 ≤ u ^ (1.12 : ℝ) := Real.rpow_nonneg hu0.le _
  obtain ⟨-, n2, -⟩ := H2 u t hut (by rw [ht]; linarith) (by rw [ht]; linarith)
  have hdiag : diagSum (cenA (w ω) ((V.dm ω 0).G.submatrix (x ω) (x ω)) g) ≤
      2 * u ^ (1.3 : ℝ) := by
    have q := initial_incr hw0 ((V.dp ω 0).G.submatrix (x ω) (x ω))
      ((V.dm ω 0).G.submatrix (x ω) (x ω)) g
      (Real.exp (Cs * (1 + √((V.L (V.lg 0)).t (V.b 0) - V.X)))) fun i => by
        rw [hdm]
        exact (hs i (V.b 0) le_rfl).incr
    have q2 := hmass (V.b 0) le_rfl
    have q3 := initial_phi_nonneg (cenA (w ω) ((V.dp ω 0).G.submatrix (x ω) (x ω)) g)
    have q4 : 0 ≤ u ^ (1.3 : ℝ) := Real.rpow_nonneg hu0.le _
    linarith
  have htr : ¬ smoothTrace (cenA (w ω) ((V.dm ω 0).G.submatrix (x ω) (x ω)) g) ≤
      2 * u ^ (1.3 : ℝ) := fun h => hbad ⟨h, hdiag⟩
  refine ⟨⟨fun j => ⟨hw0 j, ?_⟩, hinj⟩, fun i hi => ⟨⟨(hr.upto i hi.le).node.alive,
    (hr.upto i hi.le).node.guard⟩, hy i hi.le⟩, ?_⟩
  · have hl2 : u ≤ (l : ℝ) ^ 2 := by
      rw [← huS]
      exact hadm.grid.2.2.1
    have q1 : w ω j ≤ ∑ i, w ω i := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ j)
    refine q1.trans (hfam.total.trans ?_)
    calc u ^ (1.1 : ℝ) ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = u ^ 2 := Real.rpow_two u
      _ ≤ _ := pow_le_pow_left₀ hu0.le hl2 2
  · rw [← hdm, ← hdp]
    linarith [not_le.1 htr]

end AndersonEdge
