module

public import AndersonEdge.Lift.Direct

/-!
# The entrance data with thresholds chosen after the mesh

§23.4 [sub:warm-lift-4] and §25.1 [sub:common-path-1]: the exponents `D, b₀, B₀` of the lift depend
on the orders and on the shape of the partition only. The thresholds of the moments, the form
constants and the loss are free after the mesh power `B`, as the order of choices of §25.1 needs.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### The entrance state and monotonicity -/

/-- The state at the first node of the interval is the physical state of the point `P ω`. -/
private lemma liftLate_start {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs} {c : LiftPar} {cl : LegLow} {k l' : ℕ}
    [NeZero l'] {Good : LiftData l l' → Prop} {P : GridSpace (Site l) n Ωs → LiftData l l'}
    {part' : CellGrid l'} {h C₀ e₀ : ℝ} (H : L.FromWarm c cl Good k P part' h C₀ e₀)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ L.A) :
    (L.z₀ ω, L.t 0) = ((P ω).X, liftTime (P ω).u (P ω).h) ∧ L.γ = 1 / (P ω).u ∧
      L.dat ω 0 = (P ω).dat := by
  obtain ⟨h1, h2, h3⟩ := H.same ω hω
  obtain ⟨h4, h5⟩ := H.start ω hω
  have hγ : L.γ = 1 / (P ω).u := by rw [h1, Leg.uSize, one_div_one_div]
  have ht : L.t 0 = liftTime (P ω).u (P ω).h := by rw [h1, h2]; exact H.time
  have hstart : L.dat ω 0 = stateData' (L.H0 ω) L.E L.γ (L.z₀ ω, L.t 0) := by
    simp only [Run.dat, Run.st, frozenSeq]
  refine ⟨by rw [h4, ht], hγ, ?_⟩
  rw [hstart, h4, h5, h3, ht, hγ, LiftData.dat]

/-- The kernel bound (23.5) [eq:G44] is weaker at a larger parameter. -/
private lemma liftLate_kernel_mono {l : ℕ} [NeZero l] {h b b' : ℝ} (hh : 0 ≤ h) (hb : b ≤ b')
    {G : Matrix (Site l) (Site l) ℂ} (hG : ExpKernel h b G) : ExpKernel h b' G := by
  intro x y
  refine (hG x y).trans ?_
  have h1 : Real.exp (-b') ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
  have h2 : 0 ≤ h * (torusDist x y : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
  exact mul_le_mul (Real.exp_le_exp.2 hb)
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h1 h2))) (Real.exp_pos _).le
    (Real.exp_pos _).le

/-- The high data (15.1) [eq:F35] are weaker at a larger constant. -/
private lemma liftLate_high_mono {l : ℕ} [NeZero l] {d : RespData l} {k : ℕ} {C C' : ℝ}
    {G : CellGrid l} (h : C ≤ C') (H : EntranceHigh d k C G) : EntranceHigh d k C' G := by
  refine ⟨H.1.trans h, fun S hS I x => (H.2 S hS I x).trans ?_⟩
  refine mul_le_mul_of_nonneg_right h ?_
  unfold wNorm
  refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => ?_) _
  refine mul_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rcases le_or_gt 0 (d.mass a) with hm | hm
  · exact Real.rpow_nonneg hm _
  · rw [Real.rpow_def_of_neg hm]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos]

/-- A partition with comparable sides stays comparable with a smaller lower ratio and a larger
upper ratio, for the incoming partition of Proposition 17 [pr:continuation]. -/
private lemma liftLate_comparable_mono {l : ℕ} [NeZero l] {ℓ κ₁ κ₂ κ₃ κ₄ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κ₃ ≤ κ₁) (h2 : κ₂ ≤ κ₄) {G : CellGrid l} (hG : G.Comparable κ₁ κ₂ ℓ) :
    G.Comparable κ₃ κ₄ ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz κ₁ κ₂ ℓ →
      ArcComparable cz κ₃ κ₄ ℓ := fun cz H i => by
    obtain ⟨a, len, a1, a2, a3, a4, a5⟩ := H i
    exact ⟨a, len, a1, a2, a3, a4.imp_left ((mul_le_mul_of_nonneg_right h1 hℓ).trans ·),
      a5.trans (mul_le_mul_of_nonneg_right h2 hℓ)⟩
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The mass of a state at the size `u > 0` is not negative. -/
private lemma liftLate_mass_nonneg {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ)
    {u : ℝ} (hu : 0 < u) (p : (Site l → ℝ) × ℝ) (a : Site l) :
    0 ≤ (stateData' H0 E (1 / u) p).mass a := by
  unfold RespData.mass RespData.h stateData'
  dsimp only
  unfold Grid.remVar
  positivity

/-! ### The parts of the low data common to the two meshes -/

/-- The constants with the loss `η` of §23.3 [sub:warm-lift-3] are admissible. -/
private lemma liftLate_lifted_ok {cl : LegLow} (hcl : cl.Ok) {η : ℝ} (hη : 0 < η)
    (h1 : cl.qin + η < 1) (h2 : η < min 1 cl.b) (h3 : η < cl.ym) : (cl.lifted η).Ok := by
  have hκ := hcl.part
  refine ⟨⟨add_nonneg hcl.gap.1 hη.le, h1⟩, hcl.side, ⟨sub_pos.2 h2, ?_⟩, ⟨half_pos hκ.1, ?_⟩,
    ⟨sub_pos.2 h3, ?_⟩, hcl.lab, hcl.orders⟩
  · have e1 : min 1 cl.b ≤ max 1 cl.B := (min_le_left _ _).trans (le_max_left _ _)
    simp only [LegLow.lifted]
    linarith
  · simp only [LegLow.lifted]
    linarith [hκ.1, hκ.2]
  · simp only [LegLow.lifted]
    linarith [hcl.center.2]

/-- The entrance scale `b_i` of the low data from the decay (23.5) [eq:G44] and a lower bound of the
imaginary part of the root. -/
private lemma liftLate_cap {l : ℕ} [NeZero l] {d : RespData l} {u h C₀ y bi : ℝ} (hu : 2 ≤ u)
    (hh : 0 ≤ h) (hC : 0 < C₀) (hG : ExpKernel h (C₀ * Real.log u) d.G) (hy0 : 0 < y)
    (hy : ∀ x, y ≤ d.y x) (huy : 1 / y ≤ u) (hcap : (C₀ + 1 + 2) * Real.log u ≤ bi)
    (x z : Site l) : Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ bi := by
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have k1 := liftLate_kernel_mono (b' := (C₀ + 1) * Real.log u) hh (by nlinarith) hG
  have k2 : ∀ x, 0 < d.y x := fun x => hy0.trans_le (hy x)
  have k3 : ∀ x, 1 / d.y x ≤ u ^ (C₀ + 1) := fun x => by
    have b1 : 1 / d.y x ≤ 1 / y := one_div_le_one_div_of_le hy0 (hy x)
    have b2 : u ^ (1 : ℝ) ≤ u ^ (C₀ + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at b2
    exact b1.trans (huy.trans b2)
  exact (cap_lift hu hh (by linarith) k1 k3 k2 x z).trans hcap

/-- The center of the low data: `Im m₀` is within `η` of the bounds on `Im m`. -/
private lemma liftLate_center {m₀ m : ℂ} {s u ym Yp η : ℝ} (h1 : ym ≤ m.im) (h2 : m.im ≤ Yp)
    (h3 : ‖m₀ - m - (s : ℂ)‖ ≤ 1 / u) (hu : 1 / u ≤ η) : ym - η ≤ m₀.im ∧ m₀.im ≤ Yp + η := by
  have c4 := (Complex.abs_im_le_norm _).trans h3
  rw [Complex.sub_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at c4
  have c5 := abs_le.1 c4
  exact ⟨by linarith [c5.1], by linarith [c5.2]⟩

/-- The empirical error of the low data: the root field on the physical grid is within
`e₀ + 3/u` of `m₀` if it is within `1/u` of the lifted primed field. -/
private lemma liftLate_emp {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hP : P.Host c) {m₀ : ℂ} {u e₀ ei ρ₀ : ℝ} (hu : 0 < u)
    (hfield : ∀ x, ‖P.dat.ν x - P.ν₀ x‖ ≤ 1 / u)
    (hcenter : ‖m₀ - P.m - (P.c : ℂ)‖ ≤ 1 / u) (he : P.e ≤ e₀) (hei : e₀ + 3 / u ≤ ei) :
    EmpErr P.dat m₀ ρ₀ ei := by
  have hN := hP.near
  have e0 : 0 ≤ e₀ := hN.1.trans he
  have key : ∀ x, ‖P.dat.ν x - m₀‖ ≤ e₀ + 3 / u := fun x => by
    have a1 := hfield x
    have a2 := hN.2.2 (fibreSite P.a₀ x)
    have a4 : P.dat.ν x - m₀ = (P.dat.ν x - P.ν₀ x) + (P.ν (fibreSite P.a₀ x) - P.m) -
        (m₀ - P.m - (P.c : ℂ)) := by
      unfold LiftData.ν₀
      ring
    rw [a4]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have a5 : 0 ≤ 1 / u := by positivity
    have a6 : 3 / u = 3 * (1 / u) := by ring
    rw [a6]
    linarith
  have h3 : 0 ≤ 3 / u := by positivity
  have hE := emp_lift (d := P.dat) (add_nonneg e0 h3) key ρ₀
  intro x₀ y₀ R hR
  exact (hE x₀ y₀ R hR).trans (mul_le_mul_of_nonneg_right hei (Nat.cast_nonneg _))

/-! ### The late order of the constants -/

/-- The low data at the entrance, Lemma 21 [lem:warm-lift], with the thresholds after `B`: the
constants `C₀, D, b₀, k, B₀` depend on the residual power, the list of low orders and the ratios of
the partition; the record `cl` and the loss `η` are chosen after `B`. -/
theorem lift_low_late (c : LiftPar) (hc : c.Ok) (low : Finset ℕ) (κm κp : ℝ) (hκ : 0 < κm)
    (hκ' : κm ≤ κp) : ∃ (C₀ D b₀ : ℝ) (k : ℕ), 0 < C₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ,
    B₀ ≤ B → ∀ cl : LegLow, cl.Ok → cl.low = low → cl.κm = κm → cl.κp = κp →
    ∀ η : ℝ, 0 < η → cl.qin + η < 1 → η < min 1 cl.b → η < cl.ym →
      (cl.lifted η).Ok ∧ ∃ u₀ : ℝ,
        ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
          (L : Leg l n Ωs) (l' : ℕ) [NeZero l'] (P : GridSpace (Site l) n Ωs → LiftData l l')
          (part' : CellGrid l') (h e₀ : ℝ), u₀ ≤ L.uSize →
          L.FromWarm c cl (fun Q => Q.Ok c b B D) k P part' h C₀ e₀ → L.Low (cl.lifted η) := by
  obtain ⟨C₀, hC₀, Hex⟩ := lift_exact c hc
  obtain ⟨D, b₀, HA⟩ := liftFor_and (Hex 1 one_pos) (liftFor_and (lift_mass c hc 1 one_pos)
    (liftFor_and (lift_form c hc κm κp hκ hκ') (lift_moment c hc)))
  refine ⟨C₀ + 1 + 2, D, b₀, low.sup id + 61, by linarith, fun b hb => ?_⟩
  obtain ⟨B₀, HB⟩ := HA b hb
  refine ⟨B₀, fun B hB cl hcl hlo hkm hkp η hη h1 h2 h3 => ?_⟩
  refine ⟨liftLate_lifted_ok hcl hη h1 h2 h3, ?_⟩
  choose U hU using HB B hB
  subst hlo hkm hkp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + max 1 cl.B + ∑ j ∈ cl.low, |cl.K j| := ⟨_, rfl⟩
  have hM1 : ∀ j ∈ cl.low, |cl.K j| + 1 ≤ M := fun j hj => by
    have a1 := Finset.single_le_sum (f := fun j => |cl.K j|) (fun i _ => abs_nonneg _) hj
    have a2 := le_max_left 1 cl.B
    rw [hM]; linarith
  have hM2 : max 1 cl.B + 1 ≤ M := by
    have := Finset.sum_nonneg (s := cl.low) (f := fun j => |cl.K j|) fun i _ => abs_nonneg _
    rw [hM]; linarith
  have hM0 : 2 ≤ M := by have := le_max_left 1 cl.B; linarith
  refine ⟨2 + M / η + 4 / c.ym + ∑ j ∈ insert 0 cl.low, |U j|, ?_⟩
  intro l _ n Ωs _ L l' _ P part' h e₀ hu H
  have hSn : 0 ≤ ∑ j ∈ insert 0 cl.low, |U j| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMη : 0 < M / η := by positivity
  have hym : 0 < 4 / c.ym := div_pos (by norm_num) hc.center.1
  have hu2 : 2 ≤ L.uSize := by linarith
  have hu0 : 0 < L.uSize := by linarith
  have huU : ∀ j ∈ insert 0 cl.low, U j ≤ L.uSize := fun j hj => by
    have := Finset.single_le_sum (f := fun j => |U j|) (fun i _ => abs_nonneg _) hj
    linarith [le_abs_self (U j)]
  have hsmall : M * (1 / L.uSize) ≤ η := by
    rw [mul_one_div, div_le_iff₀ hu0, mul_comm]
    rw [← div_le_iff₀ hη]
    linarith
  have hinv : 0 < 1 / L.uSize := by positivity
  have hinvη : 2 * (1 / L.uSize) ≤ η := by nlinarith
  have main : ∀ ω ∈ L.A, ∀ j ∈ insert 0 cl.low, _ := fun ω hω j hj =>
    hU j l l' (P ω) (by rw [(H.same ω hω).1]; exact huU j hj) (H.ok ω hω)
  have hst : ∀ ω ∈ L.A, _ := fun ω hω => liftLate_start H hω
  have hm1 : (1 : ℝ) / L.uSize = L.uSize ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, one_div]
  refine ⟨fun ω hω => ?_, fun ω hω => ?_, fun ω hω x z => ?_, ?_, fun ω hω => ?_, fun ω hω => ?_,
    fun ω hω => ?_, fun ω hω j hj => ?_⟩
  · have hO := (main ω hω 0 (Finset.mem_insert_self _ _)).1
    obtain ⟨e1, e2, -⟩ := hst ω hω
    rw [e1, e2, (H.same ω hω).2.2, (H.start ω hω).2]
    exact hO.mem
  · have hO := (main ω hω 0 (Finset.mem_insert_self _ _)).1.gap
    rw [(hst ω hω).2.2]
    refine fun v => (hO v).trans ?_
    have a1 : (P ω).q₀ + (P ω).u ^ (-(1 : ℝ)) ≤ (cl.lifted η).qin := by
      rw [(H.same ω hω).1, ← hm1]
      simp only [LegLow.lifted]
      linarith [(H.gap ω hω).1]
    have a2 : 0 ≤ (P ω).q₀ + (P ω).u ^ (-(1 : ℝ)) := by
      rw [(H.same ω hω).1, ← hm1]
      linarith [(H.ok ω hω).host.gap_lt.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a2 a1 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · obtain ⟨hO, hms, -⟩ := main ω hω 0 (Finset.mem_insert_self _ _)
    rw [(hst ω hω).2.2]
    have hP : (P ω).u = L.uSize := (H.same ω hω).1
    have hG := hO.decay
    rw [hP] at hG
    refine liftLate_cap (y := c.ym / 4) hu2 (H.ok ω hω).grid.scale.mesh.1.le hC₀ hG
      (by linarith [hc.center.1]) (fun x => (hms x).2.2.1) ?_ H.cap x z
    rw [one_div_div]
    linarith
  · obtain ⟨ω, hω⟩ := H.event
    obtain ⟨c1, c2, c3⟩ := H.center ω hω
    have c4 := liftLate_center (η := η) c1 c2 c3 (by linarith)
    simpa only [LegLow.lifted] using c4
  · have hO := (main ω hω 0 (Finset.mem_insert_self _ _)).1
    rw [(hst ω hω).2.2]
    have hP : (P ω).u = L.uSize := (H.same ω hω).1
    refine liftLate_emp (H.ok ω hω).host hu0 (fun x => ?_) (H.center ω hω).2.2 (H.gap ω hω).2 H.emp
    rw [hm1, ← hP]
    exact hO.field x
  · obtain ⟨-, -, hF, -⟩ := main ω hω 0 (Finset.mem_insert_self _ _)
    rw [(hst ω hω).2.2, H.part ω hω]
    exact (hF part' cl.b cl.B (H.form ω hω).1 ((H.moments ω hω).2 40 (by omega))
      hcl.form.1.le (H.form ω hω).2).1
  · obtain ⟨-, hms, hF, -⟩ := main ω hω 0 (Finset.mem_insert_self _ _)
    rw [(hst ω hω).2.2, H.part ω hω]
    have hG := (hF part' cl.b cl.B (H.form ω hω).1 ((H.moments ω hω).2 40 (by omega))
      hcl.form.1.le (H.form ω hω).2).2
    rw [(H.same ω hω).1] at hG
    have hpos : ∀ f, 0 ≤ (liftCells (P ω).a₀ part').form (P ω).dat.mass f := fun f => by
      unfold CellGrid.form
      refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg ?_ (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
      · obtain ⟨m1, m2, -⟩ := hms a
        have m3 := (abs_le.1 m2).1
        rw [(H.same ω hω).1, ← hm1] at m3
        have m4 : 1 / L.uSize ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hu2
        nlinarith
      · split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    intro f
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (hpos f)) (hG f).1,
      (hG f).2.trans (mul_le_mul_of_nonneg_right ?_ (hpos f))⟩
    · simp only [LegLow.lifted]
      have := min_le_left 1 cl.b
      nlinarith
    · simp only [LegLow.lifted]
      nlinarith
  · obtain ⟨-, -, -, hJ⟩ := main ω hω j (Finset.mem_insert_of_mem hj)
    rw [(hst ω hω).2.2]
    have hj' : j ≤ cl.low.sup id := Finset.le_sup (f := id) hj
    have a1 := hJ ((H.moments ω hω).2 (j + 21) (by omega))
    have a2 := (H.moments ω hω).1 j hj
    rw [(H.same ω hω).1] at a1
    refine a1.trans ?_
    simp only [LegLow.lifted]
    have a3 := hM1 j hj
    have a4 := le_abs_self (cl.K j)
    nlinarith

/-- The high data (15.1) [eq:F35] at the entrance, with the thresholds after `B`: the constants
`D, b₀, B₀` depend on the residual power and the ratios of the partition; the order `k`, its
constant and the record `cl` are chosen after `B`. -/
theorem lift_high_late (c : LiftPar) (hc : c.Ok) (κm κp : ℝ) (hκ : 0 < κm) (hκ' : κm ≤ κp) :
    ∃ D b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ cl : LegLow, cl.Ok →
    cl.κm = κm → cl.κp = κp → ∀ (k : ℕ) (Ck : ℝ), 0 ≤ Ck →
      ∃ u₀ : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (l' : ℕ) [NeZero l']
        (P : GridSpace (Site l) n Ωs → LiftData l l') (part' : CellGrid l') (h C₀ e₀ : ℝ),
        u₀ ≤ L.uSize →
        L.FromWarm c cl (fun Q => Q.Ok c b B D) (4 * k + 40) P part' h C₀ e₀ →
        (∀ ω ∈ L.A, EntranceHigh (P ω).dat' k Ck part') → L.High k (Ck + 1) := by
  obtain ⟨D, b₀, HA⟩ := lift_highData c hc κm κp hκ hκ'
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, HB⟩ := HA b hb
  refine ⟨B₀, fun B hB cl _ hkm hkp k Ck hCk => ?_⟩
  subst hkm hkp
  obtain ⟨u₀, HU⟩ := HB B hB k
  refine ⟨max u₀ (Ck + 1), ?_⟩
  intro l _ n Ωs _ L l' _ P part' h C₀ e₀ hu H hH ω hω
  have h1 := HU l l' (P ω) (by rw [(H.same ω hω).1]; exact (le_max_left _ _).trans hu) (H.ok ω hω)
    part' Ck (H.form ω hω).1 ((H.moments ω hω).2 _ le_rfl) hCk (hH ω hω)
  rw [(liftLate_start H hω).2.2, H.part ω hω]
  refine liftLate_high_mono ?_ h1
  rw [(H.same ω hω).1]
  have hu1 : Ck + 1 ≤ L.uSize := (le_max_right _ _).trans hu
  have hu0 : 0 < L.uSize := by linarith
  have : (Ck + 1) * (1 / L.uSize) ≤ 1 := by
    rw [mul_one_div, div_le_one hu0]; exact hu1
  linarith

/-- The low data at the entrance on the direct mesh of §23.1 [sub:warm-lift-1], with the thresholds
after `C₀`: the entries and `1/y` are bounded by a power of `u` that depends on the residual power
only. -/
theorem direct_low_late (c : LiftPar) (hc : c.Ok) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ cl : LegLow, cl.Ok →
    ∀ η : ℝ, 0 < η → cl.qin + η < 1 → η < min 1 cl.b → η < cl.ym →
      (cl.lifted η).Ok ∧ ∃ u₀ : ℝ,
        ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
          (L : Leg l n Ωs) (P : GridSpace (Site l) n Ωs → LiftData l l) (part' : CellGrid l)
          (h e₀ : ℝ) (k : ℕ), u₀ ≤ L.uSize →
          L.FromWarm c cl (fun Q => Q.Direct c) k P part' h C₀ e₀ → L.Low (cl.lifted η) := by
  obtain ⟨C₀, u₁, hC₀, HO⟩ := direct_out c hc
  refine ⟨C₀ + 1 + 2, by linarith, fun cl hcl η hη h1 h2 h3 => ?_⟩
  refine ⟨liftLate_lifted_ok hcl hη h1 h2 h3, 2 + |u₁| + 1 / η + 2 / c.ym, ?_⟩
  intro l _ n Ωs _ L P part' h e₀ k hu H
  have hκ := hcl.part
  have hym := hc.center.1
  have p1 : 0 < 1 / η := by positivity
  have p2 : 0 < 2 / c.ym := by positivity
  have p3 := abs_nonneg u₁
  have p4 := le_abs_self u₁
  have hu2 : 2 ≤ L.uSize := by linarith
  have hu0 : 0 < L.uSize := by linarith
  have hinvη : 1 / L.uSize ≤ η := by
    rw [div_le_iff₀ hu0]
    have : 1 / η ≤ L.uSize := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  have hm1 : (1 : ℝ) / L.uSize = L.uSize ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have main : ∀ ω ∈ L.A, _ := fun ω hω =>
    HO l (P ω) (by rw [(H.same ω hω).1]; linarith) (H.ok ω hω)
  have hst : ∀ ω ∈ L.A, _ := fun ω hω => liftLate_start H hω
  have hpart : ∀ ω ∈ L.A, L.part = part' := fun ω hω => by
    have hD := H.ok ω hω
    rw [H.part ω hω]
    exact (warm_direct (P ω) hD.scale.mesh.1 hD.same.1 hD.same.2.1 hD.same.2.2.1
      hD.same.2.2.2).2.2.2 part'
  refine ⟨fun ω hω => ?_, fun ω hω => ?_, fun ω hω x z => ?_, ?_, fun ω hω => ?_,
    fun ω hω => ?_, fun ω hω => ?_, fun ω hω j hj => ?_⟩
  · obtain ⟨e1, e2, -⟩ := hst ω hω
    rw [e1, e2, (H.same ω hω).2.2, (H.start ω hω).2]
    exact ((main ω hω).1 1).mem
  · have hO := ((main ω hω).1 1).gap
    rw [(hst ω hω).2.2]
    refine fun v => (hO v).trans ?_
    have a1 : (P ω).q₀ + (P ω).u ^ (-(1 : ℝ)) ≤ (cl.lifted η).qin := by
      rw [(H.same ω hω).1, ← hm1]
      simp only [LegLow.lifted]
      linarith [(H.gap ω hω).1]
    have a2 : 0 ≤ (P ω).q₀ + (P ω).u ^ (-(1 : ℝ)) := by
      rw [(H.same ω hω).1, ← hm1]
      have : 0 ≤ 1 / L.uSize := by positivity
      linarith [(H.ok ω hω).host.gap_lt.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a2 a1 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · obtain ⟨hO, -, -, hms⟩ := main ω hω
    rw [(hst ω hω).2.2]
    have hP : (P ω).u = L.uSize := (H.same ω hω).1
    have hG := (hO 1).decay
    rw [hP] at hG
    refine liftLate_cap (y := c.ym / 2) hu2 (H.ok ω hω).scale.mesh.1.le hC₀ hG
      (by linarith) (fun x => (hms x).2.1) ?_ H.cap x z
    rw [one_div_div]
    linarith
  · obtain ⟨ω, hω⟩ := H.event
    obtain ⟨c1, c2, c3⟩ := H.center ω hω
    have c4 := liftLate_center (η := η) c1 c2 c3 hinvη
    simpa only [LegLow.lifted] using c4
  · have hO := (main ω hω).1 1
    rw [(hst ω hω).2.2]
    have hP : (P ω).u = L.uSize := (H.same ω hω).1
    refine liftLate_emp (H.ok ω hω).host hu0 (fun x => ?_) (H.center ω hω).2.2 (H.gap ω hω).2 H.emp
    rw [hm1, ← hP]
    exact hO.field x
  · rw [(hst ω hω).2.2, hpart ω hω, (main ω hω).2.1]
    have hE : 0 ≤ ellOf (P ω).dat' := by unfold ellOf; positivity
    exact liftLate_comparable_mono (κ₃ := cl.κm / 2) (κ₄ := 2 * cl.κp) hE (by linarith [hκ.1])
      (by linarith [hκ.1, hκ.2]) (H.form ω hω).1
  · rw [(hst ω hω).2.2, hpart ω hω, (main ω hω).2.1]
    have hP : 0 < (P ω).u := by rw [(H.same ω hω).1]; exact hu0
    have hmass : ∀ a, 0 ≤ (P ω).dat'.mass a := fun a => by
      unfold LiftData.dat'
      exact liftLate_mass_nonneg _ _ hP _ a
    have hpos : ∀ f, 0 ≤ part'.form (P ω).dat'.mass f := fun f => by
      unfold CellGrid.form
      refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hmass a) (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    intro f
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (hpos f)) ((H.form ω hω).2 f).1,
      ((H.form ω hω).2 f).2.trans (mul_le_mul_of_nonneg_right ?_ (hpos f))⟩
    · simp only [LegLow.lifted]
      linarith [min_le_right 1 cl.b]
    · simp only [LegLow.lifted]
      linarith [le_max_right 1 cl.B]
  · rw [(hst ω hω).2.2, (main ω hω).2.1]
    simp only [LegLow.lifted]
    linarith [(H.moments ω hω).1 j hj]

/-- The premise of the lift is monotone in the accuracy: the event (23.4) [eq:G43] at a larger power
`D` contains the one at a smaller power, so one accuracy serves the root, the low data and all high
orders. -/
theorem liftOk_mono {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B D D' : ℝ} (hu : 1 ≤ P.u) (hD : D ≤ D') (h : P.Ok c b B D') : P.Ok c b B D := by
  have hε : P.u ^ (-D') ≤ P.u ^ (-D) := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  exact ⟨h.grid, ⟨h.close.form, h.close.form', ⟨fun x => (h.close.entries.diag x).trans hε,
    fun x y => (h.close.entries.im x y).trans hε,
    fun x y hxy => (h.close.entries.off x y hxy).trans hε⟩⟩, h.host⟩

end AndersonEdge
