module

public import AndersonEdge.Common.State
public import AndersonEdge.Common.LegRun
public import AndersonEdge.Common.Orders
public import AndersonEdge.Restart.Record

/-!
# The last interval with the marks

§25.7 [sub:common-path-7], the last paragraph, and §22.3 [sub:restart-5]: a real correction and
point strengths at the node `i`, and the continuation to `T` for one fixed real `z`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The real correction `Δ` and the point strengths `D` of §22 [sec:restart] at the node `i`, known
in the enlarged past of `i`: `Δ` has counting second norm at most `he^{−3P/2}` on every tile of
pitch at least `4/h`, `0 ≤ D ≤ e^{−P}`, and two points of `D` are at scaled distance more than
one. -/
structure MarkData (h P : ℝ) (im : ℕ) (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) : Prop where
  /-- Functions of the enlarged past of `i`. -/
  meas : Measurable[gridPast im] Δ ∧ Measurable[gridPast im] D
  /-- The correction on the tiles. -/
  corr : ∃ (κp : ℝ) (cg : CellGrid l), cg.Comparable 4 κp (1 / h) ∧ ∀ ω I,
    Real.sqrt (∑ x with cg.cell x = I, Δ ω x ^ 2) ≤ h * Real.exp (-(3 / 2 * P))
  /-- The strengths. -/
  point : ∀ ω x, 0 ≤ D ω x ∧ D ω x ≤ Real.exp (-P)
  /-- The points are apart. -/
  apart : ∀ ω x y, D ω x ≠ 0 → D ω y ≠ 0 → h * torusDist x y ≤ 1 → x = y

/-- The operator `H_s^z = A + diag(Δ) + zD` of Proposition 22 [pr:common] without the native
potential. -/
def markOp (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (z : ℝ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℂ :=
  Anderson2D.hopping l + diagonal fun x => ((Δ ω x + z * D ω x : ℝ) : ℂ)

/-! ### Sizes -/

section Sizes

/-- The sizes of §25.7 [sub:common-path-7] for all small `ε`: `1`, `log u` and `i = T/log u` are
small against `T`, `T` is small against `u`, and `60 log u ≤ i`. -/
private lemma markRun_sizes (δ : ℝ) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℕ) (u h E : ℝ),
    NatScale ε l u h E (upT u) → 3 ≤ u ∧ 1 ≤ Real.log u ∧ 1 ≤ δ * upT u ∧
      Real.log u ≤ δ * upT u ∧ 60 * Real.log u ≤ markT u ∧ markT u ≤ δ * upT u ∧
      upT u ≤ δ * u ∧ 1 / u ≤ δ := by
  obtain ⟨ε, h0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ 1 / 3 ∧ ε ≤ 1 / 12 ^ 10 ∧
      ε ≤ 1 / Real.exp (1 / δ) := by
    refine ⟨min (min δ (1 / 3)) (min (1 / 12 ^ 10) (1 / Real.exp (1 / δ))), by positivity,
      ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨ε, h0, fun l u h E hs => ?_⟩
  have big : ∀ {a : ℝ}, 0 < a → ε ≤ 1 / a → a ≤ u := fun {a} ha he =>
    ((le_one_div ha h0).2 he).trans hs.large
  have hu3 : 3 ≤ u := big (by norm_num) e2
  have hu12 : (12 : ℝ) ^ 10 ≤ u := big (by norm_num) e3
  have huδ : Real.exp (1 / δ) ≤ u := big (Real.exp_pos _) e4
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hΛδ : 1 / δ ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 huδ
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hlog : Real.log u ≤ δ * upT u :=
    hs.log_small.trans (mul_le_mul_of_nonneg_right e1 hT0)
  have hsq : 60 * Real.log u ^ 2 ≤ upT u := by
    have h1 := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 0.4 by norm_num)
    have h2 : (12 : ℝ) ≤ u ^ (0.1 : ℝ) := by
      calc (12 : ℝ) = ((12 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hu12 (by norm_num)
    have h3 : (u ^ (0.4 : ℝ)) ^ 2 = u ^ (0.8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    have h4 : u ^ (0.9 : ℝ) = u ^ (0.8 : ℝ) * u ^ (0.1 : ℝ) := by
      rw [← Real.rpow_add hu0]; norm_num
    have h5 : 0 < u ^ (0.8 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have h6 : Real.log u ^ 2 ≤ (u ^ (0.4 : ℝ) / 0.4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    rw [div_pow, h3] at h6
    unfold upT
    rw [h4]
    have h7 : u ^ (0.8 : ℝ) * 12 ≤ u ^ (0.8 : ℝ) * u ^ (0.1 : ℝ) :=
      mul_le_mul_of_nonneg_left h2 h5.le
    have h8 : u ^ (0.8 : ℝ) / 0.4 ^ 2 = 6.25 * u ^ (0.8 : ℝ) := by
      rw [div_eq_iff (by norm_num)]; ring
    rw [h8] at h6
    linarith
  have hΛ0 : 0 < Real.log u := by linarith
  refine ⟨hu3, hΛ, hΛ.trans hlog, hlog, ?_, ?_, ?_, ?_⟩
  · unfold markT
    rw [le_div_iff₀ hΛ0]
    linarith [sq (Real.log u)]
  · unfold markT
    rw [div_le_iff₀ hΛ0]
    have h1 : 1 ≤ δ * Real.log u := by rwa [div_le_iff₀' hδ] at hΛδ
    calc upT u = upT u * 1 := (mul_one _).symm
      _ ≤ upT u * (δ * Real.log u) := mul_le_mul_of_nonneg_left h1 hT0
      _ = _ := by ring
  · exact hs.clock.trans (mul_le_mul_of_nonneg_right e1 hu0.le)
  · exact ((one_div_le h0 hu0).1 hs.large).trans e1

/-- `e^{−T/100} ≤ 100δ` if `1 ≤ δT`. -/
private lemma markRun_exp_small {δ T : ℝ} (hT : 0 < T) (h : 1 ≤ δ * T) :
    Real.exp (-(T / 100)) ≤ 100 * δ := by
  have h1 := Real.add_one_le_exp (T / 100)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hδ : 0 < δ := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hT.le
    linarith
  nlinarith

/-- The deviation of (24.2) [eq:G60] up to the elapsed time `T ≥ 1` is at most `4T√δ`, if
`1/u ≤ δ`. -/
private lemma markRun_dev {u T s δ : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hsT : s ≤ T)
    (hδ : 1 / u ≤ δ) : legDev u T s ≤ 4 * T * Real.sqrt δ := by
  have h1 : Real.sqrt ((1 + s) * T / u) ≤ 2 * T * Real.sqrt δ := by
    rw [show 2 * T * Real.sqrt δ = Real.sqrt ((2 * T) ^ 2 * δ) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by nlinarith) hδ (one_div_pos.2 hu).le (sq_nonneg _)
  have h2 : (1 + s) / Real.sqrt u ≤ 2 * T * Real.sqrt δ := by
    rw [div_eq_mul_one_div, show 1 / Real.sqrt u = Real.sqrt (1 / u) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hδ) (Real.sqrt_nonneg _) (by linarith)
  unfold legDev
  linarith

end Sizes

/-! ### The marks -/

section Marks

open Packet (latBox)

omit [NeZero l] in
/-- Two points of a window of `m` consecutive points are at cyclic distance at most `m`. -/
private lemma markRun_cyc (a : ZMod l) {i j m : ℕ} (hi : i < m) (hj : j < m) :
    cyclicDist (a + (i : ZMod l)) (a + (j : ZMod l)) ≤ m := by
  have key : ∀ {i j : ℕ}, i < m → j ≤ i →
      ((a + (i : ZMod l)) - (a + (j : ZMod l))).val ≤ m := by
    intro i j hi hji
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hji, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  rcases le_total j i with h | h
  · exact (min_le_left _ _).trans (key hi h)
  · exact (min_le_right _ _).trans (key hj h)

omit [NeZero l] in
/-- Two sites of a square of side `m` are at distance at most `m`. -/
private lemma markRun_box {x y z : Site l} {m : ℕ} (hy : y ∈ latBox x m m)
    (hz : z ∈ latBox x m m) : torusDist y z ≤ m := by
  unfold latBox at hy hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi hj
  exact max_le (markRun_cyc x.1 hi.1 hj.1) (markRun_cyc x.2 hi.2 hj.2)

/-- The size of the points: `|z|e^{−P} ≤ e^{−7P/8}`. -/
private lemma markRun_point {h P z : ℝ} {im : ℕ} {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hM : MarkData h P im Δ D) (hz : |z| ≤ Real.exp (P / 8)) (ω : GridSpace (Site l) n Ωs)
    (x : Site l) : |z * D ω x| ≤ Real.exp (-(7 / 8 * P)) := by
  obtain ⟨h0, h1⟩ := hM.point ω x
  rw [abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul hz h1 h0 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

/-- The mass of the marks on a square of scaled side at most one, §22.3 [sub:restart-5]:
`Δ + zD` has mass at most `e^{−13P/16}`. -/
private lemma markRun_mass : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (h P z : ℝ) (im : ℕ)
    (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs), 0 < h → h ≤ 1 →
    C ≤ P → MarkData h P im Δ D → |z| ≤ Real.exp (P / 8) →
      UnitMass h (fun x => ((Δ ω x + z * D ω x : ℝ) : ℂ)) (Real.exp (-(13 / 16 * P))) := by
  obtain ⟨C, hC, H⟩ := marks_mass
  refine ⟨16 * C, by linarith, ?_⟩
  intro l n _ Ωs _ h P z im Δ D ω hh hh1 hP hM hz x m hm hml hhm
  obtain ⟨κp, cg, hcg, hΔ⟩ := hM.corr
  have h1 : ∑ y ∈ latBox x m m, ‖((Δ ω y : ℝ) : ℂ)‖ ≤ C * Real.exp (-(3 / 2 * P)) := by
    have := H l h κp (Real.exp (-(3 / 2 * P))) 0 cg (fun x => ((Δ ω x : ℝ) : ℂ)) (fun _ => 0) 0
      hh hh1 (Real.exp_pos _).le le_rfl hcg (fun I => by
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hΔ ω I)
      (fun x => by rw [norm_zero]) (fun x y hx => absurd rfl hx) x m hm hml hhm
    simpa only [mul_zero, add_zero] using this
  have h2 : ∑ y ∈ latBox x m m, |z * D ω y| ≤ Real.exp (-(7 / 8 * P)) := by
    by_cases hD : ∃ y ∈ latBox x m m, D ω y ≠ 0
    · obtain ⟨y, hy, hy0⟩ := hD
      rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_]
      · exact markRun_point hM hz ω y
      · by_contra h0
        have h3 : D ω y' ≠ 0 := fun h4 => h0 (by rw [h4, mul_zero, abs_zero])
        refine hne (hM.apart ω y' y h3 hy0 (le_trans ?_ hhm))
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast markRun_box hy' hy) hh.le
    · push Not at hD
      rw [Finset.sum_eq_zero fun y hy => by rw [hD y hy, mul_zero, abs_zero]]
      exact (Real.exp_pos _).le
  have h3 : C * Real.exp (-(3 / 2 * P)) ≤ Real.exp (-(7 / 8 * P)) := by
    have h4 : C ≤ Real.exp (5 / 8 * P) := by
      have := Real.add_one_le_exp (5 / 8 * P)
      linarith
    calc C * Real.exp (-(3 / 2 * P)) ≤ Real.exp (5 / 8 * P) * Real.exp (-(3 / 2 * P)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h5 : 2 * Real.exp (-(7 / 8 * P)) ≤ Real.exp (-(13 / 16 * P)) := by
    have h6 : 2 ≤ Real.exp (1 / 16 * P) := by
      have := Real.add_one_le_exp (1 / 16 * P)
      linarith
    calc 2 * Real.exp (-(7 / 8 * P)) ≤ Real.exp (1 / 16 * P) * Real.exp (-(7 / 8 * P)) :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc ∑ y ∈ latBox x m m, ‖((Δ ω y + z * D ω y : ℝ) : ℂ)‖
      ≤ ∑ y ∈ latBox x m m, (‖((Δ ω y : ℝ) : ℂ)‖ + |z * D ω y|) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Complex.norm_real, Complex.norm_real]
        exact norm_add_le _ _
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ _ := by linarith

/-- The correction has entries at most one. -/
private lemma markRun_corr {h P : ℝ} {im : ℕ} {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hh : 0 < h ∧ h ≤ 1) (hP : 0 ≤ P) (hM : MarkData h P im Δ D) (ω : GridSpace (Site l) n Ωs)
    (x : Site l) : |Δ ω x| ≤ 1 := by
  obtain ⟨κp, cg, -, hΔ⟩ := hM.corr
  have h1 : Δ ω x ^ 2 ≤ ∑ y with cg.cell y = cg.cell x, Δ ω y ^ 2 :=
    Finset.single_le_sum (f := fun y => Δ ω y ^ 2) (fun y _ => sq_nonneg _) (by simp)
  refine ((Real.abs_le_sqrt h1).trans (hΔ ω _)).trans ?_
  exact (mul_le_mul hh.2 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
    zero_le_one).trans_eq (one_mul 1)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The operator with the marks is real symmetric. -/
private lemma markRun_real (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (z : ℝ)
    (ω : GridSpace (Site l) n Ωs) : RealSym (markOp Δ D z ω) := by
  have hA : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  unfold markOp
  refine ⟨hA.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal _)), fun x y => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hA.2, zero_add]
  by_cases hxy : x = y
  · rw [hxy, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ hxy, Complex.zero_im]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The crude bound of the operator with marks of entries at most two, for `l ≥ 3`. -/
private lemma markRun_norm {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ} {z : ℝ}
    {ω : GridSpace (Site l) n Ωs} (hl : (3 : ℝ) ≤ l) (hU : ∀ x, |Δ ω x + z * D ω x| ≤ 2) :
    OpNormLe (markOp Δ D z ω) (((l : ℝ) ^ 2) ^ (1 : ℝ)) := by
  have hA : OpNormLe (Anderson2D.hopping l) 4 := Stage.BorelJoinStep_hopping
  intro v
  have h1 : ∀ x, ‖(markOp Δ D z ω *ᵥ v) x‖ ^ 2 ≤
      2 * ‖(Anderson2D.hopping l *ᵥ v) x‖ ^ 2 + 8 * ‖v x‖ ^ 2 := fun x => by
    have e : (markOp Δ D z ω *ᵥ v) x =
        (Anderson2D.hopping l *ᵥ v) x + ((Δ ω x + z * D ω x : ℝ) : ℂ) * v x := by
      unfold markOp
      rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
    have h2 : ‖((Δ ω x + z * D ω x : ℝ) : ℂ) * v x‖ ≤ 2 * ‖v x‖ := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hU x) (norm_nonneg _)
    rw [e]
    have h3 := (norm_add_le ((Anderson2D.hopping l *ᵥ v) x)
      (((Δ ω x + z * D ω x : ℝ) : ℂ) * v x)).trans (add_le_add le_rfl h2)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖(Anderson2D.hopping l *ᵥ v) x‖ - 2 * ‖v x‖)]
  have h5 : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : (40 : ℝ) ≤ (((l : ℝ) ^ 2) ^ (1 : ℝ)) ^ 2 := by
    rw [Real.rpow_one]
    have h7 : (9 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    nlinarith
  calc ∑ x, ‖(markOp Δ D z ω *ᵥ v) x‖ ^ 2
      ≤ ∑ x, (2 * ‖(Anderson2D.hopping l *ᵥ v) x‖ ^ 2 + 8 * ‖v x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = (2 * ∑ x, ‖(Anderson2D.hopping l *ᵥ v) x‖ ^ 2) + (8 * ∑ x, ‖v x‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 40 * ∑ x, ‖v x‖ ^ 2 := by linarith [hA v]
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 h5

end Marks

/-! ### The states at the node `i` -/

section States

omit [NeZero l] in
/-- Comparability of the arcs of a partition is monotone in the two comparison constants. -/
private lemma markRun_arc {k : ℕ} {cz : ZMod l → Fin k} {κm κp κm' κp' ℓ : ℝ}
    (H : ArcComparable cz κm κp ℓ) (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (hℓ : 0 ≤ ℓ) :
    ArcComparable cz κm' κp' ℓ := fun i => by
  obtain ⟨a, len, a1, a2, a3, a4, a5⟩ := H i
  exact ⟨a, len, a1, a2, a3, a4.imp (fun h => (mul_le_mul_of_nonneg_right h1 hℓ).trans h) id,
    a5.trans (mul_le_mul_of_nonneg_right h2 hℓ)⟩

/-- A partition with sides in `[ℓ/2, 2ℓ]` has sides in `[ℓ/4, 4ℓ]`. -/
private lemma markRun_comparable {G : CellGrid l} {d : RespData l}
    (H : G.Comparable (1 / 2) 2 (ellOf d)) : G.Comparable (1 / 4) 4 (ellOf d) := by
  have hℓ : 0 ≤ ellOf d := by unfold ellOf; positivity
  exact ⟨markRun_arc H.1 (by norm_num) (by norm_num) hℓ,
    markRun_arc H.2 (by norm_num) (by norm_num) hℓ⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The size and the variance of the state at a node do not depend on the operator. -/
private lemma markRun_node (g : GridNodes n) (u E : ℝ) (n₀ : ℕ) (H : Matrix (Site l) (Site l) ℂ)
    (k : ℕ) (ω : GridSpace (Site l) n Ωs) : (nodeSt g u E n₀ H k ω).m = u ∧
      (nodeSt g u E n₀ H k ω).β = remVar (1 / u) (gridTime g k) := by
  unfold nodeSt nodePt stateData'
  exact ⟨one_div_one_div u, by simp only⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The length `ℓ = ue^{s/2}` of the state at a node. -/
private lemma markRun_ell {g : GridNodes n} {u E : ℝ} (hu : 0 < u) {n₀ : ℕ}
    {H : Matrix (Site l) (Site l) ℂ} {k : ℕ} {ω : GridSpace (Site l) n Ωs} :
    ellOf (nodeSt g u E n₀ H k ω) = ellAt u (gridTime g k) := by
  obtain ⟨h1, h2⟩ := markRun_node g u E n₀ H k ω
  have h0 : 0 < ellAt u (gridTime g k) := by unfold ellAt; positivity
  have h3 : (nodeSt g u E n₀ H k ω).h = (ellAt u (gridTime g k) ^ 2)⁻¹ := by
    unfold RespData.h ellAt
    rw [h1, h2, mul_pow, ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * (gridTime g k / 2) = gridTime g k by push_cast; ring]
    unfold remVar
    rw [Real.exp_neg]
    field_simp
  unfold ellOf
  rw [h3, Real.sqrt_inv, Real.sqrt_sq h0.le, one_div, inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The masses of the state at a node are nonnegative. -/
private lemma markRun_mass_nonneg {g : GridNodes n} {u E : ℝ} (hu : 0 < u) {n₀ : ℕ}
    {H : Matrix (Site l) (Site l) ℂ} {k : ℕ} {ω : GridSpace (Site l) n Ωs} (x : Site l) :
    0 ≤ (nodeSt g u E n₀ H k ω).mass x := by
  obtain ⟨h1, h2⟩ := markRun_node g u E n₀ H k ω
  unfold RespData.mass RespData.h
  rw [h1, h2]
  unfold remVar
  positivity

/-- Weighted norms with nonnegative weights are nonnegative. -/
private lemma markRun_wNorm (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    0 ≤ wNorm p c x := by
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The high data at the order `k ≤ k_i` with the constant `|K₀| + max(C_h, 0)`, (B) [eq:regular]:
the moments are interpolated between the orders `0` and `2k_i`. -/
private lemma markRun_lower {d : RespData l} {O : LegOut} {q ρ₀ Ch e b : ℝ} {low : Finset ℕ}
    {k ki : ℕ} {m₀ : ℂ} (hc : ∀ x, 0 ≤ d.mass x) (h0 : 0 ∈ low) (hk : k ≤ ki)
    (h : StateGood ⟨O, q, ρ₀, low, ki, Ch⟩ m₀ e b d) :
    StateGood ⟨O, q, ρ₀, low, k, |O.K 0| + max Ch 0⟩ m₀ e b d := by
  have c1 : Ch ≤ |O.K 0| + max Ch 0 := by linarith [abs_nonneg (O.K 0), le_max_left Ch 0]
  have c2 : 0 ≤ |O.K 0| + max Ch 0 := add_nonneg (abs_nonneg _) (le_max_right _ _)
  refine ⟨h.gap, h.emp, h.form, h.cells, h.moments, fun G hG => ⟨?_, ?_⟩, ?_, h.cap⟩
  · have h1 := moment_between hc (Nat.mul_le_mul_left 2 hk)
    have h2 := h.moments 0 h0
    have h3 := (h.high G hG).1
    dsimp only at h2 h3 ⊢
    linarith [le_abs_self (O.K 0), le_max_left Ch 0]
  · refine cellWeighted_anti hc hk c2 fun S hS I x => ((h.high G hG).2 S hS I x).trans ?_
    exact mul_le_mul_of_nonneg_right c1 (markRun_wNorm _ hc _)
  · exact fun S hS x => (h.global S hS x).trans
      (mul_le_mul_of_nonneg_right c1 (markRun_wNorm _ hc _))

/-- (A) [eq:gap] and (B) [eq:regular] weaken as the empirical error and the logarithm of the entries
grow. -/
private lemma markRun_mono {p : GoodPar} {m₀ : ℂ} {e e' b b' : ℝ} {d : RespData l}
    (h : StateGood p m₀ e b d) (he : e ≤ e') (hb : b ≤ b') : StateGood p m₀ e' b' d :=
  { h with
    emp := fun x₀ y₀ R hR => (h.emp x₀ y₀ R hR).trans
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    cap := fun x z => (h.cap x z).trans hb }

/-- The native state at `i`, §22.3 [sub:restart-5]: the entries of `ν` are at most `e^i` and
`y ≥ e^{−i}`, and the kernel has the decay (22.7) [eq:G40] with the parameter `C(1 + 2i + 4 log u)`,
from the form bound of the native potential with the constant `u³`. -/
private lemma markRun_native : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (u h E i b : ℝ) (g : GridNodes n) (n₀ im : ℕ)
    (ω : GridSpace (Site l) n Ωs), RestartScale l u h E → 0 ≤ i → physTime g h im = i → b ≤ i →
    LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) (nativeX g (1 / u) n₀ im ω) →
    nodePt g u n₀ im ω ∈ rootDomain' (Anderson2D.hopping l) E (1 / u) →
    (∀ x z, Real.log (2 + (‖(nodeSt g u E n₀ (Anderson2D.hopping l) im ω).G x z‖ +
      1 / (nodeSt g u E n₀ (Anderson2D.hopping l) im ω).y x)) ≤ b) →
      (∀ x, Real.exp (-i) ≤ (nodeSt g u E n₀ (Anderson2D.hopping l) im ω).y x) ∧
      ExpKernel h (C * (1 + 2 * i + 4 * Real.log u))
        (nodeSt g u E n₀ (Anderson2D.hopping l) im ω).G := by
  obtain ⟨C, hC, H⟩ := restart_decay_native
  refine ⟨C, hC, ?_⟩
  intro l n _ Ωs _ u h E i b g n₀ im ω hs hi him hb hloc hroot hcap
  have hu0 : 0 < u := by linarith [hs.size]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = rootField' (Anderson2D.hopping l) E (1 / u) (nodePt g u n₀ im ω) :=
    ⟨_, rfl⟩
  have hpos : IsPositiveRoot (respHam (nativeX g (1 / u) n₀ im ω)) E
      (remVar (1 / u) (gridTime g im)) ν := by
    rw [hν]
    unfold rootField'
    rw [dite_eq_left hroot]
    exact hroot.choose_spec.choose_spec.1
  have hG : (nodeSt g u E n₀ (Anderson2D.hopping l) im ω).G =
      (fieldPencil (respHam (nativeX g (1 / u) n₀ im ω)) E (remVar (1 / u) (gridTime g im))
        ν)⁻¹ := by
    rw [hν]
    unfold nodeSt stateData' stateG' respHam' respHam nodePt
    simp only
  have hy : ∀ x, (nodeSt g u E n₀ (Anderson2D.hopping l) im ω).y x = (ν x).im := fun x => by
    rw [hν]
    unfold RespData.y nodeSt stateData'
    simp only
  have hbd : ∀ x, ‖(nodeSt g u E n₀ (Anderson2D.hopping l) im ω).G x x‖ ≤ Real.exp i ∧
      1 / (ν x).im ≤ Real.exp i := fun x => by
    have h1 := hcap x x
    have h2 := one_div_pos.2 (hpos.2.2 x)
    rw [hy] at h1
    have h3 := norm_nonneg ((nodeSt g u E n₀ (Anderson2D.hopping l) im ω).G x x)
    have h4 := (Real.log_le_iff_le_exp (by linarith)).1 (h1.trans hb)
    constructor <;> linarith
  have hlow : ∀ x, Real.exp (-i) ≤ (ν x).im := fun x => by
    have h1 := (div_le_iff₀ (hpos.2.2 x)).1 (hbd x).2
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm]
    exact h1
  have hre : ∀ x, |(ν x).re| ≤ Real.exp i := fun x => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hpos.2.1 x, ← hG]
    exact (hbd x).1
  have hβ : remVar (1 / u) (gridTime g im) = h ^ 2 * Real.exp (-i) / u := by
    have e : -gridTime g im = 2 * Real.log h + -i := by
      rw [← him]; unfold physTime; ring
    unfold remVar
    rw [e, Real.exp_add, two_mul, Real.exp_add, Real.exp_log hs.mesh.1]
    ring
  have hβ1 : remVar (1 / u) (gridTime g im) ≤ h ^ 2 := by
    rw [hβ, div_le_iff₀ hu0]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.2 (by linarith)).trans hs.size)
      (sq_nonneg _)
  have hK := H l u h E (u ^ (3 : ℝ)) (remVar (1 / u) (gridTime g im)) i i
    (nativeX g (1 / u) n₀ im ω) ν hs (Real.one_le_rpow hs.size (by norm_num)) hi hi hβ.ge hβ1
    hloc.full hre hlow
  rw [Real.log_rpow hu0, show 1 + i + i + Real.log u + 3 * Real.log u =
    1 + 2 * i + 4 * Real.log u by ring, ← hG] at hK
  exact ⟨fun x => (hlow x).trans_eq (hy x).symm, hK.2⟩

end States

section Entrance

/-- The low data of the native state at `i`, with the constants of the conclusions at `i`. -/
def markRun_low₀ (O : LegOut) (ρ₀ Clab : ℝ) (low : Finset ℕ) : LegLow where
  qin := 3 / 4
  ρ₀ := ρ₀
  b := O.bf
  B := O.Bf
  κm := 1 / 2
  κp := 2
  ym := 1 / 32
  Yp := 2
  Clab := Clab
  aH := 1
  low := low
  K := O.K

/-- The low data of the marked state at `i`, §22.3 [sub:restart-5]: the form constants change by a
factor two and the moments by one. -/
def markRun_low₁ (O : LegOut) (ρ₀ Clab : ℝ) (low : Finset ℕ) : LegLow where
  qin := 25 / 32
  ρ₀ := ρ₀
  b := O.bf / 2
  B := 2 * O.Bf
  κm := 1 / 2
  κp := 2
  ym := 1 / 32
  Yp := 2
  Clab := Clab
  aH := 1
  low := low
  K := fun j => O.K j + 1

/-- The two lists of constants are in the ranges of Proposition 17 [pr:continuation]. -/
private lemma markRun_low_ok {O : LegOut} (hO : O.Holds) {ρ₀ Clab : ℝ} (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 32)
    {low : Finset ℕ} (hl : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) (hlab : 0 ≤ Clab) :
    (markRun_low₀ O ρ₀ Clab low).Ok ∧ (markRun_low₁ O ρ₀ Clab low).Ok := by
  obtain ⟨h1, h2⟩ := hO.form
  constructor
  · refine ⟨?_, hρ, hO.form, ?_, ?_, hlab, hl⟩ <;> norm_num [markRun_low₀]
  · refine ⟨?_, hρ, ⟨?_, ?_⟩, ?_, ?_, hlab, hl⟩ <;> simp only [markRun_low₁]
    · norm_num
    · linarith
    · linarith
    · norm_num
    · norm_num

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The interval that consists of the node `i`: at one history, the states before and after the
marks are the states at the node for the two operators. -/
private lemma markRun_leg (u E bi e : ℝ) (m₀ : ℂ) (g : GridNodes n) (n₀ im : ℕ) (G : CellGrid l)
    (ω : GridSpace (Site l) n Ωs) : ∃ L : Leg l n Ωs, L.E = E ∧ L.γ = 1 / u ∧
      (L.H0 = fun _ => Anderson2D.hopping l) ∧ L.bi = bi ∧ L.ei = e ∧ L.m₀ = m₀ ∧ L.part = G ∧
      L.A = {ω} ∧ (L.z₀ ω, L.t 0) = nodePt g u n₀ im ω ∧
      L.dat ω 0 = nodeSt g u E n₀ (Anderson2D.hopping l) im ω ∧
      ∀ (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (z η : ℝ),
        (L.marked (fun ω x => Δ ω x + z * D ω x) η).dat ω 0 =
          nodeSt g u E n₀ (markOp Δ D z ω) im ω ∧
        (((L.marked (fun ω x => Δ ω x + z * D ω x) η).z₀ ω,
            (L.marked (fun ω x => Δ ω x + z * D ω x) η).t 0) ∈
          rootDomain' ((L.marked (fun ω x => Δ ω x + z * D ω x) η).H0 ω)
            (L.marked (fun ω x => Δ ω x + z * D ω x) η).E
            (L.marked (fun ω x => Δ ω x + z * D ω x) η).γ →
          nodePt g u n₀ im ω ∈ rootDomain' (markOp Δ D z ω) E (1 / u)) := by
  obtain ⟨L, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ : ∃ L : Leg l n Ωs, L.E = E ∧
      L.γ = 1 / u ∧ (L.H0 = fun _ => Anderson2D.hopping l) ∧ L.bi = bi ∧ L.ei = e ∧ L.m₀ = m₀ ∧
      L.part = G ∧ L.A = {ω} ∧ L.g = g ∧ L.k₀ = im ∧ L.z₀ = nativeX g (1 / u) n₀ im :=
    ⟨{  E := E
        γ := 1 / u
        gp := ⟨0, 0, 0, 0, 0⟩
        g := g
        x := 0
        k₀ := im
        z₀ := nativeX g (1 / u) n₀ im
        H0 := fun _ => Anderson2D.hopping l
        nT := 0
        Ng := 0
        p := 0
        bi := bi
        bs := 0
        ei := e
        m₀ := m₀
        part := G
        Gs := fun _ => G
        cut := ∅
        lab := id
        Hev := Set.univ
        A := {ω} }, by simp only [and_self]⟩
  have hpt : (L.z₀ ω, L.t 0) = nodePt g u n₀ im ω := by
    unfold Run.t nodePt
    rw [l9, l10, l11, Nat.add_zero]
  have hdat : ∀ r : Run l n Ωs, r.dat ω 0 = stateData' (r.H0 ω) r.E r.γ (r.z₀ ω, r.t 0) :=
    fun r => by simp only [Run.dat, Run.st, frozenSeq]
  refine ⟨L, l1, l2, l3, l4, l5, l6, l7, l8, hpt, ?_, fun Δ D z η => ?_⟩
  · rw [hdat, hpt, l1, l2, l3, nodeSt]
  · have e1 : (L.marked (fun ω x => Δ ω x + z * D ω x) η).H0 ω = markOp Δ D z ω := by
      unfold Leg.marked markOp
      simp only [l3]
    have e2 : ((L.marked (fun ω x => Δ ω x + z * D ω x) η).z₀ ω,
        (L.marked (fun ω x => Δ ω x + z * D ω x) η).t 0) = (L.z₀ ω, L.t 0) := by
      simp only [Leg.marked, Run.t]
    have e3 : (L.marked (fun ω x => Δ ω x + z * D ω x) η).E = E := by
      simp only [Leg.marked, l1]
    have e4 : (L.marked (fun ω x => Δ ω x + z * D ω x) η).γ = 1 / u := by
      simp only [Leg.marked, l2]
    refine ⟨?_, fun h => ?_⟩
    · rw [hdat, e1, e2, e3, e4, hpt, nodeSt]
    · rwa [e1, e2, e3, e4, hpt] at h

end Entrance

/-- The marks at the node `i`, §22.3 [sub:restart-5]: at a native state with (A) [eq:gap] and
(B) [eq:regular] and a small logarithm of the entries, the operator with the marks has a positive
root for every `|z| ≤ e^{P/8}`, and its state has the entrance record of the last interval, with
constants that depend on those before the marks only. -/
theorem mark_record (O : LegOut) (hO : O.Holds) (ρ₀ : ℝ) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 32)
    (low : Finset ℕ) (hl : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) (Clab : ℝ)
    (hlab : 0 ≤ Clab) : ∃ c : LegLow, c.Ok ∧ c.qin = 25 / 32 ∧ c.ρ₀ = ρ₀ ∧ c.low = low ∧
      c.Clab = Clab ∧ c.ym = 1 / 32 ∧ c.Yp = 2 ∧ ∀ (k : ℕ) (Ch : ℝ), ∃ Ck ε : ℝ, 0 < ε ∧
    ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (u M dd h e z : ℝ) (m₀ : ℂ) (g : GridNodes n) (n₀ im : ℕ)
      (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs),
      NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h → physTime g h im = markT u →
      n₀ ≤ im → e ≤ ε → (1 / 16 ≤ m₀.im ∧ m₀.im ≤ 1) → MarkData h (upT u / 32) im Δ D →
      |z| ≤ Real.exp (upT u / 32 / 8) →
      nodePt g u n₀ im ω ∈ rootDomain' (Anderson2D.hopping l) (4 - dd) (1 / u) →
      LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) (nativeX g (1 / u) n₀ im ω) →
      StateGood ⟨O, 3 / 4, ρ₀, low, k, Ch⟩ m₀ e (ε * markT u)
        (nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω) →
      nodePt g u n₀ im ω ∈ rootDomain' (markOp Δ D z ω) (4 - dd) (1 / u) ∧
      ∀ G : CellGrid l,
        G.Comparable (1 / 2) 2 (ellOf (nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω)) →
        StateRec c k Ck (2 * ε * markT u + 1) (e + Real.exp (-(upT u / 100))) m₀ G
          (nodeSt g u (4 - dd) n₀ (markOp Δ D z ω) im ω) := by
  obtain ⟨hc₀, hc₁⟩ := markRun_low_ok hO hρ hl hlab
  refine ⟨markRun_low₁ O ρ₀ Clab low, hc₁, by simp only [markRun_low₁], by simp only [markRun_low₁],
    by simp only [markRun_low₁], by simp only [markRun_low₁], by simp only [markRun_low₁],
    by simp only [markRun_low₁], fun k Ch => ?_⟩
  obtain ⟨C₁, h1, H1⟩ := marked_low _ hc₀
  obtain ⟨C₂, h2, H2⟩ := marked_highLeg _ hc₀ k
  obtain ⟨Cd, hd, HD⟩ := markRun_native
  obtain ⟨Cm, hCm, HM⟩ := markRun_mass
  obtain ⟨εs, hεs, HS⟩ := natScale_sizes
  obtain ⟨εc, hεc, HC⟩ := natCuts_exist
  obtain ⟨hbf, hbB⟩ := hO.form
  have hBf : 0 < O.Bf := hbf.trans_le hbB
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = max Ch 0 := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := hCp ▸ le_max_right _ _
  have hCh : Ch ≤ Cp := hCp ▸ le_max_left _ _
  obtain ⟨Cs, hCs, c1, c2⟩ : ∃ Cs, 1 ≤ Cs ∧ C₁ ≤ Cs ∧ C₂ ≤ Cs :=
    ⟨max C₁ C₂, h1.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  have hK0 : 0 < Cs * Cd := by positivity
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5, d6⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 0.015 / (7 * (Cs * Cd)) ∧
      δ ≤ O.bf / 200 ∧ δ ≤ 1 / 3200 ∧ δ ≤ 1 / O.Bf ∧ δ ≤ 1 / (Cp + 1) ∧ δ ≤ 1 / (32 * Cm) := by
    refine ⟨min (min (0.015 / (7 * (Cs * Cd))) (O.bf / 200)) (min (min (1 / 3200) (1 / O.Bf))
      (min (1 / (Cp + 1)) (1 / (32 * Cm)))), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨ε₀, hε₀, HZ⟩ := markRun_sizes δ hδ
  obtain ⟨ε, h0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ εs ∧ ε ≤ εc ∧ ε ≤ 1 := by
    refine ⟨min (min ε₀ εs) (min εc 1), by positivity, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨Cp + 1, ε, h0, ?_⟩
  intro l n _ Ωs _ u M dd h e z m₀ g n₀ im Δ D ω hs hE him hn he hm hM hz hroot hloc hgood
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := HZ l u h _ (hs.mono h0 e1 hT0)
  have hi0 : 0 ≤ markT u := by linarith
  have hTpos : 0 < upT u := by
    rcases hT0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at z3; linarith
  have hiT : markT u ≤ upT u := z6.trans (mul_le_of_le_one_left hT0 (by linarith))
  have big : ∀ {a : ℝ}, 0 < a → δ ≤ 1 / a → a ≤ u := fun {a} ha h =>
    (one_div_le_one_div hu0 ha).1 (z8.trans h)
  obtain ⟨-, -, -, s4, -, -, s7⟩ := HS l u h (4 - dd) (upT u) (markT u) (hs.mono h0 e2 hT0) hi0 hiT
  have htime : gridTime g im = markT u - 2 * Real.log h := by
    rw [← him]; unfold physTime; ring
  -- the decay of the native kernel
  obtain ⟨hylow, hdec⟩ := HD l n Ωs u h (4 - dd) (markT u) (ε * markT u) g n₀ im ω hs.base hi0 him
    (mul_le_of_le_one_left hi0 e4) hloc hroot hgood.cap
  obtain ⟨b, hb⟩ : ∃ b, b = Cd * (1 + 2 * markT u + 4 * Real.log u) := ⟨_, rfl⟩
  rw [← hb] at hdec
  have hbl : 1 + 2 * markT u + 4 * Real.log u ≤ b := by
    rw [hb]; exact le_mul_of_one_le_left (by linarith) hd
  have hub : u ^ 4 ≤ Real.exp b := by
    calc u ^ 4 = Real.exp (4 * Real.log u) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hu4 : 14 * u ≤ u ^ 4 := by
    have h3 : (27 : ℝ) ≤ u ^ 3 := by
      calc (27 : ℝ) = 3 ^ 3 := by norm_num
        _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) z1 3
    calc 14 * u ≤ u ^ 3 * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
      _ = u ^ 4 := by ring
  -- the mass and the losses
  obtain ⟨m, hmd⟩ : ∃ m, m = 13 / 16 * (upT u / 32) := ⟨_, rfl⟩
  have hmass : UnitMass h (fun x => ((Δ ω x + z * D ω x : ℝ) : ℂ)) (Real.exp (-m)) := by
    rw [hmd]
    refine HM l n Ωs h (upT u / 32) z im Δ D ω hs.base.mesh.1 hs.base.mesh.2 ?_ hM hz
    have h3 := z3.trans (mul_le_mul_of_nonneg_right d6 hT0)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h3
    linarith
  have hCb : Cs * b ≤ 0.015 * upT u := by
    have h3 : 1 + 2 * markT u + 4 * Real.log u ≤ 7 * (δ * upT u) := by linarith
    calc Cs * b = Cs * Cd * (1 + 2 * markT u + 4 * Real.log u) := by rw [hb]; ring
      _ ≤ Cs * Cd * (7 * (δ * upT u)) := mul_le_mul_of_nonneg_left h3 hK0.le
      _ = δ * (7 * (Cs * Cd)) * upT u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 d1) hT0
  have hb0 : 0 ≤ b := by linarith
  have hexp := markRun_exp_small hTpos z3
  have loss : ∀ {C : ℝ}, C ≤ Cs → C * b ≤ m ∧ Real.exp (-m + C * b) ≤ Real.exp (-(upT u / 100)) :=
    fun {C} hC => by
      have h3 := mul_le_mul_of_nonneg_right hC hb0
      refine ⟨by rw [hmd]; linarith, Real.exp_le_exp.2 ?_⟩
      rw [hmd]
      linarith
  obtain ⟨m1, n1⟩ := loss c1
  obtain ⟨m2, n2⟩ := loss c2
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp (-(upT u / 100)) := ⟨_, rfl⟩
  rw [← hη] at n1 n2 hexp ⊢
  have f1 : η ≤ 1 / 32 := by linarith
  have f2 : η ≤ O.bf / 2 := by linarith
  -- the native state
  obtain ⟨d, hdd⟩ : ∃ d, d = nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω := ⟨_, rfl⟩
  obtain ⟨hdm, hdβ⟩ := markRun_node g u (4 - dd) n₀ (Anderson2D.hopping l) im ω
  have hell : ellOf d = ellAt u (markT u - 2 * Real.log h) := by
    rw [hdd, markRun_ell hu0, htime]
  have hellT : ellOf d ≤ l := by
    rw [hell]
    refine le_trans ?_ s4
    unfold ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu0.le
  have hhell : h * ellOf d ≤ Real.exp b := by
    have e : h * ellOf d = Real.exp (Real.log u + markT u / 2) := by
      rw [hell, Real.exp_add, Real.exp_log hu0]
      unfold ellAt
      rw [show (markT u - 2 * Real.log h) / 2 = markT u / 2 - Real.log h by ring, Real.exp_sub,
        Real.exp_log hs.base.mesh.1]
      have := hs.base.mesh.1.ne'
      field_simp
    rw [e]
    exact Real.exp_le_exp.2 (by linarith)
  have hvar : remVar (1 / u) (gridTime g im) ≤ h ^ 2 ∧
      u * remVar (1 / u) (gridTime g im) ≤ 2 * h ^ 2 := by
    have e : u * remVar (1 / u) (gridTime g im) = h ^ 2 * Real.exp (-markT u) := by
      unfold remVar
      rw [htime, show -(markT u - 2 * Real.log h) = 2 * Real.log h + -markT u by ring, Real.exp_add,
        two_mul, Real.exp_add, Real.exp_log hs.base.mesh.1]
      field_simp
    have h3 : u * remVar (1 / u) (gridTime g im) ≤ h ^ 2 := by
      rw [e]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
    have h4 : 0 ≤ remVar (1 / u) (gridTime g im) := by unfold remVar; positivity
    exact ⟨(le_mul_of_one_le_left h4 hu1).trans h3, by linarith [sq_nonneg h]⟩
  -- the record for one partition
  have key : ∀ G : CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) →
      nodePt g u n₀ im ω ∈ rootDomain' (markOp Δ D z ω) (4 - dd) (1 / u) ∧
      StateRec (markRun_low₁ O ρ₀ Clab low) k (Cp + 1) (2 * ε * markT u + 1) (e + η) m₀ G
        (nodeSt g u (4 - dd) n₀ (markOp Δ D z ω) im ω) := by
    intro G hG
    obtain ⟨L, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ :=
      markRun_leg (Ωs := Ωs) u (4 - dd) (ε * markT u) e m₀ g n₀ im G ω
    rw [← hdd] at l10
    have hA : ∀ ω', ω' ∈ L.A → ω' = ω := fun ω' h => by rwa [l8] at h
    have hωA : ω ∈ L.A := by rw [l8]; exact Set.mem_singleton ω
    have hbase : L.BaseOK := by
      unfold Run.BaseOK
      rw [l3]
      exact ⟨measurable_const, fun _ => Probe.realSym_hopping⟩
    have ht0 : L.t 0 = gridTime g im := by
      have := congrArg Prod.snd l9
      unfold nodePt at this
      exact this
    rw [← hdd] at hgood hylow hdec
    have hlow : L.Low (markRun_low₀ O ρ₀ Clab low) :=
      { root := fun ω' h => by rw [hA ω' h, l9, l3, l1, l2]; exact hroot
        gap := fun ω' h => by rw [hA ω' h, l10]; exact hgood.gap
        cap := fun ω' h => by rw [hA ω' h, l10, l4]; exact hgood.cap
        center := by
          rw [l6]
          simp only [markRun_low₀]
          constructor <;> linarith [hm.1, hm.2]
        emp := fun ω' h => by rw [hA ω' h, l10, l6, l5]; exact hgood.emp
        part_cmp := fun ω' h => by rw [hA ω' h, l10, l7]; exact hG
        form := fun ω' h => by rw [hA ω' h, l10, l7]; exact hgood.form G (markRun_comparable hG)
        moments := fun ω' h => by rw [hA ω' h, l10]; exact hgood.moments }
    have hnat : L.Native (markRun_low₀ O ρ₀ Clab low) h b :=
      { mesh := ⟨hs.base.mesh.1, hs.base.mesh.2, hs.base.side⟩
        size := by rw [l2]; exact ⟨by positivity, (div_le_one hu0).2 hu1⟩
        var := by rw [l2, ht0, one_div_one_div]; exact hvar
        length := fun ω' h => by rw [hA ω' h, l10]; exact ⟨hellT, hhell⟩
        range := ⟨by linarith, (s7.trans hu4).trans hub⟩
        consts := by
          simp only [markRun_low₀]
          refine ⟨?_, (big hBf d4).trans (by linarith)⟩
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        low := fun ω' h x => by
          rw [hA ω' h, l10]
          exact (Real.exp_le_exp.2 (by linarith)).trans (hylow x)
        decay := fun ω' h => by rw [hA ω' h, l10]; exact hdec }
    have hhigh : L.High k Cp := fun ω' h => by
      rw [hA ω' h, l10, l7]
      have h3 := hgood.high G (markRun_comparable hG)
      refine ⟨h3.1.trans hCh, fun S hS I x => (h3.2 S hS I x).trans ?_⟩
      refine mul_le_mul_of_nonneg_right hCh (markRun_wNorm _ (fun a => ?_) _)
      rw [hdd]
      exact markRun_mass_nonneg hu0 a
    have hU : ∀ ω' ∈ L.A, UnitMass h (fun x => ((Δ ω' x + z * D ω' x : ℝ) : ℂ))
        (Real.exp (-m)) := fun ω' h => by rw [hA ω' h]; exact hmass
    have K1 := H1 l n Ωs L h b m (fun ω x => Δ ω x + z * D ω x) hbase hnat hlow m1 hU
    have K2 := H2 l n Ωs L h b m Cp (fun ω x => Δ ω x + z * D ω x) hbase hnat hlow hCp0
      ((by linarith [big (by linarith : 0 < Cp + 1) d5] : Cp ≤ _)) m2 hU hhigh
    obtain ⟨d', hd'⟩ : ∃ d', d' = nodeSt g u (4 - dd) n₀ (markOp Δ D z ω) im ω := ⟨_, rfl⟩
    have r1 := (l11 Δ D z _).2 (K1.root ω hωA)
    have r2 := K1.gap ω hωA
    have r3 := K1.cap ω hωA
    have r4 := K1.emp ω hωA
    have r5 := K1.form ω hωA
    have r6 := K1.moments ω hωA
    have r7 := K2 ω hωA
    rw [(l11 Δ D z _).1, ← hd'] at r2 r3 r4 r5 r6 r7
    have hmass' : ∀ a, 0 ≤ d'.mass a := fun a => by
      rw [hd']; exact markRun_mass_nonneg hu0 a
    have hfm : ∀ f, 0 ≤ G.form d'.mass f := fun f => by
      unfold Spatial.CellGrid.form
      refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hmass' a) (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
      split_ifs <;> positivity
    have hell' : ellOf d' = ellOf d := by
      rw [hd', hdd, markRun_ell hu0, markRun_ell hu0]
    obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = Real.exp (-m + C₁ * b) := ⟨_, rfl⟩
    obtain ⟨η₂, hη₂⟩ : ∃ η₂, η₂ = Real.exp (-m + C₂ * b) := ⟨_, rfl⟩
    have hη₁0 : 0 ≤ η₁ := hη₁ ▸ (Real.exp_pos _).le
    rw [← hη₁] at r2 r3 r4 r5 r6 n1
    rw [← hη₂] at r7 n2
    simp only [Leg.marked, LegLow.marked, markRun_low₀, l4, l5, l6, l7] at r2 r3 r4 r5 r6 r7
    have hiε : 0 ≤ ε * markT u := mul_nonneg h0.le hi0
    refine ⟨r1, ?_⟩
    rw [← hd']
    refine
      { gap := fun v => (r2 v).trans ?_
        cap := fun x y => (r3 x y).trans (by linarith)
        emp := fun x₀ y₀ R hR => (r4 x₀ y₀ R hR).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        part := by rw [hell']; exact hG
        form := fun f => ⟨le_trans ?_ (r5 f).1, (r5 f).2.trans ?_⟩
        moments := fun j hj => (r6 j hj).trans ?_
        high := ⟨r7.1.trans (by linarith), fun S hS I x => (r7.2 S hS I x).trans
          (mul_le_mul_of_nonneg_right (by linarith) (markRun_wNorm _ hmass' _))⟩ }
    · simp only [markRun_low₁]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · simp only [markRun_low₁]
      exact mul_le_mul_of_nonneg_right (by linarith) (hfm f)
    · simp only [markRun_low₁]
      exact mul_le_mul_of_nonneg_right (by linarith) (hfm f)
    · simp only [markRun_low₁]
      linarith
  obtain ⟨cut, -, hcells⟩ := HC l u h (4 - dd) (upT u) (markT u) (hs.mono h0 e3 hT0) hi0 hiT
  obtain ⟨G, hG, -⟩ := hcells (markT u) le_rfl hiT
  rw [← hell] at hG
  refine ⟨(key G hG).1, fun G' hG' => ?_⟩
  rw [← hdd] at hG'
  exact (key G' hG').2

/-- The marks give a perturbation of §24.1 [sub:native-legs-1] for every admissible `z`, with points
of size `e^{−7P/8}`, and the crude bound of the operator, §25.7 [sub:common-path-7]. -/
theorem mark_pert : ∃ ε : ℝ, 0 < ε ∧ ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (u h E z : ℝ) (im : ℕ)
      (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ),
      NatScale ε l u h E (upT u) → MarkData h (upT u / 32) im Δ D →
      |z| ≤ Real.exp (upT u / 32 / 8) →
      Measurable[gridPast im] (markOp Δ D z) ∧
      ∀ ω, BaseMat (markOp Δ D z ω) 1 ((l : ℝ) ^ 2) ∧
        RowPert 3 u h (upT u) (Real.exp (-(7 / 8 * (upT u / 32))))
          (diagonal fun x => ((Δ ω x : ℝ) : ℂ)) fun x => z * D ω x := by
  obtain ⟨ε₁, hε₁, H⟩ := marks_rowPert 3 (by norm_num)
  obtain ⟨ε₂, hε₂, HZ⟩ := markRun_sizes 1 one_pos
  refine ⟨min ε₁ ε₂, by positivity, ?_⟩
  intro l n _ Ωs _ u h E z im Δ D hs hM hz
  have h0 : 0 < min ε₁ ε₂ := by positivity
  have hT0 : 0 ≤ upT u :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hs.base.size]) _)
  obtain ⟨-, -, z3, -⟩ := HZ l u h E (hs.mono h0 (min_le_right _ _) hT0)
  have hP : 0 ≤ upT u / 32 := by positivity
  have hl : (3 : ℝ) ≤ l := by
    have h1 := Real.add_one_le_exp (4 * upT u)
    have h2 : h * l ≤ 1 * l := mul_le_mul_of_nonneg_right hs.base.mesh.2 (Nat.cast_nonneg _)
    linarith [hs.side.1]
  refine ⟨?_, fun ω => ⟨⟨markRun_real Δ D z ω, markRun_norm hl fun x => ?_⟩, ?_⟩⟩
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast im
    refine Measurable.of_eval_matrix _ fun x y => ?_
    unfold markOp
    simp only [Matrix.add_apply]
    refine measurable_const.add ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [diagonal_apply_eq]
      exact Complex.measurable_ofReal.comp (((measurable_pi_apply x).comp hM.meas.1).add
        (((measurable_pi_apply x).comp hM.meas.2).const_mul z))
    · simp only [diagonal_apply_ne _ hxy]
      exact measurable_const
  · have h1 := markRun_corr hs.base.mesh hP hM ω x
    have h2 := (markRun_point hM hz ω x).trans (Real.exp_le_one_iff.2 (by linarith))
    exact (abs_add_le _ _).trans (by linarith)
  · obtain ⟨κp, cg, hcg, hΔ⟩ := hM.corr
    exact H l u h E (upT u) (upT u / 32) z κp cg (Δ ω) (D ω) (hs.mono h0 (min_le_left _ _) hT0) hP
      hcg (hΔ ω) (fun x => by rw [abs_of_nonneg (hM.point ω x).1]; exact (hM.point ω x).2)
      (hM.apart ω) hz

/-- The tests on the last interval for one `z`, Proposition 22 [pr:common]: from the node `i` to the
last node `n` the operator `H^z` has a positive root with (A) [eq:gap], (B) [eq:regular] and the
bound `b` of the logarithm of the entries. -/
def MarkGood (p : GoodPar) (m₀ : ℂ) (e b u E : ℝ) (g : GridNodes n) (n₀ im : ℕ)
    (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (z : ℝ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  GoodOn p m₀ e b g u E n₀ (markOp Δ D z ω) im n ω

section Continuation

/-- The exponent of the crude bound of the operator can be set to one: the ranges of the constants
and the entrance record do not contain it. -/
private lemma markRun_exponent (c : LegLow) : ∃ c' : LegLow, c'.aH = 1 ∧ (c.Ok → c'.Ok) ∧
    c'.qin = c.qin ∧ c'.ρ₀ = c.ρ₀ ∧ c'.low = c.low ∧ c'.Clab = c.Clab ∧ c'.ym = c.ym ∧
    c'.Yp = c.Yp ∧ ∀ (l : ℕ) [NeZero l] (k : ℕ) (Ck b e : ℝ) (m₀ : ℂ) (G : CellGrid l)
      (d : RespData l), StateRec c k Ck b e m₀ G d → StateRec c' k Ck b e m₀ G d :=
  ⟨{ c with aH := 1 }, by simp only, fun h => ⟨h.gap, h.side, h.form, h.part, h.center, h.lab,
    h.orders⟩, by simp only, by simp only, by simp only, by simp only, by simp only, by simp only,
    fun _ _ _ _ _ _ _ _ _ h => ⟨h.gap, h.cap, h.emp, h.part, h.form, h.moments, h.high⟩⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The physical times increase along the nodes. -/
private lemma markRun_time (g : GridNodes n) (h : ℝ) {i j : ℕ} (hij : i ≤ j) :
    physTime g h i ≤ physTime g h j := by
  have h1 : gridTime g i ≤ gridTime g j :=
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
  unfold physTime
  linarith

/-- The size conditions of the grid weaken as `N₀` decreases. -/
private lemma markRun_grid {γ Ng x N0 N0' AF D : ℝ} {g : GridNodes n} (h0 : N0' ≤ N0)
    (H : GridSizes l γ g Ng x N0 AF D) : GridSizes l γ g Ng x N0' AF D := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := H
  exact ⟨g1, g2, g3, h0.trans g4, g5⟩

omit [NeZero l] in
/-- The native potential of a node is a function of its past. -/
private lemma markRun_native_meas (g : GridNodes n) (γ : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) :
    Measurable[gridPast k] (nativeX g γ n₀ k : GridSpace (Site l) n Ωs → Site l → ℝ) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g γ (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g γ hk))

/-- Two failures `e^{−74T}` are at most `e^{−66T}` for `T ≥ 1`. -/
private lemma markRun_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B I₁ I₂ : Set Ω}
    {T : ℝ} (hsub : B ⊆ I₁ ∪ I₂) (hT : 1 ≤ T)
    (h1 : μ I₁ ≤ ENNReal.ofReal (Real.exp (-(74 * T))))
    (h2 : μ I₂ ≤ ENNReal.ofReal (Real.exp (-(74 * T)))) :
    μ B ≤ ENNReal.ofReal (Real.exp (-(66 * T))) := by
  have h0 := (Real.exp_pos (-(74 * T))).le
  refine (measure_mono hsub).trans (((measure_union_le _ _).trans (add_le_add h1 h2)).trans ?_)
  rw [← ENNReal.ofReal_add h0 h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 2 ≤ Real.exp (8 * T) := by linarith [Real.add_one_le_exp (8 * T)]
  calc _ = 2 * Real.exp (-(74 * T)) := by ring
    _ ≤ Real.exp (8 * T) * Real.exp (-(74 * T)) := mul_le_mul_of_nonneg_right h4 h0
    _ = _ := by rw [← Real.exp_add]; ring_nf

end Continuation

set_option maxHeartbeats 400000 in
-- one proof fills all data of the interval from `i` to `T`
/-- The continuation from `i` to `T` for one fixed `z`, §25.7 [sub:common-path-7]: from an event
`F` of the past of `i` with (A) [eq:gap] and (B) [eq:regular] for the native root, a joint failure
at most `e^{−66T}`. The low constants `O'` depend on those at `i`; for every order there is an order
at `i`. -/
theorem marked_run (O : LegOut) (hO : O.Holds) (ρ₀ : ℝ) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 32)
    (low : Finset ℕ) (hl : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ O' : LegOut, O'.Holds ∧ ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ ∀ (ki : ℕ) (Ch : ℝ), k ≤ ki →
    ∃ Ch' : ℝ, ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε AF0 : ℝ, 0 < ε ∧ ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h Ng x e z : ℝ)
        (m₀ : ℂ) (g : GridNodes n) (n₀ im : ℕ) (F : Set (GridSpace (Site l) n Ωs))
        (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ),
      NodeGrid ε l u h (4 - dd) (upT u) Ng x N0 AF 74 g n₀ → EdgeGrid u (upT u) M dd h →
      n₀ ≤ im → im ≤ n → physTime g h im = markT u → MeasurableSet[gridPast im] F →
      0 ≤ e → e ≤ ε → (1 / 16 ≤ m₀.im ∧ m₀.im ≤ 1) →
      (∀ ω ∈ F, nodePt g u n₀ im ω ∈ rootDomain' (Anderson2D.hopping l) (4 - dd) (1 / u) ∧
        LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) (nativeX g (1 / u) n₀ im ω) ∧
        StateGood ⟨O, 3 / 4, ρ₀, low, ki, Ch⟩ m₀ e (ε * markT u)
          (nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω)) →
      MarkData h (upT u / 32) im Δ D → |z| ≤ Real.exp (upT u / 32 / 8) →
      gridMeasure P (F ∩ {ω | ¬ MarkGood ⟨O', 13 / 16, ρ₀, low, k, Ch'⟩ m₀ ε₀ (ε₀ * upT u) u
          (4 - dd) g n₀ im Δ D z ω}) ≤ ENNReal.ofReal (Real.exp (-(66 * upT u))) := by
  classical
  obtain ⟨c₁, hc₁, a1, a2, a3, a4, a5, a6, HR⟩ := mark_record O hO ρ₀ hρ low hl 652 (by norm_num)
  obtain ⟨c, b0, hc, b1, b2, b3, b4, b5, b6, hrec⟩ := markRun_exponent c₁
  replace hc := hc hc₁
  rw [a1] at b1; rw [a2] at b2; rw [a3] at b3; rw [a4] at b4; rw [a5] at b5; rw [a6] at b6
  obtain ⟨O', hO', HL⟩ := leg_continuation c hc (13 / 16) ⟨by rw [b1]; norm_num, by norm_num⟩
  refine ⟨O', hO', fun kmin => ?_⟩
  obtain ⟨k, hk, -, -, HL⟩ := HL kmin
  refine ⟨k, hk, fun ki Ch hki => ?_⟩
  obtain ⟨Ck, ε₁, hε₁, HR⟩ := HR k (|O.K 0| + max Ch 0)
  obtain ⟨S, Ch', -, hSk, hS, HL⟩ := HL Ck
  refine ⟨Ch', fun ε₀ hε₀ => ?_⟩
  obtain ⟨CD, ε₂, hCD, hε₂, A₁, HL⟩ := HL 74 (by norm_num)
  obtain ⟨Cb, ε₃, hCb, hε₃, A₂, HC⟩ := onNative_cmp 3 160 le_rfl le_rfl c hc S hS Ck
  obtain ⟨ε₄, hε₄, HA₄⟩ := onNative_adm 3 160 (2 * ε₁ + 1) Cb ε₂ (by norm_num) hε₂ c
    (by rw [b4]; norm_num)
  obtain ⟨ε₅, hε₅, HA₅⟩ := onNative_adm 3 160 (2 * ε₁ + 1) Cb ε₃ (by norm_num) hε₃ c
    (by rw [b4]; norm_num)
  obtain ⟨ε₆, hε₆, HB⟩ := natLabels_exist 160 (by norm_num)
  obtain ⟨ε₇, hε₇, HK⟩ := natCuts_exist
  obtain ⟨ε₈, hε₈, HZ⟩ := natScale_sizes
  obtain ⟨ε₉, hε₉, HP⟩ := mark_pert
  obtain ⟨u₀, HE⟩ := natEvent_prob 3 74 le_rfl (by norm_num)
  -- the smallness
  obtain ⟨ε', hε', o1, o2, o3⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε₃ ∧ ε' ≤ ε₄ ∧ ε' ≤ ε₅ := by
    refine ⟨min ε₃ (min ε₄ ε₅), by positivity, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨εm, hεm, p1, p2, p3⟩ : ∃ εm : ℝ, 0 < εm ∧ εm ≤ ε₂ ∧ εm ≤ ε₃ ∧ εm ≤ ε₀ := by
    refine ⟨min ε₂ (min ε₃ ε₀), by positivity, ?_, ?_, ?_⟩ <;> simp
  have hC' : 0 < O'.C := hO'.entry
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = O'.C * (2 + 2 * ε₁ + Cb) := ⟨_, rfl⟩
  have hCz0 : 0 < Cz := by rw [hCz]; positivity
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 7 * ε' / 256 ∧ δ ≤ εm / 300 ∧
      δ ≤ (ε₀ / (8 * CD)) ^ 2 ∧ δ ≤ ε₀ / (2 * Cz) ∧ δ ≤ 1 / max 1 u₀ := by
    have hM : 0 < max 1 u₀ := one_pos.trans_le (le_max_left _ _)
    refine ⟨min (min (7 * ε' / 256) (εm / 300)) (min ((ε₀ / (8 * CD)) ^ 2) (min (ε₀ / (2 * Cz))
      (1 / max 1 u₀))), by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨εz, hεz, HS⟩ := markRun_sizes δ hδ
  obtain ⟨ε, h0, e1, e2, e3, e4, e5, e6, e7, e8⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε' ∧ ε ≤ ε₆ ∧
      ε ≤ ε₇ ∧ ε ≤ ε₈ ∧ ε ≤ ε₉ ∧ ε ≤ εz ∧ ε ≤ εm / 3 := by
    refine ⟨min (min (min ε₁ ε') (min ε₆ ε₇)) (min (min ε₈ ε₉) (min εz (εm / 3))), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨ε, max A₁ A₂, h0, fun AF hAF => ?_⟩
  obtain ⟨hA1, hA2⟩ := max_le_iff.1 hAF
  obtain ⟨N₁, HL⟩ := HL AF hA1
  obtain ⟨N₂, HC⟩ := HC AF hA2
  refine ⟨max N₁ N₂, ?_⟩
  intro l n _ Ωs _ P _ u M dd h Ng x e z m₀ g n₀ im F Δ D hg hE hn him hi hF he0 he hm hgood hM hz
  -- the sizes
  have hs := hg.scale
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := HS l u h _ (hs.mono h0 e7 hT0)
  have hi0 : 0 ≤ markT u := by linarith
  have hδ1 : δ ≤ 1 := d5.trans ((div_le_one (one_pos.trans_le (le_max_left _ _))).2
    (le_max_left _ _))
  have hiT : markT u ≤ upT u := z6.trans (mul_le_of_le_one_left hT0 hδ1)
  have hT1 : 1 ≤ upT u := by linarith
  have huu : 1 / (1 / u) = u := one_div_one_div u
  have hu₀ : u₀ ≤ u := (le_max_right 1 u₀).trans
    ((one_div_le_one_div hu0 (one_pos.trans_le (le_max_left _ _))).1 (z8.trans d5))
  have hlogl := (HZ l u h (4 - dd) (upT u) (markT u) (hs.mono h0 e5 hT0) hi0 hiT).2.2.2.2.2.2
  have hexp := markRun_exp_small (by linarith) z3
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp (-(upT u / 100)) := ⟨_, rfl⟩
  rw [← hη] at hexp
  have hη0 : 0 ≤ η := hη ▸ (Real.exp_pos _).le
  have hsδ : Real.sqrt δ ≤ ε₀ / (8 * CD) := Real.sqrt_le_iff.2 ⟨by positivity, d3⟩
  have hCDδ : CD * Real.sqrt δ ≤ ε₀ / 8 := by
    calc CD * Real.sqrt δ ≤ CD * (ε₀ / (8 * CD)) := mul_le_mul_of_nonneg_left hsδ hCD.le
      _ = ε₀ / 8 := by field_simp
  -- the perturbation
  obtain ⟨hopm, hop⟩ := HP l n Ωs u h (4 - dd) z im Δ D (hs.mono h0 e6 hT0) hM hz
  -- the labels, the partitions and the cut points
  obtain ⟨o, ho, hoc, -⟩ := HB l u h (4 - dd) (upT u) (hs.mono h0 e3 hT0)
  obtain ⟨cut, hcut, hcells⟩ := HK l u h (4 - dd) (upT u) (markT u) (hs.mono h0 e4 hT0) hi0 hiT
  obtain ⟨G₀, -⟩ := hcells (markT u) le_rfl hiT
  have hGs : ∀ j, ∃ G' : CellGrid l, j ≤ n - im → G'.Comparable (1 / 2) 2
      (ellAt u (gridTime g (im + j))) ∧ ∀ I, Probe.cellSet G' I ∈ cutRects (l := l) cut := by
    intro j
    by_cases hj : j ≤ n - im
    · obtain ⟨G', hG'⟩ := hcells (physTime g h (im + j))
        (hi ▸ markRun_time g h (Nat.le_add_right _ _))
        (hg.last ▸ markRun_time g h (by omega))
      have e : physTime g h (im + j) - 2 * Real.log h = gridTime g (im + j) := by
        unfold physTime; ring
      rw [e] at hG'
      exact ⟨G', fun _ => hG'⟩
    · exact ⟨G₀, fun h' => absurd h' hj⟩
  choose Gs hGs using hGs
  -- the marked state at `i`
  have hstart : ∀ ω ∈ F, nodePt g u n₀ im ω ∈ rootDomain' (markOp Δ D z ω) (4 - dd) (1 / u) ∧
      StateRec c k Ck (2 * ε₁ * markT u + 1) (e + η) m₀ (Gs 0)
        (nodeSt g u (4 - dd) n₀ (markOp Δ D z ω) im ω) := by
    intro ω hω
    obtain ⟨g1, g2, g3⟩ := hgood ω hω
    have g3' := markRun_mono (markRun_lower (fun x => markRun_mass_nonneg hu0 x) hl.1 hki g3) le_rfl
      (mul_le_mul_of_nonneg_right e1 hi0)
    obtain ⟨r1, r2⟩ := HR l n Ωs u M dd h e z m₀ g n₀ im Δ D ω (hs.mono h0 e1 hT0) hE hi hn
      (he.trans e1) hm hM hz g1 g2 g3'
    rw [← hη] at r2
    refine ⟨r1, hrec l k Ck _ _ m₀ _ _ (r2 (Gs 0) ?_)⟩
    rw [markRun_ell hu0]
    exact (hGs 0 (Nat.zero_le _)).1
  -- the interval
  obtain ⟨L, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19⟩ :
      ∃ L : Leg l n Ωs, L.E = 4 - dd ∧ L.γ = 1 / u ∧ L.gp = S.gp ∧ L.g = g ∧ L.x = x ∧
        L.k₀ = im ∧ L.z₀ = nativeX g (1 / u) n₀ im ∧ L.H0 = markOp Δ D z ∧ L.nT = n - im ∧
        L.Ng = Ng ∧ L.p = upT u ∧ L.bi = 2 * ε₁ * markT u + 1 ∧ L.bs = Cb * Real.log u ∧
        L.ei = e + η ∧ L.m₀ = m₀ ∧ L.part = Gs 0 ∧ (L.Gs = Gs ∧ L.cut = cut) ∧ L.lab = o ∧
        (L.Hev = natEvent g (1 / u) h 3 u n₀ ∧ L.A = F) :=
    ⟨{  E := 4 - dd
        γ := 1 / u
        gp := S.gp
        g := g
        x := x
        k₀ := im
        z₀ := nativeX g (1 / u) n₀ im
        H0 := markOp Δ D z
        nT := n - im
        Ng := Ng
        p := upT u
        bi := 2 * ε₁ * markT u + 1
        bs := Cb * Real.log u
        ei := e + η
        m₀ := m₀
        part := Gs 0
        Gs := Gs
        cut := cut
        lab := o
        Hev := natEvent g (1 / u) h 3 u n₀
        A := F }, by simp only [and_self]⟩
  obtain ⟨l17, l17'⟩ := l17
  obtain ⟨l19, l20⟩ := l19
  have hsize : L.uSize = u := by unfold Leg.uSize; rw [l2, huu]
  have htime : ∀ j, L.t j = physTime g h (im + j) - 2 * Real.log h := fun j => by
    unfold Run.t physTime
    rw [l4, l6]; ring
  have hstate : ∀ ω j, im + j ≤ n → (L.st ω j).1 = true →
      L.pt ω j = nodePt g u n₀ (im + j) ω ∧
        L.dat ω j = nodeSt g u (4 - dd) n₀ (markOp Δ D z ω) (im + j) ω := fun ω j hj hω => by
    have e := nativeX_state L (n₀ := n₀) (by rwa [l6]) (by rw [l7, l4, l2, l6]) hω
    rw [l4, l2, l6] at e
    constructor
    · unfold Leg.pt nodePt Run.t
      rw [e, l4, l6]
    · unfold Run.dat nodeSt nodePt Run.t
      rw [e, l1, l2, l4, l6, l8]
  have hzero : ∀ ω, (L.st ω 0).1 = true := fun ω => by unfold Run.st; rw [frozenSeq]
  have hdat0 : ∀ ω, L.dat ω 0 = nodeSt g u (4 - dd) n₀ (markOp Δ D z ω) im ω := fun ω =>
    (hstate ω 0 him (hzero ω)).2
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.exp (-(7 / 8 * (upT u / 32))) := ⟨_, rfl⟩
  have hon : L.OnNative 3 160 ε' h (upT u) (markT u) σ n₀
      (fun ω => diagonal fun x => ((Δ ω x : ℝ) : ℂ)) (fun ω x => z * D ω x) :=
    { size := by rw [l2]; positivity
      scale := by rw [hsize, l1]; exact hs.mono h0 e2 hT0
      clock := l11
      prefix_time := by
        rw [l6, l4]
        refine ⟨hn, ?_⟩
        have := hg.start.2
        unfold physTime at this
        linarith
      start_time := by
        rw [htime, hsize]
        refine ⟨by rw [Nat.add_zero, hi], z5, z6.trans (mul_le_mul_of_nonneg_right ?_ hT0)⟩
        linarith
      last := by
        rw [l6, l9, l4]
        refine ⟨by omega, ?_⟩
        have := hg.last
        unfold physTime at this
        linarith
      native := fun ω _ => by rw [l7, l4, l2, l6]
      base := fun ω _ => by
        rw [l8]
        unfold markOp
        rw [add_assoc, diagonal_add]
        simp only [Complex.ofReal_add]
      pert := fun ω _ => by
        rw [hsize, hσ]
        exact (hop ω).2
      small := by
        refine ⟨hσ ▸ (Real.exp_pos _).le, ?_⟩
        rw [hsize, hσ, Real.rpow_def_of_pos hu0, Real.exp_le_exp]
        have h1 : Real.log u * (1 / ε') ≤ 7 / 256 * upT u := by
          rw [mul_one_div, div_le_iff₀ hε']
          calc Real.log u ≤ δ * upT u := z4
            _ ≤ 7 * ε' / 256 * upT u := mul_le_mul_of_nonneg_right d1 hT0
            _ = _ := by ring
        linarith
      event := by rw [l19, l4, l2, hsize]
      labels := by rw [l18]; exact ho }
  have hbi : 2 * ε₁ * markT u + 1 ≤ (2 * ε₁ + 1) * (1 + markT u) := by nlinarith
  have hbi0 : 0 ≤ 2 * ε₁ * markT u + 1 := by positivity
  have hei : e + η ≤ εm := by linarith
  have hsizes : ∀ {N'}, N' ≤ max N₁ N₂ → GridSizes l L.γ L.g L.Ng L.x N' AF 74 := fun {N'} h' => by
    rw [l2, l4, l10, l5]
    exact markRun_grid h' hg.sizes
  have hbase : L.BaseOK := by
    unfold Run.BaseOK
    rw [l6, l8]
    exact ⟨hopm, fun ω => (hop ω).1.1⟩
  have hnorm : ∀ ω, BaseMat (L.H0 ω) c.aH ((l : ℝ) ^ 2) := by
    rw [l8, b0]; exact fun ω => (hop ω).1
  have hbs : 0 ≤ L.bs ∧ L.bs ≤ Cb * Real.log L.uSize := by
    rw [l13, hsize]; exact ⟨by positivity, le_rfl⟩
  have hcellL : ∀ j ≤ L.nT, (L.Gs j).Comparable (1 / 2) 2 (ellAt L.uSize (L.t j)) ∧
      ∀ I, Probe.cellSet (L.Gs j) I ∈ cutRects (l := l) L.cut := by
    intro j hj
    rw [l9] at hj
    rw [l17, l17', hsize]
    unfold Run.t
    rw [l4, l6]
    exact hGs j hj
  have hadm₂ : L.Adm c ε₂ N₁ AF 74 :=
    HA₄ l n Ωs L h (upT u) (markT u) σ N₁ AF 74 n₀ _ _ (interval_onNative_mono hε' o2 hon)
      (hsizes (le_max_left _ _)) hbase hnorm (by rw [l12]; exact hbi0) (by rw [l12]; exact hbi)
      hbs.1 hbs.2 (by rw [l14]; positivity) (by rw [l14]; exact hei.trans p1)
      (by rw [l18]; exact hoc) (by rw [l17']; exact hcut) hcellL
      (by rw [l6, l7]; exact markRun_native_meas g _ hn) (by rw [l6, l20]; exact hF)
  have hadm₃ : L.Adm c ε₃ N₂ AF 74 :=
    HA₅ l n Ωs L h (upT u) (markT u) σ N₂ AF 74 n₀ _ _ (interval_onNative_mono hε' o3 hon)
      (hsizes (le_max_right _ _)) hbase hnorm (by rw [l12]; exact hbi0) (by rw [l12]; exact hbi)
      hbs.1 hbs.2 (by rw [l14]; positivity) (by rw [l14]; exact hei.trans p2)
      (by rw [l18]; exact hoc) (by rw [l17']; exact hcut) hcellL
      (by rw [l6, l7]; exact markRun_native_meas g _ hn) (by rw [l6, l20]; exact hF)
  have hlow : L.Low c :=
    { root := fun ω hω => by
        rw [l20] at hω
        have e0 : (L.z₀ ω, L.t 0) = nodePt g u n₀ im ω := by
          unfold Run.t nodePt
          rw [l7, l4, l6, Nat.add_zero]
        rw [e0, l8, l1, l2]
        exact (hstart ω hω).1
      gap := fun ω hω => by rw [l20] at hω; rw [hdat0]; exact (hstart ω hω).2.gap
      cap := fun ω hω => by rw [l20] at hω; rw [hdat0, l12]; exact (hstart ω hω).2.cap
      center := by rw [l15, b5, b6]; constructor <;> linarith [hm.1, hm.2]
      emp := fun ω hω => by rw [l20] at hω; rw [hdat0, l15, l14]; exact (hstart ω hω).2.emp
      part_cmp := fun ω hω => by rw [l20] at hω; rw [hdat0, l16]; exact (hstart ω hω).2.part
      form := fun ω hω => by rw [l20] at hω; rw [hdat0, l16]; exact (hstart ω hω).2.form
      moments := fun ω hω => by rw [l20] at hω; rw [hdat0]; exact (hstart ω hω).2.moments }
  have hhigh : L.High k Ck := fun ω hω => by
    rw [l20] at hω; rw [hdat0, l16]; exact (hstart ω hω).2.high
  have hcmp : L.Cmp (insert (2 * k) c.low) (L.tau c S) := by
    have := HC l n Ωs L h (upT u) (markT u) σ 74 n₀ _ _ (interval_onNative_mono hε' o1 hon) l3 hadm₃
      hlow (by rw [hSk]; exact hhigh) (by rw [hsize, l13])
    rwa [hSk] at this
  have hrun := HL l n Ωs P L l3 hadm₂ hlow hhigh hcmp
  -- the two failures
  have f1 : gridMeasure P (F ∩ (natEvent g (1 / u) h 3 u n₀ ∩
      {ω | ∃ j ≤ L.nT, ¬ (LegGood c O' (13 / 16) k Ch' CD L ω j ∧ L.NodeOK c S ω j)})) ≤
      ENNReal.ofReal (Real.exp (-(74 * upT u))) := by
    unfold CondFailP at hrun
    rw [l20, l19, l11] at hrun
    refine hrun.trans (mul_le_of_le_one_right zero_le ?_)
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      unfold gridMeasure; infer_instance
    exact prob_le_one
  have f2 : gridMeasure P (natEvent g (1 / u) h 3 u n₀ : Set (GridSpace (Site l) n Ωs))ᶜ ≤
      ENNReal.ofReal (Real.exp (-(74 * upT u))) := by
    refine (HE l u h (4 - dd) hu₀ hs.base hlogl n g n₀ Ωs P hg.start.1 (by
      have := hg.start.2
      unfold physTime at this
      linarith)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have : upT u ≤ u := z7.trans (mul_le_of_le_one_left hu0.le hδ1)
    linarith
  refine markRun_union ?_ hT1 f1 f2
  rintro ω ⟨hA, hbad⟩
  by_cases hH : ω ∈ (natEvent g (1 / u) h 3 u n₀ : Set (GridSpace (Site l) n Ωs))
  swap
  · exact Or.inr hH
  refine Or.inl ⟨hA, hH, ?_⟩
  by_contra hno
  refine hbad fun j hj0 hj1 => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj0
  have hG : LegGood c O' (13 / 16) k Ch' CD L ω i := by
    by_contra h1
    exact hno ⟨i, by rw [l9]; omega, fun h2 => h1 h2.1⟩
  obtain ⟨hpt, hdat⟩ := hstate ω i hj1 hG.alive
  have hel : L.el i = physTime g h (im + i) - markT u := by
    unfold Leg.el
    rw [htime, htime, Nat.add_zero, hi]; ring
  have hdev : L.dev i = legDev u (upT u) (physTime g h (im + i) - markT u) := by
    unfold Leg.dev legDev
    rw [hel, l11, hsize]
  have hSG := stateGood_leg hG
  have hroot := hG.root
  rw [hdat, l15, l14, l11, hsize, l12, l13, hdev, b2, b3] at hSG
  rw [hpt, l8, l1, l2] at hroot
  refine ⟨hroot, markRun_mono hSG ?_ ?_⟩
  · have h1 : Real.sqrt (upT u / u) ≤ Real.sqrt δ :=
      Real.sqrt_le_sqrt ((div_le_iff₀ hu0).2 z7)
    have h2 := mul_le_mul_of_nonneg_left h1 hCD.le
    linarith
  · have h1 := markRun_dev (s := physTime g h (im + i) - markT u) hu0 hT1 (by
      have := (markRun_time g h hj1).trans_eq hg.last
      linarith) z8
    have h2 : CD * legDev u (upT u) (physTime g h (im + i) - markT u) ≤ ε₀ / 2 * upT u := by
      calc _ ≤ CD * (4 * upT u * Real.sqrt δ) := mul_le_mul_of_nonneg_left h1 hCD.le
        _ = CD * Real.sqrt δ * (4 * upT u) := by ring
        _ ≤ ε₀ / 8 * (4 * upT u) := mul_le_mul_of_nonneg_right hCDδ (by linarith)
        _ = _ := by ring
    have h3 : O'.C * (1 + (2 * ε₁ * markT u + 1) + Cb * Real.log u) ≤ ε₀ / 2 * upT u := by
      have h4 : 1 + (2 * ε₁ * markT u + 1) + Cb * Real.log u ≤
          (2 + 2 * ε₁ + Cb) * (δ * upT u) := by
        have h5 := mul_le_mul_of_nonneg_left z6 (by positivity : 0 ≤ 2 * ε₁)
        have h6 := mul_le_mul_of_nonneg_left z4 hCb.le
        linarith
      calc _ ≤ O'.C * ((2 + 2 * ε₁ + Cb) * (δ * upT u)) := mul_le_mul_of_nonneg_left h4 hC'.le
        _ = δ * (2 * Cz) / 2 * upT u := by rw [hCz]; ring
        _ ≤ ε₀ / 2 * upT u := by
          have h5 := (le_div_iff₀ (by positivity)).1 d4
          exact mul_le_mul_of_nonneg_right (by linarith) hT0
    linarith

end AndersonEdge
