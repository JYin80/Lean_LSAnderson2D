module

public import AndersonEdge.Join.Premise
public import AndersonEdge.Strip.Outer

/-!
# The correlator in the logarithmic strip

(69.3) [disp:limit:3] on tori and on the plane, at both edges, and its form at distances comparable
with the side.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Auxiliary steps -/

/-- A torus of scaled side at least `b` has scaled side at least every `a ≤ b`. -/
private theorem stripMain_sideGE_mono {X : Space} {a b : ℝ} (hab : a ≤ b) (h : X.SideGE b) :
    X.SideGE a := by
  cases X with
  | plane => trivial
  | torus l hl => exact hab.trans h

/-- One row for the three ranges of `v`: a rate `a / N` with `N ≤ e^{C(1+|v|)}`, `a ≥ c`, and a
prefactor `A ≤ C (1+|v|)²`. -/
private theorem stripMain_row {A a N c C v h : ℝ} (hA : A ≤ C * (1 + |v|) ^ 2) (hC : 2 ≤ C)
    (hc : 0 < c) (hca : c ≤ a) (hN0 : 0 < N) (hN : N ≤ Real.exp (C * (1 + |v|))) (hh : 0 < h)
    (d : ℕ) :
    ENNReal.ofReal (A * Real.exp (-(a * (h * d / N)))) ≤
      ENNReal.ofReal (C * (1 + |v|) ^ C *
        Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |v|)))))) := by
  have h1 : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (1 + |v|) ^ 2 ≤ (1 + |v|) ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hC)
  have e2 : A ≤ C * (1 + |v|) ^ C := hA.trans (by gcongr)
  have e3 : c * (h * d) * Real.exp (-(C * (1 + |v|))) ≤ a * (h * d / N) := by
    have : Real.exp (-(C * (1 + |v|))) ≤ N⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hN0 hN
    have ha0 : 0 < a := hc.trans_le hca
    calc c * (h * d) * Real.exp (-(C * (1 + |v|))) ≤ a * (h * d) * N⁻¹ := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ C * (1 + |v|) ^ C := by positivity
  refine (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le).trans ?_
  gcongr

/-- `R e^{-a√R}` is below every power of `R`, uniformly for `R ≥ 1`. -/
private theorem stripMain_exp_beats {a : ℝ} (ha : 0 < a) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → R * Real.exp (-(a * Real.sqrt R)) ≤ C * R ^ (-D) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (D + 1)
  refine ⟨(2 * k).factorial / a ^ (2 * k), by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 := Real.pow_div_factorial_le_exp (a * Real.sqrt R) (by positivity) (2 * k)
  have h2 : (a * Real.sqrt R) ^ (2 * k) = a ^ (2 * k) * R ^ k := by
    rw [mul_pow, pow_mul (Real.sqrt R), Real.sq_sqrt hR0.le]
  rw [h2, div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg]
  have h3 : R * R ^ D ≤ R ^ k := by
    calc R * R ^ D = R ^ (D + 1) := by rw [Real.rpow_add hR0, Real.rpow_one, mul_comm]
      _ ≤ R ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hR hk
      _ = R ^ k := Real.rpow_natCast _ _
  have hE := Real.exp_pos (a * Real.sqrt R)
  have hQ : 0 < R ^ D := Real.rpow_pos_of_pos hR0 _
  rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ hE (by positivity)]
  calc R * (a ^ (2 * k) * R ^ D) = a ^ (2 * k) * (R * R ^ D) := by ring
    _ ≤ a ^ (2 * k) * R ^ k := by gcongr
    _ ≤ _ := by linarith

/-! ### (69.3) on the strip -/

/-- **(69.3) [disp:limit:3].** For `h ≤ h₀` and `|v| + 3 ≤ C₀⁻¹ log(1/h)`, for Borel `J` in
`[v - 2, v + 2]`, on tori of scaled side at least `e^{C₁(1+|v|)}` and on the plane, at both edges,
with a simple pure point family on the plane. The premises are the periodic tests of
§65.5 [ss:last-scale:5] and §66.3 [ss:growing:3]. The blocks have radius `10⌈1/h⌉` sites and
contain the squares of bounded scaled diameter of the text. -/
theorem strip_correlator (hL : LastTest) (hG : GrowTest) : ∃ C₀ C₁ h₀ c C : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < C₁ ∧ 0 < h₀ ∧ h₀ ≤ 1 / 4 ∧ 0 < c ∧ 0 < C ∧ ∀ h v : ℝ, 0 < h → h ≤ h₀ →
      |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h) → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
        J ⊆ Set.Icc (v - 2) (v + 2) → PlaneLocalized (invDisorder h) (branchSet sg h J) ∧
          ∀ X : Space, X.SideGE (Real.exp (C₁ * (1 + |v|)) / h) →
            X.PairLe sg h J fun d => ENNReal.ofReal (C * (1 + |v|) ^ C *
              Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |v|)))))) := by
  obtain ⟨sX, co, Co, hsX, hco, hCo, hout⟩ := outer_pairs
  obtain ⟨Ca, hCa, hpairs⟩ := common_pairs (p := 1 / 16) (by norm_num) le_rfl
  obtain ⟨Cb, hCb, hloc⟩ := common_localized (p := 1 / 16) (by norm_num) le_rfl
  set Cp := max Ca Cb with hCp
  have hCp1 : 1 ≤ Cp := hCa.trans (le_max_left _ _)
  obtain ⟨CN, hCN, hgrow⟩ := grow_window hG
  obtain ⟨u₀, hu₀, hwin⟩ := hgrow (CN + 1) (by linarith) Cp (by linarith)
  set U := max (u₀ + 3) (sX + 4) with hU
  have hU0 : 0 ≤ U := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨N, lam₀, hN1, hlam₀, hlam₀', hbd⟩ := bounded_window hL (C := Cp) (by linarith) hU0 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := min (Real.log 2 / 8) co with hc
  have hc0 : 0 < c := lt_min (by positivity) hco
  set C := 9 * Cp + Cp * (2 + U) ^ 2 + N + (CN + 1) + Co with hC
  have hsq : 0 ≤ Cp * (2 + U) ^ 2 := by positivity
  have hC2 : 2 ≤ C := by linarith
  set C₁ := 1000 + 10 * N + (CN + 1) + 10 with hC₁
  refine ⟨2 * Real.pi, C₁, min lam₀ (1 / Real.sqrt sX), c, C, le_rfl, by linarith, ?_, ?_, hc0,
    by linarith, ?_⟩
  · have : 0 < Real.sqrt sX := Real.sqrt_pos.2 (by linarith)
    exact lt_min hlam₀ (by positivity)
  · exact (min_le_left _ _).trans hlam₀'
  intro h v hh hh₀ hv sg hsg J hJ hJv
  have hab := abs_nonneg v
  have hw1 : 1 ≤ 1 + |v| := by linarith
  have hh1 : h ≤ lam₀ := hh₀.trans (min_le_left _ _)
  have hh4 : h ≤ 1 / 4 := hh1.trans hlam₀'
  have hhs : h * Real.sqrt sX ≤ 1 := by
    have h1 : 0 < Real.sqrt sX := Real.sqrt_pos.2 (by linarith)
    have := hh₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ h1] at this
  -- a common window of size `N'`, prefactor `T`
  have hcommon : ∀ (T N' : ℝ) (J' : Set ℝ), CommonWindow Cp h (1 / 16) T N' J' →
      Cp * T ^ 2 ≤ C * (1 + |v|) ^ 2 → N' ≤ Real.exp (C * (1 + |v|)) →
      10 * N' ≤ Real.exp (C₁ * (1 + |v|)) →
      PlaneLocalized (invDisorder h) (branchSet sg h J') ∧
        ∀ X : Space, X.SideGE (Real.exp (C₁ * (1 + |v|)) / h) →
          X.PairLe sg h J' fun d => ENNReal.ofReal (C * (1 + |v|) ^ C *
            Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |v|)))))) := by
    intro T N' J' hw e1 e2 e3
    refine ⟨hloc Cp (le_max_right _ _) sg h T N' hsg J' hw, fun X hX => ?_⟩
    refine pairLe_mono X (fun d => ?_) (hpairs Cp (le_max_left _ _) sg h T N' hsg J' hw X
      (stripMain_sideGE_mono ?_ hX))
    · exact stripMain_row e1 hC2 hc0 (min_le_left _ _) (by linarith [hw.size]) e2 hh d
    · gcongr
  by_cases h1 : v ≤ -sX - 2
  · -- exterior
    obtain ⟨p1, p2⟩ := hout h hh hhs sg hsg J hJ fun u hu => by linarith [(hJv hu).2]
    refine ⟨p1, fun X hX => pairLe_mono X (fun d => ?_) (p2 X (stripMain_sideGE_mono ?_ hX))⟩
    · have := stripMain_row (A := Co) (a := co) (N := 1) (c := c) (C := C) (v := v) (h := h)
        (by nlinarith [one_le_pow₀ (n := 2) hw1]) hC2 hc0 (min_le_right _ _) one_pos
        (Real.one_le_exp (by positivity)) hh d
      simpa only [div_one] using this
    · gcongr
      have := Real.add_one_le_exp (C₁ * (1 + |v|))
      nlinarith
  by_cases h2 : u₀ + 1 ≤ v
  · -- growing range, two halves
    have hv0 : 0 ≤ v := by linarith
    have habs : |v| = v := abs_of_nonneg hv0
    have hedge : ∀ u ∈ J, u ≤ edgeShift h := fun u hu => by
      rw [le_edgeShift_iff]
      have h3 : u ≤ |v| + 3 := by linarith [(hJv hu).2]
      have h4 := h3.trans hv
      have hpi := Real.pi_pos
      rwa [le_inv_mul_iff₀ (by positivity)] at h4
    have hhalf : ∀ (u : ℝ) (J' : Set ℝ), MeasurableSet J' → J' ⊆ J → u₀ ≤ u → u ≤ v + 1 →
        (∀ x ∈ J', |x - u| ≤ 1) → PlaneLocalized (invDisorder h) (branchSet sg h J') ∧
        ∀ X : Space, X.SideGE (Real.exp (C₁ * (1 + |v|)) / h) →
          X.PairLe sg h J' fun d => ENNReal.ofReal (C * (1 + |v|) ^ C *
            Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |v|)))))) := by
      intro u J' hJ' hsub hu1 hu2 hJu
      have hu3 : u ≤ 1 + |v| := by
        rw [habs]
        linarith
      refine hcommon _ _ J' (hwin u h J' hu1 hh hh4 hJ' fun x hx => ⟨hedge x (hsub hx), hJu x hx⟩)
        ?_ ?_ ?_
      · have : (2 + u) ^ 2 ≤ 9 * (1 + |v|) ^ 2 := by nlinarith
        calc Cp * (2 + u) ^ 2 ≤ Cp * (9 * (1 + |v|) ^ 2) := by gcongr
          _ = 9 * Cp * (1 + |v|) ^ 2 := by ring
          _ ≤ C * (1 + |v|) ^ 2 := by
              gcongr
              linarith
      · refine Real.exp_le_exp.2 ?_
        exact mul_le_mul (by linarith) hu3 (by linarith) (by linarith)
      · have e10 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        calc 10 * Real.exp ((CN + 1) * u) ≤ Real.exp 10 * Real.exp ((CN + 1) * u) := by gcongr
          _ = Real.exp (10 + (CN + 1) * u) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    set J₁ := J ∩ Set.Iio v
    set J₂ := J ∩ Set.Ici v
    have m1 : MeasurableSet J₁ := hJ.inter measurableSet_Iio
    have m2 : MeasurableSet J₂ := hJ.inter measurableSet_Ici
    have hJ12 : J = J₁ ∪ J₂ := by
      rw [← Set.inter_union_distrib_left, Set.Iio_union_Ici, Set.inter_univ]
    have hdis : Disjoint J₁ J₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨_, a⟩ ⟨_, b⟩
      exact absurd a (not_lt.2 b)
    obtain ⟨p1, q1⟩ := hhalf (v - 1) J₁ m1 Set.inter_subset_left (by linarith) (by linarith)
      fun x hx => by
        have a := (hJv hx.1).1
        have b : x < v := hx.2
        rw [abs_le]
        constructor <;> linarith
    obtain ⟨p2, q2⟩ := hhalf (v + 1) J₂ m2 Set.inter_subset_left (by linarith) le_rfl
      fun x hx => by
        have a := (hJv hx.1).2
        have b : v ≤ x := hx.2
        rw [abs_le]
        constructor <;> linarith
    rw [hJ12]
    refine ⟨?_, fun X hX => pairLe_union X hsg hh m1 m2 hdis (q1 X hX) (q2 X hX)⟩
    have himg : branchSet sg h (J₁ ∪ J₂) = branchSet sg h J₁ ∪ branchSet sg h J₂ :=
      Set.image_union _ _ _
    rw [himg]
    exact planeLocalized_union ((measurableSet_branchSet_iff hsg hh _).2 m1)
      ((measurableSet_branchSet_iff hsg hh _).2 m2) p1 p2
  · -- bounded range
    have hUv : J ⊆ Set.Icc (-U) U := fun x hx => by
      have a := hJv hx
      have b1 := le_max_left (u₀ + 3) (sX + 4)
      have b2 := le_max_right (u₀ + 3) (sX + 4)
      rw [← hU] at b1 b2
      push Not at h1 h2
      exact ⟨by linarith [a.1], by linarith [a.2]⟩
    refine hcommon _ _ J (hbd h J hh hh1 hJ hUv) ?_ ?_ ?_
    · nlinarith [one_le_pow₀ (n := 2) hw1]
    · have := Real.add_one_le_exp (C * (1 + |v|))
      nlinarith
    · have := Real.add_one_le_exp (C₁ * (1 + |v|))
      nlinarith

/-- **(69.3) [disp:limit:3] at distances comparable with the comparison size**, end of the paragraph
after the display: for `R ≥ e^{C₂(1+|v|)}` the bound at scaled distance at least `c' R` is
`C R^{-D} |J|`, on tori of scaled side at least `R / 2` and on the plane. `C₂` is chosen before `c'`
and `D`. -/
theorem strip_far (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ C₂ : ℝ, 2 * Real.pi ≤ C₀ ∧ 0 < h₀ ∧
    h₀ ≤ 1 / 4 ∧ 0 < C₂ ∧ ∀ c' D : ℝ, 0 < c' → ∃ C : ℝ, 0 < C ∧ ∀ h v R : ℝ, 0 < h → h ≤ h₀ →
      |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h) → Real.exp (C₂ * (1 + |v|)) ≤ R → ∀ sg, IsEdgeSign sg →
        ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc (v - 2) (v + 2) → ∀ X : Space,
          X.SideGE (R / (2 * h)) → X.PairLe sg h J fun d =>
            ENNReal.ofReal (if c' * R ≤ h * d then C * R ^ (-D) else C * R) := by
  obtain ⟨C₀, C₁, h₀, c, C, hC₀, hC₁, hh₀, hh₀', hc, hC, H⟩ := strip_correlator hL hG
  refine ⟨C₀, h₀, 2 * C + C₁ + 1, hC₀, hh₀, hh₀', by positivity, fun c' D hc' => ?_⟩
  obtain ⟨C', hC', hexp⟩ := stripMain_exp_beats (a := c * c') (by positivity) D
  refine ⟨C * C' + C, by positivity, ?_⟩
  intro h v R hh hhh hv hR sg hsg J hJ hJv X hX
  set w := 1 + |v| with hw
  have hw1 : 1 ≤ w := by linarith [abs_nonneg v]
  have hw0 : 0 < w := by linarith
  have r1 : Real.exp (C₁ * w) ≤ R / 2 := by
    have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : Real.exp (C₁ * w) * Real.exp 1 ≤ R := by
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.2 (by nlinarith)).trans hR
    nlinarith [Real.exp_pos (C₁ * w)]
  have hR1 : 1 ≤ R := (Real.one_le_exp (by positivity)).trans hR
  have hR0 : 0 < R := by linarith
  have r2 : Real.exp (C * w) ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul]
    refine (Real.exp_le_exp.2 ?_).trans hR
    push_cast
    nlinarith
  have r3 : w ^ C ≤ R := by
    have : w ^ C ≤ Real.exp (C * w) := by
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow hw0.le (by linarith [Real.add_one_le_exp w]) hC.le
    refine this.trans (r2.trans ?_)
    exact Real.sqrt_le_iff.2 ⟨hR0.le, by nlinarith⟩
  refine pairLe_mono X (fun d => ?_) ((H h v hh hhh hv sg hsg J hJ hJv).2 X ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have hpre : C * w ^ C ≤ C * R := by gcongr
    split_ifs with hd
    · have r4 : c * c' * Real.sqrt R ≤ c * (h * d) * Real.exp (-(C * w)) := by
        have i1 : (Real.sqrt R)⁻¹ ≤ Real.exp (-(C * w)) := by
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) r2
        have i2 : Real.sqrt R = R * (Real.sqrt R)⁻¹ := by
          have : Real.sqrt R ≠ 0 := (Real.sqrt_pos.2 hR0).ne'
          field_simp
          exact Real.sq_sqrt hR0.le
        calc c * c' * Real.sqrt R = c * (c' * R) * (Real.sqrt R)⁻¹ := by
              nth_rewrite 1 [i2]
              ring
          _ ≤ _ := by gcongr
      calc C * w ^ C * Real.exp (-(c * (h * d) * Real.exp (-(C * w))))
          ≤ C * R * Real.exp (-(c * c' * Real.sqrt R)) := by gcongr
        _ = C * (R * Real.exp (-(c * c' * Real.sqrt R))) := by ring
        _ ≤ C * (C' * R ^ (-D)) := mul_le_mul_of_nonneg_left (hexp R hR1) hC.le
        _ ≤ (C * C' + C) * R ^ (-D) := by
            have : 0 < R ^ (-D) := Real.rpow_pos_of_pos hR0 _
            nlinarith
    · have e1 : Real.exp (-(c * (h * d) * Real.exp (-(C * w)))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      calc C * w ^ C * Real.exp (-(c * (h * d) * Real.exp (-(C * w)))) ≤ C * R * 1 := by gcongr
        _ ≤ (C * C' + C) * R := by nlinarith [mul_pos hC hC']
  · refine stripMain_sideGE_mono ?_ hX
    rw [mul_comm 2 h, ← div_div, div_right_comm]
    gcongr

/-- **(69.3) [disp:limit:3] at a fixed `v`** beats every power of `P = e^{√R}`, as used in
§71.1 [ss:support:1]: at scaled distance at least `c' R` the bound is `C e^{-D√R} |J|`. -/
theorem strip_support (hL : LastTest) (hG : GrowTest) (v c' D : ℝ) (hc' : 0 < c') :
    ∃ C h₀ R₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h R : ℝ, 0 < h → h ≤ h₀ → R₀ ≤ R →
      ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc (v - 2) (v + 2) →
        ∀ X : Space, X.SideGE (R / (2 * h)) → X.PairLe sg h J fun d => ENNReal.ofReal
          (if c' * R ≤ h * d then C * Real.exp (Real.sqrt R) ^ (-D) else C) := by
  obtain ⟨C₀, C₁, h₀, c, C, hC₀, hC₁, hh₀, hh₀', hc, hC, H⟩ := strip_correlator hL hG
  set w := 1 + |v| with hw
  have hw1 : 1 ≤ w := by linarith [abs_nonneg v]
  have hpi := Real.pi_pos
  have hC00 : 0 < C₀ := by linarith
  set κ := c * c' * Real.exp (-(C * w)) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨C * w ^ C, min h₀ (Real.exp (-(C₀ * (|v| + 3)))),
    max (2 * Real.exp (C₁ * w)) ((|D| / κ) ^ 2), by positivity,
    lt_min hh₀ (Real.exp_pos _), ?_⟩
  intro h R hh hhh hR sg hsg J hJ hJv X hX
  have hR1 : 2 * Real.exp (C₁ * w) ≤ R := (le_max_left _ _).trans hR
  have hR2 : (|D| / κ) ^ 2 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hv : |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h) := by
    rw [le_inv_mul_iff₀ hC00, one_div, Real.log_inv]
    have := Real.log_le_log hh (hhh.trans (min_le_right _ _))
    rw [Real.log_exp] at this
    linarith
  refine pairLe_mono X (fun d => ?_)
    ((H h v hh (hhh.trans (min_le_left _ _)) hv sg hsg J hJ hJv).2 X ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hd
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      have s1 : |D| ≤ κ * Real.sqrt R := by
        rw [← div_le_iff₀' hκ0]
        exact Real.le_sqrt_of_sq_le hR2
      have s2 : Real.sqrt R * D ≤ κ * R := by
        have : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
        calc Real.sqrt R * D ≤ Real.sqrt R * (κ * Real.sqrt R) := by
              gcongr
              exact (le_abs_self D).trans s1
          _ = κ * (Real.sqrt R * Real.sqrt R) := by ring
          _ = κ * R := by rw [Real.mul_self_sqrt hR0.le]
      have s3 : κ * R ≤ c * (h * d) * Real.exp (-(C * w)) := by
        calc κ * R = c * (c' * R) * Real.exp (-(C * w)) := by
              rw [hκ]
              ring
          _ ≤ _ := by gcongr
      linarith
    · refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (by positivity)
  · refine stripMain_sideGE_mono ?_ hX
    rw [mul_comm 2 h, ← div_div, div_right_comm]
    gcongr
    linarith

end AndersonEdge
