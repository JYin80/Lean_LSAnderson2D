module

public import AndersonEdge.Common.DiffEq
public import AndersonEdge.Common.HostCharts
public import AndersonEdge.Common.TestDecay

/-!
# The net for the sources of a failure

§25.5 [sub:common-path-5]: a net for the vectors `ξ = μe_j − Δ_SW` in the norm of
`(R⁰G⁰ξ, (G⁰ξ)|_D)` that keeps the whole range of `Δ_S`; its logarithm is `C(t + tr_t + log u)`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- The square of the norm `‖R⁰G⁰ξ‖² + ‖G⁰ξ‖²_{L²(D, μ)}` of §25.5 [sub:common-path-5], with the
cell area `h²` in the second term. -/
def pairSq {l : ℕ} [NeZero l] (d : RespData l) (h : ℝ) (D : Finset (Site l)) (ξ : Site l → ℂ) : ℝ :=
  l2sq ((Rmat d * d.G) *ᵥ ξ) + h ^ 2 * ∑ x ∈ D, ‖(d.G *ᵥ ξ) x‖ ^ 2

/-- The dual vector `z₁ = (G⁰)*(R⁰o + h1_Dp)` of §25.5 [sub:common-path-5]. -/
def dualVec {l : ℕ} [NeZero l] (d : RespData l) (h : ℝ) (D : Finset (Site l)) (o p : Site l → ℂ) :
    Site l → ℂ :=
  d.Gᴴ *ᵥ (Rmat d *ᵥ o + fun x => if x ∈ D then (h : ℂ) * p x else 0)

/-! ### Sizes -/

/-- For large `u` every `t ≥ u^{0.00016}` is large and `Cd log u` is small against `t`,
§25.5 [sub:common-path-5]. -/
private lemma rangeNet_large (Cd T₀ : ℝ) : ∃ u₁ : ℝ, 1 < u₁ ∧ ∀ u t : ℝ, u₁ ≤ u →
    u ^ (0.00016 : ℝ) ≤ t → T₀ ≤ t ∧ Cd / 2 * Real.log u ≤ t / 100 := by
  have hc : (0 : ℝ) < 1 / (50 * (|Cd| + 1)) := by positivity
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound hc
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).eventually_ge_atTop T₀
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (h1.and (h2.and (Filter.eventually_ge_atTop (2 : ℝ))))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u t hu ht => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hu₁ u ((le_max_left _ _).trans hu)
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hpow : 0 ≤ u ^ (0.00016 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at e1
  refine ⟨e2.trans ht, ?_⟩
  have h3 : |Cd| * (1 / (50 * (|Cd| + 1))) ≤ 1 / 50 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg Cd]
  have h4 : |Cd| * Real.log u ≤ 1 / 50 * u ^ (0.00016 : ℝ) := by
    calc |Cd| * Real.log u ≤ |Cd| * (1 / (50 * (|Cd| + 1)) * u ^ (0.00016 : ℝ)) :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ = |Cd| * (1 / (50 * (|Cd| + 1))) * u ^ (0.00016 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hpow
  have h5 : Cd * Real.log u ≤ |Cd| * Real.log u := mul_le_mul_of_nonneg_right (le_abs_self _) hlog
  linarith

/-- The size of the vector `𝒯e_x` of §25.5 [sub:common-path-5] is at most `2e^{t/50}`. -/
private lemma rangeNet_amp {u t α Cd : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hα : α ≤ 1 / 100)
    (hlog : Cd / 2 * Real.log u ≤ t / 100) :
    Real.exp (α * t / 2) + Real.sqrt (u ^ Cd) * Real.exp (α * t) ≤ 2 * Real.exp (t / 50) := by
  have h1 : Real.sqrt (u ^ Cd) = Real.exp (Cd / 2 * Real.log u) := by
    rw [Real.rpow_def_of_pos hu, show Real.log u * Cd = Cd / 2 * Real.log u + Cd / 2 * Real.log u by
      ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have h2 : α * t ≤ t / 100 := by
    calc α * t ≤ 1 / 100 * t := mul_le_mul_of_nonneg_right hα ht
      _ = t / 100 := by ring
  have h3 : Real.exp (α * t / 2) ≤ Real.exp (t / 50) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.sqrt (u ^ Cd) * Real.exp (α * t) ≤ Real.exp (t / 50) := by
    rw [h1, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  linarith

/-- The mesh `√(u/M)` and the mesh `h` of the physical path, (15.4) [eq:dictionary]:
`√(u/M) ≤ h ≤ (5/4)√(u/M)` for `T ≥ 2`. -/
private lemma rangeNet_mesh {u T M dd h : ℝ} (hu : 0 < u) (hT : 2 ≤ T) (hg : EdgeGrid u T M dd h) :
    0 < annH u M ∧ annH u M ≤ h ∧ h ≤ 5 / 4 * annH u M := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hw : annH u M ^ 2 = u / M := Real.sq_sqrt (by positivity)
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have e : h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 := by
    rw [hsq, hw]
    field_simp
  refine ⟨hw0, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ hw0.le hh0.le two_ne_zero).1 ?_
    rw [← e]
    have := Real.exp_pos (-T)
    nlinarith [sq_nonneg h]
  · refine (pow_le_pow_iff_left₀ hh0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← e]
    have h1 : Real.exp (-T) ≤ 9 / 25 := by
      have h2 : Real.exp (-T) ≤ Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
      nlinarith [Real.exp_pos (-1)]
    nlinarith [sq_nonneg h]

/-! ### The torus -/

/-- The distance of two classes is at most the size of any integer that represents their
difference, §2 [sec:results]. -/
private lemma rangeNet_cyc_le {n : ℕ} [NeZero n] (a b : ZMod n) (D : ℤ)
    (h : (D : ZMod n) = a - b) : cyclicDist a b ≤ D.natAbs := by
  have e : cyclicDist a b = (a - b).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [e]
  exact ZMod.natAbs_min_of_le_div_two n _ _ (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

/-- The distance of two classes is the size of the centred representative of their difference,
§2 [sec:results]. -/
private lemma rangeNet_cyc_eq {n : ℕ} [NeZero n] (a b : ZMod n) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h0
  · simp [h0]
  · rfl

/-- The triangle inequality for the distance of two classes, §2 [sec:results]. -/
private lemma rangeNet_cyc_tri {n : ℕ} [NeZero n] (a b c : ZMod n) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  have h := rangeNet_cyc_le a c ((a - b).valMinAbs + (b - c).valMinAbs)
    (by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring)
  rw [rangeNet_cyc_eq a b, rangeNet_cyc_eq b c]
  exact h.trans (Int.natAbs_add_le _ _)

/-- The distance of two classes is symmetric, §2 [sec:results]. -/
private lemma rangeNet_cyc_comm {n : ℕ} (a b : ZMod n) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist
  rw [min_comm]

/-- The triangle inequality on the torus, §2 [sec:results]. -/
private lemma rangeNet_tri {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z :=
  max_le ((rangeNet_cyc_tri x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((rangeNet_cyc_tri x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The distance on the torus is symmetric, §2 [sec:results]. -/
private lemma rangeNet_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist
  rw [rangeNet_cyc_comm x.1, rangeNet_cyc_comm x.2]

/-- Two sites of the torus at distance zero coincide, §2 [sec:results]. -/
private lemma rangeNet_zero {l : ℕ} [NeZero l] (x y : Site l) (h : torusDist x y = 0) :
    x = y := by
  have h1 : cyclicDist x.1 y.1 = 0 := Nat.le_zero.1 ((le_max_left _ _).trans h.le)
  have h2 : cyclicDist x.2 y.2 = 0 := Nat.le_zero.1 ((le_max_right _ _).trans h.le)
  rw [rangeNet_cyc_eq, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h1 h2
  exact Prod.ext h1 h2

/-- A set within distance `n` of a site has a subset with at most `(2⌊n/q⌋ + 2)²` points that is
within distance `q − 1` of each of its points: one point in each square of side `q`,
§25.5 [sub:common-path-5]. -/
private lemma rangeNet_boxes {l : ℕ} [NeZero l] (F : Finset (Site l)) (s : Site l) (n q : ℕ)
    (hq : 0 < q) (hF : ∀ x ∈ F, torusDist x s ≤ n) :
    ∃ Nf : Finset (Site l), Nf ⊆ F ∧ Nf.card ≤ (2 * (n / q) + 2) ^ 2 ∧
      ∀ x ∈ F, ∃ y ∈ Nf, torusDist x y ≤ q - 1 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Site l → ℤ × ℤ, ∀ x, b x =
      ((x.1 - s.1).valMinAbs / (q : ℤ), (x.2 - s.2).valMinAbs / (q : ℤ)) :=
    ⟨_, fun _ => rfl⟩
  have hrep : ∀ k ∈ F.image b, ∃ y ∈ F, b y = k := fun k hk => Finset.mem_image.1 hk
  choose! rep h1 h2 using hrep
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  refine ⟨(F.image b).image rep, ?_, ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact h1 k hk
  · have hcoord : ∀ v : ℤ, v.natAbs ≤ n →
        v / (q : ℤ) ∈ Finset.Icc (-((n / q : ℕ) : ℤ) - 1) ((n / q : ℕ) : ℤ) := by
      intro v hv
      have hlt : (n : ℤ) < (((n / q : ℕ) : ℤ) + 1) * q := by
        have := Nat.lt_div_mul_add (a := n) hq
        have e : ((n / q : ℕ) : ℤ) * q + q = (((n / q : ℕ) : ℤ) + 1) * q := by ring
        rw [← e]
        exact_mod_cast this
      have hv' : v ≤ n ∧ -(n : ℤ) ≤ v := by omega
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · refine Int.le_ediv_of_mul_le hqz ?_
        have e : (-((n / q : ℕ) : ℤ) - 1) * q = -((((n / q : ℕ) : ℤ) + 1) * q) := by ring
        rw [e]
        linarith [hv'.2]
      · exact Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul hqz (by linarith [hv'.1]))
    have hsub : F.image b ⊆ Finset.Icc (-((n / q : ℕ) : ℤ) - 1) ((n / q : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((n / q : ℕ) : ℤ) - 1) ((n / q : ℕ) : ℤ) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      rw [hb, Finset.mem_product]
      refine ⟨hcoord _ ?_, hcoord _ ?_⟩
      · rw [← rangeNet_cyc_eq]
        exact (le_max_left _ _).trans (hF x hx)
      · rw [← rangeNet_cyc_eq]
        exact (le_max_right _ _).trans (hF x hx)
    refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans_eq ?_)
    have e : (((n / q : ℕ) : ℤ) + 1 - (-((n / q : ℕ) : ℤ) - 1)).toNat = 2 * (n / q) + 2 := by omega
    rw [Finset.card_product, Int.card_Icc, e, sq]
  · have hk : b x ∈ F.image b := Finset.mem_image_of_mem _ hx
    refine ⟨rep (b x), Finset.mem_image_of_mem _ hk, ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, y = rep (b x) := ⟨_, rfl⟩
    have h := h2 _ hk
    rw [← hy] at h ⊢
    rw [hb y, hb x, Prod.mk.injEq] at h
    have key : ∀ (a c : ZMod l) (v w : ℤ), (v : ZMod l) - (w : ZMod l) = a - c →
        w / (q : ℤ) = v / (q : ℤ) → cyclicDist a c ≤ q - 1 := by
      intro a c v w hvw hqq
      refine (rangeNet_cyc_le a c (v - w) (by rw [Int.cast_sub]; exact hvw)).trans ?_
      have e1 := Int.emod_add_mul_ediv v q
      have e2 := Int.emod_add_mul_ediv w q
      rw [hqq] at e2
      have r1 := Int.emod_nonneg v hqz.ne'
      have r2 := Int.emod_nonneg w hqz.ne'
      have r3 := Int.emod_lt_of_pos v hqz
      have r4 := Int.emod_lt_of_pos w hqz
      omega
    refine max_le (key _ _ _ _ ?_ h.1) (key _ _ _ _ ?_ h.2)
    · rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring
    · rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring

/-! ### Charts -/

/-- A site near the centre of a chart is the image of a site of the chart with centred coordinates
at most the distance to the centre, §25.5 [sub:common-path-5]. -/
private lemma rangeNet_chart {l N : ℕ} [NeZero l] [NeZero N] (c x : Site l)
    (h : 2 * torusDist c x < N) :
    ∃ x' : Site N, Annular.chartMap c x' = x ∧ (Packet.cen x').1.natAbs ≤ torusDist c x ∧
      (Packet.cen x').2.natAbs ≤ torusDist c x := by
  have h1 : (x.1 - c.1).valMinAbs.natAbs ≤ torusDist c x := by
    rw [← rangeNet_cyc_eq, rangeNet_cyc_comm]
    exact le_max_left _ _
  have h2 : (x.2 - c.2).valMinAbs.natAbs ≤ torusDist c x := by
    rw [← rangeNet_cyc_eq, rangeNet_cyc_comm]
    exact le_max_right _ _
  have hc : ∀ z : ℤ, z.natAbs ≤ torusDist c x → (z : ZMod N).valMinAbs = z := fun z hz =>
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  refine ⟨(((x.1 - c.1).valMinAbs : ZMod N), ((x.2 - c.2).valMinAbs : ZMod N)), ?_, ?_, ?_⟩
  · unfold Annular.chartMap Packet.cen
    simp only [hc _ h1, hc _ h2, ZMod.coe_valMinAbs]
    refine Prod.ext ?_ ?_ <;> simp
  · unfold Packet.cen
    rw [hc _ h1]
    exact h1
  · unfold Packet.cen
    rw [hc _ h2]
    exact h2

/-- The centred coordinates grow by at most the distance, §25.5 [sub:common-path-5]. -/
private lemma rangeNet_cen {N : ℕ} [NeZero N] (x' w' : Site N) :
    (Packet.cen w').1.natAbs ≤ torusDist x' w' + (Packet.cen x').1.natAbs ∧
      (Packet.cen w').2.natAbs ≤ torusDist x' w' + (Packet.cen x').2.natAbs := by
  have key : ∀ a b : ZMod N, a.valMinAbs.natAbs ≤ cyclicDist b a + b.valMinAbs.natAbs := by
    intro a b
    have h := rangeNet_cyc_tri a b 0
    rw [rangeNet_cyc_eq a 0, rangeNet_cyc_eq b 0, rangeNet_cyc_comm a b, sub_zero, sub_zero] at h
    exact h
  exact ⟨(key _ _).trans (Nat.add_le_add_right (le_max_left _ _) _),
    (key _ _).trans (Nat.add_le_add_right (le_max_right _ _) _)⟩

/-- The annular pencil on a chart at a row of the pencil of the host, §25.5 [sub:common-path-5]. -/
private lemma rangeNet_pencil {l : ℕ} [NeZero l] (w₀ dd : ℝ) (Z : Site l → ℝ) (z g : Site l → ℂ)
    (w : Site l) (b : ℂ) (hrow : (Anderson2D.hopping l *ᵥ z) w + ((Z w : ℝ) : ℂ) * z w -
      ((4 - dd : ℝ) : ℂ) * z w - b * z w = g w) :
    Annular.annPen w₀ 1 (dd / w₀ ^ 2) (fun y => Z y / w₀ ^ 2) z w =
      -((w₀ : ℂ) ^ 2)⁻¹ * (g w + b * z w) := by
  have hop : (Anderson2D.hopping l *ᵥ z) w =
      z (w + (1, 0)) + z (w - (1, 0)) + z (w + (0, 1)) + z (w - (0, 1)) := by
    simp only [Matrix.mulVec, dotProduct, Anderson2D.hopping, Matrix.of_apply, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hop] at hrow
  rw [← hrow]
  simp only [Annular.annPen, Annular.annLap, inv_one, one_mul]
  push_cast
  ring

/-! ### The map and its dual -/

/-- The Ward identity, column by column, at a positive solution, §25.5 [sub:common-path-5]. -/
private lemma rangeNet_ward {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    (x : Site l) : ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 = d.y x := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = (Stage.realL d).map Complex.ofReal - Complex.I • 1 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hCu : IsUnit d.C.det := by
    by_contra h
    rw [nonsing_inv_apply_not_isUnit _ h, hM] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp at this
  have hMC : M * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hCu
  have hward : ∀ v, l2sq v = (star (M *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hLH : ((Stage.realL d).map Complex.ofReal).IsHermitian := by
      refine IsHermitian.ext fun x z => ?_
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hL.apply]
    have e2 : (star (((Stage.realL d).map Complex.ofReal) *ᵥ v) ⬝ᵥ v).im = 0 := by
      have h := hLH.im_star_dotProduct_mulVec_self v
      rw [star_mulVec, hLH.eq, ← dotProduct_mulVec]
      exact h
    have e3 : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul, sub_dotProduct,
      smul_dotProduct, e3, Complex.sub_im, e2, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  have h1 : M *ᵥ (d.C *ᵥ Pi.single x 1) = Pi.single x 1 := by
    rw [mulVec_mulVec, hMC, one_mulVec]
  have h2 := hward (d.C *ᵥ Pi.single x 1)
  rw [h1, ← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h2
  have h3 : ∀ z, ‖d.C.col x z‖ ^ 2 = d.β * d.y x * (d.β * d.y z * ‖d.G z x‖ ^ 2) := fun z => by
    have e : d.C.col x z =
        (d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * d.G z x * (Real.sqrt (d.y x) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy x).le]
    ring
  have h4 : (d.C.col x x).im = d.β * d.y x * d.y x := by
    have e : d.C.col x x =
        (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) := rfl
    have e' : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have e'' : (d.G x x).im = d.y x := by rw [← hν x]; rfl
    rw [e, show (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) =
        ((d.β * d.y x : ℝ) : ℂ) * d.G x x by push_cast; rw [← e']; ring,
      Complex.im_ofReal_mul, e'']
  have h5 : l2sq (d.C.col x) = d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 := by
    unfold l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => h3 z
  rw [h5, h4] at h2
  exact mul_left_cancel₀ (mul_pos hβ (hy x)).ne' h2

/-- The map `𝒯ξ = (R⁰G⁰ξ, h1_DG⁰ξ)` of §25.5 [sub:common-path-5]: its squared norm is `pairSq`,
and its adjoint is `dualVec`. -/
private lemma rangeNet_map {l : ℕ} [NeZero l] (d : RespData l) (h : ℝ) (D : Finset (Site l)) :
    ∃ T : (Site l → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site l ⊕ Site l),
      (∀ ξ, ‖T ξ‖ ^ 2 = pairSq d h D ξ) ∧
      ∀ (v : EuclideanSpace ℂ (Site l ⊕ Site l)) (ξ : Site l → ℂ), inner ℂ v (T ξ) =
        star (dualVec d h D (fun x => v (Sum.inl x)) fun x => v (Sum.inr x)) ⬝ᵥ ξ := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℂ,
      A = diagonal fun x => if x ∈ D then (h : ℂ) else 0 := ⟨_, rfl⟩
  have hAv : ∀ (p : Site l → ℂ) x, (A *ᵥ p) x = if x ∈ D then (h : ℂ) * p x else 0 := by
    intro p x
    rw [hA, mulVec_diagonal]
    split_ifs <;> simp
  let T : (Site l → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site l ⊕ Site l) :=
    { toFun := fun ξ => WithLp.toLp 2 (Sum.elim ((Rmat d * d.G) *ᵥ ξ) ((A * d.G) *ᵥ ξ))
      map_add' := fun a b => by
        ext i
        rcases i with i | i <;> simp [mulVec_add]
      map_smul' := fun c a => by
        ext i
        rcases i with i | i <;> simp [mulVec_smul] }
  have hTl : ∀ ξ a, (T ξ) (Sum.inl a) = ((Rmat d * d.G) *ᵥ ξ) a := fun _ _ => rfl
  have hTr : ∀ ξ a, (T ξ) (Sum.inr a) = ((A * d.G) *ᵥ ξ) a := fun _ _ => rfl
  refine ⟨T, fun ξ => ?_, fun v ξ => ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [hTl, hTr]
    unfold pairSq l2sq
    congr 1
    have e : ∀ a, ‖((A * d.G) *ᵥ ξ) a‖ ^ 2 =
        if a ∈ D then h ^ 2 * ‖(d.G *ᵥ ξ) a‖ ^ 2 else 0 := fun a => by
      rw [← mulVec_mulVec, hAv]
      split_ifs
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
    simp only [e]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  · obtain ⟨o, ho⟩ : ∃ o : Site l → ℂ, o = fun x => v (Sum.inl x) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Site l → ℂ, p = fun x => v (Sum.inr x) := ⟨_, rfl⟩
    rw [← ho, ← hp]
    have hR : (Rmat d)ᴴ = Rmat d := by
      unfold Rmat
      rw [diagonal_conjTranspose]
      congr 1
      funext a
      exact Complex.conj_ofReal _
    have hAH : Aᴴ = A := by
      rw [hA, diagonal_conjTranspose]
      congr 1
      funext a
      rw [Pi.star_apply]
      split_ifs <;> simp
    have hz : dualVec d h D o p = (Rmat d * d.G)ᴴ *ᵥ o + (A * d.G)ᴴ *ᵥ p := by
      have e : (fun x => if x ∈ D then (h : ℂ) * p x else 0) = A *ᵥ p := by
        funext x
        rw [hAv]
      unfold dualVec
      rw [e, mulVec_add, mulVec_mulVec, mulVec_mulVec, conjTranspose_mul, conjTranspose_mul, hR,
        hAH]
    have hstar : ∀ (B : Matrix (Site l) (Site l) ℂ) (q : Site l → ℂ),
        star (Bᴴ *ᵥ q) ⬝ᵥ ξ = star q ⬝ᵥ (B *ᵥ ξ) := fun B q => by
      rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
    rw [hz, star_add, add_dotProduct, hstar, hstar, PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, hTl, hTr, ho, hp, dotProduct, Pi.star_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]; rfl

/-- The columns of `𝒯` of §25.5 [sub:common-path-5]: `‖𝒯e_x‖²` by the Ward identity in the first
entry and the cap on the entries in the second. -/
private lemma rangeNet_col {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    {α t h u Cd : ℝ} {D : Finset (Site l)}
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) (hu : 0 ≤ u)
    (hD : h ^ 2 * (D.card : ℝ) ≤ u ^ Cd) (x : Site l) :
    pairSq d h D (Pi.single x 1) ≤
      (Real.exp (α * t / 2) + Real.sqrt (u ^ Cd) * Real.exp (α * t)) ^ 2 := by
  have hy : ∀ a, 0 < d.y a := hd.2.2.1
  have hβ : 0 < d.β := hd.2.1
  have hG : ∀ a b, ‖d.G a b‖ ≤ Real.exp (α * t) := fun a b => by
    have := one_div_pos.2 (hy a)
    linarith [hcap a b]
  have h1 : l2sq ((Rmat d * d.G) *ᵥ Pi.single x 1) = d.y x := by
    rw [← rangeNet_ward hd x]
    unfold l2sq
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ((Rmat d * d.G) *ᵥ Pi.single x 1) a =
        ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.G a x := by
      rw [mulVec_single_one]
      unfold Rmat
      exact diagonal_mul _ _ _ _
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos hβ (hy a)).le]
  have h2 : d.y x ≤ Real.exp (α * t) := by
    have e : d.y x = (d.G x x).im := by rw [← hd.2.2.2.1 x]; rfl
    exact e ▸ (Complex.im_le_norm _).trans (hG x x)
  have h3 : h ^ 2 * ∑ a ∈ D, ‖(d.G *ᵥ Pi.single x 1) a‖ ^ 2 ≤
      u ^ Cd * Real.exp (α * t) ^ 2 := by
    have h4 : ∑ a ∈ D, ‖(d.G *ᵥ Pi.single x 1) a‖ ^ 2 ≤ (D.card : ℝ) * Real.exp (α * t) ^ 2 := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
      rw [mulVec_single_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG a x) 2
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg h)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  have h5 : Real.exp (α * t) = Real.exp (α * t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have h6 : Real.sqrt (u ^ Cd) ^ 2 = u ^ Cd := Real.sq_sqrt (Real.rpow_nonneg hu _)
  unfold pairSq
  rw [h1]
  have h7 : 0 ≤ Real.exp (α * t / 2) * (Real.sqrt (u ^ Cd) * Real.exp (α * t)) := by positivity
  have h8 : (Real.sqrt (u ^ Cd) * Real.exp (α * t)) ^ 2 = u ^ Cd * Real.exp (α * t) ^ 2 := by
    rw [mul_pow, h6]
  nlinarith

/-- A dual vector of norm at most one is bounded by the largest column of `𝒯`,
§25.5 [sub:common-path-5]. -/
private lemma rangeNet_sup {l : ℕ} [NeZero l] {d : RespData l} {h A : ℝ} {D : Finset (Site l)}
    (T : (Site l → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site l ⊕ Site l))
    (hT : ∀ (v : EuclideanSpace ℂ (Site l ⊕ Site l)) (ξ : Site l → ℂ), inner ℂ v (T ξ) =
      star (dualVec d h D (fun x => v (Sum.inl x)) fun x => v (Sum.inr x)) ⬝ᵥ ξ)
    (hA : ∀ x, ‖T (Pi.single x 1)‖ ≤ A) (o p : Site l → ℂ)
    (hop : (∑ a, ‖o a‖ ^ 2) + ∑ a, ‖p a‖ ^ 2 ≤ 1) (x : Site l) : ‖dualVec d h D o p x‖ ≤ A := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ (Site l ⊕ Site l), v = WithLp.toLp 2 (Sum.elim o p) :=
    ⟨_, rfl⟩
  have hvo : (fun x => v (Sum.inl x)) = o := by rw [hv]; rfl
  have hvp : (fun x => v (Sum.inr x)) = p := by rw [hv]; rfl
  have hn : ‖v‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    have e1 : ∀ a, v (Sum.inl a) = o a := fun a => congrFun hvo a
    have e2 : ∀ a, v (Sum.inr a) = p a := fun a => congrFun hvp a
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [e1, e2]
    exact hop
  have h1 := hT v (Pi.single x 1)
  rw [hvo, hvp, dotProduct_single_one, Pi.star_apply] at h1
  calc ‖dualVec d h D o p x‖ = ‖inner ℂ v (T (Pi.single x 1))‖ := by rw [h1, norm_star]
    _ ≤ ‖v‖ * ‖T (Pi.single x 1)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * A := mul_le_mul hn (hA x) (norm_nonneg _) zero_le_one
    _ = A := one_mul A

/-! ### The rows and the forcing term -/

/-- Within the enlarged region of the component only its own residual meets a row, so a dual vector
orthogonal to the range solves the adjoint equation of the pencil without that residual,
§25.5 [sub:common-path-5]. -/
private lemma rangeNet_rows {l kt : ℕ} [NeZero l] [NeZero kt] {h t dd : ℝ}
    {Fa : TileIndex kt kt → Finset (Site l)} {R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    {X S : Finset (TileIndex kt kt)} {Z : Site l → ℝ} {d : RespData l} {z g : Site l → ℂ}
    {x : Site l} (hh : 0 < h) (ht : 1 ≤ t) (hR : ∀ a, RealSym (R a))
    (hsupp : ∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) (hSX : S ⊆ X)
    (hsep : ∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S), Real.exp (10 * t) < h * torusDist x z)
    (_ : Stage.SrcRoot d)
    (_ : IsUnit (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν).det)
    (hPz : (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)ᴴ *ᵥ z = g)
    (hker : tilePt R S *ᵥ z = 0)
    (hxS : ∃ s ∈ tileReg Fa S, h * torusDist x s ≤ 10 * Real.exp (3 * t)) :
    ∀ w, h * torusDist x w ≤ 5 / 4 → (Anderson2D.hopping l *ᵥ z) w + ((Z w : ℝ) : ℂ) * z w -
      ((4 - dd : ℝ) : ℂ) * z w - ((d.β : ℂ) * star (d.ν w)) * z w = g w := by
  classical
  have hHh : (respHam' (tileOp R X) Z).IsHermitian := by
    have h1 : (∑ a ∈ X, R a).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ => (hR a).1.eq
    refine (Probe.realSym_hopping.1.sub h1).add (isHermitian_diagonal_of_self_adjoint _ ?_)
    funext a
    exact Complex.conj_ofReal _
  have hPH : (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)ᴴ =
      respHam' (tileOp R X) Z - ((4 - dd : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        (d.β : ℂ) • diagonal (star d.ν) := by
    unfold fieldPencil
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, diagonal_conjTranspose, hHh.eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
  intro w hw
  have h0 : ((∑ a ∈ X, R a) *ᵥ z) w = 0 := by
    have h1 : (∑ a ∈ S, R a) *ᵥ z = 0 := hker
    have h2 : ((∑ a ∈ X \ S, R a) *ᵥ z) w = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      refine mul_eq_zero_of_left ?_ _
      beta_reduce
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a ha => ?_
      by_contra hne
      have hwa : w ∈ tileReg Fa (X \ S) := Finset.mem_biUnion.2 ⟨a, ha, (hsupp a w v hne).1⟩
      obtain ⟨s, hs, hxs⟩ := hxS
      have h3 := hsep s hs w hwa
      have h4 : (torusDist s w : ℝ) ≤ torusDist x s + torusDist x w := by
        have := rangeNet_tri s x w
        rw [rangeNet_comm s x] at this
        exact_mod_cast this
      have h5 : h * torusDist s w ≤ 10 * Real.exp (3 * t) + 5 / 4 := by
        refine (mul_le_mul_of_nonneg_left h4 hh.le).trans ?_
        rw [mul_add]
        exact add_le_add hxs hw
      have h6 : 10 * Real.exp (3 * t) + 5 / 4 ≤ Real.exp (10 * t) := by
        have h7 : Real.exp (10 * t) = Real.exp (3 * t) * Real.exp (7 * t) := by
          rw [← Real.exp_add]; ring_nf
        have h8 : 1 ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
        have h9 : 12 ≤ Real.exp (7 * t) := by
          have h11 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 7 * t by linarith)
          have h12 : (7 : ℝ) ^ 2 ≤ (7 * t) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
          linarith
        have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ Real.exp (3 * t))
        rw [h7]
        linarith
      linarith
    rw [← Finset.sum_sdiff hSX, add_mulVec, Pi.add_apply, h2, h1, Pi.zero_apply, add_zero]
  have h1 := congrFun hPz w
  rw [hPH, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, smul_eq_mul,
    Pi.star_apply] at h1
  have h2 : (respHam' (tileOp R X) Z *ᵥ z) w =
      (Anderson2D.hopping l *ᵥ z) w + ((Z w : ℝ) : ℂ) * z w := by
    unfold respHam' tileOp
    rw [add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply, mulVec_diagonal, h0, sub_zero]
  rw [h2] at h1
  rw [← h1]
  ring

/-- The forcing term `R⁰o + h1_Dp` has square sum at most `2h²`, §25.5 [sub:common-path-5]. -/
private lemma rangeNet_forcing {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    {h t α u : ℝ} {D : Finset (Site l)} {o p : Site l → ℂ}
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) (hh : 0 < h) (hu : 1 ≤ u)
    (ht : 0 ≤ t) (hα1 : α ≤ 1 / 100) (hβ : d.β = h ^ 2 * Real.exp (-t) / u)
    (hnorm : (∑ a, ‖o a‖ ^ 2) + ∑ a, ‖p a‖ ^ 2 ≤ 1) :
    ∑ w, ‖(Rmat d *ᵥ o + fun x => if x ∈ D then (h : ℂ) * p x else 0) w‖ ^ 2 ≤ 2 * h ^ 2 := by
  have hy : ∀ a, 0 < d.y a := hd.2.2.1
  have h1 : ∀ w, ‖(Rmat d *ᵥ o + fun x => if x ∈ D then (h : ℂ) * p x else 0) w‖ ^ 2 ≤
      2 * h ^ 2 * (‖o w‖ ^ 2 + ‖p w‖ ^ 2) := by
    intro w
    have h2 : ‖(Rmat d *ᵥ o) w‖ ≤ h * ‖o w‖ := by
      unfold Rmat
      rw [mulVec_diagonal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.sqrt_le_left hh.le, hβ]
      have h3 : d.y w ≤ Real.exp (α * t) := by
        have e : d.y w = (d.G w w).im := by rw [← hd.2.2.2.1 w]; rfl
        have := one_div_pos.2 (hy w)
        exact e ▸ (Complex.im_le_norm _).trans (by linarith [hcap w w])
      have h4 : Real.exp (-t) * Real.exp (α * t) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.2 ?_
        have := mul_le_mul_of_nonneg_right hα1 ht
        linarith
      calc h ^ 2 * Real.exp (-t) / u * d.y w
          ≤ h ^ 2 * Real.exp (-t) / 1 * Real.exp (α * t) := by
            refine mul_le_mul ?_ h3 (hy w).le (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) one_pos hu
        _ = h ^ 2 * (Real.exp (-t) * Real.exp (α * t)) := by ring
        _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = h ^ 2 := mul_one _
    have h5 : ‖if w ∈ D then (h : ℂ) * p w else 0‖ ≤ h * ‖p w‖ := by
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      · rw [norm_zero]; positivity
    have h6 : ‖(Rmat d *ᵥ o + fun x => if x ∈ D then (h : ℂ) * p x else 0) w‖ ≤
        h * ‖o w‖ + h * ‖p w‖ := by
      rw [Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add h2 h5)
    refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg (‖o w‖ - ‖p w‖))]
  refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_of_le_one_right (by positivity) hnorm

/-- The second norm on the unit ball of a chart of the source of the chart pencil,
§25.5 [sub:common-path-5]. -/
private lemma rangeNet_local {l N : ℕ} [NeZero l] [NeZero N] (hNl : N ≤ l) (c : Site l)
    (x' : Site N) {w₀ h E : ℝ} {f : Site N → ℂ} {g b : Site l → ℂ} (hw0 : 0 < w₀)
    (hw200 : w₀ ≤ 1 / 200) (hh : 0 ≤ h) (hhw : h ≤ 5 / 4 * w₀) (hE0 : 0 ≤ E)
    (hEw : E / w₀ ^ 2 ≤ 1 / 10)
    (hfw : ∀ w', w₀ * torusDist x' w' ≤ 1 → f w' = -((w₀ : ℂ) ^ 2)⁻¹ *
      (g (Annular.chartMap c w') + b (Annular.chartMap c w')))
    (hbE : ∀ w, ‖b w‖ ≤ E) (hgsum : ∑ w, ‖g w‖ ^ 2 ≤ 2 * h ^ 2) :
    Real.sqrt (Annular.ballSq w₀ x' 1 f) ≤ 3 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Site N),
      F = Finset.univ.filter fun w' => w₀ * torusDist x' w' ≤ 1 := ⟨_, rfl⟩
  have hFmem : ∀ w' ∈ F, w₀ * torusDist x' w' ≤ 1 := fun w' hw' => by
    rw [hF] at hw'
    exact (Finset.mem_filter.1 hw').2
  have hcard : (F.card : ℝ) * w₀ ^ 2 ≤ 81 / 16 := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊1 / w₀⌋₊ := ⟨_, rfl⟩
    have hnw : (n : ℝ) * w₀ ≤ 1 := by
      have h1 : (n : ℝ) ≤ 1 / w₀ := hn ▸ Nat.floor_le (by positivity)
      rwa [le_div_iff₀ hw0] at h1
    have hFn : ∀ w' ∈ F, torusDist w' x' ≤ n := fun w' hw' => by
      rw [rangeNet_comm, hn]
      refine Nat.le_floor ?_
      rw [le_div_iff₀' hw0]
      exact hFmem w' hw'
    obtain ⟨Nf, -, hNf, hcov⟩ := rangeNet_boxes F x' n 1 one_pos hFn
    have hsub : F ⊆ Nf := fun a ha => by
      obtain ⟨y, hy, hay⟩ := hcov a ha
      rwa [rangeNet_zero a y (by omega)]
    have h2 : F.card ≤ (2 * n + 2) ^ 2 := by
      have := (Finset.card_le_card hsub).trans hNf
      rwa [Nat.div_one] at this
    have h3 : (F.card : ℝ) ≤ (2 * n + 2) ^ 2 := by exact_mod_cast h2
    refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans ?_
    rw [← mul_pow, show (81 : ℝ) / 16 = (9 / 4) ^ 2 by norm_num]
    have h4 : (2 * (n : ℝ) + 2) * w₀ ≤ 9 / 4 := by
      have e : (2 * (n : ℝ) + 2) * w₀ = 2 * (n * w₀) + 2 * w₀ := by ring
      linarith
    exact pow_le_pow_left₀ (by positivity) h4 2
  have hfb : ∀ w' ∈ F, ‖f w'‖ ^ 2 ≤
      ((w₀ ^ 2)⁻¹) ^ 2 * (2 * (‖g (Annular.chartMap c w')‖ ^ 2 + E ^ 2)) := by
    intro w' hw'
    have h3 : ‖f w'‖ ≤ (w₀ ^ 2)⁻¹ * (‖g (Annular.chartMap c w')‖ + E) := by
      rw [hfw w' (hFmem w' hw'), norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hw0.le]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (hbE _)))
        (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : 2 * (‖g (Annular.chartMap c w')‖ ^ 2 + E ^ 2) =
        (‖g (Annular.chartMap c w')‖ + E) ^ 2 + (‖g (Annular.chartMap c w')‖ - E) ^ 2 := by ring
    linarith [sq_nonneg (‖g (Annular.chartMap c w')‖ - E)]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have hgF : ∑ w' ∈ F, ‖g (Annular.chartMap c w')‖ ^ 2 ≤ 2 * h ^ 2 := by
    have hinj := (Annular.chartMap_dist hNl c).1
    rw [← Finset.sum_image (f := fun w => ‖g w‖ ^ 2) hinj.injOn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans hgsum
  have h1 : ∑ w' ∈ F, ‖f w'‖ ^ 2 ≤
      ((w₀ ^ 2)⁻¹) ^ 2 * (2 * (2 * h ^ 2 + F.card * E ^ 2)) := by
    refine (Finset.sum_le_sum hfb).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hgF le_rfl)
      two_pos.le) (by positivity)
  have h2 : Annular.ballSq w₀ x' 1 f = w₀ ^ 2 * ∑ w' ∈ F, ‖f w'‖ ^ 2 := by
    unfold Annular.ballSq
    rw [hF]
  have h3 : h ^ 2 / w₀ ^ 2 ≤ 25 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hh hhw 2
    rw [mul_pow] at this
    norm_num at this
    linarith
  have h4 : w₀ ^ 2 * (((w₀ ^ 2)⁻¹) ^ 2 * (2 * (2 * h ^ 2 + F.card * E ^ 2))) =
      4 * (h ^ 2 / w₀ ^ 2) + 2 * ((F.card : ℝ) * w₀ ^ 2) * (E / w₀ ^ 2) ^ 2 := by
    field_simp
    ring
  have h5 : 2 * ((F.card : ℝ) * w₀ ^ 2) * (E / w₀ ^ 2) ^ 2 ≤ 2 * (81 / 16) * (1 / 10) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcard two_pos.le)
      (pow_le_pow_left₀ (by positivity) hEw 2) (sq_nonneg _) (by norm_num)
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  rw [h4]
  linarith

/-! ### The Hölder bound -/

/-- The Hölder bound on the quotient by the range of `Δ_S`, §25.5 [sub:common-path-5]: a dual vector
of norm at most one that is orthogonal to the image of the range changes by at most `e^{−3t}`
between sites at scaled distance at most `e^{−32t}` in the enlarged region of the component. -/
theorem quotient_holder (Ca Cd : ℝ) (hCa : 0 < Ca) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (u M dd h t α : ℝ)
      (Fa : TileIndex kt kt → Finset (Site l)) (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (X S : Finset (TileIndex kt kt)) (Z : Site l → ℝ) (d : RespData l) (net D : Finset (Site l))
      (o p : Site l → ℂ) (x y : Site l),
      NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h →
      u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u → 5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l →
      0 < α → α ≤ 1 / 100 → (∀ a, RealSym (R a)) →
      (∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) → S ⊆ X →
      (∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S), Real.exp (10 * t) < h * torusDist x z) →
      Anderson2D.Stage.SrcRoot d → d.β = h ^ 2 * Real.exp (-t) / u →
      d.G = (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) → ChartsGood N Ca u M dd net Z →
      (∀ x, ∃ c ∈ net, h * torusDist c x ≤ 1 / 2) → h ^ 2 * (D.card : ℝ) ≤ u ^ Cd →
      (∑ a, ‖o a‖ ^ 2) + ∑ a, ‖p a‖ ^ 2 ≤ 1 → tilePt R S *ᵥ dualVec d h D o p = 0 →
      (∃ s ∈ tileReg Fa S, h * torusDist x s ≤ 10 * Real.exp (3 * t)) →
      h * torusDist x y ≤ Real.exp (-(32 * t)) →
      ‖dualVec d h D o p x - dualVec d h D o p y‖ ≤ Real.exp (-(3 * t)) := by
  obtain ⟨u₁, hu₁, hlarge⟩ := rangeNet_large Cd (max 10 (40 * Ca))
  refine ⟨1 / u₁, one_div_pos.2 (by linarith), ?_⟩
  intro l kt N _ _ _ u M dd h t α Fa R X S Z d net D o p x y hsc hg htu htT hN5 _ hNl hα hα1 hR
    hsupp hSX hsep hd hβ hG hcap hCG hdense hD hnorm hker hxS hxy
  classical
  rcases eq_or_ne x y with rfl | hxy0
  · rw [sub_self, norm_zero]; exact (Real.exp_pos _).le
  have hu1 : u₁ ≤ u := by
    have := hsc.large
    rwa [one_div_one_div] at this
  have hu : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hT0, hlog⟩ := hlarge u t hu1 htu
  have ht10 : 10 ≤ t := (le_max_left _ _).trans hT0
  have htCa : 40 * Ca ≤ t := (le_max_right _ _).trans hT0
  obtain ⟨hh, -⟩ := hsc.base.mesh
  obtain ⟨hw0, hwh, hhw⟩ := rangeNet_mesh hu0 (by linarith : 2 ≤ upT u) hg
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = annH u M := ⟨_, rfl⟩
  rw [← hw₀] at hw0 hwh hhw hN5
  -- distinct sites are at least one step apart, so the mesh is small
  have hdist1 : (1 : ℝ) ≤ torusDist x y := by
    have : torusDist x y ≠ 0 := fun h0 => hxy0 (rangeNet_zero x y h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hhe : h ≤ Real.exp (-(32 * t)) :=
    (le_mul_of_one_le_right hh.le hdist1).trans hxy
  have he200 : Real.exp (-(32 * t)) ≤ 1 / 200 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (32 * t)])
  have hw200 : w₀ ≤ 1 / 200 := hwh.trans (hhe.trans he200)
  obtain ⟨T, hTn, hTi⟩ := rangeNet_map d h D
  have hcol : ∀ x, ‖T (Pi.single x 1)‖ ≤ 2 * Real.exp (t / 50) := fun a => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hTn]
    exact (rangeNet_col hd hcap hu0.le hD a).trans
      (pow_le_pow_left₀ (by positivity) (rangeNet_amp hu0 (by linarith) hα1 hlog) 2)
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = 2 * Real.exp (t / 50) := ⟨_, rfl⟩
  have hzA : ∀ w, ‖dualVec d h D o p w‖ ≤ A := fun w =>
    hAd ▸ rangeNet_sup T hTi hcol o p hnorm w
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = dualVec d h D o p := ⟨_, rfl⟩
  rw [← hz] at hzA hker ⊢
  obtain ⟨g, hgd⟩ : ∃ g : Site l → ℂ,
      g = Rmat d *ᵥ o + fun x => if x ∈ D then (h : ℂ) * p x else 0 := ⟨_, rfl⟩
  have hzg : z = d.Gᴴ *ᵥ g := by rw [hz, hgd]; rfl
  -- the pencil is invertible, and the dual vector solves the adjoint equation
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Site l) (Site l) ℂ,
      P = fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν := ⟨_, rfl⟩
  rw [← hP] at hG
  have hy : ∀ a, 0 < d.y a := hd.2.2.1
  have hPu : IsUnit P.det := by
    by_contra hc
    rw [nonsing_inv_apply_not_isUnit _ hc] at hG
    have h1 := hy x
    have e : d.y x = (d.G x x).im := by rw [← hd.2.2.2.1 x]; rfl
    rw [e, hG] at h1
    simp at h1
  have hPz : Pᴴ *ᵥ z = g := by
    rw [hzg, hG, mulVec_mulVec, ← conjTranspose_mul, nonsing_inv_mul P hPu, conjTranspose_one,
      one_mulVec]
  have hHh : (respHam' (tileOp R X) Z).IsHermitian := by
    have h1 : (∑ a ∈ X, R a).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ => (hR a).1.eq
    refine (Probe.realSym_hopping.1.sub h1).add (isHermitian_diagonal_of_self_adjoint _ ?_)
    funext a
    exact Complex.conj_ofReal _
  have hPH : Pᴴ = respHam' (tileOp R X) Z - ((4 - dd : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      (d.β : ℂ) • diagonal (star d.ν) := by
    rw [hP]
    unfold fieldPencil
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, diagonal_conjTranspose, hHh.eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hrow := rangeNet_rows (g := g) hh (by linarith : 1 ≤ t) hR hsupp hSX hsep hd
    (by rw [← hP]; exact hPu) (by rw [← hP]; exact hPz) hker hxS
  -- the chart at `x`
  obtain ⟨c, hc, hcx⟩ := hdense x
  obtain ⟨Y, hY⟩ := hCG c hc
  rw [← hw₀] at hY
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsmall : ∀ (n : ℕ) (b : ℝ), w₀ * n ≤ b → (n : ℝ) * 50 ≤ b * N := by
    intro n b hb
    calc (n : ℝ) * 50 ≤ n * (5 * t) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ n * (w₀ * N) := mul_le_mul_of_nonneg_left hN5 (Nat.cast_nonneg _)
      _ = w₀ * n * N := by ring
      _ ≤ b * N := mul_le_mul_of_nonneg_right hb hN0
  have hNbig : (10000 : ℝ) ≤ N := by
    have h1 : w₀ * N ≤ 1 / 200 * N := mul_le_mul_of_nonneg_right hw200 hN0
    linarith
  have hNbig' : 10000 ≤ N := by exact_mod_cast hNbig
  have hcx' : w₀ * torusDist c x ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hwh (Nat.cast_nonneg _)).trans hcx
  have hD0 : 100 * torusDist c x ≤ N := by
    have h1 := hsmall _ _ hcx'
    have h2 : (100 : ℝ) * torusDist c x ≤ N := by linarith
    exact_mod_cast h2
  have hxy2 : h * torusDist x y ≤ 1 / 2 := by linarith
  have hcy : w₀ * torusDist c y ≤ 1 := by
    have h1 : (torusDist c y : ℝ) ≤ torusDist c x + torusDist x y := by
      exact_mod_cast rangeNet_tri c x y
    refine (mul_le_mul_of_nonneg_right hwh (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left h1 hh.le).trans ?_
    rw [mul_add]
    linarith
  have hD1 : 50 * torusDist c y ≤ N := by
    have h1 := hsmall _ _ hcy
    have h2 : (50 : ℝ) * torusDist c y ≤ N := by linarith
    exact_mod_cast h2
  obtain ⟨x', hx', hx1, hx2⟩ := rangeNet_chart (N := N) c x (by omega)
  obtain ⟨y', hy', hy1, hy2⟩ := rangeNet_chart (N := N) c y (by omega)
  have hin : ∀ w : Site N, 4 * (Packet.cen w).1.natAbs ≤ N → 4 * (Packet.cen w).2.natAbs ≤ N →
      torusDist x (Annular.chartMap c w) = torusDist x' w := by
    intro w h1 h2
    have h3 := (Annular.chartMap_dist hNl c).2 x' w
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : 4 * (Packet.cen x').1.natAbs ≤ N))
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : 4 * (Packet.cen x').2.natAbs ≤ N))
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast h1)
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast h2)
    rwa [hx'] at h3
  have hball : ∀ w' : Site N, w₀ * torusDist x' w' ≤ 1 →
      50 * torusDist x' w' ≤ N ∧ 4 * (Packet.cen w').1.natAbs ≤ N ∧
        4 * (Packet.cen w').2.natAbs ≤ N ∧ 2 * (Packet.cen w').1.natAbs + 2 < N ∧
        2 * (Packet.cen w').2.natAbs + 2 < N := by
    intro w' hw'
    have h1 : 50 * torusDist x' w' ≤ N := by
      have h2 := hsmall _ _ hw'
      have h3 : (50 : ℝ) * torusDist x' w' ≤ N := by linarith
      exact_mod_cast h3
    have h4 := rangeNet_cen x' w'
    exact ⟨h1, by omega, by omega, by omega, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℂ, v = fun w' => z (Annular.chartMap c w') := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℂ, f = fun w' =>
      Annular.annPen w₀ 1 (dd / w₀ ^ 2) (fun y => Z (Annular.chartMap c y) / w₀ ^ 2) v w' :=
    ⟨_, rfl⟩
  have hβ0 : 0 ≤ d.β := hd.2.1.le
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = d.β * Real.exp (α * t) * A := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAd]; positivity
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfw : ∀ w', w₀ * torusDist x' w' ≤ 1 → f w' = -((w₀ : ℂ) ^ 2)⁻¹ *
      (g (Annular.chartMap c w') + (d.β : ℂ) * star (d.ν (Annular.chartMap c w')) *
        z (Annular.chartMap c w')) := by
    intro w' hw'
    obtain ⟨-, a1, a2, a3, a4⟩ := hball w' hw'
    have h1 : f w' = Annular.annPen w₀ 1 (dd / w₀ ^ 2) (fun y => Z y / w₀ ^ 2) z
        (Annular.chartMap c w') := by
      rw [hf, hv]
      refine Annular.annPen_chart w₀ (dd / w₀ ^ 2) (fun y => Z y / w₀ ^ 2) z c ?_ ?_
      · rw [Int.abs_eq_natAbs]; exact_mod_cast a3
      · rw [Int.abs_eq_natAbs]; exact_mod_cast a4
    rw [h1]
    refine rangeNet_pencil w₀ dd Z z g _ _ (hrow _ ?_)
    rw [hin w' a1 a2]
    refine (mul_le_mul_of_nonneg_right hhw (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    linarith
  have hbE : ∀ w, ‖(d.β : ℂ) * star (d.ν w) * z w‖ ≤ E := by
    intro w
    have hν : ‖d.ν w‖ ≤ Real.exp (α * t) := by
      rw [hd.2.2.2.1]
      have := one_div_pos.2 (hy w)
      linarith [hcap w w]
    rw [hE, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hβ0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hν hβ0) (hzA _) (norm_nonneg _)
      (mul_nonneg hβ0 (Real.exp_pos _).le)
  have hgsum : ∑ w, ‖g w‖ ^ 2 ≤ 2 * h ^ 2 :=
    hgd ▸ rangeNet_forcing hd hcap hh hu (by linarith) hα1 hβ hnorm
  have hEw : E / w₀ ^ 2 ≤ 1 / 10 := by
    have h1 : d.β / w₀ ^ 2 ≤ 25 / 16 * Real.exp (-t) := by
      rw [div_le_iff₀ (by positivity), hβ]
      have h2 : h ^ 2 ≤ 25 / 16 * w₀ ^ 2 := by
        have := pow_le_pow_left₀ hh.le hhw 2
        rw [mul_pow] at this
        norm_num at this
        linarith
      calc h ^ 2 * Real.exp (-t) / u ≤ h ^ 2 * Real.exp (-t) := div_le_self (by positivity) hu
        _ ≤ 25 / 16 * w₀ ^ 2 * Real.exp (-t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 25 / 16 * Real.exp (-t) * w₀ ^ 2 := by ring
    have h3 : Real.exp (-t) * Real.exp (α * t) * Real.exp (t / 50) ≤ 1 / 32 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h4 : -t + α * t + t / 50 ≤ -(97 / 10) := by
        have := mul_le_mul_of_nonneg_right hα1 (by linarith : 0 ≤ t)
        linarith
      refine (Real.exp_le_exp.2 h4).trans ?_
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 97 / 10 by norm_num)
      norm_num at this ⊢
      linarith
    have h5 : E / w₀ ^ 2 = d.β / w₀ ^ 2 * Real.exp (α * t) * A := by
      rw [hE]
      ring
    have h6 : 0 ≤ Real.exp (α * t) * A := mul_nonneg (Real.exp_pos _).le hA0
    rw [h5, mul_assoc]
    refine (mul_le_mul_of_nonneg_right h1 h6).trans ?_
    have h7 : 25 / 16 * Real.exp (-t) * (Real.exp (α * t) * A) =
        25 / 8 * (Real.exp (-t) * Real.exp (α * t) * Real.exp (t / 50)) := by
      rw [hAd]
      ring
    linarith
  have hBf : Real.sqrt (Annular.ballSq w₀ x' 1 f) ≤ 3 :=
    rangeNet_local hNl c x' hw0 hw200 hh.le hhw hE0 hEw hfw hbE hgsum
  -- the Hölder bound of the chart
  have hxy' : torusDist x' y' = torusDist x y := by
    have h1 := hin y' (by omega) (by omega)
    rw [hy'] at h1
    exact h1.symm
  have hxyw : w₀ * torusDist x' y' ≤ Real.exp (-(32 * t)) := by
    rw [hxy']
    exact (mul_le_mul_of_nonneg_right hwh (Nat.cast_nonneg _)).trans hxy
  have hosc := Annular.AnnGood.oscillation hY hCa.le hw0 hw200 (x := x') (y := y') (v := v)
    (f := f) (A := A) (B := 3) (fun w' _ => by rw [hf])
    (fun w' _ => by rw [hv]; exact hzA _) hBf (hxyw.trans (he200.trans (by norm_num)))
  have hvx : v x' = z x := by rw [hv]; exact congrArg z hx'
  have hvy : v y' = z y := by rw [hv]; exact congrArg z hy'
  rw [hvx, hvy] at hosc
  have hsqrt : Real.sqrt (w₀ * torusDist x' y') ≤ Real.exp (-(16 * t)) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, hxyw.trans_eq ?_⟩
    rw [sq, ← Real.exp_add]
    ring_nf
  have he1 : 1 ≤ Real.exp (t / 50) := Real.one_le_exp (by linarith)
  have hAB : A + 3 ≤ 5 * Real.exp (t / 50) := by rw [hAd]; linarith
  refine hosc.trans ?_
  calc 8 * Ca * (A + 3) * Real.sqrt (w₀ * torusDist x' y')
      ≤ 8 * Ca * (5 * Real.exp (t / 50)) * Real.exp (-(16 * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAB (by positivity)) hsqrt (Real.sqrt_nonneg _)
          (by positivity)
    _ = 40 * Ca * (Real.exp (t / 50) * Real.exp (-(16 * t))) := by ring
    _ ≤ Real.exp t * (Real.exp (t / 50) * Real.exp (-(16 * t))) :=
        mul_le_mul_of_nonneg_right (htCa.trans (by linarith [Real.add_one_le_exp t]))
          (by positivity)
    _ ≤ Real.exp (-(3 * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

/-! ### The net of the region -/

/-- A net of the enlarged region of a component at the scale `e^{−32t}`, §25.5 [sub:common-path-5],
of logarithmic size `C(t + log u)`; for a larger lattice spacing it consists of all sites. -/
theorem site_net {l kt : ℕ} [NeZero l] [NeZero kt] {u h κ t : ℝ} (hh : 0 < h ∧ h ≤ 1) (hu : 1 ≤ u)
    (hκ : 0 ≤ κ) (ht : 1 ≤ t) {Fa : TileIndex kt kt → Finset (Site l)}
    (hF : ∀ a, h ^ 2 * ((Fa a).card : ℝ) ≤ 9 * u ^ (2 * κ))
    (hd : ∀ a, ∀ x ∈ Fa a, ∀ y ∈ Fa a, h * torusDist x y ≤ u ^ κ) (S : Finset (TileIndex kt kt)) :
    ∃ N : Finset (Site l), (N.card : ℝ) ≤ S.card * (9 * u ^ (2 * κ) * Real.exp (80 * t)) ∧
      (∀ x ∈ N, ∃ s ∈ tileReg Fa S, h * torusDist x s ≤ 10 * Real.exp (3 * t)) ∧
      ∀ x, (∃ s ∈ tileReg Fa S, h * torusDist x s ≤ 10 * Real.exp (3 * t)) →
        ∃ y ∈ N, h * torusDist x y ≤ Real.exp (-(32 * t)) := by
  classical
  -- the bound `hF` on the area is not used: the count of squares uses the diameter `hd`
  have _ := hF
  have h0 : 0 < h := hh.1
  have huκ : 1 ≤ u ^ κ := Real.one_le_rpow hu hκ
  have he3 : 1 ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
  have hu2 : u ^ (2 * κ) = (u ^ κ) ^ 2 := by
    rw [two_mul, Real.rpow_add (by linarith), sq]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 10 * Real.exp (3 * t) + u ^ κ := ⟨_, rfl⟩
  have hρ10 : 10 ≤ ρ := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌊Real.exp (-(32 * t)) / h⌋₊ + 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := by omega
  have hbound : ((2 * (n / q) + 2 : ℕ) : ℝ) ^ 2 ≤ 9 * u ^ (2 * κ) * Real.exp (80 * t) := by
    have he32 : 1 ≤ Real.exp (32 * t) := Real.one_le_exp (by linarith)
    have hm : ((n / q : ℕ) : ℝ) ≤ ρ * Real.exp (32 * t) := by
      have h1 : ((n / q : ℕ) : ℝ) * q ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
      have h2 : (n : ℝ) ≤ ρ / h := hn ▸ Nat.floor_le (div_nonneg (by linarith) h0.le)
      have h3 : Real.exp (-(32 * t)) / h ≤ q := by
        rw [hq]
        push_cast
        exact (Nat.lt_floor_add_one _).le
      have h4 : ((n / q : ℕ) : ℝ) * (Real.exp (-(32 * t)) / h) ≤ ρ / h :=
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (h1.trans h2)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right h0, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)] at h4
      exact h4
    have h5 : ((2 * (n / q) + 2 : ℕ) : ℝ) ≤ 3 * ρ * Real.exp (32 * t) := by
      have h6 : 2 ≤ ρ * Real.exp (32 * t) := by
        have := mul_le_mul hρ10 he32 zero_le_one (by linarith)
        linarith
      push_cast
      linarith
    have h7 : ρ ≤ 11 * u ^ κ * Real.exp (3 * t) := by
      have h8 : u ^ κ ≤ u ^ κ * Real.exp (3 * t) := le_mul_of_one_le_right (by linarith) he3
      have h9 : Real.exp (3 * t) ≤ u ^ κ * Real.exp (3 * t) :=
        le_mul_of_one_le_left (Real.exp_pos _).le huκ
      linarith
    have h10 : 121 ≤ Real.exp (10 * t) := by
      have h11 : (37 / 2 : ℝ) ≤ Real.exp 5 := by
        have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num)
        norm_num at this ⊢
        linarith
      have h12 : Real.exp 5 * Real.exp 5 ≤ Real.exp (10 * t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      nlinarith
    have h13 : ((2 * (n / q) + 2 : ℕ) : ℝ) ≤ 33 * u ^ κ * Real.exp (35 * t) := by
      refine h5.trans ?_
      have e : Real.exp (35 * t) = Real.exp (3 * t) * Real.exp (32 * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      have := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (32 * t)).le
      nlinarith
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h13 2).trans ?_
    have e1 : Real.exp (35 * t) ^ 2 = Real.exp (70 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (80 * t) = Real.exp (10 * t) * Real.exp (70 * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_pow, mul_pow, e1, e2, hu2]
    have h14 : 0 ≤ (u ^ κ) ^ 2 * Real.exp (70 * t) := by positivity
    nlinarith
  have key : ∀ a, ∃ Na : Finset (Site l),
      (Na.card : ℝ) ≤ 9 * u ^ (2 * κ) * Real.exp (80 * t) ∧
      (∀ x ∈ Na, ∃ s ∈ Fa a, h * torusDist x s ≤ 10 * Real.exp (3 * t)) ∧
      ∀ x, (∃ s ∈ Fa a, h * torusDist x s ≤ 10 * Real.exp (3 * t)) →
        ∃ y ∈ Na, h * torusDist x y ≤ Real.exp (-(32 * t)) := by
    intro a
    obtain ⟨F, hFd⟩ : ∃ F : Finset (Site l), F = Finset.univ.filter fun x =>
        ∃ s ∈ Fa a, h * torusDist x s ≤ 10 * Real.exp (3 * t) := ⟨_, rfl⟩
    have hFmem : ∀ x, x ∈ F ↔ ∃ s ∈ Fa a, h * torusDist x s ≤ 10 * Real.exp (3 * t) := by
      intro x
      rw [hFd, Finset.mem_filter]
      simp
    rcases F.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · refine ⟨∅, ?_, by simp, fun x hx => ?_⟩
      · rw [Finset.card_empty, Nat.cast_zero]; positivity
      · have := (hFmem x).2 hx
        rw [he] at this
        simp at this
    · obtain ⟨s₀, hs₀, -⟩ := (hFmem x₀).1 hx₀
      have hFn : ∀ x ∈ F, torusDist x s₀ ≤ n := by
        intro x hx
        obtain ⟨s, hs, hxs⟩ := (hFmem x).1 hx
        have h1 : (torusDist x s₀ : ℝ) ≤ torusDist x s + torusDist s s₀ := by
          exact_mod_cast rangeNet_tri x s s₀
        have h2 : h * torusDist x s₀ ≤ ρ := by
          refine (mul_le_mul_of_nonneg_left h1 h0.le).trans ?_
          rw [mul_add, hρ]
          exact add_le_add hxs (hd a s hs s₀ hs₀)
        rw [hn]
        refine Nat.le_floor ?_
        rwa [le_div_iff₀' h0]
      obtain ⟨Nf, hsub, hcard, hcov⟩ := rangeNet_boxes F s₀ n q hq0 hFn
      refine ⟨Nf, ?_, fun x hx => (hFmem x).1 (hsub hx), fun x hx => ?_⟩
      · refine le_trans ?_ hbound
        exact_mod_cast hcard
      · obtain ⟨y, hy, hxy⟩ := hcov x ((hFmem x).2 hx)
        refine ⟨y, hy, ?_⟩
        have h1 : (torusDist x y : ℝ) ≤ Real.exp (-(32 * t)) / h := by
          refine le_trans ?_ (Nat.floor_le (div_nonneg (Real.exp_pos _).le h0.le))
          exact_mod_cast (show torusDist x y ≤ ⌊Real.exp (-(32 * t)) / h⌋₊ by omega)
        rwa [le_div_iff₀' h0] at h1
  choose Na h1 h2 h3 using key
  refine ⟨S.biUnion Na, ?_, fun x hx => ?_, fun x ⟨s, hs, hxs⟩ => ?_⟩
  · have h4 : ((S.biUnion Na).card : ℝ) ≤ ∑ a ∈ S, ((Na a).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h4.trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun a _ => h1 a
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨s, hs, hxs⟩ := h2 a x hxa
    exact ⟨s, Finset.mem_biUnion.2 ⟨a, ha, hs⟩, hxs⟩
  · obtain ⟨a, ha, hsa⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨y, hy, hxy⟩ := h3 a x ⟨s, hsa, hxs⟩
    exact ⟨y, Finset.mem_biUnion.2 ⟨a, ha, hy⟩, hxy⟩

/-! ### The net of the range -/

/-- The net of §25.5 [sub:common-path-5] before (25.8) [eq:G102]: at one state `d` the vectors
`ξ = μe_j − ΔW'` with `j` in the enlarged region and `∑|ξ| ≤ e^{t/2}` are within `e^{−2t}` of
`exp(C(t + tr + log u))` vectors, where `r` bounds the rank of `Δ`. The premise on the quotient is
the conclusion of `quotient_holder`. -/
theorem range_net (C₀ Cd : ℝ) : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h t r α : ℝ) (Δ : Matrix (Site l) (Site l) ℂ) (d : RespData l)
      (D N F' : Finset (Site l)), u₀ ≤ u → 0 < h → h ≤ 1 → u ^ (0.00016 : ℝ) ≤ t → 0 < α →
      α ≤ 1 / 100 → Anderson2D.Stage.SrcRoot d →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) → h ^ 2 * (D.card : ℝ) ≤ u ^ Cd →
      RealSym Δ → (Δ.rank : ℝ) ≤ r → (N.card : ℝ) ≤ Real.exp (C₀ * (t + Real.log u)) →
      (∀ j ∈ F', ∃ y ∈ N, ∀ o p : Site l → ℂ, (∑ a, ‖o a‖ ^ 2) + ∑ a, ‖p a‖ ^ 2 ≤ 1 →
        Δ *ᵥ dualVec d h D o p = 0 →
          ‖dualVec d h D o p j - dualVec d h D o p y‖ ≤ Real.exp (-(3 * t))) →
      ∃ 𝒩 : Finset (Site l → ℂ), (𝒩.card : ℝ) ≤ Real.exp (C * (t + t * r + Real.log u)) ∧
        ∀ j ∈ F', ∀ (μ : ℝ) (W' : Site l → ℂ), 0 ≤ μ → μ ≤ Real.exp (t / 2) →
          ∑ x, ‖(Pi.single j (μ : ℂ) - Δ *ᵥ W' : Site l → ℂ) x‖ ≤ Real.exp (t / 2) →
          ∃ ξ₀ ∈ 𝒩, pairSq d h D (Pi.single j (μ : ℂ) - Δ *ᵥ W' - ξ₀) ≤ Real.exp (-(4 * t)) := by
  obtain ⟨u₁, hu₁, hlarge⟩ := rangeNet_large Cd 10
  refine ⟨max C₀ 0 + 8, u₁, by positivity, hu₁, ?_⟩
  intro l _ u h t r α Δ d D N F' hu₀ _ _ htu _ hα1 hd hcap hD hΔ hr hN hQ
  classical
  have hu : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨ht10, hlog⟩ := hlarge u t hu₀ htu
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨T, hTn, hTi⟩ := rangeNet_map d h D
  have hcol : ∀ x, ‖T (Pi.single x 1)‖ ≤ 2 * Real.exp (t / 50) := fun a => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hTn]
    exact (rangeNet_col hd hcap hu0.le hD a).trans
      (pow_le_pow_left₀ (by positivity) (rangeNet_amp hu0 ht0 hα1 hlog) 2)
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℂ (EuclideanSpace ℂ (Site l ⊕ Site l)),
      L = (LinearMap.range Δ.mulVecLin).map T := ⟨_, rfl⟩
  have hTL : ∀ η : Site l → ℂ, T (Δ *ᵥ η) ∈ L := fun η =>
    hL ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self Δ.mulVecLin η)
  have hdim : (Module.finrank ℂ L : ℝ) ≤ r := by
    refine le_trans ?_ hr
    rw [hL]
    rw [← finrank_range_mulVecLin]
    exact_mod_cast Submodule.finrank_map_le T (LinearMap.range Δ.mulVecLin)
  have hpre : ∀ w : L, ∃ η : Site l → ℂ, T (Δ *ᵥ η) = w := fun w => by
    have hw : (w : EuclideanSpace ℂ (Site l ⊕ Site l)) ∈ (LinearMap.range Δ.mulVecLin).map T :=
      hL ▸ w.property
    obtain ⟨ξ, ⟨η, rfl⟩, h1⟩ := hw
    exact ⟨η, h1⟩
  choose η hη using hpre
  -- the part of `𝒯ξ` in `L` and the part orthogonal to it
  obtain ⟨π, hπ⟩ : ∃ π : EuclideanSpace ℂ (Site l ⊕ Site l) →L[ℂ]
      EuclideanSpace ℂ (Site l ⊕ Site l), π = L.starProjection := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : EuclideanSpace ℂ (Site l ⊕ Site l) →L[ℂ]
      EuclideanSpace ℂ (Site l ⊕ Site l), P = Lᗮ.starProjection := ⟨_, rfl⟩
  have hπL : ∀ v, π v ∈ L := fun v => hπ ▸ L.starProjection_apply_mem v
  have hPL : ∀ v, P v ∈ Lᗮ := fun v => hP ▸ Lᗮ.starProjection_apply_mem v
  have hsplit : ∀ v, v = π v + P v := fun v => by
    rw [hπ, hP, Submodule.starProjection_orthogonal_val]
    abel
  -- the quotient premise, by duality
  have hQd : ∀ j ∈ F', ∃ y ∈ N, ‖P (T (Pi.single j 1 - Pi.single y 1))‖ ≤
      Real.exp (-(3 * t)) := by
    intro j hj
    obtain ⟨y, hy, hq⟩ := hQ j hj
    refine ⟨y, hy, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, w = P (T (Pi.single j 1 - Pi.single y 1)) := ⟨_, rfl⟩
    rw [← hw]
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 h0
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ (Site l ⊕ Site l), v = ((‖w‖⁻¹ : ℝ) : ℂ) • w :=
      ⟨_, rfl⟩
    have hwL : w ∈ Lᗮ := hw ▸ hPL _
    have hvL : v ∈ Lᗮ := hv ▸ Lᗮ.smul_mem _ hwL
    have hvn : ‖v‖ = 1 := by
      rw [hv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hwn.ne']
    obtain ⟨o, ho⟩ : ∃ o : Site l → ℂ, o = fun x => v (Sum.inl x) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Site l → ℂ, p = fun x => v (Sum.inr x) := ⟨_, rfl⟩
    have hop : (∑ a, ‖o a‖ ^ 2) + ∑ a, ‖p a‖ ^ 2 ≤ 1 := by
      have h1 := EuclideanSpace.norm_sq_eq v
      rw [hvn, one_pow, Fintype.sum_sum_type] at h1
      rw [ho, hp]
      exact h1.symm.le
    have hΔz : Δ *ᵥ dualVec d h D o p = 0 := by
      have h1 : star (dualVec d h D o p) ᵥ* Δ = 0 := by
        refine dotProduct_eq_zero _ fun e => ?_
        rw [← dotProduct_mulVec, ho, hp, ← hTi]
        exact Submodule.inner_left_of_mem_orthogonal (hTL e) hvL
      have h2 := congrArg star h1
      rwa [star_vecMul, star_star, star_zero, hΔ.1.eq] at h2
    have h1 := hq o p hop hΔz
    have h2 : inner ℂ v (T (Pi.single j 1 - Pi.single y 1)) =
        star (dualVec d h D o p j) - star (dualVec d h D o p y) := by
      rw [hTi, ← ho, ← hp, dotProduct_sub, dotProduct_single_one, dotProduct_single_one,
        Pi.star_apply, Pi.star_apply]
    have h3 : inner ℂ v (T (Pi.single j 1 - Pi.single y 1)) = ((‖w‖ : ℝ) : ℂ) := by
      have h4 : inner ℂ w (T (Pi.single j 1 - Pi.single y 1)) = inner ℂ w w := by
        conv_lhs => rw [hsplit (T (Pi.single j 1 - Pi.single y 1))]
        rw [inner_add_right, ← hw,
          Submodule.inner_left_of_mem_orthogonal (hπL _) hwL, zero_add]
      rw [hv, inner_smul_left, h4, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      have hwc : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwn.ne'
      simp only [Complex.coe_algebraMap]
      push_cast
      field_simp
    have h5 : ‖w‖ = ‖star (dualVec d h D o p j) - star (dualVec d h D o p y)‖ := by
      rw [← h2, h3, Complex.norm_real, Real.norm_of_nonneg hwn.le]
    rw [h5, ← star_sub, norm_star]
    exact h1
  -- the nets
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.exp (-(3 * t)) / (2 * Real.exp (t / 50)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊Real.exp (t / 2) / δ⌋₊ := ⟨_, rfl⟩
  obtain ⟨Mu, hMu⟩ : ∃ Mu : Finset ℝ,
      Mu = (Finset.range (K + 1)).image fun k : ℕ => (k : ℝ) * δ := ⟨_, rfl⟩
  obtain ⟨Rad, hRad⟩ : ∃ Rad : ℝ, Rad = 2 * Real.exp (t / 50) * Real.exp (t / 2) := ⟨_, rfl⟩
  have h4t : Real.exp (-(3 * t)) ≤ Rad := by
    have h1 : Real.exp (-(3 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 1 ≤ Real.exp (t / 50) := Real.one_le_exp (by linarith)
    have h3 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
    have h4 := mul_le_mul h2 h3 zero_le_one (by positivity)
    rw [hRad]
    linarith
  let _ : InnerProductSpace ℝ L := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ L := FiniteDimensional.complexToReal L
  obtain ⟨B, hBc, hBnet⟩ := TwoGauss.exists_ball_net (E := L) Rad (Real.exp (-(3 * t)))
    (Real.exp_pos _) h4t
  obtain ⟨ξf, hξf⟩ : ∃ ξf : (Site l × ℝ) × L → (Site l → ℂ), ∀ q, ξf q =
      (q.1.2 : ℂ) • Pi.single q.1.1 1 +
        Δ *ᵥ η (q.2 - (q.1.2 : ℂ) • ⟨π (T (Pi.single q.1.1 1)), hπL _⟩) := ⟨_, fun _ => rfl⟩
  -- the sizes of the three nets
  have he4 : (5 : ℝ) ≤ Real.exp (48 / 100 * t) ∧ (6 : ℝ) ≤ Real.exp (48 / 100 * t) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 48 / 10 by norm_num)
    have h2 : Real.exp (48 / 10) ≤ Real.exp (48 / 100 * t) := Real.exp_le_exp.2 (by linarith)
    have h3 : (17 : ℝ) ≤ Real.exp (48 / 100 * t) := le_trans (by norm_num) (h1.trans h2)
    constructor <;> linarith
  have h352 : Real.exp (4 * t) = Real.exp (48 / 100 * t) * Real.exp (352 / 100 * t) := by
    rw [← Real.exp_add]; ring_nf
  have hMuc : (Mu.card : ℝ) ≤ Real.exp (4 * t) := by
    have h1 : (Mu.card : ℝ) ≤ K + 1 := by
      rw [hMu]
      exact_mod_cast Finset.card_image_le.trans (Finset.card_range _).le
    have h2 : (K : ℝ) ≤ Real.exp (t / 2) / δ := hK ▸ Nat.floor_le (by positivity)
    have h3 : Real.exp (t / 2) / δ = 2 * Real.exp (352 / 100 * t) := by
      rw [hδ, div_div_eq_mul_div, Real.exp_neg, div_inv_eq_mul]
      have e : Real.exp (352 / 100 * t) =
          Real.exp (t / 2) * Real.exp (t / 50) * Real.exp (3 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [e]
      ring
    have h4 : 1 ≤ Real.exp (352 / 100 * t) := Real.one_le_exp (by linarith)
    rw [h352]
    have h5 := mul_le_mul_of_nonneg_right he4.1 (Real.exp_pos (352 / 100 * t)).le
    linarith
  have hBc' : (B.card : ℝ) ≤ Real.exp (8 * t * r) := by
    have h1 : 3 * Rad / Real.exp (-(3 * t)) ≤ Real.exp (4 * t) := by
      have e : 3 * Rad / Real.exp (-(3 * t)) = 6 * Real.exp (352 / 100 * t) := by
        have e' : Real.exp (352 / 100 * t) =
            Real.exp (t / 50) * Real.exp (t / 2) * Real.exp (3 * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [hRad, Real.exp_neg, div_inv_eq_mul, e']
        ring
      rw [e, h352]
      exact mul_le_mul_of_nonneg_right he4.2 (Real.exp_pos _).le
    have h2 : Module.finrank ℝ L = 2 * Module.finrank ℂ L := finrank_real_of_complex L
    have h0 : 0 ≤ Rad := (Real.exp_pos _).le.trans h4t
    have h4 : 0 ≤ 3 * Rad / Real.exp (-(3 * t)) := div_nonneg (by linarith) (Real.exp_pos _).le
    refine hBc.trans ((pow_le_pow_left₀ h4 h1 _).trans ?_)
    rw [h2, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h3 := mul_le_mul_of_nonneg_left hdim (by linarith : 0 ≤ 8 * t)
    linarith
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr
  refine ⟨((N ×ˢ Mu) ×ˢ B).image ξf, ?_, ?_⟩
  · have h1 : ((((N ×ˢ Mu) ×ˢ B).image ξf).card : ℝ) ≤ (N.card : ℝ) * Mu.card * B.card := by
      have := Finset.card_image_le (s := (N ×ˢ Mu) ×ˢ B) (f := ξf)
      rw [Finset.card_product, Finset.card_product] at this
      exact_mod_cast this
    refine h1.trans ?_
    refine (mul_le_mul (mul_le_mul hN hMuc (Nat.cast_nonneg _) (Real.exp_pos _).le) hBc'
      (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
    have h2 : C₀ * (t + Real.log u) ≤ max C₀ 0 * (t + Real.log u) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h3 : 0 ≤ max C₀ 0 * (t * r) := mul_nonneg (le_max_right _ _) (mul_nonneg ht0 hr0)
    nlinarith
  · intro j hj μ W' hμ0 hμ1 hsum
    obtain ⟨y, hy, hq⟩ := hQd j hj
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Site l → ℂ, ξ = Pi.single j (μ : ℂ) - Δ *ᵥ W' := ⟨_, rfl⟩
    rw [← hξ] at hsum ⊢
    have hsingle : (Pi.single j (μ : ℂ) : Site l → ℂ) = (μ : ℂ) • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hTξ : ‖T ξ‖ ≤ Rad := by
      have e : ξ = ∑ a, ξ a • (Pi.single a 1 : Site l → ℂ) := by
        funext b
        simp [Finset.sum_apply, Pi.single_apply]
      have h1 : ‖T ξ‖ ≤ ∑ a, ‖ξ a‖ * (2 * Real.exp (t / 50)) := by
        conv_lhs => rw [e]
        rw [map_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hcol a) (norm_nonneg _)
      rw [← Finset.sum_mul] at h1
      rw [hRad, mul_comm _ (Real.exp (t / 2))]
      exact h1.trans (mul_le_mul_of_nonneg_right hsum (by positivity))
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : L, b₀ = ⟨π (T ξ), hπL _⟩ := ⟨_, rfl⟩
    have hb₀n : ‖b₀‖ ≤ Rad := by
      rw [← Submodule.norm_coe, hb₀]
      dsimp only
      rw [hπ]
      exact (L.norm_starProjection_apply_le _).trans hTξ
    obtain ⟨b, hbB, hb⟩ := hBnet b₀ hb₀n
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊μ / δ⌋₊ := ⟨_, rfl⟩
    have hkμ : (k : ℝ) * δ ≤ μ := by
      have h1 : (k : ℝ) ≤ μ / δ := hk ▸ Nat.floor_le (div_nonneg hμ0 hδ0.le)
      rwa [le_div_iff₀ hδ0] at h1
    have hμk : μ - (k : ℝ) * δ ≤ δ := by
      have h1 : μ / δ < k + 1 := hk ▸ Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hδ0] at h1
      linarith
    have hμMu : (k : ℝ) * δ ∈ Mu := by
      rw [hMu]
      refine Finset.mem_image_of_mem (fun k : ℕ => (k : ℝ) * δ) (Finset.mem_range.2 ?_)
      have : k ≤ K := by
        rw [hk, hK]
        exact Nat.floor_le_floor (div_le_div_of_nonneg_right hμ1 hδ0.le)
      omega
    obtain ⟨μ', hμ'⟩ : ∃ μ' : ℝ, μ' = (k : ℝ) * δ := ⟨_, rfl⟩
    rw [← hμ'] at hkμ hμk hμMu
    have hμ'0 : 0 ≤ μ' := by rw [hμ']; positivity
    refine ⟨ξf ((y, μ'), b), Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hy, hμMu⟩, hbB⟩), ?_⟩
    rw [← hTn]
    have hPΔ : P (T (Δ *ᵥ W')) = 0 := by
      rw [hP]
      exact Submodule.starProjection_orthogonal_apply_eq_zero (hTL W')
    have hPξ : P (T ξ) = (μ : ℂ) • P (T (Pi.single j 1)) := by
      rw [hξ, hsingle, map_sub, map_smul, map_sub, map_smul, hPΔ, sub_zero]
    have hdiff : T (ξ - ξf ((y, μ'), b)) =
        (π (T ξ) - (b : EuclideanSpace ℂ (Site l ⊕ Site l))) +
          ((μ : ℂ) • P (T (Pi.single j 1)) - (μ' : ℂ) • P (T (Pi.single y 1))) := by
      have h1 : T (ξf ((y, μ'), b)) = (b : EuclideanSpace ℂ (Site l ⊕ Site l)) +
          (μ' : ℂ) • P (T (Pi.single y 1)) := by
        rw [hξf, map_add, map_smul, hη]
        dsimp only
        rw [Submodule.coe_sub, Submodule.coe_smul]
        have h2 := hsplit (T (Pi.single y 1))
        have h3 : P (T (Pi.single y 1)) = T (Pi.single y 1) - π (T (Pi.single y 1)) :=
          eq_sub_of_add_eq' h2.symm
        rw [h3, smul_sub]
        abel
      rw [map_sub, h1, ← hPξ]
      conv_lhs => rw [hsplit (T ξ)]
      abel
    have h1 : ‖π (T ξ) - (b : EuclideanSpace ℂ (Site l ⊕ Site l))‖ ≤ Real.exp (-(3 * t)) := by
      rw [hb₀] at hb
      exact hb
    have h2 : ‖(μ : ℂ) • P (T (Pi.single j 1)) - (μ' : ℂ) • P (T (Pi.single y 1))‖ ≤
        2 * Real.exp (-(5 / 2 * t)) := by
      have e : (μ : ℂ) • P (T (Pi.single j 1)) - (μ' : ℂ) • P (T (Pi.single y 1)) =
          ((μ - μ' : ℝ) : ℂ) • P (T (Pi.single j 1)) +
            (μ' : ℂ) • P (T (Pi.single j 1 - Pi.single y 1)) := by
        rw [map_sub, map_sub, Complex.ofReal_sub, sub_smul, smul_sub]
        abel
      have h3 : ‖P (T (Pi.single j 1))‖ ≤ 2 * Real.exp (t / 50) := by
        rw [hP]
        exact (Lᗮ.norm_starProjection_apply_le _).trans (hcol j)
      have h4 : δ * (2 * Real.exp (t / 50)) = Real.exp (-(3 * t)) := by
        rw [hδ]
        exact div_mul_cancel₀ _ (by positivity)
      have h5 : Real.exp (t / 2) * Real.exp (-(3 * t)) = Real.exp (-(5 / 2 * t)) := by
        rw [← Real.exp_add]; ring_nf
      have h6 : Real.exp (-(3 * t)) ≤ Real.exp (-(5 / 2 * t)) := Real.exp_le_exp.2 (by linarith)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hμ'0]
      have h7 := mul_le_mul hμk h3 (norm_nonneg _) hδ0.le
      have h8 := mul_le_mul (hkμ.trans hμ1) hq (norm_nonneg _) (Real.exp_pos _).le
      linarith
    have horth : inner ℂ (π (T ξ) - (b : EuclideanSpace ℂ (Site l ⊕ Site l)))
        ((μ : ℂ) • P (T (Pi.single j 1)) - (μ' : ℂ) • P (T (Pi.single y 1))) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (L.sub_mem (hπL _) b.property)
        (Lᗮ.sub_mem (Lᗮ.smul_mem _ (hPL _)) (Lᗮ.smul_mem _ (hPL _)))
    rw [hdiff, @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have e1 : Real.exp (-(3 * t)) ^ 2 = Real.exp (-(6 * t)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e2 : (2 * Real.exp (-(5 / 2 * t))) ^ 2 = 4 * Real.exp (-(5 * t)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(4 * t)) = Real.exp t * Real.exp (-(5 * t)) := by
      rw [← Real.exp_add]; ring_nf
    have h5 : Real.exp (-(6 * t)) ≤ Real.exp (-(5 * t)) := Real.exp_le_exp.2 (by linarith)
    have h6 : 5 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(5 * t))).le
    linarith

end AndersonEdge
