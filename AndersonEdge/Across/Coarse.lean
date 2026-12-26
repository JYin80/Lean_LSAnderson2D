module

public import AndersonEdge.Across.Row

/-!
# The two events on the reference mesh

§68.1 [ss:lower:1] on the mesh of (68.1) [eq:hybridmesh]: the consequences of the four conclusions
of (L) [eq:lower] for the resolvent of `K - ie^{-T}` and for the imaginary part of a column of the
Green matrix.
-/

@[expose] public section

open MeasureTheory Matrix
open Anderson2D.Flow
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- (68.2) [disp:lower:1] on the reference mesh, from one solution of (L) [eq:lower], in the form
for vectors. -/
theorem coarse_square {l : ℕ} [NeZero l] {a v u T C cap : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hT : 1 ≤ T) (hcap : 0 ≤ cap) {V : Site l → ℝ}
    (h : LowerGood (invDisorder a) u (branchEnergy 1 a v) (termVar (invDisorder a) T) C cap V) :
    SquareBound a v (Real.exp (-T)) (229 * Real.exp (T / 2) * cap ^ 2) V :=
  ((squareBound_iff (Real.exp_pos _) (by positivity) V).2).2 fun z r hr =>
    (lower_square ha ha1 hT hcap h z r hr).2

/-- The nearest even integer is at most `x + 1`. -/
private theorem coarse_even_le {x : ℝ} (hx : 0 ≤ x) : (evenNear x : ℝ) ≤ x + 1 := by
  have h := Nat.floor_le (by positivity : 0 ≤ x / 2 + 1 / 2)
  rw [evenNear]
  push_cast
  linarith

/-- The product of the four factors before (68.3) [disp:lower:2] with `β = (a / w)²`, `r = √v` and
the side at most `2D / (ar)`: no power of the mesh is left. -/
private theorem coarse_tail_prod {a r w K D n q N : ℝ} (ha : 0 < a) (hr : 0 < r) (hw : 0 < w)
    (hK : 0 ≤ K) (hn : 0 < n) (hq : 0 ≤ q) (hN : N ≤ 2 * (D / (a * r))) :
    8 * (a / w) ^ 2 * K * N * (a * (r * w / a) / (n / 10)) ^ 60 * (q / (a / w * r)) ≤
      16 * 10 ^ 60 * q * r ^ 58 * (K * D * w ^ 59 * (n ^ 60)⁻¹) := by
  calc _ ≤ 8 * (a / w) ^ 2 * K * (2 * (D / (a * r))) * (a * (r * w / a) / (n / 10)) ^ 60 *
        (q / (a / w * r)) := by gcongr
    _ = _ := by
        have e : a * (r * w / a) / (n / 10) = 10 * (r * w) / n := by field_simp
        rw [e, div_pow (10 * (r * w)) n, mul_pow 10 (r * w), mul_pow r w]
        field_simp
        ring

/-- The four factors before (68.3) [disp:lower:2] on the reference square of (68.1) [eq:hybridmesh]:
the powers of the mesh cancel, and the tail beyond `e^{.75T}/10` is at most `e^{-4.5T}`. -/
theorem null_tail_le {c C η : ℝ} (hc : 0 < c) (hη : η ≤ 1 / 100) :
    ∃ v₀ : ℝ, ∀ a v : ℝ, v₀ ≤ v → 0 < a → a ≤ 1 →
      let T := c * v
      let β := termVar (invDisorder a) T
      √(8 * β * Real.exp (η * T) ^ 3 * (refSide a c v : ℝ) *
          (a * √(v / β) / (Real.exp (0.75 * T) / 10)) ^ 60 * √(C / (β * v))) ≤
        Real.exp (-(4.5 * T)) := by
  have hlim : ∀ (k : ℕ) (K : ℝ), ∀ᶠ t : ℝ in Filter.atTop, K * t ^ k ≤ Real.exp t := by
    intro k K
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul K
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_le_const one_pos] with t ht
    rwa [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)] at ht
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1
    ((hlim 29 (16 * 10 ^ 60 * √C / c ^ 29)).and (hlim 1 c⁻¹))
  refine ⟨max 1 (t₀ / c), fun a v hv ha ha1 => ?_⟩
  intro T β
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hv0 : 0 < v := by linarith
  have hT0 : 0 < T := mul_pos hc hv0
  have hTt : t₀ ≤ T := by
    have h1 := (div_le_iff₀ hc).1 ((le_max_right _ _).trans hv)
    rwa [mul_comm] at h1
  obtain ⟨h1, h2⟩ := ht₀ T hTt
  have eT : T = c * v := rfl
  have h1' : 16 * 10 ^ 60 * √C * v ^ 29 ≤ Real.exp T := by
    refine le_of_eq_of_le ?_ h1
    rw [eT, mul_pow]
    field_simp
  have h2' : v ≤ Real.exp T := by
    refine le_of_eq_of_le ?_ h2
    rw [eT, pow_one, inv_mul_cancel_left₀ hc.ne']
  set w := √(Real.exp T - 1) with hw
  set r := √v with hr
  have hw1 : 0 < Real.exp T - 1 := by linarith [Real.add_one_le_exp T]
  have hw0 : 0 < w := Real.sqrt_pos.2 hw1
  have hr0 : 0 < r := Real.sqrt_pos.2 hv0
  have hw2 : w ^ 2 = Real.exp T - 1 := Real.sq_sqrt hw1.le
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv0.le
  have hβ : β = (a / w) ^ 2 := by
    have e : β = termVar (invDisorder a) T := rfl
    rw [e, termVar, invDisorder, div_pow, hw2]
    field_simp
  have hs : √(v / β) = r * w / a := by
    have e : v / β = (r * w / a) ^ 2 := by
      rw [hβ, ← hr2]
      field_simp
    rw [e, Real.sqrt_sq (by positivity)]
  have hC : √(C / (β * v)) = √C / (a / w * r) := by
    have e : β * v = (a / w * r) ^ 2 := by rw [hβ, mul_pow, hr2]
    rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hN : (refSide a c v : ℝ) ≤ 2 * (Real.exp (5 * T) / (a * r)) := by
    have hX : 1 ≤ Real.exp (5 * T) / (a * r) := by
      rw [one_le_div (mul_pos ha hr0)]
      have h3 : r ≤ v := by
        rw [hr, Real.sqrt_le_left hv0.le]
        nlinarith
      have h4 : Real.exp T ≤ Real.exp (5 * T) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    have h3 := coarse_even_le (zero_le_one.trans hX)
    rw [refSide]
    linarith
  have hw3 : w ≤ Real.exp (T / 2) := by
    rw [hw, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    have e : ((2 : ℕ) : ℝ) * (T / 2) = T := by
      push_cast
      ring
    rw [e]
    linarith
  rw [Real.sqrt_le_left (Real.exp_pos _).le, hs, hC, hβ]
  refine (coarse_tail_prod ha hr0 hw0 (by positivity) (Real.exp_pos _) (Real.sqrt_nonneg C)
    hN).trans ?_
  have hr58 : r ^ 58 = v ^ 29 := by rw [← hr2, ← pow_mul]
  have hexp : Real.exp (η * T) ^ 3 * Real.exp (5 * T) * w ^ 59 * (Real.exp (0.75 * T) ^ 60)⁻¹ ≤
      Real.exp (-(10 * T)) := by
    calc _ ≤ Real.exp (η * T) ^ 3 * Real.exp (5 * T) * Real.exp (T / 2) ^ 59 *
          (Real.exp (0.75 * T) ^ 60)⁻¹ := by gcongr
      _ = Real.exp ((3 * η - 10.5) * T) := by
          simp only [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  rw [hr58]
  calc _ ≤ Real.exp T * Real.exp (-(10 * T)) := by gcongr
    _ = Real.exp (-(4.5 * T)) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring

/-- **The two events of §68.1 [ss:lower:1] on the reference mesh, from Proposition 15 [pr:lower].**
The constants `A₀`, `J` come first, then `c_*`, then the rate `η`, then the thresholds. The second
event is the one at the origin. -/
theorem coarse_events (h : LowerStmt) : ∀ A₀ J : ℝ, 10 ≤ A₀ → 1 ≤ J → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₀ → (J + 1) * c < Real.pi → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∃ us₀ d₁ : ℝ, 0 < d₁ ∧ ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ^ 2 ≤ d₁ →
      lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
      let a := refMesh lam J c us
      let T := c * v
      (0 < a ∧ a ≤ 1) ∧ ∃ _ : NeZero (refSide a c v),
        noiseLaw (refSide a c v) {V | ¬SquareBound a v (Real.exp (-T))
            (229 * Real.exp ((1 / 2 + 2 * η) * T)) V} ≤ ENNReal.ofReal (Real.exp (-(A₀ * T))) ∧
          ENNReal.ofReal (1 / 4 * Real.exp (-(4 * η * T))) ≤
            noiseLaw (refSide a c v) {V | NearNull a v (6 * Real.exp ((-1 + 3 * η) * T))
              (Real.exp (-(4.5 * T))) (Real.exp (0.75 * T) / 10) V 0} := by
  intro A₀ J hA hJ
  obtain ⟨c₀, hc₀, H⟩ := h A₀ (J + 1) hA (by linarith)
  refine ⟨c₀, hc₀, fun c hc hcc hJc η hη hη' => ?_⟩
  obtain ⟨C, hC, H⟩ := H c hc hcc
  obtain ⟨η₁, u₀, hη₁, hη₁5, H⟩ := H η hη
  obtain ⟨us₁, d₁, hd, hR⟩ := ref_host hJ hc hJc hη₁
  obtain ⟨v₀, htail⟩ := null_tail_le (C := C) hc hη'
  refine ⟨max (max us₁ (u₀ + 1)) (max (v₀ + 1) (1 / c + 1)), d₁, hd, ?_⟩
  intro us lam v hus hlam h1 h2 hv a T
  obtain ⟨⟨ha0, ha1⟩, hhost⟩ := hR us lam v (((le_max_left _ _).trans (le_max_left _ _)).trans hus)
    hlam h1 h2 hv
  have hv' := abs_le.1 hv
  have hu₀ : u₀ ≤ v := by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hus]
  have hv₀ : v₀ ≤ v := by linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hus]
  have hv1 : 1 / c ≤ v := by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hus]
  have hv0 : 0 < v := (by positivity : 0 < 1 / c).trans_le hv1
  have hT : 1 ≤ T := by
    rw [div_le_iff₀ hc] at hv1
    change _ ≤ c * v
    linarith
  have hN0 : refSide a c v ≠ 0 := by
    intro h0
    have h3 := hhost.side
    rw [h0] at h3
    simp only [Nat.cast_zero, mul_zero, Real.log_zero, zero_sub, abs_neg] at h3
    have h4 : (5 : ℝ) ≤ |5 * (c * v)| := (le_abs_self _).trans' (by linarith : (5 : ℝ) ≤ 5 * T)
    have h5 := hhost.gap_le
    linarith
  have hNZ : NeZero (refSide a c v) := ⟨hN0⟩
  refine ⟨⟨ha0, ha1⟩, hNZ, ?_⟩
  have hbad := H v T (invDisorder a) (4 - branchEnergy 1 a v) (refSide a c v) hu₀ hhost
  rw [sub_sub_cancel] at hbad
  set G : Set (Site (refSide a c v) → ℝ) := {V | LowerGood (invDisorder a) v (branchEnergy 1 a v)
    (termVar (invDisorder a) T) C (Real.exp (η * T)) V} with hG
  have hbad' : noiseLaw (refSide a c v) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(A₀ * T))) := hbad
  constructor
  · refine (measure_mono (t := Gᶜ) ?_).trans hbad'
    intro V hV hgood
    refine hV ?_
    have h3 := coarse_square ha0 ha1 hT (Real.exp_pos _).le hgood
    have e : 229 * Real.exp (T / 2) * Real.exp (η * T) ^ 2 =
        229 * Real.exp ((1 / 2 + 2 * η) * T) := by
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rwa [e] at h3
  · have hβ : 0 < termVar (invDisorder a) T := by
      have : 0 < invDisorder a := by unfold invDisorder; positivity
      have h3 := Real.add_one_le_exp T
      unfold termVar
      exact one_div_pos.2 (mul_pos this (by linarith))
    have hfrac := prob_of_fraction (l := refSide a c v)
      (F := fun V z => NearNull a v (6 * Real.exp ((-1 + 3 * η) * T)) (Real.exp (-(4.5 * T)))
        (Real.exp (0.75 * T) / 10) V z) (G := G) (p := 5 / 16 * (Real.exp (η * T) ^ 4)⁻¹)
      (nearNull_isClosed _ _ _ _ _ _).measurableSet (fun V z => nearNull_shift _ _ _ _ _ V z)
      (by positivity) fun V hV => ?_
    · refine le_trans ?_ hfrac
      have h3 : ENNReal.ofReal (1 - Real.exp (-(A₀ * T))) ≤ noiseLaw (refSide a c v) G := by
        have : IsProbabilityMeasure (noiseLaw (refSide a c v)) := by
          unfold noiseLaw; infer_instance
        have h4 : (1 : ℝ≥0∞) ≤ noiseLaw (refSide a c v) G + noiseLaw (refSide a c v) Gᶜ := by
          rw [← measure_univ (μ := noiseLaw (refSide a c v)), ← Set.union_compl_self G]
          exact measure_union_le _ _
        rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
        exact tsub_le_iff_right.2 (h4.trans (by gcongr))
      refine le_trans ?_ (mul_le_mul_right h3 _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Real.exp (-(A₀ * T)) ≤ 1 / 5 := by
        have h6 : (10 : ℝ) ≤ A₀ * T := by nlinarith
        have h7 := Real.add_one_le_exp (A₀ * T)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have e : (Real.exp (η * T) ^ 4)⁻¹ = Real.exp (-(4 * η * T)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_neg]
        congr 1
        push_cast
        ring
      rw [e]
      nlinarith [Real.exp_pos (-(4 * η * T))]
    · obtain ⟨ν, hν⟩ := hV
      refine (imag_rows hβ hν).trans ?_
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _))
      have h3 := imag_row_null ha0 hv0 hT hC.le (by positivity : 0 < Real.exp (0.75 * T) / 10)
        hν hx
      refine h3.mono (by positivity) (Real.sqrt_nonneg _) (le_of_eq ?_)
        (htail a v hv₀ ha0 ha1) le_rfl
      rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 2
      push_cast
      ring

end AndersonEdge
