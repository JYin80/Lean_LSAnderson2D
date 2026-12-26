module

public import AndersonEdge.Across.Coarse
public import AndersonEdge.Across.Move
public import AndersonEdge.Across.Weight

/-!
# The physical test square

§68 [lower]: the parameters of the reference square and of the physical test square at every
deterministic `v` of the strip, and the two events of §68.1 [ss:lower:1] with the local weights of
§68.2 [ss:lower:2] on the physical square. This is what §§68.3 and 68.4 read.
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The side of the physical test square, §68 [lower]: the nearest even number to `R_v / λ`, with
`R_v = a₀ L₀(v)`. If the reference spacing is `λ`, it is the reference square itself. -/
def testSide (lam J c us v : ℝ) : ℕ :=
  evenNear (refMesh lam J c us * refSide (refMesh lam J c us) c v / lam)

/-- The nearest even integer is at distance at most one, used with (68.1) [eq:hybridmesh]. -/
private theorem host_even_near {x : ℝ} (hx : 0 ≤ x) : |(evenNear x : ℝ) - x| ≤ 1 := by
  have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x / 2 + 1 / 2)
  have h2 := Nat.lt_floor_add_one (x / 2 + 1 / 2)
  rw [abs_le, evenNear]
  push_cast
  constructor <;> linarith

/-- An even integer is its own nearest even integer. -/
private theorem host_even_idem (x : ℝ) : evenNear (evenNear x : ℝ) = evenNear x := by
  have h : ⌊(evenNear x : ℝ) / 2 + 1 / 2⌋₊ = ⌊x / 2 + 1 / 2⌋₊ := by
    rw [Nat.floor_eq_iff (by positivity), evenNear]
    push_cast
    constructor <;> linarith
  rw [evenNear, h, ← evenNear]

/-- The side of the reference square is its own nearest even integer, so equal spacings give equal
squares, §68 [lower]. -/
private theorem host_ref_idem (a c v : ℝ) : evenNear (refSide a c v : ℝ) = refSide a c v := by
  rw [refSide, host_even_idem]

/-- The side of the physical test square from the scaled side of the reference square, §68
[lower]. -/
private theorem host_test_eq (lam J c us v : ℝ) : testSide lam J c us v =
    evenNear (refMesh lam J c us * refSide (refMesh lam J c us) c v / lam) := by
  rw [testSide]

/-- The spacing (68.1) [eq:hybridmesh] of a strictly coarser reference square is at most
`e^{-J c u_*}`. -/
private theorem host_mesh_le {lam J c us : ℝ} (h : lam < refMesh lam J c us) :
    refMesh lam J c us ≤ Real.exp (-(J * c * us)) := by
  have h1 : refMesh lam J c us = 1 / (⌈Real.exp (J * c * us)⌉₊ : ℝ) := by
    rw [refMesh] at h ⊢
    exact max_eq_right ((lt_max_iff.1 h).resolve_left (lt_irrefl _)).le
  rw [h1, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (Nat.le_ceil _)

/-- The value `e^{5T} / √v` lies between `e^{4T} + 10` and `e^{6T} - 2`, `T = c v`, §68 [lower]. -/
private theorem host_side_range {c v : ℝ} (hv : 1 ≤ v) (hT : 20 ≤ c * v) (hcv : 2 ≤ c ^ 2 * v) :
    Real.exp (4 * (c * v)) + 10 ≤ Real.exp (5 * (c * v)) / √v ∧
      Real.exp (5 * (c * v)) / √v ≤ Real.exp (6 * (c * v)) - 2 := by
  have hv0 : 0 < v := by linarith
  have hs1 : 1 ≤ √v := Real.one_le_sqrt.2 hv
  have hs2 : √v ≤ Real.exp (c * v / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    have e : ((2 : ℕ) : ℝ) * (c * v / 2) = c * v := by
      push_cast
      ring
    rw [e]
    have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ c * v)
    nlinarith [mul_le_mul_of_nonneg_right hcv hv0.le]
  have e1 : Real.exp (5 * (c * v)) =
      Real.exp (4 * (c * v)) * Real.exp (c * v / 2) * Real.exp (c * v / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (6 * (c * v)) = Real.exp (5 * (c * v)) * Real.exp (c * v) := by
    rw [← Real.exp_add]
    ring_nf
  have h4 : 1 ≤ Real.exp (4 * (c * v)) := Real.one_le_exp (by linarith)
  have h5 : 1 ≤ Real.exp (5 * (c * v)) := Real.one_le_exp (by linarith)
  have h6 : 11 ≤ Real.exp (c * v / 2) := by linarith [Real.add_one_le_exp (c * v / 2)]
  constructor
  · rw [le_div_iff₀ (by linarith), e1]
    refine mul_le_mul ?_ hs2 (by linarith) (by positivity)
    nlinarith
  · refine (div_le_self (Real.exp_pos _).le hs1).trans ?_
    rw [e2]
    nlinarith [Real.add_one_le_exp (c * v)]

/-- The sides and the spacings of the two squares, §68 [lower], as (8.1) [disp:proxy:1] needs them,
with the power `b` of the comparison fixed before `c`. The first conditions hold also at the
reference spacing `λ`. -/
theorem test_scales {b J : ℝ} (hb : 0 < b) (hJ : 6 * b + 1 ≤ J) {c : ℝ} (hc : 0 < c)
    (hc' : c < 1 / 10) (hJc : (J + 1) * c < Real.pi) :
    ∃ us₀ d₁ : ℝ, 0 < d₁ ∧ ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ^ 2 ≤ d₁ →
      lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
      let a := refMesh lam J c us
      let N' := refSide a c v
      let N := testSide lam J c us v
      let R := a * N'
      (Even N ∧ 0 < N ∧ Real.exp (4 * (c * v)) ≤ lam * N ∧ lam * N ≤ Real.exp (6 * (c * v))) ∧
        (a = lam → N = N') ∧
        (lam < a → IsMeshPair 16 R lam a N N' ∧ |N * lam - N' * a| ≤ a ∧
          Real.exp (4 * (c * v)) ≤ R ∧ a ≤ R ^ (-b) ∧ |v| ≤ 16 * (1 + Real.log R) ^ 2) := by
  obtain ⟨us₁, d₁, hd₁, H⟩ := ref_host (J := J) (by linarith) hc hJc one_pos
  refine ⟨max (max us₁ (6 * b)) (2 / c ^ 2 + 1), min d₁ (1 / 4), lt_min hd₁ (by norm_num), ?_⟩
  intro us lam v hus hlam hl hd hv a N' N R
  have hus1 : us₁ ≤ us := ((le_max_left _ _).trans (le_max_left _ _)).trans hus
  have hus2 : 6 * b ≤ us := ((le_max_right _ _).trans (le_max_left _ _)).trans hus
  have hus3 : 2 / c ^ 2 + 1 ≤ us := (le_max_right _ _).trans hus
  obtain ⟨ha0, ha1⟩ : 0 < a ∧ a ≤ 1 :=
    (H us lam v hus1 hlam (hl.trans (min_le_left _ _)) (hd.trans (min_le_left _ _)) hv).1
  have hv' := abs_le.1 hv
  -- the ranges of `v`
  have hcv : 2 ≤ c ^ 2 * v := by
    have h1 : 2 / c ^ 2 ≤ v := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hT : 20 ≤ c * v := by nlinarith
  have hv1 : 1 ≤ v := by nlinarith
  have hv0 : 0 < v := by linarith
  have hlam1 : lam ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    linarith [hl.trans (min_le_right _ _)]
  -- the two roundings
  obtain ⟨hX1, hX2⟩ := host_side_range hv1 hT hcv
  set X := Real.exp (5 * (c * v)) / √v with hX
  have hX0 : 0 < X := by positivity
  have hR0 : 0 ≤ R := mul_nonneg ha0.le (Nat.cast_nonneg _)
  have r1 : |R - X| ≤ a := by
    have h1 : |(N' : ℝ) - X / a| ≤ 1 := by
      have h2 := host_even_near (x := X / a) (by positivity)
      have h3 : X / a = Real.exp (5 * (c * v)) / (a * √v) := by
        rw [hX, div_div, mul_comm (√v)]
      rw [h3] at h2 ⊢
      exact h2
    have h2 : R - X = a * (N' - X / a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0.ne']
    rw [h2, abs_mul, abs_of_pos ha0]
    exact mul_le_of_le_one_right ha0.le h1
  have r2 : |lam * N - R| ≤ lam := by
    have h1 : |(N : ℝ) - R / lam| ≤ 1 := host_even_near (div_nonneg hR0 hlam.le)
    have h2 : lam * N - R = lam * (N - R / lam) := by
      rw [mul_sub, mul_div_cancel₀ _ hlam.ne']
    rw [h2, abs_mul, abs_of_pos hlam]
    exact mul_le_of_le_one_right hlam.le h1
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have h4 : 1 ≤ Real.exp (4 * (c * v)) := Real.one_le_exp (by linarith)
  have hN1 : Real.exp (4 * (c * v)) ≤ lam * N := by linarith
  have hR1 : Real.exp (4 * (c * v)) ≤ R := by linarith
  have hR2 : R ≤ Real.exp (6 * (c * v)) := by linarith
  have hRpos : 0 < R := by linarith
  refine ⟨⟨⟨_, two_mul _⟩, ?_, hN1, by linarith⟩, fun hal => ?_, fun hal => ⟨⟨?_, ?_, hal.le, ?_⟩,
    ?_, hR1, ?_, ?_⟩⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, mul_zero] at hN1
    linarith
  · have h1 : R / lam = N' := by
      rw [← hal]
      exact mul_div_cancel_left₀ _ ha0.ne'
    have h2 : N = evenNear (R / lam) := host_test_eq lam J c us v
    rw [h2, h1]
    exact host_ref_idem a c v
  · exact ⟨by linarith, hlam, hlam1, by linarith, by linarith⟩
  · exact ⟨by linarith, ha0, ha1, by linarith, by linarith⟩
  · have h1 : |(N : ℝ) * lam - N' * a| = |lam * N - R| := by rw [mul_comm, mul_comm (N' : ℝ)]
    rw [h1]
    nlinarith
  · rw [mul_comm, mul_comm (N' : ℝ)]
    exact r2.trans hal.le
  · refine (host_mesh_le hal).trans ?_
    calc Real.exp (-(J * c * us)) ≤ Real.exp (6 * (c * v) * -b) := by
          refine Real.exp_le_exp.2 ?_
          have h1 : 6 * b * v ≤ J * us := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
      _ = Real.exp (6 * (c * v)) ^ (-b) := Real.exp_mul _ _
      _ ≤ R ^ (-b) := Real.rpow_le_rpow_of_nonpos hRpos hR2 (by linarith)
  · have h1 : 4 * (c * v) ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).2 hR1
    rw [abs_of_pos hv0]
    have h2 : (4 * (c * v)) ^ 2 ≤ (1 + Real.log R) ^ 2 := by
      gcongr
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hcv hv0.le]

/-- What §§68.3 and 68.4 read from the physical test square of side `l` at the parameter `v`, with
`T = c v`: the failure of the good event `𝒢` is at most `e^{-99T}`, and the vector of
(68.3) [disp:lower:2] exists together with the local weights with probability at least
`e^{-.05T}`. -/
structure HostRow (c lam v : ℝ) (l : ℕ) [NeZero l] : Prop where
  /-- The side is even. -/
  even : Even l
  /-- The scaled side is at least `e^{4T}`. -/
  side_ge : Real.exp (4 * (c * v)) ≤ lam * l
  /-- The scaled side is at most `e^{6T}`. -/
  side_le : lam * l ≤ Real.exp (6 * (c * v))
  /-- The failure of `𝒢`. -/
  good : noiseLaw l {V | ¬FineGood lam v (c * v) V} ≤ ENNReal.ofReal (Real.exp (-(99 * (c * v))))
  /-- The vector of (68.3) [disp:lower:2] about the centre, with the local weights. -/
  null : ENNReal.ofReal (Real.exp (-(0.05 * (c * v)))) ≤ noiseLaw l {V |
    NearNull lam v (Real.exp (-(0.96 * (c * v)))) (Real.exp (-(4 * (c * v))))
      (Real.exp (0.75 * (c * v)) / 8) V 0 ∧ WeightGood lam v (Real.exp (0.01 * (c * v))) V}

/-- The rows of the physical test square at every deterministic `v` of every strip, in the region
of Theorem 1 [th:scales] (i), with `c = c_*` fixed first. There is no common event for different
`v`. -/
def HostStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 / 10 ∧ ∃ us₀ d₁ : ℝ, 0 < d₁ ∧ ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam →
    lam ^ 2 ≤ d₁ → lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
      ∃ (l : ℕ) (_ : NeZero l), HostRow c lam v l

/-- The passage from the reference square of side `N'` to the physical test square of side `N`,
§68.1 [ss:lower:1]: if the spacings differ, on the event of (8.2) [disp:proxy:2] with an error and
a failure at most `e^{-200T}`; if they agree, the two squares are the same. -/
theorem move_events {lam a v T : ℝ} {N N' : ℕ} [NeZero N] [NeZero N'] (hlam : 0 < lam)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hale : lam ≤ a) (hT : 700 ≤ T)
    (E1 : noiseLaw N' {V | ¬SquareBound a v (Real.exp (-T))
      (229 * Real.exp ((1 / 2 + 2 * (1 / 100)) * T)) V} ≤ ENNReal.ofReal (Real.exp (-(100 * T))))
    (E2 : ENNReal.ofReal (1 / 4 * Real.exp (-(4 * (1 / 100) * T))) ≤
      noiseLaw N' {V | NearNull a v (6 * Real.exp ((-1 + 3 * (1 / 100)) * T))
        (Real.exp (-(4.5 * T))) (Real.exp (0.75 * T) / 10) V 0})
    (hsame : a = lam → N = N')
    (hdiff : lam < a → |N * lam - N' * a| ≤ a ∧
      ∃ (n : ℕ) (S : Fin n → Set (ℝ × ℝ)) (q : Fin n → Site N) (q' : Fin n → Site N') (ε : ℝ),
        IsPieces S ∧ IsRefined N S q ∧ IsRefined N' S q' ∧ 0 ≤ ε ∧ ε ≤ Real.exp (-(200 * T)) ∧
          stdGauss (Fin n) {g | ¬MeshClose S q q' lam a v ε ε g} ≤ ENNReal.ofReal ε) :
    noiseLaw N {V | ¬SquareBound lam v (Real.exp (-T)) (Real.exp (0.53 * T)) V} ≤
        ENNReal.ofReal (2 * Real.exp (-(100 * T))) ∧
      ENNReal.ofReal (1 / 5 * Real.exp (-(0.04 * T))) ≤ noiseLaw N {V |
        NearNull lam v (Real.exp (-(0.96 * T))) (Real.exp (-(4 * T)))
          (Real.exp (0.75 * T) / 8) V 0} := by
  -- numerical facts
  have hx : ∀ k : ℝ, k + 1 ≤ Real.exp k := Real.add_one_le_exp
  have e7 : (1000 : ℝ) ≤ Real.exp (0.01 * T) := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (1000 : ℝ) ≤ 2.7 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := by gcongr
      _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hcoef : ∀ k x y : ℝ, k ≤ 1000 → 0.01 * T + x ≤ y → k * Real.exp x ≤ Real.exp y := by
    intro k x y hk hxy
    calc k * Real.exp x ≤ Real.exp (0.01 * T) * Real.exp x := by gcongr; exact hk.trans e7
      _ = Real.exp (0.01 * T + x) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 hxy
  have f1 : 459 * Real.exp ((1 / 2 + 2 * (1 / 100)) * T) ≤ Real.exp (0.53 * T) :=
    hcoef _ _ _ (by norm_num) (by linarith)
  have f2 : 21 * Real.exp ((-1 + 3 * (1 / 100)) * T) ≤ Real.exp (-(0.96 * T)) :=
    hcoef _ _ _ (by norm_num) (by linarith)
  have f3 : 16 * Real.exp (-(4.5 * T)) ≤ Real.exp (-(4 * T)) :=
    hcoef _ _ _ (by norm_num) (by linarith)
  have f4 : (200 : ℝ) ≤ Real.exp (0.75 * T) := by linarith [hx (0.75 * T)]
  rcases eq_or_lt_of_le hale with hal | hal
  · -- the reference square is the test square
    subst hal
    obtain rfl := hsame rfl
    constructor
    · refine (measure_mono ?_).trans (E1.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro V hV hg
        refine hV ?_
        refine SquareBound.mono hg (by positivity) (le_trans ?_ f1)
        gcongr
        norm_num
      · linarith [Real.exp_pos (-(100 * T))]
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (E2.trans (measure_mono fun V hV => ?_))
      · have : Real.exp (-(4 * (1 / 100) * T)) = Real.exp (-(0.04 * T)) := by congr 1; ring
        rw [this]
        linarith [Real.exp_pos (-(0.04 * T))]
      · refine NearNull.mono hV (by positivity) (Real.exp_pos _).le (le_trans ?_ f2)
          (Real.exp_le_exp.2 (by linarith)) (by linarith)
        gcongr
        norm_num
  · -- two meshes
    obtain ⟨hside, n, S, q, q', ε, hS, hq, hq', hε0, hε1, hprob⟩ := hdiff hal
    have hε2 : ε ≤ 1 := hε1.trans (Real.exp_le_one_iff.2 (by linarith))
    have hε3 : ε ≤ Real.exp (-(4.5 * T)) := hε1.trans (Real.exp_le_exp.2 (by linarith))
    set X : Set (Fin n → ℝ) := {g | ¬MeshClose S q q' lam a v ε ε g} with hX
    constructor
    · refine (law_move (F := fun V => SquareBound lam v (Real.exp (-T)) (Real.exp (0.53 * T)) V)
        (G := fun V => SquareBound a v (Real.exp (-T))
          (229 * Real.exp ((1 / 2 + 2 * (1 / 100)) * T)) V) hS hq hq'
        (squareBound_isClosed _ _ _ _).measurableSet (squareBound_isClosed _ _ _ _).measurableSet
        (X := X) fun g hg hG => ?_).1.trans ?_
      · have hg' : MeshClose S q q' lam a v ε ε g := not_not.1 hg
        refine (square_move hS hq hq' hlam hal.le ha1 hside (Real.exp_pos _)
          (by positivity) hg' hG).mono (by positivity) (le_trans ?_ f1)
        have := Real.one_le_exp (show 0 ≤ (1 / 2 + 2 * (1 / 100)) * T by linarith)
        linarith
      · refine (add_le_add E1 hprob).trans ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le hε0]
        refine ENNReal.ofReal_le_ofReal ?_
        have : Real.exp (-(200 * T)) ≤ Real.exp (-(100 * T)) := Real.exp_le_exp.2 (by linarith)
        linarith
    · have h1 := (law_move (F := fun V => NearNull lam v (Real.exp (-(0.96 * T)))
          (Real.exp (-(4 * T))) (Real.exp (0.75 * T) / 8) V 0)
        (G := fun V => NearNull a v (6 * Real.exp ((-1 + 3 * (1 / 100)) * T))
          (Real.exp (-(4.5 * T))) (Real.exp (0.75 * T) / 10) V 0) hS hq hq'
        (nearNull_isClosed _ _ _ _ _ _).measurableSet (nearNull_isClosed _ _ _ _ _ _).measurableSet
        (X := X) fun g hg hG => ?_).2
      · have h2 := E2.trans (h1.trans (add_le_add_right hprob _))
        have h3 := tsub_le_iff_right.2 h2
        rw [← ENNReal.ofReal_sub _ hε0] at h3
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
        have e4 : Real.exp (-(4 * (1 / 100) * T)) = Real.exp (-(0.04 * T)) := by congr 1; ring
        have e5 : 20 * Real.exp (-(200 * T)) ≤ Real.exp (-(0.04 * T)) :=
          hcoef _ _ _ (by norm_num) (by linarith)
        rw [e4]
        linarith
      · have hg' : MeshClose S q q' lam a v ε ε g := not_not.1 hg
        have g1 : Real.exp (-T) ≤ Real.exp ((-1 + 3 * (1 / 100)) * T) :=
          Real.exp_le_exp.2 (by linarith)
        have g2 : 6 * Real.exp ((-1 + 3 * (1 / 100)) * T) + Real.exp (-T) ≤
            7 * Real.exp ((-1 + 3 * (1 / 100)) * T) := by linarith
        have g3 : 14 * Real.exp ((-1 + 3 * (1 / 100)) * T) ≤ 1 := by
          have := hcoef 14 ((-1 + 3 * (1 / 100)) * T) 0 (by norm_num) (by linarith)
          rwa [Real.exp_zero] at this
        have g4 : ε * (6 * Real.exp ((-1 + 3 * (1 / 100)) * T) + Real.exp (-T)) ≤ ε * (1 / 2) := by
          gcongr; linarith
        refine (null_move (ζ := Real.exp (-T)) hS hq hq' hlam hal.le ha1 hside
          (Real.exp_pos _) (by positivity)
          (Real.exp_pos _).le (by linarith) hg' hG).mono (by positivity) (by positivity)
          (le_trans ?_ f2) (le_trans ?_ f3) (by linarith)
        · linarith
        · linarith [Real.exp_pos (-(4.5 * T))]

/-- **The two events of §68.1 [ss:lower:1] on the physical test square.** The power of the mesh in
(8.2) [disp:proxy:2] is fixed for `A₀ = 100`, then `J`, then `c_*`. -/
theorem fine_events (h : LowerStmt) : ∃ J c₀ : ℝ, 1 ≤ J ∧ 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ us₀ d₁ : ℝ, 0 < d₁ ∧ ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ^ 2 ≤ d₁ →
      lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
      let l := testSide lam J c us v
      let T := c * v
      Even l ∧ Real.exp (4 * T) ≤ lam * l ∧ lam * l ≤ Real.exp (6 * T) ∧ ∃ _ : NeZero l,
        noiseLaw l {V | ¬SquareBound lam v (Real.exp (-T)) (Real.exp (0.53 * T)) V} ≤
            ENNReal.ofReal (2 * Real.exp (-(100 * T))) ∧
          ENNReal.ofReal (1 / 5 * Real.exp (-(0.04 * T))) ≤ noiseLaw l {V |
            NearNull lam v (Real.exp (-(0.96 * T))) (Real.exp (-(4 * T)))
              (Real.exp (0.75 * T) / 8) V 0} := by
  obtain ⟨b, hb, hcmp⟩ := mesh_compare_power (A := 16) (b := 50) (J := 50) (by norm_num)
    (by norm_num) (by norm_num)
  have hJ1 : 1 ≤ 6 * b + 1 := by linarith
  obtain ⟨c₁, hc₁, H⟩ := coarse_events h 100 (6 * b + 1) (by norm_num) hJ1
  refine ⟨6 * b + 1, min c₁ (min (1 / 20) (Real.pi / (2 * (6 * b + 1 + 1)))), hJ1,
    lt_min hc₁ (lt_min (by norm_num) (by positivity)), fun c hc hcc => ?_⟩
  have hc1 : c < 1 / 10 := by
    linarith [hcc.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hJc : (6 * b + 1 + 1) * c < Real.pi := by
    have h1 := hcc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [Real.pi_pos]
  obtain ⟨us₁, d₁, hd₁, H1⟩ := H c hc (hcc.trans (min_le_left _ _)) hJc (1 / 100) (by norm_num)
    le_rfl
  obtain ⟨us₂, d₂, hd₂, H2⟩ := test_scales hb le_rfl hc hc1 hJc
  refine ⟨max (max us₁ us₂) (700 / c + 1), min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro us lam v hus hlam hl hd hv
  have hus1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hus
  have hus2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hus
  obtain ⟨⟨ha0, ha1⟩, hN', E1, E2⟩ := H1 us lam v hus1 hlam (hl.trans (min_le_left _ _))
    (hd.trans (min_le_left _ _)) hv
  obtain ⟨⟨hev, hNpos, hs1, hs2⟩, hsame, hdiff⟩ := H2 us lam v hus2 hlam
    (hl.trans (min_le_right _ _)) (hd.trans (min_le_right _ _)) hv
  have hT : 700 ≤ c * v := by
    have h1 : 700 / c ≤ v := by linarith [(abs_le.1 hv).1, (le_max_right _ _).trans hus]
    rw [div_le_iff₀ hc] at h1
    linarith
  have hNZ : NeZero (testSide lam (6 * b + 1) c us v) := ⟨hNpos.ne'⟩
  refine ⟨hev, hs1, hs2, hNZ, ?_⟩
  refine move_events hlam ha0 ha1 (le_max_left _ _) hT E1 E2 hsame fun hal => ?_
  obtain ⟨hpair, hside, hR, haR, hvR⟩ := hdiff hal
  obtain ⟨n, k, S, q, q', tile, hS, hq, hq', hTil, hLaw⟩ :=
    exists_refTiling hpair.fst.two_le (testSide lam (6 * b + 1) c us v)
      (refSide (refMesh lam (6 * b + 1) c us) c v)
  exact ⟨hside, n, S, q, q', _, hS, hq, hq', Real.rpow_nonneg
    ((Real.exp_pos _).trans_le hR).le _, (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hR
      (by norm_num)).trans (le_of_eq (by rw [← Real.exp_mul]; congr 1; ring)),
    hcmp _ lam _ v _ _ hpair haR hvR S q q' tile _ hS hq hq' hTil hLaw⟩

/-- **The rows of the physical test square from Proposition 15 [pr:lower]**, with one constant
`c_* < 1/10`. -/
theorem hostStmt_of_lower (h : LowerStmt) : HostStmt := by
  obtain ⟨J, c₀, -, hc₀, H⟩ := fine_events h
  set c := min c₀ (1 / 20) with hcdef
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  have hc' : c < 1 / 10 := by linarith [min_le_right c₀ (1 / 20 : ℝ)]
  obtain ⟨us₁, d₁, hd₁, H1⟩ := H c hc (min_le_left _ _)
  obtain ⟨v₀, H2⟩ := local_form_event (A := 200) hc (by norm_num)
  refine ⟨c, hc, hc', max us₁ (max (v₀ + 1) (700 / c + 1)), min d₁ (1 / 400),
    lt_min hd₁ (by norm_num), ?_⟩
  intro us lam v hus hlam hl hd hv
  have hv' := abs_le.1 hv
  obtain ⟨hev, hs1, hs2, hNZ, E1, E2⟩ := H1 us lam v ((le_max_left _ _).trans hus) hlam
    (hl.trans (min_le_left _ _)) (hd.trans (min_le_left _ _)) hv
  have hl20 : lam ≤ 1 / 20 := by
    refine le_of_sq_le_sq ((hl.trans (min_le_right _ _)).trans (by norm_num)) (by norm_num)
  have hv0 : v₀ ≤ v := by
    linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hus]
  have hT : 700 ≤ c * v := by
    have h1 : 700 / c ≤ v := by
      linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hus]
    rw [div_le_iff₀ hc] at h1
    linarith
  have E3 := H2 lam v hlam hl20 hv0 _ hs1 hs2
  refine ⟨_, hNZ, hev, hs1, hs2, ?_, ?_⟩
  · refine (measure_mono (t := {V | ¬SquareBound lam v (Real.exp (-(c * v)))
        (Real.exp (0.53 * (c * v))) V} ∪ {V | ¬WeightGood lam v (Real.exp (0.01 * (c * v))) V})
        fun V hV => ?_).trans ((measure_union_le _ _).trans ((add_le_add E1 E3).trans ?_))
    · by_contra h1
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h1
      exact hV h1
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-(200 * (c * v))) ≤ Real.exp (-(100 * (c * v))) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-(99 * (c * v))) = Real.exp (c * v) * Real.exp (-(100 * (c * v))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      nlinarith [Real.exp_pos (-(100 * (c * v))), Real.add_one_le_exp (c * v)]
  · have h1 := E2.trans ((measure_mono (t := {V | NearNull lam v (Real.exp (-(0.96 * (c * v))))
        (Real.exp (-(4 * (c * v)))) (Real.exp (0.75 * (c * v)) / 8) V 0 ∧
          WeightGood lam v (Real.exp (0.01 * (c * v))) V} ∪
        {V | ¬WeightGood lam v (Real.exp (0.01 * (c * v))) V}) fun V hV => ?_).trans
          ((measure_union_le _ _).trans (add_le_add_right E3 _)))
    · have h2 := tsub_le_iff_right.2 h1
      rw [← ENNReal.ofReal_sub _ (Real.exp_pos _).le] at h2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
      have h3 : Real.exp (-(0.04 * (c * v))) =
          Real.exp (0.01 * (c * v)) * Real.exp (-(0.05 * (c * v))) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (-(200 * (c * v))) ≤ Real.exp (-(0.05 * (c * v))) :=
        Real.exp_le_exp.2 (by linarith)
      have h5 : (10 : ℝ) ≤ Real.exp (0.01 * (c * v)) := by
        have h6 := Real.add_one_le_exp (0.005 * (c * v))
        have h7 : Real.exp (0.01 * (c * v)) = Real.exp (0.005 * (c * v)) ^ 2 := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        rw [h7]
        nlinarith
      rw [h3]
      nlinarith [Real.exp_pos (-(0.05 * (c * v)))]
    · by_cases h2 : WeightGood lam v (Real.exp (0.01 * (c * v))) V
      · exact Or.inl ⟨hV, h2⟩
      · exact Or.inr h2

end AndersonEdge
