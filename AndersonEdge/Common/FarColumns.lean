module

public import AndersonEdge.Common.ReturnData
public import AndersonEdge.Common.Span
public import AndersonEdge.Returns.Remote

/-!
# The columns near the surviving tiles

§25.6 [sub:common-path-6], the end, and §25.4 [sub:common-path-4]: the return changes the columns
near the remaining tiles by a doubly exponentially small amount, and the retained span of the lists
near them survives.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Inner
open Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- A list of columns within the scaled distance `4T` of the region of the surviving tiles `X`,
§25.4 [sub:common-path-4]. -/
def NearList {l kt q : ℕ} (h T : ℝ) (Fa : TileIndex kt kt → Finset (Site l))
    (X : Finset (TileIndex kt kt)) (S₀ : Matrix (Site l) (Fin q) ℝ) : Prop :=
  ∀ x j, S₀ x j ≠ 0 → ∃ s ∈ tileReg Fa X, h * torusDist x s ≤ 4 * T

/-- The residual of the selected components is separated by `e^{10t}` from the remaining tiles,
§25.6 [sub:common-path-6]. -/
theorem separated_tiles {l kt : ℕ} [NeZero l] [NeZero kt] {h t : ℝ} (hh : 0 < h)
    {Fa : TileIndex kt kt → Finset (Site l)} {R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    (hs : ∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) {X : Finset (TileIndex kt kt)}
    {Q : Finset (Finset (TileIndex kt kt))} (hQ : ∀ S ∈ Q, S ∈ comps (joinG h Fa t) X) :
    Separated (tilePt R (Q.biUnion id)) (tileReg Fa (X \ Q.biUnion id)) t (-(2 * Real.log h)) := by
  intro x z v hxz hv
  have hx : ∃ S ∈ Q, ∃ a ∈ S, x ∈ Fa a := by
    have key : ∀ y w : Site l, tilePt R (Q.biUnion id) y w ≠ 0 →
        ∃ S ∈ Q, ∃ a ∈ S, y ∈ Fa a ∧ w ∈ Fa a := fun y w hyw => by
      rw [tilePt, Matrix.sum_apply] at hyw
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyw
      obtain ⟨S, hS, haS⟩ := Finset.mem_biUnion.1 ha
      exact ⟨S, hS, a, haS, hs a y w hne⟩
    rcases hxz with h1 | h1
    · obtain ⟨S, hS, a, ha, hm⟩ := key x z h1
      exact ⟨S, hS, a, ha, hm.1⟩
    · obtain ⟨S, hS, a, ha, hm⟩ := key z x h1
      exact ⟨S, hS, a, ha, hm.2⟩
  obtain ⟨S, hS, a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨hbX, hbn⟩ := Finset.mem_sdiff.1 hb
  have hbS : b ∉ S := fun hb' => hbn (Finset.mem_biUnion.2 ⟨S, hS, hb'⟩)
  have h1 := comps_apart Fa (hQ S hS) ha hbX hbS hxa hvb
  have e1 : Real.exp (-(2 * Real.log h) / 2) = 1 / h := by
    rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh, one_div]
  have e2 : (torusDist x v : ℝ) = (Anderson2D.torusDist x v : ℝ) := by
    simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
  rw [e1, mul_one_div, div_le_iff₀ hh, ← e2, mul_comm (torusDist x v : ℝ)]
  exact h1.le

/-- The logarithm of `u` is below any multiple of `u^{.00016}` for all large `u`, for the sizes of
§25.4 [sub:common-path-4]. -/
private lemma farColumns_large (M : ℝ) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    M * (1 + Real.log u) ≤ u ^ (0.00016 : ℝ) := by
  have hc : 0 < 1 / (2 * (|M| + 1)) := by positivity
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1
    (((isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound hc).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith [(le_max_right u₁ 2).trans hu]
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  have h3 : M * (1 + Real.log u) ≤ (|M| + 1) * (2 * Real.log u) :=
    mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by linarith) (by positivity)
  linarith

/-- The lists within `4T` of the remaining tiles lie within `e^{8t}/8` of them, for
`t ≥ u^{.00016}`, §25.4 [sub:common-path-4]. -/
theorem nearList_near : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ (l kt q : ℕ) [NeZero l] [NeZero kt] (u h t : ℝ)
    (Fa : TileIndex kt kt → Finset (Site l)) (X : Finset (TileIndex kt kt))
    (S₀ : Matrix (Site l) (Fin q) ℝ), u₀ ≤ u → 0 < h → u ^ (0.00016 : ℝ) ≤ t →
    NearList h (upT u) Fa X S₀ → ∀ x j, S₀ x j ≠ 0 →
      x ∈ nearTiles (tileReg Fa X) (1 / 8) t (-(2 * Real.log h)) := by
  obtain ⟨u₀, h1, H⟩ := farColumns_large 1024
  refine ⟨u₀, h1, fun l kt q _ _ u h t Fa X S₀ hu hh ht hN x j hx => ?_⟩
  classical
  obtain ⟨s, hs, hd⟩ := hN x j hx
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, ?_⟩
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e1 : Real.exp (-(2 * Real.log h) / 2) = 1 / h := by
    rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh, one_div]
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hbig : 1024 * (1 + Real.log u) ≤ t := (H u hu).trans ht
  have key : 32 * upT u ≤ Real.exp (8 * t) := by
    have h2 : u ^ (0.9 : ℝ) ≤ u := by
      simpa using Real.rpow_le_rpow_of_exponent_le hu1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    have h3 : 1024 * u ≤ Real.exp (8 * t) := by
      calc 1024 * u ≤ Real.exp 1023 * Real.exp (Real.log u) := by
            rw [Real.exp_log hu0]
            refine mul_le_mul_of_nonneg_right ?_ hu0.le
            linarith [Real.add_one_le_exp (1023 : ℝ)]
        _ = Real.exp (1023 + Real.log u) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    unfold upT
    linarith
  have e2 : (torusDist x s : ℝ) = (Anderson2D.torusDist x s : ℝ) := by
    simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
  rw [e1, mul_one_div, le_div_iff₀ hh, ← e2, mul_comm (torusDist x s : ℝ)]
  linarith

/-- The smallness of the sizes may be weakened, §24.1 [sub:native-legs-1]. -/
private lemma farColumns_scale {ε ε' : ℝ} {l : ℕ} {u h E T : ℝ} (hs : NatScale ε l u h E T)
    (hε : 0 < ε) (he : ε ≤ ε') (hT : 0 ≤ T) : NatScale ε' l u h E T := by
  have hu0 : 0 ≤ u := zero_le_one.trans hs.base.size
  exact ⟨hs.base, (one_div_le_one_div_of_le hε he).trans hs.large,
    hs.log_small.trans (mul_le_mul_of_nonneg_right he hT),
    hs.clock.trans (mul_le_mul_of_nonneg_right he hu0), hs.side⟩

/-- The size `𝔪` of the state of §25.4 [sub:common-path-4]. -/
private lemma farColumns_size {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
    (Z : Site l → ℝ) : (stateData' H E γ (Z, s)).m = 1 / γ := by
  simp [stateData']

/-- The width `β` of the state of §25.4 [sub:common-path-4]. -/
private lemma farColumns_width {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
    (Z : Site l → ℝ) : (stateData' H E γ (Z, s)).β = Grid.remVar γ s := by
  simp [stateData']

/-- The field `ν` of the state of §25.4 [sub:common-path-4] is the root field. -/
private lemma farColumns_field {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
    (Z : Site l → ℝ) : (stateData' H E γ (Z, s)).ν = rootField' H E γ (Z, s) := by
  simp [stateData']

/-- The state of the operator after the return is the restored state at its positive root,
§25.6 [sub:common-path-6]. -/
private lemma farColumns_restored {l : ℕ} [NeZero l] {H H' Δ : Matrix (Site l) (Site l) ℂ}
    {E γ s : ℝ} {Z : Site l → ℝ} {ν' : Site l → ℂ} (hH : respHam' H Z + Δ = respHam' H' Z)
    (hν : rootField' H' E γ (Z, s) = ν') :
    stateData' H' E γ (Z, s) = restored (respHam' H Z) Δ E (stateData' H E γ (Z, s)) ν' := by
  unfold restored
  rw [farColumns_size, farColumns_width, hH]
  simp only [stateData', stateG', hν]

/-- The bound of `‖Q‖` after a change of norm `b`, (25.11) [eq:G105]. -/
private lemma farColumns_opNorm {l : ℕ} [NeZero l] {M N : Matrix (Site l) (Site l) ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : OpNormLe M a) (hN : OpNormLe (N - M) b) :
    OpNormLe N (a + b) := by
  intro v
  have key : ∀ (K : Matrix (Site l) (Site l) ℂ) (c : ℝ), 0 ≤ c → OpNormLe K c →
      ‖(WithLp.toLp 2 (K *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ≤
        c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := fun K c hc hK => by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hK v
  have h1 := key M a ha hM
  have h2 := key (N - M) b hb hN
  have e : (WithLp.toLp 2 (N *ᵥ v) : EuclideanSpace ℂ (Site l)) =
      WithLp.toLp 2 (M *ᵥ v) + WithLp.toLp 2 ((N - M) *ᵥ v) := by
    rw [← WithLp.toLp_add, sub_mulVec, add_sub_cancel]
  have h3 : ‖(WithLp.toLp 2 (N *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ≤
      (a + b) * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := by
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h4
  exact h4

/-- The list with orthonormal coefficients has norm at most `√q`: its columns are probability
vectors, §25.4 [sub:common-path-4]. -/
private lemma farColumns_list {l q r : ℕ} [NeZero l] {S₀ : Matrix (Site l) (Fin q) ℝ}
    {D : Matrix (Fin q) (Fin r) ℝ} (h0 : ∀ x i, 0 ≤ S₀ x i) (h1 : ∀ i, ∑ x, S₀ x i = 1)
    (hD : Dᵀ * D = 1) (w : Fin r → ℝ) :
    l2sq (colVec (S₀ * D) w) ≤ (q : ℝ) * ∑ j, w j ^ 2 := by
  have hn : ∑ i, (D *ᵥ w) i ^ 2 = ∑ j, w j ^ 2 := by
    have e : (D *ᵥ w) ⬝ᵥ (D *ᵥ w) = w ⬝ᵥ w := by
      rw [dotProduct_mulVec, vecMul_mulVec, hD, vecMul_one]
    simpa only [dotProduct, ← sq] using e
  have hcol : ∑ x, ∑ i, S₀ x i ^ 2 ≤ (q : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ x, S₀ x i ^ 2 ≤ ∑ _i : Fin q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun x _ => h0 x i
          rwa [h1 i, one_pow] at h2
      _ = q := by simp
  have e : l2sq (colVec (S₀ * D) w) = ∑ x, (∑ i, S₀ x i * (D *ᵥ w) i) ^ 2 := by
    unfold l2sq colVec
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mulVec_mulVec]
    simp only [mulVec, dotProduct]
  rw [e, ← hn]
  calc ∑ x, (∑ i, S₀ x i * (D *ᵥ w) i) ^ 2
      ≤ ∑ x, (∑ i, S₀ x i ^ 2) * ∑ i, (D *ᵥ w) i ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ x, ∑ i, S₀ x i ^ 2) * ∑ i, (D *ᵥ w) i ^ 2 := by rw [Finset.sum_mul]
    _ ≤ (q : ℝ) * ∑ i, (D *ᵥ w) i ^ 2 :=
        mul_le_mul_of_nonneg_right hcol (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The two premises of the jump against the doubly exponential error `e^{−e^t/20}` of the remote
step, §25.4 [sub:common-path-4]. -/
private lemma farColumns_rows {u t α₁ q lo : ℝ} (hα : 0 < α₁) (hα1 : α₁ ≤ 1) (hu : u ≤ Real.exp t)
    (hq0 : 0 ≤ q) (hq : q ≤ u) (ht : 160 + 80 * Real.log (2000 / α₁) ≤ t)
    (hlo : Real.exp (-t) ≤ lo) :
    Real.exp (-(Real.exp t / 20)) * q ≤ α₁ * lo ∧
      2000 * (Real.exp (-(Real.exp t / 20)) ^ 2 * q) ≤ lo := by
  have hL : 0 ≤ Real.log (2000 / α₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have ht0 : 0 ≤ t := by linarith
  have h1 : 2 * t + Real.log (2000 / α₁) ≤ Real.exp t / 20 := by
    have h2 : (1 + t / 2) ^ 2 ≤ Real.exp t := by
      have h3 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (t / 2)] :
        1 + t / 2 ≤ Real.exp (t / 2)) 2
      rw [← Real.exp_natCast_mul] at h3
      have e : ((2 : ℕ) : ℝ) * (t / 2) = t := by push_cast; ring
      rwa [e] at h3
    nlinarith [mul_le_mul_of_nonneg_left ht ht0,
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t by linarith) hL]
  have h4 : Real.exp (-(Real.exp t / 20)) * Real.exp t * (2000 / α₁) ≤ Real.exp (-t) := by
    rw [← Real.exp_log (show 0 < 2000 / α₁ by positivity), ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hqt : q ≤ Real.exp t := hq.trans hu
  have he : 0 ≤ Real.exp (-(Real.exp t / 20)) := (Real.exp_pos _).le
  have h5 : 2000 * (Real.exp (-(Real.exp t / 20)) * q) ≤ α₁ * Real.exp (-t) := by
    have h6 : Real.exp (-(Real.exp t / 20)) * q * (2000 / α₁) ≤ Real.exp (-t) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqt he) (by positivity)).trans h4
    have h7 := mul_le_mul_of_nonneg_left h6 hα.le
    have e : α₁ * (Real.exp (-(Real.exp t / 20)) * q * (2000 / α₁)) =
        2000 * (Real.exp (-(Real.exp t / 20)) * q) := by
      field_simp
    rwa [e] at h7
  have h8 : 0 ≤ Real.exp (-(Real.exp t / 20)) * q := mul_nonneg he hq0
  have h9 : α₁ * Real.exp (-t) ≤ α₁ * lo := mul_le_mul_of_nonneg_left hlo hα.le
  refine ⟨by linarith, ?_⟩
  have h10 : Real.exp (-(Real.exp t / 20)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.exp_pos t])
  have h11 : Real.exp (-(Real.exp t / 20)) ^ 2 * q ≤ Real.exp (-(Real.exp t / 20)) * q := by
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_left h8 h10
  have h12 : α₁ * Real.exp (-t) ≤ lo :=
    (mul_le_of_le_one_left (Real.exp_pos _).le hα1).trans hlo
  linarith

/-- The length `ℓ = ue^{t/2}/h` of the state before a return lies between `1` and `l`, so that the
partition of §25.6 [sub:common-path-6] exists. -/
private lemma farColumns_ell {l : ℕ} [NeZero l] {d : RespData l} {ε u h E t : ℝ}
    (hs : NatScale ε l u h E (upT u)) (hε : ε ≤ 1) (ht0 : 0 ≤ t) (htT : t ≤ upT u)
    (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u) :
    d.β = Real.exp (-(t + -(2 * Real.log h))) / d.m ∧ 1 ≤ ellOf d ∧ ellOf d ≤ l := by
  obtain ⟨hh, hh1⟩ := hs.base.mesh
  have hu : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := ht0.trans htT
  have e1 : Real.exp (-(-(2 * Real.log h))) = h ^ 2 := by
    rw [neg_neg, two_mul, Real.exp_add, Real.exp_log hh, sq]
  have e2 : Real.exp (-(2 * Real.log h) / 2) = 1 / h := by
    rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh, one_div]
  have hwid : d.β = Real.exp (-(t + -(2 * Real.log h))) / d.m := by
    rw [hβ, hm, neg_add, Real.exp_add, e1, mul_comm]
  have hell : ellOf d = u * Real.exp (t / 2) / h := by
    rw [ellOf_elapsed d (hm ▸ hu0) hwid, hm, add_div, Real.exp_add, e2]
    ring
  have h1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  refine ⟨hwid, ?_, ?_⟩
  · rw [hell, one_le_div hh]
    exact hh1.trans (one_le_mul_of_one_le_of_one_le hu h1)
  · rw [hell, div_le_iff₀ hh]
    have h2 : Real.log u ≤ upT u := hs.log_small.trans (mul_le_of_le_one_left hT0 hε)
    have h3 : u ≤ Real.exp (upT u) := (Real.log_le_iff_le_exp hu0).1 h2
    calc u * Real.exp (t / 2) ≤ Real.exp (upT u) * Real.exp (upT u) :=
          mul_le_mul h3 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 * upT u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (4 * upT u) := Real.exp_le_exp.2 (by linarith)
      _ ≤ h * l := hs.side.1
      _ = _ := mul_comm _ _

/-- The retained span at a return, §25.4 [sub:common-path-4]: for a list near the remaining tiles
the bound `.41H` becomes `H/2` and the lower bound loses the factor `1 − α₁`, as long as
`lo ≥ e^{−t}`. -/
theorem return_span (p : GoodPar) (hO : p.O.Holds) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1)
    (k : ℕ) (hk : 120 ≤ k ∧ 4 * k ≤ p.k) (κ Ca : ℝ) (hκ : 3 ≤ κ) (C : ℕ → ℝ) (hC : Monotone C)
    (hC1 : ∀ j, 1 ≤ C j) (θ α α₁ : ℝ) (hθ : TestExp k (1 / 200) θ α)
    (hα₁ : 0 < α₁ ∧ α₁ ≤ 1 / 100) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt q : ℕ) [NeZero l] [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h E t e c₂ lo Hs : ℝ) (m₀ : ℂ) (A : Set Ω)
      (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X : Finset (TileIndex kt kt)) (Q : Finset (Finset (TileIndex kt kt)))
      (Z : Site l → ℝ) (S₀ : Matrix (Site l) (Fin q) ℝ),
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A →
      let d := stateData' (tileOp (R ω) X) E (1 / u) (Z, t - 2 * Real.log h)
      RetState p m₀ e κ ε α (k + 10) C u h E t (tileOp (R ω) X) Z d →
      (∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) X S ∧
        (∀ (N : ℕ) (M : Matrix (Site l) (Fin N) ℝ) (y : Site l),
          SourceFirst d (Real.exp (-(t / 150))) (k + 10) C
            ((tilePt (R ω) S).map Complex.re * M) y) ∧
        Success d (tilePt (R ω) S) (tileReg Fa S) θ t (-(2 * Real.log h))) →
      let X' := X \ Q.biUnion id
      NearList h (upT u) Fa X' S₀ → (q : ℝ) ≤ u → (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) →
      Real.exp (-t) ≤ lo → 1 ≤ Hs → SpanOK d S₀ c₂ lo (0.41 * Hs) →
        SpanOK (stateData' (tileOp (R ω) X') E (1 / u) (Z, t - 2 * Real.log h)) S₀ c₂
          ((1 - α₁) * lo) (Hs / 2) := by
  obtain ⟨Cpol, Hn, An, hAn, hF, HT⟩ := returnHyp_tiles p hO hp hq k hk κ Ca hκ C hC hC1
  obtain ⟨ε₁, hε₁, HT⟩ := HT θ α hθ
  obtain ⟨Cj, -, HE⟩ := elapsed_root (κm := 1 / 4) (κp := 4) (clo := p.O.mlo) (chi := p.O.mhi)
    ⟨by norm_num, by norm_num⟩ hO.cells
  obtain ⟨C₀, hC₀, HE⟩ := HE hF 1 1 one_pos one_pos
  obtain ⟨Ak, Ce, se, me, -, hCe, hse, HE⟩ := HE An hAn
  obtain ⟨C₁, hC₁, HR⟩ := remote_outputs hF
  obtain ⟨sr, mr, hsr, HR⟩ := HR An hAn
  have hα := hθ.cap.1
  have hq1 : 0 < 1 - p.q := by linarith [hq.2]
  obtain ⟨s, hs0, s1, s2, s3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ se ∧ s ≤ sr ∧ s ≤ (1 - p.q) / (2 * Ce) :=
    ⟨min se (min sr ((1 - p.q) / (2 * Ce))), lt_min hse (lt_min hsr (div_pos hq1 (by positivity))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨M, M1, M2, M3, M4⟩ : ∃ M : ℝ, C₀ / α ≤ M ∧ C₁ / α ≤ M ∧
      160 + 80 * Real.log (2000 / α₁) ≤ M ∧ 1 ≤ M :=
    ⟨max (max (C₀ / α) (C₁ / α)) (max (160 + 80 * Real.log (2000 / α₁)) 1), by simp, by simp,
      by simp, by simp⟩
  obtain ⟨uL, -, HL⟩ := farColumns_large M
  obtain ⟨uC, -, HC⟩ := retCharge_small s hs0
  obtain ⟨uN, -, HN⟩ := nearList_near
  obtain ⟨U, U1, U2, U3, U4, U5, U6⟩ : ∃ U : ℝ, me ≤ U ∧ mr ≤ U ∧ uL ≤ U ∧ uC ≤ U ∧ uN ≤ U ∧
      1 ≤ U :=
    ⟨max (max (max me mr) (max uL uC)) (max uN 1), by simp, by simp, by simp, by simp, by simp,
      by simp⟩
  have hU0 : 0 < U := by linarith
  obtain ⟨ε, hε, x1, x2, x3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ 1 ∧ ε ≤ 1 / U :=
    ⟨min ε₁ (min 1 (1 / U)), lt_min hε₁ (lt_min one_pos (one_div_pos.2 hU0)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε, hε, ?_⟩
  intro l kt q _ _ Ω mp _ μ u h E t e c₂ lo Hs m₀ A Fa R BA ω X Q Z S₀ hT hω d hS hQ X' hN hqu h0
    h1 hlo hHs hsp
  -- the sizes
  have hUu : U ≤ u := by
    have h2 := one_div_le_one_div_of_le hε x3
    rw [one_div_one_div] at h2
    exact h2.trans hS.scale.large
  have hu1 : 1 ≤ u := U6.trans hUu
  have hu0 : 0 < u := by linarith
  obtain ⟨hh, hh1⟩ := hS.scale.base.mesh
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hMt : M * (1 + Real.log u) ≤ t := (HL u (U3.trans hUu)).trans hS.time.1
  have hMt' : M ≤ t := le_trans (le_mul_of_one_le_right (by linarith) (by linarith)) hMt
  have ht0 : 0 ≤ t := by linarith
  have hut : u ≤ Real.exp t := by
    have h2 : 1 + Real.log u ≤ t := le_trans (le_mul_of_one_le_left (by linarith) M4) hMt
    exact (Real.log_le_iff_le_exp hu0).1 (by linarith)
  have hm : d.m = u := hS.size.1
  have hβ : d.β = h ^ 2 * Real.exp (-t) / u := hS.size.2
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  obtain ⟨hwid, hl1, hl2⟩ := farColumns_ell hS.scale x2 ht0 hS.time.2 hm hβ
  obtain ⟨cg, hcg, hcy⟩ := cyclicGrid_exists l hl1 hl2
  -- the hypotheses of the return
  have hupT : 0 ≤ upT u := ht0.trans hS.time.2
  have hS1 : RetState p m₀ e κ ε₁ α (k + 10) C u h E t (tileOp (R ω) X) Z d :=
    { hS with scale := farColumns_scale hS.scale hε x1 hupT }
  obtain ⟨Δc, Sc, κc, hRH, hκ01, hκc⟩ := HT l kt Ω mp μ u h E t e m₀ A Fa R BA ω X Q Z d cg hcg
    hcy hT hω hS1 hQ
  obtain ⟨-, hrc⟩ := HC u t (U4.trans hUu) ht0 hS.time.2
  have hρs : κc / d.m ≤ s := by
    rw [hm]
    exact (div_le_div_of_nonneg_right hκc hu0.le).trans hrc
  have hκ0 : 0 ≤ κc := by
    rcases hκ01 with h2 | h2
    · linarith
    · rw [h2.1]
  have hρ0 : 0 ≤ κc / d.m := by rw [hm]; exact div_nonneg hκ0 hu0.le
  have hprem : ∀ c, c / α ≤ M → c * Real.log (Real.exp 1 * d.m) ≤ α * t := fun c hc => by
    rw [hm, Real.log_mul (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
    rw [div_le_iff₀ hα] at hc
    calc c * (1 + Real.log u) ≤ M * α * (1 + Real.log u) :=
          mul_le_mul_of_nonneg_right hc (by linarith)
      _ = α * (M * (1 + Real.log u)) := by ring
      _ ≤ α * t := mul_le_mul_of_nonneg_left hMt hα.le
  -- the operator after the return
  have hsub : Q.biUnion id ⊆ X := fun a ha => by
    obtain ⟨S, hS', haS⟩ := Finset.mem_biUnion.1 ha
    exact graphs_subset (hQ S hS').1.1 haS
  have hham : respHam' (tileOp (R ω) X) Z + tilePt (R ω) (Q.biUnion id) =
      respHam' (tileOp (R ω) X') Z := by
    simp only [respHam', tileOp, tilePt]
    rw [← Finset.sum_sdiff hsub]
    simp only [X']
    abel
  have hsym : RealSym (tileOp (R ω) X') := by
    have h2 := (tilePt_size hT hu1 (by linarith) ω X').1
    have h3 : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
    have e : tileOp (R ω) X' = Anderson2D.hopping l - tilePt (R ω) X' := by
      simp only [tileOp, tilePt]
    rw [e]
    refine ⟨h3.1.sub h2.1, fun x z => ?_⟩
    rw [Matrix.sub_apply, Complex.sub_im, h3.2, h2.2, sub_zero]
  -- the new positive root
  have hme : me ≤ d.m := hm ▸ U1.trans hUu
  obtain ⟨hex, hcon⟩ := HE (1 / 200) θ α hθ l _ _ E d cg Δc Sc t _ κc hme (hprem C₀ M1) hRH hκ01
    (hρs.trans s1)
  obtain ⟨ν', hν', -⟩ := hex
  have hQd := (hcon ν' hν').2.2.2.1
  simp only [restored] at hQd
  have hgap : OpNormLe (analyticQ (fieldPencil (respHam' (tileOp (R ω) X') Z) E d.β ν')⁻¹ d.β)
      (p.q + Ce * (κc / d.m)) := by
    refine farColumns_opNorm hq.1 (mul_nonneg hCe.le hρ0) hS.good.gap ?_
    rw [← hham]
    exact hQd
  have hq' : p.q + Ce * (κc / d.m) < 1 := by
    have h2 := mul_le_mul_of_nonneg_left (hρs.trans s3) hCe.le
    have e2 : Ce * ((1 - p.q) / (2 * Ce)) = (1 - p.q) / 2 := by field_simp
    linarith
  have hpos : IsPositiveRoot (respHam' (tileOp (R ω) X') Z) E d.β ν' := hham ▸ hν'
  have hγ : (0 : ℝ) < 1 / u := by positivity
  have hrem : Grid.remVar (1 / u) (t - 2 * Real.log h) = d.β :=
    (farColumns_width (tileOp (R ω) X) E (1 / u) (t - 2 * Real.log h) Z).symm
  have hgr : IsGappedRoot (respHam' (tileOp (R ω) X') Z) E
      (Grid.remVar (1 / u) (t - 2 * Real.log h)) (p.q + Ce * (κc / d.m)) ν' := by
    rw [hrem]
    exact ⟨hpos, add_nonneg hq.1 (mul_nonneg hCe.le hρ0), hq', hgap⟩
  have hfield := (rootField_eq' (p := (Z, t - 2 * Real.log h)) hsym hgr hγ).2
  have hnew : stateData' (tileOp (R ω) X') E (1 / u) (Z, t - 2 * Real.log h) =
      restored (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id)) E d ν' :=
    farColumns_restored hham hfield
  -- the remote bounds
  have hsep := separated_tiles (t := t) hh (hT.support ω) (X := X) (Q := Q)
    fun S hS' => (hQ S hS').1.1
  have hrem' := HR (1 / 200) θ α hθ l _ _ E d cg Δc Sc t _ κc (by rw [hm]; exact U2.trans hUu)
    (hprem C₁ M2) hRH hκ01 (hρs.trans s2) _ hsep ν' hν'
  rw [← hnew] at hrem'
  -- the jump
  obtain ⟨r, D, hr, hD, hat⟩ := hsp
  refine ⟨r, D, hr, hD, ?_⟩
  have hnear : ∀ w : Fin r → ℝ, ∀ a ∉ nearTiles (tileReg Fa X') (1 / 8) t (-(2 * Real.log h)),
      colVec (S₀ * D) w a = 0 := fun w a ha => by
    have h2 : ∀ j, S₀ a j = 0 := fun j => by
      by_contra h3
      exact ha (HN l kt q u h t Fa X' S₀ (U5.trans hUu) hh hS.time.1 hN a j h3)
    have h3 : ((S₀ * D) *ᵥ w) a = 0 := by
      rw [← mulVec_mulVec]
      simp only [mulVec, dotProduct, h2, zero_mul, Finset.sum_const_zero]
    rw [colVec, h3, Complex.ofReal_zero]
  have hmass : ∀ d₁ : RespData l, 0 < d₁.β → 0 < d₁.m → (∀ x, 0 < (d₁.ν x).im) →
      ∀ x, 0 < d₁.mass x := fun d₁ b1 b2 b3 x => mul_pos (div_pos b1 b2) (pow_pos (b3 x) 2)
  have hlo0 : 0 < lo := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hα1 : α₁ ≤ 1 := by linarith [hα₁.2]
  obtain ⟨j3, j4⟩ := farColumns_rows (u := u) (q := q) (lo := lo) hα₁.1 hα1 hut (Nat.cast_nonneg _)
    hqu (M3.trans hMt') hlo
  refine span_jump (ε := Real.exp (-(Real.exp t / 20))) (K := q) hlo0 hHs (Real.exp_pos _).le hα₁
    (fun x => ⟨?_, ?_⟩) (fun w => farColumns_list h0 h1 hD w)
    (fun w => (hrem' _ (hnear w)).1) (fun w => (hrem' _ (hnear w)).2) j3 j4 hat
  · exact hmass d hβ0 (hm ▸ hu0) hS.root.2.2 x
  · refine hmass _ ?_ ?_ ?_ x
    · rw [farColumns_width, hrem]
      exact hβ0
    · rw [farColumns_size]
      positivity
    · rw [farColumns_field, hfield]
      exact hpos.2.2

end AndersonEdge
