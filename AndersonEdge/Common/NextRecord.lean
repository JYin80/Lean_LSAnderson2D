module

public import AndersonEdge.Common.ReturnData

/-!
# The record after a return

§25.6 [sub:common-path-6] and (25.11) [eq:G105]: the state of the operator with the residual of the
selected components restored, in the domain of the positive root and with the entrance record of the
next interval.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Inner Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l kt : ℕ} [NeZero l] [NeZero kt]

/-- Adding back the residual of a set `S` of surviving tiles, §25.4 [sub:common-path-4]:
`A − ∑_{X} R + ∑_{S} R = A − ∑_{X \ S} R`. -/
theorem tileOp_restore (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    {X S : Finset (TileIndex kt kt)} (hS : S ⊆ X) :
    tileOp R X + tilePt R S = tileOp R (X \ S) := by
  rw [tileOp, tileOp, tilePt, ← Finset.sum_sdiff hS]
  abel

/-- The state after the return, §25.6 [sub:common-path-6]: if the operator `H + Δ` has the gapped
positive root `ν'` at the point `(Z, s)`, then the point is in its domain and its state has the
size, the width, the field `ν'` and the resolvent of `restored`. -/
theorem state_restored {H Δ : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) (hΔ : RealSym Δ)
    {E γ s q : ℝ} (hγ : 0 < γ) {Z : Site l → ℝ} {d : RespData l}
    (hd : d.m = 1 / γ ∧ d.β = remVar γ s) {ν' : Site l → ℂ}
    (hr : IsGappedRoot (respHam' H Z + Δ) E d.β q ν') (hq : q < 1) :
    (Z, s) ∈ rootDomain' (H + Δ) E γ ∧
      stateData' (H + Δ) E γ (Z, s) = restored (respHam' H Z) Δ E d ν' := by
  have e : respHam' H Z + Δ = respHam' (H + Δ) Z := by
    unfold respHam'
    abel
  have hr' : IsGappedRoot (respHam' (H + Δ) Z) E (remVar γ s) q ν' := by
    rw [← e, ← hd.2]
    exact hr
  have hsym : RealSym (H + Δ) := transferSquares_rs_add hH hΔ
  obtain ⟨h1, h2⟩ := rootField_eq' (p := (Z, s)) hsym hr' hγ
  refine ⟨h1, ?_⟩
  unfold stateData' restored stateG'
  simp only [h2, hd.1, hd.2, e]

/-- The length `ℓ = ue^{t/2}/h` of the state before a return, (15.4) [eq:dictionary]. -/
private lemma nextRecord_ell {d : RespData l} {u h t : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u) :
    ellOf d = u * Real.exp (t / 2) / h := by
  have hm0 : 0 < d.m := hm ▸ hu
  have e1 : Real.exp (-(t + -(2 * Real.log h))) = h ^ 2 * Real.exp (-t) := by
    rw [show -(t + -(2 * Real.log h)) = Real.log h + Real.log h + -t by ring, Real.exp_add,
      Real.exp_add, Real.exp_log hh]
    ring
  have e2 : Real.exp ((t + -(2 * Real.log h)) / 2) = Real.exp (t / 2) / h := by
    rw [show (t + -(2 * Real.log h)) / 2 = t / 2 - Real.log h by ring, Real.exp_sub,
      Real.exp_log hh]
  have hwid : d.β = Real.exp (-(t + -(2 * Real.log h))) / d.m := by
    rw [e1, hm, hβ]
  rw [ellOf_elapsed d hm0 hwid, hm, e2]
  ring

/-- The length of the state before a return lies between `1` and `l`, so that there is a partition,
§25.6 [sub:common-path-6]. -/
private lemma nextRecord_ellRange {d : RespData l} {ε u h E t : ℝ}
    (hsc : NatScale ε l u h E (upT u)) (hε : ε ≤ 1) (ht0 : 0 ≤ t) (htT : t ≤ upT u)
    (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u) :
    1 ≤ ellOf d ∧ ellOf d ≤ l := by
  obtain ⟨hh, hh1⟩ := hsc.base.mesh
  have hu : 1 ≤ u := hsc.base.size
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := by
    unfold upT
    positivity
  have e1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  rw [nextRecord_ell hu0 hh hm hβ]
  constructor
  · rw [one_le_div hh]
    exact hh1.trans (one_le_mul_of_one_le_of_one_le hu e1)
  · rw [div_le_iff₀ hh]
    have h1 : Real.log u ≤ upT u := hsc.log_small.trans (mul_le_of_le_one_left hT0 hε)
    have h2 : u ≤ Real.exp (upT u) := (Real.log_le_iff_le_exp hu0).1 h1
    calc u * Real.exp (t / 2) ≤ Real.exp (upT u) * Real.exp (upT u) :=
          mul_le_mul h2 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 * upT u) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (4 * upT u) := Real.exp_le_exp.2 (by linarith)
      _ ≤ h * l := hsc.side.1
      _ = l * h := mul_comm _ _

omit [NeZero l] in
/-- The ranges of the parameters are monotone in the smallness, §24.1 [sub:native-legs-1]. -/
private lemma nextRecord_scale {ε ε' u h E T : ℝ} (h0 : 0 < ε) (hle : ε ≤ ε') (hT : 0 ≤ T)
    (hs : NatScale ε l u h E T) : NatScale ε' l u h E T := by
  have hu : 0 ≤ u := by linarith [hs.base.size]
  exact
    { base := hs.base
      large := (one_div_le_one_div_of_le h0 hle).trans hs.large
      log_small := hs.log_small.trans (mul_le_mul_of_nonneg_right hle hT)
      clock := hs.clock.trans (mul_le_mul_of_nonneg_right hle hu)
      side := hs.side }

/-- A large size: `u^{.00016}` exceeds the logarithm and a constant, `u^{.0751}` a constant, and
`u` a third one, for the rows of §25.6 [sub:common-path-6]. -/
private lemma nextRecord_large (M N P m : ℝ) : ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
    M * (1 + Real.log u) ≤ u ^ (0.00016 : ℝ) ∧ N ≤ u ^ (0.00016 : ℝ) ∧
      P ≤ u ^ (0.0751 : ℝ) ∧ m ≤ u := by
  have hc : 0 < 1 / (2 * (|M| + 1)) := by positivity
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound hc
  have h2 := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).eventually_ge_atTop N
  have h4 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.0751 by norm_num)).eventually_ge_atTop P
  have h5 := Filter.eventually_ge_atTop m
  have h6 := Filter.eventually_ge_atTop (2 : ℝ)
  obtain ⟨U, H⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  refine ⟨max U 1, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  refine ⟨?_, a3, a4, a5⟩
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at a1
  have h7 : M * (1 + Real.log u) ≤ (|M| + 1) * (2 * Real.log u) :=
    mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by linarith) (by positivity)
  linarith

/-- The charge of a return against the size: `(2r_t + 2)/u ≤ 66u^{−.1001}` for `t ≤ T`, (25.3)
[eq:G97]. -/
private lemma nextRecord_charge {u t : ℝ} (hu : 1 ≤ u) (htT : t ≤ upT u) :
    retCharge u t / u ≤ 66 * u ^ (-(0.1001 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have h1 : u ^ (-(0.0001 : ℝ)) * u ^ (0.9 : ℝ) = u ^ (0.8999 : ℝ) := by
    rw [← Real.rpow_add hu0]
    congr 1
    norm_num
  have h2 : 1 ≤ u ^ (0.8999 : ℝ) := Real.one_le_rpow hu (by norm_num)
  have h3 : u ^ (-(0.1001 : ℝ)) * u = u ^ (0.8999 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    congr 1
    norm_num
  rw [div_le_iff₀ hu0, mul_assoc, h3]
  have h4 : t * u ^ (-(0.0001 : ℝ)) ≤ 32 * u ^ (0.8999 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right htT (Real.rpow_nonneg hu0.le _)).trans_eq ?_
    unfold upT
    rw [← h1]
    ring
  unfold retCharge
  linarith

/-- The triangle inequality for the operator norm, for the gap after the return, (25.11)
[eq:G105]. -/
private lemma nextRecord_opNorm {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : OpNormLe A a) (hB : OpNormLe (B - A) b) : OpNormLe B (a + b) := by
  intro x
  have hx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ a * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hA x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have h2 : Real.sqrt (∑ i, ‖((B - A) *ᵥ x) i‖ ^ 2) ≤ b * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hB x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  have h3 : Real.sqrt (∑ i, ‖(B *ᵥ x) i‖ ^ 2) ≤ (a + b) * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    have h4 := norm_add_le (WithLp.toLp 2 (A *ᵥ x)) (WithLp.toLp 2 ((B - A) *ᵥ x))
    rw [← WithLp.toLp_add, ← add_mulVec, add_sub_cancel, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h4
    exact h4.trans ((add_le_add h1 h2).trans_eq (by ring))
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h5

omit [NeZero l] in
/-- The triangle inequality on a square, for the empirical error of (A) [eq:gap]. -/
private lemma nextRecord_sqrtAdd (s : Finset (Site l)) (f g : Site l → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖f a + g a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖f a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖g a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 fun a : s => f a) (WithLp.toLp 2 fun a : s => g a)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq] at h
  simp only [Pi.add_apply] at h
  rwa [Finset.sum_coe_sort s fun a => ‖f a + g a‖ ^ 2,
    Finset.sum_coe_sort s fun a => ‖f a‖ ^ 2, Finset.sum_coe_sort s fun a => ‖g a‖ ^ 2] at h

/-- The cell form of nonnegative masses is nonnegative, (B) [eq:regular]. -/
private lemma nextRecord_form_nonneg (G : CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) : 0 ≤ G.form c f := by
  classical
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => ?_)
  split_ifs
  exacts [sq_nonneg _, le_rfl]

omit [NeZero l] in
/-- The partitions of a length with smaller lower and larger upper ratio, §25.6
[sub:common-path-6]. -/
private lemma nextRecord_comparable {G : CellGrid l} {κm κp κm' κp' ℓ : ℝ}
    (hG : G.Comparable κm κp ℓ) (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (hℓ : 0 ≤ ℓ) :
    G.Comparable κm' κp' ℓ := by
  have key : ∀ {k : ℕ} {cz : ZMod l → Fin k}, ArcComparable cz κm κp ℓ →
      ArcComparable cz κm' κp' ℓ := fun H i => by
    obtain ⟨a, len, a1, a2, a3, a4, a5⟩ := H i
    exact ⟨a, len, a1, a2, a3, a4.imp (fun h => (mul_le_mul_of_nonneg_right h1 hℓ).trans h) id,
      a5.trans (mul_le_mul_of_nonneg_right h2 hℓ)⟩
  exact ⟨key hG.1, key hG.2⟩

/-- The two states of a return have the same length `ℓ`, (15.4) [eq:dictionary]. -/
private lemma nextRecord_sameEll {d ds : RespData l} (hm : ds.m = d.m) (hβ : ds.β = d.β) :
    ellOf ds = ellOf d := by
  unfold ellOf RespData.h
  rw [hm, hβ]

/-- The cap of the entries after the return as the entrance scale of the logarithm, (25.11)
[eq:G105]: `log(2 + |G| + 1/y) ≤ X + 1` for `X ≥ 1.03`. -/
private lemma nextRecord_cap {d : RespData l} {X : ℝ} (h : LogCapLe d X) (hX : 1.03 ≤ X)
    (hy : ∀ x, 0 < d.y x) (x z : Site l) :
    Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ X + 1 := by
  have h1 := h x x z
  have h2 : ‖d.G x z‖ ≤ Real.exp X := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have h3 : 1 / d.y x ≤ Real.exp X := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
    linarith [norm_nonneg (d.ν x)]
  have h4 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
  have h5 : 0 < 2 + (‖d.G x z‖ + 1 / d.y x) := by linarith [norm_nonneg (d.G x z)]
  rw [Real.log_le_iff_le_exp h5]
  have h6 : (2.79 : ℝ) ≤ Real.exp X := by
    have h7 : Real.exp 1.03 ≤ Real.exp X := Real.exp_le_exp.2 hX
    have h8 : Real.exp 1.03 = Real.exp 1 * Real.exp 0.03 := by
      rw [← Real.exp_add]
      norm_num
    have h9 : (1.03 : ℝ) ≤ Real.exp 0.03 := by
      have := Real.add_one_le_exp (0.03 : ℝ)
      linarith
    have h10 := mul_le_mul Real.exp_one_gt_d9.le h9 (by norm_num) (Real.exp_pos 1).le
    linarith
  have h11 : Real.exp (X + 1) = Real.exp X * Real.exp 1 := Real.exp_add _ _
  have h12 := mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le (Real.exp_pos X).le
  nlinarith

/-- The two-sided form comparison after the return, (25.11) [eq:G105]: the jump map of the masses
changes the cell form by a small factor, so the constants become `b/4` and `4B`. -/
private lemma nextRecord_formBounds {d ds : RespData l} {G : CellGrid l} {κm κp ℓ lam bf Bf CJ
    mlo : ℝ} (hG : G.Comparable κm κp ℓ) (hbf : 0 < bf ∧ bf ≤ Bf)
    (hJ : ∀ (cm cp : Site l → ℝ) (lam : ℝ), G.Comparable κm κp ℓ → (∀ a, 0 < cm a) →
      (∀ a, 0 < cp a) → (∀ I, mlo ≤ G.cellMass cm I) → 0 ≤ lam → lam ≤ 1 →
      (∀ I, Real.sqrt (∑ a, if G.cell a = I then
        (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 else 0) ≤ lam) → ∀ f : Site l → ℝ,
        |G.form cm (G.jumpMap cm cp f) - G.form cp f| ≤ CJ * lam * G.form cp f)
    (hc : ∀ a, 0 < d.mass a) (hcs : ∀ a, 0 < ds.mass a) (hmlo : ∀ I, mlo ≤ G.cellMass d.mass I)
    (hF : FormBounds d G bf Bf) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (h2 : lam ≤ bf / 4)
    (h3 : CJ * lam ≤ 1 / 2)
    (hamp : ∀ I, ∑ a ∈ Probe.cellSet G I,
      (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 ≤ lam ^ 2)
    (hform : ∀ f : Site l → ℝ, |f ⬝ᵥ (ds.Lap *ᵥ f) -
      G.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ G.jumpMap d.mass ds.mass f)| ≤
        lam * G.form ds.mass f) :
    FormBounds ds G (bf / 4) (4 * Bf) := by
  classical
  intro f
  have hamp' : ∀ I, Real.sqrt (∑ a, if G.cell a = I then
      (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 else 0) ≤ lam := fun I => by
    have h := hamp I
    rw [Probe.cellSet, Finset.sum_filter] at h
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    exact Real.sqrt_sq h0
  have hj := hJ d.mass ds.mass lam hG hc hcs hmlo h0 h1 hamp' f
  have hD : 0 ≤ G.form ds.mass f := nextRecord_form_nonneg G (fun a => (hcs a).le) f
  obtain ⟨hlo, hhi⟩ := hF (G.jumpMap d.mass ds.mass f)
  have hf := abs_le.1 (hform f)
  have hj2 : |G.form d.mass (G.jumpMap d.mass ds.mass f) - G.form ds.mass f| ≤
      G.form ds.mass f / 2 := by
    refine hj.trans ?_
    have := mul_le_mul_of_nonneg_right h3 hD
    linarith
  have hj3 := abs_le.1 hj2
  have hlamD : lam * G.form ds.mass f ≤ bf / 4 * G.form ds.mass f :=
    mul_le_mul_of_nonneg_right h2 hD
  have hBf : 0 < Bf := lt_of_lt_of_le hbf.1 hbf.2
  have hbD : bf * (G.form ds.mass f / 2) ≤
      bf * G.form d.mass (G.jumpMap d.mass ds.mass f) :=
    mul_le_mul_of_nonneg_left (by linarith [hj3.1]) hbf.1.le
  have hBD : Bf * G.form d.mass (G.jumpMap d.mass ds.mass f) ≤
      Bf * (3 / 2 * G.form ds.mass f) :=
    mul_le_mul_of_nonneg_left (by linarith [hj3.2]) hBf.le
  have hbB : bf * G.form ds.mass f ≤ Bf * G.form ds.mass f := mul_le_mul_of_nonneg_right hbf.2 hD
  have hBD0 : 0 ≤ Bf * G.form ds.mass f := mul_nonneg hBf.le hD
  unfold lapForm at hlo hhi ⊢
  constructor <;> linarith [hf.1, hf.2]

/-- The weighted cell bounds of (B) [eq:regular] after the return, from the weighted bound of the
restored operator on each cell, (25.11) [eq:G105]. -/
private lemma nextRecord_weighted {ds : RespData l} {G : CellGrid l} {k : ℕ} {Ak C' : ℝ}
    (hA : Ak ≤ C') (hc : ∀ a, 0 ≤ ds.mass a) (hne : ∀ I, (Probe.cellSet G I).Nonempty)
    (hW : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) :
    CellWeighted ds k C' G := by
  intro S hS I x
  have h1 : WeightedOpLe ds (Probe.cellSet G I)
      (fun a => (1 + Probe.rhoSet ds (Probe.cellSet G I) a) ^ k) S Ak := by
    obtain ⟨h1, h2⟩ := hW _ (hne I)
    rcases hS with rfl | hS
    · exact h1
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact h2
  have h2 := h1 (Probe.restrictTo (Probe.cellSet G I) x) fun a ha => by
    simp [Probe.restrictTo, ha]
  refine h2.trans (mul_le_mul_of_nonneg_right hA ?_)
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The entrance record after a return, §25.6 [sub:common-path-6]. The low constants `c'` depend on
the constants of the conclusions before the return, on the gap `q + δ` and on the source constants
of order at most `j₀` only; the high constant `C'` also on the order `k`, on `C` and on `C_h`. The
empirical error grows by `u^{−1/40}/2`, and the logarithm of the entries is at most `18θt`. -/
theorem return_record (O : LegOut) (hO : O.Holds) (q δ ρ₀ Clab aH ym Yp : ℝ)
    (hq : 0 ≤ q ∧ 0 < δ ∧ q + δ < 1) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 32) (hlab : 0 ≤ Clab)
    (hy : 0 < ym ∧ ym ≤ Yp) (low low' : Finset ℕ) (h0 : 0 ∈ low)
    (hl : 0 ∈ low' ∧ 60 ∈ low' ∧ ∀ j ∈ low', j = 0 ∨ 60 ≤ j) (j₀ : ℕ)
    (hj : ∀ j ∈ low', ∃ i ≤ j₀, j = 2 * i) (Clow : ℕ → ℝ) :
    ∃ c' : LegLow, c'.Ok ∧ (c'.qin = q + δ ∧ c'.ρ₀ = ρ₀ ∧ c'.Clab = Clab ∧ c'.aH = aH ∧ c'.ym = ym ∧
      c'.Yp = Yp ∧ c'.low = low') ∧
    ∀ (k kl : ℕ) (Ch κ Ca : ℝ) (C : ℕ → ℝ), 120 ≤ k → j₀ ≤ k → 4 * k ≤ kl → 3 ≤ κ → Monotone C →
      (∀ j, 1 ≤ C j) → (∀ j ≤ j₀, C j = Clow j) → ∃ C' : ℝ, ∀ θ α : ℝ, TestExp k (1 / 200) θ α →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt : ℕ) [NeZero l] [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h E t e : ℝ) (m₀ : ℂ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X : Finset (TileIndex kt kt)) (Q : Finset (Finset (TileIndex kt kt)))
      (Z : Site l → ℝ),
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A →
      let p : GoodPar := ⟨O, q, ρ₀, low, kl, Ch⟩
      let d := stateData' (tileOp (R ω) X) E (1 / u) (Z, t - 2 * Real.log h)
      RetState p m₀ e κ ε α (k + 10) C u h E t (tileOp (R ω) X) Z d →
      (∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) X S ∧
        (∀ (N : ℕ) (M : Matrix (Site l) (Fin N) ℝ) (y : Site l),
          SourceFirst d (Real.exp (-(t / 150))) (k + 10) C
            ((tilePt (R ω) S).map Complex.re * M) y) ∧
        Success d (tilePt (R ω) S) (tileReg Fa S) θ t (-(2 * Real.log h))) →
      let X' := X \ Q.biUnion id
      (Z, t - 2 * Real.log h) ∈ rootDomain' (tileOp (R ω) X') E (1 / u) ∧
      ∀ G : CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) → CyclicGrid G →
        StateRec c' k C' (18 * θ * t + 1) (e + u ^ (-(1 / 40) : ℝ) / 2) m₀ G
          (stateData' (tileOp (R ω) X') E (1 / u) (Z, t - 2 * Real.log h)) := by
  obtain ⟨Cj, -, HR⟩ := elapsed_root (κm := 1 / 4) (κp := 4) (clo := O.mlo) (chi := O.mhi)
    ⟨by norm_num, by norm_num⟩ hO.cells
  obtain ⟨CJ, hCJ, HJ⟩ := spatial_jumpForm O.mlo hO.cells.1
  have hbf := hO.form
  have hBf : 0 < O.Bf := lt_of_lt_of_le hbf.1 hbf.2
  have hq0 : 0 ≤ q ∧ q < 1 := ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩
  let c' : LegLow :=
    { qin := q + δ
      ρ₀ := ρ₀
      b := O.bf / 4
      B := 4 * O.Bf
      κm := 1 / 2
      κp := 2
      ym := ym
      Yp := Yp
      Clab := Clab
      aH := aH
      low := low'
      K := fun j => 4 * (Cj (j / 2) * (1 + Clow (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 }
  have hc' : c'.Ok :=
    { gap := ⟨by dsimp only [c']; linarith [hq.1, hq.2.1], hq.2.2⟩
      side := hρ
      form := ⟨by dsimp only [c']; linarith [hbf.1], by dsimp only [c']; linarith [hbf.2]⟩
      part := ⟨by dsimp only [c']; norm_num, by dsimp only [c']; norm_num⟩
      center := hy
      lab := hlab
      orders := hl }
  refine ⟨c', hc', ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k kl Ch κ Ca C hk hjk hkl hκ hC hC1 hCl
  obtain ⟨Cpol, Hn, An, hAn, hF, HT⟩ := returnHyp_tiles ⟨O, q, ρ₀, low, kl, Ch⟩ hO h0 hq0 k
    ⟨hk, hkl⟩ κ Ca hκ C hC hC1
  obtain ⟨C₀, hC₀, HR'⟩ := HR hF ρ₀ 1 hρ.1 one_pos
  obtain ⟨Ak, Cr, sr, mr, -, hCr, hsr, HR''⟩ := HR' An hAn
  obtain ⟨C₁, hC₁, HC⟩ := elapsed_cap hF
  obtain ⟨Cc, sc, mc, -, hsc, HC'⟩ := HC An hAn
  refine ⟨max Ak (4 * (Cj k * (1 + C k) ^ (2 * k + 6) + 1) ^ 4), fun θ α hTE => ?_⟩
  obtain ⟨εr, hεr, HT'⟩ := HT θ α hTE
  have hθ : 0 < θ := hTE.test.1
  have hα : 0 < α := hTE.cap.1
  -- the thresholds of the size
  obtain ⟨smax, hsmax, s1, s2, s3, s4⟩ : ∃ smax : ℝ, 0 < smax ∧ smax ≤ sr ∧ smax ≤ sc ∧
      Cr * smax ≤ δ ∧ Cr * smax ≤ min 1 (min (O.bf / 4) (1 / (2 * CJ))) := by
    have hm : 0 < min 1 (min (O.bf / 4) (1 / (2 * CJ))) :=
      lt_min one_pos (lt_min (by linarith [hbf.1]) (one_div_pos.2 (by positivity)))
    refine ⟨min (min sr sc) (min (δ / Cr) (min 1 (min (O.bf / 4) (1 / (2 * CJ))) / Cr)),
      lt_min (lt_min hsr hsc) (lt_min (div_pos hq.2.1 hCr) (div_pos hm hCr)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hCr).1 ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm]
      exact (le_div_iff₀ hCr).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨U₁, hU₁, HL⟩ := nextRecord_large (max C₀ C₁ / α) (1.03 / (18 * θ)) (132 * Cr)
    (max mr mc)
  obtain ⟨U₂, hU₂, HQ⟩ := retCharge_small smax hsmax
  have hU0 : 0 < max U₁ U₂ := lt_of_lt_of_le one_pos (hU₁.trans (le_max_left _ _))
  refine ⟨min εr (min 1 (1 / max U₁ U₂)), lt_min hεr (lt_min one_pos (one_div_pos.2 hU0)), ?_⟩
  intro l kt _ _ Ω mp _ μ u h E t e m₀ A Fa R BA ω X Q Z hT hω p d hRS hQ X'
  have hε0 : 0 < min εr (min 1 (1 / max U₁ U₂)) := lt_min hεr (lt_min one_pos (one_div_pos.2 hU0))
  have hε1 : min εr (min 1 (1 / max U₁ U₂)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUu : max U₁ U₂ ≤ u := by
    have h1 := one_div_le_one_div_of_le hε0
      ((min_le_right εr _).trans (min_le_right (1 : ℝ) (1 / max U₁ U₂)))
    rw [one_div_one_div] at h1
    exact h1.trans hRS.scale.large
  have hu1 : 1 ≤ u := hRS.scale.base.size
  have hu0 : 0 < u := by linarith
  obtain ⟨L1, L2, L3, L4⟩ := HL u ((le_max_left _ _).trans hUu)
  have hT0 : 0 ≤ upT u := by
    unfold upT
    positivity
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hu0.le _).trans hRS.time.1
  have htT : t ≤ upT u := hRS.time.2
  obtain ⟨hh, hh1⟩ := hRS.scale.base.mesh
  have hm : d.m = u := hRS.size.1
  have hβ : d.β = h ^ 2 * Real.exp (-t) / u := hRS.size.2
  -- the selected tiles
  have hSX : Q.biUnion id ⊆ X := by
    intro a ha
    obtain ⟨S, hS, haS⟩ := Finset.mem_biUnion.1 ha
    have h1 := (hQ S hS).1.1
    simp only [comps, Finset.mem_image] at h1
    obtain ⟨x, -, hx⟩ := h1
    rw [id_eq, ← hx] at haS
    simp only [compOf, Finset.mem_filter] at haS
    exact haS.1
  have hop : tileOp (R ω) X + tilePt (R ω) (Q.biUnion id) = tileOp (R ω) X' :=
    tileOp_restore (R ω) hSX
  have hΔsym : ∀ S, RealSym (tilePt (R ω) S) := fun S =>
    (tilePt_size hT hu1 (by linarith) ω S).1
  have hHsym : RealSym (tileOp (R ω) X) := by
    have e : tileOp (R ω) X = Anderson2D.hopping l - tilePt (R ω) X := by
      simp only [tileOp, tilePt]
    rw [e]
    refine ⟨(Probe.realSym_hopping (l := l)).1.sub (hΔsym X).1, fun x z => ?_⟩
    rw [Matrix.sub_apply, Complex.sub_im, (Probe.realSym_hopping (l := l)).2, (hΔsym X).2, sub_zero]
  -- a partition
  have hell := nextRecord_ellRange hRS.scale hε1 ht0 htT hm hβ
  have hℓ0 : 0 ≤ ellOf d := zero_le_one.trans hell.1
  obtain ⟨G₀, hG₀, hcy₀⟩ := cyclicGrid_exists l hell.1 hell.2
  -- the hypotheses of the return and the conclusions of the restoration on every partition
  have key : ∀ G : CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) → CyclicGrid G →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ smax ∧ ρ ≤ 66 * u ^ (-(0.1001 : ℝ)) ∧
        (∃ ν' : Site l → ℂ, IsPositiveRoot
          (respHam' (tileOp (R ω) X) Z + tilePt (R ω) (Q.biUnion id)) E d.β ν') ∧
        ∀ ν' : Site l → ℂ, IsPositiveRoot
          (respHam' (tileOp (R ω) X) Z + tilePt (R ω) (Q.biUnion id)) E d.β ν' →
          TransferConcl G d (restored (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id))
              E d ν') k Cr ρ ρ₀ θ t (fun j => Cj j * (1 + C j) ^ (2 * j + 6)) Ak 1 ∧
            LogCapLe (restored (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id))
              E d ν') (18 * θ * t) := by
    intro G hG hcy
    have hsc' : NatScale εr l u h E (upT u) :=
      nextRecord_scale hε0 (min_le_left _ _) hT0 hRS.scale
    obtain ⟨Δc, Sc, κc, hRH, hκ01, hκle⟩ := HT' l kt Ω mp μ u h E t e m₀ A Fa R BA ω X Q Z d G
      hG hcy hT hω { hRS with scale := hsc' } hQ
    have hκ0 : 0 ≤ κc := by
      rcases hκ01 with h1 | h1
      · linarith
      · rw [h1.1]
    have hρle : κc / d.m ≤ retCharge u t / u := by
      rw [hm]
      exact div_le_div_of_nonneg_right hκle hu0.le
    have hρs : κc / d.m ≤ smax := hρle.trans (HQ u t ((le_max_right _ _).trans hUu) ht0 htT).2
    have hlog : Real.log (Real.exp 1 * d.m) = 1 + Real.log u := by
      rw [hm, Real.log_mul (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
    have hl0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hC0 : ∀ c, 0 < c → c ≤ max C₀ C₁ → c * Real.log (Real.exp 1 * d.m) ≤ α * t := by
      intro c hc0 hc
      have h1 : max C₀ C₁ / α * (1 + Real.log u) ≤ t := L1.trans hRS.time.1
      rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
      have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 + Real.log u by linarith)
      rw [hlog]
      linarith
    have hmr : mr ≤ d.m := by
      rw [hm]
      exact (le_max_left _ _).trans L4
    have hmc : mc ≤ d.m := by
      rw [hm]
      exact (le_max_right _ _).trans L4
    have h1 := HR'' (1 / 200) θ α hTE l (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id))
      E d G Δc Sc t (-(2 * Real.log h)) κc hmr
      (hC0 C₀ (by linarith) (le_max_left _ _)) hRH hκ01 (hρs.trans s1)
    have h2 := HC' (1 / 200) θ α hTE l (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id))
      E d G Δc Sc t (-(2 * Real.log h)) κc hmc
      (hC0 C₁ (by linarith) (le_max_right _ _)) hRH hκ01 (hρs.trans s2)
    refine ⟨κc / d.m, div_nonneg hκ0 (hm ▸ hu0.le), hρs,
      hρle.trans (nextRecord_charge hu1 htT), h1.1.exists, fun ν' hν' => ⟨h1.2 ν' hν', h2 ν' hν'⟩⟩
  -- the root and the gap
  obtain ⟨ρ₁, hρ10, hρ1s, -, ⟨ν', hν'⟩, H1⟩ := key G₀ hG₀ hcy₀
  -- the gap after the return
  have hgap : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ smax → ∀ (G : CellGrid l),
      TransferConcl G d (restored (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id))
          E d ν') k Cr ρ ρ₀ θ t (fun j => Cj j * (1 + C j) ^ (2 * j + 6)) Ak 1 →
      OpNormLe (analyticQ (restored (respHam' (tileOp (R ω) X) Z)
          (tilePt (R ω) (Q.biUnion id)) E d ν').G
        (restored (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id)) E d ν').β)
        (q + δ) := by
    intro ρ hρ0 hρs G hTC
    have h1 := nextRecord_opNorm hq.1 (mul_nonneg hCr.le hρ0) hRS.good.gap hTC.2.2.2.1
    have h2 : Cr * ρ ≤ δ := (mul_le_mul_of_nonneg_left hρs hCr.le).trans s3
    intro x
    refine (h1 x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (add_nonneg hq.1 (mul_nonneg hCr.le hρ0)) (by linarith) 2
  have hgr : IsGappedRoot (respHam' (tileOp (R ω) X) Z + tilePt (R ω) (Q.biUnion id)) E d.β
      (q + δ) ν' :=
    ⟨hν', by linarith [hq.1, hq.2.1], hq.2.2, hgap ρ₁ hρ10 hρ1s G₀ (H1 ν' hν').1⟩
  have hγ : (0 : ℝ) < 1 / u := one_div_pos.2 hu0
  have hdsize : d.m = 1 / (1 / u) ∧ d.β = remVar (1 / u) (t - 2 * Real.log h) := by
    have h1 : d.m = 1 / (1 / u) := by
      simp only [d, stateData']
    have h2 : d.β = remVar (1 / u) (t - 2 * Real.log h) := by
      simp only [d, stateData']
    exact ⟨h1, h2⟩
  obtain ⟨hmem, hstate⟩ := state_restored hHsym (hΔsym _) hγ hdsize hgr hq.2.2
  rw [hop] at hmem hstate
  refine ⟨hmem, fun G hG hcy => ?_⟩
  obtain ⟨ρ, hρ0, hρs, hρu, -, H⟩ := key G hG hcy
  obtain ⟨hTC, hcap⟩ := H ν' hν'
  rw [hstate]
  generalize hds : restored (respHam' (tileOp (R ω) X) Z) (tilePt (R ω) (Q.biUnion id)) E d ν'
    = ds at hTC hcap hgap
  have hdsm : ds.m = d.m := by
    rw [← hds]
    simp only [restored]
  have hdsβ : ds.β = d.β := by
    rw [← hds]
    simp only [restored]
  have hdsν : ds.ν = ν' := by
    rw [← hds]
    simp only [restored]
  have hellds : ellOf ds = ellOf d := nextRecord_sameEll hdsm hdsβ
  have hydsn : ∀ x, 0 < ds.y x := fun x => by
    unfold RespData.y
    rw [hdsν]
    exact hν'.2.2 x
  have hh0 : 0 < d.h := by
    rw [RespData.h, hm, hβ]
    positivity
  have hdsh : ds.h = d.h := by
    unfold RespData.h
    rw [hdsm, hdsβ]
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh0 (pow_pos (hRS.root.2.2 a) 2)
  have hcs : ∀ a, 0 < ds.mass a := fun a => by
    unfold RespData.mass
    rw [hdsh]
    exact mul_pos hh0 (pow_pos (hydsn a) 2)
  have hG4 : G.Comparable (1 / 4) 4 (ellOf d) :=
    nextRecord_comparable hG (by norm_num) (by norm_num) hℓ0
  have hcells : ∀ I, O.mlo ≤ G.cellMass d.mass I := fun I => (hRS.good.cells G hG4 I).1
  have hne : ∀ I, (Probe.cellSet G I).Nonempty := fun I => by
    by_contra hcon
    have h1 : G.cellMass d.mass I = 0 := by
      unfold CellGrid.cellMass
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · exact absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ hcon
      · rfl
    linarith [hcells I, hO.cells.1]
  have hgapG := hgap ρ hρ0 hρs G hTC
  obtain ⟨-, -, -, -, hamp, -, hemp, hform, hmom, hweig, -, -⟩ := hTC
  have hlam0 : 0 ≤ Cr * ρ := mul_nonneg hCr.le hρ0
  have hlam : Cr * ρ ≤ min 1 (min (O.bf / 4) (1 / (2 * CJ))) :=
    (mul_le_mul_of_nonneg_left hρs hCr.le).trans s4
  have hlam1 : Cr * ρ ≤ 1 := hlam.trans (min_le_left _ _)
  have hlam2 : Cr * ρ ≤ O.bf / 4 := hlam.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlam3 : CJ * (Cr * ρ) ≤ 1 / 2 := by
    have h1 := hlam.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have h25 : Cr * ρ ≤ u ^ (-(1 / 40) : ℝ) / 2 := by
    have h1 : Cr * ρ ≤ Cr * (66 * u ^ (-(0.1001 : ℝ))) := mul_le_mul_of_nonneg_left hρu hCr.le
    have h2 : u ^ (-(0.1001 : ℝ)) * u ^ (0.0751 : ℝ) = u ^ (-(1 / 40) : ℝ) := by
      rw [← Real.rpow_add hu0]
      congr 1
      norm_num
    have h3 := mul_le_mul_of_nonneg_left L3 (Real.rpow_nonneg hu0.le (-(0.1001 : ℝ)))
    rw [h2] at h3
    linarith
  have hθt : 1.03 ≤ 18 * θ * t := by
    have h1 : 1.03 / (18 * θ) ≤ t := L2.trans hRS.time.1
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  exact
    { gap := hgapG
      cap := nextRecord_cap hcap hθt hydsn
      emp := by
        intro x₀ y₀ Rs hRs
        rw [hellds] at hRs
        have h1 := hRS.good.emp x₀ y₀ Rs hRs
        have h2 := hemp x₀ y₀ Rs hRs
        have h3 := nextRecord_sqrtAdd (sqrW x₀ y₀ Rs) (fun a => ds.ν a - d.ν a)
          (fun a => d.ν a - m₀)
        simp only [sub_add_sub_cancel] at h3
        have h4 := mul_le_mul_of_nonneg_right h25 (Nat.cast_nonneg (α := ℝ) Rs)
        linarith
      part := hellds.symm ▸ hG
      form := nextRecord_formBounds (κm := 1 / 2) (κp := 2) (ℓ := ellOf d) hG hbf (HJ l G (1 / 2) 2
        (ellOf d)) hc hcs hcells (hRS.good.form G hG4) hlam0 hlam1 hlam2 hlam3 hamp hform
      moments := fun j hjm => by
        obtain ⟨i, hi, rfl⟩ := hj j hjm
        have h1 := hmom i (hi.trans hjk)
        have h2 : 2 * i / 2 = i := by omega
        have h3 : c'.K (2 * i) = 4 * (Cj i * (1 + Clow i) ^ (2 * i + 6) + 1) ^ 4 := by
          simp only [c', h2]
        rw [h3, ← hCl i hi]
        exact h1
      high := ⟨(hmom k le_rfl).trans (le_max_right _ _),
        nextRecord_weighted (le_max_left _ _) (fun a => (hcs a).le) hne hweig⟩ }

end AndersonEdge
