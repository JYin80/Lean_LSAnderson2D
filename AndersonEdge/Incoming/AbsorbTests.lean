module

public import AndersonEdge.Common.State
public import AndersonEdge.Incoming.Absorb
public import AndersonEdge.Restart.Transfer
public import AndersonEdge.Restart.TransferForm
public import AndersonEdge.Restart.Root

/-!
# The tests at the absorbing point for one history

§53.2: the change from the equation with real `z` to the regularized equation is
negligible, and the tests of §52.5 hold at `z = −i` when Proposition 22 [pr:common] holds at the
real `z` outside a small set.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native Anderson2D.Probe
open Anderson2D.Spatial
open AndersonEdge.Current

noncomputable section

namespace AndersonEdge.Incoming

/-- The upper tests of (A) [eq:gap] and (B) [eq:regular] at one state, with one bound for each: the
gap, the field and the reciprocal imaginary parts, the empirical errors on the cells about `m₀`, the
fourth moments of the orders `0` and `2o`, and the weighted cells. -/
structure UpperTests {L : ℕ} [NeZero L] (d : RespData L) (q env : ℝ) (m₀ : ℂ) (C₀ Cn : ℝ) (o : ℕ)
    (G : CellGrid L) : Prop where
  /-- The gap. -/
  gap : OpNormLe (analyticQ d.G d.β) q
  /-- The field. -/
  field : ∀ x, ‖d.ν x‖ ≤ env
  /-- The reciprocal imaginary parts. -/
  inv : ∀ x, 1 / d.y x ≤ env
  /-- The empirical errors. -/
  cells : ∀ I, d.h * ∑ a ∈ cellSet G I, ‖d.ν a - m₀‖ ^ 2 ≤ C₀
  /-- The moment of order zero. -/
  low : d.J 0 ≤ Cn
  /-- The moment of order `2o`. -/
  high : d.J (2 * o) ≤ Cn
  /-- The weighted cells. -/
  weighted : CellWeighted d o Cn G

/-! ### The size, the mesh and the pencil of the two states -/

section

variable {L : ℕ} [NeZero L]

/-- `h = ℓ^{−2}` for a state with the size `u` and the variance `e^{−s}/u`. -/
private lemma tests_mesh {d : RespData L} {u s : ℝ} (hu : 0 < u) (hm : d.m = u)
    (hβ : d.β = remVar (1 / u) s) : d.h = (ellAt u s ^ 2)⁻¹ := by
  unfold RespData.h remVar at *
  unfold ellAt
  rw [hm, hβ, mul_pow, ← Real.exp_natCast_mul, Real.exp_neg,
    show ((2 : ℕ) : ℝ) * (s / 2) = s by push_cast; ring]
  field_simp

/-- `ellOf` is `ℓ = u e^{s/2}` for a state with the size `u` and the variance `e^{−s}/u`. -/
private lemma tests_ell {d : RespData L} {u s : ℝ} (hu : 0 < u) (hm : d.m = u)
    (hβ : d.β = remVar (1 / u) s) : ellOf d = ellAt u s := by
  have h0 : 0 < ellAt u s := by unfold ellAt; positivity
  unfold ellOf
  rw [tests_mesh hu hm hβ, Real.sqrt_inv, Real.sqrt_sq h0.le, one_div, inv_inv]

/-- The size of the regularized state is `u`. -/
private lemma tests_reg_m (u E s : ℝ) (V D : Site L → ℝ) (z : ℂ) :
    (absState u E s V D z).m = u := by
  simp only [absState, ctRegState, one_div, inv_inv]

/-- The variance of the regularized state is `e^{−s}/u`. -/
private lemma tests_reg_beta (u E s : ℝ) (V D : Site L → ℝ) (z : ℂ) :
    (absState u E s V D z).β = remVar (1 / u) s := by
  simp only [absState, ctRegState]

/-- The kernel of the regularized state is the inverse pencil at the root. -/
private lemma tests_reg_G (u E s : ℝ) (V D : Site L → ℝ) (z : ℂ) :
    (absState u E s V D z).G = (ctPencil (Sampling.torusHam L V) D E (regEps u) (remVar (1 / u) s) z
      (ctRoot (Sampling.torusHam L V) D E (regEps u) (remVar (1 / u) s) z))⁻¹ := by
  simp only [absState, ctRegState, inv_one, Complex.ofReal_one, one_smul, one_pow, div_one]

/-- The field of the regularized state is the root. -/
private lemma tests_reg_nu (u E s : ℝ) (V D : Site L → ℝ) (z : ℂ) :
    (absState u E s V D z).ν =
      ctRoot (Sampling.torusHam L V) D E (regEps u) (remVar (1 / u) s) z := by
  funext x
  simp only [absState, ctRegState, inv_one, Complex.ofReal_one, one_mul, one_pow, div_one]

/-- The size of the state at `ε = 0` is `u`. -/
private lemma tests_state_m (H : Matrix (Site L) (Site L) ℂ) (E u : ℝ) (p : (Site L → ℝ) × ℝ) :
    (stateData' H E (1 / u) p).m = u := by
  simp only [stateData', one_div, inv_inv]

/-- The regularized pencil at a real `z` is the pencil at `ε = 0` with the diagonal `−iε`. -/
private lemma tests_pencil (E δ β z : ℝ) (Z Δ D : Site L → ℝ) (ν : Site L → ℂ) :
    ctPencil (Sampling.torusHam L (Z + Δ)) D E δ β z ν =
      fieldPencil (respHam' (Anderson2D.hopping L +
        diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) Z +
          diagonal fun _ => -(Complex.I * δ)) E β ν := by
  ext i j
  have hr : (((Anderson2D.hopping L i j).re : ℝ) : ℂ) = Anderson2D.hopping L i j :=
    Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans ((realSym_hopping (l := L)).2 i j).symm)
  by_cases h : i = j
  · subst h
    simp only [ctPencil, fieldPencil, respHam', Sampling.torusHam, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, diagonal_apply_eq, one_apply_eq,
      Pi.add_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, hr]
    ring
  · simp only [ctPencil, fieldPencil, respHam', Sampling.torusHam, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, diagonal_apply_ne _ h,
      one_apply_ne h, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_zero, hr]
    ring

omit [NeZero L] in
/-- A real symmetric matrix shifted by a real diagonal is real symmetric. -/
private lemma tests_realSym {H : Matrix (Site L) (Site L) ℂ} (hH : RealSym H)
    (U : Site L → ℝ) : RealSym (H + diagonal fun x => (U x : ℂ)) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (U x))), fun x z => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ h, Complex.zero_im]

/-- The torus distance is at most the side. -/
private lemma tests_dist (a b : Site L) : (torusDist a b : ℝ) ≤ L := by
  have h1 : cyclicDist a.1 b.1 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  have h2 : cyclicDist a.2 b.2 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  exact_mod_cast max_le h1 h2

omit [NeZero L] in
/-- The diagonal `−iε` has mass at most `e^{−(u² − 20u)}` on the scaled unit squares. -/
private lemma tests_mass {u s : ℝ} (hs : s ≤ 20 * u) :
    UnitMass (Real.exp (-(s / 2))) (fun _ : Site L => -(Complex.I * (regEps u : ℂ)))
      (Real.exp (-(u ^ 2 - 20 * u))) := by
  intro x m _ _ hm
  have hδ : 0 < regEps u := Real.exp_pos _
  have e1 : ‖-(Complex.I * (regEps u : ℂ))‖ = regEps u := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h1 : (m : ℝ) ≤ Real.exp (s / 2) := by
    have h2 : (m : ℝ) = Real.exp (s / 2) * (Real.exp (-(s / 2)) * m) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h2]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hm
  have h3 : ((Packet.latBox x m m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h4 : (Packet.latBox x m m).card ≤ m * m := by
      unfold Packet.latBox
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
    rw [sq]
    exact_mod_cast h4
  rw [Finset.sum_const, nsmul_eq_mul, e1]
  calc ((Packet.latBox x m m).card : ℝ) * regEps u ≤ Real.exp (s / 2) ^ 2 * regEps u := by
        gcongr
        exact h3.trans (by gcongr)
    _ = Real.exp (s + -u ^ 2) := by
        rw [Real.exp_add, regEps, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end

/-! ### The two states are close -/

/-- §53.2, the Newton step at a real `z`: the state at `ε = 0` and the regularized state are a pair
of close states, with the loss `e^{−u² + O(u)}`; the root is the one of `ctRoot_exists_unique`. -/
private lemma tests_pair : ∃ c : ℝ, 2 ≤ c ∧ ∀ (L : ℕ) [NeZero L] (u E s z : ℝ)
    (Z Δ D : Site L → ℝ) (B : Set ℝ) (d : RespData L), AbsorbSet L u E s (Z + Δ) D B →
    40 * c + 20 ≤ u → ellAt u s ≤ L →
    (Z, s) ∈ rootDomain' (Anderson2D.hopping L +
      diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) →
    d = stateData' (Anderson2D.hopping L +
      diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) (Z, s) →
    OpNormLe (analyticQ d.G d.β) (13 / 16) →
    (∀ x w, Real.log (2 + (‖d.G x w‖ + 1 / d.y x)) ≤ 32 * u) →
      MarkedPair (Real.exp (-(s / 2))) (c * (40 * u))
        (Real.exp (-(u ^ 2 - 20 * u) + c * (40 * u))) d (absState u E s (Z + Δ) D z) ∧
      (∀ x, (absState u E s (Z + Δ) D z).ν x = (absState u E s (Z + Δ) D z).G x x) ∧
      ∀ x, 0 < (absState u E s (Z + Δ) D z).y x := by
  obtain ⟨Cr, hCr, HR⟩ := restart_markedRoot
  obtain ⟨c, hc⟩ : ∃ c, c = max Cr 2 := ⟨_, rfl⟩
  have hcr : Cr ≤ c := hc ▸ le_max_left _ _
  have hc2 : 2 ≤ c := hc ▸ le_max_right _ _
  refine ⟨c, hc2, ?_⟩
  intro L _ u E s z Z Δ D B d hA hu hell hdom hd hgap hcap
  have hu100 : 100 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = Anderson2D.hopping L +
    diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsym0 : RealSym H0 := hH0 ▸ tests_realSym realSym_hopping _
  rw [← hH0] at hdom hd
  -- the state at `ε = 0`
  obtain ⟨β, hβd⟩ : ∃ β, β = remVar (1 / u) s := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; exact mul_pos hγ (Real.exp_pos _)
  obtain ⟨ν, q₀, hν⟩ := hdom
  have hfield := (rootField_eq' hsym0 hν hγ).2
  obtain ⟨H, hH⟩ : ∃ H, H = respHam' H0 Z := ⟨_, rfl⟩
  have hsym : RealSym H := by rw [hH]; exact tests_realSym hsym0 Z
  have dm : d.m = u := by rw [hd]; exact tests_state_m H0 E u (Z, s)
  have dβ : d.β = β := by rw [hd, hβd]; simp only [stateData']
  have dν : d.ν = ν := by rw [hd, ← hfield]; simp only [stateData']
  have dG : d.G = (fieldPencil H E β ν)⁻¹ := by
    rw [hd, hH, hβd, ← hfield]
    simp only [stateData', stateG']
  have hpos : IsPositiveRoot H E β ν := by rw [hH, hβd]; exact hν.1
  -- the numbers
  obtain ⟨h, hh⟩ : ∃ h, h = Real.exp (-(s / 2)) := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  have hh1 : h ≤ 1 := hh ▸ Real.exp_le_one_iff.2 (by linarith [hA.time.1])
  have hh2 : h ^ 2 = Real.exp (-s) := by
    rw [hh, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hhe : h * ellAt u s = u := by
    unfold ellAt
    rw [hh, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hhL : u ≤ h * L := by
    rw [← hhe]; exact mul_le_mul_of_nonneg_left hell hh0.le
  have hmβ : u * β = h ^ 2 := by rw [hβd, hh2, remVar]; field_simp
  have hββ : β ≤ h ^ 2 := by
    rw [← hmβ]; exact le_mul_of_one_le_left hβ.le (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = 40 * u := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hLe : (L : ℝ) ≤ Real.exp (20 * u) := by
    rw [← Real.exp_log hL0]; exact Real.exp_le_exp.2 hA.side
  -- the entries and the imaginary parts
  have hent : ∀ x w, 2 + (‖d.G x w‖ + 1 / d.y x) ≤ Real.exp (32 * u) := fun x w => by
    have hy : 0 < d.y x := by unfold RespData.y; rw [dν]; exact hpos.2.2 x
    have h1 : 0 < 2 + (‖d.G x w‖ + 1 / d.y x) := by positivity
    rw [← Real.exp_log h1]
    exact Real.exp_le_exp.2 (hcap x w)
  have hy0 : ∀ x, 0 < d.y x := fun x => by unfold RespData.y; rw [dν]; exact hpos.2.2 x
  have hlow : ∀ x, Real.exp (-b) ≤ d.y x := fun x => by
    have h1 : 1 / d.y x ≤ Real.exp b := by
      have h2 := hent x x
      have h3 : Real.exp (32 * u) ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
      linarith [norm_nonneg (d.G x x)]
    rw [one_div] at h1
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (hy0 x) h1
  have hdec : ExpKernel h b d.G := fun x w => by
    have h1 : ‖d.G x w‖ ≤ Real.exp (32 * u) := by
      have h2 := hent x w
      have h3 : 0 < 1 / d.y x := one_div_pos.2 (hy0 x)
      linarith
    have h4 : Real.exp (-b) * (h * torusDist x w) ≤ 1 := by
      calc Real.exp (-b) * (h * torusDist x w) ≤ Real.exp (-b) * (1 * Real.exp (20 * u)) := by
            gcongr
            exact (tests_dist x w).trans hLe
        _ = Real.exp (-b + 20 * u) := by rw [one_mul, ← Real.exp_add]
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [← Real.exp_add]
    exact h1.trans (Real.exp_le_exp.2 (by linarith))
  -- the root of the regularized equation
  obtain ⟨m, hm⟩ : ∃ m, m = u ^ 2 - 20 * u := ⟨_, rfl⟩
  have hcm : c * b ≤ m := by rw [hm, hb]; nlinarith
  have hU : UnitMass h (fun _ : Site L => -(Complex.I * (regEps u : ℂ))) (Real.exp (-m)) := by
    rw [hh, hm]; exact tests_mass hA.time.2
  have hlogL : Real.log L ≤ Real.exp b := by
    linarith [hA.side, Real.add_one_le_exp b]
  have hexpb : Real.exp (-b) ≤ 1 - 13 / 16 := by
    have h1 : Real.exp (-b) ≤ b⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hb0 (by linarith [Real.add_one_le_exp b])
    have h2 : b⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    norm_num at h2 ⊢
    linarith
  rw [dG, dβ] at hgap
  obtain ⟨ν', hroot, hf, hk, -⟩ := HR L h E β b m (13 / 16) H ν
    (fun _ => -(Complex.I * (regEps u : ℂ))) hh0 hh1 (by linarith) hβ hββ hb1 hlogL hsym
    ⟨hpos, by norm_num, by norm_num, hgap⟩ hexpb
    (fun x => by have h1 := hlow x; unfold RespData.y at h1; rwa [dν] at h1) (dG ▸ hdec) hU
    ((mul_le_mul_of_nonneg_right hcr hb0.le).trans hcm)
  have hpen : ∀ w, ctPencil (Sampling.torusHam L (Z + Δ)) D E (regEps u) β z w =
      fieldPencil (H + diagonal fun _ => -(Complex.I * (regEps u : ℂ))) E β w := fun w => by
    rw [hH, hH0]; exact tests_pencil E (regEps u) β z Z Δ D w
  have hδ : 0 < regEps u := Real.exp_pos _
  have hz : (z : ℂ).im ≤ 0 := (Complex.ofReal_im z).le
  have hsymT : (Sampling.torusHam L (Z + Δ)).IsSymm := combesThomas_torusHam_symm (Z + Δ)
  have hct : ctRoot (Sampling.torusHam L (Z + Δ)) D E (regEps u) β z = ν' := by
    refine (ctRoot_exists_unique _ hsymT D (fun x => (hA.str x).1) E _ β hδ hβ.le z hz).unique
      (rootAnalytic_isCtRoot _ hsymT D (fun x => (hA.str x).1) E _ β hδ hβ.le z hz) ?_
    refine ⟨?_, fun x => (hroot.2.2 x).le, fun x => ?_⟩
    · rw [hpen]; exact hroot.1
    · rw [hpen]; exact hroot.2.1 x
  obtain ⟨d', hd'⟩ : ∃ d', d' = absState u E s (Z + Δ) D z := ⟨_, rfl⟩
  have dm' : d'.m = u := hd' ▸ tests_reg_m u E s (Z + Δ) D z
  have dβ' : d'.β = β := by rw [hd', hβd]; exact tests_reg_beta u E s (Z + Δ) D z
  have dν' : d'.ν = ν' := by rw [hd', tests_reg_nu, ← hβd, hct]
  have dG' : d'.G =
      (fieldPencil (H + diagonal fun _ => -(Complex.I * (regEps u : ℂ))) E β ν')⁻¹ := by
    rw [hd', tests_reg_G, ← hβd, hct, hpen]
  rw [← hd', ← hh, ← hb, ← hm]
  have hba : b ≤ c * b := le_mul_of_one_le_left hb0.le (by linarith)
  have hee : Real.exp (-m + Cr * b) ≤ Real.exp (-m + c * b) := Real.exp_le_exp.2 (by
    linarith [mul_le_mul_of_nonneg_right hcr hb0.le])
  have h2a : Real.exp (-(c * b)) ≤ Real.exp (-(2 * b)) := Real.exp_le_exp.2 (by
    linarith [mul_le_mul_of_nonneg_right hc2 hb0.le])
  refine ⟨?_, fun x => by rw [dν', dG']; exact hroot.2.1 x,
    fun x => by unfold RespData.y; rw [dν']; exact hroot.2.2 x⟩
  exact
    { size_eq := dm'.trans dm.symm
      var_eq := dβ'.trans dβ.symm
      mesh := ⟨hh0, hh1, by linarith⟩
      range := ⟨hb0.le.trans hba, (Real.exp_pos _).le⟩
      one_le := by rw [dm]; linarith
      var := by
        rw [dm, dβ, hmβ]
        exact ⟨hβ, hββ, by linarith [sq_nonneg h]⟩
      length := by
        rw [tests_ell hu0 dm (dβ.trans hβd), hhe]
        linarith [Real.add_one_le_exp (c * b)]
      low := fun x => (Real.exp_le_exp.2 (neg_le_neg hba)).trans (hlow x)
      field := fun x => by
        have h1 : d.ν x = d.G x x := by rw [dν, dG]; exact hpos.2.1 x
        have h2 : 0 < 1 / d.y x := one_div_pos.2 (hy0 x)
        have h3 : Real.exp (32 * u) ≤ Real.exp (c * b) := Real.exp_le_exp.2 (by linarith)
        rw [h1]
        linarith [hent x x]
      decay := hdec.mono hh0.le hba
      field_near := fun x => by rw [dν', dν]; exact (hf x).trans hee
      kernel_near := fun x y => by
        rw [dG', dG]
        refine (hk x y).trans (mul_le_mul hee (Real.exp_le_exp.2 (neg_le_neg ?_))
          (Real.exp_pos _).le (Real.exp_pos _).le)
        gcongr }

/-- The losses of the transfers are small: `C ε' e^{Ccb} ≤ δ` for `ε' = e^{−(u² − 20u) + cb}` and
`b = 40u`, above a threshold in `u`. -/
private lemma tests_loss (C c δ : ℝ) (hC : 1 ≤ C) (hδ : 0 < δ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    C * Real.exp (-(u ^ 2 - 20 * u) + c * (40 * u)) * Real.exp (C * (c * (40 * u))) ≤ δ := by
  refine ⟨max (max 1 (C / δ)) (20 + 40 * c + 40 * (C * c) + 1), fun u hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  have hu0 : 0 < u := by linarith
  have h4 : Real.exp (-(u ^ 2 - 20 * u) + c * (40 * u)) * Real.exp (C * (c * (40 * u))) ≤
      Real.exp (-u) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right h3 hu0.le])
  have h5 : Real.exp (-u) ≤ 1 / u := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hu0 (by linarith [Real.add_one_le_exp u])
  rw [div_le_iff₀ hδ] at h2
  calc _ = C * (Real.exp (-(u ^ 2 - 20 * u) + c * (40 * u)) *
        Real.exp (C * (c * (40 * u)))) := mul_assoc _ _ _
    _ ≤ C * (1 / u) := by gcongr; exact h4.trans h5
    _ ≤ δ := by rw [mul_one_div, div_le_iff₀ hu0]; linarith

/-! ### The single tests -/

section

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Arcs with sides in `[ℓ/2, 2ℓ]` have sides in `[ℓ/4, 4ℓ]`. -/
private lemma tests_arc {k : ℕ} {cz : ZMod L → Fin k} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (H : ArcComparable cz (1 / 2) 2 ℓ) : ArcComparable cz (1 / 4) 4 ℓ := fun i => by
  obtain ⟨a, n, h1, h2, h3, h4, h5⟩ := H i
  exact ⟨a, n, h1, h2, h3, h4.imp_left fun h => by linarith, by linarith⟩

/-- `J_{2o} ≤ J₀ + J_{2k}` for `o ≤ k`. -/
private lemma tests_J {d : RespData L} (hh : 0 ≤ d.h) {o k : ℕ} (ho : o ≤ k) :
    d.J (2 * o) ≤ d.J 0 + d.J (2 * k) := by
  have hm : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh (sq_nonneg _)
  unfold RespData.J
  refine ciSup_le fun a => ?_
  have h1 := le_ciSup (Set.finite_range fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) *
    d.D a b ^ 2).bddAbove a
  have h2 := le_ciSup (Set.finite_range fun a => ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) *
    d.D a b ^ 2).bddAbove a
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hr : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have h3 : d.rho a b ^ (2 * (2 * o)) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * (2 * k)) := by
    rw [mul_zero, pow_zero]
    rcases le_total (d.rho a b) 1 with h | h
    · linarith [pow_le_one₀ (n := 2 * (2 * o)) hr h, pow_nonneg hr (2 * (2 * k))]
    · linarith [pow_le_pow_right₀ h (show 2 * (2 * o) ≤ 2 * (2 * k) by omega)]
  calc d.mass b * d.rho a b ^ (2 * (2 * o)) * d.D a b ^ 2
      ≤ d.mass b * (d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * (2 * k))) * d.D a b ^ 2 := by
        have := hm b
        gcongr
    _ = _ := by ring

/-- The weighted cell bounds of the order `k` give those of the orders `o ≤ k`, with a larger
constant. -/
private lemma tests_weighted {d : RespData L} {k o : ℕ} {C C' : ℝ} {G : CellGrid L}
    (H : CellWeighted d k C G) (hm : ∀ a, 0 ≤ d.mass a) (ho : o ≤ k) (h : C ≤ C') :
    CellWeighted d o C' G := by
  intro S hS I x
  have hw : 0 ≤ wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hm a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  refine le_trans ?_ ((H S hS I x).trans (mul_le_mul_of_nonneg_right h hw))
  have hρ : ∀ y, 0 ≤ rhoSet d (cellSet G I) y := fun y => by
    unfold rhoSet
    split_ifs with hB
    · exact Finset.le_inf' _ _ fun b _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    · exact le_rfl
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hm a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
    (Real.rpow_nonneg (hm a) _)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : (1 + rhoSet d (cellSet G I) a) ^ o ≤ (1 + rhoSet d (cellSet G I) a) ^ k :=
    pow_le_pow_right₀ (by linarith [hρ a]) ho
  have h0 : 0 ≤ (1 + rhoSet d (cellSet G I) a) ^ o := by have := hρ a; positivity
  rw [Complex.norm_of_nonneg h0, Complex.norm_of_nonneg (h0.trans h1)]
  exact h1

/-- The empirical bound on the squares gives the one on the cells: a cell lies in a square of side
`⌈ρℓ⌉`, `ρ ≥ 2`. -/
private lemma tests_cells {d : RespData L} {ℓ ρ e : ℝ} {m₀ : ℂ} {G : CellGrid L} (hℓ1 : 1 ≤ ℓ)
    (hh : d.h = (ℓ ^ 2)⁻¹) (hell : ellOf d = ℓ) (hρ : 2 ≤ ρ) (he : 0 ≤ e)
    (H : EmpErr d m₀ ρ e) (hG : G.Comparable (1 / 2) 2 ℓ) (I : Fin G.k₁ × Fin G.k₂) :
    d.h * ∑ a ∈ cellSet G I, ‖d.ν a - m₀‖ ^ 2 ≤ e ^ 2 * (ρ + 1) ^ 2 := by
  obtain ⟨a₁, n₁, -, -, h₁, -, hu₁⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, -, -, h₂, -, hu₂⟩ := hG.2 I.2
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = ⌈ρ * ℓ⌉₊ := ⟨_, rfl⟩
  have hR1 : ρ * ℓ ≤ R := hR ▸ Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ (ρ + 1) * ℓ := by
    have h3 : (R : ℝ) < ρ * ℓ + 1 := hR ▸ Nat.ceil_lt_add_one (by positivity)
    linarith
  have h2R : 2 * ℓ ≤ R := (mul_le_mul_of_nonneg_right hρ hℓ0.le).trans hR1
  have hn₁ : n₁ ≤ R := by exact_mod_cast hu₁.trans h2R
  have hn₂ : n₂ ≤ R := by exact_mod_cast hu₂.trans h2R
  have hsub : cellSet G I ⊆ sqrW a₁ a₂ R := fun a ha => by
    have h3 := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact ((h₁ a.1).1 (congrArg Prod.fst h3)).trans_le hn₁
    · exact ((h₂ a.2).1 (congrArg Prod.snd h3)).trans_le hn₂
  have h4 := (Real.sqrt_le_left (by positivity)).1 (H a₁ a₂ R (by rw [hell]; exact hR1))
  rw [hh, inv_mul_le_iff₀ (by positivity)]
  calc ∑ a ∈ cellSet G I, ‖d.ν a - m₀‖ ^ 2 ≤ ∑ a ∈ sqrW a₁ a₂ R, ‖d.ν a - m₀‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ (e * R) ^ 2 := h4
    _ ≤ (e * ((ρ + 1) * ℓ)) ^ 2 := by gcongr
    _ = _ := by ring

end

/-! ### The tests at a real parameter -/

/-- §53.2, "at successful real `z` the changes from `ε` are negligible": the
tests of the positive root at a real `z` give the upper tests of the regularized state there, the
gap `13/16` becoming `27/32`. The constants do not depend on `ε₀`, on the marks or on the size. -/
theorem reg_tests (p : GoodPar) (hO : p.O.Holds) (h0 : 0 ∈ p.low) (hq : p.q = 13 / 16)
    (o : ℕ) (ho : o ≤ p.k) : ∃ C₀ Cn : ℝ, 0 < C₀ ∧ 0 < Cn ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ u₀ : ℝ,
    ∀ (L : ℕ) [NeZero L] (u E s z : ℝ) (Z Δ D : Site L → ℝ) (B : Set ℝ) (m₀ : ℂ) (G : CellGrid L),
      u₀ ≤ u → AbsorbSet L u E s (Z + Δ) D B → |z| ≤ Real.exp (upT u / 32 / 8) →
      (1 / 16 ≤ m₀.im ∧ m₀.im ≤ 1) → G.Comparable (1 / 2) 2 (ellAt u s) → ellAt u s ≤ L →
      (Z, s) ∈ rootDomain' (Anderson2D.hopping L +
        diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) →
      StateGood p m₀ ε₀ (ε₀ * upT u) (stateData' (Anderson2D.hopping L +
        diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) (Z, s)) →
        UpperTests (absState u E s (Z + Δ) D z) (27 / 32) (Real.exp (3 / 2 * (ε₀ * upT u))) m₀ C₀
          Cn o G := by
  obtain ⟨c, hc2, HP⟩ := tests_pair
  obtain ⟨Cg, hCg, HG⟩ := marked_gap
  obtain ⟨Cc, hCc, HC⟩ := marked_cap
  obtain ⟨Ce, hCe, HE⟩ := marked_emp
  obtain ⟨Cj, hCj, HJ⟩ := marked_moment 0
  obtain ⟨Ch, hCh, HH⟩ := marked_high p.k (1 / 2) 2 (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max p.ρ₀ 2 := ⟨_, rfl⟩
  have hρ0 : p.ρ₀ ≤ ρ := hρ ▸ le_max_left _ _
  have hρ2 : 2 ≤ ρ := hρ ▸ le_max_right _ _
  refine ⟨4 * (ρ + 1) ^ 2, |p.O.K 0| + |p.Ch| + 2, by positivity, by positivity,
    fun ε₀ hε₀ hε₀1 => ?_⟩
  obtain ⟨u₁, h1⟩ := tests_loss Cg c (1 / 32) hCg (by norm_num)
  obtain ⟨u₂, h2⟩ := tests_loss Cc c 1 hCc one_pos
  obtain ⟨u₃, h3⟩ := tests_loss Ce c 1 hCe one_pos
  obtain ⟨u₄, h4⟩ := tests_loss Cj c 1 hCj one_pos
  obtain ⟨u₅, h5⟩ := tests_loss Ch c 1 hCh one_pos
  obtain ⟨u₆, -, h6⟩ := clock_rows (2 / ε₀)
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max (40 * c + 20) |p.Ch|)), ?_⟩
  intro L _ u E s z Z Δ D B m₀ G hu hA _ _ hG hell hdom hgood
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := hu
  have h1 := h1 u a1
  have h2 := h2 u a2
  have h3 := h3 u a3
  have h4 := h4 u a4
  have h5 := h5 u a5
  have hT := (h6 u a6).1
  have hu1 : 1 ≤ u := hA.size
  have hu0 : 0 < u := by linarith
  have hTu : upT u ≤ 32 * u := by
    unfold upT
    have h7 : u ^ (0.9 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_one] at h7
    linarith
  have hεT : 2 ≤ ε₀ * upT u := by
    calc (2 : ℝ) = ε₀ * (2 / ε₀) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hε₀.le
  have hεu : ε₀ * upT u ≤ 32 * u := by
    have hT0 : 0 ≤ upT u := (by positivity : (0 : ℝ) ≤ 2 / ε₀).trans hT
    exact (mul_le_of_le_one_left hT0 hε₀1).trans hTu
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' (Anderson2D.hopping L +
    diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) (Z, s) := ⟨_, rfl⟩
  rw [← hd] at hgood
  have hgap := hgood.gap
  rw [hq] at hgap
  obtain ⟨hp, hdiag, hy⟩ := HP L u E s z Z Δ D B d hA a7 hell hdom hd hgap
    fun x w => (hgood.cap x w).trans hεu
  obtain ⟨d', hd'⟩ : ∃ d', d' = absState u E s (Z + Δ) D z := ⟨_, rfl⟩
  have dm' : d'.m = u := hd' ▸ tests_reg_m u E s (Z + Δ) D z
  have dβ' : d'.β = remVar (1 / u) s := hd' ▸ tests_reg_beta u E s (Z + Δ) D z
  rw [← hd'] at hp hdiag hy ⊢
  have dm : d.m = u := hp.size_eq.symm.trans dm'
  have dβ : d.β = remVar (1 / u) s := hp.var_eq.symm.trans dβ'
  obtain ⟨b, hb⟩ : ∃ b, b = c * (40 * u) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = Real.exp (-(u ^ 2 - 20 * u) + c * (40 * u)) := ⟨_, rfl⟩
  rw [← hε', ← hb] at hp h1 h2 h3 h4 h5
  have hub : u ≤ b := by rw [hb]; nlinarith
  have hε0 : 0 ≤ ε' := hp.range.2
  have hCε : ∀ C : ℝ, 1 ≤ C → C * ε' ≤ C * ε' * Real.exp (C * b) := fun C hC =>
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by
      have := hp.range.1
      positivity))
  have hε1 : ε' ≤ 1 := (le_mul_of_one_le_left hε0 hCe).trans ((hCε Ce hCe).trans h3)
  -- the scale
  have hℓ := tests_ell hu0 dm dβ
  have hℓ' := tests_ell hu0 dm' dβ'
  have hh' := tests_mesh hu0 dm' dβ'
  have hℓ1 : 1 ≤ ellAt u s := by
    unfold ellAt
    have h7 := Real.one_le_exp (show 0 ≤ s / 2 by linarith [hA.time.1])
    nlinarith
  have hh0 : 0 ≤ d'.h := by rw [hh']; positivity
  have hmass : ∀ a, 0 ≤ d'.mass a := fun a => mul_nonneg hh0 (sq_nonneg _)
  -- the caps
  have hcap := HC L _ _ _ _ d d' hp h2 hgood.cap
  have hent : ∀ x, ‖d'.G x x‖ + 1 / d'.y x ≤ Real.exp (3 / 2 * (ε₀ * upT u)) := fun x => by
    have h7 : 0 < 1 / d'.y x := one_div_pos.2 (hy x)
    have h8 : 0 < 2 + (‖d'.G x x‖ + 1 / d'.y x) := by positivity
    have h9 : 2 + (‖d'.G x x‖ + 1 / d'.y x) ≤ Real.exp (3 / 2 * (ε₀ * upT u)) := by
      rw [← Real.exp_log h8]
      exact Real.exp_le_exp.2 (by linarith [hcap x x])
    linarith
  -- the high data
  have hG4 : G.Comparable (1 / 4) 4 (ellOf d) := by
    rw [hℓ]
    exact ⟨tests_arc (by linarith) hG.1, tests_arc (by linarith) hG.2⟩
  have hhigh := hgood.high G hG4
  have hCh0 : 0 ≤ p.Ch := by
    refine le_trans ?_ hhigh.1
    refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun x _ => ?_
    have h7 : 0 ≤ d.h := by rw [tests_mesh hu0 dm dβ]; positivity
    have h8 : 0 ≤ d.mass x := mul_nonneg h7 (sq_nonneg _)
    have h9 : 0 ≤ d.rho a x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    positivity
  have hhigh' := HH L _ _ _ p.Ch d d' G hp h5 (by rw [hℓ]; exact hell) (by rw [hℓ]; exact hG) hCh0
    (by linarith [le_abs_self p.Ch, Real.add_one_le_exp b]) hhigh
  have hJ0 : d'.J 0 ≤ p.O.K 0 + 1 := (HJ L _ _ _ d d' hp h4).trans
    (add_le_add (hgood.moments 0 h0) h4)
  have hK := le_abs_self (p.O.K 0)
  have hChle := le_abs_self p.Ch
  have hK0 := abs_nonneg (p.O.K 0)
  have hCha := abs_nonneg p.Ch
  -- the empirical error
  have hemp : EmpErr d m₀ ρ ε₀ := fun x₀ y₀ R hR => hgood.emp x₀ y₀ R (by
    refine le_trans (mul_le_mul_of_nonneg_right hρ0 ?_) hR
    rw [hℓ]; linarith)
  have hemp' := HE L _ _ _ ρ ε₀ m₀ d d' hp (by linarith) hemp
  exact
    { gap := by
        have h7 := HG L _ _ _ (13 / 16) d d' hp hε1 (by norm_num) hgap
        intro x
        refine (h7 x).trans (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      field := fun x => by
        have h7 : 0 < 1 / d'.y x := one_div_pos.2 (hy x)
        rw [hdiag x]
        linarith [hent x]
      inv := fun x => by linarith [hent x, norm_nonneg (d'.G x x)]
      cells := fun I => by
        have h7 : 0 ≤ Ce * ε' := by positivity
        have h8 : ε₀ + Ce * ε' ≤ 2 := by linarith [(hCε Ce hCe).trans h3]
        refine (tests_cells hℓ1 hh' hℓ' hρ2 (by linarith) hemp' hG I).trans ?_
        have h9 : (ε₀ + Ce * ε') ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) h8 2
        exact mul_le_mul_of_nonneg_right (h9.trans (by norm_num)) (sq_nonneg _)
      low := by linarith
      high := (tests_J hh0 ho).trans (by linarith [hhigh'.1])
      weighted := tests_weighted hhigh'.2 hmass ho (by linarith) }

/-! ### The absorbing point -/

/-- `h = ℓ^{−2}` for the regularized state. -/
private lemma tests_absState_h {L : ℕ} [NeZero L] {u E s : ℝ} (hu : 0 < u)
    (V D : Site L → ℝ) (z : ℂ) :
    (absState u E s V D z).h = (ellAt u s ^ 2)⁻¹ :=
  tests_mesh hu (tests_reg_m u E s V D z) (tests_reg_beta u E s V D z)

/-- A cell has at most `(κ₊ℓ)²` sites. -/
private lemma tests_cell_card_le {l : ℕ} [NeZero l] {G : CellGrid l} {κm κp ℓ : ℝ}
    (hG : G.Comparable κm κp ℓ) (hκ : 0 ≤ κp * ℓ) (I : Fin G.k₁ × Fin G.k₂) :
    ((cellSet G I).card : ℝ) ≤ (κp * ℓ) ^ 2 := by
  obtain ⟨a₁, n₁, -, hn₁, h₁, -, hu₁⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, -, hn₂, h₂, -, hu₂⟩ := hG.2 I.2
  have e : cellSet G I =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < n₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < n₂) := by
    ext a
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      CellGrid.cell, Prod.ext_iff, h₁, h₂]
  rw [e, Finset.card_product, compact_card_arc a₁ hn₁, compact_card_arc a₂ hn₂, sq]
  push_cast
  exact mul_le_mul hu₁ hu₂ (Nat.cast_nonneg _) hκ

/-- The centre `m₀` of the empirical errors is at most `e^u`. -/
private lemma tests_centre_le {L : ℕ} [NeZero L] {u E s q env C₀ Cn : ℝ} {V D : Site L → ℝ}
    {z : ℂ} {m₀ : ℂ} {o : ℕ} {G : CellGrid L} (hu0 : 0 < u)
    (hU : UpperTests (absState u E s V D z) q env m₀ C₀ Cn o G)
    (hC₀ : 0 ≤ C₀) (hG : G.Comparable (1 / 2) 2 (ellAt u s)) (hell : ellAt u s ≤ L)
    (hell1 : 1 ≤ ellAt u s) (henv : env ≤ Real.exp (u / 2)) (a12 : 8 * C₀ + 8 ≤ u) :
    ‖m₀‖ ≤ Real.exp u := by
  set ℓ := ellAt u s with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  set I : Fin G.k₁ × Fin G.k₂ := G.cell 0
  have d1 := hU.cells I
  rw [tests_absState_h hu0, ← hℓ] at d1
  have d2 := compact_cell_card G hG (by norm_num) (by norm_num) hℓ0.le hell I
  have d3 : ∃ a, ‖(absState u E s V D z).ν a - m₀‖ ^ 2 ≤ 4 * C₀ := by
    by_contra hc
    push Not at hc
    have d4 : ((cellSet G I).card : ℝ) * (4 * C₀) <
        ∑ a ∈ cellSet G I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2 := by
      have hne : (cellSet G I).Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      have h := Finset.sum_lt_sum_of_nonempty (f := fun _ => 4 * C₀) hne fun a _ => hc a
      rwa [Finset.sum_const, nsmul_eq_mul] at h
    rw [inv_mul_le_iff₀ (by positivity)] at d1
    have d5 : (1 / 2 * ℓ) ^ 2 * (4 * C₀) ≤ ((cellSet G I).card : ℝ) * (4 * C₀) :=
      mul_le_mul_of_nonneg_right d2 (by positivity)
    nlinarith
  obtain ⟨a, ha⟩ := d3
  have d6 := hU.field a
  have d7 : ‖(absState u E s V D z).ν a - m₀‖ ≤ 4 * C₀ + 1 := by
    nlinarith [norm_nonneg ((absState u E s V D z).ν a - m₀)]
  have d8 : ‖m₀‖ ≤ ‖(absState u E s V D z).ν a‖ + ‖(absState u E s V D z).ν a - m₀‖ := by
    have := norm_sub_le ((absState u E s V D z).ν a) ((absState u E s V D z).ν a - m₀)
    rwa [sub_sub_cancel] at this
  have d10 := Real.add_one_le_exp (u / 2)
  have d11 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith

/-- §53.2 at one time of one history: if the tests of (25.1) [eq:G95] hold at
all real `z` outside a set of small harmonic measure, the tests of §52.5 hold at `z = −i` with the
gap `7/8` and the envelope `e^{2ε₀T}`. -/
theorem absorbing_tests (p : GoodPar) (hO : p.O.Holds) (h0 : 0 ∈ p.low) (hq : p.q = 13 / 16)
    (o : ℕ) (ho : o ≤ p.k) : ∃ C₀ Cn : ℝ, 0 < C₀ ∧ 0 < Cn ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ u₀ : ℝ,
    ∀ (L : ℕ) [NeZero L] (u E s : ℝ) (Z Δ D : Site L → ℝ) (B : Set ℝ) (m₀ : ℂ) (G : CellGrid L),
      u₀ ≤ u → AbsorbSet L u E s (Z + Δ) D B → {z | Real.exp (upT u / 32 / 8) < |z|} ⊆ B →
      (1 / 16 ≤ m₀.im ∧ m₀.im ≤ 1) →
      G.Comparable (1 / 2) 2 (ellAt u s) → ellAt u s ≤ L →
      (∀ z ∉ B, (Z, s) ∈ rootDomain' (Anderson2D.hopping L +
          diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) ∧
        StateGood p m₀ ε₀ (ε₀ * upT u) (stateData' (Anderson2D.hopping L +
          diagonal fun x => ((Δ x + z * D x : ℝ) : ℂ)) E (1 / u) (Z, s))) →
        EdgeTests (ctRegState 1 E (regEps u) (1 / u) s (Z + Δ) D (-Complex.I)) (7 / 8)
          (Real.exp (2 * (ε₀ * upT u))) C₀ Cn o G := by
  obtain ⟨C₀, Cn, hC₀, hCn, H1⟩ := reg_tests p hO h0 hq o ho
  have hθ : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨u₂, H2⟩ := gap_transfer _ hθ
  obtain ⟨u₃, H3⟩ := field_transfer _ hθ
  obtain ⟨u₄, H4⟩ := mass_transfer _ hθ
  obtain ⟨u₅, H5a⟩ := moment_transfer _ hθ 0
  obtain ⟨u₆, H5b⟩ := moment_transfer _ hθ (2 * o)
  obtain ⟨u₇, H6⟩ := cell_transfer _ hθ o
  refine ⟨9 + 4 * C₀, 4 * Cn, by positivity, by positivity, fun ε₀ hε₀ hε₀' => ?_⟩
  obtain ⟨u₁, H1⟩ := H1 ε₀ hε₀ hε₀'
  obtain ⟨u₈, hu₈, H7⟩ := clock_rows (4 / ε₀ + 4)
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max (max u₇ u₈)
    (max 100 (max C₀⁻¹ (max Cn⁻¹ (8 * C₀ + 8)))))), ?_⟩
  intro L _ u E s Z Δ D B m₀ G hu hA hB hm₀ hG hell hgood
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, a9, a10, a11, a12⟩ := hu
  obtain ⟨b1, b2, -, -, -⟩ := H7 u a8
  set T := upT u with hT
  have hdiv : 0 < 4 / ε₀ := by positivity
  have hT4 : 4 ≤ T := by linarith
  have hεT : 4 ≤ ε₀ * T := by
    calc 4 = ε₀ * (4 / ε₀) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε₀.le
  have hTu : 4 * T ≤ u := le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) b2
  have hu0 : 0 < u := by linarith
  have hexp1 : Real.exp (-u) ≤ 1 / u := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hu0 (by have := Real.add_one_le_exp u; linarith)
  have heC : Real.exp (-u) ≤ C₀ := hexp1.trans (by
    rw [div_le_iff₀ hu0]; calc 1 = C₀ * C₀⁻¹ := by field_simp
      _ ≤ _ := by gcongr)
  have heN : Real.exp (-u) ≤ Cn := hexp1.trans (by
    rw [div_le_iff₀ hu0]; calc 1 = Cn * Cn⁻¹ := by field_simp
      _ ≤ _ := by gcongr)
  have he1 : Real.exp (-u) ≤ 1 / 100 := hexp1.trans (by
    rw [div_le_div_iff₀ hu0 (by norm_num)]; linarith)
  have hup : ∀ z ∉ B, UpperTests (absState u E s (Z + Δ) D (z : ℂ)) (27 / 32)
      (Real.exp (3 / 2 * (ε₀ * T))) m₀ C₀ Cn o G := fun z hz =>
    H1 L u E s z Z Δ D B m₀ G a1 hA (not_lt.1 fun h => hz (hB h)) hm₀ hG hell
      (hgood z hz).1 (hgood z hz).2
  have hz₀ : ∃ z, z ∉ B := by
    by_contra hc
    push Not at hc
    have h1 : B = Set.univ := Set.eq_univ_of_forall hc
    have h2 := hA.bad
    rw [h1, measure_univ, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h2
    have h3 : Real.exp (-(T / 32 / 16)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  obtain ⟨z₀, hz₀⟩ := hz₀
  have hell1 : 1 ≤ ellAt u s := by
    unfold ellAt
    have := Real.one_le_exp (show 0 ≤ s / 2 by linarith [hA.time.1])
    nlinarith
  set ℓ := ellAt u s with hℓ
  have hh : ∀ z : ℂ, (absState u E s (Z + Δ) D z).h = (ℓ ^ 2)⁻¹ :=
    fun z => tests_absState_h hu0 _ _ z
  have hℓ0 : 0 < ℓ := by linarith
  have hcard : ∀ I, (ℓ ^ 2)⁻¹ * ((cellSet G I).card : ℝ) ≤ 4 := fun I => by
    have := tests_cell_card_le hG (by positivity) I
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hm₀' : ‖m₀‖ ≤ Real.exp u := by
    refine tests_centre_le hu0 (hup z₀ hz₀) hC₀.le hG hell hell1 (Real.exp_le_exp.2 ?_) a12
    have : ε₀ * T ≤ T := mul_le_of_le_one_left (by linarith) hε₀'
    linarith
  have hsm : (absState u E s (Z + Δ) D (-Complex.I)).mass = fun a =>
      (ℓ ^ 2)⁻¹ * (absState u E s (Z + Δ) D (-Complex.I)).y a ^ 2 := by
    funext a; unfold RespData.mass; rw [hh]
  have henv0 : Real.exp (-u) ≤ Real.exp (3 / 2 * (ε₀ * T)) :=
    Real.exp_le_exp.2 (by linarith)
  have hF := H3 L u E s _ (Z + Δ) D B a3 hA henv0
  have henv : 33 / 32 * Real.exp (3 / 2 * (ε₀ * T)) + 33 / 32 * Real.exp (3 / 2 * (ε₀ * T)) ≤
      Real.exp (2 * (ε₀ * T)) := by
    have e1 : Real.exp (2 * (ε₀ * T)) = Real.exp (3 / 2 * (ε₀ * T)) * Real.exp (ε₀ * T / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 := Real.add_one_le_exp (ε₀ * T / 2)
    have e3 := Real.exp_pos (3 / 2 * (ε₀ * T))
    rw [e1]; nlinarith
  refine ⟨?_, fun x => ⟨(hF x).1, ?_⟩, fun I => ?_, ?_, ?_⟩
  · have h1 := H2 L u E s (27 / 32) (Z + Δ) D B a2 hA (he1.trans (by norm_num)) fun z hz =>
      (hup z hz).gap
    intro x
    refine (h1 x).trans (mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _))
  · have h1 := (hF x).2.1 fun z hz => (hup z hz).field x
    have h2 := (hF x).2.2 fun z hz => (hup z hz).inv x
    refine (add_le_add h1 h2).trans (le_trans (le_of_eq (by ring)) henv)
  · have h1 := H4 L u E s C₀ (Z + Δ) D B m₀ (cellSet G I) a4 hA heC hm₀' fun z hz =>
      (hup z hz).cells I
    rw [hh] at h1
    have h2 : ∀ a, (absState u E s (Z + Δ) D (-Complex.I)).y a ^ 2 ≤
        2 * ‖(absState u E s (Z + Δ) D (-Complex.I)).ν a - m₀‖ ^ 2 + 2 := fun a => by
      have e1 := Complex.abs_im_le_norm ((absState u E s (Z + Δ) D (-Complex.I)).ν a - m₀)
      rw [Complex.sub_im] at e1
      have e2 : ((absState u E s (Z + Δ) D (-Complex.I)).y a - m₀.im) ^ 2 ≤
          ‖(absState u E s (Z + Δ) D (-Complex.I)).ν a - m₀‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
      nlinarith [sq_nonneg ((absState u E s (Z + Δ) D (-Complex.I)).y a - 2 * m₀.im), hm₀.1, hm₀.2]
    have hi : 0 < (ℓ ^ 2)⁻¹ := by positivity
    calc _ = (ℓ ^ 2)⁻¹ * ∑ a ∈ cellSet G I, (absState u E s (Z + Δ) D (-Complex.I)).y a ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => congrFun hsm a
      _ ≤ (ℓ ^ 2)⁻¹ * ∑ a ∈ cellSet G I,
          (2 * ‖(absState u E s (Z + Δ) D (-Complex.I)).ν a - m₀‖ ^ 2 + 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h2 a) hi.le
      _ = 2 * ((ℓ ^ 2)⁻¹ * ∑ a ∈ cellSet G I,
            ‖(absState u E s (Z + Δ) D (-Complex.I)).ν a - m₀‖ ^ 2) +
          2 * ((ℓ ^ 2)⁻¹ * ((cellSet G I).card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * ((1 + 1 / 32) * C₀) + 2 * 4 := by
          have := hcard I
          gcongr
      _ ≤ _ := by nlinarith
  · have h1 := H5a L u E s Cn (Z + Δ) D B a5 hA heN fun z hz => (hup z hz).low
    have h2 := H5b L u E s Cn (Z + Δ) D B a6 hA heN fun z hz => (hup z hz).high
    refine (add_le_add h1 h2).trans ?_
    linarith
  · have h1 := H6 L u E s Cn (Z + Δ) D B G a7 hA heN fun z hz => (hup z hz).weighted
    refine tests_weighted h1 (fun a => ?_) le_rfl (by linarith)
    have := congrFun hsm a
    unfold absState at this
    rw [this]; positivity

end AndersonEdge.Incoming
