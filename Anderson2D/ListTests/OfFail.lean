module

public import Anderson2D.ListTests.ExtractLast
public import Anderson2D.Return.Witness
public import Anderson2D.Return.Joint

/-!
# A list from a failed test

The lists extracted from a failed inverse test at the ordinary times and at the last time, §25.6.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Lists Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

variable {L : ℕ} [NeZero L]

/-- The native nearest neighbor row at `x` in the scaled units (11.1) [intro:units]: the row of
`Y(H^nat − u)`, that is `Y` times the hopping with the diagonal `V = V^nat − u`. -/
def NativeRow (H : Matrix (Site L) (Site L) ℂ) (Y : ℝ) (V : Site L → ℝ) (x : Site L) : Prop :=
  ∀ z, H x z = (Y : ℂ) * (hopping L x z + if x = z then (V x : ℂ) else 0)

/-- The conditions of §25.6 for one component at a state: the buffer of radius `r` about the
support `F` lies in `A`, adding the change restores there the native rows of `Y(H^nat − u)`, and
the sums of `|u − V^nat + βν/Y|` on the chains from the lifts of the buffer of radius `r'` are at
most `n/10⁵`, as in (25.10) [low:A:10]. Here `V = V^nat − u`, with `V^nat` the native potential.
-/
def BufferOK (d : RespData L) (H Δ : Matrix (Site L) (Site L) ℂ) (F A : Finset (Site L))
    (Y : ℝ) (V : Site L → ℝ) (nn h r r' : ℕ) : Prop :=
  (∀ x ∈ F, ∀ z, torusDist x z ≤ r → z ∈ A ∧ NativeRow (H + Δ) Y V z) ∧
    ∀ root : ℤ × ℤ, (∃ x ∈ F, torusDist x (toSite L root) ≤ r') → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ChainLe (fun z => ‖(d.β : ℂ) * d.ν (toSite L z) / (Y : ℂ) - (V (toSite L z) : ℂ)‖)
        nn h σ root
        (nn / 10 ^ 5)

/-! ### The lift of the torus to `ℤ²` -/

/-- Every site of the torus is the projection of the site of `ℤ²` with its least residues. -/
private lemma ofFail_lift (x : Site L) : toSite L ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
  refine Prod.ext ?_ ?_ <;> simp only [toSite, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Membership in the neighbourhood of one site of `ℤ²`, in max distance. -/
private lemma ofFail_mem_nbhd {x z : ℤ × ℤ} {r : ℤ} :
    z ∈ nbhd {x} r ↔ |z.1 - x.1| ≤ r ∧ |z.2 - x.2| ≤ r := by
  simp only [nbhd, Finset.singleton_biUnion, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

omit [NeZero L] in
/-- The distance on a cyclic factor is at most the distance of two lifts. -/
private lemma ofFail_cyc (a b : ℤ) : cyclicDist (a : ZMod L) b ≤ (a - b).natAbs := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (a - b).natAbs := ⟨_, rfl⟩
  rw [← hn]
  unfold cyclicDist
  rcases (show a - b = n ∨ b - a = n by omega) with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← Int.cast_sub, h, Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · refine (min_le_right _ _).trans ?_
    rw [← Int.cast_sub, h, Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _

omit [NeZero L] in
/-- The projection of the box of radius `r` about `x` lies in the ball of radius `r`. -/
private lemma ofFail_dist {x z : ℤ × ℤ} {r : ℕ} (h : z ∈ nbhd {x} (r : ℤ)) :
    torusDist (toSite L x) (toSite L z) ≤ r := by
  rw [ofFail_mem_nbhd, abs_le, abs_le] at h
  exact max_le ((ofFail_cyc _ _).trans (by omega)) ((ofFail_cyc _ _).trans (by omega))

omit [NeZero L] in
/-- The projection to the torus is injective on a box of radius `r` with `2r < L`. -/
private lemma ofFail_inj {x : ℤ × ℤ} {r : ℕ} (hr : 2 * r < L) :
    Set.InjOn (toSite L) (nbhd {x} (r : ℤ)) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, ofFail_mem_nbhd] at ha hb
  have key : ∀ a b c : ℤ, |a - c| ≤ r → |b - c| ≤ r → (a : ZMod L) = b → a = b := by
    intro a b c ha hb hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have hlt : |b - a| < L := by
      rw [abs_le] at ha hb
      rw [abs_lt]
      omega
    have := Int.eq_zero_of_abs_lt_dvd hab hlt
    omega
  simp only [toSite, Prod.mk.injEq] at hab
  exact Prod.ext (key _ _ _ ha.1 hb.1 hab.1) (key _ _ _ ha.2 hb.2 hab.2)

/-! ### The native equation -/

/-- The hopping at the projection of `z` sums the four neighbours of `z`. -/
private lemma ofFail_hopping (u : Site L → ℂ) (z : ℤ × ℤ) :
    ∑ w, hopping L (toSite L z) w * u w =
      u (toSite L (z.1 + 1, z.2)) + u (toSite L (z.1 - 1, z.2)) + u (toSite L (z.1, z.2 + 1)) +
        u (toSite L (z.1, z.2 - 1)) := by
  have e1 : toSite L (z.1 + 1, z.2) = toSite L z + (1, 0) := by
    refine Prod.ext ?_ ?_ <;> simp [toSite]
  have e2 : toSite L (z.1 - 1, z.2) = toSite L z - (1, 0) := by
    refine Prod.ext ?_ ?_ <;> simp [toSite]
  have e3 : toSite L (z.1, z.2 + 1) = toSite L z + (0, 1) := by
    refine Prod.ext ?_ ?_ <;> simp [toSite]
  have e4 : toSite L (z.1, z.2 - 1) = toSite L z - (0, 1) := by
    refine Prod.ext ?_ ?_ <;> simp [toSite]
  rw [e1, e2, e3, e4]
  simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- On a native row the equation `(H + Δ − β[ν]) g = χ` is the native lattice equation for
`g / a`, with diagonal `βν/Y − V` and forcing `χ/(aY)`. -/
private lemma ofFail_native {H Δ : Matrix (Site L) (Site L) ℂ} (d : RespData L) {Y a : ℝ}
    {V : Site L → ℝ} (hY : Y ≠ 0) (ha : a ≠ 0) {g χ : Site L → ℂ}
    (hg : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ g = χ) (z : ℤ × ℤ)
    (hrow : NativeRow (H + Δ) Y V (toSite L z)) :
    NativeAt (fun z => ((a⁻¹ : ℝ) : ℂ) * g (toSite L z))
      (fun z => (d.β : ℂ) * d.ν (toSite L z) / (Y : ℂ) - (V (toSite L z) : ℂ))
      (fun z => χ (toSite L z) / ((a : ℂ) * (Y : ℂ))) z := by
  have h := congrFun hg (toSite L z)
  simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at h
  have hs : ((H + Δ) *ᵥ g) (toSite L z) = (Y : ℂ) *
      ((∑ w, hopping L (toSite L z) w * g w) + (V (toSite L z) : ℂ) * g (toSite L z)) := by
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [hrow _, mul_assoc, add_mul, ite_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [hs, ofFail_hopping, ← sub_eq_zero] at h
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  unfold NativeAt
  dsimp only
  rw [Complex.ofReal_inv]
  field_simp
  linear_combination h

/-- `G^b` of §18.2 inverts the pencil of `H + Δ` at the state of the common event. -/
private lemma ofFail_pencil {H Δ : Matrix (Site L) (Site L) ℂ} {Z T : ℝ} (d : RespData L)
    (hgood : JointGood' d H Z T) (hβ : 0 < d.β) (hΔ : RealSym Δ) :
    fieldPencil (H + Δ) 0 d.β d.ν * gB d Δ = 1 := by
  obtain ⟨hH, hroot, hG, -⟩ := hgood
  have hdet : IsUnit (fieldPencil (H + Δ) 0 d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero (hH.1.add hΔ.1) hβ hroot.2.2)
  have hGinv : d.G⁻¹ = fieldPencil H 0 d.β d.ν := by
    rw [hG, Anderson2D.Host.green]
    exact Matrix.nonsing_inv_nonsing_inv _ hroot.1
  have e : fieldPencil H 0 d.β d.ν + Δ = fieldPencil (H + Δ) 0 d.β d.ν := by
    simp only [fieldPencil]
    abel
  rw [gB, hGinv, e]
  exact Matrix.mul_nonsing_inv _ hdet

/-! ### The witness -/

/-- The witness data (18.8) [re:witness] of a failed test, for `log Z ≤ θT/10⁵`, `θT ≥ 10` and
`β ≥ Z^{−1/10} e^{−T}`: the decay and far-site rows of the witness hold at these sizes. -/
private lemma ofFail_witness {H Δ : Matrix (Site L) (Site L) ℂ} (d : RespData L) {Z θ T : ℝ}
    {F A : Finset (Site L)} (hgood : JointGood' d H Z T) (hZ : 4 ≤ Z) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθT : 10 ≤ θ * T) (hlog : Real.log Z ≤ θ * T / 10 ^ 5)
    (hβ : Z ^ (-(1 / 10) : ℝ) * Real.exp (-T) ≤ d.β) (hΔ : RealSym Δ)
    (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ (Z ^ (1 / 10 : ℝ)))
    (hF : F.Nonempty) (hFA : F ⊆ A) (hFc : (F.card : ℝ) ≤ Z ^ (1 / 10 : ℝ))
    (hAc : (A.card : ℝ) ≤ Z ^ (1 / 10 : ℝ))
    (hfail : ¬ ∀ x, InverseTests d Δ F x (Real.exp (5 * θ * T)) (Real.exp (-(2 * θ * T)))) :
    ∃ isNorm x χ, JointWitness (gB d Δ) F A Z θ T isNorm x χ := by
  obtain ⟨hH, hroot, hG, hent, hy, R₀, S₀, hR, hS, hR₀, hS₀⟩ := hgood
  have hZ0 : 0 < Z := by linarith
  have hT : 10 ≤ T := by nlinarith
  have hθTT : θ * T ≤ T := mul_le_of_le_one_left (by linarith) hθ1
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log Z := ⟨_, rfl⟩
  have hZl : Z = Real.exp l := by rw [hl, Real.exp_log hZ0]
  have hl0 : 0 ≤ l := hl ▸ Real.log_nonneg (by linarith)
  have hlθ : l ≤ θ * T / 10 ^ 5 := hl ▸ hlog
  have hlT : l ≤ T / 10 ^ 5 := by linarith
  have hβl : Real.exp (-(l / 10) - T) ≤ d.β := by
    refine le_trans (le_of_eq ?_) hβ
    rw [Real.rpow_def_of_pos hZ0, ← hl, ← Real.exp_add]
    congr 1
    ring
  have hβ0 : 0 < d.β := (Real.exp_pos _).trans_le hβl
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hS₀0 : 0 ≤ S₀ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS 0)
  -- the decay row at rate `e^{−3T/2}`
  have hCT : S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1) ≤ d.β * Z⁻¹ / 2 := by
    have ht1 : Real.exp (-(11 * T / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h1 : Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1 ≤ 2 * Real.exp (-(11 * T / 8)) := by
      have ha : Real.exp (-(3 * T / 2)) * R₀ ≤ Real.exp (-(11 * T / 8)) := by
        refine (mul_le_mul_of_nonneg_left hR₀ (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 := Real.abs_exp_sub_one_le (x := Real.exp (-(11 * T / 8)))
        (by rwa [abs_of_pos (Real.exp_pos _)])
      rw [abs_of_pos (Real.exp_pos (-(11 * T / 8)))] at h3
      exact (sub_le_sub_right (Real.exp_le_exp.2 ha) 1).trans ((le_abs_self _).trans h3)
    have h5 : 4 * Real.exp (-(5 * T / 4)) ≤ Real.exp (-(l / 10) - T) * Z⁻¹ := by
      refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
      rw [hZl, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1)
        ≤ S₀ * (2 * Real.exp (-(11 * T / 8))) := mul_le_mul_of_nonneg_left h1 hS₀0
      _ ≤ Real.exp (T / 8) * (2 * Real.exp (-(11 * T / 8))) :=
          mul_le_mul_of_nonneg_right hS₀ (by positivity)
      _ = 2 * Real.exp (-(5 * T / 4)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (-(l / 10) - T) * Z⁻¹ / 2 := by linarith
      _ ≤ d.β * Z⁻¹ / 2 := by gcongr
  -- the far-site row
  have hfar : 8 * Z ^ 2 * (1 + Z / d.β) ^ 4 ≤ Real.exp (2 * Real.exp (3 * T / 2)) := by
    have h1 : Z / d.β ≤ Real.exp (11 * l / 10 + T) := by
      rw [div_le_iff₀ hβ0]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hβl (Real.exp_pos _).le)
      rw [hZl, ← Real.exp_add]
      congr 1
      ring
    have h3 : 1 + Z / d.β ≤ Real.exp (1 + (11 * l / 10 + T)) := by
      have : 1 ≤ Real.exp (11 * l / 10 + T) := Real.one_le_exp (by linarith)
      rw [Real.exp_add 1]
      nlinarith
    have h0 : 0 ≤ 1 + Z / d.β := by have := div_nonneg hZ0.le hβ0.le; linarith
    calc 8 * Z ^ 2 * (1 + Z / d.β) ^ 4
        ≤ Real.exp 3 * Real.exp l ^ 2 * Real.exp (1 + (11 * l / 10 + T)) ^ 4 := by
          rw [← hZl]
          exact mul_le_mul (mul_le_mul_of_nonneg_right h8 (sq_nonneg _))
            (pow_le_pow_left₀ h0 h3 4) (pow_nonneg h0 4) (by positivity)
      _ = Real.exp (3 + 2 * l + 4 * (1 + (11 * l / 10 + T))) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          push_cast
          rfl
      _ ≤ Real.exp (2 * Real.exp (3 * T / 2)) := Real.exp_le_exp.2 (by
          have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * T / 2 by linarith)
          have h6 : 10 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
          nlinarith)
  have hθ₁ : 4 * Z ^ 3 ≤ Real.exp (5 * θ * T) := by
    calc 4 * Z ^ 3 ≤ Real.exp 2 * Real.exp l ^ 3 := by
          rw [← hZl]
          exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hZ0.le 3)
      _ = Real.exp (2 + 3 * l) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          norm_num
      _ ≤ Real.exp (5 * θ * T) := Real.exp_le_exp.2 (by linarith)
  have hθ₂ : Z ≤ Real.exp (2 * θ * T) / 2 := by
    rw [le_div_iff₀ two_pos]
    calc Z * 2 ≤ Real.exp l * Real.exp 1 := by
          rw [← hZl]
          exact mul_le_mul_of_nonneg_left h2 hZ0.le
      _ = Real.exp (l + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * θ * T) := Real.exp_le_exp.2 (by linarith)
  exact joint_witness_of_fail' d hH hroot hG hβ0 hZ hent hy hR hS hCT hfar hΔ hΔF hΔn hF hFA
    hFc hAc hθ (by linarith) hθ₁ hθ₂ hfail

/-- The witness `u` of (18.8) [re:witness] has modulus one at a maximizer on `F`. -/
private lemma ofFail_max {Gb : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)}
    {χ : Site L → ℂ} (hF : F.Nonempty) (ha : 0 < jointWitnessMax Gb F χ) :
    ∃ x ∈ F, ‖jointWitnessVec Gb F χ x‖ = 1 := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup F hF (fun z => ‖(Gb *ᵥ χ) z‖₊)
  have h1 : jointWitnessMax Gb F χ = ‖(Gb *ᵥ χ) x‖ := by rw [jointWitnessMax, h, coe_nnNorm]
  refine ⟨x, hx, ?_⟩
  rw [jointWitnessVec, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 ha.le), ← h1, inv_mul_cancel₀ ha.ne']

/-! ### The extraction on the torus -/

/-- A strictly forward centre of a chain of at most `n` forward steps from `x` has positive
oriented first coordinate and lies within max distance `10nh` of `x`. -/
private lemma ofFail_fwd {h n m : ℕ} (hh : 1 ≤ h) (hm : m ≤ n) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {x z : ℤ × ℤ} {step : Fin m → ℤ × ℤ} (hst : ∀ i, ForwardStep h (step i)) (b : Fin m)
    (hz : z ∈ fwdCentres h σ (chainPt x σ step b)) :
    0 < σ * (z.1 - x.1) ∧ z ∈ nbhd {x} ((10 * n * h : ℕ) : ℤ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℤ × ℤ, S = ∑ i ∈ Finset.Iio b, step i := ⟨_, rfl⟩
  have hSdef : (∑ i : Fin m, if i < b then step i else 0) = S := by
    rw [hS, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  have hbd : ∀ i, 0 ≤ (step i).1 ∧ (step i).1 ≤ 2 * (h : ℤ) + 1 ∧ -(h : ℤ) ≤ (step i).2 ∧
      (step i).2 ≤ h := by
    intro i
    have := hst i
    unfold ForwardStep at this
    omega
  have hb : (Finset.Iio b).card = b := Fin.card_Iio b
  have h1 : 0 ≤ S.1 := by
    rw [hS, Prod.fst_sum]
    exact Finset.sum_nonneg fun i _ => (hbd i).1
  have h2 : S.1 ≤ (b : ℕ) * (2 * (h : ℤ) + 1) := by
    rw [hS, Prod.fst_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hbd i).2.1).trans (le_of_eq ?_)
    rw [hb, nsmul_eq_mul]
  have h3 : (b : ℕ) * (-(h : ℤ)) ≤ S.2 := by
    rw [hS, Prod.snd_sum]
    refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ _ fun i _ => (hbd i).2.2.1)
    rw [hb, nsmul_eq_mul]
  have h4 : S.2 ≤ (b : ℕ) * (h : ℤ) := by
    rw [hS, Prod.snd_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hbd i).2.2.2).trans (le_of_eq ?_)
    rw [hb, nsmul_eq_mul]
  simp only [fwdCentres, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hz
  obtain ⟨e, ⟨-, he1, he2, he3, he4⟩, rfl⟩ := hz
  have hk : ((b : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast (show (b : ℕ) + 1 ≤ n by omega)
  have hw : (((b : ℕ) : ℤ) + 1) * (2 * (h : ℤ) + 1) ≤ 10 * n * h := by
    have := mul_le_mul hk (show 2 * (h : ℤ) + 1 ≤ 10 * h by omega) (by positivity)
      (by positivity)
    linarith
  have hw' : (((b : ℕ) : ℤ) + 1) * (h : ℤ) ≤ 10 * n * h := by
    have := mul_le_mul hk (show (h : ℤ) ≤ 10 * h by omega) (by positivity) (by positivity)
    linarith
  have hpos : 0 < S.1 + e.1 := by omega
  have e1 : (chainPt x σ step b).1 + σ * e.1 - x.1 = σ * (S.1 + e.1) := by
    simp only [chainPt, hSdef]
    ring
  have e2 : (chainPt x σ step b).2 + e.2 - x.2 = S.2 + e.2 := by
    simp only [chainPt, hSdef]
    ring
  have habs : |σ * (S.1 + e.1)| = S.1 + e.1 := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_neg, abs_of_pos hpos]
  refine ⟨?_, ofFail_mem_nbhd.2 ⟨?_, ?_⟩⟩
  · dsimp only
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [e1, ← mul_assoc, hσσ, one_mul]
    exact hpos
  · dsimp only
    rw [e1, habs]
    push_cast
    have he5 : e.1 ≤ 2 * (h : ℤ) + 1 := by omega
    linarith
  · dsimp only
    rw [e2, abs_le]
    push_cast
    have he5 : -(h : ℤ) ≤ e.2 ∧ e.2 ≤ h := by omega
    constructor
    · linarith [he5.1]
    · linarith [he5.2]

/-- The extraction of §18.5 for a function on the torus of side `L > 40nh + 40h`, lifted to `ℤ²`
at a site where its modulus is one. The forcing is either negligible or at one site; in the second
case the orientation avoids the one lift of that site in the box. -/
private lemma ofFail_list {τ T Z : ℝ} {nn h Hb : ℕ} (hτT : 2250 < τ * T)
    (hn : (nn : ℝ) ≤ τ / 200 * T / 10) (hn' : τ * T / 2000 - 1 ≤ nn) (hH : 2 ≤ Hb)
    (hh : 2 * Hb ≤ h) (hZ : 1 ≤ Z) (hlogZ : Real.log Z ≤ τ * T / 10 ^ 5)
    (hL : 40 * nn * h + 40 * h < L) (u w f : Site L → ℂ) (xm : Site L) (A : Finset (Site L))
    (hum : ‖u xm‖ = 1)
    (heq : ∀ z : ℤ × ℤ, torusDist xm (toSite L z) ≤ 10 * nn * h →
      NativeAt (fun z => u (toSite L z)) (fun z => w (toSite L z)) (fun z => f (toSite L z)) z)
    (hA : ∀ z, torusDist xm z ≤ 10 * nn * h → z ∈ A) (hL2 : ∑ z ∈ A, ‖u z‖ ^ 2 ≤ Z ^ 14)
    (hforce : (∑ z, ‖f z‖ ≤ Real.exp (-(4 * τ * T))) ∨ ∃ xs, ∀ z ≠ xs, f z = 0)
    (hdiag : ∀ root : ℤ × ℤ, toSite L root = xm → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ChainLe (fun z => ‖w (toSite L z)‖) nn h σ root (nn / 10 ^ 5)) :
    ∃ root, toSite L root = xm ∧ ∃ D : List (ℤ × ℤ), IsListFrom root nn h Hb D ∧
      D.length ≤ 6 * D.countP (fun z =>
        decide (Real.exp (-(τ / 200 * T)) ≤ ‖u (toSite L z)‖)) := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ × ℤ, toSite L x = xm := ⟨_, ofFail_lift xm⟩
  have h2r : 2 * (10 * nn * h) < L := by nlinarith
  have hdist : ∀ z ∈ nbhd {x} ((10 * nn * h : ℕ) : ℤ), torusDist xm (toSite L z) ≤ 10 * nn * h :=
    fun z hz => hx ▸ ofFail_dist hz
  have ecast : (10 * nn * h : ℤ) = ((10 * nn * h : ℕ) : ℤ) := by push_cast; ring
  -- the orientation
  obtain ⟨σ, hσ, hF⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ m ≤ nn, ∀ step : Fin m → ℤ × ℤ,
      (∀ i, ForwardStep h (step i)) → ∀ b,
      ∑ z ∈ fwdCentres h σ (chainPt x σ step b), ‖f (toSite L z)‖ ≤
        Real.exp (-(4 * τ * T)) := by
    have hh1 : 1 ≤ h := by omega
    rcases hforce with hsmall | ⟨xs, hxs⟩
    · refine ⟨1, Or.inl rfl, fun m hm step hst b => ?_⟩
      have hin : ∀ z ∈ fwdCentres h 1 (chainPt x 1 step b),
          z ∈ nbhd {x} ((10 * nn * h : ℕ) : ℤ) :=
        fun z hz => (ofFail_fwd hh1 hm (Or.inl rfl) hst b hz).2
      rw [← Finset.sum_image (f := fun w => ‖f w‖) (g := toSite L)
        ((ofFail_inj h2r).mono hin)]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans hsmall
    · obtain ⟨σ, hσ, hle⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
          ∀ y ∈ nbhd {x} ((10 * nn * h : ℕ) : ℤ), toSite L y = xs → σ * (y.1 - x.1) ≤ 0 := by
        by_cases hex : ∃ y ∈ nbhd {x} ((10 * nn * h : ℕ) : ℤ), toSite L y = xs
        · obtain ⟨y, hy, hys⟩ := hex
          obtain ⟨σ, hσ, hle⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (y.1 - x.1) ≤ 0 := by
            rcases le_total y.1 x.1 with hc | hc
            · exact ⟨1, Or.inl rfl, by omega⟩
            · exact ⟨-1, Or.inr rfl, by omega⟩
          refine ⟨σ, hσ, fun y' hy' hys' => ?_⟩
          rwa [ofFail_inj h2r hy' hy (hys'.trans hys.symm)]
        · exact ⟨1, Or.inl rfl, fun y hy hys => (hex ⟨y, hy, hys⟩).elim⟩
      refine ⟨σ, hσ, fun m hm step hst b => ?_⟩
      rw [Finset.sum_eq_zero fun z hz => ?_]
      · exact (Real.exp_pos _).le
      have h1 := ofFail_fwd hh1 hm hσ hst b hz
      have hne : toSite L z ≠ xs := fun he => by
        have h2 := hle z h1.2 he
        have h3 := h1.1
        omega
      rw [hxs _ hne, norm_zero]
  have hbox : ∑ z ∈ nbhd {x} (10 * nn * h), ‖u (toSite L z)‖ ^ 2 ≤ Z ^ 14 := by
    rw [ecast, ← Finset.sum_image (f := fun w => ‖u w‖ ^ 2) (g := toSite L) (ofFail_inj h2r)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
      fun _ _ _ => sq_nonneg _).trans hL2
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact hA _ (hdist z hz)
  have hmax : (∃ y ∈ ({x} : Finset (ℤ × ℤ)), ‖u (toSite L y)‖ = 1) ∧
      ∀ y ∈ ({x} : Finset (ℤ × ℤ)), ‖u (toSite L y)‖ ≤ 1 :=
    ⟨⟨x, Finset.mem_singleton_self _, by rw [hx]; exact hum⟩, fun y hy => by
      rw [Finset.mem_singleton.1 hy, hx, hum]⟩
  have hF' : ∀ root ∈ ({x} : Finset (ℤ × ℤ)), ∀ m ≤ nn, ∀ step : Fin m → ℤ × ℤ,
      (∀ i, ForwardStep h (step i)) → ∀ b,
      ∑ z ∈ fwdCentres h σ (chainPt root σ step b), ‖f (toSite L z)‖ ≤
        Real.exp (-(4 * τ * T)) := by
    intro root hroot
    rw [Finset.mem_singleton.1 hroot]
    exact hF
  have hD' : ∀ root ∈ ({x} : Finset (ℤ × ℤ)), ∀ m ≤ nn, ∀ step : Fin m → ℤ × ℤ,
      (∀ i, ForwardStep h (step i)) →
      ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), ‖w (toSite L z)‖ ≤ (nn : ℝ) / 10 ^ 5 := by
    intro root hroot
    rw [Finset.mem_singleton.1 hroot]
    exact hdiag x hx σ hσ
  obtain ⟨root, hroot, -, D, hD, hlen⟩ := extraction nn h Hb σ hσ τ (τ / 200) T Z {x}
    (fun z => u (toSite L z)) (fun z => w (toSite L z)) (fun z => f (toSite L z)) rfl hτT hn hn'
    hH hh hZ hlogZ (fun z hz => heq z (hdist z (ecast ▸ hz))) hmax hbox hF' hD'
  rw [Finset.mem_singleton] at hroot
  exact ⟨root, by rw [hroot]; exact hx, D, hD, hlen⟩

/-- The extraction at the last time, §25.6, for a function on the torus lifted to `ℤ²` at a site
where its modulus is one: cap `e^{7 log Z₀}`, box of radius `r < L/2`. A forcing at one site of the
torus is cut off outside the box, where it then sits at one site of `ℤ²`. -/
private lemma ofFail_listLast : ∃ n₀ : ℕ, ∀ (L : ℕ) [NeZero L] (nn h Hb r : ℕ), n₀ ≤ nn →
    2 ≤ Hb → 2 * Hb ≤ h → ((20 * nn * h + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (nn / 50) →
    ∀ Lz : ℝ, 0 ≤ Lz → 10 * nn * h * (70 * Lz / nn + 2) ≤ r → 2 * r < L →
    ∀ (u w f : Site L → ℂ) (xm : Site L), ‖u xm‖ = 1 →
    (∀ z : ℤ × ℤ, torusDist xm (toSite L z) ≤ r →
      NativeAt (fun z => u (toSite L z)) (fun z => w (toSite L z)) (fun z => f (toSite L z)) z) →
    (∀ z, torusDist xm z ≤ r → ‖u z‖ ≤ Real.exp (7 * Lz)) →
    ((∀ z, ‖f z‖ ≤ Real.exp (-(9000 * nn))) ∨ ∃ xs, ∀ z ≠ xs, f z = 0) →
    (∀ root : ℤ × ℤ, torusDist xm (toSite L root) ≤ r → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ChainLe (fun z => ‖w (toSite L z)‖) nn h σ root (nn / 10 ^ 5)) →
    ∃ root, torusDist xm (toSite L root) ≤ r ∧ ∃ D : List (ℤ × ℤ), IsListFrom root nn h Hb D ∧
      D.length ≤ 6 * D.countP (fun z =>
        decide (Real.exp (-(10 * nn)) ≤ ‖u (toSite L z)‖)) := by
  obtain ⟨n₀, hmain⟩ := extraction_last
  refine ⟨n₀, fun L _ nn h Hb r hn hH hh hcard Lz hLz hr h2r u w f xm hum heq hcap hforce
    hdiag => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ × ℤ, toSite L x = xm := ⟨_, ofFail_lift xm⟩
  have hdist : ∀ z ∈ nbhd {x} (r : ℤ), torusDist xm (toSite L z) ≤ r :=
    fun z hz => hx ▸ ofFail_dist hz
  obtain ⟨g, hg⟩ : ∃ g : ℤ × ℤ → ℂ,
      ∀ z, g z = if z ∈ nbhd {x} (r : ℤ) then f (toSite L z) else 0 := ⟨_, fun _ => rfl⟩
  have hgin : ∀ z ∈ nbhd {x} (r : ℤ), g z = f (toSite L z) := fun z hz => by rw [hg, ite_eq_left hz]
  have hnat : ∀ z ∈ nbhd {x} (r : ℤ),
      NativeAt (fun z => u (toSite L z)) (fun z => w (toSite L z)) g z ∧
        ‖u (toSite L z)‖ ≤ Real.exp (7 * Lz) := by
    intro z hz
    refine ⟨?_, hcap _ (hdist z hz)⟩
    have := heq z (hdist z hz)
    unfold NativeAt at this ⊢
    rw [hgin z hz]
    exact this
  have hforce' : (∀ z ∈ nbhd {x} (r : ℤ), ‖g z‖ ≤ Real.exp (-(9000 * nn))) ∨
      ∃ xs, ∀ z ≠ xs, g z = 0 := by
    rcases hforce with hs | ⟨xs, hxs⟩
    · exact Or.inl fun z hz => by rw [hgin z hz]; exact hs _
    · refine Or.inr ?_
      by_cases hex : ∃ y ∈ nbhd {x} (r : ℤ), toSite L y = xs
      · obtain ⟨y, hy, hys⟩ := hex
        refine ⟨y, fun z hz => ?_⟩
        by_cases hzb : z ∈ nbhd {x} (r : ℤ)
        · rw [hgin z hzb]
          exact hxs _ fun he => hz (ofFail_inj h2r hzb hy (he.trans hys.symm))
        · rw [hg, ite_eq_right hzb]
      · refine ⟨x, fun z _ => ?_⟩
        by_cases hzb : z ∈ nbhd {x} (r : ℤ)
        · rw [hgin z hzb]
          exact hxs _ fun he => hex ⟨z, hzb, he⟩
        · rw [hg, ite_eq_right hzb]
  obtain ⟨root, hroot, D, hD, hlen⟩ := hmain nn h Hb hn hH hh hcard r Lz hLz hr x
    (fun z => u (toSite L z)) (fun z => w (toSite L z)) g (by rw [hx]; exact hum) hnat hforce'
    (fun root hroot => hdiag root (hdist root hroot))
  exact ⟨root, hdist root hroot, D, hD, hlen⟩

/-! ### The two statements of §25.6 -/

/-- **O7**, ordinary times: a failed inverse test (18.2) [re:tests] gives the witness (18.8)
[re:witness] and a list rooted in `F` with at least a sixth of its sites of modulus `≥ e^{−εT}`,
`ε = τ/200`. The state is in the units (11.1) [intro:units], `K = 𝔪/Y`; the lower bound `c_Y ≤ Y`
controls the forcing `χ/(aY)`. -/
def ListOfFail : Prop :=
  ∀ τ α cY : ℝ, 0 < τ → τ ≤ 1 / 2 → 0 < α → α ≤ τ / 10 ^ 5 → 0 < cY →
  ∃ T₀ : ℝ, ∀ T K Y : ℝ, T₀ ≤ T → cY ≤ Y →
  ∀ (L : ℕ) [NeZero L] (H Δ : Matrix (Site L) (Site L) ℂ) (d : RespData L)
    (F A : Finset (Site L)) (V : Site L → ℝ) (nn h Hb : ℕ),
  let Z := Real.exp (α * T)
  let Gb := gB d Δ
  JointGood' d H Z T → d.β = K⁻¹ * Real.exp (-T) → 1 ≤ K → K ≤ Z ^ (1 / 10 : ℝ) →
  Real.log (Fintype.card (Site L)) ≤ Real.exp T → RealSym Δ →
  (∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) → OpNormLe Δ (Z ^ (1 / 10 : ℝ)) → F.Nonempty → F ⊆ A →
  (F.card : ℝ) ≤ Z ^ (1 / 10 : ℝ) → (A.card : ℝ) ≤ Z ^ (1 / 10 : ℝ) →
  (nn : ℝ) ≤ τ / 200 * T / 10 → τ * T / 2000 - 1 ≤ nn → 2 ≤ Hb → 2 * Hb ≤ h →
  40 * nn * h + 40 * h < L → BufferOK d H Δ F A Y V nn h (20 * nn * h + 20 * h) 0 →
  (¬ ∀ x, InverseTests d Δ F x (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T)))) →
  ∃ isNorm x χ, JointWitness Gb F A Z τ T isNorm x χ ∧
    ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), toSite L root ∈ F ∧ IsListFrom root nn h Hb D ∧
      D.length ≤ 6 * D.countP (fun z =>
        decide (Real.exp (-(τ / 200 * T)) ≤ ‖jointWitnessVec Gb F χ (toSite L z)‖))

/-- The list from a failed ordinary test, §25.6. -/
theorem list_of_fail : ListOfFail := by
  intro τ α cY hτ hτ2 hα hατ hcY
  refine ⟨max (max (2 / α) (3000 / τ)) (2 * |Real.log (2 / cY)| / τ),
    fun T K Y hT hY L _ H Δ d F A V nn h Hb => ?_⟩
  intro Z Gb hgood hβ hK hKZ _ hΔ hΔF hΔn hF hFA hFc hAc hn hn' hH hh hL hbuf hfail
  rw [max_le_iff, max_le_iff] at hT
  obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hT
  rw [div_le_iff₀ hα] at hT1
  rw [div_le_iff₀ hτ] at hT2 hT3
  have hτT : 3000 ≤ τ * T := by linarith
  have hT0 : 0 ≤ T := by
    by_contra hc
    nlinarith
  have hZ0 : 0 < Z := Real.exp_pos _
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hZ4 : 4 ≤ Z := by
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 : Real.exp 2 ≤ Z := Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hαT : α * T ≤ τ * T / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_right hατ hT0
    linarith
  have hlog : Real.log Z ≤ τ * T / 10 ^ 5 := by rw [Real.log_exp]; exact hαT
  have hK0 : 0 < K := by linarith
  have hβ0 : 0 < d.β := by rw [hβ]; exact mul_pos (inv_pos.2 hK0) (Real.exp_pos _)
  have hβl : Z ^ (-(1 / 10) : ℝ) * Real.exp (-T) ≤ d.β := by
    rw [hβ, Real.rpow_neg hZ0.le]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hK0 hKZ) (Real.exp_pos _).le
  obtain ⟨isNorm, x, χ, hJ⟩ := ofFail_witness d hgood hZ4 hτ (by linarith) (by linarith) hlog hβl
    hΔ hΔF hΔn hF hFA hFc hAc hfail
  refine ⟨isNorm, x, χ, hJ, ?_⟩
  obtain ⟨-, hsupp, hsq, hone, ha0, -, -, hnorm, hA7⟩ := hJ
  obtain ⟨xm, hxm, hum⟩ := ofFail_max hF ha0
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = jointWitnessMax Gb F χ := ⟨_, rfl⟩
  have ha : 0 < a := hadef ▸ ha0
  have hY0 : 0 < Y := hcY.trans_le hY
  have hg : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ (Gb *ᵥ χ) = χ := by
    rw [Matrix.mulVec_mulVec, ofFail_pencil d hgood hβ0 hΔ, Matrix.one_mulVec]
  have hvec : ∀ z, jointWitnessVec Gb F χ z = ((a⁻¹ : ℝ) : ℂ) * (Gb *ᵥ χ) z := fun z => by
    rw [hadef]
    rfl
  have hnear : ∀ z, torusDist xm z ≤ 10 * nn * h →
      z ∈ A ∧ NativeRow (H + Δ) Y V z := fun z hz =>
    hbuf.1 xm hxm z (hz.trans (by nlinarith))
  -- the forcing
  have hforce : (∑ z, ‖χ z / ((a : ℂ) * (Y : ℂ))‖ ≤ Real.exp (-(4 * τ * T))) ∨
      ∃ xs, ∀ z ≠ xs, χ z / ((a : ℂ) * (Y : ℂ)) = 0 := by
    cases isNorm with
    | false =>
      exact Or.inr ⟨x, fun z hz => by rw [hone rfl, Pi.single_eq_of_ne hz, zero_div]⟩
    | true =>
      refine Or.inl ?_
      have hχ1 : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
        have h1 := Finset.single_le_sum (f := fun z => ‖χ z‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ z)
        rw [hsq] at h1
        nlinarith [norm_nonneg (χ z)]
      have h110 : 1 ≤ Z ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hsum : ∑ z, ‖χ z‖ ≤ 2 * Z ^ (1 / 10 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (insert x F)) fun z _ hz => by
          rw [hsupp z hz, norm_zero]]
        refine (Finset.sum_le_card_nsmul _ _ 1 fun z _ => hχ1 z).trans ?_
        rw [nsmul_eq_mul, mul_one]
        have : ((insert x F).card : ℝ) ≤ F.card + 1 := by
          exact_mod_cast Finset.card_insert_le x F
        linarith
      have hai : a⁻¹ ≤ Z ^ 4 * Real.exp (-(5 * τ * T)) := by
        have h1 := hnorm rfl
        rw [← hadef] at h1
        refine (inv_anti₀ (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hZ0 4))) h1).trans
          (le_of_eq ?_)
        rw [mul_inv, inv_inv, ← Real.exp_neg, mul_comm]
      have hYi : Y⁻¹ ≤ cY⁻¹ := inv_anti₀ hcY hY
      have e : ∀ z, ‖χ z / ((a : ℂ) * (Y : ℂ))‖ = ‖χ z‖ * (a⁻¹ * Y⁻¹) := fun z => by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hY0.le, div_eq_mul_inv, mul_inv]
      simp_rw [e]
      rw [← Finset.sum_mul]
      have e10 : Z ^ (1 / 10 : ℝ) = Real.exp (α * T * (1 / 10)) := (Real.exp_mul _ _).symm
      have e4 : Z ^ 4 = Real.exp (4 * (α * T)) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul]
      have hc : 2 * cY⁻¹ ≤ Real.exp |Real.log (2 / cY)| := by
        rw [← div_eq_mul_inv]
        refine (Real.exp_log (div_pos two_pos hcY)).symm.le.trans ?_
        exact Real.exp_le_exp.2 (le_abs_self _)
      calc (∑ z, ‖χ z‖) * (a⁻¹ * Y⁻¹)
          ≤ (2 * Z ^ (1 / 10 : ℝ)) * ((Z ^ 4 * Real.exp (-(5 * τ * T))) * cY⁻¹) :=
            mul_le_mul hsum (mul_le_mul hai hYi (inv_nonneg.2 hY0.le) (by positivity))
              (mul_nonneg (inv_nonneg.2 ha.le) (inv_nonneg.2 hY0.le)) (by positivity)
        _ = (2 * cY⁻¹) * Real.exp (α * T * (1 / 10) + 4 * (α * T) + -(5 * τ * T)) := by
            rw [e10, e4, Real.exp_add, Real.exp_add]
            ring
        _ ≤ Real.exp |Real.log (2 / cY)| *
              Real.exp (α * T * (1 / 10) + 4 * (α * T) + -(5 * τ * T)) :=
            mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
        _ ≤ Real.exp (-(4 * τ * T)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨root, hroot, D, hD, hlen⟩ := ofFail_list (τ := τ) (T := T) (Z := Z) (by linarith) hn hn'
    hH hh (by linarith) hlog hL (jointWitnessVec Gb F χ)
    (fun z => (d.β : ℂ) * d.ν z / (Y : ℂ) - (V z : ℂ)) (fun z => χ z / ((a : ℂ) * (Y : ℂ)))
    xm A hum
    (fun z hz => by
      rw [show (fun z => jointWitnessVec Gb F χ (toSite L z)) =
          fun z => ((a⁻¹ : ℝ) : ℂ) * (Gb *ᵥ χ) (toSite L z) from funext fun z => hvec _]
      exact ofFail_native d hY0.ne' ha.ne' hg z (hnear _ hz).2)
    (fun z hz => (hnear z hz).1)
    (by
      have h1 := (Real.sqrt_le_iff.1 hA7).2
      rwa [← pow_mul] at h1)
    hforce
    (fun root hroot σ hσ => hbuf.2 root ⟨xm, hxm, by
      rw [hroot]
      simp [torusDist, cyclicDist]⟩ σ hσ)
  exact ⟨root, D, hroot ▸ hxm, hD, hlen⟩

/-- **O7**, last time: the tests with `τ_*` in place of `τ` and the entry cap `Z₀` with `log Z₀ ≤
τ_*T/10⁵`; a list rooted within `r'` of `F` with at least a sixth of its sites of modulus `≥
2e^{−R}`, `R = τ_*T/1000`. The units and the role of `c_Y ≤ Y` are those of `ListOfFail`. -/
def ListOfFailLast : Prop :=
  ∀ cY : ℝ, 0 < cY → ∃ n₀ : ℕ, ∀ (τs T Z β₀ Y : ℝ) (L : ℕ) [NeZero L]
      (H Δ : Matrix (Site L) (Site L) ℂ)
    (d : RespData L) (F A : Finset (Site L)) (V : Site L → ℝ) (nn h Hb r' : ℕ),
  let Gb := gB d Δ
  cY ≤ Y → 0 < τs → τs ≤ 1 → JointGood' d H Z T → 4 ≤ Z → 1 ≤ T → Real.log Z ≤ τs * T / 10 ^ 5 →
  d.β = β₀ * Real.exp (-T) → Z ^ (-(1 / 10) : ℝ) ≤ β₀ → β₀ ≤ 1 →
  Real.log (Fintype.card (Site L)) ≤ Real.exp T → RealSym Δ →
  (∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) → OpNormLe Δ (Z ^ (1 / 10 : ℝ)) → F.Nonempty → F ⊆ A →
  (F.card : ℝ) ≤ Z ^ (1 / 10 : ℝ) → (A.card : ℝ) ≤ Z ^ (1 / 10 : ℝ) →
  n₀ ≤ nn → 10 ^ 5 * (nn : ℝ) ≤ τs * T → 2 ≤ Hb → 2 * Hb ≤ h →
  ((20 * nn * h + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (nn / 50) →
  10 * nn * h * (70 * Real.log Z / nn + 3) ≤ r' → 4 * r' < L →
  BufferOK d H Δ F A Y V nn h (2 * r') (2 * r') →
  (¬ ∀ x, InverseTests d Δ F x (Real.exp (5 * τs * T)) (Real.exp (-(2 * τs * T)))) →
  ∃ isNorm x χ, JointWitness Gb F A Z τs T isNorm x χ ∧
    ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), (∃ x ∈ F, torusDist x (toSite L root) ≤ 2 * r') ∧
      IsListFrom root nn h Hb D ∧
      D.length ≤ 6 * D.countP (fun z => decide
        (2 * Real.exp (-(τs * T / 1000)) ≤ ‖jointWitnessVec Gb F χ (toSite L z)‖))

/-- The list from a failed test at the last time, §25.6. -/
theorem list_of_fail_last : ListOfFailLast := by
  intro cY hcY
  obtain ⟨n₀, hmain⟩ := ofFail_listLast
  refine ⟨max n₀ (max 2 ⌈Real.log (1 / cY)⌉₊), fun τs T Z β₀ Y L _ H Δ d F A V nn h Hb r' => ?_⟩
  intro Gb hY hτ hτ1 hgood hZ _ hlog hβ hβlow _ _ hΔ hΔF hΔn hF hFA hFc hAc hn hnT hH hh hcard
    hr hL hbuf hfail
  rw [max_le_iff, max_le_iff] at hn
  obtain ⟨hn0, hn2, hnc⟩ := hn
  have hnR : (2 : ℝ) ≤ nn := by exact_mod_cast hn2
  have hncR : Real.log (1 / cY) ≤ nn := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have hZ0 : 0 < Z := by linarith
  have hlog0 : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
  have hβl : Z ^ (-(1 / 10) : ℝ) * Real.exp (-T) ≤ d.β := by
    rw [hβ]
    exact mul_le_mul_of_nonneg_right hβlow (Real.exp_pos _).le
  have hβ0 : 0 < d.β := (mul_pos (Real.rpow_pos_of_pos hZ0 _) (Real.exp_pos _)).trans_le hβl
  obtain ⟨isNorm, x, χ, hJ⟩ := ofFail_witness d hgood hZ hτ hτ1 (by linarith) hlog hβl
    hΔ hΔF hΔn hF hFA hFc hAc hfail
  refine ⟨isNorm, x, χ, hJ, ?_⟩
  obtain ⟨-, -, hsq, hone, ha0, -, -, hnorm, hA7⟩ := hJ
  obtain ⟨xm, hxm, hum⟩ := ofFail_max hF ha0
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = jointWitnessMax Gb F χ := ⟨_, rfl⟩
  have ha : 0 < a := hadef ▸ ha0
  have hY0 : 0 < Y := hcY.trans_le hY
  have hg : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ (Gb *ᵥ χ) = χ := by
    rw [Matrix.mulVec_mulVec, ofFail_pencil d hgood hβ0 hΔ, Matrix.one_mulVec]
  have hvec : ∀ z, jointWitnessVec Gb F χ z = ((a⁻¹ : ℝ) : ℂ) * (Gb *ᵥ χ) z := fun z => by
    rw [hadef]
    rfl
  have hnear : ∀ z, torusDist xm z ≤ r' → z ∈ A ∧ NativeRow (H + Δ) Y V z := fun z hz =>
    hbuf.1 xm hxm z (hz.trans (by omega))
  -- the cap on the box
  have hcap : ∀ z, torusDist xm z ≤ r' →
      ‖jointWitnessVec Gb F χ z‖ ≤ Real.exp (7 * Real.log Z) := by
    intro z hz
    have e : Real.exp (7 * Real.log Z) = Z ^ 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hZ0]
    rw [e]
    refine le_trans (Real.le_sqrt_of_sq_le ?_) hA7
    exact Finset.single_le_sum (f := fun z => ‖jointWitnessVec Gb F χ z‖ ^ 2)
      (fun _ _ => sq_nonneg _) (hnear z hz).1
  -- the forcing
  have hforce : (∀ z, ‖χ z / ((a : ℂ) * (Y : ℂ))‖ ≤ Real.exp (-(9000 * nn))) ∨
      ∃ xs, ∀ z ≠ xs, χ z / ((a : ℂ) * (Y : ℂ)) = 0 := by
    cases isNorm with
    | false =>
      exact Or.inr ⟨x, fun z hz => by rw [hone rfl, Pi.single_eq_of_ne hz, zero_div]⟩
    | true =>
      refine Or.inl fun z => ?_
      have hχ1 : ‖χ z‖ ≤ 1 := by
        have h1 := Finset.single_le_sum (f := fun z => ‖χ z‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ z)
        rw [hsq] at h1
        nlinarith [norm_nonneg (χ z)]
      have hai : a⁻¹ ≤ Z ^ 4 * Real.exp (-(5 * τs * T)) := by
        have h1 := hnorm rfl
        rw [← hadef] at h1
        refine (inv_anti₀ (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hZ0 4))) h1).trans
          (le_of_eq ?_)
        rw [mul_inv, inv_inv, ← Real.exp_neg, mul_comm]
      have hYi : Y⁻¹ ≤ Real.exp nn := by
        refine (inv_anti₀ hcY hY).trans ?_
        rw [← one_div]
        exact (Real.exp_log (one_div_pos.2 hcY)).symm.le.trans (Real.exp_le_exp.2 hncR)
      have e : ‖χ z / ((a : ℂ) * (Y : ℂ))‖ = ‖χ z‖ * (a⁻¹ * Y⁻¹) := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hY0.le, div_eq_mul_inv, mul_inv]
      have e4 : Z ^ 4 = Real.exp (4 * Real.log Z) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hZ0]
      rw [e]
      calc ‖χ z‖ * (a⁻¹ * Y⁻¹)
          ≤ 1 * ((Z ^ 4 * Real.exp (-(5 * τs * T))) * Real.exp nn) :=
            mul_le_mul hχ1 (mul_le_mul hai hYi (inv_nonneg.2 hY0.le) (by positivity))
              (mul_nonneg (inv_nonneg.2 ha.le) (inv_nonneg.2 hY0.le)) zero_le_one
        _ = Real.exp (4 * Real.log Z + -(5 * τs * T) + nn) := by
            rw [one_mul, e4, Real.exp_add, Real.exp_add]
        _ ≤ Real.exp (-(9000 * nn)) := Real.exp_le_exp.2 (by linarith)
  have hreach : (10 : ℝ) * nn * h * (70 * Real.log Z / nn + 2) ≤ r' :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hr
  obtain ⟨root, hroot, D, hD, hlen⟩ := hmain L nn h Hb r' hn0 hH hh hcard (Real.log Z) hlog0
    hreach (by omega) (jointWitnessVec Gb F χ)
    (fun z => (d.β : ℂ) * d.ν z / (Y : ℂ) - (V z : ℂ)) (fun z => χ z / ((a : ℂ) * (Y : ℂ)))
    xm hum
    (fun z hz => by
      rw [show (fun z => jointWitnessVec Gb F χ (toSite L z)) =
          fun z => ((a⁻¹ : ℝ) : ℂ) * (Gb *ᵥ χ) (toSite L z) from funext fun z => hvec _]
      exact ofFail_native d hY0.ne' ha.ne' hg z (hnear _ hz).2)
    hcap hforce
    (fun root hroot σ hσ => hbuf.2 root ⟨xm, hxm, hroot.trans (by omega)⟩ σ hσ)
  refine ⟨root, D, ⟨xm, hxm, hroot.trans (by omega)⟩, hD,
    hlen.trans (Nat.mul_le_mul_left 6 (List.countP_mono_left fun z _ hz => ?_))⟩
  rw [decide_eq_true_eq] at hz ⊢
  refine le_trans ?_ hz
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end Anderson2D.RLists
