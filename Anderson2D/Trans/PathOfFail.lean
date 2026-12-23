module

public import Anderson2D.Native.Defs
public import Anderson2D.PathWarm.PathGram
public import Anderson2D.Resp.Defs
public import Anderson2D.Return.Witness

/-!
# A failed test forces a path

On the normalized witness of a failed test there is a path of sites of controlled modulus, §34.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Free
open Anderson2D.Native Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Distances and the native row -/

section Rows

variable {L : ℕ} [NeZero L]

/-- A cyclic shift by an integer `n` moves by at most `|n|`. -/
private lemma cyc_add_le (a : ZMod L) (n : ℤ) : cyclicDist (a + (n : ZMod L)) a ≤ n.natAbs := by
  rw [transferSquares_cyclicDist_eq, add_sub_cancel_left]
  simpa using transferSquares_valMinAbs_add_le (0 : ZMod L) n

/-- A shift by `(m, n)` moves by at most `max(|m|, |n|)`. -/
private lemma dist_add_le (z : Site L) (m n : ℤ) :
    torusDist (z + ((m : ZMod L), (n : ZMod L))) z ≤ max m.natAbs n.natAbs :=
  max_le_max (cyc_add_le z.1 m) (cyc_add_le z.2 n)

/-- The row of the native matrix `Y(Ĥ − u)` applied to a vector. -/
private lemma native_mulVec (Y u : ℝ) (V : Site L → ℝ) (w : Site L → ℂ) (r : Site L) :
    (ctNative Y u V *ᵥ w) r =
      Y * (w (r + (1, 0)) + w (r - (1, 0)) + w (r + (0, 1)) + w (r - (0, 1)) +
        (V r - u) * w r) := by
  have h : ctNative Y u V = (Y : ℂ) • (hopping L + diagonal fun x => ((V x : ℂ) - u)) := by
    ext x z
    have hre : (((hopping L x z).re : ℝ) : ℂ) = hopping L x z := by
      apply Complex.ext
      · simp
      · simp only [hopping, Matrix.of_apply]
        split_ifs <;> simp
    simp only [ctNative, Sampling.torusHam, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.add_apply, Complex.ofReal_add, hre, smul_eq_mul]
    by_cases hxz : x = z
    · subst hxz
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      ring
    · simp [hxz]
  rw [h, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, mulVec_diagonal,
    smul_eq_mul]
  congr 2
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The exact equation of `w = G^bχ`: `(H + Δ)w − βνw = χ`. -/
private lemma witness_row {H Δ : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    (hd : StatePt H 0 d) (hΔ : RealSym Δ) (χ : Site L → ℂ) (r : Site L) :
    ((H + Δ) *ᵥ (gB d Δ *ᵥ χ)) r - d.β * d.ν r * (gB d Δ *ᵥ χ) r = χ r := by
  obtain ⟨hH, -, hβ, hroot, hG⟩ := hd
  have h1 : d.G⁻¹ + Δ = fieldPencil (H + Δ) 0 d.β d.ν := by
    rw [hG, Matrix.nonsing_inv_nonsing_inv _ hroot.1]
    simp only [fieldPencil]
    abel
  have hdet : IsUnit (fieldPencil (H + Δ) 0 d.β d.ν).det :=
    isUnit_iff_ne_zero.mpr (root_det_ne_zero (hH.1.add hΔ.1) hβ hroot.2.2)
  have h2 : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ (gB d Δ *ᵥ χ) = χ := by
    rw [gB, h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h3 := congrFun h2 r
  simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at h3
  rw [← mul_assoc] at h3
  exact h3

end Rows

/-! ### Forward propagation -/

section Path

variable {L : ℕ} [NeZero L]

/-- One forward step: the row at `z + (σ, 0)`, with coefficient at most `6` and forcing at most
half of the modulus at `z`, bounds one of the four forward sites from below by `1/20`. -/
private lemma step_exists {w : Site L → ℂ} {σ : ZMod L} (hσ : σ = 1 ∨ σ = -1) {z : Site L}
    {a g : ℂ} {q : ℝ} (hq : 0 ≤ q) (hz : q ≤ ‖w z‖) (ha : ‖a‖ ≤ 6) (hg : ‖g‖ ≤ q / 2)
    (hrow : w (z + (σ, 0) + (1, 0)) + w (z + (σ, 0) - (1, 0)) + w (z + (σ, 0) + (0, 1)) +
      w (z + (σ, 0) - (0, 1)) + a * w (z + (σ, 0)) = g) :
    ∃ z' : Site L, z' - z ∈ ({(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)} : Set (Site L)) ∧
      q / 20 ≤ ‖w z'‖ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ δ ∈ ({(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)} : Set (Site L)),
      ‖w (z + δ)‖ < q / 20 := fun δ hδ => hcon (z + δ) (by rwa [add_sub_cancel_left])
  have k1 := key (σ, 0) (by simp)
  have k2 := key (2 * σ, 0) (by simp)
  have k3 := key (σ, 1) (by simp)
  have k4 := key (σ, -1) (by simp)
  have e3 : z + (σ, 0) + (0, 1) = z + (σ, 1) := by ext <;> simp [add_assoc]
  have e4 : z + (σ, 0) - (0, 1) = z + (σ, -1) := by ext <;> simp [sub_eq_add_neg, add_assoc]
  have hsum : w z = g - w (z + (2 * σ, 0)) - w (z + (σ, 1)) - w (z + (σ, -1)) -
      a * w (z + (σ, 0)) := by
    rw [e3, e4] at hrow
    rcases hσ with rfl | rfl
    · have e1 : z + ((1 : ZMod L), (0 : ZMod L)) + (1, 0) = z + (2 * 1, 0) := by
        ext
        · simp only [Prod.fst_add]
          ring
        · simp
      have e2 : z + ((1 : ZMod L), (0 : ZMod L)) - (1, 0) = z := by ext <;> simp
      rw [e1, e2] at hrow
      linear_combination hrow
    · have e1 : z + ((-1 : ZMod L), (0 : ZMod L)) + (1, 0) = z := by ext <;> simp
      have e2 : z + ((-1 : ZMod L), (0 : ZMod L)) - (1, 0) = z + (2 * -1, 0) := by
        ext
        · simp only [Prod.fst_add, Prod.fst_sub]
          ring
        · simp
      rw [e1, e2] at hrow
      linear_combination hrow
  have hn : ‖w z‖ ≤ ‖g‖ + ‖w (z + (2 * σ, 0))‖ + ‖w (z + (σ, 1))‖ + ‖w (z + (σ, -1))‖ +
      ‖a‖ * ‖w (z + (σ, 0))‖ := by
    rw [hsum, ← norm_mul]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact norm_sub_le _ _
  have hm : ‖a‖ * ‖w (z + (σ, 0))‖ ≤ 6 * (q / 20) :=
    mul_le_mul ha k1.le (norm_nonneg _) (by norm_num)
  linarith

/-- The path of (34.6) [trn:path] from the rows alone: if the rows in the forward columns `1` to
`2k − 3` of `p₀` have coefficients at most `6` and forcing at most `20^{−k}/2`, a path of `k`
distinct sites starts at `p₀`, with moduli at least `20^{−k}`. -/
private lemma path_exists {w : Site L → ℂ} {σ : ZMod L} (hσ : σ = 1 ∨ σ = -1) {p₀ : Site L}
    {k : ℕ} (hk : 2 * k < L) (hp₀ : 1 ≤ ‖w p₀‖) (a g : Site L → ℂ)
    (hrow : ∀ r : Site L, torusDist r p₀ ≤ 2 * k → (∃ m : ℕ, 1 ≤ m ∧ m + 3 ≤ 2 * k ∧
        r.1 = p₀.1 + m * σ) →
      ‖a r‖ ≤ 6 ∧ ‖g r‖ ≤ ((20 : ℝ) ^ k)⁻¹ / 2 ∧
        w (r + (1, 0)) + w (r - (1, 0)) + w (r + (0, 1)) + w (r - (0, 1)) + a r * w r = g r) :
    ∃ p : Fin k → Site L, IsShortPath p ∧ Function.Injective p ∧
      (∀ i, torusDist (p i) p₀ ≤ 2 * k) ∧ ∀ i, ((20 : ℝ) ^ k)⁻¹ ≤ ‖w (p i)‖ := by
  classical
  let S : Set (Site L) := {(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)}
  -- the next site, for every lower bound that a forward site satisfies
  have hnext : ∀ z : Site L, ∃ z', z' - z ∈ S ∧ ∀ z'', z'' - z ∈ S → ‖w z''‖ ≤ ‖w z'‖ := by
    intro z
    obtain ⟨z', h1, h2⟩ := Set.exists_max_image {z' : Site L | z' - z ∈ S} (fun x => ‖w x‖)
      (Set.toFinite _) ⟨z + (σ, 0), by simp [S]⟩
    exact ⟨z', h1, h2⟩
  choose next hS hmax using hnext
  let s : ℕ → Site L := fun i => next^[i] p₀
  have hs : ∀ i, s (i + 1) = next (s i) := fun i => Function.iterate_succ_apply' next i p₀
  have hσd : ∀ z : Site L, torusDist (z + (σ, 0)) z ≤ 1 := by
    intro z
    rcases hσ with rfl | rfl
    · simpa using dist_add_le z 1 0
    · simpa using dist_add_le z (-1) 0
  have hSd : ∀ z z' : Site L, z' - z ∈ S →
      torusDist z' z ≤ 2 ∧ ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 ∧ z'.1 = z.1 + b * σ := by
    intro z z' h
    have hz : z' = z + (z' - z) := by abel
    generalize z' - z = δ at h hz
    subst hz
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    constructor
    · rcases hσ with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl
      · simpa using (dist_add_le z 1 0).trans (by simp)
      · simpa using dist_add_le z 2 0
      · simpa using (dist_add_le z 1 1).trans (by simp)
      · simpa using (dist_add_le z 1 (-1)).trans (by simp)
      · simpa using (dist_add_le z (-1) 0).trans (by simp)
      · simpa using dist_add_le z (-2) 0
      · simpa using (dist_add_le z (-1) 1).trans (by simp)
      · simpa using (dist_add_le z (-1) (-1)).trans (by simp)
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨1, le_rfl, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, le_rfl, by simp⟩
      · exact ⟨1, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, le_rfl, by norm_num, by simp⟩
  have main : ∀ i, i < k → (∃ m : ℕ, m ≤ 2 * i ∧ (s i).1 = p₀.1 + m * σ) ∧
      torusDist (s i) p₀ ≤ 2 * i ∧ ((20 : ℝ) ^ i)⁻¹ ≤ ‖w (s i)‖ := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨⟨0, le_rfl, by simp [s]⟩, by simp [s, torusDist, cyclicDist], by simpa [s] using hp₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨⟨m, hm, hm1⟩, hd, hw⟩ := ih (by omega)
      obtain ⟨hd2, b, hb1, hb2, hb⟩ := hSd (s i) (s (i + 1)) (by rw [hs]; exact hS _)
      refine ⟨⟨m + b, by omega, ?_⟩, ?_, ?_⟩
      · rw [hb, hm1]
        push_cast
        ring
      · have := transferSquares_torusDist_triangle (s (i + 1)) (s i) p₀
        omega
      · have hr := hrow (s i + (σ, 0))
          (by
            have := transferSquares_torusDist_triangle (s i + (σ, 0)) (s i) p₀
            have := hσd (s i)
            omega)
          ⟨m + 1, by omega, by omega, by
            simp only [Prod.fst_add, hm1]
            push_cast
            ring⟩
        have hpow : ((20 : ℝ) ^ k)⁻¹ ≤ ((20 : ℝ) ^ i)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        obtain ⟨z', hz', hz''⟩ := step_exists hσ (inv_nonneg.mpr (by positivity)) hw hr.1
          (hr.2.1.trans (by linarith)) hr.2.2
        rw [hs]
        refine le_trans (le_of_eq ?_) (hz''.trans (hmax _ z' hz'))
        rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hpath : IsShortPath fun i : Fin k => s i :=
    ⟨σ, hσ, fun i h => by
      change s (i + 1) - s i ∈ S
      rw [hs]
      exact hS _⟩
  refine ⟨fun i => s i, hpath, ?_, fun i => ?_, fun i => ?_⟩
  · -- strict horizontal advance
    have hadv : ∀ n i : ℕ, ∃ c : ℕ, n ≤ c ∧ c ≤ 2 * n ∧ (s (i + n)).1 = (s i).1 + c * σ := by
      intro n
      induction n with
      | zero => exact fun i => ⟨0, le_rfl, le_rfl, by simp⟩
      | succ n ih =>
        intro i
        obtain ⟨c, h1, h2, h3⟩ := ih i
        obtain ⟨-, b, hb1, hb2, hb⟩ := hSd (s (i + n)) (s (i + n + 1)) (by rw [hs]; exact hS _)
        refine ⟨c + b, by omega, by omega, ?_⟩
        rw [← add_assoc, hb, h3]
        push_cast
        ring
    have hne : ∀ i j : ℕ, i < j → j < k → s i ≠ s j := by
      intro i j hij hj h
      obtain ⟨c, h1, h2, h3⟩ := hadv (j - i) i
      rw [show i + (j - i) = j by omega, ← h, left_eq_add] at h3
      have h4 : ((c : ℕ) : ZMod L) = 0 := by
        rcases hσ with rfl | rfl
        · simpa using h3
        · simpa using h3
      have h5 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff c L).mp h4)
      omega
    intro i j h
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h1 | h1 | h1
    · exact absurd h (hne i j h1 j.isLt)
    · exact Fin.ext h1
    · exact absurd h.symm (hne j i h1 i.isLt)
  · have := (main i i.isLt).2.1
    have := i.isLt
    change torusDist (s i) p₀ ≤ 2 * k
    omega
  · exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) i.isLt.le)).trans
      (main i i.isLt).2.2

end Path

/-! ### The path of a failed test -/

/-- The forcing row in the norm test: `Z⁴e^{−5θT}/Y ≤ 20^{−k}/2`. -/
private lemma forcing_small {Y ζ θ T A : ℝ} {k : ℕ} (hY : 0 < Y) (hYζ : -ζ ≤ Real.log Y)
    (hζ : 1 ≤ ζ) (hT : 10 ^ 5 * ζ ≤ θ * T) (hk : k * Real.log 20 ≤ θ * T / 200) (hA : 0 < A)
    (hAZ : Real.exp (5 * θ * T) * (Real.exp ζ ^ 4)⁻¹ ≤ A) :
    A⁻¹ * Y⁻¹ ≤ ((20 : ℝ) ^ k)⁻¹ / 2 := by
  have h1 : Real.exp (5 * θ * T - 4 * ζ) ≤ A := by
    refine le_trans (le_of_eq ?_) hAZ
    rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
    norm_num [sub_eq_add_neg]
  have h2 : Real.exp (-ζ) ≤ Y := by
    rwa [← Real.le_log_iff_exp_le hY]
  have h3 : (20 : ℝ) ^ k ≤ Real.exp (θ * T / 200) := by
    rw [← Real.exp_log (show (0 : ℝ) < 20 by norm_num), ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr hk
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h5 : 2 * (20 : ℝ) ^ k ≤ A * Y := by
    calc 2 * (20 : ℝ) ^ k ≤ Real.exp 1 * Real.exp (θ * T / 200) :=
          mul_le_mul h4 h3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (1 + θ * T / 200) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (5 * θ * T - 4 * ζ + -ζ) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (5 * θ * T - 4 * ζ) * Real.exp (-ζ) := Real.exp_add _ _
      _ ≤ A * Y := mul_le_mul h1 h2 (Real.exp_pos _).le hA.le
  rw [← mul_inv, div_eq_mul_inv, ← mul_inv, mul_comm ((20 : ℝ) ^ k)]
  exact inv_anti₀ (by positivity) h5

/-- **A4.** (34.6) [trn:path]. A failed test at the exponent `θ` with entry logarithm `ζ`: on the
normalized witness there are `k` distinct sites, advancing in one horizontal direction, within
`2k` of the support, of modulus at least `20^{−k}`. The matrix `H + Δ` is native on the rows used,
the native potential is at most one there and `|u| ≤ 4`. -/
theorem trn_path : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (H Δ : Matrix (Site L) (Site L) ℂ)
    (d : RespData L) (F₀ A : Finset (Site L)) (v : Site L → ℝ) (u Y ζ θ T : ℝ) (k : ℕ)
    (isNorm : Bool) (x : Site L) (χ : Site L → ℂ),
    StatePt H 0 d → d.β = Real.exp (-T) / d.m → RealSym Δ → LogCapLe d ζ → |u| ≤ 4 → 0 < Y →
    -ζ ≤ Real.log Y → d.β * Real.exp ζ ≤ Y → 0 < θ → θ ≤ 1 → 1 ≤ ζ → 10 ^ 5 * ζ ≤ θ * T →
    C ≤ θ * T → 1 ≤ k → 4 * k + 2 < L → k * Real.log 20 ≤ θ * T / 200 →
    (∀ z, (∃ y ∈ F₀, torusDist z y ≤ 2 * k + 2) → |v z| ≤ 1 ∧
      ∀ z', (H + Δ) z z' = ctNative Y u v z z') →
    JointWitness (gB d Δ) F₀ A (Real.exp ζ) θ T isNorm x χ →
    ∃ p : Fin k → Site L, IsShortPath p ∧ Function.Injective p ∧
      (∀ i, ∃ y ∈ F₀, torusDist (p i) y ≤ 2 * k) ∧
      ∀ i, ((20 : ℝ) ^ k)⁻¹ ≤ ‖jointWitnessVec (gB d Δ) F₀ χ (p i)‖ := by
  refine ⟨1, le_rfl, ?_⟩
  intro L _ H Δ d F₀ A v u Y ζ θ T k isNorm x χ hd _ hΔ hcap hu hY hYζ hβY _ _ hζ hT _ hk1 hkL
    hk20 hnat hJ
  obtain ⟨-, -, hχ2, hsing, hApos, -, -, hnorm, -⟩ := hJ
  set a₀ : ℝ := jointWitnessMax (gB d Δ) F₀ χ with ha₀
  set w : Site L → ℂ := jointWitnessVec (gB d Δ) F₀ χ with hwdef
  have hw : ∀ z, w z = ((a₀⁻¹ : ℝ) : ℂ) * (gB d Δ *ᵥ χ) z := fun z => rfl
  -- a maximizer on the support
  have hne : F₀.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp [ha₀, jointWitnessMax] at hApos
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_mem_eq_sup F₀ hne fun z => ‖(gB d Δ *ᵥ χ) z‖₊
  have hmax' : a₀ = ‖(gB d Δ *ᵥ χ) p₀‖ := by
    rw [ha₀, jointWitnessMax, hmax, coe_nnNorm]
  have hone : ‖w p₀‖ = 1 := by
    rw [hw, norm_mul, ← hmax', Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le)]
    exact inv_mul_cancel₀ hApos.ne'
  have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  -- a direction whose forward columns do not contain the source
  obtain ⟨σ, hσ, hsrc⟩ : ∃ σ : ZMod L, (σ = 1 ∨ σ = -1) ∧
      ∀ m : ℕ, 1 ≤ m → m + 3 ≤ 2 * k → x.1 ≠ p₀.1 + m * σ := by
    by_cases h : ∃ m : ℕ, 1 ≤ m ∧ m + 3 ≤ 2 * k ∧ x.1 = p₀.1 + m
    · obtain ⟨m, h1, h2, h3⟩ := h
      refine ⟨-1, Or.inr rfl, fun n hn1 hn2 h4 => ?_⟩
      have h5 : ((m + n : ℕ) : ZMod L) = 0 := by
        rw [h3] at h4
        push_cast
        linear_combination h4
      have h6 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (m + n) L).mp h5)
      omega
    · push Not at h
      exact ⟨1, Or.inl rfl, fun m h1 h2 => by simpa using h m h1 h2⟩
  obtain ⟨p, h1, h2, h3, h4⟩ := path_exists (w := w) (k := k) hσ (by omega) hone.ge
    (fun r => (v r : ℂ) - u - d.β * d.ν r / Y) (fun r => ((a₀⁻¹ * Y⁻¹ : ℝ) : ℂ) * χ r) (by
      rintro r hr ⟨m, hm1, hm2, hm⟩
      obtain ⟨hv, hrow⟩ := hnat r ⟨p₀, hp₀, by omega⟩
      have hβ := hd.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · -- the coefficient
        have hν : ‖d.ν r‖ ≤ Real.exp ζ := by
          have hy : 0 < d.y r := hd.2.2.2.1.2.2 r
          have := (le_max_left _ _).trans ((le_max_right _ _).trans (hcap r r r))
          have := one_div_pos.mpr hy
          linarith
        have hfield : ‖(d.β : ℂ) * d.ν r / Y‖ ≤ 1 := by
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ.le,
            Real.norm_of_nonneg hY.le, div_le_one hY]
          exact (mul_le_mul_of_nonneg_left hν hβ.le).trans hβY
        have hvu : ‖(v r : ℂ) - u‖ ≤ 5 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_sub (v r) u]
        linarith [norm_sub_le ((v r : ℂ) - u) (d.β * d.ν r / Y)]
      · -- the forcing
        have hAY : 0 ≤ a₀⁻¹ * Y⁻¹ := by positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hAY]
        cases isNorm with
        | false =>
          have hrx : r ≠ x := fun h => hsrc m hm1 hm2 (h ▸ hm)
          rw [hsing rfl, Pi.single_eq_of_ne hrx, norm_zero, mul_zero]
          positivity
        | true =>
          have hχ1 : ‖χ r‖ ≤ 1 := by
            have h5 : ‖χ r‖ ^ 2 ≤ 1 := by
              rw [← hχ2]
              exact Finset.single_le_sum (f := fun z => ‖χ z‖ ^ 2) (fun z _ => sq_nonneg _)
                (Finset.mem_univ r)
            exact (sq_le_one_iff₀ (norm_nonneg _)).mp h5
          exact (mul_le_of_le_one_right hAY hχ1).trans
            (forcing_small hY hYζ hζ hT hk20 hApos (hnorm rfl))
      · -- the equation at `r`, divided by `Y`
        have h5 := witness_row hd hΔ χ r
        have h6 : ((H + Δ) *ᵥ (gB d Δ *ᵥ χ)) r = (ctNative Y u v *ᵥ (gB d Δ *ᵥ χ)) r := by
          simp only [Matrix.mulVec, dotProduct, hrow]
        rw [h6, native_mulVec] at h5
        have hA0 : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hApos.ne'
        simp only [hw, ← h5]
        push_cast
        field_simp
        ring)
  exact ⟨p, h1, h2, fun i => ⟨p₀, hp₀, h3 i⟩, h4⟩

end Anderson2D.Trans
