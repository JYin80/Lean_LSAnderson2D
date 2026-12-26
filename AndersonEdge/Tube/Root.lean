module

public import AndersonEdge.Tube.Correct
public import AndersonEdge.Tube.Interior
public import AndersonEdge.Window.Schur

/-!
# The root produced by the wave packet

The spectrum of the Schur complement of the square in the coordinates of the weights meets
`[-L k, L k]` with probability at least one half, for every exterior, §73.3 [tube:level].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The square of side `n` with lower left corner `0` in a torus, §73.3 [tube:level]. -/
def tubeSquare (l : ℕ) [NeZero l] (n : ℕ) : Finset (Site l) :=
  Finset.univ.filter fun y => y.1.val < n ∧ y.2.val < n

/-- The weights of §73.3 [tube:level] on a torus. -/
def tubeShift (lam : ℝ) (n : ℕ) {l : ℕ} [NeZero l] (y : Site l) : ℝ :=
  tubeProf lam n y.1.val y.2.val

/-- The event of §73.3 [tube:level] that an eigenvalue of `S_w` lies in `[-r, r]`, with `S` the
Schur complement of `b² (𝓛 - u)` on the square. -/
def TubeRoot (sg lam : ℝ) (n : ℕ) {l : ℕ} [NeZero l] (r E : ℝ) (V : Site l → ℝ) : Prop :=
  ∃ i, |windowRoot sg lam (n ^ 2) E (tubeSquare l n) (tubeShift lam n) V i| ≤ r

variable {n : ℕ} [NeZero n]

/-! ### Norms and the Fourier basis, §73.2 [tube:aux] -/

omit [NeZero n] in
/-- The squared frequency is nonnegative, §73.2 [tube:aux]. -/
private theorem root_freq_nonneg (p : Site n) : 0 ≤ freqSq p := by unfold freqSq; positivity

/-- The norm `H^s` is nonnegative, §73.2 [tube:aux]. -/
private theorem root_sob_nonneg (s : ℝ) (f : Site n → ℂ) : 0 ≤ tubeSob s f := Real.sqrt_nonneg _

/-- The norm `H^s` increases with `s`, §73.2 [tube:aux]. -/
private theorem root_sob_mono {s s' : ℝ} (h : s ≤ s') (f : Site n → ℂ) :
    tubeSob s f ≤ tubeSob s' f := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
  gcongr
  linarith [root_freq_nonneg p]

/-- The square of the norm `H^0` is the sum of the squares, §73.2 [tube:aux]. -/
private theorem root_sob_zero {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [tubeSob, Real.sq_sqrt (by positivity)]
  simp

/-- The triangle inequality for the norm `H^s`, §73.2 [tube:aux]. -/
private theorem root_sob_add (s : ℝ) (a b : Site n → ℂ) :
    tubeSob s (a + b) ≤ tubeSob s a + tubeSob s b := by
  have e : ∀ g : Site n → ℂ, tubeSob s g =
      tubeSob 0 (fun p => (((1 + freqSq p) ^ (s / 2) : ℝ) : ℂ) * g p) := by
    intro g
    simp only [tubeSob]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := root_freq_nonneg p
    have h1 : 0 ≤ (1 + freqSq p) ^ (s / 2) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, mul_pow, Real.rpow_zero, one_mul,
      ← Real.rpow_natCast ((1 + freqSq p) ^ (s / 2)), ← Real.rpow_mul (by linarith)]
    norm_num
  have e0 : ∀ g : Site n → ℂ, tubeSob 0 g = ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Site n))‖ := by
    intro g; rw [EuclideanSpace.norm_eq, tubeSob]; simp
  rw [e, e a, e b, e0, e0, e0]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [← WithLp.toLp_add]
  congr 2
  funext p; simp only [Pi.add_apply]; ring

/-- The Cauchy-Schwarz inequality in the norm `H^0`, §73.2 [tube:aux]. -/
private theorem root_dot_le (a b : Site n → ℂ) : ‖star a ⬝ᵥ b‖ ≤ tubeSob 0 a * tubeSob 0 b := by
  have e : ∀ g : Site n → ℂ, tubeSob 0 g = ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Site n))‖ := by
    intro g; rw [EuclideanSpace.norm_eq, tubeSob]; simp
  rw [e, e]
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ (Site n))
    (WithLp.toLp 2 b)
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- The Fourier transform of a sum, §73.1 [tube:fourier]. -/
private theorem root_hat_add (f g : Site n → ℂ) :
    tubeHat (fun x => f x + g x) = tubeHat f + tubeHat g := by
  funext p
  simp only [tubeHat, gridHat, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The Fourier transform of a multiple, §73.1 [tube:fourier]. -/
private theorem root_hat_smul (c : ℂ) (f : Site n → ℂ) :
    tubeHat (fun x => c * f x) = c • tubeHat f := by
  funext p
  simp only [tubeHat, gridHat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The Fourier transform is moved to the other side of the pairing, §73.1 [tube:fourier]. -/
private theorem root_dot_hat (f h : Site n → ℂ) : star f ⬝ᵥ tubeHat h = star (tubeInv f) ⬝ᵥ h := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [dotProduct, Pi.star_apply, tubeHat, tubeInv, gridHat, Finset.mul_sum, star_mul',
    star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [star_inv₀, Complex.star_def, Complex.conj_natCast]
  field_simp

/-- The dyadic size is at most twice the power of the frequency, §73.2 [tube:aux]. -/
private theorem root_size_le {A : ℕ} {k : ℝ} (hk : 1 ≤ k) : (tubeSize A k : ℝ) ≤ 2 * k ^ A := by
  have hk0 : 0 < k := by linarith
  rw [tubeSize]
  push_cast
  have hc : (⌈A * Real.logb 2 k⌉₊ : ℝ) ≤ A * Real.logb 2 k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two hk))).le
  calc (2 : ℝ) ^ ⌈A * Real.logb 2 k⌉₊ = (2 : ℝ) ^ ((⌈A * Real.logb 2 k⌉₊ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (A * Real.logb 2 k + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = _ := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (A : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0,
          Real.rpow_natCast]; ring

/-- The Fourier coefficients of the potential are additive, §73.1 [tube:fourier]. -/
private theorem root_xi_add (V δ : Site n → ℝ) (p : Site n) :
    tubeXi (fun x => V x + δ x) p = tubeXi V p + tubeXi δ p := by
  simp only [tubeXi, gridHat, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast; ring

/-- The character at `-p` is the conjugate of the character at `p`, §73.1 [tube:fourier]. -/
private theorem root_phase_neg (p x : Site n) : Anderson2D.Fourier.phase n (-p) x =
    star (Anderson2D.Fourier.phase n p x) := by
  have h : ∀ a c : ZMod n, ZMod.stdAddChar (N := n) (-a * c) =
      star (ZMod.stdAddChar (N := n) (a * c)) := fun a c => by
    rw [neg_mul, AddChar.map_neg_eq_conj]; rfl
  simp only [Anderson2D.Fourier.phase, Prod.fst_neg, Prod.snd_neg]
  rw [h, h, star_mul']

/-- The Fourier coefficients of a real potential at `p` and `-p` are conjugate, §73.1
[tube:fourier]. -/
private theorem root_xi_conj (V : Site n → ℝ) (p : Site n) : star (tubeXi V p) = tubeXi V (-p) := by
  have h1 : star (((n : ℂ) ^ 2)⁻¹) = ((n : ℂ) ^ 2)⁻¹ := by
    rw [star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]
  have h2 : ∀ x : Site n, star (star (Anderson2D.Fourier.phase n p x) * ((-(n * V x) : ℝ) : ℂ)) =
      star (Anderson2D.Fourier.phase n (-p) x) * ((-(n * V x) : ℝ) : ℂ) := fun x => by
    rw [root_phase_neg, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  calc star (tubeXi V p) = star (((n : ℂ) ^ 2)⁻¹ * ∑ x,
        star (Anderson2D.Fourier.phase n p x) * ((-(n * V x) : ℝ) : ℂ)) := rfl
    _ = ((n : ℂ) ^ 2)⁻¹ * ∑ x,
        star (Anderson2D.Fourier.phase n (-p) x) * ((-(n * V x) : ℝ) : ℂ) := by
        rw [star_mul', h1, star_sum, Finset.sum_congr rfl fun x _ => h2 x]
    _ = _ := rfl

/-- The mass on a square is the sum over the array read on the square, §73.3 [tube:level]. -/
private theorem root_mass_read (z : Plane) (w : Plane → ℂ) :
    tubeMass n z w = ∑ y : Site n, ‖tubeRead n z w y‖ ^ 2 := by
  refine (Finset.sum_bij (fun (q : Site n) _ => ((z.1 + q.1.val, z.2 + q.2.val) : Plane))
    (fun q _ => ?_) (fun a _ b _ hab => ?_) (fun x hx => ?_) fun q _ => rfl).symm
  · have h1 := ZMod.val_lt q.1
    have h2 := ZMod.val_lt q.2
    simp only [square, Finset.mem_product, Finset.mem_Ico]; omega
  · simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at hab
    exact Prod.ext (ZMod.val_injective n hab.1) (ZMod.val_injective n hab.2)
  · simp only [square, Finset.mem_product, Finset.mem_Ico] at hx
    refine ⟨(((x.1 - z.1).toNat : ZMod n), ((x.2 - z.2).toNat : ZMod n)), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
    exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- The cutoff solution has at most the mass of the solution on the square, (73.7)
[tube:comm]. -/
private theorem root_cut_mass {n : ℕ} [NeZero n] (hn : 32 ≤ n) (a : ℝ) (z : Plane) (w : Plane → ℂ) :
    ∑ p, ‖tubeCutHat n a z w p‖ ^ 2 ≤ tubeMass n z w := by
  rw [tubeCutHat, (tubeHat_inv _).2.2]
  let φ : Site n → Plane := fun q => (z.1 + q.1.val, z.2 + q.2.val)
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at hab
    exact Prod.ext (ZMod.val_injective n hab.1) (ZMod.val_injective n hab.2)
  have h3 : ∑ q : Site n, ‖w (φ q)‖ ^ 2 ≤ tubeMass n z w := by
    rw [tubeMass, ← Finset.sum_image (f := fun x => ‖w x‖ ^ 2) fun _ _ _ _ h => hφ h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    have h1 := ZMod.val_lt q.1
    have h2 := ZMod.val_lt q.2
    simp only [square, Finset.mem_product, Finset.mem_Ico, φ]
    omega
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) h3
  have hc2 := (tubeChi_facts n hn q).1 a
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc2.1]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc2.1 hc2.2)

/-- The form of the low operator split into its diagonal and `X`, (73.8) [tube:low]. -/
private theorem root_low_split {N : ℕ} {k μ b t : ℝ} (hk : 0 < k) (V : Site n → ℝ)
    {ζ y : Site n → ℂ}
    (hy : tubeCut N y = y) (hζ : tubeCut N ζ = ζ) :
    star ζ ⬝ᵥ ((tubeLow N b V).mulVec y - (t : ℂ) • y) =
      (∑ p, star (ζ p) * (((gridSymbol p - μ) + b ^ 2 * tubeDiag N p + (μ - t) : ℝ) : ℂ) * y p) +
      (b : ℂ) * star (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * ζ p) ⬝ᵥ
        (tubeX N k μ V).mulVec fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * y p := by
  have hs : ∀ p : Site n, ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) ≠ 0 := fun p => by
    have : 0 < tubeWt k μ p := by unfold tubeWt; positivity
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have hy0 : ∀ p, ¬lattice_shell p < N → y p = 0 := fun p hp => by
    rw [← hy]; simp only [tubeCut, hp, ite_false]
  have hz0 : ∀ p, ¬lattice_shell p < N → ζ p = 0 := fun p hp => by
    rw [← hζ]; simp only [tubeCut, hp, ite_false]
  simp only [dotProduct, Pi.star_apply, mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : lattice_shell p < N
  swap
  · simp [hz0 p hp]
  have e1 : ∑ q, tubeLow N b V p q * y q = ((gridSymbol p + b ^ 2 * tubeDiag N p : ℝ) : ℂ) * y p +
      ∑ q, (b : ℂ) * tubeXi V (p - q) * y q := by
    have e0 : ((gridSymbol p + b ^ 2 * tubeDiag N p : ℝ) : ℂ) * y p =
        ∑ q, if p = q then ((gridSymbol p + b ^ 2 * tubeDiag N p : ℝ) : ℂ) * y q else 0 := by
      simp
    refine Eq.trans ?_ (congrArg₂ (· + ·) e0.symm rfl)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : lattice_shell q < N
    · by_cases hpq : p = q
      · subst hpq; simp [tubeLow, hp]; ring
      · simp [tubeLow, hp, hq, hpq]
    · simp [hy0 q hq]
  rw [e1, mul_sub, mul_add, Finset.mul_sum]
  have e2 : ∀ q, star (ζ p) * ((b : ℂ) * tubeXi V (p - q) * y q) =
      (b : ℂ) * (star (((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * ζ p) *
        (tubeX N k μ V p q * (((Real.sqrt (tubeWt k μ q) : ℝ) : ℂ) * y q))) := by
    intro q
    by_cases hq : lattice_shell q < N
    · simp only [tubeX, Matrix.of_apply, hp, hq, and_self, ite_true, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have := hs p; have := hs q
      push_cast; field_simp
    · simp [hy0 q hq]
  rw [Finset.sum_congr rfl fun q _ => e2 q]
  push_cast; ring

/-- The part of the form that contains the potential, read on the first vector,
§73.3 [tube:level]. -/
private theorem root_image_form {N : ℕ} {k μ : ℝ} (hk : 0 < k) (V : Site n → ℝ) {z y : Site n → ℂ}
    (hy : tubeCut N y = y) (hz : tubeCut N z = z) :
    star (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * z p) ⬝ᵥ
        (tubeX N k μ V).mulVec (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * y p) =
      star (tubeImage N V z) ⬝ᵥ y := by
  have hs : ∀ p : Site n, ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) ≠ 0 := fun p => by
    have : 0 < tubeWt k μ p := by unfold tubeWt; positivity
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have hy0 : ∀ p, ¬lattice_shell p < N → y p = 0 := fun p hp => by
    rw [← hy]; simp only [tubeCut, hp, ite_false]
  have hz0 : ∀ p, ¬lattice_shell p < N → z p = 0 := fun p hp => by
    rw [← hz]; simp only [tubeCut, hp, ite_false]
  simp only [dotProduct, Pi.star_apply, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : lattice_shell q < N
  swap
  · simp [hy0 q hq]
  rw [tubeImage, ite_eq_left hq, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : star (tubeXi V (q - p) * tubeCut N z p) = tubeXi V (p - q) * star (z p) := by
    rw [hz, star_mul', root_xi_conj, neg_sub]
  rw [e]
  by_cases hp : lattice_shell p < N
  · simp only [tubeX, Matrix.of_apply, hp, hq, and_self, ite_true, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have := hs p; have := hs q
    push_cast; field_simp
  · simp [hz0 p hp]

/-- The distance of the symbol from `μ` grows at most quadratically in the frequency,
§73.3 [tube:level]. -/
private theorem root_symbol_mu {k μ : ℝ} (hk : 1 ≤ k) (h7 : 0 ≤ μ) (s5 : μ ≤ 2 * k ^ 2)
    (r : Site n) :
    |gridSymbol r - μ| ≤ 42 * k ^ 2 * (1 + freqSq r) := by
  have h1 := (gridSymbol_bounds r).2
  have h2 := root_freq_nonneg r
  have h3 : 0 ≤ gridSymbol r := by have := (gridSymbol_bounds r).1; linarith
  have h4 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have h5 : gridSymbol r ≤ 40 * freqSq r := h1.trans (by nlinarith)
  have h6 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have h8 : freqSq r ≤ k ^ 2 * freqSq r := le_mul_of_one_le_left h2 h6
  have h9 : 42 * k ^ 2 * (1 + freqSq r) = 42 * k ^ 2 + 42 * (k ^ 2 * freqSq r) := by ring
  rw [h9, abs_le]
  constructor <;> linarith

/-! ### The pairing of the wave packet, §73.3 [tube:level] -/

/-- The numerical end: `log² k / k^{1/8}` times a constant is at most `1/2` for large `k`,
§73.3 [tube:level]. -/
private theorem root_near_small (E : ℝ) : ∃ k₀ : ℝ, 3 ≤ k₀ ∧ ∀ k ≥ k₀,
    E * (Real.log k ^ 2 / k ^ (1 / 8 : ℝ)) ≤ 1 / 2 := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).def
    (show (0 : ℝ) < Real.sqrt (1 / (2 * (|E| + 1))) by positivity)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max k₁ 3, le_max_right _ _, fun k hk => ?_⟩
  have hk3 : 3 ≤ k := (le_max_right _ _).trans hk
  have h1 := hk₁ k ((le_max_left _ _).trans hk)
  have hl : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hk0 : 0 < k := by linarith
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : Real.log k ^ 2 ≤ 1 / (2 * (|E| + 1)) * k ^ (1 / 8 : ℝ) := by
    calc _ ≤ (Real.sqrt (1 / (2 * (|E| + 1))) * k ^ (1 / 16 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (k ^ (1 / 16 : ℝ)),
            ← Real.rpow_mul hk0.le]; norm_num
  have h3 : Real.log k ^ 2 / k ^ (1 / 8 : ℝ) ≤ 1 / (2 * (|E| + 1)) := by
    rwa [div_le_iff₀ (by positivity)]
  calc _ ≤ (|E| + 1) * (Real.log k ^ 2 / k ^ (1 / 8 : ℝ)) := by
        gcongr; linarith [le_abs_self E]
    _ ≤ (|E| + 1) * (1 / (2 * (|E| + 1))) := by gcongr
    _ = _ := by field_simp

/-- The side is at least `u`, §73.3 [tube:level]. -/
private theorem root_side_large {ds u₀ lam u : ℝ} {n : ℕ} (hu₀ : 1 ≤ u₀)
    (hr : TubeRange ds u₀ lam u n) :
    u ≤ n := by
  have h0 := hr.lam_pos
  have hu : 1 ≤ u := hu₀.trans hr.u_ge
  have hp := Real.pi_gt_three
  have h1 : 4 * Real.pi * u ≤ Real.log (invDisorder lam) := by
    have h := hr.u_le
    unfold edgeShift at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have h2 : Real.log (invDisorder lam) = -(2 * Real.log lam) := by
    unfold invDisorder; rw [Real.log_inv, Real.log_pow]; norm_num
  have h3 : lam ≤ Real.exp (-u) := by
    rw [← Real.log_le_iff_le_exp h0]; nlinarith
  have h4 : lam * u ≤ 1 := by
    calc lam * u ≤ Real.exp (-u) * Real.exp u := by
          gcongr; linarith [Real.add_one_le_exp u]
      _ = 1 := by rw [← Real.exp_add]; simp
  exact le_of_mul_le_mul_left (h4.trans hr.b_ge) h0

/-- The pairing of `z + q` with `(F - μ) y` split into the packet, the diagonal, the part in
the band and the part with the potential, §73.3 [tube:level]. -/
private theorem root_tube_split {N : ℕ} {k μ b : ℝ} (hk0 : 0 < k) (V : Site n → ℝ)
    {y z q v vb : Site n → ℂ}
    (hyy : tubeCut N y = y) (hzz : tubeCut N z = z) (hqq : tubeCut N q = q)
    (hv : tubeImage N V z = v)
    (hqd : q = fun r => if |gridSymbol r - μ| ≤ k then 0 else
      -((b / (gridSymbol r - μ) : ℝ) : ℂ) * v r)
    (hvb : vb = fun r => if |gridSymbol r - μ| ≤ k then v r else 0) :
    star (z + q) ⬝ᵥ ((tubeLow N b V).mulVec y - (μ : ℂ) • y) =
      (∑ r, star (z r) * ((gridSymbol r - μ : ℝ) : ℂ) * y r) +
      (b ^ 2 : ℂ) * (∑ r, star ((z + q) r) * (tubeDiag N r : ℂ) * y r) +
      (b : ℂ) * star vb ⬝ᵥ y +
      (b : ℂ) * star (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * q r) ⬝ᵥ
        (tubeX N k μ V).mulVec fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * y r := by
  rw [star_add, add_dotProduct, root_low_split (μ := μ) hk0 V hyy hzz,
    root_low_split (μ := μ) hk0 V hyy hqq, root_image_form hk0 V hyy hzz, hv]
  have e2 : ∑ r, star (q r) * (((gridSymbol r - μ) + b ^ 2 * tubeDiag N r + (μ - μ) : ℝ) : ℂ) *
      y r = (b : ℂ) * star vb ⬝ᵥ y - (b : ℂ) * star v ⬝ᵥ y +
        (b ^ 2 : ℂ) * ∑ r, star (q r) * (tubeDiag N r : ℂ) * y r := by
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h0 : |gridSymbol r - μ| ≤ k
    · simp only [hqd, hvb, h0, ite_true]; simp
    · have h1 : ((gridSymbol r - μ : ℝ) : ℂ) ≠ 0 := by
        intro h2
        have h3 : gridSymbol r - μ = 0 := by exact_mod_cast h2
        rw [h3, abs_zero] at h0; exact h0 hk0.le
      simp only [hqd, hvb, h0, ite_false, star_mul', star_neg, star_zero, Complex.star_def,
        Complex.conj_ofReal]
      push_cast at h1 ⊢
      field_simp
      ring
  rw [e2]
  simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, sub_self, add_zero,
    Complex.ofReal_add, mul_add, Finset.mul_sum]
  push_cast
  have e3 : ∀ r, star (z r) * ((b : ℂ) ^ 2 * (tubeDiag N r : ℂ)) * y r =
      (b : ℂ) ^ 2 * (star (z r) * (tubeDiag N r : ℂ) * y r) := fun r => by ring
  simp only [e3]
  ring

/-- The bound of the diagonal part of the pairing, §73.3 [tube:level]. -/
private theorem root_pair_diag {N : ℕ} {b M : ℝ} (hM : 0 ≤ M) (g y : Site n → ℂ)
    (hy : tubeCut N y = y)
    (hd : ∀ r : Site n, lattice_shell r < N → 0 ≤ tubeDiag N r ∧ tubeDiag N r ≤ M) :
    ‖(b ^ 2 : ℂ) * ∑ r, star (g r) * (tubeDiag N r : ℂ) * y r‖ ≤
      b ^ 2 * (M * (tubeSob 0 g * tubeSob 0 y)) := by
  have g1 : ∀ r, ‖star (g r) * (tubeDiag N r : ℂ) * y r‖ ≤ M * (‖g r‖ * ‖y r‖) := by
    intro r
    by_cases hr0 : lattice_shell r < N
    · obtain ⟨d1, d2⟩ := hd r hr0
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg d1]
      calc _ = tubeDiag N r * (‖g r‖ * ‖y r‖) := by ring
        _ ≤ _ := by gcongr
    · have : y r = 0 := by rw [← hy]; simp only [tubeCut, hr0, ite_false]
      rw [this, mul_zero, norm_zero]; positivity
  have g5 : ∑ r, ‖g r‖ * ‖y r‖ ≤ tubeSob 0 g * tubeSob 0 y := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
    have e : ∀ h : Site n → ℂ, Real.sqrt (∑ r, ‖h r‖ ^ 2) = tubeSob 0 h := fun h => by
      rw [tubeSob]; simp
    rw [e, e]
  have g6 : ‖(b ^ 2 : ℂ)‖ = b ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_mul, g6]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => g1 r).trans ?_)
  rw [← Finset.mul_sum]; gcongr

/-- The bound of the part of the pairing that contains the potential, §73.3 [tube:level]. -/
private theorem root_pair_pot {N : ℕ} {k μ b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (V : Site n → ℝ)
    (q y : Site n → ℂ) :
    ‖(b : ℂ) * star (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * q r) ⬝ᵥ
        (tubeX N k μ V).mulVec fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * y r‖ ≤
      b * tubeNorm (tubeX N k μ V) * Real.sqrt (∑ r, tubeWt k μ r * ‖q r‖ ^ 2) *
        Real.sqrt (∑ r, tubeWt k μ r * ‖y r‖ ^ 2) := by
  have hW : ∀ r : Site n, 0 < tubeWt k μ r := fun r => by unfold tubeWt; positivity
  have e : ∀ h : Site n → ℂ, tubeSob 0 (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * h r) =
      Real.sqrt (∑ r, tubeWt k μ r * ‖h r‖ ^ 2) := by
    intro h
    rw [tubeSob]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun r _ => ?_)
    rw [Real.rpow_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hW r).le]
  have g3 := (tubeNorm_facts n N k μ).2 V (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * q r)
    (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * y r)
  rw [e, e] at g3
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, mul_assoc, mul_assoc, ← mul_assoc
    (tubeNorm _)]
  exact mul_le_mul_of_nonneg_left g3 hb

/-- The pairing with the high frequencies of the packet, §73.3 [tube:level]. -/
private theorem root_pair_tail {k μ : ℝ} (hk : 1 ≤ k) (h0 : 0 ≤ μ) (h2 : μ ≤ 2 * k ^ 2)
    (d f : Site n → ℂ) :
    ‖∑ r, star (d r) * ((gridSymbol r - μ : ℝ) : ℂ) * f r‖ ≤
      42 * k ^ 2 * (tubeSob 2 d * tubeSob 0 f) := by
  have h1 : ∀ r, ‖star (d r) * ((gridSymbol r - μ : ℝ) : ℂ) * f r‖ ≤
      42 * k ^ 2 * (((1 + freqSq r) * ‖d r‖) * ‖f r‖) := by
    intro r
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ‖d r‖ * (42 * k ^ 2 * (1 + freqSq r)) * ‖f r‖ := by
          gcongr; exact root_symbol_mu hk h0 h2 r
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => h1 r).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (le_of_eq ?_)) (by positivity)
  have e2 : ∑ r, ((1 + freqSq r) * ‖d r‖) ^ 2 = ∑ r, (1 + freqSq r) ^ (2 : ℝ) * ‖d r‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, Real.rpow_two]
  have e0 : ∑ r, ‖f r‖ ^ 2 = ∑ r, (1 + freqSq r) ^ (0 : ℝ) * ‖f r‖ ^ 2 := by simp
  rw [e2, e0, tubeSob, tubeSob]

/-- The pairing of the packet with the cutoff solution: on the rectangle of the packet the
weights are one, §73.3 [tube:level]. -/
private theorem root_pair_rect (hn32 : 32 ≤ n) {lam μ M R : ℝ} {p : Site n → ℂ} (w : Plane → ℂ)
    (hw1 : ∀ e : Site n, (e = 0 ∨ e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) →
      ∀ y : Site n, p y ≠ 0 → tubeWeight lam n (y + e) = 1)
    (hwt : ∀ y : Site n, 0 < tubeWeight lam n y)
    (hdisp : ∑ r, ‖gridLap p r - μ * p r‖ ^ 2 ≤ M ^ 2) (hM : 0 ≤ M)
    (hmass : ∑ y, tubeWeight lam n y * ‖tubeRead n 0 w y‖ ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    ‖∑ r, star (tubeHat p r) * ((gridSymbol r - μ : ℝ) : ℂ) * tubeCutHat n (3 / 16) 0 w r‖ ≤
      M * R := by
  set f := tubeCutHat n (3 / 16) 0 w with hf
  have e2 : tubeHat (fun r => gridLap p r +
      (((0 : ℝ) ^ 2 * tubeConst n - 0 * n * (0 : ℝ) : ℝ) : ℂ) * p r) =
        fun r => ((gridSymbol r : ℝ) : ℂ) * tubeHat p r := by
    rw [tubeHat_op 0 fun _ => 0]; funext r
    simp [tubeOp, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  have e3 : ∑ r, star (tubeHat p r) * ((gridSymbol r - μ : ℝ) : ℂ) * f r =
      star (fun r => gridLap p r - μ * p r) ⬝ᵥ
        fun r => (tubeChi (3 / 16) r : ℂ) * tubeRead n 0 w r := by
    have e4 : tubeHat (fun r => gridLap p r - μ * p r) =
        fun r => ((gridSymbol r - μ : ℝ) : ℂ) * tubeHat p r := by
      have e5 : (fun r => gridLap p r - μ * p r) = fun r => (gridLap p r +
          (((0 : ℝ) ^ 2 * tubeConst n - 0 * n * (0 : ℝ) : ℝ) : ℂ) * p r) + (-(μ : ℂ)) * p r := by
        funext r; simp; ring
      rw [e5, root_hat_add, root_hat_smul, e2]; funext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have e6 := root_dot_hat (tubeHat fun r => gridLap p r - μ * p r)
      (fun r => (tubeChi (3 / 16) r : ℂ) * tubeRead n 0 w r)
    rw [(tubeHat_inv _).1, e4] at e6
    rw [← e6]
    simp only [dotProduct, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hf, tubeCutHat]; ring
  rw [e3]
  have e7 : ∀ r, ‖star (gridLap p r - μ * p r) * ((tubeChi (3 / 16) r : ℂ) *
      tubeRead n 0 w r)‖ ≤ ‖gridLap p r - μ * p r‖ *
        (Real.sqrt (tubeWeight lam n r) * ‖tubeRead n 0 w r‖) := by
    intro r
    by_cases h0 : gridLap p r - μ * p r = 0
    · simp [h0]
    have h1 : ∃ e : Site n, (e = 0 ∨ e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) ∧
        p (r + e) ≠ 0 := by
      by_contra hno
      push Not at hno
      have k0 := hno 0 (Or.inl rfl)
      have k1 := hno (1, 0) (by simp)
      have k2 := hno (-(1, 0)) (by simp)
      have k3 := hno (0, 1) (by simp)
      have k4 := hno (-(0, 1)) (by simp)
      rw [add_zero] at k0
      rw [← sub_eq_add_neg] at k2 k4
      exact h0 (by simp [gridLap, nbrSum, k0, k1, k2, k3, k4])
    obtain ⟨e, he, hpe⟩ := h1
    have h2 := hw1 (-e) (by
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp) (r + e) hpe
    rw [add_neg_cancel_right] at h2
    rw [norm_mul, norm_star, norm_mul, h2, Real.sqrt_one, one_mul, Complex.norm_real]
    have h3 := (tubeChi_facts n hn32 r).1 (3 / 16)
    rw [Real.norm_of_nonneg h3.1]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) h3.2
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => e7 r).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_))
  have g1 : Real.sqrt (∑ r, ‖gridLap p r - μ * p r‖ ^ 2) ≤ M :=
    Real.sqrt_le_iff.2 ⟨hM, hdisp⟩
  have g2 : Real.sqrt (∑ r, (Real.sqrt (tubeWeight lam n r) * ‖tubeRead n 0 w r‖) ^ 2) ≤ R := by
    refine Real.sqrt_le_iff.2 ⟨hR, le_trans (le_of_eq ?_) hmass⟩
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, Real.sq_sqrt (hwt r).le]
  exact mul_le_mul g1 g2 (Real.sqrt_nonneg _) hM

set_option maxHeartbeats 1000000 in
-- One chain of estimates with a large context; the default limit is too small for it.
/-- The contradiction of §73.3 [tube:level]: the wave packet is not the source of a solution
of norm `(L k)⁻¹` in the coordinates of the weights, since this would give
`1 ≤ O(1/L) + o(1)`. Order: `A₀`; `A`; `C`, `C₀` of the packet and of the good event; the
constants of the correction and of the weighted bound; `L`; `u₀`. -/
private theorem root_pairing_of :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ C C₀ : ℝ, ∃ L u₀ : ℝ, 0 < L ∧ 1 < u₀ ∧
      ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
        ∀ p : Site n → ℂ, TubePacket A C lam u n p → ∀ ω : Plane → ℝ,
          TubeGood A C₀ lam u p (tubeRead n 0 ω) → ∀ w p₀ : Plane → ℂ, tubeRead n 0 p₀ = p →
            TubeEq lam n (tubeMu n lam u) 0 ω w p₀ →
              ¬∑ y, tubeWeight lam n y * ‖tubeRead n 0 w y‖ ^ 2 ≤
                (L * tubeFreq lam n u)⁻¹ ^ 2 := by
  obtain ⟨A₁, hl⟩ := tube_low
  obtain ⟨A₂, hr⟩ := tube_resolve
  refine ⟨max A₁ A₂, fun A hA C C₀ => ?_⟩
  obtain ⟨k₁, hk₁, hl⟩ := hl A ((le_max_left _ _).trans hA) 3
  obtain ⟨c₀, Cr, k₂, hc₀, hCr, hk₂, hr⟩ := hr A ((le_max_right _ _).trans hA)
  obtain ⟨Cq, u₁, hCq, hu₁, hq⟩ := tube_correction A C₀
  obtain ⟨u₂, hu₂, hw1⟩ := TubePacket.weight_one
  obtain ⟨Cc, hCc, hcm⟩ := tube_comm
  obtain ⟨Cd, hCd, hd⟩ := tubeDiag_bounds
  obtain ⟨_, _, u₃, _, _, hu₃, hwt⟩ := tubeWeight_facts
  obtain ⟨u₄, hu₄, -, hside⟩ := tubeSide_range one_pos 1
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + |C| + |C₀| + Cr + Cq + Cc + Cd * (A + 2) := ⟨_, rfl⟩
  have hdA : 0 < Cd * (A + 2) := by positivity
  have hG1 : 1 ≤ G := by
    rw [hG]; linarith [abs_nonneg C, abs_nonneg C₀]
  have gC : C ≤ G := by rw [hG]; linarith [le_abs_self C, abs_nonneg C₀]
  have gC0 : C₀ ≤ G := by rw [hG]; linarith [le_abs_self C₀, abs_nonneg C]
  have gr : Cr ≤ G := by rw [hG]; linarith [abs_nonneg C, abs_nonneg C₀]
  have gq : Cq ≤ G := by rw [hG]; linarith [abs_nonneg C, abs_nonneg C₀]
  have gc : Cc ≤ G := by rw [hG]; linarith [abs_nonneg C, abs_nonneg C₀]
  have gd : Cd * (A + 2) ≤ G := by rw [hG]; linarith [abs_nonneg C, abs_nonneg C₀]
  obtain ⟨k₃, hk₃, hsmall⟩ := root_near_small (100 * G ^ 3)
  obtain ⟨u₅, hu₅, hs⟩ :=
    tube_scales A (max (max k₁ k₂) (max k₃ (8 * |C₀| + 8))) (lt_min hc₀ one_pos)
  refine ⟨8 * G ^ 2, max (max u₁ u₂) (max (max u₃ u₄) (max u₅ 32)), by positivity,
    hu₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro lam u n _ hR hn p hp ω hg w p₀ hp0 heq hcon
  have hRm : ∀ v, v ≤ max (max u₁ u₂) (max (max u₃ u₄) (max u₅ 32)) →
      TubeRange 1 v lam u n := fun v hv =>
    ⟨hR.lam_pos, hv.trans hR.u_ge, hR.u_le, hR.b_ge, hR.b_le⟩
  have hR1 := hRm u₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hR2 := hRm u₂ ((le_max_right _ _).trans (le_max_left _ _))
  have hR3 := hRm u₃ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hR4 := hRm u₄ ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hR5 := hRm u₅ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hR6 := hRm 32 ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hs lam u n hR5
  obtain ⟨-, -, hbu⟩ := hside lam u hR.lam_pos hR4.u_ge hR.u_le
  rw [← hn] at hbu
  obtain ⟨hwt, -, -⟩ := hwt lam u n hR3 hn
  have hw1 := hw1 A C lam u n p hp hR2 hn
  obtain ⟨c1, c2, c3, c4⟩ := hq lam u n hR1 p _ hg
  have hlam := hR.lam_pos
  have hb1 := hR.b_ge
  have hu1 : 1 ≤ u := hu₅.le.trans hR5.u_ge
  have hn32 : 32 ≤ n := by
    have : (32 : ℝ) ≤ n := hR6.u_ge.trans (root_side_large (by norm_num) hR6)
    exact_mod_cast this
  set k := tubeFreq lam n u with hk
  set μ := tubeMu n lam u with hμ
  set b := lam * n with hb
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans s1
  have hk2 : k₂ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans s1
  have hk3 : k₃ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans s1
  have hk4 : 8 * |C₀| + 8 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans s1
  have hk8 : 8 ≤ k := by linarith [abs_nonneg C₀]
  have hk0 : 0 < k := by linarith
  have hkone : 1 ≤ k := by linarith
  have hL1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  -- powers of `x = k^{1/8}`
  obtain ⟨x, hx⟩ : ∃ x, x = k ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_rpow hkone (by norm_num)
  have hx0 : 0 < x := by linarith
  have hxk : k = x ^ 8 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hxs : Real.sqrt k = x ^ 4 := by
    rw [hxk, show x ^ 8 = (x ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hbx : b ≤ x ^ 3 := by
    have g1 : b ^ (5 / 3 : ℝ) ≤ Real.sqrt u := by
      calc b ^ (5 / 3 : ℝ) ≤ (u ^ (3 / 10 : ℝ)) ^ (5 / 3 : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]; norm_num
    have g2 : b ^ (8 / 3 : ℝ) ≤ k := by
      calc b ^ (8 / 3 : ℝ) = b * b ^ (5 / 3 : ℝ) := by
            rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
        _ ≤ b * Real.sqrt u := by gcongr
        _ = k := rfl
    calc b = (b ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ k ^ (3 / 8 : ℝ) := by gcongr
      _ = x ^ 3 := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hbx3 : b ^ (1 / 3 : ℝ) ≤ x := by
    calc _ ≤ (x ^ 3) ^ (1 / 3 : ℝ) := by gcongr
      _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  -- the size of the solution
  obtain ⟨L, hL⟩ : ∃ L, L = 8 * G ^ 2 := ⟨_, rfl⟩
  rw [← hL] at hcon
  have hL8 : 8 ≤ L := by rw [hL]; linarith only [one_le_pow₀ hG1 (n := 2)]
  have hL0 : 0 < L := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = x * (L * k)⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmx : m = (L * x ^ 7)⁻¹ := by rw [hm, hxk]; field_simp
  have hx7 : 1 ≤ x ^ 7 := one_le_pow₀ hx1
  have hm1 : m ≤ 1 := by
    rw [hmx]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith) hx7)
  have hwm : tubeMass n 0 w ≤ m ^ 2 := by
    rw [root_mass_read]
    have g1 : ∀ y : Site n, ‖tubeRead n 0 w y‖ ^ 2 ≤
        x ^ 2 * (tubeWeight lam n y * ‖tubeRead n 0 w y‖ ^ 2) := by
      intro y
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      have g2 := (hwt y).2.2
      have g3 : 1 = (b ^ (1 / 3 : ℝ)) ^ 2 * b ^ (-(2 / 3) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        norm_num
      rw [g3]; gcongr
    refine (Finset.sum_le_sum fun y _ => g1 y).trans ?_
    rw [← Finset.mul_sum, hm, mul_pow]; gcongr
  have hpm : tubeMass n 0 p₀ ≤ 1 ^ 2 := by rw [root_mass_read, hp0, hp.unit]; norm_num
  have hBk : tubeB (tubeRead n 0 ω) ≤ k ^ 2 := by
    refine hg.size.trans ?_
    nlinarith only [le_abs_self C₀, abs_nonneg C₀, hk4, hk8]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.log k ^ 2 / x := ⟨_, rfl⟩
  have hε1 : 100 * G ^ 3 * ε ≤ 1 / 2 := by rw [hε, hx]; exact hsmall k hk3
  have hlε : Real.log k / x ≤ ε := by
    rw [hε]; gcongr; exact le_self_pow₀ hL1 (by norm_num)
  have hxε : 1 / x ≤ ε := le_trans (by gcongr) hlε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hG3 : G ≤ G ^ 3 := le_self_pow₀ hG1 (by norm_num)
  have hG2 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG20 : G ≤ G ^ 2 := le_self_pow₀ hG1 (by norm_num)
  have hXb : b * tubeNorm (tubeX (tubeSize A k) k μ (tubeRead n 0 ω)) ≤ G * ε := by
    calc _ ≤ x ^ 3 * (G * (Real.log k / x ^ 4)) := by
          refine mul_le_mul hbx (hg.norm.trans ?_) (norm_nonneg _) (by positivity)
          rw [hxs]; gcongr
      _ = G * (Real.log k / x) := by field_simp
      _ ≤ _ := by gcongr
  have hXs : b * tubeNorm (tubeX (tubeSize A k) k μ (tubeRead n 0 ω)) ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hG3 hε0.le
    exact hXb.trans (by linarith only [h1, hε1])
  have hYW := hr lam k μ μ m 1 n hlam hb1 s2 hk2 s3 s4 s5 (by rw [sub_self, abs_zero]; positivity)
    (s6.trans (by gcongr; exact min_le_left _ _)) hm0 zero_le_one 0 ω w p₀ hBk hXs heq hwm hpm
  have hlo := (hl lam k μ 1 n hlam hb1 s2 hk1 s3 (by
    rw [abs_le]; constructor <;> linarith only [s4, s5, sq_nonneg k]) zero_le_one 0 ω w p₀ hBk heq
    (hwm.trans (by gcongr)) hpm).2
  set N := tubeSize A k with hNdef
  set V := tubeRead n 0 ω with hV
  set f := tubeCutHat n (3 / 16) 0 w with hf
  set y := tubeCut N f with hy
  set ph := tubeHat p with hph
  set z := tubeCut N ph with hz
  set v := tubeImage N V ph with hv
  set q : Site n → ℂ := fun r => if |gridSymbol r - μ| ≤ k then 0 else
    -((b / (gridSymbol r - μ) : ℝ) : ℂ) * v r with hqd
  set vb : Site n → ℂ := fun r => if |gridSymbol r - μ| ≤ k then v r else 0 with hvb
  have hyy : tubeCut N y = y := by funext r; simp only [hy, tubeCut]; split_ifs <;> rfl
  have hzz : tubeCut N z = z := by funext r; simp only [hz, tubeCut]; split_ifs <;> rfl
  have hqq : tubeCut N q = q := by
    funext r; simp only [hqd, hv, tubeCut, tubeImage]; split_ifs <;> simp
  have hζζ : tubeCut N (z + q) = z + q := by
    conv_rhs => rw [← hzz, ← hqq]
    funext r; simp only [tubeCut, Pi.add_apply]; split_ifs <;> simp
  have hsol := hlo (z + q) hζζ
  -- the packet under the cutoff and its commutator
  have hcut : tubeCutHat n (3 / 16) 0 p₀ = ph := by
    have hfix : (fun r => (tubeChi (3 / 16) r : ℂ) * p r) = p := by
      funext r
      by_cases h0 : p r = 0
      · simp [h0]
      · have := (hw1 0 (Or.inl rfl) r h0).2
        rw [add_zero] at this; rw [this]; simp
    rw [tubeCutHat, hp0, hph, hfix]
  rw [hcut] at hsol
  set K := tubeHat (tubeComm (tubeChi (3 / 16)) fun r => (tubeChi (1 / 16) r : ℂ) *
    tubeRead n 0 w r) with hK
  have hKp : star ph ⬝ᵥ K = 0 := by
    rw [hK, root_dot_hat, hph, (tubeHat_inv p).1]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h0 : p r = 0
    · simp [h0]
    have e0 := (hw1 0 (Or.inl rfl) r h0).2
    have e1 := (hw1 (1, 0) (by simp) r h0).2
    have e2 := (hw1 (-(1, 0)) (by simp) r h0).2
    have e3 := (hw1 (0, 1) (by simp) r h0).2
    have e4 := (hw1 (-(0, 1)) (by simp) r h0).2
    rw [add_zero] at e0
    rw [← sub_eq_add_neg] at e2 e4
    simp only [tubeComm, gridLap, nbrSum, e0, e1, e2, e3, e4]
    simp
  have hKn : ∀ ζ : Site n → ℂ, ‖star ζ ⬝ᵥ K‖ ≤ Cc * tubeSob 1 ζ * m := by
    intro ζ
    refine (hcm n _ _).trans ?_
    have := root_sob_nonneg 1 ζ
    gcongr
    refine Real.sqrt_le_iff.2 ⟨hm0, le_trans (le_of_eq ?_)
      ((root_cut_mass hn32 (1 / 16) 0 w).trans hwm)⟩
    rw [tubeCutHat, (tubeHat_inv _).2.2]
  -- norms
  have hfm : tubeSob 0 f ≤ m :=
    abs_le_of_sq_le_sq' ((root_sob_zero f).trans_le ((root_cut_mass hn32 _ 0 w).trans hwm)) hm0 |>.2
  have hym : tubeSob 0 y ≤ m := by
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => ?_)) hfm
    rw [Real.rpow_zero, one_mul, one_mul]
    simp only [hy, tubeCut]; split_ifs
    · rfl
    · simp
  have hph0 : tubeSob 0 ph = 1 := by
    rw [tubeSob]; simp only [Real.rpow_zero, one_mul]
    rw [(tubeHat_inv p).2.2, hp.unit, Real.sqrt_one]
  have hz1 : tubeSob 1 z ≤ G * k := by
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => ?_))
      (hp.smooth.trans (by gcongr))
    have := root_freq_nonneg r
    gcongr
    simp only [hz, tubeCut]; split_ifs
    · rfl
    · simp
  have hz0 : tubeSob 0 z ≤ 1 := by
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => ?_)) hph0.le
    rw [Real.rpow_zero, one_mul, one_mul]
    simp only [hz, tubeCut]; split_ifs
    · rfl
    · simp
  have hk10 : (k ^ 10)⁻¹ ≤ (k ^ 3)⁻¹ * ε := by
    have g1 : k⁻¹ ≤ 1 / x := by
      rw [one_div]; refine inv_anti₀ hx0 ?_
      rw [hxk]; exact le_self_pow₀ hx1 (by norm_num)
    calc (k ^ 10)⁻¹ ≤ (k ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hkone (by norm_num))
      _ = (k ^ 3)⁻¹ * k⁻¹ := by rw [← mul_inv, ← pow_succ]
      _ ≤ _ := by gcongr; exact g1.trans hxε
  have hk3ε : (k ^ 3)⁻¹ * ε ≤ ε := by
    refine mul_le_of_le_one_left hε0.le (inv_le_one_of_one_le₀ (one_le_pow₀ hkone))
  have ht2 : tubeSob 2 (ph - z) ≤ (k ^ 3)⁻¹ * ε := hp.tail.trans hk10
  have ht1 : tubeSob 1 (ph - z) ≤ ε := (root_sob_mono (by norm_num) _).trans (ht2.trans hk3ε)
  have ht0 : tubeSob 0 (ph - z) ≤ ε := (root_sob_mono (by norm_num) _).trans (ht2.trans hk3ε)
  have hq0 : tubeSob 0 q ≤ G * ε := by
    refine c2.trans ?_
    calc _ ≤ G * (x ^ 3 / x ^ 4) := by rw [hxs]; gcongr
      _ = G * (1 / x) := by field_simp
      _ ≤ _ := by gcongr
  have hq1 : tubeSob 1 q ≤ G * x ^ 7 := by
    refine c4.trans ?_
    calc _ ≤ G * (x ^ 3 * x ^ 4) := by rw [hxs]; gcongr
      _ = _ := by ring
  -- the four parts of the pairing
  have hW : ∀ r : Site n, 0 < tubeWt k μ r := fun r => by unfold tubeWt; positivity
  have e1 : tubeImage N V z = v := by
    funext r; simp only [hv, tubeImage]; rw [hzz]
  have hsplit := root_tube_split (μ := μ) (b := b) hk0 V hyy hzz hqq e1 hqd hvb
  have hP2 : ‖(b ^ 2 : ℂ) * ∑ r, star ((z + q) r) * (tubeDiag N r : ℂ) * y r‖ ≤ 3 * G ^ 2 * ε := by
    have g0 : tubeSob 0 (z + q) ≤ 2 := by
      refine (root_sob_add _ _ _).trans ?_
      have h1 := mul_le_mul_of_nonneg_right hG3 hε0.le
      linarith only [h1, hε1, hz0, hq0]
    have g1 : ∀ r : Site n, lattice_shell r < N → 0 ≤ tubeDiag N r ∧
        tubeDiag N r ≤ G * Real.log k := by
      intro r hr0
      obtain ⟨d1, d2⟩ := hd n N r hr0
      have g2 : Real.log (2 * N) ≤ (A + 2) * Real.log k := by
        have g3 : (N : ℝ) ≤ 2 * k ^ A := root_size_le hkone
        have g4 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hr0
        calc Real.log (2 * N) ≤ Real.log (k ^ (A + 2)) := by
              refine Real.log_le_log (by positivity) ?_
              have h4 : 4 ≤ k ^ 2 := by nlinarith only [hk8]
              have h5 := mul_le_mul_of_nonneg_left h4 (pow_pos hk0 A).le
              rw [pow_add]; linarith only [h5, g3]
          _ = _ := by rw [Real.log_pow]; push_cast; ring
      refine ⟨d1, ?_⟩
      calc tubeDiag N r ≤ Cd * ((A + 2) * Real.log k) := d2.trans (by gcongr)
        _ = Cd * (A + 2) * Real.log k := by ring
        _ ≤ _ := by gcongr
    have hGl : 0 ≤ G * Real.log k := mul_nonneg (by linarith) (by linarith)
    refine (root_pair_diag hGl (z + q) y hyy g1).trans ?_
    have g5 : tubeSob 0 (z + q) * tubeSob 0 y ≤ 2 * m :=
      mul_le_mul g0 hym (root_sob_nonneg _ _) (by norm_num)
    have g7 : 0 ≤ tubeSob 0 (z + q) * tubeSob 0 y
      := mul_nonneg (root_sob_nonneg _ _) (root_sob_nonneg _ _)
    calc _ ≤ (x ^ 3) ^ 2 * (G * Real.log k * (2 * m)) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith only [hb1]) hbx 2)
            (mul_le_mul_of_nonneg_left g5 hGl) (mul_nonneg hGl g7) (by positivity)
      _ = 2 * G * (Real.log k / x) * (1 / L) := by rw [hmx]; field_simp
      _ ≤ 2 * G ^ 2 * ε * 1 := by
          gcongr
          rw [div_le_one hL0]; linarith
      _ ≤ _ := by linarith only [mul_pos (pow_pos (by linarith only [hG1] : 0 < G) 2) hε0]
  have hP3 : ‖(b : ℂ) * star vb ⬝ᵥ y‖ ≤ G / L := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ x ^ 3 * (G * x ^ 4 * m) := by
          have g1 : tubeSob 0 vb ≤ G * x ^ 4 := c1.trans (by rw [hxs]; gcongr)
          refine mul_le_mul hbx ((root_dot_le _ _).trans ?_) (norm_nonneg _) (by positivity)
          exact mul_le_mul g1 hym (root_sob_nonneg _ _) (by positivity)
      _ = _ := by rw [hmx]; field_simp
  have hP4 : ‖(b : ℂ) * star (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * q r) ⬝ᵥ
        (tubeX N k μ V).mulVec fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * y r‖ ≤
      2 * G ^ 3 * ε := by
    have g1 : Real.sqrt (∑ r, tubeWt k μ r * ‖q r‖ ^ 2) ≤ G * x ^ 3 * Real.log k := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, c3.trans ?_⟩
      rw [mul_pow]
      have : Real.log k ≤ Real.log k ^ 2 := le_self_pow₀ hL1 (by norm_num)
      rw [mul_pow (G * x ^ 3), mul_pow G]
      gcongr
    have g2 : Real.sqrt (∑ r, tubeWt k μ r * ‖y r‖ ^ 2) ≤ 2 * G * (x ^ 3)⁻¹ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hYW.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
      rw [hxs, hmx]
      have h1 : x ^ 4 * (L * x ^ 7)⁻¹ ≤ (x ^ 3)⁻¹ := by
        have : x ^ 4 * (L * x ^ 7)⁻¹ = (x ^ 3)⁻¹ * L⁻¹ := by field_simp
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      have h2 : 1 / x ^ 4 ≤ (x ^ 3)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
      calc Cr * (x ^ 4 * (L * x ^ 7)⁻¹ + 1 / x ^ 4) ≤ G * ((x ^ 3)⁻¹ + (x ^ 3)⁻¹) := by gcongr
        _ = _ := by ring
    have g4 : 0 ≤ tubeNorm (tubeX N k μ V) := norm_nonneg _
    have g5 : b * tubeNorm (tubeX N k μ V) ≤ G * (Real.log k / x) := by
      calc _ ≤ x ^ 3 * (G * (Real.log k / x ^ 4)) := by
            refine mul_le_mul hbx (hg.norm.trans ?_) g4 (by positivity)
            rw [hxs]; gcongr
        _ = G * (Real.log k / x) := by field_simp
    refine (root_pair_pot hk0 (by linarith) V q y).trans ?_
    calc _ ≤ G * (Real.log k / x) * (G * x ^ 3 * Real.log k) * (2 * G * (x ^ 3)⁻¹) := by gcongr
      _ = _ := by rw [hε]; field_simp
  have hP1 : ‖∑ r, star (z r) * ((gridSymbol r - μ : ℝ) : ℂ) * y r‖ ≤ G / L + ε := by
    have e1 : ∑ r, star (z r) * ((gridSymbol r - μ : ℝ) : ℂ) * y r =
        (∑ r, star (ph r) * ((gridSymbol r - μ : ℝ) : ℂ) * f r) -
        ∑ r, star ((ph - z) r) * ((gridSymbol r - μ : ℝ) : ℂ) * f r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Pi.sub_apply, hz, hy, tubeCut]
      split_ifs
      · simp
      · simp
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · -- on the rectangle, where the weights are one
      have hdisp : ∑ r, ‖gridLap p r - μ * p r‖ ^ 2 ≤ (G * k) ^ 2 := hp.disp.trans (by
        rw [mul_pow, mul_pow]
        have : C ^ 2 ≤ G ^ 2 := by
          rw [← sq_abs C]; gcongr; rw [hG]; linarith [abs_nonneg C₀]
        gcongr)
      refine (root_pair_rect hn32 w (fun e he r h0 => (hw1 e he r h0).1) (fun r => (hwt r).1) hdisp
        (by positivity) hcon (by positivity)).trans (le_of_eq ?_)
      field_simp
    · refine (root_pair_tail hkone (le_trans (by positivity) s4) s5 (ph - z) f).trans ?_
      calc _ ≤ 42 * k ^ 2 * ((k ^ 10)⁻¹ * 1) := by
            gcongr
            · exact root_sob_nonneg _ _
            · exact hp.tail
            · exact hfm.trans hm1
        _ = 42 * (k ^ 8)⁻¹ := by field_simp
        _ ≤ k ^ 2 * (k ^ 8)⁻¹ := by gcongr; nlinarith only [hk8]
        _ = (k ^ 3)⁻¹ * (k ^ 3)⁻¹ := by field_simp
        _ ≤ 1 * k⁻¹ := by
            gcongr
            · exact inv_le_one_of_one_le₀ (one_le_pow₀ hkone)
            · exact le_self_pow₀ hkone (by norm_num)
        _ ≤ 1 / x := by
            rw [one_mul, one_div]; refine inv_anti₀ hx0 ?_
            rw [hxk]; exact le_self_pow₀ hx1 (by norm_num)
        _ ≤ ε := hxε
  -- the source
  have hS : star (z + q) ⬝ᵥ ph = 1 - star (ph - z) ⬝ᵥ ph + star q ⬝ᵥ ph := by
    have : star ph ⬝ᵥ ph = 1 := by
      have g1 : star ph ⬝ᵥ ph = ((∑ r, ‖ph r‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [g1, (tubeHat_inv p).2.2, hp.unit]; simp
    rw [star_sub, sub_dotProduct, this, star_add, add_dotProduct]; ring
  have hKs : star (z + q) ⬝ᵥ K = star q ⬝ᵥ K - star (ph - z) ⬝ᵥ K := by
    rw [star_sub, sub_dotProduct, hKp, star_add, add_dotProduct]; ring
  have t1 : ‖star (ph - z) ⬝ᵥ ph‖ ≤ ε := (root_dot_le _ _).trans (by rw [hph0, mul_one]; exact ht0)
  have t2 : ‖star q ⬝ᵥ ph‖ ≤ G * ε := (root_dot_le _ _).trans (by rw [hph0, mul_one]; exact hq0)
  have t3 : ‖star q ⬝ᵥ K‖ ≤ G ^ 2 / L := by
    refine (hKn q).trans ?_
    have := root_sob_nonneg 1 q
    calc _ ≤ G * (G * x ^ 7) * m := by gcongr
      _ = _ := by rw [hmx]; field_simp
  have t4 : ‖star (ph - z) ⬝ᵥ K‖ ≤ G * ε := by
    refine (hKn _).trans ?_
    have := root_sob_nonneg 1 (ph - z)
    calc _ ≤ G * ε * 1 := by gcongr
      _ = _ := by ring
  have t5 : 1 * (k ^ 10)⁻¹ * tubeSob 1 (z + q) ≤ 2 * G * ε := by
    have g1 : tubeSob 1 (z + q) ≤ 2 * G * k := by
      refine (root_sob_add _ _ _).trans ?_
      have : x ^ 7 ≤ k := by rw [hxk]; exact pow_le_pow_right₀ hx1 (by norm_num)
      have : G * x ^ 7 ≤ G * k := by gcongr
      linarith
    have := root_sob_nonneg 1 (z + q)
    calc _ ≤ 1 * ((k ^ 3)⁻¹ * ε) * (2 * G * k) := by gcongr
      _ = 2 * G * ε * (k ^ 2)⁻¹ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hkone))
  rw [hsplit, dotProduct_add, hS, hKs] at hsol
  set a1 := ∑ r, star (z r) * ((gridSymbol r - μ : ℝ) : ℂ) * y r
  set a2 := (b ^ 2 : ℂ) * ∑ r, star ((z + q) r) * (tubeDiag N r : ℂ) * y r
  set a3 := (b : ℂ) * star vb ⬝ᵥ y
  set a4 := (b : ℂ) * star (fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * q r) ⬝ᵥ
        (tubeX N k μ V).mulVec fun r => ((Real.sqrt (tubeWt k μ r) : ℝ) : ℂ) * y r
  set b1 := star (ph - z) ⬝ᵥ ph
  set b2 := star q ⬝ᵥ ph
  set b3 := star q ⬝ᵥ K
  set b4 := star (ph - z) ⬝ᵥ K
  have hone : (1 : ℝ) ≤ ‖a1 + a2 + a3 + a4 - (1 - b1 + b2 + (b3 - b4))‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ +
      ‖a4‖ + ‖b1‖ + ‖b2‖ + ‖b3‖ + ‖b4‖ := by
    have e : (1 : ℂ) = -(a1 + a2 + a3 + a4 - (1 - b1 + b2 + (b3 - b4))) + a1 + a2 + a3 + a4 + b1 -
        b2 - b3 + b4 := by ring
    have h1 : (1 : ℝ) = ‖-(a1 + a2 + a3 + a4 - (1 - b1 + b2 + (b3 - b4))) + a1 + a2 + a3 + a4 +
        b1 - b2 - b3 + b4‖ := by rw [← e, norm_one]
    rw [← norm_neg (a1 + a2 + a3 + a4 - (1 - b1 + b2 + (b3 - b4)))]
    calc (1 : ℝ) = _ := h1
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) _)) _)) _)) _)
  have hGL : G / L ≤ 1 / 8 := by
    rw [hL, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hG1]
  have hGL2 : G ^ 2 / L = 1 / 8 := by rw [hL]; field_simp
  have f1 : G * ε ≤ G ^ 3 * ε := by gcongr
  have f2 : G ^ 2 * ε ≤ G ^ 3 * ε := by gcongr
  have f3 : ε ≤ G * ε := le_mul_of_one_le_left hε0.le hG1
  linarith

/-! ### The good event of the residual field, §73.3 [tube:level] -/

/-- A range of the sides between the edges passes to the exponent `1` and to a smaller
threshold, §73.3 [tube:level]. -/
private theorem root_range_one {lam ds u₀ u₁ u : ℝ} {n : ℕ} (h : TubeRange ds u₀ lam u n)
    (hd : ds ≤ 1)
    (hu : u₁ ≤ u₀) : TubeRange 1 u₁ lam u n where
  lam_pos := h.lam_pos
  u_ge := hu.trans h.u_ge
  u_le := h.u_le
  b_ge := h.b_ge
  b_le := h.b_le.trans (by gcongr)

/-- The variable `B` under a translation of norm at most `m`, by `m` unit steps, §73.3
[tube:level]. -/
private theorem root_B_iter {C : ℝ} (hC : 1 ≤ C) (h : ∀ (n : ℕ) [NeZero n] (V δ : Site n → ℝ),
    ∑ x, δ x ^ 2 ≤ 1 → tubeB (fun x => V x + δ x) ≤ C * tubeB V) {n : ℕ} [NeZero n] {m : ℕ}
    (hm : 1 ≤ m) (V δ : Site n → ℝ) (hδ : ∑ x, δ x ^ 2 ≤ (m : ℝ) ^ 2) :
    tubeB (fun x => V x + δ x) ≤ C ^ m * tubeB V := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∑ x, (δ x / m) ^ 2 ≤ 1 := by
    simp only [div_pow, ← Finset.sum_div]
    rw [div_le_one (by positivity)]; exact hδ
  have h2 : ∀ j : ℕ, tubeB (fun x => V x + j * (δ x / m)) ≤ C ^ j * tubeB V := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 := h n (fun x => V x + j * (δ x / m)) (fun x => δ x / m) h1
      have h4 : (fun x => V x + ((j + 1 : ℕ) : ℝ) * (δ x / m)) =
          fun x => V x + j * (δ x / m) + δ x / m := by
        funext x; push_cast; ring
      rw [h4]
      refine h3.trans ?_
      calc _ ≤ C * (C ^ j * tubeB V) := by gcongr
        _ = _ := by ring
  have h5 := h2 m
  have h6 : (fun x => V x + (m : ℝ) * (δ x / m)) = fun x => V x + δ x := by
    funext x; field_simp
  rwa [h6] at h5

/-- The weight of `tubeFluct` is at most `8/k`, §73.3 [tube:level]. -/
private theorem root_fluct_weight {k μ a : ℝ} (hk : 3 ≤ k) (hμ : μ ≤ 2 * k ^ 2) (ha : 0 ≤ a) :
    0 ≤ (if |a - μ| ≤ k then k⁻¹ else
      (k + (k + |a - μ|) / Real.log k + (1 + a) / k) / (a - μ) ^ 2) ∧
    (if |a - μ| ≤ k then k⁻¹ else
      (k + (k + |a - μ|) / Real.log k + (1 + a) / k) / (a - μ) ^ 2) ≤ 8 / k := by
  have hk0 : 0 < k := by linarith
  have hl : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    rw [inv_eq_one_div]; gcongr; norm_num
  · have hd : k < |a - μ| := not_le.1 h
    obtain ⟨d, hdd⟩ : ∃ d, d = |a - μ| := ⟨_, rfl⟩
    rw [← sq_abs (a - μ), ← hdd]
    rw [← hdd] at hd
    have hd0 : 0 < d := by linarith
    refine ⟨by positivity, ?_⟩
    have h1 : (k + d) / Real.log k ≤ 2 * d := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : a ≤ 2 * k ^ 2 + d := by have := le_abs_self (a - μ); rw [← hdd] at this; linarith
    have h3 : (1 + a) / k ≤ 2 * k + 2 * d := by
      rw [div_le_iff₀ hk0]; nlinarith
    rw [div_le_div_iff₀ (by positivity) hk0]
    have h4 : k + (k + d) / Real.log k + (1 + a) / k ≤ 7 * d := by linarith
    calc _ ≤ 7 * d * k := by gcongr
      _ ≤ 8 * d ^ 2 := by nlinarith

/-- The four norms for a sum of two arrays, the second of which is bounded by `s / n`,
§73.3 [tube:level]. -/
private theorem root_fluct_add {N : ℕ} {k μ s : ℝ}
    (hk : 3 ≤ k) (hμ : μ ≤ 2 * k ^ 2) (V δ : Site n → ℝ) (hδ : ∀ x, |n * δ x| ≤ s)
    (z : Site n → ℂ) (hz : ∑ p, ‖z p‖ ^ 2 ≤ 1) :
    tubeFluct N k μ (fun x => V x + δ x) z ≤ 2 * tubeFluct N k μ V z + 16 * s ^ 2 / k := by
  have hk0 : 0 < k := by linarith
  have hg0 : ∀ p : Site n, 0 ≤ gridSymbol p := fun p => by
    have := (gridSymbol_bounds p).1; have := root_freq_nonneg p; linarith
  have h1 : ∀ p, tubeImage N (fun x => V x + δ x) z p = tubeImage N V z p + tubeImage N δ z p := by
    intro p
    simp only [tubeImage]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [root_xi_add]; ring
    · simp
  have h2 : ∑ p, ‖tubeImage N δ z p‖ ^ 2 ≤ s ^ 2 := by
    let c := tubeInv (tubeCut N z)
    have e1 : ∀ p, ‖tubeImage N δ z p‖ ^ 2 ≤
        ‖tubeHat (fun x => ((-(n * δ x) : ℝ) : ℂ) * c x) p‖ ^ 2 := fun p => by
      rw [tubeHat_mul]
      simp only [c, (tubeHat_inv (tubeCut N z)).2.1, tubeImage]
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    refine (Finset.sum_le_sum fun p _ => e1 p).trans ?_
    rw [(tubeHat_inv _).2.2]
    have e2 : ∑ x, ‖c x‖ ^ 2 ≤ 1 := by
      have := (tubeHat_inv c).2.2
      simp only [c, (tubeHat_inv (tubeCut N z)).2.1] at this
      rw [← this]
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) hz
      simp only [tubeCut]; split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    calc _ ≤ ∑ x, s ^ 2 * ‖c x‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg]
          have := hδ x; gcongr
      _ = s ^ 2 * ∑ x, ‖c x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ s ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have h3 : ∀ p : Site n, ‖tubeImage N (fun x => V x + δ x) z p‖ ^ 2 ≤
      2 * ‖tubeImage N V z p‖ ^ 2 + 2 * ‖tubeImage N δ z p‖ ^ 2 := fun p => by
    rw [h1]
    have := norm_add_le (tubeImage N V z p) (tubeImage N δ z p)
    nlinarith [norm_nonneg (tubeImage N V z p + tubeImage N δ z p),
      sq_nonneg (‖tubeImage N V z p‖ - ‖tubeImage N δ z p‖)]
  have h4 := fun p : Site n => root_fluct_weight hk hμ (hg0 p)
  unfold tubeFluct tubeWt
  calc _ ≤ ∑ p : Site n, (2 * (‖tubeImage N V z p‖ ^ 2 * (if |gridSymbol p - μ| ≤ k then k⁻¹ else
          (k + (k + |gridSymbol p - μ|) / Real.log k + (1 + gridSymbol p) / k) /
            (gridSymbol p - μ) ^ 2)) + 2 * (‖tubeImage N δ z p‖ ^ 2 * (8 / k))) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h5 := mul_le_mul_of_nonneg_right (h3 p) (h4 p).1
        have h6 := mul_le_mul_of_nonneg_left (h4 p).2 (sq_nonneg ‖tubeImage N δ z p‖)
        linarith
    _ = 2 * (∑ p : Site n, ‖tubeImage N V z p‖ ^ 2 * (if |gridSymbol p - μ| ≤ k then k⁻¹ else
          (k + (k + |gridSymbol p - μ|) / Real.log k + (1 + gridSymbol p) / k) /
            (gridSymbol p - μ) ^ 2)) + 16 / k * ∑ p : Site n, ‖tubeImage N δ z p‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := by
        have : 16 / k * ∑ p : Site n, ‖tubeImage N δ z p‖ ^ 2 ≤ 16 / k * s ^ 2 := by gcongr
        have e : 16 * s ^ 2 / k = 16 / k * s ^ 2 := by ring
        rw [e]; linarith

/-- The good event passes from an array to its component orthogonal to the weights, with
another constant, §73.3 [tube:level]. Order: `C₀`; the constants of the shift, of the norm and
of the weights; `C₁`; `u₀`. -/
private theorem root_good_move (A : ℕ) (C₀ : ℝ) : ∃ C₁ u₀ : ℝ, 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
      0 < ∑ y : Site n, tubeWeight lam n y ^ 2 ∧
      ∀ (p : Site n → ℂ) (V : Site n → ℝ), ∑ y, ‖p y‖ ^ 2 = 1 → TubeGood A C₀ lam u p V →
        TubeGood A C₁ lam u p fun y => V y + -((∑ y, tubeWeight lam n y * V y) /
          ∑ y : Site n, tubeWeight lam n y ^ 2) * tubeWeight lam n y := by
  obtain ⟨CB, hCB, hBs⟩ := tubeB_shift
  obtain ⟨Cl, k₁, hCl, hk₁, hli⟩ := tubeNorm_lipschitz A (c₁ := 1 / 2) (C₁ := 2) (by norm_num)
  obtain ⟨c, _, u₂, hc, _, hu₂, hwt⟩ := tubeWeight_facts
  obtain ⟨u₁, hu₁, hs⟩ := tube_scales A (max k₁ 3) one_pos
  obtain ⟨u₃, hu₃, -, hside⟩ := tubeSide_range one_pos 1
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌈|C₀|⌉₊ + 1 := ⟨_, rfl⟩
  have hm : |C₀| ≤ m := by rw [hmd]; push_cast; linarith [Nat.le_ceil |C₀|]
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = CB ^ m * |C₀| + |C₀| * (1 + Cl) + 2 * |C₀| + 16 * C₀ ^ 2 / c :=
    ⟨_, rfl⟩
  have q1 : 0 ≤ CB ^ m * |C₀| := by positivity
  have q2 : 0 ≤ |C₀| * (1 + Cl) := by positivity
  have q3 : 0 ≤ 16 * C₀ ^ 2 / c := by positivity
  have q4 := abs_nonneg C₀
  refine ⟨C₁, max u₁ (max u₂ u₃), lt_max_of_lt_left hu₁, fun lam u n _ hR hn => ?_⟩
  have hge : ∀ v, v ≤ max u₁ (max u₂ u₃) → TubeRange 1 v lam u n := fun v hv =>
    ⟨hR.lam_pos, hv.trans hR.u_ge, hR.u_le, hR.b_ge, hR.b_le⟩
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := hs lam u n (hge _ (le_max_left _ _))
  obtain ⟨w1, w2, -⟩ := hwt lam u n (hge _ ((le_max_left _ _).trans (le_max_right _ _))) hn
  have hu3 : u₃ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hR.u_ge
  obtain ⟨-, -, hb3⟩ := hside lam u hR.lam_pos hu3 hR.u_le
  rw [← hn] at hb3
  have hu1 : 1 < u := hu₃.trans_le hu3
  have hb1 := hR.b_ge
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨b, hbd⟩ : ∃ b, b = lam * n := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = tubeFreq lam n u := ⟨_, rfl⟩
  have hkb : k = b * Real.sqrt u := by rw [hkd, tubeFreq, hbd]
  rw [← hbd] at hb3 hb1 w2
  rw [← hkd] at s1 s2 s3 s4 s5
  have hk3 : 3 ≤ k := (le_max_right _ _).trans s1
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ y : Site n, tubeWeight lam n y ^ 2 := ⟨_, rfl⟩
  rw [← hT] at w2 ⊢
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) w2
  refine ⟨hT0, fun p V hp hg => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y, tubeWeight lam n y * V y := ⟨_, rfl⟩
  rw [← hS]
  have hST : S ^ 2 ≤ C₀ ^ 2 * T := by rw [hS, hT]; exact hg.shift
  set δ : Site n → ℝ := fun y => -(S / T) * tubeWeight lam n y with hδ
  have hδ2 : ∑ y, δ y ^ 2 ≤ C₀ ^ 2 := by
    have : ∑ y, δ y ^ 2 = S ^ 2 / T := by
      simp only [hδ, mul_pow, ← Finset.mul_sum, ← hT]; field_simp
    rw [this, div_le_iff₀ hT0]; exact hST
  have hl1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  constructor
  · refine (root_B_iter hCB hBs (m := m) (by omega) V δ (hδ2.trans ?_)).trans ?_
    · rw [← sq_abs C₀]; gcongr
    · have h1 : tubeB V ≤ |C₀| := hg.size.trans (le_abs_self _)
      have h2 : CB ^ m * tubeB V ≤ CB ^ m * |C₀| := by gcongr
      rw [hC₁]; linarith
  · have : ∑ y, tubeWeight lam n y * (V y + δ y) = 0 := by
      have e : ∀ y, tubeWeight lam n y * (V y + δ y) =
          tubeWeight lam n y * V y - S / T * tubeWeight lam n y ^ 2 := fun y => by
        simp only [hδ]; ring
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS,
        ← hT]
      field_simp; ring
    rw [this, zero_pow two_ne_zero]; positivity
  · rw [← hkd]
    have h1 := (abs_le.1 (hli n k (tubeMu n lam u) ((le_max_left _ _).trans s1) s3
      (by linarith) s5 (fun y => V y + δ y) V)).2
    have h2 : Real.sqrt (∑ x, (V x + δ x - V x) ^ 2) ≤ |C₀| := by
      simp only [add_sub_cancel_left]
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hδ2
    have h3 : k ^ (-(3 / 4) : ℝ) ≤ Real.log k / Real.sqrt k := by
      calc k ^ (-(3 / 4) : ℝ) ≤ k ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 / Real.sqrt k := by rw [Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
        _ ≤ _ := by gcongr
    have h4 := hg.norm
    rw [← hkd] at h4
    have h5 : Cl * k ^ (-(3 / 4) : ℝ) * Real.sqrt (∑ x, (V x + δ x - V x) ^ 2) ≤
        Cl * (Real.log k / Real.sqrt k) * |C₀| := by gcongr
    have h6 : 0 ≤ Real.log k / Real.sqrt k := by positivity
    have h7 : C₀ * (Real.log k / Real.sqrt k) ≤ |C₀| * (Real.log k / Real.sqrt k) := by
      gcongr; exact le_abs_self _
    calc _ ≤ |C₀| * (1 + Cl) * (Real.log k / Real.sqrt k) := by linarith
      _ ≤ _ := by gcongr; rw [hC₁]; linarith
  · rw [← hkd]
    have hz : ∑ q, ‖tubeHat p q‖ ^ 2 ≤ 1 := by rw [(tubeHat_inv p).2.2, hp]
    have h1 : ∀ x, |n * δ x| ≤ n * |S| / T := fun x => by
      simp only [hδ]
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hn0, abs_of_pos hT0,
        abs_of_pos (w1 x).1]
      have := (w1 x).2.1
      calc _ ≤ n * (|S| / T * 1) := by gcongr
        _ = _ := by ring
    refine (root_fluct_add hk3 s5 V δ h1 (tubeHat p) hz).trans ?_
    have h2 := hg.fluct
    rw [← hkd] at h2
    have hbk : b ^ (4 / 3 : ℝ) ≤ k := by
      calc b ^ (4 / 3 : ℝ) = b * b ^ (1 / 3 : ℝ) := by
            rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hb0, Real.rpow_one]
        _ ≤ b * (u ^ (3 / 10 : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
        _ = b * u ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ b * u ^ (1 / 2 : ℝ) := by
            gcongr
            · exact hu1.le
            · norm_num
        _ = k := by rw [hkb, Real.sqrt_eq_rpow]
    have h3 : (n * |S| / T) ^ 2 ≤ C₀ ^ 2 / c * k := by
      have e1 : n ^ 2 / T ≤ b ^ (4 / 3 : ℝ) / c := by
        rw [div_le_div_iff₀ hT0 hc]
        have e2 : b ^ (4 / 3 : ℝ) * b ^ (-(4 / 3) : ℝ) = 1 := by
          rw [← Real.rpow_add hb0]; norm_num
        calc (n : ℝ) ^ 2 * c = b ^ (4 / 3 : ℝ) * (c * (n ^ 2 * b ^ (-(4 / 3) : ℝ))) := by
              linear_combination (-(n : ℝ) ^ 2 * c) * e2
          _ ≤ _ := by gcongr
      calc _ = n ^ 2 / T * (S ^ 2 / T) := by rw [div_pow, mul_pow, sq_abs]; field_simp
        _ ≤ b ^ (4 / 3 : ℝ) / c * C₀ ^ 2 := by
            gcongr
            rw [div_le_iff₀ hT0]; exact hST
        _ ≤ k / c * C₀ ^ 2 := by gcongr
        _ = _ := by ring
    have h4 : 16 * (n * |S| / T) ^ 2 / k ≤ 16 * C₀ ^ 2 / c := by
      rw [div_le_iff₀ hk0]
      calc _ ≤ 16 * (C₀ ^ 2 / c * k) := by gcongr
        _ = _ := by ring
    have := le_abs_self C₀
    rw [hC₁]; linarith

/-! ### The equation on the square, §73.3 [tube:level] -/

/-- A self-adjoint matrix whose eigenvalues have modulus larger than `R` is solvable with
the bound `1/R`, §73.3 [tube:level]. -/
private theorem root_herm_solve {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℂ}
    (hS : S.IsHermitian) {R : ℝ} (hR : 0 < R) (h : ∀ i, R < |hS.eigenvalues i|) (g : m → ℂ) :
    ∃ f : m → ℂ, S.mulVec f = g ∧ ∑ i, ‖f i‖ ^ 2 ≤ R⁻¹ ^ 2 * ∑ i, ‖g i‖ ^ 2 := by
  let v := hS.eigenvectorBasis
  let G : EuclideanSpace ℂ m := WithLp.toLp 2 g
  let F : EuclideanSpace ℂ m := ∑ i, (((hS.eigenvalues i)⁻¹ : ℝ) : ℂ) • inner ℂ (v i) G • v i
  have hne : ∀ i, hS.eigenvalues i ≠ 0 := fun i h0 => by
    have := h i; rw [h0, abs_zero] at this; linarith
  refine ⟨⇑F, ?_, ?_⟩
  · have h1 : ⇑F = ∑ i, (((hS.eigenvalues i)⁻¹ : ℝ) : ℂ) • inner ℂ (v i) G • ⇑(v i) := by
      funext x; simp [F, Finset.sum_apply]
    rw [h1, Matrix.mulVec_sum]
    have h2 : ∀ i, S.mulVec ((((hS.eigenvalues i)⁻¹ : ℝ) : ℂ) • inner ℂ (v i) G • ⇑(v i)) =
        inner ℂ (v i) G • ⇑(v i) := fun i => by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis i]
      funext x
      have : ((hS.eigenvalues i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne i
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast; field_simp; simp only [v]
    rw [Finset.sum_congr rfl fun i _ => h2 i]
    have h3 := congrArg (fun q : EuclideanSpace ℂ m => ⇑q) (v.sum_repr G)
    funext x
    have h4 := congrFun h3 x
    simpa [Finset.sum_apply, OrthonormalBasis.repr_apply_apply, G] using h4
  · have h1 : ∑ i, ‖F i‖ ^ 2 = ∑ i, ‖inner ℂ (v i) F‖ ^ 2 := by
      rw [v.sum_sq_norm_inner_right F, EuclideanSpace.norm_sq_eq]
    have h2 : ∑ i, ‖g i‖ ^ 2 = ∑ i, ‖inner ℂ (v i) G‖ ^ 2 := by
      rw [v.sum_sq_norm_inner_right G, EuclideanSpace.norm_sq_eq]
    have h3 : ∀ i, inner ℂ (v i) F = (((hS.eigenvalues i)⁻¹ : ℝ) : ℂ) * inner ℂ (v i) G := by
      intro i
      simp only [F, smul_smul]
      exact v.orthonormal.inner_right_fintype _ i
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    have := h i
    gcongr

/-- The alternating sign changes by the sign of the edge between neighbours, §73.3
[tube:level]. -/
private theorem root_stagger_step {sg : ℝ} (hsg : IsEdgeSign sg) (x y : Plane)
    (h : x.1 + x.2 = y.1 + y.2 + 1 ∨ x.1 + x.2 = y.1 + y.2 - 1) :
    stagger sg x = sg * stagger sg y := by
  have h1 : Odd (x.1 + x.2) ↔ ¬Odd (y.1 + y.2) := by
    rw [Int.odd_iff, Int.odd_iff]; omega
  rcases hsg with rfl | rfl
  · have : ¬(1 : ℝ) = -1 := by norm_num
    simp [stagger, this]
  · simp only [stagger, h1, true_and]
    by_cases h2 : Odd (y.1 + y.2) <;> simp [h2]

/-- The alternating sign has modulus one, §73.3 [tube:level]. -/
private theorem root_stagger_sq (sg : ℝ) (x : Plane) :
    stagger sg x * stagger sg x = 1 ∧ ‖stagger sg x‖ = 1 := by
  unfold stagger; split_ifs <;> simp

/-- A row of `K = κ (E - H)` on the torus, §73.3 [tube:level]. -/
private theorem root_K_row {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (V : Site l → ℝ) (φ : Site l → ℂ)
    (x : Site l) :
    (torusK sg lam κ E V).mulVec φ x = (κ : ℂ) * ((E : ℂ) * φ x -
      ((sg : ℂ) * (φ (x + (1, 0)) + φ (x - (1, 0)) + φ (x + (0, 1)) + φ (x - (0, 1))) +
        ((lam * V x : ℝ) : ℂ) * φ x)) := by
  have h1 : (hopping l).mulVec φ x =
      φ (x + (1, 0)) + φ (x - (1, 0)) + φ (x + (0, 1)) + φ (x - (0, 1)) := by
    simp [hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  rw [torusK, torusH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, h1, Matrix.mulVec_diagonal]

/-- `K` vanishes away from a site and its neighbours, §73.3 [tube:level]. -/
private theorem root_K_zero {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (V : Site l → ℝ) {x y : Site l}
    (h0 : y ≠ x)
    (h1 : y ≠ x + (1, 0)) (h2 : y ≠ x - (1, 0)) (h3 : y ≠ x + (0, 1)) (h4 : y ≠ x - (0, 1)) :
    torusK sg lam κ E V x y = 0 := by
  simp [torusK, torusH, hopping, Matrix.one_apply_ne h0.symm, Matrix.diagonal_apply_ne _ h0.symm,
    h1, h2, h3, h4]

/-- A sum over the square in the torus is a sum over the sites of the small torus, §73.3
[tube:level]. -/
private theorem root_square_sum {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (F : ℕ → ℕ → ℝ) :
    ∑ y ∈ tubeSquare l n, F y.1.val y.2.val = ∑ y : Site n, F y.1.val y.2.val := by
  symm
  refine Finset.sum_bij (fun (y : Site n) _ => ((y.1.val : ZMod l), (y.2.val : ZMod l)))
    ?_ ?_ ?_ ?_
  · intro y _
    have h1 := ZMod.val_lt y.1
    have h2 := ZMod.val_lt y.2
    simp only [tubeSquare, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (h1.trans_le hnl), ZMod.val_natCast_of_lt (h2.trans_le hnl)]
    exact ⟨h1, h2⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    have h1 := congrArg ZMod.val h.1
    have h2 := congrArg ZMod.val h.2
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt a.1).trans_le hnl),
      ZMod.val_natCast_of_lt ((ZMod.val_lt b.1).trans_le hnl)] at h1
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt a.2).trans_le hnl),
      ZMod.val_natCast_of_lt ((ZMod.val_lt b.2).trans_le hnl)] at h2
    exact Prod.ext (ZMod.val_injective n h1) (ZMod.val_injective n h2)
  · intro y hy
    simp only [tubeSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨((y.1.val : ZMod n), (y.2.val : ZMod n)), Finset.mem_univ _, ?_⟩
    ext
    · simp only [ZMod.val_natCast_of_lt hy.1, ZMod.natCast_zmod_val]
    · simp only [ZMod.val_natCast_of_lt hy.2, ZMod.natCast_zmod_val]
  · intro y _
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt y.1).trans_le hnl),
      ZMod.val_natCast_of_lt ((ZMod.val_lt y.2).trans_le hnl)]

/-- A sum of a function over the square in the torus, §73.3 [tube:level]. -/
private theorem root_sq_sum {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (F : Site l → ℝ) :
    ∑ x ∈ tubeSquare l n, F x =
      ∑ y : Site n, F ((y.1.val : ZMod l), (y.2.val : ZMod l)) := by
  rw [← root_square_sum hnl fun i j => F ((i : ZMod l), (j : ZMod l))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-! ### The root, §73.3 [tube:level] -/

/-- On the good event the wave packet with its correction produces a root, for every potential off
the square, §73.3 [tube:level]. The constant `L` is chosen after the constants of the packet and of
the good event. -/
theorem tube_root_near : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ C C₀ : ℝ, ∃ L u₀ : ℝ, 0 < L ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
      ∀ p : Site n → ℂ, TubePacket A C lam u n p → ∀ sg, IsEdgeSign sg →
      ∀ (l : ℕ) [NeZero l], n + 1 ≤ l → ∀ V : Site l → ℝ,
        TubeGood A C₀ lam u p (tubeRead n 0 (torusPull 0 V)) →
          TubeRoot sg lam n (L * tubeFreq lam n u) (branchEnergy sg lam u) V := by
  obtain ⟨A₀, hpair⟩ := root_pairing_of
  refine ⟨A₀, fun A hA C C₀ => ?_⟩
  obtain ⟨C₁, u₁, hu₁, hmove⟩ := root_good_move A C₀
  obtain ⟨L, u₂, hL, hu₂, hpair⟩ := hpair A hA C C₁
  obtain ⟨u₃, hu₃, hw1⟩ := TubePacket.weight_one
  obtain ⟨_, _, u₄, _, _, hu₄, hwt⟩ := tubeWeight_facts
  refine ⟨L, max (max u₁ u₂) (max u₃ u₄), hL, lt_max_of_lt_left (lt_max_of_lt_left hu₁), ?_⟩
  intro lam u n _ hR hn p hp sg hsg l _ hnl V hg
  have hge : ∀ v, v ≤ max (max u₁ u₂) (max u₃ u₄) → TubeRange 1 v lam u n := fun v hv =>
    ⟨hR.lam_pos, hv.trans hR.u_ge, hR.u_le, hR.b_ge, hR.b_le⟩
  have hR1 := hge u₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hR2 := hge u₂ ((le_max_right _ _).trans (le_max_left _ _))
  have hR3 := hge u₃ ((le_max_left _ _).trans (le_max_right _ _))
  have hR4 := hge u₄ ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hT0, hmove⟩ := hmove lam u n hR1 hn
  have hw := (hwt lam u n hR4 hn).1
  have hlam := hR.lam_pos
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnl' : n ≤ l := by omega
  have hk0 : 0 < tubeFreq lam n u := by
    have : 0 < Real.sqrt u := Real.sqrt_pos.2 (by linarith [hR1.u_ge])
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    unfold tubeFreq; positivity
  have hRk : 0 < L * tubeFreq lam n u := by positivity
  by_contra hno
  simp only [TubeRoot, not_exists, not_le] at hno
  set D := tubeSquare l n with hD
  let a : Site l → ℝ := tubeShift lam n
  set V₀ := withProf D a 0 V with hV₀
  set K := torusK sg lam ((n : ℝ) ^ 2) (sg * branchEnergy sg lam u) V₀ with hK
  let ι : Site n → Site l := fun y => ((y.1.val : ZMod l), (y.2.val : ZMod l))
  have hval : ∀ i : ℕ, i < n → ((i : ZMod l)).val = i := fun i hi =>
    ZMod.val_natCast_of_lt (hi.trans_le hnl')
  have haι : ∀ y : Site n, a (ι y) = tubeWeight lam n y := fun y => by
    simp only [a, ι, tubeShift, tubeWeight, hval _ (ZMod.val_lt y.1), hval _ (ZMod.val_lt y.2)]
  have hDv : ∀ x : Site l, x ∈ D ↔ x.1.val < n ∧ x.2.val < n := fun x => by
    simp [hD, tubeSquare]
  let rd : Site l → Site n := fun x => ((x.1.val : ZMod n), (x.2.val : ZMod n))
  have hrd : ∀ x ∈ D, ι (rd x) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := (hDv x).1 hx
    simp only [ι, rd, ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2, ZMod.natCast_zmod_val]
  have hrι : ∀ y, rd (ι y) = y := fun y => by
    simp only [ι, rd, hval _ (ZMod.val_lt y.1), hval _ (ZMod.val_lt y.2), ZMod.natCast_zmod_val]
  have ha0 : ∀ x ∈ D, 0 < a x := fun x hx => by rw [← hrd x hx, haι]; exact (hw _).1
  let st : Site l → ℂ := fun x => stagger sg ((x.1.val : ℤ), (x.2.val : ℤ))
  obtain ⟨f, hf, hfn⟩ := root_herm_solve
    (schurW_isHermitian
      (torusK_isHermitian sg lam ((n : ℝ) ^ 2) (sg * branchEnergy sg lam u) V₀) D a)
    hRk hno fun d : D => st d * p (rd d)
  let φ : Site l → ℂ := fun x => if h : x ∈ D then (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * f ⟨x, h⟩ else 0
  -- the mass
  have hm1 : ∑ d : D, ‖st d * p (rd d)‖ ^ 2 = 1 := by
    have e : ∀ d : D, ‖st d * p (rd d)‖ ^ 2 = ‖p (rd d)‖ ^ 2 := fun d => by
      rw [norm_mul, (root_stagger_sq sg _).2, one_mul]
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_coe_sort D fun x => ‖p (rd x)‖ ^ 2,
      root_sq_sum hnl', ← hp.unit]
    exact Finset.sum_congr rfl fun y _ => by rw [show rd _ = y from hrι y]
  rw [hm1, mul_one] at hfn
  have hm2 : ∑ y, tubeWeight lam n y * ‖φ (ι y)‖ ^ 2 ≤ (L * tubeFreq lam n u)⁻¹ ^ 2 := by
    refine le_trans (le_of_eq ?_) hfn
    have e : ∀ d : D, ‖f d‖ ^ 2 = a d * ‖φ d‖ ^ 2 := fun d => by
      have h0 := ha0 d d.property
      simp only [φ, d.property, dite_eq_left]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt h0.le]
      field_simp
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_coe_sort D fun x => a x * ‖φ x‖ ^ 2,
      root_sq_sum hnl']
    exact Finset.sum_congr rfl fun y _ => by rw [← haι y]
  -- the rows of the interior
  have hrow : ∀ x ∈ D, (∀ y ∉ D, K x y = 0) →
      K.mulVec φ x = ((Real.sqrt (a x) : ℝ) : ℂ) * (st x * p (rd x)) := by
    intro x hx h0
    have h1 := congrFun hf ⟨x, hx⟩
    have h2 : K.mulVec φ x = ∑ y : D, K x y * φ y := by
      rw [Finset.sum_coe_sort D fun y => K x y * φ y]
      refine (Finset.sum_subset (Finset.subset_univ D) fun y _ hy => ?_).symm
      simp only [h0 y hy, zero_mul]
    rw [h2, ← h1]
    simp only [mulVec, dotProduct, schurW, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hK, schurOn_row K (x := ⟨x, hx⟩) h0 y]
    simp only [φ, y.property, dite_eq_left]
    have h3 : ((Real.sqrt (a x) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (ha0 x hx)).ne'
    have h4 : ((Real.sqrt (a y) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (ha0 y y.property)).ne'
    push_cast; field_simp
  -- the function on the plane
  let w : Plane → ℂ := fun x => stagger sg x * φ ((x.1 : ZMod l), (x.2 : ZMod l))
  let p₀ : Plane → ℂ := fun x => p ((x.1 : ZMod n), (x.2 : ZMod n))
  have hp₀ : tubeRead n 0 p₀ = p := by
    funext y
    simp [tubeRead, p₀]
  have hwr : ∀ y, ‖tubeRead n 0 w y‖ = ‖φ (ι y)‖ := fun y => by
    simp only [tubeRead, w, ι]
    rw [norm_mul, (root_stagger_sq sg _).2, one_mul]
    simp
  -- the potential
  have hgood : TubeGood A C₁ lam u p (tubeRead n 0 (torusPull 0 V₀)) := by
    have h1 := hmove p _ hp.unit hg
    have hr0 : ∀ (W : Site l → ℝ) (y : Site n), tubeRead n 0 (torusPull 0 W) y = W (ι y) :=
      fun W y => by simp [tubeRead, torusPull, ι]
    have harr : tubeRead n 0 (torusPull 0 V₀) = fun y => tubeRead n 0 (torusPull 0 V) y +
        -((∑ z, tubeWeight lam n z * tubeRead n 0 (torusPull 0 V) z) /
          ∑ z : Site n, tubeWeight lam n z ^ 2) * tubeWeight lam n y := by
      funext y
      have e1 : ∑ x ∈ D, a x * V x = ∑ y, tubeWeight lam n y * tubeRead n 0 (torusPull 0 V) y := by
        rw [root_sq_sum hnl']
        exact Finset.sum_congr rfl fun y _ => by rw [hr0, ← haι y]
      have e2 : profNorm D a ^ 2 = ∑ y : Site n, tubeWeight lam n y ^ 2 := by
        rw [profNorm, Real.sq_sqrt (by positivity), root_sq_sum hnl']
        exact Finset.sum_congr rfl fun y _ => by rw [← haι y]
      have hyD : ι y ∈ D := (hDv _).2 ⟨by
        simp only [ι, hval _ (ZMod.val_lt y.1)]; exact ZMod.val_lt y.1, by
        simp only [ι, hval _ (ZMod.val_lt y.2)]; exact ZMod.val_lt y.2⟩
      rw [hr0, hV₀, withProf, ite_eq_left hyD, e1, e2, haι, hr0]
      ring
    rw [harr]
    exact h1
  refine hpair lam u n hR2 hn p hp (torusPull 0 V₀) hgood w p₀ hp₀ ?_ ?_
  swap
  · refine le_trans (le_of_eq ?_) hm2
    exact Finset.sum_congr rfl fun y _ => by rw [hwr]
  -- the equation
  rintro ⟨x₁, x₂⟩ hx
  simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero,
    zero_add] at hx
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, x₁ = i + 1 := ⟨(x₁ - 1).toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, x₂ = j + 1 := ⟨(x₂ - 1).toNat, by omega⟩
  have hi : i + 2 < n := by omega
  have hj : j + 2 < n := by omega
  let X : Site l := (((i + 1 : ℕ) : ZMod l), ((j + 1 : ℕ) : ZMod l))
  have hmem : ∀ i' j' : ℕ, i' < n → j' < n → (((i' : ℕ) : ZMod l), ((j' : ℕ) : ZMod l)) ∈ D :=
    fun i' j' h1 h2 => (hDv _).2 ⟨by rw [hval _ h1]; exact h1, by rw [hval _ h2]; exact h2⟩
  have hXD : X ∈ D := hmem _ _ (by omega) (by omega)
  have n1 : X + (1, 0) = (((i + 2 : ℕ) : ZMod l), ((j + 1 : ℕ) : ZMod l)) := by
    ext <;> simp [X]; ring
  have n2 : X - (1, 0) = (((i : ℕ) : ZMod l), ((j + 1 : ℕ) : ZMod l)) := by
    ext <;> simp [X]
  have n3 : X + (0, 1) = (((i + 1 : ℕ) : ZMod l), ((j + 2 : ℕ) : ZMod l)) := by
    ext <;> simp [X]; ring
  have n4 : X - (0, 1) = (((i + 1 : ℕ) : ZMod l), ((j : ℕ) : ZMod l)) := by
    ext <;> simp [X]
  have hK0 : ∀ y ∉ D, K X y = 0 := fun y hy => by
    refine root_K_zero _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;> rintro rfl <;> apply hy
    · exact hXD
    · rw [n1]; exact hmem _ _ (by omega) (by omega)
    · rw [n2]; exact hmem _ _ (by omega) (by omega)
    · rw [n3]; exact hmem _ _ (by omega) (by omega)
    · rw [n4]; exact hmem _ _ (by omega) (by omega)
  have hR0 := hrow X hXD hK0
  rw [hK, root_K_row, n1, n2, n3, n4] at hR0
  have hrdX : rd X = (((i + 1 : ℕ) : ZMod n), ((j + 1 : ℕ) : ZMod n)) := by
    simp only [rd, X, hval (i + 1) (by omega), hval (j + 1) (by omega)]
  have hstX : st X = stagger sg ((i : ℤ) + 1, (j : ℤ) + 1) := by
    simp only [st, X, hval (i + 1) (by omega), hval (j + 1) (by omega)]; push_cast; rfl
  have hap : ((Real.sqrt (a X) : ℝ) : ℂ) * p (rd X) = p (rd X) := by
    by_cases h0 : p (rd X) = 0
    · rw [h0, mul_zero]
    · have h1 := (hw1 A C lam u n p hp hR3 hn 0 (Or.inl rfl) (rd X) h0).1
      rw [add_zero, ← haι, hrd X hXD] at h1
      rw [h1, Real.sqrt_one]; simp
  set s := stagger sg ((i : ℤ) + 1, (j : ℤ) + 1) with hsd
  have hss : s * s = 1 := (root_stagger_sq sg _).1
  have hsg2 : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have g1 : stagger sg ((i : ℤ) + 2, (j : ℤ) + 1) = sg * s :=
    root_stagger_step hsg _ _ (Or.inl (by simp; ring))
  have g2 : stagger sg ((i : ℤ), (j : ℤ) + 1) = sg * s :=
    root_stagger_step hsg _ _ (Or.inr (by simp; ring))
  have g3 : stagger sg ((i : ℤ) + 1, (j : ℤ) + 2) = sg * s :=
    root_stagger_step hsg _ _ (Or.inl (by simp; ring))
  have g4 : stagger sg ((i : ℤ) + 1, (j : ℤ)) = sg * s :=
    root_stagger_step hsg _ _ (Or.inr (by simp; ring))
  have hsM : Real.sqrt (invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, ← inv_pow, Real.sqrt_sq (by positivity)]
  have hP0 : p₀ ((i : ℤ) + 1, (j : ℤ) + 1) = p (rd X) := by
    rw [hrdX]; simp [p₀]
  have hO : torusPull 0 V₀ ((i : ℤ) + 1, (j : ℤ) + 1) = V₀ X := by
    simp [torusPull, X]
  have w0 : w ((i : ℤ) + 1, (j : ℤ) + 1) = s * φ X := by simp [w, X, ← hsd]
  have w1 : w (((i : ℤ) + 1, (j : ℤ) + 1) + (1, 0)) = sg * s *
      φ (((i + 2 : ℕ) : ZMod l), ((j + 1 : ℕ) : ZMod l)) := by
    rw [← g1]; simp only [w, Prod.mk_add_mk, add_zero, add_assoc, Int.reduceAdd]; push_cast; rfl
  have w2 : w (((i : ℤ) + 1, (j : ℤ) + 1) - (1, 0)) = sg * s *
      φ (((i : ℕ) : ZMod l), ((j + 1 : ℕ) : ZMod l)) := by
    rw [← g2]; simp only [w, Prod.mk_sub_mk, sub_zero, add_sub_cancel_right]; push_cast; rfl
  have w3 : w (((i : ℤ) + 1, (j : ℤ) + 1) + (0, 1)) = sg * s *
      φ (((i + 1 : ℕ) : ZMod l), ((j + 2 : ℕ) : ZMod l)) := by
    rw [← g3]; simp only [w, Prod.mk_add_mk, add_zero, add_assoc, Int.reduceAdd]; push_cast; rfl
  have w4 : w (((i : ℤ) + 1, (j : ℤ) + 1) - (0, 1)) = sg * s *
      φ (((i + 1 : ℕ) : ZMod l), ((j : ℕ) : ZMod l)) := by
    rw [← g4]; simp only [w, Prod.mk_sub_mk, sub_zero, add_sub_cancel_right]; push_cast; rfl
  rw [planeApply, w1, w2, w3, w4, w0, hO, hP0, hsM, ← hap]
  rw [hstX] at hR0
  have hbr : sg * branchEnergy sg lam u = shiftedEdge lam - lam ^ 2 * u := by
    rw [branchEnergy, ← mul_assoc]
    rcases hsg with rfl | rfl <;> norm_num
  rw [hbr] at hR0
  simp only [shiftedEdge, tubeMu] at hR0 ⊢
  push_cast at hR0 ⊢
  rw [div_inv_eq_mul]
  linear_combination s * hR0 + ((Real.sqrt (a X) : ℝ) : ℂ) * p (rd X) * hss

/-! ### The probability of the root event, §73.3 [tube:level] -/

/-- An event of one square has the same probability on every torus that contains the
square, §73.3 [tube:level]. -/
private theorem root_read_law {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (x : Site l)
    {B : Set (Site n → ℝ)}
    (hB : MeasurableSet B) :
    noiseLaw l {V | tubeRead n 0 (torusPull x V) ∈ B} = noiseLaw n B := by
  have hr : Measurable fun ω : Plane → ℝ => tubeRead n 0 ω :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have hF : Measurable fun ω : Plane → ℝ => B.indicator (fun _ => (1 : ℝ≥0∞)) (tubeRead n 0 ω) :=
    (measurable_const.indicator hB).comp hr
  have hD : ∀ ω ω' : Plane → ℝ, (∀ y ∈ square 0 n, ω y = ω' y) →
      B.indicator (fun _ => (1 : ℝ≥0∞)) (tubeRead n 0 ω) =
        B.indicator (fun _ => (1 : ℝ≥0∞)) (tubeRead n 0 ω') := by
    intro ω ω' h
    have : tubeRead n 0 ω = tubeRead n 0 ω' := by
      funext q
      refine h _ ?_
      have h1 := ZMod.val_lt q.1
      have h2 := ZMod.val_lt q.2
      simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero]
      omega
    rw [this]
  have hp : ∀ {l : ℕ} [NeZero l] (x : Site l), Measurable fun V : Site l → ℝ =>
      tubeRead n 0 (torusPull x V) := fun x =>
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have h1 := lintegral_torusPull x hnl hF hD
  have h2 := lintegral_torusPull (0 : Site n) le_rfl hF hD
  have h3 : ∀ W : Site n → ℝ, tubeRead n 0 (torusPull (0 : Site n) W) = W := by
    intro W; funext q
    simp [tubeRead, torusPull]
  simp only [h3] at h2
  rw [← h2] at h1
  have e1 := lintegral_indicator_one (μ := noiseLaw l) (hp x hB)
  have e2 := lintegral_indicator_one (μ := noiseLaw n) hB
  exact (e1.symm.trans h1).trans e2

/-- The good event of the array is measurable, §73.3 [tube:level]. -/
private theorem root_good_meas (A : ℕ)
    (C₀ lam u : ℝ) {n : ℕ} [NeZero n] (p : Site n → ℂ) :
    MeasurableSet {V : Site n → ℝ | TubeGood A C₀ lam u p V} := by
  have e : {V : Site n → ℝ | TubeGood A C₀ lam u p V} =
      {V | tubeB V ≤ C₀} ∩ ({V | (∑ y, tubeWeight lam n y * V y) ^ 2 ≤
        C₀ ^ 2 * ∑ y : Site n, tubeWeight lam n y ^ 2} ∩
      ({V | tubeNorm (tubeX (tubeSize A (tubeFreq lam n u)) (tubeFreq lam n u) (tubeMu n lam u) V) ≤
        C₀ * (Real.log (tubeFreq lam n u) / Real.sqrt (tubeFreq lam n u))} ∩
      {V | tubeFluct (tubeSize A (tubeFreq lam n u)) (tubeFreq lam n u) (tubeMu n lam u) V
        (tubeHat p) ≤ C₀})) := by
    ext V
    exact ⟨fun h => ⟨h.size, h.shift, h.norm, h.fluct⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [e]
  refine ((measurableSet_le (tubeB_continuous n).1.measurable measurable_const)).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (tubeNorm_facts n _ _ _).1.measurable measurable_const).inter
        (measurableSet_le ?_ measurable_const)))
  unfold tubeFluct tubeImage tubeXi gridHat
  refine Finset.measurable_sum _ fun q _ => ?_
  refine Measurable.mul_const (Measurable.pow_const (Measurable.norm ?_) _) _
  split_ifs
  · fun_prop
  · fun_prop

/-- The root event has probability at least one half, §73.3 [tube:level]. -/
theorem tube_root_prob : ∃ L u₀ : ℝ, 0 < L ∧ 1 < u₀ ∧ ∀ (lam u : ℝ) (n : ℕ) [NeZero n],
    TubeRange 1 u₀ lam u n → n = tubeSide lam u → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l],
      n + 1 ≤ l → 1 / 2 ≤ noiseLaw l
        {V | TubeRoot sg lam n (L * tubeFreq lam n u) (branchEnergy sg lam u) V} := by
  obtain ⟨A₁, hp⟩ := tube_packet
  obtain ⟨A₂, hn⟩ := tube_root_near
  obtain ⟨C, u₁, hC, hu₁, hp⟩ := hp (max A₁ A₂) (le_max_left _ _)
  obtain ⟨C₀, u₂, hC₀, hu₂, hg⟩ := tubeGood_prob (max A₁ A₂)
  obtain ⟨L, u₃, hL, hu₃, hn⟩ := hn (max A₁ A₂) (le_max_right _ _) C C₀
  refine ⟨L, max u₁ (max u₂ u₃), hL, lt_max_of_lt_left hu₁, ?_⟩
  intro lam u n _ hr hnu sg hs l _ hl
  obtain ⟨p, hp⟩ := hp lam u n (root_range_one hr le_rfl (le_max_left _ _)) hnu
  have h1 := hg lam u n (root_range_one hr le_rfl
    ((le_max_left _ _).trans (le_max_right _ _))) hnu p
    hp.unit
  rw [← root_read_law (by omega : n ≤ l) 0 (root_good_meas _ _ _ _ p)] at h1
  exact h1.trans (measure_mono fun V hV => hn lam u n
    (root_range_one hr le_rfl ((le_max_right _ _).trans (le_max_right _ _))) hnu p
      hp sg hs l hl V hV)

/-! ### Measurability of the root event, §73.3 [tube:level] -/

/-- Some eigenvalue of a self-adjoint matrix lies in `[-r, r]` if and only if for every `j` some
vector `v` of a dense set of unit vectors has `‖M v‖ < r + 1/(j+1)`, §73.3 [tube:level]. -/
private theorem root_eig_iff {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) (r : ℝ) {d : Set (Metric.sphere (0 : EuclideanSpace ℂ m) 1)}
    (hd : Dense d) :
    (∃ i, |hM.eigenvalues i| ≤ r) ↔ ∀ j : ℕ, ∃ v ∈ d,
      ‖Matrix.toEuclideanLin M (v : EuclideanSpace ℂ m)‖ < r + 1 / (j + 1) := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  set L := Matrix.toEuclideanLin M with hL
  set e := hM.eigenvectorBasis with he
  have hLe : ∀ i, L (e i) = (hM.eigenvalues i : ℂ) • e i := by
    intro i
    apply WithLp.ofLp_injective
    rw [hL, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, he, hM.mulVec_eigenvectorBasis i]
    funext x
    simp [Complex.real_smul]
  have hcont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℂ m) 1 =>
      ‖L (v : EuclideanSpace ℂ m)‖ :=
    (L.continuous_of_finiteDimensional.comp continuous_subtypeVal).norm
  constructor
  · rintro ⟨i, hi⟩ j
    have h1 : ‖e i‖ = 1 := e.orthonormal.1 i
    have h2 : ‖L (e i)‖ = |hM.eigenvalues i| := by
      rw [hLe, norm_smul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    have hopen := isOpen_lt hcont (continuous_const (y := r + 1 / ((j : ℝ) + 1)))
    obtain ⟨v, hv1, hv2⟩ := hd.exists_mem_open hopen
      ⟨⟨e i, by simp [h1]⟩, show ‖L (e i)‖ < r + 1 / (j + 1) by rw [h2]; linarith⟩
    exact ⟨v, hv1, hv2⟩
  · intro h
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    rcases isEmpty_or_nonempty m with hm | hm
    · obtain ⟨v, -, -⟩ := h 0
      have h1 : ‖(v : EuclideanSpace ℂ m)‖ = 1 := by simp
      have h2 : (v : EuclideanSpace ℂ m) = 0 := by
        apply WithLp.ofLp_injective
        funext x
        exact (hm.false x).elim
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => |hM.eigenvalues i|)
      Finset.univ_nonempty
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 (hcon i₀))
    obtain ⟨v, -, hv⟩ := h j
    have hv1 : ‖(v : EuclideanSpace ℂ m)‖ = 1 := by simp
    have h1 : ∀ i, ‖inner ℂ (e i) (L (v : EuclideanSpace ℂ m))‖ =
        |hM.eigenvalues i| * ‖inner ℂ (e i) (v : EuclideanSpace ℂ m)‖ := by
      intro i
      rw [← hsym (e i), hLe, inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
        Real.norm_eq_abs]
    have h2 : |hM.eigenvalues i₀| ^ 2 ≤ ‖L (v : EuclideanSpace ℂ m)‖ ^ 2 := by
      calc |hM.eigenvalues i₀| ^ 2 = |hM.eigenvalues i₀| ^ 2 *
            ∑ i, ‖inner ℂ (e i) (v : EuclideanSpace ℂ m)‖ ^ 2 := by
            rw [e.sum_sq_norm_inner_right, hv1, one_pow, mul_one]
        _ ≤ ∑ i, ‖inner ℂ (e i) (L (v : EuclideanSpace ℂ m))‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi => ?_
            rw [h1, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmin i hi) 2)
              (sq_nonneg _)
        _ = _ := e.sum_sq_norm_inner_right _
    have h3 : |hM.eigenvalues i₀| ≤ ‖L (v : EuclideanSpace ℂ m)‖ :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 h2
    linarith

/-- The entries of `S_w` are measurable in the energy and the potential, §73.3 [tube:level]. -/
private theorem root_entry {l : ℕ} [NeZero l] (sg lam κ : ℝ) (D : Finset (Site l))
    (a : Site l → ℝ) (x y : D) : Measurable fun q : ℝ × (Site l → ℝ) =>
      schurW (torusK sg lam κ (sg * q.1) (withProf D a 0 q.2)) D a x y := by
  have hw : ∀ z, Measurable fun q : ℝ × (Site l → ℝ) => withProf D a 0 q.2 z := by
    intro z
    unfold withProf
    split_ifs
    · fun_prop
    · fun_prop
  have hK : ∀ z w, Measurable fun q : ℝ × (Site l → ℝ) =>
      torusK sg lam κ (sg * q.1) (withProf D a 0 q.2) z w := by
    intro z w
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul, Matrix.diagonal_apply]
    split_ifs
    · have := hw z
      fun_prop
    · fun_prop
  have hinv : ∀ z w : (Dᶜ : Finset (Site l)), Measurable fun q : ℝ × (Site l → ℝ) =>
      (compress (torusK sg lam κ (sg * q.1) (withProf D a 0 q.2)) Dᶜ)⁻¹ z w :=
    matrix_inv_measurable fun z w => hK z w
  simp only [schurW, schurOn, compress, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.submatrix_apply]
  refine Measurable.const_mul (Measurable.sub (hK _ _) (Finset.measurable_sum _ fun w _ => ?_)) _
  refine Measurable.mul (Finset.measurable_sum _ fun z _ => ?_) (hK _ _)
  exact (hK _ _).mul (hinv _ _)

/-- Replacing the component along the profile does not change the residual field, §73.3
[tube:level]. -/
private theorem root_residual {l : ℕ} [NeZero l] (D : Finset (Site l)) (a : Site l → ℝ) (t : ℝ)
    (V : Site l → ℝ) : withProf D a 0 (withProf D a t V) = withProf D a 0 V := by
  have h0 : 0 ≤ profNorm D a := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with hN | hN
  swap
  · have h1 : withProf D a t V = V := by
      funext x
      simp [withProf, ← hN]
    rw [h1]
  have hsq : profNorm D a ^ 2 = ∑ x ∈ D, a x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : ∑ y ∈ D, a y * withProf D a t V y = t * profNorm D a := by
    have : ∀ y ∈ D, a y * withProf D a t V y = a y * V y +
        (t / profNorm D a - (∑ y ∈ D, a y * V y) / profNorm D a ^ 2) * a y ^ 2 := by
      intro y hy
      simp only [withProf, hy, ite_true]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsq]
    field_simp
    ring
  funext x
  by_cases hx : x ∈ D
  · conv_lhs => rw [withProf]
    simp only [hx, ite_true, h1]
    simp only [withProf, hx, ite_true]
    field_simp
    ring
  · simp [withProf, hx]

/-- The eigenvalues `u_i` depend on the potential only through its residual field, §73.3
[tube:level]. -/
private theorem root_window {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (D : Finset (Site l))
    (a : Site l → ℝ) {V W : Site l → ℝ} (h : withProf D a 0 V = withProf D a 0 W) :
    windowRoot sg lam κ E D a V = windowRoot sg lam κ E D a W := by
  have key : ∀ U U' : Site l → ℝ, U = U' →
      (schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E) U) D a).eigenvalues =
        (schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E) U') D a).eigenvalues := by
    intro U U' hU
    subst hU
    rfl
  exact key _ _ h

/-- The root event is measurable in the energy and the potential and depends only on the field
orthogonal to the weights, §73.3 [tube:level]. -/
theorem tubeRoot_measurable (sg lam : ℝ) (n l : ℕ) [NeZero l] {r : ℝ → ℝ} (hr : Measurable r) :
    MeasurableSet {q : ℝ × (Site l → ℝ) | TubeRoot sg lam n (r q.1) q.1 q.2} ∧
      ∀ (E t : ℝ) (V : Site l → ℝ),
        TubeRoot sg lam n (r E) E (withProf (tubeSquare l n) (tubeShift lam n) t V) ↔
          TubeRoot sg lam n (r E) E V  := by
  constructor
  · obtain ⟨d, hdc, hdd⟩ : ∃ d : Set (Metric.sphere (0 : EuclideanSpace ℂ (tubeSquare l n)) 1),
        d.Countable ∧ Dense d := TopologicalSpace.exists_countable_dense _
    set S : ℝ × (Site l → ℝ) → Matrix (tubeSquare l n) (tubeSquare l n) ℂ := fun q =>
      schurW (torusK sg lam ((n : ℝ) ^ 2) (sg * q.1)
        (withProf (tubeSquare l n) (tubeShift lam n) 0 q.2)) (tubeSquare l n) (tubeShift lam n)
      with hS
    have he : {q : ℝ × (Site l → ℝ) | TubeRoot sg lam n (r q.1) q.1 q.2} =
        ⋂ j : ℕ, ⋃ v ∈ d, {q | ‖Matrix.toEuclideanLin (S q)
          (v : EuclideanSpace ℂ (tubeSquare l n))‖ < r q.1 + 1 / (j + 1)} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
      exact root_eig_iff (schurW_isHermitian (torusK_isHermitian sg lam ((n : ℝ) ^ 2) (sg * q.1)
        (withProf (tubeSquare l n) (tubeShift lam n) 0 q.2)) (tubeSquare l n) (tubeShift lam n))
        (r q.1) hdd
    rw [he]
    refine MeasurableSet.iInter fun j => MeasurableSet.biUnion hdc fun v _ => ?_
    refine measurableSet_lt ?_ ((hr.comp measurable_fst).add_const _)
    simp only [EuclideanSpace.norm_eq, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct]
    refine (Finset.measurable_sum _ fun x _ => ?_).sqrt
    refine ((Finset.measurable_sum _ fun y _ => ?_).norm).pow_const 2
    exact (root_entry sg lam ((n : ℝ) ^ 2) (tubeSquare l n) (tubeShift lam n) x y).mul_const _
  · intro E t V
    have h := root_residual (tubeSquare l n) (tubeShift lam n) t V
    unfold TubeRoot
    rw [root_window sg lam _ E _ _ h]

end AndersonEdge
