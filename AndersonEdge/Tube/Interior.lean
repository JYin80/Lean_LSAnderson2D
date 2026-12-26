module

public import AndersonEdge.Tube.Cutoff
public import AndersonEdge.Tube.Elim
public import AndersonEdge.Tube.Moment

/-!
# The equation of the low modes

(73.8) [tube:low]: a solution in the interior of a square, cut off and projected to the low modes,
solves the equation of `F` up to `k^{-10}`; and the weighted bound of it that §73.3 [tube:level] and
§73.4 [tube:annulus] use.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

variable {n : ℕ} [NeZero n]

/-! ### Norms of vectors in the Fourier basis, §73.2 [tube:aux] -/

/-- The square of the norm `H^0` is the sum of the squares, §73.2 [tube:aux]. -/
private theorem sob_zero {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [tubeSob, Real.sq_sqrt (by positivity)]
  simp


omit [NeZero n] in
/-- The squared frequency is nonnegative, §73.2 [tube:aux]. -/
private theorem freq_nonneg (p : Site n) : 0 ≤ freqSq p := by unfold freqSq; positivity


omit [NeZero n] in
/-- The square of the sup norm of a frequency is at most its squared length, §73.2
[tube:aux]. -/
private theorem shell_sq (p : Site n) : (lattice_shell p : ℝ) ^ 2 ≤ freqSq p := by
  unfold lattice_shell freqSq
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rcases max_cases p.1.valMinAbs.natAbs p.2.valMinAbs.natAbs with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rw [h1, h] <;> nlinarith [sq_nonneg (p.1.valMinAbs : ℝ), sq_nonneg (p.2.valMinAbs : ℝ)]


/-- The square of the norm `H^s`, §73.2 [tube:aux]. -/
private theorem sob_sq (s : ℝ) (f : Site n → ℂ) :
    tubeSob s f ^ 2 = ∑ p, (1 + freqSq p) ^ s * ‖f p‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun p _ => by have := freq_nonneg p; positivity)


/-- The norm `H^s` is nonnegative, §73.2 [tube:aux]. -/
private theorem sob_nonneg (s : ℝ) (f : Site n → ℂ) : 0 ≤ tubeSob s f := Real.sqrt_nonneg _


/-- The norm `H^s` increases with `s`, §73.2 [tube:aux]. -/
private theorem sob_mono {s s' : ℝ} (h : s ≤ s') (f : Site n → ℂ) : tubeSob s f ≤ tubeSob s' f := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
  gcongr
  linarith [freq_nonneg p]


/-- The gain `N^{s - 3/4}` on the modes of sup norm at least `N`, used for (73.8) [tube:low]. -/
private theorem sob_high {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : s ≤ 3 / 4) {f : Site n → ℂ}
    (hf : ∀ p, lattice_shell p < N → f p = 0) :
    tubeSob s f ≤ (N : ℝ) ^ (s - 3 / 4) * tubeSob (3 / 4) f := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (sob_nonneg _ _)) |>.2
  rw [mul_pow, sob_sq, sob_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : lattice_shell p < N
  · simp [hf p hp]
  have h0 := freq_nonneg p
  have h1 : (N : ℝ) ^ 2 ≤ 1 + freqSq p := by
    have : (N : ℝ) ≤ lattice_shell p := by exact_mod_cast not_lt.1 hp
    have h3 : (N : ℝ) ^ 2 ≤ (lattice_shell p : ℝ) ^ 2 := by gcongr
    linarith [shell_sq p]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (1 + freqSq p) ^ s = (1 + freqSq p) ^ (s - 3 / 4) * (1 + freqSq p) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  rw [h2]
  gcongr
  calc (1 + freqSq p) ^ (s - 3 / 4) ≤ ((N : ℝ) ^ 2) ^ (s - 3 / 4) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le,
                  ← Real.rpow_mul hN'.le, mul_comm]


/-- Cauchy--Schwarz for the pairing of two vectors, §73.2 [tube:aux]. -/
private theorem dot_le (a b : Site n → ℂ) : ‖star a ⬝ᵥ b‖ ≤ tubeSob 0 a * tubeSob 0 b := by
  have e : ∀ g : Site n → ℂ, tubeSob 0 g = ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Site n))‖ := by
    intro g; rw [EuclideanSpace.norm_eq, tubeSob]; simp
  rw [e, e]
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ (Site n))
    (WithLp.toLp 2 b)
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]


/-- The Fourier transform on the square is additive, before (73.7) [tube:comm]. -/
private theorem hat_add (f g : Site n → ℂ) :
    tubeHat (fun x => f x + g x) = tubeHat f + tubeHat g := by
  funext p
  simp only [tubeHat, gridHat, Pi.add_apply, mul_add, Finset.sum_add_distrib]


/-- The Fourier transform on the square commutes with scalars, before (73.7) [tube:comm]. -/
private theorem hat_smul (c : ℂ) (f : Site n → ℂ) : tubeHat (fun x => c * f x) = c • tubeHat f := by
  funext p
  simp only [tubeHat, gridHat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring


/-! ### The interior energy, before (73.7) [tube:comm] -/

/-- The cut off solution has square norm at most the mass of the solution on the square, before
(73.7) [tube:comm]. -/
private theorem cut_mass (hn : 32 ≤ n) (a : ℝ) (z : Plane) (w : Plane → ℂ) :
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


/-- The polynomial bound of the localized solution in `H^{3/4}` before (73.7) [tube:comm]. -/
theorem tube_energy : ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ (lam : ℝ) (n : ℕ) [NeZero n], 0 < lam →
    32 ≤ n → ∀ (a t m : ℝ), a = 1 / 16 ∨ a = 3 / 16 → 0 ≤ m →
    ∀ (z : Plane) (ω : Plane → ℝ) (w p₀ : Plane → ℂ), TubeEq lam n t z ω w p₀ →
      tubeMass n z w ≤ m ^ 2 → tubeMass n z p₀ ≤ m ^ 2 →
        tubeSob (3 / 4) (tubeCutHat n a z w) ≤
          (C * ((1 + lam * n) * (1 + |t|) * tubeB (tubeRead n z ω))) ^ D * m := by
  obtain ⟨C, D, hC, hc⟩ := tube_coercive
  obtain ⟨C₂, hC₂, he⟩ := tube_cut_energy
  refine ⟨C + C * (1 + 2 * C₂) + 2, D + 1, by positivity, ?_⟩
  intro lam n _ h0 hn a t m ha hm z ω w p₀ heq hw hp
  set f := tubeCutHat n a z w with hf
  set B := tubeB (tubeRead n z ω) with hBdef
  have hB1 : 1 ≤ B := (tubeB_continuous n).2 _
  have hf2 : tubeSob 0 f ^ 2 ≤ m ^ 2 := (sob_zero f).trans_le ((cut_mass hn a z w).trans hw)
  have hb : 0 ≤ lam * n := by positivity
  have h1 := hc n (lam * n) hb (tubeRead n z ω) f
  have h2 := he lam n h0 hn a t ha z ω w p₀ heq
  have hmw : 0 ≤ tubeMass n z w := by unfold tubeMass; positivity
  have hmp : 0 ≤ tubeMass n z p₀ := by unfold tubeMass; positivity
  have h3 : Real.sqrt (tubeMass n z w * tubeMass n z p₀) ≤ m ^ 2 := by
    rw [show m ^ 2 = Real.sqrt (m ^ 2 * m ^ 2) by rw [Real.sqrt_mul_self (by positivity)]]
    exact Real.sqrt_le_sqrt (by gcongr)
  have h4 : t * tubeSob 0 f ^ 2 ≤ |t| * m ^ 2 := by
    calc _ ≤ |t| * tubeSob 0 f ^ 2 := by gcongr; exact le_abs_self t
      _ ≤ _ := by gcongr
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + lam * n) * (1 + |t|) * B := ⟨_, rfl⟩
  have hY1 : (1 + lam * n) * B ≤ Y := by
    rw [hY]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + lam * n) (abs_nonneg t))
      (by linarith : (0 : ℝ) ≤ B)]
  have hY2 : 1 + |t| ≤ Y := by
    rw [hY]
    have h5 : 1 ≤ (1 + lam * n) * B := one_le_mul_of_one_le_of_one_le (by linarith) hB1
    nlinarith [abs_nonneg t]
  have hY0 : 1 ≤ Y := by linarith [abs_nonneg t]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (C + C * (1 + 2 * C₂) + 2) * Y := ⟨_, rfl⟩
  have hCY : 0 ≤ C * Y := by positivity
  have hCCY : 0 ≤ C * (1 + 2 * C₂) * Y := by positivity
  have hZ2 : 2 ≤ Z := by rw [hZ]; nlinarith
  have e1 : C * (|t| + 2 * C₂) ≤ Z := by
    have : C * (|t| + 2 * C₂) ≤ C * ((1 + 2 * C₂) * Y) := by
      gcongr; nlinarith [abs_nonneg t]
    rw [hZ]; nlinarith
  have e2 : (C * ((1 + lam * n) * B)) ^ D ≤ Z ^ D := by
    have : C * ((1 + lam * n) * B) ≤ C * Y := by gcongr
    gcongr; rw [hZ]; nlinarith
  have hsq : tubeSob (3 / 4) f ^ 2 ≤ (Z ^ (D + 1) * m) ^ 2 := by
    calc tubeSob (3 / 4) f ^ 2 ≤ C * (|t| * m ^ 2 + C₂ * (m ^ 2 + m ^ 2)) + Z ^ D * m ^ 2 := by
          refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (h2.trans ?_) hC.le) ?_)
          · gcongr
          · gcongr
      _ = (C * (|t| + 2 * C₂) + Z ^ D) * m ^ 2 := by ring
      _ ≤ (Z + Z ^ D) * m ^ 2 := by gcongr
      _ ≤ (Z ^ (D + 1)) ^ 2 * m ^ 2 := by
          have f1 : 1 ≤ Z ^ D := one_le_pow₀ (by linarith)
          have f2 : Z + Z ^ D ≤ Z ^ (D + 1) * 2 := by rw [pow_succ]; nlinarith
          have f3 : 2 ≤ Z ^ (D + 1) := by rw [pow_succ]; nlinarith
          gcongr; nlinarith
      _ = _ := by ring
  rw [← hY, ← hZ]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

/-! ### (73.8) -/

/-- The equation of the localized solution in the Fourier basis, before (73.7) [tube:comm]. -/
private theorem cut_eq (hn : 32 ≤ n) {lam t : ℝ} (h0 : 0 < lam) {z : Plane} {ω : Plane → ℝ}
    {w p₀ : Plane → ℂ}
    (h : TubeEq lam n t z ω w p₀) :
    (tubeOp (lam * n) (tubeRead n z ω)).mulVec (tubeCutHat n (3 / 16) z w) -
        (t : ℂ) • tubeCutHat n (3 / 16) z w =
      tubeCutHat n (3 / 16) z p₀ + tubeHat (tubeComm (tubeChi (3 / 16))
        fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x) := by
  unfold tubeCutHat
  rw [← tubeHat_op, ← hat_smul, ← hat_add, sub_eq_iff_eq_add, ← hat_add]
  refine congrArg tubeHat (funext fun y => ?_)
  simp only [tubeComm]
  have hself : ∀ x : Site n, ((tubeChi (3 / 16) x : ℝ) : ℂ) * ((tubeChi (1 / 16) x : ℂ) *
      tubeRead n z w x) = (tubeChi (3 / 16) x : ℂ) * tubeRead n z w x := by
    intro x
    by_cases hx : tubeChi (3 / 16) x = 0
    · simp [hx]
    · have := (tubeChi_facts n hn x).2.2.2 0 (Or.inl rfl) hx
      rw [add_zero] at this
      rw [this]; simp
  simp only [hself]
  by_cases hy : tubeChi (3 / 16) y = 0
  · simp [hy]
  have hc := fun e he => (tubeChi_facts n hn y).2.2.2 e he hy
  have h1 : tubeChi (1 / 16) y = 1 := by simpa using hc 0 (Or.inl rfl)
  obtain ⟨a1, a2, a3, a4⟩ := (tubeChi_facts n hn y).2.2.1 (by rw [h1]; norm_num)
  have : Fact (1 < n) := ⟨by omega⟩
  have v1 : ∀ a : ZMod n, a.val + 1 < n → (a + 1).val = a.val + 1 := fun a ha => by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_one]; exact ha
  have v2 : ∀ a : ZMod n, 1 ≤ a.val → (a - 1).val = a.val - 1 := fun a ha => by
    rw [ZMod.val_sub] <;> rw [ZMod.val_one]; exact ha
  have hE := h (z.1 + y.1.val, z.2 + y.2.val) (by
    simp only [square, Finset.mem_product, Finset.mem_Ico]; omega)
  have hsq : Real.sqrt (invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, ← inv_pow, Real.sqrt_sq (by positivity)]
  have r1 : tubeRead n z w (y + (1, 0)) = w ((z.1 + y.1.val, z.2 + y.2.val) + (1, 0)) := by
    simp only [tubeRead, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk]
    rw [v1 _ (by omega)]; push_cast; rw [add_assoc]
  have r2 : tubeRead n z w (y - (1, 0)) = w ((z.1 + y.1.val, z.2 + y.2.val) - (1, 0)) := by
    simp only [tubeRead, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk]
    rw [v2 _ (by omega)]; congr 2; omega
  have r3 : tubeRead n z w (y + (0, 1)) = w ((z.1 + y.1.val, z.2 + y.2.val) + (0, 1)) := by
    simp only [tubeRead, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk]
    rw [v1 _ (by omega)]; push_cast; rw [add_assoc]
  have r4 : tubeRead n z w (y - (0, 1)) = w ((z.1 + y.1.val, z.2 + y.2.val) - (0, 1)) := by
    simp only [tubeRead, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk]
    rw [v2 _ (by omega)]; congr 2; omega
  have hL : gridLap (fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x) y =
      (n : ℂ) ^ 2 * (4 * w (z.1 + y.1.val, z.2 + y.2.val) -
        (w ((z.1 + y.1.val, z.2 + y.2.val) + (1, 0)) + w ((z.1 + y.1.val, z.2 + y.2.val) - (1, 0)) +
        w ((z.1 + y.1.val, z.2 + y.2.val) + (0, 1)) +
        w ((z.1 + y.1.val, z.2 + y.2.val) - (0, 1)))) := by
    have c2 := hc (-(1, 0)) (by simp)
    have c4 := hc (-(0, 1)) (by simp)
    rw [← sub_eq_add_neg] at c2 c4
    simp only [gridLap, nbrSum]
    rw [h1, hc (1, 0) (by simp), c2, hc (0, 1) (by simp), c4, r1, r2, r3, r4]
    simp only [Complex.real_smul, tubeRead]
    push_cast; ring
  rw [hL]
  simp only [planeApply, hsq] at hE
  simp only [tubeRead]
  rw [← hE]
  push_cast
  field_simp
  ring


/-- The dyadic size is at least the power of the frequency, §73.2 [tube:aux]. -/
private theorem size_pow {A : ℕ} {k : ℝ} (hk : 1 ≤ k) : k ^ A ≤ tubeSize A k := by
  have hk0 : 0 < k := by linarith
  have h1 : A * Real.logb 2 k ≤ (⌈A * Real.logb 2 k⌉₊ : ℕ) := Nat.le_ceil _
  calc k ^ A = (2 : ℝ) ^ (A * Real.logb 2 k) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0,
          Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((⌈A * Real.logb 2 k⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = _ := by rw [Real.rpow_natCast, tubeSize]; push_cast; rfl


/-- (73.8) [tube:low] at `m = 1` for the cutoffs, multiplied by the size `m` of the solution and the
source. The exponent `A` is chosen after an absolute one, and `k₀` after `A` and `C₂`. -/
theorem tube_low : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ C₂ : ℝ, ∃ k₀ : ℝ, 1 ≤ k₀ ∧
    ∀ (lam k t m : ℝ) (n : ℕ) [NeZero n], 0 < lam → 1 ≤ lam * n → lam * n ≤ k → k₀ ≤ k →
    tubeSize A k ^ 8 ≤ n ^ 3 → |t| ≤ C₂ * k ^ 2 → 0 ≤ m →
    ∀ (z : Plane) (ω : Plane → ℝ) (w p₀ : Plane → ℂ), tubeB (tubeRead n z ω) ≤ k ^ 2 →
      TubeEq lam n t z ω w p₀ → tubeMass n z w ≤ m ^ 2 → tubeMass n z p₀ ≤ m ^ 2 →
        let f := tubeCutHat n (3 / 16) z w
        let y := tubeCut (tubeSize A k) f
        tubeSob 0 (f - y) ≤ m * (k ^ 10)⁻¹ ∧ ∀ ζ : Site n → ℂ, tubeCut (tubeSize A k) ζ = ζ →
          ‖star ζ ⬝ᵥ ((tubeLow (tubeSize A k) (lam * n) (tubeRead n z ω)).mulVec y - (t : ℂ) • y) -
              star ζ ⬝ᵥ (tubeCutHat n (3 / 16) z p₀ + tubeHat (tubeComm (tubeChi (3 / 16))
                fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x))‖ ≤
            m * (k ^ 10)⁻¹ * tubeSob 1 ζ := by
  obtain ⟨c₀, C, D, hc₀, hC, hpr⟩ := tube_pair
  obtain ⟨C', D', hC', he⟩ := tube_energy
  obtain ⟨Cr, hCr, hr⟩ := tube_comm_rough
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + C + C' + Cr := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = D + D' + 2 := ⟨_, rfl⟩
  refine ⟨8 * (5 * q + 11), fun A hA C₂ => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = G * (2 * (1 + |C₂|)) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]; exact one_le_mul_of_one_le_of_one_le hG1 (by linarith [abs_nonneg C₂])
  refine ⟨max (max 8 (1 / c₀)) (3 * M ^ q), (by norm_num : (1 : ℝ) ≤ 8).trans
    ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro lam k t m n _ h0 hb1 hbk hk hN ht hm z ω w p₀ hBk heq hw hp
  have hk8 : 8 ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hkc : 1 / c₀ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hkM : 3 * M ^ q ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  set N := tubeSize A k with hNdef
  set b := lam * n with hb
  set V := tubeRead n z ω with hV
  have hB1 : 1 ≤ tubeB V := (tubeB_continuous n).2 _
  have hNk : k ^ A ≤ N := size_pow hk1
  have hN8 : (8 : ℝ) ≤ N := by
    refine hk8.trans (le_trans ?_ hNk)
    exact le_self_pow₀ hk1 (by omega)
  have hN8' : 8 ≤ N := by exact_mod_cast hN8
  have hN0 : (0 : ℝ) < N := by linarith
  have hNn : 16 * N < n := by
    by_contra hcon
    have h1 : n ^ 3 ≤ (16 * N) ^ 3 := Nat.pow_le_pow_left (not_lt.1 hcon) 3
    have h2 : N ^ 3 * N ^ 5 ≤ N ^ 3 * 4096 := by
      calc _ = N ^ 8 := by ring
        _ ≤ (16 * N) ^ 3 := hN.trans h1
        _ = _ := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h4 : 8 ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hN8' 5
    omega
  have hn32 : 32 ≤ n := by omega
  -- the polynomial factor
  obtain ⟨X, hX⟩ : ∃ X, X = G * ((1 + b) * (1 + |t|) * tubeB V) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by linarith
  have hY1 : 1 ≤ (1 + b) * (1 + |t|) * tubeB V :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (by linarith [abs_nonneg t])) hB1
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_mul_of_one_le_of_one_le hG1 hY1
  have hbB : b * tubeB V ≤ (1 + b) * (1 + |t|) * tubeB V := by
    have : b ≤ (1 + b) * (1 + |t|) := by nlinarith [abs_nonneg t]
    gcongr
  have hXk : X ≤ M * k ^ 5 := by
    have h1 : 1 + b ≤ 2 * k := by linarith
    have h2 : 1 + |t| ≤ (1 + |C₂|) * k ^ 2 := by
      have h3 : C₂ * k ^ 2 ≤ |C₂| * k ^ 2 := by gcongr; exact le_abs_self _
      nlinarith [one_le_pow₀ hk1 (n := 2)]
    rw [hX, hM]
    calc _ ≤ G * (2 * k * ((1 + |C₂|) * k ^ 2) * k ^ 2) := by gcongr
      _ = _ := by ring
  have hsmall : (N : ℝ) ^ (-(1 / 8) : ℝ) * (3 * X ^ q) ≤ (k ^ 10)⁻¹ := by
    have h1 : (N : ℝ) ^ (-(1 / 8) : ℝ) ≤ (k ^ (5 * q + 11))⁻¹ := by
      calc (N : ℝ) ^ (-(1 / 8) : ℝ) ≤ (k ^ (8 * (5 * q + 11))) ^ (-(1 / 8) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              ((pow_le_pow_right₀ hk1 hA).trans hNk) (by norm_num)
        _ = _ := by
            rw [Real.rpow_neg (by positivity), mul_comm 8, pow_mul, one_div,
              show (8 : ℝ)⁻¹ = ((8 : ℕ) : ℝ)⁻¹ by norm_num,
              Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
    calc _ ≤ (k ^ (5 * q + 11))⁻¹ * (3 * (M * k ^ 5) ^ q) := by gcongr
      _ = (k ^ 10)⁻¹ * (3 * M ^ q / k) := by
          rw [mul_pow, ← pow_mul, pow_add, show (11 : ℕ) = 10 + 1 from rfl, pow_succ k 10]
          field_simp
      _ ≤ (k ^ 10)⁻¹ * 1 := by gcongr; rwa [div_le_one hk0]
      _ = _ := mul_one _
  have hf : ∀ a, a = 1 / 16 ∨ a = 3 / 16 → tubeSob (3 / 4) (tubeCutHat n a z w) ≤ X ^ D' * m := by
    intro a ha
    refine (he lam n h0 hn32 a t m ha hm z ω w p₀ heq hw hp).trans ?_
    gcongr
    rw [hX]; gcongr; rw [hG]; linarith
  have hp0 : tubeSob 0 (tubeCutHat n (3 / 16) z p₀) ≤ m :=
    abs_le_of_sq_le_sq' ((sob_zero _).trans_le ((cut_mass hn32 _ z p₀).trans hp)) hm |>.2
  have hNN : ∀ s : ℝ, s ≤ 5 / 8 → (N : ℝ) ^ (s - 3 / 4) ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hNg : 0 ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) := by positivity
  have hpw : ∀ i ≤ q, X ^ i ≤ X ^ q := fun i hi => pow_le_pow_right₀ hX1 hi
  refine ⟨?_, fun ζ hζ => ?_⟩
  · refine (sob_high (N := N) (by omega) (by norm_num) fun p hp => by
      simp only [Pi.sub_apply, tubeCut]; rw [ite_eq_left hp, sub_self]).trans ?_
    have h1 : tubeSob (3 / 4) (tubeCutHat n (3 / 16) z w - tubeCut N (tubeCutHat n (3 / 16) z w)) ≤
        X ^ q * m := by
      refine le_trans ?_ ((hf _ (Or.inr rfl)).trans
        (mul_le_mul_of_nonneg_right (hpw D' (by omega)) hm))
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
      have := freq_nonneg p
      gcongr
      simp only [Pi.sub_apply, tubeCut]
      split_ifs
      · simp
      · simp
    have hXq : 0 ≤ X ^ q := by positivity
    calc _ ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ q * m) := by
          refine mul_le_mul (hNN 0 (by norm_num)) h1 (sob_nonneg _ _) hNg
      _ ≤ m * ((N : ℝ) ^ (-(1 / 8) : ℝ) * (3 * X ^ q)) := by
          nlinarith [mul_nonneg (mul_nonneg hNg hXq) hm]
      _ ≤ _ := by gcongr
  -- the test vector and its extension
  have hsm : b * tubeB V * (N : ℝ) ^ (-(3 / 4) : ℝ) ≤ c₀ := by
    have h1 : (N : ℝ) ^ (-(3 / 4) : ℝ) ≤ (k ^ 4)⁻¹ := by
      calc (N : ℝ) ^ (-(3 / 4) : ℝ) ≤ (k ^ 8) ^ (-(3 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              ((pow_le_pow_right₀ hk1 (by omega)).trans hNk) (by norm_num)
        _ = (k ^ 6)⁻¹ := by
            rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hk0.le,
              ← Real.rpow_natCast]; norm_num
        _ ≤ _ := by gcongr; norm_num
    calc _ ≤ k * k ^ 2 * (k ^ 4)⁻¹ := by gcongr
      _ = 1 / k := by field_simp
      _ ≤ c₀ := by rw [div_le_comm₀ hk0 hc₀]; exact hkc
  obtain ⟨g, hg1, -, hg3, hg4⟩ := hpr n N _ b rfl hN8' hNn hb0 V hsm ζ hζ
  set f := tubeCutHat n (3 / 16) z w with hfdef
  set R := tubeCutHat n (3 / 16) z p₀ + tubeHat (tubeComm (tubeChi (3 / 16))
    fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x) with hR
  have hE : (tubeOp b V).mulVec f - (t : ℂ) • f = R := cut_eq hn32 h0 heq
  have h1 := hg4 t f
  rw [hE] at h1
  have hζ1 := sob_nonneg 1 ζ
  have hz0 : tubeSob 0 ζ ≤ tubeSob 1 ζ := sob_mono (by norm_num) ζ
  have hz5 : tubeSob (5 / 8) ζ ≤ tubeSob 1 ζ := sob_mono (by norm_num) ζ
  have hlow : ∀ p, lattice_shell p < N → (g - ζ) p = 0 := fun p hp => by
    have := congrFun hg1 p
    simp only [tubeCut, hp, ite_true] at this
    simp [this]
  have hd : tubeSob (3 / 4) (g - ζ) ≤ X * tubeSob 1 ζ := by
    refine hg3.trans ?_
    refine mul_le_mul ?_ hz0 (sob_nonneg _ _) (by linarith)
    rw [mul_assoc, hX]
    exact mul_le_mul (by rw [hG]; linarith) hbB (by positivity) (by linarith)
  have hXi : ∀ i, 0 ≤ X ^ i := fun i => by positivity
  have t1 : ‖star g ⬝ᵥ R - star ζ ⬝ᵥ ((tubeLow N b V).mulVec (tubeCut N f) -
      (t : ℂ) • tubeCut N f)‖ ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ q * (m * tubeSob 1 ζ)) := by
    refine h1.trans ?_
    have e1 : (C * ((1 + b) * (1 + |t|) * tubeB V)) ^ D ≤ X ^ D := by
      rw [hX]; gcongr; rw [hG]; linarith
    calc _ ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) * X ^ D * tubeSob 1 ζ * (X ^ D' * m) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left e1 hNg) hz5 (sob_nonneg _ _)
            (mul_nonneg hNg (hXi _))) (hf _ (Or.inr rfl)) (sob_nonneg _ _)
            (mul_nonneg (mul_nonneg hNg (hXi _)) hζ1)
      _ = (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ (D + D') * (m * tubeSob 1 ζ)) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; omega
  have t2 : ‖star (g - ζ) ⬝ᵥ tubeCutHat n (3 / 16) z p₀‖ ≤
      (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ q * (m * tubeSob 1 ζ)) := by
    refine (dot_le _ _).trans ?_
    calc _ ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) * (X * tubeSob 1 ζ) * m := by
          refine mul_le_mul ((sob_high (N := N) (by omega) (by norm_num) hlow).trans
            (mul_le_mul (hNN 0 (by norm_num)) hd (sob_nonneg _ _) hNg)) hp0 (sob_nonneg _ _)
            (mul_nonneg hNg (mul_nonneg (by linarith) hζ1))
      _ = (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ 1 * (m * tubeSob 1 ζ)) := by ring
      _ ≤ _ := by gcongr; omega
  have t3 : ‖star (g - ζ) ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16))
      fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x)‖ ≤
      (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ q * (m * tubeSob 1 ζ)) := by
    refine (hr n _ _).trans ?_
    have hCX : Cr ≤ X := by
      rw [hX]; refine le_trans ?_ (le_mul_of_one_le_right (by linarith) hY1); rw [hG]; linarith
    calc _ ≤ X * ((N : ℝ) ^ (-(1 / 8) : ℝ) * (X * tubeSob 1 ζ)) * (X ^ D' * m) := by
          refine mul_le_mul (mul_le_mul hCX ((sob_high (N := N) (by omega) (by norm_num) hlow).trans
            (mul_le_mul (hNN (1 / 4) (by norm_num)) hd (sob_nonneg _ _) hNg)) (sob_nonneg _ _)
            (by linarith)) (hf _ (Or.inl rfl)) (sob_nonneg _ _)
            (mul_nonneg (by linarith) (mul_nonneg hNg (mul_nonneg (by linarith) hζ1)))
      _ = (N : ℝ) ^ (-(1 / 8) : ℝ) * (X ^ (D' + 2) * (m * tubeSob 1 ζ)) := by ring
      _ ≤ _ := by gcongr; omega
  have hsplit : star ζ ⬝ᵥ ((tubeLow N b V).mulVec (tubeCut N f) - (t : ℂ) • tubeCut N f) -
      star ζ ⬝ᵥ R = -(star g ⬝ᵥ R - star ζ ⬝ᵥ ((tubeLow N b V).mulVec (tubeCut N f) -
      (t : ℂ) • tubeCut N f)) + (star (g - ζ) ⬝ᵥ tubeCutHat n (3 / 16) z p₀ +
      star (g - ζ) ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16))
        fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x)) := by
    rw [← dotProduct_add, ← hR, star_sub, sub_dotProduct]; ring
  change ‖star ζ ⬝ᵥ ((tubeLow N b V).mulVec (tubeCut N f) - (t : ℂ) • tubeCut N f) -
      star ζ ⬝ᵥ R‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have t4 := norm_add_le (star (g - ζ) ⬝ᵥ tubeCutHat n (3 / 16) z p₀)
      (star (g - ζ) ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16))
        fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x))
  have t5 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hm hζ1)
  calc _ ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) * (3 * X ^ q) * (m * tubeSob 1 ζ) := by linarith
    _ ≤ _ := t5
    _ = _ := by ring

/-! ### The weighted bound, §73.3 [tube:level] and §73.4 [tube:annulus] -/

/-- The form of the low operator split into its diagonal and `X`, §73.2 [tube:aux]. -/
private theorem low_split {N : ℕ} {k μ b t : ℝ} (hk : 0 < k) (V : Site n → ℝ) {ζ y : Site n → ℂ}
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


/-- The numerical end of the weighted bound, §73.4 [tube:annulus]. -/
private theorem resolve_num {K k m m₀ Q : ℝ} (hK : 0 ≤ K) (hk : 1 ≤ k) (hm : 0 ≤ m) (hm₀ : 0 ≤ m₀)
    (hQ : 0 ≤ Q) (h : 7 / 8 * Q ^ 2 ≤ 3 * k * m ^ 2 + m * m₀ +
      (K * m + (m + m₀) * k⁻¹) * (Q + 2 * k * m)) :
    Q ^ 2 ≤ (4 * (K + 2) * (Real.sqrt k * m + m₀ / Real.sqrt k)) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hs := Real.sq_sqrt hk0.le
  have hs1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk
  set s := Real.sqrt k
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = s * m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = m₀ / s := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hma : m ≤ a := by rw [ha]; nlinarith
  have e1 : k * m ^ 2 = a ^ 2 := by rw [ha, ← hs]; ring
  have e2 : m * m₀ = a * c := by rw [ha, hc]; field_simp
  have e3 : m₀ * k⁻¹ ≤ c := by
    rw [hc, ← hs, div_eq_mul_inv]
    gcongr; exact le_self_pow₀ hs1 (by norm_num)
  have e4 : m * k⁻¹ ≤ m := mul_le_of_le_one_right hm (inv_le_one_of_one_le₀ hk)
  have e5 : (K * m + (m + m₀) * k⁻¹) * (Q + 2 * k * m) ≤
      ((K + 1) * a + c) * Q + 2 * ((K + 1) * a ^ 2 + a * c) := by
    have f1 : (K * m + (m + m₀) * k⁻¹) * Q ≤ ((K + 1) * a + c) * Q := by
      refine mul_le_mul_of_nonneg_right ?_ hQ
      nlinarith [mul_le_mul_of_nonneg_left hma hK]
    have f2 : (K * m + (m + m₀) * k⁻¹) * (2 * k * m) ≤ 2 * ((K + 1) * a ^ 2 + a * c) := by
      have : (K * m + (m + m₀) * k⁻¹) * (2 * k * m) = 2 * (K * (k * m ^ 2) + m ^ 2 + m * m₀) := by
        field_simp; ring
      rw [this, e1, e2]
      nlinarith [pow_le_pow_left₀ hm hma 2]
    linarith
  have h2 : 7 / 8 * Q ^ 2 ≤ (K + 1) * (a + c) * Q + (2 * K + 8) * (a + c) ^ 2 := by
    rw [mul_assoc 3, e1, e2] at h
    have g1 : ((K + 1) * a + c) * Q ≤ (K + 1) * (a + c) * Q := by
      gcongr; nlinarith [mul_nonneg hK hc0]
    have g2 : 3 * a ^ 2 + a * c + 2 * ((K + 1) * a ^ 2 + a * c) ≤ (2 * K + 8) * (a + c) ^ 2 := by
      nlinarith [mul_nonneg ha0 hc0, sq_nonneg c, mul_nonneg hK (mul_nonneg ha0 hc0),
        mul_nonneg hK (sq_nonneg c), sq_nonneg a]
    linarith
  rw [← ha, ← hc]
  refine pow_le_pow_left₀ hQ ?_ 2
  by_contra hcon
  push Not at hcon
  set S := a + c
  have hS : 0 ≤ S := by positivity
  have g3 : (K + 1) * S * Q ≤ 1 / 4 * Q * Q := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) hQ
  have g4 : (2 * K + 8) * S ^ 2 ≤ 1 / 4 * Q ^ 2 := by
    have : (4 * (K + 2) * S) ^ 2 ≤ Q ^ 2 := by gcongr
    nlinarith [mul_nonneg hK (sq_nonneg S), mul_nonneg (mul_nonneg hK hK) (sq_nonneg S)]
  have : 0 < Q := lt_of_le_of_lt (by positivity) hcon
  nlinarith


/-- The diagonal term of the low operator together with the shift of the energy is at most `2k` when
`b² log k` is small against `k`, §73.3 [tube:level]. -/
private theorem diag_shift {A N : ℕ} {Cd k μ t b : ℝ} (hCd : 0 < Cd) (hk : 1 ≤ k) (hk2 : 2 ≤ k)
    (hN : N = tubeSize A k) (hblog : b ^ 2 * Real.log k ≤ (Cd * (A + 2))⁻¹ * k)
    (htμ : |t - μ| ≤ k / 2) {d : ℝ} (d1 : 0 ≤ d) (d2 : d ≤ Cd * Real.log (2 * N))
    (hN0 : 0 < (N : ℝ)) : |b ^ 2 * d + (μ - t)| ≤ 2 * k := by
  have hk0 : 0 < k := by linarith
  have g1 : Real.log (2 * N) ≤ (A + 2) * Real.log k := by
    have g2 : (N : ℝ) ≤ 2 * k ^ A := by
      rw [hN, tubeSize]
      push_cast
      have hc : (⌈A * Real.logb 2 k⌉₊ : ℝ) ≤ A * Real.logb 2 k + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (by positivity)
          (Real.logb_nonneg one_lt_two hk))).le
      calc (2 : ℝ) ^ ⌈A * Real.logb 2 k⌉₊ = (2 : ℝ) ^ ((⌈A * Real.logb 2 k⌉₊ : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (A * Real.logb 2 k + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
        _ = _ := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (A : ℝ),
              Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0,
              Real.rpow_natCast]; ring
    calc Real.log (2 * N) ≤ Real.log (k ^ (A + 2)) := by
          refine Real.log_le_log (by positivity) ?_
          have h4 : (4 : ℝ) ≤ k ^ 2 := by nlinarith
          rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left h4 (pow_pos hk0 A).le]
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have g3 : b ^ 2 * d ≤ k := by
    calc _ ≤ b ^ 2 * (Cd * ((A + 2) * Real.log k)) := by
          gcongr; exact d2.trans (by gcongr)
      _ = Cd * (A + 2) * (b ^ 2 * Real.log k) := by ring
      _ ≤ Cd * (A + 2) * ((Cd * (A + 2))⁻¹ * k) := by gcongr
      _ = k := by field_simp
  have g4 : 0 ≤ b ^ 2 * d := mul_nonneg (sq_nonneg b) d1
  have := abs_le.1 htμ
  rw [abs_le]; constructor <;> linarith


/-- The weighted bound `‖W^{1/2} y‖ ≤ C (k^{1/2} ‖w‖ + k^{-1/2} ‖p₀‖)` for the low part `y` of the
localized solution when `b ‖X‖ ≤ 1/8`, §73.3 [tube:level] and §73.4 [tube:annulus]. -/
theorem tube_resolve : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ c₀ C k₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (lam k μ t m m₀ : ℝ) (n : ℕ) [NeZero n], 0 < lam → 1 ≤ lam * n → lam * n ≤ k → k₀ ≤ k →
    tubeSize A k ^ 8 ≤ n ^ 3 → k ^ 2 / 2 ≤ μ → μ ≤ 2 * k ^ 2 → |t - μ| ≤ k / 2 →
    (lam * n) ^ 2 * Real.log k ≤ c₀ * k → 0 ≤ m → 0 ≤ m₀ →
    ∀ (z : Plane) (ω : Plane → ℝ) (w p₀ : Plane → ℂ), tubeB (tubeRead n z ω) ≤ k ^ 2 →
      lam * n * tubeNorm (tubeX (tubeSize A k) k μ (tubeRead n z ω)) ≤ 1 / 8 →
      TubeEq lam n t z ω w p₀ → tubeMass n z w ≤ m ^ 2 → tubeMass n z p₀ ≤ m₀ ^ 2 →
        ∑ p, tubeWt k μ p * ‖tubeCut (tubeSize A k) (tubeCutHat n (3 / 16) z w) p‖ ^ 2 ≤
          (C * (Real.sqrt k * m + m₀ / Real.sqrt k)) ^ 2 := by
  obtain ⟨A₀, hl⟩ := tube_low
  obtain ⟨Cc, hCc, hc⟩ := tube_comm
  obtain ⟨Cd, hCd, hd⟩ := tubeDiag_bounds
  refine ⟨max A₀ 1, fun A hA => ?_⟩
  obtain ⟨k₀, hk₀, hl⟩ := hl A ((le_max_left _ _).trans hA) 3
  have hA1 : 1 ≤ A := (le_max_right _ _).trans hA
  refine ⟨(Cd * (A + 2))⁻¹, 4 * (Cc + 2), max k₀ 8, by positivity, by positivity,
    hk₀.trans (le_max_left _ _), ?_⟩
  intro lam k μ t m m₀ n _ h0 hb1 hbk hk hN hμ1 hμ2 htμ hblog hm hm₀ z ω w p₀ hBk hXs heq hw hp
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have ht : |t| ≤ 3 * k ^ 2 := by
    rw [abs_le]; have := abs_le.1 htμ; constructor <;> nlinarith
  obtain ⟨-, h1⟩ := hl lam k t (m + m₀) n h0 hb1 hbk ((le_max_left _ _).trans hk) hN ht
    (by positivity) z ω w p₀ hBk heq (hw.trans (by gcongr; linarith))
    (hp.trans (by gcongr; linarith))
  set N := tubeSize A k with hNdef
  set b := lam * n with hb
  set V := tubeRead n z ω with hV
  have hNk : k ≤ N := (le_self_pow₀ hk1 (by omega)).trans (size_pow hk1)
  have hn32 : 32 ≤ n := by
    by_contra hcon
    have g1 : (N : ℝ) ^ 8 ≤ (n : ℝ) ^ 3 := by exact_mod_cast hN
    have g2 : (n : ℝ) ≤ 32 := by exact_mod_cast (not_le.1 hcon).le
    have g3 : (8 : ℝ) ^ 8 ≤ (N : ℝ) ^ 8 := by gcongr; linarith
    have g4 : (n : ℝ) ^ 3 ≤ 32 ^ 3 := by gcongr
    norm_num at g3 g4; linarith
  set f := tubeCutHat n (3 / 16) z w with hf
  set y := tubeCut N f with hy
  have hyy : tubeCut N y = y := by
    funext p; simp only [hy, tubeCut]; split_ifs <;> rfl
  let s : Site n → ℝ := fun p => if 0 ≤ gridSymbol p - μ then 1 else -1
  have hs1 : ∀ p, |s p| = 1 := fun p => by simp only [s]; split_ifs <;> simp
  have hsa : ∀ p, s p * (gridSymbol p - μ) = |gridSymbol p - μ| := fun p => by
    simp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  let ζ : Site n → ℂ := fun p => (s p : ℂ) * y p
  have hζn : ∀ p, ‖ζ p‖ = ‖y p‖ := fun p => by
    simp only [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs1, one_mul]
  have hζζ : tubeCut N ζ = ζ := by
    funext p; have := congrFun hyy p
    simp only [tubeCut] at this ⊢
    split_ifs with h
    · rfl
    · rw [ite_eq_right h] at this; simp only [ζ, ← this, mul_zero]
  have hsob : ∀ r, tubeSob r ζ = tubeSob r y := fun r => by simp only [tubeSob, hζn]
  have h2 := h1 ζ hζζ
  have hW0 : ∀ p : Site n, 0 < tubeWt k μ p := fun p => by unfold tubeWt; positivity
  set Q := Real.sqrt (∑ p, tubeWt k μ p * ‖y p‖ ^ 2) with hQ
  have hQ2 : Q ^ 2 = ∑ p, tubeWt k μ p * ‖y p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun p _ => by have := hW0 p; positivity)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hym : ∑ p, ‖y p‖ ^ 2 ≤ m ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) ((cut_mass hn32 (3 / 16) z w).trans hw)
    simp only [hy, tubeCut]; split_ifs
    · rfl
    · simp
  have hy0 : tubeSob 0 y ≤ m := abs_le_of_sq_le_sq' ((sob_zero y).trans_le hym) hm |>.2
  have hp0 : tubeSob 0 (tubeCutHat n (3 / 16) z p₀) ≤ m₀ :=
    abs_le_of_sq_le_sq' ((sob_zero _).trans_le ((cut_mass hn32 _ z p₀).trans hp)) hm₀ |>.2
  have hg : Real.sqrt (∑ x, ‖(tubeChi (1 / 16) x : ℂ) * tubeRead n z w x‖ ^ 2) ≤ m := by
    refine Real.sqrt_le_iff.2 ⟨hm, le_trans (le_of_eq ?_)
      ((cut_mass hn32 (1 / 16) z w).trans hw)⟩
    rw [tubeCutHat, (tubeHat_inv _).2.2]
  have hy1 : tubeSob 1 y ≤ Q + 2 * k * m := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have g1 : tubeSob 1 y ^ 2 ≤ Q ^ 2 + (2 * k) ^ 2 * m ^ 2 := by
      rw [sob_sq, hQ2]
      calc _ ≤ ∑ p, (tubeWt k μ p * ‖y p‖ ^ 2 + (2 * k) ^ 2 * ‖y p‖ ^ 2) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Real.rpow_one, ← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have g2 := (gridSymbol_bounds p).1
            have g3 := le_abs_self (gridSymbol p - μ)
            unfold tubeWt; nlinarith [abs_nonneg (gridSymbol p - μ), freq_nonneg p]
        _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr
    nlinarith [mul_nonneg hQ0 (mul_nonneg hk0.le hm)]
  -- the diagonal
  have hdg : ∀ p : Site n, lattice_shell p < N → |b ^ 2 * tubeDiag N p + (μ - t)| ≤ 2 * k :=
    fun p hp => diag_shift hCd hk1 (by linarith) hNdef hblog htμ (hd n N p hp).1 (hd n N p hp).2
      (hk0.trans_le hNk)
  -- the split
  rw [low_split (μ := μ) hk0 V hyy hζζ] at h2
  set P := star ζ ⬝ᵥ (tubeCutHat n (3 / 16) z p₀ + tubeHat (tubeComm (tubeChi (3 / 16))
    fun x => (tubeChi (1 / 16) x : ℂ) * tubeRead n z w x)) with hP
  have hPn : ‖P‖ ≤ m * m₀ + Cc * (Q + 2 * k * m) * m := by
    rw [hP, dotProduct_add]
    refine (norm_add_le _ _).trans (add_le_add ((dot_le _ _).trans ?_) ((hc n _ _).trans ?_))
    · rw [hsob]; exact mul_le_mul hy0 hp0 (sob_nonneg _ _) hm
    · rw [hsob]; gcongr
  have hXn : ‖(b : ℂ) * star (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * ζ p) ⬝ᵥ
        (tubeX N k μ V).mulVec fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * y p‖ ≤
      1 / 8 * Q ^ 2 := by
    have g1 : ∀ v : Site n → ℂ, (∀ p, ‖v p‖ = ‖y p‖) →
        tubeSob 0 (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * v p) = Q := by
      intro v hv
      rw [tubeSob, hQ]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.rpow_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hW0 p).le, hv]
    have g2 := (tubeNorm_facts n N k μ).2 V (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * ζ p)
      (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * y p)
    rw [g1 ζ hζn, g1 y fun _ => rfl] at g2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ b * (tubeNorm (tubeX N k μ V) * Q * Q) := by gcongr
      _ = b * tubeNorm (tubeX N k μ V) * Q ^ 2 := by ring
      _ ≤ _ := by gcongr
  set S := ∑ p, star (ζ p) *
    (((gridSymbol p - μ) + b ^ 2 * tubeDiag N p + (μ - t) : ℝ) : ℂ) * y p with hS
  have hSr : Q ^ 2 - 3 * k * m ^ 2 ≤ ‖S‖ := by
    refine le_trans ?_ (Complex.re_le_norm S)
    have g1 : ∀ p, (tubeWt k μ p * ‖y p‖ ^ 2 - 3 * k * ‖y p‖ ^ 2) ≤ (star (ζ p) *
        (((gridSymbol p - μ) + b ^ 2 * tubeDiag N p + (μ - t) : ℝ) : ℂ) * y p).re := by
      intro p
      by_cases hp : lattice_shell p < N
      · have g2 : (star (ζ p) * (((gridSymbol p - μ) + b ^ 2 * tubeDiag N p + (μ - t) : ℝ) : ℂ) *
            y p) = ((s p * ((gridSymbol p - μ) + (b ^ 2 * tubeDiag N p + (μ - t))) *
              ‖y p‖ ^ 2 : ℝ) : ℂ) := by
          simp only [ζ, star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast
          rw [← Complex.conj_mul']; ring
        rw [g2, Complex.ofReal_re, ← sub_mul]
        gcongr
        rw [mul_add, hsa]
        have g3 : |s p * (b ^ 2 * tubeDiag N p + (μ - t))| ≤ 2 * k := by
          rw [abs_mul, hs1, one_mul]; exact hdg p hp
        have := (abs_le.1 g3).1
        unfold tubeWt; linarith
      · have : y p = 0 := by rw [← hyy]; simp only [tubeCut, hp, ite_false]
        simp [this]
    rw [hS, Complex.re_sum]
    refine le_trans ?_ (Finset.sum_le_sum fun p _ => g1 p)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hQ2]
    have : 3 * k * ∑ p, ‖y p‖ ^ 2 ≤ 3 * k * m ^ 2 := by gcongr
    linarith
  rw [← hQ2]
  refine resolve_num hCc.le hk1 hm hm₀ hQ0 ?_
  set Y := (b : ℂ) * star (fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * ζ p) ⬝ᵥ
    (tubeX N k μ V).mulVec fun p => ((Real.sqrt (tubeWt k μ p) : ℝ) : ℂ) * y p
  have h3 : ‖S‖ ≤ ‖S + Y - P‖ + ‖Y‖ + ‖P‖ := by
    have : S = (S + Y - P) - Y + P := by ring
    calc ‖S‖ = ‖(S + Y - P) - Y + P‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have h4 : ‖S + Y - P‖ ≤ (m + m₀) * k⁻¹ * (Q + 2 * k * m) := by
    refine h2.trans ?_
    rw [hsob]
    have i1 : (k ^ 10)⁻¹ ≤ k⁻¹ := inv_anti₀ hk0 (le_self_pow₀ hk1 (by norm_num))
    exact mul_le_mul (mul_le_mul_of_nonneg_left i1 (by positivity)) hy1 (sob_nonneg _ _)
      (by positivity)
  nlinarith

end AndersonEdge
