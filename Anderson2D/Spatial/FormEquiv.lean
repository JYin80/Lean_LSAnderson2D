module

public import Anderson2D.Spatial.Endpoint

/-!
# Form equivalence along a track

The energy of the evolved data is comparable to the cell Dirichlet form on every comparable grid
(6.17), from the endpoint comparison, the jump pairing and the interpolation estimate (6.16).
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

/-! ### The bilinear interpolant of the level-`m` means -/

section Interpolant

/-- The integer box `[-R, R]²` of offsets. -/
def formEquiv_box (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

/-- `S_R(Q) = ∑_{|b|_∞ ≤ R} |v(Q + b) − v(Q)|`, the differences of `v` around `Q`. -/
def formEquiv_S {M : ℕ} (v : Site M → ℝ) (R : ℕ) (Q : Site M) : ℝ :=
  ∑ b ∈ formEquiv_box R, |v (Q + interp_off b) - v Q|

/-- The bilinear interpolant `u = ∑_Q v_Q φ_Q` of (6.16) on `X = (ℤ/2^n)²`, with the
level-`m` hats. -/
def formEquiv_interp (n m : ℕ) (v : Site (2 ^ (n - m)) → ℝ) (x : Site (2 ^ n)) : ℝ :=
  ∑ k, v k * interpHat n m k x

/-- A cyclic offset of absolute value the cyclic distance. -/
private theorem formEquiv_cyc_rep {N : ℕ} [NeZero N] (a b : ZMod N) :
    ∃ δ : ℤ, a = b + (δ : ZMod N) ∧ |δ| = (cyclicDist a b : ℤ) := by
  unfold cyclicDist
  rcases min_choice (a - b).val (b - a).val with h | h <;> rw [h]
  · refine ⟨(a - b).val, ?_, abs_of_nonneg (by positivity)⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · refine ⟨-((b - a).val : ℤ), ?_, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

/-- `2^n = 2^m 2^{n−m}`. -/
private theorem formEquiv_pow_split {n m : ℕ} (hm : m ≤ n) : (2 : ℕ) ^ n = 2 ^ m * 2 ^ (n - m) := by
  rw [← pow_add, Nat.add_sub_cancel' hm]

/-- A coordinate hat is nonzero only at the two corners of the square of its point. -/
private theorem formEquiv_hat1_ne {n m : ℕ} (p : ZMod (2 ^ (n - m))) (t : ZMod (2 ^ n))
    (h : interpHat1 n m p t ≠ 0) :
    ∃ b : ℤ, 0 ≤ b ∧ b ≤ 1 ∧ p = ((t.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + (b : ZMod _) := by
  by_cases h1 : p = ((t.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m)))
  · exact ⟨0, le_rfl, by norm_num, by rw [h1]; simp⟩
  by_cases h2 : p = ((t.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + 1
  · exact ⟨1, by norm_num, le_rfl, by rw [h2]; simp⟩
  exact absurd (by unfold interpHat1; simp [h1, h2]) h

/-- A hat is nonzero at `x` only if its square is `Q(x) + β`, `β ∈ {0, 1}²`. -/
private theorem formEquiv_hat_ne {n m : ℕ} (k : Site (2 ^ (n - m))) (x : Site (2 ^ n))
    (h : interpHat n m k x ≠ 0) :
    ∃ β : ℤ × ℤ, 0 ≤ β.1 ∧ β.1 ≤ 1 ∧ 0 ≤ β.2 ∧ β.2 ≤ 1 ∧ k = interpSq n m x + interp_off β := by
  have h1 : interpHat1 n m k.1 x.1 ≠ 0 := fun h0 => h (by simp [interpHat, h0])
  have h2 : interpHat1 n m k.2 x.2 ≠ 0 := fun h0 => h (by simp [interpHat, h0])
  obtain ⟨b1, a1, c1, e1⟩ := formEquiv_hat1_ne _ _ h1
  obtain ⟨b2, a2, c2, e2⟩ := formEquiv_hat1_ne _ _ h2
  exact ⟨(b1, b2), a1, c1, a2, c2, Prod.ext e1 e2⟩

/-- Squares of nearby points: if `dist(t, t') ≤ D` then `Q(t) = Q(t') + γ` with
`|γ| ≤ ⌊D/2^m⌋ + 1`. -/
private theorem formEquiv_sq_shift {n m : ℕ} (hm : m ≤ n) (t t' : ZMod (2 ^ n)) (D : ℕ)
    (hD : cyclicDist t t' ≤ D) :
    ∃ γ : ℤ, |γ| ≤ ((D / 2 ^ m : ℕ) : ℤ) + 1 ∧
      ((t.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) =
        ((t'.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + (γ : ZMod (2 ^ (n - m))) := by
  obtain ⟨δ, hδ, hδa⟩ := formEquiv_cyc_rep t t'
  have hP : 0 < 2 ^ m := by positivity
  obtain ⟨P, hPdef⟩ : ∃ P, 2 ^ m = P := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, 2 ^ (n - m) = M := ⟨_, rfl⟩
  have hsplit : 2 ^ n = P * M := by rw [← hPdef, ← hMdef, formEquiv_pow_split hm]
  rw [hPdef] at hP ⊢
  have hcast : (((t.val : ℕ) : ℤ) : ZMod (2 ^ n)) = (((t'.val : ℤ) + δ : ℤ) : ZMod (2 ^ n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hδ
  obtain ⟨K, hK⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast
  have h2n : ((2 ^ n : ℕ) : ℤ) = (P : ℤ) * M := by exact_mod_cast hsplit
  rw [h2n] at hK
  have hA := Nat.div_add_mod t'.val P
  have hB := Nat.div_add_mod t.val P
  have hr := Nat.mod_lt t'.val hP
  have hr' := Nat.mod_lt t.val hP
  have hq := Nat.lt_div_mul_add (a := D) hP
  obtain ⟨a, ha⟩ : ∃ a, t'.val / P = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, t.val / P = b := ⟨_, rfl⟩
  obtain ⟨r, hr0⟩ : ∃ r, t'.val % P = r := ⟨_, rfl⟩
  obtain ⟨r', hr0'⟩ : ∃ r', t.val % P = r' := ⟨_, rfl⟩
  obtain ⟨q, hq0⟩ : ∃ q, D / P = q := ⟨_, rfl⟩
  rw [ha, hr0] at hA
  rw [hb, hr0'] at hB
  rw [hr0] at hr
  rw [hr0'] at hr'
  rw [hq0] at hq
  have hδD : |δ| ≤ D := by rw [hδa]; exact_mod_cast hD
  refine ⟨(b : ℤ) - a + M * K, ?_, ?_⟩
  · have key : (P : ℤ) * ((b : ℤ) - a + M * K) = δ + r - r' := by
      have hA' : ((P : ℤ) * a + r) = (t'.val : ℤ) := by exact_mod_cast hA
      have hB' : ((P : ℤ) * b + r') = (t.val : ℤ) := by exact_mod_cast hB
      linear_combination hB' - hA' - hK
    have hq' : (D : ℤ) < q * P + P := by exact_mod_cast hq
    have hP' : (0 : ℤ) < P := by exact_mod_cast hP
    have hr1 : (r : ℤ) < P := by exact_mod_cast hr
    have hr1' : (r' : ℤ) < P := by exact_mod_cast hr'
    have hδ1 := abs_le.1 hδD
    rw [abs_le]
    constructor
    · by_contra hc
      rw [not_le] at hc
      have : (P : ℤ) * ((b : ℤ) - a + M * K) ≤ P * (-(q : ℤ) - 2) := by
        apply mul_le_mul_of_nonneg_left _ hP'.le; omega
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      have : (P : ℤ) * (q + 2) ≤ P * ((b : ℤ) - a + M * K) := by
        apply mul_le_mul_of_nonneg_left _ hP'.le; omega
      nlinarith
  · rw [hb, ha]
    have hM0 : ((M : ℕ) : ZMod (2 ^ (n - m))) = 0 := by rw [← hMdef]; exact ZMod.natCast_self _
    push_cast
    rw [hM0]
    ring


/-- The interpolant moves by at most `2D/2^m · S_R(Q(z))` over a distance `D`,
`R = ⌊D/2^m⌋ + 2`. -/
private theorem formEquiv_lip {n m : ℕ} (hm : m ≤ n) (v : Site (2 ^ (n - m)) → ℝ)
    (y z : Site (2 ^ n)) (D : ℕ) (hD : torusDist y z ≤ D) :
    |formEquiv_interp n m v y - formEquiv_interp n m v z| ≤
      2 * D / 2 ^ m * formEquiv_S v (D / 2 ^ m + 2) (interpSq n m z) := by
  classical
  set Q := interpSq n m z with hQ
  obtain ⟨q, hq⟩ : ∃ q, D / 2 ^ m = q := ⟨_, rfl⟩
  rw [hq]
  have hsum := interp_hat_sum n m
  have e : formEquiv_interp n m v y - formEquiv_interp n m v z =
      ∑ k, (v k - v Q) * (interpHat n m k y - interpHat n m k z) := by
    have h1 : ∑ k, (v k - v Q) * (interpHat n m k y - interpHat n m k z) =
        (∑ k, v k * interpHat n m k y) - (∑ k, v k * interpHat n m k z) -
          v Q * ((∑ k, interpHat n m k y) - ∑ k, interpHat n m k z) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hsum, hsum, sub_self, mul_zero, sub_zero]
    rfl
  rw [e]
  have hL : (0 : ℝ) ≤ 2 * D / 2 ^ m := by positivity
  have hterm : ∀ k, |(v k - v Q) * (interpHat n m k y - interpHat n m k z)| ≤
      2 * D / 2 ^ m *
        (if interpHat n m k y ≠ 0 ∨ interpHat n m k z ≠ 0 then |v k - v Q| else 0) := by
    intro k
    split_ifs with h
    · rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (interp_hat_lipschitz n m hm k y z).trans ?_
      have : (torusDist y z : ℝ) ≤ D := by exact_mod_cast hD
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [not_or, not_not, not_not] at h
      rw [h.1, h.2]
      simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [← Finset.sum_filter]
  have hsub : Finset.univ.filter (fun k => interpHat n m k y ≠ 0 ∨ interpHat n m k z ≠ 0) ⊆
      (formEquiv_box (q + 2)).image (fun b => Q + interp_off b) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_image]
    rcases hk.2 with h | h
    · obtain ⟨β, b1, b2, b3, b4, hk⟩ := formEquiv_hat_ne k y h
      obtain ⟨γ1, hγ1, e1⟩ := formEquiv_sq_shift hm y.1 z.1 D ((le_max_left _ _).trans hD)
      obtain ⟨γ2, hγ2, e2⟩ := formEquiv_sq_shift hm y.2 z.2 D ((le_max_right _ _).trans hD)
      rw [hq] at hγ1 hγ2
      refine ⟨(γ1 + β.1, γ2 + β.2), ?_, ?_⟩
      · simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc]
        rw [abs_le] at hγ1 hγ2
        push_cast
        omega
      · rw [hk]
        refine Prod.ext ?_ ?_
        · change ((z.1.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + ((γ1 + β.1 : ℤ) : ZMod _) =
            ((y.1.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + (β.1 : ZMod _)
          rw [e1]
          push_cast
          ring
        · change ((z.2.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + ((γ2 + β.2 : ℤ) : ZMod _) =
            ((y.2.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) + (β.2 : ZMod _)
          rw [e2]
          push_cast
          ring
    · obtain ⟨β, b1, b2, b3, b4, hk⟩ := formEquiv_hat_ne k z h
      refine ⟨β, ?_, hk.symm⟩
      simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc]
      push_cast
      omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
    (Finset.sum_image_le_of_nonneg fun _ _ => abs_nonneg _)

/-- The interpolant is within `S_1(Q(z))` of the value on the square of `z`. -/
private theorem formEquiv_val {n m : ℕ} (v : Site (2 ^ (n - m)) → ℝ) (z : Site (2 ^ n)) :
    |formEquiv_interp n m v z - v (interpSq n m z)| ≤ formEquiv_S v 1 (interpSq n m z) := by
  classical
  set Q := interpSq n m z with hQ
  have h1 : ∑ k, interpHat n m k z * (v k - v Q) =
      (∑ k, v k * interpHat n m k z) - v Q * ∑ k, interpHat n m k z := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [interp_hat_sum, mul_one] at h1
  have e : formEquiv_interp n m v z - v Q = ∑ k, interpHat n m k z * (v k - v Q) := by
    rw [h1]; rfl
  rw [e]
  have hterm : ∀ k, |interpHat n m k z * (v k - v Q)| ≤
      (if interpHat n m k z ≠ 0 then |v k - v Q| else 0) := by
    intro k
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (interp_hat_nonneg n m k z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (interp_hat_le_one n m k z)
    · rw [not_not] at h
      rw [h]
      simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
  rw [← Finset.sum_filter]
  have hsub : Finset.univ.filter (fun k => interpHat n m k z ≠ 0) ⊆
      (formEquiv_box 1).image (fun b => Q + interp_off b) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_image]
    obtain ⟨β, b1, b2, b3, b4, hk⟩ := formEquiv_hat_ne k z hk.2
    refine ⟨β, ?_, hk.symm⟩
    simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc]
    push_cast
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
    (Finset.sum_image_le_of_nonneg fun _ _ => abs_nonneg _)

/-- Minkowski's inequality for finite sums. -/
private theorem formEquiv_l2_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hf := Real.sqrt_nonneg (∑ i ∈ s, f i ^ 2)
  have hg := Real.sqrt_nonneg (∑ i ∈ s, g i ^ 2)
  have hf2 := Real.sq_sqrt (Finset.sum_nonneg (s := s) fun i _ => sq_nonneg (f i))
  have hg2 := Real.sq_sqrt (Finset.sum_nonneg (s := s) fun i _ => sq_nonneg (g i))
  have hcs : ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (f i))]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g))
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

/-- The `ℓ²` norm of the difference of `v` and its translate by `b`. -/
private theorem formEquiv_shift_l2 {N : ℕ} [NeZero N] (v : Site N → ℝ) (b : ℤ × ℤ) :
    Real.sqrt (∑ Q, (v (Q + interp_off b) - v Q) ^ 2) ≤
      ((|b.1| + |b.2| : ℤ) : ℝ) * Real.sqrt (interpGX v) := by
  set F : ℤ × ℤ → ℝ := fun b => Real.sqrt (∑ Q, (v (Q + interp_off b) - v Q) ^ 2) with hF
  have hoff : ∀ b c : ℤ × ℤ, (interp_off (b + c) : Site N) = interp_off b + interp_off c :=
    fun b c => by ext <;> simp
  have hadd : ∀ b c, F (b + c) ≤ F b + F c := by
    intro b c
    have e : ∀ Q : Site N, v (Q + interp_off (b + c)) - v Q =
        (v ((Q + interp_off c) + interp_off b) - v (Q + interp_off c)) +
          (v (Q + interp_off c) - v Q) := fun Q => by
      rw [hoff, add_comm (interp_off b) (interp_off c), ← add_assoc]
      ring
    simp only [hF, e]
    refine (formEquiv_l2_add _ _ _).trans (le_of_eq ?_)
    congr 2
    exact Fintype.sum_equiv (Equiv.addRight (interp_off c)) _ _ fun _ => rfl
  have hneg : ∀ b, F (-b) = F b := by
    intro b
    simp only [hF]
    congr 1
    refine Fintype.sum_equiv (Equiv.subRight (interp_off b)) _ _ fun Q => ?_
    have : (interp_off (-b) : Site N) = -interp_off b := by ext <;> simp
    simp only [Equiv.subRight_apply, this, sub_add_cancel, ← sub_eq_add_neg]
    ring
  have hG0 := Real.sqrt_nonneg (interpGX v)
  have h10 : F (1, 0) ≤ Real.sqrt (interpGX v) := by
    simp only [hF]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun Q _ => ?_)
    have : (interp_off ((1 : ℤ), (0 : ℤ)) : Site N) = (1, 0) := by ext <;> simp
    rw [this]
    nlinarith [sq_nonneg (v (Q + (0, 1)) - v Q)]
  have h01 : F (0, 1) ≤ Real.sqrt (interpGX v) := by
    simp only [hF]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun Q _ => ?_)
    have : (interp_off ((0 : ℤ), (1 : ℤ)) : Site N) = (0, 1) := by ext <;> simp
    rw [this]
    nlinarith [sq_nonneg (v (Q + (1, 0)) - v Q)]
  have hF0 : F 0 = 0 := by
    have : (interp_off (0 : ℤ × ℤ) : Site N) = 0 := by ext <;> simp
    simp [hF, this]
  have hnat : ∀ (e : ℤ × ℤ), F e ≤ Real.sqrt (interpGX v) → ∀ t : ℕ,
      F ((t : ℤ) • e) ≤ t * Real.sqrt (interpGX v) := by
    intro e he t
    induction t with
    | zero => simp [hF0]
    | succ t ih =>
      have := hadd ((t : ℤ) • e) e
      rw [show ((t : ℤ) • e + e) = ((t + 1 : ℕ) : ℤ) • e by push_cast; rw [add_smul, one_smul]]
        at this
      push_cast at this ⊢
      linarith
  have hint : ∀ (e : ℤ × ℤ), F e ≤ Real.sqrt (interpGX v) → ∀ t : ℤ,
      F (t • e) ≤ ((|t| : ℤ) : ℝ) * Real.sqrt (interpGX v) := by
    intro e he t
    rcases le_total 0 t with ht | ht
    · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      simpa using hnat e he u
    · obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 ht)
      have : t • e = -((u : ℤ) • e) := by rw [← hu, neg_smul, neg_neg]
      rw [this, hneg, abs_of_nonpos ht, hu]
      simpa using hnat e he u
  have hb : b = b.1 • ((1 : ℤ), (0 : ℤ)) + b.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  change F b ≤ _
  conv_lhs => rw [hb]
  refine (hadd _ _).trans ?_
  have h1 := hint _ h10 b.1
  have h2 := hint _ h01 b.2
  rw [Int.cast_add]
  linarith

/-- `∑_Q S_R(Q)² ≤ (2R + 1)⁴ (2R)² G_X(v)`. -/
private theorem formEquiv_S_sq {N : ℕ} [NeZero N] (v : Site N → ℝ) (R : ℕ) :
    ∑ Q, formEquiv_S v R Q ^ 2 ≤ ((2 * R + 1) ^ 4 * (2 * R) ^ 2 : ℝ) * interpGX v := by
  have hcard : ((formEquiv_box R).card : ℝ) = (2 * R + 1) ^ 2 := by
    simp only [formEquiv_box, Finset.card_product, Int.card_Icc]
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [this]
    push_cast
    ring
  have hG : 0 ≤ interpGX v := Finset.sum_nonneg fun _ _ => by positivity
  have hb : ∀ b ∈ formEquiv_box R, ∑ Q, (v (Q + interp_off b) - v Q) ^ 2 ≤
      (2 * R : ℝ) ^ 2 * interpGX v := by
    intro b hb
    simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc] at hb
    have h := formEquiv_shift_l2 v b
    have hs : ((|b.1| + |b.2| : ℤ) : ℝ) ≤ 2 * R := by
      have h1 := abs_le.2 ⟨hb.1.1, hb.1.2⟩
      have h2 := abs_le.2 ⟨hb.2.1, hb.2.2⟩
      have : |b.1| + |b.2| ≤ 2 * (R : ℤ) := by omega
      exact_mod_cast this
    have h2 : Real.sqrt (∑ Q, (v (Q + interp_off b) - v Q) ^ 2) ≤
        2 * R * Real.sqrt (interpGX v) :=
      h.trans (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun Q _ => sq_nonneg (v (Q + interp_off b) - v Q)),
      ← Real.sq_sqrt hG, ← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  calc ∑ Q, formEquiv_S v R Q ^ 2
      ≤ ∑ Q, ((formEquiv_box R).card : ℝ) *
          ∑ b ∈ formEquiv_box R, (v (Q + interp_off b) - v Q) ^ 2 := by
        refine Finset.sum_le_sum fun Q _ => ?_
        unfold formEquiv_S
        refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
        simp only [sq_abs]
    _ = ((formEquiv_box R).card : ℝ) *
          ∑ b ∈ formEquiv_box R, ∑ Q, (v (Q + interp_off b) - v Q) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((formEquiv_box R).card : ℝ) * ∑ b ∈ formEquiv_box R, (2 * R : ℝ) ^ 2 * interpGX v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (by positivity)
    _ = ((2 * R + 1) ^ 4 * (2 * R) ^ 2 : ℝ) * interpGX v := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

end Interpolant

/-! ### Counting sites in cells and squares -/

section Counting

variable {l : ℕ} [NeZero l]

/-- An arc of a comparable partition holds exactly `len` points. -/
private theorem formEquiv_arc_card {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (i : Fin k) :
    ∃ len : ℕ, (Finset.univ.filter fun t => cz t = i).card = len ∧ 0 < len ∧ len ≤ l ∧
      (κm * ℓ ≤ len ∨ len = l) ∧ (len : ℝ) ≤ κp * ℓ := by
  classical
  obtain ⟨a, len, h0, hl, hmem, hlo, hhi⟩ := h i
  refine ⟨len, ?_, h0, hl, hlo, hhi⟩
  have e : (Finset.univ.filter fun t => cz t = i) =
      (Finset.range len).image (fun j : ℕ => a + (j : ZMod l)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [hmem]
    constructor
    · intro ht
      exact ⟨(t - a).val, ht, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨j, hj, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (hj.trans_le hl)]
      exact hj
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' hj' hjj
  simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
  have := congrArg ZMod.val (add_left_cancel hjj)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hj.trans_le hl),
    Nat.mod_eq_of_lt (hj'.trans_le hl)] at this

/-- A cell of a comparable grid holds `len₁ len₂` sites, with both arc lengths comparable to
`ℓ`. -/
private theorem formEquiv_cell_card (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    ∃ len₁ len₂ : ℕ, (Finset.univ.filter fun a : Site l => G.cell a = I).card = len₁ * len₂ ∧
      (κm * ℓ ≤ len₁ ∨ len₁ = l) ∧ (len₁ : ℝ) ≤ κp * ℓ ∧
      (κm * ℓ ≤ len₂ ∨ len₂ = l) ∧ (len₂ : ℝ) ≤ κp * ℓ := by
  classical
  obtain ⟨len₁, h1, -, -, a1, b1⟩ := formEquiv_arc_card hG.1 I.1
  obtain ⟨len₂, h2, -, -, a2, b2⟩ := formEquiv_arc_card hG.2 I.2
  refine ⟨len₁, len₂, ?_, a1, b1, a2, b2⟩
  rw [← h1, ← h2, ← Finset.card_product]
  congr 1
  ext a
  simp [CellGrid.cell, Prod.ext_iff]

/-- At most `(2^m)²` points of `X` lie in one level-`m` square. -/
private theorem formEquiv_sq_card {n m : ℕ} (hm : m ≤ n) (Q : Site (2 ^ (n - m))) :
    (Finset.univ.filter fun x : Site (2 ^ n) => interpSq n m x = Q).card ≤ (2 ^ m) ^ 2 := by
  classical
  have hcard : (Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m)).card = (2 ^ m) ^ 2 := by
    simp [sq]
  rw [← hcard]
  have hP : 0 < 2 ^ m := by positivity
  have hdiv : ∀ t : ZMod (2 ^ n), t.val / 2 ^ m < 2 ^ (n - m) := fun t => by
    rw [Nat.div_lt_iff_lt_mul hP, mul_comm, ← formEquiv_pow_split hm]
    exact ZMod.val_lt t
  have hcoord : ∀ t t' : ZMod (2 ^ n),
      ((t.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) = ((t'.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) →
      t.val % 2 ^ m = t'.val % 2 ^ m → t = t' := by
    intro t t' h1 h2
    have := congrArg ZMod.val h1
    rw [ZMod.val_cast_of_lt (hdiv t), ZMod.val_cast_of_lt (hdiv t')] at this
    apply ZMod.val_injective
    rw [← Nat.div_add_mod t.val (2 ^ m), ← Nat.div_add_mod t'.val (2 ^ m), this, h2]
  refine Finset.card_le_card_of_injOn (fun x => (x.1.val % 2 ^ m, x.2.val % 2 ^ m)) ?_ ?_
  · intro x _
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨Nat.mod_lt _ hP, Nat.mod_lt _ hP⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h := hx.trans hy.symm
    exact Prod.ext (hcoord _ _ (congrArg Prod.fst h) hxy.1) (hcoord _ _ (congrArg Prod.snd h) hxy.2)

omit [NeZero l] in
/-- `⌊⌊t 2^n / l⌋ / 2^m⌋ = ⌊t 2^{n−m} / l⌋`. -/
private theorem formEquiv_div_div {n m : ℕ} (hm : m ≤ n) (t : ℕ) :
    t * 2 ^ n / l / 2 ^ m = t * 2 ^ (n - m) / l := by
  rw [Nat.div_div_eq_div_mul, formEquiv_pow_split hm,
    show t * (2 ^ m * 2 ^ (n - m)) = t * 2 ^ (n - m) * 2 ^ m by ring,
    Nat.mul_div_mul_right _ _ (by positivity)]

/-- The level-`m` square of the depth-`n` index of a site is its depth-`(n − m)` index. -/
private theorem formEquiv_sq_site {n m : ℕ} (hm : m ≤ n) (a : Site l) :
    interpSq n m (interpSite l n a) = interpSite l (n - m) a := by
  have hl : 0 < l := NeZero.pos l
  have h : ∀ t : ZMod l, (((interpIdx l n t).val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))) =
      interpIdx l (n - m) t := by
    intro t
    have hlt : t.val * 2 ^ n / l < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul hl]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t) (by positivity) |>.trans_le
        (by rw [mul_comm])
    unfold interpIdx
    rw [ZMod.val_cast_of_lt hlt, formEquiv_div_div hm]
  exact Prod.ext (h a.1) (h a.2)

omit [NeZero l] in
/-- The level-`m` lifted grid at depth `n` is the level-`0` lifted grid at depth `n − m`. -/
private theorem formEquiv_grid_comparable {n m : ℕ} (hm : m ≤ n) {κm κp ℓ : ℝ}
    (h : (interpGrid l n m).Comparable κm κp ℓ) :
    (interpGrid l (n - m) 0).Comparable κm κp ℓ := by
  have e : (interpArc l (n - m) 0 : ZMod l → Fin (2 ^ (n - m))) = interpArc l n m := by
    funext t
    refine Fin.ext ?_
    simp only [interpArc, pow_zero, Nat.div_one, Nat.sub_zero]
    rw [formEquiv_div_div hm]
  have h1 : ArcComparable (interpArc l n m) κm κp ℓ := h.1
  rw [← e] at h1
  exact ⟨h1, h1⟩

end Counting

/-! ### Estimates for the interpolant of the means -/

section Estimates

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `S_R` is monotone in `R`. -/
private theorem formEquiv_S_mono {M : ℕ} (v : Site M → ℝ) {R R' : ℕ} (h : R ≤ R')
    (Q : Site M) : formEquiv_S v R Q ≤ formEquiv_S v R' Q := by
  unfold formEquiv_S
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro b hb
  simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
  have : (R : ℤ) ≤ R' := by exact_mod_cast h
  omega

omit [NeZero l] in
private theorem formEquiv_S_nonneg {M : ℕ} (v : Site M → ℝ) (R : ℕ) (Q : Site M) :
    0 ≤ formEquiv_S v R Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [NeZero l] in
private theorem formEquiv_cell_inj (n : ℕ) : Function.Injective (interp_cell l n) := by
  intro x y h
  have h1 := congrArg (fun I => I.1.val) h
  have h2 := congrArg (fun I => I.2.val) h
  simp only [interp_cell, Nat.sub_zero, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1 h2
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

omit [NeZero l] in
private theorem formEquiv_cell_bij (n : ℕ) : Function.Bijective (interp_cell l n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨formEquiv_cell_inj n, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  rfl

omit [NeZero l] in
private theorem formEquiv_cell_site (n : ℕ) (a : Site l) :
    (interpGrid l n 0).cell a = interp_cell l n (interpSite l n a) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
    simp [interpGrid, CellGrid.cell, interpArc, interp_cell, interpSite, interpIdx,
      ZMod.val_natCast]

/-- The `c`-mass of the sites over a point of `X` is the mass of its level-`0` cell. -/
private theorem formEquiv_fiber_mass (n : ℕ) (c : Site l → ℝ) (x : Site (2 ^ n)) :
    ∑ a ∈ Finset.univ.filter (fun a => interpSite l n a = x), c a =
      (interpGrid l n 0).cellMass c (interp_cell l n x) := by
  classical
  unfold CellGrid.cellMass
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [formEquiv_cell_site, (formEquiv_cell_inj n).eq_iff]

/-- The distance of the coarse means to the interpolant:
`‖v↑ − u↑‖²_c ≤ mhi ∑_Q S_1(Q)²` when the level-`m` cells have `c`-mass at most `mhi`. -/
private theorem formEquiv_dist {n m : ℕ} (hm : m ≤ n) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (mhi : ℝ) (hmass : ∀ I, (interpGrid l (n - m) 0).cellMass c I ≤ mhi)
    (w : Site (2 ^ (n - m)) → ℝ) :
    ∑ a, c a * (interpLift l (n - m) w a - interpLift l n (formEquiv_interp n m w) a) ^ 2 ≤
      mhi * ∑ Q, formEquiv_S w 1 Q ^ 2 := by
  classical
  have h1 : ∀ a, c a * (interpLift l (n - m) w a -
      interpLift l n (formEquiv_interp n m w) a) ^ 2 ≤
        c a * formEquiv_S w 1 (interpSite l (n - m) a) ^ 2 := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ (hc a)
    have h := formEquiv_val w (interpSite l n a)
    rw [formEquiv_sq_site hm] at h
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [← Finset.sum_fiberwise Finset.univ (interpSite l (n - m))
    (fun a => c a * formEquiv_S w 1 (interpSite l (n - m) a) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ => ?_
  have e : ∑ a ∈ Finset.univ.filter (fun a => interpSite l (n - m) a = Q),
      c a * formEquiv_S w 1 (interpSite l (n - m) a) ^ 2 =
        (∑ a ∈ Finset.univ.filter (fun a => interpSite l (n - m) a = Q), c a) *
          formEquiv_S w 1 Q ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  rw [e, formEquiv_fiber_mass]
  exact mul_le_mul_of_nonneg_right (hmass _) (sq_nonneg _)

/-- One step of the dyadic index: `x(t + 1) − x(t) ∈ {0, 1}` when `2^n ≤ l`. -/
private theorem formEquiv_idx_succ (n : ℕ) (hl : 2 ^ n ≤ l) (t : ZMod l) :
    ∃ ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧ interpIdx l n (t + 1) = interpIdx l n t + (ε : ZMod (2 ^ n)) := by
  have hlpos : 0 < l := NeZero.pos l
  have hN : 0 < 2 ^ n := by positivity
  have hv := ZMod.val_lt t
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hv) with hlt | heq
  · have hl2 : 1 < l := by omega
    have hval : (t + 1).val = t.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hl2, Nat.mod_eq_of_lt hlt]
    obtain ⟨A, hA⟩ : ∃ A, (t.val + 1) * 2 ^ n / l = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, t.val * 2 ^ n / l = B := ⟨_, rfl⟩
    have hstep : A ≤ B + 1 := by
      rw [← hA, ← hB]
      calc (t.val + 1) * 2 ^ n / l = (t.val * 2 ^ n + 2 ^ n) / l := by ring_nf
        _ ≤ (t.val * 2 ^ n + l) / l := Nat.div_le_div_right (by omega)
        _ = t.val * 2 ^ n / l + 1 := Nat.add_div_right _ hlpos
    have hmono : B ≤ A := by
      rw [← hA, ← hB]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
    refine ⟨(A : ℤ) - B, by omega, by omega, ?_⟩
    unfold interpIdx
    rw [hval, hA, hB]
    push_cast
    ring
  · have htv : t.val = l - 1 := by omega
    have ht1 : t + 1 = 0 := by
      have : ((t.val + 1 : ℕ) : ZMod l) = 0 := by
        rw [show t.val + 1 = l from heq]; exact ZMod.natCast_self l
      push_cast at this
      rwa [ZMod.natCast_zmod_val] at this
    have htop : 2 ^ n - 1 ≤ (l - 1) * 2 ^ n / l := by
      rw [Nat.le_div_iff_mul_le hlpos, Nat.sub_mul, Nat.sub_mul, one_mul, one_mul,
        mul_comm (2 ^ n) l]
      exact Nat.sub_le_sub_left hl _
    have hlt' : (l - 1) * 2 ^ n / l < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul hlpos]
      calc (l - 1) * 2 ^ n < l * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by omega) hN
        _ = 2 ^ n * l := mul_comm _ _
    have he : t.val * 2 ^ n / l = 2 ^ n - 1 := by rw [htv]; omega
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    have h0 : interpIdx l n 0 = 0 := by unfold interpIdx; simp
    rw [ht1, h0]
    unfold interpIdx
    rw [he]
    have : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n)) + 1 = 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow,
        ZMod.natCast_self]
    push_cast
    rw [this]

/-- Neighbouring coordinates have dyadic indices at distance at most one. -/
private theorem formEquiv_idx_near (n : ℕ) (hl : 2 ^ n ≤ l) (t t' : ZMod l)
    (h : cyclicDist t t' ≤ 1) :
    ∃ ε : ℤ, |ε| ≤ 1 ∧ interpIdx l n t = interpIdx l n t' + (ε : ZMod (2 ^ n)) := by
  obtain ⟨d, hd, hda⟩ := formEquiv_cyc_rep t t'
  have : d = -1 ∨ d = 0 ∨ d = 1 := by
    have : |d| ≤ 1 := by rw [hda]; exact_mod_cast h
    rw [abs_le] at this
    omega
  rcases this with rfl | rfl | rfl
  · obtain ⟨ε, h0, h1, he⟩ := formEquiv_idx_succ n hl t
    have ht' : t' = t + 1 := by rw [hd]; push_cast; ring
    refine ⟨-ε, by rw [abs_le]; omega, ?_⟩
    rw [ht', he]
    push_cast
    ring
  · exact ⟨0, by norm_num, by rw [hd]; simp⟩
  · obtain ⟨ε, h0, h1, he⟩ := formEquiv_idx_succ n hl t'
    refine ⟨ε, by rw [abs_le]; omega, ?_⟩
    rw [hd, show ((1 : ℤ) : ZMod l) = 1 by simp, he]

/-- A cyclic offset by `d` moves by at most `|d|`. -/
private theorem formEquiv_cyc_off {N : ℕ} [NeZero N] (t : ZMod N) (d : ℤ) :
    cyclicDist (t + (d : ZMod N)) t ≤ d.natAbs := by
  unfold cyclicDist
  rcases le_total 0 d with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine (min_le_left _ _).trans ?_
    rw [add_sub_cancel_left, Int.cast_natCast, ZMod.val_natCast, Int.natAbs_natCast]
    exact Nat.mod_le _ _
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    refine (min_le_right _ _).trans ?_
    have e : t - (t + (d : ZMod N)) = ((k : ℕ) : ZMod N) := by
      have : d = -(k : ℤ) := by omega
      rw [this]
      push_cast
      ring
    rw [e, ZMod.val_natCast]
    have : d.natAbs = k := by omega
    rw [this]
    exact Nat.mod_le _ _

/-- The level-`0` form of a field lifted from `X` is at most the sum of its squared differences
to the eight neighbours. -/
private theorem formEquiv_lift_form {n : ℕ} (h2n : 2 ^ n ≤ l) (c : Site l → ℝ)
    (hmass : ∀ I, 0 < (interpGrid l n 0).cellMass c I) (u : Site (2 ^ n) → ℝ) :
    (interpGrid l n 0).form c (interpLift l n u) ≤
      ∑ x, ∑ δ ∈ formEquiv_box 1, (u (x + interp_off δ) - u x) ^ 2 := by
  classical
  set G := interpGrid l n 0 with hG
  have hmean : ∀ x, G.cellMean c (interpLift l n u) (interp_cell l n x) = u x := by
    intro x
    unfold CellGrid.cellMean
    have hpos := hmass (interp_cell l n x)
    rw [div_eq_iff hpos.ne']
    unfold CellGrid.cellMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [formEquiv_cell_site, (formEquiv_cell_inj n).eq_iff] at h
      simp only [interpLift, h]
      ring
    · simp
  unfold CellGrid.form
  have hvar : ∑ a, c a * (interpLift l n u a -
      G.cellMean c (interpLift l n u) (G.cell a)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [formEquiv_cell_site, hmean]
    simp [interpLift]
  rw [hvar, zero_add]
  have hbij := formEquiv_cell_bij (l := l) n
  rw [← hbij.sum_comp (fun I => ∑ I', if G.Adj I I' then
    (G.cellMean c (interpLift l n u) I - G.cellMean c (interpLift l n u) I') ^ 2 else 0)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← hbij.sum_comp (fun I' => if G.Adj (interp_cell l n x) I' then
    (G.cellMean c (interpLift l n u) (interp_cell l n x) -
      G.cellMean c (interpLift l n u) I') ^ 2 else 0)]
  simp only [hmean]
  rw [← Finset.sum_filter]
  have hsub : Finset.univ.filter (fun y => G.Adj (interp_cell l n x) (interp_cell l n y)) ⊆
      (formEquiv_box 1).image (fun δ => x + interp_off δ) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨-, a, b, ha, hb, hab⟩ := hy.2
    rw [formEquiv_cell_site, (formEquiv_cell_inj n).eq_iff] at ha hb
    have hc1 : cyclicDist b.1 a.1 ≤ 1 := by
      have := le_max_left (cyclicDist a.1 b.1) (cyclicDist a.2 b.2)
      unfold torusDist at hab
      unfold cyclicDist at this hab ⊢
      rw [min_comm]
      omega
    have hc2 : cyclicDist b.2 a.2 ≤ 1 := by
      have := le_max_right (cyclicDist a.1 b.1) (cyclicDist a.2 b.2)
      unfold torusDist at hab
      unfold cyclicDist at this hab ⊢
      rw [min_comm]
      omega
    obtain ⟨ε1, hε1, e1⟩ := formEquiv_idx_near n h2n b.1 a.1 hc1
    obtain ⟨ε2, hε2, e2⟩ := formEquiv_idx_near n h2n b.2 a.2 hc2
    rw [Finset.mem_image]
    refine ⟨(ε1, ε2), ?_, ?_⟩
    · simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc]
      rw [abs_le] at hε1 hε2
      push_cast
      omega
    · rw [← ha, ← hb]
      exact Prod.ext e1.symm e2.symm
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
    ((Finset.sum_image_le_of_nonneg fun _ _ => sq_nonneg _).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The level-`0` form of the lifted interpolant: `𝒟_c(u↑) ≤ 36 ∑_Q S_3(Q)²`. -/
private theorem formEquiv_energy_interp {n m : ℕ} (hm : m ≤ n) (h2n : 2 ^ n ≤ l)
    (c : Site l → ℝ) (hmass : ∀ I, 0 < (interpGrid l n 0).cellMass c I)
    (w : Site (2 ^ (n - m)) → ℝ) :
    (interpGrid l n 0).form c (interpLift l n (formEquiv_interp n m w)) ≤
      36 * ∑ Q, formEquiv_S w 3 Q ^ 2 := by
  classical
  refine (formEquiv_lift_form h2n c hmass _).trans ?_
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hpt : ∀ x : Site (2 ^ n), ∀ δ ∈ formEquiv_box 1,
      (formEquiv_interp n m w (x + interp_off δ) - formEquiv_interp n m w x) ^ 2 ≤
        4 / (2 ^ m) ^ 2 * formEquiv_S w 3 (interpSq n m x) ^ 2 := by
    intro x δ hδ
    simp only [formEquiv_box, Finset.mem_product, Finset.mem_Icc] at hδ
    have hD : torusDist (x + interp_off δ) x ≤ 1 := by
      unfold torusDist
      have h1 := formEquiv_cyc_off x.1 δ.1
      have h2 := formEquiv_cyc_off x.2 δ.2
      have a1 : δ.1.natAbs ≤ 1 := by omega
      have a2 : δ.2.natAbs ≤ 1 := by omega
      exact max_le (h1.trans a1) (h2.trans a2)
    have h := formEquiv_lip hm w _ x 1 hD
    have hR : 1 / 2 ^ m + 2 ≤ 3 := by
      have : 1 / 2 ^ m ≤ 1 := Nat.div_le_self _ _
      omega
    have hmono := formEquiv_S_mono w hR (interpSq n m x)
    have hS := formEquiv_S_nonneg w (1 / 2 ^ m + 2) (interpSq n m x)
    have h' : |formEquiv_interp n m w (x + interp_off δ) - formEquiv_interp n m w x| ≤
        2 / 2 ^ m * formEquiv_S w 3 (interpSq n m x) := by
      refine h.trans ?_
      push_cast
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    calc _ = |formEquiv_interp n m w (x + interp_off δ) - formEquiv_interp n m w x| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (2 / 2 ^ m * formEquiv_S w 3 (interpSq n m x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h' 2
      _ = 4 / (2 ^ m) ^ 2 * formEquiv_S w 3 (interpSq n m x) ^ 2 := by ring
  have hcard : ((formEquiv_box 1).card : ℝ) = 9 := by
    simp only [formEquiv_box, Finset.card_product, Int.card_Icc]
    norm_num
  calc ∑ x, ∑ δ ∈ formEquiv_box 1, (formEquiv_interp n m w (x + interp_off δ) -
        formEquiv_interp n m w x) ^ 2
      ≤ ∑ x, ∑ δ ∈ formEquiv_box 1, 4 / (2 ^ m) ^ 2 * formEquiv_S w 3 (interpSq n m x) ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun δ hδ => hpt x δ hδ
    _ = 36 / (2 ^ m) ^ 2 * ∑ x, formEquiv_S w 3 (interpSq n m x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring
    _ ≤ 36 / (2 ^ m) ^ 2 * ((2 ^ m) ^ 2 * ∑ Q, formEquiv_S w 3 Q ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_fiberwise Finset.univ (interpSq n m)
          (fun x => formEquiv_S w 3 (interpSq n m x) ^ 2), Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        have e : ∑ x ∈ Finset.univ.filter (fun x => interpSq n m x = Q),
            formEquiv_S w 3 (interpSq n m x) ^ 2 =
              ((Finset.univ.filter (fun x => interpSq n m x = Q)).card : ℝ) *
                formEquiv_S w 3 Q ^ 2 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast formEquiv_sq_card hm Q
    _ = 36 * ∑ Q, formEquiv_S w 3 Q ^ 2 := by field_simp

/-- Two points of one arc of a comparable partition are at cyclic distance at most
`κ₊ℓ − 1`. -/
private theorem formEquiv_cyc_le {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) {x y : ZMod l} (hxy : cz x = cz y) :
    (cyclicDist x y : ℝ) + 1 ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hmem, -, hle⟩ := h (cz x)
  have hx : (x - a).val < len := (hmem x).1 rfl
  have hy : (y - a).val < len := (hmem y).1 hxy.symm
  have hd : cyclicDist x y + 1 ≤ len := by
    unfold cyclicDist
    rcases le_total (y - a).val (x - a).val with h1 | h1
    · have e := ZMod.val_sub h1
      rw [sub_sub_sub_cancel_right] at e
      have : (x - y).val + 1 ≤ len := by omega
      exact (Nat.add_le_add_right (min_le_left _ _) 1).trans this
    · have e := ZMod.val_sub h1
      rw [sub_sub_sub_cancel_right] at e
      have : (y - x).val + 1 ≤ len := by omega
      exact (Nat.add_le_add_right (min_le_right _ _) 1).trans this
  have : ((cyclicDist x y + 1 : ℕ) : ℝ) ≤ len := by exact_mod_cast hd
  push_cast at this
  linarith

/-- Two sites of one cell of a comparable grid are at distance at most `κ₊ℓ − 1`. -/
private theorem formEquiv_cell_dist (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    {a b : Site l} (hab : G.cell a = G.cell b) : (torusDist a b : ℝ) + 1 ≤ κp * ℓ := by
  have h1 := formEquiv_cyc_le hG.1 (congrArg Prod.fst hab)
  have h2 := formEquiv_cyc_le hG.2 (congrArg Prod.snd hab)
  unfold torusDist
  rcases le_total (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

/-- (6.16), the oscillation of the lifted interpolant on a grid comparable to `ℓ`,
with `l/2^n ≤ 2ℓ` and `ℓ ≤ ℓ_t ≤ 2 · 2^m l/2^n`:
`Ω(u↑)² ≤ 1024 ((κ₊ + 2)/κ₋)² ∑_Q S_R(Q)²`, `R = ⌈2κ₊⌉ + 3`. -/
private theorem formEquiv_osc {n m : ℕ} (hm : m ≤ n) (w : Site (2 ^ (n - m)) → ℝ)
    {κm κp ℓ ℓt : ℝ} (hκm : 0 < κm) (hκ1 : κm ≤ 1) (hκp : 0 < κp)
    (G : CellGrid l) (hG : G.Comparable κm κp ℓ)
    (hℓ0 : (l : ℝ) / 2 ^ n ≤ 2 * ℓ) (hℓl : ℓ ≤ l) (hℓt : ℓ ≤ ℓt)
    (hℓt2 : ℓt ≤ 2 * ((l : ℝ) / 2 ^ n * 2 ^ m))
    (hGt : (interpGrid l (n - m) 0).Comparable (1 / 4) 4 ℓt) :
    G.oscSq (interpLift l n (formEquiv_interp n m w)) ≤
      1024 * ((κp + 2) / κm) ^ 2 * ∑ Q, formEquiv_S w (⌈2 * κp⌉₊ + 3) Q ^ 2 := by
  classical
  set U := interpLift l n (formEquiv_interp n m w) with hU
  set R := ⌈2 * κp⌉₊ + 3 with hR
  have hlR : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  set r := (l : ℝ) / 2 ^ n with hr
  have hr0 : 0 < r := by positivity
  have hℓpos : 0 < ℓ := by linarith
  have hy0 : 0 ≤ κp * ℓ / r := by positivity
  set D := ⌊κp * ℓ / r⌋₊ + 1 with hD
  have hDle : (D : ℝ) ≤ κp * ℓ / r + 1 := by
    rw [hD]; push_cast; linarith [Nat.floor_le hy0]
  have hDdist : ∀ a b, G.cell a = G.cell b →
      torusDist (interpSite l n b) (interpSite l n a) ≤ D := by
    intro a b hab
    have h1 := formEquiv_cell_dist G hG hab.symm
    have h2 := interp_lift_dist l n b a
    have h3 : (torusDist b a : ℝ) * 2 ^ n / l ≤ κp * ℓ / r := by
      rw [hr, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hlR.le
    obtain ⟨X, hX⟩ : ∃ X, torusDist (interpSite l n b) (interpSite l n a) = X := ⟨_, rfl⟩
    rw [hX] at h2 ⊢
    have h4 : X - 1 ≤ ⌊κp * ℓ / r⌋₊ := by
      apply Nat.le_floor
      rcases Nat.eq_zero_or_pos X with h0 | h0
      · rw [h0]; simpa using hy0
      · rw [Nat.cast_sub h0]; push_cast; linarith
    omega
  have hRD : D / 2 ^ m + 2 ≤ R := by
    have h1 : ((D / 2 ^ m : ℕ) : ℝ) ≤ (D : ℝ) / 2 ^ m := by
      have := Nat.cast_div_le (m := D) (n := 2 ^ m) (α := ℝ)
      push_cast at this
      exact this
    have h2 : (D : ℝ) ≤ 2 * κp * 2 ^ m + 1 := by
      have : κp * ℓ / r ≤ 2 * κp * 2 ^ m := by
        rw [div_le_iff₀ hr0]
        have := mul_le_mul_of_nonneg_left (hℓt.trans hℓt2) hκp.le
        nlinarith
      linarith
    have h3 : (D : ℝ) / 2 ^ m ≤ 2 * κp + 1 := by
      rw [div_le_iff₀ hP]
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    have h4 := Nat.le_ceil (2 * κp)
    have h5 : ((D / 2 ^ m : ℕ) : ℝ) ≤ (⌈2 * κp⌉₊ : ℝ) + 1 := by linarith
    have h6 : D / 2 ^ m ≤ ⌈2 * κp⌉₊ + 1 := by exact_mod_cast h5
    omega
  have hpt : ∀ a b, G.cell a = G.cell b →
      |U b - U a| ≤ 2 * D / 2 ^ m * formEquiv_S w R (interpSite l (n - m) a) := by
    intro a b hab
    have h := formEquiv_lip hm w _ _ D (hDdist a b hab)
    rw [formEquiv_sq_site hm] at h
    refine h.trans (mul_le_mul_of_nonneg_left (formEquiv_S_mono w hRD _) (by positivity))
  set B : Site l → ℝ := fun a => 4 * D / 2 ^ m * formEquiv_S w R (interpSite l (n - m) a)
    with hB
  have hB0 : ∀ a, 0 ≤ B a := fun a => by
    have := formEquiv_S_nonneg w R (interpSite l (n - m) a)
    positivity
  -- the oscillation of each cell against each of its sites
  have hcell : ∀ I, ∀ a₀, G.cell a₀ = I →
      (⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (U a - U b)) ^ 2 ≤ B a₀ ^ 2 := by
    intro I a₀ ha₀
    have hup : (⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (U a - U b)) ≤ B a₀ := by
      refine Real.iSup_le (fun a => Real.iSup_le (fun b => ?_) (hB0 a₀)) (hB0 a₀)
      have h1 := hpt a₀ a (ha₀.trans a.property.symm)
      have h2 := hpt a₀ b (ha₀.trans b.property.symm)
      have e : B a₀ = 2 * (2 * D / 2 ^ m * formEquiv_S w R (interpSite l (n - m) a₀)) := by
        simp only [hB]; ring
      rw [e]
      have := abs_le.1 h1
      have := abs_le.1 h2
      linarith
    have hlo : 0 ≤ (⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (U a - U b)) := by
      refine Real.iSup_nonneg fun a => ?_
      have hb : BddAbove (Set.range fun b : {b // G.cell b = I} => U a - U b) :=
        (Set.finite_range _).bddAbove
      have := le_ciSup hb a
      simp only [sub_self] at this
      exact this
    exact pow_le_pow_left₀ hlo hup 2
  -- every cell has at least `(κ₋ℓ)²` sites
  have hcard : ∀ I, (κm * ℓ) ^ 2 ≤
      ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) := by
    intro I
    obtain ⟨len₁, len₂, hc, h1, -, h2, -⟩ := formEquiv_cell_card G hG I
    rw [hc]
    push_cast
    have hk : κm * ℓ ≤ ℓ := by nlinarith
    have g1 : κm * ℓ ≤ len₁ := h1.elim id fun h => by rw [h]; linarith
    have g2 : κm * ℓ ≤ len₂ := h2.elim id fun h => by rw [h]; linarith
    rw [sq]
    exact mul_le_mul g1 g2 (by positivity) (by positivity)
  have hsumcell : (κm * ℓ) ^ 2 * G.oscSq U ≤ ∑ a, B a ^ 2 := by
    unfold CellGrid.oscSq
    rw [Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ G.cell (fun a => B a ^ 2)]
    refine Finset.sum_le_sum fun I _ => ?_
    refine (mul_le_mul_of_nonneg_right (hcard I) (sq_nonneg _)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha => hcell I a (Finset.mem_filter.1 ha).2
  -- the sites over one square of the level-`m` grid
  have hlift : ∀ Q : Site (2 ^ (n - m)),
      ((Finset.univ.filter fun a : Site l => interpSite l (n - m) a = Q).card : ℝ) ≤
        (4 * ℓt) ^ 2 := by
    intro Q
    have e : (Finset.univ.filter fun a : Site l => interpSite l (n - m) a = Q) =
        Finset.univ.filter fun a : Site l =>
          (interpGrid l (n - m) 0).cell a = interp_cell l (n - m) Q := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, formEquiv_cell_site,
        (formEquiv_cell_inj (n - m)).eq_iff]
    obtain ⟨len₁, len₂, hc, -, h1, -, h2⟩ :=
      formEquiv_cell_card (interpGrid l (n - m) 0) hGt (interp_cell l (n - m) Q)
    rw [e, hc]
    push_cast
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hsumsite : ∑ a, B a ^ 2 ≤
      (4 * D / 2 ^ m) ^ 2 * ((4 * ℓt) ^ 2 * ∑ Q, formEquiv_S w R Q ^ 2) := by
    have e : ∑ a, B a ^ 2 = (4 * D / 2 ^ m) ^ 2 *
        ∑ a, formEquiv_S w R (interpSite l (n - m) a) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hB]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Finset.sum_fiberwise Finset.univ (interpSite l (n - m))
      (fun a => formEquiv_S w R (interpSite l (n - m) a) ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun Q _ => ?_
    have e2 : ∑ a ∈ Finset.univ.filter (fun a => interpSite l (n - m) a = Q),
        formEquiv_S w R (interpSite l (n - m) a) ^ 2 =
          ((Finset.univ.filter (fun a : Site l => interpSite l (n - m) a = Q)).card : ℝ) *
            formEquiv_S w R Q ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
    rw [e2]
    exact mul_le_mul_of_nonneg_right (hlift Q) (sq_nonneg _)
  -- the constants
  have hS0 : 0 ≤ ∑ Q, formEquiv_S w R Q ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD1 : (D : ℝ) ≤ (κp + 2) * ℓ / r := by
    have : 1 ≤ 2 * ℓ / r := by rw [le_div_iff₀ hr0]; linarith
    have e : (κp + 2) * ℓ / r = κp * ℓ / r + 2 * ℓ / r := by ring
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hconst : (4 * D / 2 ^ m) ^ 2 * (4 * ℓt) ^ 2 ≤
      1024 * ((κp + 2) / κm) ^ 2 * (κm * ℓ) ^ 2 := by
    have hℓt0 : 0 ≤ ℓt := by linarith
    have e1 : (4 * D / 2 ^ m) ^ 2 * (4 * ℓt) ^ 2 = 256 * (D * (ℓt / 2 ^ m)) ^ 2 := by
      field_simp; ring
    have e2 : 1024 * ((κp + 2) / κm) ^ 2 * (κm * ℓ) ^ 2 = 256 * (2 * ((κp + 2) * ℓ)) ^ 2 := by
      field_simp; ring
    rw [e1, e2]
    have h1 : ℓt / 2 ^ m ≤ 2 * r := by rw [div_le_iff₀ hP]; linarith
    have h2 : D * (ℓt / 2 ^ m) ≤ (κp + 2) * ℓ / r * (2 * r) :=
      mul_le_mul hD1 h1 (by positivity) (by positivity)
    have e3 : (κp + 2) * ℓ / r * (2 * r) = 2 * ((κp + 2) * ℓ) := by field_simp
    rw [e3] at h2
    have h0 : 0 ≤ D * (ℓt / 2 ^ m) := by positivity
    nlinarith
  have hkℓ : 0 < (κm * ℓ) ^ 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hkℓ]
  calc (κm * ℓ) ^ 2 * G.oscSq U ≤ ∑ a, B a ^ 2 := hsumcell
    _ ≤ (4 * D / 2 ^ m) ^ 2 * ((4 * ℓt) ^ 2 * ∑ Q, formEquiv_S w R Q ^ 2) := hsumsite
    _ = (4 * D / 2 ^ m) ^ 2 * (4 * ℓt) ^ 2 * ∑ Q, formEquiv_S w R Q ^ 2 := by ring
    _ ≤ 1024 * ((κp + 2) / κm) ^ 2 * (κm * ℓ) ^ 2 * ∑ Q, formEquiv_S w R Q ^ 2 :=
        mul_le_mul_of_nonneg_right hconst hS0
    _ = (κm * ℓ) ^ 2 * (1024 * ((κp + 2) / κm) ^ 2 * ∑ Q, formEquiv_S w R Q ^ 2) := by ring

end Estimates

/-! ### Jump maps, energies and affine paths -/

section Paths

variable {l : ℕ} [NeZero l]

/-- For Markov data `0 ≤ E(f) ≤ 2‖f‖²_c`. -/
private theorem formEquiv_energy_bounds (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    0 ≤ d.energy f ∧ d.energy f ≤ 2 * d.sqNorm f := by
  obtain ⟨hc, hDs, hD0, hrow⟩ := hd
  have hsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    have := congrFun (congrFun hDs a) b
    simpa [Matrix.transpose_apply] using this
  set K : Site l → Site l → ℝ := fun a b => d.c a * d.D a b * d.c b with hK
  have hE : d.energy f = (∑ a, d.c a * f a ^ 2) - ∑ a, ∑ b, K a b * f a * f b := by
    simp only [SpatialData.energy, SpatialData.Lap, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, hK]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∑ a, ∑ b, K a b * f a ^ 2 = ∑ a, d.c a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by
      have := hrow a
      calc ∑ b, K a b * f a ^ 2 = d.c a * f a ^ 2 * ∑ b, d.D a b * d.c b := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by simp only [hK]; ring
        _ = d.c a * f a ^ 2 := by rw [this, mul_one]
  have h2 : ∑ a, ∑ b, K a b * f b ^ 2 = ∑ a, d.c a * f a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hrow b
    calc ∑ a, K a b * f b ^ 2 = d.c b * f b ^ 2 * ∑ a, d.D b a * d.c a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by simp only [hK, hsym b a]; ring
      _ = d.c b * f b ^ 2 := by rw [this, mul_one]
  have hK0 : ∀ a b, 0 ≤ K a b := fun a b =>
    mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le
  have h3 : 0 ≤ ∑ a, ∑ b, K a b * (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hK0 a b) (sq_nonneg _)
  have h3' : 0 ≤ ∑ a, ∑ b, K a b * (f a + f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hK0 a b) (sq_nonneg _)
  have h4 : ∑ a, ∑ b, K a b * (f a - f b) ^ 2 =
      (∑ a, ∑ b, K a b * f a ^ 2) + (∑ a, ∑ b, K a b * f b ^ 2) -
        2 * ∑ a, ∑ b, K a b * f a * f b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h4' : ∑ a, ∑ b, K a b * (f a + f b) ^ 2 =
      (∑ a, ∑ b, K a b * f a ^ 2) + (∑ a, ∑ b, K a b * f b ^ 2) +
        2 * ∑ a, ∑ b, K a b * f a * f b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hE]
  constructor
  · linarith
  · unfold SpatialData.sqNorm
    linarith

/-- `E(f + g) ≤ 2E(f) + 2E(g)` for Markov data. -/
private theorem formEquiv_energy_add (d : SpatialData l) (hd : d.IsMarkov) (f g : Site l → ℝ) :
    d.energy (f + g) ≤ 2 * d.energy f + 2 * d.energy g := by
  have h := (formEquiv_energy_bounds d hd (f - g)).1
  have e : d.energy (f + g) + d.energy (f - g) = 2 * d.energy f + 2 * d.energy g := by
    simp only [SpatialData.energy, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
      dotProduct_sub, add_dotProduct, sub_dotProduct]
    ring
  linarith

/-- The cell mean is linear. -/
private theorem formEquiv_mean_lin (G : CellGrid l) (c f g : Site l → ℝ) (t : ℝ)
    (I : Fin G.k₁ × Fin G.k₂) :
    G.cellMean c (f + t • g) I = G.cellMean c f I + t * G.cellMean c g I := by
  unfold CellGrid.cellMean
  have e : ∀ a, (if G.cell a = I then c a * (f + t • g) a else 0) =
      (if G.cell a = I then c a * f a else 0) + t * (if G.cell a = I then c a * g a else 0) := by
    intro a
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, ← Finset.mul_sum, add_div,
    mul_div_assoc]

/-- The jump map is linear. -/
private theorem formEquiv_jump_lin (G : CellGrid l) (cm cp f g : Site l → ℝ) (t : ℝ) :
    G.jumpMap cm cp (f + t • g) = G.jumpMap cm cp f + t • G.jumpMap cm cp g := by
  funext a
  simp only [CellGrid.jumpMap, formEquiv_mean_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The inverse of the jump map, `f = F' + (a⁻/a⁺)(h − F')` with `F'` the mean of `h` under
the weights `a⁺a⁻`, `a = √c`. -/
def formEquiv_jumpInv (G : CellGrid l) (cm cp h : Site l → ℝ) : Site l → ℝ := fun a =>
  G.cellMean (fun b => Real.sqrt (cp b) * Real.sqrt (cm b)) h (G.cell a) +
    Real.sqrt (cm a) / Real.sqrt (cp a) *
      (h a - G.cellMean (fun b => Real.sqrt (cp b) * Real.sqrt (cm b)) h (G.cell a))

/-- `𝒯 ∘ 𝒯⁻¹ = id` for positive masses. -/
private theorem formEquiv_jump_inv (G : CellGrid l) (cm cp : Site l → ℝ) (hcm : ∀ a, 0 < cm a)
    (hcp : ∀ a, 0 < cp a) (h : Site l → ℝ) :
    G.jumpMap cm cp (formEquiv_jumpInv G cm cp h) = h := by
  classical
  set wt : Site l → ℝ := fun b => Real.sqrt (cp b) * Real.sqrt (cm b) with hwt
  set F := G.cellMean wt h with hF
  have hsp : ∀ a, 0 < Real.sqrt (cp a) := fun a => Real.sqrt_pos.2 (hcp a)
  have hsm : ∀ a, 0 < Real.sqrt (cm a) := fun a => Real.sqrt_pos.2 (hcm a)
  have hmassp : ∀ a, 0 < G.cellMass cp (G.cell a) := by
    intro a
    unfold CellGrid.cellMass
    refine lt_of_lt_of_le (hcp a) ?_
    have := Finset.single_le_sum (f := fun b => if G.cell b = G.cell a then cp b else 0)
      (fun b _ => by split_ifs <;> [exact (hcp b).le; exact le_rfl]) (Finset.mem_univ a)
    simpa using this
  have hmassw : ∀ a, 0 < G.cellMass wt (G.cell a) := by
    intro a
    unfold CellGrid.cellMass
    have hw : ∀ b, 0 < wt b := fun b => mul_pos (hsp b) (hsm b)
    refine lt_of_lt_of_le (hw a) ?_
    have := Finset.single_le_sum (f := fun b => if G.cell b = G.cell a then wt b else 0)
      (fun b _ => by split_ifs <;> [exact (hw b).le; exact le_rfl]) (Finset.mem_univ a)
    simpa using this
  have hmeanp : ∀ a, G.cellMean cp (formEquiv_jumpInv G cm cp h) (G.cell a) = F (G.cell a) := by
    intro a
    set I := G.cell a
    unfold CellGrid.cellMean
    rw [div_eq_iff (hmassp a).ne']
    have e : ∀ b, (if G.cell b = I then cp b * formEquiv_jumpInv G cm cp h b else 0) =
        F I * (if G.cell b = I then cp b else 0) +
          ((if G.cell b = I then wt b * h b else 0) -
            F I * (if G.cell b = I then wt b else 0)) := by
      intro b
      split_ifs with hb
      · simp only [formEquiv_jumpInv, hb]
        rw [← hF]
        have : cp b * (Real.sqrt (cm b) / Real.sqrt (cp b)) = wt b := by
          have hs := (hsp b).ne'
          calc cp b * (Real.sqrt (cm b) / Real.sqrt (cp b))
              = (Real.sqrt (cp b) * Real.sqrt (cp b)) * (Real.sqrt (cm b) / Real.sqrt (cp b)) := by
                rw [Real.mul_self_sqrt (hcp b).le]
            _ = wt b := by simp only [hwt]; field_simp
        linear_combination (h b - F I) * this
      · ring
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hFI : F I * (∑ b, if G.cell b = I then wt b else 0) =
        ∑ b, if G.cell b = I then wt b * h b else 0 := by
      have := hmassw a
      unfold CellGrid.cellMass at this
      simp only [hF, CellGrid.cellMean, CellGrid.cellMass]
      exact div_mul_cancel₀ _ this.ne'
    rw [hFI, sub_self, add_zero]
    rfl
  funext a
  simp only [CellGrid.jumpMap, hmeanp]
  simp only [formEquiv_jumpInv, ← hwt, ← hF]
  have h1 := (hsp a).ne'
  have h2 := (hsm a).ne'
  field_simp
  ring

/-- `‖𝒯f‖²_{c⁻} ≤ (2mhi/mlo + 8)‖f‖²_{c⁺}` when the cells have `c⁺`-mass at least `mlo` and
`c⁻`-mass at most `mhi`. -/
private theorem formEquiv_jump_norm (G : CellGrid l) (cm cp : Site l → ℝ) (hcm : ∀ a, 0 < cm a)
    (hcp : ∀ a, 0 < cp a) {mlo mhi : ℝ} (hmlo : 0 < mlo)
    (hmass : ∀ I, mlo ≤ G.cellMass cp I ∧ G.cellMass cm I ≤ mhi) (f : Site l → ℝ) :
    ∑ a, cm a * G.jumpMap cm cp f a ^ 2 ≤ (2 * mhi / mlo + 8) * ∑ a, cp a * f a ^ 2 := by
  classical
  set F := G.cellMean cp f with hF
  have hpt : ∀ a, cm a * G.jumpMap cm cp f a ^ 2 ≤
      (2 * cm a + 4 * cp a) * F (G.cell a) ^ 2 + 4 * (cp a * f a ^ 2) := by
    intro a
    have hr : cm a * (Real.sqrt (cp a) / Real.sqrt (cm a)) ^ 2 = cp a := by
      rw [div_pow, Real.sq_sqrt (hcp a).le, Real.sq_sqrt (hcm a).le]
      field_simp [(hcm a).ne']
    simp only [CellGrid.jumpMap, ← hF]
    set r := Real.sqrt (cp a) / Real.sqrt (cm a)
    have h1 : (F (G.cell a) + r * (f a - F (G.cell a))) ^ 2 ≤
        2 * F (G.cell a) ^ 2 + 2 * (r ^ 2 * (f a - F (G.cell a)) ^ 2) := by
      nlinarith [sq_nonneg (F (G.cell a) - r * (f a - F (G.cell a)))]
    have h2 : (f a - F (G.cell a)) ^ 2 ≤ 2 * f a ^ 2 + 2 * F (G.cell a) ^ 2 := by
      nlinarith [sq_nonneg (f a + F (G.cell a))]
    have hc := (hcm a).le
    have hp := (hcp a).le
    calc cm a * (F (G.cell a) + r * (f a - F (G.cell a))) ^ 2
        ≤ cm a * (2 * F (G.cell a) ^ 2 + 2 * (r ^ 2 * (f a - F (G.cell a)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = 2 * cm a * F (G.cell a) ^ 2 + 2 * (cm a * r ^ 2) * (f a - F (G.cell a)) ^ 2 := by ring
      _ = 2 * cm a * F (G.cell a) ^ 2 + 2 * cp a * (f a - F (G.cell a)) ^ 2 := by rw [hr]
      _ ≤ 2 * cm a * F (G.cell a) ^ 2 + 2 * cp a * (2 * f a ^ 2 + 2 * F (G.cell a) ^ 2) := by
          gcongr
      _ = (2 * cm a + 4 * cp a) * F (G.cell a) ^ 2 + 4 * (cp a * f a ^ 2) := by ring
  -- one cell at a time
  have hcellsum : ∀ I, (∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
      (2 * cm a + 4 * cp a) * F (G.cell a) ^ 2) ≤
        (2 * mhi / mlo + 4) * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a * f a ^ 2 := by
    intro I
    have hmI := hmass I
    have hpos : 0 < G.cellMass cp I := hmlo.trans_le hmI.1
    have hmhi : 0 ≤ mhi := (Finset.sum_nonneg fun a _ => by
      split_ifs <;> [exact (hcm a).le; exact le_rfl]).trans hmI.2
    have e1 : ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
        (2 * cm a + 4 * cp a) * F (G.cell a) ^ 2 =
          (2 * G.cellMass cm I + 4 * G.cellMass cp I) * F I ^ 2 := by
      calc ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
            (2 * cm a + 4 * cp a) * F (G.cell a) ^ 2
          = ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), (2 * cm a + 4 * cp a) * F I ^ 2 :=
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
        _ = (∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), (2 * cm a + 4 * cp a)) *
              F I ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = (2 * G.cellMass cm I + 4 * G.cellMass cp I) * F I ^ 2 := by
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp only [CellGrid.cellMass, Finset.sum_filter]
    rw [e1]
    -- Jensen on the cell
    have hJ : G.cellMass cp I * F I ^ 2 ≤
        ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a * f a ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun a => G.cell a = I))
        (fun a => Real.sqrt (cp a)) (fun a => Real.sqrt (cp a) * f a)
      have e2 : ∀ a, Real.sqrt (cp a) * (Real.sqrt (cp a) * f a) = cp a * f a := fun a => by
        rw [← mul_assoc, Real.mul_self_sqrt (hcp a).le]
      have e3 : ∀ a, Real.sqrt (cp a) ^ 2 = cp a := fun a => Real.sq_sqrt (hcp a).le
      have e4 : ∀ a, (Real.sqrt (cp a) * f a) ^ 2 = cp a * f a ^ 2 := fun a => by
        rw [mul_pow, e3]
      simp only [e2, e3, e4] at hcs
      have hM : G.cellMass cp I = ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a := by
        simp only [CellGrid.cellMass, Finset.sum_filter]
      have hS : F I * G.cellMass cp I =
          ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a * f a := by
        simp only [hF, CellGrid.cellMean]
        rw [div_mul_cancel₀ _ hpos.ne']
        simp only [Finset.sum_filter]
      rw [← hM, ← hS] at hcs
      have : G.cellMass cp I * (G.cellMass cp I * F I ^ 2) ≤
          G.cellMass cp I * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a * f a ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_left this hpos
    have hcm_le : 2 * G.cellMass cm I + 4 * G.cellMass cp I ≤
        (2 * mhi / mlo + 4) * G.cellMass cp I := by
      have : mhi ≤ mhi / mlo * G.cellMass cp I := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmlo]
        nlinarith
      have e : (2 * mhi / mlo + 4) * G.cellMass cp I =
          2 * (mhi / mlo * G.cellMass cp I) + 4 * G.cellMass cp I := by ring
      linarith [hmI.2]
    have hF2 := sq_nonneg (F I)
    calc (2 * G.cellMass cm I + 4 * G.cellMass cp I) * F I ^ 2
        ≤ (2 * mhi / mlo + 4) * G.cellMass cp I * F I ^ 2 :=
          mul_le_mul_of_nonneg_right hcm_le hF2
      _ = (2 * mhi / mlo + 4) * (G.cellMass cp I * F I ^ 2) := by ring
      _ ≤ (2 * mhi / mlo + 4) * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
            cp a * f a ^ 2 := by
          refine mul_le_mul_of_nonneg_left hJ ?_
          positivity
  calc ∑ a, cm a * G.jumpMap cm cp f a ^ 2
      ≤ ∑ a, ((2 * cm a + 4 * cp a) * F (G.cell a) ^ 2 + 4 * (cp a * f a ^ 2)) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = (∑ I, ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
          (2 * cm a + 4 * cp a) * F (G.cell a) ^ 2) + 4 * ∑ a, cp a * f a ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.mul_sum]
    _ ≤ (∑ I, (2 * mhi / mlo + 4) * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
          cp a * f a ^ 2) + 4 * ∑ a, cp a * f a ^ 2 := by
        gcongr with I
        exact hcellsum I
    _ = (2 * mhi / mlo + 8) * ∑ a, cp a * f a ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]
        ring

/-- The affine path `z_j(u) = X_j + (α_j u + β_j) Y_j` on each step. -/
def formEquiv_path (X Y : ℕ → Site l → ℝ) (α β : ℕ → ℝ) : ℕ → ℝ → Site l → ℝ :=
  fun j u => X j + (α j * u + β j) • Y j

/-- The forward carriage through the returns: `X_0 = f`, `X_j = 𝒯_j⁻¹ X_{j−1}` at a return
and `X_j = X_{j−1}` otherwise (the path of (B3-3-64)). -/
def formEquiv_fwd (T : Track l) (f : Site l → ℝ) : ℕ → Site l → ℝ
  | 0 => f
  | j + 1 => if j + 1 ∈ T.ret then
      formEquiv_jumpInv (T.grid (j + 1)) (T.pre (j + 1)).c (T.dat (j + 1)).c (formEquiv_fwd T f j)
    else formEquiv_fwd T f j

/-- The backward carriage `Y_d` of `g` from the last step, `d` steps back: `𝒯_j` at a
return `j`. -/
def formEquiv_bwdAux (T : Track l) (k : ℕ) (g : Site l → ℝ) : ℕ → Site l → ℝ
  | 0 => g
  | d + 1 => if k - 1 - d ∈ T.ret then
      (T.grid (k - 1 - d)).jumpMap (T.pre (k - 1 - d)).c (T.dat (k - 1 - d)).c
        (formEquiv_bwdAux T k g d)
    else formEquiv_bwdAux T k g d

/-- The backward carriage of `g` on the step `j < k`: `Y_{k−1} = g`, `Y_{j−1} = 𝒯_j Y_j` at a
return and `Y_{j−1} = Y_j` otherwise (the path of (B3-3-65)). -/
def formEquiv_bwd (T : Track l) (k : ℕ) (g : Site l → ℝ) (j : ℕ) : Site l → ℝ :=
  formEquiv_bwdAux T k g (k - 1 - j)

private theorem formEquiv_fwd_jump (T : Track l) {k : ℕ}
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (f : Site l → ℝ) :
    ∀ j, 0 < j → j < k → formEquiv_fwd T f (j - 1) =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c (formEquiv_fwd T f j)
      else formEquiv_fwd T f j := by
  intro j hj0 hjk
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, formEquiv_fwd]
  split_ifs with h
  · rw [formEquiv_jump_inv _ _ _ (hM (i + 1) hjk.le).2.1 (hM (i + 1) hjk.le).1.1]
  · rfl

private theorem formEquiv_bwd_jump (T : Track l) (k : ℕ) (g : Site l → ℝ) :
    ∀ j, 0 < j → j < k → formEquiv_bwd T k g (j - 1) =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c (formEquiv_bwd T k g j)
      else formEquiv_bwd T k g j := by
  intro j hj0 hjk
  unfold formEquiv_bwd
  have e : k - 1 - (j - 1) = (k - 1 - j) + 1 := by omega
  have e2 : k - 1 - (k - 1 - j) = j := by omega
  rw [e, formEquiv_bwdAux, e2]

private theorem formEquiv_bwd_last (T : Track l) (k : ℕ) (g : Site l → ℝ) :
    formEquiv_bwd T k g (k - 1) = g := by
  unfold formEquiv_bwd
  rw [Nat.sub_self]
  rfl

/-- The affine path is admissible when `X` and `Y` are carried through the returns and the
coefficient `α_j u + β_j` is continuous at the nodes. -/
private theorem formEquiv_path_adm (T : Track l) (k : ℕ) (X Y : ℕ → Site l → ℝ) (α β : ℕ → ℝ)
    (hX : ∀ j, 0 < j → j < k → X (j - 1) =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c (X j) else X j)
    (hY : ∀ j, 0 < j → j < k → Y (j - 1) =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c (Y j) else Y j)
    (hφ : ∀ j, 0 < j → j < k → α (j - 1) * T.s j + β (j - 1) = α j * T.s j + β j) :
    T.Admissible k (formEquiv_path X Y α β) := by
  refine ⟨fun j _ => ?_, fun j hj0 hjk => ?_⟩
  · have : ContDiff ℝ 1 (formEquiv_path X Y α β j) := by
      unfold formEquiv_path
      fun_prop
    exact this.contDiffOn
  · simp only [formEquiv_path]
    rw [hX j hj0 hjk, hY j hj0 hjk, hφ j hj0 hjk]
    split_ifs
    · rw [formEquiv_jump_lin]
    · rfl

private theorem formEquiv_path_deriv (X Y : ℕ → Site l → ℝ) (α β : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    deriv (formEquiv_path X Y α β j) u = α j • Y j := by
  have h1 : HasDerivAt (fun u => α j * u + β j) (α j) u := by
    simpa using ((hasDerivAt_id u).const_mul (α j)).add_const (β j)
  have h2 : HasDerivAt (formEquiv_path X Y α β j) (α j • Y j) u := by
    change HasDerivAt (fun x => X j + (α j * x + β j) • Y j) _ u
    exact (h1.smul_const (Y j)).const_add (X j)
  exact h2.deriv

/-- The action of the affine path. -/
private theorem formEquiv_path_action (T : Track l) (k : ℕ) (X Y : ℕ → Site l → ℝ)
    (α β : ℕ → ℝ) :
    T.action k (formEquiv_path X Y α β) =
      (T.dat 0).energy (X 0 + (α 0 * T.s 0 + β 0) • Y 0) +
        ∑ j ∈ Finset.range k, (T.s (j + 1) - T.s j) * (α j ^ 2 * (T.dat j).sqNorm (Y j)) := by
  unfold Track.action
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [formEquiv_path_deriv, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  unfold SpatialData.sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Node times increase along increasing steps. -/
private theorem formEquiv_s_mono (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1)) :
    ∀ i j, i ≤ j → j ≤ k → T.s i ≤ T.s j := by
  intro i j hij hjk
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hs j (by omega)).le
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

/-- A finite set of nodes whose times lie in `[α, β]` with gaps at least `d₀ > 0` has at most
`1 + (β − α)/d₀` elements. -/
private theorem formEquiv_card_le (t : ℕ → ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) (A : Finset ℕ)
    (hgap : ∀ i ∈ A, ∀ j ∈ A, i < j → d₀ ≤ t j - t i) (α β : ℝ)
    (hA : ∀ i ∈ A, α ≤ t i ∧ t i ≤ β) (hαβ : α ≤ β) :
    (A.card : ℝ) ≤ 1 + (β - α) / d₀ := by
  classical
  suffices H : ∀ β, (∀ i ∈ A, α ≤ t i ∧ t i ≤ β) → α ≤ β + d₀ →
      (A.card : ℝ) ≤ 1 + (β - α) / d₀ from H β hA (by linarith)
  clear hA hαβ β
  induction A using Finset.induction_on_max with
  | empty =>
    intro β _ h
    simp only [Finset.card_empty, Nat.cast_zero]
    have : -1 ≤ (β - α) / d₀ := by rw [le_div_iff₀ hd₀]; linarith
    linarith
  | insert a A hlt ih =>
    intro β hβ _
    have ha : a ∉ A := fun h => lt_irrefl a (hlt a h)
    have hgA : ∀ i ∈ A, ∀ j ∈ A, i < j → d₀ ≤ t j - t i := fun i hi j hj =>
      hgap i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hta := hβ a (Finset.mem_insert_self a A)
    have h1 := ih hgA (t a - d₀) (fun i hi => ⟨(hβ i (Finset.mem_insert_of_mem hi)).1, by
      have := hgap i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a A) (hlt i hi)
      linarith⟩) (by linarith)
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have e : 1 + (t a - d₀ - α) / d₀ + 1 = 1 + (t a - α) / d₀ := by field_simp; ring
    have h2 : (t a - α) / d₀ ≤ (β - α) / d₀ := div_le_div_of_nonneg_right (by linarith) hd₀.le
    linarith

/-- The window bound for a backward carriage: on the step `j < k`,
`‖Y_j‖²_{c_j} ≤ (K e^{1/4})^{N_j} e^{1/4 + 5(s_k − s_j)/4} ‖Y_{k−1}‖²_{c_k^−}`,
`K = 2mhi/mlo + 8`, `N_j` the number of returns strictly between `j` and `k`. -/
private theorem formEquiv_window (T : Track l) {k : ℕ} {η mlo mhi : ℝ}
    (hη : η ≤ 1 / 4) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hmlo : 0 < mlo) (hmhi : 0 ≤ mhi)
    (hmass : ∀ j ∈ T.ret, 0 < j → j < k → ∀ I, mlo ≤ (T.grid j).cellMass (T.dat j).c I ∧
      (T.grid j).cellMass (T.pre j).c I ≤ mhi)
    (Y : ℕ → Site l → ℝ)
    (hY : ∀ j, 0 < j → j < k → Y (j - 1) =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c (Y j) else Y j) :
    ∀ j < k, (T.dat j).sqNorm (Y j) ≤
      ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^ ((T.ret.filter (fun i => j < i ∧ i < k)).card) *
        Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) * (T.pre k).sqNorm (Y (k - 1)) := by
  classical
  have hmono := formEquiv_s_mono T hs
  have hK1 : 1 ≤ (2 * mhi / mlo + 8) * Real.exp (1 / 4) := by
    have h1 : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ 2 * mhi / mlo + 8 := by have : 0 ≤ 2 * mhi / mlo := by positivity
                                          linarith
    nlinarith
  have hW0 : 0 ≤ (T.pre k).sqNorm (Y (k - 1)) :=
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM k le_rfl).2.1 a).le (sq_nonneg _)
  suffices H : ∀ d, ∀ j, k - j = d → j < k → (T.dat j).sqNorm (Y j) ≤
      ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^ ((T.ret.filter (fun i => j < i ∧ i < k)).card) *
        Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) * (T.pre k).sqNorm (Y (k - 1)) from
    fun j hj => H _ j rfl hj
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro j hd hj
  have hex : ∃ i, j < i ∧ i ≤ k ∧ (i ∈ T.ret ∨ i = k) := ⟨k, hj, le_rfl, Or.inr rfl⟩
  set r := Nat.find hex with hr
  obtain ⟨hjr, hrk, hrr⟩ := Nat.find_spec hex
  rw [← hr] at hjr hrk hrr
  have hnone : ∀ i, j < i → i < r → i ∉ T.ret := by
    intro i hji hir hi
    exact Nat.find_min hex (hr ▸ hir) ⟨hji, by omega, Or.inl hi⟩
  -- the carriage is constant on the steps `j, …, r − 1`
  have hconst : ∀ i, j ≤ i → i < r → Y i = Y j := by
    intro i hji hir
    induction i with
    | zero => obtain rfl : j = 0 := by omega
              rfl
    | succ i ihi =>
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · have := hY (i + 1) (by omega) (by omega)
        simp only [hnone (i + 1) h hir, ↓reduceIte, Nat.add_sub_cancel] at this
        rw [← this]
        exact ihi (by omega) (by omega)
      · obtain rfl : j = i + 1 := by omega
        rfl
  have hYr : Y (r - 1) = Y j := hconst (r - 1) (by omega) (by omega)
  -- (6.1) from the step `j` to the incoming trace at `r`
  have hdrift : (T.dat j).sqNorm (Y j) ≤
      Real.exp (1 / 4 + 5 / 4 * (T.s r - T.s j)) * (T.pre r).sqNorm (Y (r - 1)) := by
    rw [hYr]
    unfold SpatialData.sqNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := hmd j r hjr hrk (fun i hi hji => hnone i hji.1 hji.2 hi) a
    have hcj := (hM j (by omega)).1.1 a
    have hcr := (hM r hrk).2.1 a
    have hΔ : 0 ≤ T.s r - T.s j := by linarith [hmono j r hjr.le hrk]
    have hlog : Real.log ((T.dat j).c a / (T.pre r).c a) ≤ 1 / 4 + 5 / 4 * (T.s r - T.s j) := by
      rw [Real.log_div hcj.ne' hcr.ne']
      rw [Real.log_div hcr.ne' hcj.ne'] at h
      have := (abs_le.1 h).1
      nlinarith
    have h2 := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (div_pos hcj hcr), div_le_iff₀ hcr] at h2
    calc (T.dat j).c a * Y j a ^ 2 ≤
        Real.exp (1 / 4 + 5 / 4 * (T.s r - T.s j)) * (T.pre r).c a * Y j a ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  by_cases hrk2 : r = k
  · rw [hrk2] at hdrift
    have hP : 1 ≤ ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^
        ((T.ret.filter (fun i => j < i ∧ i < k)).card) := one_le_pow₀ hK1
    have hE0 : 0 ≤ Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) * (T.pre k).sqNorm (Y (k - 1)) :=
      mul_nonneg (Real.exp_pos _).le hW0
    calc (T.dat j).sqNorm (Y j) ≤
        Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) * (T.pre k).sqNorm (Y (k - 1)) := hdrift
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left hE0 hP
  have hrk3 : r < k := lt_of_le_of_ne hrk hrk2
  have hret : r ∈ T.ret := hrr.resolve_right hrk2
  -- the return at `r`
  have hjump := hY r (by omega) hrk3
  simp only [hret, ↓reduceIte] at hjump
  have hJ := formEquiv_jump_norm (T.grid r) (T.pre r).c (T.dat r).c (hM r hrk).2.1
    (hM r hrk).1.1 hmlo (fun I => hmass r hret (by omega) hrk3 I) (Y r)
  have hIH := ih (k - r) (by omega) r rfl hrk3
  have hcard : (T.ret.filter (fun i => j < i ∧ i < k)).card =
      (T.ret.filter (fun i => r < i ∧ i < k)).card + 1 := by
    have e : T.ret.filter (fun i => j < i ∧ i < k) =
        insert r (T.ret.filter (fun i => r < i ∧ i < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hji, hik⟩
        rcases lt_trichotomy i r with h | h | h
        · exact absurd hi (hnone i hji h)
        · exact Or.inl h
        · exact Or.inr ⟨hi, h, hik⟩
      · rintro (rfl | ⟨hi, hri, hik⟩)
        · exact ⟨hret, hjr, hrk3⟩
        · exact ⟨hi, hjr.trans hri, hik⟩
    rw [e, Finset.card_insert_of_notMem]
    simp
  rw [hcard, pow_succ]
  have hsq : (T.pre r).sqNorm (Y (r - 1)) ≤ (2 * mhi / mlo + 8) * (T.dat r).sqNorm (Y r) := by
    rw [hjump]; exact hJ
  set Q := ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^
    ((T.ret.filter (fun i => r < i ∧ i < k)).card)
  have hK0 : 0 ≤ 2 * mhi / mlo + 8 := by positivity
  have hA := Real.exp_pos (1 / 4 + 5 / 4 * (T.s r - T.s j))
  have hexp : Real.exp (1 / 4 + 5 / 4 * (T.s r - T.s j)) *
      Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s r)) =
        Real.exp (1 / 4) * Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc (T.dat j).sqNorm (Y j)
      ≤ Real.exp (1 / 4 + 5 / 4 * (T.s r - T.s j)) * (T.pre r).sqNorm (Y (r - 1)) := hdrift
    _ ≤ Real.exp (1 / 4 + 5 / 4 * (T.s r - T.s j)) *
          ((2 * mhi / mlo + 8) * (T.dat r).sqNorm (Y r)) :=
        mul_le_mul_of_nonneg_left hsq hA.le
    _ ≤ Real.exp (1 / 4 + 5 / 4 * (T.s r - T.s j)) * ((2 * mhi / mlo + 8) *
          (Q * Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s r)) * (T.pre k).sqNorm (Y (k - 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIH hK0) hA.le
    _ = Q * ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) *
          Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) * (T.pre k).sqNorm (Y (k - 1)) := by
        linear_combination (Q * (2 * mhi / mlo + 8) * (T.pre k).sqNorm (Y (k - 1))) * hexp

/-- `‖x + y‖²_c ≤ 2‖x‖²_c + 2‖y‖²_c` for nonnegative masses. -/
private theorem formEquiv_sqNorm_add (d : SpatialData l) (hc : ∀ a, 0 ≤ d.c a)
    (x y : Site l → ℝ) : d.sqNorm (x + y) ≤ 2 * d.sqNorm x + 2 * d.sqNorm y := by
  unfold SpatialData.sqNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (hc a) (sq_nonneg (x a - y a))]

/-- (B3-3-64)–(B3-3-65): an admissible path ending at `g` whose action is at most
`2E_0(f) + 4W‖g − X_{k−1}‖²_{c_t^−}`, with `X` the carriage of `f` through the returns
and `W = (K e^{1/4})^{⌈1 + 2/d₀⌉} e^{11/4}`, `K = 2mhi/mlo + 8`. -/
private theorem formEquiv_upper_path (T : Track l) {k : ℕ} {η mlo mhi d₀ : ℝ} (hk : 0 < k)
    (hη : η ≤ 1 / 4) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hmlo : 0 < mlo) (hmhi : 0 ≤ mhi) (hd₀ : 0 < d₀)
    (hmass : ∀ j ∈ T.ret, 0 < j → j < k → ∀ I, mlo ≤ (T.grid j).cellMass (T.dat j).c I ∧
      (T.grid j).cellMass (T.pre j).c I ≤ mhi)
    (hgap : ∀ j ∈ T.ret, ∀ j' ∈ T.ret, j < j' → d₀ ≤ T.s j' - T.s j) (f g : Site l → ℝ) :
    ∃ z, T.Admissible k z ∧ T.endVal k z = g ∧
      T.action k z ≤ 2 * (T.dat 0).energy f +
        4 * (((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^ ⌈1 + 2 / d₀⌉₊ * Real.exp (11 / 4)) *
          (T.pre k).sqNorm (g - formEquiv_fwd T f (k - 1)) := by
  classical
  set X := formEquiv_fwd T f
  set h := g - X (k - 1) with hh
  set Y := formEquiv_bwd T k h
  set W := ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^ ⌈1 + 2 / d₀⌉₊ * Real.exp (11 / 4) with hWdef
  have hmono := formEquiv_s_mono T hs
  have hX := formEquiv_fwd_jump T hM f
  have hY := formEquiv_bwd_jump T k h
  have hYk : Y (k - 1) = h := formEquiv_bwd_last T k h
  have hK1 : 1 ≤ (2 * mhi / mlo + 8) * Real.exp (1 / 4) := by
    have h1 : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ 2 * mhi / mlo + 8 := by
      have : 0 ≤ 2 * mhi / mlo := by positivity
      linarith
    nlinarith
  have hh0 : 0 ≤ (T.pre k).sqNorm h :=
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM k le_rfl).2.1 a).le (sq_nonneg _)
  -- the window bound on the last `2` units of time
  have hW : ∀ j < k, T.s k - T.s j ≤ 2 → (T.dat j).sqNorm (Y j) ≤ W * (T.pre k).sqNorm h := by
    intro j hj h2
    have hw := formEquiv_window T hη hs hM hmd hmlo hmhi hmass Y hY j hj
    rw [hYk] at hw
    set A := T.ret.filter (fun i => j < i ∧ i < k)
    have hcard : (A.card : ℝ) ≤ 1 + 2 / d₀ := by
      have := formEquiv_card_le T.s hd₀ A (fun i hi j' hj' hij =>
        hgap i (Finset.mem_filter.1 hi).1 j' (Finset.mem_filter.1 hj').1 hij) (T.s j) (T.s k)
        (fun i hi => by
          obtain ⟨-, hji, hik⟩ := Finset.mem_filter.1 hi
          exact ⟨hmono j i hji.le hik.le, hmono i k hik.le le_rfl⟩) (hmono j k hj.le le_rfl)
      have : (T.s k - T.s j) / d₀ ≤ 2 / d₀ := div_le_div_of_nonneg_right h2 hd₀.le
      linarith
    have hcard' : A.card ≤ ⌈1 + 2 / d₀⌉₊ := by
      have := hcard.trans (Nat.le_ceil (1 + 2 / d₀))
      exact_mod_cast this
    have hp := pow_le_pow_right₀ hK1 hcard'
    have he : Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) ≤ Real.exp (11 / 4) :=
      Real.exp_le_exp.2 (by linarith)
    calc (T.dat j).sqNorm (Y j)
        ≤ ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^ A.card *
            Real.exp (1 / 4 + 5 / 4 * (T.s k - T.s j)) * (T.pre k).sqNorm h := hw
      _ ≤ W * (T.pre k).sqNorm h := by
          refine mul_le_mul_of_nonneg_right ?_ hh0
          exact mul_le_mul hp he (Real.exp_pos _).le (by positivity)
  have hW0 : 0 ≤ W := by positivity
  have hE0 := (formEquiv_energy_bounds _ (hM 0 (Nat.zero_le _)).1 f).1
  have hY0 : ∀ j ≤ k, 0 ≤ (T.dat j).sqNorm (Y j) := fun j hj =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM j hj).1.1 a).le (sq_nonneg _)
  by_cases hlong : 1 ≤ T.s k - T.s 0
  · -- the long case: the correction is switched on over the last window `[s_p, s_k]`
    set p := Nat.findGreatest (fun p => 1 ≤ T.s k - T.s p) k with hpdef
    have hp1 : 1 ≤ T.s k - T.s p := Nat.findGreatest_spec (P := fun p => 1 ≤ T.s k - T.s p)
      (Nat.zero_le k) hlong
    have hpk : p ≤ k := Nat.findGreatest_le k
    have hpk' : p < k := by
      rcases Nat.lt_or_ge p k with h | h
      · exact h
      · have : p = k := le_antisymm hpk h
        rw [this, sub_self] at hp1; norm_num at hp1
    have hp2 : T.s k - T.s p ≤ 2 := by
      have hn := Nat.findGreatest_is_greatest (P := fun p => 1 ≤ T.s k - T.s p)
        (Nat.lt_succ_self p) (by omega : p + 1 ≤ k)
      have := hmesh p hpk'
      simp only [not_le] at hn
      linarith
    set L := T.s k - T.s p with hL
    have hL0 : 0 < L := by linarith
    set α : ℕ → ℝ := fun j => if j < p then 0 else 1 / L with hα
    set β : ℕ → ℝ := fun j => -(α j * T.s p) with hβ
    refine ⟨formEquiv_path X Y α β, formEquiv_path_adm T k X Y α β hX hY fun j hj0 hjk => ?_,
      ?_, ?_⟩
    · simp only [hβ, hα]
      by_cases h1 : j < p
      · have h2 : j - 1 < p := by omega
        simp [h1, h2]
      · by_cases h3 : j = p
        · subst h3; ring
        · have h2 : ¬ (j - 1 < p) := by omega
          simp [h1, h2]
    · change X (k - 1) + (α (k - 1) * T.s k + β (k - 1)) • Y (k - 1) = g
      have h1 : ¬ (k - 1 < p) := by omega
      have : α (k - 1) * T.s k + β (k - 1) = 1 := by
        simp only [hβ, hα, h1, ↓reduceIte]
        field_simp
        ring
      rw [this, one_smul, hYk, hh]
      abel
    · rw [formEquiv_path_action]
      have h0 : α 0 * T.s 0 + β 0 = 0 := by
        simp only [hβ, hα]
        by_cases hp0 : 0 < p
        · simp [hp0]
        · have : p = 0 := by omega
          simp [this]
      rw [h0, zero_smul, add_zero]
      have hterm : ∀ j ∈ Finset.range k, (T.s (j + 1) - T.s j) * (α j ^ 2 * (T.dat j).sqNorm (Y j))
          ≤ (if j < p then 0 else T.s (j + 1) - T.s j) * (W * (T.pre k).sqNorm h / L ^ 2) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        by_cases h1 : j < p
        · simp [hα, h1]
        · simp only [hα, h1, ↓reduceIte]
          have hjw := hW j hj' (by linarith [hmono p j (by omega) hj'.le])
          have hΔ := (hs j hj').le
          rw [div_pow, one_pow]
          have : 1 / L ^ 2 * (T.dat j).sqNorm (Y j) ≤ W * (T.pre k).sqNorm h / L ^ 2 := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hjw (by positivity)
          exact mul_le_mul_of_nonneg_left this (by linarith)
      have hsum : ∑ j ∈ Finset.range k, (if j < p then 0 else T.s (j + 1) - T.s j) = L := by
        rw [← Finset.sum_range_add_sum_Ico _ hpk]
        have e1 : ∑ j ∈ Finset.range p, (if j < p then 0 else T.s (j + 1) - T.s j) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [Finset.mem_range.1 hj]
        have e2 : ∑ j ∈ Finset.Ico p k, (if j < p then 0 else T.s (j + 1) - T.s j) =
            ∑ j ∈ Finset.Ico p k, (T.s (j + 1) - T.s j) :=
          Finset.sum_congr rfl fun j hj => by
            simp [not_lt.2 (Finset.mem_Ico.1 hj).1]
        rw [e1, e2, Finset.sum_Ico_sub _ hpk, zero_add]
      have h3 := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul, hsum] at h3
      have h4 : L * (W * (T.pre k).sqNorm h / L ^ 2) ≤ W * (T.pre k).sqNorm h := by
        rw [show L * (W * (T.pre k).sqNorm h / L ^ 2) = W * (T.pre k).sqNorm h / L by
          field_simp]
        rw [div_le_iff₀ hL0]
        nlinarith [mul_nonneg hW0 hh0]
      rw [show X 0 = f from rfl]
      nlinarith [mul_nonneg hW0 hh0]
  · -- the short case: the correction is carried by the constant pieces
    rw [not_le] at hlong
    refine ⟨formEquiv_path X Y (fun _ => 0) (fun _ => 1),
      formEquiv_path_adm T k X Y _ _ hX hY fun _ _ _ => rfl, ?_, ?_⟩
    · change X (k - 1) + ((0 : ℝ) * T.s k + 1) • Y (k - 1) = g
      rw [zero_mul, zero_add, one_smul, hYk, hh]
      abel
    · rw [formEquiv_path_action]
      simp only [zero_mul, zero_add, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero, add_zero]
      have h1 := formEquiv_energy_add _ (hM 0 (Nat.zero_le _)).1 (X 0) (Y 0)
      have h2 := (formEquiv_energy_bounds _ (hM 0 (Nat.zero_le _)).1 (Y 0)).2
      have h3 := hW 0 hk (by linarith)
      have hX0 : X 0 = f := rfl
      rw [hX0] at h1 ⊢
      nlinarith

end Paths

/-! ### The form equivalence -/

section Assembly

/-- A comparable grid at `(1/4, 4)` is comparable at `(κ₋, κ₊)` when `κ₋ ≤ 1/4` and
`4 ≤ κ₊`. -/
private theorem formEquiv_comparable_mono {l : ℕ} (G : CellGrid l) {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm ≤ 1 / 4) (h2 : 4 ≤ κp) (hG : G.Comparable (1 / 4) 4 ℓ) :
    G.Comparable κm κp ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz (1 / 4) 4 ℓ →
      ArcComparable cz κm κp ℓ := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
    · rcases hlo with h | h
      · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
      · exact Or.inr h
    · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The scales `ℓ_{s_j}` increase from `ℓ_{s_0} ≥ 2` to `ℓ_{s_k} ≤ l`, and `𝔪 > 0`. -/
private theorem formEquiv_ell {l : ℕ} [NeZero l] (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) :
    0 < m ∧ ∀ j ≤ k, ellAt m (T.s 0) ≤ ellAt m (T.s j) ∧ ellAt m (T.s j) ≤ ellAt m (T.s k) := by
  obtain ⟨-, -, h2, -, -, -, -⟩ := hB
  have hm0 : 0 < m := by
    by_contra h
    rw [not_lt] at h
    have : ellAt m (T.s 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    linarith
  refine ⟨hm0, fun j hj => ⟨?_, ?_⟩⟩ <;> unfold ellAt <;>
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hm0.le
  · have := formEquiv_s_mono T hs 0 j (Nat.zero_le j) hj; linarith
  · have := formEquiv_s_mono T hs j k hj le_rfl; linarith

/-- The form `𝒟_c` of positive masses is nonnegative. -/
private theorem formEquiv_form_nonneg {l : ℕ} [NeZero l] (G : CellGrid l) (c : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs <;> positivity

/-- The interpolant of (6.16): for `g` on `T_t` there is `f` with
`‖g − f‖²_{c_t^−} + E_0(f) + Ω_j(f)² ≲ 𝒟_{c_t^−}(g)` on every comparable grid at every node. -/
private theorem formEquiv_interp_bounds (κm κp mlo mhi bin Bin J0 J60 : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : Track l) (m : ℝ) (k : ℕ),
      (∀ j < k, T.s j < T.s (j + 1)) → T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k →
      ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s k)) → ∀ g : Site l → ℝ,
      ∃ f : Site l → ℝ,
        (T.pre k).sqNorm (g - f) ≤ C * G.form (T.pre k).c g ∧
        (T.dat 0).energy f ≤ C * G.form (T.pre k).c g ∧
        ∀ j ≤ k, ∀ G' : CellGrid l, G'.Comparable κm κp (ellAt m (T.s j)) →
          G'.oscSq f ≤ C * G.form (T.pre k).c g := by
  obtain ⟨Cce, hCce, hce⟩ := interp_coarse_energy κm κp mlo mhi 1 ⟨hκ.1, by linarith⟩ hm one_pos
  obtain ⟨Ccg, hCcg, hcg⟩ := spatial_changeGrid κm κp mlo mhi ⟨hκ.1, by linarith⟩ hm
  set R : ℕ := ⌈2 * κp⌉₊ + 3 with hR
  set cR : ℝ := (2 * (R : ℝ) + 1) ^ 4 * (2 * (R : ℝ)) ^ 2 with hcR
  have hcR0 : 0 ≤ cR := by positivity
  have hBin : 0 < Bin := hb.1.trans_le hb.2
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  set Ω : ℝ := 1024 * ((κp + 2) / κm) ^ 2 with hΩ
  have hΩ0 : 0 ≤ Ω := by positivity
  refine ⟨Cce * (2 + 2 * mhi * cR + Bin * Ccg * 36 * cR + Ω * cR), by positivity, ?_⟩
  intro l _ T m k hs hB G hG g
  obtain ⟨hm0, hℓ⟩ := formEquiv_ell T hs hB
  obtain ⟨hMk, hmass, h2, hlt, ⟨G0, hG0, hE0⟩, -, -⟩ := hB
  have hsk : T.s 0 ≤ T.s k := formEquiv_s_mono T hs 0 k (Nat.zero_le k) le_rfl
  set ℓ0 := ellAt m (T.s 0) with hℓ0
  set ℓt := ellAt m (T.s k) with hℓt
  have hℓ0t : ℓ0 ≤ ℓt := (hℓ k le_rfl).1
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := interp_scale_unique l ℓ0 (by linarith) (by linarith)
  set ep := T.epoch k with hepdef
  have hl2 : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hep : T.s 0 + 2 * (ep : ℝ) * Real.log 2 ≤ T.s k ∧
      T.s k < T.s 0 + 2 * ((ep : ℝ) + 1) * Real.log 2 := by
    have h1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hsk) hl2.le)
    have h3 := Nat.lt_floor_add_one ((T.s k - T.s 0) / (2 * Real.log 2))
    rw [le_div_iff₀ hl2] at h1
    rw [div_lt_iff₀ hl2] at h3
    simp only [hepdef, Track.epoch]
    constructor <;> nlinarith
  obtain ⟨hepn, -, hsc2⟩ := interp_epoch_scale m (T.s 0) (T.s k) l n ep hm0 ⟨hn1, hn2⟩ hep hlt
  have hGt : (interpGrid l (n - ep) 0).Comparable (1 / 4) 4 ℓt :=
    formEquiv_grid_comparable hepn
      (interp_grid_comparable m (T.s 0) (T.s k) l n ep h2 ⟨hn1, hn2⟩ hep hlt)
  have hG0' : (interpGrid l n 0).Comparable (1 / 4) 4 ℓ0 :=
    interp_grid_comparable m (T.s 0) (T.s 0) l n 0 h2 ⟨hn1, hn2⟩
      ⟨by simp, by push_cast; linarith⟩ (le_trans hℓ0t hlt)
  have hGt' := formEquiv_comparable_mono _ (by linarith) hκ.2.1 hκ.2.2 hGt
  have hG0'' := formEquiv_comparable_mono _ (by linarith) hκ.2.1 hκ.2.2 hG0'
  have h2n : 2 ^ n ≤ l := by
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have h3 : ℓ0 * 2 ^ n ≤ l := by rw [le_div_iff₀ hpos] at hn1; exact hn1
    have : ((2 ^ n : ℕ) : ℝ) ≤ l := by push_cast; nlinarith
    exact_mod_cast this
  have h2N : 2 ^ (n - ep) ≤ l :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n ep)).trans h2n
  have hmt := fun I => hmass k le_rfl _ hGt' I
  have hmG := fun I => hmass k le_rfl _ hG I
  have hm0n := fun I => hmass 0 (Nat.zero_le k) _ hG0'' I
  have hmG0 := fun I => hmass 0 (Nat.zero_le k) _ hG0 I
  set c := (T.pre k).c with hc
  have hcpos := (hMk k le_rfl).2.1
  set w := interpCoarse l (n - ep) c g with hw
  set f := interpLift l n (formEquiv_interp n ep w) with hf
  set D := G.form c g with hD
  have hce' := hce l (n - ep) c ℓt G (G.form c) h2N hcpos (by linarith) hG hGt'
    (fun I => ⟨(hmG I).2.2.1, (hmG I).2.2.2⟩) (fun I => ⟨(hmt I).2.2.1, (hmt I).2.2.2⟩)
    (fun g => by rw [one_mul]) g
  set A1 := ∑ a, c a * (g a - interpLift l (n - ep) w a) ^ 2 with hA1
  have hA10 : 0 ≤ A1 := Finset.sum_nonneg fun a _ => mul_nonneg (hcpos a).le (sq_nonneg _)
  have hGX0 : 0 ≤ interpGX w := by
    unfold interpGX; exact Finset.sum_nonneg fun x _ => by positivity
  have hD0 : 0 ≤ D := formEquiv_form_nonneg G c (fun a => (hcpos a).le) g
  have hSR := formEquiv_S_sq w R
  have hSle : ∀ r ≤ R, ∑ Q, formEquiv_S w r Q ^ 2 ≤ ∑ Q, formEquiv_S w R Q ^ 2 :=
    fun r hr => Finset.sum_le_sum fun Q _ =>
      pow_le_pow_left₀ (formEquiv_S_nonneg w r Q) (formEquiv_S_mono w hr Q) 2
  have hSR' : ∑ Q, formEquiv_S w R Q ^ 2 ≤ cR * (Cce * D) := by
    refine hSR.trans (mul_le_mul_of_nonneg_left ?_ hcR0)
    linarith
  set Ctot := 2 + 2 * mhi * cR + Bin * Ccg * 36 * cR + Ω * cR with hCtot
  have hX : ∀ x : ℝ, 0 ≤ x → x ≤ Ctot → x * (Cce * D) ≤ Cce * Ctot * D := by
    intro x hx hxC
    have := mul_le_mul_of_nonneg_right hxC (mul_nonneg hCce.le hD0)
    linarith
  refine ⟨f, ?_, ?_, ?_⟩
  · -- `‖g − f‖² ≤ 2‖g − w↑‖² + 2‖w↑ − f‖²`
    have hdist := formEquiv_dist hepn c (fun a => (hcpos a).le) mhi (fun I => (hmt I).2.2.2) w
    have e : g - f = (g - interpLift l (n - ep) w) + (interpLift l (n - ep) w - f) := by abel
    have hadd := formEquiv_sqNorm_add (T.pre k) (fun a => (hcpos a).le)
      (g - interpLift l (n - ep) w) (interpLift l (n - ep) w - f)
    rw [← e] at hadd
    have h1 : (T.pre k).sqNorm (g - interpLift l (n - ep) w) = A1 := by
      simp only [SpatialData.sqNorm, Pi.sub_apply, hA1, hc]
    have h3 : (T.pre k).sqNorm (interpLift l (n - ep) w - f) ≤ mhi * (cR * (Cce * D)) := by
      have : (T.pre k).sqNorm (interpLift l (n - ep) w - f) =
          ∑ a, c a * (interpLift l (n - ep) w a -
            interpLift l n (formEquiv_interp n ep w) a) ^ 2 := by
        simp only [SpatialData.sqNorm, Pi.sub_apply, hc, hf]
      rw [this]
      exact hdist.trans (mul_le_mul_of_nonneg_left ((hSle 1 (by omega)).trans hSR') hmhi.le)
    have h4 := hX (2 + 2 * mhi * cR) (by positivity) (by
      have : 0 ≤ Bin * Ccg * 36 * cR + Ω * cR := by positivity
      linarith)
    nlinarith
  · -- `E_0(f) ≤ B_in 𝒟_0(f) ≲ 𝒟^{(n)}_0(f) ≤ 36 ∑ S_3²`
    have h1 := (hE0 f).2
    have h2' := (hcg l (T.dat 0).c ℓ0 G0 (interpGrid l n 0) (hMk 0 (Nat.zero_le k)).1.1
      (by linarith) hG0 hG0'' (fun I => ⟨(hmG0 I).1, (hmG0 I).2.1⟩)
      (fun I => ⟨(hm0n I).1, (hm0n I).2.1⟩) f).1
    have h3 := formEquiv_energy_interp hepn h2n (T.dat 0).c
      (fun I => hm.1.trans_le (hm0n I).1) w
    have h4 : 36 * ∑ Q, formEquiv_S w 3 Q ^ 2 ≤ 36 * (cR * (Cce * D)) := by
      have := (hSle 3 (by omega)).trans hSR'
      linarith
    have h5 := hX (Bin * Ccg * 36 * cR) (by positivity) (by
      have : 0 ≤ 2 + 2 * mhi * cR + Ω * cR := by positivity
      linarith)
    calc (T.dat 0).energy f ≤ Bin * G0.form (T.dat 0).c f := h1
      _ ≤ Bin * (Ccg * (interpGrid l n 0).form (T.dat 0).c f) :=
          mul_le_mul_of_nonneg_left h2' hBin.le
      _ ≤ Bin * (Ccg * (36 * (cR * (Cce * D)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans h4) hCcg.le) hBin.le
      _ = Bin * Ccg * 36 * cR * (Cce * D) := by ring
      _ ≤ _ := h5
  · intro j hj G' hG'
    have hj' := hℓ j hj
    have h1 := formEquiv_osc hepn w hκ.1 (by linarith) (by linarith) G' hG'
      (by linarith) (by linarith) hj'.2 hsc2.le hGt
    have h5 := hX (Ω * cR) (by positivity) (by
      have : 0 ≤ 2 + 2 * mhi * cR + Bin * Ccg * 36 * cR := by positivity
      linarith)
    calc G'.oscSq f ≤ Ω * ∑ Q, formEquiv_S w R Q ^ 2 := h1
      _ ≤ Ω * (cR * (Cce * D)) := mul_le_mul_of_nonneg_left hSR' hΩ0
      _ = Ω * cR * (Cce * D) := by ring
      _ ≤ _ := h5

/-- On increasing nodes with Markov step data the action is nonnegative. -/
private theorem formEquiv_action_nonneg {l : ℕ} [NeZero l] (T : Track l) {k : ℕ}
    (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (z : ℕ → ℝ → Site l → ℝ) :
    0 ≤ T.action k z := by
  refine add_nonneg (formEquiv_energy_bounds _ (hM 0 (Nat.zero_le _)).1 _).1
    (Finset.sum_nonneg fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  exact intervalIntegral.integral_nonneg (hs j hj').le fun u _ =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM j hj'.le).1.1 a).le (sq_nonneg _)

/-- The jump map sends `0` to `0`. -/
private theorem formEquiv_jump_zero {l : ℕ} [NeZero l] (G : CellGrid l) (cm cp : Site l → ℝ) :
    G.jumpMap cm cp 0 = 0 := by
  have := formEquiv_jump_lin G cm cp 0 0 0
  simp only [zero_smul, add_zero] at this
  have h2 := formEquiv_jump_lin G cm cp 0 0 1
  simp only [one_smul, add_zero] at h2
  exact add_eq_left.1 h2.symm

/-- (6.5) = (6.17): with (6.14) at `e ≤ 1/2`, (6.1) at `η ≤ η₀` (or `η ≤ 1/4` without
returns), returns with `Λ ≤ Λ₀` and steps of length at most one, `b𝒟_{c,t} ≤ E_t ≤ B𝒟_{c,t}`
on every comparable grid at `t`;
`b, B, η₀, Λ₀` depend only on the basic data and `d₀`. -/
theorem spatial_formEquiv (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) :
    ∃ b B η₀ Λ₀ : ℝ, 0 < b ∧ 0 < B ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η →
      (η ≤ η₀ ∨ (T.ret = ∅ ∧ η ≤ 1 / 4)) → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ 1 / 2 → T.CompareHyp e k →
      ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s k)) → ∀ g : Site l → ℝ,
        b * G.form (T.pre k).c g ≤ (T.pre k).energy g ∧
          (T.pre k).energy g ≤ B * G.form (T.pre k).c g := by
  obtain ⟨CA, ηA, ΛA, hCA, hηA, hΛA, hAB⟩ :=
    spatial_actionBound κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨CP, ηP, ΛP, hCP, hηP, hΛP, hPr⟩ :=
    spatial_propagate κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨CI, hCI, hIB⟩ := formEquiv_interp_bounds κm κp mlo mhi bin Bin J0 J60 hκ hm hb
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  have hmlo := hm.1
  set W := ((2 * mhi / mlo + 8) * Real.exp (1 / 4)) ^ ⌈1 + 2 / d₀⌉₊ * Real.exp (11 / 4) with hW
  have hW0 : 0 ≤ W := by positivity
  set B := 9 / 2 * (2 * CI + 4 * W * (2 * CI + 2 * (CP ^ 2 * CI))) with hBdef
  refine ⟨1 / (2 * CA), B, min (min ηA ηP) (1 / 4), min (min ΛA ΛP) 1, by positivity,
    by positivity, lt_min (lt_min hηA hηP) (by norm_num), lt_min (lt_min hΛA hΛP) one_pos, ?_⟩
  intro l _ T m η Λ e lam k hT hk hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he1 hcmp G hG g
  have hM := hB.1
  have hmassB := hB.2.1
  obtain ⟨hm0, hℓ⟩ := formEquiv_ell T hs hB
  have hηA : η ≤ ηA ∨ (T.ret = ∅ ∧ η ≤ 1 / 4) := hη.imp (fun h => h.trans
    ((min_le_left _ _).trans (min_le_left _ _))) id
  have hηP : η ≤ ηP ∨ (T.ret = ∅ ∧ η ≤ 1 / 4) := hη.imp (fun h => h.trans
    ((min_le_left _ _).trans (min_le_right _ _))) id
  have hη4 : η ≤ 1 / 4 := by
    rcases hη with h | h
    · exact h.trans (min_le_right _ _)
    · exact h.2
  have hΛA : Λ ≤ ΛA := hΛ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΛP : Λ ≤ ΛP := hΛ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΛ1 : Λ ≤ 1 := hΛ.trans (min_le_right _ _)
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := interp_scale_unique l (ellAt m (T.s 0))
    (by linarith [hB.2.2.1]) (by linarith [(hℓ k le_rfl).1, hB.2.2.2.1])
  have hAB' := hAB l T m η Λ lam k n hT hk hs hmesh hB hη0 hηA hmd hΛ0 hΛA hR hn1 hn2
  have hend := spatial_endpoint T hT k hk hs hM he0 (by linarith) hcmp g
  set D := G.form (T.pre k).c g with hD
  have hcpos := (hM k le_rfl).2.1
  have hD0 : 0 ≤ D := formEquiv_form_nonneg G _ (fun a => (hcpos a).le) g
  set S := {A | ∃ z, T.Admissible k z ∧ T.endVal k z = g ∧ A = T.action k z} with hS
  have hF : T.freeEnergy k g = sInf S := rfl
  have hSb : BddBelow S := ⟨0, fun A ⟨z, _, _, hA⟩ => hA ▸ formEquiv_action_nonneg T hs hM z⟩
  -- the masses at the returns
  have hmassR : ∀ j ∈ T.ret, 0 < j → j < k → ∀ I, mlo ≤ (T.grid j).cellMass (T.dat j).c I ∧
      (T.grid j).cellMass (T.pre j).c I ≤ mhi := fun j hj h0 hjk I => by
    have := hmassB j hjk.le _ (hR.1 j hj h0 hjk.le).1 I
    exact ⟨this.1, this.2.2.2⟩
  constructor
  · -- the lower bound: `𝒟 ≤ C_A A(z)` for every admissible `z` ending at `g`
    have hne : S.Nonempty := by
      refine ⟨_, formEquiv_path (fun _ => 0) (formEquiv_bwd T k g) (fun _ => 0) (fun _ => 1),
        formEquiv_path_adm T k _ _ _ _ (fun j _ _ => by split_ifs <;>
          simp [formEquiv_jump_zero]) (formEquiv_bwd_jump T k g) (fun _ _ _ => rfl), ?_, rfl⟩
      change (0 : Site l → ℝ) + ((0 : ℝ) * T.s k + 1) • formEquiv_bwd T k g (k - 1) = g
      rw [formEquiv_bwd_last]; simp
    have hlow : D / CA ≤ T.freeEnergy k g := by
      rw [hF]
      refine le_csInf hne fun A ⟨z, hz, hzg, hA⟩ => ?_
      have := hAB' z hz
      rw [hzg] at this
      rw [hA, div_le_iff₀ hCA]
      linarith [this.2.2 G hG]
    have hF0 : 0 ≤ T.freeEnergy k g := (div_nonneg hD0 hCA.le).trans hlow
    have h1 := hend.1
    have h2 : T.freeEnergy k g / 2 ≤ (1 - e) * T.freeEnergy k g := by nlinarith
    have h3 : 1 / (2 * CA) * D = D / CA / 2 := by field_simp
    rw [h3]
    linarith
  · -- the upper bound: an explicit path (B3-3-64)–(B3-3-65)
    obtain ⟨f, hf1, hf2, hf3⟩ := hIB l T m k hs hB G hG g
    obtain ⟨z, hz, hzg, hzA⟩ := formEquiv_upper_path T hk hη4 hs hmesh hM hmd hm.1 hmhi.le hd₀
      hmassR hR.2.1 f g
    set X := formEquiv_fwd T f with hX
    -- the carriage of `f` stays close to `f`: (6.12) with the constant pieces
    have hXadm : T.Admissible k (formEquiv_path X (fun _ => 0) (fun _ => 0) (fun _ => 0)) :=
      formEquiv_path_adm T k X _ _ _ (formEquiv_fwd_jump T hM f)
        (fun j _ _ => by split_ifs <;> simp [formEquiv_jump_zero]) (fun _ _ _ => rfl)
    have hprop := hPr l T m η Λ lam k hT hk hs hB hη0 hηP hmd hΛ0 hΛP hR _ hXadm f 0 k hk le_rfl
    have hz0 : ∀ j u, formEquiv_path X (fun _ => 0) (fun _ => 0) (fun _ => 0) j u = X j := by
      intro j u; simp [formEquiv_path]
    have hder : ∀ j u, deriv (formEquiv_path X (fun _ => 0) (fun _ => 0) (fun _ => 0) j) u = 0 := by
      intro j u; rw [formEquiv_path_deriv]; simp
    simp only [hz0, hder] at hprop
    have hsq0 : ∀ j, (T.dat j).sqNorm 0 = 0 := fun j => by simp [SpatialData.sqNorm]
    have hX0 : X 0 = f := rfl
    simp only [hX0, sub_self, hsq0, Real.sqrt_zero, mul_zero, intervalIntegral.integral_zero,
      Finset.sum_const_zero, add_zero, zero_add] at hprop
    -- the return terms
    have hlam : ∀ j ∈ T.ret, 0 < j → j ≤ k → 0 ≤ lam j := fun j hj h0 hjk => by
      have h := (hR.1 j hj h0 hjk).2.1 ((T.grid j).cell 0)
      exact (Real.sqrt_nonneg _).trans h
    have hret : ∑ j ∈ (Finset.Ioo 0 k).filter (· ∈ T.ret),
        Real.exp (-(T.s k - T.s j) / 4) * lam j * Real.sqrt ((T.grid j).oscSq f) ≤
          Λ * Real.sqrt (CI * D) := by
      have hsub : ∑ j ∈ (Finset.Ioo 0 k).filter (· ∈ T.ret), lam j ≤ Λ := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hR.2.2
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
          exact ⟨hj.2, hj.1.1, hj.1.2.le⟩
        · intro j hj _
          simp only [Finset.mem_filter] at hj
          exact hlam j hj.1 hj.2.1 hj.2.2
      calc _ ≤ ∑ j ∈ (Finset.Ioo 0 k).filter (· ∈ T.ret), lam j * Real.sqrt (CI * D) := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
            have hl0 := hlam j hj.2 hj.1.1 hj.1.2.le
            have he : Real.exp (-(T.s k - T.s j) / 4) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have := formEquiv_s_mono T hs j k hj.1.2.le le_rfl
              linarith
            have ho : Real.sqrt ((T.grid j).oscSq f) ≤ Real.sqrt (CI * D) :=
              Real.sqrt_le_sqrt (hf3 j hj.1.2.le _ (hR.1 j hj.2 hj.1.1 hj.1.2.le).1)
            calc Real.exp (-(T.s k - T.s j) / 4) * lam j * Real.sqrt ((T.grid j).oscSq f)
                ≤ 1 * lam j * Real.sqrt (CI * D) := by
                  gcongr
              _ = _ := by ring
        _ = (∑ j ∈ (Finset.Ioo 0 k).filter (· ∈ T.ret), lam j) * Real.sqrt (CI * D) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ Λ * Real.sqrt (CI * D) :=
            mul_le_mul_of_nonneg_right hsub (Real.sqrt_nonneg _)
    have hXk : (T.pre k).sqNorm (X (k - 1) - f) ≤ CP ^ 2 * CI * D := by
      have h1 : Real.sqrt ((T.pre k).sqNorm (X (k - 1) - f)) ≤ CP * Real.sqrt (CI * D) := by
        have := hprop.trans (mul_le_mul_of_nonneg_left hret hCP.le)
        have h2 : CP * (Λ * Real.sqrt (CI * D)) ≤ CP * Real.sqrt (CI * D) := by
          have := mul_le_mul_of_nonneg_right hΛ1 (Real.sqrt_nonneg (CI * D))
          nlinarith
        linarith
      have h0 : 0 ≤ (T.pre k).sqNorm (X (k - 1) - f) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hcpos a).le (sq_nonneg _)
      have h3 := Real.sq_sqrt h0
      have h4 := Real.sq_sqrt (mul_nonneg hCI.le hD0)
      have h5 := Real.sqrt_nonneg ((T.pre k).sqNorm (X (k - 1) - f))
      nlinarith [mul_self_le_mul_self h5 h1]
    have hh : (T.pre k).sqNorm (g - X (k - 1)) ≤ 2 * (CI * D) + 2 * (CP ^ 2 * CI * D) := by
      have e : g - X (k - 1) = (g - f) + (f - X (k - 1)) := by abel
      have hadd := formEquiv_sqNorm_add (T.pre k) (fun a => (hcpos a).le) (g - f) (f - X (k - 1))
      rw [← e] at hadd
      have : (T.pre k).sqNorm (f - X (k - 1)) = (T.pre k).sqNorm (X (k - 1) - f) := by
        simp only [SpatialData.sqNorm, Pi.sub_apply]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this] at hadd
      linarith
    have hA : T.action k z ≤ 2 * (CI * D) + 4 * W * (2 * (CI * D) + 2 * (CP ^ 2 * CI * D)) := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 4 * W)
      linarith
    have hFz : T.freeEnergy k g ≤ T.action k z := by
      rw [hF]; exact csInf_le hSb ⟨z, hz, hzg, rfl⟩
    have hAz0 := formEquiv_action_nonneg T hs hM z
    have hc : (1 + e) ^ 2 / (1 - e) ≤ 9 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hc0 : 0 ≤ (1 + e) ^ 2 / (1 - e) := div_nonneg (sq_nonneg _) (by linarith)
    calc (T.pre k).energy g ≤ (1 + e) ^ 2 / (1 - e) * T.freeEnergy k g := hend.2
      _ ≤ (1 + e) ^ 2 / (1 - e) * T.action k z := mul_le_mul_of_nonneg_left hFz hc0
      _ ≤ 9 / 2 * T.action k z := mul_le_mul_of_nonneg_right hc hAz0
      _ ≤ 9 / 2 * (2 * (CI * D) + 4 * W * (2 * (CI * D) + 2 * (CP ^ 2 * CI * D))) := by linarith
      _ = B * D := by rw [hBdef]; ring

end Assembly

end Anderson2D.Spatial
