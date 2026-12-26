module

public import AndersonEdge.Form.Fields
public import AndersonEdge.Form.Sobolev

/-!
# Low frequencies on two grids

The cutoff `P_m`, low tests given by their Fourier coefficients, the convolution over the discarded
pairs and the Wick pairing for two multipliers, §8.4 [ss:proxy:4].
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-- The integer frequency `k` on the grid of side `N`. -/
def lowSite (N : ℕ) (k : ℤ × ℤ) : Site N := ((k.1 : ZMod N), (k.2 : ZMod N))

/-- The integer frequencies with `|k|_∞ ≤ m`. -/
def lowBox (m : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

/-- `m = ⌊n^{1/16}⌋`, §8.4 [ss:proxy:4]. -/
def meshCut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊

/-- The low test with Fourier coefficients `b` on the grid of side `N`, before
(8.9) [disp:proxy:9]. The same `b` gives the test on the other mesh. -/
def lowTest (N : ℕ) [NeZero N] (m : ℕ) (b : ℤ × ℤ → ℂ) (x : Site N) : ℂ :=
  ∑ k ∈ lowBox m, b k * phase N (lowSite N k) x

/-- The `H¹` norm of a low test, the same number for all meshes. -/
def lowNorm (m : ℕ) (b : ℤ × ℤ → ℂ) : ℝ :=
  Real.sqrt (∑ k ∈ lowBox m, (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * ‖b k‖ ^ 2)

/-- The sharp cutoff `P_m` to `|k|_∞ ≤ m`, §8.4 [ss:proxy:4]. -/
def lowPass {N : ℕ} [NeZero N] (m : ℕ) (f : Site N → ℂ) (x : Site N) : ℂ :=
  ∑ k with lattice_shell k ≤ m, gridHat f k * phase N k x

/-! ### Characters and Fourier coefficients -/

/-- The characters of the grid have modulus one, §3.1 [ext:2.1]. -/
private lemma folding_norm_phase {N : ℕ} [NeZero N] (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- Reflecting the site conjugates a character, §3.1 [ext:2.1]. -/
private lemma folding_phase_neg_site {N : ℕ} [NeZero N] (k x : Site N) :
    phase N k (-x) = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]

/-- Reflecting the frequency conjugates a character, §3.1 [ext:2.1]. -/
private lemma folding_phase_neg_freq {N : ℕ} [NeZero N] (k x : Site N) :
    phase N (-k) x = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul, AddChar.map_neg_eq_conj]

/-- A character is multiplicative in the frequency, §3.1 [ext:2.1]. -/
private lemma folding_phase_add_freq {N : ℕ} [NeZero N] (k l x : Site N) :
    phase N (k + l) x = phase N k x * phase N l x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- Orthogonality of the characters in the site, §3.1 [ext:2.1]. -/
private lemma folding_orth {N : ℕ} [NeZero N] (κ κ' : Site N) :
    ∑ x, star (phase N κ x) * phase N κ' x = if κ' = κ then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ x, star (phase N κ x) * phase N κ' x = phase N (κ' - κ) x := by
    intro x
    rw [sub_eq_add_neg, folding_phase_add_freq, folding_phase_neg_freq, starRingEnd_apply,
      mul_comm]
  rw [Finset.sum_congr rfl fun x _ => h x, phase_sum]
  simp only [sub_eq_zero]

/-- The Fourier coefficient of a finite sum of characters, §3.1 [ext:2.1]. -/
private lemma folding_hat_sum {N : ℕ} [NeZero N] {ι : Type*} (S : Finset ι) (e : ι → Site N)
    (c : ι → ℂ) (κ : Site N) :
    gridHat (fun x => ∑ i ∈ S, c i * phase N (e i) x) κ =
      ∑ i ∈ S, if e i = κ then c i else 0 := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp only [gridHat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x, ((N : ℂ) ^ 2)⁻¹ * (star (phase N κ x) * (c i * phase N (e i) x)) =
      ((N : ℂ) ^ 2)⁻¹ * c i * (star (phase N κ x) * phase N (e i) x) := fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, folding_orth]
  split_ifs
  · rw [mul_right_comm, inv_mul_cancel₀ hN, one_mul]
  · rw [mul_zero]

/-- The Fourier coefficient of a difference, §3.1 [ext:2.1]. -/
private lemma folding_hat_sub {N : ℕ} [NeZero N] (f g : Site N → ℂ) (κ : Site N) :
    gridHat (fun x => f x - g x) κ = gridHat f κ - gridHat g κ := by
  simp only [gridHat, mul_sub, Finset.sum_sub_distrib]

/-- Parseval for the characters, in the normalization of the noise `ξ = N V`, §3.1 [ext:2.1]. -/
private lemma folding_parseval {N : ℕ} [NeZero N] (g : Site N → ℂ) :
    ∑ y : Site N, ‖(N : ℂ)⁻¹ * ∑ q, g q * phase N q (-y)‖ ^ 2 = ∑ q, ‖g q‖ ^ 2 := by
  have h := gridHat_parseval (fun x => ∑ q, g q * phase N q x)
  have hg : ∀ κ, gridHat (fun x => ∑ q, g q * phase N q x) κ = g κ := fun κ => by
    rw [folding_hat_sum Finset.univ (fun q => q) g κ, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ κ)]
  simp only [hg, gridMass] at h
  rw [h, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun y => ?_
  rw [Equiv.neg_apply, norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]

/-! ### Frequencies and shells -/

/-- The squared length of a frequency is nonnegative, §3.1 [ext:2.1]. -/
private lemma folding_freqSq_nonneg {N : ℕ} (k : Site N) : 0 ≤ freqSq k := by
  unfold freqSq; positivity

/-- On the shell `a` one has `a² ≤ |k|² ≤ 2a²`, §3.1 [ext:2.1]. -/
private lemma folding_freqSq_bounds {N : ℕ} (k : Site N) :
    (lattice_shell k : ℝ) ^ 2 ≤ freqSq k ∧ freqSq k ≤ 2 * (lattice_shell k : ℝ) ^ 2 := by
  have h : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 := h k.1.valMinAbs
  have h2 := h k.2.valMinAbs
  unfold freqSq lattice_shell
  rw [← h1, ← h2, Nat.cast_max]
  rcases le_total (k.1.valMinAbs.natAbs : ℝ) (k.2.valMinAbs.natAbs : ℝ) with h | h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (k.1.valMinAbs.natAbs : ℝ)]
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (k.2.valMinAbs.natAbs : ℝ)]

/-- Membership in the box of low frequencies, §8.4 [ss:proxy:4]. -/
private lemma folding_mem_box {m : ℕ} {k : ℤ × ℤ} :
    k ∈ lowBox m ↔ (-(m : ℤ) ≤ k.1 ∧ k.1 ≤ m) ∧ -(m : ℤ) ≤ k.2 ∧ k.2 ≤ m := by
  simp only [lowBox, Finset.mem_product, Finset.mem_Icc]

/-- With `2m < N` the low integer frequencies are their own least representatives,
§8.4 [ss:proxy:4]. -/
private lemma folding_lowSite_val {N m : ℕ} [NeZero N] (hm : 2 * m < N) {k : ℤ × ℤ}
    (hk : k ∈ lowBox m) :
    (lowSite N k).1.valMinAbs = k.1 ∧ (lowSite N k).2.valMinAbs = k.2 := by
  have h : ∀ z : ℤ, -(m : ℤ) ≤ z → z ≤ m → (z : ZMod N).valMinAbs = z := by
    intro z h1 h2
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by omega, by omega⟩
  rw [folding_mem_box] at hk
  exact ⟨h _ hk.1.1 hk.1.2, h _ hk.2.1 hk.2.2⟩

/-- The box of low frequencies is a set of distinct frequencies of the grid, §8.4 [ss:proxy:4]. -/
private lemma folding_lowSite_injOn {N m : ℕ} [NeZero N] (hm : 2 * m < N) :
    Set.InjOn (lowSite N) (lowBox m) := by
  intro k hk l hl h
  have h1 := folding_lowSite_val hm hk
  have h2 := folding_lowSite_val hm hl
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

/-- The low frequencies of the grid lie in the square of side `m`, §8.4 [ss:proxy:4]. -/
private lemma folding_shell_lowSite {N m : ℕ} [NeZero N] (hm : 2 * m < N) {k : ℤ × ℤ}
    (hk : k ∈ lowBox m) : lattice_shell (lowSite N k) ≤ m := by
  have h := folding_lowSite_val hm hk
  rw [folding_mem_box] at hk
  unfold lattice_shell
  rw [h.1, h.2]
  omega

/-- The frequencies of the grid with `|k|_∞ ≤ m` are the images of the box, §8.4 [ss:proxy:4]. -/
private lemma folding_filter_eq {N m : ℕ} [NeZero N] (hm : 2 * m < N) :
    (Finset.univ.filter fun k : Site N => lattice_shell k ≤ m) = (lowBox m).image (lowSite N) := by
  ext κ
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, h⟩
    unfold lattice_shell at h
    refine ⟨(κ.1.valMinAbs, κ.2.valMinAbs), ?_, ?_⟩
    · rw [folding_mem_box]
      omega
    · exact Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Finset.mem_univ _, folding_shell_lowSite hm hk⟩

/-! ### Low tests and the cutoff -/

/-- The cutoff `m` for `n ≥ 5`: the box of low frequencies is embedded in both grids. -/
theorem meshCut_spec {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ meshCut n ∧ 2 * meshCut n < n ∧ meshCut n ^ 16 ≤ n ∧ n < (meshCut n + 1) ^ 16 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 1 ≤ meshCut n :=
    (Nat.one_le_floor_iff _).mpr
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hroot : ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 16 = n := by
    rw [← Real.rpow_mul_natCast h0]
    norm_num
  have hlow : meshCut n ^ 16 ≤ n := by
    have h : (meshCut n : ℝ) ^ 16 ≤ n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg h0 _)) 16).trans_eq
        hroot
    exact_mod_cast h
  have hup : n < (meshCut n + 1) ^ 16 := by
    have h : (n : ℝ) < ((meshCut n : ℝ) + 1) ^ 16 :=
      hroot.symm.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.rpow_nonneg h0 _)
        (by norm_num))
    exact_mod_cast h
  refine ⟨h1, ?_, hlow, hup⟩
  rcases h1.eq_or_lt with h | h
  · omega
  · have h15 : 2 ^ 15 ≤ meshCut n ^ 15 := Nat.pow_le_pow_left h 15
    have h16 : 2 ^ 15 * meshCut n ≤ meshCut n ^ 16 := by
      rw [pow_succ (meshCut n) 15]
      exact Nat.mul_le_mul_right _ h15
    omega

/-- The Fourier coefficients and the `H¹` norm of a low test on a grid with `2m < N`. -/
theorem lowTest_spec {N m : ℕ} [NeZero N] (hm : 2 * m < N) (b : ℤ × ℤ → ℂ) :
    (∀ k ∈ lowBox m, gridHat (lowTest N m b) (lowSite N k) = b k) ∧
      (∀ k : Site N, m < lattice_shell k → gridHat (lowTest N m b) k = 0) ∧
      sobSq 1 (lowTest N m b) = lowNorm m b ^ 2 := by
  have hhat : ∀ κ : Site N, gridHat (lowTest N m b) κ =
      ∑ k ∈ lowBox m, if lowSite N k = κ then b k else 0 := fun κ =>
    folding_hat_sum (lowBox m) (lowSite N) b κ
  have h1 : ∀ k ∈ lowBox m, gridHat (lowTest N m b) (lowSite N k) = b k := by
    intro k hk
    rw [hhat, Finset.sum_eq_single_of_mem k hk, ite_eq_left rfl]
    intro l hl hlk
    exact ite_eq_right fun h => hlk (folding_lowSite_injOn hm hl hk h)
  refine ⟨h1, fun κ hκ => ?_, ?_⟩
  · rw [hhat]
    refine Finset.sum_eq_zero fun k hk => ite_eq_right fun h => ?_
    have := folding_shell_lowSite hm hk
    rw [h] at this
    omega
  · have hsupp : ∀ κ ∈ Finset.univ, κ ∉ (lowBox m).image (lowSite N) →
        (1 + freqSq κ) ^ (1 : ℝ) * ‖gridHat (lowTest N m b) κ‖ ^ 2 = 0 := by
      intro κ _ hκ
      have h0 : gridHat (lowTest N m b) κ = 0 := by
        rw [hhat]
        exact Finset.sum_eq_zero fun k hk =>
          ite_eq_right fun h => hκ (Finset.mem_image.mpr ⟨k, hk, h⟩)
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [sobSq, ← Finset.sum_subset (Finset.subset_univ _) hsupp,
      Finset.sum_image (folding_lowSite_injOn hm), lowNorm,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => by positivity)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := folding_lowSite_val hm hk
    rw [h1 k hk, Real.rpow_one, freqSq, h.1, h.2]

/-- The low part of a function is the low test with its Fourier coefficients. -/
theorem lowPass_eq_lowTest {N m : ℕ} [NeZero N] (hm : 2 * m < N) (f : Site N → ℂ) :
    lowPass m f = lowTest N m fun k => gridHat f (lowSite N k) := by
  funext x
  rw [lowPass, lowTest, folding_filter_eq hm, Finset.sum_image (folding_lowSite_injOn hm)]

/-- The cutoff in Sobolev norms, used in the last line of (8.8) [disp:proxy:8] and in
(8.13) [disp:proxy:13]. -/
theorem sobSq_lowPass {N m : ℕ} [NeZero N] (hm : 1 ≤ m) (f : Site N → ℂ) :
    (∀ α : ℝ, sobSq α (lowPass m f) ≤ sobSq α f) ∧
      (∀ θ : ℝ, 0 ≤ θ → gridMass (lowPass m f) ≤ (3 * (m : ℝ) ^ 2) ^ θ * sobSq (-θ) f) ∧
      ∀ α β : ℝ, α ≤ β →
        sobSq α (fun x => f x - lowPass m f x) ≤ (m : ℝ) ^ (-(2 * (β - α))) * sobSq β f := by
  have hhat : ∀ κ : Site N, gridHat (lowPass m f) κ =
      if lattice_shell κ ≤ m then gridHat f κ else 0 := by
    intro κ
    refine (folding_hat_sum (Finset.univ.filter fun k : Site N => lattice_shell k ≤ m)
      (fun k => k) (gridHat f) κ).trans ?_
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun α => ?_, fun θ hθ => ?_, fun α β hαβ => ?_⟩
  · refine Finset.sum_le_sum fun κ _ => ?_
    have h0 := folding_freqSq_nonneg κ
    rw [hhat]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  · rw [← gridHat_parseval, sobSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun κ _ => ?_
    have h0 := folding_freqSq_nonneg κ
    rw [hhat]
    split_ifs with h
    · rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      have hf : 1 + freqSq κ ≤ 3 * (m : ℝ) ^ 2 := by
        have h1 := (folding_freqSq_bounds κ).2
        have h2 : (lattice_shell κ : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2
        have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
        linarith
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) hf hθ
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  · rw [sobSq, sobSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun κ _ => ?_
    have h0 := folding_freqSq_nonneg κ
    have e : gridHat (fun x => f x - lowPass m f x) κ =
        if lattice_shell κ ≤ m then 0 else gridHat f κ := by
      rw [folding_hat_sub, hhat]
      split_ifs <;> simp
    rw [e]
    split_ifs with h
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hf : (m : ℝ) ^ 2 ≤ 1 + freqSq κ := by
        have h1 := (folding_freqSq_bounds κ).1
        have h2 : (m : ℝ) ^ 2 ≤ (lattice_shell κ : ℝ) ^ 2 :=
          pow_le_pow_left₀ hm0.le (by exact_mod_cast (not_le.mp h).le) 2
        linarith
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e1 : (m : ℝ) ^ (-(2 * (β - α))) = ((m : ℝ) ^ 2) ^ (α - β) := by
        rw [← Real.rpow_natCast_mul hm0.le]
        congr 1
        push_cast
        ring
      have e2 : (1 + freqSq κ) ^ α = (1 + freqSq κ) ^ (α - β) * (1 + freqSq κ) ^ β := by
        rw [← Real.rpow_add (by positivity), sub_add_cancel]
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hf (by linarith))
        (Real.rpow_nonneg (by positivity) _)

/-- `‖v‖₄ ≤ C ‖v‖_{H^{3/4}}`, after (8.10) [disp:proxy:10]. -/
theorem gridFour_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (v : Site N → ℂ),
    ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖v x‖ ^ 4 ≤ C * sobSq (3 / 4) v ^ 2 := by
  obtain ⟨C, hC, h⟩ := sobSq_mul_le
  refine ⟨C, hC, fun N _ v => ?_⟩
  have h1 : holderNorm (3 / 4) (fun _ : Site N => (1 : ℂ)) = 1 := by
    simp [holderNorm, holderSemi]
  have h2 := h N (fun _ => 1) v v
  rw [h1, one_pow, mul_one] at h2
  simp only [one_mul] at h2
  rw [sq (sobSq (3 / 4) v), ← mul_assoc]
  refine le_trans ?_ h2
  have h3 : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖v x‖ ^ 4 = gridMass fun x => star (v x) * v x := by
    unfold gridMass
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star, ← sq, ← pow_mul]
  rw [h3, ← gridHat_parseval]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 := folding_freqSq_nonneg k
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (by linarith) (by norm_num))

/-! ### The discarded pairs -/

/-- The triangle inequality for the shell index, including sums wrapped through the edge of the
frequency square, §8.4 [ss:proxy:4]. -/
private lemma folding_shell_add_le {N : ℕ} (a b : Site N) :
    lattice_shell (a + b) ≤ lattice_shell a + lattice_shell b := by
  have h : ∀ u v : ZMod N, (u + v).valMinAbs.natAbs ≤ u.valMinAbs.natAbs + v.valMinAbs.natAbs :=
    fun u v => (ZMod.natAbs_valMinAbs_add_le u v).trans (Int.natAbs_add_le _ _)
  have h1 := h a.1 b.1
  have h2 := h a.2 b.2
  unfold lattice_shell
  rw [Prod.fst_add, Prod.snd_add]
  omega

/-- The shell index is even, §3.1 [ext:2.1]. -/
private lemma folding_shell_neg {N : ℕ} (a : Site N) : lattice_shell (-a) = lattice_shell a := by
  simp only [lattice_shell, Prod.fst_neg, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg]

/-- The shell `a ≥ 1` has at most `8a` frequencies, §3.1 [ext:2.1]. -/
private lemma folding_shell_card {N : ℕ} [NeZero N] {a : ℕ} (ha : 1 ≤ a) :
    (Finset.univ.filter fun k : Site N => lattice_shell k = a).card ≤ 8 * a := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have hcard : ∀ m : ℕ, (lowBox m).card = (2 * m + 1) * (2 * m + 1) := by
    intro m
    have h : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    rw [lowBox, Finset.card_product, h]
  have hsub : lowBox i ⊆ lowBox (i + 1) := by
    intro k hk
    rw [folding_mem_box] at hk ⊢
    omega
  have hmaps : ∀ k ∈ Finset.univ.filter fun k : Site N => lattice_shell k = i + 1,
      (k.1.valMinAbs, k.2.valMinAbs) ∈ lowBox (i + 1) \ lowBox i := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    unfold lattice_shell at h
    rw [Finset.mem_sdiff, folding_mem_box, folding_mem_box]
    omega
  have hinj : Function.Injective fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs) := by
    intro x y h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  refine (Finset.card_le_card_of_injOn _ hmaps hinj.injOn).trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset hsub, hcard, hcard]
  refine Nat.sub_eq_of_eq_add ?_
  ring

/-- The inverse cube is at most a difference of inverse squares, used for the shell sum of
§8.4 [ss:proxy:4]. -/
private lemma folding_cube_le {a : ℝ} (ha : 1 ≤ a) :
    1 / a ^ 3 ≤ 1 / 2 * (1 / (a - 1 / 2) ^ 2 - 1 / (a + 1 / 2) ^ 2) := by
  have h1 : a - 1 / 2 ≠ 0 := by
    intro h
    linarith
  have h2 : a + 1 / 2 ≠ 0 := by
    intro h
    linarith
  have h3 : 0 < a ^ 2 - 1 / 4 := by nlinarith
  have e : 1 / 2 * (1 / (a - 1 / 2) ^ 2 - 1 / (a + 1 / 2) ^ 2) = a / (a ^ 2 - 1 / 4) ^ 2 := by
    have e1 : a ^ 2 - 1 / 4 = (a - 1 / 2) * (a + 1 / 2) := by ring
    rw [e1, div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), mul_pow]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (pow_pos h3 2), one_mul]
  have h4 : (a ^ 2 - 1 / 4) ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ h3.le (by linarith) 2
  exact h4.trans_eq (by ring)

/-- The tail of the sum of inverse cubes, used for the shell sum of §8.4 [ss:proxy:4]. -/
private lemma folding_cube_sum (M L : ℕ) :
    ∑ a ∈ Finset.Ioc M L, 1 / (a : ℝ) ^ 3 ≤ 1 / 2 * (1 / ((M : ℝ) + 1 / 2) ^ 2) := by
  rcases le_total M L with h | h
  swap
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
    positivity
  have key : ∑ a ∈ Finset.Ioc M L, 1 / (a : ℝ) ^ 3 ≤
      1 / 2 * (1 / ((M : ℝ) + 1 / 2) ^ 2 - 1 / ((L : ℝ) + 1 / 2) ^ 2) := by
    induction L, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn]
      have h1 := folding_cube_le (a := ((n + 1 : ℕ) : ℝ))
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      have e : ((n + 1 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 := by
        push_cast
        ring
      rw [e] at h1
      linarith
  have : 0 ≤ 1 / ((L : ℝ) + 1 / 2) ^ 2 := by positivity
  linarith

/-- The pairs with a frequency beyond `j` in the convolution of (8.7) [disp:proxy:7], for an output
frequency at most `j / 2`; sums wrapped through the edge of the frequency square are included. -/
theorem latticeConv_tail : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (j : ℕ) (k : Site N), 1 ≤ j →
    2 * lattice_shell k ≤ j →
      ∑ q : Site N with j < max (lattice_shell q) (lattice_shell (k - q)),
        1 / ((1 + freqSq q) * (1 + freqSq (k - q))) ≤ C / (j : ℝ) ^ 2 := by
  refine ⟨192, by norm_num, fun N _ j k hj hk => ?_⟩
  have key : ∀ q : Site N, j < max (lattice_shell q) (lattice_shell (k - q)) →
      j / 2 < lattice_shell q ∧
        1 / ((1 + freqSq q) * (1 + freqSq (k - q))) ≤ 4 / (lattice_shell q : ℝ) ^ 4 := by
    intro q hq
    have h1 : lattice_shell q ≤ lattice_shell k + lattice_shell (k - q) := by
      have h := folding_shell_add_le k (-(k - q))
      rw [folding_shell_neg] at h
      have e : k + -(k - q) = q := by abel
      rwa [e] at h
    have h2 : lattice_shell (k - q) ≤ lattice_shell k + lattice_shell q := by
      have h := folding_shell_add_le k (-q)
      rwa [folding_shell_neg, ← sub_eq_add_neg] at h
    have h3 : j / 2 < lattice_shell q ∧ lattice_shell q ≤ 2 * lattice_shell (k - q) := by
      rcases lt_max_iff.mp hq with h | h <;> omega
    refine ⟨h3.1, ?_⟩
    have ha : (0 : ℝ) < lattice_shell q := by exact_mod_cast (Nat.zero_le _).trans_lt h3.1
    have h4 : (lattice_shell q : ℝ) ^ 2 ≤ 1 + freqSq q := by
      linarith [(folding_freqSq_bounds q).1]
    have h5 : ((lattice_shell q : ℝ) / 2) ^ 2 ≤ 1 + freqSq (k - q) := by
      have h6 : (lattice_shell q : ℝ) ≤ 2 * (lattice_shell (k - q) : ℝ) := by exact_mod_cast h3.2
      have h7 : ((lattice_shell q : ℝ) / 2) ^ 2 ≤ (lattice_shell (k - q) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith [(folding_freqSq_bounds (k - q)).1]
    have h8 := mul_le_mul h4 h5 (sq_nonneg _) (by linarith [folding_freqSq_nonneg q])
    have e : (4 : ℝ) / (lattice_shell q : ℝ) ^ 4 =
        1 / ((lattice_shell q : ℝ) ^ 2 * ((lattice_shell q : ℝ) / 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) h8
  set S := Finset.univ.filter fun q : Site N => j / 2 < lattice_shell q with hS
  have hmaps : ∀ q ∈ S, lattice_shell q ∈ Finset.Ioc (j / 2) N := by
    intro q hq
    refine Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hq).2, ?_⟩
    have h1 := ZMod.natAbs_valMinAbs_le q.1
    have h2 := ZMod.natAbs_valMinAbs_le q.2
    unfold lattice_shell
    omega
  have hfib : ∀ a ∈ Finset.Ioc (j / 2) N,
      ∑ q ∈ S with lattice_shell q = a, 4 / (lattice_shell q : ℝ) ^ 4 ≤
        32 * (1 / (a : ℝ) ^ 3) := by
    intro a ha
    have ha1 : 1 ≤ a := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp ha).1
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hcard : (S.filter fun q => lattice_shell q = a).card ≤ 8 * a := by
      refine le_trans (Finset.card_le_card fun q hq => ?_) (folding_shell_card (N := N) ha1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    have hconst : ∑ q ∈ S with lattice_shell q = a, 4 / (lattice_shell q : ℝ) ^ 4 =
        ((S.filter fun q => lattice_shell q = a).card : ℝ) * (4 / (a : ℝ) ^ 4) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    have hcast : ((S.filter fun q => lattice_shell q = a).card : ℝ) ≤ 8 * a := by
      exact_mod_cast hcard
    rw [hconst]
    refine (mul_le_mul_of_nonneg_right hcast (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hM : (j : ℝ) / 2 ≤ ((j / 2 : ℕ) : ℝ) + 1 / 2 := by
    have h : j ≤ 2 * (j / 2) + 1 := by omega
    have h' : (j : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith
  calc ∑ q : Site N with j < max (lattice_shell q) (lattice_shell (k - q)),
          1 / ((1 + freqSq q) * (1 + freqSq (k - q)))
      ≤ ∑ q : Site N with j < max (lattice_shell q) (lattice_shell (k - q)),
          4 / (lattice_shell q : ℝ) ^ 4 :=
        Finset.sum_le_sum fun q hq => (key q (Finset.mem_filter.mp hq).2).2
    _ ≤ ∑ q ∈ S, 4 / (lattice_shell q : ℝ) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (key q (Finset.mem_filter.mp hq).2).1⟩)
          (fun _ _ _ => by positivity)
    _ = ∑ a ∈ Finset.Ioc (j / 2) N,
          ∑ q ∈ S with lattice_shell q = a, 4 / (lattice_shell q : ℝ) ^ 4 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ a ∈ Finset.Ioc (j / 2) N, 32 * (1 / (a : ℝ) ^ 3) := Finset.sum_le_sum hfib
    _ ≤ 32 * (1 / 2 * (1 / (((j / 2 : ℕ) : ℝ) + 1 / 2) ^ 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (folding_cube_sum _ _) (by norm_num)
    _ ≤ 32 * (1 / 2 * (1 / ((j : ℝ) / 2) ^ 2)) := by
        gcongr
    _ ≤ 192 / (j : ℝ) ^ 2 := by
        have e : (32 : ℝ) * (1 / 2 * (1 / ((j : ℝ) / 2) ^ 2)) = 64 / (j : ℝ) ^ 2 := by
          field_simp
          ring
        rw [e]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-! ### Wick pairing for two multipliers -/

/-- The field with multiplier `a` is a linear form in the noise with real coefficients, whose
Fourier multiplier is the Hermitian part of `a`, proof of Lemma 11 [gauge:fields]. -/
private lemma folding_repr {N : ℕ} [NeZero N] (a : Site N → ℂ) :
    ∃ c : Site N → Site N → ℝ, (∀ V x, gridMult a V x = ∑ y, c x y * V y) ∧
      ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ *
        ∑ q, (a q + (starRingEnd ℂ) (a (-q))) / 2 * phase N q x * phase N q (-y) := by
  set w : Site N → Site N → ℂ := fun x y =>
    (N : ℂ)⁻¹ * ∑ q, a q * phase N q x * phase N q (-y) with hw
  refine ⟨fun x y => (w x y).re, fun V x => ?_, fun x y => ?_⟩
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
        ∑ y, w x y * (V y : ℂ) := by
      have h1 : ∀ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
          ∑ y, (N : ℂ)⁻¹ * (a k * phase N k x * phase N k (-y)) * (V y : ℂ) := by
        intro k
        simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← starRingEnd_apply, ← folding_phase_neg_site]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
      simp only [hw, Finset.mul_sum, Finset.sum_mul]
    rw [gridMult, h, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]
  · have hc : (starRingEnd ℂ) (w x y) =
        (N : ℂ)⁻¹ * ∑ q, (starRingEnd ℂ) (a (-q)) * phase N q x * phase N q (-y) := by
      simp only [hw, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
      simp only [Equiv.neg_apply, neg_neg, folding_phase_neg_freq]
    rw [Complex.re_eq_add_conj, hc]
    simp only [hw]
    rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

/-- A linear form in the noise is square integrable, proof of Lemma 11 [gauge:fields]. -/
private lemma folding_linear_memLp {N : ℕ} [NeZero N] (d : Site N → ℝ) :
    MemLp (fun V => ∑ y, d y * V y) 2 (noiseLaw N) := by
  refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (d y)
  exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)

/-- The second moment of a linear form in the noise, (3.4) [gauge:counter]. -/
private lemma folding_linear_sq {N : ℕ} [NeZero N] (d : Site N → ℝ) :
    ∫ V, (∑ y, d y * V y) ^ 2 ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hX : ∀ y : Site N, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂noiseLaw N = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
        (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
          aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
      rw [integral_const_mul, h0, mul_zero]
    · intro y _
      refine Integrable.const_mul ?_ (d y)
      exact ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
        ).integrable one_le_two
  rw [← ProbabilityTheory.variance_of_integral_eq_zero
    (folding_linear_memLp d).aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- The covariance of two linear forms in the noise, the Wick pairing of (8.7) [disp:proxy:7]. -/
private lemma folding_linear_cov {N : ℕ} [NeZero N] (c d : Site N → ℝ) :
    ∫ V, (∑ y, c y * V y) * (∑ y, d y * V y) ∂noiseLaw N = ∑ y, c y * d y := by
  have h : ∀ V : Site N → ℝ, (∑ y, c y * V y) * (∑ y, d y * V y) =
      1 / 4 * ((∑ y, (c y + d y) * V y) ^ 2 - (∑ y, (c y - d y) * V y) ^ 2) := by
    intro V
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  simp only [h]
  rw [integral_const_mul, integral_sub, folding_linear_sq, folding_linear_sq,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun y _ => by ring
  · exact (folding_linear_memLp _).integrable_sq
  · exact (folding_linear_memLp _).integrable_sq

/-- The centred product of two linear forms is a centred quadratic Gaussian polynomial,
(8.7) [disp:proxy:7]. -/
private lemma folding_prod_sub {N : ℕ} [NeZero N] (c d V : Site N → ℝ) :
    (∑ y, c y * V y) * (∑ y, d y * V y) - ∑ y, c y * d y =
      ∑ y, ∑ y', c y * d y' * (V y * V y' - if y = y' then 1 else 0) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  · simp

/-- The Fourier coefficient of a quadratic polynomial family with two coefficient families,
(8.7) [disp:proxy:7]. -/
private lemma folding_hat_quad {N : ℕ} [NeZero N] (c d : Site N → Site N → ℝ)
    (Δ : Site N → Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((∑ y, ∑ y', c x y * d x y' * Δ y y' : ℝ) : ℂ)) k =
      ∑ y, ∑ y', gridHat (fun x => (c x y : ℂ) * d x y') k * (Δ y y' : ℂ) := by
  simp only [gridHat, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => by ring

/-- The coefficient matrix of a Fourier coefficient of the product, as a convolution of the two
multipliers, (8.7) [disp:proxy:7]. -/
private lemma folding_kernel {N : ℕ} [NeZero N] (β γ : Site N → ℂ) (c d : Site N → Site N → ℝ)
    (hc : ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, β q * phase N q x * phase N q (-y))
    (hd : ∀ x y, (d x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, γ q * phase N q x * phase N q (-y))
    (k y y' : Site N) :
    gridHat (fun x => (c x y : ℂ) * d x y') k =
      (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ *
        ∑ q, (β q * γ (k - q) * phase N (k - q) (-y')) * phase N q (-y)) := by
  have h : (fun x => (c x y : ℂ) * d x y') = fun x => ∑ z : Site N × Site N,
      ((N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
        (β z.1 * phase N z.1 (-y) * (γ z.2 * phase N z.2 (-y')))) * phase N (z.1 + z.2) x := by
    funext x
    rw [hc, hd, mul_mul_mul_comm, Finset.sum_mul_sum,
      Fintype.sum_prod_type (α₁ := Site N) (α₂ := Site N), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [folding_phase_add_freq]
    ring
  rw [h, folding_hat_sum, Fintype.sum_prod_type (α₁ := Site N) (α₂ := Site N), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ q' : Site N, q + q' = k ↔ q' = k - q := fun q' => by rw [eq_sub_iff_add_eq']
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The square sum of the coefficient matrix, one of the two pairings of (8.7) [disp:proxy:7]. -/
private lemma folding_kernel_sq {N : ℕ} [NeZero N] (β γ : Site N → ℂ) (k : Site N)
    (K : Site N → Site N → ℂ)
    (hK : ∀ y y', K y y' = (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ *
      ∑ q, (β q * γ (k - q) * phase N (k - q) (-y')) * phase N q (-y))) :
    ∑ y, ∑ y', ‖K y y'‖ ^ 2 = ∑ q, ‖β q‖ ^ 2 * ‖γ (k - q)‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : ∀ y', ∑ y, ‖K y y'‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ q, ‖β q‖ ^ 2 * ‖γ (k - q)‖ ^ 2 := by
    intro y'
    have h2 : ∀ y, ‖K y y'‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ *
        ‖(N : ℂ)⁻¹ * ∑ q, (β q * γ (k - q) * phase N (k - q) (-y')) * phase N q (-y)‖ ^ 2 := by
      intro y
      rw [hK, norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
    rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.mul_sum, folding_parseval]
    simp only [norm_mul, folding_norm_phase, mul_one, mul_pow]
  have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y' _ => h1 y', Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel_left₀ (pow_ne_zero 2 hN)]

/-- Moments of a complex quadratic Gaussian polynomial, by its real and imaginary parts, proof of
Lemma 11 [gauge:fields]. -/
private lemma folding_chaos_le {N : ℕ} [NeZero N] (M : Site N → Site N → ℂ)
    (hsym : ∀ y y', M y y' = M y' y) {p : ℝ} (hp : 1 ≤ p) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∑ y, ∑ y', ‖M y y'‖ ^ 2 ≤ B ^ 2) :
    eLpNorm (fun V => ∑ y, ∑ y', M y y' *
        ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ)) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (20 * p * B) := by
  set A1 : Matrix (Site N) (Site N) ℝ := Matrix.of fun y y' => (M y y').re with hA1
  set A2 : Matrix (Site N) (Site N) ℝ := Matrix.of fun y y' => (M y y').im with hA2
  have hs1 : A1.IsSymm := Matrix.IsSymm.ext fun i j => by simp [hA1, hsym i j]
  have hs2 : A2.IsSymm := Matrix.IsSymm.ext fun i j => by simp [hA2, hsym i j]
  have hHS : ∀ A : Matrix (Site N) (Site N) ℝ, (∀ i j, |A i j| ≤ ‖M i j‖) → matrixHS A ≤ B := by
    intro A hA
    refine (Real.sqrt_le_left hB).mpr (le_trans ?_ hM)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
  have h1 : matrixHS A1 ≤ B := hHS A1 fun i j => Complex.abs_re_le_norm _
  have h2 : matrixHS A2 ≤ B := hHS A2 fun i j => Complex.abs_im_le_norm _
  have hm : ∀ A : Matrix (Site N) (Site N) ℝ,
      Measurable fun V : Site N → ℝ => (gaussChaos A V : ℂ) := by
    intro A
    unfold gaussChaos
    fun_prop
  have hb : ∀ A : Matrix (Site N) (Site N) ℝ, A.IsSymm → matrixHS A ≤ B →
      eLpNorm (fun V => (gaussChaos A V : ℂ)) (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (10 * p * B) := by
    intro A hA hAB
    have hr : Measurable (gaussChaos A) := by
      unfold gaussChaos
      fun_prop
    rw [eLpNorm_congr_norm_ae (g := gaussChaos A) (hm A).aestronglyMeasurable
      hr.aestronglyMeasurable (Filter.Eventually.of_forall fun V => Complex.norm_real _)]
    exact (gaussChaos_eLpNorm_le hA hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hAB (by linarith)))
  have e : (fun V => ∑ y, ∑ y', M y y' *
      ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ)) =
      (fun V => (gaussChaos A1 V : ℂ)) + Complex.I • fun V => (gaussChaos A2 V : ℂ) := by
    funext V
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussChaos, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (M i j)]
    simp only [hA1, hA2, Matrix.of_apply]
    ring
  rw [e]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  refine (add_le_add (hb A1 hs1 h1) (hb A2 hs2 h2)).trans (le_of_eq ?_)
  have h0 : 0 ≤ 10 * p * B := mul_nonneg (by linarith) hB
  rw [← ENNReal.ofReal_add h0 h0]
  congr 1
  ring

/-- Wick pairing for the product of two linear fields, as in (8.7) [disp:proxy:7]: the Fourier
coefficient at `k` is bounded by the convolution of the squares of even majorants. Majorants that
vanish on low frequencies give the restricted sums. -/
theorem gridMult_mul_hat_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a b : Site N → ℂ)
    (M M' : Site N → ℝ), (∀ k, ‖a k‖ ≤ M k) → (∀ k, ‖b k‖ ≤ M' k) → (∀ k, M (-k) = M k) →
    (∀ k, M' (-k) = M' k) → ∀ p : ℝ, 1 ≤ p → ∀ k : Site N,
      eLpNorm (fun V => gridHat (fun x => ((gridMult a V x * gridMult b V x -
          ∫ V', gridMult a V' x * gridMult b V' x ∂noiseLaw N : ℝ) : ℂ)) k)
        (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (C * p * Real.sqrt (∑ q, M q ^ 2 * M' (k - q) ^ 2)) := by
  refine ⟨20, by norm_num, fun N _ a b M M' ha hb hM hM' p hp k => ?_⟩
  obtain ⟨c, hV, hc⟩ := folding_repr a
  obtain ⟨d, hW, hd⟩ := folding_repr b
  set β : Site N → ℂ := fun q => (a q + (starRingEnd ℂ) (a (-q))) / 2 with hβdef
  set γ : Site N → ℂ := fun q => (b q + (starRingEnd ℂ) (b (-q))) / 2 with hγdef
  set K : Site N → Site N → ℂ := fun y y' => gridHat (fun x => (c x y : ℂ) * d x y') k with hKdef
  set S : Site N → Site N → ℂ := fun y y' => (K y y' + K y' y) / 2 with hSdef
  have hexp : (fun V => gridHat (fun x => ((gridMult a V x * gridMult b V x -
      ∫ V', gridMult a V' x * gridMult b V' x ∂noiseLaw N : ℝ) : ℂ)) k) =
      fun V => ∑ y, ∑ y', S y y' * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ) := by
    funext V
    have h : ∀ x, gridMult a V x * gridMult b V x -
        ∫ V', gridMult a V' x * gridMult b V' x ∂noiseLaw N =
        ∑ y, ∑ y', c x y * d x y' * (V y * V y' - if y = y' then 1 else 0) := by
      intro x
      simp only [hV, hW]
      rw [folding_linear_cov, folding_prod_sub]
    simp only [h]
    rw [folding_hat_quad c d (fun y y' => V y * V y' - if y = y' then 1 else 0) k]
    have hswap : ∑ y, ∑ y', K y' y * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ) =
        ∑ y, ∑ y', K y y' * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      simp only [mul_comm (V y') (V y), eq_comm (a := y') (b := y)]
    have hsplit : ∑ y, ∑ y', S y y' * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ) =
        ((∑ y, ∑ y', K y y' * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ)) +
          ∑ y, ∑ y', K y' y * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [hSdef]
      ring
    rw [hsplit, hswap, add_self_div_two]
  rw [hexp]
  have hsym : ∀ y y', S y y' = S y' y := fun y y' => by
    simp only [hSdef, add_comm (K y y')]
  have hker := folding_kernel_sq β γ k K fun y y' => folding_kernel β γ c d hc hd k y y'
  have hherm : ∀ (a : Site N → ℂ) (M : Site N → ℝ), (∀ k, ‖a k‖ ≤ M k) → (∀ k, M (-k) = M k) →
      ∀ q, ‖(a q + (starRingEnd ℂ) (a (-q))) / 2‖ ≤ M q := by
    intro a M ha hM q
    have h1 := ha q
    have h2 := ha (-q)
    rw [hM] at h2
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith
  have hsum0 : 0 ≤ ∑ q, M q ^ 2 * M' (k - q) ^ 2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS : ∑ y, ∑ y', ‖S y y'‖ ^ 2 ≤ Real.sqrt (∑ q, M q ^ 2 * M' (k - q) ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hsum0]
    have hpt : ∀ y y', ‖S y y'‖ ^ 2 ≤ (‖K y y'‖ ^ 2 + ‖K y' y‖ ^ 2) / 2 := by
      intro y y'
      have h : ‖S y y'‖ ≤ (‖K y y'‖ + ‖K y' y‖) / 2 := by
        simp only [hSdef]
        rw [norm_div, Complex.norm_two]
        exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith [sq_nonneg (‖K y y'‖ - ‖K y' y‖)]
    have hsw : ∑ y, ∑ y', ‖K y' y‖ ^ 2 = ∑ y, ∑ y', ‖K y y'‖ ^ 2 := Finset.sum_comm
    calc ∑ y, ∑ y', ‖S y y'‖ ^ 2
        ≤ ∑ y, ∑ y', (‖K y y'‖ ^ 2 + ‖K y' y‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hpt y y'
      _ = ∑ y, ∑ y', ‖K y y'‖ ^ 2 := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
          rw [hsw, add_self_div_two]
      _ = ∑ q, ‖β q‖ ^ 2 * ‖γ (k - q)‖ ^ 2 := hker
      _ ≤ ∑ q, M q ^ 2 * M' (k - q) ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hherm a M ha hM q) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (hherm b M' hb hM' (k - q)) 2)
            (sq_nonneg _) (sq_nonneg _)
  exact folding_chaos_le S hsym hp (Real.sqrt_nonneg _) hS

end AndersonEdge
