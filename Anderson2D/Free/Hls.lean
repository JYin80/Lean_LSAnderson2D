module

public import Anderson2D.Free.Profile
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Mapping bounds of the free kernel

Boundedness of integral operators in `μ = η·counting`, weighted kernels, and the bounds (12.9)
of Lemma 6 for the free kernel, its square and the weighted kernels.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-- The integral operator of `K` maps `L^p(μ)` to `L^q(μ)` with norm at most `C`. -/
def MuBounded (L : ℕ) [NeZero L] (η p q C : ℝ) (K : Matrix (Site L) (Site L) ℂ) : Prop :=
  ∀ f : Site L → ℂ, muNorm L η q (muApply L η K f) ≤ C * muNorm L η p f

/-- The kernel `w(x) K(x, y) v(y)` of the weighted operator `w K v`. -/
def weightedKernel (L : ℕ) [NeZero L] (w v : Site L → ℝ) (K : Matrix (Site L) (Site L) ℂ) :
    Matrix (Site L) (Site L) ℂ :=
  Matrix.of fun x y => (w x : ℂ) * K x y * (v y : ℂ)

open Finset

/-! ### Power sums -/

/-- `(i + 1)^{−a} ≤ ((i + 1)^{1−a} − i^{1−a})/(1 − a)` for `0 ≤ a < 1`. -/
private lemma rpow_neg_le_diff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (i : ℕ) :
    ((i : ℝ) + 1) ^ (-a) ≤ (((i : ℝ) + 1) ^ (1 - a) - (i : ℝ) ^ (1 - a)) / (1 - a) := by
  have ht : (0 : ℝ) < i + 1 := by positivity
  have hs : 0 < 1 - a := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((i : ℝ) + 1))
    (by rw [neg_div, neg_le_neg_iff, div_le_one ht]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    (p := 1 - a) hs.le (by linarith)
  have e1 : 1 + -1 / ((i : ℝ) + 1) = (i : ℝ) / ((i : ℝ) + 1) := by field_simp; ring
  rw [e1, Real.div_rpow (Nat.cast_nonneg _) ht.le] at hb
  have e2 : ((i : ℝ) + 1) ^ (-a) = ((i : ℝ) + 1) ^ (1 - a) / ((i : ℝ) + 1) := by
    rw [← Real.rpow_sub_one ht.ne']; ring_nf
  have hpos : 0 < ((i : ℝ) + 1) ^ (1 - a) := Real.rpow_pos_of_pos ht _
  rw [div_le_iff₀ hpos] at hb
  rw [le_div_iff₀ hs, e2]
  have e3 : (1 + (1 - a) * (-1 / ((i : ℝ) + 1))) * ((i : ℝ) + 1) ^ (1 - a) =
      ((i : ℝ) + 1) ^ (1 - a) - ((i : ℝ) + 1) ^ (1 - a) / ((i : ℝ) + 1) * (1 - a) := by ring
  linarith

/-- `Σ_{i<N} (i + 1)^{−a} ≤ N^{1−a}/(1 − a)` for `0 ≤ a < 1`. -/
private lemma sum_rpow_neg_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) + 1) ^ (-a) ≤ (N : ℝ) ^ (1 - a) / (1 - a) := by
  calc _ ≤ ∑ i ∈ range N, (((i : ℝ) + 1) ^ (1 - a) - (i : ℝ) ^ (1 - a)) / (1 - a) :=
        sum_le_sum fun i _ => rpow_neg_le_diff ha0 ha1 i
    _ = ((N : ℝ) ^ (1 - a) - (0 : ℝ) ^ (1 - a)) / (1 - a) := by
        rw [← Finset.sum_div]
        congr 1
        have h := Finset.sum_range_sub (fun i : ℕ => (i : ℝ) ^ (1 - a)) N
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using h
    _ = _ := by rw [Real.zero_rpow (by linarith), sub_zero]

/-- `(1 − u)^{−r} ≥ 1 + r u` for `0 ≤ u < 1`, `0 < r ≤ 1`. -/
private lemma one_add_le_rpow_neg {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : 1 + r * u ≤ (1 - u) ^ (-r) := by
  have hb := rpow_one_add_le_one_add_mul_self (s := -u) (by linarith) (p := r) hr0.le hr1
  have hpos : 0 < (1 - u) ^ r := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg (by linarith), le_inv_comm₀ (by positivity) hpos]
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
  refine hb.trans ?_
  have h1 : 0 < 1 + r * u := by positivity
  rw [← one_div, le_div_iff₀ h1]
  nlinarith [mul_nonneg hr0.le hu0]

/-- `(i + 1)^{−γ} ≤ (i^{1−γ} − (i + 1)^{1−γ})/(γ − 1)` for `1 < γ ≤ 2` and `i ≥ 1`. -/
private lemma rpow_neg_le_diff' {γ : ℝ} (hγ : 1 < γ) (hγ2 : γ ≤ 2) {i : ℕ} (hi : 1 ≤ i) :
    ((i : ℝ) + 1) ^ (-γ) ≤ ((i : ℝ) ^ (1 - γ) - ((i : ℝ) + 1) ^ (1 - γ)) / (γ - 1) := by
  have ht : (0 : ℝ) < i + 1 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  set t : ℝ := (i : ℝ) + 1 with ht_def
  set u : ℝ := 1 / t with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one ht]; linarith
  have hb := one_add_le_rpow_neg hu0 hu1 (r := γ - 1) (by linarith) (by linarith)
  have hi_eq : (i : ℝ) = t * (1 - u) := by rw [hu]; field_simp; ring
  have e1 : (i : ℝ) ^ (1 - γ) = t ^ (1 - γ) * (1 - u) ^ (-(γ - 1)) := by
    rw [hi_eq, Real.mul_rpow ht.le (by linarith), neg_sub]
  have e2 : t ^ (-γ) = t ^ (1 - γ) * u := by
    rw [hu, mul_one_div, ← Real.rpow_sub_one ht.ne']; ring_nf
  have hpos : 0 < t ^ (1 - γ) := Real.rpow_pos_of_pos ht _
  rw [le_div_iff₀ (by linarith), e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hb hpos.le]

/-- `Σ_{N ≤ i < M} (i + 1)^{−γ} ≤ N^{1−γ}/(γ − 1)` for `1 < γ ≤ 2` and `N ≥ 1`. -/
private lemma sum_Ico_rpow_neg_le {γ : ℝ} (hγ : 1 < γ) (hγ2 : γ ≤ 2) {N : ℕ} (hN : 1 ≤ N)
    (M : ℕ) : ∑ i ∈ Ico N M, ((i : ℝ) + 1) ^ (-γ) ≤ (N : ℝ) ^ (1 - γ) / (γ - 1) := by
  have hγ1 : 0 < γ - 1 := by linarith
  calc _ ≤ ∑ i ∈ Ico N M, ((i : ℝ) ^ (1 - γ) - ((i : ℝ) + 1) ^ (1 - γ)) / (γ - 1) :=
        sum_le_sum fun i hi => rpow_neg_le_diff' hγ hγ2 (hN.trans (mem_Ico.1 hi).1)
    _ = ((N : ℝ) ^ (1 - γ) - ((N + (M - N) : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) := by
        rw [← Finset.sum_div, Finset.sum_Ico_eq_sum_range]
        congr 1
        have h := Finset.sum_range_sub' (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (1 - γ)) (M - N)
        simp only [Nat.add_zero] at h
        rw [← h]
        refine sum_congr rfl fun k _ => ?_
        push_cast
        ring_nf
    _ ≤ _ := by
        gcongr
        exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ### Summation by parts -/

/-- If the partial sums of `c` are at most `k m` and `w ≥ 0` decreases, then
`Σ_{i<n} w_i c_i ≤ m Σ_{i<n} w_i`. -/
private lemma abel_le (n : ℕ) (w c : ℕ → ℝ) (m : ℝ) (hw : ∀ i, w (i + 1) ≤ w i)
    (hw0 : ∀ i, 0 ≤ w i) (hc : ∀ k ≤ n, ∑ i ∈ range k, c i ≤ k * m) :
    ∑ i ∈ range n, w i * c i ≤ m * ∑ i ∈ range n, w i := by
  have e1 := Finset.sum_range_by_parts' c w n
  have e2 := Finset.sum_range_by_parts' (fun _ => m) w n
  simp only [smul_eq_mul, sum_const, card_range, nsmul_eq_mul] at e1 e2
  rw [mul_sum]
  have e3 : ∑ i ∈ range n, w i * c i = ∑ i ∈ range n, c i * w i :=
    sum_congr rfl fun i _ => mul_comm _ _
  have e4 : ∑ i ∈ range n, m * w i = ∑ i ∈ range n, m * w i := rfl
  rw [e3, e1, e2]
  refine sub_le_sub (mul_le_mul_of_nonneg_right (hc n le_rfl) (hw0 _)) ?_
  refine sum_le_sum fun i hi => ?_
  have hi' : i + 1 ≤ n := by rw [mem_range] at hi; omega
  have h := hc (i + 1) hi'
  push_cast at h ⊢
  exact mul_le_mul_of_nonpos_right h (by linarith [hw i])

/-! ### Sums on the cycle -/

section Cycle

variable {L : ℕ} [NeZero L]

/-- A sum over the cycle `ℤ/L` is the sum over the representatives `0, …, L − 1`. -/
private lemma sum_zmod_eq_range (h : ZMod L → ℝ) :
    ∑ i : ZMod L, h i = ∑ k ∈ range L, h (k : ZMod L) := by
  refine Finset.sum_nbij' (fun i => i.val) (fun k => (k : ZMod L)) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_range.2 (ZMod.val_lt i)
  · intro k _; exact mem_univ _
  · intro i _; exact ZMod.natCast_zmod_val i
  · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.1 hk)
  · intro i _; rw [ZMod.natCast_zmod_val]

/-- A sum of a function of the representative `val` over the cycle. -/
private lemma sum_zmod_val (h : ℕ → ℝ) : ∑ i : ZMod L, h i.val = ∑ k ∈ range L, h k := by
  rw [sum_zmod_eq_range]
  exact sum_congr rfl fun k hk => by rw [ZMod.val_natCast_of_lt (mem_range.1 hk)]

/-- Sums over the cycle are invariant under translation. -/
private lemma sum_shift {G : Type*} [AddCommGroup G] [Fintype G] (h : G → ℝ) (x : G) :
    ∑ i, h (x + i) = ∑ i, h i :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

/-- The forward window sums over a full period are the full sum. -/
private lemma sum_range_shift (h : ZMod L → ℝ) (x : ZMod L) :
    ∑ k ∈ range L, h (x + k) = ∑ y, h y := by
  rw [← sum_shift h x, sum_zmod_eq_range]

/-- The window `{0, …, L − 1}` is nonempty. -/
private lemma range_nonempty : (range L).Nonempty := ⟨0, mem_range.2 (NeZero.pos L)⟩

/-! ### The forward maximal function and its weak bound -/

/-- Garsia's lemma on the cycle: with `M_n(x) = max_{0 ≤ k ≤ n} Σ_{i<k} φ(x + i)`, the sum of
`φ` over `{M_n > 0}` is nonnegative. -/
private lemma garsia (φ : ZMod L → ℝ) (n : ℕ) :
    0 ≤ ∑ x ∈ univ.filter (fun x => 0 < (range (n + 1)).sup' nonempty_range_add_one
      (fun k => ∑ i ∈ range k, φ (x + i))), φ x := by
  set Mx : ZMod L → ℝ := fun x => (range (n + 1)).sup' nonempty_range_add_one
      (fun k => ∑ i ∈ range k, φ (x + i)) with hMx
  have hM0 : ∀ x, 0 ≤ Mx x := fun x => by
    have h := le_sup' (fun k => ∑ i ∈ range k, φ (x + i)) (mem_range.2 (Nat.succ_pos n))
    simpa using h
  have key : ∀ x, 0 < Mx x → Mx x ≤ φ x + Mx (x + 1) := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n))
      (fun k => ∑ i ∈ range k, φ (x + i))
    have hkx' : Mx x = ∑ i ∈ range k, φ (x + i) := hkx
    rcases k with _ | k
    · simp only [range_zero, sum_empty] at hkx'; linarith
    · rw [hkx', sum_range_succ']
      have e : ∑ i ∈ range k, φ (x + ((i + 1 : ℕ) : ZMod L)) =
          ∑ i ∈ range k, φ (x + 1 + (i : ZMod L)) :=
        sum_congr rfl fun i _ => by congr 1; push_cast; ring
      rw [e]
      have hle : ∑ i ∈ range k, φ (x + 1 + (i : ZMod L)) ≤ Mx (x + 1) :=
        le_sup' (fun k => ∑ i ∈ range k, φ (x + 1 + i))
          (mem_range.2 (by rw [mem_range] at hk; omega))
      simp only [Nat.cast_zero, add_zero]
      linarith
  have hshift : ∑ x, Mx (x + 1) = ∑ x, Mx x :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  calc (0 : ℝ) = ∑ x, (Mx x - Mx (x + 1)) := by rw [sum_sub_distrib, hshift, sub_self]
    _ ≤ ∑ x, if 0 < Mx x then φ x else 0 := sum_le_sum fun x _ => by
        split_ifs with h
        · linarith [key x h]
        · linarith [hM0 (x + 1), not_lt.1 h]
    _ = _ := (sum_filter _ _).symm

/-- The weak bound of the forward maximal function
`M g(x) = max_{0 ≤ k < L} (k + 1)⁻¹ Σ_{i ≤ k} g(x + i)`: `t·#{M g > t} ≤ Σ_{M g > t} g`. -/
private lemma weak_max (g : ZMod L → ℝ) (t : ℝ) :
    t * #(univ.filter fun x => t < (range L).sup' range_nonempty
        (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))) ≤
      ∑ x ∈ univ.filter (fun x => t < (range L).sup' range_nonempty
        (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))), g x := by
  have h := garsia (fun x => g x - t) L
  have hset : (univ.filter fun x => 0 < (range (L + 1)).sup' nonempty_range_add_one
      (fun k => ∑ i ∈ range k, (fun x => g x - t) (x + i))) =
      univ.filter fun x => t < (range L).sup' range_nonempty
        (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, lt_sup'_iff, mem_range, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul]
    constructor
    · rintro ⟨k, hk, hpos⟩
      rcases k with _ | k
      · simp at hpos
      · refine ⟨k, by omega, ?_⟩
        rw [lt_div_iff₀ (by positivity)]
        push_cast at hpos
        linarith
    · rintro ⟨k, hk, hlt⟩
      refine ⟨k + 1, by omega, ?_⟩
      rw [lt_div_iff₀ (by positivity)] at hlt
      push_cast
      linarith
  rw [hset, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith

end Cycle

/-! ### The layer-cake bound of Doob type -/

/-- If `t·#{M > t} ≤ Σ_{M > t} g` for all `t > 0`, then `Σ M^p ≤ p/(p−1) Σ g M^{p−1}`. -/
private lemma doob {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M g : α → ℝ) (hM : ∀ x, 0 ≤ M x) (hg : ∀ x, 0 ≤ g x) {p : ℝ} (hp : 1 < p)
    (hweak : ∀ t, 0 < t → t * #(univ.filter fun x => t < M x) ≤
      ∑ x ∈ univ.filter (fun x => t < M x), g x) :
    ∑ x, M x ^ p ≤ p / (p - 1) * ∑ x, g x * M x ^ (p - 1) := by
  set μ : Measure α := Measure.count with hμ
  set ν : Measure α := μ.withDensity (fun x => ENNReal.ofReal (g x)) with hν
  have hμx : ∀ x : α, μ {x} = 1 := fun x => Measure.count_singleton x
  have hνx : ∀ x : α, ν {x} = ENNReal.ofReal (g x) := fun x => by
    rw [hν, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, hμx, mul_one]
  have hMnn : 0 ≤ᵐ[μ] M := ae_of_all _ fun x => hM x
  have hMnn' : 0 ≤ᵐ[ν] M := ae_of_all _ fun x => hM x
  have hmeas : ∀ (κ : Measure α), AEMeasurable M κ := fun κ =>
    (Measurable.of_discrete (f := M)).aemeasurable
  have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul μ hMnn (hmeas μ) (by linarith : 0 < p)
  have h2 := lintegral_rpow_eq_lintegral_meas_lt_mul ν hMnn' (hmeas ν) (by linarith : 0 < p - 1)
  rw [lintegral_fintype] at h1 h2
  simp only [hμx, hνx, mul_one] at h1 h2
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), μ {a | t < M a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ν {a | t < M a} * ENNReal.ofReal (t ^ (p - 1 - 1)) := by
    intro t ht
    have ht : 0 < t := ht
    have hset : {a | t < M a} = ((univ.filter fun x => t < M x : Finset α) : Set α) := by
      ext a; simp
    rw [hset, Measure.count_apply_finset, hν, withDensity_apply _ (Finset.measurableSet _),
      lintegral_finset]
    simp only [hμx, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (sum_nonneg fun x _ => hg x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : t ^ (p - 1) = t * t ^ (p - 1 - 1) := by
      rw [← Real.rpow_one_add' ht.le (by linarith)]; ring_nf
    rw [e, ← mul_assoc, mul_comm (#(univ.filter fun x => t < M x) : ℝ) t]
    exact mul_le_mul_of_nonneg_right (hweak t ht) (Real.rpow_nonneg ht.le _)
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt
  have hsum1 : ∑ x, ENNReal.ofReal (M x ^ p) = ENNReal.ofReal (∑ x, M x ^ p) :=
    (ENNReal.ofReal_sum_of_nonneg fun x _ => Real.rpow_nonneg (hM x) _).symm
  have hsum2 : ∑ x, ENNReal.ofReal (M x ^ (p - 1)) * ENNReal.ofReal (g x) =
      ENNReal.ofReal (∑ x, g x * M x ^ (p - 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hg x)
      (Real.rpow_nonneg (hM x) _)]
    exact sum_congr rfl fun x _ => by
      rw [mul_comm, ENNReal.ofReal_mul (hg x)]
  rw [hsum1] at h1
  rw [hsum2] at h2
  have key : ENNReal.ofReal (p - 1) * ENNReal.ofReal (∑ x, M x ^ p) ≤
      ENNReal.ofReal p * ENNReal.ofReal (∑ x, g x * M x ^ (p - 1)) := by
    rw [h1, h2]
    calc ENNReal.ofReal (p - 1) * (ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi 0, μ {a | t < M a} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ENNReal.ofReal (p - 1) * (ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi 0, ν {a | t < M a} * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
          gcongr
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith)
      (sum_nonneg fun x _ => mul_nonneg (hg x) (Real.rpow_nonneg (hM x) _)))] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith


/-- `(A + B)^q ≤ 2^{q−1}(A^q + B^q)` for `A, B ≥ 0`, `q ≥ 1`. -/
private lemma add_rpow_le {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 1 ≤ q) :
    (A + B) ^ q ≤ 2 ^ (q - 1) * (A ^ q + B ^ q) := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_mul_rpow_add_rpow A.toNNReal B.toNNReal hq)
  simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hA,
    Real.coe_toNNReal _ hB, NNReal.coe_ofNat] using h

/-! ### The maximal bound, Hedberg's inequality and the one-cycle bound -/

section Hedberg

variable {L : ℕ} [NeZero L]

/-- The strong bound `Σ (M g)^p ≤ (p/(p−1))^p Σ g^p` of the forward maximal function. -/
private lemma strong_max (g : ZMod L → ℝ) (hg : ∀ x, 0 ≤ g x) {p : ℝ} (hp : 1 < p) :
    ∑ x, ((range L).sup' range_nonempty
        (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))) ^ p ≤
      (p / (p - 1)) ^ p * ∑ x, g x ^ p := by
  set M : ZMod L → ℝ := fun x => (range L).sup' range_nonempty
    (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1)) with hMdef
  have hM : ∀ x, 0 ≤ M x := fun x => by
    refine le_trans ?_ (le_sup' (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))
      (mem_range.2 (NeZero.pos L)))
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero]
    exact div_nonneg (hg _) zero_le_one
  have hd := doob M g hM hg hp (fun t _ => weak_max g t)
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := g) (g := fun x => M x ^ (p - 1))
    (fun x _ => hg x) (fun x _ => Real.rpow_nonneg (hM x) _)
  have e : ∑ x, (M x ^ (p - 1)) ^ (p / (p - 1)) = ∑ x, M x ^ p :=
    sum_congr rfl fun x _ => by
      rw [← Real.rpow_mul (hM x)]; congr 1; field_simp
  rw [e] at hH
  set X := ∑ x, M x ^ p with hX
  set Y := ∑ x, g x ^ p with hY
  have hX0 : 0 ≤ X := sum_nonneg fun x _ => Real.rpow_nonneg (hM x) _
  have hY0 : 0 ≤ Y := sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _
  have hc : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have hXle : X ≤ p / (p - 1) * (Y ^ (1 / p) * X ^ (1 / (p / (p - 1)))) :=
    hd.trans (mul_le_mul_of_nonneg_left hH hc.le)
  rcases hX0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hsplit : X = X ^ (1 / p) * X ^ (1 / (p / (p - 1))) := by
    rw [← Real.rpow_add hpos]
    have : 1 / p + 1 / (p / (p - 1)) = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have hq0 : 0 < X ^ (1 / (p / (p - 1))) := Real.rpow_pos_of_pos hpos _
  have h1 : X ^ (1 / p) ≤ p / (p - 1) * Y ^ (1 / p) := by
    have h2 : X ^ (1 / p) * X ^ (1 / (p / (p - 1))) ≤
        (p / (p - 1) * Y ^ (1 / p)) * X ^ (1 / (p / (p - 1))) := by
      rw [← hsplit, mul_assoc]; exact hXle
    exact le_of_mul_le_mul_right h2 hq0
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) h1 hp0.le
  rw [one_div, Real.rpow_inv_rpow hX0 hp0.ne', Real.mul_rpow hc.le (Real.rpow_nonneg hY0 _),
    Real.rpow_inv_rpow hY0 hp0.ne'] at h3
  exact h3

/-- Hedberg's inequality for the forward kernel `(k + 1)^{−a}`, `a = 1 + 1/q − 1/p`: the
forward sum at `x` is at most a constant times `(M g(x))^{p/q} (Σ g^p)^{1/p − 1/q}`. -/
private lemma hedberg {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq2 : p / (p - 1) ≤ q)
    (g : ZMod L → ℝ) (hg : ∀ x, 0 ≤ g x) (x : ZMod L) :
    ∑ k ∈ range L, ((k : ℝ) + 1) ^ (-(1 + 1 / q - 1 / p)) * g (x + k) ≤
      (2 ^ (1 / p - 1 / q) / (1 / p - 1 / q) + (p / (p - 1) / q) ^ (-(1 - 1 / p))) *
        ((range L).sup' range_nonempty
          (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))) ^ (p / q) *
        (∑ y, g y ^ p) ^ (1 / p - 1 / q) := by
  set a : ℝ := 1 + 1 / q - 1 / p with ha
  set m : ℝ := (range L).sup' range_nonempty
    (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1)) with hm
  set S : ℝ := ∑ y, g y ^ p with hS
  set w : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ (-a) with hw
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpq' : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
  have hp1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hq1 : 0 < 1 / q := by positivity
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  have hw1 : ∀ i, w (i + 1) ≤ w i := fun i =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have hw0 : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (by positivity) _
  have hm0 : 0 ≤ m := by
    refine le_trans ?_ (le_sup' (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))
      (mem_range.2 (NeZero.pos L)))
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero]
    exact div_nonneg (hg _) zero_le_one
  have hpart : ∀ k ≤ L, ∑ i ∈ range k, g (x + i) ≤ k * m := by
    intro k hk
    rcases k with _ | k
    · simp
    · have h := le_sup' (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))
        (mem_range.2 (by omega : k < L))
      rw [div_le_iff₀ (by positivity)] at h
      push_cast
      linarith
  have hall : ∑ k ∈ range L, w k * g (x + k) ≤ m * ∑ k ∈ range L, w k :=
    abel_le L w (fun k => g (x + k)) m hw1 hw0 hpart
  have hS0 : 0 ≤ S := sum_nonneg fun y _ => Real.rpow_nonneg (hg y) _
  have hC0 : 0 ≤ 2 ^ (1 / p - 1 / q) / (1 / p - 1 / q) + (p / (p - 1) / q) ^ (-(1 - 1 / p)) := by
    have : 0 < 1 / p - 1 / q := by linarith
    positivity
  rcases hm0.eq_or_lt with hm' | hmpos
  · have h0 : ∑ k ∈ range L, w k * g (x + k) ≤ 0 := by rw [← hm'] at hall; simpa using hall
    rw [← hm', Real.zero_rpow (by positivity), mul_zero, zero_mul]
    exact h0
  -- the case `m > 0`
  have hgS : ∀ y, g y ≤ S ^ (1 / p) := fun y => by
    have h1 : g y ^ p ≤ S := single_le_sum (f := fun y => g y ^ p)
      (fun y _ => Real.rpow_nonneg (hg y) _) (mem_univ y)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hg y) _) h1 (by positivity : 0 ≤ 1 / p)
    rw [one_div, Real.rpow_rpow_inv (hg y) hp0.ne', ← one_div] at h2
    exact h2
  have hmG : m ≤ S ^ (1 / p) := by
    refine sup'_le _ _ fun k _ => ?_
    rw [div_le_iff₀ (by positivity)]
    have h := sum_le_card_nsmul (range (k + 1)) (fun i => g (x + i)) (S ^ (1 / p))
      (fun i _ => hgS _)
    simp only [card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have hmp : m ^ p ≤ S := by
    have h := Real.rpow_le_rpow hm0 hmG hp0.le
    rwa [one_div, Real.rpow_inv_rpow hS0 hp0.ne'] at h
  have hSpos : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos hmpos p) hmp
  set ρ : ℝ := S * m ^ (-p) with hρ
  have hρ1 : 1 ≤ ρ := by
    rw [hρ, Real.rpow_neg hm0, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hmpos p)]
    exact hmp
  have hρ0 : 0 < ρ := by linarith
  set N : ℕ := ⌈ρ⌉₊ with hNdef
  have hN : ρ ≤ N := Nat.le_ceil ρ
  have hN2 : (N : ℝ) ≤ 2 * ρ := by have := Nat.ceil_lt_add_one hρ0.le; linarith
  have hN1 : 1 ≤ N := by exact_mod_cast hρ1.trans hN
  rw [← sum_range_add_sum_Ico _ (min_le_right N L)]
  -- near part
  have hnear : ∑ k ∈ range (min N L), w k * g (x + k) ≤
      2 ^ (1 - a) / (1 - a) * (m * ρ ^ (1 - a)) := by
    have h1 := abel_le (min N L) w (fun k => g (x + k)) m hw1 hw0
      (fun k hk => hpart k (hk.trans (min_le_right N L)))
    have h2 := sum_rpow_neg_le ha0.le ha1 (min N L)
    have h3 : ((min N L : ℕ) : ℝ) ^ (1 - a) ≤ (2 * ρ) ^ (1 - a) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((Nat.cast_le.2 (min_le_left N L)).trans hN2) (by linarith)
    rw [Real.mul_rpow (by norm_num) hρ0.le] at h3
    calc _ ≤ m * ∑ k ∈ range (min N L), w k := h1
      _ ≤ m * (((min N L : ℕ) : ℝ) ^ (1 - a) / (1 - a)) := mul_le_mul_of_nonneg_left h2 hm0
      _ ≤ m * (2 ^ (1 - a) * ρ ^ (1 - a) / (1 - a)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by linarith)) hm0
      _ = _ := by ring
  -- far part
  have hIco : Ico (min N L) L = Ico N L := by
    ext k; simp only [mem_Ico]; omega
  rw [hIco]
  set p' : ℝ := p / (p - 1) with hp'
  have hp'0 : 0 < p' := div_pos hp0 (by linarith)
  set γ : ℝ := a * p' with hγ
  have hγ1 : γ - 1 = p' / q := by
    rw [hγ, ha, hp']; field_simp; ring
  have hγ1' : 1 < γ := by have : 0 < p' / q := by positivity
                          linarith
  have hγ2 : γ ≤ 2 := by
    have : p' / q ≤ 1 := by rw [div_le_one hq0]; exact hq2
    linarith
  have hfar : ∑ k ∈ Ico N L, w k * g (x + k) ≤
      (p' / q) ^ (-(1 - 1 / p)) * (ρ ^ (-(1 / q)) * S ^ (1 / p)) := by
    have hconj : p'.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (Ico N L) hconj (f := w)
      (g := fun k => g (x + k)) (fun k _ => hw0 k) (fun k _ => hg _)
    have e1 : ∑ k ∈ Ico N L, w k ^ p' = ∑ k ∈ Ico N L, ((k : ℝ) + 1) ^ (-γ) :=
      sum_congr rfl fun k _ => by
        rw [hw, ← Real.rpow_mul (by positivity), hγ]; ring_nf
    have h1 : ∑ k ∈ Ico N L, w k ^ p' ≤ (N : ℝ) ^ (1 - γ) / (γ - 1) := by
      rw [e1]; exact sum_Ico_rpow_neg_le hγ1' hγ2 hN1 L
    have h2 : ∑ k ∈ Ico N L, g (x + k) ^ p ≤ S := by
      rw [hS, ← sum_range_shift (fun y => g y ^ p) x]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => Real.rpow_nonneg (hg _) _
      intro k hk; rw [mem_Ico] at hk; exact mem_range.2 hk.2
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h3 : ((N : ℝ) ^ (1 - γ) / (γ - 1)) ^ (1 / p') =
        (p' / q) ^ (-(1 - 1 / p)) * (N : ℝ) ^ (-(1 / q)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hNpos.le _) (by linarith), ← Real.rpow_mul hNpos.le,
        hγ1, div_eq_mul_inv, mul_comm, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
      congr 2
      · rw [hp']; field_simp
      · rw [hγ, ha, hp']; field_simp; ring
    have h4 : (N : ℝ) ^ (-(1 / q)) ≤ ρ ^ (-(1 / q)) :=
      Real.rpow_le_rpow_of_nonpos hρ0 hN (by linarith)
    calc _ ≤ (∑ k ∈ Ico N L, w k ^ p') ^ (1 / p') * (∑ k ∈ Ico N L, g (x + k) ^ p) ^ (1 / p) :=
          hH
      _ ≤ ((N : ℝ) ^ (1 - γ) / (γ - 1)) ^ (1 / p') * S ^ (1 / p) :=
          mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun k _ => Real.rpow_nonneg (hw0 k) _) h1
            (by positivity)) (Real.rpow_le_rpow (sum_nonneg fun k _ => Real.rpow_nonneg (hg _) _)
            h2 (by positivity)) (Real.rpow_nonneg (sum_nonneg fun k _ =>
              Real.rpow_nonneg (hg _) _) _)
            (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (by linarith)) _)
      _ = (p' / q) ^ (-(1 - 1 / p)) * ((N : ℝ) ^ (-(1 / q)) * S ^ (1 / p)) := by
          rw [h3]; ring
      _ ≤ _ := by gcongr
  -- the two parts in terms of `m^{p/q} S^{1/p − 1/q}`
  have hQ1 : m * ρ ^ (1 - a) = m ^ (p / q) * S ^ (1 / p - 1 / q) := by
    rw [hρ, Real.mul_rpow hS0 (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hm0]
    have e1 : 1 - a = 1 / p - 1 / q := by rw [ha]; ring
    rw [e1]
    have e2 : m * (S ^ (1 / p - 1 / q) * m ^ (-p * (1 / p - 1 / q))) =
        (m ^ (1 : ℝ) * m ^ (-p * (1 / p - 1 / q))) * S ^ (1 / p - 1 / q) := by
      rw [Real.rpow_one]; ring
    rw [e2, ← Real.rpow_add hmpos]
    congr 2
    field_simp; ring
  have hQ2 : ρ ^ (-(1 / q)) * S ^ (1 / p) = m ^ (p / q) * S ^ (1 / p - 1 / q) := by
    rw [hρ, Real.mul_rpow hS0 (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hm0]
    have e2 : S ^ (-(1 / q)) * m ^ (-p * -(1 / q)) * S ^ (1 / p) =
        m ^ (-p * -(1 / q)) * (S ^ (-(1 / q)) * S ^ (1 / p)) := by ring
    rw [e2, ← Real.rpow_add hSpos]
    congr 2
    · ring
    · ring
  have e1 : 1 - a = 1 / p - 1 / q := by rw [ha]; ring
  rw [hQ1, e1] at hnear
  rw [hQ2] at hfar
  calc _ ≤ 2 ^ (1 / p - 1 / q) / (1 / p - 1 / q) * (m ^ (p / q) * S ^ (1 / p - 1 / q)) +
        (p' / q) ^ (-(1 - 1 / p)) * (m ^ (p / q) * S ^ (1 / p - 1 / q)) := add_le_add hnear hfar
    _ = _ := by ring

end Hedberg

/-- The one-cycle bound of the forward kernel: `Σ_x (Σ_{k<L} (k + 1)^{−a} g(x + k))^q ≤
C (Σ g^p)^{q/p}`, `a = 1 + 1/q − 1/p`, uniformly in `L`. -/
private lemma hls_fwd {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq2 : p / (p - 1) ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (g : ZMod L → ℝ), (∀ x, 0 ≤ g x) →
      ∑ x, (∑ k ∈ range L, ((k : ℝ) + 1) ^ (-(1 + 1 / q - 1 / p)) * g (x + k)) ^ q ≤
        C * (∑ y, g y ^ p) ^ (q / p) := by
  set Ch : ℝ := 2 ^ (1 / p - 1 / q) / (1 / p - 1 / q) + (p / (p - 1) / q) ^ (-(1 - 1 / p))
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpq' : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
  have hCh : 0 ≤ Ch := by
    have : 0 < 1 / p - 1 / q := by linarith
    have : 0 < p / (p - 1) / q := div_pos (div_pos hp0 (by linarith)) hq0
    positivity
  refine ⟨Ch ^ q * (p / (p - 1)) ^ p, by positivity, fun L _ g hg => ?_⟩
  set S : ℝ := ∑ y, g y ^ p with hS
  have hS0 : 0 ≤ S := sum_nonneg fun y _ => Real.rpow_nonneg (hg y) _
  set M : ZMod L → ℝ := fun x => (range L).sup' range_nonempty
    (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1)) with hMdef
  have hM : ∀ x, 0 ≤ M x := fun x => by
    refine le_trans ?_ (le_sup' (fun k => (∑ i ∈ range (k + 1), g (x + i)) / (k + 1))
      (mem_range.2 (NeZero.pos L)))
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero]
    exact div_nonneg (hg _) zero_le_one
  have hpt : ∀ x, (∑ k ∈ range L, ((k : ℝ) + 1) ^ (-(1 + 1 / q - 1 / p)) * g (x + k)) ^ q ≤
      Ch ^ q * S ^ (q / p - 1) * M x ^ p := by
    intro x
    have h := hedberg hp hpq hq2 g hg x
    have h0 : 0 ≤ ∑ k ∈ range L, ((k : ℝ) + 1) ^ (-(1 + 1 / q - 1 / p)) * g (x + k) :=
      sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hg _)
    refine (Real.rpow_le_rpow h0 h hq0.le).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hCh (Real.rpow_nonneg (hM x) _)) (Real.rpow_nonneg hS0 _),
      Real.mul_rpow hCh (Real.rpow_nonneg (hM x) _), ← Real.rpow_mul (hM x),
      ← Real.rpow_mul hS0]
    have e1 : p / q * q = p := by field_simp
    have e2 : (1 / p - 1 / q) * q = q / p - 1 := by field_simp
    rw [e1, e2]; ring
  have hsm := strong_max g hg hp
  calc _ ≤ ∑ x, Ch ^ q * S ^ (q / p - 1) * M x ^ p := sum_le_sum fun x _ => hpt x
    _ = Ch ^ q * S ^ (q / p - 1) * ∑ x, M x ^ p := by rw [mul_sum]
    _ ≤ Ch ^ q * S ^ (q / p - 1) * ((p / (p - 1)) ^ p * S) :=
        mul_le_mul_of_nonneg_left hsm (by positivity)
    _ = Ch ^ q * (p / (p - 1)) ^ p * (S ^ (q / p - 1) * S ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = _ := by
        rw [← Real.rpow_add' hS0 (by
          have : 0 < q / p := by positivity
          linarith)]
        congr 2; ring

/-- The one-cycle bound of the cyclic kernel `(1 + |J − J'|_cyc)^{−a}`, `a = 1 + 1/q − 1/p`,
uniformly in `L`; the unweighted case of the one-cycle bound in the proof of
Lemma 6 [fr:real]. -/
lemma hls_cyc {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq2 : p / (p - 1) ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (g : ZMod L → ℝ), (∀ x, 0 ≤ g x) →
      ∑ J, (∑ J', (1 + (cyclicDist J J' : ℝ)) ^ (-(1 + 1 / q - 1 / p)) * g J') ^ q ≤
        C * (∑ y, g y ^ p) ^ (q / p) := by
  obtain ⟨C, hC, hT⟩ := hls_fwd hp hpq hq2
  have hq1 : 1 ≤ q := by linarith
  refine ⟨2 ^ (q - 1) * (C + C), by positivity, fun L _ g hg => ?_⟩
  set a : ℝ := 1 + 1 / q - 1 / p with ha
  set T : (ZMod L → ℝ) → ZMod L → ℝ := fun h x =>
    ∑ k ∈ range L, ((k : ℝ) + 1) ^ (-a) * h (x + k) with hTdef
  set g' : ZMod L → ℝ := fun y => g (-y) with hg'
  have hg'0 : ∀ y, 0 ≤ g' y := fun y => hg _
  have hT0 : ∀ h : ZMod L → ℝ, (∀ y, 0 ≤ h y) → ∀ x, 0 ≤ T h x := fun h hh x =>
    sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hh _)
  have hpt : ∀ J, ∑ J', (1 + (cyclicDist J J' : ℝ)) ^ (-a) * g J' ≤ T g J + T g' (-J) := by
    intro J
    rw [← sum_shift (fun J' => (1 + (cyclicDist J J' : ℝ)) ^ (-a) * g J') J]
    have hk : ∀ i : ZMod L, (1 + (cyclicDist J (J + i) : ℝ)) ^ (-a) ≤
        (1 + (i.val : ℝ)) ^ (-a) + (1 + ((-i).val : ℝ)) ^ (-a) := by
      intro i
      have e : cyclicDist J (J + i) = min (-i).val i.val := by
        simp only [cyclicDist, sub_add_cancel_left, add_sub_cancel_left]
      rw [e]
      have h1 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (i.val : ℝ)) (-a)
      have h2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ((-i).val : ℝ)) (-a)
      rcases min_choice (-i).val i.val with h | h <;> rw [h] <;> linarith
    calc _ ≤ ∑ i : ZMod L, ((1 + (i.val : ℝ)) ^ (-a) + (1 + ((-i).val : ℝ)) ^ (-a)) * g (J + i) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk i) (hg _)
      _ = (∑ i : ZMod L, (1 + (i.val : ℝ)) ^ (-a) * g (J + i)) +
          ∑ i : ZMod L, (1 + ((-i).val : ℝ)) ^ (-a) * g (J + i) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      _ = T g J + T g' (-J) := by
          congr 1
          · rw [sum_zmod_eq_range]
            refine sum_congr rfl fun k hk => ?_
            rw [ZMod.val_natCast_of_lt (mem_range.1 hk), add_comm (1 : ℝ)]
          · rw [Fintype.sum_equiv (Equiv.neg (ZMod L))
              (fun i => (1 + ((-i).val : ℝ)) ^ (-a) * g (J + i))
              (fun j => (1 + (j.val : ℝ)) ^ (-a) * g (J - j)) (fun i => by
                simp [sub_eq_add_neg])]
            rw [sum_zmod_eq_range]
            refine sum_congr rfl fun k hk => ?_
            rw [ZMod.val_natCast_of_lt (mem_range.1 hk), add_comm (1 : ℝ), hg']
            congr 2
            ring
  have hneg : ∑ J : ZMod L, T g' (-J) ^ q = ∑ J, T g' J ^ q :=
    Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ (fun _ => rfl)
  have hneg' : ∑ y, g' y ^ p = ∑ y, g y ^ p :=
    Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ (fun _ => rfl)
  calc _ ≤ ∑ J, (T g J + T g' (-J)) ^ q :=
        sum_le_sum fun J _ => Real.rpow_le_rpow
          (sum_nonneg fun J' _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hg _))
          (hpt J) (by linarith)
    _ ≤ ∑ J, 2 ^ (q - 1) * (T g J ^ q + T g' (-J) ^ q) :=
        sum_le_sum fun J _ => add_rpow_le (hT0 g hg J) (hT0 g' hg'0 _) hq1
    _ = 2 ^ (q - 1) * ((∑ J, T g J ^ q) + ∑ J, T g' J ^ q) := by
        rw [← mul_sum, sum_add_distrib, hneg]
    _ ≤ 2 ^ (q - 1) * (C * (∑ y, g y ^ p) ^ (q / p) + C * (∑ y, g' y ^ p) ^ (q / p)) := by
        gcongr
        · exact hT L g hg
        · exact hT L g' hg'0
    _ = _ := by rw [hneg']; ring


/-! ### Tensorization in the two crossing coordinates -/

/-- Minkowski's inequality for a finite sum of nonnegative functions in `ℓ^r`, `r ≥ 1`. -/
private lemma minkowski_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : κ → ι → ℝ)
    (hu : ∀ k i, 0 ≤ u k i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, (∑ k ∈ t, u k i) ^ r) ^ (1 / r) ≤ ∑ k ∈ t, (∑ i ∈ s, u k i ^ r) ^ (1 / r) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [Real.zero_rpow (by linarith), sum_const_zero, Real.zero_rpow (by positivity)]
  | insert a t ha ih =>
    simp only [sum_insert ha]
    refine (Real.Lp_add_le_of_nonneg s hr (fun i _ => hu a i)
      (fun i _ => sum_nonneg fun k _ => hu k i)).trans ?_
    exact add_le_add le_rfl ih

/-- Tensorization: if `k₁` and `k₂` map `ℓ^p → ℓ^q` (in `q`-th powers, constants `C₁`, `C₂`)
and `p ≤ q`, then so does `k₁ ⊗ k₂`, with constant `C₂ C₁`. -/
lemma hls_tensor {α β : Type*} [Fintype α] [Fintype β] (k₁ : α → α → ℝ)
    (k₂ : β → β → ℝ) (hk₁ : ∀ j j', 0 ≤ k₁ j j') {p q C₁ C₂ : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ g : α → ℝ, (∀ j, 0 ≤ g j) →
      ∑ j, (∑ j', k₁ j j' * g j') ^ q ≤ C₁ * (∑ j, g j ^ p) ^ (q / p))
    (h₂ : ∀ g : β → ℝ, (∀ n, 0 ≤ g n) →
      ∑ n, (∑ n', k₂ n n' * g n') ^ q ≤ C₂ * (∑ n, g n ^ p) ^ (q / p))
    (G : α × β → ℝ) (hG : ∀ w, 0 ≤ G w) :
    ∑ w : α × β, (∑ w' : α × β, k₁ w.1 w'.1 * k₂ w.2 w'.2 * G w') ^ q ≤
      C₂ * C₁ * (∑ w, G w ^ p) ^ (q / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set H : α → β → ℝ := fun j n' => ∑ j', k₁ j j' * G (j', n') with hH
  have hH0 : ∀ j n', 0 ≤ H j n' := fun j n' =>
    sum_nonneg fun j' _ => mul_nonneg (hk₁ _ _) (hG _)
  have e1 : ∀ w : α × β, ∑ w' : α × β, k₁ w.1 w'.1 * k₂ w.2 w'.2 * G w' =
      ∑ n', k₂ w.2 n' * H w.1 n' := by
    intro w
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine sum_congr rfl fun n' _ => ?_
    rw [hH, mul_sum]
    exact sum_congr rfl fun j' _ => by ring
  set S : ℝ := ∑ w, G w ^ p with hS
  have hS0 : 0 ≤ S := sum_nonneg fun w _ => Real.rpow_nonneg (hG w) _
  set r : ℝ := q / p with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hp]; linarith
  have hr0 : 0 < r := by linarith
  -- the mixed norm
  have hmix : ∑ j, (∑ n', H j n' ^ p) ^ r ≤ C₁ * S ^ r := by
    have hmk := minkowski_sum univ univ (fun n' j => H j n' ^ p)
      (fun n' j => Real.rpow_nonneg (hH0 j n') _) hr1
    have hinner : ∀ n', (∑ j, (H j n' ^ p) ^ r) ^ (1 / r) ≤
        C₁ ^ (1 / r) * ∑ j', G (j', n') ^ p := by
      intro n'
      have e : ∑ j, (H j n' ^ p) ^ r = ∑ j, (∑ j', k₁ j j' * G (j', n')) ^ q :=
        sum_congr rfl fun j _ => by
          rw [← Real.rpow_mul (hH0 j n'), hr, mul_div_cancel₀ _ hp.ne']
      rw [e]
      have h := h₁ (fun j' => G (j', n')) (fun j' => hG _)
      have h' := Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg
        (sum_nonneg fun j' _ => mul_nonneg (hk₁ _ _) (hG _)) _) h (by positivity : 0 ≤ 1 / r)
      refine h'.trans_eq ?_
      rw [Real.mul_rpow hC₁ (Real.rpow_nonneg (sum_nonneg fun j' _ =>
        Real.rpow_nonneg (hG _) _) _), ← Real.rpow_mul (sum_nonneg fun j' _ =>
          Real.rpow_nonneg (hG _) _), mul_one_div_cancel hr0.ne', Real.rpow_one]
    have hsum : ∑ n', C₁ ^ (1 / r) * ∑ j', G (j', n') ^ p = C₁ ^ (1 / r) * S := by
      rw [← mul_sum, hS, Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : (∑ j, (∑ n', H j n' ^ p) ^ r) ^ (1 / r) ≤ C₁ ^ (1 / r) * S :=
      hmk.trans ((sum_le_sum fun n' _ => hinner n').trans_eq hsum)
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg
      (sum_nonneg fun n' _ => Real.rpow_nonneg (hH0 j n') _) _) _) h2 hr0.le
    rw [one_div, Real.rpow_inv_rpow (sum_nonneg fun j _ => Real.rpow_nonneg
      (sum_nonneg fun n' _ => Real.rpow_nonneg (hH0 j n') _) _) hr0.ne',
      Real.mul_rpow (Real.rpow_nonneg hC₁ _) hS0, Real.rpow_inv_rpow hC₁ hr0.ne'] at h3
    exact h3
  calc _ = ∑ j, ∑ n, (∑ n', k₂ n n' * H j n') ^ q := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun j _ => sum_congr rfl fun n _ => by rw [e1]
    _ ≤ ∑ j, C₂ * (∑ n', H j n' ^ p) ^ r := sum_le_sum fun j _ => h₂ (H j) (hH0 j)
    _ = C₂ * ∑ j, (∑ n', H j n' ^ p) ^ r := by rw [mul_sum]
    _ ≤ C₂ * (C₁ * S ^ r) := mul_le_mul_of_nonneg_left hmix hC₂
    _ = _ := by ring

/-! ### The crossing coordinates `j = x₁ + x₂`, `n = x₁ − x₂` -/

section Cross

variable {L : ℕ} [NeZero L]

/-- The doubling map `s ↦ 2s` of `ℤ/L` is at most two-to-one: `Σ_s f(2s) ≤ 2 Σ_j f(j)`. -/
private lemma sum_double_le (f : ZMod L → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ s : ZMod L, f (s + s) ≤ 2 * ∑ j, f j := by
  classical
  rw [sum_zmod_eq_range]
  have e : ∀ k : ℕ, f ((k : ZMod L) + (k : ZMod L)) = f ((2 * k : ℕ) : ZMod L) := fun k => by
    congr 1; push_cast; ring
  simp only [e]
  rw [← sum_filter_add_sum_filter_not (range L) (fun k => 2 * k < L)]
  have hsub : ∀ A : Finset ℕ, Set.InjOn (fun k : ℕ => ((2 * k : ℕ) : ZMod L)) A →
      ∑ k ∈ A, f ((2 * k : ℕ) : ZMod L) ≤ ∑ j, f j := by
    intro A hA
    rw [← sum_image hA]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j
  have h1 := hsub (filter (fun k => 2 * k < L) (range L)) (by
    intro k hk k' hk' h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk hk'
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ L).1 h
    rw [Nat.mod_eq_of_lt hk.2, Nat.mod_eq_of_lt hk'.2] at h'
    omega)
  have h2 := hsub (filter (fun k => ¬ 2 * k < L) (range L)) (by
    intro k hk k' hk' h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk hk'
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ L).1 h
    rw [Nat.mod_eq_sub_mod (show 2 * k ≥ L by omega), Nat.mod_eq_sub_mod (show 2 * k' ≥ L by omega),
      Nat.mod_eq_of_lt (show 2 * k - L < L by omega),
      Nat.mod_eq_of_lt (show 2 * k' - L < L by omega)] at h'
    omega)
  linarith

/-- The map `x ↦ (j(x), n(x)) = (x₁ + x₂, x₁ − x₂)` of `Site L` is at most two-to-one. -/
lemma hls_sum_cross_le (h : ZMod L × ZMod L → ℝ) (hh : ∀ w, 0 ≤ h w) :
    ∑ x : Site L, h (x.1 + x.2, x.1 - x.2) ≤ 2 * ∑ w, h w := by
  rw [Fintype.sum_prod_type]
  have e : ∀ s : ZMod L, ∑ t : ZMod L, h (s + t, s - t) = ∑ n : ZMod L, h (s + s - n, n) :=
    fun s => by
      rw [← Fintype.sum_equiv (Equiv.subLeft s) (fun n => h (s + (s - n), s - (s - n)))
        (fun t => h (s + t, s - t)) (fun n => rfl)]
      exact sum_congr rfl fun n _ => by congr 2 <;> abel
  simp only [e]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ n : ZMod L, 2 * ∑ j : ZMod L, h (j - n, n) :=
        sum_le_sum fun n _ => by
          have := sum_double_le (fun j => h (j - n, n)) (fun j => hh _)
          simpa only [add_sub_assoc] using this
    _ = 2 * ∑ w, h w := by
        rw [← mul_sum, Fintype.sum_prod_type_right]
        congr 1
        refine sum_congr rfl fun n _ => ?_
        have := sum_shift (fun j => h (j, n)) (-n)
        simpa only [neg_add_eq_sub] using this

/-- The crossing coordinates `(j(x), n(x)) = (x₁ + x₂, x₁ − x₂)` of a site, §12.2. -/
abbrev hls_crossPt (x : Site L) : ZMod L × ZMod L := (x.1 + x.2, x.1 - x.2)

/-- Every fibre of `x ↦ (j(x), n(x))` has at most two points. -/
lemma hls_card_cross_fibre (w : ZMod L × ZMod L) :
    (#(univ.filter fun x : Site L => hls_crossPt x = w) : ℝ) ≤ 2 := by
  classical
  have h := hls_sum_cross_le (fun w' => if w' = w then (1 : ℝ) else 0)
    (fun w' => by split_ifs <;> norm_num)
  simp only [sum_ite_eq', mem_univ, ite_true, mul_one] at h
  rw [← sum_boole]
  exact h

/-- The push-forward `G(w) = Σ_{(j(x), n(x)) = w} F(x)` has `Σ G^p ≤ 2^{p−1} Σ F^p`. -/
lemma hls_sum_push_rpow_le (F : Site L → ℝ) (hF : ∀ x, 0 ≤ F x) {p : ℝ} (hp : 1 ≤ p) :
    ∑ w : ZMod L × ZMod L, (∑ x ∈ univ.filter (fun x : Site L => hls_crossPt x = w), F x) ^ p ≤
      2 ^ (p - 1) * ∑ x, F x ^ p := by
  classical
  calc _ ≤ ∑ w : ZMod L × ZMod L, 2 ^ (p - 1) *
        ∑ x ∈ univ.filter (fun x : Site L => hls_crossPt x = w), F x ^ p := by
        refine sum_le_sum fun w _ => ?_
        refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hp (fun x _ => hF x)).trans ?_
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (hls_card_cross_fibre w) (by linarith))
          (sum_nonneg fun x _ => Real.rpow_nonneg (hF x) _)
    _ = _ := by rw [← mul_sum, sum_fiberwise]

/-- A kernel that depends on the coordinates `(j, n)` acts through the push-forward. -/
lemma hls_sum_cross_push (k : ZMod L × ZMod L → ℝ) (F : Site L → ℝ) :
    ∑ y : Site L, k (hls_crossPt y) * F y =
      ∑ w : ZMod L × ZMod L,
        k w * ∑ y ∈ univ.filter (fun y : Site L => hls_crossPt y = w), F y := by
  classical
  rw [← sum_fiberwise univ hls_crossPt]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]

end Cross

/-- The two-dimensional bound of the product kernel `ρ(x, y)^{−a} = ⟨j(x − y)⟩^{−a}⟨n(x − y)⟩^{−a}`,
`a = 1 + 1/q − 1/p`, in counting measure, uniformly in `L`. -/
private lemma cross_hls {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq2 : p / (p - 1) ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (F : Site L → ℝ), (∀ y, 0 ≤ F y) →
      ∑ x : Site L, (∑ y, crossWeight L x y ^ (-(1 + 1 / q - 1 / p)) * F y) ^ q ≤
        C * (∑ y, F y ^ p) ^ (q / p) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hls_cyc hp hpq hq2
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨2 * (C₁ * C₁ * (2 ^ (p - 1)) ^ (q / p)), by positivity, fun L _ F hF => ?_⟩
  classical
  set a : ℝ := 1 + 1 / q - 1 / p with ha
  set k : ZMod L → ZMod L → ℝ := fun J J' => (1 + (cyclicDist J J' : ℝ)) ^ (-a) with hk
  have hk0 : ∀ J J', 0 ≤ k J J' := fun J J' => Real.rpow_nonneg (by positivity) _
  set G : ZMod L × ZMod L → ℝ := fun w =>
    ∑ y ∈ univ.filter (fun y : Site L => hls_crossPt y = w), F y with hG
  have hG0 : ∀ w, 0 ≤ G w := fun w => sum_nonneg fun y _ => hF y
  set TG : ZMod L × ZMod L → ℝ := fun w =>
    ∑ w' : ZMod L × ZMod L, k w.1 w'.1 * k w.2 w'.2 * G w' with hTG
  have hTG0 : ∀ w, 0 ≤ TG w := fun w =>
    sum_nonneg fun w' _ => mul_nonneg (mul_nonneg (hk0 _ _) (hk0 _ _)) (hG0 _)
  have hten := hls_tensor k k hk0 hp0 hpq.le hC₁ hC₁ (h₁ L) (h₁ L) G hG0
  have hpt : ∀ x : Site L, ∑ y, crossWeight L x y ^ (-a) * F y = TG (hls_crossPt x) := by
    intro x
    have e : ∀ y : Site L, crossWeight L x y ^ (-a) =
        (fun w : ZMod L × ZMod L => k (hls_crossPt x).1 w.1 * k (hls_crossPt x).2 w.2)
          (hls_crossPt y) :=
      fun y => by
        simp only [crossWeight, hk]
        exact Real.mul_rpow (by positivity) (by positivity)
    simp only [e]
    rw [hls_sum_cross_push (fun w => k (hls_crossPt x).1 w.1 * k (hls_crossPt x).2 w.2) F]
  simp only [hpt]
  calc _ ≤ 2 * ∑ w, TG w ^ q :=
        hls_sum_cross_le (fun w => TG w ^ q) (fun w => Real.rpow_nonneg (hTG0 w) _)
    _ ≤ 2 * (C₁ * C₁ * (∑ w, G w ^ p) ^ (q / p)) := mul_le_mul_of_nonneg_left hten (by norm_num)
    _ ≤ 2 * (C₁ * C₁ * (2 ^ (p - 1) * ∑ y, F y ^ p) ^ (q / p)) := by
        gcongr
        · exact sum_nonneg fun w _ => Real.rpow_nonneg (hG0 w) _
        · exact hls_sum_push_rpow_le F hF hp.le
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (sum_nonneg fun y _ => Real.rpow_nonneg (hF y) _)]
        ring

/-! ### From counting bounds to bounds in `μ` -/

section Mu

variable {L : ℕ} [NeZero L]

/-- `MuBounded` is monotone in the constant. -/
lemma hls_muBounded_mono {η p q C C' : ℝ} {K : Matrix (Site L) (Site L) ℂ} (hη : 0 ≤ η)
    (h : MuBounded L η p q C K) (hC : C ≤ C') : MuBounded L η p q C' K := fun f =>
  (h f).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg
    (mul_nonneg hη (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- If `|K(x, y)| ≤ c k(x, y)` and `k` maps `ℓ^p → ℓ^q` in counting measure (in `q`-th powers,
constant `D`), then `K` maps `L^p(μ) → L^q(μ)` with constant `c η^{1 + 1/q − 1/p} D^{1/q}`. -/
lemma hls_muBounded_of_count {p q η c D : ℝ} (hp : 0 < p) (hq : 0 < q) (hη : 0 < η)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (K : Matrix (Site L) (Site L) ℂ) (k : Site L → Site L → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (hKk : ∀ x y, ‖K x y‖ ≤ c * k x y)
    (hbd : ∀ F : Site L → ℝ, (∀ y, 0 ≤ F y) →
      ∑ x, (∑ y, k x y * F y) ^ q ≤ D * (∑ y, F y ^ p) ^ (q / p)) :
    MuBounded L η p q (c * η ^ (1 + 1 / q - 1 / p) * D ^ (1 / q)) K := by
  intro f
  set F : Site L → ℝ := fun y => ‖f y‖ with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => norm_nonneg _
  set S : ℝ := ∑ y, F y ^ p with hS
  have hS0 : 0 ≤ S := sum_nonneg fun y _ => Real.rpow_nonneg (hF0 y) _
  set T : Site L → ℝ := fun x => ∑ y, k x y * F y with hT
  have hT0 : ∀ x, 0 ≤ T x := fun x => sum_nonneg fun y _ => mul_nonneg (hk x y) (hF0 y)
  have hpt : ∀ x, ‖muApply L η K f x‖ ≤ η * c * T x := by
    intro x
    simp only [muApply]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    refine (norm_sum_le _ _).trans ?_
    rw [hT, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKk x y) (norm_nonneg _)
  have hmuf : muNorm L η p f = η ^ (1 / p) * S ^ (1 / p) := by
    rw [muNorm, Real.mul_rpow hη.le hS0]
  have hbdT := hbd F hF0
  have e1 : (S ^ (q / p)) ^ (1 / q) = S ^ (1 / p) := by
    rw [← Real.rpow_mul hS0]; congr 1; field_simp
  have e2 : ((η * c) ^ q) ^ (1 / q) = η * c := by
    rw [one_div, Real.rpow_rpow_inv (by positivity) hq.ne']
  have e3 : η ^ (1 + 1 / q - 1 / p) * η ^ (1 / p) = η * η ^ (1 / q) := by
    rw [← Real.rpow_add hη, show 1 + 1 / q - 1 / p + 1 / p = 1 + 1 / q by ring,
      Real.rpow_add hη, Real.rpow_one]
  calc muNorm L η q (muApply L η K f) = (η * ∑ x, ‖muApply L η K f x‖ ^ q) ^ (1 / q) := rfl
    _ ≤ (η * ∑ x, (η * c * T x) ^ q) ^ (1 / q) := by
        gcongr with x
        exact hpt x
    _ = (η * ((η * c) ^ q * ∑ x, T x ^ q)) ^ (1 / q) := by
        congr 2
        rw [mul_sum]
        exact sum_congr rfl fun x _ => Real.mul_rpow (by positivity) (hT0 x)
    _ ≤ (η * ((η * c) ^ q * (D * S ^ (q / p)))) ^ (1 / q) :=
        Real.rpow_le_rpow (mul_nonneg hη.le (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (sum_nonneg fun x _ => Real.rpow_nonneg (hT0 x) _)))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbdT
            (Real.rpow_nonneg (by positivity) _)) hη.le) (by positivity)
    _ = η ^ (1 / q) * ((η * c) * (D ^ (1 / q) * S ^ (1 / p))) := by
        rw [Real.mul_rpow hη.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hD (by positivity), e1, e2]
    _ = c * (η ^ (1 + 1 / q - 1 / p) * η ^ (1 / p)) * D ^ (1 / q) * S ^ (1 / p) := by
        rw [e3]; ring
    _ = _ := by rw [hmuf]; ring

/-- A kernel dominated by `B (η ρ(x, y))^{−a}`, `a = 1 + 1/q − 1/p`, maps `L^p(μ) → L^q(μ)`
with constant `B C`, `C` depending only on `p, q`. -/
private lemma muBounded_of_le {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq2 : p / (p - 1) ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (η B : ℝ), 0 < η → 0 ≤ B →
      ∀ K : Matrix (Site L) (Site L) ℂ,
        (∀ x y, ‖K x y‖ ≤ B * (η * crossWeight L x y) ^ (-(1 + 1 / q - 1 / p))) →
        MuBounded L η p q (B * C) K := by
  obtain ⟨D, hD, hbd⟩ := cross_hls hp hpq hq2
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨D ^ (1 / q) + 1, by positivity, fun L _ η B hη hB K hK => ?_⟩
  set a : ℝ := 1 + 1 / q - 1 / p with ha
  have hKk : ∀ x y, ‖K x y‖ ≤ (B * η ^ (-a)) * crossWeight L x y ^ (-a) := fun x y => by
    refine (hK x y).trans_eq ?_
    rw [Real.mul_rpow hη.le (by unfold crossWeight; positivity)]; ring
  have h := hls_muBounded_of_count hp0 hq0 hη (by positivity) hD K (fun x y => crossWeight L x y ^ (-a))
    (fun x y => Real.rpow_nonneg (by unfold crossWeight; positivity) _) hKk (hbd L)
  refine hls_muBounded_mono hη.le h ?_
  have e : B * η ^ (-a) * η ^ (1 + 1 / q - 1 / p) = B := by
    rw [mul_assoc, ← Real.rpow_add hη, ha, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hB

end Mu


/-! ### Convolutions of powers and the weighted bound -/

section Weighted

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private lemma cyc_comm (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist; exact min_comm _ _

/-- The cyclic distance as the absolute value of the least residue. -/
private lemma cyc_eq_natAbs (x y : ZMod L) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private lemma cyc_triangle (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [cyc_eq_natAbs, cyc_eq_natAbs, cyc_eq_natAbs, show a - c = (a - b) + (b - c) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- `crossWeight` is symmetric. -/
private lemma crossWeight_comm (x y : Site L) : crossWeight L x y = crossWeight L y x := by
  unfold crossWeight; rw [cyc_comm (x.1 + x.2), cyc_comm (x.1 - x.2)]

/-- A sum of a function of the cyclic distance to `c` is at most twice the sum over the
representatives. -/
private lemma sum_cyc_le (Ψ : ℕ → ℝ) (hΨ : ∀ k, 0 ≤ Ψ k) (c : ZMod L) :
    ∑ j : ZMod L, Ψ (cyclicDist j c) ≤ 2 * ∑ k ∈ range L, Ψ k := by
  have hpt : ∀ j : ZMod L, Ψ (cyclicDist j c) ≤ Ψ (j - c).val + Ψ (c - j).val := fun j => by
    unfold cyclicDist
    rcases min_choice (j - c).val (c - j).val with h | h <;> rw [h] <;>
      linarith [hΨ (j - c).val, hΨ (c - j).val]
  have e1 : ∑ j : ZMod L, Ψ (j - c).val = ∑ k ∈ range L, Ψ k := by
    rw [← sum_shift (fun j : ZMod L => Ψ (j - c).val) c, ← sum_zmod_val]
    exact sum_congr rfl fun i _ => by simp
  have e2 : ∑ j : ZMod L, Ψ (c - j).val = ∑ k ∈ range L, Ψ k := by
    rw [← Fintype.sum_equiv (Equiv.subLeft c) (fun i => Ψ (c - (c - i)).val)
      (fun j => Ψ (c - j).val) (fun _ => rfl), ← sum_zmod_val]
    exact sum_congr rfl fun i _ => by simp
  calc _ ≤ ∑ j : ZMod L, (Ψ (j - c).val + Ψ (c - j).val) := sum_le_sum fun j _ => hpt j
    _ = _ := by rw [sum_add_distrib, e1, e2]; ring

/-- The one-cycle convolution of two powers:
`Σ_j ⟨J − j⟩^{−α} ⟨j − c⟩^{−β} ≤ C ⟨J − c⟩^{1−α−β}` for `0 < α, β < 1 < α + β`,
uniformly in `L`. -/
lemma hls_conv_pow {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hαβ : 1 < α + β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (J c : ZMod L),
      ∑ j, (1 + (cyclicDist J j : ℝ)) ^ (-α) * (1 + (cyclicDist j c : ℝ)) ^ (-β) ≤
        C * (1 + (cyclicDist J c : ℝ)) ^ (1 - α - β) := by
  set γ : ℝ := α + β with hγ
  have hγ2 : γ ≤ 2 := by linarith
  refine ⟨2 ^ (α + 1) / (1 - β) + 2 ^ (β + 1) / (1 - α) + 3 ^ α * 2 * 2 ^ (γ - 1) / (γ - 1),
    by have : 0 < 1 - β := by linarith
       have : 0 < 1 - α := by linarith
       have : 0 < γ - 1 := by linarith
       positivity, fun L _ J c => ?_⟩
  set D : ℕ := cyclicDist J c with hD
  set R : ℕ := D / 2 with hR
  set X : ℝ := 1 + (D : ℝ) with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hX0 : 0 < X := by linarith
  have hRX : ((R : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; have : R ≤ D := Nat.div_le_self D 2
    have : (R : ℝ) ≤ D := by exact_mod_cast this
    linarith
  have hRX2 : X / 2 ≤ ((R : ℕ) : ℝ) + 1 := by
    rw [hX]; have : D ≤ 2 * R + 1 := by omega
    have : (D : ℝ) ≤ 2 * R + 1 := by exact_mod_cast this
    linarith
  -- the three pieces
  set A : ZMod L → ℝ := fun j => if cyclicDist j c ≤ R then
    2 ^ α * X ^ (-α) * ((cyclicDist j c : ℝ) + 1) ^ (-β) else 0 with hA
  set B : ZMod L → ℝ := fun j => if cyclicDist j J ≤ R then
    2 ^ β * X ^ (-β) * ((cyclicDist j J : ℝ) + 1) ^ (-α) else 0 with hB
  set E : ZMod L → ℝ := fun j => if R < cyclicDist j c then
    3 ^ α * ((cyclicDist j c : ℝ) + 1) ^ (-γ) else 0 with hE
  have hA0 : ∀ j, 0 ≤ A j := fun j => by
    simp only [hA]; split_ifs <;> positivity
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    simp only [hB]; split_ifs <;> positivity
  have hE0 : ∀ j, 0 ≤ E j := fun j => by
    simp only [hE]; split_ifs <;> positivity
  -- `(1 + d)^{−α} ≤ 2^α X^{−α}` when `2 d ≥ D`
  have hfar : ∀ (d : ℕ) (δ : ℝ), 0 ≤ δ → D ≤ 2 * d →
      (1 + (d : ℝ)) ^ (-δ) ≤ 2 ^ δ * X ^ (-δ) := by
    intro d δ hδ hd
    have h1 : X / 2 ≤ 1 + (d : ℝ) := by
      rw [hX]; have : (D : ℝ) ≤ 2 * d := by exact_mod_cast hd
      linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans_eq ?_
    rw [Real.div_rpow hX0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hpt : ∀ j : ZMod L, (1 + (cyclicDist J j : ℝ)) ^ (-α) * (1 + (cyclicDist j c : ℝ)) ^ (-β)
      ≤ A j + B j + E j := by
    intro j
    set d₁ : ℕ := cyclicDist J j with hd₁
    set d₂ : ℕ := cyclicDist j c with hd₂
    have htri : D ≤ d₁ + d₂ := cyc_triangle J j c
    have htri' : d₂ ≤ d₁ + D := by
      have := cyc_triangle j J c; rw [cyc_comm j J] at this; exact this
    have hd₁' : cyclicDist j J = d₁ := cyc_comm j J
    have hp1 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + d₁) (-α)
    have hp2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + d₂) (-β)
    by_cases h2 : d₂ ≤ R
    · have hAj : A j = 2 ^ α * X ^ (-α) * ((d₂ : ℝ) + 1) ^ (-β) := by
        simp only [hA, ← hd₂, h2, ite_true]
      have := hfar d₁ α hα.le (by omega)
      have hc : (1 + (d₁ : ℝ)) ^ (-α) * (1 + (d₂ : ℝ)) ^ (-β) ≤ A j := by
        rw [hAj, add_comm (d₂ : ℝ) 1]
        exact mul_le_mul_of_nonneg_right this hp2
      linarith [hB0 j, hE0 j]
    by_cases h1 : d₁ ≤ R
    · have hBj : B j = 2 ^ β * X ^ (-β) * ((d₁ : ℝ) + 1) ^ (-α) := by
        simp only [hB, hd₁', h1, ite_true]
      have := hfar d₂ β hβ.le (by omega)
      have hc : (1 + (d₁ : ℝ)) ^ (-α) * (1 + (d₂ : ℝ)) ^ (-β) ≤ B j := by
        rw [hBj, add_comm (d₁ : ℝ) 1, mul_comm]
        exact mul_le_mul_of_nonneg_right this hp1
      linarith [hA0 j, hE0 j]
    · have hEj : E j = 3 ^ α * ((d₂ : ℝ) + 1) ^ (-γ) := by
        simp only [hE, ← hd₂, lt_of_not_ge h2, ite_true]
      have h3 : (1 + (d₂ : ℝ)) / 3 ≤ 1 + (d₁ : ℝ) := by
        have : d₂ ≤ 3 * d₁ := by omega
        have : (d₂ : ℝ) ≤ 3 * d₁ := by exact_mod_cast this
        linarith
      have h4 : (1 + (d₁ : ℝ)) ^ (-α) ≤ 3 ^ α * (1 + (d₂ : ℝ)) ^ (-α) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)).trans_eq ?_
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp
      have hc : (1 + (d₁ : ℝ)) ^ (-α) * (1 + (d₂ : ℝ)) ^ (-β) ≤ E j := by
        rw [hEj, add_comm (d₂ : ℝ) 1, hγ, neg_add, Real.rpow_add (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 hp2
      linarith [hA0 j, hB0 j]
  -- the three sums
  have hsA : ∑ j, A j ≤ 2 ^ (α + 1) / (1 - β) * X ^ (-α) * X ^ (1 - β) := by
    have h := sum_cyc_le (fun k => if k ≤ R then 2 ^ α * X ^ (-α) * ((k : ℝ) + 1) ^ (-β) else 0)
      (fun k => by split_ifs <;> positivity) c
    refine h.trans ?_
    rw [← sum_filter]
    have h2 : ∑ k ∈ filter (fun k => k ≤ R) (range L), 2 ^ α * X ^ (-α) * ((k : ℝ) + 1) ^ (-β) ≤
        ∑ k ∈ range (R + 1), 2 ^ α * X ^ (-α) * ((k : ℝ) + 1) ^ (-β) :=
      sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [mem_filter] at hk; exact mem_range.2 (by omega)) (fun k _ _ => by positivity)
    have h3 := sum_rpow_neg_le hβ.le hβ1 (R + 1)
    have h4 : ((R + 1 : ℕ) : ℝ) ^ (1 - β) ≤ X ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) (by push_cast; exact hRX) (by linarith)
    calc _ ≤ 2 * ∑ k ∈ range (R + 1), 2 ^ α * X ^ (-α) * ((k : ℝ) + 1) ^ (-β) := by linarith
      _ = 2 * (2 ^ α * X ^ (-α) * ∑ k ∈ range (R + 1), ((k : ℝ) + 1) ^ (-β)) := by
          simp only [mul_sum]
      _ ≤ 2 * (2 ^ α * X ^ (-α) * (X ^ (1 - β) / (1 - β))) := by
          gcongr
          exact h3.trans (div_le_div_of_nonneg_right h4 (by linarith))
      _ = _ := by rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hsB : ∑ j, B j ≤ 2 ^ (β + 1) / (1 - α) * X ^ (-β) * X ^ (1 - α) := by
    have h := sum_cyc_le (fun k => if k ≤ R then 2 ^ β * X ^ (-β) * ((k : ℝ) + 1) ^ (-α) else 0)
      (fun k => by split_ifs <;> positivity) J
    refine h.trans ?_
    rw [← sum_filter]
    have h2 : ∑ k ∈ filter (fun k => k ≤ R) (range L), 2 ^ β * X ^ (-β) * ((k : ℝ) + 1) ^ (-α) ≤
        ∑ k ∈ range (R + 1), 2 ^ β * X ^ (-β) * ((k : ℝ) + 1) ^ (-α) :=
      sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [mem_filter] at hk; exact mem_range.2 (by omega)) (fun k _ _ => by positivity)
    have h3 := sum_rpow_neg_le hα.le hα1 (R + 1)
    have h4 : ((R + 1 : ℕ) : ℝ) ^ (1 - α) ≤ X ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) (by push_cast; exact hRX) (by linarith)
    calc _ ≤ 2 * ∑ k ∈ range (R + 1), 2 ^ β * X ^ (-β) * ((k : ℝ) + 1) ^ (-α) := by linarith
      _ = 2 * (2 ^ β * X ^ (-β) * ∑ k ∈ range (R + 1), ((k : ℝ) + 1) ^ (-α)) := by
          simp only [mul_sum]
      _ ≤ 2 * (2 ^ β * X ^ (-β) * (X ^ (1 - α) / (1 - α))) := by
          gcongr
          exact h3.trans (div_le_div_of_nonneg_right h4 (by linarith))
      _ = _ := by rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hsE : ∑ j, E j ≤ 3 ^ α * 2 * 2 ^ (γ - 1) / (γ - 1) * X ^ (1 - γ) := by
    have h := sum_cyc_le (fun k => if R < k then 3 ^ α * ((k : ℝ) + 1) ^ (-γ) else 0)
      (fun k => by split_ifs <;> positivity) c
    refine h.trans ?_
    rw [← sum_filter]
    have hfil : filter (fun k => R < k) (range L) = Ico (R + 1) L := by
      ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hfil, ← mul_sum]
    have h3 := sum_Ico_rpow_neg_le (by linarith : 1 < γ) hγ2 (by omega : 1 ≤ R + 1) L
    have h4 : ((R + 1 : ℕ) : ℝ) ^ (1 - γ) ≤ (X / 2) ^ (1 - γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; exact hRX2) (by linarith)
    have h5 : (X / 2) ^ (1 - γ) = 2 ^ (γ - 1) * X ^ (1 - γ) := by
      rw [Real.div_rpow hX0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_sub]; ring
    calc _ ≤ 2 * (3 ^ α * (((R + 1 : ℕ) : ℝ) ^ (1 - γ) / (γ - 1))) := by
          gcongr
      _ ≤ 2 * (3 ^ α * ((X / 2) ^ (1 - γ) / (γ - 1))) := by
          gcongr
      _ = _ := by rw [h5]; ring
  have hXa : X ^ (-α) * X ^ (1 - β) = X ^ (1 - α - β) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hXb : X ^ (-β) * X ^ (1 - α) = X ^ (1 - α - β) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hXg : X ^ (1 - γ) = X ^ (1 - α - β) := by rw [hγ]; ring_nf
  calc _ ≤ ∑ j, (A j + B j + E j) := sum_le_sum fun j _ => hpt j
    _ = (∑ j, A j) + (∑ j, B j) + ∑ j, E j := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ 2 ^ (α + 1) / (1 - β) * X ^ (-α) * X ^ (1 - β) +
        2 ^ (β + 1) / (1 - α) * X ^ (-β) * X ^ (1 - α) +
        3 ^ α * 2 * 2 ^ (γ - 1) / (γ - 1) * X ^ (1 - γ) := by linarith
    _ = _ := by
        rw [mul_assoc, hXa, mul_assoc, hXb, hXg]; ring

/-- The two-dimensional convolution of two powers of `ρ`:
`Σ_y ρ(x, y)^{−α} ρ(y, u)^{−β} ≤ C ρ(x, u)^{1−α−β}` for `0 < α, β < 1 < α + β`. -/
private lemma conv2d {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hαβ : 1 < α + β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (x u : Site L),
      ∑ y, crossWeight L x y ^ (-α) * crossWeight L y u ^ (-β) ≤
        C * crossWeight L x u ^ (1 - α - β) := by
  obtain ⟨C, hC, h⟩ := hls_conv_pow hα hα1 hβ hβ1 hαβ
  refine ⟨2 * (C * C), by positivity, fun L _ x u => ?_⟩
  set k : ℝ → ZMod L → ZMod L → ℝ := fun δ a b => (1 + (cyclicDist a b : ℝ)) ^ (-δ) with hk
  have hk0 : ∀ δ a b, 0 ≤ k δ a b := fun δ a b => Real.rpow_nonneg (by positivity) _
  have hcw : ∀ (δ : ℝ) (y z : Site L), crossWeight L y z ^ (-δ) =
      k δ (hls_crossPt y).1 (hls_crossPt z).1 * k δ (hls_crossPt y).2 (hls_crossPt z).2 :=
        fun δ y z => by
    simp only [crossWeight, hk]
    exact Real.mul_rpow (by positivity) (by positivity)
  set H : ZMod L × ZMod L → ℝ := fun w => k α (hls_crossPt x).1 w.1 * k α (hls_crossPt x).2 w.2 *
    (k β w.1 (hls_crossPt u).1 * k β w.2 (hls_crossPt u).2) with hH
  have hH0 : ∀ w, 0 ≤ H w := fun w => mul_nonneg (mul_nonneg (hk0 _ _ _) (hk0 _ _ _))
    (mul_nonneg (hk0 _ _ _) (hk0 _ _ _))
  have e : ∀ y : Site L, crossWeight L x y ^ (-α) * crossWeight L y u ^ (-β) =
      H (y.1 + y.2, y.1 - y.2) := fun y => by
    rw [hcw α x y, hcw β y u]
  rw [sum_congr rfl fun y _ => e y]
  refine (hls_sum_cross_le H hH0).trans ?_
  have hfac : ∑ w : ZMod L × ZMod L, k α (hls_crossPt x).1 w.1 * k α (hls_crossPt x).2 w.2 *
      (k β w.1 (hls_crossPt u).1 * k β w.2 (hls_crossPt u).2) =
      (∑ a, k α (hls_crossPt x).1 a * k β a (hls_crossPt u).1) *
        (∑ b, k α (hls_crossPt x).2 b * k β b (hls_crossPt u).2) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [hfac]
  have h1 := h L (hls_crossPt x).1 (hls_crossPt u).1
  have h2 := h L (hls_crossPt x).2 (hls_crossPt u).2
  have hcwx : crossWeight L x u ^ (1 - α - β) =
      (1 + (cyclicDist (hls_crossPt x).1 (hls_crossPt u).1 : ℝ)) ^ (1 - α - β) *
        (1 + (cyclicDist (hls_crossPt x).2 (hls_crossPt u).2 : ℝ)) ^ (1 - α - β) := by
    simp only [crossWeight]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [hcwx]
  calc _ ≤ 2 * ((C * (1 + (cyclicDist (hls_crossPt x).1 (hls_crossPt u).1 : ℝ)) ^ (1 - α - β)) *
        (C * (1 + (cyclicDist (hls_crossPt x).2 (hls_crossPt u).2 : ℝ)) ^ (1 - α - β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
          (sum_nonneg fun a _ => mul_nonneg (hk0 _ _ _) (hk0 _ _ _)) (by positivity))
          (by norm_num)
    _ = _ := by ring

/-- The Schur–Hölder test for `ℓ² → ℓ⁴`: with `Σ_y k^{3/2} h₁² ≤ A h₂²` and
`Σ_x k h₂⁴ ≤ B h₁⁴`, `Σ_x (Σ_y k F)⁴ ≤ A² B (Σ F²)²`. -/
private lemma schur24 {X : Type*} [Fintype X] (k : X → X → ℝ) (hk : ∀ x y, 0 ≤ k x y)
    (h₁ h₂ : X → ℝ) (h₁pos : ∀ y, 0 < h₁ y) {A B : ℝ} (hB : 0 ≤ B)
    (c1 : ∀ x, ∑ y, k x y ^ (3 / 2 : ℝ) * h₁ y ^ 2 ≤ A * h₂ x ^ 2)
    (c2 : ∀ y, ∑ x, k x y * h₂ x ^ 4 ≤ B * h₁ y ^ 4) (F : X → ℝ) :
    ∑ x, (∑ y, k x y * F y) ^ 4 ≤ A ^ 2 * B * (∑ y, F y ^ 2) ^ 2 := by
  set P : X → ℝ := fun x => ∑ y, k x y ^ (1 / 2 : ℝ) * (h₁ y ^ 2)⁻¹ * F y ^ 2 with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => sum_nonneg fun y _ => by
    have := h₁pos y; have := hk x y; positivity
  have hcs : ∀ x, (∑ y, k x y * F y) ^ 2 ≤ A * h₂ x ^ 2 * P x := by
    intro x
    have h := sum_mul_sq_le_sq_mul_sq univ (fun y => k x y ^ (3 / 4 : ℝ) * h₁ y)
      (fun y => k x y ^ (1 / 4 : ℝ) * (h₁ y)⁻¹ * F y)
    have e1 : ∀ y, k x y ^ (3 / 4 : ℝ) * h₁ y * (k x y ^ (1 / 4 : ℝ) * (h₁ y)⁻¹ * F y) =
        k x y * F y := fun y => by
      have h1 : k x y ^ (3 / 4 : ℝ) * k x y ^ (1 / 4 : ℝ) = k x y := by
        rw [← Real.rpow_add' (hk x y) (by norm_num)]; norm_num
      have h2 : h₁ y * (h₁ y)⁻¹ = 1 := mul_inv_cancel₀ (h₁pos y).ne'
      calc _ = (k x y ^ (3 / 4 : ℝ) * k x y ^ (1 / 4 : ℝ)) * (h₁ y * (h₁ y)⁻¹) * F y := by ring
        _ = _ := by rw [h1, h2, mul_one]
    have e2 : ∀ y, (k x y ^ (3 / 4 : ℝ) * h₁ y) ^ 2 = k x y ^ (3 / 2 : ℝ) * h₁ y ^ 2 := fun y => by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hk x y)]; norm_num
    have e3 : ∀ y, (k x y ^ (1 / 4 : ℝ) * (h₁ y)⁻¹ * F y) ^ 2 =
        k x y ^ (1 / 2 : ℝ) * (h₁ y ^ 2)⁻¹ * F y ^ 2 := fun y => by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hk x y), inv_pow]; norm_num
    simp only [e1, e2, e3] at h
    exact h.trans (mul_le_mul_of_nonneg_right (c1 x) (hP0 x))
  have hfour : ∀ x, (∑ y, k x y * F y) ^ 4 ≤ A ^ 2 * (∑ y, h₂ x ^ 2 * (k x y ^ (1 / 2 : ℝ) *
      (h₁ y ^ 2)⁻¹ * F y ^ 2)) ^ 2 := by
    intro x
    have h := pow_le_pow_left₀ (sq_nonneg _) (hcs x) 2
    rw [← pow_mul] at h
    refine h.trans_eq ?_
    rw [← mul_sum]; ring
  set c : X → X → ℝ := fun x y => h₂ x ^ 2 * (k x y ^ (1 / 2 : ℝ) * (h₁ y ^ 2)⁻¹ * F y ^ 2)
    with hc
  have hc0 : ∀ x y, 0 ≤ c x y := fun x y => by
    have := h₁pos y; have := hk x y; positivity
  -- Minkowski in `ℓ²`
  have hmk := minkowski_sum univ univ (fun y x => c x y) (fun y x => hc0 x y)
    (le_refl (1 : ℝ) |>.trans one_le_two)
  have hcol : ∀ y, (∑ x, c x y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt B * F y ^ 2 := by
    intro y
    have e : ∑ x, c x y ^ (2 : ℝ) = ((h₁ y ^ 2)⁻¹ * F y ^ 2) ^ 2 * ∑ x, k x y * h₂ x ^ 4 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hc, Real.rpow_two]
      have : (k x y ^ (1 / 2 : ℝ)) ^ 2 = k x y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hk x y)]; norm_num
      calc _ = (h₂ x ^ 2) ^ 2 * (k x y ^ (1 / 2 : ℝ)) ^ 2 * ((h₁ y ^ 2)⁻¹ * F y ^ 2) ^ 2 := by ring
        _ = _ := by rw [this]; ring
    have hle : ∑ x, c x y ^ (2 : ℝ) ≤ B * (F y ^ 2) ^ 2 := by
      rw [e]
      have hh : 0 < h₁ y ^ 4 := by have := h₁pos y; positivity
      calc _ ≤ ((h₁ y ^ 2)⁻¹ * F y ^ 2) ^ 2 * (B * h₁ y ^ 4) :=
            mul_le_mul_of_nonneg_left (c2 y) (by positivity)
        _ = B * (F y ^ 2) ^ 2 := by
            have : h₁ y ≠ 0 := (h₁pos y).ne'
            field_simp
    refine (Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (hc0 x y) _) hle
      (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow hB (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
  have hsum : (∑ x, (∑ y, c x y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt B * ∑ y, F y ^ 2 := by
    rw [mul_sum]; exact hmk.trans (sum_le_sum fun y _ => hcol y)
  have hsq : ∑ x, (∑ y, c x y) ^ 2 ≤ B * (∑ y, F y ^ 2) ^ 2 := by
    have h0 : 0 ≤ ∑ x, (∑ y, c x y) ^ (2 : ℝ) :=
      sum_nonneg fun x _ => Real.rpow_nonneg (sum_nonneg fun y _ => hc0 x y) _
    have h := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hsum 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one, mul_pow, Real.sq_sqrt hB] at h
    simpa only [Real.rpow_two] using h
  calc _ ≤ ∑ x, A ^ 2 * (∑ y, c x y) ^ 2 := sum_le_sum fun x _ => hfour x
    _ = A ^ 2 * ∑ x, (∑ y, c x y) ^ 2 := by rw [mul_sum]
    _ ≤ A ^ 2 * (B * (∑ y, F y ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- The weighted kernel `ρ_u(x)^b ρ(x, y)^{−1/2} ρ_u(y)^{−(b+1/4)}` maps `ℓ² → ℓ⁴` in counting
measure, uniformly in `L` and `u`, for `0 ≤ b ≤ 1/16`; the weighted case of the one-cycle bound in
the proof of Lemma 6 [fr:real]. -/
private lemma weighted_count {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 16) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℕ) [NeZero L] (u : Site L) (F : Site L → ℝ), (∀ y, 0 ≤ F y) →
      ∑ x, (∑ y, crossWeight L x u ^ b * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
        crossWeight L y u ^ (-(b + 1 / 4)) * F y) ^ (4 : ℝ) ≤
        D * (∑ y, F y ^ (2 : ℝ)) ^ ((4 : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := conv2d (α := 3 / 4) (β := 3 * b / 2 + 5 / 8) (by norm_num)
    (by norm_num) (by positivity) (by linarith) (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := conv2d (α := 1 / 2) (β := 3 / 4 - b) (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by linarith)
  refine ⟨C₁ ^ 2 * C₂, by positivity, fun L _ u F hF => ?_⟩
  have hρ1 : ∀ x y : Site L, 1 ≤ crossWeight L x y := fun x y => by
    unfold crossWeight
    have h1 : (1 : ℝ) ≤ 1 + (cyclicDist (x.1 + x.2) (y.1 + y.2) : ℝ) := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (cyclicDist (x.1 + x.2) (y.1 + y.2) : ℝ))]
    have h2 : (1 : ℝ) ≤ 1 + (cyclicDist (x.1 - x.2) (y.1 - y.2) : ℝ) := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (cyclicDist (x.1 - x.2) (y.1 - y.2) : ℝ))]
    nlinarith
  have hρ0 : ∀ x y : Site L, 0 < crossWeight L x y := fun x y => one_pos.trans_le (hρ1 x y)
  set k : Site L → Site L → ℝ := fun x y => crossWeight L x u ^ b *
    crossWeight L x y ^ (-(1 / 2 : ℝ)) * crossWeight L y u ^ (-(b + 1 / 4)) with hk
  have hk0 : ∀ x y, 0 ≤ k x y := fun x y => by
    have := hρ0 x u; have := hρ0 x y; have := hρ0 y u; positivity
  set h₁f : Site L → ℝ := fun y => crossWeight L y u ^ (-(1 / 8 : ℝ)) with hh₁
  set h₂f : Site L → ℝ := fun x => crossWeight L x u ^ (-(3 / 16 : ℝ)) with hh₂
  have c1 : ∀ x, ∑ y, k x y ^ (3 / 2 : ℝ) * h₁f y ^ 2 ≤ C₁ * h₂f x ^ 2 := by
    intro x
    have e : ∀ y, k x y ^ (3 / 2 : ℝ) * h₁f y ^ 2 = crossWeight L x u ^ (3 * b / 2) *
        (crossWeight L x y ^ (-(3 / 4 : ℝ)) * crossWeight L y u ^ (-(3 * b / 2 + 5 / 8))) :=
      fun y => by
        have a1 := hρ0 x u; have a2 := hρ0 x y; have a3 := hρ0 y u
        rw [hk, hh₁]
        simp only
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
          (by positivity), ← Real.rpow_mul a1.le, ← Real.rpow_mul a2.le, ← Real.rpow_mul a3.le,
          ← Real.rpow_natCast, ← Real.rpow_mul a3.le]
        have : crossWeight L y u ^ (-(b + 1 / 4) * (3 / 2)) *
            crossWeight L y u ^ (-(1 / 8) * ((2 : ℕ) : ℝ)) =
            crossWeight L y u ^ (-(3 * b / 2 + 5 / 8)) := by
          rw [← Real.rpow_add a3]; congr 1; push_cast; ring
        rw [mul_assoc (crossWeight L x u ^ (b * (3 / 2)) * _), this]
        ring_nf
    simp only [e]
    rw [← mul_sum]
    have h := h₁ L x u
    have hx := hρ0 x u
    calc _ ≤ crossWeight L x u ^ (3 * b / 2) * (C₁ * crossWeight L x u ^
          (1 - 3 / 4 - (3 * b / 2 + 5 / 8))) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = C₁ * (crossWeight L x u ^ (3 * b / 2) *
          crossWeight L x u ^ (1 - 3 / 4 - (3 * b / 2 + 5 / 8))) := by ring
      _ = C₁ * h₂f x ^ 2 := by
          rw [← Real.rpow_add hx, hh₂]
          simp only
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
          congr 2; push_cast; ring
  have c2 : ∀ y, ∑ x, k x y * h₂f x ^ 4 ≤ C₂ * h₁f y ^ 4 := by
    intro y
    have e : ∀ x, k x y * h₂f x ^ 4 = crossWeight L y u ^ (-(b + 1 / 4)) *
        (crossWeight L y x ^ (-(1 / 2 : ℝ)) * crossWeight L x u ^ (-(3 / 4 - b))) := fun x => by
      have a1 := hρ0 x u
      rw [hk, hh₂, crossWeight_comm y x]
      simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul a1.le]
      have : crossWeight L x u ^ b * crossWeight L x u ^ (-(3 / 16) * ((4 : ℕ) : ℝ)) =
          crossWeight L x u ^ (-(3 / 4 - b)) := by
        rw [← Real.rpow_add a1]; congr 1; push_cast; ring
      rw [← this]; ring
    simp only [e]
    rw [← mul_sum]
    have h := h₂ L y u
    have hy := hρ0 y u
    calc _ ≤ crossWeight L y u ^ (-(b + 1 / 4)) * (C₂ * crossWeight L y u ^
          (1 - 1 / 2 - (3 / 4 - b))) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = C₂ * (crossWeight L y u ^ (-(b + 1 / 4)) *
          crossWeight L y u ^ (1 - 1 / 2 - (3 / 4 - b))) := by ring
      _ = C₂ * h₁f y ^ 4 := by
          rw [← Real.rpow_add hy, hh₁]
          simp only
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
          congr 2; push_cast; ring
  have hs := schur24 k hk0 h₁f h₂f (fun y => by have := hρ0 y u; positivity) hC₂ c1 c2 F
  have e1 : ∀ x, (∑ y, k x y * F y) ^ (4 : ℝ) = (∑ y, k x y * F y) ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : (∑ y, F y ^ (2 : ℝ)) ^ ((4 : ℝ) / 2) = (∑ y, F y ^ 2) ^ 2 := by
    rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [Real.rpow_two]
  simp only [hk] at e1 hs
  rw [sum_congr rfl fun x _ => e1 x, e2]
  exact hs

end Weighted


/-! ### The `T T*` argument and the free kernel -/

section TTstar

variable {L : ℕ} [NeZero L]

/-- `muNorm` is nonnegative for `η ≥ 0`. -/
private lemma muNorm_nonneg' {η p : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ) : 0 ≤ muNorm L η p f :=
  Real.rpow_nonneg (mul_nonneg hη (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The adjoint in `μ`: `η Σ_x conj(g(x)) (K f)(x) = η Σ_y conj((K^H g)(y)) f(y)`. -/
lemma hls_mu_adjoint (η : ℝ) (K : Matrix (Site L) (Site L) ℂ) (f g : Site L → ℂ) :
    (η : ℂ) * ∑ x, star (g x) * muApply L η K f x =
      (η : ℂ) * ∑ y, star (muApply L η K.conjTranspose g y) * f y := by
  simp only [muApply, Matrix.conjTranspose_apply, star_mul', star_sum,
    Complex.star_def, Complex.conj_ofReal, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [Complex.conj_conj]
  ring

/-- Composition of integral operators in `μ`. -/
lemma hls_muApply_comp (η : ℝ) (K K' : Matrix (Site L) (Site L) ℂ) (g : Site L → ℂ) :
    muApply L η K (muApply L η K' g) = muApply L η (muComp L η K K') g := by
  funext x
  simp only [muApply, muComp, Matrix.of_apply, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
  ring

/-- Hölder's inequality in `μ`: `η Σ |a||b| ≤ ‖a‖_{p,μ} ‖b‖_{p',μ}`. -/
lemma hls_mu_holder {η p p' : ℝ} (hη : 0 ≤ η) (hpp : p.HolderConjugate p')
    (a b : Site L → ℂ) :
    η * ∑ x, ‖a x‖ * ‖b x‖ ≤ muNorm L η p a * muNorm L η p' b := by
  have hp := hpp.pos
  have hp' := hpp.symm.pos
  have hsum : 1 / p + 1 / p' = 1 := by rw [one_div, one_div, hpp.inv_add_inv_eq_one]
  have hη2 : η = η ^ (1 / p) * η ^ (1 / p') := by
    rw [← Real.rpow_add' hη (by rw [hsum]; norm_num), hsum, Real.rpow_one]
  have e : ∀ x, η * (‖a x‖ * ‖b x‖) = (η ^ (1 / p) * ‖a x‖) * (η ^ (1 / p') * ‖b x‖) := by
    intro x
    calc η * (‖a x‖ * ‖b x‖) = (η ^ (1 / p) * η ^ (1 / p')) * (‖a x‖ * ‖b x‖) := by
          rw [← hη2]
      _ = _ := by ring
  rw [mul_sum, sum_congr rfl fun x _ => e x]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg univ hpp (fun x _ => by positivity)
    (fun x _ => by positivity)).trans_eq ?_
  have h1 : ∀ r : ℝ, 0 < r → ∀ c : Site L → ℂ,
      ∑ x, (η ^ (1 / r) * ‖c x‖) ^ r = η * ∑ x, ‖c x‖ ^ r := by
    intro r hr c
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hη,
      one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [h1 p hp a, h1 p' hp' b]
  rfl

/-- The `T T*` bound: if `K K^H` maps `L^{q'}(μ) → L^q(μ)` with constant `C`, `q > 2`, then `K`
maps `L²(μ) → L^q(μ)` with constant `√C`. -/
private lemma tts {η q C : ℝ} (hη : 0 < η) (hq : 2 < q) (hC : 0 ≤ C)
    (K : Matrix (Site L) (Site L) ℂ)
    (h : MuBounded L η (q / (q - 1)) q C (muComp L η K K.conjTranspose)) :
    MuBounded L η 2 q (Real.sqrt C) K := by
  intro f
  set q' : ℝ := q / (q - 1) with hq'
  have hq0 : 0 < q := by linarith
  have hqq : q'.HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm
  set hf : Site L → ℂ := muApply L η K f with hhf
  set X : ℝ := η * ∑ x, ‖hf x‖ ^ q with hX
  have hX0 : 0 ≤ X := mul_nonneg hη.le (sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
  set g : Site L → ℂ := fun x => ((‖hf x‖ ^ (q - 2) : ℝ) : ℂ) * hf x with hg
  have hgn : ∀ x, ‖g x‖ = ‖hf x‖ ^ (q - 1) := fun x => by
    rw [hg]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show q - 1 = (q - 2) + 1 by ring, Real.rpow_add' (norm_nonneg _) (by linarith),
      Real.rpow_one]
  have hgh : ∀ x, star (g x) * hf x = ((‖hf x‖ ^ q : ℝ) : ℂ) := fun x => by
    have e : ‖hf x‖ ^ (q - 2) * ‖hf x‖ ^ 2 = ‖hf x‖ ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg _) (by push_cast; linarith)]
      congr 1; push_cast; ring
    rw [hg]
    simp only
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.conj_mul', ← e]
    push_cast
    ring
  have hXc : (X : ℂ) = (η : ℂ) * ∑ x, star (g x) * hf x := by
    rw [hX]
    push_cast
    simp only [hgh]
  set gs : Site L → ℂ := muApply L η K.conjTranspose g with hgs
  have hX1 : X ≤ η * ∑ y, ‖gs y‖ * ‖f y‖ := by
    have e : (X : ℂ) = (η : ℂ) * ∑ y, star (gs y) * f y := by rw [hXc, hhf, hls_mu_adjoint]
    have hn : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    rw [hn, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη.le
    exact sum_congr rfl fun y _ => by rw [norm_mul, norm_star]
  have hX2 : X ≤ muNorm L η 2 gs * muNorm L η 2 f :=
    hX1.trans (hls_mu_holder hη.le Real.HolderConjugate.two_two gs f)
  have hgs2 : muNorm L η 2 gs ^ 2 ≤ C * muNorm L η q' g ^ 2 := by
    have hS0 : 0 ≤ η * ∑ y, ‖gs y‖ ^ (2 : ℝ) :=
      mul_nonneg hη.le (sum_nonneg fun y _ => Real.rpow_nonneg (norm_nonneg _) _)
    have e1 : muNorm L η 2 gs ^ 2 = η * ∑ y, ‖gs y‖ ^ (2 : ℝ) := by
      rw [muNorm, ← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
    have e2 : (η : ℂ) * ∑ y, star (gs y) * gs y = ((η * ∑ y, ‖gs y‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Real.rpow_two]
      push_cast; ring
    have e3 := hls_mu_adjoint η K gs g
    rw [hls_muApply_comp] at e3
    have h4 : η * ∑ y, ‖gs y‖ ^ (2 : ℝ) ≤
        η * ∑ x, ‖g x‖ * ‖muApply L η (muComp L η K K.conjTranspose) g x‖ := by
      have e4 : ((η * ∑ y, ‖gs y‖ ^ (2 : ℝ) : ℝ) : ℂ) =
          (η : ℂ) * ∑ x, star (g x) * muApply L η (muComp L η K K.conjTranspose) g x := by
        rw [← e2, e3]
      have hn : η * ∑ y, ‖gs y‖ ^ (2 : ℝ) = ‖((η * ∑ y, ‖gs y‖ ^ (2 : ℝ) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hS0]
      rw [hn, e4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη.le
      exact sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    have h5 := hls_mu_holder hη.le hqq g (muApply L η (muComp L η K K.conjTranspose) g)
    have h6 := h g
    rw [e1]
    calc _ ≤ _ := h4
      _ ≤ _ := h5
      _ ≤ muNorm L η q' g * (C * muNorm L η q' g) :=
          mul_le_mul_of_nonneg_left h6 (muNorm_nonneg' hη.le _)
      _ = C * muNorm L η q' g ^ 2 := by ring
  have hgq : muNorm L η q' g = X ^ (1 / q') := by
    rw [muNorm, hX]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [hgn, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    have hq1 : q - 1 ≠ 0 := by linarith
    rw [hq']
    field_simp
  have hgs : muNorm L η 2 gs ≤ Real.sqrt C * X ^ (1 / q') := by
    rw [← pow_le_pow_iff_left₀ (muNorm_nonneg' hη.le _) (by positivity) two_ne_zero, mul_pow,
      Real.sq_sqrt hC, ← hgq]
    exact hgs2
  have hfin : X ≤ Real.sqrt C * X ^ (1 / q') * muNorm L η 2 f :=
    hX2.trans (mul_le_mul_of_nonneg_right hgs (muNorm_nonneg' hη.le _))
  change X ^ (1 / q) ≤ Real.sqrt C * muNorm L η 2 f
  rcases hX0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.sqrt_nonneg _) (muNorm_nonneg' hη.le _)
  have hsplit : X = X ^ (1 / q) * X ^ (1 / q') := by
    rw [← Real.rpow_add hpos]
    have : 1 / q + 1 / q' = 1 := by
      rw [hq']; field_simp; ring
    rw [this, Real.rpow_one]
  have hq'pos : 0 < X ^ (1 / q') := Real.rpow_pos_of_pos hpos _
  have h7 : X ^ (1 / q) * X ^ (1 / q') ≤ (Real.sqrt C * muNorm L η 2 f) * X ^ (1 / q') := by
    calc X ^ (1 / q) * X ^ (1 / q') = X := hsplit.symm
      _ ≤ _ := hfin
      _ = _ := by ring
  exact le_of_mul_le_mul_right h7 hq'pos

/-- The hopping matrix is Hermitian. -/
private lemma hopping_herm : (hopping L).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hopping, Matrix.of_apply]
  have key : ∀ e : Site L, (y = x + e ↔ x = y - e) := fun e => by
    constructor <;> intro h <;> subst h <;> simp
  have key' : ∀ e : Site L, (y = x - e ↔ x = y + e) := fun e => by
    constructor <;> intro h <;> subst h <;> simp
  simp only [key, key', star_add, apply_ite star, star_one, star_zero]
  ring

/-- `2iη F F^H = F − F^H` from `(A − z)F = 1`: the kernel of `A_* A_*^*` in `μ` is
`(F − F^H)/(2i)`, so it is bounded by `(|F_xu| + |F_ux|)/2`. -/
private lemma muComp_freeKernel_le (z : ℂ) (hz : 0 < z.im) (x u : Site L) :
    ‖muComp L z.im (freeKernel L z) (freeKernel L z).conjTranspose x u‖ ≤
      (‖freeKernel L z x u‖ + ‖freeKernel L z u x‖) / 2 := by
  set F := freeKernel L z with hFdef
  set A := hopping L with hA
  have h1 : (A - z • (1 : Matrix (Site L) (Site L) ℂ)) * F = 1 :=
    hopping_sub_smul_mul_freeKernel z hz.ne'
  have h2 : F * (A - z • (1 : Matrix (Site L) (Site L) ℂ)) = 1 := mul_eq_one_comm.1 h1
  have h3 : (A - star z • (1 : Matrix (Site L) (Site L) ℂ)) * F.conjTranspose = 1 := by
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hA, hopping_herm.eq] at this
  have h4 : F * (A - star z • (1 : Matrix (Site L) (Site L) ℂ)) * F.conjTranspose = F := by
    rw [mul_assoc, h3, mul_one]
  have h5 : F * (A - z • (1 : Matrix (Site L) (Site L) ℂ)) * F.conjTranspose = F.conjTranspose := by
    rw [h2, one_mul]
  have h6 : (z - star z) • (F * F.conjTranspose) = F - F.conjTranspose := by
    have e : F - F.conjTranspose = F * (A - star z • (1 : Matrix (Site L) (Site L) ℂ)) *
        F.conjTranspose - F * (A - z • (1 : Matrix (Site L) (Site L) ℂ)) * F.conjTranspose := by
      rw [h4, h5]
    rw [e, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have : (A - star z • (1 : Matrix (Site L) (Site L) ℂ)) - (A - z • 1) = (z - star z) • 1 := by
      rw [sub_smul]; abel
    rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h7 := congrFun (congrFun h6 x) u
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h7
  have hmc : muComp L z.im F F.conjTranspose x u = (z.im : ℂ) * (F * F.conjTranspose) x u := by
    simp only [muComp, Matrix.of_apply, Matrix.mul_apply]
  have hzz : z - star z = ((2 * z.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj z
  rw [hzz] at h7
  have h8 : (2 : ℂ) * Complex.I * muComp L z.im F F.conjTranspose x u =
      F x u - star (F u x) := by
    rw [hmc, ← h7]; push_cast; ring
  have h9 : ‖muComp L z.im F F.conjTranspose x u‖ = ‖F x u - star (F u x)‖ / 2 := by
    have := congrArg norm h8
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one] at this
    linarith
  rw [h9]
  gcongr
  exact (norm_sub_le _ _).trans_eq (by rw [norm_star])

end TTstar

/-- `t^b |F| p ≤ C₀ (s^{−1/2} r^{−1/4} + t^{1/16} s^{−1/2} r^{−5/16})` for `0 ≤ b ≤ 1/16`,
`|F| ≤ C₀ s^{−1/2}` and `0 ≤ p ≤ min(r^{−1/4}, r^{−5/16})`. -/
private lemma weight_split {t s r b Fn P C₀ : ℝ} (ht : 0 < t)
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 16)) (hFn : Fn ≤ C₀ * s ^ (-(1 / 2 : ℝ))) (hFn0 : 0 ≤ Fn)
    (hP0 : 0 ≤ P) (hP1 : P ≤ r ^ (-(1 / 4 : ℝ))) (hP2 : P ≤ r ^ (-(5 / 16 : ℝ))) :
    t ^ b * Fn * P ≤ C₀ * (s ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 4 : ℝ)) +
      t ^ (1 / 16 : ℝ) * s ^ (-(1 / 2 : ℝ)) * r ^ (-(5 / 16 : ℝ))) := by
  have htb : t ^ b ≤ 1 + t ^ (1 / 16 : ℝ) := by
    rcases le_or_gt t 1 with h | h
    · have := Real.rpow_le_one ht.le h hb.1
      have := Real.rpow_nonneg ht.le (1 / 16 : ℝ)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h.le hb.2
      linarith
  have hs0 : 0 ≤ C₀ * s ^ (-(1 / 2 : ℝ)) := hFn0.trans hFn
  have htb0 : 0 ≤ t ^ b := Real.rpow_nonneg ht.le _
  have ht16 : 0 ≤ t ^ (1 / 16 : ℝ) := Real.rpow_nonneg ht.le _
  calc t ^ b * Fn * P ≤ (1 + t ^ (1 / 16 : ℝ)) * (C₀ * s ^ (-(1 / 2 : ℝ))) * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul htb hFn hFn0 (by positivity)) hP0
    _ = C₀ * s ^ (-(1 / 2 : ℝ)) * P + t ^ (1 / 16 : ℝ) * (C₀ * s ^ (-(1 / 2 : ℝ))) * P := by
        ring
    _ ≤ C₀ * s ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 4 : ℝ)) +
        t ^ (1 / 16 : ℝ) * (C₀ * s ^ (-(1 / 2 : ℝ))) * r ^ (-(5 / 16 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hP1 hs0)
          (mul_le_mul_of_nonneg_left hP2 (mul_nonneg ht16 hs0))
    _ = _ := by ring

/-- The factor `η^{−3/4}` of the two weighted majorants. -/
private lemma eta_split {η a b c : ℝ} (hη : 0 < η) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (η * b) ^ (-(1 / 2 : ℝ)) * (η * c) ^ (-(1 / 4 : ℝ)) +
      (η * a) ^ (1 / 16 : ℝ) * (η * b) ^ (-(1 / 2 : ℝ)) * (η * c) ^ (-(5 / 16 : ℝ)) =
    η ^ (-(3 / 4 : ℝ)) * (a ^ (0 : ℝ) * b ^ (-(1 / 2 : ℝ)) * c ^ (-((0 : ℝ) + 1 / 4)) +
      a ^ (1 / 16 : ℝ) * b ^ (-(1 / 2 : ℝ)) * c ^ (-((1 / 16 : ℝ) + 1 / 4))) := by
  rw [show -((0 : ℝ) + 1 / 4) = -(1 / 4) by norm_num,
    show -((1 / 16 : ℝ) + 1 / 4) = -(5 / 16) by norm_num, Real.rpow_zero,
    Real.mul_rpow hη.le hb.le, Real.mul_rpow hη.le hc.le, Real.mul_rpow hη.le ha.le,
    Real.mul_rpow hη.le hc.le]
  have e1 : η ^ (-(1 / 2 : ℝ)) * η ^ (-(1 / 4 : ℝ)) = η ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hη]; norm_num
  have e2 : η ^ (1 / 16 : ℝ) * η ^ (-(1 / 2 : ℝ)) * η ^ (-(5 / 16 : ℝ)) = η ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hη, ← Real.rpow_add hη]; norm_num
  linear_combination (b ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ))) * e1 +
    (a ^ (1 / 16 : ℝ) * b ^ (-(1 / 2 : ℝ)) * c ^ (-(5 / 16 : ℝ))) * e2

/-! ### Lemma 6 [fr:real], (12.9) [fr:map] -/

/-- (12.9) [fr:map] of Lemma 6 [fr:real] for every `z` with `0 < η`, `|α| + η ≤ r₀` and
`η²L ≥ 1`: the maps of `A_* = ηF` and `F₀` in `μ`, and the weighted maps, uniformly in the
centre `u` and in `0 ≤ b ≤ 1/16`. -/
theorem freeKernel_map : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
      MuBounded L z.im (8 / 7) 8 C (freeKernel L z) ∧
      MuBounded L z.im (4 / 3) 8 C (freeKernel L z) ∧
      MuBounded L z.im 2 8 C (freeKernel L z) ∧
      MuBounded L z.im 2 4 C (freeKernel L z) ∧
      MuBounded L z.im 2 4 C (kernelSq L z) ∧
      ∀ u : Site L, ∀ b ∈ Set.Icc (0 : ℝ) (1 / 16),
        MuBounded L z.im 2 4 C (weightedKernel L (fun x => (z.im * crossWeight L x u) ^ b)
          (colProfile L z u) (freeKernel L z)) := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hprof⟩ := colProfile_le
  obtain ⟨C₁, hC₁, h₁⟩ := muBounded_of_le (p := 8 / 7) (q := 8) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := muBounded_of_le (p := 4 / 3) (q := 8) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := muBounded_of_le (p := 4 / 3) (q := 4) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₄, hC₄, h₄⟩ := muBounded_of_le (p := 2) (q := 4) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨D₀, hD₀, hw₀⟩ := weighted_count (b := 0) le_rfl (by norm_num)
  obtain ⟨D₁, hD₁, hw₁⟩ := weighted_count (b := 1 / 16) (by norm_num) le_rfl
  set C₆ : ℝ := C₀ * (8 * (D₀ + D₁)) ^ (1 / 4 : ℝ) with hC₆
  have hC₆0 : 0 ≤ C₆ := by positivity
  have hs1 := Real.sqrt_nonneg (C₀ * C₁)
  have hs3 := Real.sqrt_nonneg (C₀ * C₃)
  have hp1 : 0 < C₀ * C₁ := mul_pos hC₀ hC₁
  have hp2 : 0 < C₀ * C₂ := mul_pos hC₀ hC₂
  have hp4 : 0 < C₀ ^ 2 * C₄ := by positivity
  refine ⟨r₀, C₀ * C₁ + C₀ * C₂ + Real.sqrt (C₀ * C₁) + Real.sqrt (C₀ * C₃) + C₀ ^ 2 * C₄ + C₆ + 1,
    hr₀, by positivity, fun L _ z hz hr hL => ?_⟩
  set η : ℝ := z.im with hηdef
  have hρ0 : ∀ x y : Site L, 0 < crossWeight L x y := fun x y => by
    unfold crossWeight; positivity
  have hR0 : 0 < kernelRatio z := div_pos (by positivity) hz
  have hF : ∀ b ∈ Set.Icc (1 / 32 : ℝ) (1 / 2), ∀ x u : Site L,
      ‖freeKernel L z x u‖ ≤ C₀ * (η * crossWeight L x u) ^ (-b) := by
    intro b hb x u
    have h1 := (hprof L z hz hr hL u).1 x
    have h2 := (convProfile_bounds (kernelRatio z) hR0 (η * crossWeight L x u)
      (mul_pos hz (hρ0 x u)) b hb).2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
  have hFs : ∀ b ∈ Set.Icc (1 / 32 : ℝ) (1 / 2), ∀ x u : Site L,
      ‖muComp L η (freeKernel L z) (freeKernel L z).conjTranspose x u‖ ≤
        C₀ * (η * crossWeight L x u) ^ (-b) := by
    intro b hb x u
    refine (muComp_freeKernel_le z hz x u).trans ?_
    have a1 := hF b hb x u
    have a2 := hF b hb u x
    rw [crossWeight_comm u x] at a2
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h₁ L η C₀ hz hC₀.le (freeKernel L z) (fun x y =>
      (hF (1 / 4) ⟨by norm_num, by norm_num⟩ x y).trans_eq (by norm_num))
    exact hls_muBounded_mono hz.le h (by linarith)
  · have h := h₂ L η C₀ hz hC₀.le (freeKernel L z) (fun x y =>
      (hF (3 / 8) ⟨by norm_num, by norm_num⟩ x y).trans_eq (by norm_num))
    exact hls_muBounded_mono hz.le h (by linarith)
  · have h := h₁ L η C₀ hz hC₀.le _ (fun x y =>
      (hFs (1 / 4) ⟨by norm_num, by norm_num⟩ x y).trans_eq (by norm_num))
    rw [show (8 / 7 : ℝ) = 8 / (8 - 1) by norm_num] at h
    have h' := tts hz (by norm_num) hp1.le (freeKernel L z) h
    exact hls_muBounded_mono hz.le h' (by linarith)
  · have h := h₃ L η C₀ hz hC₀.le _ (fun x y =>
      (hFs (1 / 2) ⟨by norm_num, by norm_num⟩ x y).trans_eq (by norm_num))
    rw [show (4 / 3 : ℝ) = 4 / (4 - 1) by norm_num] at h
    have h' := tts hz (by norm_num) (mul_pos hC₀ hC₃).le (freeKernel L z) h
    exact hls_muBounded_mono hz.le h' (by linarith)
  · have hsq : ∀ x y : Site L, ‖kernelSq L z x y‖ ≤
        C₀ ^ 2 * (η * crossWeight L x y) ^ (-(1 + 1 / 4 - 1 / 2 : ℝ)) := by
      intro x y
      have h1 := hF (3 / 8) ⟨by norm_num, by norm_num⟩ x y
      have ht := mul_pos hz (hρ0 x y)
      simp only [kernelSq, Matrix.of_apply]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖freeKernel L z x y‖ ^ 2 ≤ (C₀ * (η * crossWeight L x y) ^ (-(3 / 8 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := by
            rw [mul_pow, ← Real.rpow_natCast ((η * crossWeight L x y) ^ _),
              ← Real.rpow_mul ht.le]
            norm_num
    have h := h₄ L η (C₀ ^ 2) hz (by positivity) (kernelSq L z) hsq
    exact hls_muBounded_mono hz.le h (by linarith)
  · intro u b hb
    set k : Site L → Site L → ℝ := fun x y =>
      crossWeight L x u ^ (0 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
          crossWeight L y u ^ (-((0 : ℝ) + 1 / 4)) +
        crossWeight L x u ^ (1 / 16 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
          crossWeight L y u ^ (-((1 / 16 : ℝ) + 1 / 4)) with hk
    have hk0 : ∀ x y, 0 ≤ k x y := fun x y => by
      have := hρ0 x u; have := hρ0 x y; have := hρ0 y u
      simp only [hk]; positivity
    have hKk : ∀ x y, ‖weightedKernel L (fun x => (η * crossWeight L x u) ^ b)
        (colProfile L z u) (freeKernel L z) x y‖ ≤ (C₀ * η ^ (-(3 / 4 : ℝ))) * k x y := by
      intro x y
      have ht := mul_pos hz (hρ0 x u)
      have hs := mul_pos hz (hρ0 x y)
      have hr' := mul_pos hz (hρ0 y u)
      have hP := convProfile_bounds (kernelRatio z) hR0 (η * crossWeight L y u) hr'
      have hP0 : 0 ≤ colProfile L z u y := by
        refine le_trans ?_ (hP (1 / 4) ⟨by norm_num, by norm_num⟩).1
        exact le_min (Real.rpow_nonneg hr'.le _) (inv_nonneg.2 hr'.le)
      have hw := weight_split ht hb (hF (1 / 2) ⟨by norm_num, by norm_num⟩ x y)
        (norm_nonneg _) hP0 (hP (1 / 4) ⟨by norm_num, by norm_num⟩).2
        (hP (5 / 16) ⟨by norm_num, by norm_num⟩).2
      simp only [weightedKernel, Matrix.of_apply]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.norm_of_nonneg hP0]
      refine hw.trans_eq ?_
      rw [eta_split hz (hρ0 x u) (hρ0 x y) (hρ0 y u)]
      ring
    have hbd : ∀ F : Site L → ℝ, (∀ y, 0 ≤ F y) →
        ∑ x, (∑ y, k x y * F y) ^ (4 : ℝ) ≤
          8 * (D₀ + D₁) * (∑ y, F y ^ (2 : ℝ)) ^ ((4 : ℝ) / 2) := by
      intro F hF0
      have a0 := hw₀ L u F hF0
      have a1 := hw₁ L u F hF0
      have hS : 0 ≤ (∑ y, F y ^ (2 : ℝ)) ^ ((4 : ℝ) / 2) :=
        Real.rpow_nonneg (sum_nonneg fun y _ => Real.rpow_nonneg (hF0 y) _) _
      have e : ∀ x, ∑ y, k x y * F y =
          (∑ y, crossWeight L x u ^ (0 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
            crossWeight L y u ^ (-((0 : ℝ) + 1 / 4)) * F y) +
          (∑ y, crossWeight L x u ^ (1 / 16 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
            crossWeight L y u ^ (-((1 / 16 : ℝ) + 1 / 4)) * F y) := fun x => by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => by simp only [hk]; ring
      have h8 : (2 : ℝ) ^ ((4 : ℝ) - 1) = 8 := by
        rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc _ = ∑ x, ((∑ y, crossWeight L x u ^ (0 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
            crossWeight L y u ^ (-((0 : ℝ) + 1 / 4)) * F y) +
          (∑ y, crossWeight L x u ^ (1 / 16 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
            crossWeight L y u ^ (-((1 / 16 : ℝ) + 1 / 4)) * F y)) ^ (4 : ℝ) :=
            sum_congr rfl fun x _ => by rw [e x]
        _ ≤ ∑ x, 2 ^ ((4 : ℝ) - 1) *
            ((∑ y, crossWeight L x u ^ (0 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
              crossWeight L y u ^ (-((0 : ℝ) + 1 / 4)) * F y) ^ (4 : ℝ) +
            (∑ y, crossWeight L x u ^ (1 / 16 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
              crossWeight L y u ^ (-((1 / 16 : ℝ) + 1 / 4)) * F y) ^ (4 : ℝ)) := by
            refine sum_le_sum fun x _ => add_rpow_le ?_ ?_ (by norm_num)
            · exact sum_nonneg fun y _ => mul_nonneg (by
                have := hρ0 x u; have := hρ0 x y; have := hρ0 y u; positivity) (hF0 y)
            · exact sum_nonneg fun y _ => mul_nonneg (by
                have := hρ0 x u; have := hρ0 x y; have := hρ0 y u; positivity) (hF0 y)
        _ = 8 * ((∑ x, (∑ y, crossWeight L x u ^ (0 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
              crossWeight L y u ^ (-((0 : ℝ) + 1 / 4)) * F y) ^ (4 : ℝ)) +
            ∑ x, (∑ y, crossWeight L x u ^ (1 / 16 : ℝ) * crossWeight L x y ^ (-(1 / 2 : ℝ)) *
              crossWeight L y u ^ (-((1 / 16 : ℝ) + 1 / 4)) * F y) ^ (4 : ℝ)) := by
            rw [h8, ← mul_sum, sum_add_distrib]
        _ ≤ 8 * (D₀ * (∑ y, F y ^ (2 : ℝ)) ^ ((4 : ℝ) / 2) +
            D₁ * (∑ y, F y ^ (2 : ℝ)) ^ ((4 : ℝ) / 2)) := by
            gcongr
        _ = _ := by ring
    have h := hls_muBounded_of_count (p := 2) (q := 4) (by norm_num) (by norm_num) hz
      (by positivity) (by positivity) _ k hk0 hKk hbd
    refine hls_muBounded_mono hz.le h ?_
    have e : C₀ * η ^ (-(3 / 4 : ℝ)) * η ^ (1 + 1 / 4 - 1 / 2 : ℝ) *
        (8 * (D₀ + D₁)) ^ (1 / 4 : ℝ) = C₆ := by
      rw [mul_assoc C₀, ← Real.rpow_add hz]
      norm_num [hC₆]
    rw [e]
    linarith


end Anderson2D.Free
