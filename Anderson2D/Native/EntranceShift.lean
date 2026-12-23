module

public import Anderson2D.Native.Root
public import Anderson2D.Flow.ContinuationLow
public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Native.Shift
public import Anderson2D.Native.FixedNorm

/-!
# The entrance of the second real interval

A state with `ContGood` at order `k′` and a small real shift of its potential: the shifted point
stays in the root domain, satisfies `EntranceLow`, and `EntranceHigh` at every order `k ≤ k′ − 10`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

section Ineq

/-- Cauchy–Schwarz with a nonnegative weight: `(∑ p q)² ≤ (∑ p)(∑ p q²)`. -/
private lemma es_cs {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * q i) ^ 2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * q i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => hp i)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))

/-- Hölder with a nonnegative weight: `(∑ p q)⁴ ≤ (∑ p)³(∑ p q⁴)`. -/
private lemma es_holder {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * q i) ^ 4 ≤ (∑ i ∈ s, p i) ^ 3 * ∑ i ∈ s, p i * q i ^ 4 := by
  have h1 := es_cs s p q hp
  have h2 := es_cs s p (fun i => q i ^ 2) hp
  have e : ∀ i, p i * (q i ^ 2) ^ 2 = p i * q i ^ 4 := fun i => by ring
  simp only [e] at h2
  have hP : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg fun i _ => hp i
  calc (∑ i ∈ s, p i * q i) ^ 4 = ((∑ i ∈ s, p i * q i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, p i) * ∑ i ∈ s, p i * q i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, p i) ^ 2 * (∑ i ∈ s, p i * q i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, p i) ^ 2 * ((∑ i ∈ s, p i) * ∑ i ∈ s, p i * q i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The Schur test on `ℓ⁴` for a nonnegative kernel with row sums `≤ r` and column sums `≤ c`. -/
private lemma es_schur {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (v : ι → ℝ)
    (hM : ∀ b x, 0 ≤ M b x) {r c : ℝ} (hr0 : 0 ≤ r) (hr : ∀ b, ∑ x, M b x ≤ r)
    (hc : ∀ x, ∑ b, M b x ≤ c) :
    ∑ b, (∑ x, M b x * v x) ^ 4 ≤ r ^ 3 * c * ∑ x, v x ^ 4 := by
  have h1 : ∀ b, (∑ x, M b x * v x) ^ 4 ≤ r ^ 3 * ∑ x, M b x * v x ^ 4 := fun b => by
    refine (es_holder _ (M b) v (hM b)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hM b x) (hr b) 3)
      (Finset.sum_nonneg fun x _ => mul_nonneg (hM b x) (by positivity))
  calc ∑ b, (∑ x, M b x * v x) ^ 4 ≤ ∑ b, r ^ 3 * ∑ x, M b x * v x ^ 4 :=
        Finset.sum_le_sum fun b _ => h1 b
    _ = r ^ 3 * ∑ x, (∑ b, M b x) * v x ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ r ^ 3 * ∑ x, c * v x ^ 4 := by
        gcongr with x
        exact hc x
    _ = r ^ 3 * c * ∑ x, v x ^ 4 := by rw [← Finset.mul_sum]; ring

/-- `(p + q)² ≤ (1 + ε)p² + (1 + 1/ε)q²` for `ε > 0`. -/
private lemma es_sq_split (p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (p + q) ^ 2 ≤ (1 + ε) * p ^ 2 + (1 + 1 / ε) * q ^ 2 := by
  have e : (1 + ε) * p ^ 2 + (1 + 1 / ε) * q ^ 2 - (p + q) ^ 2 = (ε * p - q) ^ 2 / ε := by
    field_simp
    ring
  have : 0 ≤ (ε * p - q) ^ 2 / ε := by positivity
  linarith

/-- `(p + q)⁴ ≤ (1 + ε)³p⁴ + (1 + 1/ε)³q⁴` for `ε > 0`. -/
private lemma es_four_split (p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (p + q) ^ 4 ≤ (1 + ε) ^ 3 * p ^ 4 + (1 + 1 / ε) ^ 3 * q ^ 4 := by
  have h1 := es_sq_split p q hε
  have h2 := es_sq_split ((1 + ε) * p ^ 2) ((1 + 1 / ε) * q ^ 2) hε
  calc (p + q) ^ 4 = ((p + q) ^ 2) ^ 2 := by ring
    _ ≤ ((1 + ε) * p ^ 2 + (1 + 1 / ε) * q ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ (1 + ε) * ((1 + ε) * p ^ 2) ^ 2 + (1 + 1 / ε) * ((1 + 1 / ε) * q ^ 2) ^ 2 := h2
    _ = _ := by ring

/-- `(p + q)⁴ ≤ 8(p⁴ + q⁴)`. -/
private lemma es_add_four (p q : ℝ) : (p + q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := by
  have h := es_four_split p q (one_pos)
  norm_num at h
  linarith

end Ineq

section Lattice

/-- The telescoping bound `∑_{v ≤ n} (1 + vs)^{−2} ≤ 1 + 1/s − 1/(s(1 + ns))`. -/
private lemma es_tele {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ v ∈ Finset.range (n + 1), 1 / (1 + (v : ℝ) * s) ^ 2 ≤
      1 + 1 / s - 1 / (s * (1 + (n : ℝ) * s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hA : 0 < 1 + (n : ℝ) * s := by positivity
    have key : 1 / (1 + ((n + 1 : ℕ) : ℝ) * s) ^ 2 ≤
        1 / (s * (1 + (n : ℝ) * s)) - 1 / (s * (1 + ((n + 1 : ℕ) : ℝ) * s)) := by
      push_cast
      have hB : 0 < 1 + ((n : ℝ) + 1) * s := by positivity
      have e : 1 / (s * (1 + (n : ℝ) * s)) - 1 / (s * (1 + ((n : ℝ) + 1) * s)) =
          1 / ((1 + (n : ℝ) * s) * (1 + ((n : ℝ) + 1) * s)) := by
        field_simp
        ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hB.le
    linarith

/-- `∑_{v < n} (1 + vs)^{−2} ≤ 1 + 1/s`. -/
private lemma es_range_sum {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ v ∈ Finset.range n, 1 / (1 + (v : ℝ) * s) ^ 2 ≤ 1 + 1 / s := by
  have h1 : ∑ v ∈ Finset.range n, 1 / (1 + (v : ℝ) * s) ^ 2 ≤
      ∑ v ∈ Finset.range (n + 1), 1 / (1 + (v : ℝ) * s) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ n))
      fun _ _ _ => by positivity
  have h2 := es_tele hs n
  have h3 : 0 ≤ 1 / (s * (1 + (n : ℝ) * s)) := by positivity
  linarith

/-- On a circle of length `l`: `∑_t (1 + |t − a| s)^{−2} ≤ 2(1 + 1/s)`. -/
private lemma es_sum_cyc {l : ℕ} [NeZero l] (a : ZMod l) {s : ℝ} (hs : 0 < s) :
    ∑ t : ZMod l, 1 / (1 + (cyclicDist a t : ℝ) * s) ^ 2 ≤ 2 * (1 + 1 / s) := by
  set φ : ℕ → ℝ := fun v => 1 / (1 + (v : ℝ) * s) ^ 2 with hφ
  have hφ0 : ∀ v, 0 ≤ φ v := fun v => by positivity
  have hval : ∑ t : ZMod l, φ t.val ≤ 1 + 1 / s := by
    have e : ∑ t : ZMod l, φ t.val = ∑ v ∈ Finset.univ.image ZMod.val, φ v :=
      (Finset.sum_image fun x _ y _ h => ZMod.val_injective l h).symm
    rw [e]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hφ0 v).trans (es_range_sum hs l)
    intro v hv
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_range.2 (ZMod.val_lt t)
  have hpt : ∀ t : ZMod l, 1 / (1 + (cyclicDist a t : ℝ) * s) ^ 2 ≤
      φ (a - t).val + φ (t - a).val := fun t => by
    unfold cyclicDist
    rcases le_total (a - t).val (t - a).val with h | h
    · rw [min_eq_left h]
      have := hφ0 (t - a).val
      simp only [hφ] at this ⊢
      linarith
    · rw [min_eq_right h]
      have := hφ0 (a - t).val
      simp only [hφ] at this ⊢
      linarith
  have e1 : ∑ t : ZMod l, φ (a - t).val = ∑ t : ZMod l, φ t.val :=
    (Equiv.subLeft a).sum_comp (fun t => φ t.val)
  have e2 : ∑ t : ZMod l, φ (t - a).val = ∑ t : ZMod l, φ t.val :=
    (Equiv.subRight a).sum_comp (fun t => φ t.val)
  calc ∑ t : ZMod l, 1 / (1 + (cyclicDist a t : ℝ) * s) ^ 2
      ≤ ∑ t : ZMod l, (φ (a - t).val + φ (t - a).val) := Finset.sum_le_sum fun t _ => hpt t
    _ = (∑ t : ZMod l, φ t.val) + ∑ t : ZMod l, φ t.val := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ 2 * (1 + 1 / s) := by linarith

/-- The lattice sum `∑_x (1 + dist(a, x) s)^{−4} ≤ 4(1 + 1/s)²` on the torus, uniform in `l`. -/
private lemma es_lattice {l : ℕ} [NeZero l] (a : Site l) {s : ℝ} (hs : 0 < s) :
    ∑ x : Site l, 1 / (1 + (torusDist a x : ℝ) * s) ^ 4 ≤ (2 * (1 + 1 / s)) ^ 2 := by
  have hpt : ∀ x : Site l, 1 / (1 + (torusDist a x : ℝ) * s) ^ 4 ≤
      1 / (1 + (cyclicDist a.1 x.1 : ℝ) * s) ^ 2 * (1 / (1 + (cyclicDist a.2 x.2 : ℝ) * s) ^ 2) :=
    fun x => by
      have h1 : (cyclicDist a.1 x.1 : ℝ) ≤ torusDist a x := by
        exact_mod_cast le_max_left _ _
      have h2 : (cyclicDist a.2 x.2 : ℝ) ≤ torusDist a x := by
        exact_mod_cast le_max_right _ _
      rw [div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      have k1 : 1 + (cyclicDist a.1 x.1 : ℝ) * s ≤ 1 + (torusDist a x : ℝ) * s := by gcongr
      have k2 : 1 + (cyclicDist a.2 x.2 : ℝ) * s ≤ 1 + (torusDist a x : ℝ) * s := by gcongr
      calc (1 + (cyclicDist a.1 x.1 : ℝ) * s) ^ 2 * (1 + (cyclicDist a.2 x.2 : ℝ) * s) ^ 2
          ≤ (1 + (torusDist a x : ℝ) * s) ^ 2 * (1 + (torusDist a x : ℝ) * s) ^ 2 := by
            gcongr
        _ = (1 + (torusDist a x : ℝ) * s) ^ 4 := by ring
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h1 := es_sum_cyc a.1 hs
  have h2 := es_sum_cyc a.2 hs
  have h0 : 0 ≤ ∑ t : ZMod l, 1 / (1 + (cyclicDist a.1 t : ℝ) * s) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [sq]
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

end Lattice

section Absorb

/-- Weighted `ℓ¹` absorption: if `ĝ ≤ g + δ ĝ g` entrywise, the weight `Ω` is submultiplicative and
the weighted row sums of `g` are `≤ α` with `δα ≤ 1/2`, the weighted row sums of `ĝ` are `≤ 2α`. -/
private lemma es_l1 {ι : Type*} [Fintype ι] (g gh Ω : ι → ι → ℝ) {δ α : ℝ}
    (hg : ∀ a b, 0 ≤ g a b) (hgh : ∀ a b, 0 ≤ gh a b) (hΩ : ∀ a b, 0 ≤ Ω a b) (hδ : 0 ≤ δ)
    (hres : ∀ a b, gh a b ≤ g a b + δ * ∑ x, gh a x * g x b)
    (hmul : ∀ a x b, Ω a b ≤ Ω a x * Ω x b)
    (hα : ∀ x, ∑ b, Ω x b * g x b ≤ α) (hsmall : δ * α ≤ 1 / 2) (a : ι) :
    ∑ b, Ω a b * gh a b ≤ 2 * α := by
  set X := ∑ b, Ω a b * gh a b with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun b _ => mul_nonneg (hΩ a b) (hgh a b)
  have hα0 : 0 ≤ α := (Finset.sum_nonneg fun b _ => mul_nonneg (hΩ a b) (hg a b)).trans (hα a)
  have hin : ∀ x, ∑ b, Ω a b * g x b ≤ Ω a x * α := fun x => by
    calc ∑ b, Ω a b * g x b ≤ ∑ b, Ω a x * Ω x b * g x b :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hmul a x b) (hg x b)
      _ = Ω a x * ∑ b, Ω x b * g x b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ Ω a x * α := mul_le_mul_of_nonneg_left (hα x) (hΩ a x)
  have h1 : X ≤ α + δ * (α * X) := by
    calc X ≤ ∑ b, Ω a b * (g a b + δ * ∑ x, gh a x * g x b) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hres a b) (hΩ a b)
      _ = (∑ b, Ω a b * g a b) + δ * ∑ x, gh a x * ∑ b, Ω a b * g x b := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
      _ ≤ α + δ * ∑ x, gh a x * (Ω a x * α) := by
          refine add_le_add (hα a) (mul_le_mul_of_nonneg_left ?_ hδ)
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hin x) (hgh a x)
      _ = α + δ * (α * X) := by
          congr 2
          rw [hX, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  nlinarith

/-- The weighted `ℓ⁴` transfer: with `ĝ ≤ g + δ ĝ g`, the quasi-triangle `W_ab ≤ K(W_ax + W_xb)`,
`g` symmetric with row sums `≤ α`, rows of `ĝ` summing to `≤ 2α`, and weighted `ℓ⁴` rows of `g`
bounded by `T_m`, the weighted `ℓ⁴` row of `ĝ` at `a` is controlled by that of `g`. -/
private lemma es_jt {ι : Type*} [Fintype ι] (g gh W : ι → ι → ℝ) {δ α K ε Tm : ℝ}
    (hg : ∀ a b, 0 ≤ g a b) (hgh : ∀ a b, 0 ≤ gh a b) (hW : ∀ a b, 0 ≤ W a b) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hα0 : 0 ≤ α) (hTm : 0 ≤ Tm)
    (hres : ∀ a b, gh a b ≤ g a b + δ * ∑ x, gh a x * g x b)
    (htri : ∀ a x b, W a b ≤ K * (W a x + W x b))
    (hgs : ∀ a b, g a b = g b a) (hα : ∀ x, ∑ b, g x b ≤ α) (hY : ∀ a, ∑ x, gh a x ≤ 2 * α)
    (hT : ∀ x, ∑ b, (W x b * g x b) ^ 4 ≤ Tm) (a : ι) :
    ∑ b, (W a b * gh a b) ^ 4 ≤ (1 + ε) ^ 3 * (∑ b, (W a b * g a b) ^ 4) +
      8 * (1 + 1 / ε) ^ 3 * δ ^ 4 * K ^ 4 *
        (α ^ 4 * (∑ b, (W a b * gh a b) ^ 4) + (2 * α) ^ 4 * Tm) := by
  set Q : ι → ℝ := fun b => ∑ x, g x b * (W a x * gh a x) with hQ
  set R : ι → ℝ := fun b => ∑ x, gh a x * (W x b * g x b) with hR
  have hQ0 : ∀ b, 0 ≤ Q b := fun b =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hg x b) (mul_nonneg (hW a x) (hgh a x))
  have hR0 : ∀ b, 0 ≤ R b := fun b =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hgh a x) (mul_nonneg (hW x b) (hg x b))
  have hpt : ∀ b, W a b * gh a b ≤ W a b * g a b + δ * K * (Q b + R b) := fun b => by
    have h1 : W a b * gh a b ≤ W a b * g a b + δ * ∑ x, W a b * (gh a x * g x b) := by
      have := mul_le_mul_of_nonneg_left (hres a b) (hW a b)
      calc W a b * gh a b ≤ W a b * (g a b + δ * ∑ x, gh a x * g x b) := this
        _ = W a b * g a b + δ * ∑ x, W a b * (gh a x * g x b) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x, W a b * (gh a x * g x b) ≤ K * (Q b + R b) := by
      calc ∑ x, W a b * (gh a x * g x b) ≤ ∑ x, K * (W a x + W x b) * (gh a x * g x b) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (htri a x b) (mul_nonneg (hgh a x) (hg x b))
        _ = K * (Q b + R b) := by
            rw [hQ, hR]
            simp only [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    have := mul_le_mul_of_nonneg_left h2 hδ
    nlinarith
  have hQ4 : ∑ b, Q b ^ 4 ≤ α ^ 4 * ∑ b, (W a b * gh a b) ^ 4 := by
    have := es_schur (fun b x => g x b) (fun x => W a x * gh a x) (fun b x => hg x b) hα0
      (fun b => by
        calc ∑ x, g x b = ∑ x, g b x := Finset.sum_congr rfl fun x _ => hgs x b
          _ ≤ α := hα b)
      (fun x => hα x)
    calc ∑ b, Q b ^ 4 ≤ α ^ 3 * α * ∑ x, (W a x * gh a x) ^ 4 := this
      _ = α ^ 4 * ∑ b, (W a b * gh a b) ^ 4 := by ring
  have hR4 : ∑ b, R b ^ 4 ≤ (2 * α) ^ 4 * Tm := by
    have hYa := hY a
    have hY0 : 0 ≤ ∑ x, gh a x := Finset.sum_nonneg fun x _ => hgh a x
    have h1 : ∀ b, R b ^ 4 ≤ (2 * α) ^ 3 * ∑ x, gh a x * (W x b * g x b) ^ 4 := fun b => by
      refine (es_holder _ (gh a) (fun x => W x b * g x b) (hgh a)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY0 hYa 3)
        (Finset.sum_nonneg fun x _ => mul_nonneg (hgh a x) (by positivity))
    calc ∑ b, R b ^ 4 ≤ ∑ b, (2 * α) ^ 3 * ∑ x, gh a x * (W x b * g x b) ^ 4 :=
          Finset.sum_le_sum fun b _ => h1 b
      _ = (2 * α) ^ 3 * ∑ x, gh a x * ∑ b, (W x b * g x b) ^ 4 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ (2 * α) ^ 3 * ∑ x, gh a x * Tm := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hT x) (hgh a x)
      _ ≤ (2 * α) ^ 3 * (2 * α * Tm) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYa hTm) (by positivity)
      _ = (2 * α) ^ 4 * Tm := by ring
  have hpt4 : ∀ b, (W a b * gh a b) ^ 4 ≤ (1 + ε) ^ 3 * (W a b * g a b) ^ 4 +
      (1 + 1 / ε) ^ 3 * (δ ^ 4 * K ^ 4 * (8 * (Q b ^ 4 + R b ^ 4))) := fun b => by
    have h0 : 0 ≤ W a b * gh a b := mul_nonneg (hW a b) (hgh a b)
    have h1 := pow_le_pow_left₀ h0 (hpt b) 4
    have h2 := es_four_split (W a b * g a b) (δ * K * (Q b + R b)) hε
    have h3 : (δ * K * (Q b + R b)) ^ 4 ≤ δ ^ 4 * K ^ 4 * (8 * (Q b ^ 4 + R b ^ 4)) := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (es_add_four _ _) (by positivity)
    have h4 : 0 ≤ (1 + 1 / ε) ^ 3 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    linarith
  calc ∑ b, (W a b * gh a b) ^ 4
      ≤ ∑ b, ((1 + ε) ^ 3 * (W a b * g a b) ^ 4 +
          (1 + 1 / ε) ^ 3 * (δ ^ 4 * K ^ 4 * (8 * (Q b ^ 4 + R b ^ 4)))) :=
        Finset.sum_le_sum fun b _ => hpt4 b
    _ = (1 + ε) ^ 3 * (∑ b, (W a b * g a b) ^ 4) +
          8 * (1 + 1 / ε) ^ 3 * δ ^ 4 * K ^ 4 * ((∑ b, Q b ^ 4) + ∑ b, R b ^ 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ _ := by
        have : 0 ≤ 8 * (1 + 1 / ε) ^ 3 * δ ^ 4 * K ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add hQ4 hR4) this
        linarith

end Absorb

section Resp

variable {l : ℕ} [NeZero l]

/-- `c_b D_ab² = β²|G_ab|⁴/(h y_a²)` (5.9). -/
private lemma es_massD (d : RespData l) (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m)
    (a b : Site l) :
    d.mass b * d.D a b ^ 2 = d.β ^ 2 * ‖d.G a b‖ ^ 4 / (d.h * d.y a ^ 2) := by
  have hnC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  have hya := (hy a).ne'
  have hyb := (hy b).ne'
  have hβ' := hβ.ne'
  have hm' := hm.ne'
  simp only [RespData.D, RespData.mass, RespData.h, hnC]
  field_simp

/-- The row sum of `J_j` at `a` in terms of the resolvent: `β²/(h y_a²) ∑_b ρ_ab^{2j}|G_ab|⁴`. -/
private lemma es_row (d : RespData l) (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m)
    (j : ℕ) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 =
      d.β ^ 2 / (d.h * d.y a ^ 2) * ∑ b, d.rho a b ^ (2 * j) * ‖d.G a b‖ ^ 4 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e := es_massD d hy hβ hm a b
  calc d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 =
        d.rho a b ^ (2 * j) * (d.mass b * d.D a b ^ 2) := by ring
    _ = _ := by rw [e]; ring

/-- The row sums of `J_j` are nonnegative. -/
private lemma es_row_nonneg (d : RespData l) (hh : 0 ≤ d.h) (j : ℕ) (a : Site l) :
    0 ≤ ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 := by
  refine Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
  · exact mul_nonneg hh (sq_nonneg _)
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) _

/-- A row sum is at most `J_j`. -/
private lemma es_row_le_J (d : RespData l) (j : ℕ) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 ≤ d.J j :=
  le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2)
    (Finite.bddAbove_range _) a

/-- The weighted `ℓ⁴` row of the resolvent is `(h y_a²/β²)` times the row sum of `J_j`. -/
private lemma es_T_le (d : RespData l) (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m)
    (j : ℕ) {Jb : ℝ} (a : Site l)
    (hS : ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 ≤ Jb) :
    ∑ b, d.rho a b ^ (2 * j) * ‖d.G a b‖ ^ 4 ≤ d.h * d.y a ^ 2 / d.β ^ 2 * Jb := by
  have hh : 0 < d.h := div_pos hβ hm
  have e := es_row d hy hβ hm j a
  have hk : 0 < d.h * d.y a ^ 2 / d.β ^ 2 := by have := hy a; positivity
  have e2 : ∑ b, d.rho a b ^ (2 * j) * ‖d.G a b‖ ^ 4 =
      d.h * d.y a ^ 2 / d.β ^ 2 * ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 := by
    rw [e, ← mul_assoc]
    have := (hy a).ne'
    have := hβ.ne'
    have := hh.ne'
    field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_left hS hk.le

/-- The scaled distance is nonnegative. -/
private lemma es_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The triangle inequality for the scaled distance. -/
private lemma es_rho_tri (d : RespData l) (a x b : Site l) :
    d.rho a b ≤ d.rho a x + d.rho x b := by
  unfold RespData.rho
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast compact_dist_triangle a x b

/-- `ρ_{bB} ≤ ρ_{bx} + ρ_{xB}` for the distance to a set. -/
private lemma es_rhoSet_tri (d : RespData l) (B : Finset (Site l)) (b x : Site l) :
    rhoSet d B b ≤ d.rho b x + rhoSet d B x := by
  unfold rhoSet
  split_ifs with h
  · obtain ⟨u, hu, hxu⟩ := Finset.exists_mem_eq_inf' h (d.rho x)
    rw [hxu]
    exact (Finset.inf'_le _ hu).trans (es_rho_tri d b x u)
  · simp only [add_zero]
    exact es_rho_nonneg d b x

/-- The distance to a set is nonnegative. -/
private lemma es_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun b _ => es_rho_nonneg d x b
  · exact le_rfl

end Resp

section Resolvent

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The pencil of `H + diag U` at `ν'` is the pencil of `H` at `ν` plus the diagonal
`U − β(ν' − ν)`. -/
private lemma es_pencil_diff (H : Matrix (Site l) (Site l) ℂ) (U : Site l → ℂ) (E β : ℝ)
    (ν ν' : Site l → ℂ) :
    fieldPencil (H + diagonal U) E β ν' =
      fieldPencil H E β ν + diagonal (fun x => U x - (β : ℂ) * (ν' x - ν x)) := by
  ext a b
  simp only [fieldPencil, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The second resolvent identity `(P + D)⁻¹ = P⁻¹ − (P + D)⁻¹DP⁻¹`. -/
private lemma es_resolvent (P D : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det)
    (hP' : IsUnit (P + D).det) :
    (P + D)⁻¹ = P⁻¹ - (P + D)⁻¹ * D * P⁻¹ := by
  have e1 : (P + D)⁻¹ * (P + D) = 1 := nonsing_inv_mul _ hP'
  have e2 : P * P⁻¹ = 1 := mul_nonsing_inv _ hP
  calc (P + D)⁻¹ = (P + D)⁻¹ * (P * P⁻¹) := by rw [e2, Matrix.mul_one]
    _ = (P + D)⁻¹ * ((P + D) - D) * P⁻¹ := by rw [add_sub_cancel_right, Matrix.mul_assoc]
    _ = (P + D)⁻¹ * (P + D) * P⁻¹ - (P + D)⁻¹ * D * P⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = P⁻¹ - (P + D)⁻¹ * D * P⁻¹ := by rw [e1, Matrix.one_mul]

/-- Entrywise: `|Ĝ_ab| ≤ |G_ab| + δ ∑_x |Ĝ_ax||G_xb|` when `Ĝ = G − Ĝ[B]G` and `|B| ≤ δ`. -/
private lemma es_entry (G Gh : Matrix (Site l) (Site l) ℂ) (B : Site l → ℂ) {δ : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ δ) (h : Gh = G - Gh * diagonal B * G) (a b : Site l) :
    ‖Gh a b‖ ≤ ‖G a b‖ + δ * ∑ x, ‖Gh a x‖ * ‖G x b‖ := by
  have e : Gh a b = G a b - ∑ x, Gh a x * B x * G x b := by
    conv_lhs => rw [h]
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul, norm_mul]
  have := hB x
  have h1 := norm_nonneg (Gh a x)
  have h2 := norm_nonneg (G x b)
  have h3 := norm_nonneg (B x)
  calc ‖Gh a x‖ * ‖B x‖ * ‖G x b‖ = ‖B x‖ * (‖Gh a x‖ * ‖G x b‖) := by ring
    _ ≤ δ * (‖Gh a x‖ * ‖G x b‖) := mul_le_mul_of_nonneg_right this (mul_nonneg h1 h2)

omit [NeZero l] in
/-- A real symmetric base shifted by a real diagonal is Hermitian. -/
private lemma es_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base shifted by a real diagonal has real entries. -/
private lemma es_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

omit [NeZero l] in
/-- `H₀ + diag(Z + u) = (H₀ + diag Z) + diag u`. -/
private lemma es_respHam_add (H0 : Matrix (Site l) (Site l) ℂ) (Z u : Site l → ℝ) :
    respHam' H0 (Z + u) = respHam' H0 Z + diagonal fun x => ((u x : ℝ) : ℂ) := by
  unfold respHam'
  rw [add_assoc, diagonal_add]
  congr 2
  funext x
  simp

end Resolvent

section Moments

variable {l : ℕ} [NeZero l]

/-- `(1 + ρ)^n ≤ 2^N(1 + ρ^N)` for `n ≤ N`. -/
private lemma es_pow_split {ρ : ℝ} (hρ : 0 ≤ ρ) {n N : ℕ} (hn : n ≤ N) :
    (1 + ρ) ^ n ≤ 2 ^ N * (1 + ρ ^ N) := by
  have h1 : 1 + ρ ≤ 2 * max 1 ρ := by
    have := le_max_left 1 ρ
    have := le_max_right 1 ρ
    linarith
  have h2 : max 1 ρ ^ n ≤ max 1 ρ ^ N := pow_le_pow_right₀ (le_max_left _ _) hn
  have h3 : max 1 ρ ^ N ≤ 1 + ρ ^ N := by
    rcases le_total 1 ρ with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h, one_pow]
      linarith [pow_nonneg hρ N]
  calc (1 + ρ) ^ n ≤ (2 * max 1 ρ) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = 2 ^ n * max 1 ρ ^ n := mul_pow _ _ _
    _ ≤ 2 ^ N * (1 + ρ ^ N) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) (h2.trans h3) (by positivity)
          (by positivity)

/-- The weighted `ℓ¹` row of the resolvent from `J₀` and `J_{2k'}` (Hölder against the lattice sum
`∑_x (1 + ρ_bx)^{−4}`), for `k + 3 ≤ k'`. -/
private lemma es_alpha (d : RespData l) (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m)
    {k k' : ℕ} (hk : k + 3 ≤ k') {L J0 J2 : ℝ}
    (hL : ∀ b, ∑ x, 1 / (1 + d.rho b x) ^ 4 ≤ L)
    (hJ0 : ∀ b, ∑ x, d.mass x * d.rho b x ^ (2 * 0) * d.D b x ^ 2 ≤ J0)
    (hJ2 : ∀ b, ∑ x, d.mass x * d.rho b x ^ (2 * (2 * k')) * d.D b x ^ 2 ≤ J2) (b : Site l) :
    (∑ x, (1 + d.rho b x) ^ k * ‖d.G b x‖) ^ 4 ≤
      L ^ 3 * (2 ^ (4 * k') * (d.h * d.y b ^ 2 / d.β ^ 2 * (J0 + J2))) := by
  have hR : ∀ x, 0 < 1 + d.rho b x := fun x => by have := es_rho_nonneg d b x; linarith
  have e : ∀ x, (1 + d.rho b x) ^ k * ‖d.G b x‖ =
      1 / (1 + d.rho b x) ^ 4 * ((1 + d.rho b x) ^ (k + 4) * ‖d.G b x‖) := fun x => by
    have := (hR x).ne'
    rw [pow_add]
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e x]
  refine (es_holder _ _ _ (fun x => by have := hR x; positivity)).trans ?_
  have hL0 : 0 ≤ ∑ x, 1 / (1 + d.rho b x) ^ 4 :=
    Finset.sum_nonneg fun x _ => by have := hR x; positivity
  have hpt : ∀ x, 1 / (1 + d.rho b x) ^ 4 * ((1 + d.rho b x) ^ (k + 4) * ‖d.G b x‖) ^ 4 ≤
      2 ^ (4 * k') * (d.rho b x ^ (2 * 0) * ‖d.G b x‖ ^ 4 +
        d.rho b x ^ (2 * (2 * k')) * ‖d.G b x‖ ^ 4) := fun x => by
    have e2 : 1 / (1 + d.rho b x) ^ 4 * ((1 + d.rho b x) ^ (k + 4) * ‖d.G b x‖) ^ 4 =
        (1 + d.rho b x) ^ (4 * k + 12) * ‖d.G b x‖ ^ 4 := by
      have := (hR x).ne'
      field_simp
      ring
    rw [e2]
    have h1 := es_pow_split (es_rho_nonneg d b x) (show 4 * k + 12 ≤ 4 * k' by omega)
    have e3 : d.rho b x ^ (2 * (2 * k')) = d.rho b x ^ (4 * k') := by ring_nf
    have e4 : 2 ^ (4 * k') * (‖d.G b x‖ ^ 4 + d.rho b x ^ (4 * k') * ‖d.G b x‖ ^ 4) =
        2 ^ (4 * k') * (1 + d.rho b x ^ (4 * k')) * ‖d.G b x‖ ^ 4 := by ring
    rw [e3, mul_zero, pow_zero, one_mul, e4]
    have := norm_nonneg (d.G b x)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h2 : ∑ x, 1 / (1 + d.rho b x) ^ 4 * ((1 + d.rho b x) ^ (k + 4) * ‖d.G b x‖) ^ 4 ≤
      2 ^ (4 * k') * (d.h * d.y b ^ 2 / d.β ^ 2 * (J0 + J2)) := by
    calc _ ≤ ∑ x, 2 ^ (4 * k') * (d.rho b x ^ (2 * 0) * ‖d.G b x‖ ^ 4 +
            d.rho b x ^ (2 * (2 * k')) * ‖d.G b x‖ ^ 4) := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 ^ (4 * k') * ((∑ x, d.rho b x ^ (2 * 0) * ‖d.G b x‖ ^ 4) +
            ∑ x, d.rho b x ^ (2 * (2 * k')) * ‖d.G b x‖ ^ 4) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_add]
          exact add_le_add (es_T_le d hy hβ hm 0 b (hJ0 b)) (es_T_le d hy hβ hm (2 * k') b (hJ2 b))
  exact mul_le_mul (pow_le_pow_left₀ hL0 (hL b) 3) h2
    (Finset.sum_nonneg fun x _ => mul_nonneg (by have := hR x; positivity) (by positivity))
    (pow_nonneg (hL0.trans (hL b)) 3)

/-- The quasi-triangle inequality `ρ_ab^{j/2} ≤ 2^j(ρ_ax^{j/2} + ρ_xb^{j/2})`. -/
private lemma es_W_tri (d : RespData l) (j : ℕ) (a x b : Site l) :
    Real.sqrt (d.rho a b ^ j) ≤
      2 ^ j * (Real.sqrt (d.rho a x ^ j) + Real.sqrt (d.rho x b ^ j)) := by
  set s := d.rho a x
  set t := d.rho x b
  have hs : 0 ≤ s := es_rho_nonneg d a x
  have ht : 0 ≤ t := es_rho_nonneg d x b
  have h1 : d.rho a b ^ j ≤ 2 ^ j * (s ^ j + t ^ j) := by
    refine (pow_le_pow_left₀ (es_rho_nonneg d a b) (es_rho_tri d a x b) j).trans ?_
    have hm : s + t ≤ 2 * max s t := by
      have := le_max_left s t
      have := le_max_right s t
      linarith
    calc (s + t) ^ j ≤ (2 * max s t) ^ j := pow_le_pow_left₀ (by positivity) hm j
      _ = 2 ^ j * max s t ^ j := mul_pow _ _ _
      _ ≤ 2 ^ j * (s ^ j + t ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total s t with h | h
        · rw [max_eq_right h]
          linarith [pow_nonneg hs j]
        · rw [max_eq_left h]
          linarith [pow_nonneg ht j]
  have h2 : 2 ^ j * (s ^ j + t ^ j) ≤
      (2 ^ j * (Real.sqrt (s ^ j) + Real.sqrt (t ^ j))) ^ 2 := by
    have e1 := Real.sq_sqrt (pow_nonneg hs j)
    have e2 := Real.sq_sqrt (pow_nonneg ht j)
    have hA := Real.sqrt_nonneg (s ^ j)
    have hB := Real.sqrt_nonneg (t ^ j)
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h4 : (2 : ℝ) ^ j ≤ (2 ^ j) ^ 2 := by nlinarith
    rw [mul_pow, add_sq, e1, e2]
    have hAB : 0 ≤ s ^ j + t ^ j := by positivity
    calc 2 ^ j * (s ^ j + t ^ j) ≤ (2 ^ j) ^ 2 * (s ^ j + t ^ j) :=
          mul_le_mul_of_nonneg_right h4 hAB
      _ ≤ (2 ^ j) ^ 2 * (s ^ j + 2 * Real.sqrt (s ^ j) * Real.sqrt (t ^ j) + t ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg hA hB]
  rw [Real.sqrt_le_left (by positivity)]
  exact h1.trans h2

/-- `(ρ^{j/2}|G|)⁴ = ρ^{2j}|G|⁴`. -/
private lemma es_W_four (ρ g : ℝ) (hρ : 0 ≤ ρ) (j : ℕ) :
    (Real.sqrt (ρ ^ j) * g) ^ 4 = ρ ^ (2 * j) * g ^ 4 := by
  have e := Real.sq_sqrt (pow_nonneg hρ j)
  calc (Real.sqrt (ρ ^ j) * g) ^ 4 = (Real.sqrt (ρ ^ j) ^ 2) ^ 2 * g ^ 4 := by ring
    _ = ρ ^ (2 * j) * g ^ 4 := by rw [e, ← pow_mul, mul_comm j 2]

end Moments

section Pair

variable {l : ℕ} [NeZero l]

/-- `(1 + η)⁵ ≤ 1 + 31η` for `0 ≤ η ≤ 1`. -/
private lemma es_five {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : (1 + η) ^ 5 ≤ 1 + 31 * η := by
  have e2 : η ^ 2 ≤ η := pow_le_of_le_one h0 h1 (by norm_num)
  have e3 : η ^ 3 ≤ η := pow_le_of_le_one h0 h1 (by norm_num)
  have e4 : η ^ 4 ≤ η := pow_le_of_le_one h0 h1 (by norm_num)
  have e5 : η ^ 5 ≤ η := pow_le_of_le_one h0 h1 (by norm_num)
  have e : (1 + η) ^ 5 = 1 + 5 * η + 10 * η ^ 2 + 10 * η ^ 3 + 5 * η ^ 4 + η ^ 5 := by ring
  rw [e]
  linarith

/-- The transfer of the row sums of `J_j` from a state `d` to a state `d̂` with the same `𝔪, β`,
whose resolvent satisfies `|Ĝ| ≤ |G| + δ|Ĝ||G|`: a row bound `J_b` at `d` gives `(1 + 66η)J_b` at
`d̂`, under the size conditions of the weighted `ℓ⁴` absorption. -/
private lemma es_Jpair (d dh : RespData l) (hmm : dh.m = d.m) (hββ : dh.β = d.β)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hyh : ∀ a, 0 < dh.y a)
    {δ Λ η Jb : ℝ} (j : ℕ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ)
    (hres : ∀ a b, ‖dh.G a b‖ ≤ ‖d.G a b‖ + δ * ∑ x, ‖dh.G a x‖ * ‖d.G x b‖)
    (hGs : ∀ a b, d.G a b = d.G b a)
    (hα : ∀ x, ∑ b, ‖d.G x b‖ ≤ Λ) (hY : ∀ a, ∑ x, ‖dh.G a x‖ ≤ 2 * Λ)
    (hS : ∀ x, ∑ b, d.mass b * d.rho x b ^ (2 * j) * d.D x b ^ 2 ≤ Jb)
    (hyup : ∀ x, d.y x ≤ 1 / η) (hratio : ∀ a, d.y a ≤ (1 + η) * dh.y a)
    (hylo : ∀ a, η / 2 ≤ dh.y a)
    (hsmall : 8 * (1 + 1 / η) ^ 3 * δ ^ 4 * (2 ^ j) ^ 4 * (2 * Λ) ^ 4 ≤ η ^ 5 / 4) (a : Site l) :
    ∑ b, dh.mass b * dh.rho a b ^ (2 * j) * dh.D a b ^ 2 ≤ (1 + 66 * η) * Jb := by
  have hh : 0 < d.h := div_pos hβ hm
  have hhh : dh.h = d.h := by simp only [RespData.h, hmm, hββ]
  have hρ : ∀ a b, dh.rho a b = d.rho a b := fun a b => by simp only [RespData.rho, hhh]
  have hβh : 0 < dh.β := hββ ▸ hβ
  have hmh : 0 < dh.m := hmm ▸ hm
  have hJb : 0 ≤ Jb := (es_row_nonneg d hh.le j a).trans (hS a)
  set W : Site l → Site l → ℝ := fun a b => Real.sqrt (d.rho a b ^ j) with hW
  set c := 8 * (1 + 1 / η) ^ 3 * δ ^ 4 * (2 ^ j) ^ 4 with hc
  have hc0 : 0 ≤ c := by positivity
  set Tm := d.h * (1 / η) ^ 2 / d.β ^ 2 * Jb with hTm
  have hTm0 : 0 ≤ Tm := by positivity
  have hW4 : ∀ x b (G : Matrix (Site l) (Site l) ℂ),
      (W x b * ‖G x b‖) ^ 4 = d.rho x b ^ (2 * j) * ‖G x b‖ ^ 4 := fun x b G =>
    es_W_four _ _ (es_rho_nonneg d x b) j
  have hT : ∀ x, ∑ b, (W x b * ‖d.G x b‖) ^ 4 ≤ Tm := fun x => by
    simp only [hW4]
    refine (es_T_le d hy hβ hm j x (hS x)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hJb
    have hyx := hy x
    have h1 : d.y x ^ 2 ≤ (1 / η) ^ 2 := pow_le_pow_left₀ hyx.le (hyup x) 2
    have : 0 < d.h / d.β ^ 2 := by positivity
    calc d.h * d.y x ^ 2 / d.β ^ 2 = d.h / d.β ^ 2 * d.y x ^ 2 := by ring
      _ ≤ d.h / d.β ^ 2 * (1 / η) ^ 2 := mul_le_mul_of_nonneg_left h1 this.le
      _ = _ := by ring
  have key := es_jt (fun a b => ‖d.G a b‖) (fun a b => ‖dh.G a b‖) W (δ := δ) (α := Λ)
    (K := 2 ^ j) (ε := η) (Tm := Tm) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun _ _ => Real.sqrt_nonneg _) hδ hη hΛ hTm0 hres
    (fun a x b => es_W_tri d j a x b) (fun a b => by simp only [hGs a b]) hα hY hT a
  simp only [hW4] at key
  -- the rows at `d` and `d̂`
  have hTa := es_T_le d hy hβ hm j a (hS a)
  have hrow := es_row dh hyh hβh hmh j a
  have hX0 := es_row_nonneg dh (hhh ▸ hh.le) j a
  set X := ∑ b, dh.mass b * dh.rho a b ^ (2 * j) * dh.D a b ^ 2 with hX
  simp only [hρ, hhh, hββ] at hrow
  set Th := ∑ b, d.rho a b ^ (2 * j) * ‖dh.G a b‖ ^ 4 with hTh
  set Y := dh.y a ^ 2 with hY2
  have hY0 : 0 < Y := pow_pos (hyh a) 2
  set A := d.h / d.β ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hThX : Th = A * Y * X := by
    rw [hrow, hA]
    have := hY0.ne'
    have := hh.ne'
    have := hβ.ne'
    field_simp
  have hTa' : ∑ b, d.rho a b ^ (2 * j) * ‖d.G a b‖ ^ 4 ≤ A * d.y a ^ 2 * Jb := by
    refine hTa.trans (le_of_eq ?_)
    rw [hA]
    ring
  have hya : d.y a ^ 2 ≤ (1 + η) ^ 2 * Y := by
    have := pow_le_pow_left₀ (hy a).le (hratio a) 2
    rw [mul_pow] at this
    exact this
  have hinv : (1 / η) ^ 2 ≤ 4 / η ^ 4 * Y := by
    have h1 : η ^ 2 / 4 ≤ Y := by
      have := pow_le_pow_left₀ (by positivity) (hylo a) 2
      calc η ^ 2 / 4 = (η / 2) ^ 2 := by ring
        _ ≤ Y := this
    have e : (1 / η) ^ 2 = 4 / η ^ 4 * (η ^ 2 / 4) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- divide `key` by `A`
  have k1 : A * Y * X ≤ (1 + η) ^ 3 * (A * d.y a ^ 2 * Jb) +
      c * (Λ ^ 4 * (A * Y * X) + (2 * Λ) ^ 4 * (A * (1 / η) ^ 2 * Jb)) := by
    rw [← hThX]
    have e : Tm = A * (1 / η) ^ 2 * Jb := by rw [hTm, hA]; ring
    rw [← e]
    calc Th ≤ (1 + η) ^ 3 * (∑ b, d.rho a b ^ (2 * j) * ‖d.G a b‖ ^ 4) +
          c * (Λ ^ 4 * Th + (2 * Λ) ^ 4 * Tm) := key
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hTa' (by positivity : (0 : ℝ) ≤ (1 + η) ^ 3)
          linarith
  have k2 : Y * X ≤ (1 + η) ^ 3 * (d.y a ^ 2 * Jb) +
      c * (Λ ^ 4 * (Y * X) + (2 * Λ) ^ 4 * ((1 / η) ^ 2 * Jb)) := by
    have e : A * (Y * X) ≤ A * ((1 + η) ^ 3 * (d.y a ^ 2 * Jb) +
        c * (Λ ^ 4 * (Y * X) + (2 * Λ) ^ 4 * ((1 / η) ^ 2 * Jb))) := by
      calc A * (Y * X) = A * Y * X := by ring
        _ ≤ _ := k1
        _ = _ := by ring
    exact le_of_mul_le_mul_left e hA0
  -- bound the right side by `Y` times the claimed factor
  set c4 := c * (2 * Λ) ^ 4 with hc4
  have hc40 : 0 ≤ c4 := by positivity
  have hc4s : c4 ≤ η ^ 5 / 4 := by rw [hc4]; exact hsmall
  have hcΛ : c * Λ ^ 4 = c4 / 16 := by rw [hc4]; ring
  have k3 : Y * X ≤ Y * ((1 + η) ^ 5 * Jb + c4 / 16 * X + 4 * c4 / η ^ 4 * Jb) := by
    have t1 : (1 + η) ^ 3 * (d.y a ^ 2 * Jb) ≤ Y * ((1 + η) ^ 5 * Jb) := by
      have := mul_le_mul_of_nonneg_right hya hJb
      calc (1 + η) ^ 3 * (d.y a ^ 2 * Jb) ≤ (1 + η) ^ 3 * ((1 + η) ^ 2 * Y * Jb) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = Y * ((1 + η) ^ 5 * Jb) := by ring
    have t2 : c4 * ((1 / η) ^ 2 * Jb) ≤ Y * (4 * c4 / η ^ 4 * Jb) := by
      have := mul_le_mul_of_nonneg_right hinv (mul_nonneg hc40 hJb)
      calc c4 * ((1 / η) ^ 2 * Jb) = (1 / η) ^ 2 * (c4 * Jb) := by ring
        _ ≤ 4 / η ^ 4 * Y * (c4 * Jb) := this
        _ = Y * (4 * c4 / η ^ 4 * Jb) := by ring
    have e : c * (Λ ^ 4 * (Y * X) + (2 * Λ) ^ 4 * ((1 / η) ^ 2 * Jb)) =
        c4 / 16 * (Y * X) + c4 * ((1 / η) ^ 2 * Jb) := by
      rw [← hcΛ, hc4]
      ring
    rw [e] at k2
    linear_combination k2 + t1 + t2
  have k4 : X ≤ (1 + η) ^ 5 * Jb + c4 / 16 * X + 4 * c4 / η ^ 4 * Jb :=
    le_of_mul_le_mul_left k3 hY0
  have s1 : c4 / 16 ≤ η := by
    have : η ^ 5 ≤ η := pow_le_of_le_one hη.le (by linarith) (by norm_num)
    linarith
  have s2 : 4 * c4 / η ^ 4 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have : η * η ^ 4 = η ^ 5 := by ring
    linarith
  have s3 := es_five hη.le (by linarith)
  have k5 : X * (1 - η) ≤ (1 + 32 * η) * Jb := by
    have a1 : c4 / 16 * X ≤ η * X := mul_le_mul_of_nonneg_right s1 hX0
    have a2 : 4 * c4 / η ^ 4 * Jb ≤ η * Jb := mul_le_mul_of_nonneg_right s2 hJb
    have a3 : (1 + η) ^ 5 * Jb ≤ (1 + 31 * η) * Jb := mul_le_mul_of_nonneg_right s3 hJb
    linear_combination k4 + a1 + a2 + a3
  have k6 : (1 + 32 * η) * Jb ≤ (1 + 66 * η) * Jb * (1 - η) := by
    have : 0 ≤ 33 * η * (1 - 2 * η) * Jb :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hJb
    linear_combination this
  have h1η : 0 < 1 - η := by linarith
  exact le_of_mul_le_mul_right (k5.trans k6) h1η

end Pair

section Cell

variable {l : ℕ} [NeZero l]

/-- Weighted norms with nonnegative weights are nonnegative. -/
private lemma es_wn_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (v : Site l → ℂ) :
    0 ≤ wNorm p c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖v‖_{4,h}⁴ = h⁻¹ ∑ |v|⁴` for a constant weight `h > 0`. -/
private lemma es_wn4 {h : ℝ} (hh : 0 < h) (v : Site l → ℂ) :
    wNorm 4 (fun _ => h) v ^ 4 = h⁻¹ * ∑ a, ‖v a‖ ^ 4 := by
  unfold wNorm
  have e : ∀ a, h ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) = h⁻¹ * ‖v a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat]
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
  have h0 : 0 ≤ h⁻¹ * ∑ a, ‖v a‖ ^ 4 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

private lemma es_wn4_le {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M) {v : Site l → ℂ}
    (H : ∑ a, ‖v a‖ ^ 4 ≤ h * M ^ 4) : wNorm 4 (fun _ => h) v ≤ M := by
  refine le_of_pow_le_pow_left₀ four_ne_zero hM ?_
  rw [es_wn4 hh, inv_mul_le_iff₀ hh]
  exact H

private lemma es_wn4_ge {h M : ℝ} (hh : 0 < h) {v : Site l → ℂ}
    (H : wNorm 4 (fun _ => h) v ≤ M) : ∑ a, ‖v a‖ ^ 4 ≤ h * M ^ 4 := by
  have h0 := es_wn_nonneg 4 (fun _ => hh.le) v
  have := pow_le_pow_left₀ h0 H 4
  rw [es_wn4 hh, inv_mul_le_iff₀ hh] at this
  exact this

/-- Weighted norms only see the moduli. -/
private lemma es_wNorm_congr (p : ℝ) (c : Site l → ℝ) {f g : Site l → ℂ}
    (h : ∀ a, ‖f a‖ = ‖g a‖) : wNorm p c f = wNorm p c g := by
  unfold wNorm
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

/-- With `G` complex symmetric, `C = β[√y]G[√y]` is complex symmetric. -/
private lemma es_C_symm (d : RespData l) (hG : ∀ a b, d.G a b = d.G b a) (a b : Site l) :
    d.C a b = d.C b a := by
  simp only [RespData.C, of_apply, hG a b]
  ring

/-- For complex symmetric `C`: `(C*x)_y = conj((C x̄)_y)`. -/
private lemma es_Ch_mulVec (d : RespData l) (hC : ∀ a b, d.C a b = d.C b a)
    (B : Finset (Site l)) (x : Site l → ℂ) (y : Site l) :
    (d.Cᴴ *ᵥ restrictTo B x) y = star ((d.C *ᵥ restrictTo B (star x)) y) := by
  simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hC z y]
  congr 1
  simp only [restrictTo, Pi.star_apply]
  split_ifs <;> simp

/-- The transfer of (9.3) from order `k'` at `d` to order `k ≤ k'` at a state `d̂` with the same
`𝔪, β`, whose resolvent satisfies `Ĝ = G − Ĝ[B]G`, `|B| ≤ δ`, under the weighted row bound
`∑_x (1 + ρ_bx)^k |Ĝ_bx| ≤ W_k` with `δW_k ≤ 1`. -/
private lemma es_cellpair (d dh : RespData l) (hmm : dh.m = d.m) (hββ : dh.β = d.β)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hyh : ∀ a, 0 < dh.y a)
    (B : Site l → ℂ) {δ Wk : ℝ} (hB : ∀ x, ‖B x‖ ≤ δ) (hδ : 0 ≤ δ)
    (hGG : dh.G = d.G - dh.G * diagonal B * d.G)
    (hGhs : ∀ a b, dh.G a b = dh.G b a)
    {k k' : ℕ} (hkk : k ≤ k') {Ch : ℝ} (Gr : CellGrid l) (hCW : CellWeighted d k' Ch Gr)
    (hW : ∀ b, ∑ x, (1 + d.rho b x) ^ k * ‖dh.G b x‖ ≤ Wk) (hδW : δ * Wk ≤ 1) :
    CellWeighted dh k (2 * |Ch|) Gr := by
  have hh : 0 < d.h := div_pos hβ hm
  have hhh : dh.h = d.h := by simp only [RespData.h, hmm, hββ]
  have hρ : ∀ a b, dh.rho a b = d.rho a b := fun a b => by simp only [RespData.rho, hhh]
  have hρS : ∀ (S : Finset (Site l)) x, rhoSet dh S x = rhoSet d S x := fun S x => by
    unfold rhoSet
    split_ifs with h
    · congr 1
      funext b
      exact hρ x b
    · rfl
  have hβh : 0 < dh.β := hββ ▸ hβ
  have hmh : 0 < dh.m := hmm ▸ hm
  have hWk0 : 0 ≤ Wk := by
    obtain ⟨b⟩ : Nonempty (Site l) := inferInstance
    refine (Finset.sum_nonneg fun x _ => ?_).trans (hW b)
    exact mul_nonneg (pow_nonneg (by have := es_rho_nonneg d b x; linarith) _) (norm_nonneg _)
  have hent : ∀ a b, dh.G a b = d.G a b - ∑ x, dh.G a x * B x * d.G x b := fun a b => by
    conv_lhs => rw [hGG]
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  have main : ∀ (I : Fin Gr.k₁ × Fin Gr.k₂) (x : Site l → ℂ),
      wNorm 4 dh.mass (fun y => (((1 + rhoSet dh (cellSet Gr I) y) ^ k : ℝ) : ℂ) *
        (dh.C *ᵥ restrictTo (cellSet Gr I) x) y) ≤
        2 * |Ch| * wNorm (4 / 3) dh.mass (restrictTo (cellSet Gr I) x) := by
    intro I x
    set U := cellSet Gr I with hU
    set xr := restrictTo U x with hxr
    set Rw : Site l → ℝ := fun y => (1 + rhoSet d U y) ^ k with hRw
    set Rw' : Site l → ℝ := fun y => (1 + rhoSet d U y) ^ k' with hRw'
    set z : Site l → ℂ := fun b => (Real.sqrt (dh.y b) : ℂ) * xr b with hz
    set A : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • d.G with hA
    have hR1 : ∀ y, 1 ≤ 1 + rhoSet d U y := fun y => by
      have := es_rhoSet_nonneg d U y
      linarith
    obtain ⟨F1, F2⟩ := ct_fixednorm_cell dh hyh hβh hmh Rw xr
    have eW : (fun y => (((1 + rhoSet dh U y) ^ k : ℝ) : ℂ) * (dh.C *ᵥ xr) y) =
        fun a => ((Rw a : ℝ) : ℂ) * (dh.C *ᵥ xr) a := by
      funext y
      simp only [hρS, hRw]
    rw [eW, F1, F2, hhh, hββ]
    -- the order-`k'` bound at `d`, through (40.5)
    set z' : Site l → ℂ := fun b => ((Real.sqrt (dh.y b) / Real.sqrt (d.y b) : ℝ) : ℂ) * xr b
      with hz'
    have hz'r : restrictTo U z' = z' := by
      funext b
      simp only [restrictTo, hz', hxr]
      split_ifs <;> simp
    have hzz : (fun b => (Real.sqrt (d.y b) : ℂ) * z' b) = z := by
      funext b
      have hs : Real.sqrt (d.y b) ≠ 0 := (Real.sqrt_pos.2 (hy b)).ne'
      simp only [hz', hz]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hs]
    have hd := hCW d.C (Set.mem_insert _ _) I z'
    rw [hz'r] at hd
    obtain ⟨G1, G2⟩ := ct_fixednorm_cell d hy hβ hm Rw' z'
    have eW' : (fun y => (((1 + rhoSet d (cellSet Gr I) y) ^ k' : ℝ) : ℂ) * (d.C *ᵥ z') y) =
        fun a => ((Rw' a : ℝ) : ℂ) * (d.C *ᵥ z') a := rfl
    rw [eW', G1, G2, hzz] at hd
    set Zn := wNorm (4 / 3) (fun _ => d.h) z with hZn
    have hZn0 : 0 ≤ Zn := es_wn_nonneg _ (fun _ => hh.le) z
    have hd' := es_wn4_ge hh (hd.trans (mul_le_mul_of_nonneg_right (le_abs_self Ch) hZn0))
    apply es_wn4_le hh (by positivity)
    -- the resolvent identity applied to `z`
    set w : Site l → ℂ := A *ᵥ z with hw
    have hvec : ∀ a, (((d.β : ℂ) • dh.G) *ᵥ z) a = w a - ∑ x, dh.G a x * (B x * w x) := by
      intro a
      have e1 : ∀ b, (d.β : ℂ) * dh.G a b * z b = (d.β : ℂ) * d.G a b * z b -
          ∑ x, dh.G a x * (B x * ((d.β : ℂ) * d.G x b * z b)) := fun b => by
        rw [hent a b, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
      simp only [hw, hA, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_sub_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    set p : Site l → ℝ := fun x => Rw x * ‖w x‖ with hp
    set M : Site l → Site l → ℝ := fun a x => (1 + d.rho a x) ^ k * ‖dh.G a x‖ with hM
    have hp0 : ∀ x, 0 ≤ p x := fun x => mul_nonneg (pow_nonneg (by linarith [hR1 x]) _)
      (norm_nonneg _)
    have hM0 : ∀ a x, 0 ≤ M a x := fun a x =>
      mul_nonneg (pow_nonneg (by have := es_rho_nonneg d a x; linarith) _) (norm_nonneg _)
    have hRw_mul : ∀ a x, Rw a ≤ (1 + d.rho a x) ^ k * Rw x := fun a x => by
      simp only [hRw]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith [hR1 a]) ?_ k
      have h1 := es_rhoSet_tri d U a x
      have h2 := es_rho_nonneg d a x
      have h3 := es_rhoSet_nonneg d U x
      nlinarith
    have hpt : ∀ a, ‖((Rw a : ℝ) : ℂ) * (((d.β : ℂ) • dh.G) *ᵥ z) a‖ ≤
        p a + δ * ∑ x, M a x * p x := fun a => by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (by linarith [hR1 a]) _ : 0 ≤ Rw a),
        hvec a]
      have hRa : 0 ≤ Rw a := pow_nonneg (by linarith [hR1 a]) _
      have h1 : ‖w a - ∑ x, dh.G a x * (B x * w x)‖ ≤ ‖w a‖ + δ * ∑ x, ‖dh.G a x‖ * ‖w x‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, norm_mul]
        have := hB x
        calc ‖dh.G a x‖ * (‖B x‖ * ‖w x‖) = ‖B x‖ * (‖dh.G a x‖ * ‖w x‖) := by ring
          _ ≤ δ * (‖dh.G a x‖ * ‖w x‖) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h2 : Rw a * ∑ x, ‖dh.G a x‖ * ‖w x‖ ≤ ∑ x, M a x * p x := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [hM, hp]
        have := mul_le_mul_of_nonneg_right (hRw_mul a x)
          (mul_nonneg (norm_nonneg (dh.G a x)) (norm_nonneg (w x)))
        calc Rw a * (‖dh.G a x‖ * ‖w x‖) ≤ (1 + d.rho a x) ^ k * Rw x *
              (‖dh.G a x‖ * ‖w x‖) := this
          _ = _ := by ring
      calc Rw a * ‖w a - ∑ x, dh.G a x * (B x * w x)‖
          ≤ Rw a * (‖w a‖ + δ * ∑ x, ‖dh.G a x‖ * ‖w x‖) := mul_le_mul_of_nonneg_left h1 hRa
        _ = p a + δ * (Rw a * ∑ x, ‖dh.G a x‖ * ‖w x‖) := by simp only [hp]; ring
        _ ≤ p a + δ * ∑ x, M a x * p x := add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hδ)
    have hschur := es_schur M p hM0 hWk0 (fun a => hW a) (fun x => by
      calc ∑ a, M a x = ∑ a, (1 + d.rho x a) ^ k * ‖dh.G x a‖ :=
            Finset.sum_congr rfl fun a _ => by simp only [hM, detect_rho_comm d a x, hGhs a x]
        _ ≤ Wk := hW x)
    have hp4 : ∑ x, p x ^ 4 ≤ d.h * (|Ch| * Zn) ^ 4 := by
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) hd'
      have h1 : Rw x ≤ Rw' x := pow_le_pow_right₀ (hR1 x) hkk
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (by linarith [hR1 x]) _ : 0 ≤ Rw' x)]
      exact pow_le_pow_left₀ (hp0 x) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) 4
    have hδW4 : δ ^ 4 * (Wk ^ 3 * Wk) ≤ 1 := by
      have : δ ^ 4 * (Wk ^ 3 * Wk) = (δ * Wk) ^ 4 := by ring
      rw [this]
      exact pow_le_one₀ (mul_nonneg hδ hWk0) hδW
    calc ∑ a, ‖((Rw a : ℝ) : ℂ) * (((d.β : ℂ) • dh.G) *ᵥ z) a‖ ^ 4
        ≤ ∑ a, (p a + δ * ∑ x, M a x * p x) ^ 4 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hpt a) 4
      _ ≤ ∑ a, 8 * (p a ^ 4 + δ ^ 4 * (∑ x, M a x * p x) ^ 4) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have := es_add_four (p a) (δ * ∑ x, M a x * p x)
          have e : (δ * ∑ x, M a x * p x) ^ 4 = δ ^ 4 * (∑ x, M a x * p x) ^ 4 := mul_pow _ _ _
          rw [e] at this
          exact this
      _ = 8 * ((∑ a, p a ^ 4) + δ ^ 4 * ∑ a, (∑ x, M a x * p x) ^ 4) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 8 * ((∑ a, p a ^ 4) + δ ^ 4 * (Wk ^ 3 * Wk * ∑ x, p x ^ 4)) := by
          gcongr
      _ ≤ 8 * ((∑ a, p a ^ 4) + 1 * ∑ x, p x ^ 4) := by
          have h0 : 0 ≤ ∑ x, p x ^ 4 := Finset.sum_nonneg fun x _ => pow_nonneg (hp0 x) 4
          have := mul_le_mul_of_nonneg_right hδW4 h0
          rw [← mul_assoc]
          linarith
      _ = 16 * ∑ x, p x ^ 4 := by ring
      _ ≤ 16 * (d.h * (|Ch| * Zn) ^ 4) := mul_le_mul_of_nonneg_left hp4 (by norm_num)
      _ = d.h * (2 * |Ch| * Zn) ^ 4 := by ring
  intro S hS I x
  rcases hS with rfl | hS
  · exact main I x
  · rw [Set.mem_singleton_iff] at hS
    subst hS
    have hC := es_C_symm dh hGhs
    have e1 : wNorm 4 dh.mass (fun y => (((1 + rhoSet dh (cellSet Gr I) y) ^ k : ℝ) : ℂ) *
        (dh.Cᴴ *ᵥ restrictTo (cellSet Gr I) x) y) =
        wNorm 4 dh.mass (fun y => (((1 + rhoSet dh (cellSet Gr I) y) ^ k : ℝ) : ℂ) *
        (dh.C *ᵥ restrictTo (cellSet Gr I) (star x)) y) := by
      refine es_wNorm_congr _ _ fun y => ?_
      rw [es_Ch_mulVec dh hC, norm_mul, norm_mul, norm_star]
    have e2 : wNorm (4 / 3) dh.mass (restrictTo (cellSet Gr I) x) =
        wNorm (4 / 3) dh.mass (restrictTo (cellSet Gr I) (star x)) := by
      refine es_wNorm_congr _ _ fun y => ?_
      simp only [restrictTo, Pi.star_apply]
      split_ifs <;> simp
    rw [e1, e2]
    exact main I (star x)

end Cell

section Transfer

variable {l : ℕ} [NeZero l]

/-- A lattice square of side `R` has at most `R²` sites. -/
private lemma es_card_sqrW (x₀ y₀ : ZMod l) (R : ℕ) : ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ha
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have h1 := ZMod.val_injective l hab.1
      have h2 := ZMod.val_injective l hab.2
      exact Prod.ext (sub_left_inj.1 h1) (sub_left_inj.1 h2)
  rw [Finset.card_product, Finset.card_range] at h
  have : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]
  exact_mod_cast this

/-- (9.2) passes to a state with the same `h` whose field moves by at most `δ`, with the error
`e + δ`. -/
private lemma es_empErr (d dh : RespData l) (hh : dh.h = d.h) {m : ℂ} {ρ₀ e δ : ℝ} (hδ : 0 ≤ δ)
    (hν : ∀ a, ‖dh.ν a - d.ν a‖ ≤ δ) (hE : EmpErr d m ρ₀ e) : EmpErr dh m ρ₀ (e + δ) := by
  intro x₀ y₀ R hR
  have hell : ellOf dh = ellOf d := by simp only [ellOf, hh]
  rw [hell] at hR
  have h1 := hE x₀ y₀ R hR
  set S := sqrW x₀ y₀ R with hS
  set A := Real.sqrt (∑ a ∈ S, ‖d.ν a - m‖ ^ 2) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ a ∈ S, ‖d.ν a - m‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hcard := es_card_sqrW x₀ y₀ R
  have hcs : ∑ a ∈ S, ‖d.ν a - m‖ ≤ R * A := by
    have := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun a => ‖d.ν a - m‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    rw [Real.sqrt_le_left hR0]
    exact hcard
  have hpt : ∀ a, ‖dh.ν a - m‖ ≤ ‖d.ν a - m‖ + δ := fun a => by
    calc ‖dh.ν a - m‖ = ‖(d.ν a - m) + (dh.ν a - d.ν a)‖ := by ring_nf
      _ ≤ ‖d.ν a - m‖ + ‖dh.ν a - d.ν a‖ := norm_add_le _ _
      _ ≤ ‖d.ν a - m‖ + δ := add_le_add le_rfl (hν a)
  have hsum : ∑ a ∈ S, ‖dh.ν a - m‖ ^ 2 ≤ (A + δ * R) ^ 2 := by
    calc ∑ a ∈ S, ‖dh.ν a - m‖ ^ 2 ≤ ∑ a ∈ S, (‖d.ν a - m‖ + δ) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hpt a) 2
      _ = (∑ a ∈ S, ‖d.ν a - m‖ ^ 2) + 2 * δ * (∑ a ∈ S, ‖d.ν a - m‖) + S.card * δ ^ 2 := by
          simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ A ^ 2 + 2 * δ * (R * A) + (R : ℝ) ^ 2 * δ ^ 2 := by
          rw [hA2]
          have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * δ)
          have := mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)
          linarith
      _ = (A + δ * R) ^ 2 := by ring
  calc Real.sqrt (∑ a ∈ S, ‖dh.ν a - m‖ ^ 2) ≤ A + δ * R :=
        (Real.sqrt_le_left (by positivity)).2 hsum
    _ ≤ e * R + δ * R := add_le_add h1 le_rfl
    _ = (e + δ) * R := by ring

/-- The cell form is nonnegative for nonnegative masses. -/
private lemma es_form_nonneg (Gr : CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) : 0 ≤ Gr.form c f := by
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The form bounds (9.1) are monotone in the constants. -/
private lemma es_formBounds_mono (d : RespData l) (Gr : CellGrid l) {b B b' B' : ℝ}
    (hm : ∀ a, 0 ≤ d.mass a) (h : FormBounds d Gr b B) (hb : b' ≤ b) (hB : B ≤ B') :
    FormBounds d Gr b' B' := by
  intro f
  obtain ⟨h1, h2⟩ := h f
  have := es_form_nonneg Gr hm f
  exact ⟨(mul_le_mul_of_nonneg_right hb this).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hB this)⟩

/-- A site mass is at most the mass of its cell. -/
private lemma es_mass_le_cell (Gr : CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (a : Site l) : c a ≤ Gr.cellMass c (Gr.cell a) := by
  unfold CellGrid.cellMass
  have := Finset.single_le_sum (f := fun b => if Gr.cell b = Gr.cell a then c b else 0)
    (fun b _ => by split_ifs <;> simp [hc b]) (Finset.mem_univ a)
  simpa using this

/-- The operator bound is monotone in the constant. -/
private lemma es_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- (9.3) is monotone in the constant. -/
private lemma es_cw_mono (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a) {k : ℕ} {C C' : ℝ}
    (Gr : CellGrid l) (h : CellWeighted d k C Gr) (hC : C ≤ C') : CellWeighted d k C' Gr :=
  fun S hS I x => (h S hS I x).trans (mul_le_mul_of_nonneg_right hC (es_wn_nonneg _ hc _))

/-- `ρ^{4k} ≤ 1 + ρ^{4k'}` for `k ≤ k'`. -/
private lemma es_rho_pow {ρ : ℝ} (hρ : 0 ≤ ρ) {k k' : ℕ} (hk : k ≤ k') :
    ρ ^ (2 * (2 * k)) ≤ ρ ^ (2 * 0) + ρ ^ (2 * (2 * k')) := by
  rw [mul_zero, pow_zero]
  rcases le_total ρ 1 with h | h
  · have := pow_le_one₀ hρ h (n := 2 * (2 * k))
    linarith [pow_nonneg hρ (2 * (2 * k'))]
  · have := pow_le_pow_right₀ h (show 2 * (2 * k) ≤ 2 * (2 * k') by omega)
    linarith

/-- The moment and cell bounds of the entrance: from `ContGood` data of `d` (low moments, `J_{2k'}`
and (9.3) at order `k'`) to `J_j ≤ K_j + 1` on `low` and `EntranceHigh` at every `k ≤ k' − 10` for
a state `d̂` with the same `𝔪, β` and `Ĝ = G − Ĝ[B]G`, under explicit size conditions. -/
private lemma es_core (dd dh : RespData l) (hmm : dh.m = dd.m) (hββ : dh.β = dd.β)
    (hm : 0 < dd.m) (hβ : 0 < dd.β) (hy : ∀ a, 0 < dd.y a) (hyh : ∀ a, 0 < dh.y a)
    (Bv : Site l → ℂ) {δB η Λ Kc Ch C' : ℝ} (hBv : ∀ x, ‖Bv x‖ ≤ δB) (hδB : 0 ≤ δB)
    (hGG : dh.G = dd.G - dh.G * diagonal Bv * dd.G)
    (hGs : ∀ a b, dd.G a b = dd.G b a) (hGhs : ∀ a b, dh.G a b = dh.G b a)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hΛ0 : 0 ≤ Λ) {k' : ℕ}
    (hΛ : ∀ k, k + 3 ≤ k' → ∀ b, ∑ x, (1 + dd.rho b x) ^ k * ‖dd.G b x‖ ≤ Λ)
    (hδΛ : δB * Λ ≤ 1 / 2)
    (hsmall : 8 * (1 + 1 / η) ^ 3 * δB ^ 4 * Kc ^ 4 * (2 * Λ) ^ 4 ≤ η ^ 5 / 4)
    (hyup : ∀ x, dd.y x ≤ 1 / η) (hratio : ∀ a, dd.y a ≤ (1 + η) * dh.y a)
    (hylo : ∀ a, η / 2 ≤ dh.y a)
    (low : Finset ℕ) (Klow : ℕ → ℝ) (hk : 10 ≤ k') (hlow0 : 0 ∈ low)
    (hKc : ∀ j, (j ∈ low ∨ j ≤ 2 * k') → (2 : ℝ) ^ j ≤ Kc)
    (hlowJ : ∀ j ∈ low, dd.J j ≤ Klow j) (hJ2 : dd.J (2 * k') ≤ Ch)
    (Gr : CellGrid l) (hCW : CellWeighted dd k' Ch Gr)
    (h66 : 66 * η * ∑ j ∈ low, |Klow j| ≤ 1) (h66' : 66 * η ≤ 1)
    (hC' : 2 * (|Klow 0| + |Ch|) ≤ C') :
    (∀ j ∈ low, dh.J j ≤ Klow j + 1) ∧ ∀ k : ℕ, k + 10 ≤ k' → EntranceHigh dh k C' Gr := by
  have hh : 0 < dd.h := div_pos hβ hm
  have hhh : dh.h = dd.h := by simp only [RespData.h, hmm, hββ]
  have hres := es_entry dd.G dh.G Bv hBv hGG
  have hR0 : ∀ a b, 0 ≤ 1 + dd.rho a b := fun a b => by have := es_rho_nonneg dd a b; linarith
  have hα0 : ∀ x, ∑ b, ‖dd.G x b‖ ≤ Λ := fun x => by
    simpa using hΛ 0 (by omega) x
  have hWk : ∀ k, k + 3 ≤ k' → ∀ a, ∑ b, (1 + dd.rho a b) ^ k * ‖dh.G a b‖ ≤ 2 * Λ :=
    fun k hk a => es_l1 (fun a b => ‖dd.G a b‖) (fun a b => ‖dh.G a b‖)
      (fun a b => (1 + dd.rho a b) ^ k) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      (fun a b => pow_nonneg (hR0 a b) k) hδB hres
      (fun a x b => by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (hR0 a b) ?_ k
        have h1 := es_rho_tri dd a x b
        have h2 := es_rho_nonneg dd a x
        have h3 := es_rho_nonneg dd x b
        nlinarith)
      (hΛ k hk) hδΛ a
  have hY : ∀ a, ∑ x, ‖dh.G a x‖ ≤ 2 * Λ := fun a => by
    simpa using hWk 0 (by omega) a
  have hKc0 : 0 ≤ Kc := le_trans (by positivity) (hKc 0 (Or.inl hlow0))
  have hJp : ∀ (j : ℕ) {Jb : ℝ}, (j ∈ low ∨ j ≤ 2 * k') →
      (∀ x, ∑ b, dd.mass b * dd.rho x b ^ (2 * j) * dd.D x b ^ 2 ≤ Jb) →
      dh.J j ≤ (1 + 66 * η) * Jb := fun j Jb hj hS => by
    have hs : 8 * (1 + 1 / η) ^ 3 * δB ^ 4 * ((2 : ℝ) ^ j) ^ 4 * (2 * Λ) ^ 4 ≤ η ^ 5 / 4 := by
      refine le_trans ?_ hsmall
      have h4 : ((2 : ℝ) ^ j) ^ 4 ≤ Kc ^ 4 := pow_le_pow_left₀ (by positivity) (hKc j hj) 4
      have : 0 ≤ 8 * (1 + 1 / η) ^ 3 * δB ^ 4 := by positivity
      have h5 := mul_le_mul_of_nonneg_left h4 this
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    exact ciSup_le fun a => es_Jpair dd dh hmm hββ hm hβ hy hyh j hη hη2 hδB hΛ0 hres hGs hα0
      hY hS hyup hratio hylo hs a
  refine ⟨fun j hj => ?_, fun k hk10 => ⟨?_, ?_⟩⟩
  · have hS : ∀ x, ∑ b, dd.mass b * dd.rho x b ^ (2 * j) * dd.D x b ^ 2 ≤ Klow j :=
      fun x => (es_row_le_J dd j x).trans (hlowJ j hj)
    have hK0 : 0 ≤ Klow j := (es_row_nonneg dd hh.le j (Classical.arbitrary _)).trans (hS _)
    have hKm : Klow j ≤ ∑ i ∈ low, |Klow i| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Klow i|)
        (fun i _ => abs_nonneg _) hj)
    refine (hJp j (Or.inl hj) hS).trans ?_
    have : 66 * η * Klow j ≤ 1 :=
      (mul_le_mul_of_nonneg_left hKm (by positivity)).trans h66
    linarith
  · have hS : ∀ x, ∑ b, dd.mass b * dd.rho x b ^ (2 * (2 * k)) * dd.D x b ^ 2 ≤ Klow 0 + Ch := by
      intro x
      have h1 : ∑ b, dd.mass b * dd.rho x b ^ (2 * (2 * k)) * dd.D x b ^ 2 ≤
          (∑ b, dd.mass b * dd.rho x b ^ (2 * 0) * dd.D x b ^ 2) +
            ∑ b, dd.mass b * dd.rho x b ^ (2 * (2 * k')) * dd.D x b ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        have hc : 0 ≤ dd.mass b := mul_nonneg hh.le (sq_nonneg _)
        have := es_rho_pow (es_rho_nonneg dd x b) (show k ≤ k' by omega)
        have h2 := mul_le_mul_of_nonneg_left this hc
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (dd.D x b))
        linarith
      exact h1.trans (add_le_add ((es_row_le_J dd 0 x).trans (hlowJ 0 hlow0))
        ((es_row_le_J dd (2 * k') x).trans hJ2))
    have hJb0 : 0 ≤ Klow 0 + Ch :=
      (es_row_nonneg dd hh.le _ (Classical.arbitrary _)).trans (hS _)
    refine (hJp (2 * k) (Or.inr (by omega)) hS).trans ?_
    have h1 : (1 + 66 * η) * (Klow 0 + Ch) ≤ 2 * (Klow 0 + Ch) :=
      mul_le_mul_of_nonneg_right (by linarith) hJb0
    have h2 : Klow 0 + Ch ≤ |Klow 0| + |Ch| := add_le_add (le_abs_self _) (le_abs_self _)
    linarith
  · have hc : ∀ a, 0 ≤ dh.mass a := fun a => mul_nonneg (hhh ▸ hh.le) (sq_nonneg _)
    have hcw := es_cellpair dd dh hmm hββ hm hβ hy hyh Bv hBv hδB hGG hGhs
      (show k ≤ k' by omega) Gr hCW (hWk k (by omega)) (by linarith)
    exact es_cw_mono dh hc Gr hcw (le_trans (by linarith [abs_nonneg (Klow 0)]) hC')

end Transfer

section Sizes

/-- `η = b^{1/10}` with `ηX ≤ 1` for every `X ≤ BigC` when `b ≤ BigC^{-10}`. -/
private lemma es_eta {b BigC : ℝ} (hb : 0 < b) (hB : 0 < BigC) (hbb : b ≤ (1 / BigC) ^ 10) :
    ∃ η : ℝ, 0 < η ∧ η ^ 10 = b ∧ b ^ (-(1 / 10 : ℝ)) = 1 / η ∧ b ^ (3 / 2 : ℝ) = η ^ 15 ∧
      ∀ X, X ≤ BigC → η * X ≤ 1 := by
  refine ⟨b ^ (1 / 10 : ℝ), Real.rpow_pos_of_pos hb _, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  · rw [Real.rpow_neg hb.le]
    exact (one_div _).symm
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  · intro X hX
    have h1 : b ^ (1 / 10 : ℝ) ≤ ((1 / BigC) ^ 10) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow hb.le hbb (by norm_num)
    have h2 : ((1 / BigC) ^ 10) ^ (1 / 10 : ℝ) = 1 / BigC := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2] at h1
    have h0 : 0 ≤ b ^ (1 / 10 : ℝ) := (Real.rpow_pos_of_pos hb _).le
    calc b ^ (1 / 10 : ℝ) * X ≤ b ^ (1 / 10 : ℝ) * BigC := mul_le_mul_of_nonneg_left hX h0
      _ ≤ 1 / BigC * BigC := mul_le_mul_of_nonneg_right h1 hB.le
      _ = 1 := by field_simp

/-- The two smallness conditions of the transfer, for `δ ≤ 5η^{950}` and
`Λ = (A + 1)η^{-17}`. -/
private lemma es_sizes {η δB A4 Kc : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 ≤ A4)
    (hδB0 : 0 ≤ δB) (hδB : δB ≤ 5 * η ^ 950) (h1 : η * (10 * (A4 + 1)) ≤ 1)
    (h2 : η * (2560000 * Kc ^ 4 * (A4 + 1) ^ 4) ≤ 1) :
    δB * ((A4 + 1) * (1 / η) ^ 17) ≤ 1 / 2 ∧
      8 * (1 + 1 / η) ^ 3 * δB ^ 4 * Kc ^ 4 * (2 * ((A4 + 1) * (1 / η) ^ 17)) ^ 4 ≤ η ^ 5 / 4 := by
  have hι : η * (1 / η) = 1 := by field_simp
  have hι1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hcancel : ∀ p n : ℕ, η ^ (p + n) * (1 / η) ^ n = η ^ p := fun p n => by
    rw [pow_add, mul_assoc, ← mul_pow, hι, one_pow, mul_one]
  have hpowη : ∀ n : ℕ, 1 ≤ n → η ^ n ≤ η := fun n hn =>
    pow_le_of_le_one hη.le hη1 (by omega)
  constructor
  · calc δB * ((A4 + 1) * (1 / η) ^ 17) ≤ 5 * η ^ 950 * ((A4 + 1) * (1 / η) ^ 17) :=
          mul_le_mul_of_nonneg_right hδB (by positivity)
      _ = 5 * (A4 + 1) * (η ^ (933 + 17) * (1 / η) ^ 17) := by ring
      _ = 5 * (A4 + 1) * η ^ 933 := by rw [hcancel]
      _ ≤ 5 * (A4 + 1) * η := mul_le_mul_of_nonneg_left (hpowη _ (by norm_num)) (by positivity)
      _ ≤ 1 / 2 := by linarith
  · have e1 : (1 + 1 / η) ^ 3 ≤ 8 * (1 / η) ^ 3 := by
      have : 1 + 1 / η ≤ 2 * (1 / η) := by linarith
      calc (1 + 1 / η) ^ 3 ≤ (2 * (1 / η)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = 8 * (1 / η) ^ 3 := by ring
    have e2 : δB ^ 4 ≤ 625 * η ^ 3800 := by
      calc δB ^ 4 ≤ (5 * η ^ 950) ^ 4 := pow_le_pow_left₀ hδB0 hδB 4
        _ = 625 * η ^ 3800 := by ring
    have h5 : 0 ≤ η ^ 5 := by positivity
    have hP : 0 ≤ 640000 * Kc ^ 4 * (A4 + 1) ^ 4 := by positivity
    calc 8 * (1 + 1 / η) ^ 3 * δB ^ 4 * Kc ^ 4 * (2 * ((A4 + 1) * (1 / η) ^ 17)) ^ 4
        ≤ 8 * (8 * (1 / η) ^ 3) * (625 * η ^ 3800) * Kc ^ 4 *
            (2 * ((A4 + 1) * (1 / η) ^ 17)) ^ 4 := by gcongr
      _ = 640000 * Kc ^ 4 * (A4 + 1) ^ 4 * (η ^ (3729 + 71) * (1 / η) ^ 71) := by ring
      _ = 640000 * Kc ^ 4 * (A4 + 1) ^ 4 * η ^ 3729 := by rw [hcancel]
      _ ≤ 640000 * Kc ^ 4 * (A4 + 1) ^ 4 * (η * η ^ 5) := by
          refine mul_le_mul_of_nonneg_left ?_ hP
          have : η ^ 3724 ≤ η := hpowη _ (by norm_num)
          calc η ^ 3729 = η ^ 3724 * η ^ 5 := by ring
            _ ≤ η * η ^ 5 := mul_le_mul_of_nonneg_right this h5
      _ = η * (2560000 * Kc ^ 4 * (A4 + 1) ^ 4) * η ^ 5 / 4 := by ring
      _ ≤ 1 * η ^ 5 / 4 := by gcongr
      _ = η ^ 5 / 4 := by ring

end Sizes

section Field

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The field bounds at the shifted root: from `‖ν‖ + 1/Im ν ≤ env ≤ η^{-1}` and
`|ν' − ν| ≤ 4η^{950}`. -/
private lemma es_field {ν ν' : Site l → ℂ} {η env : ℝ} (hη : 0 < η) (hη16 : 16 * η ≤ 1)
    (hy : ∀ a, 0 < (ν a).im) (hfield : ∀ a, ‖ν a‖ + 1 / (ν a).im ≤ env) (henv : env ≤ 1 / η)
    (hδ : ∀ a, ‖ν' a - ν a‖ ≤ 4 * η ^ 950) :
    (∀ a, η ≤ (ν a).im) ∧ (∀ a, (ν a).im ≤ 1 / η) ∧ (∀ a, η / 2 ≤ (ν' a).im) ∧
      (∀ a, (ν a).im ≤ (1 + η) * (ν' a).im) ∧
      ∀ a, ‖ν' a‖ + 1 / (ν' a).im ≤ (1 + η ^ 10) * env := by
  have hη1 : η ≤ 1 := by linarith
  have hpowη : ∀ n : ℕ, 1 ≤ n → η ^ n ≤ η := fun n hn =>
    pow_le_of_le_one hη.le hη1 (by omega)
  have hylo : ∀ a, η ≤ (ν a).im := fun a => by
    have h1 : 1 / (ν a).im ≤ 1 / η := by
      have := hfield a
      linarith [norm_nonneg (ν a)]
    rw [div_le_div_iff₀ (hy a) hη] at h1
    linarith
  have hyup : ∀ a, (ν a).im ≤ 1 / η := fun a => by
    have h1 := hfield a
    have h2 : (ν a).im ≤ ‖ν a‖ := Complex.im_le_norm _
    have h3 : 0 < 1 / (ν a).im := by have := hy a; positivity
    linarith
  have henv2 : 2 ≤ env := by
    obtain ⟨a⟩ : Nonempty (Site l) := inferInstance
    have h1 := hfield a
    have h2 : (ν a).im ≤ ‖ν a‖ := Complex.im_le_norm _
    have h3 : 2 ≤ (ν a).im + 1 / (ν a).im := by
      have := hy a
      rw [← sub_nonneg]
      have e : (ν a).im + 1 / (ν a).im - 2 = ((ν a).im - 1) ^ 2 / (ν a).im := by
        field_simp
        ring
      rw [e]
      positivity
    linarith
  have hyd : ∀ a, (ν a).im ≤ (ν' a).im + 4 * η ^ 950 := fun a => by
    have h1 := Complex.abs_im_le_norm (ν' a - ν a)
    rw [Complex.sub_im] at h1
    linarith [neg_abs_le ((ν' a).im - (ν a).im), hδ a]
  have hsm1 : 4 * η ^ 950 ≤ η * (η / 2) := by
    have h2 : η ^ 948 ≤ η := hpowη _ (by norm_num)
    have h4 : 0 ≤ η ^ 2 := sq_nonneg _
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : η ^ 950 = η ^ 2 * η ^ 948 := by ring
    have h7 : η * η * η ≤ η * η * (1 / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 : η ^ 2 * η = η * η * η := by ring
    have h9 : η * (η / 2) = η * η * (1 / 2) := by ring
    have h10 : 0 ≤ η * η := by positivity
    linarith
  have hylo' : ∀ a, η / 2 ≤ (ν' a).im := fun a => by
    have h1 := hyd a
    have h2 := hylo a
    have : η * (η / 2) ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_right hη1 (by linarith : (0 : ℝ) ≤ η / 2)
      linarith
    linarith
  refine ⟨hylo, hyup, hylo', fun a => ?_, fun a => ?_⟩
  · have h1 := hyd a
    have h2 : η * (η / 2) ≤ η * (ν' a).im := mul_le_mul_of_nonneg_left (hylo' a) hη.le
    linarith
  · have hya := hy a
    have hyha : 0 < (ν' a).im := lt_of_lt_of_le (by positivity) (hylo' a)
    have h1 : ‖ν' a‖ ≤ ‖ν a‖ + 4 * η ^ 950 := by
      have := norm_le_norm_add_norm_sub' (ν' a) (ν a)
      linarith [hδ a]
    have h2 : 1 / (ν' a).im ≤ 1 / (ν a).im + 4 * η ^ 950 / (η * (η / 2)) := by
      have e : 1 / (ν' a).im = 1 / (ν a).im + ((ν a).im - (ν' a).im) / ((ν a).im * (ν' a).im) := by
        field_simp
        ring
      rw [e]
      refine add_le_add le_rfl ?_
      have hden : η * (η / 2) ≤ (ν a).im * (ν' a).im :=
        mul_le_mul (hylo a) (hylo' a) (by positivity) hya.le
      calc ((ν a).im - (ν' a).im) / ((ν a).im * (ν' a).im)
          ≤ 4 * η ^ 950 / ((ν a).im * (ν' a).im) :=
            div_le_div_of_nonneg_right (by linarith [hyd a]) (by positivity)
        _ ≤ 4 * η ^ 950 / (η * (η / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have h3 : 4 * η ^ 950 + 4 * η ^ 950 / (η * (η / 2)) ≤ η ^ 10 * env := by
      have e : 4 * η ^ 950 / (η * (η / 2)) = 8 * η ^ 948 := by
        field_simp
        ring
      rw [e]
      have h4 : η ^ 950 ≤ η ^ 948 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
      have h5 : η ^ 938 ≤ η := hpowη _ (by norm_num)
      have h10 : 0 ≤ η ^ 10 := by positivity
      have e2 : η ^ 948 = η ^ 10 * η ^ 938 := by ring
      have h6 : η ^ 10 * η ^ 938 ≤ η ^ 10 * (1 / 16) :=
        mul_le_mul_of_nonneg_left (by linarith) h10
      have h7 : η ^ 10 * 2 ≤ η ^ 10 * env := mul_le_mul_of_nonneg_left henv2 h10
      linarith
    have h4 := hfield a
    calc ‖ν' a‖ + 1 / (ν' a).im ≤ (‖ν a‖ + 1 / (ν a).im) +
          (4 * η ^ 950 + 4 * η ^ 950 / (η * (η / 2))) := by linarith
      _ ≤ env + η ^ 10 * env := add_le_add h4 h3
      _ = (1 + η ^ 10) * env := by ring

/-- The weighted row sums `∑_x (1 + ρ_cx)^k |G_cx|`, `k ≤ k' − 3`, are at most
`(A + 1)η^{-17}`, from `h ≥ η^{15}`, `β ≥ c_κ²η^{10}`, the masses `≤ 𝔪_hi`, and `J_0, J_{2k'}`. -/
private lemma es_Lambda (d : RespData l) (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m)
    {η cκ mhi K0 K2 : ℝ} {k' : ℕ} (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < cκ)
    (hh : η ^ 15 ≤ d.h) (hβlo : cκ ^ 2 * η ^ 10 ≤ d.β) (hmass : ∀ c, d.mass c ≤ mhi)
    (hJ0 : ∀ c, ∑ x, d.mass x * d.rho c x ^ (2 * 0) * d.D c x ^ 2 ≤ K0)
    (hJ2 : ∀ c, ∑ x, d.mass x * d.rho c x ^ (2 * (2 * k')) * d.D c x ^ 2 ≤ K2)
    (hK : 0 ≤ K0 + K2) (hmhi : 0 ≤ mhi) :
    ∀ k, k + 3 ≤ k' → ∀ c, ∑ x, (1 + d.rho c x) ^ k * ‖d.G c x‖ ≤
      (4096 * 2 ^ (4 * k') * mhi * (K0 + K2) / cκ ^ 4 + 1) * (1 / η) ^ 17 := by
  intro k hk3 c
  set ι : ℝ := 1 / η with hιdef
  have hι : η * ι = 1 := by rw [hιdef]; field_simp
  have hι1 : 1 ≤ ι := by rw [hιdef, le_div_iff₀ hη]; linarith
  have hcκ4 : 0 < cκ ^ 4 := by positivity
  set A4 : ℝ := 4096 * 2 ^ (4 * k') * mhi * (K0 + K2) / cκ ^ 4 with hA4
  have hA40 : 0 ≤ A4 := by positivity
  have hsq : η ^ 8 ≤ Real.sqrt d.h := by
    have h1 : η ^ 16 ≤ d.h := by
      have : η ^ 16 ≤ η ^ 15 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
      linarith
    calc η ^ 8 = Real.sqrt ((η ^ 8) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt d.h := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h1)
  have hL : ∀ c, ∑ x, 1 / (1 + d.rho c x) ^ 4 ≤ 16 * ι ^ 16 := fun c => by
    have hs : 0 < Real.sqrt d.h := lt_of_lt_of_le (by positivity) hsq
    have h1 := es_lattice c hs
    have h2 : 1 / Real.sqrt d.h ≤ ι ^ 8 := by
      rw [hιdef, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) hsq
    have h3 : 1 ≤ ι ^ 8 := one_le_pow₀ hι1
    calc ∑ x, 1 / (1 + d.rho c x) ^ 4 =
          ∑ x, 1 / (1 + (torusDist c x : ℝ) * Real.sqrt d.h) ^ 4 := rfl
      _ ≤ (2 * (1 + 1 / Real.sqrt d.h)) ^ 2 := h1
      _ ≤ (2 * (2 * ι ^ 8)) ^ 2 := by
          gcongr
          linarith
      _ = 16 * ι ^ 16 := by ring
  have hβ2 : cκ ^ 4 * η ^ 20 ≤ d.β ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hβlo 2
    calc cκ ^ 4 * η ^ 20 = (cκ ^ 2 * η ^ 10) ^ 2 := by ring
      _ ≤ d.β ^ 2 := this
  have h1 := es_alpha d hy hβ hm hk3 hL hJ0 hJ2 c
  have hmc : d.h * d.y c ^ 2 ≤ mhi := hmass c
  have hhy : d.h * d.y c ^ 2 / d.β ^ 2 ≤ mhi * ι ^ 20 / cκ ^ 4 := by
    have hβpos : 0 < d.β ^ 2 := by positivity
    rw [div_le_div_iff₀ hβpos hcκ4]
    have hi20 : ι ^ 20 * η ^ 20 = 1 := by rw [← mul_pow, mul_comm, hι, one_pow]
    calc d.h * d.y c ^ 2 * cκ ^ 4 ≤ mhi * cκ ^ 4 := mul_le_mul_of_nonneg_right hmc hcκ4.le
      _ = mhi * ι ^ 20 * (cκ ^ 4 * η ^ 20) := by
          rw [show mhi * ι ^ 20 * (cκ ^ 4 * η ^ 20) = mhi * cκ ^ 4 * (ι ^ 20 * η ^ 20) by ring,
            hi20, mul_one]
      _ ≤ mhi * ι ^ 20 * d.β ^ 2 := mul_le_mul_of_nonneg_left hβ2 (by positivity)
  have hΛ0 : 0 ≤ (A4 + 1) * ι ^ 17 := by positivity
  refine le_of_pow_le_pow_left₀ four_ne_zero hΛ0 (h1.trans ?_)
  calc (16 * ι ^ 16) ^ 3 * (2 ^ (4 * k') * (d.h * d.y c ^ 2 / d.β ^ 2 * (K0 + K2)))
      ≤ (16 * ι ^ 16) ^ 3 * (2 ^ (4 * k') * (mhi * ι ^ 20 / cκ ^ 4 * (K0 + K2))) := by
        gcongr
    _ = A4 * ι ^ 68 := by rw [hA4]; ring
    _ ≤ (A4 + 1) ^ 4 * ι ^ 68 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : A4 + 1 ≤ (A4 + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
    _ = ((A4 + 1) * ι ^ 17) ^ 4 := by ring

end Field

/-- The entrance of the second real interval: a state with `ContGood` at
order `k'` and a real shift `u`, `‖u‖ ≤ b^{100}`, of `Z` satisfies `EntranceLow` and, at every
order `k ≤ k' − 10`, `EntranceHigh` with a constant `C'` fixed before `b`. -/
theorem ct_entrance_of_contGood (q₁ ρ₀ ε₁ bf Bf mlo mhi Chigh Cm ym κm κp cκ : ℝ)
    (low : Finset ℕ) (Klow : ℕ → ℝ) (k' : ℕ) (hq : 0 ≤ q₁ ∧ q₁ < 1) (hρ : 0 < ρ₀)
    (hb : 0 < bf ∧ bf ≤ Bf) (hm : 0 < mlo ∧ mlo ≤ mhi) (hk : 10 ≤ k')
    (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < cκ ∧ cκ ≤ 1) (hlow : 0 ∈ low) :
    ∃ b₀ C' : ℝ, 0 < b₀ ∧ 0 < C' ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (l : ℕ) [NeZero l], 1 + Real.log ((l : ℝ) ^ 2) ≤ b ^ (-(1 / 2 : ℝ)) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (i env : ℝ) (m : ℂ)
      (Gr : CellGrid l), RealSym H0 → |E| ≤ 4 → 0 < γ → (Z, i) ∈ rootDomain' H0 E γ →
      cκ ^ 2 * b ≤ remVar γ i → remVar γ i ≤ 1 → b ^ (3 / 2 : ℝ) ≤ (stateData' H0 E γ (Z, i)).h →
      ‖m‖ ≤ Cm → ym ≤ m.im →
      ContGood (stateData' H0 E γ (Z, i)) q₁ m ρ₀ ε₁ bf Bf mlo mhi Gr low Klow k' Chigh env →
      env ≤ b ^ (-(1 / 10 : ℝ)) → Gr.Comparable κm κp (ellOf (stateData' H0 E γ (Z, i))) →
    ∀ u : Site l → ℝ, (∀ x, |u x| ≤ b ^ (100 : ℕ)) →
      (Z + u, i) ∈ rootDomain' H0 E γ ∧
      (∀ qin εi Kf : ℝ, q₁ + b ^ (80 : ℕ) < qin → qin < 1 →
        (1 + b) * env ≤ Kf * Real.exp (εi * i) →
        EntranceLow (stateData' H0 E γ (Z + u, i)) i qin εi Kf Cm ym m ρ₀
          (ε₁ + 4 * b ^ (95 : ℕ)) (bf / 2) (2 * Bf) κm κp Gr low (fun j => Klow j + 1)) ∧
      ∀ k : ℕ, k + 10 ≤ k' → EntranceHigh (stateData' H0 E γ (Z + u, i)) k C' Gr := by
  obtain ⟨b₁, hb₁, -, hshift⟩ := ct_shift q₁ cκ hq hc
  obtain ⟨b₂, hb₂, hform⟩ := ct_form_shift q₁ cκ hq hc
  have hmhi : 0 < mhi := lt_of_lt_of_le hm.1 hm.2
  obtain ⟨A4, hA4⟩ : ∃ A4 : ℝ,
      A4 = 4096 * 2 ^ (4 * k') * mhi * (|Klow 0| + |Chigh|) / cκ ^ 4 := ⟨_, rfl⟩
  have hA40 : 0 ≤ A4 := by rw [hA4]; have := hc.1; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 ^ (low.sup id + 2 * k') := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨Kmax, hKmax⟩ : ∃ Kmax : ℝ, Kmax = ∑ j ∈ low, |Klow j| := ⟨_, rfl⟩
  have hKmax0 : 0 ≤ Kmax := by rw [hKmax]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have hq1 : 0 < 1 - q₁ := by linarith [hq.2]
  obtain ⟨BigC, hBig⟩ : ∃ BigC : ℝ, BigC = 2 + 2 / (1 - q₁) + 10 * (A4 + 1) +
      2560000 * Kc ^ 4 * (A4 + 1) ^ 4 + 66 * (Kmax + 1) + 200 * (1 + 8 / mlo) := ⟨_, rfl⟩
  have t1 : 0 ≤ 2 / (1 - q₁) := by positivity
  have t2 : 0 ≤ 10 * (A4 + 1) := by positivity
  have t3 : 0 ≤ 2560000 * Kc ^ 4 * (A4 + 1) ^ 4 := by positivity
  have t4 : 0 ≤ 66 * (Kmax + 1) := by positivity
  have t5 : 0 ≤ 200 * (1 + 8 / mlo) := by have := hm.1; positivity
  have hBig2 : 2 ≤ BigC := by rw [hBig]; linarith
  have hBig0 : 0 < BigC := by linarith
  refine ⟨min (min b₁ b₂) ((1 / BigC) ^ 10), 2 * (|Klow 0| + |Chigh|) + 1,
    lt_min (lt_min hb₁ hb₂) (by positivity), by positivity, ?_⟩
  intro b hb0 hbb l _ hvol H0 E γ Z i env m Gr hH0 _ hγ hdom hβlo hβ1 hhlo hmC hym hCG henv
    hcomp u hu
  have hbb₁ : b ≤ b₁ := hbb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbb₂ : b ≤ b₂ := hbb.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨η, hη0, hη10, hbinv, hb32, hηX⟩ := es_eta hb0 hBig0 (hbb.trans (min_le_right _ _))
  have hη66 : η * (66 * (Kmax + 1)) ≤ 1 := hηX _ (by rw [hBig]; linarith)
  have hη66' : 66 * η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 66 ≤ 66 * (Kmax + 1) by linarith) hη0.le
    linarith
  have hη2 : η ≤ 1 / 2 := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hpowη : ∀ n : ℕ, 1 ≤ n → η ^ n ≤ η := fun n hn =>
    pow_le_of_le_one hη0.le hη1 (by omega)
  have hbη : ∀ n : ℕ, b ^ n = η ^ (10 * n) := fun n => by rw [← hη10, ← pow_mul]
  -- the state at `(Z, i)`
  obtain ⟨β, hβdef⟩ : ∃ β, β = remVar γ i := ⟨_, rfl⟩
  rw [← hβdef] at hβlo hβ1
  have hβ0 : 0 < β := lt_of_lt_of_le (by have := hc.1; positivity) hβlo
  obtain ⟨Hm, hHm⟩ : ∃ Hm, Hm = respHam' H0 Z := ⟨_, rfl⟩
  have hHmR : RealSym Hm := hHm ▸ ⟨es_herm hH0 Z, es_real hH0 Z⟩
  obtain ⟨ν0, q0, hgr⟩ := hdom
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = rootField' H0 E γ (Z, i) := ⟨_, rfl⟩
  have hrf := (rootField_eq' (p := (Z, i)) hH0 hgr hγ).2
  have hν : IsPositiveRoot Hm E β ν := by
    rw [hνdef, hrf, hHm, hβdef]
    exact hgr.1
  obtain ⟨D0, hD0⟩ : ∃ D0 : RespData l, D0 = ⟨1 / γ, β, (fieldPencil Hm E β ν)⁻¹, ν⟩ :=
    ⟨_, rfl⟩
  have hD0e : stateData' H0 E γ (Z, i) = D0 := by
    rw [hD0, hHm, hνdef, hβdef]
    rfl
  rw [hD0e] at hCG hcomp hhlo
  obtain ⟨hgap, hemp, hFB, hcellm, hlowJ, hJ2, -, hCW, hfield⟩ := hCG
  have hm0 : 0 < D0.m := by rw [hD0]; change (0 : ℝ) < 1 / γ; positivity
  have hDβ : D0.β = β := by rw [hD0]
  have hDν : D0.ν = ν := by rw [hD0]
  have hDG : D0.G = (fieldPencil Hm E β ν)⁻¹ := by rw [hD0]
  have hy : ∀ a, 0 < D0.y a := fun a => by
    change 0 < (D0.ν a).im
    rw [hDν]
    exact hν.2.2 a
  have hmass0 : ∀ a, 0 ≤ D0.mass a := fun a =>
    mul_nonneg (div_pos (hDβ ▸ hβ0) hm0).le (sq_nonneg _)
  rw [hDβ, hDG] at hgap
  -- the shifted root
  have hfield0 : ∀ a, ‖ν a‖ + 1 / (ν a).im ≤ env := fun a => by
    have := hfield a
    change ‖D0.ν a‖ + 1 / (D0.ν a).im ≤ env at this
    rw [hDν] at this
    exact this
  have hfield' : ∀ x, ‖ν x‖ + 1 / (ν x).im ≤ b ^ (-(1 / 10 : ℝ)) := fun x =>
    (hfield0 x).trans henv
  obtain ⟨ν', hν', hdist, -, hgap', -⟩ := hshift b hb0 hbb₁ l hvol β hβlo hβ1 Hm E ν hHmR hν
    hgap hfield' (fun x => ((u x : ℝ) : ℂ)) (b ^ 100)
    (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hu x) le_rfl
  have hδ : ∀ x, ‖ν' x - ν x‖ ≤ 4 * b ^ 95 := fun x => by
    refine (hdist x).trans (le_of_eq ?_)
    rw [Real.rpow_neg hb0.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : b ^ 100 = b ^ 5 * b ^ 95 := by ring
    rw [this]
    field_simp
  have hδη : (4 : ℝ) * b ^ 95 = 4 * η ^ 950 := by rw [hbη]
  have hHu : respHam' H0 (Z + u) = Hm + diagonal fun x => ((u x : ℝ) : ℂ) := by
    rw [hHm]
    exact es_respHam_add H0 Z u
  have hb80 : b ^ 80 ≤ η := by rw [hbη]; exact hpowη _ (by norm_num)
  have hq80 : q₁ + b ^ 80 < 1 := by
    have h1 : η * (2 / (1 - q₁)) ≤ 1 := hηX _ (by rw [hBig]; linarith)
    have h2 : η * 2 ≤ 1 - q₁ := by
      rw [mul_div_assoc', div_le_one hq1] at h1
      exact h1
    linarith
  have hq80' : 0 ≤ q₁ + b ^ 80 := add_nonneg hq.1 (by positivity)
  have hgr' : IsGappedRoot (respHam' H0 (Z + u, i).1) E (remVar γ (Z + u, i).2) (q₁ + b ^ 80)
      ν' := by
    change IsGappedRoot (respHam' H0 (Z + u)) E (remVar γ i) (q₁ + b ^ 80) ν'
    rw [hHu, ← hβdef]
    exact ⟨hν', hq80', hq80, hgap'⟩
  obtain ⟨hdom', hrf'⟩ := rootField_eq' (p := (Z + u, i)) hH0 hgr' hγ
  obtain ⟨D1, hD1⟩ : ∃ D1 : RespData l, D1 = ⟨1 / γ, β,
      (fieldPencil (Hm + diagonal fun x => ((u x : ℝ) : ℂ)) E β ν')⁻¹, ν'⟩ := ⟨_, rfl⟩
  have hD1e : stateData' H0 E γ (Z + u, i) = D1 := by
    rw [hD1]
    change (⟨1 / γ, remVar γ i, (fieldPencil (respHam' H0 (Z + u)) E (remVar γ i)
      (rootField' H0 E γ (Z + u, i)))⁻¹, rootField' H0 E γ (Z + u, i)⟩ : RespData l) = _
    rw [hrf', hHu, ← hβdef]
  rw [hD1e]
  have hD1ν : D1.ν = ν' := by rw [hD1]
  have hyh : ∀ a, 0 < D1.y a := fun a => by
    change 0 < (D1.ν a).im
    rw [hD1ν]
    exact hν'.2.2 a
  -- the field at `(Z + u, i)`
  have hδ' : ∀ a, ‖ν' a - ν a‖ ≤ 4 * η ^ 950 := fun a => (hδ a).trans_eq hδη
  obtain ⟨hylo, hyup, hylo', hratio, hfield1⟩ := es_field hη0 (by linarith)
    (fun a => hν.2.2 a) hfield0 (henv.trans_eq hbinv) hδ'
  -- the resolvent identity and the symmetries
  obtain ⟨Bv, hBvdef⟩ : ∃ Bv : Site l → ℂ,
      Bv = fun x => ((u x : ℝ) : ℂ) - (β : ℂ) * (ν' x - ν x) := ⟨_, rfl⟩
  have hpen := es_pencil_diff Hm (fun x => ((u x : ℝ) : ℂ)) E β ν ν'
  have hGG : D1.G = D0.G - D1.G * diagonal Bv * D0.G := by
    rw [hD1, hDG, hBvdef]
    change (fieldPencil (Hm + diagonal fun x => ((u x : ℝ) : ℂ)) E β ν')⁻¹ =
      (fieldPencil Hm E β ν)⁻¹ - (fieldPencil (Hm + diagonal fun x => ((u x : ℝ) : ℂ)) E β ν')⁻¹ *
        diagonal _ * (fieldPencil Hm E β ν)⁻¹
    rw [hpen]
    exact es_resolvent _ _ hν.1 (by rw [← hpen]; exact hν'.1)
  have hGs : ∀ a c, D0.G a c = D0.G c a := fun a c => by
    rw [hDG]
    exact root_resolvent_symm hHmR.1 hHmR.2 hν.1 c a
  have hGhs : ∀ a c, D1.G a c = D1.G c a := fun a c => by
    have h1 : (Hm + diagonal fun x => ((u x : ℝ) : ℂ)).IsHermitian :=
      hHu ▸ es_herm hH0 (Z + u)
    have h2 : ∀ x z, ((Hm + diagonal fun x => ((u x : ℝ) : ℂ)) x z).im = 0 :=
      hHu ▸ es_real hH0 (Z + u)
    rw [hD1]
    exact root_resolvent_symm h1 h2 hν'.1 c a
  have hBv : ∀ x, ‖Bv x‖ ≤ b ^ 100 + 4 * b ^ 95 := fun x => by
    rw [hBvdef]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hu x
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
      calc β * ‖ν' x - ν x‖ ≤ 1 * (4 * b ^ 95) :=
            mul_le_mul hβ1 (hδ x) (norm_nonneg _) zero_le_one
        _ = 4 * b ^ 95 := one_mul _
  have hδB0 : (0 : ℝ) ≤ b ^ 100 + 4 * b ^ 95 := by positivity
  have hδBη : b ^ 100 + 4 * b ^ 95 ≤ 5 * η ^ 950 := by
    have h1 : b ^ 100 ≤ η ^ 950 := by
      rw [hbη]
      exact pow_le_pow_of_le_one hη0.le hη1 (by norm_num)
    linarith
  -- the moment bounds at `(Z, i)`
  have hJ0 : ∀ c, ∑ x, D0.mass x * D0.rho c x ^ (2 * 0) * D0.D c x ^ 2 ≤ |Klow 0| :=
    fun c => ((es_row_le_J D0 0 c).trans (hlowJ 0 hlow)).trans (le_abs_self _)
  have hJ2' : ∀ c, ∑ x, D0.mass x * D0.rho c x ^ (2 * (2 * k')) * D0.D c x ^ 2 ≤ |Chigh| :=
    fun c => ((es_row_le_J D0 (2 * k') c).trans hJ2).trans (le_abs_self _)
  have hΛ := es_Lambda D0 hy (hDβ ▸ hβ0) hm0 hη0 hη1 hc.1 (hb32 ▸ hhlo)
    (by rw [hDβ, hη10]; exact hβlo)
    (fun c => (es_mass_le_cell Gr hmass0 c).trans (hcellm (Gr.cell c)).2) hJ0 hJ2'
    (by positivity) hmhi.le
  rw [← hA4] at hΛ
  obtain ⟨hδΛ, hsmall⟩ := es_sizes (Kc := Kc) hη0 hη1 hA40 hδB0 hδBη
    (hηX _ (by rw [hBig]; linarith)) (hηX _ (by rw [hBig]; linarith))
  have hKcj : ∀ j, (j ∈ low ∨ j ≤ 2 * k') → (2 : ℝ) ^ j ≤ Kc := fun j hj => by
    rw [hKc]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases hj with hj | hj
    · have := Finset.le_sup (f := id) hj
      simp only [id] at this
      omega
    · omega
  have h66 : 66 * η * ∑ j ∈ low, |Klow j| ≤ 1 := by
    rw [← hKmax]
    have := mul_le_mul_of_nonneg_left (show Kmax ≤ Kmax + 1 by linarith)
      (by positivity : (0 : ℝ) ≤ 66 * η)
    linarith
  have hyup' : ∀ x, D0.y x ≤ 1 / η := fun x => by
    change (D0.ν x).im ≤ _
    rw [hDν]
    exact hyup x
  have hratio' : ∀ a, D0.y a ≤ (1 + η) * D1.y a := fun a => by
    change (D0.ν a).im ≤ (1 + η) * (D1.ν a).im
    rw [hDν, hD1ν]
    exact hratio a
  have hylo'' : ∀ a, η / 2 ≤ D1.y a := fun a => by
    change _ ≤ (D1.ν a).im
    rw [hD1ν]
    exact hylo' a
  obtain ⟨hlowJ', hhigh⟩ := es_core D0 D1 (by rw [hD0, hD1]) (by rw [hD0, hD1]) hm0
    (hDβ ▸ hβ0) hy hyh Bv hBv hδB0 hGG hGs hGhs hη0 hη2 (by positivity) hΛ hδΛ hsmall hyup'
    hratio' hylo'' low Klow hk hlow hKcj hlowJ hJ2 Gr hCW h66 hη66'
    (C' := 2 * (|Klow 0| + |Chigh|) + 1) (by linarith)
  refine ⟨hdom', fun qin εi Kf hqin hqin1 hKf => ?_, hhigh⟩
  -- the low entrance data
  have hν'30 : ∀ x, ‖ν' x - ν x‖ ≤ b ^ 30 := fun x => by
    refine (hδ' x).trans ?_
    rw [hbη]
    have : η ^ 650 ≤ η := hpowη _ (by norm_num)
    have h0 : 0 ≤ η ^ (10 * 30) := by positivity
    calc 4 * η ^ 950 = η ^ (10 * 30) * (4 * η ^ 650) := by ring
      _ ≤ η ^ (10 * 30) * 1 := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = η ^ (10 * 30) := mul_one _
  have hmlo : ∀ I, mlo ≤ Gr.cellMass
      (RespData.mass ⟨1 / γ, β, (fieldPencil Hm E β ν)⁻¹, ν⟩) I := fun I => by
    rw [← hD0]
    exact (hcellm I).1
  have hFB0 : FormBounds ⟨1 / γ, β, (fieldPencil Hm E β ν)⁻¹, ν⟩ Gr bf Bf := by
    rw [← hD0]
    exact hFB
  have hcomp0 : Gr.Comparable κm κp (ellOf D0) := hcomp
  have hFB' := hform b hb0 hbb₂ l hvol (1 / γ) β (by positivity) hβlo hβ1 Hm E ν ν' hHmR hν hgap
    hfield' u (b ^ 100) hu le_rfl hν' hν'30 Gr κm κp (ellOf D0) bf Bf mlo hcomp0 hb.1.le hm.1
    hFB0 hmlo
  rw [← hD1] at hFB'
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 100 * b ^ 90 * (1 + 8 / mlo) := ⟨_, rfl⟩
  rw [← hεdef] at hFB'
  have hε : ε ≤ 1 / 2 := by
    have h1 : η * (200 * (1 + 8 / mlo)) ≤ 1 := hηX _ (by rw [hBig]; linarith)
    have h2 : b ^ 90 ≤ η := by rw [hbη]; exact hpowη _ (by norm_num)
    have h3 : 0 ≤ 1 + 8 / mlo := by have := hm.1; positivity
    have := mul_le_mul_of_nonneg_right h2 h3
    rw [hεdef]
    linarith
  have hε0 : 0 ≤ ε := by rw [hεdef]; have := hm.1; positivity
  have hDm1 : 0 < D1.m := by rw [hD1]; change (0 : ℝ) < 1 / γ; positivity
  have hDβ1 : 0 < D1.β := by rw [hD1]; exact hβ0
  have hmass1 : ∀ a, 0 ≤ D1.mass a := fun a =>
    mul_nonneg (div_pos hDβ1 hDm1).le (sq_nonneg _)
  have hbf : bf / 2 ≤ bf * (1 - ε) := by
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - ε by linarith) hb.1.le
    linarith
  have hBf : Bf * (1 + ε) ≤ 2 * Bf := by
    have := mul_le_mul_of_nonneg_left (show 1 + ε ≤ 2 by linarith) (hb.1.le.trans hb.2)
    linarith
  have hgap1 : OpNormLe (analyticQ D1.G D1.β) qin := by
    rw [hD1]
    exact es_op_mono hq80' hqin.le hgap'
  have hh : D1.h = D0.h := by rw [hD0, hD1]; rfl
  have hcomp1 : Gr.Comparable κm κp (ellOf D1) := by
    have hell : ellOf D1 = ellOf D0 := by simp only [ellOf, hh]
    rw [hell]
    exact hcomp
  refine ⟨hgap1, fun a => ⟨hyh a, ?_⟩, ⟨hmC, hym, ?_⟩, hcomp1,
    es_formBounds_mono D1 Gr hmass1 hFB' hbf hBf, hlowJ'⟩
  · -- the field
    change ‖D1.ν a‖ + 1 / (D1.ν a).im ≤ Kf * Real.exp (εi * i)
    rw [hD1ν, hη10] at *
    exact (hfield1 a).trans hKf
  · -- (9.2) at the shifted state
    refine es_empErr D0 D1 hh (by positivity) (fun a => ?_) hemp
    rw [hD1ν, hDν]
    exact hδ a

end Anderson2D.Native
