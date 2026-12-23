module

public import Anderson2D.Spatial.FormEquiv

/-!
# Steps of the low-mode bound along a track

The estimates behind the low-mode bound (6.20) of §6.2.9 [sc-B3-5]: the pull-back
along a track with its norm comparisons, the jump bounds at returns, the bound (A16-16-618) of
§6.2.8 [sc-A16-5] on a comparable grid, the chain (6.19) of the cell norm `B`
along the pull-back, and the transport estimate (6.18).
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

variable {l : ℕ} [NeZero l]

section CompactBasics

/-- Strictly increasing node times are monotone on `0 … k`. -/
theorem compact_mono (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1)) :
    ∀ i j, i ≤ j → j ≤ k → T.s i ≤ T.s j := by
  intro i j hij hjk
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge j i with h | h
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl
    · exact (ih h (by omega)).trans (hs j (by omega)).le

/-- The epoch of node `j` (§6.2.2): `s_0 + 2m log 2 ≤ s_j < s_0 + 2(m + 1) log 2`. -/
theorem compact_epoch_spec (T : Track l) (j : ℕ) (h : T.s 0 ≤ T.s j) :
    T.s 0 + 2 * (T.epoch j : ℝ) * Real.log 2 ≤ T.s j ∧
      T.s j < T.s 0 + 2 * ((T.epoch j : ℝ) + 1) * Real.log 2 := by
  have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  have hx : 0 ≤ (T.s j - T.s 0) / (2 * Real.log 2) := div_nonneg (by linarith) hl.le
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((T.s j - T.s 0) / (2 * Real.log 2))
  have e : T.epoch j = ⌊(T.s j - T.s 0) / (2 * Real.log 2)⌋₊ := rfl
  rw [← e, le_div_iff₀ hl] at h1
  rw [← e, div_lt_iff₀ hl] at h2
  constructor <;> nlinarith

/-- Epochs are monotone in the node time. -/
theorem compact_epoch_mono (T : Track l) {i j : ℕ} (h : T.s i ≤ T.s j) :
    T.epoch i ≤ T.epoch j :=
  Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith)
    (by have := Real.log_pos one_lt_two; linarith))

/-- Node `0` lies in epoch `0`. -/
theorem compact_epoch_zero (T : Track l) : T.epoch 0 = 0 := by
  simp [Track.epoch]

/-- The epoch grows by at most one per step when the steps are at most `1 < 2 log 2`. -/
theorem compact_epoch_succ (T : Track l) {k j : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1) (hj : j < k) :
    T.epoch (j + 1) ≤ T.epoch j + 1 := by
  have hl2 : 1 ≤ 2 * Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this; linarith
  have hl : 0 < 2 * Real.log 2 := by linarith
  have h0 : T.s 0 ≤ T.s j := compact_mono T hs 0 j (Nat.zero_le _) hj.le
  have hx : 0 ≤ (T.s j - T.s 0) / (2 * Real.log 2) := div_nonneg (by linarith) hl.le
  have hm := hmesh j hj
  unfold Track.epoch
  rw [← Nat.floor_add_one hx]
  refine Nat.floor_le_floor ?_
  rw [div_add_one hl.ne', div_le_div_iff_of_pos_right hl]
  linarith

/-- (6.1) as a two-sided comparison of the weights between node `v` and the incoming trace at
`w`, with no return strictly between. -/
theorem compact_drift (T : Track l) {k v w : ℕ} {η : ℝ} (hvw : v < w) (hwk : w ≤ k)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hret : ∀ j ∈ T.ret, ¬ (v < j ∧ j < w)) (a : Site l) :
    (T.pre w).c a ≤ Real.exp (η - (1 - η) * (T.s w - T.s v)) * (T.dat v).c a ∧
      (T.dat v).c a ≤ Real.exp ((1 + η) * (T.s w - T.s v) + η) * (T.pre w).c a := by
  have h := hmd v w hvw hwk hret a
  have hcv := (hM v (by omega)).1.1 a
  have hcw := (hM w hwk).2.1 a
  have hq := div_pos hcw hcv
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hlog : Real.log ((T.pre w).c a / (T.dat v).c a) ≤ η - (1 - η) * (T.s w - T.s v) := by
      linarith
    have := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hq, div_le_iff₀ hcv] at this
    exact this
  · have hlog : -((1 + η) * (T.s w - T.s v) + η) ≤ Real.log ((T.pre w).c a / (T.dat v).c a) := by
      linarith
    have h3 := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hq, le_div_iff₀ hcv] at h3
    have e : (T.dat v).c a = Real.exp ((1 + η) * (T.s w - T.s v) + η) *
        (Real.exp (-((1 + η) * (T.s w - T.s v) + η)) * (T.dat v).c a) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- A finite set of nodes whose times lie in `[α, β]` with gaps at least `d₀ > 0` has at most
`1 + (β − α)/d₀` elements. -/
theorem compact_card_le (t : ℕ → ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) (A : Finset ℕ)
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

/-- `D` is symmetric under the Markov property. -/
theorem compact_D_symm {d : SpatialData l} (hd : d.IsMarkov) (a b : Site l) :
    d.D a b = d.D b a := by
  have := congrFun (congrFun hd.2.1 b) a
  rw [Matrix.transpose_apply] at this
  exact this

/-- The Laplacian of Markov data is symmetric: `vᵀ𝓛w = wᵀ𝓛v`. -/
theorem compact_dot_symm (d : SpatialData l) (hDs : d.Dᵀ = d.D) (v w : Site l → ℝ) :
    v ⬝ᵥ (d.Lap *ᵥ w) = w ⬝ᵥ (d.Lap *ᵥ v) := by
  have hsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    have := congrFun (congrFun hDs a) b
    simpa [Matrix.transpose_apply] using this
  have hL : d.Lapᵀ = d.Lap := by
    rw [SpatialData.Lap, Matrix.transpose_sub, Matrix.diagonal_transpose]
    congr 1
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, hsym]
    ring
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL, dotProduct_comm]

/-- `xᵀ𝓛y = ⟨x, y⟩_c − ⟨x, Py⟩_c`. -/
theorem compact_lap_eq (d : SpatialData l) (x y : Site l → ℝ) :
    x ⬝ᵥ (d.Lap *ᵥ y) =
      (∑ a, d.c a * x a * y a) - ∑ a, d.c a * x a * ∑ b, d.D a b * d.c b * y b := by
  simp only [SpatialData.Lap, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  · simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The energy of Markov data is nonnegative. -/
theorem compact_energy_nonneg (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    0 ≤ d.energy f := by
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
  have h3 : 0 ≤ ∑ a, ∑ b, K a b * (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le) (sq_nonneg _)
  have h4 : ∑ a, ∑ b, K a b * (f a - f b) ^ 2 =
      (∑ a, ∑ b, K a b * f a ^ 2) + (∑ a, ∑ b, K a b * f b ^ 2) -
        2 * ∑ a, ∑ b, K a b * f a * f b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hE]
  linarith

/-- The Cauchy–Schwarz inequality for the energy of Markov data:
`|xᵀ𝓛y| ≤ √(E(x)E(y))`. -/
theorem compact_energy_cs (d : SpatialData l) (hd : d.IsMarkov) (x y : Site l → ℝ) :
    |x ⬝ᵥ (d.Lap *ᵥ y)| ≤ Real.sqrt (d.energy x * d.energy y) := by
  have hquad : ∀ t : ℝ, 0 ≤ d.energy y * (t * t) + 2 * (x ⬝ᵥ (d.Lap *ᵥ y)) * t + d.energy x := by
    intro t
    have h := compact_energy_nonneg d hd (x + t • y)
    simp only [SpatialData.energy, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h ⊢
    rw [compact_dot_symm d hd.2.1 y x] at h
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  exact Real.abs_le_sqrt (by nlinarith)

/-- The weighted Cauchy–Schwarz inequality: `|∑ c x y| ≤ √(∑ c x²) √(∑ c y²)` for `c ≥ 0`. -/
theorem compact_wcs {ι : Type*} (s : Finset ι) (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    |∑ i ∈ s, c i * x i * y i| ≤
      Real.sqrt (∑ i ∈ s, c i * x i ^ 2) * Real.sqrt (∑ i ∈ s, c i * y i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _))]
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i) * x i)
    (fun i => Real.sqrt (c i) * y i)
  have e1 : ∀ i, Real.sqrt (c i) * x i * (Real.sqrt (c i) * y i) = c i * x i * y i := fun i => by
    have := Real.mul_self_sqrt (hc i)
    calc _ = (Real.sqrt (c i) * Real.sqrt (c i)) * x i * y i := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (v : ι → ℝ) i, (Real.sqrt (c i) * v i) ^ 2 = c i * v i ^ 2 := fun v i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  simp only [e1, e2] at h
  exact h

/-- Minkowski's inequality for finite sums. -/
theorem compact_l2_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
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

/-- Minkowski's inequality for the weighted norm `√(∑_a c(a) f_a²)`, `c ≥ 0`. -/
theorem compact_wnorm_add (c x y : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    Real.sqrt (∑ a, c a * (x a + y a) ^ 2) ≤
      Real.sqrt (∑ a, c a * x a ^ 2) + Real.sqrt (∑ a, c a * y a ^ 2) := by
  have e : ∀ v : Site l → ℝ, ∑ a, c a * v a ^ 2 = ∑ a, (Real.sqrt (c a) * v a) ^ 2 :=
    fun v => Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hc a)]
  rw [e, e, e]
  refine le_of_eq_of_le ?_ (compact_l2_add Finset.univ (fun a => Real.sqrt (c a) * x a)
    (fun a => Real.sqrt (c a) * y a))
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The weighted norm of a finite sum is at most the sum of the norms. -/
theorem compact_wnorm_sum {ι : Type*} (S : Finset ι) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (y : ι → Site l → ℝ) :
    Real.sqrt (∑ a, c a * (∑ i ∈ S, y i) a ^ 2) ≤ ∑ i ∈ S, Real.sqrt (∑ a, c a * y i a ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (le_of_eq_of_le ?_ (compact_wnorm_add c (y i) (∑ j ∈ S, y j) hc)).trans
      (add_le_add le_rfl ih)
    simp only [Pi.add_apply]

/-- `(∑ x_i)² ≤ (∑ Δ_i)(∑ B_i)` when `0 ≤ x_i`, `x_i² ≤ Δ_i B_i`, `Δ_i, B_i ≥ 0`. -/
theorem compact_sum_cs {ι : Type*} (s : Finset ι) (x Δ B : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hΔ : ∀ i ∈ s, 0 ≤ Δ i) (hB : ∀ i ∈ s, 0 ≤ B i) (h : ∀ i ∈ s, x i ^ 2 ≤ Δ i * B i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, Δ i) * ∑ i ∈ s, B i := by
  have h1 : ∑ i ∈ s, x i ≤ ∑ i ∈ s, Real.sqrt (Δ i) * Real.sqrt (B i) :=
    Finset.sum_le_sum fun i hi => by
      rw [← Real.sqrt_mul (hΔ i hi), ← Real.sqrt_sq (hx i hi)]
      exact Real.sqrt_le_sqrt (h i hi)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (Δ i)) fun i => Real.sqrt (B i)
  have e1 : ∑ i ∈ s, Real.sqrt (Δ i) ^ 2 = ∑ i ∈ s, Δ i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hΔ i hi)
  have e2 : ∑ i ∈ s, Real.sqrt (B i) ^ 2 = ∑ i ∈ s, B i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hB i hi)
  rw [e1, e2] at h2
  have h0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  exact (pow_le_pow_left₀ h0 h1 2).trans h2

/-- The Cauchy–Schwarz inequality on an interval: `(∫_a^b g)² ≤ (b − a)∫_a^b g²`. -/
theorem compact_int_cs {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun u => g u ^ 2) volume a b) :
    (∫ u in a..b, g u) ^ 2 ≤ (b - a) * ∫ u in a..b, g u ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hba : 0 < b - a := by linarith
  set I := ∫ u in a..b, g u with hI
  set m := I / (b - a) with hm
  have h0 : 0 ≤ ∫ u in a..b, (g u - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
  have e : (∫ u in a..b, (g u - m) ^ 2) = (∫ u in a..b, g u ^ 2) - 2 * m * I + m ^ 2 * (b - a) := by
    have : ∀ u, (g u - m) ^ 2 = (g u ^ 2 - 2 * m * g u) + m ^ 2 := fun u => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h0
  have hmI : m * (b - a) = I := div_mul_cancel₀ _ hba.ne'
  have : 0 ≤ (b - a) * ((∫ u in a..b, g u ^ 2) - 2 * m * I + m ^ 2 * (b - a)) :=
    mul_nonneg hba.le h0
  nlinarith

/-- A function that agrees on `(a, b)` with a function continuous on `[a, b]` is integrable on
`[a, b]`. -/
theorem compact_ii_of_eqOn {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (h : Set.EqOn f g (Set.Ioo a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun h.symm measurableSet_Ioo

/-- On `(a, b)` the derivative of a function is its derivative within `[a, b]`. -/
theorem compact_deriv_eq {f : ℝ → Site l → ℝ} {a b : ℝ} :
    Set.EqOn (deriv f) (derivWithin f (Set.Icc a b)) (Set.Ioo a b) :=
  fun _ hu => (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)).symm

/-- One coordinate of a `C¹` step: `(f(b)_s − f(a)_s)² ≤ (b − a)∫_a^b ḟ_s²`, with the
integrability of `ḟ_s²`. -/
theorem compact_coord_sq (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (s : Site l) :
    IntervalIntegrable (fun t => deriv f t s ^ 2) volume a b ∧
      (f b s - f a s) ^ 2 ≤ (b - a) * ∫ t in a..b, deriv f t s ^ 2 := by
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hsc : ContinuousOn (fun u => derivWithin f (Set.Icc a b) u s) (Set.Icc a b) :=
    (continuous_apply s).comp_continuousOn hd
  have hint : IntervalIntegrable (fun t => deriv f t s) volume a b :=
    compact_ii_of_eqOn hab.le hsc fun u hu => by simp only [compact_deriv_eq hu]
  have hint2 : IntervalIntegrable (fun t => deriv f t s ^ 2) volume a b :=
    compact_ii_of_eqOn hab.le (hsc.pow 2) fun u hu => by
      simp only [compact_deriv_eq hu]; rfl
  refine ⟨hint2, ?_⟩
  have hftc : ∫ t in a..b, deriv f t s = f b s - f a s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      ((continuous_apply s).comp_continuousOn hf.continuousOn) (fun t ht => ?_) hint
    have hdf : DifferentiableAt ℝ f t :=
      (hf.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    exact (hasDerivAt_pi.1 hdf.hasDerivAt) s
  rw [← hftc]
  exact compact_int_cs hab.le hint hint2

/-- A `C¹` step moves by at most what its speed allows in a weighted norm:
`∑_s c_s (f(b)_s − f(a)_s)² ≤ (b − a)∫_a^b ∑_s c_s ḟ_s²`, `c ≥ 0`. -/
theorem compact_move_sq (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (c : Site l → ℝ) (hc : ∀ s, 0 ≤ c s) :
    ∑ s, c s * (f b s - f a s) ^ 2 ≤ (b - a) * ∫ t in a..b, ∑ s, c s * deriv f t s ^ 2 := by
  rw [intervalIntegral.integral_finsetSum fun s _ =>
    ((compact_coord_sq f hab hf s).1.const_mul (c s)), Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have := (compact_coord_sq f hab hf s).2
  nlinarith [hc s]

end CompactBasics

section CompactPull

/-- The map of node `j`: the jump map `𝒯_j` at a return, the identity otherwise. -/
def compact_step (T : Track l) (j : ℕ) (x : Site l → ℝ) : Site l → ℝ :=
  if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c x else x

/-- The pull-back of a field on step `j` to step `p` through the jump maps of the returns in
`(p, j]`, the earliest on the left. -/
def compact_pull (T : Track l) (p : ℕ) : ℕ → (Site l → ℝ) → Site l → ℝ
  | 0, x => x
  | j + 1, x => if j + 1 ≤ p then x else compact_pull T p j (compact_step T (j + 1) x)

/-- The pull-back to step `p` is the identity on steps `j ≤ p`. -/
theorem compact_pull_le (T : Track l) {p j : ℕ} (h : j ≤ p) (x : Site l → ℝ) :
    compact_pull T p j x = x := by
  cases j with
  | zero => rfl
  | succ j => simp [compact_pull, h]

/-- One step of the pull-back: `Φ_{j+1} = Φ_j ∘ 𝒯_{j+1}` for `p ≤ j`. -/
theorem compact_pull_succ (T : Track l) {p j : ℕ} (h : p ≤ j) (x : Site l → ℝ) :
    compact_pull T p (j + 1) x = compact_pull T p j (compact_step T (j + 1) x) := by
  simp [compact_pull, show ¬ (j + 1 ≤ p) by omega]

/-- The cell mean is additive: `⟨f − g⟩_I = ⟨f⟩_I − ⟨g⟩_I`. -/
theorem compact_mean_sub (G : CellGrid l) (c f g : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) :
    G.cellMean c (f - g) I = G.cellMean c f I - G.cellMean c g I := by
  unfold CellGrid.cellMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [mul_sub]

/-- The jump map is additive: `𝒯(f − g) = 𝒯f − 𝒯g`. -/
theorem compact_jump_sub (G : CellGrid l) (cm cp f g : Site l → ℝ) :
    G.jumpMap cm cp (f - g) = G.jumpMap cm cp f - G.jumpMap cm cp g := by
  funext a
  simp only [CellGrid.jumpMap, compact_mean_sub, Pi.sub_apply]
  ring

/-- The node map is additive. -/
theorem compact_step_sub (T : Track l) (j : ℕ) (x y : Site l → ℝ) :
    compact_step T j (x - y) = compact_step T j x - compact_step T j y := by
  unfold compact_step
  split_ifs
  · exact compact_jump_sub _ _ _ _ _
  · rfl

/-- The pull-back is additive. -/
theorem compact_pull_sub (T : Track l) (p : ℕ) :
    ∀ j (x y : Site l → ℝ), compact_pull T p j (x - y) = compact_pull T p j x - compact_pull T p j y
  | 0, x, y => rfl
  | j + 1, x, y => by
    simp only [compact_pull]
    split_ifs
    · rfl
    · rw [compact_step_sub, compact_pull_sub T p j]

/-- The pull-back of `0` is `0`. -/
theorem compact_pull_zero (T : Track l) (p j : ℕ) : compact_pull T p j 0 = 0 := by
  have := compact_pull_sub T p j 0 0
  rw [sub_self] at this
  rw [this, sub_self]

/-- With no return in `(q, j]`, the pull-back of step `j` is that of step `q`. -/
theorem compact_pull_noret (T : Track l) {p q j : ℕ} (hpq : p ≤ q) (hqj : q ≤ j)
    (hr : ∀ i ∈ T.ret, q < i → i ≤ j → False) (x : Site l → ℝ) :
    compact_pull T p j x = compact_pull T p q x := by
  induction j, hqj using Nat.le_induction with
  | base => rfl
  | succ j hqj ih =>
    have hstep : compact_step T (j + 1) x = x := by
      unfold compact_step
      have : j + 1 ∉ T.ret := fun h => hr _ h (by omega) le_rfl
      simp only [this, ↓reduceIte]
    rw [compact_pull_succ T (by omega), hstep, ih (fun i hi h1 h2 => hr i hi h1 (by omega))]

/-- The last return in `(p, j]`, or `p` if there is none. -/
def compact_last (T : Track l) (p j : ℕ) : ℕ :=
  (insert p (T.ret.filter fun i => p < i ∧ i ≤ j)).sup id

/-- The last return `r` in `(p, j]` (or `r = p`) lies in `[p, j]`, is `p` or a return
after `p`, and no return lies in `(r, j]`. -/
theorem compact_last_spec (T : Track l) {p j : ℕ} (hpj : p ≤ j) :
    p ≤ compact_last T p j ∧ compact_last T p j ≤ j ∧
      (compact_last T p j = p ∨ (compact_last T p j ∈ T.ret ∧ p < compact_last T p j)) ∧
      ∀ i ∈ T.ret, compact_last T p j < i → i ≤ j → False := by
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup
    (insert p (T.ret.filter fun i => p < i ∧ i ≤ j)) (Finset.insert_nonempty _ _) id
  have hle : ∀ i ∈ insert p (T.ret.filter fun i => p < i ∧ i ≤ j), i ≤ compact_last T p j :=
    fun i hi => Finset.le_sup (f := id) hi
  have he' : compact_last T p j = q := he
  have hp := hle p (Finset.mem_insert_self _ _)
  refine ⟨hp, ?_, ?_, fun i hi h1 h2 => ?_⟩
  · rw [he']
    rcases Finset.mem_insert.1 hq with h | h
    · omega
    · exact (Finset.mem_filter.1 h).2.2
  · rw [he']
    rcases Finset.mem_insert.1 hq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.1⟩
  · have := hle i (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, by omega, h2⟩))
    omega

/-- A pointwise bound `c ≤ E c'` of the weights gives `‖x‖²_c ≤ E‖x‖²_{c'}`. -/
theorem compact_sq_mono (c c' : Site l → ℝ) (E : ℝ) (h : ∀ a, c a ≤ E * c' a)
    (x : Site l → ℝ) : ∑ a, c a * x a ^ 2 ≤ E * ∑ a, c' a * x a ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have := mul_le_mul_of_nonneg_right (h a) (sq_nonneg (x a))
  linarith

/-- `‖x‖² ≥ 0` for positive weights. -/
theorem compact_sqNorm_nonneg (d : SpatialData l) (hd : ∀ a, 0 < d.c a) (x : Site l → ℝ) :
    0 ≤ d.sqNorm x :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hd a).le (sq_nonneg _)

/-- From the step data at `q` to the step data at `j ≥ q` with no return in `(q, j]`:
`‖x‖²_{c_q} ≤ e^{(1+η)(s_j − s_q) + η}‖x‖²_{c_j}`. -/
theorem compact_dat_le (T : Track l) {k q j : ℕ} {η : ℝ} (hT : T.Consistent)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hη : 0 ≤ η) (hqj : q ≤ j) (hjk : j ≤ k) (hr : ∀ i ∈ T.ret, q < i → i ≤ j → False)
    (x : Site l → ℝ) :
    (T.dat q).sqNorm x ≤ Real.exp ((1 + η) * (T.s j - T.s q) + η) * (T.dat j).sqNorm x := by
  rcases hqj.eq_or_lt with h | h
  · subst h
    have h0 := compact_sqNorm_nonneg (T.dat q) (hM q hjk).1.1 x
    have : 1 ≤ Real.exp ((1 + η) * (T.s q - T.s q) + η) := Real.one_le_exp (by simp [hη])
    nlinarith
  · have hjr : j ∉ T.ret := fun hj => hr j hj h le_rfl
    have e : T.dat j = T.pre j := (hT j hjr).symm
    rw [e]
    exact compact_sq_mono _ _ _ (fun a => (compact_drift T h hjk hM hmd
      (fun i hi hi' => hr i hi hi'.1 hi'.2.le) a).2) x

/-- From the incoming trace at `w` to the step data at `q < w` with no return strictly between:
`‖x‖²_{c_w^−} ≤ e^{η − (1−η)(s_w − s_q)}‖x‖²_{c_q}`. -/
theorem compact_pre_le (T : Track l) {k q w : ℕ} {η : ℝ}
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hqw : q < w) (hwk : w ≤ k) (hr : ∀ i ∈ T.ret, q < i → i < w → False) (x : Site l → ℝ) :
    (T.pre w).sqNorm x ≤ Real.exp (η - (1 - η) * (T.s w - T.s q)) * (T.dat q).sqNorm x :=
  compact_sq_mono _ _ _ (fun a => (compact_drift T hqw hwk hM hmd
    (fun i hi hi' => hr i hi hi'.1 hi'.2) a).1) x

/-- The returns in `(p, j]` after the last one, `q`, are those in `(p, q − 1]` and `q`. -/
theorem compact_filter_last (T : Track l) {p q j : ℕ} (hq : q ∈ T.ret) (hpq : p < q)
    (hqj : q ≤ j) (hr : ∀ i ∈ T.ret, q < i → i ≤ j → False) :
    T.ret.filter (fun i => p < i ∧ i ≤ j) =
      insert q (T.ret.filter fun i => p < i ∧ i ≤ q - 1) ∧
      q ∉ T.ret.filter (fun i => p < i ∧ i ≤ q - 1) := by
  constructor
  · ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, h1, h2⟩
      by_cases hiq : i = q
      · exact Or.inl hiq
      · refine Or.inr ⟨hi, h1, ?_⟩
        by_contra h
        exact hr i hi (by omega) h2
    · rintro (rfl | ⟨hi, h1, h2⟩)
      · exact ⟨hq, hpq, hqj⟩
      · exact ⟨hi, h1, by omega⟩
  · simp only [Finset.mem_filter]
    omega

/-- The sharp upper comparison of norms along the pull-back:
`‖Φ_j x‖²_{c_p} ≤ e^{η(2r + 1) + η(s_j − s_p) + C_J∑λ + (s_j − s_p)}‖x‖²_{c_j}`, `r` the number of
returns in `(p, j]` and `∑λ` their errors, when every such jump has
`‖𝒯x‖²_{c⁻} ≤ (1 + C_Jλ)‖x‖²_{c⁺}`. -/
theorem compact_upper (T : Track l) {k p : ℕ} {η CJ : ℝ} (lam : ℕ → ℝ) (hT : T.Consistent)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hη : 0 ≤ η)
    (hJ : ∀ q ∈ T.ret, p < q → q < k → ∀ x, (T.pre q).sqNorm
      ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) ≤ (1 + CJ * lam q) * (T.dat q).sqNorm x) :
    ∀ j, p ≤ j → j < k → ∀ x, (T.dat p).sqNorm (compact_pull T p j x) ≤
      Real.exp (η * (2 * ((T.ret.filter fun i => p < i ∧ i ≤ j).card : ℝ) + 1) +
        η * (T.s j - T.s p) + CJ * (∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ j), lam i) +
          (T.s j - T.s p)) * (T.dat j).sqNorm x := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hpj hjk x
  obtain ⟨hq1, hq2, hq3, hq4⟩ := compact_last_spec T hpj
  set q := compact_last T p j with hqdef
  have hpull : compact_pull T p j x = compact_pull T p q x := compact_pull_noret T hq1 hq2 hq4 x
  have hpos : ∀ i ≤ k, ∀ y, 0 ≤ (T.dat i).sqNorm y := fun i hi y =>
    compact_sqNorm_nonneg _ (hM i hi).1.1 y
  have hposp : ∀ i ≤ k, ∀ y, 0 ≤ (T.pre i).sqNorm y := fun i hi y =>
    compact_sqNorm_nonneg _ (hM i hi).2.1 y
  rcases hq3 with hqp | ⟨hqr, hpq⟩
  · rw [hpull, hqp, compact_pull_le T le_rfl]
    have hR : T.ret.filter (fun i => p < i ∧ i ≤ j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi h1 h2
      exact hq4 i hi (by omega) h2
    rw [hR, Finset.card_empty, Finset.sum_empty]
    have h := compact_dat_le T hT hM hmd hη hpj hjk.le
      (fun i hi h1 h2 => hq4 i hi (by omega) h2) x
    refine h.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  · have hq0 : 0 < q := by omega
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hpr : p ≤ r := by omega
    have hpull2 : compact_pull T p q x =
        compact_pull T p r ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) := by
      rw [hr, compact_pull_succ T hpr]
      congr 1
      unfold compact_step
      rw [← hr]
      simp only [hqr, ↓reduceIte]
    set y := (T.grid q).jumpMap (T.pre q).c (T.dat q).c x with hy
    have IH := ih r (by omega) hpr (by omega) y
    have hd1 : (T.dat r).sqNorm y ≤
        Real.exp ((1 + η) * (T.s q - T.s r) + η) * (T.pre q).sqNorm y :=
      compact_sq_mono _ _ _ (fun a => (compact_drift T (show r < q by omega) (by omega)
        hM hmd (fun i _ hi' => by omega) a).2) y
    have hjq := hJ q hqr hpq (by omega) x
    have hjq' : (T.pre q).sqNorm y ≤ Real.exp (CJ * lam q) * (T.dat q).sqNorm x := by
      refine hjq.trans (mul_le_mul_of_nonneg_right ?_ (hpos q (by omega) x))
      have := Real.add_one_le_exp (CJ * lam q)
      linarith
    have hd2 := compact_dat_le T hT hM hmd hη hq2 hjk.le hq4 x
    obtain ⟨hRj, hqnot⟩ := compact_filter_last T hqr hpq hq2 hq4
    have hr1 : r = q - 1 := by omega
    rw [hpull, hpull2]
    refine IH.trans ?_
    rw [hRj, Finset.card_insert_of_notMem hqnot, Finset.sum_insert hqnot, ← hr1]
    set c0 := ((T.ret.filter fun i => p < i ∧ i ≤ r).card : ℝ)
    set S0 := ∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ r), lam i
    have hE1 := Real.exp_pos (η * (2 * c0 + 1) + η * (T.s r - T.s p) + CJ * S0 + (T.s r - T.s p))
    calc Real.exp (η * (2 * c0 + 1) + η * (T.s r - T.s p) + CJ * S0 + (T.s r - T.s p)) *
          (T.dat r).sqNorm y
        ≤ Real.exp (η * (2 * c0 + 1) + η * (T.s r - T.s p) + CJ * S0 + (T.s r - T.s p)) *
          (Real.exp ((1 + η) * (T.s q - T.s r) + η) * (Real.exp (CJ * lam q) * (Real.exp ((1 + η) *
              (T.s j - T.s q) + η) * (T.dat j).sqNorm x))) := by
          refine mul_le_mul_of_nonneg_left (hd1.trans (mul_le_mul_of_nonneg_left
            (hjq'.trans (mul_le_mul_of_nonneg_left hd2 (Real.exp_pos _).le))
            (Real.exp_pos _).le)) hE1.le
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- The sharp lower comparison of norms along the pull-back: for `p < w ≤ k`,
`‖x‖²_{c_w^−} ≤ e^{η(r + 1) + η(s_w − s_p) + 2C_J∑λ − (s_w − s_p)}‖Φ_{w−1}x‖²_{c_p}`, `r` the number
of returns in `(p, w)`, when every such jump has `‖x‖²_{c⁺} ≤ (1 + 2C_Jλ)‖𝒯x‖²_{c⁻}`. -/
theorem compact_lower (T : Track l) {k p : ℕ} {η CJ : ℝ} (lam : ℕ → ℝ)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hJ : ∀ q ∈ T.ret, p < q → q < k → ∀ x, (T.dat q).sqNorm x ≤
      (1 + 2 * CJ * lam q) * (T.pre q).sqNorm ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x)) :
    ∀ w, p < w → w ≤ k → ∀ x, (T.pre w).sqNorm x ≤
      Real.exp (η * (((T.ret.filter fun i => p < i ∧ i ≤ w - 1).card : ℝ) + 1) +
        η * (T.s w - T.s p) + 2 * CJ * (∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ w - 1), lam i) -
          (T.s w - T.s p)) * (T.dat p).sqNorm (compact_pull T p (w - 1) x) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro hpw hwk x
  obtain ⟨hq1, hq2, hq3, hq4⟩ := compact_last_spec T (show p ≤ w - 1 by omega)
  set q := compact_last T p (w - 1) with hqdef
  have hpull : compact_pull T p (w - 1) x = compact_pull T p q x :=
    compact_pull_noret T hq1 hq2 hq4 x
  have hpos : ∀ i ≤ k, ∀ y, 0 ≤ (T.dat i).sqNorm y := fun i hi y =>
    compact_sqNorm_nonneg _ (hM i hi).1.1 y
  have hposp : ∀ i ≤ k, ∀ y, 0 ≤ (T.pre i).sqNorm y := fun i hi y =>
    compact_sqNorm_nonneg _ (hM i hi).2.1 y
  rcases hq3 with hqp | ⟨hqr, hpq⟩
  · rw [hpull, hqp, compact_pull_le T le_rfl]
    have hR : T.ret.filter (fun i => p < i ∧ i ≤ w - 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi h1 h2
      exact hq4 i hi (by omega) h2
    rw [hR, Finset.card_empty, Finset.sum_empty]
    have h := compact_pre_le T hM hmd hpw hwk (fun i hi h1 h2 => hq4 i hi (by omega) (by omega)) x
    refine h.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  · have hq0 : 0 < q := by omega
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hpr : p ≤ r := by omega
    have hpull2 : compact_pull T p q x =
        compact_pull T p r ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) := by
      rw [hr, compact_pull_succ T hpr]
      congr 1
      unfold compact_step
      rw [← hr]
      simp only [hqr, ↓reduceIte]
    set y := (T.grid q).jumpMap (T.pre q).c (T.dat q).c x with hy
    have IH := ih q (by omega) hpq (by omega) y
    rw [show q - 1 = r by omega] at IH
    have hd := compact_pre_le T hM hmd (show q < w by omega) hwk
      (fun i hi h1 h2 => hq4 i hi h1 (by omega)) x
    have hjq := hJ q hqr hpq (by omega) x
    have hjq' : (T.dat q).sqNorm x ≤ Real.exp (2 * CJ * lam q) * (T.pre q).sqNorm y := by
      refine hjq.trans (mul_le_mul_of_nonneg_right ?_ (hposp q (by omega) y))
      have := Real.add_one_le_exp (2 * CJ * lam q)
      linarith
    obtain ⟨hRj, hqnot⟩ := compact_filter_last T hqr hpq hq2 hq4
    rw [hpull, hpull2]
    refine hd.trans ?_
    rw [hRj, Finset.card_insert_of_notMem hqnot, Finset.sum_insert hqnot]
    set c0 := ((T.ret.filter fun i => p < i ∧ i ≤ q - 1).card : ℝ)
    set S0 := ∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ q - 1), lam i
    calc Real.exp (η - (1 - η) * (T.s w - T.s q)) * (T.dat q).sqNorm x
        ≤ Real.exp (η - (1 - η) * (T.s w - T.s q)) * (Real.exp (2 * CJ * lam q) *
          (Real.exp (η * (c0 + 1) + η * (T.s q - T.s p) + 2 * CJ * S0 - (T.s q - T.s p)) *
            (T.dat p).sqNorm (compact_pull T p r y))) := by
          refine mul_le_mul_of_nonneg_left (hjq'.trans (mul_le_mul_of_nonneg_left ?_
            (Real.exp_pos _).le)) (Real.exp_pos _).le
          have e : T.ret.filter (fun i => p < i ∧ i ≤ q - 1) =
              T.ret.filter (fun i => p < i ∧ i ≤ r) := by rw [show q - 1 = r by omega]
          simpa only [c0, S0, e] using IH
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- The pull-back telescopes along an admissible path:
`∑_{p ≤ j < k} Φ_j(z_j(s_{j+1}) − z_j(s_j)) = Φ_{k−1}z(t) − z_p(s_p)`. -/
theorem compact_tele (T : Track l) {k p : ℕ} (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z)
    (hpk : p < k) :
    ∑ j ∈ Finset.Ico p k, compact_pull T p j (z j (T.s (j + 1)) - z j (T.s j)) =
      compact_pull T p (k - 1) (z (k - 1) (T.s k)) - z p (T.s p) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = p + m + 1 := ⟨k - p - 1, by omega⟩
  clear hpk
  induction m with
  | zero =>
    simp only [add_zero, Finset.Ico_add_one_right_eq_Icc, Finset.Icc_self, Finset.sum_singleton,
      Nat.add_sub_cancel]
    rw [compact_pull_le T le_rfl, compact_pull_le T le_rfl]
  | succ m ih =>
    have hz' : T.Admissible (p + m + 1) z :=
      ⟨fun j hj => hz.1 j (by omega), fun j h0 h1 => hz.2 j h0 (by omega)⟩
    rw [show p + (m + 1) + 1 = (p + m + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      ih hz', compact_pull_sub]
    simp only [show p + m + 1 + 1 - 1 = p + m + 1 by omega, show p + m + 1 - 1 = p + m by omega]
    have hadm := hz.2 (p + m + 1) (by omega) (by omega)
    simp only [show p + m + 1 - 1 = p + m by omega] at hadm
    have e : compact_pull T p (p + m + 1) (z (p + m + 1) (T.s (p + m + 1))) =
        compact_pull T p (p + m) (z (p + m) (T.s (p + m + 1))) := by
      rw [compact_pull_succ T (by omega), hadm]
      rfl
    rw [e]
    abel

/-- The sources of the returns: `Φ_{w−1}U − U = ∑_{j ∈ (p, w), return} Φ_{j−1}(𝒯_jU − U)`. -/
theorem compact_src (T : Track l) {p : ℕ} (U : Site l → ℝ) :
    ∀ w, p < w → compact_pull T p (w - 1) U - U =
      ∑ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ w - 1),
        compact_pull T p (j - 1) ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U) := by
  intro w hpw
  obtain ⟨m, rfl⟩ : ∃ m, w = p + m + 1 := ⟨w - p - 1, by omega⟩
  clear hpw
  induction m with
  | zero =>
    have hR : T.ret.filter (fun i => p < i ∧ i ≤ p + 0 + 1 - 1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hR, Finset.sum_empty, show p + 0 + 1 - 1 = p by omega, compact_pull_le T le_rfl, sub_self]
  | succ m ih =>
    rw [show p + (m + 1) + 1 - 1 = p + m + 1 by omega, compact_pull_succ T (by omega)]
    rw [show p + m + 1 - 1 = p + m by omega] at ih
    have e1 : compact_pull T p (p + m) (compact_step T (p + m + 1) U) =
        compact_pull T p (p + m) U +
          compact_pull T p (p + m) (compact_step T (p + m + 1) U - U) := by
      rw [compact_pull_sub]; abel
    rw [e1, add_sub_right_comm, ih]
    by_cases hr : p + m + 1 ∈ T.ret
    · have hR : T.ret.filter (fun i => p < i ∧ i ≤ p + m + 1) =
          insert (p + m + 1) (T.ret.filter fun i => p < i ∧ i ≤ p + m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, h1, h2⟩
          rcases Nat.lt_or_ge i (p + m + 1) with h | h
          · exact Or.inr ⟨hi, h1, by omega⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨hi, h1, h2⟩)
          · exact ⟨hr, by omega, le_rfl⟩
          · exact ⟨hi, h1, by omega⟩
      have hnot : p + m + 1 ∉ T.ret.filter (fun i => p < i ∧ i ≤ p + m) := by
        simp only [Finset.mem_filter]; omega
      rw [hR, Finset.sum_insert hnot, show p + m + 1 - 1 = p + m by omega, add_comm]
      unfold compact_step
      simp only [hr, ↓reduceIte]
    · have hR : T.ret.filter (fun i => p < i ∧ i ≤ p + m + 1) =
          T.ret.filter fun i => p < i ∧ i ≤ p + m := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, h1, h2⟩
          refine ⟨hi, h1, ?_⟩
          rcases Nat.lt_or_ge i (p + m + 1) with h | h
          · omega
          · exact absurd (show i = p + m + 1 by omega ▸ hi) hr
        · rintro ⟨hi, h1, h2⟩; exact ⟨hi, h1, by omega⟩
      rw [hR]
      unfold compact_step
      simp only [hr, ↓reduceIte, sub_self, compact_pull_zero, add_zero]

/-- The lower Riemann sum of `e^{s − s_p}`: `∑_{p ≤ j < k} e^{s_j − s_p}(s_{j+1} − s_j) ≤
e^{s_k − s_p} − 1`. -/
theorem compact_riemann (T : Track l) {p : ℕ} :
    ∀ k, p ≤ k → ∑ j ∈ Finset.Ico p k, Real.exp (T.s j - T.s p) * (T.s (j + 1) - T.s j) ≤
      Real.exp (T.s k - T.s p) - 1 := by
  intro k hpk
  induction k, hpk using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    rw [Finset.sum_Ico_succ_top hpk]
    have h1 := Real.add_one_le_exp (T.s (k + 1) - T.s k)
    have h2 : Real.exp (T.s (k + 1) - T.s p) =
        Real.exp (T.s k - T.s p) * Real.exp (T.s (k + 1) - T.s k) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.exp_pos (T.s k - T.s p)
    nlinarith

end CompactPull

section CompactJump

/-- The sum over the sites splits into the sums over the cells. -/
theorem compact_sum_cells (G : CellGrid l) (f : Site l → ℝ) :
    ∑ a, f a = ∑ I, ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), f a :=
  (Finset.sum_fiberwise Finset.univ G.cell f).symm

/-- The cell mass as a sum over the sites of the cell. -/
theorem compact_cellMass_eq (G : CellGrid l) (c : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) :
    G.cellMass c I = ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), c a := by
  rw [CellGrid.cellMass, Finset.sum_filter]

/-- The cell of a site has positive mass for positive weights. -/
theorem compact_cellMass_pos (G : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (a : Site l) :
    0 < G.cellMass c (G.cell a) := by
  rw [compact_cellMass_eq]
  exact Finset.sum_pos (fun b _ => hc b) ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- `c(I) f_I² ≤ ∑_{a ∈ I} c(a) f_a²` for `c ≥ 0` and `c(I) > 0`. -/
theorem compact_mean_sq (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (I : Fin G.k₁ × Fin G.k₂) (hI : 0 < G.cellMass c I) :
    G.cellMass c I * G.cellMean c f I ^ 2 ≤
      ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), c a * f a ^ 2 := by
  set S := Finset.univ.filter (fun a => G.cell a = I)
  have hm : G.cellMass c I = ∑ a ∈ S, c a := compact_cellMass_eq G c I
  have hmean : G.cellMean c f I = (∑ a ∈ S, c a * f a) / G.cellMass c I := by
    rw [CellGrid.cellMean, Finset.sum_filter]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun a => Real.sqrt (c a))
    (fun a => Real.sqrt (c a) * f a)
  have e1 : ∀ a, Real.sqrt (c a) * (Real.sqrt (c a) * f a) = c a * f a := fun a => by
    rw [← mul_assoc, Real.mul_self_sqrt (hc a)]
  have e2 : ∀ a, Real.sqrt (c a) ^ 2 = c a := fun a => Real.sq_sqrt (hc a)
  have e3 : ∀ a, (Real.sqrt (c a) * f a) ^ 2 = c a * f a ^ 2 := fun a => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at hcs
  rw [← hm] at hcs
  rw [hmean]
  have e : G.cellMass c I * ((∑ a ∈ S, c a * f a) / G.cellMass c I) ^ 2 =
      (∑ a ∈ S, c a * f a) ^ 2 / G.cellMass c I := by
    field_simp
  rw [e, div_le_iff₀ hI]
  linarith

/-- A `c`-mean over a cell of positive mass stays within `B` of `x` when every site of the
cell does. -/
theorem compact_mean_dev (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (I : Fin G.k₁ × Fin G.k₂) (hI : 0 < G.cellMass c I) (x B : ℝ)
    (hB : ∀ b, G.cell b = I → |x - f b| ≤ B) : |x - G.cellMean c f I| ≤ B := by
  have e : x - G.cellMean c f I =
      (∑ a, if G.cell a = I then c a * (x - f a) else 0) / G.cellMass c I := by
    rw [CellGrid.cellMean, eq_div_iff hI.ne', sub_mul, div_mul_cancel₀ _ hI.ne',
      CellGrid.cellMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [e, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [CellGrid.cellMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (hc a), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB a h) (hc a)
  · simp

/-- On a cell, `|u_a − u_b| ≤ osc_I(u)`. -/
theorem compact_osc_le (G : CellGrid l) (U : Site l → ℝ) (a b : Site l)
    (hab : G.cell a = G.cell b) :
    |U a - U b| ≤ ⨆ x : {x // G.cell x = G.cell a}, ⨆ y : {y // G.cell y = G.cell a},
      (U x - U y) := by
  have hbdd : ∀ x : {x // G.cell x = G.cell a},
      BddAbove (Set.range fun y : {y // G.cell y = G.cell a} => U x - U y) :=
    fun x => (Set.finite_range _).bddAbove
  have hbdd2 : BddAbove (Set.range fun x : {x // G.cell x = G.cell a} =>
      ⨆ y : {y // G.cell y = G.cell a}, (U x - U y)) := (Set.finite_range _).bddAbove
  have key : ∀ x y : {x // G.cell x = G.cell a}, U x - U y ≤
      ⨆ x : {x // G.cell x = G.cell a}, ⨆ y : {y // G.cell y = G.cell a}, (U x - U y) :=
    fun x y => (le_ciSup (hbdd x) y).trans (le_ciSup hbdd2 x)
  rw [abs_le]
  constructor
  · have := key ⟨b, hab.symm⟩ ⟨a, rfl⟩
    linarith
  · exact key ⟨a, rfl⟩ ⟨b, hab.symm⟩

omit [NeZero l] in
/-- The cell estimate behind the sharp jump norm. -/
theorem compact_cell_est (S : Finset (Site l)) (A B v : Site l → ℝ) (F lam M m : ℝ)
    (hδ : ∑ a ∈ S, (A a - B a) ^ 2 ≤ lam ^ 2)
    (hM : ∑ a ∈ S, (B a + A a) ^ 2 ≤ 4 * M) (hm : m ≤ ∑ a ∈ S, A a ^ 2) (hm0 : 0 < m)
    (hlam : 0 ≤ lam) :
    |F ^ 2 * (∑ a ∈ S, (B a ^ 2 - A a ^ 2)) + 2 * F * ∑ a ∈ S, A a * (B a - A a) * v a| ≤
      (1 + (1 + 2 * Real.sqrt M) / m) * lam *
        (F ^ 2 * (∑ a ∈ S, A a ^ 2) + ∑ a ∈ S, A a ^ 2 * v a ^ 2) := by
  have hδ' : Real.sqrt (∑ a ∈ S, (B a - A a) ^ 2) ≤ lam := by
    rw [Real.sqrt_le_left hlam]
    calc _ = ∑ a ∈ S, (A a - B a) ^ 2 := Finset.sum_congr rfl fun a _ => by ring
      _ ≤ _ := hδ
  have h1 : |∑ a ∈ S, (B a ^ 2 - A a ^ 2)| ≤ lam * (2 * Real.sqrt M) := by
    have e : ∑ a ∈ S, (B a ^ 2 - A a ^ 2) = ∑ a ∈ S, 1 * (B a - A a) * (B a + A a) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    refine (compact_wcs S (fun _ => 1) _ _ fun _ => zero_le_one).trans ?_
    simp only [one_mul]
    have h4 : Real.sqrt (∑ a ∈ S, (B a + A a) ^ 2) ≤ 2 * Real.sqrt M := by
      rw [show 2 * Real.sqrt M = Real.sqrt (4 * M) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hM
    exact mul_le_mul hδ' h4 (Real.sqrt_nonneg _) hlam
  set V := ∑ a ∈ S, A a ^ 2 * v a ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun a _ => by positivity
  have h2 : |∑ a ∈ S, A a * (B a - A a) * v a| ≤ lam * Real.sqrt V := by
    have e : ∑ a ∈ S, A a * (B a - A a) * v a = ∑ a ∈ S, 1 * (B a - A a) * (A a * v a) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    refine (compact_wcs S (fun _ => 1) _ _ fun _ => zero_le_one).trans ?_
    simp only [one_mul]
    have e2 : ∑ a ∈ S, (A a * v a) ^ 2 = V := Finset.sum_congr rfl fun a _ => by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hδ' (Real.sqrt_nonneg _)
  set X := ∑ a ∈ S, (B a ^ 2 - A a ^ 2)
  set Y := ∑ a ∈ S, A a * (B a - A a) * v a
  set mp := ∑ a ∈ S, A a ^ 2
  have hsM := Real.sqrt_nonneg M
  have hsV := Real.sqrt_nonneg V
  have hsV2 := Real.sq_sqrt hV0
  have hF2 : 0 ≤ F ^ 2 := sq_nonneg F
  have hstep : |F ^ 2 * X + 2 * F * Y| ≤ lam * ((1 + 2 * Real.sqrt M) * F ^ 2 + V) := by
    have h3 : |F ^ 2 * X + 2 * F * Y| ≤ F ^ 2 * |X| + 2 * |F| * |Y| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hF2, abs_two]
    have h5 : 2 * |F| * Real.sqrt V ≤ F ^ 2 + V := by
      have := sq_nonneg (|F| - Real.sqrt V)
      nlinarith [sq_abs F]
    have hF0 := abs_nonneg F
    calc |F ^ 2 * X + 2 * F * Y| ≤ F ^ 2 * |X| + 2 * |F| * |Y| := h3
      _ ≤ F ^ 2 * (lam * (2 * Real.sqrt M)) + 2 * |F| * (lam * Real.sqrt V) := by
          gcongr
      _ = lam * (2 * Real.sqrt M * F ^ 2 + 2 * |F| * Real.sqrt V) := by ring
      _ ≤ lam * (2 * Real.sqrt M * F ^ 2 + (F ^ 2 + V)) := by gcongr
      _ = _ := by ring
  refine hstep.trans ?_
  have hmp : 0 < mp := hm0.trans_le hm
  have hq : (1 + 2 * Real.sqrt M) * F ^ 2 ≤ (1 + 2 * Real.sqrt M) / m * (F ^ 2 * mp) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    have := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * Real.sqrt M) hF2)
    nlinarith
  have hq2 : 0 ≤ (1 + 2 * Real.sqrt M) / m * (F ^ 2 * mp) := by positivity
  have : lam * ((1 + 2 * Real.sqrt M) * F ^ 2 + V) ≤
      lam * ((1 + (1 + 2 * Real.sqrt M) / m) * (F ^ 2 * mp + V)) := by
    refine mul_le_mul_of_nonneg_left ?_ hlam
    have hpos : 0 ≤ (1 + 2 * Real.sqrt M) / m * V := by positivity
    nlinarith [mul_nonneg hF2 hmp.le]
  linarith

/-- The pointwise identity behind the sharp jump norm. -/
theorem compact_jump_pt (cm cp : ℝ) (hcm : 0 < cm) (hcp : 0 < cp) (F x : ℝ) :
    cm * (F + Real.sqrt cp / Real.sqrt cm * (x - F)) ^ 2 - cp * x ^ 2 =
      F ^ 2 * (Real.sqrt cm ^ 2 - Real.sqrt cp ^ 2) +
        2 * F * (Real.sqrt cp * (Real.sqrt cm - Real.sqrt cp) * (x - F)) := by
  have hB := Real.sqrt_pos.2 hcm
  have key : ∀ α β : ℝ, 0 < β → β ^ 2 * (F + α / β * (x - F)) ^ 2 - α ^ 2 * x ^ 2 =
      F ^ 2 * (β ^ 2 - α ^ 2) + 2 * F * (α * (β - α) * (x - F)) := by
    intro α β hβ
    field_simp
    ring
  have h := key (Real.sqrt cp) (Real.sqrt cm) hB
  rw [Real.sq_sqrt hcp.le, Real.sq_sqrt hcm.le] at h
  rw [Real.sq_sqrt hcp.le, Real.sq_sqrt hcm.le]
  exact h

/-- The sharp jump norm: on a grid with `c⁺` cell masses in `[m₋, m₊]`, `c⁻` cell masses at
most `m₊` and amplitude `λ`, `|‖𝒯x‖²_{c⁻} − ‖x‖²_{c⁺}| ≤ (1 + (1 + 2√m₊)/m₋)λ‖x‖²_{c⁺}`. -/
theorem compact_jump_sq (G : CellGrid l) (cm cp : Site l → ℝ) (hcm : ∀ a, 0 < cm a)
    (hcp : ∀ a, 0 < cp a) {mlo mhi lam : ℝ} (hmlo : 0 < mlo)
    (hmass : ∀ I, mlo ≤ G.cellMass cp I ∧ G.cellMass cp I ≤ mhi ∧ G.cellMass cm I ≤ mhi)
    (hlam : 0 ≤ lam)
    (hamp : ∀ I, Real.sqrt (∑ a, if G.cell a = I then
      (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 else 0) ≤ lam) (x : Site l → ℝ) :
    |(∑ a, cm a * G.jumpMap cm cp x a ^ 2) - ∑ a, cp a * x a ^ 2| ≤
      (1 + (1 + 2 * Real.sqrt mhi) / mlo) * lam * ∑ a, cp a * x a ^ 2 := by
  set F := G.cellMean cp x with hF
  set A : Site l → ℝ := fun a => Real.sqrt (cp a)
  set B : Site l → ℝ := fun a => Real.sqrt (cm a)
  have hA2 : ∀ a, A a ^ 2 = cp a := fun a => Real.sq_sqrt (hcp a).le
  have hB2 : ∀ a, B a ^ 2 = cm a := fun a => Real.sq_sqrt (hcm a).le
  have hdiff : (∑ a, cm a * G.jumpMap cm cp x a ^ 2) - ∑ a, cp a * x a ^ 2 =
      ∑ I, (F I ^ 2 * (∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), (B a ^ 2 - A a ^ 2)) +
        2 * F I * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
          A a * (B a - A a) * (x a - F I)) := by
    rw [← Finset.sum_sub_distrib, compact_sum_cells G]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hI : G.cell a = I := (Finset.mem_filter.1 ha).2
    simp only [CellGrid.jumpMap, ← hF, hI]
    exact compact_jump_pt (cm a) (cp a) (hcm a) (hcp a) (F I) (x a)
  have hnorm : ∑ a, cp a * x a ^ 2 = ∑ I, (F I ^ 2 *
      (∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), A a ^ 2) +
        ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), A a ^ 2 * (x a - F I) ^ 2) := by
    rw [compact_sum_cells G]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hv : ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), A a ^ 2 * (x a - F I) = 0 := by
      have hm := compact_cellMass_eq G cp I
      have hpos : 0 < G.cellMass cp I := hmlo.trans_le (hmass I).1
      have hmean : F I * G.cellMass cp I =
          ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a * x a := by
        rw [hF, CellGrid.cellMean, Finset.sum_filter, div_mul_cancel₀ _ hpos.ne']
      simp only [hA2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [← hm, ← hmean]
      ring
    have e : ∀ a, cp a * x a ^ 2 = A a ^ 2 * (F I ^ 2) + 2 * F I * (A a ^ 2 * (x a - F I)) +
        A a ^ 2 * (x a - F I) ^ 2 := fun a => by rw [hA2]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv]
    ring
  rw [hdiff, hnorm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  have hm := compact_cellMass_eq G cp I
  have hmm := compact_cellMass_eq G cm I
  refine compact_cell_est _ A B (fun a => x a - F I) (F I) lam mhi mlo ?_ ?_ ?_ hmlo hlam
  · have h := hamp I
    rw [Real.sqrt_le_left hlam, ← Finset.sum_filter] at h
    exact h
  · calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), (2 * B a ^ 2 + 2 * A a ^ 2) :=
          Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (B a - A a)]
      _ = 2 * G.cellMass cm I + 2 * G.cellMass cp I := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm, hmm]
          simp only [hA2, hB2]
      _ ≤ 4 * mhi := by linarith [(hmass I).2.1, (hmass I).2.2]
  · simp only [hA2]
    rw [← hm]
    exact (hmass I).1

/-- The jump moves the norm `B` by at most `λ√K √((2 + 2m₊/m₋)‖x‖²_{c⁺})` on a grid `G'` whose
cells carry at most `Kλ²` of the squared amplitude. -/
theorem compact_jump_bnorm (G G' : CellGrid l) (cm cp : Site l → ℝ) (hcm : ∀ a, 0 < cm a)
    (hcp : ∀ a, 0 < cp a) {mlo mhi lam K : ℝ} (hmlo : 0 < mlo)
    (hmass : ∀ I, mlo ≤ G.cellMass cp I ∧ G.cellMass cm I ≤ mhi) (hmhi : 0 ≤ mhi)
    (hK : ∀ I', (∑ a, if G'.cell a = I' then (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 else 0) ≤
      K * lam ^ 2) (hK0 : 0 ≤ K) (hlam : 0 ≤ lam) (x : Site l → ℝ) :
    Real.sqrt (G'.bnormSq cm (G.jumpMap cm cp x)) ≤ Real.sqrt (G'.bnormSq cp x) +
      lam * Real.sqrt K * Real.sqrt ((2 + 2 * mhi / mlo) * ∑ a, cp a * x a ^ 2) := by
  set F := G.cellMean cp x with hF
  set A : Site l → ℝ := fun a => Real.sqrt (cp a)
  set B : Site l → ℝ := fun a => Real.sqrt (cm a)
  have hA2 : ∀ a, A a ^ 2 = cp a := fun a => Real.sq_sqrt (hcp a).le
  have hB2 : ∀ a, B a ^ 2 = cm a := fun a => Real.sq_sqrt (hcm a).le
  have hA0 : ∀ a, 0 ≤ A a := fun a => Real.sqrt_nonneg _
  have hB0 : ∀ a, 0 < B a := fun a => Real.sqrt_pos.2 (hcm a)
  set w : Site l → ℝ := fun a => A a * |x a| + B a * |F (G.cell a)| with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => by positivity
  -- the pointwise bound
  have hpt : ∀ a, cm a * |G.jumpMap cm cp x a| ≤ cp a * |x a| + |A a - B a| * w a := by
    intro a
    have e : cm a * G.jumpMap cm cp x a =
        cp a * x a + (B a - A a) * (A a * x a + B a * F (G.cell a)) := by
      have key : ∀ α β F x : ℝ, 0 < β →
          β ^ 2 * (F + α / β * (x - F)) = α ^ 2 * x + (β - α) * (α * x + β * F) := by
        intro α β F x hβ
        field_simp
        ring
      have h := key (A a) (B a) (F (G.cell a)) (x a) (hB0 a)
      rw [hA2, hB2] at h
      exact h
    rw [← abs_of_pos (hcm a), ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (hcp a), abs_mul, abs_sub_comm (B a) (A a)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hA0 a), abs_of_pos (hB0 a)]
  -- per cell of `G'`
  set X : Fin G'.k₁ × Fin G'.k₂ → ℝ := fun I' =>
    ∑ a, if G'.cell a = I' then cp a * |x a| else 0 with hX
  set W : Fin G'.k₁ × Fin G'.k₂ → ℝ := fun I' =>
    ∑ a, if G'.cell a = I' then w a ^ 2 else 0 with hW
  have hX0 : ∀ I', 0 ≤ X I' := fun I' => Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact mul_nonneg (hcp a).le (abs_nonneg _); exact le_rfl]
  have hW0 : ∀ I', 0 ≤ W I' := fun I' => Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hcell : ∀ I', (∑ a, if G'.cell a = I' then cm a * |G.jumpMap cm cp x a| else 0) ≤
      X I' + lam * Real.sqrt K * Real.sqrt (W I') := by
    intro I'
    have h1 : (∑ a, if G'.cell a = I' then cm a * |G.jumpMap cm cp x a| else 0) ≤
        X I' + ∑ a, if G'.cell a = I' then 1 * |A a - B a| * w a else 0 := by
      rw [hX, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs
      · rw [one_mul]; exact hpt a
      · simp
    have h2 : (∑ a, if G'.cell a = I' then 1 * |A a - B a| * w a else 0) ≤
        lam * Real.sqrt K * Real.sqrt (W I') := by
      rw [← Finset.sum_filter]
      refine (le_abs_self _).trans ((compact_wcs _ (fun _ => 1) _ _ fun _ => zero_le_one).trans ?_)
      simp only [one_mul, sq_abs]
      rw [Finset.sum_filter, Finset.sum_filter]
      have hs : Real.sqrt (∑ a, if G'.cell a = I' then (A a - B a) ^ 2 else 0) ≤
          lam * Real.sqrt K := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hK0]
        have := hK I'
        linarith
      exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    linarith
  -- the sum of the squares of the extra terms
  have hWsum : ∑ I', W I' ≤ (2 + 2 * mhi / mlo) * ∑ a, cp a * x a ^ 2 := by
    have e : ∑ I', W I' = ∑ a, w a ^ 2 := by
      rw [compact_sum_cells G' (fun a => w a ^ 2)]
      refine Finset.sum_congr rfl fun I' _ => ?_
      rw [hW, Finset.sum_filter]
    rw [e]
    have h1 : ∀ a, w a ^ 2 ≤ 2 * (cp a * x a ^ 2) + 2 * (cm a * F (G.cell a) ^ 2) := by
      intro a
      have : w a ^ 2 ≤ 2 * (A a * |x a|) ^ 2 + 2 * (B a * |F (G.cell a)|) ^ 2 := by
        nlinarith [sq_nonneg (A a * |x a| - B a * |F (G.cell a)|)]
      rw [mul_pow, mul_pow, sq_abs, sq_abs, hA2, hB2] at this
      linarith
    have h2 : ∑ a, cm a * F (G.cell a) ^ 2 ≤ mhi / mlo * ∑ a, cp a * x a ^ 2 := by
      rw [compact_sum_cells G (fun a => cm a * F (G.cell a) ^ 2),
        compact_sum_cells G (fun a => cp a * x a ^ 2), Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      have e1 : ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cm a * F (G.cell a) ^ 2 =
          G.cellMass cm I * F I ^ 2 := by
        rw [compact_cellMass_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
      rw [e1]
      have hpos : 0 < G.cellMass cp I := hmlo.trans_le (hmass I).1
      have hj := compact_mean_sq G cp x (fun a => (hcp a).le) I hpos
      have hF2 := sq_nonneg (F I)
      have h3 : G.cellMass cm I * F I ^ 2 ≤ mhi * F I ^ 2 :=
        mul_le_mul_of_nonneg_right (hmass I).2 hF2
      have h4 : mhi * F I ^ 2 ≤ mhi / mlo * (G.cellMass cp I * F I ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmlo]
        have := mul_le_mul_of_nonneg_left (hmass I).1 (mul_nonneg hmhi hF2)
        nlinarith
      have h5 : mhi / mlo * (G.cellMass cp I * F I ^ 2) ≤
          mhi / mlo * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), cp a * x a ^ 2 := by
        exact mul_le_mul_of_nonneg_left hj (div_nonneg hmhi hmlo.le)
      linarith
    calc ∑ a, w a ^ 2 ≤ ∑ a, (2 * (cp a * x a ^ 2) + 2 * (cm a * F (G.cell a) ^ 2)) :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = 2 * (∑ a, cp a * x a ^ 2) + 2 * ∑ a, cm a * F (G.cell a) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 by norm_num)
          have e6 : (2 + 2 * mhi / mlo) * ∑ a, cp a * x a ^ 2 =
              2 * (∑ a, cp a * x a ^ 2) + 2 * (mhi / mlo * ∑ a, cp a * x a ^ 2) := by ring
          linarith
  -- assemble
  have hB1 : G'.bnormSq cm (G.jumpMap cm cp x) ≤
      ∑ I', (X I' + lam * Real.sqrt K * Real.sqrt (W I')) ^ 2 := by
    refine Finset.sum_le_sum fun I' _ => pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => ?_)
      (hcell I') 2
    split_ifs <;> [exact mul_nonneg (hcm a).le (abs_nonneg _); exact le_rfl]
  refine (Real.sqrt_le_sqrt hB1).trans ((compact_l2_add _ _ _).trans (add_le_add le_rfl ?_))
  have e : ∑ I', (lam * Real.sqrt K * Real.sqrt (W I')) ^ 2 =
      (lam * Real.sqrt K) ^ 2 * ∑ I', W I' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I' _ => by rw [mul_pow, Real.sq_sqrt (hW0 I')]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWsum) (by positivity)

/-- At a return, `‖𝒯U − U‖_{c⁻} ≤ λΩ(U)` on the jump grid. -/
theorem compact_jump_src (G : CellGrid l) (cm cp : Site l → ℝ) (hcm : ∀ a, 0 < cm a)
    (hcp : ∀ a, 0 < cp a) {lam : ℝ} (hlam : 0 ≤ lam)
    (hamp : ∀ I, Real.sqrt (∑ a, if G.cell a = I then
      (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 else 0) ≤ lam) (U : Site l → ℝ) :
    ∑ a, cm a * (G.jumpMap cm cp U - U) a ^ 2 ≤ lam ^ 2 * G.oscSq U := by
  set F := G.cellMean cp U with hF
  set osc : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    ⨆ x : {x // G.cell x = I}, ⨆ y : {y // G.cell y = I}, (U x - U y) with hosc
  have hpt : ∀ a, cm a * (G.jumpMap cm cp U - U) a ^ 2 ≤
      (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 * osc (G.cell a) ^ 2 := by
    intro a
    have e : cm a * (G.jumpMap cm cp U - U) a ^ 2 =
        (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 * (U a - F (G.cell a)) ^ 2 := by
      have key : ∀ α β F x : ℝ, 0 < β →
          β ^ 2 * (F + α / β * (x - F) - x) ^ 2 = (α - β) ^ 2 * (x - F) ^ 2 := by
        intro α β F x hβ
        field_simp
        ring
      have h := key (Real.sqrt (cp a)) (Real.sqrt (cm a)) (F (G.cell a)) (U a)
        (Real.sqrt_pos.2 (hcm a))
      rw [Real.sq_sqrt (hcm a).le] at h
      exact h
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hdev := compact_mean_dev G cp U (fun b => (hcp b).le) (G.cell a)
      (compact_cellMass_pos G cp hcp a) (U a) (osc (G.cell a))
      (fun b hb => compact_osc_le G U a b hb.symm)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdev 2
  calc ∑ a, cm a * (G.jumpMap cm cp U - U) a ^ 2
      ≤ ∑ a, (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 * osc (G.cell a) ^ 2 :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = ∑ I, osc I ^ 2 * ∑ a, if G.cell a = I then
          (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 else 0 := by
        rw [compact_sum_cells G]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]; ring
    _ ≤ ∑ I, osc I ^ 2 * lam ^ 2 := by
        refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h := hamp I
        rwa [Real.sqrt_le_left hlam] at h
    _ = lam ^ 2 * G.oscSq U := by
        rw [CellGrid.oscSq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring

end CompactJump

section CompactGeom

/-- Two points of one arc of a comparable partition are at cyclic distance at most
`κ₊ℓ − 1`. -/
theorem compact_cyc_le {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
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
theorem compact_cell_dist (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    {a b : Site l} (hab : G.cell a = G.cell b) : (torusDist a b : ℝ) + 1 ≤ κp * ℓ := by
  have h1 := compact_cyc_le hG.1 (congrArg Prod.fst hab)
  have h2 := compact_cyc_le hG.2 (congrArg Prod.snd hab)
  unfold torusDist
  rcases le_total (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

/-- The cyclic distance of `p, q ∈ ℤ/l` is at most `p.val + q.val`. -/
theorem compact_val_diff (p q : ZMod l) : min (p - q).val (q - p).val ≤ p.val + q.val := by
  rcases le_total q.val p.val with h | h
  · rw [ZMod.val_sub h]
    omega
  · rw [ZMod.val_sub h]
    omega

/-- The triangle inequality for the cyclic distance. -/
theorem compact_cyc_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  unfold cyclicDist
  have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have := ZMod.val_add_le (a - b) (b - c)
    rwa [sub_add_sub_cancel] at this
  have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
    have := ZMod.val_add_le (c - b) (b - a)
    rwa [sub_add_sub_cancel] at this
  have h3 := compact_val_diff (a - b) (c - b)
  have h4 := compact_val_diff (b - c) (b - a)
  rw [sub_sub_sub_cancel_right] at h3
  rw [sub_sub_sub_cancel_left] at h4
  have e1 : c - b - (a - b) = c - a := by ring
  have e2 : b - a - (b - c) = c - a := by ring
  rw [e1] at h3
  rw [e2] at h4
  omega

/-- The triangle inequality for the torus distance. -/
theorem compact_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := compact_cyc_triangle x.1 y.1 z.1
  have h2 := compact_cyc_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A cyclic arc `{a, a + 1, …, a + n − 1}` with `n ≤ l` has `n` points. -/
theorem compact_card_arc (a : ZMod l) {n : ℕ} (hn : n ≤ l) :
    (Finset.univ.filter fun t : ZMod l => (t - a).val < n).card = n := by
  have e : (Finset.univ.filter fun t : ZMod l => (t - a).val < n) =
      (Finset.range n).image fun m : ℕ => a + (m : ZMod l) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(t - a).val, h, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rintro ⟨m, hm, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      exact hm
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro m hm m' hm' h
  have h' : (m : ZMod l) = m' := add_left_cancel h
  have := congrArg ZMod.val h'
  simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
  rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

/-- A cell of a grid comparable to `ℓ ≤ l` with `κ₋ ≤ 1` has at least `(κ₋ℓ)²` sites. -/
theorem compact_cell_card (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ0 : 0 ≤ κm) (hκ : κm ≤ 1) (hℓ : 0 ≤ ℓ) (hℓl : ℓ ≤ l) (I : Fin G.k₁ × Fin G.k₂) :
    (κm * ℓ) ^ 2 ≤ ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) := by
  obtain ⟨a₁, n₁, -, hn₁, h₁, hlo₁, -⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, -, hn₂, h₂, hlo₂, -⟩ := hG.2 I.2
  have e : (Finset.univ.filter fun a : Site l => G.cell a = I) =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < n₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < n₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, CellGrid.cell,
      Prod.ext_iff, h₁, h₂]
  rw [e, Finset.card_product, compact_card_arc a₁ hn₁, compact_card_arc a₂ hn₂]
  have hκℓ : κm * ℓ ≤ l := by nlinarith
  have k1 : κm * ℓ ≤ n₁ := by rcases hlo₁ with h | h; · exact h
                              · rw [h]; exact hκℓ
  have k2 : κm * ℓ ≤ n₂ := by rcases hlo₂ with h | h; · exact h
                              · rw [h]; exact hκℓ
  push_cast
  have h0 : 0 ≤ κm * ℓ := mul_nonneg hκ0 hℓ
  rw [sq]; exact mul_le_mul k1 k2 h0 (h0.trans k1)

omit [NeZero l] in
/-- Every cell of a comparable grid holds a site. -/
theorem compact_cell_nonempty (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) : ∃ a, G.cell a = I := by
  obtain ⟨a₁, n₁, h0₁, -, h₁, -, -⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, h0₂, -, h₂, -, -⟩ := hG.2 I.2
  exact ⟨(a₁, a₂), Prod.ext ((h₁ a₁).2 (by simpa using h0₁)) ((h₂ a₂).2 (by simpa using h0₂))⟩

/-- `∑_{n < N} (n + ℓ)⁻² ≤ 1/(ℓ − 1) − 1/(N + ℓ − 1)` for `ℓ > 1`. -/
theorem compact_inv_sq_sum {ℓ : ℝ} (hℓ : 1 < ℓ) :
    ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + ℓ) ^ 2 ≤ 1 / (ℓ - 1) - 1 / (N + ℓ - 1)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have ih := compact_inv_sq_sum hℓ N
    have h1 : 0 < (N : ℝ) + ℓ - 1 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    have h0 : 0 < (N : ℝ) + ℓ := by linarith
    have h2 : 1 / ((N : ℝ) + ℓ) ^ 2 ≤ 1 / ((N : ℝ) + ℓ - 1) - 1 / ((N + 1 : ℕ) + ℓ - 1) := by
      push_cast
      rw [show (N : ℝ) + 1 + ℓ - 1 = N + ℓ by ring, div_sub_div _ _ h1.ne' h0.ne',
        div_le_div_iff₀ (pow_pos h0 2) (mul_pos h1 h0)]
      nlinarith
    linarith

/-- `∑_u ((cyclic distance from x to u) + ℓ)⁻² ≤ 4/ℓ` for `ℓ ≥ 2`. -/
theorem compact_cyc_sum (x : ZMod l) {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    ∑ u : ZMod l, 1 / ((cyclicDist x u : ℝ) + ℓ) ^ 2 ≤ 4 / ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + ℓ) ^ 2 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  have hmono : ∀ m n : ℕ, m ≤ n → f n ≤ f m := fun m n h => by
    simp only [hf]
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    gcongr
  have hval : ∑ v : ZMod l, f v.val ≤ 2 / ℓ := by
    have e : ∑ v : ZMod l, f v.val = ∑ n ∈ Finset.univ.image (fun v : ZMod l => v.val), f n :=
      (Finset.sum_image fun a _ b _ h => ZMod.val_injective l h).symm
    rw [e]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range l) (fun n hn => ?_)
      fun n _ _ => hf0 n).trans ?_
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (ZMod.val_lt v)
    · refine (compact_inv_sq_sum (by linarith) l).trans ?_
      have h3 : 0 ≤ 1 / ((l : ℝ) + ℓ - 1) := by
        have := Nat.cast_nonneg (α := ℝ) l; exact div_nonneg zero_le_one (by linarith)
      have h4 : 1 / (ℓ - 1) ≤ 2 / ℓ := by
        rw [div_le_div_iff₀ (by linarith) hℓ0]; linarith
      linarith
  have hpt : ∀ u : ZMod l, f (cyclicDist x u) ≤ f (x - u).val + f (u - x).val := by
    intro u
    unfold cyclicDist
    rcases le_total (x - u).val (u - x).val with h | h
    · rw [min_eq_left h]; linarith [hf0 (u - x).val]
    · rw [min_eq_right h]; linarith [hf0 (x - u).val]
  have e1 : ∑ u : ZMod l, f (x - u).val = ∑ v : ZMod l, f v.val :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun u => rfl
  have e2 : ∑ u : ZMod l, f (u - x).val = ∑ v : ZMod l, f v.val :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun u => rfl
  calc ∑ u : ZMod l, 1 / ((cyclicDist x u : ℝ) + ℓ) ^ 2 = ∑ u : ZMod l, f (cyclicDist x u) := rfl
    _ ≤ ∑ u : ZMod l, (f (x - u).val + f (u - x).val) := Finset.sum_le_sum fun u _ => hpt u
    _ = (∑ v : ZMod l, f v.val) + ∑ v : ZMod l, f v.val := by rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ 4 / ℓ := by have : 4 / ℓ = 2 / ℓ + 2 / ℓ := by ring
                    linarith

/-- The two-dimensional sum `∑_b ((d₁ + ℓ)(d₂ + ℓ))⁻² ≤ 16/ℓ²`, `dᵢ` the cyclic distances of the
coordinates. -/
theorem compact_site_sum (a : Site l) {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    ∑ b : Site l, 1 / (((cyclicDist a.1 b.1 : ℝ) + ℓ) ^ 2 * ((cyclicDist a.2 b.2 : ℝ) + ℓ) ^ 2)
      ≤ 16 / ℓ ^ 2 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ x y : ZMod l, 1 / (((cyclicDist a.1 x : ℝ) + ℓ) ^ 2 *
      ((cyclicDist a.2 y : ℝ) + ℓ) ^ 2) =
      1 / ((cyclicDist a.1 x : ℝ) + ℓ) ^ 2 * (1 / ((cyclicDist a.2 y : ℝ) + ℓ) ^ 2) :=
    fun x y => by rw [one_div_mul_one_div]
  simp only [e]
  rw [← Finset.sum_mul_sum]
  have h1 := compact_cyc_sum a.1 hℓ
  have h2 := compact_cyc_sum a.2 hℓ
  have p1 : 0 ≤ ∑ u : ZMod l, 1 / ((cyclicDist a.1 u : ℝ) + ℓ) ^ 2 :=
    Finset.sum_nonneg fun u _ => by positivity
  have p2 : 0 ≤ ∑ u : ZMod l, 1 / ((cyclicDist a.2 u : ℝ) + ℓ) ^ 2 :=
    Finset.sum_nonneg fun u _ => by positivity
  calc _ ≤ 4 / ℓ * (4 / ℓ) := mul_le_mul h1 h2 p2 (by positivity)
    _ = 16 / ℓ ^ 2 := by ring

end CompactGeom

section CompactCompactness

/-- (A16-16-618) at `r = 2` on a grid comparable to `ℓ ≥ ℓ₀`: with
`∑_a c(a)D_{ab}²(1 + d(a,b)/ℓ₀)⁴ ≤ K` for every `b` and cells of at least `N` sites,
`‖Ph‖²_c ≤ 16M⁴K/(ℓ₀²N) · B(h)²` whenever `κ₊ℓ + ℓ₀ ≤ M`. -/
theorem compact_P_bnorm (d : SpatialData l) (hd : d.IsMarkov) (G : CellGrid l)
    {κm κp ℓ ℓ0 K M N : ℝ} (hG : G.Comparable κm κp ℓ) (hℓ0 : 2 ≤ ℓ0) (hM : κp * ℓ + ℓ0 ≤ M)
    (hN : 0 < N)
    (hsize : ∀ I, N ≤ ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ))
    (hK : ∀ b, ∑ a, d.c a * d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4 ≤ K)
    (h : Site l → ℝ) :
    ∑ a, d.c a * (∑ b, d.P a b * h b) ^ 2 ≤ 16 * M ^ 4 / (ℓ0 ^ 2 * N) * K * G.bnormSq d.c h := by
  classical
  obtain ⟨hc, hDs, hD0, -⟩ := hd
  have hℓ0p : 0 < ℓ0 := by linarith
  have hM0 : ℓ0 ≤ M := by
    have hR : 0 ≤ κp * ℓ := by
      obtain ⟨a, ha⟩ := compact_cell_nonempty G hG (G.cell 0)
      have := compact_cell_dist G hG ha
      have := Nat.cast_nonneg (α := ℝ) (torusDist a 0)
      linarith
    linarith
  have hMp : 0 < M := by linarith
  set S : (Fin G.k₁ × Fin G.k₂) → Finset (Site l) := fun I =>
    Finset.univ.filter fun a : Site l => G.cell a = I with hS
  set ψ : Site l → Site l → ℝ := fun a b => M ^ 4 /
    (((cyclicDist a.1 b.1 : ℝ) + ℓ0) ^ 2 * ((cyclicDist a.2 b.2 : ℝ) + ℓ0) ^ 2) with hψ
  have hψ0 : ∀ a b, 0 ≤ ψ a b := fun a b => by simp only [hψ]; positivity
  set ω : (Fin G.k₁ × Fin G.k₂) → Site l → ℝ := fun I a =>
    (∑ b ∈ S I, ψ a b) / (S I).card with hω
  set m : (Fin G.k₁ × Fin G.k₂) → ℝ := fun I => ∑ b ∈ S I, d.c b * |h b| with hm
  have hm0 : ∀ I, 0 ≤ m I := fun I => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hc b).le (abs_nonneg _)
  have hB : G.bnormSq d.c h = ∑ I, m I ^ 2 := by
    rw [CellGrid.bnormSq]
    exact Finset.sum_congr rfl fun I _ => by simp only [hm, hS, Finset.sum_filter]
  have hcard : ∀ I, 0 < ((S I).card : ℝ) := fun I => hN.trans_le (hsize I)
  -- the weight is at least `(1 + ρ_{ab})⁻⁴` on the cell of `b`
  have hlow : ∀ I a b, b ∈ S I → 1 ≤ ω I a * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4 := by
    intro I a b hb
    have hbI : G.cell b = I := (Finset.mem_filter.1 hb).2
    set ρ := (1 + (torusDist a b : ℝ) / ℓ0) with hρ
    have hρ1 : 1 ≤ ρ := by
      have : 0 ≤ (torusDist a b : ℝ) / ℓ0 := by positivity
      linarith
    have hpt : ∀ b' ∈ S I, 1 ≤ ψ a b' * ρ ^ 4 := by
      intro b' hb'
      have hb'I : G.cell b' = I := (Finset.mem_filter.1 hb').2
      have hdiam := compact_cell_dist G hG (hbI.trans hb'I.symm)
      have htri : (torusDist a b' : ℝ) ≤ torusDist a b + torusDist b b' := by
        exact_mod_cast compact_dist_triangle a b b'
      have hx : (cyclicDist a.1 b'.1 : ℝ) ≤ torusDist a b' := by
        exact_mod_cast le_max_left _ _
      have hy : (cyclicDist a.2 b'.2 : ℝ) ≤ torusDist a b' := by
        exact_mod_cast le_max_right _ _
      have hkey : (torusDist a b : ℝ) + κp * ℓ + ℓ0 ≤ M * ρ := by
        rw [hρ, mul_add, mul_one, mul_div_assoc']
        have h0 := Nat.cast_nonneg (α := ℝ) (torusDist a b)
        have : (torusDist a b : ℝ) ≤ M * torusDist a b / ℓ0 := by
          rw [le_div_iff₀ hℓ0p]; nlinarith
        linarith
      have hX : (cyclicDist a.1 b'.1 : ℝ) + ℓ0 ≤ M * ρ := by linarith
      have hY : (cyclicDist a.2 b'.2 : ℝ) + ℓ0 ≤ M * ρ := by linarith
      have hXp : 0 < (cyclicDist a.1 b'.1 : ℝ) + ℓ0 := by positivity
      have hYp : 0 < (cyclicDist a.2 b'.2 : ℝ) + ℓ0 := by positivity
      have hprod : ((cyclicDist a.1 b'.1 : ℝ) + ℓ0) ^ 2 * ((cyclicDist a.2 b'.2 : ℝ) + ℓ0) ^ 2
          ≤ M ^ 4 * ρ ^ 4 := by
        have := mul_le_mul (pow_le_pow_left₀ hXp.le hX 2) (pow_le_pow_left₀ hYp.le hY 2)
          (by positivity) (by positivity)
        calc _ ≤ (M * ρ) ^ 2 * (M * ρ) ^ 2 := this
          _ = M ^ 4 * ρ ^ 4 := by ring
      simp only [hψ]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      exact hprod
    have hsum : ((S I).card : ℝ) ≤ (∑ b' ∈ S I, ψ a b') * ρ ^ 4 := by
      rw [Finset.sum_mul, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum hpt
    simp only [hω]
    rw [div_mul_eq_mul_div, le_div_iff₀ (hcard I), one_mul]
    exact hsum
  have hωpos : ∀ I a, 0 < ω I a := by
    intro I a
    obtain ⟨b, hb⟩ := compact_cell_nonempty G hG I
    have h1 := hlow I a b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
    have h2 : 0 ≤ ω I a := div_nonneg (Finset.sum_nonneg fun b _ => hψ0 a b) (hcard I).le
    rcases h2.eq_or_lt with h | h
    · rw [← h, zero_mul] at h1; linarith
    · exact h
  -- the weights sum to at most `16M⁴/(ℓ₀²N)`
  have hωsum : ∀ a, ∑ I, ω I a ≤ 16 * M ^ 4 / (ℓ0 ^ 2 * N) := by
    intro a
    calc ∑ I, ω I a ≤ ∑ I, (∑ b ∈ S I, ψ a b) / N := Finset.sum_le_sum fun I _ =>
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun b _ => hψ0 a b) hN (hsize I)
      _ = (∑ b, ψ a b) / N := by
          rw [← Finset.sum_div, compact_sum_cells G (ψ a)]
      _ ≤ (M ^ 4 * (16 / ℓ0 ^ 2)) / N := by
          refine div_le_div_of_nonneg_right ?_ hN.le
          have e : ∑ b, ψ a b = M ^ 4 * ∑ b : Site l, 1 / (((cyclicDist a.1 b.1 : ℝ) + ℓ0) ^ 2 *
              ((cyclicDist a.2 b.2 : ℝ) + ℓ0) ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by simp only [hψ]; ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (compact_site_sum a hℓ0) (by positivity)
      _ = 16 * M ^ 4 / (ℓ0 ^ 2 * N) := by field_simp
  -- the pointwise bound
  set X : (Fin G.k₁ × Fin G.k₂) → Site l → ℝ := fun I a =>
    ∑ b ∈ S I, d.c b * |h b| * d.D a b with hX
  have hX0 : ∀ I a, 0 ≤ X I a := fun I a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (abs_nonneg _)) (hD0 a b)
  have hpt : ∀ a, (∑ b, d.P a b * h b) ^ 2 ≤
      16 * M ^ 4 / (ℓ0 ^ 2 * N) * ∑ I, m I * ∑ b ∈ S I,
        d.c b * |h b| * (d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4) := by
    intro a
    have h1 : |∑ b, d.P a b * h b| ≤ ∑ I, X I a := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      rw [compact_sum_cells G]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun b _ => ?_
      rw [SpatialData.P, abs_mul, abs_mul, abs_of_nonneg (hD0 a b), abs_of_pos (hc b)]
      ring
    have h2 : (∑ I, X I a) ^ 2 ≤ (∑ I, ω I a) * ∑ I, X I a ^ 2 / ω I a :=
      compact_sum_cs _ _ _ _ (fun I _ => hX0 I a) (fun I _ => (hωpos I a).le)
        (fun I _ => div_nonneg (sq_nonneg _) (hωpos I a).le)
        (fun I _ => by rw [mul_div_cancel₀ _ (hωpos I a).ne'])
    have h3 : ∀ I, X I a ^ 2 / ω I a ≤ m I * ∑ b ∈ S I,
        d.c b * |h b| * (d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4) := by
      intro I
      have hcs : X I a ^ 2 ≤ m I * ∑ b ∈ S I, d.c b * |h b| * d.D a b ^ 2 :=
        compact_sum_cs _ _ _ _ (fun b _ => mul_nonneg (mul_nonneg (hc b).le (abs_nonneg _))
          (hD0 a b)) (fun b _ => mul_nonneg (hc b).le (abs_nonneg _))
          (fun b _ => mul_nonneg (mul_nonneg (hc b).le (abs_nonneg _)) (sq_nonneg _))
          (fun b _ => by ring_nf; exact le_rfl)
      rw [div_le_iff₀ (hωpos I a)]
      refine hcs.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hm0 I)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb => ?_
      have := hlow I a b hb
      have hw : 0 ≤ d.c b * |h b| * d.D a b ^ 2 :=
        mul_nonneg (mul_nonneg (hc b).le (abs_nonneg _)) (sq_nonneg _)
      calc d.c b * |h b| * d.D a b ^ 2 ≤ d.c b * |h b| * d.D a b ^ 2 *
            (ω I a * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4) := le_mul_of_one_le_right hw this
        _ = _ := by ring
    have hω := hωsum a
    have hsum0 : 0 ≤ ∑ I, X I a ^ 2 / ω I a :=
      Finset.sum_nonneg fun I _ => div_nonneg (sq_nonneg _) (hωpos I a).le
    calc (∑ b, d.P a b * h b) ^ 2 = |∑ b, d.P a b * h b| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ I, X I a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ I, ω I a) * ∑ I, X I a ^ 2 / ω I a := h2
      _ ≤ 16 * M ^ 4 / (ℓ0 ^ 2 * N) * ∑ I, X I a ^ 2 / ω I a :=
          mul_le_mul_of_nonneg_right hω hsum0
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => h3 I) (by positivity)
  -- sum over `a`
  calc ∑ a, d.c a * (∑ b, d.P a b * h b) ^ 2
      ≤ ∑ a, d.c a * (16 * M ^ 4 / (ℓ0 ^ 2 * N) * ∑ I, m I * ∑ b ∈ S I,
          d.c b * |h b| * (d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hc a).le
    _ = 16 * M ^ 4 / (ℓ0 ^ 2 * N) * ∑ I, m I * ∑ b ∈ S I, d.c b * |h b| *
          ∑ a, d.c a * d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4 := by
        have e1 : ∀ a, d.c a * (16 * M ^ 4 / (ℓ0 ^ 2 * N) * ∑ I, m I * ∑ b ∈ S I,
            d.c b * |h b| * (d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4)) =
            ∑ I, ∑ b ∈ S I, 16 * M ^ 4 / (ℓ0 ^ 2 * N) * (m I * (d.c b * |h b| *
              (d.c a * d.D a b ^ 2 * (1 + (torusDist a b : ℝ) / ℓ0) ^ 4))) := fun a => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        simp only [e1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 16 * M ^ 4 / (ℓ0 ^ 2 * N) * ∑ I, m I * (m I * K) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (hm0 I)
        rw [hm, Finset.sum_mul]
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hK b)
          (mul_nonneg (hc b).le (abs_nonneg _))
    _ = _ := by
        rw [hB, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring

end CompactCompactness

section CompactChain

/-- A cyclic arc meets at most `⌊κ₊/κ₋⌋ + 2` arcs of a second partition comparable to `ℓ`. -/
theorem compact_arc_overlap {k k' : ℕ} {cz : ZMod l → Fin k} {cz' : ZMod l → Fin k'}
    {κm κp ℓ : ℝ} (hκm : 0 < κm) (hℓ : 0 < ℓ) (h : ArcComparable cz κm κp ℓ)
    (h' : ArcComparable cz' κm κp ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).card ≤ ⌊κp / κm⌋₊ + 2 := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h i
  choose b lb hlb0 hlbl hmem' hlow' _ using h'
  have hstart : ∀ j, cz' (b j) = j := fun j => (hmem' j _).2 (by simpa using hlb0 j)
  by_cases hfull : ∃ j₀, lb j₀ = l
  · obtain ⟨j₀, hj₀⟩ := hfull
    have hall : ∀ t, cz' t = j₀ := fun t => (hmem' j₀ t).2 (by rw [hj₀]; exact ZMod.val_lt _)
    have hsub : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j) ⊆ {j₀} := fun j hj => by
      obtain ⟨t, -, ht⟩ := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_singleton, ← ht, hall t]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hlow : ∀ j, κm * ℓ ≤ lb j := fun j => (hlow' j).resolve_right fun e => hfull ⟨j, e⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈κm * ℓ⌉₊ = m := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ Nat.ceil_pos.2 (mul_pos hκm hℓ)
    have hmlb : ∀ j, m ≤ lb j := fun j => hm ▸ Nat.ceil_le.2 (hlow j)
    have hmle : κm * ℓ ≤ m := hm ▸ Nat.le_ceil _
    obtain ⟨T, hT⟩ : ∃ T, (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).filter
        (fun j => (b j - a).val < len) = T := ⟨_, rfl⟩
    -- an arc meeting the arc `i` holds its starting point or starts inside it
    have hsub : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j) ⊆ insert (cz' a) T := by
      intro j hj
      obtain ⟨t, hti, htj⟩ := (Finset.mem_filter.1 hj).2
      have hs : (t - a).val < len := (hmem t).1 hti
      have hr : (t - b j).val < lb j := (hmem' j t).1 htj
      rw [Finset.mem_insert, ← hT]
      rcases le_or_gt (t - b j).val (t - a).val with hle | hlt
      · refine Or.inr (Finset.mem_filter.2 ⟨hj, ?_⟩)
        have e : b j - a = (t - a) - (t - b j) := by ring
        rw [e, ZMod.val_sub hle]
        omega
      · refine Or.inl (((hmem' j a).2 ?_).symm)
        have e : a - b j = (t - b j) - (t - a) := by ring
        rw [e, ZMod.val_sub hlt.le]
        omega
    have hTlen : ∀ j ∈ T, (b j - a).val < len := fun j hj => by
      rw [← hT] at hj
      exact (Finset.mem_filter.1 hj).2
    -- the starting points are at distance at least `m` from each other
    have key : ∀ j j', (b j - a).val ≤ (b j' - a).val →
        (b j - a).val / m = (b j' - a).val / m → j = j' := by
      intro j j' hle e
      have hd : (b j' - a).val - (b j - a).val < m := by
        have h1 := Nat.div_add_mod (b j - a).val m
        have h2 := Nat.div_add_mod (b j' - a).val m
        have h3 := Nat.mod_lt (b j' - a).val hm0
        rw [e] at h1
        omega
      have hv : (b j' - b j).val < lb j := by
        have e' : b j' - b j = (b j' - a) - (b j - a) := by ring
        rw [e', ZMod.val_sub hle]
        exact hd.trans_le (hmlb j)
      exact ((hmem' j _).2 hv).symm.trans (hstart j')
    have hTcard : T.card ≤ ⌊κp / κm⌋₊ + 1 := by
      have hq : len / m ≤ ⌊κp / κm⌋₊ := by
        refine Nat.le_floor ((le_div_iff₀ hκm).2 (le_of_mul_le_mul_right ?_ hℓ))
        calc ((len / m : ℕ) : ℝ) * κm * ℓ = ((len / m : ℕ) : ℝ) * (κm * ℓ) := by ring
          _ ≤ ((len / m : ℕ) : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg _)
          _ ≤ (len : ℝ) := by exact_mod_cast Nat.div_mul_le_self len m
          _ ≤ κp * ℓ := hup
      have hmaps : ∀ j ∈ T, (b j - a).val / m ∈ Finset.range (⌊κp / κm⌋₊ + 1) := fun j hj =>
        Finset.mem_range.2 (Nat.lt_succ_of_le
          ((Nat.div_le_div_right (hTlen j hj).le).trans hq))
      have hinj : Set.InjOn (fun j => (b j - a).val / m) T := fun j _ j' _ e => by
        rcases le_total (b j - a).val (b j' - a).val with hle | hle
        · exact key j j' hle e
        · exact (key j' j hle e.symm).symm
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))


/-- A cell of `G'` meets at most `(⌊κ₊/κ₋⌋ + 2)²` cells of `G`, both comparable to `ℓ`. -/
theorem compact_meet_card (G G' : CellGrid l) {κm κp ℓ : ℝ} (hκm : 0 < κm)
    (hℓ : 0 < ℓ) (hG : G.Comparable κm κp ℓ) (hG' : G'.Comparable κm κp ℓ)
    (I : Fin G'.k₁ × Fin G'.k₂) :
    (Finset.univ.filter fun J => ∃ a, G'.cell a = I ∧ G.cell a = J).card ≤
      (⌊κp / κm⌋₊ + 2) ^ 2 := by
  have hsub : (Finset.univ.filter fun J => ∃ a, G'.cell a = I ∧ G.cell a = J) ⊆
      (Finset.univ.filter fun j => ∃ t, G'.cx t = I.1 ∧ G.cx t = j) ×ˢ
        (Finset.univ.filter fun j => ∃ t, G'.cy t = I.2 ∧ G.cy t = j) := by
    intro J hJ
    obtain ⟨a, ha, hb⟩ := (Finset.mem_filter.1 hJ).2
    subst ha hb
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨a.1, rfl, rfl⟩, ⟨a.2, rfl, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (compact_arc_overlap hκm hℓ hG'.1 hG.1 I.1)
    (compact_arc_overlap hκm hℓ hG'.2 hG.2 I.2)

omit [NeZero l] in
/-- A grid comparable to `ℓ` is comparable to every `ℓ' ∈ [ℓ, Rℓ]` with `κ₋` replaced by
`κ₋/R`. -/
theorem compact_comparable_scale (G : CellGrid l) {κm κp ℓ ℓ' R : ℝ} (hκp : 0 ≤ κp)
    (hκm : 0 ≤ κm) (hR : 0 < R) (h1 : ℓ ≤ ℓ') (h2 : ℓ' ≤ R * ℓ) (hG : G.Comparable κm κp ℓ) :
    G.Comparable (κm / R) κp ℓ' := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz κm κp ℓ →
      ArcComparable cz (κm / R) κp ℓ' := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, hhi.trans (mul_le_mul_of_nonneg_left h1 hκp)⟩
    rcases hlo with h | h
    · refine Or.inl (le_trans ?_ h)
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      nlinarith
    · exact Or.inr h
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The squared amplitude of a jump on a cell `I'` of `G'` is at most the number of cells of the
jump grid `G` meeting `I'` times `λ²`. -/
theorem compact_amp_cover (G G' : CellGrid l) (f : Site l → ℝ) (hf : ∀ a, 0 ≤ f a) {lam : ℝ}
    (hlam : 0 ≤ lam) (hamp : ∀ I, Real.sqrt (∑ a, if G.cell a = I then f a else 0) ≤ lam)
    (I' : Fin G'.k₁ × Fin G'.k₂) :
    (∑ a, if G'.cell a = I' then f a else 0) ≤
      (Finset.univ.filter fun J => ∃ a, G'.cell a = I' ∧ G.cell a = J).card * lam ^ 2 := by
  classical
  have e : (∑ a, if G'.cell a = I' then f a else 0) =
      ∑ J, ∑ a ∈ Finset.univ.filter (fun a => G.cell a = J), if G'.cell a = I' then f a else 0 :=
    compact_sum_cells G _
  rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J => ∃ a, G'.cell a = I' ∧ G.cell a = J)]
  have h0 : ∑ J ∈ Finset.univ.filter (fun J => ¬ ∃ a, G'.cell a = I' ∧ G.cell a = J),
      ∑ a ∈ Finset.univ.filter (fun a => G.cell a = J), (if G'.cell a = I' then f a else 0) = 0 :=
    Finset.sum_eq_zero fun J hJ => Finset.sum_eq_zero fun a ha => by
      have : ¬ G'.cell a = I' := fun h =>
        (Finset.mem_filter.1 hJ).2 ⟨a, h, (Finset.mem_filter.1 ha).2⟩
      simp only [this, ↓reduceIte]
  rw [h0, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun J _ => ?_
  have h1 := hamp J
  rw [Real.sqrt_le_left hlam, ← Finset.sum_filter] at h1
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) h1
  split_ifs <;> [exact le_rfl; exact hf a]

/-- `c ≤ Qc'` pointwise gives `B_c(x) ≤ QB_{c'}(x)`. -/
theorem compact_bnorm_mono (G : CellGrid l) (c c' : Site l → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hc : ∀ a, 0 ≤ c a) (h : ∀ a, c a ≤ Q * c' a) (x : Site l → ℝ) :
    Real.sqrt (G.bnormSq c x) ≤ Q * Real.sqrt (G.bnormSq c' x) := by
  rw [← Real.sqrt_sq hQ, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [CellGrid.bnormSq, CellGrid.bnormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have h0 : 0 ≤ ∑ a, (if G.cell a = I then c a * |x a| else 0) :=
    Finset.sum_nonneg fun a _ => by split_ifs <;> [exact mul_nonneg (hc a) (abs_nonneg _); rfl]
  have h1 : (∑ a, if G.cell a = I then c a * |x a| else 0) ≤
      Q * ∑ a, if G.cell a = I then c' a * |x a| else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h a) (abs_nonneg _)
    · simp
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h1 2

/-- `c ≤ Qc'` pointwise with `Q ≥ 1` gives `‖x‖_c ≤ Q‖x‖_{c'}`. -/
theorem compact_norm_mono (c c' : Site l → ℝ) {Q : ℝ} (hQ : 1 ≤ Q) (hc' : ∀ a, 0 ≤ c' a)
    (h : ∀ a, c a ≤ Q * c' a) (x : Site l → ℝ) :
    Real.sqrt (∑ a, c a * x a ^ 2) ≤ Q * Real.sqrt (∑ a, c' a * x a ^ 2) := by
  rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ Q), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ((compact_sq_mono c c' Q h x).trans ?_)
  have h0 : 0 ≤ ∑ a, c' a * x a ^ 2 := Finset.sum_nonneg fun a _ => mul_nonneg (hc' a) (sq_nonneg _)
  have h1 : Q ≤ Q ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 h0

/-- The chain of the `B` norm along the pull-back: for `p < w ≤ k`,
`B_{c_p}(Φ_{w−1}x) ≤ Q^{2(r+1)}(B_{c_w^−}(x) + K∑λ‖x‖_{c_w^−})`, `r` the number of returns in
`(p, w)`, when the weights drift by at most `Q` between returns and each jump moves `B` by at
most `Kλ‖x‖` and the norm by at most `Q`. -/
theorem compact_bchain (T : Track l) (G : CellGrid l) {k p : ℕ} {Q Kb : ℝ} (lam : ℕ → ℝ)
    (hQ : 1 ≤ Q) (hKb : 0 ≤ Kb) (hlam : ∀ q ∈ T.ret, p < q → q < k → 0 ≤ lam q)
    (hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a ∧ 0 < (T.pre j).c a)
    (hdr : ∀ v w, v < w → w ≤ k → (∀ i ∈ T.ret, v < i → i < w → False) →
      ∀ a, (T.dat v).c a ≤ Q * (T.pre w).c a)
    (hjB : ∀ q ∈ T.ret, p < q → q < k → ∀ x,
      Real.sqrt (G.bnormSq (T.pre q).c ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x)) ≤
        Real.sqrt (G.bnormSq (T.dat q).c x) + lam q * Kb * Real.sqrt ((T.dat q).sqNorm x))
    (hjN : ∀ q ∈ T.ret, p < q → q < k → ∀ x,
      (T.pre q).sqNorm ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) ≤
        Q * (T.dat q).sqNorm x) :
    ∀ w, p < w → w ≤ k → ∀ x,
      Real.sqrt (G.bnormSq (T.dat p).c (compact_pull T p (w - 1) x)) ≤
        Q ^ (2 * ((T.ret.filter fun i => p < i ∧ i ≤ w - 1).card + 1)) *
          (Real.sqrt (G.bnormSq (T.pre w).c x) + Kb *
            (∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ w - 1), lam i) *
              Real.sqrt ((T.pre w).sqNorm x)) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro hpw hwk x
  obtain ⟨hq1, hq2, hq3, hq4⟩ := compact_last_spec T (show p ≤ w - 1 by omega)
  set q := compact_last T p (w - 1) with hqdef
  have hpull : compact_pull T p (w - 1) x = compact_pull T p q x :=
    compact_pull_noret T hq1 hq2 hq4 x
  have hQ0 : 0 ≤ Q := by linarith
  have hβ0 : ∀ c y, 0 ≤ Real.sqrt (G.bnormSq c y) := fun _ _ => Real.sqrt_nonneg _
  have hN0 : ∀ c : SpatialData l, ∀ y, 0 ≤ Real.sqrt (c.sqNorm y) := fun _ _ => Real.sqrt_nonneg _
  have hQpow : ∀ n : ℕ, 1 ≤ Q ^ n := fun n => one_le_pow₀ hQ
  rcases hq3 with hqp | ⟨hqr, hpq⟩
  · rw [hpull, hqp, compact_pull_le T le_rfl]
    have hR : T.ret.filter (fun i => p < i ∧ i ≤ w - 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hi h1 h2
      exact hq4 i hi (by omega) h2
    rw [hR, Finset.card_empty, Finset.sum_empty]
    simp only [mul_zero, zero_mul, add_zero]
    have h := compact_bnorm_mono G _ _ hQ0 (fun a => ((hpos p (by omega) a).1).le)
      (hdr p w hpw hwk (fun i hi h1 h2 => hq4 i hi (by omega) (by omega))) x
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hβ0 _ _))
    simpa using (pow_le_pow_right₀ hQ (by norm_num : 1 ≤ 2 * (0 + 1)))
  · obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hpr : p ≤ r := by omega
    have hpull2 : compact_pull T p q x =
        compact_pull T p r ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) := by
      rw [hr, compact_pull_succ T hpr]
      congr 1
      unfold compact_step
      rw [← hr]
      simp only [hqr, ↓reduceIte]
    set y := (T.grid q).jumpMap (T.pre q).c (T.dat q).c x with hy
    have IH := ih q (by omega) hpq (by omega) y
    rw [show q - 1 = r by omega] at IH
    have hdq := hdr q w (by omega) hwk (fun i hi h1 h2 => hq4 i hi h1 (by omega))
    have hb1 := compact_bnorm_mono G _ _ hQ0 (fun a => ((hpos q (by omega) a).1).le) hdq x
    have hn1 := compact_norm_mono _ _ hQ (fun a => ((hpos w hwk a).2).le) hdq x
    have hjb := hjB q hqr hpq (by omega) x
    have hjn : Real.sqrt ((T.pre q).sqNorm y) ≤ Q * Real.sqrt ((T.dat q).sqNorm x) := by
      have h := hjN q hqr hpq (by omega) x
      have h2 : Q * (T.dat q).sqNorm x ≤ Q ^ 2 * (T.dat q).sqNorm x := by
        have := compact_sqNorm_nonneg _ (fun a => (hpos q (by omega) a).1) x
        exact mul_le_mul_of_nonneg_right (by nlinarith) this
      rw [← Real.sqrt_sq hQ0, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (h.trans h2)
    obtain ⟨hRj, hqnot⟩ := compact_filter_last T hqr hpq hq2 hq4
    rw [hpull, hpull2]
    refine IH.trans ?_
    rw [hRj, Finset.card_insert_of_notMem hqnot, Finset.sum_insert hqnot]
    have e : T.ret.filter (fun i => p < i ∧ i ≤ q - 1) = T.ret.filter (fun i => p < i ∧ i ≤ r) :=
      by rw [show q - 1 = r by omega]
    rw [e]
    set c0 := (T.ret.filter fun i => p < i ∧ i ≤ r).card
    set S0 := ∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ r), lam i
    have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun i hi => by
      obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.1 hi
      exact hlam i hi1 hi2 (by omega)
    have hlq := hlam q hqr hpq (by omega)
    set β := Real.sqrt (G.bnormSq (T.pre w).c x)
    set N := Real.sqrt ((T.pre w).sqNorm x)
    have hβ := hβ0 (T.pre w).c x
    have hN := hN0 (T.pre w) x
    have hNq := hN0 (T.dat q) x
    have hpw2 : Q ^ (2 * (c0 + 1 + 1)) = Q ^ (2 * (c0 + 1)) * Q ^ 2 := by
      rw [← pow_add]; ring_nf
    rw [hpw2, mul_assoc (Q ^ (2 * (c0 + 1))) (Q ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hQ0 _)
    have hsq : (T.dat q).sqNorm x = ∑ a, (T.dat q).c a * x a ^ 2 := rfl
    have hsq' : (T.pre w).sqNorm x = ∑ a, (T.pre w).c a * x a ^ 2 := rfl
    rw [← hsq, ← hsq'] at hn1
    calc Real.sqrt (G.bnormSq (T.pre q).c y) + Kb * S0 * Real.sqrt ((T.pre q).sqNorm y)
        ≤ (Q * β + lam q * Kb * (Q * N)) + Kb * S0 * (Q * (Q * N)) := by
          gcongr
          · exact hjb.trans (add_le_add hb1 (mul_le_mul_of_nonneg_left hn1 (by positivity)))
          · exact hjn.trans (mul_le_mul_of_nonneg_left hn1 hQ0)
      _ ≤ Q ^ 2 * (β + Kb * (lam q + S0) * N) := by
          have h1 : Q ≤ Q ^ 2 := by nlinarith
          have h2 : 0 ≤ Kb * lam q * N := by positivity
          have h3 : 0 ≤ Kb * S0 * N := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h1 hβ, mul_le_mul_of_nonneg_right h1 h2]

end CompactChain

section CompactTrack

/-- The jump bounds at a return `q` with error `λ_q`: `λ_q ≥ 0`, the sharp jump norm, and
`‖𝒯U − U‖² ≤ λ_q²Ω(U)²` on the jump grid. -/
theorem compact_jumps (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 d₀ Λ : ℝ} {k q : ℕ}
    (lam : ℕ → ℝ) (hmlo : 0 < mlo) (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k)
    (hR : T.Returns m κm κp d₀ Λ lam k) (hq : q ∈ T.ret) (hq0 : 0 < q) (hqk : q ≤ k) :
    0 ≤ lam q ∧ (∀ x, |(T.pre q).sqNorm ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) -
      (T.dat q).sqNorm x| ≤ (1 + (1 + 2 * Real.sqrt mhi) / mlo) * lam q * (T.dat q).sqNorm x) ∧
    ∀ U, (T.pre q).sqNorm ((T.grid q).jumpMap (T.pre q).c (T.dat q).c U - U) ≤
      lam q ^ 2 * (T.grid q).oscSq U := by
  obtain ⟨hG, hamp, -⟩ := hR.1 q hq hq0 hqk
  have hM := hB.1 q hqk
  have hmass := hB.2.1 q hqk (T.grid q) hG
  have hl0 : 0 ≤ lam q := (Real.sqrt_nonneg _).trans (hamp ((T.grid q).cell 0))
  exact ⟨hl0, fun x => compact_jump_sq (T.grid q) _ _ hM.2.1 hM.1.1 hmlo
    (fun I => ⟨(hmass I).1, (hmass I).2.1, (hmass I).2.2.2⟩) hl0 hamp x,
    fun U => compact_jump_src (T.grid q) _ _ hM.2.1 hM.1.1 hl0 hamp U⟩

/-- The uniform sharp norm comparisons from a base node `p < k` with `s_k − s_p ≤ τ`:
`‖Φ_jx‖²_{c_p} ≤ e^{σ + (s_j − s_p)}‖x‖²_{c_j}` and
`‖x‖²_{c_k^−} ≤ e^{σ − (s_k − s_p)}‖Φ_{k−1}x‖²_{c_p}`,
`σ = η(2(1 + τ/d₀) + 1) + ητ + 2C_JΛ`. -/
theorem compact_norms (T : Track l) {k p : ℕ} {η Λ d₀ CJ τ : ℝ} (lam : ℕ → ℝ)
    (hT : T.Consistent) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hη : 0 ≤ η) (hd₀ : 0 < d₀) (hgap : ∀ j ∈ T.ret, ∀ j' ∈ T.ret, j < j' → d₀ ≤ T.s j' - T.s j)
    (hlam : ∀ q ∈ T.ret, 0 < q → q ≤ k → 0 ≤ lam q)
    (hΛ : ∑ j ∈ T.ret.filter (fun j => 0 < j ∧ j ≤ k), lam j ≤ Λ) (hCJ : 0 ≤ CJ)
    (hJ1 : ∀ q ∈ T.ret, 0 < q → q < k → ∀ x, (T.pre q).sqNorm
      ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x) ≤ (1 + CJ * lam q) * (T.dat q).sqNorm x)
    (hJ2 : ∀ q ∈ T.ret, 0 < q → q < k → ∀ x, (T.dat q).sqNorm x ≤
      (1 + 2 * CJ * lam q) * (T.pre q).sqNorm ((T.grid q).jumpMap (T.pre q).c (T.dat q).c x))
    (hpk : p < k) (hτ : T.s k - T.s p ≤ τ) :
    (∀ j, p ≤ j → j < k → ∀ x, (T.dat p).sqNorm (compact_pull T p j x) ≤
      Real.exp (η * (2 * (1 + τ / d₀) + 1) + η * τ + 2 * CJ * Λ + (T.s j - T.s p)) *
        (T.dat j).sqNorm x) ∧
    ∀ x, (T.pre k).sqNorm x ≤
      Real.exp (η * (2 * (1 + τ / d₀) + 1) + η * τ + 2 * CJ * Λ - (T.s k - T.s p)) *
        (T.dat p).sqNorm (compact_pull T p (k - 1) x) := by
  have hmono := compact_mono T hs
  have hcard : ∀ j, j < k → ((T.ret.filter fun i => p < i ∧ i ≤ j).card : ℝ) ≤ 1 + τ / d₀ := by
    intro j hj
    refine (compact_card_le T.s hd₀ _ (fun i hi i' hi' h => hgap i (Finset.mem_filter.1 hi).1 i'
      (Finset.mem_filter.1 hi').1 h) (T.s p) (T.s k) (fun i hi => ?_)
      (hmono p k hpk.le le_rfl)).trans ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      exact ⟨hmono p i h1.le (by omega), hmono i k (by omega) le_rfl⟩
    · have := div_le_div_of_nonneg_right hτ hd₀.le
      linarith
  have hsum : ∀ j, j < k → ∑ i ∈ T.ret.filter (fun i => p < i ∧ i ≤ j), lam i ≤ Λ := by
    intro j hj
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_) hΛ
    · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨h0, by omega, by omega⟩
    · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
      exact hlam i h0 h1 h2
  have hΛ0 : 0 ≤ Λ := le_trans (Finset.sum_nonneg fun i hi => by
    obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hi
    exact hlam i h0 h1 h2) hΛ
  have hd := fun j (hj : j ≤ k) y => compact_sqNorm_nonneg (T.dat j) (hM j hj).1.1 y
  refine ⟨fun j hpj hjk x => ?_, fun x => ?_⟩
  · have h := compact_upper T lam hT hM hmd hη (fun q hq h1 h2 => hJ1 q hq (by omega) h2) j hpj
      hjk x
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hd j hjk.le x))
    have h1 := mul_le_mul_of_nonneg_left (hcard j hjk) hη
    have h2 : T.s j - T.s p ≤ τ := le_trans (by linarith [hmono j k hjk.le le_rfl]) hτ
    have h3 := mul_le_mul_of_nonneg_left h2 hη
    have h4 := mul_le_mul_of_nonneg_left (hsum j hjk) hCJ
    nlinarith
  · have h := compact_lower T lam hM hmd (fun q hq h1 h2 => hJ2 q hq (by omega) h2) k hpk le_rfl x
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (hd p (by omega) _))
    have h1 := mul_le_mul_of_nonneg_left (hcard (k - 1) (by omega)) hη
    have h3 := mul_le_mul_of_nonneg_left hτ hη
    have h4 := mul_le_mul_of_nonneg_left (hsum (k - 1) (by omega)) hCJ
    have h5 : 0 ≤ ((T.ret.filter fun i => p < i ∧ i ≤ k - 1).card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- The pulled-back increments of an admissible path from a base node `p`:
`‖∑_{p ≤ j < k} Φ_j(z_j(s_{j+1}) − z_j(s_j))‖²_{c_p} ≤ e^σ(e^{s_k − s_p} − 1)∑_j ∫‖ż_j‖²_{c_j}`. -/
theorem compact_incr (T : Track l) {k p : ℕ} {σ : ℝ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a) (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z)
    (hpk : p < k) (hup : ∀ j, p ≤ j → j < k → ∀ x, (T.dat p).sqNorm (compact_pull T p j x) ≤
      Real.exp (σ + (T.s j - T.s p)) * (T.dat j).sqNorm x) :
    (T.dat p).sqNorm (∑ j ∈ Finset.Ico p k, compact_pull T p j (z j (T.s (j + 1)) - z j (T.s j)))
      ≤ Real.exp σ * (Real.exp (T.s k - T.s p) - 1) *
        ∑ j ∈ Finset.Ico p k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) := by
  set Q : ℕ → ℝ := fun j => ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) with hQ
  have hQ0 : ∀ j ∈ Finset.Ico p k, 0 ≤ Q j := fun j hj =>
    intervalIntegral.integral_nonneg (hs j (Finset.mem_Ico.1 hj).2).le fun u _ =>
      compact_sqNorm_nonneg _ (hpos j (Finset.mem_Ico.1 hj).2.le) _
  set w : ℕ → ℝ := fun j => Real.exp σ * Real.exp (T.s j - T.s p) * (T.s (j + 1) - T.s j)
    with hw
  have hw0 : ∀ j ∈ Finset.Ico p k, 0 ≤ w j := fun j hj => by
    have := hs j (Finset.mem_Ico.1 hj).2
    simp only [hw]
    have : 0 ≤ T.s (j + 1) - T.s j := by linarith
    positivity
  set y : ℕ → Site l → ℝ := fun j => compact_pull T p j (z j (T.s (j + 1)) - z j (T.s j))
  have hy : ∀ j ∈ Finset.Ico p k, Real.sqrt ((T.dat p).sqNorm (y j)) ^ 2 ≤ w j * Q j := by
    intro j hj
    obtain ⟨hpj, hjk⟩ := Finset.mem_Ico.1 hj
    rw [Real.sq_sqrt (compact_sqNorm_nonneg _ (hpos p (by omega)) _)]
    have hm := compact_move_sq (z j) (hs j hjk) (hz.1 j hjk) (T.dat j).c
      (fun a => (hpos j hjk.le a).le)
    refine (hup j hpj hjk _).trans ?_
    calc Real.exp (σ + (T.s j - T.s p)) * (T.dat j).sqNorm (z j (T.s (j + 1)) - z j (T.s j))
        ≤ Real.exp (σ + (T.s j - T.s p)) * ((T.s (j + 1) - T.s j) * Q j) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = w j * Q j := by simp only [hw, Real.exp_add]; ring
  have h1 := compact_wnorm_sum (Finset.Ico p k) (T.dat p).c
    (fun a => (hpos p (by omega) a).le) y
  have h2 := compact_sum_cs (Finset.Ico p k) (fun j => Real.sqrt ((T.dat p).sqNorm (y j))) w Q
    (fun j _ => Real.sqrt_nonneg _) hw0 hQ0 hy
  have h3 : ∑ j ∈ Finset.Ico p k, w j ≤ Real.exp σ * (Real.exp (T.s k - T.s p) - 1) := by
    simp only [hw, mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (compact_riemann T k hpk.le) (Real.exp_pos _).le
  have hQs : 0 ≤ ∑ j ∈ Finset.Ico p k, Q j := Finset.sum_nonneg hQ0
  have h0 : 0 ≤ (T.dat p).sqNorm (∑ j ∈ Finset.Ico p k, y j) :=
    compact_sqNorm_nonneg _ (hpos p (by omega)) _
  calc (T.dat p).sqNorm (∑ j ∈ Finset.Ico p k, y j)
      = Real.sqrt ((T.dat p).sqNorm (∑ j ∈ Finset.Ico p k, y j)) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ (∑ j ∈ Finset.Ico p k, Real.sqrt ((T.dat p).sqNorm (y j))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ ≤ (∑ j ∈ Finset.Ico p k, w j) * ∑ j ∈ Finset.Ico p k, Q j := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hQs

/-- From `a² ≤ √(γa² + aP)√A + P(a + β√A)`: `a ≤ (√γ + ε)√A + (1 + (β + 1/(2ε))/(2ε))P`. -/
theorem compact_quad {a P A γ β ε : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P) (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) (hε : 0 < ε)
    (h : a ^ 2 ≤ Real.sqrt (γ * a ^ 2 + a * P) * Real.sqrt A + P * (a + β * Real.sqrt A)) :
    a ≤ (Real.sqrt γ + ε) * Real.sqrt A + (1 + (β + 1 / (2 * ε)) / (2 * ε)) * P := by
  set s := Real.sqrt A
  set g := Real.sqrt γ
  set u := Real.sqrt a
  set v := Real.sqrt P
  have hs := Real.sqrt_nonneg A
  have hg := Real.sqrt_nonneg γ
  have hu := Real.sqrt_nonneg a
  have hv := Real.sqrt_nonneg P
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha
  have hv2 : v ^ 2 = P := Real.sq_sqrt hP
  have hg2 : g ^ 2 = γ := Real.sq_sqrt hγ
  have h1 : Real.sqrt (γ * a ^ 2 + a * P) ≤ g * a + u * v := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [← hu2, ← hv2, ← hg2]
    nlinarith [mul_nonneg (mul_nonneg hg (sq_nonneg u)) (mul_nonneg hu hv)]
  have h2 : 2 * ε * (u * v) ≤ ε ^ 2 * u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (ε * u - v)]
  set K := β + 1 / (2 * ε) with hK
  have hK0 : 0 ≤ K := by positivity
  have h3 : a ^ 2 ≤ ((g + ε / 2) * s + P) * a + P * s * K := by
    have e1 : u * v * s ≤ ε * a * s / 2 + P * s / (2 * ε) := by
      have := mul_le_mul_of_nonneg_right h2 hs
      rw [hu2, hv2] at this
      rw [show ε * a * s / 2 + P * s / (2 * ε) = (ε ^ 2 * a * s + P * s) / (2 * ε) by
        field_simp, le_div_iff₀ (by positivity)]
      nlinarith
    have e2 : P * s * K = P * β * s + P * s / (2 * ε) := by rw [hK]; field_simp
    calc a ^ 2 ≤ (g * a + u * v) * s + P * (a + β * s) :=
          h.trans (by have := mul_le_mul_of_nonneg_right h1 hs; linarith)
      _ = g * a * s + u * v * s + P * a + P * β * s := by ring
      _ ≤ g * a * s + (ε * a * s / 2 + P * s / (2 * ε)) + P * a + P * β * s := by linarith
      _ = _ := by rw [e2]; ring
  set b := (g + ε / 2) * s + P
  set c := P * s * K
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have h4 : a ≤ b + Real.sqrt c := by
    by_contra hneg
    have hsc := Real.sq_sqrt hc
    have hsc0 := Real.sqrt_nonneg c
    have h6 : Real.sqrt c < a - b := by linarith
    have h7 : c < (a - b) ^ 2 := by rw [← hsc]; exact pow_lt_pow_left₀ h6 hsc0 two_ne_zero
    have h8 : (a - b) ^ 2 ≤ a * (a - b) := by nlinarith
    nlinarith
  have h5 : Real.sqrt c ≤ ε * s / 2 + K * P / (2 * ε) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : (ε * s / 2 + K * P / (2 * ε)) ^ 2 =
        c + (ε * s / 2 - K * P / (2 * ε)) ^ 2 := by simp only [c]; field_simp; ring
    rw [e]
    nlinarith [sq_nonneg (ε * s / 2 - K * P / (2 * ε))]
  calc a ≤ b + Real.sqrt c := h4
    _ ≤ b + (ε * s / 2 + K * P / (2 * ε)) := by linarith
    _ = _ := by simp only [b]; ring

/-- The pairing of §6.2.9 (long case): with `‖g − U‖ ≤ D√A`, `Ω(U)² ≤ C_oA`, `A ≤ ‖g‖²` and cell
masses at least `m₋`, `‖g‖ ≤ D√A + √(2(1 + D)²/m₋ + 2C_o) B(g)`. -/
theorem compact_pair (d : SpatialData l) (hd : ∀ a, 0 < d.c a) (G : CellGrid l) {mlo D A Co : ℝ}
    (hmlo : 0 < mlo) (hmass : ∀ I, mlo ≤ G.cellMass d.c I) (g U : Site l → ℝ) (hD : 0 ≤ D)
    (hA : A ≤ d.sqNorm g) (hCo : 0 ≤ Co)
    (hgU : Real.sqrt (d.sqNorm (g - U)) ≤ D * Real.sqrt A) (hosc : G.oscSq U ≤ Co * A) :
    Real.sqrt (d.sqNorm g) ≤ D * Real.sqrt A +
      Real.sqrt (2 * (1 + D) ^ 2 / mlo + 2 * Co) * Real.sqrt (G.bnormSq d.c g) := by
  classical
  have hc0 : ∀ a, 0 ≤ d.c a := fun a => (hd a).le
  set N := Real.sqrt (d.sqNorm g) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = d.sqNorm g := Real.sq_sqrt (compact_sqNorm_nonneg d hd g)
  have hsA : Real.sqrt A ≤ N := Real.sqrt_le_sqrt hA
  set F := G.cellMean d.c U
  set osc : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    ⨆ x : {x // G.cell x = I}, ⨆ y : {y // G.cell y = I}, (U x - U y)
  set M : Fin G.k₁ × Fin G.k₂ → ℝ := fun I => |F I| + osc I
  set mI : Fin G.k₁ × Fin G.k₂ → ℝ := fun I => ∑ a, if G.cell a = I then d.c a * |g a| else 0
  have hpt : ∀ a, |U a| ≤ M (G.cell a) := by
    intro a
    have hdev := compact_mean_dev G d.c U hc0 (G.cell a) (hmlo.trans_le (hmass _)) (U a)
      (osc (G.cell a)) (fun b hb => compact_osc_le G U a b hb.symm)
    have := abs_sub_abs_le_abs_sub (U a) (F (G.cell a))
    simp only [M]
    linarith
  -- `‖g‖² = ⟨g, g − U⟩ + ⟨g, U⟩`
  have hsplit : d.sqNorm g = (∑ a, d.c a * g a * (g - U) a) + ∑ a, d.c a * g a * U a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
  have h1 : ∑ a, d.c a * g a * (g - U) a ≤ N * (D * Real.sqrt A) :=
    (le_abs_self _).trans ((compact_wcs Finset.univ d.c g (g - U) hc0).trans
      (mul_le_mul_of_nonneg_left hgU hN0))
  have hU : Real.sqrt (d.sqNorm U) ≤ (1 + D) * N := by
    have := compact_wnorm_add d.c g (U - g) hc0
    have e1 : ∑ a, d.c a * (g a + (U - g) a) ^ 2 = d.sqNorm U :=
      Finset.sum_congr rfl fun a _ => by simp
    have e2 : ∑ a, d.c a * (U - g) a ^ 2 = d.sqNorm (g - U) :=
      Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
    rw [e1, e2] at this
    have h3 : Real.sqrt (d.sqNorm U) ≤ N + Real.sqrt (d.sqNorm (g - U)) := this
    have : D * Real.sqrt A ≤ D * N := mul_le_mul_of_nonneg_left hsA hD
    linarith
  have hM2 : ∑ I, M I ^ 2 ≤ (2 * (1 + D) ^ 2 / mlo + 2 * Co) * N ^ 2 := by
    have hF : ∑ I, F I ^ 2 ≤ d.sqNorm U / mlo := by
      rw [le_div_iff₀ hmlo, Finset.sum_mul, SpatialData.sqNorm, compact_sum_cells G]
      refine Finset.sum_le_sum fun I _ => ?_
      have := compact_mean_sq G d.c U hc0 I (hmlo.trans_le (hmass I))
      nlinarith [hmass I, sq_nonneg (F I)]
    have hosc' : ∑ I, osc I ^ 2 = G.oscSq U := rfl
    have hUN : d.sqNorm U ≤ (1 + D) ^ 2 * N ^ 2 := by
      have h0 := compact_sqNorm_nonneg d hd U
      rw [← Real.sq_sqrt h0, ← mul_pow]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hU 2
    have hA2 : A ≤ N ^ 2 := by rw [hN2]; exact hA
    calc ∑ I, M I ^ 2 ≤ ∑ I, (2 * F I ^ 2 + 2 * osc I ^ 2) := Finset.sum_le_sum fun I _ => by
          simp only [M]; nlinarith [sq_abs (F I), sq_nonneg (|F I| - osc I)]
      _ = 2 * (∑ I, F I ^ 2) + 2 * G.oscSq U := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hosc']
      _ ≤ 2 * (d.sqNorm U / mlo) + 2 * (Co * A) := by gcongr
      _ ≤ 2 * ((1 + D) ^ 2 * N ^ 2 / mlo) + 2 * (Co * N ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : ∑ a, d.c a * g a * U a ≤ Real.sqrt (G.bnormSq d.c g) *
      Real.sqrt ((2 * (1 + D) ^ 2 / mlo + 2 * Co) * N ^ 2) := by
    calc ∑ a, d.c a * g a * U a ≤ ∑ a, d.c a * |g a| * M (G.cell a) :=
          Finset.sum_le_sum fun a _ => by
            have := mul_le_mul_of_nonneg_left (hpt a) (mul_nonneg (hc0 a) (abs_nonneg (g a)))
            have h' : d.c a * g a * U a ≤ d.c a * |g a| * |U a| := by
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (hc0 a)
              rw [← abs_mul]; exact le_abs_self _
            linarith
      _ = ∑ I, mI I * M I := by
          rw [compact_sum_cells G]
          refine Finset.sum_congr rfl fun I _ => ?_
          simp only [mI, ← Finset.sum_filter, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
      _ ≤ Real.sqrt (∑ I, mI I ^ 2) * Real.sqrt (∑ I, M I ^ 2) := by
          have := compact_wcs Finset.univ (fun _ => (1 : ℝ)) mI M fun _ => zero_le_one
          simp only [one_mul] at this
          exact (le_abs_self _).trans this
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM2) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN0] at h2
  have key : N ^ 2 ≤ N * (D * Real.sqrt A +
      Real.sqrt (2 * (1 + D) ^ 2 / mlo + 2 * Co) * Real.sqrt (G.bnormSq d.c g)) := by
    rw [hN2, hsplit]; nlinarith
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- On a piece starting at `p < k`: `‖z_p(s_p) − u_m↑‖²_{c_p} ≤ H_J(z)²`. -/
theorem compact_piece_start (T : Track l) {k n p : ℕ} (z : ℕ → ℝ → Site l → ℝ)
    (hz : T.Admissible k z) (hs : ∀ j < k, T.s j < T.s (j + 1)) (hpk : p < k)
    (hpos : ∀ a, 0 < (T.dat p).c a) :
    (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) (z 0 (T.s 0))) ≤
      T.pieceHsq k n p z := by
  classical
  set U := T.epochField n (T.epoch p) (z 0 (T.s 0))
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ?_
  · set S := {x | ∃ j ∈ T.pieceSteps k p, ∃ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
      x = |z j u a - U a|}
    have hpp : p ∈ T.pieceSteps k p := by
      simp only [Track.pieceSteps, Finset.mem_filter, Finset.mem_range]
      exact ⟨hpk, le_rfl, fun i hi => absurd (Finset.mem_Ioc.1 hi) (by omega)⟩
    have hmem : |z p (T.s p) a - U a| ∈ S := ⟨p, hpp, T.s p, ⟨le_rfl, (hs p hpk).le⟩, rfl⟩
    have hbdd : BddAbove S := by
      have e : S = ⋃ j ∈ (T.pieceSteps k p : Set ℕ),
          (fun u => |z j u a - U a|) '' Set.Icc (T.s j) (T.s (j + 1)) := by
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨j, hj, u, hu, rfl⟩; exact ⟨j, hj, u, hu, rfl⟩
        · rintro ⟨j, hj, u, hu, rfl⟩; exact ⟨j, hj, u, hu, rfl⟩
      rw [e, (Finset.finite_toSet _).bddAbove_biUnion]
      intro j hj
      have hjk : j < k := by
        simp only [Finset.mem_coe, Track.pieceSteps, Finset.mem_filter, Finset.mem_range] at hj
        exact hj.1
      refine (isCompact_Icc.image_of_continuousOn ?_).bddAbove
      exact (((continuous_apply a).comp_continuousOn (hz.1 j hjk).continuousOn).sub
        continuousOn_const).abs
    have h := le_csSup hbdd hmem
    simp only [Pi.sub_apply]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · exact (hpos a).le

end CompactTrack

section CompactCases

/-- `√(e^x) = e^{x/2}`. -/
theorem compact_sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show x = x / 2 + x / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  ring_nf

/-- The action splits as `A = E_0(z(s_0)) + ∑_j ∫‖ż_j‖²`, and the pulled-back increments from
`p` carry at most `A`. -/
theorem compact_split (T : Track l) {k p : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a) (z : ℕ → ℝ → Site l → ℝ) :
    ∑ j ∈ Finset.Ico p k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) ≤
      ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) := by
  rw [Finset.range_eq_Ico]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le p))
    fun j hj _ => ?_
  have hjk := (Finset.mem_Ico.1 hj).2
  exact intervalIntegral.integral_nonneg (hs j hjk).le fun u _ =>
    compact_sqNorm_nonneg _ (hpos j hjk.le) _

/-- (6.18) from a base node `p` at the start of a piece:
`‖g − U‖_{c_k^−} ≤ (e^{σ/2}e^{−L/2}√C_H + e^σ + e^σ√(Q C_o)Λ)√A`, from `‖z_p(s_p) − U‖² ≤ C_HA`,
the sources `‖𝒯_jU − U‖² ≤ QC_oλ_j²A` of the returns, the sharp norm comparisons and
`s_k − s_p ≥ L`. -/
theorem compact_long (T : Track l) {k p : ℕ} {σ CH Qd Co Λ L : ℝ} (lam : ℕ → ℝ)
    (hs : ∀ j < k, T.s j < T.s (j + 1)) (hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a ∧ 0 < (T.pre j).c a)
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) (hpk : p < k)
    (hE0 : 0 ≤ (T.dat 0).energy (z 0 (T.s 0)))
    (hup : ∀ j, p ≤ j → j < k → ∀ x, (T.dat p).sqNorm (compact_pull T p j x) ≤
      Real.exp (σ + (T.s j - T.s p)) * (T.dat j).sqNorm x)
    (hlow : ∀ x, (T.pre k).sqNorm x ≤
      Real.exp (σ - (T.s k - T.s p)) * (T.dat p).sqNorm (compact_pull T p (k - 1) x))
    (U : Site l → ℝ) (hH : (T.dat p).sqNorm (z p (T.s p) - U) ≤ CH * T.action k z)
    (hsrc : ∀ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ k - 1),
      (T.dat (j - 1)).sqNorm ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U) ≤
        Qd * Co * T.action k z * lam j ^ 2)
    (hlam : ∀ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ k - 1), 0 ≤ lam j)
    (hΛ : ∑ j ∈ T.ret.filter (fun i => p < i ∧ i ≤ k - 1), lam j ≤ Λ)
    (hL : L ≤ T.s k - T.s p) (hCH : 0 ≤ CH) (hQC : 0 ≤ Qd * Co) :
    Real.sqrt ((T.pre k).sqNorm (T.endVal k z - U)) ≤ (Real.exp (σ / 2) * Real.exp (-L / 2) *
      Real.sqrt CH + Real.exp σ + Real.exp σ * Real.sqrt (Qd * Co) * Λ) *
        Real.sqrt (T.action k z) := by
  classical
  set A := T.action k z with hAdef
  set τ := T.s k - T.s p
  have hτ0 : 0 ≤ τ := by have := compact_mono T hs p k hpk.le le_rfl; simp only [τ]; linarith
  have hcp : ∀ a, 0 ≤ (T.dat p).c a := fun a => ((hpos p hpk.le a).1).le
  set N : (Site l → ℝ) → ℝ := fun y => Real.sqrt ((T.dat p).sqNorm y) with hN
  have hN0 : ∀ y, 0 ≤ N y := fun y => Real.sqrt_nonneg _
  have hA2 : ∑ j ∈ Finset.Ico p k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u)
      ≤ A := by
    have := compact_split T (p := p) hs (fun j hj => fun a => (hpos j hj a).1) z
    simp only [hAdef, Track.action]
    linarith
  have hA0 : 0 ≤ A := by
    simp only [hAdef, Track.action]
    have := compact_split T (p := k) hs (fun j hj => fun a => (hpos j hj a).1) z
    simp only [Finset.Ico_self, Finset.sum_empty] at this
    linarith
  set V := ∑ j ∈ Finset.Ico p k, compact_pull T p j (z j (T.s (j + 1)) - z j (T.s j))
  set R := T.ret.filter (fun i => p < i ∧ i ≤ k - 1)
  set Src := ∑ j ∈ R, compact_pull T p (j - 1) ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U)
  have hX : compact_pull T p (k - 1) (T.endVal k z - U) = (z p (T.s p) - U) + V + -Src := by
    have h1 := compact_tele T z hz hpk
    have h2 := compact_src T U k hpk
    rw [compact_pull_sub, Track.endVal]
    simp only [V, Src, R]
    rw [h1, ← h2]
    abel
  -- the three terms
  have hT1 : N (z p (T.s p) - U) ≤ Real.sqrt CH * Real.sqrt A := by
    rw [← Real.sqrt_mul hCH]; exact Real.sqrt_le_sqrt hH
  have hT2 : N V ≤ Real.exp ((σ + τ) / 2) * Real.sqrt A := by
    have h := compact_incr T hs (fun j hj a => (hpos j hj a).1) z hz hpk hup
    rw [← compact_sqrt_exp, ← Real.sqrt_mul (Real.exp_pos _).le]
    refine Real.sqrt_le_sqrt (h.trans ?_)
    rw [Real.exp_add, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h3 : 0 ≤ ∑ j ∈ Finset.Ico p k, ∫ u in T.s j..T.s (j + 1),
        (T.dat j).sqNorm (deriv (z j) u) := Finset.sum_nonneg fun j hj =>
      intervalIntegral.integral_nonneg (hs j (Finset.mem_Ico.1 hj).2).le fun u _ =>
        compact_sqNorm_nonneg _ (fun a => (hpos j (Finset.mem_Ico.1 hj).2.le a).1) _
    have h4 : Real.exp τ - 1 ≤ Real.exp τ := by linarith
    exact mul_le_mul h4 hA2 h3 (Real.exp_pos _).le
  have hT3 : N Src ≤ Real.exp ((σ + τ) / 2) * Real.sqrt (Qd * Co) * Λ * Real.sqrt A := by
    refine (compact_wnorm_sum R (T.dat p).c hcp _).trans ?_
    have hj : ∀ j ∈ R, N (compact_pull T p (j - 1)
        ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U)) ≤
        Real.exp ((σ + τ) / 2) * Real.sqrt (Qd * Co) * Real.sqrt A * lam j := by
      intro j hjR
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hjR
      have hu := hup (j - 1) (by omega) (by omega)
        ((T.grid j).jumpMap (T.pre j).c (T.dat j).c U - U)
      have hm := compact_mono T hs (j - 1) k (by omega) le_rfl
      have he : Real.exp (σ + (T.s (j - 1) - T.s p)) ≤ Real.exp (σ + τ) :=
        Real.exp_le_exp.2 (by simp only [τ]; linarith)
      have hs2 := hsrc j hjR
      have hl := hlam j hjR
      rw [show Real.exp ((σ + τ) / 2) * Real.sqrt (Qd * Co) * Real.sqrt A * lam j =
        Real.sqrt (Real.exp (σ + τ) * (Qd * Co * A * lam j ^ 2)) by
        rw [Real.sqrt_mul (Real.exp_pos _).le, compact_sqrt_exp,
          show Qd * Co * A * lam j ^ 2 = (Qd * Co) * (A * lam j ^ 2) by ring, Real.sqrt_mul hQC,
          Real.sqrt_mul hA0, Real.sqrt_sq hl]; ring]
      refine Real.sqrt_le_sqrt (hu.trans ?_)
      exact mul_le_mul he hs2 (compact_sqNorm_nonneg _ (fun a => (hpos (j - 1) (by omega) a).1) _)
        (Real.exp_pos _).le
    refine (Finset.sum_le_sum hj).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ Real.exp ((σ + τ) / 2) * Real.sqrt (Qd * Co) * Real.sqrt A * Λ :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
      _ = _ := by ring
  have hneg : N (-Src) = N Src := by
    simp only [hN, SpatialData.sqNorm, Pi.neg_apply, neg_sq]
  have hsum : N (compact_pull T p (k - 1) (T.endVal k z - U)) ≤
      Real.sqrt CH * Real.sqrt A + Real.exp ((σ + τ) / 2) * Real.sqrt A +
        Real.exp ((σ + τ) / 2) * Real.sqrt (Qd * Co) * Λ * Real.sqrt A := by
    rw [hX]
    have e1 := compact_wnorm_add (T.dat p).c (z p (T.s p) - U + V) (-Src) hcp
    have e2 := compact_wnorm_add (T.dat p).c (z p (T.s p) - U) V hcp
    have e3 : N ((z p (T.s p) - U) + V + -Src) ≤ N ((z p (T.s p) - U) + V) + N (-Src) := e1
    have e4 : N ((z p (T.s p) - U) + V) ≤ N (z p (T.s p) - U) + N V := e2
    linarith
  have hlow' : Real.sqrt ((T.pre k).sqNorm (T.endVal k z - U)) ≤
      Real.exp ((σ - τ) / 2) * N (compact_pull T p (k - 1) (T.endVal k z - U)) := by
    rw [← compact_sqrt_exp, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt (hlow _)
  refine hlow'.trans ((mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans (le_of_eq_of_le
    (b := Real.exp (σ / 2) * Real.exp (-τ / 2) * Real.sqrt CH * Real.sqrt A +
      Real.exp σ * Real.sqrt A + Real.exp σ * Real.sqrt (Qd * Co) * Λ * Real.sqrt A) ?_ ?_))
  · have e1 : Real.exp ((σ - τ) / 2) = Real.exp (σ / 2) * Real.exp (-τ / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp ((σ - τ) / 2) * Real.exp ((σ + τ) / 2) = Real.exp σ := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_add, mul_add, e1]
    rw [e1] at e2
    linear_combination (Real.sqrt A + Real.sqrt (Qd * Co) * Λ * Real.sqrt A) * e2
  · have hL' : Real.exp (-τ / 2) ≤ Real.exp (-L / 2) :=
      Real.exp_le_exp.2 (by simp only [τ]; linarith)
    have hsA := Real.sqrt_nonneg A
    have := mul_le_mul_of_nonneg_left hL' (Real.exp_pos (σ / 2)).le
    have h5 := mul_le_mul_of_nonneg_right this (mul_nonneg (Real.sqrt_nonneg CH) hsA)
    nlinarith

/-- The short case of §6.2.9 [sc-B3-5], before (6.19): with `h = J_tg`, `f = z(i)`,
`‖g‖_t ≤ (e^σ + e^{σ/2}ε)√A + e^{σ/2}K_ε‖P_ih‖_i`, from the pairing of `h = f + ∫J_sż` with `h`
and the sharp norm comparisons from node `0`. -/
theorem compact_short (T : Track l) {k : ℕ} {σ ε : ℝ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (z : ℕ → ℝ → Site l → ℝ)
    (hz : T.Admissible k z) (hk : 0 < k) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hup : ∀ j, 0 ≤ j → j < k → ∀ x, (T.dat 0).sqNorm (compact_pull T 0 j x) ≤
      Real.exp (σ + (T.s j - T.s 0)) * (T.dat j).sqNorm x)
    (hlow : ∀ x, (T.pre k).sqNorm x ≤
      Real.exp (σ - (T.s k - T.s 0)) * (T.dat 0).sqNorm (compact_pull T 0 (k - 1) x)) :
    Real.sqrt ((T.pre k).sqNorm (T.endVal k z)) ≤
      (Real.exp σ + Real.exp (σ / 2) * ε) * Real.sqrt (T.action k z) + Real.exp (σ / 2) *
        (1 + (Real.exp ((σ + (T.s k - T.s 0)) / 2) + 1 / (2 * ε)) / (2 * ε)) *
          Real.sqrt (∑ a, (T.dat 0).c a *
            (∑ b, (T.dat 0).P a b * compact_pull T 0 (k - 1) (T.endVal k z) b) ^ 2) := by
  classical
  set d := T.dat 0
  have hd := (hM 0 (Nat.zero_le _)).1
  have hc0 : ∀ a, 0 ≤ d.c a := fun a => (hd.1 a).le
  set Δ := T.s k - T.s 0 with hΔ
  have hΔ0 : 0 ≤ Δ := by have := compact_mono T hs 0 k (Nat.zero_le _) le_rfl; linarith
  set f := z 0 (T.s 0)
  set h := compact_pull T 0 (k - 1) (T.endVal k z)
  set V := ∑ j ∈ Finset.Ico 0 k, compact_pull T 0 j (z j (T.s (j + 1)) - z j (T.s j))
  have hhf : h = f + V := by
    have := compact_tele T z hz hk
    simp only [h, V, Track.endVal, this, f]
    abel
  set A₂ := ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u)
  have hA : T.action k z = d.energy f + A₂ := rfl
  have hA₂ : 0 ≤ A₂ := Finset.sum_nonneg fun j hj => intervalIntegral.integral_nonneg
    (hs j (Finset.mem_range.1 hj)).le fun u _ =>
      compact_sqNorm_nonneg _ (hM j (Finset.mem_range.1 hj).le).1.1 _
  have hEf := compact_energy_nonneg d hd f
  have hEh := compact_energy_nonneg d hd h
  set β := Real.sqrt (Real.exp σ * (Real.exp Δ - 1))
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have heΔ : 0 ≤ Real.exp Δ - 1 := by have := Real.one_le_exp hΔ0; linarith
  have hβ2 : β ^ 2 = Real.exp σ * (Real.exp Δ - 1) := Real.sq_sqrt (by positivity)
  have hV : Real.sqrt (d.sqNorm V) ≤ β * Real.sqrt A₂ := by
    have := compact_incr T hs (fun j hj => (hM j hj).1.1) z hz hk hup
    rw [← Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le heΔ)]
    refine Real.sqrt_le_sqrt (this.trans (le_of_eq ?_))
    simp only [A₂, Finset.range_eq_Ico, hΔ]
  set a := Real.sqrt (d.sqNorm h)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = d.sqNorm h := Real.sq_sqrt (compact_sqNorm_nonneg d hd.1 h)
  set Ph : Site l → ℝ := fun a => ∑ b, d.P a b * h b
  set Pn := Real.sqrt (∑ a, d.c a * Ph a ^ 2)
  have hPn0 : 0 ≤ Pn := Real.sqrt_nonneg _
  set nV := Real.sqrt (d.sqNorm V)
  have hnV0 : 0 ≤ nV := Real.sqrt_nonneg _
  have hDc : ∀ x : Site l → ℝ, ∀ a, ∑ b, d.D a b * d.c b * x b = ∑ b, d.P a b * x b :=
    fun x a => Finset.sum_congr rfl fun b _ => by rw [SpatialData.P]
  -- the pieces of the pairing
  have hsplit : a ^ 2 = (∑ a, d.c a * h a * f a) + ∑ a, d.c a * h a * V a := by
    rw [ha2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show h x = f x + V x from congrFun hhf x]; ring
  have hlf := compact_lap_eq d f h
  have hlh := compact_lap_eq d h h
  simp only [hDc] at hlf hlh
  have i1 : ∑ x, d.c x * h x * f x = f ⬝ᵥ (d.Lap *ᵥ h) + ∑ x, d.c x * f x * Ph x := by
    rw [hlf]
    have : ∑ x, d.c x * h x * f x = ∑ x, d.c x * f x * h x :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    simp only [Ph, Finset.mul_sum]
    ring
  have i2 : |f ⬝ᵥ (d.Lap *ᵥ h)| ≤ Real.sqrt (d.energy f) * Real.sqrt (d.energy h) := by
    rw [← Real.sqrt_mul hEf]; exact compact_energy_cs d hd f h
  have hPh : |∑ x, d.c x * h x * Ph x| ≤ a * Pn := compact_wcs _ _ _ _ hc0
  have i3 : d.energy h ≤ a ^ 2 + a * Pn := by
    have e : d.energy h = d.sqNorm h - ∑ x, d.c x * h x * Ph x := by
      rw [SpatialData.energy, hlh]
      simp only [Ph, Finset.mul_sum, SpatialData.sqNorm]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, ← ha2]
    linarith [neg_abs_le (∑ x, d.c x * h x * Ph x)]
  have i4 : |∑ x, d.c x * f x * Ph x| ≤ Real.sqrt (d.sqNorm f) * Pn := compact_wcs _ _ _ _ hc0
  have i5 : Real.sqrt (d.sqNorm f) ≤ a + nV := by
    have hfe : f = h + -V := by rw [hhf]; abel
    have := compact_wnorm_add d.c h (-V) hc0
    have e1 : ∑ x, d.c x * (h x + (-V) x) ^ 2 = d.sqNorm f := by rw [hfe]; rfl
    have e2 : ∑ x, d.c x * (-V) x ^ 2 = d.sqNorm V :=
      Finset.sum_congr rfl fun x _ => by rw [Pi.neg_apply, neg_sq]
    rw [e1, e2] at this
    exact this
  have i6 : |∑ x, d.c x * h x * V x| ≤ a * nV := compact_wcs _ _ _ _ hc0
  -- the joint Cauchy–Schwarz inequality
  set eh := Real.sqrt (d.energy h)
  set ef := Real.sqrt (d.energy f)
  have heh := Real.sq_sqrt hEh
  have hef := Real.sq_sqrt hEf
  have heh0 := Real.sqrt_nonneg (d.energy h)
  have hef0 := Real.sqrt_nonneg (d.energy f)
  have hsA₂ := Real.sq_sqrt hA₂
  have hsA₂0 := Real.sqrt_nonneg A₂
  have hjoint : ef * eh + a * β * Real.sqrt A₂ ≤
      Real.sqrt ((1 + β ^ 2) * a ^ 2 + a * Pn) * Real.sqrt (T.action k z) := by
    rw [← Real.sqrt_mul (show 0 ≤ (1 + β ^ 2) * a ^ 2 + a * Pn by positivity) (T.action k z), hA]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (ef * eh + a * β * Real.sqrt A₂) ^ 2 ≤
        (eh ^ 2 + (a * β) ^ 2) * (ef ^ 2 + Real.sqrt A₂ ^ 2) := by
      nlinarith [sq_nonneg (eh * Real.sqrt A₂ - a * β * ef)]
    rw [heh, hef, hsA₂] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hsA := Real.sqrt_nonneg (T.action k z)
  have hA₂A : Real.sqrt A₂ ≤ Real.sqrt (T.action k z) :=
    Real.sqrt_le_sqrt (by rw [hA]; linarith)
  have hmain : a ^ 2 ≤ Real.sqrt ((1 + β ^ 2) * a ^ 2 + a * Pn) * Real.sqrt (T.action k z) +
      Pn * (a + β * Real.sqrt (T.action k z)) := by
    have t1 := mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hA₂A hβ0)) hPn0
    have t2 := mul_le_mul_of_nonneg_left hV ha0
    have t3 : Real.sqrt (d.sqNorm f) * Pn ≤ a * Pn + nV * Pn := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right i5 hPn0
    have t4 : Pn * nV = nV * Pn := mul_comm _ _
    have t5 : Pn * (a + β * Real.sqrt (T.action k z)) =
        Pn * a + Pn * (β * Real.sqrt (T.action k z)) :=
      mul_add _ _ _
    have t6 : a * Pn = Pn * a := mul_comm _ _
    linarith [hsplit, i1, le_abs_self (f ⬝ᵥ (d.Lap *ᵥ h)), le_abs_self (∑ x, d.c x * f x * Ph x),
      le_abs_self (∑ x, d.c x * h x * V x)]
  have hq := compact_quad ha0 hPn0 (by positivity)
    hβ0 hε hmain
  -- back to `c_k^−`
  have hl : Real.sqrt ((T.pre k).sqNorm (T.endVal k z)) ≤ Real.exp ((σ - Δ) / 2) * a := by
    rw [← compact_sqrt_exp, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt (hlow _)
  have hγ : Real.sqrt (1 + β ^ 2) ≤ Real.exp ((σ + Δ) / 2) := by
    rw [← compact_sqrt_exp]
    refine Real.sqrt_le_sqrt ?_
    rw [hβ2, Real.exp_add]
    have := Real.one_le_exp hσ
    nlinarith
  have hβe : β ≤ Real.exp ((σ + Δ) / 2) := by
    rw [← compact_sqrt_exp]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.exp_add, mul_sub, mul_one]
    linarith [Real.exp_pos σ]
  have e1 : Real.exp ((σ - Δ) / 2) * Real.exp ((σ + Δ) / 2) = Real.exp σ := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((σ - Δ) / 2) ≤ Real.exp (σ / 2) := Real.exp_le_exp.2 (by linarith)
  have hK : (1 + (β + 1 / (2 * ε)) / (2 * ε)) ≤
      (1 + (Real.exp ((σ + Δ) / 2) + 1 / (2 * ε)) / (2 * ε)) := by
    gcongr
  have hE := Real.exp_pos ((σ - Δ) / 2)
  calc Real.sqrt ((T.pre k).sqNorm (T.endVal k z)) ≤ Real.exp ((σ - Δ) / 2) * a := hl
    _ ≤ Real.exp ((σ - Δ) / 2) * ((Real.sqrt (1 + β ^ 2) + ε) * Real.sqrt (T.action k z) +
        (1 + (β + 1 / (2 * ε)) / (2 * ε)) * Pn) := mul_le_mul_of_nonneg_left hq hE.le
    _ ≤ Real.exp ((σ - Δ) / 2) * ((Real.exp ((σ + Δ) / 2) + ε) * Real.sqrt (T.action k z) +
        (1 + (Real.exp ((σ + Δ) / 2) + 1 / (2 * ε)) / (2 * ε)) * Pn) := by gcongr
    _ = Real.exp σ * Real.sqrt (T.action k z) + Real.exp ((σ - Δ) / 2) * ε *
        Real.sqrt (T.action k z) + Real.exp ((σ - Δ) / 2) *
          (1 + (Real.exp ((σ + Δ) / 2) + 1 / (2 * ε)) / (2 * ε)) * Pn := by
        rw [← e1]; ring
    _ ≤ _ := by
        have hKp : 0 ≤ (1 + (Real.exp ((σ + Δ) / 2) + 1 / (2 * ε)) / (2 * ε)) := by positivity
        have t1 := mul_le_mul_of_nonneg_right e2 (mul_nonneg hε.le hsA)
        have t2 := mul_le_mul_of_nonneg_right e2 (mul_nonneg hKp hPn0)
        linarith

end CompactCases

end Anderson2D.Spatial
