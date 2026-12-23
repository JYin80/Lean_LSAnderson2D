module

public import Anderson2D.Grid.Param
public import Anderson2D.Grid.Taylor
public import Anderson2D.Grid.Azuma
public import Anderson2D.Grid.Space

/-!
# One frozen Gaussian step of a matrix polynomial

The derivative polynomials of `Z ↦ Z^q`, the frozen step of a matrix field on the symmetric box,
and the mean and pointwise change of `Z^q` over one step with explicit errors.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Grid



section PolyStep

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖M‖_{2→2} ≤ t` for a square complex matrix. -/
def MatOpLe (M : Matrix n n ℂ) (t : ℝ) : Prop :=
  ∀ u, ∑ a, ‖(M *ᵥ u) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖u a‖ ^ 2

/-- First derivative of `Z ↦ Z^q` at `Z` in the direction `H`: `∑_{a<q} Z^aHZ^{q−1−a}`. -/
def powD1 (Z H : Matrix n n ℂ) (q : ℕ) : Matrix n n ℂ :=
  ∑ a ∈ Finset.range q, Z ^ a * H * Z ^ (q - 1 - a)

/-- Second derivative of `Z ↦ Z^q` at `Z` in the directions `H, K`:
`∑_{a+b+c=q−2} (Z^aHZ^bKZ^c + Z^aKZ^bHZ^c)`. -/
def powD2 (Z H K : Matrix n n ℂ) (q : ℕ) : Matrix n n ℂ :=
  ∑ a ∈ Finset.range (q - 1), ∑ b ∈ Finset.range (q - 1 - a),
    (Z ^ a * H * Z ^ b * K * Z ^ (q - 2 - a - b) + Z ^ a * K * Z ^ b * H * Z ^ (q - 2 - a - b))

/-- The derivative in a conjugated direction: `D(Z^q)[ZHZ] = ∑_{a=1}^{q} Z^aHZ^{q+1−a}`. -/
theorem powD1_conj (Z H : Matrix n n ℂ) (q : ℕ) :
    powD1 Z (Z * H * Z) q = ∑ a ∈ Finset.Icc 1 q, Z ^ a * H * Z ^ (q + 1 - a) := by
  unfold powD1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, show q + 1 - 1 = q by omega]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [show q + 1 - (1 + a) = (q - 1 - a) + 1 by omega, add_comm 1 a, pow_succ, pow_succ']
  simp only [mul_assoc]

/-- The second derivative in a conjugated direction:
`D²(Z^q)[ZHZ, ZHZ] = 2∑_{a,d ≥ 1, a+d ≤ q} Z^aHZ^{q+2−a−d}HZ^d`. -/
theorem powD2_conj (Z H : Matrix n n ℂ) (q : ℕ) :
    powD2 Z (Z * H * Z) (Z * H * Z) q = (2 : ℂ) • ∑ a ∈ Finset.Icc 1 q,
      ∑ d ∈ Finset.Icc 1 (q - a), Z ^ a * H * Z ^ (q + 2 - a - d) * H * Z ^ d := by
  unfold powD2
  have hsub : ∑ a ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 (q - a),
      Z ^ a * H * Z ^ (q + 2 - a - d) * H * Z ^ d = ∑ a ∈ Finset.Icc 1 (q - 1),
      ∑ d ∈ Finset.Icc 1 (q - a), Z ^ a * H * Z ^ (q + 2 - a - d) * H * Z ^ d := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.sub_le q 1)) fun a ha hna => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at ha hna
    have : q - a = 0 := by omega
    simp [this]
  rw [hsub, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show q - 1 + 1 - 1 = q - 1 by omega, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show q - (1 + a) + 1 - 1 = q - 1 - a by omega, ← Finset.sum_range_reflect, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [show q - 2 - a - (q - 1 - a - 1 - b) = b by omega,
    show q - 1 - a - 1 - b = q - 2 - a - b by omega,
    show q + 2 - (1 + a) - (1 + b) = q - 2 - a - b + 1 + 1 by omega, add_comm 1 a, add_comm 1 b,
    two_smul, pow_succ Z (q - 2 - a - b + 1), pow_succ' Z (q - 2 - a - b), pow_succ Z a,
    pow_succ' Z b]
  simp only [mul_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of partial derivatives `∂_yΦ(b)`. -/
def matD1 (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (y : ι) : Matrix n n ℂ :=
  Matrix.of fun a c => fderiv ℝ (fun z => Φ z a c) b (Pi.single y 1)

/-- The matrix Laplacian `∑_y ∂²_{yy}Φ(b)`. -/
def matLap (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) : Matrix n n ℂ :=
  Matrix.of fun a c => ∑ y, iteratedFDeriv ℝ 2 (fun z => Φ z a c) b (fun _ => Pi.single y 1)

open scoped Classical in
/-- The frozen step of the field: `Φ(b + √v w)` on the box `{|w_y| ≤ x}`, `Φ(b)` outside. -/
def polyNext (x : ℝ) (b : ι → ℝ) (v : ℝ) (Φ : (ι → ℝ) → Matrix n n ℂ) (w : ι → ℝ) :
    Matrix n n ℂ :=
  if w ∈ gaussFreezeSet x then Φ (b + Real.sqrt v • w) else Φ b

/-- The entrywise Gaussian mean of the `q`-th power of the frozen step. -/
def polyMean (x : ℝ) (b : ι → ℝ) (v : ℝ) (Φ : (ι → ℝ) → Matrix n n ℂ) (q : ℕ) :
    Matrix n n ℂ :=
  Matrix.of fun a c => ∫ w, (polyNext x b v Φ w ^ q) a c ∂stdGauss ι

end PolyStep

section PolyWordSec

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ordered word sum `∑ Y^{a₀}H₁Y^{a₁}⋯H_kX^{a_k}` over `a₀ + ⋯ + a_k = m − k`, for the
letters `H₁, …, H_k` in this order. -/
def polyStep_word (Y X : Matrix n n ℂ) : ℕ → List (Matrix n n ℂ) → Matrix n n ℂ
  | m, [] => X ^ m
  | m, H :: Hs => ∑ a ∈ Finset.range m, Y ^ a * H * polyStep_word Y X (m - 1 - a) Hs

private theorem polyStep_tele (Y X : Matrix n n ℂ) (m : ℕ) :
    X ^ m = Y ^ m + ∑ a ∈ Finset.range m, Y ^ a * (X - Y) * X ^ (m - 1 - a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one]
    have h : ∑ a ∈ Finset.range m, Y ^ a * (X - Y) * X ^ (m + 1 - 1 - a) =
        (∑ a ∈ Finset.range m, Y ^ a * (X - Y) * X ^ (m - 1 - a)) * X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [show m + 1 - 1 - a = (m - 1 - a) + 1 by omega, pow_succ]
      simp only [mul_assoc]
    rw [h, ← sub_eq_of_eq_add' ih, pow_succ, pow_succ]
    noncomm_ring

private theorem polyStep_word_expand (Y X : Matrix n n ℂ) :
    ∀ (Hs : List (Matrix n n ℂ)) (m : ℕ),
      polyStep_word Y X m Hs = polyStep_word Y Y m Hs + polyStep_word Y X m (Hs ++ [X - Y])
  | [], m => by simpa [polyStep_word] using polyStep_tele Y X m
  | H :: Hs, m => by
    simp only [polyStep_word, List.cons_append]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [polyStep_word_expand Y X Hs, mul_add]

private theorem polyStep_word_add (Y X H K : Matrix n n ℂ) :
    ∀ (Hs₁ Hs₂ : List (Matrix n n ℂ)) (m : ℕ),
      polyStep_word Y X m (Hs₁ ++ (H + K) :: Hs₂) =
        polyStep_word Y X m (Hs₁ ++ H :: Hs₂) + polyStep_word Y X m (Hs₁ ++ K :: Hs₂)
  | [], Hs₂, m => by
    simp only [polyStep_word, List.nil_append, mul_add, add_mul, Finset.sum_add_distrib]
  | G :: Hs₁, Hs₂, m => by
    simp only [polyStep_word, List.cons_append]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [polyStep_word_add Y X H K Hs₁ Hs₂, mul_add]

private theorem polyStep_word_smul (Y X H : Matrix n n ℂ) (c : ℂ) :
    ∀ (Hs₁ Hs₂ : List (Matrix n n ℂ)) (m : ℕ),
      polyStep_word Y X m (Hs₁ ++ (c • H) :: Hs₂) = c • polyStep_word Y X m (Hs₁ ++ H :: Hs₂)
  | [], Hs₂, m => by
    simp only [polyStep_word, List.nil_append, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  | G :: Hs₁, Hs₂, m => by
    simp only [polyStep_word, List.cons_append, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [polyStep_word_smul Y X H c Hs₁ Hs₂, mul_smul_comm]

private theorem polyStep_word_sum (Y X : Matrix n n ℂ) {κ : Type*} (s : Finset κ)
    (f : κ → Matrix n n ℂ) (Hs₁ Hs₂ : List (Matrix n n ℂ)) (m : ℕ) :
    polyStep_word Y X m (Hs₁ ++ (∑ i ∈ s, f i) :: Hs₂) =
      ∑ i ∈ s, polyStep_word Y X m (Hs₁ ++ f i :: Hs₂) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := polyStep_word_smul Y X 0 0 Hs₁ Hs₂ m
    simpa using h
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, polyStep_word_add, ih]

private theorem polyStep_word_neg (Y X H : Matrix n n ℂ) (Hs₁ Hs₂ : List (Matrix n n ℂ))
    (m : ℕ) :
    polyStep_word Y X m (Hs₁ ++ (-H) :: Hs₂) = -polyStep_word Y X m (Hs₁ ++ H :: Hs₂) := by
  have h := polyStep_word_smul Y X H (-1) Hs₁ Hs₂ m
  simpa using h

private theorem polyStep_choose_sum (k m : ℕ) :
    ∑ a ∈ Finset.range m, (m - 1 - a).choose k = m.choose (k + 1) := by
  rw [← Finset.sum_range_reflect]
  have : ∀ a ∈ Finset.range m, (m - 1 - (m - 1 - a)).choose k = a.choose k := fun a ha => by
    rw [Finset.mem_range] at ha
    rw [show m - 1 - (m - 1 - a) = a by omega]
  rw [Finset.sum_congr rfl this]
  clear this
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

private theorem polyStep_powD1_eq (Y H : Matrix n n ℂ) (q : ℕ) :
    powD1 Y H q = polyStep_word Y Y q [H] := by
  simp [powD1, polyStep_word]

private theorem polyStep_powD2_eq (Y H K : Matrix n n ℂ) (q : ℕ) :
    powD2 Y H K q = polyStep_word Y Y q [H, K] + polyStep_word Y Y q [K, H] := by
  simp only [powD2, polyStep_word, Finset.sum_add_distrib]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ (n := p) (fun a => Y ^ a * H * _),
      Finset.sum_range_succ (n := p) (fun a => Y ^ a * K * _)]
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, Finset.mul_sum,
      Nat.add_sub_cancel]
    simp only [mul_zero, add_zero]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_)
      (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_) <;>
    · rw [Finset.mem_range] at ha hb
      rw [show p + 1 - 2 - a - b = p - a - 1 - b by omega]
      simp only [mul_assoc]

section Norms
open scoped Matrix.Norms.L2Operator

private theorem polyStep_matOpLe_iff (M : Matrix n n ℂ) (t : ℝ) : MatOpLe M t ↔ ‖M‖ ≤ |t| := by
  constructor
  · intro h
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg t) fun u => ?_
    have h1 := h (WithLp.ofLp u)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_abs,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa using h1
  · intro h u
    have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 u)
    have h2 : ‖M‖ * ‖WithLp.toLp 2 u‖ ≤ |t| * ‖WithLp.toLp 2 u‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    have h3 := (h1.trans h2)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h4
    simpa using h4

private theorem polyStep_norm_le_entry (M : Matrix n n ℂ) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ a c, ‖M a c‖ ≤ m) : ‖M‖ ≤ Fintype.card n * m := by
  have hM : MatOpLe M (Fintype.card n * m) := by
    intro u
    have h1 : ∀ a, ‖(M *ᵥ u) a‖ ≤ m * ∑ c, ‖u c‖ := by
      intro a
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h a c) (norm_nonneg _)
    have h2 : (∑ c, ‖u c‖) ^ 2 ≤ Fintype.card n * ∑ c, ‖u c‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun c => ‖u c‖)
      simpa using this
    calc ∑ a, ‖(M *ᵥ u) a‖ ^ 2 ≤ ∑ _a : n, (m * ∑ c, ‖u c‖) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h1 a) 2
      _ = Fintype.card n * m ^ 2 * (∑ c, ‖u c‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ Fintype.card n * m ^ 2 * (Fintype.card n * ∑ c, ‖u c‖ ^ 2) := by gcongr
      _ = (Fintype.card n * m) ^ 2 * ∑ c, ‖u c‖ ^ 2 := by ring
  rw [polyStep_matOpLe_iff] at hM
  exact hM.trans (le_of_eq (abs_of_nonneg (by positivity)))


private theorem polyStep_norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem polyStep_norm_pow_le (A : Matrix n n ℂ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero => simpa using polyStep_norm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem polyStep_word_norm (Y X : Matrix n n ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hY : ‖Y‖ ≤ ρ)
    (hX : ‖X‖ ≤ ρ) : ∀ (Hs : List (Matrix n n ℂ)) (m : ℕ),
      ‖polyStep_word Y X m Hs‖ ≤ m.choose Hs.length * ρ ^ (m - Hs.length) * (Hs.map norm).prod
  | [], m => by
    simp only [polyStep_word, List.length_nil, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, List.map_nil, List.prod_nil, mul_one]
    exact (polyStep_norm_pow_le X m).trans (pow_le_pow_left₀ (norm_nonneg _) hX m)
  | H :: Hs, m => by
    simp only [polyStep_word, List.length_cons, List.map_cons, List.prod_cons]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range m, ‖Y ^ a * H * polyStep_word Y X (m - 1 - a) Hs‖ ≤
        ((m - 1 - a).choose Hs.length : ℝ) * ρ ^ (m - (Hs.length + 1)) *
          (‖H‖ * (Hs.map norm).prod) := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hP : 0 ≤ (Hs.map norm).prod := List.prod_nonneg fun t ht => by
        obtain ⟨M, -, rfl⟩ := List.mem_map.1 ht
        exact norm_nonneg _
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (polyStep_word_norm Y X hρ hY hX Hs (m - 1 - a))
        (norm_nonneg _)).trans ?_
      have hYa : ‖Y ^ a * H‖ ≤ ρ ^ a * ‖H‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((polyStep_norm_pow_le Y a).trans (pow_le_pow_left₀ (norm_nonneg _) hY a))
          (norm_nonneg _))
      rcases Nat.lt_or_ge (m - 1 - a) Hs.length with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      · have hpow : ρ ^ a * ρ ^ (m - 1 - a - Hs.length) = ρ ^ (m - (Hs.length + 1)) := by
          rw [← pow_add]
          congr 1
          omega
        calc ‖Y ^ a * H‖ * (((m - 1 - a).choose Hs.length : ℝ) *
              ρ ^ (m - 1 - a - Hs.length) * (Hs.map norm).prod)
            ≤ ρ ^ a * ‖H‖ * (((m - 1 - a).choose Hs.length : ℝ) *
              ρ ^ (m - 1 - a - Hs.length) * (Hs.map norm).prod) :=
              mul_le_mul_of_nonneg_right hYa (by positivity)
          _ = _ := by rw [← hpow]; ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, polyStep_choose_sum]

private theorem polyStep_w_add1 (Y X H K : Matrix n n ℂ) (Hs : List (Matrix n n ℂ)) (m : ℕ) :
    polyStep_word Y X m ((H + K) :: Hs) =
      polyStep_word Y X m (H :: Hs) + polyStep_word Y X m (K :: Hs) :=
  polyStep_word_add Y X H K [] Hs m

private theorem polyStep_w_add2 (Y X A H K : Matrix n n ℂ) (Hs : List (Matrix n n ℂ)) (m : ℕ) :
    polyStep_word Y X m (A :: (H + K) :: Hs) =
      polyStep_word Y X m (A :: H :: Hs) + polyStep_word Y X m (A :: K :: Hs) :=
  polyStep_word_add Y X H K [A] Hs m

private theorem polyStep_w_add3 (Y X A B H K : Matrix n n ℂ) (Hs : List (Matrix n n ℂ))
    (m : ℕ) : polyStep_word Y X m (A :: B :: (H + K) :: Hs) =
      polyStep_word Y X m (A :: B :: H :: Hs) + polyStep_word Y X m (A :: B :: K :: Hs) :=
  polyStep_word_add Y X H K [A, B] Hs m

private theorem polyStep_w_smul1 (Y X H : Matrix n n ℂ) (c : ℂ) (Hs : List (Matrix n n ℂ))
    (m : ℕ) : polyStep_word Y X m ((c • H) :: Hs) = c • polyStep_word Y X m (H :: Hs) :=
  polyStep_word_smul Y X H c [] Hs m

private theorem polyStep_w_smul2 (Y X A H : Matrix n n ℂ) (c : ℂ) (Hs : List (Matrix n n ℂ))
    (m : ℕ) : polyStep_word Y X m (A :: (c • H) :: Hs) = c • polyStep_word Y X m (A :: H :: Hs) :=
  polyStep_word_smul Y X H c [A] Hs m

private theorem polyStep_xq (Y X : Matrix n n ℂ) (q : ℕ) :
    X ^ q = Y ^ q + polyStep_word Y Y q [X - Y] + polyStep_word Y X q [X - Y, X - Y] := by
  have e0 := polyStep_word_expand Y X [] q
  have e1 := polyStep_word_expand Y X [X - Y] q
  simp only [polyStep_word, List.nil_append, List.cons_append] at e0 e1 ⊢
  rw [e0, e1, add_assoc]

private theorem polyStep_xq4 (Y X : Matrix n n ℂ) (q : ℕ) :
    X ^ q = Y ^ q + polyStep_word Y Y q [X - Y] + polyStep_word Y Y q [X - Y, X - Y] +
      polyStep_word Y Y q [X - Y, X - Y, X - Y] +
        polyStep_word Y X q [X - Y, X - Y, X - Y, X - Y] := by
  have e2 := polyStep_word_expand Y X [X - Y, X - Y] q
  have e3 := polyStep_word_expand Y X [X - Y, X - Y, X - Y] q
  simp only [List.cons_append, List.nil_append] at e2 e3
  rw [polyStep_xq Y X q, e2, e3]
  abel

private theorem polyStep_pow_two (R ε : ℝ) (hR : 0 < R) (hε : 0 ≤ ε) {q j : ℕ} (hj : j ≤ q)
    (h : 2 * q * ε ≤ R) : (R + ε) ^ j ≤ 2 * R ^ j := by
  set t := ε / R with ht
  have ht0 : 0 ≤ t := div_nonneg hε hR.le
  have hqt : (q : ℝ) * t ≤ 1 / 2 := by
    rw [ht, ← mul_div_assoc, div_le_iff₀ hR]
    linarith
  have hRt : R + ε = R * (1 + t) := by
    rw [ht]
    field_simp
  have hpow : (1 + t) ^ q ≤ 2 := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · simp [h0]
    · have ht1 : t ≤ 1 / 2 := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hpos
        nlinarith
      have h1 : (1 + t) ^ q * (1 - t) ^ q ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by nlinarith) (by nlinarith)
      have h2 : 1 + (q : ℝ) * -t ≤ (1 + -t) ^ q := one_add_mul_le_pow (by linarith) q
      have h3 : (0 : ℝ) ≤ (1 + t) ^ q := by positivity
      rw [← sub_eq_add_neg] at h2
      nlinarith
  rw [hRt, mul_pow]
  have : (1 + t) ^ j ≤ (1 + t) ^ q := pow_le_pow_right₀ (by linarith) hj
  nlinarith [pow_pos hR j]

private theorem polyStep_wnorm (Y : Matrix n n ℂ) {R : ℝ} (hR : 0 ≤ R) (hY : ‖Y‖ ≤ R)
    (Hs : List (Matrix n n ℂ)) (m : ℕ) :
    ‖polyStep_word Y Y m Hs‖ ≤ m.choose Hs.length * R ^ (m - Hs.length) * (Hs.map norm).prod :=
  polyStep_word_norm Y Y hR hY hY Hs m

private theorem polyStep_choose2 (q : ℕ) : 2 * (q.choose 2 : ℝ) ≤ (q : ℝ) ^ 2 := by
  have h := Nat.choose_le_pow_div (α := ℝ) 2 q
  norm_num [Nat.factorial] at h
  linarith

private theorem polyStep_chooseK (q k : ℕ) : (q.choose k : ℝ) ≤ (q : ℝ) ^ k := by
  exact_mod_cast Nat.choose_le_pow q k

private theorem polyStep_absorb (q : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (h : 2 * q * ε ≤ R) : (q.choose 3 : ℝ) * R ^ (q - 3) * ε ≤ q ^ 2 * R ^ (q - 2) / 2 := by
  rcases Nat.lt_or_ge q 3 with hq | hq
  · rw [Nat.choose_eq_zero_of_lt hq]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hc := polyStep_chooseK q 3
    have hRR : R ^ (q - 2) = R ^ (q - 3) * R := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hRR]
    have hp := pow_pos hR (q - 3)
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q.choose 3 : ℝ) * R ^ (q - 3) * ε ≤ (q : ℝ) ^ 3 * R ^ (q - 3) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le) hε
      _ = q ^ 2 * R ^ (q - 3) * (q * ε) := by ring
      _ ≤ q ^ 2 * R ^ (q - 3) * (R / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

private theorem polyStep_alg_point (Y X V N : Matrix n n ℂ) (q : ℕ) {R Λ εT : ℝ}
    (hR : 0 < R) (hΛ0 : 0 ≤ Λ) (hεT : 0 ≤ εT) (hX : X = Y + (V + N)) (hY : ‖Y‖ ≤ R)
    (hV : ‖V‖ ≤ Λ) (hN : ‖N‖ ≤ εT) (hq : 2 * q * (Λ + εT) ≤ R) :
    ‖X ^ q - Y ^ q - polyStep_word Y Y q [V]‖ ≤
      q * R ^ (q - 1) * εT + q ^ 2 * R ^ (q - 2) * (Λ + εT) ^ 2 := by
  have hD : X - Y = V + N := by rw [hX]; abel
  have hDn : ‖X - Y‖ ≤ Λ + εT := hD ▸ (norm_add_le _ _).trans (add_le_add hV hN)
  have hXn : ‖X‖ ≤ R + (Λ + εT) := by
    have : X = Y + (X - Y) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hY hDn)
  have hid : X ^ q - Y ^ q - polyStep_word Y Y q [V] =
      polyStep_word Y Y q [N] + polyStep_word Y X q [X - Y, X - Y] := by
    rw [polyStep_xq Y X q]
    rw [show polyStep_word Y Y q [X - Y] = polyStep_word Y Y q [V] + polyStep_word Y Y q [N] by
      rw [hD]; exact polyStep_w_add1 Y Y V N [] q]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := polyStep_wnorm Y hR.le hY [N] q
    simp only [List.length_cons, List.length_nil, zero_add, Nat.choose_one_right,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left hN (by positivity)
  · have hρ : 0 ≤ R + (Λ + εT) := by linarith
    have h := polyStep_word_norm Y X hρ (by linarith) hXn [X - Y, X - Y] q
    simp only [List.length_cons, List.length_nil, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at h
    have hp := polyStep_pow_two R (Λ + εT) hR (by linarith) (Nat.sub_le q (1 + 1)) hq
    have hc := polyStep_choose2 q
    have hDD : ‖X - Y‖ * ‖X - Y‖ ≤ (Λ + εT) ^ 2 := by
      rw [sq]; exact mul_le_mul hDn hDn (norm_nonneg _) (by linarith)
    refine h.trans ?_
    calc (q.choose (1 + 1) : ℝ) * (R + (Λ + εT)) ^ (q - (1 + 1)) * (‖X - Y‖ * ‖X - Y‖)
        ≤ (q.choose 2 : ℝ) * (2 * R ^ (q - 2)) * (Λ + εT) ^ 2 := by
          gcongr
      _ = 2 * (q.choose 2 : ℝ) * R ^ (q - 2) * (Λ + εT) ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 2 * R ^ (q - 2) * (Λ + εT) ^ 2 := by gcongr

private theorem polyStep_alg_id (Y X V P E : Matrix n n ℂ) (q : ℕ)
    (hX : X = Y + (V + (P + E))) :
    X ^ q - (Y ^ q + polyStep_word Y Y q [P] + polyStep_word Y Y q [V, V]) -
        (polyStep_word Y Y q [V] + polyStep_word Y Y q [V, P] + polyStep_word Y Y q [P, V] +
          polyStep_word Y Y q [V, V, V]) =
      polyStep_word Y Y q [E] + (polyStep_word Y Y q [V, E] + polyStep_word Y Y q [E, V]) +
        polyStep_word Y Y q [P + E, P + E] +
        (polyStep_word Y Y q [V, V, P + E] + polyStep_word Y Y q [V, P + E, V] +
          polyStep_word Y Y q [P + E, V, V]) +
        (polyStep_word Y Y q [V, P + E, P + E] + polyStep_word Y Y q [P + E, V, P + E] +
          polyStep_word Y Y q [P + E, P + E, V] + polyStep_word Y Y q [P + E, P + E, P + E]) +
        polyStep_word Y X q [X - Y, X - Y, X - Y, X - Y] := by
  have hD : X - Y = V + (P + E) := by rw [hX]; abel
  rw [polyStep_xq4 Y X q]
  generalize polyStep_word Y X q [X - Y, X - Y, X - Y, X - Y] = G4
  rw [hD]
  simp only [polyStep_w_add1, polyStep_w_add2, polyStep_w_add3]
  abel

private theorem polyStep_mean_arith (q : ℕ) {R Λ εT e3 : ℝ} (hR : 0 < R) (hΛ0 : 0 ≤ Λ)
    (hεT : 0 ≤ εT) (he30 : 0 ≤ e3) (hq : 2 * q * (Λ + εT) ≤ R)
    {a1 a2 a3 a4 c1 c2 c3 d1 d2 d3 d4 g : ℝ}
    (b1 : a1 ≤ q * R ^ (q - 1) * e3)
    (b2 : a2 ≤ (q.choose 2 : ℝ) * R ^ (q - 2) * (Λ * e3))
    (b3 : a3 ≤ (q.choose 2 : ℝ) * R ^ (q - 2) * (e3 * Λ))
    (b4 : a4 ≤ (q.choose 2 : ℝ) * R ^ (q - 2) * (εT * εT))
    (t1 : c1 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (Λ * (Λ * εT)))
    (t2 : c2 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (Λ * (εT * Λ)))
    (t3 : c3 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (Λ * Λ)))
    (t4 : d1 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (Λ * (εT * εT)))
    (t5 : d2 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (Λ * εT)))
    (t6 : d3 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (εT * Λ)))
    (t7 : d4 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (εT * εT)))
    (b5 : g ≤ (q.choose 4 : ℝ) * (2 * R ^ (q - 4)) * (Λ + εT) ^ 4) :
    a1 + (a2 + a3) + a4 + (c1 + c2 + c3) + (d1 + d2 + d3 + d4) + g ≤
      q * R ^ (q - 1) * e3 + q ^ 2 * R ^ (q - 2) * (2 * Λ * e3 + 5 / 2 * εT ^ 2) +
        3 * q ^ 3 * R ^ (q - 3) * Λ ^ 2 * εT + 2 * q ^ 4 * R ^ (q - 4) * (Λ + εT) ^ 4 := by
  have k2 := polyStep_choose2 q
  have k3 := polyStep_chooseK q 3
  have k4 := polyStep_chooseK q 4
  have hab := polyStep_absorb q hR (by linarith : 0 ≤ Λ + εT) hq
  have hP2 : 0 ≤ R ^ (q - 2) := by positivity
  have hP3 : 0 ≤ R ^ (q - 3) := by positivity
  have hP4 : 0 ≤ R ^ (q - 4) := by positivity
  have hc3 : (0 : ℝ) ≤ q.choose 3 := Nat.cast_nonneg _
  have e2 := mul_le_mul_of_nonneg_right k2 (mul_nonneg hP2 (mul_nonneg hΛ0 he30))
  have e2' := mul_le_mul_of_nonneg_right k2 (mul_nonneg hP2 (mul_nonneg hεT hεT))
  have f3 := mul_le_mul_of_nonneg_right k3 (mul_nonneg hP3 (mul_nonneg hΛ0 (mul_nonneg hΛ0 hεT)))
  have e4 := mul_le_mul_of_nonneg_right k4
    (mul_nonneg hP4 (pow_nonneg (by linarith : 0 ≤ Λ + εT) 4))
  have eg := mul_le_mul_of_nonneg_right hab (mul_nonneg hεT hεT)
  have hgrp : (q.choose 3 : ℝ) * R ^ (q - 3) * (Λ * (εT * εT)) +
      (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (Λ * εT)) +
      (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (εT * Λ)) +
      (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (εT * εT)) ≤
        3 * ((q.choose 3 : ℝ) * R ^ (q - 3) * (Λ + εT) * (εT * εT)) := by
    have h0 : 0 ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (εT * (εT * εT)) :=
      mul_nonneg (mul_nonneg hc3 hP3) (mul_nonneg hεT (mul_nonneg hεT hεT))
    ring_nf
    ring_nf at h0
    linarith
  have s1 : 0 ≤ (q : ℝ) ^ 2 * R ^ (q - 2) * Λ * e3 := by positivity
  have s2 : 0 ≤ (q : ℝ) ^ 2 * R ^ (q - 2) * εT ^ 2 := by positivity
  ring_nf at s1 s2 e2 e2' f3 e4 eg hgrp b2 b3 b4 t1 t2 t3 t4 t5 t6 t7 b5 ⊢
  linarith

private theorem polyStep_alg_mean (Y X V P E : Matrix n n ℂ) (q : ℕ) {R Λ εT e3 : ℝ}
    (hR : 0 < R) (hΛ0 : 0 ≤ Λ) (hεT : 0 ≤ εT) (hX : X = Y + (V + (P + E)))
    (hY : ‖Y‖ ≤ R) (hV : ‖V‖ ≤ Λ) (hN : ‖P + E‖ ≤ εT) (hE : ‖E‖ ≤ e3)
    (hq : 2 * q * (Λ + εT) ≤ R) :
    ‖X ^ q - (Y ^ q + polyStep_word Y Y q [P] + polyStep_word Y Y q [V, V]) -
        (polyStep_word Y Y q [V] + polyStep_word Y Y q [V, P] + polyStep_word Y Y q [P, V] +
          polyStep_word Y Y q [V, V, V])‖ ≤
      q * R ^ (q - 1) * e3 + q ^ 2 * R ^ (q - 2) * (2 * Λ * e3 + 5 / 2 * εT ^ 2) +
        3 * q ^ 3 * R ^ (q - 3) * Λ ^ 2 * εT + 2 * q ^ 4 * R ^ (q - 4) * (Λ + εT) ^ 4 := by
  have hD : X - Y = V + (P + E) := by rw [hX]; abel
  have hDn : ‖X - Y‖ ≤ Λ + εT := hD ▸ (norm_add_le _ _).trans (add_le_add hV hN)
  have hXn : ‖X‖ ≤ R + (Λ + εT) := by
    have : X = Y + (X - Y) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hY hDn)
  have he30 : 0 ≤ e3 := (norm_nonneg _).trans hE
  rw [polyStep_alg_id Y X V P E q hX]
  generalize hG : polyStep_word Y X q [X - Y, X - Y, X - Y, X - Y] = G4
  generalize P + E = N at hN ⊢
  have hwn := polyStep_wnorm Y hR.le hY
  have b1 : ‖polyStep_word Y Y q [E]‖ ≤ q * R ^ (q - 1) * e3 := by
    have h := hwn [E] q
    simp only [List.length_cons, List.length_nil, zero_add, Nat.choose_one_right,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have b2 : ∀ A B : Matrix n n ℂ, ∀ a b' : ℝ, ‖A‖ ≤ a → ‖B‖ ≤ b' →
      ‖polyStep_word Y Y q [A, B]‖ ≤ (q.choose 2 : ℝ) * R ^ (q - 2) * (a * b') := by
    intro A B a b' hA hB
    have h := hwn [A, B] q
    simp only [List.length_cons, List.length_nil, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)) (by positivity))
  have b3 : ∀ A B C : Matrix n n ℂ, ∀ a b' c : ℝ, ‖A‖ ≤ a → ‖B‖ ≤ b' → ‖C‖ ≤ c →
      ‖polyStep_word Y Y q [A, B, C]‖ ≤ (q.choose 3 : ℝ) * R ^ (q - 3) * (a * (b' * c)) := by
    intro A B C a b' c hA hB hC
    have h := hwn [A, B, C] q
    simp only [List.length_cons, List.length_nil, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul hA (mul_le_mul hB hC (norm_nonneg _)
      ((norm_nonneg _).trans hB)) (by positivity) ((norm_nonneg _).trans hA)) (by positivity))
  have b4 : ‖G4‖ ≤ (q.choose 4 : ℝ) * (2 * R ^ (q - 4)) * (Λ + εT) ^ 4 := by
    have hρ : 0 ≤ R + (Λ + εT) := by linarith
    have h := polyStep_word_norm Y X hρ (by linarith) hXn [X - Y, X - Y, X - Y, X - Y] q
    simp only [List.length_cons, List.length_nil, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hG] at h
    have hp := polyStep_pow_two R (Λ + εT) hR (by linarith) (Nat.sub_le q 4) hq
    have h4 : ‖X - Y‖ * (‖X - Y‖ * (‖X - Y‖ * ‖X - Y‖)) ≤ (Λ + εT) ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hDn 4
      rw [pow_succ, pow_succ, pow_succ, pow_one] at this
      rw [← mul_assoc, ← mul_assoc]
      exact this
    have hc0 : (0 : ℝ) ≤ q.choose 4 := Nat.cast_nonneg _
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hc0) h4 (by positivity)
      (by positivity))
  have n2 : ∀ a b : Matrix n n ℂ, ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le
  refine ((n2 _ _).trans (add_le_add ((n2 _ _).trans (add_le_add ((n2 _ _).trans (add_le_add
      ((n2 _ _).trans (add_le_add ((n2 _ _).trans (add_le_add le_rfl (n2 _ _))) le_rfl))
      ((n2 _ _).trans (add_le_add (n2 _ _) le_rfl))))
      ((n2 _ _).trans (add_le_add ((n2 _ _).trans (add_le_add (n2 _ _) le_rfl)) le_rfl))))
      le_rfl)).trans ?_
  exact polyStep_mean_arith q hR hΛ0 hεT he30 hq b1 (b2 V E Λ e3 hV hE) (b2 E V e3 Λ hE hV)
    (b2 N N εT εT hN hN) (b3 V V N Λ Λ εT hV hV hN) (b3 V N V Λ εT Λ hV hN hV)
    (b3 N V V εT Λ Λ hN hV hV) (b3 V N N Λ εT εT hV hN hN) (b3 N V N εT Λ εT hN hV hN)
    (b3 N N V εT εT Λ hN hN hV) (b3 N N N εT εT εT hN hN hN) b4

end Norms

end PolyWordSec

section MInt
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω]

private theorem polyStep_inner_eq (N : Matrix n n ℂ) (y u : EuclideanSpace ℂ n) :
    inner ℂ y (toEuclideanCLM (n := n) (𝕜 := ℂ) N u) =
      ∑ a, ∑ c, starRingEnd ℂ (y a) * (N a c * u c) := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]

private theorem polyStep_norm_mint {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → Matrix n n ℂ) (hf : ∀ a c, Integrable (fun w => f w a c) μ) {t : ℝ}
    (ht : ∀ w, ‖f w‖ ≤ t) :
    ‖(Matrix.of fun a c => ∫ w, f w a c ∂μ : Matrix n n ℂ)‖ ≤ t := by
  set M : Matrix n n ℂ := Matrix.of fun a c => ∫ w, f w a c ∂μ with hM
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure μ
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (ht w₀)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht0 fun u => ?_
  set y := toEuclideanCLM (n := n) (𝕜 := ℂ) M u with hy
  have hint : ∀ a c, Integrable (fun w => starRingEnd ℂ (y a) * (f w a c * u c)) μ :=
    fun a c => ((hf a c).mul_const _).const_mul _
  have key : inner ℂ y y = ∫ w, inner ℂ y (toEuclideanCLM (n := n) (𝕜 := ℂ) (f w) u) ∂μ := by
    have e0 : inner ℂ y y = inner ℂ y (toEuclideanCLM (n := n) (𝕜 := ℂ) M u) := rfl
    rw [e0, polyStep_inner_eq]
    simp_rw [polyStep_inner_eq]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => hint a c]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun c _ => hint a c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, integral_mul_const]
    simp [hM]
  have hb : ‖inner ℂ y y‖ ≤ ‖y‖ * (t * ‖u‖) := by
    rw [key]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖y‖ * (t * ‖u‖))
      (f := fun w => inner ℂ y (toEuclideanCLM (n := n) (𝕜 := ℂ) (f w) u))
      (Filter.Eventually.of_forall fun w => by
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact ((toEuclideanCLM (n := n) (𝕜 := ℂ) (f w)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (ht w) (norm_nonneg _)))
    simpa using this
  rw [inner_self_eq_norm_sq_to_K] at hb
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hb
  rw [sq] at hb
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left hb hpos

end MInt

section Taylor

private theorem polyStep_line_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (s : Set E) (hso : IsOpen s) (hf : ContDiffOn ℝ 3 f s)
    (x y : E) (t : ℝ) (ht : x + t • y ∈ s) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (fun u : ℝ => f (x + u • y)) t =
      iteratedFDeriv ℝ i f (x + t • y) (fun _ => y) := by
  set ℓ : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y with hℓ
  have hℓa : ∀ u, ℓ u = u • y := fun u => by simp [hℓ]
  set s₁ : Set E := (fun z => x + z) ⁻¹' s with hs₁
  have hs₁o : IsOpen s₁ := hso.preimage (by fun_prop)
  have hf₁ : ContDiffOn ℝ 3 (fun z => f (x + z)) s₁ :=
    hf.comp (by fun_prop) (fun z hz => hz)
  set O : Set ℝ := ℓ ⁻¹' s₁ with hO
  have hOo : IsOpen O := hs₁o.preimage ℓ.continuous
  have htO : t ∈ O := by simpa [hO, hs₁, hℓa] using ht
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right ℓ hf₁ hs₁o.uniqueDiffOn
    hOo.uniqueDiffOn htO (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hOo htO, iteratedFDerivWithin_of_isOpen i hs₁o htO]
    at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hg : (fun u : ℝ => f (x + u • y)) = (fun z => f (x + z)) ∘ ℓ := by
    funext u
    simp [hℓa]
  rw [hg, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left]
  simp [hℓa]

private theorem polyStep_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (hso : IsOpen s) (hf : ContDiffOn ℝ 3 f s) (K : ℝ) (x y : E)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, x + u • y ∈ s)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + u • y)‖ ≤ K) :
    |f (x + y) - f x - fderiv ℝ f x y - (1 / 2) * iteratedFDeriv ℝ 2 f x ![y, y]| ≤
      K * ‖y‖ ^ 3 / 6 := by
  set g : ℝ → ℝ := fun u => f (x + u • y) with hg
  set O : Set ℝ := {u | x + u • y ∈ s} with hO
  have hOo : IsOpen O := hso.preimage (by fun_prop)
  have hsegO : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∈ O := hseg
  have hgO : ContDiffOn ℝ 3 g O := hf.comp (by fun_prop) (fun u hu => hu)
  have hgat : ∀ u ∈ O, ContDiffAt ℝ 3 g u := fun u hu => hgO.contDiffAt (hOo.mem_nhds hu)
  have hI : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hwithin : ∀ k : ℕ, k ≤ 3 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Set.Icc 0 1) u =
        iteratedFDeriv ℝ k f (x + u • y) (fun _ => y) := by
    intro k hk u hu
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgat u (hsegO u hu)).of_le (by exact_mod_cast hk)) hu]
    exact polyStep_line_iteratedDeriv f s hso hf x y u (hseg u hu) k hk
  have hcd : ContDiffOn ℝ 2 g (Set.uIcc 0 1) := by
    rw [hI]
    exact (hgO.mono fun u hu => hsegO u hu).of_le (by norm_num)
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 2 g (Set.uIcc 0 1)) (Set.uIoo 0 1) := by
    rw [hI]
    have h3 : ContDiffOn ℝ 3 g (Set.Icc 0 1) := hgO.mono fun u hu => hsegO u hu
    exact (h3.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)).mono (Set.uIoo_subset_uIcc_self.trans hI.le)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange (n := 2) (x₀ := 0) (x := 1)
    zero_ne_one hcd hdiff
  have hξI : ξ ∈ Set.Icc (0 : ℝ) 1 := (Set.uIoo_subset_uIcc_self.trans hI.le) hξ
  rw [hI, taylor_within_apply] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, one_pow,
    mul_one, smul_eq_mul] at hrem
  rw [hwithin 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩, hwithin 1 (by norm_num) 0
    ⟨le_rfl, zero_le_one⟩, hwithin 2 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
    hwithin 3 le_rfl ξ hξI] at hrem
  simp only [zero_smul, add_zero, one_smul, hg, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply] at hrem
  have h2 : iteratedFDeriv ℝ 2 f x (fun _ => y) = iteratedFDeriv ℝ 2 f x ![y, y] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hbound : |iteratedFDeriv ℝ 3 f (x + ξ • y) (fun _ => y)| ≤ K * ‖y‖ ^ 3 := by
    have h1 := (iteratedFDeriv ℝ 3 f (x + ξ • y)).le_opNorm (fun _ => y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [← Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_right (hK ξ hξI) (by positivity))
  rw [h2] at hrem
  have e : f (x + y) - f x - fderiv ℝ f x y - 1 / 2 * iteratedFDeriv ℝ 2 f x ![y, y] =
      iteratedFDeriv ℝ 3 f (x + ξ • y) (fun _ => y) / 6 := by
    norm_num [Nat.factorial] at hrem
    linear_combination hrem
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right hbound (by norm_num)

variable {ι : Type*} [Fintype ι]

private theorem polyStep_isOpen_cd (F : (ι → ℝ) → ℝ) : IsOpen {z | ContDiffAt ℝ 3 F z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact ContDiffAt.eventually hz (by simp)

private theorem polyStep_taylor_real {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {r K : ℝ}
    (hF : DerivCap F b r K) {u : ι → ℝ} (hu : ‖u‖ ≤ r) :
    |F (b + u) - F b - fderiv ℝ F b u - (1 / 2) * iteratedFDeriv ℝ 2 F b ![u, u]| ≤
      K * ‖u‖ ^ 3 / 6 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, b + t • u ∈ Metric.closedBall b r := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    nlinarith [norm_nonneg u, ht.2]
  exact polyStep_segment F {z | ContDiffAt ℝ 3 F z} (polyStep_isOpen_cd F)
    (fun z hz => (show ContDiffAt ℝ 3 F z from hz).contDiffWithinAt) K b u
    (fun t ht => (hF _ (hseg t ht)).1) (fun t ht => (hF _ (hseg t ht)).2 3 (by simp))

/-- A complex function is `C³` at a point when its real and imaginary parts are. -/
private theorem polyStep_cd_cplx {φ : (ι → ℝ) → ℂ} {z : ι → ℝ}
    (hre : ContDiffAt ℝ 3 (fun z => (φ z).re) z) (him : ContDiffAt ℝ 3 (fun z => (φ z).im) z) :
    ContDiffAt ℝ 3 φ z := by
  have h : φ = fun z => (((φ z).re : ℝ) : ℂ) + (((φ z).im : ℝ) : ℂ) * Complex.I := by
    funext z
    exact (Complex.re_add_im (φ z)).symm
  rw [h]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z him).mul contDiffAt_const)

private theorem polyStep_iter_re {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hφ : ContDiffAt ℝ 3 φ z)
    (i : ℕ) (hi : i ≤ 3) (m : Fin i → ι → ℝ) :
    iteratedFDeriv ℝ i (fun z => (φ z).re) z m = (iteratedFDeriv ℝ i φ z m).re := by
  have h := Complex.reCLM.iteratedFDeriv_comp_left hφ (i := i) (by exact_mod_cast hi)
  have e : (fun z => (φ z).re) = Complex.reCLM ∘ φ := rfl
  rw [e, h]
  rfl

private theorem polyStep_iter_im {φ : (ι → ℝ) → ℂ} {z : ι → ℝ} (hφ : ContDiffAt ℝ 3 φ z)
    (i : ℕ) (hi : i ≤ 3) (m : Fin i → ι → ℝ) :
    iteratedFDeriv ℝ i (fun z => (φ z).im) z m = (iteratedFDeriv ℝ i φ z m).im := by
  have h := Complex.imCLM.iteratedFDeriv_comp_left hφ (i := i) (by exact_mod_cast hi)
  have e : (fun z => (φ z).im) = Complex.imCLM ∘ φ := rfl
  rw [e, h]
  rfl

private theorem polyStep_two_apply (φ : (ι → ℝ) → ℂ) (z u v : ι → ℝ) :
    iteratedFDeriv ℝ 2 φ z ![u, v] = fderiv ℝ (fderiv ℝ φ) z u v := by
  rw [iteratedFDeriv_two_apply]
  rfl

private theorem polyStep_norm_cplx (c : ℂ) {t : ℝ} (hre : |c.re| ≤ t) (him : |c.im| ≤ t) :
    ‖c‖ ≤ 2 * t := by
  have := Complex.norm_le_abs_re_add_abs_im c
  linarith

private theorem polyStep_hess_le {φ : (ι → ℝ) → ℂ} {b : ι → ℝ} {r K : ℝ} (hr : 0 ≤ r)
    (hre : DerivCap (fun z => (φ z).re) b r K) (him : DerivCap (fun z => (φ z).im) b r K)
    (u v : ι → ℝ) : ‖fderiv ℝ (fderiv ℝ φ) b u v‖ ≤ 2 * (K * ‖u‖ * ‖v‖) := by
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self hr
  have hφ := polyStep_cd_cplx (hre b hb).1 (him b hb).1
  rw [← polyStep_two_apply]
  have bnd : ∀ F : (ι → ℝ) → ℝ, DerivCap F b r K →
      |iteratedFDeriv ℝ 2 F b ![u, v]| ≤ K * ‖u‖ * ‖v‖ := by
    intro F hF
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hF b hb).2 2 (by simp))
      (norm_nonneg _)) (norm_nonneg _)
  refine polyStep_norm_cplx _ ?_ ?_
  · rw [← polyStep_iter_re hφ 2 (by norm_num)]
    exact bnd _ hre
  · rw [← polyStep_iter_im hφ 2 (by norm_num)]
    exact bnd _ him

private theorem polyStep_taylor_cplx {φ : (ι → ℝ) → ℂ} {b : ι → ℝ} {r K : ℝ}
    (hre : DerivCap (fun z => (φ z).re) b r K) (him : DerivCap (fun z => (φ z).im) b r K)
    {u : ι → ℝ} (hu : ‖u‖ ≤ r) :
    ‖φ (b + u) - φ b - fderiv ℝ φ b u - (1 / 2 : ℂ) * fderiv ℝ (fderiv ℝ φ) b u u‖ ≤
      2 * (K * ‖u‖ ^ 3 / 6) := by
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self ((norm_nonneg u).trans hu)
  have hφ := polyStep_cd_cplx (hre b hb).1 (him b hb).1
  have hd : DifferentiableAt ℝ φ b := hφ.differentiableAt (by norm_num)
  have h1re : fderiv ℝ (fun z => (φ z).re) b u = (fderiv ℝ φ b u).re := by
    have := polyStep_iter_re hφ 1 (by norm_num) (fun _ => u)
    simpa [iteratedFDeriv_one_apply] using this
  have h1im : fderiv ℝ (fun z => (φ z).im) b u = (fderiv ℝ φ b u).im := by
    have := polyStep_iter_im hφ 1 (by norm_num) (fun _ => u)
    simpa [iteratedFDeriv_one_apply] using this
  have h2re := polyStep_iter_re hφ 2 (by norm_num) ![u, u]
  have h2im := polyStep_iter_im hφ 2 (by norm_num) ![u, u]
  rw [polyStep_two_apply] at h2re h2im
  refine polyStep_norm_cplx _ ?_ ?_
  · have := polyStep_taylor_real hre hu
    rw [h1re, h2re] at this
    simpa using this
  · have := polyStep_taylor_real him hu
    rw [h1im, h2im] at this
    simpa using this

end Taylor

section Gauss

private theorem polyStep_pdf (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

private theorem polyStep_gauss_Ioi (h : ℝ → ℝ) (a : ℝ) :
    ∫ t, (Set.Ioi a).indicator h t ∂gaussianReal 0 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi a, h t * Real.exp (-t ^ 2 / 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun t => gaussianPDFReal 0 1 t • (Set.Ioi a).indicator h t) =
      (Set.Ioi a).indicator
        (fun t => (Real.sqrt (2 * Real.pi))⁻¹ * (h t * Real.exp (-t ^ 2 / 2))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi a
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, polyStep_pdf]
      ring
    · simp [Set.indicator_of_notMem ht]
  rw [e, integral_indicator measurableSet_Ioi, integral_const_mul]

private theorem polyStep_gauss_neg (f : ℝ → ℝ) :
    ∫ t, f (-t) ∂gaussianReal 0 1 = ∫ t, f t ∂gaussianReal 0 1 := by
  have hneg : (gaussianReal 0 1).map (fun t => -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  conv_rhs => rw [← hneg]
  exact (integral_map_equiv (MeasurableEquiv.neg ℝ) f).symm

private theorem polyStep_gauss_integrable_neg {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun t => f (-t)) (gaussianReal 0 1) := by
  have hneg : (gaussianReal 0 1).map (fun t => -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  rw [← hneg] at hf
  exact hf.comp_measurable measurable_neg

private theorem polyStep_pow_exp_tendsto (n : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ n * Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr fun x => by
        simp only [Function.comp_apply, id]
        ring_nf
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num)
    (n : ℝ)).trans_tendsto hexp
  refine h.congr fun t => ?_
  simp only [Real.rpow_natCast]
  congr 2
  ring

private theorem polyStep_Ioi_deriv {G f : ℝ → ℝ} (a : ℝ)
    (hG : ∀ t, HasDerivAt G (f t * Real.exp (-t ^ 2 / 2)) t)
    (hf : ∀ t ∈ Set.Ioi a, 0 ≤ f t) (hlim : Filter.Tendsto G Filter.atTop (nhds 0)) :
    IntegrableOn (fun t => f t * Real.exp (-t ^ 2 / 2)) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, f t * Real.exp (-t ^ 2 / 2) = -G a := by
  have hc : ContinuousWithinAt G (Set.Ici a) a := (hG a).continuousAt.continuousWithinAt
  have hpos : ∀ t ∈ Set.Ioi a, 0 ≤ f t * Real.exp (-t ^ 2 / 2) :=
    fun t ht => mul_nonneg (hf t ht) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc (fun t _ => hG t) hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc (fun t _ => hG t) hpos hlim]
  ring

private theorem polyStep_hasDerivAt_exp (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
  have h : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t :=
    (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
  exact h.exp.congr_deriv (by ring)

private theorem polyStep_inv_sqrt_two_pi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

private theorem polyStep_gauss_even (h : ℝ → ℝ) (a : ℝ)
    (hint : Integrable ((Set.Ioi a).indicator h) (gaussianReal 0 1)) :
    Integrable (fun t => (Set.Ioi a).indicator h t + (Set.Ioi a).indicator h (-t))
        (gaussianReal 0 1) ∧
      ∫ t, ((Set.Ioi a).indicator h t + (Set.Ioi a).indicator h (-t)) ∂gaussianReal 0 1 =
        2 * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi a, h t * Real.exp (-t ^ 2 / 2)) := by
  have hint' := polyStep_gauss_integrable_neg hint
  refine ⟨hint.add hint', ?_⟩
  rw [integral_add hint hint', polyStep_gauss_neg ((Set.Ioi a).indicator h), polyStep_gauss_Ioi]
  ring

private theorem polyStep_tail_eq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    taylor_tail x t =
      (Set.Ioi x).indicator (fun t => t ^ 2) t + (Set.Ioi x).indicator (fun t => t ^ 2) (-t) := by
  simp only [taylor_tail, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi, lt_abs]
  by_cases h1 : x < t
  · have h2 : ¬ x < -t := by linarith
    simp [h1, h2]
  · by_cases h2 : x < -t
    · simp [h1, h2]
    · simp [h1, h2]

private theorem polyStep_tail_le {x : ℝ} (hx : 1 ≤ x) :
    Integrable (taylor_tail x) (gaussianReal 0 1) ∧
      ∫ t, taylor_tail x t ∂gaussianReal 0 1 ≤ (x + 1) * Real.exp (-x ^ 2 / 2) := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    simpa using h
  obtain ⟨hi, he⟩ := polyStep_gauss_even (fun t => t ^ 2) x (hsq.indicator measurableSet_Ioi)
  have heq : taylor_tail x = fun t =>
      (Set.Ioi x).indicator (fun t => t ^ 2) t + (Set.Ioi x).indicator (fun t => t ^ 2) (-t) :=
    funext (polyStep_tail_eq (by linarith))
  rw [heq]
  refine ⟨hi, ?_⟩
  rw [he]
  have hG : ∀ t, HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t ^ 2 / 2))
      ((t ^ 2 + t - 1) * Real.exp (-t ^ 2 / 2)) t := fun t =>
    (((hasDerivAt_id' t).add_const 1).neg.mul (polyStep_hasDerivAt_exp t)).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hlim : Filter.Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t ^ 2 / 2)) Filter.atTop
      (nhds 0) := by
    have h := ((polyStep_pow_exp_tendsto 1).add (polyStep_pow_exp_tendsto 0)).neg
    simp only [add_zero, neg_zero] at h
    refine h.congr fun t => ?_
    ring
  obtain ⟨hint, hval⟩ := polyStep_Ioi_deriv x hG (fun t ht => by
    have : x < t := ht
    nlinarith) hlim
  have hint2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2)) (Set.Ioi x) := by
    refine hint.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have : x < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hle : ∫ t in Set.Ioi x, t ^ 2 * Real.exp (-t ^ 2 / 2) ≤
      (x + 1) * Real.exp (-x ^ 2 / 2) := by
    refine (setIntegral_mono_on hint2 hint measurableSet_Ioi fun t ht => ?_).trans (by
      rw [hval]; ring_nf; rfl)
    have : x < t := ht
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have h0 : 0 ≤ ∫ t in Set.Ioi x, t ^ 2 * Real.exp (-t ^ 2 / 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have hc := polyStep_inv_sqrt_two_pi
  have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hpos : 0 ≤ (x + 1) * Real.exp (-x ^ 2 / 2) := by
    have := Real.exp_pos (-x ^ 2 / 2)
    nlinarith
  nlinarith [mul_le_mul hc hle h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]

variable {ι : Type*} [Fintype ι]

private theorem polyStep_isProb : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

private theorem polyStep_coord {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) (z : ι) :
    Integrable (fun w : ι → ℝ => h (w z)) (stdGauss ι) ∧
      ∫ w, h (w z) ∂stdGauss ι = ∫ t, h t ∂gaussianReal 0 1 := by
  have hm : MeasurePreserving (fun w : ι → ℝ => w z) (stdGauss ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) z
  refine ⟨(hm.integrable_comp hh.aestronglyMeasurable).2 hh, ?_⟩
  have h1 := integral_map (μ := stdGauss ι) hm.measurable.aemeasurable
    (hm.map_eq ▸ hh.aestronglyMeasurable)
  rw [hm.map_eq] at h1
  exact h1.symm

private theorem polyStep_sq_coord (z : ι) :
    Integrable (fun w : ι → ℝ => w z ^ 2) (stdGauss ι) ∧ ∫ w, w z ^ 2 ∂stdGauss ι = 1 := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    simpa using h
  obtain ⟨h1, h2⟩ := polyStep_coord hsq z
  refine ⟨h1, ?_⟩
  rw [h2]
  have hv := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
    integral_id_gaussianReal
  rw [variance_id_gaussianReal] at hv
  simpa using hv.symm

private theorem polyStep_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

open scoped Classical in
private theorem polyStep_boxInd_mem (x : ℝ) (w : ι → ℝ) :
    boxInd x w = if w ∈ gaussFreezeSet x then 1 else 0 := by
  by_cases h : ∀ y, |w y| ≤ x
  · have h' : w ∈ gaussFreezeSet x := h
    simp [boxInd, h, h']
  · have h' : w ∉ gaussFreezeSet x := h
    simp [boxInd, h, h']

private theorem polyStep_neg_mp : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι)
    (stdGauss ι) := by
  have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi _ _ fun _ => h1

private theorem polyStep_integral_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) → E) : ∫ w, f (-w) ∂stdGauss ι = ∫ w, f w ∂stdGauss ι :=
  polyStep_neg_mp.integral_comp (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding f

private theorem polyStep_integral_flip [DecidableEq ι] (y : ι) (f : (ι → ℝ) → ℝ) :
    ∫ w, f (fun z => if z = y then -w z else w z) ∂stdGauss ι = ∫ w, f w ∂stdGauss ι := by
  set e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight
    (fun z => if z = y then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) with he
  have he' : ∀ w, e w = fun z => if z = y then -w z else w z := by
    intro w
    funext z
    by_cases hz : z = y <;> simp [he, hz, MeasurableEquiv.piCongrRight]
  have hmp : MeasurePreserving e (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    have h2 := measurePreserving_pi (fun _ : ι => gaussianReal 0 1)
      (fun _ : ι => gaussianReal 0 1) (f := fun z t => if z = y then -t else t) fun z => by
        by_cases hz : z = y
        · simp only [hz, ↓reduceIte]
          exact h1
        · simp only [hz, ↓reduceIte]
          exact MeasurePreserving.id _
    have e2 : (⇑e) = fun w z => if z = y then -w z else w z := funext he'
    rw [e2]
    exact h2
  have := hmp.integral_comp e.measurableEmbedding f
  simpa [he'] using this

private theorem polyStep_mom_int (x : ℝ) (y y' : ι) :
    Integrable (fun w : ι → ℝ => boxInd x w * (w y * w y')) (stdGauss ι) := by
  have := polyStep_isProb (ι := ι)
  refine Integrable.of_bound (C := max x 0 * max x 0) ?_ ?_
  · exact ((polyStep_boxInd_meas x).mul ((measurable_pi_apply y).mul
      (measurable_pi_apply y'))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, polyStep_boxInd_mem]
    split_ifs with hw
    · rw [one_mul, abs_mul]
      exact mul_le_mul ((hw y).trans (le_max_left _ _)) ((hw y').trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · simp only [zero_mul, abs_zero]
      positivity

private theorem polyStep_mom_off (x : ℝ) {y y' : ι} (h : y ≠ y') :
    ∫ w, boxInd x w * (w y * w y') ∂stdGauss ι = 0 := by
  classical
  have hf := polyStep_integral_flip y (fun w : ι → ℝ => boxInd x w * (w y * w y'))
  have hb : ∀ w : ι → ℝ, boxInd x (fun z => if z = y then -w z else w z) = boxInd x w := by
    intro w
    simp only [boxInd]
    congr 1
    apply propext
    refine forall_congr' fun z => ?_
    by_cases hz : z = y <;> simp [hz, abs_neg]
  simp only [hb, ↓reduceIte, Ne.symm h, neg_mul, mul_neg, integral_neg] at hf
  linarith

private theorem polyStep_tail_pt (x : ℝ) (w : ι → ℝ) (y : ι) :
    (1 - boxInd x w) * w y ^ 2 ≤ taylor_tail x (w y) + ∑ z, taylor_tail x (w z) := by
  have hnn : ∀ t, 0 ≤ taylor_tail x t := fun t =>
    Set.indicator_nonneg (fun t _ => sq_nonneg t) _
  have htail : ∀ t, x < |t| → taylor_tail x t = t ^ 2 := fun t ht => by
    simp [taylor_tail, Set.indicator_of_mem (show t ∈ {t : ℝ | x < |t|} from ht)]
  rw [polyStep_boxInd_mem]
  split_ifs with hw
  · simp only [sub_self, zero_mul]
    exact add_nonneg (hnn _) (Finset.sum_nonneg fun z _ => hnn _)
  · simp only [gaussFreezeSet, Set.mem_ofPred_eq, not_forall, not_le] at hw
    obtain ⟨z, hz⟩ := hw
    rw [sub_zero, one_mul]
    have hzle : taylor_tail x (w z) ≤ ∑ z, taylor_tail x (w z) :=
      Finset.single_le_sum (f := fun z => taylor_tail x (w z)) (fun z _ => hnn _)
        (Finset.mem_univ z)
    by_cases hy : x < |w y|
    · rw [htail _ hy]
      linarith [Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => hnn (w z)]
    · replace hy := not_lt.1 hy
      have h1 : w y ^ 2 ≤ w z ^ 2 := by
        rw [← sq_abs (w y), ← sq_abs (w z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy.trans hz.le) 2
      rw [htail _ hz] at hzle
      linarith [hnn (w y)]

/-- The truncated second moment `∫ 1_{box} w_y² dγ` lies in `[1 − 2·gaussTail, 1]`. -/
private theorem polyStep_mom_diag {x : ℝ} (hx : 1 ≤ x) (y : ι) :
    0 ≤ 1 - ∫ w, boxInd x w * (w y * w y) ∂stdGauss ι ∧
      1 - ∫ w, boxInd x w * (w y * w y) ∂stdGauss ι ≤ 2 * gaussTail (Fintype.card ι) x := by
  classical
  have := polyStep_isProb (ι := ι)
  obtain ⟨hsqi, hsq⟩ := polyStep_sq_coord (ι := ι) y
  obtain ⟨hti, htle⟩ := polyStep_tail_le hx
  have hmi := polyStep_mom_int (ι := ι) x y y
  have e : 1 - ∫ w, boxInd x w * (w y * w y) ∂stdGauss ι =
      ∫ w, (1 - boxInd x w) * w y ^ 2 ∂stdGauss ι := by
    calc 1 - ∫ w, boxInd x w * (w y * w y) ∂stdGauss ι
        = ∫ w, w y ^ 2 ∂stdGauss ι - ∫ w, boxInd x w * (w y * w y) ∂stdGauss ι := by rw [hsq]
      _ = ∫ w, (w y ^ 2 - boxInd x w * (w y * w y)) ∂stdGauss ι := (integral_sub hsqi hmi).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun w => by
          simp only
          ring)
  have hint : Integrable (fun w : ι → ℝ => (1 - boxInd x w) * w y ^ 2) (stdGauss ι) := by
    refine (hsqi.sub hmi).congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [e]
  have hnn : ∀ w : ι → ℝ, 0 ≤ (1 - boxInd x w) * w y ^ 2 := by
    intro w
    rw [polyStep_boxInd_mem]
    split_ifs <;> norm_num [sq_nonneg]
  refine ⟨integral_nonneg hnn, ?_⟩
  have hbig : Integrable (fun w : ι → ℝ => taylor_tail x (w y) + ∑ z, taylor_tail x (w z))
      (stdGauss ι) :=
    (polyStep_coord hti y).1.add (integrable_finsetSum _ fun z _ => (polyStep_coord hti z).1)
  have hκ : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y⟩
  calc ∫ w, (1 - boxInd x w) * w y ^ 2 ∂stdGauss ι
      ≤ ∫ w, (taylor_tail x (w y) + ∑ z, taylor_tail x (w z)) ∂stdGauss ι :=
        integral_mono hint hbig fun w => polyStep_tail_pt x w y
    _ = (1 + Fintype.card ι) * ∫ t, taylor_tail x t ∂gaussianReal 0 1 := by
        rw [integral_add (polyStep_coord hti y).1
          (integrable_finsetSum _ fun z _ => (polyStep_coord hti z).1),
          integral_finsetSum _ fun z _ => (polyStep_coord hti z).1]
        simp only [fun z => (polyStep_coord (ι := ι) hti z).2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ (1 + Fintype.card ι) * ((x + 1) * Real.exp (-x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left htle (by positivity)
    _ ≤ 2 * gaussTail (Fintype.card ι) x := by
        simp only [gaussTail]
        have hE := Real.exp_pos (-x ^ 2 / 2)
        have h1 : (1 + (Fintype.card ι : ℝ)) * (x + 1) ≤
            2 * ((Fintype.card ι : ℝ) * (x + 1 + Fintype.card ι)) := by nlinarith
        nlinarith

end Gauss

section PolyField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of second partial derivatives `∂_y∂_{y'}Φ(b)`. -/
def polyStep_hess (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (y y' : ι) : Matrix n n ℂ :=
  Matrix.of fun a c => fderiv ℝ (fderiv ℝ fun z => Φ z a c) b (Pi.single y 1) (Pi.single y' 1)

omit [Fintype ι] in
private theorem polyStep_single_smul (y : ι) (r : ℝ) :
    (Pi.single y r : ι → ℝ) = r • Pi.single y 1 := by
  ext z
  by_cases hz : z = y
  · subst hz; simp
  · simp [hz]

private theorem polyStep_clm_expand (ℓ : (ι → ℝ) →L[ℝ] ℂ) (u : ι → ℝ) :
    ℓ u = ∑ y, (u y : ℂ) * ℓ (Pi.single y 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [polyStep_single_smul, map_smul, Complex.real_smul]

private theorem polyStep_bilin_expand (D : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℂ) (u u' : ι → ℝ) :
    D u u' = ∑ y, ∑ y', ((u y * u' y' : ℝ) : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have h1 : ∀ e, D u e = ∑ y, (u y : ℂ) * D (Pi.single y 1) e := fun e => by
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [polyStep_single_smul, map_smul, _root_.smul_apply, Complex.real_smul]
  rw [polyStep_clm_expand (D u) u']
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
private theorem polyStep_lin_entry (Φ : (ι → ℝ) → Matrix n n ℂ) (b w : ι → ℝ) (v : ℝ)
    (a c : n) : (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) a c =
      fderiv ℝ (fun z => Φ z a c) b (Real.sqrt v • w) := by
  rw [polyStep_clm_expand (fderiv ℝ (fun z => Φ z a c) b)]
  simp [Matrix.sum_apply, matD1]

omit [Fintype n] [DecidableEq n] in
private theorem polyStep_quad_entry (Φ : (ι → ℝ) → Matrix n n ℂ) (b w : ι → ℝ) {v : ℝ}
    (hv : 0 ≤ v) (a c : n) :
    (∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y') a c =
      (1 / 2 : ℂ) * fderiv ℝ (fderiv ℝ fun z => Φ z a c) b (Real.sqrt v • w)
        (Real.sqrt v • w) := by
  rw [polyStep_bilin_expand (fderiv ℝ (fderiv ℝ fun z => Φ z a c) b)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, polyStep_hess, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum, Pi.smul_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  have e : v / 2 * (w y * w y') = 1 / 2 * (Real.sqrt v * w y * (Real.sqrt v * w y')) := by
    rw [show Real.sqrt v * w y * (Real.sqrt v * w y') = (Real.sqrt v * Real.sqrt v) *
      (w y * w y') by ring, Real.mul_self_sqrt hv]
    ring
  rw [e]
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
private theorem polyStep_matLap_eq (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) :
    matLap Φ b = ∑ y, polyStep_hess Φ b y y := by
  ext a c
  simp only [matLap, polyStep_hess, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [iteratedFDeriv_two_apply]

omit [DecidableEq ι] in
private theorem polyStep_step_norm {x v : ℝ} {w : ι → ℝ} (hw : w ∈ gaussFreezeSet x)
    (hx : 0 ≤ x) : ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

omit [Fintype ι] [DecidableEq ι] in
private theorem polyStep_box_compact (x : ℝ) : IsCompact (gaussFreezeSet (ι := ι) x) := by
  have hBpi : gaussFreezeSet (ι := ι) x = Set.univ.pi fun _ => Set.Icc (-x) x := by
    ext w
    simp only [gaussFreezeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  rw [hBpi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

omit [DecidableEq ι] in
private theorem polyStep_boxInd_neg (x : ℝ) (w : ι → ℝ) : boxInd x (-w) = boxInd x w := by
  simp [boxInd, abs_neg]

omit [DecidableEq ι] in
private theorem polyStep_boxInd_01 (x : ℝ) (w : ι → ℝ) : boxInd x w = 0 ∨ boxInd x w = 1 := by
  unfold boxInd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [DecidableEq ι] in
private theorem polyStep_next_int {Φ : (ι → ℝ) → Matrix n n ℂ} {b : ι → ℝ} {v x K : ℝ}
    (hx : 0 ≤ x)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K) (q : ℕ) (a c : n) :
    Integrable (fun w => (polyNext x b v Φ w ^ q) a c) (stdGauss ι) := by
  have := polyStep_isProb (ι := ι)
  set B := gaussFreezeSet (ι := ι) x with hB
  have hBc : IsCompact B := polyStep_box_compact x
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hΦ : ∀ z ∈ Metric.closedBall b (Real.sqrt v * x), ContinuousAt Φ z := fun z hz =>
    continuousAt_pi.2 fun a' => continuousAt_pi.2 fun c' =>
      (polyStep_cd_cplx ((hcap a' c').1 z hz).1 ((hcap a' c').2 z hz).1).continuousAt
  have hcont : ContinuousOn (fun w => Φ (b + Real.sqrt v • w)) B := fun w hw => by
    have hz : b + Real.sqrt v • w ∈ Metric.closedBall b (Real.sqrt v * x) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact polyStep_step_norm hw hx
    exact ((hΦ _ hz).comp (f := fun w : ι → ℝ => b + Real.sqrt v • w)
      (by fun_prop)).continuousWithinAt
  have hg : ContinuousOn (fun w => (Φ (b + Real.sqrt v • w) ^ q) a c) B :=
    (continuous_apply c).comp_continuousOn ((continuous_apply a).comp_continuousOn
      (hcont.pow q))
  have hgint : IntegrableOn (fun w => (Φ (b + Real.sqrt v • w) ^ q) a c) B (stdGauss ι) :=
    hg.integrableOn_compact hBc
  have e : (fun w => (polyNext x b v Φ w ^ q) a c) = fun w =>
      B.indicator (fun w => (Φ (b + Real.sqrt v • w) ^ q) a c) w +
        Bᶜ.indicator (fun _ => (Φ b ^ q) a c) w := by
    funext w
    by_cases hw : w ∈ B
    · have hw' : w ∉ Bᶜ := fun h => h hw
      simp [polyNext, hw, hw', ← hB]
    · have hw' : w ∈ Bᶜ := hw
      simp [polyNext, hw, hw', ← hB]
  rw [e]
  exact ((integrable_indicator_iff hBm).2 hgint).add
    ((integrable_indicator_iff hBm.compl).2 (integrable_const _).integrableOn)

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private theorem polyStep_S_entry (x : ℝ) (Cm : ι → ι → Matrix n n ℂ) (w : ι → ℝ) (a c : n) :
    (((boxInd x w : ℝ) : ℂ) • ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) • Cm y y') a c =
      ∑ y, ∑ y', ((boxInd x w * (w y * w y') : ℝ) : ℂ) * Cm y y' a c := by
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  push_cast
  ring

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private theorem polyStep_S_int (x : ℝ) (Cm : ι → ι → Matrix n n ℂ) (a c : n) :
    Integrable (fun w => (((boxInd x w : ℝ) : ℂ) •
      ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) • Cm y y') a c) (stdGauss ι) := by
  simp_rw [polyStep_S_entry]
  exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ =>
    (polyStep_mom_int x y y').ofReal.mul_const _

omit [Fintype n] [DecidableEq n] [DecidableEq ι] in
private theorem polyStep_S_mean (x : ℝ) (Cm : ι → ι → Matrix n n ℂ) :
    (Matrix.of fun a c => ∫ w, (((boxInd x w : ℝ) : ℂ) •
      ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) • Cm y y') a c ∂stdGauss ι) =
      ∑ y, ((∫ w, boxInd x w * (w y * w y) ∂stdGauss ι : ℝ) : ℂ) • Cm y y := by
  ext a c
  simp_rw [Matrix.of_apply, polyStep_S_entry]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ =>
    (polyStep_mom_int x y y').ofReal.mul_const _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun y' _ => (polyStep_mom_int x y y').ofReal.mul_const _]
  rw [Finset.sum_eq_single y]
  · rw [integral_mul_const, integral_complex_ofReal]
  · intro y' _ hy'
    rw [integral_mul_const, integral_complex_ofReal, polyStep_mom_off x (Ne.symm hy')]
    simp
  · simp

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private theorem polyStep_symm (f : (ι → ℝ) → Matrix n n ℂ)
    (hf : ∀ a c, Integrable (fun w => f w a c) (stdGauss ι)) :
    (Matrix.of fun a c => ∫ w, f w a c ∂stdGauss ι) =
      Matrix.of fun a c => ∫ w, ((1 / 2 : ℂ) • (f w + f (-w))) a c ∂stdGauss ι := by
  ext a c
  have hneg : Integrable (fun w => f (-w) a c) (stdGauss ι) :=
    (polyStep_neg_mp.integrable_comp (hf a c).aestronglyMeasurable).2 (hf a c)
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [integral_const_mul, integral_add (hf a c) hneg,
    polyStep_integral_neg (fun w => f w a c)]
  ring

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private theorem polyStep_symm_int (f : (ι → ℝ) → Matrix n n ℂ)
    (hf : ∀ a c, Integrable (fun w => f w a c) (stdGauss ι)) (a c : n) :
    Integrable (fun w => ((1 / 2 : ℂ) • (f w + f (-w))) a c) (stdGauss ι) := by
  have hneg : Integrable (fun w => f (-w) a c) (stdGauss ι) :=
    (polyStep_neg_mp.integrable_comp (hf a c).aestronglyMeasurable).2 (hf a c)
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact ((hf a c).add hneg).const_mul _

section FieldNorm
open scoped Matrix.Norms.L2Operator

private theorem polyStep_taylor_mat {Φ : (ι → ℝ) → Matrix n n ℂ} {b : ι → ℝ} {v x K : ℝ}
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K)
    {w : ι → ℝ} (hw : w ∈ gaussFreezeSet x) :
    ‖Φ (b + Real.sqrt v • w) - Φ b - (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) -
        ∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y'‖ ≤
      Fintype.card n * (K * (Real.sqrt v * x) ^ 3) := by
  have hu := polyStep_step_norm (v := v) hw hx
  refine polyStep_norm_le_entry _ (by positivity) fun a c => ?_
  simp only [Matrix.sub_apply]
  rw [polyStep_lin_entry, polyStep_quad_entry Φ b w hv]
  have h := polyStep_taylor_cplx (hcap a c).1 (hcap a c).2 hu
  refine h.trans ?_
  have h3 : ‖Real.sqrt v • w‖ ^ 3 ≤ (Real.sqrt v * x) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 3
  have h4 := mul_le_mul_of_nonneg_left h3 hK
  have h5 : 0 ≤ K * (Real.sqrt v * x) ^ 3 := by positivity
  linarith

private theorem polyStep_quad_le {Φ : (ι → ℝ) → Matrix n n ℂ} {b : ι → ℝ} {v x K : ℝ}
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K)
    {w : ι → ℝ} (hw : w ∈ gaussFreezeSet x) :
    ‖∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y'‖ ≤
      Fintype.card n * (K * (v * x ^ 2)) := by
  have hu := polyStep_step_norm (v := v) hw hx
  refine polyStep_norm_le_entry _ (by positivity) fun a c => ?_
  rw [polyStep_quad_entry Φ b w hv]
  have h := polyStep_hess_le (by positivity) (hcap a c).1 (hcap a c).2 (Real.sqrt v • w)
    (Real.sqrt v • w)
  rw [norm_mul]
  have h2 : ‖Real.sqrt v • w‖ * ‖Real.sqrt v • w‖ ≤ v * x ^ 2 := by
    have := mul_le_mul hu hu (norm_nonneg _) (by positivity)
    rwa [show Real.sqrt v * x * (Real.sqrt v * x) = (Real.sqrt v * Real.sqrt v) * x ^ 2 by ring,
      Real.mul_self_sqrt hv] at this
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h1]
  nlinarith [norm_nonneg (Real.sqrt v • w)]

private theorem polyStep_hessd_le {Φ : (ι → ℝ) → Matrix n n ℂ} {b : ι → ℝ} {r K : ℝ}
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b r K ∧
      DerivCap (fun z => (Φ z a c).im) b r K) (y : ι) :
    ‖polyStep_hess Φ b y y‖ ≤ Fintype.card n * (2 * K) := by
  refine polyStep_norm_le_entry _ (by positivity) fun a c => ?_
  have h := polyStep_hess_le hr (hcap a c).1 (hcap a c).2 (Pi.single y 1) (Pi.single y 1)
  have he : ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => by
      by_cases hz : z = y
      · subst hz; simp
      · simp [hz]
  simp only [polyStep_hess, Matrix.of_apply]
  refine h.trans ?_
  have : K * ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ * ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ K := by
    have := mul_le_mul he he (norm_nonneg _) zero_le_one
    nlinarith [norm_nonneg (Pi.single y (1 : ℝ) : ι → ℝ)]
  linarith

end FieldNorm

end PolyField

section PolyMain
open scoped Matrix.Norms.L2Operator

private theorem polyStep_w_sum1 {n : Type*} [Fintype n] [DecidableEq n] (Y X : Matrix n n ℂ)
    {κ : Type*} (s : Finset κ) (f : κ → Matrix n n ℂ) (Hs : List (Matrix n n ℂ)) (m : ℕ) :
    polyStep_word Y X m ((∑ i ∈ s, f i) :: Hs) = ∑ i ∈ s, polyStep_word Y X m (f i :: Hs) :=
  polyStep_word_sum Y X s f [] Hs m

private theorem polyStep_w_sum2 {n : Type*} [Fintype n] [DecidableEq n] (Y X A : Matrix n n ℂ)
    {κ : Type*} (s : Finset κ) (f : κ → Matrix n n ℂ) (Hs : List (Matrix n n ℂ)) (m : ℕ) :
    polyStep_word Y X m (A :: (∑ i ∈ s, f i) :: Hs) =
      ∑ i ∈ s, polyStep_word Y X m (A :: f i :: Hs) :=
  polyStep_word_sum Y X s f [A] Hs m

private theorem polyStep_mean_core {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*}
    [Fintype n] [DecidableEq n] (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (Y : Matrix n n ℂ)
    (gG : ι → ℝ) (q : ℕ) {R τ Λ K v x : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hx : 1 ≤ x)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K)
    (hY : ‖Y‖ ≤ R) (hT : ‖Φ b - Y‖ ≤ τ) (hG : ∀ y, ‖matD1 Φ b y‖ ^ 2 ≤ gG y ^ 2)
    (hL : ∀ w ∈ gaussFreezeSet x, ‖∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y‖ ≤ Λ)
    (hq : 2 * q * (Λ + (τ + (Fintype.card n * (K * (v * x ^ 2)) +
      Fintype.card n * (K * (Real.sqrt v * x) ^ 3)))) ≤ R) :
    ‖polyMean x b v Φ q - Y ^ q - powD1 Y (Φ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ b) q -
        ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ b y) (matD1 Φ b y) q‖ ≤
      (∑ y : ι, 2 * gaussTail (Fintype.card ι) x *
        (v / 2 * (q * R ^ (q - 1) * (Fintype.card n * (2 * K))) +
          v * ((q.choose 2 : ℝ) * R ^ (q - 2) * gG y ^ 2))) +
      (q * R ^ (q - 1) * (Fintype.card n * (K * (Real.sqrt v * x) ^ 3)) +
        q ^ 2 * R ^ (q - 2) * (2 * Λ * (Fintype.card n * (K * (Real.sqrt v * x) ^ 3)) +
          5 / 2 * (τ + (Fintype.card n * (K * (v * x ^ 2)) +
            Fintype.card n * (K * (Real.sqrt v * x) ^ 3))) ^ 2) +
        3 * q ^ 3 * R ^ (q - 3) * Λ ^ 2 * (τ + (Fintype.card n * (K * (v * x ^ 2)) +
            Fintype.card n * (K * (Real.sqrt v * x) ^ 3))) +
        2 * q ^ 4 * R ^ (q - 4) * (Λ + (τ + (Fintype.card n * (K * (v * x ^ 2)) +
            Fintype.card n * (K * (Real.sqrt v * x) ^ 3)))) ^ 4) := by
  have := polyStep_isProb (ι := ι)
  have hx0 : 0 ≤ x := by linarith
  set e3 : ℝ := Fintype.card n * (K * (Real.sqrt v * x) ^ 3) with he3
  set εT : ℝ := τ + (Fintype.card n * (K * (v * x ^ 2)) + e3) with hεT
  have he30 : 0 ≤ e3 := by positivity
  have hεT0 : 0 ≤ εT := by positivity
  obtain ⟨L, hLd⟩ : ∃ L : (ι → ℝ) → Matrix n n ℂ,
      ∀ w, L w = ∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : (ι → ℝ) → Matrix n n ℂ,
      ∀ w, Q w = ∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y' :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β : (ι → ℝ) → ℂ, ∀ w, β w = ((boxInd x w : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : (ι → ℝ) → Matrix n n ℂ, ∀ w, V w = β w • L w := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : (ι → ℝ) → Matrix n n ℂ, ∀ w, P w = (Φ b - Y) + β w • Q w :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E : (ι → ℝ) → Matrix n n ℂ,
      ∀ w, E w = polyNext x b v Φ w - Y - V w - P w := ⟨_, fun _ => rfl⟩
  obtain ⟨Cm, hCd⟩ : ∃ Cm : ι → ι → Matrix n n ℂ, ∀ y y', Cm y y' =
      ((v / 2 : ℝ) : ℂ) • polyStep_word Y Y q [polyStep_hess Φ b y y'] +
        ((v : ℝ) : ℂ) • polyStep_word Y Y q [matD1 Φ b y, matD1 Φ b y'] := ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : (ι → ℝ) → Matrix n n ℂ, ∀ w,
      S w = ((boxInd x w : ℝ) : ℂ) • ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) • Cm y y' :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨O, hOd⟩ : ∃ O : (ι → ℝ) → Matrix n n ℂ, ∀ w, O w = polyStep_word Y Y q [V w] +
      polyStep_word Y Y q [V w, P w] + polyStep_word Y Y q [P w, V w] +
        polyStep_word Y Y q [V w, V w, V w] := ⟨_, fun _ => rfl⟩
  set K0 := Y ^ q + polyStep_word Y Y q [Φ b - Y] with hK0
  obtain ⟨Rm, hRd⟩ : ∃ Rm : (ι → ℝ) → Matrix n n ℂ,
      ∀ w, Rm w = polyNext x b v Φ w ^ q - K0 - S w := ⟨_, fun _ => rfl⟩
  -- the box and the frozen step
  have hin : ∀ w, w ∈ gaussFreezeSet x → β w = 1 ∧ polyNext x b v Φ w =
      Φ (b + Real.sqrt v • w) := fun w hw => by
    refine ⟨?_, by simp [polyNext, hw]⟩
    rw [hβd, polyStep_boxInd_mem]
    simp [hw]
  have hout : ∀ w, w ∉ gaussFreezeSet x → β w = 0 ∧ polyNext x b v Φ w = Φ b :=
    fun w hw => by
      refine ⟨?_, by simp [polyNext, hw]⟩
      rw [hβd, polyStep_boxInd_mem]
      simp [hw]
  have hβneg : ∀ w, β (-w) = β w := fun w => by rw [hβd, hβd, polyStep_boxInd_neg]
  -- pointwise sizes
  have pV : ∀ w, ‖V w‖ ≤ Λ := fun w => by
    by_cases hw : w ∈ gaussFreezeSet x
    · rw [hVd, (hin w hw).1, one_smul, hLd]
      exact hL w hw
    · rw [hVd, (hout w hw).1, zero_smul, norm_zero]
      exact hΛ
  have pE : ∀ w, ‖E w‖ ≤ e3 ∧ ‖P w + E w‖ ≤ εT := fun w => by
    by_cases hw : w ∈ gaussFreezeSet x
    · obtain ⟨h1, h2⟩ := hin w hw
      have hE : E w = Φ (b + Real.sqrt v • w) - Φ b -
          (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) -
          ∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y' := by
        rw [hEd, hVd, hPd, h1, h2, one_smul, one_smul, hLd, hQd]
        abel
      have hEn : ‖E w‖ ≤ e3 := hE ▸ polyStep_taylor_mat hv hx0 hK hcap hw
      refine ⟨hEn, ?_⟩
      rw [hPd, h1, one_smul, hQd]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) hEn).trans ?_
      have hQn := polyStep_quad_le hv hx0 hK hcap hw
      rw [hεT]
      linarith
    · obtain ⟨h1, h2⟩ := hout w hw
      have hE : E w = 0 := by
        rw [hEd, hVd, hPd, h1, h2, zero_smul, zero_smul]
        abel
      refine ⟨by rw [hE, norm_zero]; exact he30, ?_⟩
      rw [hE, add_zero, hPd, h1, zero_smul, add_zero, hεT]
      have : 0 ≤ (Fintype.card n : ℝ) * (K * (v * x ^ 2)) := by positivity
      linarith
  -- the second-order part in closed form
  have pS : ∀ w, K0 + S w = Y ^ q + polyStep_word Y Y q [P w] + polyStep_word Y Y q [V w, V w] := by
    intro w
    have hs2 : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = ((v : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv]
    have hQw : polyStep_word Y Y q [Q w] = ∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) •
        polyStep_word Y Y q [polyStep_hess Φ b y y'] := by
      rw [hQd]
      simp only [polyStep_w_sum1, polyStep_w_smul1]
    have hLL : polyStep_word Y Y q [L w, L w] = ∑ y, ∑ y', ((v * (w y * w y') : ℝ) : ℂ) •
        polyStep_word Y Y q [matD1 Φ b y, matD1 Φ b y'] := by
      rw [hLd, polyStep_w_sum1]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [polyStep_w_smul1, polyStep_w_sum2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [polyStep_w_smul2, smul_smul]
      congr 1
      push_cast
      linear_combination (↑(w y) * ↑(w y') : ℂ) * hs2
    have hSw : S w = ((boxInd x w : ℝ) : ℂ) • (polyStep_word Y Y q [Q w] +
        polyStep_word Y Y q [L w, L w]) := by
      rw [hSd, hQw, hLL, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [hCd, smul_add, smul_smul, smul_smul]
      congr 2 <;> push_cast <;> ring
    rcases polyStep_boxInd_01 x w with h0 | h1
    · have hb0 : β w = 0 := by rw [hβd, h0]; simp
      rw [hSw, h0, hPd, hVd, hb0]
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      have : polyStep_word Y Y q [(0 : Matrix n n ℂ), 0] = 0 := by
        have := polyStep_w_smul1 Y Y (0 : Matrix n n ℂ) 0 [0] q
        simpa using this
      rw [this, add_zero]
    · have hb1 : β w = 1 := by rw [hβd, h1]; simp
      rw [hSw, h1, hPd, hVd, hb1]
      simp only [Complex.ofReal_one, one_smul]
      rw [polyStep_w_add1, hK0]
      abel
  -- oddness of the remaining terms
  have pO : ∀ w, O (-w) = -O w := by
    intro w
    have hVn : V (-w) = -V w := by
      rw [hVd, hVd, hβneg, hLd, hLd, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    have hPn : P (-w) = P w := by
      rw [hPd, hPd, hβneg, hQd, hQd]
      congr 2
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      simp
    have n1 : ∀ A : Matrix n n ℂ, polyStep_word Y Y q [-A] = -polyStep_word Y Y q [A] := fun A =>
      polyStep_word_neg Y Y A [] [] q
    have n2 : ∀ A B : Matrix n n ℂ, polyStep_word Y Y q [-A, B] = -polyStep_word Y Y q [A, B] :=
      fun A B => polyStep_word_neg Y Y A [] [B] q
    have n3 : ∀ A B : Matrix n n ℂ, polyStep_word Y Y q [B, -A] = -polyStep_word Y Y q [B, A] :=
      fun A B => polyStep_word_neg Y Y A [B] [] q
    have n4 : polyStep_word Y Y q [-V w, -V w, -V w] = -polyStep_word Y Y q [V w, V w, V w] := by
      have e0 := polyStep_word_neg Y Y (V w) [] [-V w, -V w] q
      have e1 := polyStep_word_neg Y Y (V w) [V w] [-V w] q
      have e2 := polyStep_word_neg Y Y (V w) [V w, V w] [] q
      simp only [List.nil_append, List.cons_append] at e0 e1 e2
      rw [e0, e1, e2, neg_neg]
    rw [hOd, hOd, hVn, hPn, n1, n2, n3, n4]
    abel
  -- the pointwise remainder
  have pR : ∀ w, ‖Rm w - O w‖ ≤ q * R ^ (q - 1) * e3 +
      q ^ 2 * R ^ (q - 2) * (2 * Λ * e3 + 5 / 2 * εT ^ 2) +
      3 * q ^ 3 * R ^ (q - 3) * Λ ^ 2 * εT + 2 * q ^ 4 * R ^ (q - 4) * (Λ + εT) ^ 4 := by
    intro w
    have hX : polyNext x b v Φ w = Y + (V w + (P w + E w)) := by rw [hEd]; abel
    have h := polyStep_alg_mean Y (polyNext x b v Φ w) (V w) (P w) (E w) q hR hΛ hεT0 hX hY
      (pV w) (pE w).2 (pE w).1 (by rw [hεT]; linarith)
    have e : Rm w - O w = polyNext x b v Φ w ^ q - (Y ^ q + polyStep_word Y Y q [P w] +
        polyStep_word Y Y q [V w, V w]) -
          (polyStep_word Y Y q [V w] + polyStep_word Y Y q [V w, P w] +
          polyStep_word Y Y q [P w, V w] + polyStep_word Y Y q [V w, V w, V w]) := by
      rw [hRd, hOd, ← pS w]
      abel
    rw [e]
    exact h
  -- integrability
  have iX := polyStep_next_int (ι := ι) hx0 hcap q
  have iS : ∀ a c, Integrable (fun w => S w a c) (stdGauss ι) := fun a c => by
    simp_rw [hSd]
    exact polyStep_S_int x Cm a c
  have iR : ∀ a c, Integrable (fun w => Rm w a c) (stdGauss ι) := fun a c => by
    simp_rw [hRd, Matrix.sub_apply]
    exact ((iX a c).sub (integrable_const _)).sub (iS a c)
  -- the mean
  have hmean : polyMean x b v Φ q = K0 +
      (∑ y, ((∫ w, boxInd x w * (w y * w y) ∂stdGauss ι : ℝ) : ℂ) • Cm y y) +
      Matrix.of fun a c => ∫ w, Rm w a c ∂stdGauss ι := by
    rw [← polyStep_S_mean x Cm]
    ext a c
    simp only [polyMean, Matrix.of_apply, Matrix.add_apply]
    have e : (fun w => (polyNext x b v Φ w ^ q) a c) =
        fun w => K0 a c + ((((boxInd x w : ℝ) : ℂ) •
          ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) • Cm y y') a c + Rm w a c) := by
      funext w
      rw [hRd, ← hSd]
      simp only [Matrix.sub_apply]
      ring
    have i1 : Integrable (fun w => (((boxInd x w : ℝ) : ℂ) •
        ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) • Cm y y') a c + Rm w a c) (stdGauss ι) :=
      (polyStep_S_int x Cm a c).add (iR a c)
    rw [e, integral_add (integrable_const _) i1,
      integral_add (polyStep_S_int x Cm a c) (iR a c), integral_const]
    simp [add_assoc]
  have hRint : ‖(Matrix.of fun a c => ∫ w, Rm w a c ∂stdGauss ι : Matrix n n ℂ)‖ ≤
      q * R ^ (q - 1) * e3 + q ^ 2 * R ^ (q - 2) * (2 * Λ * e3 + 5 / 2 * εT ^ 2) +
      3 * q ^ 3 * R ^ (q - 3) * Λ ^ 2 * εT + 2 * q ^ 4 * R ^ (q - 4) * (Λ + εT) ^ 4 := by
    rw [polyStep_symm Rm iR]
    refine polyStep_norm_mint _ (polyStep_symm_int Rm iR) fun w => ?_
    have e : (1 / 2 : ℂ) • (Rm w + Rm (-w)) =
        (1 / 2 : ℂ) • ((Rm w - O w) + (Rm (-w) - O (-w))) := by
      rw [pO w]
      abel_nf
    rw [e]
    refine (norm_smul_le _ _).trans ?_
    have h1 := pR w
    have h2 := pR (-w)
    have h3 := norm_add_le (Rm w - O w) (Rm (-w) - O (-w))
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h4]
    linarith
  -- the main terms
  have hmain : powD1 Y (Φ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ b) q +
      ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ b y) (matD1 Φ b y) q =
      polyStep_word Y Y q [Φ b - Y] + ∑ y, Cm y y := by
    rw [polyStep_powD1_eq, polyStep_w_add1, polyStep_w_smul1, polyStep_matLap_eq,
      polyStep_w_sum1, add_assoc, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hCd, polyStep_powD2_eq, ← two_smul ℂ, smul_smul]
    congr 2
    push_cast
    ring
  have hexpr : polyMean x b v Φ q - Y ^ q -
      powD1 Y (Φ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ b) q -
      ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ b y) (matD1 Φ b y) q =
      (∑ y, (((∫ w, boxInd x w * (w y * w y) ∂stdGauss ι : ℝ) : ℂ) - 1) • Cm y y) +
        Matrix.of fun a c => ∫ w, Rm w a c ∂stdGauss ι := by
    rw [sub_sub, hmain, hmean, hK0]
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    abel
  rw [hexpr]
  refine (norm_add_le _ _).trans (add_le_add ?_ hRint)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  obtain ⟨hm0, hm1⟩ := polyStep_mom_diag (ι := ι) hx y
  refine (norm_smul_le _ _).trans ?_
  have hc : ‖(((∫ w, boxInd x w * (w y * w y) ∂stdGauss ι : ℝ) : ℂ) - 1)‖ ≤
      2 * gaussTail (Fintype.card ι) x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg hm0]
    exact hm1
  have hCn : ‖Cm y y‖ ≤ v / 2 * (q * R ^ (q - 1) * (Fintype.card n * (2 * K))) +
      v * ((q.choose 2 : ℝ) * R ^ (q - 2) * gG y ^ 2) := by
    rw [hCd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := polyStep_wnorm Y hR.le hY [polyStep_hess Φ b y y] q
      simp only [List.length_cons, List.length_nil, zero_add, Nat.choose_one_right,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (polyStep_hessd_le (by positivity) hK hcap y) (by positivity))
    · refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
      refine mul_le_mul_of_nonneg_left ?_ hv
      have h := polyStep_wnorm Y hR.le hY [matD1 Φ b y, matD1 Φ b y] q
      simp only [List.length_cons, List.length_nil, zero_add, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← sq]
      exact hG y
  have hCn0 : 0 ≤ ‖Cm y y‖ := norm_nonneg _
  have hθ : 0 ≤ 2 * gaussTail (Fintype.card ι) x := le_trans (norm_nonneg _) hc
  exact mul_le_mul hc hCn hCn0 hθ

end PolyMain

section PolyWrap
open scoped Matrix.Norms.L2Operator

private theorem polyStep_point_core {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*}
    [Fintype n] [DecidableEq n] (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (Y : Matrix n n ℂ)
    (q : ℕ) {R τ Λ K v x : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hv : 0 ≤ v) (hx : 1 ≤ x)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K)
    (hY : ‖Y‖ ≤ R) (hT : ‖Φ b - Y‖ ≤ τ)
    (hL : ∀ w ∈ gaussFreezeSet x, ‖∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y‖ ≤ Λ)
    (hq : 2 * q * (Λ + (τ + (Fintype.card n * (K * (v * x ^ 2)) +
      Fintype.card n * (K * (Real.sqrt v * x) ^ 3)))) ≤ R) (w : ι → ℝ) :
    ‖polyNext x b v Φ w ^ q - Y ^ q - ((boxInd x w : ℝ) : ℂ) •
        powD1 Y (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) q‖ ≤
      q * R ^ (q - 1) * (τ + (Fintype.card n * (K * (v * x ^ 2)) +
        Fintype.card n * (K * (Real.sqrt v * x) ^ 3))) +
      q ^ 2 * R ^ (q - 2) * (Λ + (τ + (Fintype.card n * (K * (v * x ^ 2)) +
        Fintype.card n * (K * (Real.sqrt v * x) ^ 3)))) ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  set εT : ℝ := τ + (Fintype.card n * (K * (v * x ^ 2)) +
    Fintype.card n * (K * (Real.sqrt v * x) ^ 3)) with hεT
  set L := ∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y with hLd
  set V := ((boxInd x w : ℝ) : ℂ) • L with hVd
  have hW : ((boxInd x w : ℝ) : ℂ) • powD1 Y L q = polyStep_word Y Y q [V] := by
    rw [polyStep_powD1_eq, hVd, polyStep_w_smul1]
  rw [hW]
  have hX : polyNext x b v Φ w = Y + (V + (polyNext x b v Φ w - Y - V)) := by abel
  refine polyStep_alg_point Y _ V _ q hR hΛ (by positivity) hX hY ?_ ?_ (by linarith)
  · by_cases hw : w ∈ gaussFreezeSet x
    · have : boxInd x w = 1 := by rw [polyStep_boxInd_mem]; simp [hw]
      rw [hVd, this, Complex.ofReal_one, one_smul]
      exact hL w hw
    · have : boxInd x w = 0 := by rw [polyStep_boxInd_mem]; simp [hw]
      rw [hVd, this, Complex.ofReal_zero, zero_smul, norm_zero]
      exact hΛ
  · by_cases hw : w ∈ gaussFreezeSet x
    · have h1 : boxInd x w = 1 := by rw [polyStep_boxInd_mem]; simp [hw]
      have h2 : polyNext x b v Φ w = Φ (b + Real.sqrt v • w) := by simp [polyNext, hw]
      have e : polyNext x b v Φ w - Y - V = (Φ b - Y) +
          ((∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y') +
          (Φ (b + Real.sqrt v • w) - Φ b - (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) -
            ∑ y, ∑ y', ((v / 2 * (w y * w y') : ℝ) : ℂ) • polyStep_hess Φ b y y')) := by
        rw [h2, hVd, h1, Complex.ofReal_one, one_smul, hLd]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add hT ((norm_add_le _ _).trans (add_le_add
        (polyStep_quad_le hv hx0 hK hcap hw) (polyStep_taylor_mat hv hx0 hK hcap hw)))).trans ?_
      rw [hεT]
    · have h1 : boxInd x w = 0 := by rw [polyStep_boxInd_mem]; simp [hw]
      have h2 : polyNext x b v Φ w = Φ b := by simp [polyNext, hw]
      rw [h2, hVd, h1, Complex.ofReal_zero, zero_smul, sub_zero, hεT]
      have : 0 ≤ (Fintype.card n : ℝ) * (K * (v * x ^ 2)) +
          Fintype.card n * (K * (Real.sqrt v * x) ^ 3) := by positivity
      linarith

private theorem polyStep_opLe_norm {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    {t : ℝ} (h : MatOpLe M t) (ht : 0 ≤ t) : ‖M‖ ≤ t := by
  rw [polyStep_matOpLe_iff, abs_of_nonneg ht] at h
  exact h

private theorem polyStep_norm_opLe {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    {t : ℝ} (h : ‖M‖ ≤ t) : MatOpLe M t :=
  (polyStep_matOpLe_iff M t).2 (h.trans (le_abs_self t))

private theorem polyStep_point_wrap {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*}
    [Fintype n] [DecidableEq n] (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (Y : Matrix n n ℂ)
    (q : ℕ) {R τ Λ K v x : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hv : 0 ≤ v) (hx : 1 ≤ x)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K)
    (hY : MatOpLe Y R) (hT : MatOpLe (Φ b - Y) τ)
    (hL : ∀ w ∈ gaussFreezeSet x,
      MatOpLe (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) Λ)
    (hq : 2 * q * (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R)
    (w : ι → ℝ) :
    MatOpLe (polyNext x b v Φ w ^ q - Y ^ q - ((boxInd x w : ℝ) : ℂ) •
        powD1 Y (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) q)
      (1 * (q * R ^ (q - 1) * (τ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
        q ^ 2 * R ^ (q - 2) *
          (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2)) := by
  refine polyStep_norm_opLe ?_
  have h := polyStep_point_core Φ b Y q hR hτ hΛ hK hv hx hcap
    (polyStep_opLe_norm hY hR.le) (polyStep_opLe_norm hT hτ)
    (fun w hw => polyStep_opLe_norm (hL w hw) hΛ) (by linarith) w
  refine h.trans (le_of_eq ?_)
  ring

private theorem polyStep_mean_arith2 (q : ℕ) (κ d : ℕ) {R τ Λ K v x θ : ℝ} (hR : 0 < R)
    (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hv : 0 ≤ v) (hx : 0 ≤ x) (hθ : 0 ≤ θ) (s : ℝ)
    (hs : 0 ≤ s)
    (sg : ℝ) (hsg : 0 ≤ sg) :
    (κ * (2 * θ * (v / 2 * (q * R ^ (q - 1) * (d * (2 * K))))) +
        2 * θ * v * (q.choose 2 : ℝ) * R ^ (q - 2) * sg) +
      (q * R ^ (q - 1) * (d * (K * (s * x) ^ 3)) +
        q ^ 2 * R ^ (q - 2) * (2 * Λ * (d * (K * (s * x) ^ 3)) +
          5 / 2 * (τ + (d * (K * (v * x ^ 2)) + d * (K * (s * x) ^ 3))) ^ 2) +
        3 * q ^ 3 * R ^ (q - 3) * Λ ^ 2 * (τ + (d * (K * (v * x ^ 2)) + d * (K * (s * x) ^ 3))) +
        2 * q ^ 4 * R ^ (q - 4) * (Λ + (τ + (d * (K * (v * x ^ 2)) +
          d * (K * (s * x) ^ 3)))) ^ 4) ≤
      4 * (q * R ^ (q - 1) * (d * K * (s * x) ^ 3 + v * κ * d * K * θ) +
        q ^ 2 * R ^ (q - 2) * (v * sg * θ + Λ * d * K * (s * x) ^ 3 +
          (τ + d * K * (v * x ^ 2 + (s * x) ^ 3)) ^ 2) +
        q ^ 3 * R ^ (q - 3) * Λ ^ 2 * (τ + d * K * (v * x ^ 2 + (s * x) ^ 3)) +
        q ^ 4 * R ^ (q - 4) * (τ + Λ + d * K * (v * x ^ 2 + (s * x) ^ 3)) ^ 4) := by
  have k2 := polyStep_choose2 q
  have hP1 : 0 ≤ R ^ (q - 1) := by positivity
  have hP2 : 0 ≤ R ^ (q - 2) := by positivity
  have hP3 : 0 ≤ R ^ (q - 3) := by positivity
  have hP4 : 0 ≤ R ^ (q - 4) := by positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set e3 := d * (K * (s * x) ^ 3) with he3
  set εT := τ + (d * (K * (v * x ^ 2)) + e3) with hεT
  have he3' : d * K * (s * x) ^ 3 = e3 := by rw [he3]; ring
  have hεT' : τ + d * K * (v * x ^ 2 + (s * x) ^ 3) = εT := by rw [hεT, he3]; ring
  have hε' : τ + Λ + d * K * (v * x ^ 2 + (s * x) ^ 3) = Λ + εT := by rw [← hεT']; ring
  rw [he3', hεT', hε']
  have he30 : 0 ≤ e3 := by positivity
  have hεT0 : 0 ≤ εT := by positivity
  have a1 : 0 ≤ q * R ^ (q - 1) * e3 := by positivity
  have a2 : 0 ≤ q * R ^ (q - 1) * (v * κ * d * K * θ) := by positivity
  have a3 : 0 ≤ q ^ 2 * R ^ (q - 2) * (v * sg * θ) := by positivity
  have a4 : 0 ≤ q ^ 2 * R ^ (q - 2) * (Λ * e3) := by positivity
  have a5 : 0 ≤ q ^ 2 * R ^ (q - 2) * εT ^ 2 := by positivity
  have a6 : 0 ≤ q ^ 3 * R ^ (q - 3) * Λ ^ 2 * εT := by positivity
  have a7 : 0 ≤ q ^ 4 * R ^ (q - 4) * (Λ + εT) ^ 4 := by positivity
  have b1 := mul_le_mul_of_nonneg_right k2 (mul_nonneg (mul_nonneg (mul_nonneg hθ hv) hP2) hsg)
  nlinarith [b1, a1, a2, a3, a4, a5, a6, a7]

private theorem polyStep_mean_wrap {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*}
    [Fintype n] [DecidableEq n] (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (Y : Matrix n n ℂ)
    (gG : ι → ℝ) (q : ℕ) {R τ Λ K v x : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hx : 1 ≤ x)
    (hcap : ∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
      DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K)
    (hY : MatOpLe Y R) (hT : MatOpLe (Φ b - Y) τ) (hG : ∀ y, MatOpLe (matD1 Φ b y) (gG y))
    (hL : ∀ w ∈ gaussFreezeSet x,
      MatOpLe (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) Λ)
    (hq : 2 * q * (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R) :
    MatOpLe (polyMean x b v Φ q - Y ^ q -
          powD1 Y (Φ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ b) q -
          ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ b y) (matD1 Φ b y) q)
        (4 * (q * R ^ (q - 1) * (Fintype.card n * K * (Real.sqrt v * x) ^ 3 +
            v * Fintype.card ι * Fintype.card n * K * gaussTail (Fintype.card ι) x) +
          q ^ 2 * R ^ (q - 2) * (v * (∑ y, gG y ^ 2) * gaussTail (Fintype.card ι) x +
            Λ * Fintype.card n * K * (Real.sqrt v * x) ^ 3 +
            (τ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2) +
          q ^ 3 * R ^ (q - 3) * Λ ^ 2 *
            (τ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
          q ^ 4 * R ^ (q - 4) *
            (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 4)) := by
  refine polyStep_norm_opLe ?_
  have hG' : ∀ y, ‖matD1 Φ b y‖ ^ 2 ≤ gG y ^ 2 := fun y => by
    have h := (polyStep_matOpLe_iff _ _).1 (hG y)
    rw [← sq_abs (gG y)]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h := polyStep_mean_core Φ b Y gG q hR hτ hΛ hK hv hx hcap
    (polyStep_opLe_norm hY hR.le) (polyStep_opLe_norm hT hτ) hG'
    (fun w hw => polyStep_opLe_norm (hL w hw) hΛ) ((le_of_eq (by ring)).trans hq)
  refine h.trans ?_
  have hθ : 0 ≤ gaussTail (Fintype.card ι) x := by
    simp only [gaussTail]
    have := Real.exp_pos (-x ^ 2 / 2)
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have : 0 ≤ x := by linarith
    positivity
  have hsum : ∑ y : ι, 2 * gaussTail (Fintype.card ι) x *
      (v / 2 * (q * R ^ (q - 1) * (Fintype.card n * (2 * K))) +
        v * ((q.choose 2 : ℝ) * R ^ (q - 2) * gG y ^ 2)) =
      Fintype.card ι * (2 * gaussTail (Fintype.card ι) x *
        (v / 2 * (q * R ^ (q - 1) * (Fintype.card n * (2 * K))))) +
      2 * gaussTail (Fintype.card ι) x * v * (q.choose 2 : ℝ) * R ^ (q - 2) *
        ∑ y, gG y ^ 2 := by
    have e : ∀ y, 2 * gaussTail (Fintype.card ι) x *
        (v / 2 * (q * R ^ (q - 1) * (Fintype.card n * (2 * K))) +
          v * ((q.choose 2 : ℝ) * R ^ (q - 2) * gG y ^ 2)) =
        2 * gaussTail (Fintype.card ι) x *
          (v / 2 * (q * R ^ (q - 1) * (Fintype.card n * (2 * K)))) +
        2 * gaussTail (Fintype.card ι) x * v * (q.choose 2 : ℝ) * R ^ (q - 2) * gG y ^ 2 :=
      fun y => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hsum]
  exact polyStep_mean_arith2 q (Fintype.card ι) (Fintype.card n) hR hτ hΛ hK hv
    (by linarith) hθ (Real.sqrt v) (Real.sqrt_nonneg v) (∑ y, gG y ^ 2)
    (Finset.sum_nonneg fun y _ => sq_nonneg _)

end PolyWrap


/-- One frozen Gaussian step of `Z ↦ Z^q` around a base matrix `Y` (`T = Φ(b) − Y`):
the mean equals `Y^q + D(Y^q)[T + (v/2)ΔΦ] + (v/2)∑_y D²(Y^q)[∂_yΦ, ∂_yΦ]` up to the explicit
errors of order `≥ 4`, of the cubic remainder, of the second-order cross terms and of the Gaussian
tail; the odd terms vanish on the symmetric box. -/
theorem polyStep_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : Type) [Fintype n] [DecidableEq n]
      (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (Y : Matrix n n ℂ) (gG : ι → ℝ) (q : ℕ)
      (R τ Λ K v x : ℝ),
      0 < R → 0 ≤ τ → 0 ≤ Λ → 0 ≤ K → 0 ≤ v → 1 ≤ x →
      (∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
        DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K) →
      MatOpLe Y R → MatOpLe (Φ b - Y) τ → (∀ y, MatOpLe (matD1 Φ b y) (gG y)) →
      (∀ w ∈ gaussFreezeSet x, MatOpLe (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) Λ) →
      2 * q * (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R →
      MatOpLe (polyMean x b v Φ q - Y ^ q -
          powD1 Y (Φ b - Y + ((v / 2 : ℝ) : ℂ) • matLap Φ b) q -
          ((v / 2 : ℝ) : ℂ) • ∑ y, powD2 Y (matD1 Φ b y) (matD1 Φ b y) q)
        (C * (q * R ^ (q - 1) * (Fintype.card n * K * (Real.sqrt v * x) ^ 3 +
            v * Fintype.card ι * Fintype.card n * K * gaussTail (Fintype.card ι) x) +
          q ^ 2 * R ^ (q - 2) * (v * (∑ y, gG y ^ 2) * gaussTail (Fintype.card ι) x +
            Λ * Fintype.card n * K * (Real.sqrt v * x) ^ 3 +
            (τ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2) +
          q ^ 3 * R ^ (q - 3) * Λ ^ 2 *
            (τ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
          q ^ 4 * R ^ (q - 4) *
            (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 4)) :=
  ⟨4, by norm_num, fun _ _ _ _ _ _ Φ b Y gG q _ _ _ _ _ _ hR hτ hΛ hK hv hx hcap hY hT hG hL hq =>
    polyStep_mean_wrap Φ b Y gG q hR hτ hΛ hK hv hx hcap hY hT hG hL hq⟩

/-- The pointwise form of one frozen step: off the linear chaos `D(Y^q)[√v∑_y w_y∂_yΦ]`
(present on the box only), the change of `Z^q` is of first order in the time change, the
quadratic and cubic parts, and of second order in the whole step. -/
theorem polyStep_point :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : Type) [Fintype n] [DecidableEq n]
      (Φ : (ι → ℝ) → Matrix n n ℂ) (b : ι → ℝ) (Y : Matrix n n ℂ) (q : ℕ) (R τ Λ K v x : ℝ),
      0 < R → 0 ≤ τ → 0 ≤ Λ → 0 ≤ K → 0 ≤ v → 1 ≤ x →
      (∀ a c, DerivCap (fun z => (Φ z a c).re) b (Real.sqrt v * x) K ∧
        DerivCap (fun z => (Φ z a c).im) b (Real.sqrt v * x) K) →
      MatOpLe Y R → MatOpLe (Φ b - Y) τ →
      (∀ w ∈ gaussFreezeSet x, MatOpLe (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) Λ) →
      2 * q * (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ≤ R →
      ∀ w : ι → ℝ, MatOpLe (polyNext x b v Φ w ^ q - Y ^ q - ((boxInd x w : ℝ) : ℂ) •
          powD1 Y (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) • matD1 Φ b y) q)
        (C * (q * R ^ (q - 1) * (τ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) +
          q ^ 2 * R ^ (q - 2) *
            (τ + Λ + Fintype.card n * K * (v * x ^ 2 + (Real.sqrt v * x) ^ 3)) ^ 2)) :=
  ⟨1, one_pos, fun _ _ _ _ _ _ Φ b Y q _ _ _ _ _ _ hR hτ hΛ hK hv hx hcap hY hT hL hq w =>
    polyStep_point_wrap Φ b Y q hR hτ hΛ hK hv hx hcap hY hT hL hq w⟩

end Anderson2D.Grid
