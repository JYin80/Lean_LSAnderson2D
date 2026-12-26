module

public import AndersonEdge.Chart.Form
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The ridge projection and the vector field, §§28.5, 29.1

The product columns on the central square, the ridge projection `P_J`, and the rational vector field
(29.4) [eq:P29].
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- `η = exp (-10 a u)`, §28.5 [sub:signal-5]. -/
def ridgeEta (a₀ u : ℝ) : ℝ := Real.exp (-(10 * accA a₀ * u))

open Classical in
/-- The product columns on `D₀`, §28.5 [sub:signal-5]: with `F = G B_∂ Y`, the pair products
`F_i F_j` and the mixed products `(G e_o) F_j`. -/
def prodCols {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ} (o : Sq n) (G : Matrix (Sq n) (Sq n) 𝕜)
    (Y : Matrix (Bd n) (Fin r) 𝕜) : Matrix (Sq n) (Option (Fin r) × Fin r) 𝕜 :=
  Matrix.of fun x p => if InCenter o x then
    (p.1.elim (G x o) fun i => (G * bdry 𝕜 n * Y) x i) * (G * bdry 𝕜 n * Y) x p.2 else 0

/-- `P_J = J (Jᵀ J + η²)⁻¹ Jᵀ`, §28.5 [sub:signal-5]. -/
def ridgeProj {σ κ 𝕜 : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [RCLike 𝕜] (η : ℝ)
    (J : Matrix σ κ 𝕜) : Matrix σ σ 𝕜 :=
  J * (Jᵀ * J + ((η : 𝕜) ^ 2) • (1 : Matrix κ κ 𝕜))⁻¹ * Jᵀ

/-- `H = P_{J₀} e_o` with the Neumann sum of `k` terms, (29.4) [eq:P29]. -/
def chartDir {𝕜 : Type*} [RCLike 𝕜] (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Matrix (Bd n) (Fin r) 𝕜) (X : Sq n → 𝕜) (x : Sq n) : 𝕜 :=
  ridgeProj η (prodCols o (neumann M d n k X) Y) x o

/-- The vector field `b = -√M H`, (29.4) [eq:P29]. -/
def chartField {𝕜 : Type*} [RCLike 𝕜] (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Matrix (Bd n) (Fin r) 𝕜) (X : Sq n → 𝕜) (x : Sq n) : 𝕜 :=
  -(Real.sqrt M : 𝕜) * chartDir M d o k η Y X x

/-! ### Operator norms, §28.5 [sub:signal-5] -/

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private lemma ridge_opLe_hs {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    (A : Matrix ι κ 𝕜) : OpLe A (Real.sqrt (∑ i, ∑ k, ‖A i k‖ ^ 2)) := by
  intro v
  unfold vlen
  rw [← Real.sqrt_mul (by positivity), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h : ‖(A *ᵥ v) i‖ ≤ ∑ k, ‖A i k‖ * ‖v k‖ := by
    rw [mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ k, ‖A i k‖ * ‖v k‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The operator norm from a bound of the entries. -/
private lemma ridge_opLe_entry {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    (A : Matrix ι κ 𝕜) {c s : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hcard : (Fintype.card ι : ℝ) * Fintype.card κ ≤ s ^ 2) (h : ∀ i k, ‖A i k‖ ≤ c) :
    OpLe A (s * c) := by
  have h1 : ∑ i, ∑ k, ‖A i k‖ ^ 2 ≤ (s * c) ^ 2 := by
    calc ∑ i, ∑ k, ‖A i k‖ ^ 2 ≤ ∑ _i : ι, ∑ _k : κ, c ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (h i k) 2
      _ = (Fintype.card ι : ℝ) * Fintype.card κ * c ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ s ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by ring
  have h2 : Real.sqrt (∑ i, ∑ k, ‖A i k‖ ^ 2) ≤ s * c :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg hs hc, h1⟩
  exact fun v => (ridge_opLe_hs A v).trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))

/-- An entry is at most the operator norm. -/
private lemma ridge_entry_le {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) (i : ι) (k : κ) : ‖A i k‖ ≤ t := by
  classical
  have h1 : vlen (Pi.single k (1 : 𝕜) : κ → 𝕜) = 1 := by
    rw [vlen, Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h2 := h (Pi.single k 1)
  rw [h1, mul_one, mulVec_single_one] at h2
  refine le_trans (Real.le_sqrt_of_sq_le ?_) h2
  exact Finset.single_le_sum (f := fun x => ‖A.col k x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- The operator norm of a product. -/
private lemma ridge_opLe_mul {ι κ ρ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {B : Matrix κ ρ 𝕜} {s t : ℝ} (hA : OpLe A s) (hB : OpLe B t)
    (hs : 0 ≤ s) : OpLe (A * B) (s * t) := by
  intro v
  rw [← mulVec_mulVec, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB v) hs)

/-- The product lists of the inverse and of its Neumann sum differ by at most `exp (-24 a u)`,
§28.5 [sub:signal-5]. -/
theorem prodCols_close (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cn₀ : ℝ, ∀ Cn B Cr : ℝ, Cn₀ ≤ Cn → 0 ≤ B →
    ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    ∀ (o : Sq n) (X : Sq n → ℂ) (Y : Matrix (Bd n) (Fin r) ℂ), FormLe M d n X (1 / 2) →
    OpLe Y (2 * Real.exp (2 * accA a₀ * u)) → IsUnit (chartPencil M d n X).det ∧
      OpLe (prodCols o (neumann M d n ⌈Cn * u⌉₊ X) Y - prodCols o (chartPencil M d n X)⁻¹ Y)
        (Real.exp (-(24 * accA a₀ * u))) := by
  obtain ⟨C₁, hC₁, hinv⟩ := form_inverse
  obtain ⟨C₂, hC₂, hneu⟩ := neumann_close
  have ha' : 10100 < accA a₀ := by unfold accA; linarith
  set a := accA a₀ with haa
  refine ⟨(30 * a + 14) / Real.log 2, fun Cn B Cr hCn hB => ?_⟩
  set K := 16 * C₂ * (2 * C₁ + C₂) * 1600 ^ 5 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max 1 (K * (6 * |Cr| + 2)), fun u M d N n r hP o X Y hX hY => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hP.large
  have huK : K * (6 * |Cr| + 2) ≤ u := (le_max_right _ _).trans hP.large
  have hu0 : 0 ≤ u := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := (Real.one_le_rpow hu1 (by linarith)).trans hP.fine
    exact_mod_cast this
  have hn0 : 0 < n := by have := hP.size_ge; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn2 : (n : ℝ) ^ 2 ≤ 1600 * Real.exp (13 * u) := by
    have h1 : n ≤ 40 * N := by have := hP.size_le; omega
    have h2 : (N : ℝ) ≤ Real.sqrt M := by
      rw [hP.side]
      refine (Nat.floor_le (by positivity)).trans ?_
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
    have h3 : (n : ℝ) ≤ 40 * Real.sqrt M := by
      have : (n : ℝ) ≤ 40 * N := by exact_mod_cast h1
      linarith
    have h4 : M ≤ Real.exp (13 * u) := (Real.log_le_iff_le_exp hM).1 hP.log_le
    calc (n : ℝ) ^ 2 ≤ (40 * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
      _ = 1600 * M := by rw [mul_pow, Real.sq_sqrt hM.le]; norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hdet, hG, -, -⟩ := hinv n M d X hn0 hM hX
  obtain ⟨-, hE⟩ := hneu n ⌈Cn * u⌉₊ M d X hn0 hM hX
  refine ⟨hdet, ?_⟩
  set G := (chartPencil M d n X)⁻¹ with hGd
  set Gk := neumann M d n ⌈Cn * u⌉₊ X with hGk
  set h := (1 / 2 : ℝ) ^ ⌈Cn * u⌉₊ with hh
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhu : h ≤ Real.exp (-((30 * a + 14) * u)) := by
    have h1 : (30 * a + 14) * u ≤ ⌈Cn * u⌉₊ * Real.log 2 := by
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : (30 * a + 14) / Real.log 2 * u ≤ ⌈Cn * u⌉₊ :=
        (mul_le_mul_of_nonneg_right hCn hu0).trans (Nat.le_ceil _)
      rwa [div_mul_eq_mul_div, div_le_iff₀ hl2] at this
    have h2 : h = Real.exp (-(⌈Cn * u⌉₊ * Real.log 2)) := by
      rw [hh, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h2]; exact Real.exp_le_exp.2 (neg_le_neg h1)
  set g := C₁ * (n : ℝ) ^ 2 with hg
  set e := C₂ * (n : ℝ) ^ 2 * h with he
  set w := 2 * (n : ℝ) ^ 2 * (2 * Real.exp (2 * a * u)) with hw
  have hg0 : 0 ≤ g := by positivity
  have he0 : 0 ≤ e := by positivity
  have hn21 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hw1 : 1 ≤ w := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * a * u) := Real.one_le_exp (by positivity)
    have h2 : 1 * 1 ≤ (n : ℝ) ^ 2 * Real.exp (2 * a * u) :=
      mul_le_mul hn21 h1 zero_le_one (by positivity)
    have h3 : w = 4 * ((n : ℝ) ^ 2 * Real.exp (2 * a * u)) := by rw [hw]; ring
    linarith
  have hw0 : 0 ≤ w := by linarith
  have hBd : OpLe (bdry ℂ n) (2 * (n : ℝ) ^ 2) := by
    have h1 := ridge_opLe_entry (bdry ℂ n) (c := 1) (s := 2 * (n : ℝ) ^ 2) (by positivity)
      zero_le_one (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        push_cast
        have h2 : 0 ≤ (n : ℝ) ^ 3 * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
        linarith) (fun x f => by
        simp only [bdry, Matrix.of_apply]
        split_ifs <;> simp)
    rwa [mul_one] at h1
  have hYd : OpLe (bdry ℂ n * Y) w := ridge_opLe_mul hBd hY (by positivity)
  have hF : OpLe (G * bdry ℂ n * Y) (g * w) := by
    rw [Matrix.mul_assoc]; exact ridge_opLe_mul hG hYd hg0
  have hEF : OpLe ((Gk - G) * bdry ℂ n * Y) (e * w) := by
    rw [Matrix.mul_assoc]; exact ridge_opLe_mul hE hYd he0
  have hsplit : ∀ x j, (Gk * bdry ℂ n * Y) x j =
      (G * bdry ℂ n * Y) x j + ((Gk - G) * bdry ℂ n * Y) x j := by
    intro x j
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_apply, add_sub_cancel]
  have hD : ∀ x p, ‖(prodCols o Gk Y - prodCols o G Y) x p‖ ≤ e * w ^ 2 * (2 * g + e) := by
    rintro x ⟨p, j⟩
    have hc0 : 0 ≤ e * w ^ 2 * (2 * g + e) := by positivity
    simp only [Matrix.sub_apply, prodCols, Matrix.of_apply]
    split_ifs
    swap
    · rwa [sub_zero, norm_zero]
    set s := p.elim (G x o) fun i => (G * bdry ℂ n * Y) x i with hs
    set t := p.elim (Gk x o) fun i => (Gk * bdry ℂ n * Y) x i with ht
    have h1 : ‖t - s‖ ≤ e * w := by
      cases p with
      | none =>
        have : t - s = (Gk - G) x o := rfl
        rw [this]
        exact (ridge_entry_le hE x o).trans (le_mul_of_one_le_right he0 hw1)
      | some i =>
        have : t - s = ((Gk - G) * bdry ℂ n * Y) x i := by
          simp only [hs, ht, Option.elim_some, hsplit]
          ring
        rw [this]
        exact ridge_entry_le hEF x i
    have h2 : ‖s‖ ≤ g * w := by
      cases p with
      | none => exact (ridge_entry_le hG x o).trans (le_mul_of_one_le_right hg0 hw1)
      | some i => exact ridge_entry_le hF x i
    have h3 : ‖(Gk * bdry ℂ n * Y) x j‖ ≤ (g + e) * w := by
      rw [hsplit, add_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (ridge_entry_le hF x j) (ridge_entry_le hEF x j))
    have h4 : ‖(Gk * bdry ℂ n * Y) x j - (G * bdry ℂ n * Y) x j‖ ≤ e * w := by
      rw [hsplit, add_sub_cancel_left]
      exact ridge_entry_le hEF x j
    have hid : t * (Gk * bdry ℂ n * Y) x j - s * (G * bdry ℂ n * Y) x j =
        (t - s) * (Gk * bdry ℂ n * Y) x j +
          s * ((Gk * bdry ℂ n * Y) x j - (G * bdry ℂ n * Y) x j) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg he0 hw0))
      (mul_le_mul h2 h4 (norm_nonneg _) (mul_nonneg hg0 hw0))).trans (le_of_eq ?_)
    ring
  have hop := ridge_opLe_entry (prodCols o Gk Y - prodCols o G Y)
    (s := (n : ℝ) * (r + 1)) (c := e * w ^ 2 * (2 * g + e)) (by positivity) (by positivity)
    (by
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      push_cast
      have h2 : 0 ≤ (n : ℝ) ^ 2 * ((r : ℝ) + 1) := by positivity
      linarith) hD
  have hr : (r : ℝ) + 1 ≤ (6 * |Cr| + 2) * Real.exp u := by
    have h1 : r ≤ ⌈|Cr| * u ^ 3⌉₊ := by
      have : r ≤ ⌈Cr * u ^ 3⌉₊ := hP.rank.trans_le (min_le_left _ _)
      exact this.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _)
        (pow_nonneg hu0 _)))
    have h2 : (r : ℝ) ≤ |Cr| * u ^ 3 + 1 := by
      have h3 := Nat.ceil_lt_add_one (show 0 ≤ |Cr| * u ^ 3 by positivity)
      have h4 : (r : ℝ) ≤ ⌈|Cr| * u ^ 3⌉₊ := by exact_mod_cast h1
      linarith
    have h5 : u ^ 3 ≤ 6 * Real.exp u := by
      have := Real.pow_div_factorial_le_exp u hu0 3
      norm_num [Nat.factorial] at this
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg Cr)
    have h7 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    linarith
  have hfin : (n : ℝ) * (r + 1) * (e * w ^ 2 * (2 * g + e)) ≤ Real.exp (-(24 * a * u)) := by
    have h1 : 2 * g + e ≤ (2 * C₁ + C₂) * (n : ℝ) ^ 2 := by
      have : e ≤ C₂ * (n : ℝ) ^ 2 := mul_le_of_le_one_right (by positivity) hh1
      rw [hg]; linarith
    have h2 : (n : ℝ) ^ 9 ≤ 1600 ^ 5 * Real.exp (65 * u) := by
      have h3 : (n : ℝ) ^ 9 ≤ ((n : ℝ) ^ 2) ^ 5 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hn1 (by norm_num)
      refine h3.trans ((pow_le_pow_left₀ (sq_nonneg _) hn2 5).trans (le_of_eq ?_))
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      push_cast; ring
    have h4 : (n : ℝ) * (r + 1) * (e * w ^ 2 * (2 * g + e)) ≤
        16 * C₂ * (2 * C₁ + C₂) * (n : ℝ) ^ 9 * (r + 1) * h * Real.exp (2 * a * u) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (n : ℝ) * (r + 1) * (e * w ^ 2) by positivity)
      refine le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq ?_))
      rw [he, hw]; ring
    have h6 : 16 * C₂ * (2 * C₁ + C₂) * (n : ℝ) ^ 9 * (r + 1) * h * Real.exp (2 * a * u) ^ 2 ≤
        K * ((6 * |Cr| + 2) * Real.exp u) * Real.exp (65 * u) *
          Real.exp (-((30 * a + 14) * u)) * Real.exp (2 * a * u) ^ 2 := by
      have h7 : 16 * C₂ * (2 * C₁ + C₂) * (n : ℝ) ^ 9 ≤ K * Real.exp (65 * u) := by
        have h8 := mul_le_mul_of_nonneg_left h2
          (show 0 ≤ 16 * C₂ * (2 * C₁ + C₂) by positivity)
        refine h8.trans (le_of_eq ?_)
        rw [hK]; ring
      have h9 := mul_le_mul (mul_le_mul h7 hr (by positivity) (by positivity)) hhu hh0
        (by positivity)
      have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg (Real.exp (2 * a * u)))
      refine h10.trans (le_of_eq ?_)
      ring
    have h11 : K * ((6 * |Cr| + 2) * Real.exp u) * Real.exp (65 * u) *
        Real.exp (-((30 * a + 14) * u)) * Real.exp (2 * a * u) ^ 2 ≤
          Real.exp (-(24 * a * u)) := by
      have h12 : K * (6 * |Cr| + 2) ≤ Real.exp u :=
        huK.trans (by linarith [Real.add_one_le_exp u])
      have h13 : K * ((6 * |Cr| + 2) * Real.exp u) ≤ Real.exp u * Real.exp u := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h13 (Real.exp_pos _).le) (Real.exp_pos _).le)
        (sq_nonneg _)).trans ?_
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ (2 * a - 53) * u := mul_nonneg (by linarith) hu0
      linarith
    exact h4.trans (h6.trans h11)
  exact fun v => (hop v).trans (mul_le_mul_of_nonneg_right hfin (Real.sqrt_nonneg _))

/-! ### The ridge projection, §28.5 [sub:signal-5] and §29.3 [sub:map-3] -/

/-- `vᵀ v` is the square of the Euclidean length. -/
private lemma ridge_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) : v ⬝ᵥ v = vlen v ^ 2 := by
  rw [vlen, Real.sq_sqrt (by positivity), dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

/-- The Cauchy–Schwarz inequality for real vectors. -/
private lemma ridge_dot_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) : v ⬝ᵥ w ≤ vlen v * vlen w := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v w
  simpa only [vlen, dotProduct, Real.norm_eq_abs, sq_abs] using h

/-- The matrix `Jᵀ J + η²` is positive definite. -/
private lemma ridge_posDef {σ κ : Type*} [Fintype σ] [Finite κ] [DecidableEq κ] {η : ℝ}
    (hη : 0 < η) (J : Matrix σ κ ℝ) : (Jᵀ * J + (η ^ 2) • (1 : Matrix κ κ ℝ)).PosDef := by
  have h := posSemidef_conjTranspose_mul_self J
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact PosDef.posSemidef_add h (PosDef.one.smul (pow_pos hη 2))

/-- The solution `c = (Jᵀ J + η²)⁻¹ Jᵀ v`: the normal equation, `P_J v = J c`, and the energy
identity. -/
private lemma ridge_solve {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ] {η : ℝ}
    (hη : 0 < η) (J : Matrix σ κ ℝ) (v : σ → ℝ) :
    ∃ c : κ → ℝ, Jᵀ *ᵥ (J *ᵥ c) + η ^ 2 • c = Jᵀ *ᵥ v ∧ ridgeProj η J *ᵥ v = J *ᵥ c ∧
      vlen (J *ᵥ c) ^ 2 + η ^ 2 * vlen c ^ 2 = (J *ᵥ c) ⬝ᵥ v := by
  set A := Jᵀ * J + (η ^ 2) • (1 : Matrix κ κ ℝ) with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 (ridge_posDef hη J).det_pos.ne'
  set c := A⁻¹ *ᵥ (Jᵀ *ᵥ v) with hc
  have h1 : Jᵀ *ᵥ (J *ᵥ c) + η ^ 2 • c = Jᵀ *ᵥ v := by
    have h2 : A *ᵥ c = Jᵀ *ᵥ v := by
      rw [hc, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rwa [hA, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec] at h2
  refine ⟨c, h1, ?_, ?_⟩
  · change (J * A⁻¹ * Jᵀ) *ᵥ v = J *ᵥ c
    rw [hc, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  · have h3 := congrArg (fun z => c ⬝ᵥ z) h1
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec c Jᵀ,
      vecMul_transpose] at h3
    rwa [ridge_dot, ridge_dot] at h3

/-- The ridge projection of a real matrix: norm at most one, `‖Jᵀ (1 - P_J)‖ ≤ η / 2`
(§29.3 [sub:map-3]), and the bound at a point from an inequality for all coefficients
(§28.5 [sub:signal-5]). -/
theorem ridgeProj_bounds {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    {η : ℝ} (hη : 0 < η) (J : Matrix σ κ ℝ) :
    IsUnit (Jᵀ * J + (η ^ 2) • (1 : Matrix κ κ ℝ)).det ∧ OpLe (ridgeProj η J) 1 ∧
      OpLe (Jᵀ * (1 - ridgeProj η J)) (η / 2) ∧
      ∀ (o : σ) (α β : ℝ), 0 ≤ α → 0 ≤ β → (∀ c, |(J *ᵥ c) o| ≤ α * vlen (J *ᵥ c) + β * vlen c) →
        vlen (fun x => ridgeProj η J x o) ≤ α + β / η := by
  refine ⟨isUnit_iff_ne_zero.2 (ridge_posDef hη J).det_pos.ne', fun v => ?_, fun v => ?_,
    fun o α β hα hβ h => ?_⟩
  · obtain ⟨c, -, hP, hE⟩ := ridge_solve hη J v
    rw [hP, one_mul]
    have hX : 0 ≤ vlen (J *ᵥ c) := Real.sqrt_nonneg _
    have hv : 0 ≤ vlen v := Real.sqrt_nonneg _
    have h1 := ridge_dot_le (J *ᵥ c) v
    have h2 : 0 ≤ η ^ 2 * vlen c ^ 2 := by positivity
    by_contra! hc
    have h3 := mul_lt_mul_of_pos_left hc (hv.trans_lt hc)
    linarith
  · obtain ⟨c, hn, hP, hE⟩ := ridge_solve hη J v
    have h1 : (Jᵀ * (1 - ridgeProj η J)) *ᵥ v = η ^ 2 • c := by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hP, mulVec_sub, ← hn, add_sub_cancel_left]
    have h2 : vlen (η ^ 2 • c) = η ^ 2 * vlen c := by
      rw [vlen, vlen, ← Real.sqrt_sq (sq_nonneg η), ← Real.sqrt_mul (sq_nonneg _),
        Finset.mul_sum, Real.sqrt_sq (sq_nonneg η)]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg η), mul_pow]
    have h3 : 0 ≤ (v - (2 : ℝ) • (J *ᵥ c)) ⬝ᵥ (v - (2 : ℝ) • (J *ᵥ c)) := by
      rw [ridge_dot]; positivity
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at h3
    rw [dotProduct_comm v (J *ᵥ c), ridge_dot v, ridge_dot (J *ᵥ c)] at h3
    have h4 : (2 * η * vlen c) ^ 2 ≤ vlen v ^ 2 := by linarith
    have h5 : 2 * η * vlen c ≤ vlen v :=
      (sq_le_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1 h4
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η / 2 by positivity)
    rw [h1, h2]
    linarith
  · obtain ⟨c, -, hP, hE⟩ := ridge_solve hη J (Pi.single o 1)
    have hcol : (fun x => ridgeProj η J x o) = J *ᵥ c := by
      rw [← hP, mulVec_single_one]; rfl
    rw [hcol]
    rw [dotProduct_single_one] at hE
    have h1 : (J *ᵥ c) o ≤ α * vlen (J *ᵥ c) + β * vlen c := (le_abs_self _).trans (h c)
    have hX : 0 ≤ vlen (J *ᵥ c) := Real.sqrt_nonneg _
    have hZ : 0 ≤ vlen c := Real.sqrt_nonneg _
    set X := vlen (J *ᵥ c) with hXd
    set W := η * vlen c with hW
    set γ := β / η with hγ
    have hW0 : 0 ≤ W := mul_nonneg hη.le hZ
    have hγ0 : 0 ≤ γ := div_nonneg hβ hη.le
    have hγW : γ * W = β * vlen c := by rw [hγ, hW]; field_simp
    have h2 : X ^ 2 + W ^ 2 ≤ α * X + γ * W := by
      rw [hγW, hW, mul_pow]; linarith
    by_contra! hc
    have h3 : 0 < X := lt_of_le_of_lt (add_nonneg hα hγ0) hc
    have h4 : γ * X < (X - α) * X := mul_lt_mul_of_pos_right (by linarith) h3
    rcases le_or_gt W X with h5 | h5
    · have h6 := mul_le_mul_of_nonneg_left h5 hγ0
      nlinarith [sq_nonneg W]
    · have h6 : 0 ≤ (W - γ) * W := mul_nonneg (by linarith) hW0
      have h7 : 0 ≤ γ * X := mul_nonneg hγ0 hX
      nlinarith

/-! ### Degrees and evaluation of matrices of polynomials, §29.1 [sub:map-1] -/

/-- Degrees of the entries of a product. -/
private lemma ridge_deg_mul {ι κ ρ τ : Type*} [Fintype κ]
    {A : Matrix ι κ (MvPolynomial τ ℝ)} {B : Matrix κ ρ (MvPolynomial τ ℝ)} {a b : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ a) (hB : ∀ i j, (B i j).totalDegree ≤ b) (i : ι) (j : ρ) :
    ((A * B) i j).totalDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  exact MvPolynomial.totalDegree_finsetSum_le fun l _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hA i l) (hB l j))

/-- Degree of a determinant from a bound for each row. -/
private lemma ridge_deg_det {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ (MvPolynomial τ ℝ)) (b : κ → ℕ) (h : ∀ i j, (A i j).totalDegree ≤ b i) :
    A.det.totalDegree ≤ ∑ i, b i := by
  rw [det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => h (s i) i).trans_eq (Equiv.sum_comp s b)

/-- Degrees of the entries of the adjugate. -/
private lemma ridge_deg_adj {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ (MvPolynomial τ ℝ)) {a : ℕ} (h : ∀ i j, (A i j).totalDegree ≤ a) (i j : κ) :
    (A.adjugate i j).totalDegree ≤ (Fintype.card κ - 1) * a := by
  rw [adjugate_apply]
  refine (ridge_deg_det _ (fun p => if p = j then 0 else a) fun p q => ?_).trans (le_of_eq ?_)
  · by_cases hp : p = j
    · subst hp
      rw [updateRow_self, Pi.single_apply]
      split_ifs <;> simp
    · rw [updateRow_ne hp, ite_eq_right hp]
      exact h p q
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]

/-- A partial derivative does not raise the degree. -/
private lemma ridge_deg_pderiv {τ : Type*} (i : τ) (p : MvPolynomial τ ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

/-- The Neumann sum at real or complex fields is the evaluation of one matrix of polynomials of
degree at most `k - 1`, §29.1 [sub:map-1]. -/
private lemma ridge_neumann_poly (M d : ℝ) (n k : ℕ) :
    ∃ N : Matrix (Sq n) (Sq n) (MvPolynomial (Sq n) ℝ), (∀ x z, (N x z).totalDegree ≤ k - 1) ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (Z : Sq n → 𝕜),
        N.map (MvPolynomial.aeval Z) = neumann M d n k Z := by
  have hdet : IsUnit (dirKin ℝ n).det := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [det_isEmpty]; exact isUnit_one
    · obtain ⟨_, _, h'⟩ := dirKin_inverse
      exact (h' n h).1
  set L : Matrix (Sq n) (Sq n) (MvPolynomial (Sq n) ℝ) :=
    (dirKin ℝ n)⁻¹.map MvPolynomial.C with hL
  set D : Matrix (Sq n) (Sq n) (MvPolynomial (Sq n) ℝ) := Matrix.diagonal fun x =>
    MvPolynomial.C d + MvPolynomial.X x * MvPolynomial.C (Real.sqrt M)⁻¹ with hD
  have hLd : ∀ x z, (L x z).totalDegree ≤ 0 := fun x z => by simp [hL]
  have hDd : ∀ x z, (D x z).totalDegree ≤ 1 := by
    intro x z
    by_cases h : x = z
    · subst h
      rw [hD, diagonal_apply_eq]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    · rw [hD, diagonal_apply_ne _ h]; simp
  have hpow : ∀ (j : ℕ) (x z : Sq n), (((L * D) ^ j) x z).totalDegree ≤ j := by
    intro j
    induction j with
    | zero =>
      intro x z
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ j ih =>
      intro x z
      rw [pow_succ]
      exact ridge_deg_mul ih (fun x z => (ridge_deg_mul hLd hDd x z).trans_eq (zero_add 1)) x z
  refine ⟨∑ j ∈ Finset.range k, (L * D) ^ j * L, fun x z => ?_, fun 𝕜 _ Z => ?_⟩
  · rw [Matrix.sum_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    have h1 := ridge_deg_mul (hpow j) hLd x z
    rw [Finset.mem_range] at hj
    omega
  · set φ := (MvPolynomial.aeval Z : MvPolynomial (Sq n) ℝ →ₐ[ℝ] 𝕜).toRingHom with hφ
    have hkin : dirKin 𝕜 n = (dirKin ℝ n).map (algebraMap ℝ 𝕜) := by
      ext x z
      simp only [dirKin, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp [map_ofNat]
    have hLe : φ.mapMatrix L = (dirKin 𝕜 n)⁻¹ := by
      have h1 : φ.mapMatrix L = (dirKin ℝ n)⁻¹.map (algebraMap ℝ 𝕜) := by
        ext x z
        simp [hL, hφ]
      rw [h1]
      refine (inv_eq_right_inv ?_).symm
      rw [hkin, ← Matrix.map_mul, mul_nonsing_inv _ hdet,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hDe : φ.mapMatrix D =
        Matrix.diagonal fun x => (d : 𝕜) + Z x / (Real.sqrt M : 𝕜) := by
      rw [hD, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
      congr 1
      funext x
      simp [hφ, div_eq_mul_inv, RCLike.algebraMap_eq_ofReal]
    change φ.mapMatrix _ = _
    rw [map_sum]
    simp only [map_mul, map_pow, hLe, hDe]
    rfl

/-- The product columns at real or complex fields are the evaluation of one matrix of polynomials
of degree at most `2 (k - 1)`, §28.5 [sub:signal-5]. -/
private lemma ridge_cols_poly (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ)
    (Y : Matrix (Bd n) (Fin r) ℝ) :
    ∃ J : Matrix (Sq n) (Option (Fin r) × Fin r) (MvPolynomial (Sq n) ℝ),
      (∀ x p, (J x p).totalDegree ≤ 2 * (k - 1)) ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (Z : Sq n → 𝕜), J.map (MvPolynomial.aeval Z) =
        prodCols o (neumann M d n k Z) (Y.map (algebraMap ℝ 𝕜)) := by
  classical
  obtain ⟨N, hN, hNe⟩ := ridge_neumann_poly M d n k
  set F := N * (bdry ℝ n).map MvPolynomial.C * Y.map MvPolynomial.C with hF
  have hFd : ∀ x j, (F x j).totalDegree ≤ k - 1 := by
    have h1 := ridge_deg_mul (ridge_deg_mul hN
      (B := (bdry ℝ n).map MvPolynomial.C) (b := 0) (fun x e => by simp))
      (B := Y.map MvPolynomial.C) (b := 0) (fun x j => by simp)
    simpa using h1
  refine ⟨Matrix.of fun x p => if InCenter o x then
    (p.1.elim (N x o) fun i => F x i) * F x p.2 else 0, fun x p => ?_, fun 𝕜 _ Z => ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (p.1.elim (N x o) fun i => F x i).totalDegree ≤ k - 1 := by
        cases p.1 with
        | none => exact hN x o
        | some i => exact hFd x i
      have h2 := hFd x p.2
      omega
    · simp
  · have hB : ((bdry ℝ n).map MvPolynomial.C).map (MvPolynomial.aeval Z) = bdry 𝕜 n := by
      ext x f
      simp only [bdry, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
    have hY : (Y.map MvPolynomial.C).map (MvPolynomial.aeval Z) = Y.map (algebraMap ℝ 𝕜) := by
      ext x j
      simp
    have hFe : F.map (MvPolynomial.aeval Z) =
        neumann M d n k Z * bdry 𝕜 n * Y.map (algebraMap ℝ 𝕜) := by
      rw [hF, Matrix.map_mul, Matrix.map_mul, hNe, hB, hY]
    have hNx : ∀ x z, MvPolynomial.aeval Z (N x z) = neumann M d n k Z x z :=
      fun x z => congrFun (congrFun (hNe 𝕜 Z) x) z
    have hFx : ∀ x j, MvPolynomial.aeval Z (F x j) =
        (neumann M d n k Z * bdry 𝕜 n * Y.map (algebraMap ℝ 𝕜)) x j :=
      fun x j => congrFun (congrFun hFe x) j
    ext x ⟨p, j⟩
    simp only [Matrix.map_apply, Matrix.of_apply, prodCols]
    split_ifs
    · rw [map_mul, hFx]
      cases p with
      | none => simp only [Option.elim_none, hNx]
      | some i => simp only [Option.elim_some, hFx]
    · exact map_zero _

/-- The ridge projection of an evaluated matrix of polynomials is adjugate over determinant. -/
private lemma ridge_proj_eval {σ κ τ 𝕜 : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    [RCLike 𝕜] (J : Matrix σ κ (MvPolynomial τ ℝ)) (η : ℝ) (Z : τ → 𝕜)
    (A : Matrix κ κ (MvPolynomial τ ℝ))
    (hA : A = Jᵀ * J + (MvPolynomial.C (η ^ 2) : MvPolynomial τ ℝ) • 1) :
    (J.map (MvPolynomial.aeval Z))ᵀ * J.map (MvPolynomial.aeval Z) +
          ((η : 𝕜) ^ 2) • (1 : Matrix κ κ 𝕜) = A.map (MvPolynomial.aeval Z) ∧
      ∀ x o, ridgeProj η (J.map (MvPolynomial.aeval Z)) x o =
        MvPolynomial.aeval Z ((J * A.adjugate * Jᵀ) x o) / MvPolynomial.aeval Z A.det := by
  set φ := (MvPolynomial.aeval Z : MvPolynomial τ ℝ →ₐ[ℝ] 𝕜).toRingHom with hφ
  have hmap : (J.map φ)ᵀ * J.map φ + ((η : 𝕜) ^ 2) • (1 : Matrix κ κ 𝕜) = A.map φ := by
    rw [hA, Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map]
    congr 1
    ext i j
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [hφ, RCLike.algebraMap_eq_ofReal]
  refine ⟨hmap, fun x o => ?_⟩
  change ridgeProj η (J.map φ) x o = φ ((J * A.adjugate * Jᵀ) x o) / φ A.det
  have hinv : (A.map φ)⁻¹ = (φ A.det)⁻¹ • A.adjugate.map φ := by
    rw [inv_def, Ring.inverse_eq_inv', ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.map_adjugate]
    rfl
  have hP : ridgeProj η (J.map φ) = (φ A.det)⁻¹ • (J * A.adjugate * Jᵀ).map φ := by
    rw [ridgeProj, hmap, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul,
      transpose_map]
  rw [hP, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_inv_mul]

/-! ### The Gaussian divergence of a rational field, (29.4) [eq:P29] -/

/-- The derivative of the evaluation of a polynomial. -/
private lemma ridge_hasFDerivAt {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (X : ι → ℝ) : HasFDerivAt (fun Y => MvPolynomial.eval Y p)
      (∑ i, MvPolynomial.eval X (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) X := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a X
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p m hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.mul (hasFDerivAt_apply (𝕜 := ℝ) m X)).congr_fderiv ?_
    ext v
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.eval_X, apply_ite (MvPolynomial.eval X), map_zero,
      _root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The Gaussian divergence of a field with components `pᵢ / q`. -/
private lemma ridge_gaussDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (num : ι → MvPolynomial ι ℝ) (den : MvPolynomial ι ℝ) (X : ι → ℝ)
    (hden : MvPolynomial.eval X den ≠ 0) :
    gaussDiv (fun Y i => MvPolynomial.eval Y (num i) / MvPolynomial.eval Y den) X =
      MvPolynomial.eval X (∑ i, (MvPolynomial.pderiv i (num i) * den -
        num i * MvPolynomial.pderiv i den - MvPolynomial.X i * num i * den)) /
        MvPolynomial.eval X den ^ 2 := by
  have h : ∀ i, ∃ L : (ι → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun Y => MvPolynomial.eval Y (num i) / MvPolynomial.eval Y den) L X ∧
      L (Pi.single i 1) = (MvPolynomial.eval X (MvPolynomial.pderiv i (num i)) *
          MvPolynomial.eval X den - MvPolynomial.eval X (num i) *
          MvPolynomial.eval X (MvPolynomial.pderiv i den)) / MvPolynomial.eval X den ^ 2 := by
    intro i
    refine ⟨_, (ridge_hasFDerivAt (num i) X).mul
      ((hasDerivAt_inv hden).comp_hasFDerivAt X (ridge_hasFDerivAt den X)), ?_⟩
    simp only [_root_.add_apply, _root_.smul_apply,
      _root_.sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  choose L hL hLv using h
  have hD : HasFDerivAt (fun Y i => MvPolynomial.eval Y (num i) / MvPolynomial.eval Y den)
      (ContinuousLinearMap.pi L) X := hasFDerivAt_pi.2 hL
  rw [gaussDiv, hD.fderiv, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.pi_apply, hLv]
  simp only [map_sub, map_mul, MvPolynomial.eval_X]
  field_simp

/-- The vector field is a quotient of polynomials with a common denominator, positive on real
fields; the degrees do not depend on the number of sites, §29.1 [sub:map-1]. -/
theorem chartField_rational (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) {η : ℝ} (hη : 0 < η)
    (Y : Matrix (Bd n) (Fin r) ℝ) :
    ∃ (num : Sq n → MvPolynomial (Sq n) ℝ) (den ldiv : MvPolynomial (Sq n) ℝ),
      (∀ x, (num x).totalDegree ≤ 4 * k * r * (r + 1)) ∧ den.totalDegree ≤ 4 * k * r * (r + 1) ∧
      ldiv.totalDegree ≤ 8 * k * r * (r + 1) + 1 ∧
      (∀ X, 0 < MvPolynomial.eval X den) ∧
      (∀ X x, chartField M d o k η Y X x = MvPolynomial.eval X (num x) / MvPolynomial.eval X den) ∧
      (∀ X, gaussDiv (chartField M d o k η Y) X =
        MvPolynomial.eval X ldiv / MvPolynomial.eval X den ^ 2) ∧
      ∀ (Z : Sq n → ℂ), MvPolynomial.aeval Z den ≠ 0 → ∀ x,
        chartField M d o k η (Y.map (↑)) Z x =
          MvPolynomial.aeval Z (num x) / MvPolynomial.aeval Z den := by
  obtain ⟨J, hJd, hJe⟩ := ridge_cols_poly M d o k Y
  set A : Matrix (Option (Fin r) × Fin r) (Option (Fin r) × Fin r) (MvPolynomial (Sq n) ℝ) :=
    Jᵀ * J + (MvPolynomial.C (η ^ 2) : MvPolynomial (Sq n) ℝ) • 1 with hA
  set num : Sq n → MvPolynomial (Sq n) ℝ :=
    fun x => MvPolynomial.C (-Real.sqrt M) * (J * A.adjugate * Jᵀ) x o with hnum
  have hcard : Fintype.card (Option (Fin r) × Fin r) = r * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_comm]
  have hD : 4 * k * r * (r + 1) = Fintype.card (Option (Fin r) × Fin r) * (4 * k) := by
    rw [hcard]; ring
  have hAd : ∀ p q, (A p q).totalDegree ≤ 4 * (k - 1) := by
    intro p q
    rw [hA, Matrix.add_apply]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (ridge_deg_mul (A := Jᵀ) (fun i j => hJd j i) hJd p q).trans (by omega)
    · rw [Matrix.smul_apply, Matrix.one_apply]
      split_ifs
      · rw [smul_eq_mul, mul_one, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
      · rw [smul_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  have hden : A.det.totalDegree ≤ 4 * k * r * (r + 1) := by
    refine (ridge_deg_det A (fun _ => 4 * (k - 1)) hAd).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hD]
    exact Nat.mul_le_mul_left _ (by omega)
  have hnumd : ∀ x, (num x).totalDegree ≤ 4 * k * r * (r + 1) := by
    intro x
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    rcases Nat.eq_zero_or_pos (Fintype.card (Option (Fin r) × Fin r)) with h | h
    · have := Fintype.card_eq_zero_iff.1 h
      rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]
      simp
    · refine (ridge_deg_mul (ridge_deg_mul hJd (ridge_deg_adj A hAd)) (B := Jᵀ)
        (fun i j => hJd j i) x o).trans ?_
      rw [hD]
      obtain ⟨c, hc⟩ : ∃ c, Fintype.card (Option (Fin r) × Fin r) = c + 1 :=
        ⟨Fintype.card (Option (Fin r) × Fin r) - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]
      calc 2 * (k - 1) + c * (4 * (k - 1)) + 2 * (k - 1)
          = (c + 1) * (4 * (k - 1)) := by ring
        _ ≤ (c + 1) * (4 * k) := Nat.mul_le_mul_left _ (by omega)
  have heval : ∀ (𝕜 : Type) [RCLike 𝕜] (Z : Sq n → 𝕜) (x : Sq n),
      chartField M d o k η (Y.map (algebraMap ℝ 𝕜)) Z x =
        MvPolynomial.aeval Z (num x) / MvPolynomial.aeval Z A.det := by
    intro 𝕜 _ Z x
    rw [chartField, chartDir, ← hJe 𝕜 Z, (ridge_proj_eval J η Z A hA).2, hnum, map_mul,
      MvPolynomial.aeval_C, map_neg, RCLike.algebraMap_eq_ofReal, mul_div_assoc]
  have hpos : ∀ X : Sq n → ℝ, 0 < MvPolynomial.eval X A.det := by
    intro X
    have h1 : MvPolynomial.eval X A.det = (A.map (MvPolynomial.eval X)).det :=
      RingHom.map_det _ _
    have h2 : A.map (MvPolynomial.eval X) =
        (J.map (MvPolynomial.eval X))ᵀ * J.map (MvPolynomial.eval X) +
          (η ^ 2) • (1 : Matrix (Option (Fin r) × Fin r) (Option (Fin r) × Fin r) ℝ) := by
      rw [hA, Matrix.map_add _ (map_add _), Matrix.map_mul, transpose_map]
      congr 1
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.one_apply]
      split_ifs <;> simp
    rw [h1, h2]
    exact (ridge_posDef hη _).det_pos
  have hY : Y.map (algebraMap ℝ ℝ) = Y := by ext; simp
  have hreal : ∀ X x, chartField M d o k η Y X x =
      MvPolynomial.eval X (num x) / MvPolynomial.eval X A.det := by
    intro X x
    have h := heval ℝ X x
    rwa [hY] at h
  refine ⟨num, A.det, ∑ i, (MvPolynomial.pderiv i (num i) * A.det -
    num i * MvPolynomial.pderiv i A.det - MvPolynomial.X i * num i * A.det), hnumd, hden, ?_, hpos,
    hreal, fun X => ?_, fun Z _ x => heval ℂ Z x⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    have h8 : 8 * k * r * (r + 1) = 4 * k * r * (r + 1) + 4 * k * r * (r + 1) := by ring
    rw [h8]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := (ridge_deg_pderiv i (num i)).trans (hnumd i)
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := (ridge_deg_pderiv i A.det).trans hden
      have h2 := hnumd i
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X (R := ℝ) i) (num i)
      rw [MvPolynomial.totalDegree_X] at h1
      have h2 := hnumd i
      omega
  · have h : chartField M d o k η Y =
        fun X x => MvPolynomial.eval X (num x) / MvPolynomial.eval X A.det := by
      funext X x
      exact hreal X x
    rw [h]
    exact ridge_gaussDiv num A.det X (hpos X).ne'

end AndersonEdge.Chart
