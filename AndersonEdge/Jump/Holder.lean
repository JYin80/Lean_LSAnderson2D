module

public import AndersonEdge.Jump.Column
public import AndersonEdge.Restart.FreeDiff
public import AndersonEdge.Restart.Diagonal
public import AndersonEdge.Restart.Decay

/-!
# The modulus of the kernel without the factor `e^{Ci}`

(35.8) [eq:I9], §35.2 [sub:compress-3], in either variable.
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Constants and sites -/

/-- A constant is at most a power of `u`, uniformly in `u ≥ 2`. -/
private lemma holder_const (M : ℝ) : ∃ n : ℕ, ∀ u : ℝ, 2 ≤ u → M ≤ u ^ (n : ℝ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  refine ⟨n, fun u hu => ?_⟩
  rw [Real.rpow_natCast]
  exact hn.le.trans (pow_le_pow_left₀ (by norm_num) hu n)

/-- A point within cyclic distance `n` of `a` is one of the `2n + 1` points from `a − n` on. -/
private lemma holder_arc {n : ℕ} {a b : ZMod l} (h : cyclicDist a b ≤ n) :
    ∃ i, i < 2 * n + 1 ∧ a - (n : ZMod l) + (i : ZMod l) = b := by
  rcases min_le_iff.1 h with h1 | h1
  · refine ⟨n - (a - b).val, by omega, ?_⟩
    rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]
    ring
  · refine ⟨n + (b - a).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

omit [NeZero l] in
/-- Two sites at distance zero are equal. -/
private lemma holder_eq {x y : Site l} (h : torusDist x y = 0) : x = y := by
  have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ 0 → a = b := fun a b hab => by
    rcases min_le_iff.1 hab with h2 | h2
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.le_zero.1 h2))
    · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.le_zero.1 h2))).symm
  exact Prod.ext (h1 _ _ (h ▸ le_max_left _ _)) (h1 _ _ (h ▸ le_max_right _ _))

/-- The integer radius of a scaled radius. -/
private lemma holder_floor {h R : ℝ} (hh : 0 < h) {n : ℕ} (hn : h * (n : ℝ) ≤ R) :
    n ≤ ⌊R / h⌋₊ :=
  Nat.le_floor ((le_div_iff₀' hh).2 hn)

/-! ### Balls of the torus -/

/-- The measure `h²#` of a ball of scaled radius `R` is at most `(2R + h)²`. -/
private lemma holder_ball_measure {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (x : Site l) :
    h ^ 2 * ((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ R).card : ℝ) ≤
      (2 * R + h) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊R / h⌋₊ := ⟨_, rfl⟩
  have hhn : h * n ≤ R := by
    rw [hn, ← le_div_iff₀' hh]
    exact Nat.floor_le (div_nonneg hR hh.le)
  have h1 : (univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ R) ⊆
      Packet.latBox (x.1 - (n : ZMod l), x.2 - (n : ZMod l)) (2 * n + 1) (2 * n + 1) := by
    intro z hz
    have h2 : torusDist x z ≤ n := hn ▸ holder_floor hh (mem_filter.1 hz).2
    obtain ⟨i, hi, e1⟩ := holder_arc (le_trans (le_max_left _ _) h2)
    obtain ⟨j, hj, e2⟩ := holder_arc (le_trans (le_max_right _ _) h2)
    exact mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩, Prod.ext e1 e2⟩
  have h2 : (univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ R).card ≤
      (2 * n + 1) * (2 * n + 1) := by
    refine (card_le_card h1).trans (card_image_le.trans_eq ?_)
    rw [card_product, card_range]
  have h3 : ((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ R).card : ℝ) ≤
      (2 * (n : ℝ) + 1) ^ 2 := by
    refine (Nat.cast_le.2 h2).trans_eq ?_
    push_cast
    ring
  have h4 : h * (2 * (n : ℝ) + 1) ≤ 2 * R + h := by
    have : h * (2 * (n : ℝ) + 1) = 2 * (h * n) + h := by ring
    linarith
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg h)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h4 2

/-- A sum of nonnegative terms over a set is at most the sum over sets that cover it. -/
private lemma holder_cover {ι α : Type*} (S : Finset α) (I : Finset ι)
    (B : ι → Finset α) (g : α → ℝ) (hg : ∀ z, 0 ≤ g z) (hS : ∀ z ∈ S, ∃ p ∈ I, z ∈ B p) :
    ∑ z ∈ S, g z ≤ ∑ p ∈ I, ∑ z ∈ B p, g z := by
  classical
  have h1 : ∀ z ∈ S, g z ≤ ∑ p ∈ I, if z ∈ B p then g z else 0 := fun z hz => by
    obtain ⟨p, hp, hzp⟩ := hS z hz
    refine le_trans (by rw [ite_eq_left hzp]) (single_le_sum (fun q _ => ?_) hp)
    split_ifs
    exacts [hg z, le_rfl]
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hg z

/-- The second norm on a ball of scaled radius `R`, from the second norm on squares of scaled side
at most one: the ball lies on at most `(4R + 3)²` squares of side `⌊1/h⌋`. -/
private lemma holder_ball_sq {h t R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hl : 2 ≤ h * l)
    (hR : 0 ≤ R) {f : Site l → ℂ} (hf : LocalL2 h t f) (x : Site l) :
    h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ R, ‖f z‖ ^ 2 ≤ ((4 * R + 3) * t) ^ 2 := by
  have h1h : (1 : ℝ) ≤ 1 / h := (one_le_div hh).2 hh1
  obtain ⟨q, hq⟩ : ∃ q, q = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊R / h⌋₊ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := hq ▸ Nat.le_floor (by exact_mod_cast h1h)
  have hq0 : 0 < q := hq1
  have hqh : (q : ℝ) ≤ 1 / h := hq ▸ Nat.floor_le (by positivity)
  have hqh' : 1 / h < (q : ℝ) + 1 := hq ▸ Nat.lt_floor_add_one _
  have hhq : h * q ≤ 1 := (le_div_iff₀' hh).1 hqh
  have hql : q ≤ l := by
    have : (q : ℝ) ≤ l := hqh.trans ((div_le_iff₀ hh).2 (by linarith))
    exact_mod_cast this
  have hhn : h * n ≤ R := by
    rw [hn, ← le_div_iff₀' hh]
    exact Nat.floor_le (div_nonneg hR hh.le)
  have h2q : 1 ≤ 2 * (h * q) := by
    have h3 : 1 < ((q : ℝ) + 1) * h := (div_lt_iff₀ hh).1 hqh'
    have h4 : h ≤ h * q := le_mul_of_one_le_right hh.le (by exact_mod_cast hq1)
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = (2 * n + 1) / q + 1 := ⟨_, rfl⟩
  have hkq : 2 * n + 1 ≤ k * q := by
    have h3 := Nat.div_add_mod (2 * n + 1) q
    have h4 := Nat.mod_lt (2 * n + 1) hq0
    rw [hk, add_mul, one_mul, mul_comm ((2 * n + 1) / q)]
    omega
  have hk4 : (k : ℝ) ≤ 4 * R + 3 := by
    have e1 : (((2 * n + 1) / q : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) / q := Nat.cast_div_le
    have e2 : ((2 * n + 1 : ℕ) : ℝ) / q ≤ 4 * R + 2 := by
      rw [div_le_iff₀ (by exact_mod_cast hq0)]
      push_cast
      have a1 := mul_le_mul_of_nonneg_left h2q (show (0 : ℝ) ≤ 2 * n + 1 by positivity)
      have a2 := mul_le_mul_of_nonneg_right hhn (show (0 : ℝ) ≤ 4 * q by positivity)
      have a3 := mul_le_mul_of_nonneg_right hh1 (show (0 : ℝ) ≤ 2 * q by positivity)
      linarith
    rw [hk, Nat.cast_add, Nat.cast_one]
    linarith
  have hsq : ∀ i, i < 2 * n + 1 → i / q < k := fun i hi =>
    (Nat.div_lt_iff_lt_mul hq0).2 (by omega)
  have hmod : ∀ (a : ZMod l) (i : ℕ), a + ((i / q * q : ℕ) : ZMod l) + ((i % q : ℕ) : ZMod l) =
      a + (i : ZMod l) := fun a i => by
    rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod']
  have hcov : ∀ z ∈ univ.filter (fun z : Site l => h * (torusDist x z : ℝ) ≤ R),
      ∃ p ∈ range k ×ˢ range k, z ∈ Packet.latBox
        (x.1 - (n : ZMod l) + ((p.1 * q : ℕ) : ZMod l),
          x.2 - (n : ZMod l) + ((p.2 * q : ℕ) : ZMod l)) q q := by
    intro z hz
    have h2 : torusDist x z ≤ n := hn ▸ holder_floor hh (mem_filter.1 hz).2
    obtain ⟨i, hi, e1⟩ := holder_arc (le_trans (le_max_left _ _) h2)
    obtain ⟨j, hj, e2⟩ := holder_arc (le_trans (le_max_right _ _) h2)
    refine ⟨(i / q, j / q), mem_product.2 ⟨mem_range.2 (hsq i hi), mem_range.2 (hsq j hj)⟩,
      mem_image.2 ⟨(i % q, j % q), mem_product.2
        ⟨mem_range.2 (Nat.mod_lt _ hq0), mem_range.2 (Nat.mod_lt _ hq0)⟩, Prod.ext ?_ ?_⟩⟩
    · exact (hmod _ i).trans e1
    · exact (hmod _ j).trans e2
  have hsum := holder_cover _ _ _ (fun z => ‖f z‖ ^ 2) (fun z => sq_nonneg _) hcov
  have h5 : h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ R, ‖f z‖ ^ 2 ≤ (k : ℝ) ^ 2 * t ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg h)).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (t ^ 2) fun p _ => hf _ q hq1 hql hhq).trans_eq ?_
    rw [card_product, card_range, nsmul_eq_mul, Nat.cast_mul, sq (k : ℝ)]
  refine h5.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk4 2) (sq_nonneg _)

/-- The first norm on a ball of scaled radius `R ≥ 1` is at most `21R²t`. -/
private lemma holder_ball_one {h t R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hl : 2 ≤ h * l)
    (hR : 1 ≤ R) (ht : 0 ≤ t) {f : Site l → ℂ} (hf : LocalL2 h t f) (x : Site l) :
    h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ R, ‖f z‖ ≤ 21 * R ^ 2 * t := by
  have h1 := holder_ball_sq hh hh1 hl (R := R) (by linarith) hf x
  have h2 := holder_ball_measure hh (R := R) (by linarith) x
  have h3 := sq_sum_le_card_mul_sum_sq (s := univ.filter fun z : Site l =>
    h * (torusDist x z : ℝ) ≤ R) (f := fun z => ‖f z‖)
  have h4 : (2 * R + h) ^ 2 ≤ (3 * R) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h5 : ((4 * R + 3) * t) ^ 2 ≤ (7 * R * t) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) ht)
      (mul_le_mul_of_nonneg_right (by linarith) ht) 2
  have h6 : (h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ R, ‖f z‖) ^ 2 ≤
      (21 * R ^ 2 * t) ^ 2 := by
    refine (le_of_eq (mul_pow _ _ 2)).trans
      ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
    calc (h ^ 2) ^ 2 * (((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ R).card : ℝ) *
            ∑ z with h * (torusDist x z : ℝ) ≤ R, ‖f z‖ ^ 2)
        = (h ^ 2 * ((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ R).card : ℝ)) *
            (h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ R, ‖f z‖ ^ 2) := by ring
      _ ≤ (3 * R) ^ 2 * (7 * R * t) ^ 2 :=
          mul_le_mul (h2.trans h4) (h1.trans h5)
            (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
      _ = (21 * R ^ 2 * t) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' h6 (mul_nonneg (by positivity) ht)).2

/-- The sum of `e^{−ar(x, ·)}‖f‖` against `h²#` over the torus is at most `336t/a³`, by shells of
scaled width one, §35.2 [sub:compress-3]. -/
private lemma holder_shells {h t a : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hl : 2 ≤ h * l)
    (ha : 0 < a) (ha1 : a ≤ 1) (ht : 0 ≤ t) {f : Site l → ℂ} (hf : LocalL2 h t f) (x : Site l) :
    h ^ 2 * ∑ z, Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖ ≤ 336 * t / a ^ 3 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℕ, φ = fun z => ⌊h * (torusDist x z : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-a) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hqa : q ≤ 1 - a / 2 := by
    have h1 : q * (1 + a) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm] at this
      rwa [hq]
    have h2 : (1 : ℝ) ≤ (1 - a / 2) * (1 + a) := by
      have := mul_le_mul_of_nonneg_left ha1 ha.le
      linear_combination (1 / 2 : ℝ) * this
    exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
  have hshell : ∀ n : ℕ,
      h ^ 2 * ∑ z with φ z = n, Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖ ≤
        42 * t * ((((n + 2).choose 2 : ℕ) : ℝ) * q ^ n) := by
    intro n
    have h1 := holder_ball_one hh hh1 hl (R := (n : ℝ) + 1)
      (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) ht hf x
    have h2 : ∀ z ∈ univ.filter (fun z => φ z = n),
        Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖ ≤ q ^ n * ‖f z‖ := fun z hz => by
      have hz' : φ z = n := (mem_filter.1 hz).2
      have h3 : (n : ℝ) ≤ h * (torusDist x z : ℝ) := by
        rw [← hz', hφ]
        exact Nat.floor_le (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hq, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h3 ha.le
      linarith
    have h3 : univ.filter (fun z => φ z = n) ⊆
        univ.filter (fun z : Site l => h * (torusDist x z : ℝ) ≤ (n : ℝ) + 1) := by
      intro z hz
      have hz' : φ z = n := (mem_filter.1 hz).2
      have h4 := Nat.lt_floor_add_one (h * (torusDist x z : ℝ))
      rw [hφ] at hz'
      dsimp only at hz'
      rw [hz'] at h4
      exact mem_filter.2 ⟨mem_univ _, h4.le⟩
    have h4 : 21 * ((n : ℝ) + 1) ^ 2 ≤ 42 * (((n + 2).choose 2 : ℕ) : ℝ) := by
      rw [Nat.cast_choose_two]
      push_cast
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linear_combination 21 * this
    calc h ^ 2 * ∑ z with φ z = n, Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖
        ≤ h ^ 2 * ∑ z with φ z = n, q ^ n * ‖f z‖ :=
          mul_le_mul_of_nonneg_left (sum_le_sum h2) (sq_nonneg _)
      _ = q ^ n * (h ^ 2 * ∑ z with φ z = n, ‖f z‖) := by rw [← mul_sum]; ring
      _ ≤ q ^ n * (21 * ((n : ℝ) + 1) ^ 2 * t) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (pow_nonneg hq0.le _)
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => norm_nonneg _) (sq_nonneg _)
      _ ≤ q ^ n * (42 * (((n + 2).choose 2 : ℕ) : ℝ) * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 ht) (pow_nonneg hq0.le _)
      _ = 42 * t * ((((n + 2).choose 2 : ℕ) : ℝ) * q ^ n) := by ring
  have hser := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := q)
    (by rw [Real.norm_of_nonneg hq0.le]; linarith)
  have hsum : ∑ n ∈ univ.image φ, (((n + 2).choose 2 : ℕ) : ℝ) * q ^ n ≤ 8 / a ^ 3 := by
    refine (sum_le_hasSum _ (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))
      hser).trans ?_
    have h1 : a / 2 ≤ 1 - q := by linarith
    have h2 : (a / 2) ^ 3 ≤ (1 - q) ^ (2 + 1) := pow_le_pow_left₀ (by positivity) h1 3
    refine (one_div_le_one_div_of_le (by positivity) h2).trans_eq ?_
    field_simp
    ring
  rw [← sum_fiberwise_of_maps_to (t := univ.image φ) (g := φ)
    (fun z _ => mem_image_of_mem _ (mem_univ z)), mul_sum]
  refine (sum_le_sum fun n _ => hshell n).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

omit [NeZero l] in
/-- Cauchy–Schwarz against `h²#` on a set. -/
private lemma holder_cauchy {h s t : ℝ} {f g : Site l → ℂ} (N : Finset (Site l))
    (hg : h ^ 2 * ∑ z ∈ N, ‖g z‖ ^ 2 ≤ s ^ 2) (hf : h ^ 2 * ∑ z ∈ N, ‖f z‖ ^ 2 ≤ t ^ 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : h ^ 2 * ∑ z ∈ N, ‖g z‖ * ‖f z‖ ≤ s * t := by
  have h1 := sum_mul_sq_le_sq_mul_sq N (fun z => ‖g z‖) fun z => ‖f z‖
  have h2 : (h ^ 2 * ∑ z ∈ N, ‖g z‖ * ‖f z‖) ^ 2 ≤ (s * t) ^ 2 := by
    refine (le_of_eq (mul_pow _ _ 2)).trans
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
    calc (h ^ 2) ^ 2 * ((∑ z ∈ N, ‖g z‖ ^ 2) * ∑ z ∈ N, ‖f z‖ ^ 2)
        = (h ^ 2 * ∑ z ∈ N, ‖g z‖ ^ 2) * (h ^ 2 * ∑ z ∈ N, ‖f z‖ ^ 2) := by ring
      _ ≤ s ^ 2 * t ^ 2 := mul_le_mul hg hf
          (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
      _ = (s * t) ^ 2 := (mul_pow _ _ 2).symm
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hs ht)).2

/-! ### The unit-height kernel -/

/-- The decay (23.5) [eq:G44] of the unit-height kernel of the native potential, with powers of
`u`. -/
private lemma holder_decay (κ : ℝ) (hκ : 0 ≤ κ) : ∃ P : ℝ, 1 ≤ P ∧ ∀ (l : ℕ) [NeZero l]
    (u h E : ℝ) (Z : Site l → ℝ), 2 ≤ u → RestartScale l u h E →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z → ∀ x z : Site l,
      ‖unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z x z‖ ≤
        u ^ P * Real.exp (-(u ^ (-P) * (h * (torusDist x z : ℝ)))) := by
  obtain ⟨C, hC, H⟩ := restart_decay
  refine ⟨C * (3 + κ), one_le_mul_of_one_le_of_one_le hC (by linarith), ?_⟩
  intro l _ u h E Z hu hs hZ x z
  have hu0 : 0 < u := by linarith
  have hh := hs.mesh.1
  have hK : 1 ≤ u ^ κ := Real.one_le_rpow (by linarith) hκ
  have hd := (H l u h E (u ^ κ) 1 1 Z (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) hs hK le_rfl
    one_pos le_rfl hZ.full
    (fun _ => by
      rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero, one_mul]
      exact sq_nonneg h)
    fun _ => by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, one_mul]).2 x z
  obtain ⟨c, hc⟩ : ∃ c, c = C * (1 + Real.log u + Real.log (u ^ κ) + Real.log 1 +
    Real.log (1 / 1)) := ⟨_, rfl⟩
  rw [← hc] at hd
  have hlog : 1 ≤ 2 * Real.log u := by
    have h1 := Real.log_le_log two_pos hu
    have h2 := Real.log_two_gt_d9
    linarith
  have hcP : c ≤ Real.log u * (C * (3 + κ)) := by
    rw [hc, Real.log_rpow hu0, div_one, Real.log_one, add_zero, add_zero]
    have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ C by linarith)
    linear_combination this
  have h1 : Real.exp c ≤ u ^ (C * (3 + κ)) := by
    rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 hcP
  have h2 : u ^ (-(C * (3 + κ))) ≤ Real.exp (-c) := by
    rw [Real.rpow_def_of_pos hu0, mul_neg]
    exact Real.exp_le_exp.2 (neg_le_neg hcP)
  refine hd.trans (mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (Real.rpow_nonneg hu0.le _))
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The unit-height kernel of the native potential, §35.2 [sub:compress-3]: `F + K_h` varies by at
most `u^{C₀}√r` for `r ≤ 1/8`; `F` has the second norm at most `u^{C₀}s` on a ball of scaled radius
`s ≥ h`; and `F` decays at the rate `u^{−C₀}`, (23.5) [eq:G44]. -/
theorem unit_kernel (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ)
    (Z : Site l → ℝ), 2 ≤ u → RestartScale l u h E → LocalGood h (u ^ κ) 0 (u ^ κ) Z →
    let F := unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z
    (∀ x x' z : Site l, h * (torusDist x x' : ℝ) ≤ 1 / 8 →
      ‖(F + freeMass l h) x z - (F + freeMass l h) x' z‖ ≤
        u ^ C₀ * √(h * (torusDist x x' : ℝ))) ∧
    (∀ (x : Site l) (s : ℝ), h ≤ s → s ≤ 2 →
      h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ s, ‖F x z‖ ^ 2 ≤ (u ^ C₀ * s) ^ 2) ∧
    ∀ x z : Site l, ‖F x z‖ ≤
      u ^ C₀ * Real.exp (-(u ^ (-C₀) * (h * (torusDist x z : ℝ)))) := by
  obtain ⟨P, hP, HD⟩ := holder_decay κ hκ
  obtain ⟨Cm, hCm, HM⟩ := restart_modulus
  obtain ⟨Cf, hCf, HF⟩ := freeMass_bounds
  obtain ⟨n, hn⟩ := holder_const (8 * (1 + Cm + Cf))
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨P + 3 * κ + 2 + n, by linarith, ?_⟩
  intro l _ u h E Z hu hs hZ F
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh := hs.mesh.1
  have hK : 1 ≤ u ^ κ := Real.one_le_rpow hu1 hκ
  have hbig := hn u hu
  have hmono : ∀ {a c : ℝ}, a ≤ c → u ^ a ≤ u ^ c := fun hac =>
    Real.rpow_le_rpow_of_exponent_le hu1 hac
  have hdec : ∀ x z : Site l,
      ‖F x z‖ ≤ u ^ P * Real.exp (-(u ^ (-P) * (h * (torusDist x z : ℝ)))) :=
    HD l u h E Z hu hs hZ
  have hsize : ∀ x z : Site l, ‖F x z‖ ≤ u ^ P := fun x z => by
    refine (hdec x z).trans (mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) ?_)
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Real.rpow_nonneg hu0.le _) (by positivity)
  -- a number below the constant costs the power `n`
  have habs : ∀ M p : ℝ, M ≤ 8 * (1 + Cm + Cf) → p + n ≤ P + 3 * κ + 2 + n →
      M * u ^ p ≤ u ^ (P + 3 * κ + 2 + n) := fun M p hM hp => by
    refine (mul_le_mul_of_nonneg_right (hM.trans hbig) (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [← Real.rpow_add hu0, add_comm]
    exact hmono hp
  refine ⟨fun x x' z hr => ?_, fun x s hs1 hs2 => ?_, fun x z => ?_⟩
  · have hr0 : 0 ≤ h * (torusDist x x' : ℝ) := by positivity
    rcases le_or_gt (h * (torusDist x x' : ℝ)) (1 / 16) with h16 | h16
    · have hU : UnitHeight h (u ^ κ) 0 (u ^ κ) 1 Z
          (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) :=
        { range := ⟨hK, hK, le_rfl, le_rfl, zero_le_one⟩
          good := hZ
          size := fun _ => by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg h), one_mul]
          height := fun _ => by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] }
      have h1 := (HM l u h E (u ^ κ) 0 (u ^ κ) 1 Z _ hs hU x x' z h16).1
      rw [add_zero] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have h2 : (u ^ κ + 1) ^ 2 ≤ 4 * (u ^ κ) ^ 2 := by
        refine (pow_le_pow_left₀ (by positivity) (show u ^ κ + 1 ≤ 2 * u ^ κ by linarith)
          2).trans_eq ?_
        ring
      have h3 : u ^ (3 * κ + 2) = (u ^ κ) ^ 3 * u ^ 2 := by
        rw [Real.rpow_add hu0, mul_comm 3 κ, ← Real.rpow_mul_natCast hu0.le, Real.rpow_two]
        norm_num
      calc Cm * (u ^ κ * (u ^ κ + 1) ^ 2 * u ^ 2)
          ≤ Cm * (u ^ κ * (4 * (u ^ κ) ^ 2) * u ^ 2) := by gcongr
        _ = (4 * Cm) * u ^ (3 * κ + 2) := by rw [h3]; ring
        _ ≤ u ^ (P + 3 * κ + 2 + n) := habs _ _ (by linarith) (by linarith)
    · have h1 : ∀ w : Site l, ‖(F + freeMass l h) w z‖ ≤ u ^ P + Cf * u := fun w => by
        rw [Matrix.add_apply]
        exact (norm_add_le _ _).trans (add_le_add (hsize w z) (HF l u h E hs w w z).1)
      have h2 : u ≤ u ^ P := by
        have := hmono hP
        rwa [Real.rpow_one] at this
      have h3 : 1 / 4 ≤ √(h * (torusDist x x' : ℝ)) :=
        Real.le_sqrt_of_sq_le (le_trans (by norm_num) h16.le)
      have h4 : ‖(F + freeMass l h) x z - (F + freeMass l h) x' z‖ ≤ (2 * (1 + Cf)) * u ^ P := by
        refine (norm_sub_le _ _).trans ((add_le_add (h1 x) (h1 x')).trans ?_)
        have := mul_le_mul_of_nonneg_left h2 hCf.le
        linarith
      have h5 : (8 * (1 + Cf)) * u ^ P ≤ u ^ (P + 3 * κ + 2 + n) :=
        habs _ _ (by linarith) (by linarith)
      calc ‖(F + freeMass l h) x z - (F + freeMass l h) x' z‖ ≤ (2 * (1 + Cf)) * u ^ P := h4
        _ = (8 * (1 + Cf)) * u ^ P * (1 / 4) := by ring
        _ ≤ u ^ (P + 3 * κ + 2 + n) * √(h * (torusDist x x' : ℝ)) :=
            mul_le_mul h5 h3 (by norm_num) (Real.rpow_nonneg hu0.le _)
  · have hs0 : 0 ≤ s := hh.le.trans hs1
    have h1 := holder_ball_measure hh hs0 x
    have h2 : (2 * s + h) ^ 2 ≤ (3 * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : ∑ z with h * (torusDist x z : ℝ) ≤ s, ‖F x z‖ ^ 2 ≤
        ((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ s).card : ℝ) * (u ^ P) ^ 2 := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hsize x z) 2
    have h4 : 3 * u ^ P ≤ u ^ (P + 3 * κ + 2 + n) := habs _ _ (by linarith) (by linarith)
    calc h ^ 2 * ∑ z with h * (torusDist x z : ℝ) ≤ s, ‖F x z‖ ^ 2
        ≤ h ^ 2 * (((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ s).card : ℝ) *
            (u ^ P) ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (h ^ 2 * ((univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ s).card : ℝ)) *
            (u ^ P) ^ 2 := by ring
      _ ≤ (3 * s) ^ 2 * (u ^ P) ^ 2 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
      _ = (3 * u ^ P * s) ^ 2 := by ring
      _ ≤ (u ^ (P + 3 * κ + 2 + n) * s) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)) hs0)
            (mul_le_mul_of_nonneg_right h4 hs0) 2
  · have h1 : P ≤ P + 3 * κ + 2 + n := by linarith
    refine (hdec x z).trans (mul_le_mul (hmono h1) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))
    exact mul_le_mul_of_nonneg_right (hmono (neg_le_neg h1)) (by positivity)

/-- The first difference of the unit-height kernel away from the source, §35.2 [sub:compress-3]: for
`r = r(x, x′) ≤ 1/8` and `r(x, z) ≥ 3√r` it is at most
`u^{C₀}r^{1/4}exp(−u^{−C₀}r(x, z))`. -/
theorem unit_far (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ)
    (Z : Site l → ℝ), 2 ≤ u → RestartScale l u h E → LocalGood h (u ^ κ) 0 (u ^ κ) Z →
    ∀ x x' z : Site l, h * (torusDist x x' : ℝ) ≤ 1 / 8 →
      3 * √(h * (torusDist x x' : ℝ)) ≤ h * (torusDist x z : ℝ) →
      ‖unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z x z -
          unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z x' z‖ ≤
        u ^ C₀ * (h * (torusDist x x' : ℝ)) ^ (1 / 4 : ℝ) *
          Real.exp (-(u ^ (-C₀) * (h * (torusDist x z : ℝ)))) := by
  obtain ⟨C₁, h1, H1⟩ := unit_kernel κ hκ
  obtain ⟨Cf, hCf, HF⟩ := freeMass_bounds
  obtain ⟨n, hn⟩ := holder_const (3 * (1 + Cf))
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨C₁ + n + 1, by linarith, ?_⟩
  intro l _ u h E Z hu hs hZ x x' z hr hfar
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh := hs.mesh.1
  rcases eq_or_ne x x' with hxx | hxx
  · rw [hxx, sub_self, norm_zero]
    positivity
  obtain ⟨hmod, -, hdec⟩ := H1 l u h E Z hu hs hZ
  obtain ⟨F, hF⟩ : ∃ F, F = unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z := ⟨_, rfl⟩
  rw [← hF] at hmod hdec ⊢
  have hd1 : 1 ≤ torusDist x x' := Nat.one_le_iff_ne_zero.2 fun h0 => hxx (holder_eq h0)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = h * (torusDist x x' : ℝ) := ⟨_, rfl⟩
  obtain ⟨rz, hrz⟩ : ∃ rz : ℝ, rz = h * (torusDist x z : ℝ) := ⟨_, rfl⟩
  have hmodz := hmod x x' z hr
  rw [← hρ] at hr hfar hmodz ⊢
  rw [← hrz] at hfar ⊢
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hh (by exact_mod_cast hd1)
  have hsq : √ρ ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hs0 : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have hs1 : √ρ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hρs : ρ ≤ √ρ := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le
    rwa [mul_one, ← sq, hsq] at this
  have hrz0 : 0 < rz := lt_of_lt_of_le (by positivity) hfar
  have hdz : (0 : ℝ) < torusDist x z := pos_of_mul_pos_right (hrz ▸ hrz0) hh.le
  have hxz : x ≠ z := fun e => by
    have h0 : torusDist x z = 0 := by
      rw [e]
      simp [torusDist, cyclicDist]
    rw [h0, Nat.cast_zero] at hdz
    exact lt_irrefl _ hdz
  have h2d : 2 * torusDist x x' ≤ torusDist x z := by
    have h2 : h * (2 * (torusDist x x' : ℝ)) ≤ h * (torusDist x z : ℝ) := by
      rw [← hrz, mul_left_comm, ← hρ]
      linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hh
  -- the free part
  have hK : ‖freeMass l h x z - freeMass l h x' z‖ ≤ Cf * √ρ := by
    refine ((HF l u h E hs x x' z).2.2 hxz h2d).trans ?_
    have e : Cf * (torusDist x x' : ℝ) / (torusDist x z : ℝ) = Cf * ρ / rz := by
      rw [hρ, hrz]
      field_simp
    rw [e, div_le_iff₀ hrz0]
    have h2 : ρ ≤ √ρ * rz := by
      have h3 := mul_le_mul_of_nonneg_left hfar hs0.le
      have h4 : √ρ * (3 * √ρ) = 3 * ρ := by
        rw [mul_left_comm, ← sq, hsq]
      linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hCf.le
  have hA : ‖F x z - F x' z‖ ≤ (u ^ C₁ + Cf) * √ρ := by
    have e : F x z - F x' z = ((F + freeMass l h) x z - (F + freeMass l h) x' z) -
        (freeMass l h x z - freeMass l h x' z) := by
      simp only [Matrix.add_apply]
      ring
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hmodz hK)
  -- the decay
  obtain ⟨a, ha⟩ : ∃ a, a = u ^ (-C₁) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos hu0 _
  have ha1 : a ≤ 1 := ha ▸ Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have hB : ‖F x z - F x' z‖ ≤ 3 * u ^ C₁ * Real.exp (-(a * rz)) := by
    have e1 : ‖F x z‖ ≤ u ^ C₁ * Real.exp (-(a * rz)) := by
      rw [ha, hrz]
      exact hdec x z
    have e2 : ‖F x' z‖ ≤ u ^ C₁ * (2 * Real.exp (-(a * rz))) := by
      have e3 := hdec x' z
      rw [← ha] at e3
      refine e3.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _))
      have htri : torusDist x z ≤ torusDist x x' + torusDist x' z :=
        Anderson2D.Return.transferSquares_torusDist_triangle x x' z
      have e4 : rz - 1 / 8 ≤ h * (torusDist x' z : ℝ) := by
        have e5 : (torusDist x z : ℝ) ≤ torusDist x x' + torusDist x' z := by
          exact_mod_cast htri
        have e6 := mul_le_mul_of_nonneg_left e5 hh.le
        rw [mul_add, ← hρ, ← hrz] at e6
        linarith
      have e7 : Real.exp (1 / 8) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]
        have := Real.log_two_gt_d9
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right e7 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e8 := mul_le_mul_of_nonneg_left e4 ha0.le
      linarith
    refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans_eq ?_)
    ring
  -- the two bounds together
  obtain ⟨c, hc⟩ : ∃ c, c = u ^ (-(C₁ + n + 1)) := ⟨_, rfl⟩
  rw [← hc]
  have hc2 : 2 * c ≤ a := by
    have h2 : u ^ (-(C₁ + n + 1)) * u ^ ((n : ℝ) + 1) = u ^ (-C₁) := by
      rw [← Real.rpow_add hu0]
      exact congrArg (u ^ ·) (by ring)
    have h3 : 2 ≤ u ^ ((n : ℝ) + 1) := by
      refine hu.trans ?_
      have := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ n + 1 by linarith)
      rwa [Real.rpow_one] at this
    rw [ha, hc, ← h2, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hu0.le _)
  have hAB : (u ^ C₁ + Cf) * (3 * u ^ C₁) ≤ (u ^ (C₁ + n + 1)) ^ 2 := by
    have h2 : 1 ≤ u ^ C₁ := Real.one_le_rpow hu1 (by linarith)
    have h3 : u ^ C₁ + Cf ≤ (1 + Cf) * u ^ C₁ := by
      have := mul_le_mul_of_nonneg_left h2 hCf.le
      linarith
    have h4 : u ^ (n : ℝ) * (u ^ C₁) ^ 2 ≤ (u ^ (C₁ + n + 1)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      push_cast
      linarith
    calc (u ^ C₁ + Cf) * (3 * u ^ C₁) ≤ ((1 + Cf) * u ^ C₁) * (3 * u ^ C₁) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (3 * (1 + Cf)) * (u ^ C₁) ^ 2 := by ring
      _ ≤ u ^ (n : ℝ) * (u ^ C₁) ^ 2 := mul_le_mul_of_nonneg_right (hn u hu) (sq_nonneg _)
      _ ≤ _ := h4
  have hquarter : (ρ ^ (1 / 4 : ℝ)) ^ 2 = √ρ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hρ0.le]
    norm_num
  have hsquare : ‖F x z - F x' z‖ ^ 2 ≤
      (u ^ (C₁ + n + 1) * ρ ^ (1 / 4 : ℝ) * Real.exp (-(c * rz))) ^ 2 := by
    have h2 : Real.exp (-(a * rz)) ≤ Real.exp (-(c * rz)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hc2 hrz0.le
      push_cast
      linarith
    calc ‖F x z - F x' z‖ ^ 2
        ≤ ((u ^ C₁ + Cf) * √ρ) * (3 * u ^ C₁ * Real.exp (-(a * rz))) := by
          rw [sq]
          exact mul_le_mul hA hB (norm_nonneg _) (le_trans (norm_nonneg _) hA)
      _ = ((u ^ C₁ + Cf) * (3 * u ^ C₁)) * √ρ * Real.exp (-(a * rz)) := by ring
      _ ≤ (u ^ (C₁ + n + 1)) ^ 2 * √ρ * Real.exp (-(c * rz)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hAB hs0.le) h2 (Real.exp_pos _).le
            (mul_nonneg (sq_nonneg _) hs0.le)
      _ = _ := by rw [← hquarter]; ring
  exact (abs_le_of_sq_le_sq' hsquare (by positivity)).2

/-! ### The kernel at the state -/

/-- (35.8) [eq:I9]: `G + K_h` varies by at most `e^{C₀b}r^{1/4}` for `r = r(x, x′) ≤ 1/8`, in either
variable. The constant depends on the power `κ` only. -/
theorem jump_holder (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (m : ℕ)
    (u h E r b : ℝ) (Z₁ Z₂ : Site l → ℝ) (nl : ℕ) (cg : Fin nl → Spatial.CellGrid l)
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l),
    JumpIn κ m u h E r b Z₁ Z₂ cg B d →
    ∀ x x' y : Site l, h * (torusDist x x' : ℝ) ≤ 1 / 8 →
      ‖(d.G + freeMass l h) x y - (d.G + freeMass l h) x' y‖ ≤
          Real.exp (C₀ * b) * (h * (torusDist x x' : ℝ)) ^ (1 / 4 : ℝ) ∧
        ‖(d.G + freeMass l h) y x - (d.G + freeMass l h) y x'‖ ≤
          Real.exp (C₀ * b) * (h * (torusDist x x' : ℝ)) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, h1, H1⟩ := unit_kernel κ hκ
  obtain ⟨C₂, h2, H2⟩ := column_local κ hκ
  obtain ⟨C₃, h3, H3⟩ := unit_far κ hκ
  have hM1 : C₁ ≤ max C₁ (4 * C₃) := le_max_left _ _
  have hM3 : 4 * C₃ ≤ max C₁ (4 * C₃) := le_max_right _ _
  refine ⟨max C₁ (4 * C₃) + C₂ + 9, by linarith, ?_⟩
  intro l _ m u h E r b Z₁ Z₂ nl cg B d HI x x' y hr
  obtain ⟨hu, -, hb, hlogu⟩ := HI.range
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh := HI.scale.mesh.1
  have hsym : ∀ w, (d.G + freeMass l h) y w = (d.G + freeMass l h) w y := fun w => by
    rw [Matrix.add_apply, Matrix.add_apply, (jumpIn_basic HI).2.2.2.2.2.2.1 y w,
      (freeMass_kernel (l := l) hh).2.2.2 y w]
  have key : ‖(d.G + freeMass l h) x y - (d.G + freeMass l h) x' y‖ ≤
      Real.exp ((max C₁ (4 * C₃) + C₂ + 9) * b) *
        (h * (torusDist x x' : ℝ)) ^ (1 / 4 : ℝ) := by
    rcases eq_or_ne x x' with hxx | hxx
    · rw [hxx, sub_self, norm_zero]
      positivity
    have hd1 : 1 ≤ torusDist x x' := Nat.one_le_iff_ne_zero.2 fun h0 => hxx (holder_eq h0)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = h * (torusDist x x' : ℝ) := ⟨_, rfl⟩
    have hρh : h ≤ ρ := hρ ▸ le_mul_of_one_le_right hh.le (by exact_mod_cast hd1)
    have hρ0 : 0 < ρ := hh.trans_le hρh
    have hρ8 : ρ ≤ 1 / 8 := hρ ▸ hr
    have hsq : √ρ ^ 2 = ρ := Real.sq_sqrt hρ0.le
    have hs0 : 0 < √ρ := Real.sqrt_pos.2 hρ0
    have hs8 : √ρ ≤ 3 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hρs : ρ ≤ √ρ := by
      have := mul_le_mul_of_nonneg_left (show √ρ ≤ 1 by linarith) hs0.le
      rwa [mul_one, ← sq, hsq] at this
    have hsquart : √ρ ≤ ρ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hρ0 (by linarith) (by norm_num)
    -- the column and the unit-height kernel
    obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (C₂ * b) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := ht ▸ (Real.exp_pos _).le
    have ht1 : 1 ≤ t := ht ▸ Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = fun z => jumpCol h Z₂ B d z y := ⟨_, rfl⟩
    have hfL : LocalL2 h t f := by
      rw [ht, hf]
      exact H2 l m u h E r b Z₁ Z₂ nl cg B d HI y
    obtain ⟨F, hF⟩ : ∃ F, F = unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z₁ := ⟨_, rfl⟩
    obtain ⟨hmod, hsec, -⟩ := H1 l u h E Z₁ hu HI.scale HI.native
    rw [← hF] at hmod hsec
    have hfar : ∀ z, 3 * √ρ ≤ h * (torusDist x z : ℝ) → ‖F x z - F x' z‖ ≤
        u ^ C₃ * ρ ^ (1 / 4 : ℝ) * Real.exp (-(u ^ (-C₃) * (h * (torusDist x z : ℝ)))) := by
      intro z hz
      rw [hF, hρ]
      exact H3 l u h E Z₁ hu HI.scale HI.native x x' z hr (hρ ▸ hz)
    have hid : (d.G + freeMass l h) x y - (d.G + freeMass l h) x' y =
        ((F + freeMass l h) x y - (F + freeMass l h) x' y) -
          ((h ^ 2 : ℝ) : ℂ) * ∑ z, (F x z - F x' z) * f z := by
      have e1 := column_resolvent HI hκ x y
      have e2 := column_resolvent HI hκ x' y
      rw [← hF] at e1 e2
      simp only [Matrix.add_apply, hf]
      rw [e1, e2]
      simp only [sub_mul, sum_sub_distrib]
      ring
    have hfirst : ‖(F + freeMass l h) x y - (F + freeMass l h) x' y‖ ≤ u ^ C₁ * √ρ := by
      rw [hρ]
      exact hmod x x' y hr
    obtain ⟨N, hN⟩ : ∃ N : Finset (Site l),
        N = univ.filter fun z => h * (torusDist x z : ℝ) < 3 * √ρ := ⟨_, rfl⟩
    -- the near part, from either of the two points
    have hfN : h ^ 2 * ∑ z ∈ N, ‖f z‖ ^ 2 ≤ (11 * t) ^ 2 := by
      have e1 := holder_ball_sq hh HI.scale.mesh.2 HI.scale.side (R := 2) (by norm_num) hfL x
      have e2 : N ⊆ univ.filter fun z => h * (torusDist x z : ℝ) ≤ 2 := by
        intro z hz
        rw [hN, mem_filter] at hz
        exact mem_filter.2 ⟨mem_univ _, by linarith [hz.2]⟩
      refine le_trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg e2 fun _ _ _ => sq_nonneg _) (sq_nonneg _)) ?_
      refine e1.trans_eq ?_
      norm_num
    have hnear : ∀ w : Site l, (∀ z ∈ N, h * (torusDist w z : ℝ) ≤ 4 * √ρ) →
        h ^ 2 * ∑ z ∈ N, ‖F w z‖ * ‖f z‖ ≤ 44 * (u ^ C₁ * t * √ρ) := by
      intro w hw
      have e1 := hsec w (4 * √ρ) (by linarith) (by linarith)
      have e2 : h ^ 2 * ∑ z ∈ N, ‖F w z‖ ^ 2 ≤ (u ^ C₁ * (4 * √ρ)) ^ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => sq_nonneg _)
          (sq_nonneg _)) e1
        exact mem_filter.2 ⟨mem_univ _, hw z hz⟩
      refine (holder_cauchy (g := fun z => F w z) (f := f) N e2 hfN
        (mul_nonneg (Real.rpow_nonneg hu0.le _) (by positivity)) (by positivity)).trans_eq ?_
      ring
    have hnx : h ^ 2 * ∑ z ∈ N, ‖F x z‖ * ‖f z‖ ≤ 44 * (u ^ C₁ * t * √ρ) :=
      hnear x fun z hz => by
        rw [hN, mem_filter] at hz
        linarith [hz.2]
    have hnx' : h ^ 2 * ∑ z ∈ N, ‖F x' z‖ * ‖f z‖ ≤ 44 * (u ^ C₁ * t * √ρ) :=
      hnear x' fun z hz => by
        rw [hN, mem_filter] at hz
        have e1 : torusDist x' z ≤ torusDist x' x + torusDist x z :=
          Anderson2D.Return.transferSquares_torusDist_triangle x' x z
        have e2 : torusDist x' x = torusDist x x' :=
          Anderson2D.Return.transferSquares_torusDist_comm x' x
        have e3 : (torusDist x' z : ℝ) ≤ torusDist x x' + torusDist x z := by
          exact_mod_cast e2 ▸ e1
        have e4 := mul_le_mul_of_nonneg_left e3 hh.le
        rw [mul_add, ← hρ] at e4
        linarith [hz.2]
    have hnearsum : h ^ 2 * ∑ z ∈ N, ‖F x z - F x' z‖ * ‖f z‖ ≤
        88 * (u ^ C₁ * t * √ρ) := by
      have e1 : ∑ z ∈ N, ‖F x z - F x' z‖ * ‖f z‖ ≤
          (∑ z ∈ N, ‖F x z‖ * ‖f z‖) + (∑ z ∈ N, ‖F x' z‖ * ‖f z‖) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_left e1 (sq_nonneg _)).trans ?_
      rw [mul_add]
      linarith
    -- the far part
    obtain ⟨a, ha⟩ : ∃ a, a = u ^ (-C₃) := ⟨_, rfl⟩
    have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos hu0 _
    have ha1 : a ≤ 1 := ha ▸ Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    have hfarsum : h ^ 2 * ∑ z with z ∉ N, ‖F x z - F x' z‖ * ‖f z‖ ≤
        336 * (u ^ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ)) := by
      have e1 : ∑ z with z ∉ N, ‖F x z - F x' z‖ * ‖f z‖ ≤
          u ^ C₃ * ρ ^ (1 / 4 : ℝ) *
            ∑ z, Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖ := by
        rw [mul_sum]
        refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun z _ _ => ?_)
        · rw [mem_filter, hN, mem_filter] at hz
          have e2 : 3 * √ρ ≤ h * (torusDist x z : ℝ) :=
            not_lt.1 fun hlt => hz.2 ⟨mem_univ _, hlt⟩
          rw [← mul_assoc, ha]
          exact mul_le_mul_of_nonneg_right (hfar z e2) (norm_nonneg _)
        · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
            (Real.rpow_nonneg hρ0.le _)) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      have e3 := holder_shells hh HI.scale.mesh.2 HI.scale.side ha0 ha1 ht0 hfL x
      have e4 : u ^ C₃ * (336 * t / a ^ 3) = 336 * (u ^ (4 * C₃) * t) := by
        have e5 : u ^ (4 * C₃) = u ^ C₃ * (u ^ C₃) ^ 3 := by
          rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
          refine congrArg (u ^ ·) ?_
          push_cast
          ring
        rw [e5, ha, Real.rpow_neg hu0.le, inv_pow, div_inv_eq_mul]
        ring
      refine (mul_le_mul_of_nonneg_left e1 (sq_nonneg _)).trans ?_
      calc h ^ 2 * (u ^ C₃ * ρ ^ (1 / 4 : ℝ) *
              ∑ z, Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖)
          = u ^ C₃ * ρ ^ (1 / 4 : ℝ) *
              (h ^ 2 * ∑ z, Real.exp (-(a * (h * (torusDist x z : ℝ)))) * ‖f z‖) := by ring
        _ ≤ u ^ C₃ * ρ ^ (1 / 4 : ℝ) * (336 * t / a ^ 3) :=
            mul_le_mul_of_nonneg_left e3 (mul_nonneg (Real.rpow_nonneg hu0.le _)
              (Real.rpow_nonneg hρ0.le _))
        _ = u ^ C₃ * (336 * t / a ^ 3) * ρ ^ (1 / 4 : ℝ) := by ring
        _ = 336 * (u ^ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ)) := by rw [e4]; ring
    -- the sum of the three parts
    have htotal : ‖(d.G + freeMass l h) x y - (d.G + freeMass l h) x' y‖ ≤
        u ^ C₁ * √ρ + (88 * (u ^ C₁ * t * √ρ) +
          336 * (u ^ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ))) := by
      have e1 : ‖((h ^ 2 : ℝ) : ℂ) * ∑ z, (F x z - F x' z) * f z‖ ≤
          h ^ 2 * ∑ z, ‖F x z - F x' z‖ * ‖f z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h)]
        refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun z _ => ?_) (sq_nonneg _)
        rw [norm_mul]
      have e2 : ∑ z, ‖F x z - F x' z‖ * ‖f z‖ =
          (∑ z ∈ N, ‖F x z - F x' z‖ * ‖f z‖) +
            (∑ z with z ∉ N, ‖F x z - F x' z‖ * ‖f z‖) := by
        rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ N), filter_univ_mem]
      rw [hid]
      refine (norm_sub_le _ _).trans (add_le_add hfirst (e1.trans ?_))
      rw [e2, mul_add]
      exact add_le_add hnearsum hfarsum
    -- the constant
    have hupow : u ^ max C₁ (4 * C₃) ≤ Real.exp (max C₁ (4 * C₃) * b) := by
      rw [Real.rpow_def_of_pos hu0, mul_comm (max C₁ (4 * C₃))]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlogu (by linarith))
    have hnum : (425 : ℝ) ≤ Real.exp (9 * b) := by
      have e1 : (2 : ℝ) ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
      have e2 := pow_le_pow_left₀ (by norm_num) e1 9
      rw [← Real.exp_natCast_mul] at e2
      exact le_trans (by norm_num) e2
    have hexp : Real.exp ((max C₁ (4 * C₃) + C₂ + 9) * b) =
        Real.exp (9 * b) * Real.exp (max C₁ (4 * C₃) * b) * t := by
      rw [ht, ← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [← hρ]
    refine htotal.trans ?_
    have hq0 : 0 ≤ ρ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hρ0.le _
    have hM0 : 0 ≤ u ^ max C₁ (4 * C₃) := Real.rpow_nonneg hu0.le _
    have hu1M : u ^ C₁ ≤ u ^ max C₁ (4 * C₃) := Real.rpow_le_rpow_of_exponent_le hu1 hM1
    have hu3M : u ^ (4 * C₃) ≤ u ^ max C₁ (4 * C₃) := Real.rpow_le_rpow_of_exponent_le hu1 hM3
    have p1 : u ^ C₁ * √ρ ≤ u ^ max C₁ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ) :=
      mul_le_mul (hu1M.trans (le_mul_of_one_le_right hM0 ht1)) hsquart hs0.le
        (mul_nonneg hM0 ht0)
    have p2 : u ^ C₁ * t * √ρ ≤ u ^ max C₁ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hu1M ht0) hsquart hs0.le (mul_nonneg hM0 ht0)
    have p3 : u ^ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ) ≤
        u ^ max C₁ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu3M ht0) hq0
    calc u ^ C₁ * √ρ + (88 * (u ^ C₁ * t * √ρ) + 336 * (u ^ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ)))
        ≤ 425 * (u ^ max C₁ (4 * C₃) * t * ρ ^ (1 / 4 : ℝ)) := by linarith
      _ ≤ Real.exp (9 * b) * (Real.exp (max C₁ (4 * C₃) * b) * t * ρ ^ (1 / 4 : ℝ)) :=
          mul_le_mul hnum (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hupow ht0) hq0)
            (mul_nonneg (mul_nonneg hM0 ht0) hq0) (Real.exp_pos _).le
      _ = _ := by rw [hexp]; ring
  exact ⟨key, by rw [hsym x, hsym x']; exact key⟩

end AndersonEdge
