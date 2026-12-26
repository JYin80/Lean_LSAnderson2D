module

public import AndersonEdge.Native.Pert

/-!
# The difference of two near rows

§24.1 [sub:native-legs-1]: the comparison (24.5) [eq:G36] of the rows of two sites at scaled
distance at most `3√δ`, for distant and for arbitrary columns.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- A point at cyclic distance at most `n` from `a` lies in the window of `2n + 1` points that
starts at `a − n`. -/
private lemma row_window {a b : ZMod l} {n : ℕ} (h : cyclicDist a b ≤ n) :
    ∃ i < 2 * n + 1, a - (n : ZMod l) + (i : ZMod l) = b := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨n - (a - b).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring
  · refine ⟨n + (b - a).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

/-- The sites at distance at most `n` from `x` lie in the square of side `2n + 1` about `x`. -/
private lemma row_box {x a : Site l} {n : ℕ} (h : torusDist x a ≤ n) :
    a ∈ Packet.latBox (x - ((n : ZMod l), (n : ZMod l))) (2 * n + 1) (2 * n + 1) := by
  obtain ⟨i, hi, ei⟩ := row_window ((le_max_left _ _).trans h)
  obtain ⟨j, hj, ej⟩ := row_window ((le_max_right _ _).trans h)
  unfold Packet.latBox
  exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
    Finset.mem_range.2 hj⟩, Prod.ext ei ej⟩

omit [NeZero l] in
/-- An entry of `VG` is at most the row of `V` times the maximum of the column of `G`. -/
private lemma row_mul {n : Type*} [Fintype n] (V G : Matrix n n ℂ) {g : ℝ} (a y : n)
    (hg : ∀ c, ‖G c y‖ ≤ g) : ‖(V * G) a y‖ ≤ (∑ c, ‖V a c‖) * g := by
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg c) (norm_nonneg _)

/-- The identity before (24.5) [eq:G36]: if `G = G⁰ − G⁰(W + D)G` and `b` is the only possible point
in the set `S`, the difference of two rows of `G` is that of `G⁰`, minus the term of `b`, minus the
part outside `S` and the part of `W` in `S`. -/
private lemma row_split {n : Type*} [Fintype n] [DecidableEq n] {G G₀ W : Matrix n n ℂ} {D : n → ℂ}
    (hG : G = G₀ - G₀ * (W + diagonal D) * G) (x x' y b : n) (S : Finset n) (hb : b ∈ S)
    (hD : ∀ a ∈ S, D a ≠ 0 → a = b) :
    G x y - G x' y - (G₀ x y - G₀ x' y) + D b * (G₀ x b - G₀ x' b) * G b y =
      -(∑ a ∈ Sᶜ, (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y) -
        ∑ a ∈ S, (G₀ x a - G₀ x' a) * (W * G) a y := by
  have e : ∀ x, G x y = G₀ x y - ∑ a, G₀ x a * ((W + diagonal D) * G) a y := fun x => by
    have h := congrFun (congrFun hG x) y
    rwa [mul_assoc, Matrix.sub_apply, Matrix.mul_apply] at h
  have hS : ∑ a ∈ S, (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y =
      (∑ a ∈ S, (G₀ x a - G₀ x' a) * (W * G) a y) + D b * (G₀ x b - G₀ x' b) * G b y := by
    have h1 : ∑ a ∈ S, (G₀ x a - G₀ x' a) * (D a * G a y) =
        (G₀ x b - G₀ x' b) * (D b * G b y) :=
      Finset.sum_eq_single_of_mem b hb fun a ha hab => by
        have h0 : D a = 0 := by
          by_contra h
          exact hab (hD a ha h)
        rw [h0, zero_mul, mul_zero]
    rw [show D b * (G₀ x b - G₀ x' b) * G b y = (G₀ x b - G₀ x' b) * (D b * G b y) by ring, ← h1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_mul, Matrix.add_apply, Matrix.diagonal_mul]
    ring
  have hT := Finset.sum_add_sum_compl S fun a => (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y
  have hd : ∑ a, (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y =
      (∑ a, G₀ x a * ((W + diagonal D) * G) a y) -
        ∑ a, G₀ x' a * ((W + diagonal D) * G) a y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => sub_mul _ _ _
  rw [e x, e x']
  linear_combination hT - hS + hd

/-- The bound of the two parts of the identity before (24.5) [eq:G36]: `M` bounds the difference of
`G⁰` outside `S`, `K` inside, `g` bounds the column of `G`, `A₁` is the total mass of `W + D` and
`A₂` the mass of the rows of `W` in `S`. -/
private lemma row_bound {n : Type*} [Fintype n] [DecidableEq n] {G G₀ W : Matrix n n ℂ} {D : n → ℂ}
    (hG : G = G₀ - G₀ * (W + diagonal D) * G) (x x' y b : n) (S : Finset n) (hb : b ∈ S)
    (hD : ∀ a ∈ S, D a ≠ 0 → a = b) {M K g A₁ A₂ : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hg0 : 0 ≤ g)
    (hM : ∀ a ∉ S, ‖G₀ x a - G₀ x' a‖ ≤ M) (hK : ∀ a ∈ S, ‖G₀ x a - G₀ x' a‖ ≤ K)
    (hg : ∀ c, ‖G c y‖ ≤ g) (hA₁ : ∑ a, ∑ c, ‖(W + diagonal D) a c‖ ≤ A₁)
    (hA₂ : ∑ a ∈ S, ∑ c, ‖W a c‖ ≤ A₂) :
    ‖G x y - G x' y - (G₀ x y - G₀ x' y) + D b * (G₀ x b - G₀ x' b) * G b y‖ ≤
      M * (A₁ * g) + K * (A₂ * g) := by
  have part : ∀ (V : Matrix n n ℂ) (R : Finset n) {N A : ℝ}, 0 ≤ N →
      (∀ a ∈ R, ‖G₀ x a - G₀ x' a‖ ≤ N) → ∑ a ∈ R, ∑ c, ‖V a c‖ ≤ A →
      ‖∑ a ∈ R, (G₀ x a - G₀ x' a) * (V * G) a y‖ ≤ N * (A * g) := by
    intro V R N A hN hR hA
    calc ‖∑ a ∈ R, (G₀ x a - G₀ x' a) * (V * G) a y‖
        ≤ ∑ a ∈ R, N * ((∑ c, ‖V a c‖) * g) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          rw [norm_mul]
          exact mul_le_mul (hR a ha) (row_mul V G a y hg) (norm_nonneg _) hN
      _ = N * ((∑ a ∈ R, ∑ c, ‖V a c‖) * g) := by rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ N * (A * g) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hg0) hN
  rw [row_split hG x x' y b S hb hD]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add (part _ _ hM0 (fun a ha => hM a (Finset.mem_compl.1 ha)) ?_)
    (part _ _ hK0 hK hA₂)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hA₁

/-- The powers of `δ` in (24.5) [eq:G36] through `r = δ^{1/4}`: `√δ = r²`, `r ≤ δ^{1/8}`, `h ≤ r`
and `r ≤ e^{−T/4} ≤ 1/20`. -/
private lemma row_delta {B T h δ : ℝ} (hB : 1 ≤ B) (hT : 16 ≤ T) (hδ : δ = labSpace B T)
    (hh : h ≤ δ ^ 2) : ∃ r : ℝ, r = δ ^ (1 / 4 : ℝ) ∧ 0 < r ∧ r ≤ 1 / 20 ∧ Real.sqrt δ = r ^ 2 ∧
      r ≤ δ ^ (1 / 8 : ℝ) ∧ h ≤ r := by
  have hδ0 : 0 < δ := hδ ▸ Real.exp_pos _
  have hBT : T ≤ B * T := le_mul_of_one_le_left (by linarith) hB
  have hδ1 : δ ≤ 1 := by
    rw [hδ, labSpace, Real.exp_le_one_iff]
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = δ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hδ0 _
  have hr4 : r ^ 4 = δ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    norm_num
  have hr20 : r ≤ 1 / 20 := by
    have e : r = Real.exp (-(B * T) / 4) := by
      rw [hr, hδ, labSpace, ← Real.exp_mul]
      ring_nf
    have h1 : r ≤ (Real.exp 4)⁻¹ := by
      rw [e, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : (20 : ℝ) ≤ Real.exp 4 := by
      have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h3]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
      norm_num
    rw [one_div]
    exact h1.trans (inv_anti₀ (by norm_num) h2)
  refine ⟨r, hr, hr0, hr20, ?_, hr ▸ Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num), ?_⟩
  · rw [← hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  · calc h ≤ δ ^ 2 := hh
      _ = r ^ 8 := by rw [← hr4]; ring
      _ ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)

/-- The inputs of (24.5) [eq:G36] for the native kernel: for `h|x − x'| ≤ 3√δ` the difference of the
rows of `G⁰` is at most `e^{T/4}δ^{1/4}/3` at distance at least `2δ^{1/4}` from `x`, and at most
`e^{T/4}/18` everywhere. -/
private lemma row_native (κ : ℝ) (hκ : 0 ≤ κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T r : ℝ) (Z : Site l → ℝ), NatScale ε l u h E T →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z → 16 ≤ T ∧ (0 < r → r ≤ 1 / 20 → ∀ x x' : Site l,
      h * torusDist x x' ≤ 3 * r ^ 2 →
        (∀ z, 2 * r ≤ h * torusDist x z →
          ‖natG0 h E Z x z - natG0 h E Z x' z‖ ≤ Real.exp (T / 4) * r / 3) ∧
        ∀ z, ‖natG0 h E Z x z - natG0 h E Z x' z‖ ≤ Real.exp (T / 4) / 18) := by
  obtain ⟨C₁, hC₁, H₁⟩ := restart_modulus_entry
  obtain ⟨C₀, ε₀, hC₀, hε₀, H₀⟩ := natG0_decay κ hκ
  obtain ⟨q, hq⟩ : ∃ q, q = 16 + 24 * C₁ + 4 * (3 * κ + 3) + 4 * (C₀ + 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hε : 0 < min ε₀ (1 / q) := lt_min hε₀ (one_div_pos.2 hq0)
  refine ⟨_, hε, fun l _ u h E T r Z hs hZ => ?_⟩
  have hqu : q ≤ u := by
    have h1 := one_div_le_one_div_of_le hε (min_le_right ε₀ (1 / q))
    rw [one_div_one_div] at h1
    exact h1.trans hs.large
  have hu16 : 16 ≤ u := by linarith [mul_pos (show (0 : ℝ) < 24 by norm_num) hC₁]
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hT0 : 0 ≤ T := (pos_of_mul_pos_right (zero_lt_one.trans_le (hΛ.trans hs.log_small)) hε.le).le
  have hqT : q * Real.log u ≤ T := by
    have h1 := hs.log_small.trans (mul_le_mul_of_nonneg_right (min_le_right ε₀ (1 / q)) hT0)
    rwa [one_div_mul_eq_div, le_div_iff₀' hq0] at h1
  have hpow : ∀ p : ℝ, 4 * p ≤ q → u ^ p ≤ Real.exp (T / 4) := fun p hp => by
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hp (zero_le_one.trans hΛ)
    linarith
  have hT16 : 16 ≤ T := by
    have h1 := mul_le_mul_of_nonneg_left hΛ hq0.le
    have h2 : 0 ≤ 24 * C₁ := by positivity
    linarith
  refine ⟨hT16, fun hr0 hr20 x x' hd => ?_⟩
  have hh := hs.base.mesh.1
  have hκ1 : 1 ≤ u ^ κ := Real.one_le_rpow hu1 hκ
  have e3 : u ^ (3 * κ + 3) = (u ^ κ) ^ 3 * u ^ 3 := by
    rw [Real.rpow_add hu0, ← Real.rpow_natCast (u ^ κ) 3, ← Real.rpow_mul hu0.le,
      ← Real.rpow_natCast u 3]
    push_cast
    ring_nf
  have e2 : u ^ (C₀ + 2) = u ^ C₀ * u ^ 2 := by
    rw [Real.rpow_add hu0, ← Real.rpow_natCast u 2]
    norm_num
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · have hU : UnitHeight h (u ^ κ) 0 (u ^ κ) 1 Z fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I := by
      refine ⟨⟨hκ1, hκ1, le_rfl, le_rfl, zero_le_one⟩, hZ, fun _ => ?_, fun _ => ?_⟩
      · rw [norm_mul, Complex.norm_I, mul_one, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg h)]
      · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have hsq : Real.sqrt (h * torusDist x x' + 0) ≤ 2 * r := by
      rw [add_zero]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      linarith [sq_nonneg r, mul_pow 2 r 2]
    have h16 : h * torusDist x x' ≤ 1 / 16 := by
      have := pow_le_pow_left₀ hr0.le hr20 2
      linarith
    have h1 := (H₁ l u h E (u ^ κ) 0 (u ^ κ) 1 Z _ hs.base hU x x' h16).2 z (hsq.trans hz)
    unfold natG0
    refine h1.trans ?_
    obtain ⟨v, hv⟩ : ∃ v, v = u ^ κ := ⟨_, rfl⟩
    have h2 := hpow (3 * κ + 3) (by rw [hq]; linarith)
    rw [e3] at h2
    rw [← hv] at h2 hκ1 ⊢
    have hv0 : 0 ≤ v := zero_le_one.trans hκ1
    have h3 : v * (v + 1) ^ 2 * u ^ 2 ≤ 4 * (v ^ 3 * u ^ 2) := by
      have : (v + 1) ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc v * (v + 1) ^ 2 * u ^ 2 ≤ v * (2 * v) ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hv0) (sq_nonneg u)
        _ = 4 * (v ^ 3 * u ^ 2) := by ring
    have h4 : 24 * C₁ ≤ u := by linarith
    calc C₁ * (v * (v + 1) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + 0)
        ≤ C₁ * (4 * (v ^ 3 * u ^ 2)) * (2 * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hC₁.le) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 24 * C₁ * (v ^ 3 * u ^ 2) * (r / 3) := by ring
      _ ≤ u * (v ^ 3 * u ^ 2) * (r / 3) := by gcongr
      _ = v ^ 3 * u ^ 3 * (r / 3) := by ring
      _ ≤ Real.exp (T / 4) * (r / 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Real.exp (T / 4) * r / 3 := by ring
  · have hb : ∀ a, ‖natG0 h E Z a z‖ ≤ u ^ C₀ := fun a => by
      refine (H₀ l u h E T Z (hs.mono hε (min_le_left _ _) hT0) hZ a z).trans ?_
      refine mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (mul_nonneg hh.le (Nat.cast_nonneg _)))
    have h2 := hpow (C₀ + 2) (by rw [hq]; linarith)
    rw [e2] at h2
    have h3 : u ^ C₀ * 36 ≤ u ^ C₀ * u ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
      have := pow_le_pow_left₀ (by norm_num) hu16 2
      linarith
    have h4 := norm_sub_le (natG0 h E Z x z) (natG0 h E Z x' z)
    linarith [hb x, hb x']

/-- The rows of `W` in the scaled ball of radius `4r` have mass at most `9e^{2T}r`. -/
private lemma row_ball {T h r : ℝ} {W : Matrix (Site l) (Site l) ℂ} (hh : 0 < h) (hr : h ≤ r)
    (hr20 : r ≤ 1 / 20) (hl : 2 ≤ h * l)
    (hW : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ y ∈ Packet.latBox x m m, ∑ z, ‖W y z‖ ≤ Real.exp (2 * T) * (h * m)) (x : Site l) :
    ∑ a with h * torusDist x a ≤ 4 * r, ∑ c, ‖W a c‖ ≤ Real.exp (2 * T) * (9 * r) := by
  have hr0 : 0 < r := hh.trans_le hr
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊4 * r / h⌋₊ := ⟨_, rfl⟩
  have hn1 : h * n ≤ 4 * r := by
    have h1 : (n : ℝ) ≤ 4 * r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hm : h * ((2 * n + 1 : ℕ) : ℝ) ≤ 9 * r := by
    push_cast
    linarith
  have hm1 : h * ((2 * n + 1 : ℕ) : ℝ) ≤ 1 := hm.trans (by linarith)
  have hml : 2 * n + 1 ≤ l := by
    have h1 : h * ((2 * n + 1 : ℕ) : ℝ) ≤ h * l := by linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh
  have hsub : (Finset.univ.filter fun a : Site l => h * torusDist x a ≤ 4 * r) ⊆
      Packet.latBox (x - ((n : ZMod l), (n : ZMod l))) (2 * n + 1) (2 * n + 1) := by
    intro a ha
    refine row_box ?_
    rw [hn]
    refine Nat.le_floor ?_
    rw [le_div_iff₀' hh]
    exact (Finset.mem_filter.1 ha).2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _).trans ?_
  exact (hW _ _ (by omega) hml hm1).trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)

/-- The sum of the errors in (24.5) [eq:G36], for `T ≥ 16`. -/
private lemma row_sum {T r : ℝ} (hT : 16 ≤ T) (hr : 0 ≤ r) :
    Real.exp (T / 4) * r / 3 + (Real.exp (T / 4) * r / 3 * (Real.exp (14 * T) * (2 * Real.exp T)) +
      Real.exp (T / 4) / 18 * (Real.exp (2 * T) * (9 * r) * (2 * Real.exp T))) ≤
        Real.exp (17 * T) * r := by
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (T / 4) := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by
    rw [hX]
    linarith [Real.add_one_le_exp (T / 4)]
  have e : ∀ (k : ℕ) (s : ℝ), s = k * (T / 4) → Real.exp s = X ^ k := fun k s h => by
    rw [h, Real.exp_natCast_mul, hX]
  rw [e 56 (14 * T) (by push_cast; ring), e 4 T (by push_cast; ring),
    e 8 (2 * T) (by push_cast; ring), e 68 (17 * T) (by push_cast; ring), ← hX]
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ≤ X ^ 61 := le_self_pow₀ hX1 (by norm_num)
  have h2 : X ^ 13 ≤ X ^ 61 := pow_le_pow_right₀ hX1 (by norm_num)
  have h3 : 2 * X ^ 61 ≤ X ^ 62 := by
    rw [pow_succ' X 61]
    exact mul_le_mul_of_nonneg_right hX2 (by positivity)
  have h4 : X ^ 62 ≤ X ^ 68 := pow_le_pow_right₀ hX1 (by norm_num)
  calc X * r / 3 + (X * r / 3 * (X ^ 56 * (2 * X ^ 4)) + X / 18 * (X ^ 8 * (9 * r) * (2 * X ^ 4)))
      = (X / 3 + 2 / 3 * X ^ 61 + X ^ 13) * r := by ring
    _ ≤ X ^ 68 * r := mul_le_mul_of_nonneg_right (by linarith) hr

/-- (24.5) [eq:G36] at one state in the variable `r = δ^{1/4}`: the form for every column with its
own error, and the bound of the difference of `G⁰` at a distant column. The sum of the two errors
is at most `e^{17T}δ^{1/4}`. -/
private lemma row_core (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l), NatState κ ε u h E T σ Z U D d → δ = labSpace B T →
    h ≤ δ ^ 2 → ∃ r e₁ e₂ : ℝ, r = δ ^ (1 / 4 : ℝ) ∧ 0 < r ∧ r ≤ 1 / 20 ∧ Real.sqrt δ = r ^ 2 ∧
      r ≤ δ ^ (1 / 8 : ℝ) ∧ 0 ≤ e₁ ∧ e₁ + e₂ ≤ Real.exp (17 * T) * r ∧
      ∀ x x' : Site l, h * torusDist x x' ≤ 3 * r ^ 2 →
        (∀ z, 2 * r ≤ h * torusDist x z → ‖natG0 h E Z x z - natG0 h E Z x' z‖ ≤ e₁) ∧
        ∀ y b : Site l, h * torusDist x b ≤ 4 * r →
          (∀ b', h * torusDist x b' ≤ 4 * r → D b' ≠ 0 → b' = b) →
          ‖d.G x y - d.G x' y - (natG0 h E Z x y - natG0 h E Z x' y) +
            (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y‖ ≤ e₂ := by
  obtain ⟨ε₁, h₁, H₁⟩ := row_native κ hκ
  obtain ⟨ε₂, h₂, H₂⟩ := pertW_mass κ
  have hε : 0 < min ε₁ ε₂ := lt_min h₁ h₂
  refine ⟨_, hε, fun l _ u h E T σ δ Z U D d hd hδ hhδ => ?_⟩
  have hs := hd.scale
  have hh := hs.base.mesh.1
  have hu1 : 1 ≤ u := hs.base.size
  have hT0 : 0 ≤ T :=
    (mul_nonneg_iff_of_pos_left hε).1 ((Real.log_nonneg hu1).trans hs.log_small)
  have hN := fun r : ℝ => H₁ l u h E T r Z (hs.mono hε (min_le_left _ _) hT0) hd.native
  have hT := (hN 0).1
  obtain ⟨r, hr, hr0, hr20, hsq, hr8, hhr⟩ := row_delta hB hT hδ hhδ
  have hy : ∀ a, 0 < d.y a := fun a => hd.root.2.2 a
  have hcap : ∀ a c, ‖d.G a c‖ ≤ 2 * Real.exp T := fun a c =>
    (le_add_of_nonneg_right (one_div_pos.2 (hy a)).le).trans (hd.cap a c)
  have hν : ∀ a, ‖d.ν a‖ ≤ 2 * Real.exp T := fun a => by
    rw [hd.root.2.1 a, ← hd.res]
    exact hcap a a
  have hσ1 : σ ≤ 1 := hd.small.2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hu1 (neg_nonpos.2 (one_div_pos.2 hε).le))
  obtain ⟨W₁, W₂⟩ := H₂ l u h E T σ d.β d.ν U D (hs.mono hε (min_le_right _ _) hT0) hd.pert
    hd.small.1 hσ1 hd.width.1.le hd.width.2 hν
  have hsum := row_sum hT hr0.le
  refine ⟨r, Real.exp (T / 4) * r / 3, _, hr, hr0, hr20, hsq, hr8, by positivity, hsum,
    fun x x' hx => ?_⟩
  obtain ⟨N₁, N₂⟩ := (hN r).2 hr0 hr20 x x' hx
  refine ⟨N₁, fun y b hb hD => ?_⟩
  refine row_bound (natState_resolvent hd) x x' y b
    (Finset.univ.filter fun a => h * torusDist x a ≤ 4 * r)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩) (fun a ha h0 => ?_) (by positivity)
    (by positivity) (by positivity) (fun a ha => N₁ a ?_) (fun a _ => N₂ a) (fun c => hcap c y) W₁
    (row_ball hh hhr hr20 hs.base.side W₂ x)
  · exact hD a (Finset.mem_filter.1 ha).2 fun h1 => h0 (by rw [h1, Complex.ofReal_zero])
  · have h1 : ¬ h * torusDist x a ≤ 4 * r := fun h1 =>
      ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    linarith [not_le.1 h1]

/-- (24.5) [eq:G36]: for `h|x − x'| ≤ 3√δ` and a column at `h|x − y| > 10δ^{1/8}`, the rows of `G`
differ by the term of the point `b` within `4δ^{1/4}` of `x`, up to `e^{17T}δ^{1/4}`. If there is no
such point, any `b` in the ball may be taken and the term is zero. -/
theorem natRow_diff (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l), NatState κ ε u h E T σ Z U D d → δ = labSpace B T →
    h ≤ δ ^ 2 → ∀ x x' y b : Site l, h * torusDist x x' ≤ 3 * Real.sqrt δ →
    10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y → h * torusDist x b ≤ 4 * δ ^ (1 / 4 : ℝ) →
    (∀ b', h * torusDist x b' ≤ 4 * δ ^ (1 / 4 : ℝ) → D b' ≠ 0 → b' = b) →
      ‖d.G x y - d.G x' y + (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y‖ ≤
        Real.exp (17 * T) * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨ε, hε, H⟩ := row_core κ B (by linarith) hB
  refine ⟨ε, hε, fun l _ u h E T σ δ Z U D d hd hδ hh x x' y b hx hy hb hD => ?_⟩
  obtain ⟨r, e₁, e₂, hr, hr0, -, hsq, hr8, -, he, K⟩ := H l u h E T σ δ Z U D d hd hδ hh
  rw [hsq] at hx
  rw [← hr] at hb hD ⊢
  obtain ⟨K₁, K₂⟩ := K x x' hx
  have h1 := K₁ y (by linarith)
  have h2 := K₂ y b hb hD
  refine le_trans ?_ he
  exact (congrArg norm (by ring)).trans_le ((norm_add_le _ _).trans (add_le_add h1 h2))

/-- (24.5) [eq:G36] for an arbitrary column: the difference `G⁰(x, y) − G⁰(x', y)` stays in the
formula, and the error is the same. -/
theorem natRow_diff_all (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l), NatState κ ε u h E T σ Z U D d → δ = labSpace B T →
    h ≤ δ ^ 2 → ∀ x x' y b : Site l, h * torusDist x x' ≤ 3 * Real.sqrt δ →
    h * torusDist x b ≤ 4 * δ ^ (1 / 4 : ℝ) →
    (∀ b', h * torusDist x b' ≤ 4 * δ ^ (1 / 4 : ℝ) → D b' ≠ 0 → b' = b) →
      ‖d.G x y - d.G x' y - (natG0 h E Z x y - natG0 h E Z x' y) +
          (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y‖ ≤
        Real.exp (17 * T) * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨ε, hε, H⟩ := row_core κ B (by linarith) hB
  refine ⟨ε, hε, fun l _ u h E T σ δ Z U D d hd hδ hh x x' y b hx hb hD => ?_⟩
  obtain ⟨r, e₁, e₂, hr, hr0, -, hsq, -, he₁, he, K⟩ := H l u h E T σ δ Z U D d hd hδ hh
  rw [hsq] at hx
  rw [← hr] at hb hD ⊢
  exact ((K x x' hx).2 y b hb hD).trans (by linarith)

end AndersonEdge
