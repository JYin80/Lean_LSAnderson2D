module

public import AndersonEdge.Annular.Energy
public import AndersonEdge.Annular.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The interior estimate

The `H²` step of §21.4 [sub:propagate-4] and (21.1) [eq:W25] for given coefficients, with the
dependence on the local bound `K` of the coefficients. No probability occurs.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-! ### Distances on the torus -/

/-- A step of `k` changes the cyclic absolute value by at most `|k|`. -/
private lemma interior_abs_add (n : ZMod N) (k : ℤ) :
    (n + (k : ZMod N)).valMinAbs.natAbs ≤ n.valMinAbs.natAbs + k.natAbs := by
  have h1 := ZMod.natAbs_min_of_le_div_two N _ k (ZMod.coe_valMinAbs (k : ZMod N))
    (ZMod.natAbs_valMinAbs_le _)
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (add_le_add le_rfl h1))

/-- The torus distance through the centred coordinates of the difference. -/
private lemma interior_dist (a x : Site N) :
    torusDist a x = max (x.1 - a.1).valMinAbs.natAbs (x.2 - a.2).valMinAbs.natAbs := by
  have key : ∀ s t : ZMod N, cyclicDist s t = (t - s).valMinAbs.natAbs := by
    intro s t
    rw [← neg_sub s t, ZMod.natAbs_valMinAbs_neg, cyclicDist, ZMod.valMinAbs_natAbs_eq_min,
      ← neg_sub s t, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  rw [torusDist, key, key]

/-- A unit step changes the scaled torus distance by at most the mesh. -/
private lemma interior_near {h : ℝ} (hh : 0 < h) (a z e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
    h * torusDist a (z + e) ≤ h * torusDist a z + h ∧
      h * torusDist a z ≤ h * torusDist a (z + e) + h := by
  have up : ∀ n : ZMod N, (n + 1).valMinAbs.natAbs ≤ n.valMinAbs.natAbs + 1 := fun n => by
    simpa using interior_abs_add n 1
  have down : ∀ n : ZMod N, n.valMinAbs.natAbs ≤ (n + 1).valMinAbs.natAbs + 1 := fun n => by
    have h := interior_abs_add (n + 1) (-1)
    rwa [Int.cast_neg, Int.cast_one, add_neg_cancel_right] at h
  have key : torusDist a (z + e) ≤ torusDist a z + 1 ∧
      torusDist a z ≤ torusDist a (z + e) + 1 := by
    rcases he with rfl | rfl <;>
      simp only [interior_dist, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
    · have := up (z.1 - a.1)
      have := down (z.1 - a.1)
      omega
    · have := up (z.2 - a.2)
      have := down (z.2 - a.2)
      omega
  have h1 : (torusDist a (z + e) : ℝ) ≤ torusDist a z + 1 := by exact_mod_cast key.1
  have h2 : (torusDist a z : ℝ) ≤ torusDist a (z + e) + 1 := by exact_mod_cast key.2
  constructor <;> nlinarith

/-- A sum over a ball of radius at most `15/8`, from four unit balls. -/
private lemma interior_cover {h K r : ℝ} {F : Site N → ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 16)
    (hF : ∀ y, 0 ≤ F y) (hK : ∀ a, h ^ 2 * ∑ y with h * torusDist a y ≤ 1, F y ≤ K)
    (x : Site N) (hr : r ≤ 15 / 8) : h ^ 2 * ∑ y with h * torusDist x y ≤ r, F y ≤ 4 * K := by
  set M := ⌊1 / h⌋₊ with hM
  have hM1 : h * M ≤ 1 := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ 1 / h by positivity)
    rw [← hM, le_div_iff₀ hh] at h1
    linarith
  have hM2 : 1 - h < h * M := by
    have h1 := Nat.lt_floor_add_one (1 / h)
    rw [← hM, div_lt_iff₀ hh] at h1
    linarith
  set c : Bool × Bool → Site N := fun i =>
    (x.1 + (((if i.1 then (M : ℤ) else -M) : ℤ) : ZMod N),
      x.2 + (((if i.2 then (M : ℤ) else -M) : ℤ) : ZMod N)) with hc
  have one : ∀ n : ZMod N, n.valMinAbs.natAbs ≤ 2 * M → ∃ i : Bool,
      (n - (((if i then (M : ℤ) else -M) : ℤ) : ZMod N)).valMinAbs.natAbs ≤ M := by
    intro n hn
    refine ⟨decide (0 ≤ n.valMinAbs), ?_⟩
    set k : ℤ := if decide (0 ≤ n.valMinAbs) then (M : ℤ) else -M with hk
    have e : n - (k : ZMod N) = ((n.valMinAbs - k : ℤ) : ZMod N) := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs]
    have h1 : (n.valMinAbs - k).natAbs ≤ M := by
      have := Int.natAbs_eq n.valMinAbs
      simp only [decide_eq_true_eq] at hk
      split_ifs at hk <;> omega
    rw [e]
    have h2 := interior_abs_add (0 : ZMod N) (n.valMinAbs - k)
    rw [zero_add, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add] at h2
    exact h2.trans h1
  have cover : ∀ y, h * torusDist x y ≤ r → ∃ i, h * torusDist (c i) y ≤ 1 := by
    intro y hy
    have h1 : torusDist x y ≤ 2 * M := by
      have h2 : h * torusDist x y < h * (2 * M) := by linarith
      have h3 := lt_of_mul_lt_mul_left h2 hh.le
      have h4 : torusDist x y < 2 * M := by exact_mod_cast h3
      omega
    rw [interior_dist] at h1
    obtain ⟨i, hi⟩ := one _ ((le_max_left _ _).trans h1)
    obtain ⟨j, hj⟩ := one _ ((le_max_right _ _).trans h1)
    refine ⟨(i, j), le_trans (mul_le_mul_of_nonneg_left ?_ hh.le) hM1⟩
    have h5 : torusDist (c (i, j)) y ≤ M := by
      rw [interior_dist]
      simp only [hc, ← sub_sub]
      exact max_le hi hj
    exact_mod_cast h5
  have h1 : ∑ y with h * torusDist x y ≤ r, F y ≤
      ∑ i, ∑ y with h * torusDist (c i) y ≤ 1, F y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    have nn : ∀ i ∈ Finset.univ, 0 ≤ if h * torusDist (c i) y ≤ 1 then F y else 0 :=
      fun i _ => by
        split_ifs
        exacts [hF y, le_rfl]
    split_ifs with hy
    · obtain ⟨i, hi⟩ := cover y hy
      refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ i))
      rw [ite_eq_left hi]
    · exact Finset.sum_nonneg nn
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hK (c i)).trans (le_of_eq ?_)
  simp [Finset.card_univ]

/-! ### Sums over the torus -/

omit [NeZero N] in
/-- Cauchy–Schwarz with the weight `h²`. -/
private lemma interior_cs {h P Q : ℝ} (hh : 0 < h) (A : Finset (Site N)) (β u : Site N → ℝ)
    (hP : h ^ 2 * ∑ x ∈ A, β x ^ 4 ≤ P) (hQ : h ^ 2 * ∑ x ∈ A, u x ^ 2 ≤ Q) :
    h ^ 2 * ∑ x ∈ A, β x ^ 2 * u x ≤ Real.sqrt P * Real.sqrt Q := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt A (fun x => β x ^ 2) u
  simp only [← pow_mul] at h1
  have h2 := mul_le_mul (Real.sqrt_le_sqrt hP) (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le] at h2
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans (le_trans (le_of_eq ?_) h2)
  ring

/-- The second norm of a sum over neighbours, from bounds of the two orientations of each bond with
base in a set `A`. -/
private lemma interior_nbr (A : Finset (Site N)) (F : Site N → Site N → ℂ)
    (U : Site N → Site N → ℝ) (h0 : ∀ x ∉ A, ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      F x (x + e) = 0 ∧ F (x + e) x = 0)
    (h1 : ∀ x ∈ A, ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ‖F x (x + e)‖ ^ 2 ≤ U e x ∧ ‖F (x + e) x‖ ^ 2 ≤ U e x) :
    ∑ x, ‖nbrSum F x‖ ^ 2 ≤ 8 * ((∑ x ∈ A, U (1, 0) x) + ∑ x ∈ A, U (0, 1) x) := by
  have sup : ∀ T V : Site N → ℝ, (∀ x ∉ A, T x = 0) → (∀ x ∈ A, T x ≤ V x) →
      ∑ x, T x ≤ ∑ x ∈ A, V x := fun T V t0 t1 => by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun x _ hx => t0 x hx]
    exact Finset.sum_le_sum t1
  have fwd : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ x, ‖F x (x + e)‖ ^ 2 ≤ ∑ x ∈ A, U e x := fun e he =>
    sup _ _ (fun x hx => by rw [(h0 x hx e he).1]; simp) fun x hx => (h1 x hx e he).1
  have bwd : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ x, ‖F x (x - e)‖ ^ 2 ≤ ∑ x ∈ A, U e x := fun e he => by
    rw [← Equiv.sum_comp (Equiv.addRight e)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    exact sup _ _ (fun x hx => by rw [(h0 x hx e he).2]; simp) fun x hx => (h1 x hx e he).2
  have pt : ∀ x, ‖nbrSum F x‖ ^ 2 ≤ 4 * (‖F x (x + (1, 0))‖ ^ 2 + ‖F x (x - (1, 0))‖ ^ 2 +
      ‖F x (x + (0, 1))‖ ^ 2 + ‖F x (x - (0, 1))‖ ^ 2) := fun x => by
    have t := (norm_add_le (F x (x + (1, 0)) + F x (x - (1, 0)) + F x (x + (0, 1)))
      (F x (x - (0, 1)))).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
    linarith [sq_nonneg (‖F x (x + (1, 0))‖ - ‖F x (x - (1, 0))‖),
      sq_nonneg (‖F x (x + (1, 0))‖ - ‖F x (x + (0, 1))‖),
      sq_nonneg (‖F x (x + (1, 0))‖ - ‖F x (x - (0, 1))‖),
      sq_nonneg (‖F x (x - (1, 0))‖ - ‖F x (x + (0, 1))‖),
      sq_nonneg (‖F x (x - (1, 0))‖ - ‖F x (x - (0, 1))‖),
      sq_nonneg (‖F x (x + (0, 1))‖ - ‖F x (x - (0, 1))‖)]
  refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  linarith [fwd (1, 0) (Or.inl rfl), fwd (0, 1) (Or.inr rfl), bwd (1, 0) (Or.inl rfl),
    bwd (0, 1) (Or.inr rfl)]

/-- The fourth norm of a complex function, from the inequality for real functions applied to the
modulus (§21.4 [sub:propagate-4]). -/
private lemma interior_four : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ v : Site N → ℂ,
      h ^ 2 * ∑ x, ‖v x‖ ^ 4 ≤ C * (h ^ 2 * ∑ x, ‖v x‖ ^ 2) * h1Sq h v := by
  obtain ⟨C, hC, H⟩ := Packet.lat_ladyzhenskaya
  refine ⟨C, hC, fun N _ h hh h1 hN v => ?_⟩
  refine (H N h hh h1 hN fun x => ‖v x‖).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => add_le_add ?_ ?_) <;>
      exact sq_le_sq' (abs_le.mp (abs_norm_sub_norm_le _ _)).1
        (abs_le.mp (abs_norm_sub_norm_le _ _)).2
  · unfold Packet.latMass
    positivity

/-- The factor `e^t - 1` for `|t| ≤ 2`. -/
private lemma interior_exp {t : ℝ} (ht : |t| ≤ 2) : |Real.exp t - 1| ≤ Real.exp 2 * |t| := by
  have h0 := abs_le.mp ht
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : Real.exp t ≤ Real.exp 2 := Real.exp_le_exp.mpr h0.2
  have h5 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h6 := Real.exp_pos t
  have h7 : Real.exp t - 1 ≤ t * Real.exp t := by nlinarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    nlinarith

/-! ### The data -/

/-- The scaled second norms of the solution and of the right side are at most `dataNorm`. -/
private lemma interior_data {h s : ℝ} (hs : 0 < s) (x : Site N) (w g : Site N → ℂ) :
    0 ≤ dataNorm h s x w g ∧
    (h / s) ^ 2 * ∑ y with h * torusDist x y ≤ 2 * s, ‖w y‖ ^ 2 ≤ dataNorm h s x w g ^ 2 ∧
      s ^ 2 * h ^ 2 * ∑ y with h * torusDist x y ≤ 2 * s, ‖g y‖ ^ 2 ≤ dataNorm h s x w g ^ 2 := by
  have pos : ∀ f : Site N → ℂ, 0 ≤ ballSq h x (2 * s) f := fun f => by
    unfold ballSq
    positivity
  have a0 : 0 ≤ s⁻¹ * Real.sqrt (ballSq h x (2 * s) w) := by positivity
  have b0 : 0 ≤ s * Real.sqrt (ballSq h x (2 * s) g) := by positivity
  have ea : (s⁻¹ * Real.sqrt (ballSq h x (2 * s) w)) ^ 2 =
      (h / s) ^ 2 * ∑ y with h * torusDist x y ≤ 2 * s, ‖w y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (pos w), ballSq, div_pow]
    ring
  have eb : (s * Real.sqrt (ballSq h x (2 * s) g)) ^ 2 =
      s ^ 2 * h ^ 2 * ∑ y with h * torusDist x y ≤ 2 * s, ‖g y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (pos g), ballSq]
    ring
  rw [← ea, ← eb]
  unfold dataNorm
  exact ⟨add_nonneg a0 b0, pow_le_pow_left₀ a0 (le_add_of_nonneg_right b0) 2,
    pow_le_pow_left₀ b0 (le_add_of_nonneg_left a0) 2⟩

/-- The mass and the first norm of a cutoff of `w`, from the second norm and the energy of `w`
(§21.4 [sub:propagate-4]). -/
private lemma interior_cut {h s c D : ℝ} (hh : 0 < h) (hhs : 100 * h ≤ s) (x : Site N)
    (w : Site N → ℂ) (φ : Site N → ℝ) (φ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (φ0 : ∀ y, 27 / 16 * s ≤ h * torusDist x y → φ y = 0)
    (φd : ∀ y e : Site N, e = (1, 0) ∨ e = (0, 1) → |φ (y + e) - φ y| ≤ c * (h / s))
    (hD : (h / s) ^ 2 * ∑ y with h * torusDist x y ≤ 2 * s, ‖w y‖ ^ 2 ≤ D ^ 2) :
    (h / s) ^ 2 * ∑ y, ‖(φ y : ℂ) * w y‖ ^ 2 ≤ D ^ 2 ∧
      h1Sq (h / s) (fun y => (φ y : ℂ) * w y) ≤
        (1 + 4 * c ^ 2) * D ^ 2 + 2 * ballGrad h x (7 / 4 * s) w := by
  have hs : 0 < s := by linarith
  set B := Finset.univ.filter fun y : Site N => h * torusDist x y ≤ 2 * s with hB
  set A := Finset.univ.filter fun y : Site N => h * torusDist x y ≤ 7 / 4 * s with hA
  have hAB : ∑ y ∈ A, ‖w y‖ ^ 2 ≤ ∑ y ∈ B, ‖w y‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    exact Finset.monotone_filter_right _ fun y _ hy => le_trans hy (by linarith)
  have m1 : (h / s) ^ 2 * ∑ y, ‖(φ y : ℂ) * w y‖ ^ 2 ≤ D ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hD
    rw [← Finset.sum_subset (Finset.subset_univ B) fun y _ hy => ?_]
    · refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul, Complex.norm_of_nonneg (φ01 y).1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (φ01 y).1 (φ01 y).2)
    · have : 2 * s < h * torusDist x y := by simpa [hB] using hy
      rw [φ0 y (by linarith)]
      simp
  have grad : gridEnergy (fun y => (φ y : ℂ) * w y) ≤
      ∑ y ∈ A, (2 * (‖w (y + (1, 0)) - w y‖ ^ 2 + ‖w (y + (0, 1)) - w y‖ ^ 2) +
        4 * (c * (h / s)) ^ 2 * ‖w y‖ ^ 2) := by
    unfold gridEnergy
    rw [← Finset.sum_subset (Finset.subset_univ A) fun y _ hy => ?_]
    · refine Finset.sum_le_sum fun y _ => ?_
      have one : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
          ‖(φ (y + e) : ℂ) * w (y + e) - (φ y : ℂ) * w y‖ ^ 2 ≤
            2 * ‖w (y + e) - w y‖ ^ 2 + 2 * (c * (h / s)) ^ 2 * ‖w y‖ ^ 2 := by
        intro e he
        have e1 : (φ (y + e) : ℂ) * w (y + e) - (φ y : ℂ) * w y =
            (φ (y + e) : ℂ) * (w (y + e) - w y) + ((φ (y + e) - φ y : ℝ) : ℂ) * w y := by
          push_cast
          ring
        have n1 : ‖(φ (y + e) : ℂ) * (w (y + e) - w y)‖ ≤ ‖w (y + e) - w y‖ := by
          rw [norm_mul, Complex.norm_of_nonneg (φ01 _).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (φ01 _).2
        have n2 : ‖((φ (y + e) - φ y : ℝ) : ℂ) * w y‖ ≤ c * (h / s) * ‖w y‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (φd y e he) (norm_nonneg _)
        rw [e1]
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add n1 n2))
          2).trans ?_
        linarith [sq_nonneg (‖w (y + e) - w y‖ - c * (h / s) * ‖w y‖)]
      linarith [one (1, 0) (Or.inl rfl), one (0, 1) (Or.inr rfl)]
    · have h1 : 7 / 4 * s < h * torusDist x y := by simpa [hA] using hy
      have n1 := (interior_near hh x y (1, 0) (Or.inl rfl)).2
      have n2 := (interior_near hh x y (0, 1) (Or.inr rfl)).2
      simp [φ0 y (by linarith), φ0 (y + (1, 0)) (by linarith), φ0 (y + (0, 1)) (by linarith)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at grad
  have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hAB (sq_nonneg (h / s))).trans
    hD) (show (0 : ℝ) ≤ 4 * c ^ 2 by positivity)
  refine ⟨m1, ?_⟩
  unfold h1Sq ballGrad
  rw [← hA]
  linarith

/-- Seven terms in a square. -/
private lemma interior_seven (a b c d e f g : ℂ) : ‖a + b + c - d + e + f - g‖ ^ 2 ≤
    7 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2 + ‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  have t : ‖a + b + c - d + e + f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
    linarith [norm_sub_le (a + b + c - d + e + f) g, norm_add_le (a + b + c - d + e) f,
      norm_add_le (a + b + c - d) e, norm_sub_le (a + b + c) d, norm_add_le (a + b) c,
      norm_add_le a b]
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
  linarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖a‖ - ‖e‖), sq_nonneg (‖a‖ - ‖f‖), sq_nonneg (‖a‖ - ‖g‖), sq_nonneg (‖b‖ - ‖c‖),
    sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖b‖ - ‖f‖), sq_nonneg (‖b‖ - ‖g‖),
    sq_nonneg (‖c‖ - ‖d‖), sq_nonneg (‖c‖ - ‖e‖), sq_nonneg (‖c‖ - ‖f‖), sq_nonneg (‖c‖ - ‖g‖),
    sq_nonneg (‖d‖ - ‖e‖), sq_nonneg (‖d‖ - ‖f‖), sq_nonneg (‖d‖ - ‖g‖), sq_nonneg (‖e‖ - ‖f‖),
    sq_nonneg (‖e‖ - ‖g‖), sq_nonneg (‖f‖ - ‖g‖)]

/-- Absorption of the square root of the second norm. -/
private lemma interior_absorb {a b K D X : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hX : 0 ≤ X)
    (h : X ≤ a * (K * D ^ 2) + b * (K * Real.sqrt K * D * Real.sqrt X)) :
    X ≤ (2 * a + b ^ 2) * K ^ 3 * D ^ 2 := by
  have hK3 : K * D ^ 2 ≤ K ^ 3 * D ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num)) (sq_nonneg _)
  have y1 := two_mul_le_add_sq (b * (K * Real.sqrt K * D)) (Real.sqrt X)
  rw [Real.sq_sqrt hX] at y1
  have y2 : (b * (K * Real.sqrt K * D)) ^ 2 = b ^ 2 * (K ^ 3 * D ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [y2] at y1
  have y3 := mul_le_mul_of_nonneg_left hK3 ha
  linarith

/-- The equation of a cutoff of the solution at the mesh `h/s` (§21.4 [sub:propagate-4]). -/
private lemma interior_eqn {h s : ℝ} (hh : 0 < h) (hs : 0 < s) {Y : Site N → ℝ} (ψ : Site N → ℝ)
    (w g : Site N → ℂ) (q : Site N → ℝ)
    (heq : ∀ y, ψ y ≠ 0 → annLap h 1 w y - drift h Y w y - ((q y : ℝ) : ℂ) * w y = g y)
    (y : Site N) :
    (ψ y : ℂ) * w y + annLap (h / s) 1 (fun y => (ψ y : ℂ) * w y) y =
      (ψ y : ℂ) * w y + (s : ℂ) ^ 2 * ((ψ y : ℂ) * g y) +
        (s : ℂ) ^ 2 * drift h Y (fun y => (ψ y : ℂ) * w y) y - (s : ℂ) ^ 2 *
          nbrSum (fun a b => (((Real.exp (Y b - Y a) - 1) / h : ℝ) : ℂ) *
            ((((ψ b - ψ a) / h : ℝ) : ℂ) * w b)) y +
        (s : ℂ) ^ 2 * (((q y : ℝ) : ℂ) * ((ψ y : ℂ) * w y)) +
        (s : ℂ) ^ 2 * (w y * annLap h 1 (fun z => (ψ z : ℂ)) y) -
        (s : ℂ) ^ 2 * nbrSum (fun a b => (((ψ b - ψ a) / h : ℝ) : ℂ) *
          ((w b - w a) / (h : ℂ))) y := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have e1 : annLap (h / s) 1 (fun y => (ψ y : ℂ) * w y) y =
      (s : ℂ) ^ 2 * annLap h 1 (fun y => (ψ y : ℂ) * w y) y := by
    simp only [annLap]
    push_cast
    field_simp
  obtain ⟨c1, c2⟩ := cut_commute hh.ne' Y ψ w y
  have e2 : (ψ y : ℂ) * annLap h 1 w y =
      (ψ y : ℂ) * g y + (ψ y : ℂ) * drift h Y w y + ((q y : ℝ) : ℂ) * ((ψ y : ℂ) * w y) := by
    by_cases hy : ψ y = 0
    · simp [hy]
    · rw [← heq y hy]
      ring
  rw [e1, c1, c2, e2]
  ring

/-- The second norm at the mesh `h/s` from the terms of the equation. -/
private lemma interior_sum {h s : ℝ} (hs : 0 < s) (f T₁ T₂ T₃ T₄ T₅ T₆ : Site N → ℂ)
    (heq : ∀ y, f y + annLap (h / s) 1 f y = f y + (s : ℂ) ^ 2 * T₁ y + (s : ℂ) ^ 2 * T₂ y -
      (s : ℂ) ^ 2 * T₃ y + (s : ℂ) ^ 2 * T₄ y + (s : ℂ) ^ 2 * T₅ y - (s : ℂ) ^ 2 * T₆ y) :
    h2Sq (h / s) f ≤ 7 * ((h / s) ^ 2 * (∑ y, ‖f y‖ ^ 2) + s ^ 2 * h ^ 2 * (∑ y, ‖T₁ y‖ ^ 2) +
      s ^ 2 * h ^ 2 * (∑ y, ‖T₂ y‖ ^ 2) + s ^ 2 * h ^ 2 * (∑ y, ‖T₃ y‖ ^ 2) +
      s ^ 2 * h ^ 2 * (∑ y, ‖T₄ y‖ ^ 2) + s ^ 2 * h ^ 2 * (∑ y, ‖T₅ y‖ ^ 2) +
      s ^ 2 * h ^ 2 * ∑ y, ‖T₆ y‖ ^ 2) := by
  have sc : ∀ T : Site N → ℂ, (h / s) ^ 2 * ∑ y, ‖(s : ℂ) ^ 2 * T y‖ ^ 2 =
      s ^ 2 * h ^ 2 * ∑ y, ‖T y‖ ^ 2 := by
    intro T
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    rw [← Finset.mul_sum]
    field_simp
  simp only [← sc]
  rw [h2Sq]
  have pt : ∀ y ∈ Finset.univ, ‖f y + annLap (h / s) 1 f y‖ ^ 2 ≤ 7 * (‖f y‖ ^ 2 +
      ‖(s : ℂ) ^ 2 * T₁ y‖ ^ 2 + ‖(s : ℂ) ^ 2 * T₂ y‖ ^ 2 + ‖(s : ℂ) ^ 2 * T₃ y‖ ^ 2 +
      ‖(s : ℂ) ^ 2 * T₄ y‖ ^ 2 + ‖(s : ℂ) ^ 2 * T₅ y‖ ^ 2 + ‖(s : ℂ) ^ 2 * T₆ y‖ ^ 2) := by
    intro y _
    rw [heq]
    exact interior_seven _ _ _ _ _ _ _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum pt) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  ring

/-! ### The second norm -/

set_option maxHeartbeats 400000 in
-- The seven terms of the equation are bounded in one proof with common constants.
/-- The `H²` step of §21.4 [sub:propagate-4] at scale `s`: a cutoff of the solution, equal to it on
the ball of radius `5s/4`, has bounded first and second norms at the mesh `h/s`. -/
theorem second_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h s K : ℝ) (Y q : Site N → ℝ)
    (w g : Site N → ℂ) (x : Site N), 0 < h → 100 * h ≤ s → s ≤ 1 → 8 ≤ h * N → 1 ≤ K →
    (∀ y, |Y y| ≤ 1) → GradLoc K h Y → PotLoc K h q →
    (∀ y, h * torusDist x y ≤ 2 * s →
      annLap h 1 w y - drift h Y w y - ((q y : ℝ) : ℂ) * w y = g y) →
    ∃ ψ : Site N → ℝ, (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ (∀ y, h * torusDist x y ≤ 5 / 4 * s → ψ y = 1) ∧
      h1Sq (h / s) (fun y => (ψ y : ℂ) * w y) ≤ C * K * dataNorm h s x w g ^ 2 ∧
      h2Sq (h / s) (fun y => (ψ y : ℂ) * w y) ≤ C * K ^ 3 * dataNorm h s x w g ^ 2 := by
  obtain ⟨Cc, hCc, Hcut⟩ := cut_exists
  obtain ⟨Ce, hCe, Hen⟩ := energy_le
  obtain ⟨Cs, hCs, Hsup⟩ := sup_interp
  obtain ⟨Cg, hCg, Hgrad⟩ := grad_interp
  obtain ⟨Cl, hCl, Hfour⟩ := interior_four
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 2 := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos 2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * Cc := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨A1, hA1⟩ : ∃ A : ℝ, A = 1 + 4 * c ^ 2 + 2 * Ce := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = 1 + 4 * (16 * Cc) ^ 2 + 2 * Ce := ⟨_, rfl⟩
  have hA10 : 0 < A1 := by rw [hA1]; positivity
  have hA20 : 0 < A2 := by rw [hA2]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 7 * (2 +
    8 * E ^ 2 * c ^ 2 * (2 * Real.sqrt (4 * (16 * (Cl * A2)))) + (8 * c) ^ 2 +
      8 * c ^ 2 * Ce) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 7 * (16 * E ^ 2 * Real.sqrt (4 * (Cg * A1)) +
    4 * Cs * Real.sqrt A1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨A1 + (2 * a + b ^ 2), by positivity, ?_⟩
  intro N _ h s K Y q w g x hh hhs hs1 hN hK hY hYg hq heq
  have hs : 0 < s := by linarith
  have hh1 : h ≤ 1 / 100 := by linarith
  have hK0 : 0 < K := by linarith
  have m1 : 0 < h / s := div_pos hh hs
  have m2 : h / s ≤ 1 := (div_le_one hs).mpr (by linarith)
  have m3 : 1 ≤ h / s * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  obtain ⟨ψ, ψ01, ψ1, ψ0, ψd⟩ := Hcut N h (5 / 4 * s) (s / 4) x hh (by linarith) (by positivity)
    (by linarith)
  obtain ⟨χ, χ01, χ1, χ0, χd⟩ := Hcut N h (13 / 8 * s) (s / 16) x hh (by linarith) (by positivity)
    (by linarith)
  have ψd1 : ∀ y e : Site N, e = (1, 0) ∨ e = (0, 1) → |ψ (y + e) - ψ y| ≤ c * (h / s) :=
    fun y e he => (ψd y e he).1.trans (le_of_eq (by rw [hc]; field_simp))
  have χd1 : ∀ y e : Site N, e = (1, 0) ∨ e = (0, 1) →
      |χ (y + e) - χ y| ≤ 16 * Cc * (h / s) :=
    fun y e he => (χd y e he).1.trans (le_of_eq (by field_simp))
  -- the data
  obtain ⟨hD0, hDw, hDg⟩ := interior_data (h := h) hs x w g
  have hen := Hen N h s K Y q w g x hh hhs hs1 hN hK hY hq heq
  obtain ⟨D, hD⟩ : ∃ D, D = dataNorm h s x w g := ⟨_, rfl⟩
  rw [← hD] at hD0 hDw hDg hen ⊢
  have hKD : D ^ 2 ≤ K * D ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hK
  -- the two cutoffs of `w`
  obtain ⟨mf, h1f⟩ := interior_cut hh hhs x w ψ ψ01 (fun y hy => ψ0 y (by linarith)) ψd1 hDw
  obtain ⟨mv, h1v⟩ := interior_cut hh hhs x w χ χ01 (fun y hy => χ0 y (by linarith)) χd1 hDw
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℂ, f = fun y => (ψ y : ℂ) * w y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℂ, v = fun y => (χ y : ℂ) * w y := ⟨_, rfl⟩
  have fy : ∀ y, f y = (ψ y : ℂ) * w y := fun y => by rw [hf]
  simp only [← fy] at mf
  rw [← hf] at h1f
  have vy : ∀ y, v y = (χ y : ℂ) * w y := fun y => by rw [hv]
  simp only [← vy] at mv
  rw [← hv] at h1v
  have h1f' : h1Sq (h / s) f ≤ A1 * K * D ^ 2 := by
    rw [hA1]
    nlinarith [mul_le_mul_of_nonneg_left hKD (show 0 ≤ 1 + 4 * c ^ 2 by positivity)]
  have h1v' : h1Sq (h / s) v ≤ A2 * K * D ^ 2 := by
    rw [hA2]
    nlinarith [mul_le_mul_of_nonneg_left hKD (show 0 ≤ 1 + 4 * (16 * Cc) ^ 2 by positivity)]
  obtain ⟨X, hX⟩ : ∃ X, X = h2Sq (h / s) f := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    unfold h2Sq
    positivity
  have hH0 : 0 ≤ h1Sq (h / s) f := by
    unfold h1Sq gridEnergy
    positivity
  have hrH : Real.sqrt (h1Sq (h / s) f) ≤ Real.sqrt A1 * Real.sqrt K * D := by
    refine (Real.sqrt_le_sqrt h1f').trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hA10.le, Real.sqrt_sq hD0]
  -- the ball that carries all bonds which meet the cutoff
  set A := Finset.univ.filter fun y : Site N => h * torusDist x y ≤ 7 / 4 * s with hA
  have hAB : ∀ F : Site N → ℝ, (∀ y, 0 ≤ F y) → ∑ y ∈ A, F y ≤
      ∑ y with h * torusDist x y ≤ 2 * s, F y := fun F hF =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun y _ hy => le_trans hy (by linarith)) fun y _ _ => hF y
  have sumA : ∀ T V : Site N → ℝ, (∀ y ∉ A, T y = 0) → (∀ y ∈ A, T y ≤ V y) →
      ∑ y, T y ≤ ∑ y ∈ A, V y := fun T V t0 t1 => by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun y _ hy => t0 y hy]
    exact Finset.sum_le_sum t1
  have out : ∀ y ∉ A, ψ y = 0 ∧ ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ψ (y + e) = 0 ∧ ψ (y - e) = 0 := by
    intro y hy
    have h1 : 7 / 4 * s < h * torusDist x y := by simpa [hA] using hy
    refine ⟨ψ0 y (by linarith), fun e he => ⟨ψ0 _ ?_, ψ0 _ ?_⟩⟩
    · linarith [(interior_near hh x y e he).2]
    · have := (interior_near hh x (y - e) e he).1
      rw [sub_add_cancel] at this
      linarith
  have inn : ∀ y e : Site N, e = (1, 0) ∨ e = (0, 1) → ψ (y + e) - ψ y ≠ 0 →
      v y = w y ∧ v (y + e) = w (y + e) := by
    intro y e he hne
    have near := interior_near hh x y e he
    have h1 : h * torusDist x y ≤ 13 / 8 * s ∧ h * torusDist x (y + e) ≤ 13 / 8 * s := by
      by_contra hcon
      refine hne ?_
      rw [ψ0 y ?_, ψ0 (y + e) ?_, sub_self]
      all_goals
        rw [not_and_or, not_le, not_le] at hcon
        rcases hcon with h2 | h2 <;> linarith
    rw [vy, vy, χ1 _ h1.1, χ1 _ h1.2, Complex.ofReal_one, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  -- the coefficients
  obtain ⟨β, hβ⟩ : ∃ β : Site N → Site N → ℝ, ∀ e y, β e y = |Y (y + e) - Y y| / h :=
    ⟨_, fun _ _ => rfl⟩
  have β0 : ∀ e y, 0 ≤ β e y := fun e y => by
    rw [hβ]
    positivity
  have β4 : ∀ e y, β e y ^ 4 = ((Y (y + e) - Y y) / h) ^ 4 := fun e y => by
    rw [hβ, div_pow, div_pow, Even.pow_abs (by decide)]
  have hβA : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → h ^ 2 * ∑ y ∈ A, β e y ^ 4 ≤ 4 * K := by
    intro e he
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (sq_nonneg h))
      (interior_cover hh (by linarith) (fun y => by positivity) hYg x
        (show 7 / 4 * s ≤ 15 / 8 by linarith))
    rw [β4]
    rcases he with rfl | rfl
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  have hqA : h ^ 2 * ∑ y ∈ A, q y ^ 2 ≤ 4 * K :=
    interior_cover hh (by linarith) (fun y => sq_nonneg _) hq x (by linarith)
  have bond : ∀ p r : Site N, ‖(((Real.exp (Y r - Y p) - 1) / h : ℝ) : ℂ)‖ ≤
      E * (|Y r - Y p| / h) := by
    intro p r
    have h1 : |Y r - Y p| ≤ 2 := by
      have h2 := abs_le.mp (hY r)
      have h3 := abs_le.mp (hY p)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh, ← mul_div_assoc, hE]
    exact div_le_div_of_nonneg_right (interior_exp h1) hh.le
  have bondF : ∀ e y : Site N, ‖(((Real.exp (Y (y + e) - Y y) - 1) / h : ℝ) : ℂ)‖ ≤
      E * β e y ∧ ‖(((Real.exp (Y y - Y (y + e)) - 1) / h : ℝ) : ℂ)‖ ≤ E * β e y := by
    intro e y
    rw [hβ]
    refine ⟨bond _ _, ?_⟩
    rw [abs_sub_comm]
    exact bond _ _
  -- the drift of the cutoff function
  have t3 : s ^ 2 * h ^ 2 * ∑ y, ‖drift h Y f y‖ ^ 2 ≤
      16 * E ^ 2 * (Real.sqrt (4 * (Cg * A1)) * K * D * Real.sqrt X) := by
    have h0 := interior_nbr A
      (fun a b => (((Real.exp (Y b - Y a) - 1) / h : ℝ) : ℂ) * ((f b - f a) / (h : ℂ)))
      (fun e y => E ^ 2 * (β e y ^ 2 * (‖f (y + e) - f y‖ / h) ^ 2)) (fun y hy e he => by
        have h1 := out y hy
        simp [fy, h1.1, (h1.2 e he).1]) (fun y _ e _ => by
        have n1 : ‖(f (y + e) - f y) / (h : ℂ)‖ = ‖f (y + e) - f y‖ / h := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
        have n2 : ‖(f y - f (y + e)) / (h : ℂ)‖ = ‖f (y + e) - f y‖ / h := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, norm_sub_rev]
        rw [← mul_pow, ← mul_pow, ← mul_assoc, norm_mul, norm_mul, n1, n2]
        have p0 : 0 ≤ ‖f (y + e) - f y‖ / h := by positivity
        exact ⟨pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (bondF e y).1 p0) 2,
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (bondF e y).2 p0) 2⟩)
    have hG := Hgrad N (h / s) m1 m2 m3 f
    rw [← hX] at hG
    have one : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
        h ^ 2 * ∑ y ∈ A, β e y ^ 2 * (‖f (y + e) - f y‖ / (h / s)) ^ 2 ≤
          Real.sqrt (4 * (Cg * A1)) * K * D * Real.sqrt X := by
      intro e he
      have h1 : h ^ 2 * ∑ y ∈ A, ((‖f (y + e) - f y‖ / (h / s)) ^ 2) ^ 2 ≤
          Cg * h1Sq (h / s) f * X := by
        refine le_trans (mul_le_mul (pow_le_pow_left₀ hh.le ((le_div_iff₀ hs).mpr
          (mul_le_of_le_one_right hh.le hs1)) 2) ?_ (by positivity) (sq_nonneg _)) hG
        refine (Finset.sum_le_univ_sum_of_nonneg fun y => by positivity).trans
          (Finset.sum_le_sum fun y _ => ?_)
        rw [← pow_mul]
        rcases he with rfl | rfl
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
      refine (interior_cs hh A (β e) _ (hβA e he) h1).trans ?_
      rw [Real.sqrt_mul (by positivity) X, Real.sqrt_mul hCg.le, Real.sqrt_mul (by norm_num) K,
        Real.sqrt_mul (by norm_num) (Cg * A1), Real.sqrt_mul hCg.le A1]
      have h2 := mul_le_mul_of_nonneg_left hrH
        (show 0 ≤ Real.sqrt 4 * Real.sqrt K * Real.sqrt Cg * Real.sqrt X by positivity)
      have h3 := Real.mul_self_sqrt hK0.le
      calc _ = Real.sqrt 4 * Real.sqrt K * Real.sqrt Cg * Real.sqrt X *
              Real.sqrt (h1Sq (h / s) f) := by ring
        _ ≤ _ := h2
        _ = Real.sqrt 4 * (Real.sqrt Cg * Real.sqrt A1) * (Real.sqrt K * Real.sqrt K) * D *
              Real.sqrt X := by ring
        _ = _ := by rw [h3]
    have e2 : ∀ e : Site N, s ^ 2 * h ^ 2 *
        ∑ y ∈ A, E ^ 2 * (β e y ^ 2 * (‖f (y + e) - f y‖ / h) ^ 2) =
        E ^ 2 * (h ^ 2 * ∑ y ∈ A, β e y ^ 2 * (‖f (y + e) - f y‖ / (h / s)) ^ 2) := by
      intro e
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ s ^ 2 * h ^ 2 by positivity)
    refine h2.trans ?_
    rw [mul_left_comm, mul_add, e2, e2]
    have o1 := mul_le_mul_of_nonneg_left (one (1, 0) (Or.inl rfl)) (sq_nonneg E)
    have o2 := mul_le_mul_of_nonneg_left (one (0, 1) (Or.inr rfl)) (sq_nonneg E)
    linarith
  -- the commutator of the drift
  have t4 : s ^ 2 * h ^ 2 * ∑ y, ‖nbrSum (fun a b => (((Real.exp (Y b - Y a) - 1) / h : ℝ) : ℂ) *
      ((((ψ b - ψ a) / h : ℝ) : ℂ) * w b)) y‖ ^ 2 ≤
      8 * E ^ 2 * c ^ 2 * (2 * Real.sqrt (4 * (16 * (Cl * A2)))) * (K * D ^ 2) := by
    have h0 := interior_nbr A
      (fun a b => (((Real.exp (Y b - Y a) - 1) / h : ℝ) : ℂ) *
        ((((ψ b - ψ a) / h : ℝ) : ℂ) * w b))
      (fun e y => E ^ 2 * (c / s) ^ 2 * (β e y ^ 2 * (‖v y‖ + ‖v (y + e)‖) ^ 2))
      (fun y hy e he => by
        have h1 := out y hy
        simp [h1.1, (h1.2 e he).1]) (fun y _ e he => by
        have gen : ∀ (z : ℂ) (t : ℝ) (p : Site N), (p = y ∨ p = y + e) → ‖z‖ ≤ E * β e y →
            |t| = |ψ (y + e) - ψ y| →
            ‖z * (((t / h : ℝ) : ℂ) * w p)‖ ^ 2 ≤
              E ^ 2 * (c / s) ^ 2 * (β e y ^ 2 * (‖v y‖ + ‖v (y + e)‖) ^ 2) := by
          intro z t p hp hz ht
          rw [show E ^ 2 * (c / s) ^ 2 * (β e y ^ 2 * (‖v y‖ + ‖v (y + e)‖) ^ 2) =
            (E * β e y * (c / s * (‖v y‖ + ‖v (y + e)‖))) ^ 2 by ring]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [norm_mul]
          refine mul_le_mul hz ?_ (norm_nonneg _) (mul_nonneg hE0.le (β0 e y))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh, ht]
          by_cases hz0 : ψ (y + e) - ψ y = 0
          · rw [hz0, abs_zero, zero_div, zero_mul]
            positivity
          have h2 := inn y e he hz0
          have h3 : ‖w p‖ ≤ ‖v y‖ + ‖v (y + e)‖ := by
            rcases hp with rfl | rfl
            · rw [h2.1]
              exact le_add_of_nonneg_right (norm_nonneg _)
            · rw [h2.2]
              exact le_add_of_nonneg_left (norm_nonneg _)
          refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
          rw [div_le_iff₀ hh]
          exact (ψd1 y e he).trans (le_of_eq (by ring))
        exact ⟨gen _ _ _ (Or.inr rfl) (bondF e y).1 rfl,
          gen _ _ _ (Or.inl rfl) (bondF e y).2 (abs_sub_comm _ _)⟩)
    have hV := Hfour N (h / s) m1 m2 m3 v
    have hV2 : (h / s) ^ 2 * ∑ y, ‖v y‖ ^ 4 ≤ Cl * D ^ 2 * (A2 * K * D ^ 2) := by
      refine hV.trans (mul_le_mul (mul_le_mul_of_nonneg_left mv hCl.le) h1v' ?_ (by positivity))
      unfold h1Sq gridEnergy
      positivity
    have hV3 : h ^ 2 * ∑ y, ‖v y‖ ^ 4 ≤ Cl * D ^ 2 * (A2 * K * D ^ 2) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le ((le_div_iff₀ hs).mpr
        (mul_le_of_le_one_right hh.le hs1)) 2) (by positivity)).trans hV2
    have one : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
        h ^ 2 * ∑ y ∈ A, β e y ^ 2 * (‖v y‖ + ‖v (y + e)‖) ^ 2 ≤
          Real.sqrt (4 * (16 * (Cl * A2))) * (K * D ^ 2) := by
      intro e he
      have h1 : h ^ 2 * ∑ y ∈ A, ((‖v y‖ + ‖v (y + e)‖) ^ 2) ^ 2 ≤
          16 * (Cl * D ^ 2 * (A2 * K * D ^ 2)) := by
        have h2 : ∑ y ∈ A, ((‖v y‖ + ‖v (y + e)‖) ^ 2) ^ 2 ≤
            ∑ y, (8 * ‖v y‖ ^ 4 + 8 * ‖v (y + e)‖ ^ 4) := by
          refine (Finset.sum_le_univ_sum_of_nonneg fun y => by positivity).trans
            (Finset.sum_le_sum fun y _ => ?_)
          have i1 : (‖v y‖ + ‖v (y + e)‖) ^ 2 ≤ 2 * ‖v y‖ ^ 2 + 2 * ‖v (y + e)‖ ^ 2 := by
            linarith [sq_nonneg (‖v y‖ - ‖v (y + e)‖)]
          refine (pow_le_pow_left₀ (sq_nonneg _) i1 2).trans ?_
          linarith [sq_nonneg (‖v y‖ ^ 2 - ‖v (y + e)‖ ^ 2)]
        have h3 : ∑ y, ‖v (y + e)‖ ^ 4 = ∑ y, ‖v y‖ ^ 4 :=
          Equiv.sum_comp (Equiv.addRight e) fun y => ‖v y‖ ^ 4
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3] at h2
        linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg h)]
      refine (interior_cs hh A (β e) _ (hβA e he) h1).trans (le_of_eq ?_)
      rw [← Real.sqrt_mul (by positivity), show 4 * K * (16 * (Cl * D ^ 2 * (A2 * K * D ^ 2))) =
        4 * (16 * (Cl * A2)) * (K * D ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have e2 : ∀ e : Site N, s ^ 2 * h ^ 2 *
        ∑ y ∈ A, E ^ 2 * (c / s) ^ 2 * (β e y ^ 2 * (‖v y‖ + ‖v (y + e)‖) ^ 2) =
        E ^ 2 * c ^ 2 * (h ^ 2 * ∑ y ∈ A, β e y ^ 2 * (‖v y‖ + ‖v (y + e)‖) ^ 2) := by
      intro e
      rw [← Finset.mul_sum]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ s ^ 2 * h ^ 2 by positivity)
    refine h2.trans ?_
    rw [mul_left_comm, mul_add, e2, e2]
    have o1 := mul_le_mul_of_nonneg_left (one (1, 0) (Or.inl rfl))
      (show 0 ≤ E ^ 2 * c ^ 2 by positivity)
    have o2 := mul_le_mul_of_nonneg_left (one (0, 1) (Or.inr rfl))
      (show 0 ≤ E ^ 2 * c ^ 2 by positivity)
    linarith
  -- the potential
  have t5 : s ^ 2 * h ^ 2 * ∑ y, ‖((q y : ℝ) : ℂ) * f y‖ ^ 2 ≤
      4 * Cs * Real.sqrt A1 * (K * Real.sqrt K * D * Real.sqrt X) := by
    have h1 : ∑ y, ‖((q y : ℝ) : ℂ) * f y‖ ^ 2 ≤
        ∑ y ∈ A, q y ^ 2 * (Cs * (Real.sqrt (h1Sq (h / s) f) * Real.sqrt X)) := by
      refine sumA _ _ (fun y hy => by simp [fy, (out y hy).1]) fun y _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hX]
      exact mul_le_mul_of_nonneg_left (Hsup N (h / s) m1 m3 f y) (sq_nonneg _)
    rw [← Finset.sum_mul] at h1
    have p0 : 0 ≤ Cs * (Real.sqrt (h1Sq (h / s) f) * Real.sqrt X) := by positivity
    have h2 : h ^ 2 * ∑ y, ‖((q y : ℝ) : ℂ) * f y‖ ^ 2 ≤
        4 * K * (Cs * (Real.sqrt (h1Sq (h / s) f) * Real.sqrt X)) := by
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqA p0
    have h3 : s ^ 2 * h ^ 2 * ∑ y, ‖((q y : ℝ) : ℂ) * f y‖ ^ 2 ≤
        h ^ 2 * ∑ y, ‖((q y : ℝ) : ℂ) * f y‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.le hs1)
    have h4 := mul_le_mul_of_nonneg_left hrH (show 0 ≤ 4 * K * Cs * Real.sqrt X by positivity)
    linarith
  -- the Laplacian of the cutoff
  have t6 : s ^ 2 * h ^ 2 * ∑ y, ‖w y * annLap h 1 (fun z => (ψ z : ℂ)) y‖ ^ 2 ≤
      (8 * c) ^ 2 * D ^ 2 := by
    have h1 : ∑ y, ‖w y * annLap h 1 (fun z => (ψ z : ℂ)) y‖ ^ 2 ≤
        ∑ y ∈ A, (8 * c / s ^ 2) ^ 2 * ‖w y‖ ^ 2 := by
      refine sumA _ _ (fun y hy => ?_) fun y _ => ?_
      · have h2 := out y hy
        simp [annLap, h2.1, h2.2 (1, 0) (Or.inl rfl), h2.2 (0, 1) (Or.inr rfl)]
      · have e1 : annLap h 1 (fun z => (ψ z : ℂ)) y =
            ((-((h ^ 2)⁻¹ * ((ψ (y + (1, 0)) + ψ (y - (1, 0)) - 2 * ψ y) +
              (ψ (y + (0, 1)) + ψ (y - (0, 1)) - 2 * ψ y))) : ℝ) : ℂ) := by
          simp only [annLap, inv_one, one_mul]
          push_cast
          ring
        rw [mul_comm, norm_mul, e1, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
        rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_mul,
          abs_of_pos (show 0 < (h ^ 2)⁻¹ by positivity)]
        have d1 := (ψd y (1, 0) (Or.inl rfl)).2
        have d2 := (ψd y (0, 1) (Or.inr rfl)).2
        refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add d1 d2))
          (by positivity)).trans (le_of_eq ?_)
        rw [hc]
        field_simp
        ring
    rw [← Finset.mul_sum] at h1
    have h3 := hAB (fun y => ‖w y‖ ^ 2) fun y => sq_nonneg _
    calc _ ≤ s ^ 2 * h ^ 2 * ((8 * c / s ^ 2) ^ 2 *
            ∑ y with h * torusDist x y ≤ 2 * s, ‖w y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
            (by positivity)
      _ = (8 * c) ^ 2 * ((h / s) ^ 2 * ∑ y with h * torusDist x y ≤ 2 * s, ‖w y‖ ^ 2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hDw (sq_nonneg _)
  -- the product of the two gradients
  have t7 : s ^ 2 * h ^ 2 * ∑ y, ‖nbrSum (fun a b => (((ψ b - ψ a) / h : ℝ) : ℂ) *
      ((w b - w a) / (h : ℂ))) y‖ ^ 2 ≤ 8 * c ^ 2 * Ce * (K * D ^ 2) := by
    have h0 := interior_nbr A
      (fun a b => (((ψ b - ψ a) / h : ℝ) : ℂ) * ((w b - w a) / (h : ℂ)))
      (fun e y => (c / s) ^ 2 * (‖w (y + e) - w y‖ / h) ^ 2) (fun y hy e he => by
        have h1 := out y hy
        simp [h1.1, (h1.2 e he).1]) (fun y _ e he => by
        have n0 : ∀ t : ℝ, |t| = |ψ (y + e) - ψ y| → ‖((t / h : ℝ) : ℂ)‖ ≤ c / s := by
          intro t ht
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh, ht, div_le_iff₀ hh]
          exact (ψd1 y e he).trans (le_of_eq (by ring))
        have n1 : ‖(w (y + e) - w y) / (h : ℂ)‖ = ‖w (y + e) - w y‖ / h := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
        have n2 : ‖(w y - w (y + e)) / (h : ℂ)‖ = ‖w (y + e) - w y‖ / h := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, norm_sub_rev]
        rw [← mul_pow, norm_mul, norm_mul, n1, n2]
        have p0 : 0 ≤ ‖w (y + e) - w y‖ / h := by positivity
        exact ⟨pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (n0 _ rfl) p0) 2,
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (n0 _ (abs_sub_comm _ _)) p0) 2⟩)
    have h2 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ s ^ 2 * h ^ 2 by positivity)
    have e2 : s ^ 2 * h ^ 2 * (8 * ((∑ y ∈ A, (c / s) ^ 2 * (‖w (y + (1, 0)) - w y‖ / h) ^ 2) +
        ∑ y ∈ A, (c / s) ^ 2 * (‖w (y + (0, 1)) - w y‖ / h) ^ 2)) =
        8 * c ^ 2 * ballGrad h x (7 / 4 * s) w := by
      rw [ballGrad, ← hA, ← Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
    rw [e2] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left hen (by positivity)).trans (le_of_eq ?_))
    ring
  -- the source
  have t2 : s ^ 2 * h ^ 2 * ∑ y, ‖(ψ y : ℂ) * g y‖ ^ 2 ≤ D ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ((sumA _ (fun y => ‖g y‖ ^ 2) (fun y hy => ?_)
      fun y _ => ?_).trans (hAB (fun y => ‖g y‖ ^ 2) fun y => sq_nonneg _)) (by positivity)) hDg
    · simp [(out y hy).1]
    · rw [norm_mul, Complex.norm_of_nonneg (ψ01 y).1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (ψ01 y).1 (ψ01 y).2)
  have eqn := interior_eqn hh hs ψ w g q (Y := Y) fun y hy => heq y (by
    by_contra hcon
    exact hy (ψ0 y (by linarith)))
  rw [← hf] at eqn
  simp only [← fy] at eqn
  have key : X ≤ 7 * (D ^ 2 + D ^ 2 +
      16 * E ^ 2 * (Real.sqrt (4 * (Cg * A1)) * K * D * Real.sqrt X) +
      8 * E ^ 2 * c ^ 2 * (2 * Real.sqrt (4 * (16 * (Cl * A2)))) * (K * D ^ 2) +
      4 * Cs * Real.sqrt A1 * (K * Real.sqrt K * D * Real.sqrt X) +
      (8 * c) ^ 2 * D ^ 2 + 8 * c ^ 2 * Ce * (K * D ^ 2)) := by
    refine hX.le.trans ((interior_sum hs f _ _ _ _ _ _ eqn).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add mf t2) t3) t4) t5)
      t6) t7
  -- absorption
  have hrK : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  have hrX := Real.sqrt_nonneg X
  have key2 : X ≤ a * (K * D ^ 2) + b * (K * Real.sqrt K * D * Real.sqrt X) := by
    have i1 : K * D * Real.sqrt X ≤ K * Real.sqrt K * D * Real.sqrt X := by
      have : 0 ≤ K * D * Real.sqrt X := by positivity
      nlinarith
    have i2 := mul_le_mul_of_nonneg_left i1
      (show 0 ≤ 16 * E ^ 2 * Real.sqrt (4 * (Cg * A1)) by positivity)
    have i3 := mul_le_mul_of_nonneg_left hKD (show 0 ≤ 2 + (8 * c) ^ 2 by positivity)
    rw [ha, hb]
    linarith
  have key3 := interior_absorb hK ha0.le hX0 key2
  refine ⟨ψ, ψ01, ψ1, ?_, ?_⟩ <;> rw [← hf]
  · refine h1f'.trans ?_
    have : 0 ≤ (2 * a + b ^ 2) * (K * D ^ 2) := by positivity
    linarith
  · rw [← hX]
    refine key3.trans ?_
    have : 0 ≤ A1 * (K ^ 3 * D ^ 2) := by positivity
    linarith

/-! ### Supremum, Hölder seminorm and gradient -/

/-- The power `3/2` through the square root. -/
private lemma interior_rpow {K : ℝ} (hK : 1 ≤ K) : K ^ (3 / 2 : ℝ) = K * Real.sqrt K := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- The bounds of a solution of the second equation in (21.11) [eq:W33] with the separate powers of
`K`: `K` for the supremum, `K^{3/2}` for the Hölder seminorm and `K` for the squared gradient
(§21.4 [sub:propagate-4]). -/
private lemma interior_sharp : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (h s K : ℝ)
    (Y q : Site N → ℝ) (w g : Site N → ℂ) (x : Site N), 0 < h → 100 * h ≤ s → s ≤ 1 →
    8 ≤ h * N → 1 ≤ K → (∀ y, |Y y| ≤ 1) → GradLoc K h Y → PotLoc K h q →
    (∀ y, h * torusDist x y ≤ 2 * s →
      annLap h 1 w y - drift h Y w y - ((q y : ℝ) : ℂ) * w y = g y) →
    (∀ y, h * torusDist x y ≤ s → ‖w y‖ ≤ C * K * dataNorm h s x w g) ∧
    (∀ y y', h * torusDist x y ≤ s → h * torusDist x y' ≤ s → ‖w y - w y'‖ ≤
      C * (K * Real.sqrt K) * dataNorm h s x w g * Real.sqrt (h * torusDist y y' / s)) ∧
    ballGrad h x s w ≤ C * K * dataNorm h s x w g ^ 2 := by
  obtain ⟨C2, hC2, H2⟩ := second_le
  obtain ⟨Ce, hCe, Hen⟩ := energy_le
  obtain ⟨Cs, hCs, Hsup⟩ := sup_interp
  obtain ⟨Ch, hCh, Hhol⟩ := holder_of_h2
  refine ⟨1 + Real.sqrt (Cs * C2) + Real.sqrt (Ch * C2) + Ce, ?_, ?_⟩
  · linarith [Real.sqrt_nonneg (Cs * C2), Real.sqrt_nonneg (Ch * C2)]
  intro N _ h s K Y q w g x hh hhs hs1 hN hK hY hYg hq heq
  have hs : 0 < s := by linarith
  have hK0 : 0 < K := by linarith
  have m1 : 0 < h / s := div_pos hh hs
  have m3 : 1 ≤ h / s * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  obtain ⟨ψ, -, ψ1, h1, h2⟩ := H2 N h s K Y q w g x hh hhs hs1 hN hK hY hYg hq heq
  have hen := Hen N h s K Y q w g x hh hhs hs1 hN hK hY hq heq
  have hD0 := (interior_data (h := h) hs x w g).1
  obtain ⟨D, hD⟩ : ∃ D, D = dataNorm h s x w g := ⟨_, rfl⟩
  rw [← hD] at h1 h2 hen hD0 ⊢
  have hr1 := Real.sqrt_nonneg (Cs * C2)
  have hr2 := Real.sqrt_nonneg (Ch * C2)
  have on : ∀ y, h * torusDist x y ≤ s → (ψ y : ℂ) * w y = w y := fun y hy => by
    rw [ψ1 y (by linarith), Complex.ofReal_one, one_mul]
  refine ⟨fun y hy => ?_, fun y y' hy hy' => ?_, ?_⟩
  · have t := Hsup N (h / s) m1 m3 (fun y => (ψ y : ℂ) * w y) y
    rw [on y hy] at t
    have t2 : ‖w y‖ ^ 2 ≤ (Real.sqrt (Cs * C2) * K * D) ^ 2 := by
      refine t.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt h1)
        (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hCs.le).trans
          (le_of_eq ?_))
      rw [← Real.sqrt_mul (by positivity), show C2 * K * D ^ 2 * (C2 * K ^ 3 * D ^ 2) =
        (C2 * K ^ 2 * D ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    refine (le_of_sq_le_sq t2 (by positivity)).trans ?_
    have : 0 ≤ (1 + Real.sqrt (Ch * C2) + Ce) * (K * D) := by positivity
    linarith
  · have t := Hhol N (h / s) m1 m3 (fun y => (ψ y : ℂ) * w y) y y'
    rw [on y hy, on y' hy'] at t
    have p0 : 0 ≤ h * torusDist y y' / s := by positivity
    have t2 : ‖w y - w y'‖ ^ 2 ≤ (Real.sqrt (Ch * C2) * (K * Real.sqrt K) * D *
        Real.sqrt (h * torusDist y y' / s)) ^ 2 := by
      refine t.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt p0, Real.sq_sqrt hK0.le,
        Real.sq_sqrt (by positivity)]
      ring
    refine (le_of_sq_le_sq t2 (by positivity)).trans ?_
    have : 0 ≤ (1 + Real.sqrt (Cs * C2) + Ce) *
      ((K * Real.sqrt K) * D * Real.sqrt (h * torusDist y y' / s)) := by positivity
    linarith
  · have t : ballGrad h x s w ≤ ballGrad h x (7 / 4 * s) w :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.monotone_filter_right _ fun y _ hy => le_trans hy (by linarith))
        fun y _ _ => by positivity
    have : 0 ≤ (1 + Real.sqrt (Cs * C2) + Real.sqrt (Ch * C2)) * (K * D ^ 2) := by positivity
    linarith

/-- The exponential of the gauge is Lipschitz on `(-∞, 1]`. -/
private lemma interior_exp_sub {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    |Real.exp a - Real.exp b| ≤ Real.exp 1 * |a - b| := by
  have key : ∀ a b : ℝ, a ≤ 1 → b ≤ a → Real.exp a - Real.exp b ≤ Real.exp 1 * (a - b) := by
    intro a b ha hab
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp a * Real.exp (b - a) = Real.exp b := by
      rw [← Real.exp_add, add_sub_cancel]
    have h3 := Real.exp_le_exp.mpr ha
    nlinarith [Real.exp_pos a]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key b a hb h

/-- The squared gradient of `e^Y w` from the supremum and the gradient of `w`; the first differences
of the gauge enter through their fourth norm (§21.4 [sub:propagate-4]). -/
private lemma interior_product {h s K S D : ℝ} (hh : 0 < h) (hs1 : s ≤ 1) (hS : 0 ≤ S)
    (hD : 0 ≤ D) {Y : Site N → ℝ} (hY : ∀ y, |Y y| ≤ 1) (hYg : GradLoc K h Y)
    (x : Site N) (v w : Site N → ℂ)
    (hv : ∀ y, v y = (Real.exp (Y y) : ℂ) * w y) (hw : ∀ y, h * torusDist x y ≤ s → ‖w y‖ ≤ S)
    (hm : h ^ 2 * ∑ y with h * torusDist x y ≤ s, ‖w y‖ ^ 2 ≤ D ^ 2) :
    ballGrad h x s v ≤ Real.exp 1 ^ 2 *
      (2 * ballGrad h x s w + 4 * (Real.sqrt K * (S * D))) := by
  set A := Finset.univ.filter fun y : Site N => h * torusDist x y ≤ s with hA
  obtain ⟨β, hβ⟩ : ∃ β : Site N → Site N → ℝ, ∀ e y, β e y = |Y (y + e) - Y y| / h :=
    ⟨_, fun _ _ => rfl⟩
  have pt : ∀ e y, y ∈ A → ‖v (y + e) - v y‖ ^ 2 ≤ Real.exp 1 ^ 2 *
      (2 * ‖w (y + e) - w y‖ ^ 2 + 2 * (h ^ 2 * (β e y ^ 2 * ‖w y‖ ^ 2))) := by
    intro e y _
    have e1 : v (y + e) - v y = (Real.exp (Y (y + e)) : ℂ) * (w (y + e) - w y) +
        ((Real.exp (Y (y + e)) - Real.exp (Y y) : ℝ) : ℂ) * w y := by
      rw [hv, hv]
      push_cast
      ring
    have y1 := (abs_le.mp (hY (y + e))).2
    have y2 := (abs_le.mp (hY y)).2
    have n1 : ‖(Real.exp (Y (y + e)) : ℂ) * (w (y + e) - w y)‖ ≤
        Real.exp 1 * ‖w (y + e) - w y‖ := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr y1) (norm_nonneg _)
    have n2 : ‖((Real.exp (Y (y + e)) - Real.exp (Y y) : ℝ) : ℂ) * w y‖ ≤
        Real.exp 1 * (h * β e y * ‖w y‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hβ, mul_div_cancel₀ _ hh.ne', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (interior_exp_sub y1 y2) (norm_nonneg _)
    rw [e1]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add n1 n2))
      2).trans ?_
    linarith [sq_nonneg (Real.exp 1 * ‖w (y + e) - w y‖ - Real.exp 1 * (h * β e y * ‖w y‖))]
  have hw4 : h ^ 2 * ∑ y ∈ A, (‖w y‖ ^ 2) ^ 2 ≤ (S * D) ^ 2 := by
    have h1 : ∑ y ∈ A, (‖w y‖ ^ 2) ^ 2 ≤ S ^ 2 * ∑ y ∈ A, ‖w y‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [sq (‖w y‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (hw y (Finset.mem_filter.mp hy).2) 2) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg h),
      mul_le_mul_of_nonneg_left hm (sq_nonneg S)]
  have one : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      h ^ 2 * ∑ y ∈ A, β e y ^ 2 * ‖w y‖ ^ 2 ≤ Real.sqrt K * (S * D) := by
    intro e he
    have hb : h ^ 2 * ∑ y ∈ A, β e y ^ 4 ≤ K := by
      refine le_trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _
          fun y _ hy => le_trans hy hs1) fun y _ _ => by positivity)) (sq_nonneg h)) (hYg x)
      rw [hβ, div_pow, Even.pow_abs (by decide), ← div_pow]
      rcases he with rfl | rfl
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    refine (interior_cs hh A (β e) _ hb hw4).trans (le_of_eq ?_)
    rw [Real.sqrt_sq (mul_nonneg hS hD)]
  have sum := Finset.sum_le_sum fun y hy => add_le_add (pt (1, 0) y hy) (pt (0, 1) y hy)
  unfold ballGrad
  rw [← hA]
  refine sum.trans ?_
  have e2 : ∑ y ∈ A, (Real.exp 1 ^ 2 * (2 * ‖w (y + (1, 0)) - w y‖ ^ 2 +
      2 * (h ^ 2 * (β (1, 0) y ^ 2 * ‖w y‖ ^ 2))) + Real.exp 1 ^ 2 *
      (2 * ‖w (y + (0, 1)) - w y‖ ^ 2 + 2 * (h ^ 2 * (β (0, 1) y ^ 2 * ‖w y‖ ^ 2)))) =
      Real.exp 1 ^ 2 * (2 * (∑ y ∈ A, (‖w (y + (1, 0)) - w y‖ ^ 2 + ‖w (y + (0, 1)) - w y‖ ^ 2)) +
        2 * (h ^ 2 * (∑ y ∈ A, β (1, 0) y ^ 2 * ‖w y‖ ^ 2) +
          h ^ 2 * ∑ y ∈ A, β (0, 1) y ^ 2 * ‖w y‖ ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith [one (1, 0) (Or.inl rfl), one (0, 1) (Or.inr rfl)]

/-- (21.1) [eq:W25] for one gauge `Y` and one potential `q` with local bounds `K`
(§21.4 [sub:propagate-4]). -/
theorem interior_gauge : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h s K m₀ : ℝ) (Y Z q : Site N → ℝ)
    (v f : Site N → ℂ) (x : Site N), 0 < h → 100 * h ≤ s → s ≤ 1 → 8 ≤ h * N → 1 ≤ K →
    (∀ y, |Y y| ≤ 1) → GradLoc K h Y → PotLoc K h q → BondExp h m₀ Y Z q →
    (∀ y, h * torusDist x y ≤ 2 * s → annPen h 1 m₀ Z v y = f y) →
    InteriorOK (C * K ^ (3 / 2 : ℝ)) h s x Y v f := by
  obtain ⟨C, hC, H⟩ := interior_sharp
  obtain ⟨Cg, hCg, Hg⟩ := gauge_holder
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ Real.one_le_exp zero_le_one
  have hE0 : 0 < E := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨E ^ 4 * C * (6 + Cg), by positivity, ?_⟩
  intro N _ h s K m₀ Y Z q v f x hh hhs hs1 hN hK hY hYg hq hb hv
  have hs : 0 < s := by linarith
  have hK0 : 0 < K := by linarith
  have hrK : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  have hEY : ∀ y, Real.exp (Y y) ≤ E := fun y => by
    rw [hE]
    exact Real.exp_le_exp.mpr (abs_le.mp (hY y)).2
  have hEY' : ∀ y, Real.exp (-Y y) ≤ E := fun y => by
    rw [hE]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hY y)).1])
  obtain ⟨w, hw⟩ : ∃ w : Site N → ℂ, w = unGauge Y v := ⟨_, rfl⟩
  have vw : ∀ y, v y = (Real.exp (Y y) : ℂ) * w y := fun y => by
    rw [hw, unGauge, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  obtain ⟨g, hg⟩ : ∃ g : Site N → ℂ, g = unGauge Y f := ⟨_, rfl⟩
  have heq : ∀ y, h * torusDist x y ≤ 2 * s →
      annLap h 1 w y - drift h Y w y - ((q y : ℝ) : ℂ) * w y = g y := fun y hy => by
    rw [hw, drift_equation hh.ne' hb v y, hv y hy, hg, unGauge]
  -- the data of `w`
  have ball : ∀ u : Site N → ℂ, Real.sqrt (ballSq h x (2 * s) (unGauge Y u)) ≤
      E * Real.sqrt (ballSq h x (2 * s) u) := by
    intro u
    rw [← Real.sqrt_sq hE0.le, ← Real.sqrt_mul (sq_nonneg E)]
    refine Real.sqrt_le_sqrt ?_
    rw [ballSq, ballSq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [unGauge, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (hEY' y) 2)
      (sq_nonneg _)
  have data : dataNorm h s x w g ≤ E * dataNorm h s x v f := by
    rw [hw, hg, dataNorm, dataNorm]
    have b1 := mul_le_mul_of_nonneg_left (ball v) (inv_nonneg.mpr hs.le)
    have b2 := mul_le_mul_of_nonneg_left (ball f) hs.le
    linarith
  obtain ⟨h1, h2, h3⟩ := H N h s K Y q w g x hh hhs hs1 hN hK hY hYg hq heq
  obtain ⟨hD0, hDw, -⟩ := interior_data (h := h) hs x w g
  have hD0' := (interior_data (h := h) hs x v f).1
  obtain ⟨D, hD⟩ : ∃ D, D = dataNorm h s x v f := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = dataNorm h s x w g := ⟨_, rfl⟩
  rw [← hD'] at h1 h2 h3 hD0 hDw data
  rw [← hD] at data hD0'
  have sup : ∀ y, h * torusDist x y ≤ s → ‖w y‖ ≤ C * K * (E * D) := fun y hy =>
    (h1 y hy).trans (mul_le_mul_of_nonneg_left data (by positivity))
  have grad : ballGrad h x s w ≤ C * K * (E * D) ^ 2 :=
    h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 data 2) (by positivity))
  -- the constants
  have E14 : E ^ 2 ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
  have big : ∀ c : ℝ, 0 ≤ c → c ≤ (6 + Cg) ^ 2 →
      E ^ 4 * C * c * (K ^ 3 * D ^ 2) ≤ (E ^ 4 * C * (6 + Cg) * (K * Real.sqrt K) * D) ^ 2 := by
    intro c c0 hc
    have e1 : (E ^ 4 * C * (6 + Cg) * (K * Real.sqrt K) * D) ^ 2 =
        (E ^ 4 * C) ^ 2 * (6 + Cg) ^ 2 * (K ^ 3 * D ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow K, Real.sq_sqrt hK0.le]
      ring
    rw [e1]
    have h5 : 1 ≤ E ^ 4 * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hC
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_self_pow₀ h5 two_ne_zero) hc c0
      (sq_nonneg _)) (by positivity)
  have six : (6 : ℝ) ≤ (6 + Cg) ^ 2 := by nlinarith
  rw [interior_rpow hK]
  refine ⟨fun y hy => ?_, fun y y' hy hy' => ?_, ?_, ?_⟩ <;> rw [← hD]
  · -- the supremum
    rw [vw, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul (hEY y) (sup y hy) (norm_nonneg _) hE0.le).trans ?_
    have i1 : K ≤ K * Real.sqrt K := le_mul_of_one_le_right hK0.le hrK
    have i2 : 1 * E ^ 2 ≤ (6 + Cg) * E ^ 4 := mul_le_mul (by linarith) E14 (sq_nonneg _)
      (by linarith)
    have i3 := mul_le_mul i2 i1 hK0.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left i3 (mul_nonneg hC0.le hD0')]
  · -- the Hölder seminorm
    set r := Real.sqrt (h * torusDist y y' / s) with hr
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have d0 : 0 ≤ h * torusDist y y' := by positivity
    have dr : h * torusDist y y' ≤ h * torusDist y y' / s := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right d0 hs1
    have gauge : |Y y - Y y'| ≤ (2 + Cg) * (Real.sqrt K * r) := by
      rcases le_total (h * torusDist y y') 1 with hd | hd
      · have h5 := Hg N h K Y hh (by linarith) (by linarith) hK0.le hYg y y' hd
        have h6 : K ^ (1 / 4 : ℝ) ≤ Real.sqrt K := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
        have h7 : Real.sqrt (h * torusDist y y') ≤ r := Real.sqrt_le_sqrt dr
        have h8 := mul_le_mul_of_nonneg_left (mul_le_mul h6 h7 (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)) hCg.le
        have : 0 ≤ Real.sqrt K * r := by positivity
        linarith
      · have h5 : 1 ≤ r := Real.one_le_sqrt.mpr (hd.trans dr)
        have h6 : |Y y - Y y'| ≤ 2 := by
          have y1 := abs_le.mp (hY y)
          have y2 := abs_le.mp (hY y')
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h7 : 1 ≤ Real.sqrt K * r := one_le_mul_of_one_le_of_one_le hrK h5
        have := mul_le_mul_of_nonneg_left h7 hCg.le
        linarith
    have e1 : v y - v y' = (Real.exp (Y y) : ℂ) * (w y - w y') +
        ((Real.exp (Y y) - Real.exp (Y y') : ℝ) : ℂ) * w y' := by
      rw [vw, vw]
      push_cast
      ring
    have n1 : ‖(Real.exp (Y y) : ℂ) * (w y - w y')‖ ≤
        E * (C * (K * Real.sqrt K) * (E * D) * r) := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (hEY y) ((h2 y y' hy hy').trans ?_) (norm_nonneg _) hE0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left data (by positivity)) r0
    have n2 : ‖((Real.exp (Y y) - Real.exp (Y y') : ℝ) : ℂ) * w y'‖ ≤
        E * ((2 + Cg) * (Real.sqrt K * r)) * (C * K * (E * D)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ (sup y' hy') (norm_nonneg _) (by positivity)
      refine (interior_exp_sub (abs_le.mp (hY y)).2 (abs_le.mp (hY y')).2).trans ?_
      rw [← hE]
      exact mul_le_mul_of_nonneg_left gauge hE0.le
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
    have i2 : (3 + Cg) * E ^ 2 ≤ (6 + Cg) * E ^ 4 := mul_le_mul (by linarith) E14 (sq_nonneg _)
      (by linarith)
    have i3 := mul_le_mul_of_nonneg_right i2
      (show 0 ≤ C * (K * Real.sqrt K) * D * r by positivity)
    linarith
  · -- the gradient of `e^{-Y} v`
    rw [← hw]
    refine grad.trans (le_trans ?_ (big 1 zero_le_one (by linarith)))
    have i1 : E ^ 2 * K ≤ E ^ 4 * K ^ 3 :=
      mul_le_mul E14 (le_self_pow₀ hK three_ne_zero) hK0.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left i1 (show 0 ≤ C * D ^ 2 by positivity)]
  · -- the gradient of `v`
    have mass : h ^ 2 * ∑ y with h * torusDist x y ≤ s, ‖w y‖ ^ 2 ≤ (E * D) ^ 2 := by
      refine le_trans ?_ (hDw.trans (pow_le_pow_left₀ hD0 data 2))
      refine mul_le_mul (pow_le_pow_left₀ hh.le ((le_div_iff₀ hs).mpr
        (mul_le_of_le_one_right hh.le hs1)) 2) ?_ (by positivity) (sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _
        fun y _ hy => le_trans hy (by linarith)) fun y _ _ => sq_nonneg _
    have t := interior_product hh hs1 (show 0 ≤ C * K * (E * D) by positivity)
      (show 0 ≤ E * D by positivity) hY hYg x v w vw sup mass
    rw [← hE] at t
    refine t.trans (le_trans ?_ (big 6 (by norm_num) six))
    have i1 : K ≤ K ^ 3 := le_self_pow₀ hK three_ne_zero
    have i2 : Real.sqrt K * K ≤ K ^ 3 := by
      have h5 : Real.sqrt K ≤ K := Real.sqrt_le_self_iff.mpr (Or.inr hK)
      have h6 := mul_le_mul_of_nonneg_right h5 hK0.le
      exact (h6.trans (le_of_eq (sq K).symm)).trans (pow_le_pow_right₀ hK (by norm_num))
    have g1 := mul_le_mul_of_nonneg_left grad (show 0 ≤ E ^ 2 * 2 by positivity)
    have g2 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ E ^ 4 * C * D ^ 2 * 2 by positivity)
    have g3 := mul_le_mul_of_nonneg_left i2 (show 0 ≤ E ^ 4 * C * D ^ 2 * 4 by positivity)
    linarith

end AndersonEdge.Annular
