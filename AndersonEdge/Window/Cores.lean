module

public import AndersonEdge.Action.Lattice
public import AndersonEdge.Schur.Trace

/-!
# The mass of a state in a small ball

The deterministic estimate in the proof of (5.10) [pt:smallcores], for one multiplier with a lower
form bound, and the two sources of such a multiplier. §12.2 uses the one from (3.2) [gauge:close].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- A multiplier with the constant `W` on `D`: the part of (3.3) [gauge:moment-form] that the proof
of (5.10) [pt:smallcores] uses. -/
def CoreGauge (lam h W : ℝ) (D : Finset Plane) (ω Y : Plane → ℝ) : Prop :=
  (∀ x ∈ D, Real.exp (2 * |Y x|) ≤ W) ∧ ∀ v : Plane → ℂ, (∀ x ∉ D, v x = 0) →
    W⁻¹ * kinetic h v - W * mass v ≤ localForm lam h ω (gaugeMul Y v)

/-! ### Sums and squares -/

/-- The squared norm is nonnegative. -/
private lemma cores_mass_nonneg (v : Plane → ℂ) : 0 ≤ mass v :=
  tsum_nonneg fun _ => sq_nonneg _

/-- The form `d_h` of (3.1) [gauge:units] is nonnegative. -/
private lemma cores_kinetic_nonneg (h : ℝ) (v : Plane → ℂ) : 0 ≤ kinetic h v :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The square of side `2r + 1` about `z` is the ball of radius `r` in the max distance. -/
private lemma cores_mem_ball (z y : Plane) (r : ℕ) :
    y ∈ square (z.1 - r, z.2 - r) (2 * r + 1) ↔ planeDist y z ≤ r := by
  simp only [square, Finset.mem_product, Finset.mem_Ico, planeDist]
  push_cast
  omega

/-- A square of side `m` has `m²` sites. -/
private lemma cores_card (a : Plane) (m : ℕ) : (square a m).card = m ^ 2 := by
  simp only [square, Finset.card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  ring

/-! ### The parts of the localization identity (4.5) [fmm:ims] -/

/-- A site has at most four neighbours in a finite set. -/
private lemma cores_row (E : Finset Plane) (x : Plane) :
    ∑ y : E, (if (x.1 - y.val.1).natAbs + (x.2 - y.val.2).natAbs = 1 then (1 : ℝ) else 0) ≤ 4 := by
  rw [Finset.sum_coe_sort E
    fun y : Plane => if (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 then (1 : ℝ) else 0,
    Finset.sum_boole]
  have h : (E.filter fun y => (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1) ⊆
      {x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1)} := fun y hy => by
    have h1 := (Finset.mem_filter.1 hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    omega
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_le_four

/-- The matrix of `c - H` on a finite set: it is self-adjoint, off the diagonal it lives on the
bonds, and a row agrees with the plane operator of (2.2) [eq:model] if the vector vanishes at the
neighbours outside the set. -/
private lemma cores_matrix (M c : ℝ) (ω : Plane → ℝ) (E : Finset Plane) :
    ∃ K : Matrix E E ℂ, K.IsHermitian ∧
      (∀ x y : E, x ≠ y → ‖K x y‖ ≤
        if (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1 then 1 else 0) ∧
      ∀ (v : Plane → ℂ) (x : E),
        (∀ y : Plane, (x.val.1 - y.1).natAbs + (x.val.2 - y.2).natAbs = 1 → y ∉ E → v y = 0) →
        K.mulVec (fun y : E => v y) x = c * v x - planeApply M ω v x := by
  classical
  refine ⟨Matrix.of fun x y : E => if x = y then ((c - ω x / Real.sqrt M : ℝ) : ℂ)
    else if (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1 then -1 else 0, ?_, ?_, ?_⟩
  · refine Matrix.IsHermitian.ext fun x y => ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp only [Matrix.of_apply, ite_true]
      exact Complex.conj_ofReal _
    · have e : (y.val.1 - x.val.1).natAbs + (y.val.2 - x.val.2).natAbs =
          (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs := by omega
      simp only [Matrix.of_apply, ite_eq_right hxy, ite_eq_right hxy.symm, e]
      split_ifs <;> simp
  · intro x y hxy
    simp only [Matrix.of_apply, ite_eq_right hxy]
    split_ifs <;> simp
  · intro v x hx
    have split : ∀ y : E, (Matrix.of fun x y : E =>
        if x = y then ((c - ω x / Real.sqrt M : ℝ) : ℂ)
        else if (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1 then -1 else 0)
          x y * v y =
        (if x = y then ((c - ω x / Real.sqrt M : ℝ) : ℂ) * v x else 0) -
          (if (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1 then v y else 0) := by
      intro y
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · simp only [Matrix.of_apply, ite_eq_right hxy]
        split_ifs <;> simp
    have nbr : (∑ y : E,
        if (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1 then v y else 0) =
        v (x.val + (1, 0)) + v (x.val - (1, 0)) + v (x.val + (0, 1)) + v (x.val - (0, 1)) := by
      rw [Finset.sum_coe_sort E fun y : Plane =>
        if (x.val.1 - y.1).natAbs + (x.val.2 - y.2).natAbs = 1 then v y else 0, ← Finset.sum_filter]
      have mem : ∀ y : Plane,
          y ∈ ({x.val + (1, 0), x.val - (1, 0), x.val + (0, 1), x.val - (0, 1)} : Finset Plane) ↔
            (x.val.1 - y.1).natAbs + (x.val.2 - y.2).natAbs = 1 := fun y => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        omega
      rw [Finset.sum_subset
        (s₂ := {x.val + (1, 0), x.val - (1, 0), x.val + (0, 1), x.val - (0, 1)})
        (fun y hy => (mem y).2 (Finset.mem_filter.1 hy).2)
        (fun y hy hn => hx y ((mem y).1 hy)
          fun hE => hn (Finset.mem_filter.2 ⟨hE, (mem y).1 hy⟩)),
        Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      all_goals
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        omega
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun y _ => split y, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ x), nbr, planeApply]
    push_cast
    ring

/-- The boundary term of (4.5) [fmm:ims] is at most `b/2` times the mass if every row of the
squared differences of the cutoff, weighted by the matrix, is at most `b`. -/
private lemma cores_cross {n : Type*} [Fintype n] {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (w : n → ℝ) (g : n → ℂ) {b : ℝ} (hb : ∀ x, ∑ y, (w x - w y) ^ 2 * ‖K x y‖ ≤ b) :
    -(∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (g x) * g y).re) / 2 ≤
      b / 2 * ∑ x, ‖g x‖ ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p : n → n → ℝ, ∀ x y, p x y = (w x - w y) ^ 2 * ‖K x y‖ :=
    ⟨_, fun _ _ => rfl⟩
  have hsym : ∀ x y, p y x = p x y := fun x y => by
    have e : ‖K y x‖ = ‖K x y‖ := by rw [← hK.apply x y, norm_star]
    rw [hp, hp, e]
    ring
  have h1 : ∀ x y, -((w x - w y) ^ 2 * (K x y * star (g x) * g y).re) ≤
      p x y * ‖g x‖ ^ 2 / 2 + p x y * ‖g y‖ ^ 2 / 2 := by
    intro x y
    have h2 : -(K x y * star (g x) * g y).re ≤ ‖K x y‖ * (‖g x‖ * ‖g y‖) := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq ?_)
      rw [norm_mul, norm_mul, norm_star, mul_assoc]
    have h3 : ‖g x‖ * ‖g y‖ ≤ (‖g x‖ ^ 2 + ‖g y‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g x‖ - ‖g y‖)]
    have h4 := mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (sq_nonneg (w x - w y))
    rw [hp]
    linarith
  have hswap : ∑ x, ∑ y, p x y * ‖g y‖ ^ 2 / 2 = ∑ x, ∑ y, p x y * ‖g x‖ ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
  have hrow : ∑ x, ∑ y, p x y * ‖g x‖ ^ 2 / 2 ≤ b / 2 * ∑ x, ‖g x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h5 : ∑ y, p x y ≤ b := by simpa only [hp] using hb x
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖g x‖)
    linarith
  have htot : -(∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (g x) * g y).re) ≤
      (∑ x, ∑ y, p x y * ‖g x‖ ^ 2 / 2) + ∑ x, ∑ y, p x y * ‖g y‖ ^ 2 / 2 := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
  rw [hswap] at htot
  linarith

/-- The cutoff in the proof of (5.10) [pt:smallcores]: one on the ball of radius `R`, zero from
radius `R + ⌈1/h⌉` on, with steps of size at most `h` along bonds. -/
private lemma cores_cutoff {h : ℝ} (hh : 0 < h) (z : Plane) (R : ℕ) : ∃ χ : Plane → ℝ,
    (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧ (∀ y, planeDist y z ≤ R → χ y = 1) ∧
      (∀ y, χ y ≠ 0 → planeDist y z < R + formLen h) ∧
      ∀ x y : Plane, (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 → |χ x - χ y| ≤ h := by
  have hL : 1 / h ≤ (formLen h : ℝ) := Nat.le_ceil _
  have hL0 : (0 : ℝ) < formLen h := lt_of_lt_of_le (by positivity) hL
  refine ⟨fun y => max 0 (min 1 (((R : ℝ) + formLen h - planeDist y z) / formLen h)),
    fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _), fun y hy => ?_,
    fun y hy => ?_, fun x y hxy => ?_⟩
  · have h1 : (planeDist y z : ℝ) ≤ R := by exact_mod_cast hy
    have h2 : (1 : ℝ) ≤ ((R : ℝ) + formLen h - planeDist y z) / formLen h := by
      rw [one_le_div hL0]
      linarith
    simp only [min_eq_left h2, max_eq_right zero_le_one]
  · by_contra hc
    refine hy ?_
    have h1 : (R : ℝ) + formLen h ≤ planeDist y z := by exact_mod_cast not_lt.1 hc
    have h2 : ((R : ℝ) + formLen h - planeDist y z) / formLen h ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le
    simp only [min_eq_right (h2.trans zero_le_one), max_eq_left h2]
  · have h1 : planeDist x z ≤ planeDist y z + 1 ∧ planeDist y z ≤ planeDist x z + 1 := by
      simp only [planeDist]
      omega
    have h2 : |(planeDist y z : ℝ) - planeDist x z| ≤ 1 := by
      have a : (planeDist x z : ℝ) ≤ planeDist y z + 1 := by exact_mod_cast h1.1
      have b : (planeDist y z : ℝ) ≤ planeDist x z + 1 := by exact_mod_cast h1.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : (1 : ℝ) / formLen h ≤ h := by
      rw [div_le_iff₀ hL0, mul_comm]
      exact (div_le_iff₀ hh).1 hL
    simp only [max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, Nat.abs_cast,
      sub_sub_sub_cancel_left]
    exact (div_le_div_of_nonneg_right h2 hL0.le).trans h3

/-! ### The two sources of the multiplier -/

/-- The multiplier of (3.3) [gauge:moment-form] has the constant given by the least weight. -/
theorem coreGauge_of_weight {lam h : ℝ} (hh : 0 < h) (D : Finset Plane) (ω : Plane → ℝ) :
    ∃ Y, CoreGauge lam h (formWeight lam h D ω) D ω Y := by
  obtain ⟨_, Y, hY, _, hf⟩ := (formWeight_spec hh D ω).2 le_rfl
  exact ⟨Y, hY, fun v hv => (hf v hv).1⟩

/-! ### The estimate -/

/-- The estimate in the proof of (5.10) [pt:smallcores] on one square: a vector of mass at most one
that solves the eigenvalue equation in a ball of radius `R + ⌈1/h⌉` at the energy `B_λ - u h²`, with
`u ≤ T`, has mass at most `C h (R + 1) √T W³` in the ball of radius `R`. -/
theorem core_mass_le : ∃ C : ℝ, 0 < C ∧ ∀ lam h W T u : ℝ, 0 < lam → 0 < h → h ≤ 1 → 1 ≤ W →
    1 ≤ T → u ≤ T → ∀ (ω Y : Plane → ℝ) (z : Plane) (R : ℕ) (D : Finset Plane),
    (∀ y, planeDist y z ≤ R + formLen h → y ∈ D) → CoreGauge lam h W D ω Y → ∀ ψ : Plane → ℂ,
    Memℓp ψ 2 → mass ψ ≤ 1 → (∀ y ∈ D, planeApply (invDisorder lam) ω ψ y =
      ((shiftedEdge lam - u * h ^ 2 : ℝ) : ℂ) * ψ y) →
      planeBlock ψ z R ^ 2 ≤ C * (h * (R + 1) * Real.sqrt T) * W ^ 3 := by
  refine ⟨3, by norm_num, fun lam h W T u _ hh _ hW hT huT ω Y z R D hD hG ψ hψ hm heq => ?_⟩
  have hW0 : 0 < W := by linarith
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨χ, hχ0, hχ1, hχR, hχs, hχL⟩ := cores_cutoff hh z R
  -- the ball of radius `R + ⌈1/h⌉` and the cut off vector
  obtain ⟨E, hmemE⟩ : ∃ E : Finset Plane, ∀ y, y ∈ E ↔ planeDist y z ≤ R + formLen h :=
    ⟨_, fun y => cores_mem_ball z y (R + formLen h)⟩
  have hED : ∀ y ∈ E, y ∈ D := fun y hy => hD y ((hmemE y).1 hy)
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℂ, ∀ y, v y = (χ y : ℂ) * ψ y := ⟨_, fun _ => rfl⟩
  have hvsupp : ∀ y ∉ E, v y = 0 := by
    intro y hy
    have h0 : χ y = 0 := by
      by_contra hc
      exact hy ((hmemE y).2 (hχs y hc).le)
    rw [hv, h0, Complex.ofReal_zero, zero_mul]
  have hψs : Summable fun y => ‖ψ y‖ ^ 2 := by
    simpa using (memℓp_gen_iff (p := 2) (by norm_num)).1 hψ
  have hψE : ∑ y ∈ E, ‖ψ y‖ ^ 2 ≤ 1 := (hψs.sum_le_tsum E fun _ _ => sq_nonneg _).trans hm
  have hvnorm : ∀ y, ‖v y‖ = χ y * ‖ψ y‖ := fun y => by
    rw [hv, norm_mul, Complex.norm_of_nonneg (hχ0 y)]
  have hvψ : ∀ y, ‖v y‖ ^ 2 ≤ ‖ψ y‖ ^ 2 := fun y => by
    rw [hvnorm]
    exact pow_le_pow_left₀ (mul_nonneg (hχ0 y) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)) 2
  have hmv : mass v = ∑ y ∈ E, ‖v y‖ ^ 2 := tsum_eq_sum fun y hy => by simp [hvsupp y hy]
  have hmv1 : mass v ≤ 1 := hmv ▸ (Finset.sum_le_sum fun y _ => hvψ y).trans hψE
  -- the localization identity
  obtain ⟨K, hK, hKnorm, hKrow⟩ := cores_matrix (invDisorder lam) (shiftedEdge lam) ω E
  have hform : localForm lam h ω v = (h ^ 2)⁻¹ *
      (∑ x : E, star ((χ x : ℂ) * ψ x) * K.mulVec (fun y : E => (χ y : ℂ) * ψ y) x).re := by
    have e : (fun y : E => (χ y : ℂ) * ψ y) = fun y : E => v y := funext fun y => (hv y).symm
    rw [localForm, tsum_eq_sum (s := E) fun x hx => by simp [hvsupp x hx],
      ← Finset.sum_coe_sort E]
    refine congrArg (fun t : ℂ => (h ^ 2)⁻¹ * t.re) (Finset.sum_congr rfl fun x _ => ?_)
    rw [e, hKrow v x fun y _ hy => hvsupp y hy, hv]
  have hmain : (∑ x : E, ((χ x ^ 2 : ℝ) : ℂ) * star (ψ x) *
      K.mulVec (fun y : E => ψ y) x).re = u * h ^ 2 * mass v := by
    have hx : ∀ x : E, ((χ x ^ 2 : ℝ) : ℂ) * star (ψ x) * K.mulVec (fun y : E => ψ y) x =
        ((u * h ^ 2 * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      by_cases h0 : χ x = 0
      · simp [h0, hvnorm]
      have hx' := hχs _ h0
      have hnb : ∀ y : Plane, (x.val.1 - y.1).natAbs + (x.val.2 - y.2).natAbs = 1 → y ∉ E →
          ψ y = 0 := by
        intro y hy hyE
        refine absurd ((hmemE y).2 ?_) hyE
        simp only [planeDist] at hx' ⊢
        omega
      have e1 : (shiftedEdge lam : ℂ) * ψ x - ((shiftedEdge lam - u * h ^ 2 : ℝ) : ℂ) * ψ x =
          ((u * h ^ 2 : ℝ) : ℂ) * ψ x := by
        push_cast
        ring
      have e2 : star (ψ x) * ψ x = ((‖ψ x‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' _
      rw [hKrow ψ x hnb, heq x (hED x x.property), e1, hvnorm]
      push_cast
      linear_combination (χ x : ℂ) ^ 2 * (u : ℂ) * (h : ℂ) ^ 2 * e2
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Complex.ofReal_sum, Complex.ofReal_re,
      ← Finset.mul_sum, Finset.sum_coe_sort E fun y => ‖v y‖ ^ 2, ← hmv]
  have hrow : ∀ x : E, ∑ y : E, (χ x - χ y) ^ 2 * ‖K x y‖ ≤ 4 * h ^ 2 := by
    intro x
    have h1 : ∀ y : E, (χ x - χ y) ^ 2 * ‖K x y‖ ≤ h ^ 2 *
        (if (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1 then 1 else 0) := by
      intro y
      rcases eq_or_ne x y with rfl | hxy
      · simp
      refine (mul_le_mul_of_nonneg_left (hKnorm x y hxy) (sq_nonneg _)).trans ?_
      split_ifs with hadj
      · rw [mul_one, mul_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hχL _ _ hadj) 2
      · simp
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [← Finset.mul_sum, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (cores_row E x) (sq_nonneg h)
  have hcross := cores_cross hK (fun x : E => χ x) (fun x : E => ψ x) hrow
  have hQ : localForm lam h ω v ≤ T + 2 := by
    rw [hform, localization_identity hK (fun x : E => χ x) (fun x : E => ψ x), hmain,
      inv_mul_le_iff₀ (by positivity)]
    have h1 : u * mass v ≤ T :=
      (mul_le_mul_of_nonneg_right huT (cores_mass_nonneg v)).trans
        (mul_le_of_le_one_right hT0 hmv1)
    have h2 : ∑ x : E, ‖ψ x‖ ^ 2 ≤ 1 := by
      rw [Finset.sum_coe_sort E fun y => ‖ψ y‖ ^ 2]
      exact hψE
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    linarith
  -- the vector without its multiplier
  obtain ⟨f, hf⟩ : ∃ f : Plane → ℂ, ∀ y, f y = (Real.exp (-Y y) : ℂ) * v y :=
    ⟨_, fun _ => rfl⟩
  have hgf : gaugeMul Y f = v := funext fun y => by
    rw [gaugeMul, hf, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hfsupp : ∀ y ∉ E, f y = 0 := fun y hy => by rw [hf, hvsupp y hy, mul_zero]
  obtain ⟨hGb, hGform⟩ := hG
  have hfnorm : ∀ y, ‖f y‖ = Real.exp (-Y y) * ‖v y‖ := fun y => by
    rw [hf, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : ∀ y ∈ E, ∀ t : ℝ, t ≤ |Y y| → Real.exp t ^ 2 ≤ W := fun y hy t ht => by
    rw [← Real.exp_natCast_mul]
    exact (Real.exp_le_exp.2 (by push_cast; linarith)).trans (hGb y (hED y hy))
  have hfψ : ∀ y ∈ E, ‖f y‖ ^ 2 ≤ W * ‖ψ y‖ ^ 2 := fun y hy => by
    rw [hfnorm, mul_pow]
    exact mul_le_mul (hexp y hy _ (neg_le_abs _)) (hvψ y) (sq_nonneg _) hW0.le
  have hmf : mass f = ∑ y ∈ E, ‖f y‖ ^ 2 := tsum_eq_sum fun y hy => by simp [hfsupp y hy]
  have hmfW : mass f ≤ W := by
    rw [hmf]
    refine (Finset.sum_le_sum hfψ).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hW0.le hψE
  have hfℓ : Memℓp f 2 :=
    memℓp_gen (summable_of_ne_finset_zero (s := E) fun y hy => by simp [hfsupp y hy])
  have hdf : kinetic h f ≤ 4 * T * W ^ 3 := by
    have h1 := hGform f fun y hy => hfsupp y fun hE => hy (hED y hE)
    rw [hgf] at h1
    have h2 : W⁻¹ * kinetic h f ≤ T + 2 + W ^ 2 := by
      have h3 : W * mass f ≤ W ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hmfW hW0.le
      linarith
    rw [inv_mul_le_iff₀ hW0] at h2
    have a : T ≤ T * W ^ 2 := le_mul_of_one_le_right hT0 (one_le_pow₀ hW)
    have b : W ^ 2 ≤ T * W ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hT
    have c : 1 ≤ T * W ^ 2 := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hW)
    have d : T + 2 + W ^ 2 ≤ 4 * T * W ^ 2 := by linarith
    exact h2.trans ((mul_le_mul_of_nonneg_left d hW0.le).trans_eq (by ring))
  have hquart : ∑ y ∈ E, ‖f y‖ ^ 4 ≤ 2 * h ^ 2 * T * W ^ 4 := by
    have h1 := meshQuart_le hh hfℓ
    have h2 : meshQuart h f = (h ^ 2)⁻¹ * ∑ y ∈ E, ‖f y‖ ^ 4 := by
      rw [meshQuart, tsum_eq_sum (s := E) fun y hy => by simp [hfsupp y hy]]
    rw [h2, inv_mul_le_iff₀ (by positivity)] at h1
    have h3 : mass f * kinetic h f ≤ W * (4 * T * W ^ 3) :=
      mul_le_mul hmfW hdf (cores_kinetic_nonneg _ _) hW0.le
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg h)
    linarith
  -- Cauchy–Schwarz on the ball of radius `R`
  obtain ⟨B, hmemB, hcard⟩ : ∃ B : Finset Plane,
      (∀ y, y ∈ B ↔ planeDist y z ≤ R) ∧ B.card = (2 * R + 1) ^ 2 :=
    ⟨_, fun y => cores_mem_ball z y R, cores_card _ _⟩
  have hBE : B ⊆ E := fun y hy =>
    (hmemE y).2 (le_trans ((hmemB y).1 hy) (Nat.le_add_right _ _))
  have hblock : planeBlock ψ z R ^ 2 = ∑ y ∈ B, ‖ψ y‖ ^ 2 := by
    rw [planeBlock, Real.sq_sqrt (tsum_nonneg fun y => by split_ifs <;> positivity),
      tsum_eq_sum (s := B) fun y hy => ite_eq_right (mt (hmemB y).2 hy)]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left ((hmemB y).1 hy)
  have hψf : ∀ y ∈ B, ‖ψ y‖ ^ 2 ≤ W * ‖f y‖ ^ 2 := fun y hy => by
    have h1 : χ y = 1 := hχR y ((hmemB y).1 hy)
    have h2 : ψ y = (Real.exp (Y y) : ℂ) * f y := by
      have h3 : (Real.exp (Y y) : ℂ) * f y = v y := congrFun hgf y
      rw [h3, hv, h1, Complex.ofReal_one, one_mul]
    rw [h2, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    exact mul_le_mul_of_nonneg_right (hexp y (hBE hy) _ (le_abs_self _)) (sq_nonneg _)
  have hcs : ∑ y ∈ B, ‖f y‖ ^ 2 ≤ (2 * R + 1) * Real.sqrt (∑ y ∈ B, ‖f y‖ ^ 4) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt B (fun _ => 1) (fun y => ‖f y‖ ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h1
    rw [hcard] at h1
    push_cast at h1
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsq : Real.sqrt (∑ y ∈ B, ‖f y‖ ^ 4) ≤ 3 / 2 * h * Real.sqrt T * W ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hBE fun _ _ _ => by positivity).trans
      (hquart.trans ?_)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT0]
    have h1 : 0 ≤ h ^ 2 * T * W ^ 4 := by positivity
    linarith
  calc planeBlock ψ z R ^ 2 = ∑ y ∈ B, ‖ψ y‖ ^ 2 := hblock
    _ ≤ W * ∑ y ∈ B, ‖f y‖ ^ 2 := (Finset.sum_le_sum hψf).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ W * ((2 * R + 1) * (3 / 2 * h * Real.sqrt T * W ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) hW0.le
    _ ≤ 3 * (h * (R + 1) * Real.sqrt T) * W ^ 3 := by
      have h1 : 0 ≤ h * Real.sqrt T * W ^ 3 := by positivity
      linarith

end AndersonEdge
