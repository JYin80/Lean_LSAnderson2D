module

public import AndersonEdge.Lift.RowMass
public import AndersonEdge.Lift.ResDecay

/-!
# The trial inverse

§23.3 [sub:warm-lift-3]: the rectangular resolvent identity (23.12) [eq:G51], the decay of the two
modified inverses, the comparison (23.4) [eq:G43] for them, and (23.13) [eq:G52].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- (23.12) [eq:G51], exact for every rectangular matrix `P`: with `F = A⁻¹`, `G⁰ = (A + V)⁻¹`,
`F' = A'⁻¹`, `G' = (A' + V')⁻¹`. -/
theorem trial_identity {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A V : Matrix ι ι ℂ} {A' V' : Matrix κ κ ℂ} (P : Matrix ι κ ℂ) (hA : IsUnit A.det)
    (hV : IsUnit (A + V).det) (hA' : IsUnit A'.det) (hV' : IsUnit (A' + V').det) :
    (A + V)⁻¹ - P * (A' + V')⁻¹ * Pᵀ =
      (1 - (A + V)⁻¹ * V) * (A⁻¹ - P * A'⁻¹ * Pᵀ) * (1 - V * P * (A' + V')⁻¹ * Pᵀ) +
        (1 - (A + V)⁻¹ * V) * P * A'⁻¹ * (V' - Pᵀ * V * P) * (A' + V')⁻¹ * Pᵀ := by
  have h1 : 1 - (A + V)⁻¹ * V = (A + V)⁻¹ * A := by
    rw [sub_eq_iff_eq_add, ← Matrix.mul_add, nonsing_inv_mul _ hV]
  have h2 : A * A⁻¹ = 1 := mul_nonsing_inv _ hA
  have h3 : A'⁻¹ * V' * (A' + V')⁻¹ = A'⁻¹ - (A' + V')⁻¹ := by
    have e : V' = (A' + V') - A' := by abel
    calc A'⁻¹ * V' * (A' + V')⁻¹ = A'⁻¹ * ((A' + V') - A') * (A' + V')⁻¹ := by rw [← e]
      _ = A'⁻¹ * ((A' + V') * (A' + V')⁻¹) - (A'⁻¹ * A') * (A' + V')⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hV', nonsing_inv_mul _ hA', Matrix.mul_one, Matrix.one_mul]
  have h4 : (A + V)⁻¹ * V = 1 - (A + V)⁻¹ * A := by rw [← h1, sub_sub_cancel]
  rw [h1]
  generalize (A + V)⁻¹ = G at h4 ⊢
  generalize (A' + V')⁻¹ = G' at h3 ⊢
  generalize A⁻¹ = F at h2 ⊢
  generalize A'⁻¹ = F' at h3 ⊢
  have e1 : G * A * (F - P * F' * Pᵀ) * (1 - V * P * G' * Pᵀ) =
      G * (A * F) * (1 - V * P * G' * Pᵀ) - G * A * P * F' * Pᵀ +
        G * A * P * F' * (Pᵀ * V * P) * G' * Pᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have e2 : G * A * P * F' * (V' - Pᵀ * V * P) * G' * Pᵀ =
      G * A * P * (F' * V' * G') * Pᵀ - G * A * P * F' * (Pᵀ * V * P) * G' * Pᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have e3 : G * (1 - V * P * G' * Pᵀ) = G - (G * V) * P * G' * Pᵀ := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [e1, e2, h2, h3, Matrix.mul_one, e3, h4]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-! ### Sums over the torus -/

section Sums

variable {l : ℕ}

/-- The cyclic distance is symmetric. -/
private lemma trial_cyc_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a :=
  min_comm _ _

/-- The torus distance is symmetric. -/
private lemma trial_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist
  rw [trial_cyc_comm x.1, trial_cyc_comm x.2]

variable [NeZero l]

/-- Moving the second point by `i` steps changes the cyclic distance by at most `i`. -/
private lemma trial_cyc_add (a b : ZMod l) (i : ℕ) :
    cyclicDist a b ≤ cyclicDist a (b + (i : ZMod l)) + i := by
  have hi : ((i : ZMod l)).val ≤ i := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  have h1 : (a - b).val ≤ (a - (b + (i : ZMod l))).val + i := by
    have e : a - b = (a - (b + (i : ZMod l))) + (i : ZMod l) := by ring
    rw [e]
    exact (ZMod.val_add_le _ _).trans (Nat.add_le_add_left hi _)
  have h2 : (b - a).val ≤ (b + (i : ZMod l) - a).val + i ∨ (a - b).val ≤ i := by
    rcases le_or_gt ((i : ZMod l)).val (b + (i : ZMod l) - a).val with h | h
    · have e : b - a = (b + (i : ZMod l) - a) - (i : ZMod l) := by ring
      left
      rw [e, ZMod.val_sub h]
      omega
    · have e : a - b = (i : ZMod l) - (b + (i : ZMod l) - a) := by ring
      right
      rw [e, ZMod.val_sub h.le]
      omega
  unfold cyclicDist
  omega

/-- Moving a site inside a square of side `m` changes the distance by at most `m`. -/
private lemma trial_dist_add (x a : Site l) {m i j : ℕ} (hi : i < m) (hj : j < m) :
    torusDist x a ≤ torusDist x (a + ((i : ZMod l), (j : ZMod l))) + m := by
  have h1 := trial_cyc_add x.1 a.1 i
  have h2 := trial_cyc_add x.2 a.2 j
  unfold torusDist
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- The sum of the exponential decay over a circle. -/
private lemma trial_exp_cycle {a : ℝ} (ha : 0 < a) (x : ZMod l) :
    ∑ t : ZMod l, Real.exp (-(a * cyclicDist x t)) ≤ 2 * (1 + 1 / a) := by
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : ∑ t : ZMod l, Real.exp (-(a * t.val)) ≤ 1 + 1 / a := by
    have h1 := hasSum_geometric_of_lt_one (Real.exp_pos (-a)).le hq
    have h2 : ∑ t : ZMod l, Real.exp (-(a * t.val)) =
        ∑ k ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), Real.exp (-a) ^ k := by
      rw [Finset.sum_image fun u _ v _ h => ZMod.val_injective l h]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Real.exp_natCast_mul, mul_neg, mul_comm]
    rw [h2]
    refine (sum_le_hasSum _ (fun k _ => pow_nonneg (Real.exp_pos _).le k) h1).trans ?_
    have h3 : Real.exp (-a) ≤ 1 / (1 + a) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp a])
    have h4 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
      have : a / (1 + a) = 1 - 1 / (1 + a) := by field_simp; ring
      linarith
    refine (inv_anti₀ (by positivity) h4).trans_eq ?_
    field_simp
    ring
  have hsplit : ∀ t : ZMod l, Real.exp (-(a * cyclicDist x t)) ≤
      Real.exp (-(a * (x - t).val)) + Real.exp (-(a * (t - x).val)) := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h2 := (Equiv.subRight x).sum_comp fun t : ZMod l => Real.exp (-(a * t.val))
  have h3 := (Equiv.subLeft x).sum_comp fun t : ZMod l => Real.exp (-(a * t.val))
  simp only [Equiv.subRight_apply, Equiv.subLeft_apply] at h2 h3
  refine (Finset.sum_le_sum fun t _ => hsplit t).trans ?_
  rw [Finset.sum_add_distrib, h2, h3]
  linarith

/-- The sum of the exponential decay over the torus. -/
private lemma trial_exp_torus {b : ℝ} (hb : 0 < b) (x : Site l) :
    ∑ z : Site l, Real.exp (-(b * torusDist x z)) ≤ (2 * (1 + 2 / b)) ^ 2 := by
  have h1 : ∀ z : Site l, Real.exp (-(b * torusDist x z)) ≤
      Real.exp (-(b / 2 * cyclicDist x.1 z.1)) * Real.exp (-(b / 2 * cyclicDist x.2 z.2)) :=
    fun z => by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
      have h3 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
      nlinarith
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h4 : 1 + 1 / (b / 2) = 1 + 2 / b := by rw [one_div_div]
  have h5 := trial_exp_cycle (half_pos hb) x.1
  have h6 := trial_exp_cycle (half_pos hb) x.2
  rw [h4] at h5 h6
  rw [sq]
  exact mul_le_mul h5 h6 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

omit [NeZero l] in
/-- A sum over a square of side `m ≤ l` as a double sum over the offsets. -/
private lemma trial_box {m : ℕ} (hm : m ≤ l) (x : Site l) (F : Site l → ℝ) :
    ∑ y ∈ Packet.latBox x m m, F y =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F (x + ((i : ZMod l), (j : ZMod l))) := by
  unfold Packet.latBox
  rw [Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Prod.add_def]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha hb
    have cast : ∀ i j : ℕ, i < m → j < m → (i : ZMod l) = j → i = j := fun i j hi hj e => by
      have := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (hi.trans_le hm), ZMod.val_natCast_of_lt (hj.trans_le hm)]
        at this
    exact Prod.ext (cast _ _ ha.1 hb.1 (add_left_cancel (congrArg Prod.fst hab)))
      (cast _ _ ha.2 hb.2 (add_left_cancel (congrArg Prod.snd hab)))

/-- A density with mass at most `M` in every square of side `m`, summed against an exponential
decay: averaging over the squares reduces it to the sum of the decay over the torus. -/
private lemma trial_mass_sum {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {m : ℕ} (hm : m ≤ l) {M θ : ℝ}
    (hθ : 0 < θ) (hM : ∀ v, ∑ z ∈ Packet.latBox v m m, f z ≤ M) (x : Site l) :
    (m : ℝ) ^ 2 * ∑ z, f z * Real.exp (-(θ * torusDist x z)) ≤
      Real.exp (θ * m) * M * (2 * (1 + 2 / θ)) ^ 2 := by
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun z _ => hf z).trans (hM 0)
  have shift : ∀ (e : Site l) (F : Site l → ℝ), ∑ a, F (a + e) = ∑ a, F a := fun e F =>
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl
  have avg : ∑ a : Site l, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      f (a + ((i : ZMod l), (j : ZMod l))) *
        Real.exp (-(θ * torusDist x (a + ((i : ZMod l), (j : ZMod l))))) =
      (m : ℝ) ^ 2 * ∑ z, f z * Real.exp (-(θ * torusDist x z)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Site l)))]
    simp only [shift _ fun a => f a * Real.exp (-(θ * torusDist x a)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [← avg]
  have loc : ∀ a : Site l, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      f (a + ((i : ZMod l), (j : ZMod l))) *
        Real.exp (-(θ * torusDist x (a + ((i : ZMod l), (j : ZMod l))))) ≤
      Real.exp (θ * m) * M * Real.exp (-(θ * torusDist x a)) := fun a => by
    have h1 := hM a
    rw [trial_box hm] at h1
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (a + ((i : ZMod l), (j : ZMod l))) *
          (Real.exp (θ * m) * Real.exp (-(θ * torusDist x a))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left ?_ (hf _)
          rw [← Real.exp_add, Real.exp_le_exp]
          have h2 : (torusDist x a : ℝ) ≤ torusDist x (a + ((i : ZMod l), (j : ZMod l))) + m := by
            exact_mod_cast trial_dist_add x a (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
          have h3 := mul_le_mul_of_nonneg_left h2 hθ.le
          linarith
      _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (a + ((i : ZMod l), (j : ZMod l)))) *
          (Real.exp (θ * m) * Real.exp (-(θ * torusDist x a))) := by
          simp only [Finset.sum_mul]
      _ ≤ M * (Real.exp (θ * m) * Real.exp (-(θ * torusDist x a))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun a _ => loc a).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (trial_exp_torus hθ x) (mul_nonneg (Real.exp_pos _).le hM0)

/-- The whole torus: with mass at most `R` in every square of scaled side `hm ≤ 1` and a decay at
the scaled rate `A⁻¹ ≤ 1`, the sum is at most `400RA²`. -/
private lemma trial_mass_torus {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {h R A : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) (hl : 1 ≤ h * l) (hA : 1 ≤ A)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ R * (h * m)) (x : Site l) :
    ∑ z, f z * Real.exp (-(A⁻¹ * (h * torusDist x z))) ≤ 400 * R * A ^ 2 := by
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m :=
    hmd ▸ Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh, one_mul]; exact h1)
  have hmh : (m : ℝ) ≤ 1 / h := hmd ▸ Nat.floor_le (by positivity)
  have hhm : h * m ≤ 1 := by rwa [le_div_iff₀ hh, mul_comm] at hmh
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := hmh.trans (by rw [div_le_iff₀ hh, mul_comm]; exact hl)
    exact_mod_cast this
  have hhalf : 1 ≤ 2 * (h * m) := by
    have h2 : 1 / h < m + 1 := hmd ▸ Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h2
    have h3 : h ≤ h * m := le_mul_of_one_le_right hh.le (by exact_mod_cast hm1)
    linear_combination h2 + h3
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have A0 : 0 < A := by linarith
  have hmm : 0 < h * m := mul_pos hh m0
  have R0 : 0 ≤ R := by
    have h2 := (Finset.sum_nonneg fun z _ => hf z).trans (hM 0 m hm1 hml hhm)
    exact nonneg_of_mul_nonneg_left h2 hmm
  have hθ : 0 < A⁻¹ * h := mul_pos (inv_pos.2 A0) hh
  have key := trial_mass_sum hf hml hθ (M := R) (fun v => (hM v m hm1 hml hhm).trans
    (mul_le_of_le_one_right R0 hhm)) x
  have hexp : Real.exp (A⁻¹ * h * m) ≤ 2.7182818286 := by
    refine (Real.exp_le_exp.2 ?_).trans Real.exp_one_lt_d9.le
    rw [mul_assoc]
    exact (mul_le_of_le_one_left hmm.le (inv_le_one_of_one_le₀ hA)).trans hhm
  have hfac : 2 * (1 + 2 / (A⁻¹ * h)) ≤ 12 * A * m := by
    have e : 2 / (A⁻¹ * h) = 2 * A / h := by field_simp
    have h2 : 1 / h ≤ 2 * m := by
      rw [div_le_iff₀ hh]
      linarith
    have h3 : 2 * A / h ≤ 4 * A * m := by
      calc 2 * A / h = 2 * A * (1 / h) := by ring
        _ ≤ 2 * A * (2 * m) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h4 : 1 ≤ A * m := one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hm1)
    rw [e]
    linarith
  have hfin : (m : ℝ) ^ 2 * ∑ z, f z * Real.exp (-(A⁻¹ * h * torusDist x z)) ≤
      (m : ℝ) ^ 2 * (400 * R * A ^ 2) := by
    refine key.trans ?_
    calc _ ≤ 2.7182818286 * R * (12 * A * m) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hexp R0)
            (pow_le_pow_left₀ (by positivity) hfac 2) (by positivity) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ R * A ^ 2 * (m : ℝ) ^ 2 := by positivity
          linarith
  have := le_of_mul_le_mul_left hfin (by positivity)
  simpa only [mul_assoc] using this

/-- A strip of points at distance at most `n` lies in an arc of `2n + 1` points. -/
private lemma trial_cyc_arc {a b : ZMod l} {n : ℕ} (h : cyclicDist a b ≤ n) :
    ∃ i < 2 * n + 1, a = b - (n : ZMod l) + (i : ZMod l) := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · refine ⟨n + (a - b).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  · refine ⟨n - (b - a).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring

/-- The strip: the mass of a density within scaled distance `ρ` of a site. -/
private lemma trial_mass_strip {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {h R ρ σ : ℝ} (hh : 0 < h)
    (hl : 1 ≤ h * l) (hρ : 0 ≤ ρ) (hσ : 2 * ρ + h ≤ σ) (h1 : σ ≤ 1) (hR : 0 ≤ R)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ R * (h * m)) (y : Site l) :
    ∑ w, (if h * torusDist w y ≤ ρ then f w else 0) ≤ R * σ := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hnρ : h * n ≤ ρ := by
    have := hn ▸ Nat.floor_le (div_nonneg hρ hh.le)
    rwa [le_div_iff₀ hh, mul_comm] at this
  have hside : h * ((2 * n + 1 : ℕ) : ℝ) ≤ σ := by
    push_cast
    linarith
  have hml : 2 * n + 1 ≤ l := by
    have : ((2 * n + 1 : ℕ) : ℝ) ≤ l :=
      le_of_mul_le_mul_left (hside.trans (h1.trans hl)) hh
    exact_mod_cast this
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hf z)
    ((hM (y - ((n : ZMod l), (n : ZMod l))) (2 * n + 1) (by omega) hml (hside.trans h1)).trans
      (mul_le_mul_of_nonneg_left hside hR))
  intro w hw
  have hd : torusDist w y ≤ n := by
    rw [hn]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hh, mul_comm]
    exact (Finset.mem_filter.1 hw).2
  obtain ⟨i, hi, ei⟩ := trial_cyc_arc ((le_max_left _ _).trans hd)
  obtain ⟨j, hj, ej⟩ := trial_cyc_arc ((le_max_right _ _).trans hd)
  unfold Packet.latBox
  exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2
    ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, Prod.ext ei.symm ej.symm⟩

end Sums

/-! ### The terms of the identity -/

section Terms

variable {ι : Type*} [Fintype ι]

/-- The entries of a product are at most the sum of the products of the absolute values. -/
private lemma trial_mul_entry {ι κ ι' : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (N : Matrix κ ι' ℂ)
    (x : ι) (y : ι') : ‖(M * N) x y‖ ≤ ∑ w, ‖M x w‖ * ‖N w y‖ := by
  rw [Matrix.mul_apply]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun w _ => norm_mul _ _)

/-- A row `α` of total mass at most `S` and mass at most `t` under the weight `χ` of the strip,
against entries of size `f` in the strip plus `ε`. -/
private lemma trial_strip_sum {α β χ : ι → ℝ} {f ε t S : ℝ} (hf : 0 ≤ f) (hε : 0 ≤ ε)
    (hα : ∀ w, 0 ≤ α w) (hβ : ∀ w, β w ≤ f * χ w + ε) (ht : ∑ w, α w * χ w ≤ t)
    (hS : ∑ w, α w ≤ S) : ∑ w, α w * β w ≤ f * t + ε * S := by
  calc ∑ w, α w * β w ≤ ∑ w, α w * (f * χ w + ε) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hβ w) (hα w)
    _ = f * (∑ w, α w * χ w) + ε * (∑ w, α w) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ht hf) (mul_le_mul_of_nonneg_left hS hε)

variable [DecidableEq ι]

/-- The terms after the first one in the identity (23.12) [eq:G51]. The entries of `Δ` are at most
`f` in a strip plus `ε`; the mass of `V` on one index pays for the strip. -/
private lemma trial_terms {G V K Δ E : Matrix ι ι ℂ} {χ : ι → ι → ℝ} {g k f ε s S₁ S₂ e : ℝ}
    (hχ : ∀ x y, 0 ≤ χ x y) (hg0 : 0 ≤ g) (hk0 : 0 ≤ k) (hf : 0 ≤ f) (hε : 0 ≤ ε)
    (he : 0 ≤ e) (hg : ∀ x y, ‖G x y‖ ≤ g) (hk : ∀ x y, ‖K x y‖ ≤ k)
    (hΔ : ∀ x y, ‖Δ x y‖ ≤ f * χ x y + ε) (h1 : ∀ x, ∑ z, (∑ w, ‖V z w‖) * ‖G x z‖ ≤ S₁)
    (h2 : ∀ y, ∑ t, (∑ v, ‖V v t‖) * ‖K t y‖ ≤ S₂)
    (s1 : ∀ y, ∑ w, (∑ z, ‖V z w‖) * χ w y ≤ s) (s2 : ∀ x, ∑ v, (∑ t, ‖V v t‖) * χ x v ≤ s)
    (hE : ∀ x y, ‖E x y‖ ≤ e) (x y : ι) :
    ‖((1 - G * V) * Δ * (1 - V * K) + (1 - G * V) * E) x y - Δ x y‖ ≤
      (f * (g * s) + ε * S₁) + (f * (k * s) + ε * S₂) + (f * (g * s) + ε * S₁) * S₂ +
        (1 + S₁) * e := by
  have hS1 : 0 ≤ S₁ := le_trans (Finset.sum_nonneg fun _ _ => mul_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)) (h1 x)
  obtain ⟨T, hT⟩ : ∃ T, T = f * (g * s) + ε * S₁ := ⟨_, rfl⟩
  -- the rows of `G * V`
  have a1 : ∀ x, ∑ w, ‖(G * V) x w‖ ≤ S₁ := fun x => by
    refine le_trans ?_ (h1 x)
    refine (Finset.sum_le_sum fun w _ => trial_mul_entry G V x w).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have a2 : ∀ x y, ∑ w, ‖(G * V) x w‖ * χ w y ≤ g * s := fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s1 y) hg0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((trial_mul_entry G V x w).trans ?_) (hχ _ _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _)
  -- the columns of `V * K`
  have b1 : ∀ y, ∑ v, ‖(V * K) v y‖ ≤ S₂ := fun y => by
    refine le_trans ?_ (h2 y)
    refine (Finset.sum_le_sum fun v _ => trial_mul_entry V K v y).trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  have b2 : ∀ x y, ∑ v, ‖(V * K) v y‖ * χ x v ≤ k * s := fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s2 x) hk0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((trial_mul_entry V K v y).trans ?_) (hχ _ _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (hk _ _)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  -- the four terms
  have t1 : ∀ x y, ‖(G * V * Δ) x y‖ ≤ T := fun x y => by
    rw [hT]
    exact (trial_mul_entry (G * V) Δ x y).trans (trial_strip_sum (χ := fun w => χ w y) hf hε
      (fun w => norm_nonneg _) (fun w => hΔ w y) (a2 x y) (a1 x))
  have t2 : ‖(Δ * (V * K)) x y‖ ≤ f * (k * s) + ε * S₂ := by
    refine (trial_mul_entry Δ (V * K) x y).trans ?_
    simp only [mul_comm ‖Δ x _‖]
    exact trial_strip_sum (χ := fun v => χ x v) hf hε (fun v => norm_nonneg _) (fun v => hΔ x v)
      (b2 x y) (b1 y)
  have T0 : 0 ≤ T := (norm_nonneg _).trans (t1 x y)
  have t3 : ‖(G * V * Δ * (V * K)) x y‖ ≤ T * S₂ := by
    refine (trial_mul_entry (G * V * Δ) (V * K) x y).trans ?_
    refine (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (t1 x v)
      (norm_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b1 y) T0
  have t4 : ‖(G * V * E) x y‖ ≤ S₁ * e := by
    refine (trial_mul_entry (G * V) E x y).trans ?_
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hE w y)
      (norm_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (a1 x) he
  have expand : (1 - G * V) * Δ * (1 - V * K) + (1 - G * V) * E =
      Δ - G * V * Δ - Δ * (V * K) + G * V * Δ * (V * K) + E - G * V * E := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have eq : ((1 - G * V) * Δ * (1 - V * K) + (1 - G * V) * E) x y - Δ x y =
      -(G * V * Δ) x y - (Δ * (V * K)) x y + (G * V * Δ * (V * K)) x y + E x y -
        (G * V * E) x y := by
    rw [expand]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [eq]
  have n1 := norm_sub_le (-(G * V * Δ) x y - (Δ * (V * K)) x y + (G * V * Δ * (V * K)) x y + E x y)
    ((G * V * E) x y)
  have n2 := norm_add_le (-(G * V * Δ) x y - (Δ * (V * K)) x y + (G * V * Δ * (V * K)) x y) (E x y)
  have n3 := norm_add_le (-(G * V * Δ) x y - (Δ * (V * K)) x y) ((G * V * Δ * (V * K)) x y)
  have n4 := norm_sub_le (-(G * V * Δ) x y) ((Δ * (V * K)) x y)
  rw [norm_neg] at n4
  have := t1 x y
  have := hE x y
  rw [← hT]
  linarith

end Terms


/-! ### The constants and the inputs of the point -/

section Inputs

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- The bounds on the signed blocks are monotone in `K`. -/
private lemma trial_layers_mono {h K K' : ℝ} (hK : K ≤ K') {nl : ℕ}
    {cg : Fin nl → Spatial.CellGrid l} {D : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hD : SignedLayers h K cg D) : SignedLayers h K' cg D :=
  ⟨hD.one_le.trans hK, hD.layers.trans hK, hD.real, hD.block, fun j v => (hD.norm j v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hD.one_le) (sq_nonneg h))
      (mul_le_mul_of_nonneg_right hK (sq_nonneg h)) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    fun j I => (hD.rank j I).trans hK, fun j x y hxy => (hD.range j x y hxy).trans hK,
    fun j x m h1 h2 h3 => (hD.meet j x m h1 h2 h3).trans hK⟩

/-- The form bound of (22.3) [eq:G29] is monotone in the scale. -/
private lemma trial_form_mono {κ κ' : ℝ} (h : κ ≤ κ') {Z : Site l → ℝ} (hZ : PotForm κ Z) :
    PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add_right (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)

omit [NeZero l] in
/-- The scale at an energy within `h²` of the edge. -/
private lemma trial_scale {u h d : ℝ} (hs : RestartScale l u h 4) (h0 : 0 ≤ d) (h1 : d ≤ h ^ 2) :
    RestartScale l u h (4 - d) :=
  ⟨hs.size, hs.mesh, hs.side, hs.log_le, by linarith, by linarith⟩

/-- The pencil of (23.5) [eq:G44] with the residual in the base matrix, in the form with the
spectral term `βν`. -/
private lemma trial_pencil {nl : ℕ} (D : Fin nl → Matrix (Site l) (Site l) ℂ) (q X : Site l → ℝ)
    (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam' (Anderson2D.hopping l - residSum D q) X) E β ν =
      fieldPencil (respHam X - residSum D q) E 1 fun x => (β : ℂ) * ν x := by
  ext x y
  simp only [fieldPencil, respHam', respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    push_cast
    ring
  · simp only [ite_eq_right hxy]
    ring

/-- The spectral term `β_wν` has absorption at least `u^{−κ}h²` and real part at most `u^κh²`,
`κ ≥ 62`, for a field with `|ν| ≤ 3u` and `Im ν ≥ 3y₋/8`. -/
private lemma trial_term {u h κ y : ℝ} {ν : ℂ} (hu : 3 ≤ u) (hκ : 62 ≤ κ) (hy : 8 / (3 * y) ≤ u)
    (y0 : 0 < y) (hν : ‖ν‖ ≤ 3 * u) (him : 3 * y / 8 ≤ ν.im) :
    |((warmBeta u h : ℂ) * ν).re| ≤ u ^ κ * h ^ 2 ∧
      u ^ (-κ) * h ^ 2 ≤ ((warmBeta u h : ℂ) * ν).im := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu0]
  have hβ : warmBeta u h = (u ^ 61)⁻¹ * h ^ 2 := by
    unfold warmBeta
    rw [hexp]
    field_simp
  have hb0 : 0 < (u ^ 61)⁻¹ := by positivity
  have hb1 : (u ^ 61)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have huκ : u ^ 62 ≤ u ^ κ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by exact_mod_cast hκ)
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hβ]
  constructor
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hb0.le h2)]
    calc (u ^ 61)⁻¹ * h ^ 2 * |ν.re| ≤ 1 * h ^ 2 * (3 * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb1 h2) ((Complex.abs_re_le_norm ν).trans hν)
            (abs_nonneg _) (by positivity)
      _ = 3 * u * h ^ 2 := by ring
      _ ≤ u ^ κ * h ^ 2 := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ huκ) h2
          calc 3 * u ≤ u * u := mul_le_mul_of_nonneg_right hu hu0.le
            _ = u ^ 2 := by ring
            _ ≤ u ^ 62 := pow_le_pow_right₀ hu1 (by norm_num)
  · have h3 : u ^ (-κ) ≤ (u ^ 61)⁻¹ * u⁻¹ := by
      rw [Real.rpow_neg hu0.le, ← mul_inv, ← pow_succ]
      exact inv_anti₀ (by positivity) huκ
    have h4 : u⁻¹ ≤ ν.im := by
      refine le_trans ?_ him
      rw [inv_le_comm₀ hu0 (by positivity)]
      refine le_trans (le_of_eq ?_) hy
      field_simp
    calc u ^ (-κ) * h ^ 2 ≤ (u ^ 61)⁻¹ * u⁻¹ * h ^ 2 := mul_le_mul_of_nonneg_right h3 h2
      _ = (u ^ 61)⁻¹ * h ^ 2 * u⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (mul_nonneg hb0.le h2)

/-- The tolerance of the map is at most `1/2`. -/
private lemma trial_tol {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hP : P.Grid c b B)
    (hu : 16 ≤ P.u) (hB : 1 ≤ B) : P.η ≤ 1 / 2 := by
  refine hP.tol.trans ?_
  have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
  linarith

omit [NeZero l] in
/-- The primed root: `|ν'| ≤ 3u/2`, `Im ν' ≥ y₋/2`. -/
private lemma trial_root {P : LiftData l l'} {c : LiftPar} (hP : P.Host c) (b : Site l') :
    ‖P.ν b‖ ≤ 3 / 2 * P.u ∧ c.ym / 2 ≤ (P.ν b).im ∧ c.ym ≤ P.u := by
  have h1 := norm_le_norm_add_norm_sub' (P.ν b) P.m
  have h2 := (hP.near.2.2 b).trans hP.near.2.1
  have h3 := hP.center.2.2
  have h4 := (Complex.abs_im_le_norm P.m).trans h3
  have h5 := (Complex.abs_im_le_norm (P.ν b - P.m)).trans h2
  have h6 := (le_abs_self _).trans h4
  have h7 := hP.center.1
  rw [Complex.sub_im] at h5
  have h8 := (abs_le.1 h5).1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The event (23.4) [eq:G43] at accuracy `u^{−D}` implies it at any smaller exponent. -/
private lemma trial_ok_mono {P : LiftData l l'} {c : LiftPar} {b B D D' : ℝ} (hD : D' ≤ D)
    (hu : 1 ≤ P.u) (h : P.Ok c b B D) : P.Ok c b B D' := by
  have hε : P.u ^ (-D) ≤ P.u ^ (-D') := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  exact ⟨h.grid, ⟨h.close.form, h.close.form', ⟨fun x => (h.close.entries.diag x).trans hε,
    fun x y => (h.close.entries.im x y).trans hε,
    fun x y hxy => (h.close.entries.off x y hxy).trans hε⟩⟩, h.host⟩

end Inputs

/-- (23.5) [eq:G44] for `G'` and for the physical inverse at every field within `y₋/8` of `ν⁰`,
§23.3 [sub:warm-lift-3], with one `C₀` before `b, B`. -/
theorem trial_decay (c : LiftPar) (hc : c.Ok) : ∃ C₀ : ℝ, 0 < C₀ ∧
    LiftFor c fun _ l _ _ _ P =>
      ExpKernel P.h' (C₀ * Real.log P.u) P.pen'⁻¹ ∧
      ∀ ν : Site l → ℂ, (∀ x, ‖ν x - P.ν₀ x‖ ≤ c.ym / 8) →
        IsUnit (P.pen ν).det ∧ ExpKernel P.h (C₀ * Real.log P.u) (P.pen ν)⁻¹ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max (c.κ + 5) 62 := ⟨_, rfl⟩
  have κ1 : c.κ + 5 ≤ κ := hκ ▸ le_max_left _ _
  have κ2 : 62 ≤ κ := hκ ▸ le_max_right _ _
  have hCq : 0 ≤ 32 * c.Cq := mul_nonneg (by norm_num) hc.diag
  obtain ⟨C₀, hC₀, H⟩ := resid_decay κ (32 * c.Cq) (by linarith) hCq
  refine ⟨C₀, hC₀, 0, 0, fun b _ => ⟨1, fun B hB _ =>
    ⟨max 16 (8 / (3 * c.ym)), fun l l' _ _ P hu hP => ?_⟩⟩⟩
  have hu16 : 16 ≤ P.u := (le_max_left _ _).trans hu
  have huy : 8 / (3 * c.ym) ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have y0 := hc.center.1
  have hη := trial_tol hP.grid hu16 hB
  have u6 : P.u ^ 6 ≤ P.u ^ κ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have uκ' : P.u ^ c.κ ≤ P.u ^ κ := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have uκ : 32 * P.u ^ c.κ ≤ P.u ^ κ := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hu1 κ1)
    rw [Real.rpow_add hu0, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
    have h1 : (P.u : ℝ) ^ (5 : ℝ) = P.u ^ 5 := by exact_mod_cast Real.rpow_natCast P.u 5
    rw [h1]
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ P.u ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  constructor
  · have hterm := fun b => trial_term (h := P.h') (κ := κ) (by linarith) κ2 huy y0
      ((trial_root hP.host b).1.trans (by linarith)) (by linarith [(trial_root hP.host b).2.1])
    have := (H l' P.u P.h' (4 - P.d') P.X' P.q P.nl P.cg P.Bl
      (fun x => (warmBeta P.u P.h' : ℂ) * P.ν x) (by linarith)
      (trial_scale hP.grid.scale' hP.grid.energy.2.2.1 hP.grid.energy.2.2.2)
      (trial_form_mono (mul_le_mul_of_nonneg_right u6 (sq_nonneg _)) hP.close.form')
      (trial_layers_mono uκ' hP.host.layers)
      (fun x m h1 h2 h3 => (hP.host.diag x m h1 h2 h3).trans
        (mul_le_mul_of_nonneg_right (by linarith [hc.diag]) (sq_nonneg _)))
      (fun x => (hterm x).1) fun x => (hterm x).2).2
    unfold LiftData.pen' LiftData.base'
    rwa [trial_pencil]
  · intro ν hν
    have hterm := fun x => by
      have r := trial_root hP.host (fibreSite P.a₀ x)
      have e : ν x = P.ν (fibreSite P.a₀ x) + ((P.c : ℂ) + (ν x - P.ν₀ x)) := by
        unfold LiftData.ν₀
        ring
      have n0 := hν x
      refine trial_term (h := P.h) (κ := κ) (ν := ν x) (by linarith) κ2 huy y0 ?_ ?_
      · have n1 := norm_add_le (P.ν (fibreSite P.a₀ x)) ((P.c : ℂ) + (ν x - P.ν₀ x))
        have n2 := norm_add_le (P.c : ℂ) (ν x - P.ν₀ x)
        have n3 := hP.grid.scalar.2.2
        rw [Complex.norm_real, Real.norm_eq_abs] at n2
        rw [e]
        linarith [r.1, r.2.2]
      · have i1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans n0)).1
        have i2 := congrArg Complex.im e
        rw [Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add] at i2
        linarith [r.2.1]
    have := H l P.u P.h (4 - P.d) P.X (liftDiag P.a₀ P.q) P.nl _ _
      (fun x => (warmBeta P.u P.h : ℂ) * ν x) (by linarith)
      (trial_scale hP.grid.scale hP.grid.energy.1 hP.grid.energy.2.1)
      (trial_form_mono (mul_le_mul_of_nonneg_right u6 (sq_nonneg _)) hP.close.form)
      (trial_layers_mono uκ (lift_layers hP.grid.map hη hP.host.layers))
      (lift_localDiag hP.grid.map hη hc.diag hP.host.diag)
      (fun x => (hterm x).1) fun x => (hterm x).2
    unfold LiftData.pen LiftData.base LiftData.resid
    rwa [trial_pencil]


/-! ### The comparison -/

section Compare

variable {l l' : ℕ} [NeZero l] [NeZero l']

omit [NeZero l] in
/-- The entries of `P M Pᵗ` are those of `M` at the images. -/
private lemma trial_lift_entry (a₀ : ZMod l → ZMod l') (M : Matrix (Site l') (Site l') ℂ)
    (x y : Site l) : (liftP a₀ * M * (liftP a₀)ᵀ) x y = M (fibreSite a₀ x) (fibreSite a₀ y) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftP, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The absolute values of `V` are symmetric. -/
private lemma trial_V_symm {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hP : P.Grid c b B)
    (hη : P.η ≤ 1 / 2) (hH : P.Host c) (x y : Site l) : ‖P.V x y‖ = ‖P.V y x‖ := by
  have hD := (lift_layers hP.map hη hH.layers).real
  have hsum : ‖P.resid x y‖ = ‖P.resid y x‖ := by
    have h1 : star (P.resid y x) = P.resid x y := by
      unfold LiftData.resid residSum
      rw [Matrix.add_apply, Matrix.add_apply, star_add, Matrix.sum_apply, Matrix.sum_apply,
        star_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun j _ => (hD j).1.apply x y
      · by_cases hxy : x = y
        · subst hxy
          rw [diagonal_apply_eq]
          exact Complex.conj_ofReal _
        · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ (Ne.symm hxy), star_zero]
    rw [← h1, norm_star]
  by_cases hxy : x = y
  · rw [hxy]
  · unfold LiftData.V
    rw [Matrix.add_apply, Matrix.add_apply, diagonal_apply_ne _ hxy,
      diagonal_apply_ne _ (Ne.symm hxy), add_zero, add_zero, Matrix.neg_apply,
      Matrix.neg_apply, norm_neg, norm_neg, hsum]

/-- The entries of `V' − PᵗVP` are at most `16u⁷u^{−B}(h')²`, by the counts of the fibers. -/
private lemma trial_count {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hP : P.Grid c b B)
    (hH : P.Host c) (hu : 2 ≤ P.u) (a : Site l') :
    ‖((P.h' ^ 2 - P.h ^ 2 * fibreCard P.a₀ a : ℝ) : ℂ) *
        (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν a)‖ ≤
      16 * (P.u ^ 7 * P.u ^ (-B)) * P.h' ^ 2 := by
  have hu0 : 0 < P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hb0 : 0 ≤ liftBw P.u := div_nonneg (Real.exp_pos _).le hu0.le
  have hb1 : liftBw P.u ≤ 1 / P.u := by
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hu0.le
    linarith [Real.log_nonneg hu1]
  have u7 : P.u ≤ P.u ^ 7 := le_self_pow₀ hu1 (by norm_num)
  have hbν : liftBw P.u * ‖P.ν a‖ ≤ P.u ^ 7 := by
    refine (mul_le_mul hb1 (trial_root hH a).1 (norm_nonneg _) (by positivity)).trans ?_
    have e : 1 / P.u * (3 / 2 * P.u) = 3 / 2 := by field_simp
    linarith
  have h1 : ‖((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν a‖ ≤ 2 * P.u ^ 7 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hu0.le _), Real.norm_of_nonneg hb0]
    linarith
  have h2 : |P.h' ^ 2 - P.h ^ 2 * fibreCard P.a₀ a| ≤ 8 * P.u ^ (-B) * P.h' ^ 2 := by
    rw [abs_sub_comm]
    exact (hP.map.count a).trans (mul_le_mul_of_nonneg_right hP.tol (sq_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul h2 h1 (norm_nonneg _) ((abs_nonneg _).trans h2)).trans_eq ?_
  ring

/-- The final count of the powers: every term of (23.12) [eq:G51] after the first one is at most
`X` up to an absolute constant and the constant `C` of the primed sum. -/
private lemma trial_absorb {φ A R σ ε v C X : ℝ} (hφ : 1 ≤ φ) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hv : 0 ≤ v) (hC : 0 ≤ C) (x1 : φ * A ^ 4 * R ^ 2 * σ ≤ X)
    (x2 : A ^ 6 * R ^ 2 * ε ≤ X) (x3 : φ * A ^ 4 * R * v ≤ X) :
    (2 * φ * (A * (R * (24 * σ))) + ε * (400 * R * A ^ 3)) +
      (2 * φ * (2 * A * (R * (24 * σ))) + ε * (800 * R * A ^ 3)) +
      (2 * φ * (A * (R * (24 * σ))) + ε * (400 * R * A ^ 3)) * (800 * R * A ^ 3) +
        (1 + 400 * R * A ^ 3) * (φ * C * (16 * v) * A) ≤ (359744 + 6416 * C) * X := by
  have A3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
  have RA : 1 ≤ R * A ^ 3 := one_le_mul_of_one_le_of_one_le hR A3
  have y1 : φ * A * R * σ ≤ X := by
    refine le_trans ?_ x1
    calc φ * A * R * σ ≤ φ * A * R * σ * (R * A ^ 3) :=
          le_mul_of_one_le_right (by positivity) RA
      _ = _ := by ring
  have y2 : A ^ 3 * R * ε ≤ X := by
    refine le_trans ?_ x2
    calc A ^ 3 * R * ε ≤ A ^ 3 * R * ε * (R * A ^ 3) := le_mul_of_one_le_right (by positivity) RA
      _ = _ := by ring
  have y3 : φ * A * v ≤ X := by
    refine le_trans ?_ x3
    calc φ * A * v ≤ φ * A * v * (R * A ^ 3) := le_mul_of_one_le_right (by positivity) RA
      _ = _ := by ring
  have z1 := mul_le_mul_of_nonneg_left y3 hC
  have z2 := mul_le_mul_of_nonneg_left x3 hC
  linear_combination 38400 * x1 + 320000 * x2 + 144 * y1 + 1200 * y2 + 16 * z1 + 6400 * z2

end Compare

/-- (23.4) [eq:G43] for the trial inverse `G⁰` and the primed inverse `G'`, at an arbitrary accuracy
`D₃`, after (23.12) [eq:G51]: the near strip costs `u^{C₀}δ^{1/8}`, the rest `u^{C₀−D}`, the counts
`u^{C₀}h/h'`. -/
theorem trial_compare (c : LiftPar) (hc : c.Ok) (D₃ : ℝ) (hD₃ : 0 < D₃) :
    LiftFor c fun _ _ _ _ _ P =>
      EntryClose P.h P.δ (P.u ^ (-D₃)) P.c P.a₀ P.G₀ P.pen'⁻¹ := by
  obtain ⟨f, ϑ, hf, hϑ, HF⟩ := decay_high
  obtain ⟨α, hα, HD⟩ := trial_decay c hc
  obtain ⟨μ, hμ, HR⟩ := lift_rowMass c hc
  obtain ⟨D₁, b₁, H⟩ := liftFor_and HD HR
  obtain ⟨C, hC⟩ : ∃ C, C = (2 * (1 + 2 / ϑ)) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ sq_nonneg _
  refine ⟨max D₁ (6 * α + 2 * μ + D₃ + 1), max (max b₁ 8) (8 * (f + 4 * α + 2 * μ + D₃ + 1)),
    fun b hb => ?_⟩
  have hb1 : b₁ ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb8 : 8 ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hbf : 8 * (f + 4 * α + 2 * μ + D₃ + 1) ≤ b := (le_max_right _ _).trans hb
  obtain ⟨B₁, H⟩ := H b hb1
  refine ⟨max (max B₁ b) (f + 4 * α + μ + 7 + D₃ + 1), fun B hB j => ?_⟩
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hBb : b ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hBf : f + 4 * α + μ + 7 + D₃ + 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨u₁, H⟩ := H B hB1 j
  refine ⟨max u₁ (359745 + 6416 * C), fun l l' _ _ P hu hP => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = max D₁ (6 * α + 2 * μ + D₃ + 1) := ⟨_, rfl⟩
  rw [← hD] at hP
  have hDf : 6 * α + 2 * μ + D₃ + 1 ≤ D := hD ▸ le_max_right _ _
  have huK : 359745 + 6416 * C ≤ P.u := (le_max_right _ _).trans hu
  have hu24 : 24 ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨⟨hG', hG⟩, hV, -⟩ :=
    H l l' P ((le_max_left _ _).trans hu) (trial_ok_mono (hD ▸ le_max_left _ _) hu1 hP)
  have hη := trial_tol hP.grid (by linarith) (by linarith : (1 : ℝ) ≤ B)
  obtain ⟨hdet, hG⟩ := hG P.ν₀ fun x => by
    rw [sub_self, norm_zero]
    linarith [hc.center.1]
  have hsV := trial_V_symm hP.grid hη hP.host
  obtain ⟨hh, hhh', hh'1⟩ := hP.grid.map.mesh
  have hh' : 0 < P.h' := hh.trans_le hhh'
  have hh1 : P.h ≤ 1 := hhh'.trans hh'1
  have hl1 : 1 ≤ P.h * l := by linarith [hP.grid.scale.side]
  -- the powers
  have pow1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ P.u ^ s := fun s hs => Real.one_le_rpow hu1 hs
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  obtain ⟨A, hA⟩ : ∃ A, A = P.u ^ α := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P.u ^ f := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = P.u ^ μ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = P.u ^ (-(b / 8)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = P.u ^ (-D) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = P.u ^ 7 * P.u ^ (-B) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = P.u ^ (-(D₃ + 1)) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := hA ▸ pow1 _ hα.le
  have φ1 : 1 ≤ φ := hφ ▸ pow1 _ hf.le
  have R1 : 1 ≤ R := hR ▸ pow1 _ hμ.le
  have σ0 : 0 ≤ σ := hσ ▸ pow0 _
  have ε0 : 0 ≤ ε := hε ▸ pow0 _
  have v0 : 0 ≤ v := hv ▸ mul_nonneg (pow_nonneg hu0.le _) (pow0 _)
  have x1 : φ * A ^ 4 * R ^ 2 * σ ≤ X := by
    rw [hφ, hA, hR, hσ, hX, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_mul_natCast hu0.le,
      ← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have x2 : A ^ 6 * R ^ 2 * ε ≤ X := by
    rw [hA, hR, hε, hX, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_mul_natCast hu0.le,
      ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have x3 : φ * A ^ 4 * R * v ≤ X := by
    rw [hφ, hA, hR, hv, hX, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_natCast P.u 7,
      ← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have x4 : ε ≤ X := by
    rw [hε, hX]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have X0 : 0 ≤ X := ε0.trans x4
  have xfin : (359745 + 6416 * C) * X ≤ P.u ^ (-D₃) := by
    have e : P.u ^ (-D₃) = P.u * X := by
      rw [hX, show -D₃ = 1 + -(D₃ + 1) by ring, Real.rpow_add hu0, Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right huK X0
  -- the pointwise bounds of the four kernels
  have eA : Real.exp (α * Real.log P.u) = A := by
    rw [hA, Real.rpow_def_of_pos hu0, mul_comm]
  have eA' : Real.exp (-(α * Real.log P.u)) = A⁻¹ := by rw [Real.exp_neg, eA]
  have A0 : 0 < A := by linarith
  have gG : ∀ x y, ‖P.G₀ x y‖ ≤ A * Real.exp (-(A⁻¹ * (P.h * torusDist x y))) := fun x y => by
    have := hG x y
    rwa [eA, eA'] at this
  have gG' : ∀ a b, ‖P.pen'⁻¹ a b‖ ≤ A * Real.exp (-(A⁻¹ * (P.h' * torusDist a b))) :=
    fun a b => by
      have := hG' a b
      rwa [eA, eA'] at this
  have exp1 : ∀ (r : ℝ), 0 ≤ r → Real.exp (-r) ≤ 1 := fun r hr =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 hr)
  have r0 : ∀ x y : Site l, 0 ≤ P.h * torusDist x y := fun x y =>
    mul_nonneg hh.le (Nat.cast_nonneg _)
  have r0' : ∀ x y : Site l', 0 ≤ P.h' * torusDist x y := fun x y =>
    mul_nonneg hh'.le (Nat.cast_nonneg _)
  have gG1 : ∀ x y, ‖P.G₀ x y‖ ≤ A := fun x y => (gG x y).trans
    (mul_le_of_le_one_right A0.le (exp1 _ (mul_nonneg (inv_pos.2 A0).le (r0 x y))))
  have gG'1 : ∀ a b, ‖P.pen'⁻¹ a b‖ ≤ A := fun a b => (gG' a b).trans
    (mul_le_of_le_one_right A0.le (exp1 _ (mul_nonneg (inv_pos.2 A0).le (r0' a b))))
  have gF : ∀ x y, ‖P.F x y‖ ≤ φ := fun x y => by
    have := HF l P.u P.h P.aS P.X (by linarith) hP.grid.scale hP.close.form hP.grid.scalar.1
      hP.grid.scalar.2.1 x y
    rw [← hφ] at this
    exact this.trans (mul_le_of_le_one_right (by linarith) (exp1 _ (mul_nonneg hϑ.le (r0 x y))))
  have gF' : ∀ a b, ‖P.F' a b‖ ≤ φ * Real.exp (-(ϑ * P.h' * torusDist a b)) := fun a b => by
    have := HF l' P.u P.h' (P.d' / P.h' ^ 2) P.X' (by linarith) hP.grid.scale' hP.close.form'
      (div_nonneg hP.grid.energy.2.2.1 (sq_nonneg _))
      (div_le_one_of_le₀ hP.grid.energy.2.2.2 (sq_nonneg _)) a b
    rwa [← hφ, ← mul_assoc ϑ] at this
  have gF'1 : ∀ a b, ‖P.F' a b‖ ≤ φ := fun a b => (gF' a b).trans
    (mul_le_of_le_one_right (by linarith) (exp1 _ (by
      rw [mul_assoc]; exact mul_nonneg hϑ.le (r0' a b))))
  -- the matrices of the identity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = liftP P.a₀ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Q * P.pen'⁻¹ * Qᵀ := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = P.F - Q * P.F' * Qᵀ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = P.V' - Qᵀ * P.V * Q := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * (P.F' * W * P.pen'⁻¹) * Qᵀ := ⟨_, rfl⟩
  have eK : ∀ x y, K x y = P.pen'⁻¹ (fibreSite P.a₀ x) (fibreSite P.a₀ y) := fun x y => by
    rw [hK, hQ, trial_lift_entry]
  have eΔ : ∀ x y, Δ x y = P.F x y - P.F' (fibreSite P.a₀ x) (fibreSite P.a₀ y) := fun x y => by
    rw [hΔ, hQ, Matrix.sub_apply, trial_lift_entry]
  have eE : ∀ x y, E x y = (P.F' * W * P.pen'⁻¹) (fibreSite P.a₀ x) (fibreSite P.a₀ y) :=
    fun x y => by rw [hE, hQ, trial_lift_entry]
  have ident : P.G₀ - K = (1 - P.G₀ * P.V) * Δ * (1 - P.V * K) + (1 - P.G₀ * P.V) * E := by
    obtain ⟨p1, p2⟩ := point_pencil P hu0 hh hh'
    have det : ∀ {m : ℕ} [NeZero m] {k a : ℝ} (hk : 0 < k) (Z : Site m → ℝ),
        IsUnit (fieldPencil (respHam Z) 4 1 (stdHt k (P.u ^ 7) a)).det := fun {m} _ {k a} hk Z =>
      isUnit_iff_ne_zero.2 (root_det_ne_zero (hopping_isHermitian.add
        (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x))))
        one_pos fun x => by
          have e : (stdHt k (P.u ^ 7) a x).im = k ^ 2 * P.u ^ 7 := by
            simp only [stdHt, Complex.im_ofReal_mul, Complex.sub_im, Complex.mul_I_im,
              Complex.ofReal_re, Complex.ofReal_im, sub_zero]
          rw [e]
          positivity)
    have d1 := hdet
    have d2 := hP.host.root.1
    have hd2 : IsUnit P.pen'.det := d2
    rw [p1] at d1
    rw [p2] at hd2
    have id := trial_identity Q (det hh P.X) d1 (det hh' P.X') hd2
    rw [← p1, ← p2] at id
    have eF : (fieldPencil (respHam P.X) 4 1 (stdHt P.h (P.u ^ 7) P.aS))⁻¹ = P.F := rfl
    have eF' : (fieldPencil (respHam P.X') 4 1 (stdHt P.h' (P.u ^ 7) (P.d' / P.h' ^ 2)))⁻¹ =
        P.F' := rfl
    have eG : (P.pen P.ν₀)⁻¹ = P.G₀ := rfl
    rw [eF, eF', eG, ← hK, ← hΔ, ← hW] at id
    rw [id, hE, hK]
    simp only [Matrix.mul_assoc]
  -- the strip
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 10 * P.δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have δ0 : 0 ≤ P.δ := le_trans (div_nonneg (pow0 _) two_pos.le) hP.grid.square.1
  have ρ0 : 0 ≤ ρ := hρ ▸ mul_nonneg (by norm_num) (Real.rpow_nonneg δ0 _)
  have hstrip : 2 * ρ + P.h ≤ 24 * σ := by
    have h1 : P.δ ^ (1 / 8 : ℝ) ≤ 1.1 * σ := by
      have h2 : P.δ ≤ (1.1 * σ) ^ 8 := by
        refine hP.grid.square.2.trans ?_
        have e : σ ^ 8 = P.u ^ (-b) := by
          rw [hσ, ← Real.rpow_mul_natCast hu0.le]
          refine congrArg (fun s : ℝ => P.u ^ s) ?_
          push_cast
          ring
        rw [mul_pow, e]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow0 _)
      refine (Real.rpow_le_rpow δ0 h2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : P.h ≤ 2 * σ := by
      refine (hhh'.trans hP.grid.mesh).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      rw [hσ]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [hρ]
    linarith
  have hσ1 : 24 * σ ≤ 1 := by
    have h1 : σ ≤ P.u ^ (-1 : ℝ) := hσ ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 24⁻¹ := inv_anti₀ (by norm_num) hu24
    linarith
  -- the hypotheses of the estimate of the terms
  obtain ⟨χ, hχ⟩ : ∃ χ : Site l → Site l → ℝ,
    χ = fun x y => if P.h * torusDist x y ≤ ρ then 1 else 0 := ⟨_, rfl⟩
  have χ0 : ∀ x y, 0 ≤ χ x y := fun x y => by
    rw [hχ]
    dsimp only
    split_ifs <;> norm_num
  have χc : ∀ x y, χ x y = χ y x := fun x y => by
    rw [hχ]
    dsimp only
    rw [trial_dist_comm]
  have hcol : ∀ w, ∑ z, ‖P.V z w‖ = ∑ z, ‖P.V w z‖ := fun w =>
    Finset.sum_congr rfl fun z _ => hsV z w
  have mass0 : ∀ z, 0 ≤ ∑ w, ‖P.V z w‖ := fun z => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmass : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → P.h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, ∑ w, ‖P.V z w‖ ≤ R * (P.h * m) := hR ▸ hV
  have hs2 : ∀ x, ∑ v, (∑ t, ‖P.V v t‖) * χ x v ≤ R * (24 * σ) := fun x => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
      (trial_mass_strip mass0 hh hl1 ρ0 hstrip hσ1 (by linarith) hmass x)
    rw [χc, hχ]
    dsimp only
    rw [mul_ite, mul_one, mul_zero]
  have hs1 : ∀ y, ∑ w, (∑ z, ‖P.V z w‖) * χ w y ≤ R * (24 * σ) := fun y => by
    simp only [hcol, χc _ y]
    exact hs2 y
  have htor := trial_mass_torus mass0 hh hh1 hl1 A1 hmass
  have h1 : ∀ x, ∑ z, (∑ w, ‖P.V z w‖) * ‖P.G₀ x z‖ ≤ 400 * R * A ^ 3 := fun x => by
    calc _ ≤ ∑ z, A * ((∑ w, ‖P.V z w‖) * Real.exp (-(A⁻¹ * (P.h * torusDist x z)))) :=
          Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (gG x z) (mass0 z)).trans_eq
            (by ring)
      _ ≤ A * (400 * R * A ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (htor x) A0.le
      _ = _ := by ring
  have hKr : ∀ t y, ‖K t y‖ ≤ 2 * A * Real.exp (-(A⁻¹ * (P.h * torusDist y t))) := fun t y => by
    rw [eK]
    refine (gG' _ _).trans ?_
    have d1 := (abs_le.1 (hP.grid.map.dist t y)).1
    rw [trial_dist_comm t y] at d1
    have d2 := mul_le_mul_of_nonneg_left d1 (inv_pos.2 A0).le
    have d3 : A⁻¹ * P.η ≤ 1 / 2 := by
      have η0 : 0 ≤ P.η := (abs_nonneg _).trans (hP.grid.map.dist 0 0)
      exact (mul_le_of_le_one_left η0 (inv_le_one_of_one_le₀ A1)).trans hη
    have d4 : Real.exp (1 / 2) ≤ 2 := by
      refine (Real.le_log_iff_exp_le two_pos).1 ?_
      linarith [Real.log_two_gt_d9]
    have d5 : Real.exp (-(A⁻¹ * (P.h' * torusDist (fibreSite P.a₀ t) (fibreSite P.a₀ y)))) ≤
        2 * Real.exp (-(A⁻¹ * (P.h * torusDist y t))) := by
      refine le_trans (Real.exp_le_exp.2 ?_) ((Real.exp_add _ _).trans_le
        (mul_le_mul_of_nonneg_right d4 (Real.exp_pos _).le))
      linarith
    calc _ ≤ A * (2 * Real.exp (-(A⁻¹ * (P.h * torusDist y t)))) :=
          mul_le_mul_of_nonneg_left d5 A0.le
      _ = _ := by ring
  have h2 : ∀ y, ∑ t, (∑ v, ‖P.V v t‖) * ‖K t y‖ ≤ 800 * R * A ^ 3 := fun y => by
    simp only [hcol]
    calc _ ≤ ∑ t, 2 * A * ((∑ w, ‖P.V t w‖) * Real.exp (-(A⁻¹ * (P.h * torusDist y t)))) :=
          Finset.sum_le_sum fun t _ => (mul_le_mul_of_nonneg_left (hKr t y) (mass0 t)).trans_eq
            (by ring)
      _ ≤ 2 * A * (400 * R * A ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (htor y) (by linarith)
      _ = _ := by ring
  have hKk : ∀ x y, ‖K x y‖ ≤ 2 * A := fun x y => by
    rw [eK]
    exact (gG'1 _ _).trans (by linarith)
  have close := hP.close.entries
  have hΔb : ∀ x y, ‖Δ x y‖ ≤ 2 * φ * χ x y + ε := fun x y => by
    rw [eΔ, hχ]
    dsimp only
    split_ifs with h
    · have := norm_sub_le (P.F x y) (P.F' (fibreSite P.a₀ x) (fibreSite P.a₀ y))
      linarith [gF x y, gF'1 (fibreSite P.a₀ x) (fibreSite P.a₀ y)]
    · rw [mul_zero, zero_add, hε]
      exact close.off x y (by rw [← hρ]; exact not_le.1 h)
  have hEb : ∀ x y, ‖E x y‖ ≤ φ * C * (16 * v) * A := fun x y => by
    rw [eE, hW, hQ, point_diag P hP.grid.map.onto]
    refine (trial_mul_entry _ _ _ _).trans ?_
    have e1 : ∀ b, ‖P.F' (fibreSite P.a₀ x) b‖ * (16 * v * P.h' ^ 2) * A ≤
        φ * (16 * v * P.h' ^ 2) * A * Real.exp (-(ϑ * P.h' * torusDist (fibreSite P.a₀ x) b)) :=
      fun b => by
        have := mul_le_mul_of_nonneg_right (gF' (fibreSite P.a₀ x) b)
          (by positivity : 0 ≤ 16 * v * P.h' ^ 2 * A)
        linarith
    have e2 : (2 * (1 + 2 / (ϑ * P.h'))) ^ 2 * P.h' ^ 2 ≤ C := by
      rw [hC, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : 2 * (1 + 2 / (ϑ * P.h')) * P.h' = 2 * (P.h' + 2 / ϑ) := by field_simp
      rw [this]
      linarith
    calc _ ≤ ∑ b, ‖P.F' (fibreSite P.a₀ x) b‖ * (16 * v * P.h' ^ 2) * A := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul ?_ (gG'1 _ _) (norm_nonneg _)
            (by positivity)
          rw [Matrix.mul_diagonal, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hv ▸ trial_count hP.grid hP.host (by linarith) b) (norm_nonneg _)
      _ ≤ φ * (16 * v * P.h' ^ 2) * A * (2 * (1 + 2 / (ϑ * P.h'))) ^ 2 := by
          refine (Finset.sum_le_sum fun b _ => e1 b).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (trial_exp_torus (mul_pos hϑ hh') _) (by positivity)
      _ = φ * (16 * v) * A * ((2 * (1 + 2 / (ϑ * P.h'))) ^ 2 * P.h' ^ 2) := by ring
      _ ≤ φ * (16 * v) * A * C := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  have main : ∀ x y, ‖(P.G₀ x y - K x y) - Δ x y‖ ≤ (359744 + 6416 * C) * X := fun x y => by
    have t := trial_terms (G := P.G₀) (V := P.V) (K := K) (Δ := Δ) (E := E) χ0 A0.le
      (by linarith : 0 ≤ 2 * A) (by linarith : 0 ≤ 2 * φ) ε0 (by positivity) gG1 hKk hΔb h1 h2
      hs1 hs2 hEb x y
    rw [← ident, Matrix.sub_apply] at t
    exact t.trans (trial_absorb φ1 A1 R1 σ0 ε0 v0 hC0 x1 x2 x3)
  have total : ε + (359744 + 6416 * C) * X ≤ P.u ^ (-D₃) := by linarith
  refine ⟨fun x => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · have a1 := close.diag x
    have a2 := main x x
    rw [eK, eΔ] at a2
    rw [← hε] at a1
    refine le_trans ?_ ((add_le_add a1 a2).trans total)
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    unfold LiftData.F LiftData.F'
    ring
  · have a1 := close.im x y
    have a2 := (Complex.abs_im_le_norm _).trans (main x y)
    rw [eK, eΔ] at a2
    rw [← hε] at a1
    refine le_trans ?_ ((add_le_add a1 a2).trans total)
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
    simp only [Complex.sub_im, LiftData.F, LiftData.F']
    ring
  · have a1 := close.off x y hxy
    have a2 := main x y
    rw [eK, eΔ] at a2
    rw [← hε] at a1
    refine le_trans ?_ ((add_le_add a1 a2).trans total)
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    unfold LiftData.F LiftData.F'
    ring

/-- (23.13) [eq:G52]: `sup|diag G⁰ − ν⁰| ≤ u^{−D₄}`. -/
theorem trial_diag (c : LiftPar) (hc : c.Ok) (D₄ : ℝ) (hD₄ : 0 < D₄) :
    LiftFor c fun _ l _ _ _ P => ∀ x : Site l, ‖P.G₀ x x - P.ν₀ x‖ ≤ P.u ^ (-D₄) := by
  obtain ⟨D, b₀, H⟩ := trial_compare c hc D₄ hD₄
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B hB j
  refine ⟨u₀, fun l l' _ _ P hu hP x => ?_⟩
  have h1 := (H l l' P hu hP).diag x
  have h2 : P.ν (fibreSite P.a₀ x) = P.pen'⁻¹ (fibreSite P.a₀ x) (fibreSite P.a₀ x) :=
    hP.host.root.2.1 _
  unfold LiftData.ν₀
  rwa [h2, ← sub_sub]

end AndersonEdge
