module

public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Support.Box

/-!
# States of low energy on a slightly larger square

A quantitative form of the compactness step of §71.3 [ss:support:3]: a function on the grid of norm
about one, with energy at most the lowest Dirichlet energy of a square plus a small number and with
small mass outside the square, is close to the ground state of the square up to sign.
-/

@[expose] public section

open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The cutoff that is one on `boxSet p n` and decreases with slope `1 / δ` in scaled distance. -/
def boxCut (h δ : ℝ) (p : Site N) (n : ℕ) (x : Site N) : ℝ :=
  max 0 (min 1 (1 - h * ((torusDist x p : ℝ) - n) / δ))

/-! ### The cutoff -/

omit [NeZero N] in
/-- The cutoff takes its values in `[0, 1]`. -/
private lemma near_cut_mem (h δ : ℝ) (p : Site N) (n : ℕ) (x : Site N) :
    0 ≤ boxCut h δ p n x ∧ boxCut h δ p n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

omit [NeZero N] in
/-- The cutoff is one on the square. -/
private lemma near_cut_one {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (p : Site N) {n : ℕ} {x : Site N}
    (hx : torusDist x p ≤ n) : boxCut h δ p n x = 1 := by
  have h1 : (torusDist x p : ℝ) ≤ n := by exact_mod_cast hx
  have h2 : h * ((torusDist x p : ℝ) - n) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith)) hδ.le
  unfold boxCut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

omit [NeZero N] in
/-- The cutoff at width `δ` of the square of half side `d` is zero outside the square of half side
`d + δ`. -/
private lemma near_cut_zero {d h δ : ℝ} (hd : 0 < d) (hh : 0 < h) (hδ : 0 < δ) (p : Site N)
    {x : Site N} (hx : ¬torusDist x p ≤ ⌊(d + δ) / h⌋₊) : boxCut h δ p ⌊d / h⌋₊ x = 0 := by
  have h1 : (d + δ) / h < torusDist x p := (Nat.floor_lt (by positivity)).1 (not_le.1 hx)
  have h2 := Nat.floor_le (show 0 ≤ d / h by positivity)
  rw [div_lt_iff₀ hh] at h1
  rw [le_div_iff₀ hh] at h2
  have h3 : 1 ≤ h * ((torusDist x p : ℝ) - ⌊d / h⌋₊) / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  unfold boxCut
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The truncation to `[0, 1]` does not increase distances. -/
private lemma near_clip_dist (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- The distance to a point changes by at most one along an edge. -/
private lemma near_dist_step (x p e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
    |((torusDist (x + e) p : ℝ)) - torusDist x p| ≤ 1 := by
  have sym : ∀ a b : Site N, torusDist a b = torusDist b a := fun a b => by
    have c : ∀ u v : ZMod N, cyclicDist u v = cyclicDist v u := fun u v => by
      unfold cyclicDist; exact min_comm _ _
    unfold torusDist; rw [c a.1, c a.2]
  have h1 := torusDist_tri (x + e) x p
  have h2 := torusDist_tri x (x + e) p
  have c1 : cyclicDist (1 : ZMod N) 0 ≤ 1 := by
    unfold cyclicDist
    rw [sub_zero]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  have c0 : cyclicDist (0 : ZMod N) 0 = 0 := by simp [cyclicDist]
  have h3 : torusDist (x + e) x ≤ 1 := by
    have c2 : ∀ u v : ZMod N, cyclicDist (u + v) u = cyclicDist v 0 := fun u v => by
      unfold cyclicDist
      rw [add_sub_cancel_left, sub_add_cancel_left, sub_zero, zero_sub]
    rcases he with rfl | rfl <;> simp only [torusDist, Prod.fst_add, Prod.snd_add, c2, c0] <;> omega
  have h4 : torusDist x (x + e) = torusDist (x + e) x := sym _ _
  rw [abs_le]
  constructor
  · have : (torusDist x p : ℝ) ≤ torusDist x (x + e) + torusDist (x + e) p := by exact_mod_cast h2
    have : (torusDist x (x + e) : ℝ) ≤ 1 := by rw [h4]; exact_mod_cast h3
    linarith
  · have : (torusDist (x + e) p : ℝ) ≤ torusDist (x + e) x + torusDist x p := by exact_mod_cast h1
    have : (torusDist (x + e) x : ℝ) ≤ 1 := by exact_mod_cast h3
    linarith

/-- One edge of the energy of a product. Here `o` and `p` say that an end lies in the region where
the multiplier is constant. -/
private lemma near_cut_edge {κ a b x y L : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hL : |a - b| ≤ L) {o p : Prop} [Decidable o] [Decidable p]
    (hab : o → p → a = b) :
    (a * x - b * y) ^ 2 ≤ (1 + κ) * (x - y) ^ 2 + (1 + κ⁻¹) * L ^ 2 *
      ((if o then 0 else x) ^ 2 + (if p then 0 else y) ^ 2) := by
  have hL2 : (a - b) ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hL).1]) (abs_le.1 hL).2
  have key : ∀ c t w : ℝ, 0 ≤ c → c ≤ 1 → (c * w + (a - b) * t) ^ 2 ≤
      (1 + κ) * w ^ 2 + (1 + κ⁻¹) * (L ^ 2 * t ^ 2) := by
    intro c t w hc hc1
    have h1 : (a - b) ^ 2 * t ^ 2 ≤ L ^ 2 * t ^ 2 := by gcongr
    have h2 : (c * w) ^ 2 ≤ w ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc hc1)
    have h3 : 2 * ((c * w) * ((a - b) * t)) ≤ κ * (c * w) ^ 2 + κ⁻¹ * ((a - b) * t) ^ 2 := by
      have := sq_nonneg (κ * (c * w) - (a - b) * t)
      have e : κ⁻¹ * (κ * (c * w) - (a - b) * t) ^ 2 = κ * (c * w) ^ 2 + κ⁻¹ * ((a - b) * t) ^ 2 -
          2 * ((c * w) * ((a - b) * t)) := by field_simp; ring
      have : 0 ≤ κ⁻¹ * (κ * (c * w) - (a - b) * t) ^ 2 := by positivity
      linarith
    calc (c * w + (a - b) * t) ^ 2 ≤ (1 + κ) * (c * w) ^ 2 + (1 + κ⁻¹) * ((a - b) ^ 2 * t ^ 2) := by
          nlinarith
      _ ≤ _ := by gcongr
  by_cases ho : o
  · by_cases hp : p
    · rw [hab ho hp, ← mul_sub, mul_pow]
      simp only [ho, hp, ite_true]
      have : b ^ 2 * (x - y) ^ 2 ≤ 1 * (x - y) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hb.1 hb.2) (sq_nonneg _)
      nlinarith [mul_nonneg hκ.le (sq_nonneg (x - y))]
    · simp only [ho, hp, ite_true, ite_false]
      have := key a y (x - y) ha.1 ha.2
      rw [show a * x - b * y = a * (x - y) + (a - b) * y by ring]; linarith
  · have := key b x (x - y) hb.1 hb.2
    have h0 : 0 ≤ (1 + κ⁻¹) * L ^ 2 * (if p then 0 else y) ^ 2 := by positivity
    simp only [ho, ite_false]
    rw [show a * x - b * y = b * (x - y) + (a - b) * x by ring]; linarith

/-- The energy after the cutoff; every edge at which the cutoff varies has an end outside the
square. -/
theorem boxCut_energy {h δ κ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hκ : 0 < κ) (p : Site N) (n : ℕ)
    (v : Site N → ℝ) : latGrad (fun x => boxCut h δ p n x * v x) ≤ (1 + κ) * latGrad v +
      4 * (1 + κ⁻¹) / δ ^ 2 * latMass h fun x => if torusDist x p ≤ n then 0 else v x := by
  have hl : ∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) →
      |boxCut h δ p n (x + e) - boxCut h δ p n x| ≤ h / δ := fun x e he => by
    unfold boxCut
    refine (near_clip_dist _ _).trans ?_
    have : 1 - h * ((torusDist (x + e) p : ℝ) - n) / δ - (1 - h * ((torusDist x p : ℝ) - n) / δ) =
        -(h / δ * ((torusDist (x + e) p : ℝ) - torusDist x p)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (near_dist_step x p e he)
  set o : Site N → ℝ := fun x => if torusDist x p ≤ n then 0 else v x with ho
  have hE : ∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) →
      (boxCut h δ p n (x + e) * v (x + e) - boxCut h δ p n x * v x) ^ 2 ≤
        (1 + κ) * (v (x + e) - v x) ^ 2 + (1 + κ⁻¹) * (h / δ) ^ 2 * (o (x + e) ^ 2 + o x ^ 2) :=
    fun x e he => near_cut_edge hκ (near_cut_mem _ _ _ _ _) (near_cut_mem _ _ _ _ _) (hl x e he)
      (fun h1 h2 => by rw [near_cut_one hh hδ p h1, near_cut_one hh hδ p h2])
  have hsum : ∀ e : Site N, ∑ x, o (x + e) ^ 2 = ∑ x, o x ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) fun x => o x ^ 2
  unfold latGrad latMass
  refine (Finset.sum_le_sum fun x _ => add_le_add (hE x (1, 0) (Or.inl rfl))
    (hE x (0, 1) (Or.inr rfl))).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  field_simp; ring

/-! ### Two squares with nearby sides -/

/-- A site lies in the square if both of its offsets from the centre are at most `n`. -/
private lemma near_box_mem (p x : Site N) (n : ℕ) : torusDist x p ≤ n ↔
    (x.1 - p.1).valMinAbs.natAbs ≤ n ∧ (x.2 - p.2).valMinAbs.natAbs ≤ n := by
  have c : ∀ a b : ZMod N, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · simp
  rw [torusDist, c, c, max_le_iff]

/-- The square has at most `(2 n + 1)²` sites. -/
private lemma near_box_card (p : Site N) (n : ℕ) :
    (Finset.univ.filter fun x : Site N => torusDist x p ≤ n).card ≤ (2 * n + 1) ^ 2 := by
  have hc : (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).card = (2 * n + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, sq]
    have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [this]
  rw [← hc]
  refine Finset.card_le_card_of_injOn
    (fun x => ((x.1 - p.1).valMinAbs, (x.2 - p.2).valMinAbs)) (fun x hx => ?_) fun x _ y _ hxy => ?_
  · have h := (near_box_mem p x n).1 (Finset.mem_filter.1 hx).2
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    omega
  · have h := Prod.mk.inj hxy
    have h1 := sub_left_inj.1 (ZMod.injective_valMinAbs h.1)
    have h2 := sub_left_inj.1 (ZMod.injective_valMinAbs h.2)
    exact Prod.ext h1 h2

/-- A cosine wave of the longer period `M'` is small beyond the shorter half period `M`. -/
private lemma near_wave_tail {M M' t : ℝ} (hM' : 0 < M') (ht : M ≤ |t|) (ht' : |t| ≤ M') :
    |Real.cos (Real.pi * t / (2 * M'))| ≤ Real.pi / 2 * ((M' - M) / M') := by
  have e : Real.cos (Real.pi * t / (2 * M')) = Real.sin (Real.pi / 2 * ((M' - |t|) / M')) := by
    have a : Real.pi / 2 * ((M' - |t|) / M') = Real.pi / 2 - |Real.pi * t / (2 * M')| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * M')]
      field_simp
    rw [a, Real.sin_pi_div_two_sub, Real.cos_abs]
  have h0 : 0 ≤ Real.pi / 2 * ((M' - |t|) / M') :=
    mul_nonneg (by positivity) (div_nonneg (by linarith) hM'.le)
  rw [e]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_of_nonneg h0]
  gcongr

/-- Two cosine waves of nearby half periods on the shorter window. -/
private lemma near_wave_diff {M M' t : ℝ} (hM : 0 < M) (hMM : M ≤ M') (ht : |t| ≤ M) :
    |Real.cos (Real.pi * t / (2 * M')) - Real.cos (Real.pi * t / (2 * M))| ≤
      Real.pi / 2 * ((M' - M) / M') := by
  have hM' : 0 < M' := hM.trans_le hMM
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have e : Real.pi * t / (2 * M') - Real.pi * t / (2 * M) =
      -(Real.pi / 2 * ((M' - M) / M') * (t / M)) := by
    field_simp
    ring
  have h0 : 0 ≤ Real.pi / 2 * ((M' - M) / M') :=
    mul_nonneg (by positivity) (div_nonneg (by linarith) hM'.le)
  rw [e, abs_neg, abs_mul, abs_of_nonneg h0, abs_div, abs_of_pos hM]
  exact mul_le_of_le_one_right h0 ((div_le_one hM).2 ht)

/-- The pointwise difference of the two ground states, §71.3 [ss:support:3]. -/
private lemma near_state_point (p x : Site N) {n n' : ℕ} (hnn : n ≤ n') (hx : torusDist x p ≤ n') :
    |boxState p n' x - boxState p n x| ≤
      5 * (((n' : ℝ) - n) / ((n' : ℝ) + 1)) / ((n : ℝ) + 1) := by
  set M : ℝ := (n : ℝ) + 1 with hM
  set M' : ℝ := (n' : ℝ) + 1 with hM'
  have hM0 : 0 < M := by positivity
  have hM0' : 0 < M' := by positivity
  have hMM : M ≤ M' := by rw [hM, hM']; gcongr
  have hr : (n' : ℝ) - n = M' - M := by rw [hM, hM']; ring
  rw [hr]
  set r := (M' - M) / M' with hrd
  have r0 : 0 ≤ r := div_nonneg (by linarith) hM0'.le
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have cast_le : ∀ (t : ℤ) (m : ℕ), t.natAbs ≤ m → |(t : ℝ)| ≤ m := fun t m ht => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast ht
  have cast_lt : ∀ (t : ℤ) (m : ℕ), ¬t.natAbs ≤ m → (m : ℝ) + 1 ≤ |(t : ℝ)| := fun t m ht => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.succ_le_of_lt (not_le.1 ht)
  have hab' := (near_box_mem p x n').1 hx
  have ha' : |((x.1 - p.1).valMinAbs : ℝ)| ≤ M' :=
    (cast_le _ _ hab'.1).trans (by rw [hM']; linarith)
  have hb' : |((x.2 - p.2).valMinAbs : ℝ)| ≤ M' :=
    (cast_le _ _ hab'.2).trans (by rw [hM']; linarith)
  unfold boxState
  rw [ite_eq_left hx, ← hM, ← hM']
  by_cases hxn : torusDist x p ≤ n
  · rw [ite_eq_left hxn]
    have hab := (near_box_mem p x n).1 hxn
    have ha : |((x.1 - p.1).valMinAbs : ℝ)| ≤ M :=
      (cast_le _ _ hab.1).trans (by rw [hM]; linarith)
    have hb : |((x.2 - p.2).valMinAbs : ℝ)| ≤ M :=
      (cast_le _ _ hab.2).trans (by rw [hM]; linarith)
    have d1 := near_wave_diff hM0 hMM ha
    have d2 := near_wave_diff hM0 hMM hb
    rw [← hrd] at d1 d2
    set A' := Real.cos (Real.pi * ((x.1 - p.1).valMinAbs : ℝ) / (2 * M'))
    set B' := Real.cos (Real.pi * ((x.2 - p.2).valMinAbs : ℝ) / (2 * M'))
    set A := Real.cos (Real.pi * ((x.1 - p.1).valMinAbs : ℝ) / (2 * M))
    set B := Real.cos (Real.pi * ((x.2 - p.2).valMinAbs : ℝ) / (2 * M))
    have e : A' * B' / M' - A * B / M =
        -(A' * B' * (r / M)) + ((A' - A) * B' + A * (B' - B)) / M := by
      rw [hrd]
      field_simp
      ring
    have t1 : |-(A' * B' * (r / M))| ≤ r / M := by
      rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg r0 hM0.le)]
      refine mul_le_of_le_one_left (div_nonneg r0 hM0.le) ?_
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have t2 : |((A' - A) * B' + A * (B' - B)) / M| ≤ 4 * r / M := by
      rw [abs_div, abs_of_pos hM0]
      gcongr
      have u1 : |(A' - A) * B'| ≤ Real.pi / 2 * r := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans d1
      have u2 : |A * (B' - B)| ≤ Real.pi / 2 * r := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans d2
      refine (abs_add_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hπ r0]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  · rw [ite_eq_right hxn, sub_zero]
    have key : |Real.cos (Real.pi * ((x.1 - p.1).valMinAbs : ℝ) / (2 * M')) *
        Real.cos (Real.pi * ((x.2 - p.2).valMinAbs : ℝ) / (2 * M'))| ≤ Real.pi / 2 * r := by
      rw [abs_mul]
      rw [near_box_mem p x n, not_and_or] at hxn
      rcases hxn with h1 | h1
      · have w := near_wave_tail hM0' (cast_lt _ _ h1) ha'
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans w
      · have w := near_wave_tail hM0' (cast_lt _ _ h1) hb'
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans w
    rw [abs_div, abs_of_pos hM0']
    refine div_le_div₀ (mul_nonneg (by norm_num) r0) ?_ hM0 hMM
    exact key.trans (mul_le_mul_of_nonneg_right (by linarith) r0)

/-- The ground states of two squares with nearby sides are close. -/
theorem boxState_dist {d θ : ℝ} (hd : 0 < d) (hθ : 0 < θ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ h δ : ℝ, 0 < h → h ≤ δ₀ → 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ) [NeZero N] (p : Site N),
      2 * (d + 1) + 1 ≤ N * h →
        ∑ x, (boxState p ⌊(d + δ) / h⌋₊ x - boxState p ⌊d / h⌋₊ x) ^ 2 ≤ θ := by
  refine ⟨d * Real.sqrt θ / 20, by positivity, fun h δ hh hhδ hδ hδδ N _ p _ => ?_⟩
  set n := ⌊d / h⌋₊ with hn
  set n' := ⌊(d + δ) / h⌋₊ with hn'
  have hnn : n ≤ n' := Nat.floor_le_floor (by gcongr; linarith)
  have hM0 : (0 : ℝ) < n + 1 := by positivity
  have hM0' : (0 : ℝ) < n' + 1 := by positivity
  set r : ℝ := ((n' : ℝ) - n) / ((n' : ℝ) + 1) with hr
  set s : ℝ := ((n' : ℝ) - n) / ((n : ℝ) + 1) with hs
  have hdiff : (0 : ℝ) ≤ n' - n := sub_nonneg.2 (by exact_mod_cast hnn)
  have s0 : 0 ≤ s := div_nonneg hdiff hM0.le
  have s1 : s ≤ Real.sqrt θ / 10 := by
    have h1 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ (d + δ) / h by positivity))
    have h2 := (Nat.lt_floor_add_one (d / h)).le
    rw [div_le_iff₀ hh] at h2
    rw [← hn'] at h1
    rw [← hn] at h2
    rw [hs, div_le_iff₀ hM0]
    refine le_of_mul_le_mul_right ?_ hh
    have h3 : ((n' : ℝ) - n) * h ≤ Real.sqrt θ / 10 * d := by
      have : Real.sqrt θ / 10 * d = 2 * (d * Real.sqrt θ / 20) := by ring
      nlinarith
    refine h3.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpt : ∀ x : Site N, (boxState p n' x - boxState p n x) ^ 2 ≤
      if torusDist x p ≤ n' then (5 * r / ((n : ℝ) + 1)) ^ 2 else 0 := fun x => by
    split_ifs with hx
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (near_state_point p x hnn hx) 2
    · have h1 : boxState p n' x = 0 := ite_eq_right hx
      have h2 : boxState p n x = 0 := ite_eq_right fun h => hx (h.trans hnn)
      rw [h1, h2, sub_zero, zero_pow two_ne_zero]
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun x : Site N => torusDist x p ≤ n').card : ℝ) ≤
      (2 * ((n' : ℝ) + 1)) ^ 2 := by
    have h1 : ((Finset.univ.filter fun x : Site N => torusDist x p ≤ n').card : ℝ) ≤
        (2 * (n' : ℝ) + 1) ^ 2 := by exact_mod_cast near_box_card p n'
    refine h1.trans ?_
    gcongr
    linarith
  refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans ?_
  have e : (2 * ((n' : ℝ) + 1)) ^ 2 * (5 * r / ((n : ℝ) + 1)) ^ 2 = 100 * s ^ 2 := by
    rw [hr, hs]
    field_simp
    ring
  rw [e]
  have h4 := pow_le_pow_left₀ s0 s1 2
  rw [div_pow (Real.sqrt θ), Real.sq_sqrt hθ.le] at h4
  linarith

/-! ### Masses and sizes -/

/-- A mass is not negative. -/
private lemma near_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f := by
  unfold latMass; positivity

/-- The mass of a sum. -/
private lemma near_mass_add (h : ℝ) (f g : Site N → ℝ) :
    latMass h (fun x => f x + g x) ≤ 2 * latMass h f + 2 * latMass h g := by
  unfold latMass
  have : ∑ x, (f x + g x) ^ 2 ≤ 2 * (∑ x, f x ^ 2) + 2 * (∑ x, g x ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - g x)]
  calc _ ≤ h ^ 2 * (2 * (∑ x, f x ^ 2) + 2 * (∑ x, g x ^ 2)) := by gcongr
    _ = _ := by ring

/-- The mass grows with the modulus. -/
private lemma near_mass_mono {h : ℝ} {f g : Site N → ℝ} (H : ∀ x, f x ^ 2 ≤ g x ^ 2) :
    latMass h f ≤ latMass h g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => H x) (sq_nonneg h)

/-- The mass of a multiple of a state with sum of squares one, at height `h⁻¹`. -/
private lemma near_mass_unit {h : ℝ} (hh : 0 < h) (u : Site N → ℝ) (hu : ∑ x, u x ^ 2 = 1)
    (c : ℝ) : latMass h (fun x => c * (h⁻¹ * u x)) = c ^ 2 := by
  unfold latMass
  have : ∀ x, (c * (h⁻¹ * u x)) ^ 2 = (c * h⁻¹) ^ 2 * u x ^ 2 := fun x => by ring
  simp_rw [this]
  rw [← Finset.mul_sum, hu]; field_simp

/-- The mass of the part orthogonal to a state with sum of squares one. -/
private lemma near_mass_orth {h : ℝ} (hh : 0 < h) (u w : Site N → ℝ) (hu : ∑ x, u x ^ 2 = 1) :
    latMass h (fun x => w x - h * (∑ y, u y * w y) * (h⁻¹ * u x)) =
      latMass h w - h ^ 2 * (∑ y, u y * w y) ^ 2 := by
  set c := ∑ y, u y * w y with hc
  unfold latMass
  have e : ∀ x, (w x - h * c * (h⁻¹ * u x)) ^ 2 = w x ^ 2 - 2 * c * (u x * w x) + c ^ 2 * u x ^ 2 :=
    fun x => by field_simp; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, ← hc]
  ring

/-- The sizes of `⌊d / h⌋`. -/
private lemma near_floor {d h : ℝ} (hh : 0 < h) (hhd : h ≤ d) : 1 ≤ ⌊d / h⌋₊ ∧
    d ≤ (⌊d / h⌋₊ + 1) * h ∧ (⌊d / h⌋₊ + 1 : ℝ) * h ≤ d + h := by
  have h1 : 1 ≤ d / h := (one_le_div hh).2 hhd
  have h2 := Nat.floor_le (zero_le_one.trans h1)
  have h3 := (Nat.lt_floor_add_one (d / h)).le
  rw [le_div_iff₀ hh] at h2
  rw [div_le_iff₀ hh] at h3
  exact ⟨Nat.one_le_floor_iff _ |>.2 h1, h3, by linarith⟩

omit [NeZero N] in
/-- The squares of half sides up to `d + 1 / 2` fit in the torus. -/
private lemma near_fits {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hh1 : h ≤ 1)
    (hN : 2 * (d + 1) + 1 ≤ N * h) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    2 * ⌊(d + t) / h⌋₊ + 2 ≤ N := by
  have h2 := (le_div_iff₀ hh).1 (Nat.floor_le (show 0 ≤ (d + t) / h by positivity))
  have : (2 * (⌊(d + t) / h⌋₊ : ℝ) + 2) * h ≤ N * h := by nlinarith
  exact_mod_cast le_of_mul_le_mul_right this hh

/-! ### States of low energy -/

/-- The lowest energy of a square of half side at least `d + δ`, against that of half side `d`. -/
private lemma near_low {d h δ : ℝ} (hd : 0 < d) (hh : 0 < h) (hδ : 0 ≤ δ) {m : ℕ} (hm : 1 ≤ m)
    (h1 : d + δ ≤ ((m : ℝ) + 1) * h) (h2 : ((m : ℝ) + 1) * h ≤ d + δ + h) :
    Real.pi ^ 2 / (2 * d ^ 2) * (1 - 2 * δ / d - 3 * h / d) ≤ boxLow h m := by
  refine le_trans ?_ (boxLow_bounds hh hm).1
  set Λ := Real.pi ^ 2 / (2 * d ^ 2) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set q := ((m : ℝ) + 1) * h with hq
  have q0 : 0 < q := by linarith
  have r1 : 1 - 2 * (δ + h) / d ≤ d ^ 2 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have r2 : q ^ 2 ≤ (d + (δ + h)) ^ 2 := by gcongr; linarith
    rcases le_total (1 - 2 * (δ + h) / d) 0 with r3 | r3
    · nlinarith [mul_nonneg (neg_nonneg.2 r3) (sq_nonneg q)]
    · refine (mul_le_mul_of_nonneg_left r2 r3).trans ?_
      have e : (1 - 2 * (δ + h) / d) * (d + (δ + h)) ^ 2 =
          d ^ 2 - (δ + h) ^ 2 * (3 + 2 * (δ + h) / d) := by field_simp; ring
      rw [e]
      have : 0 ≤ (δ + h) ^ 2 * (3 + 2 * (δ + h) / d) := by positivity
      linarith
  have r4 : ((m : ℝ) + 1)⁻¹ ^ 2 ≤ h / d := by
    have r5 : ((m : ℝ) + 1)⁻¹ ≤ h / d := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ hh]; linarith
    have r6 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith)
    have r7 : 0 ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  have r8 : Real.pi ^ 2 / (2 * q ^ 2) = Λ * (d ^ 2 / q ^ 2) := by rw [hΛ]; field_simp
  rw [r8, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hΛ0.le
  have r9 : d ^ 2 / q ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; gcongr; linarith
  have r10 : 0 ≤ d ^ 2 / q ^ 2 := by positivity
  have e : 1 - 2 * δ / d - 3 * h / d = 1 - 2 * (δ + h) / d - h / d := by field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left r4 r10, mul_le_mul_of_nonneg_right r9
    (by positivity : 0 ≤ h / d)]

/-- The sign nearest to a real number, against the distance of its square from one. -/
private lemma near_sign (c : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (c - s) ^ 2 ≤ |c ^ 2 - 1| := by
  rcases le_total 0 c with h0 | h0
  · refine ⟨1, Or.inl rfl, ?_⟩
    have e : |c ^ 2 - 1| = |c - 1| * (c + 1) := by
      rw [show c ^ 2 - 1 = (c - 1) * (c + 1) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ c + 1)]
    rw [e, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have e : |c ^ 2 - 1| = |c - -1| * (1 - c) := by
      rw [show c ^ 2 - 1 = (c - -1) * -(1 - c) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
    rw [e, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)

/-- The energy of the cut function above the lowest one of the larger square bounds its distance
from the ground state: the excess against the gap `Λ / 4`. -/
private lemma near_excess {Λ τ δ η d h K lam lam' μ e : ℝ} (hΛ0 : 0 < Λ) (hd : 0 < d)
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hhη : h ≤ η) (t2 : δ ≤ 1 / 2)
    (t4 : δ * (8 * (1 + 2 / d)) ≤ τ)
    (y5 : η * (8 * (2 + K + 3 * Λ / d + 2 * Λ)) ≤ Λ * τ) (l3 : lam ≤ Λ) (l3' : lam' ≤ Λ)
    (l0' : 0 ≤ lam') (low : Λ * (1 - 2 * δ / d - 3 * h / d) ≤ lam') (hμ : 1 - 2 * η ≤ μ)
    (z1 : lam' * μ + Λ / 4 * e ≤ (1 + δ) * (lam + η) + K * η) : e ≤ τ := by
  have z2 : lam' * (1 - 2 * η) ≤ lam' * μ := mul_le_mul_of_nonneg_left hμ l0'
  have z3 : lam' * η ≤ Λ * η := mul_le_mul_of_nonneg_right l3' hη0.le
  have z4 : δ * lam ≤ δ * Λ := mul_le_mul_of_nonneg_left l3 hδ0.le
  have z5 : δ * η ≤ η := by nlinarith
  have z6 : Λ * (1 - 2 * δ / d - 3 * h / d) = Λ - Λ * (2 * δ / d) - 3 * Λ / d * h := by ring
  have z7 : 3 * Λ / d * h ≤ 3 * Λ / d * η := by gcongr
  have z8 : δ * Λ + Λ * (2 * δ / d) ≤ Λ * τ / 8 := by
    have : δ * Λ + Λ * (2 * δ / d) = Λ * (δ * (8 * (1 + 2 / d))) / 8 := by field_simp
    rw [this]; gcongr
  have z9 : Λ / 4 * e ≤ Λ / 4 * τ := by nlinarith
  exact le_of_mul_le_mul_left z9 (by positivity)

/-- The statement of `near_ground` at one mesh and one torus, with the constants as parameters. -/
private lemma near_close {d θ δ η h : ℝ} (hd : 0 < d) (hδ0 : 0 < δ)
    (t2 : δ ≤ 1 / 2) (t3 : δ ≤ d / 2) (t4 : δ * (8 * (1 + 2 / d)) ≤ θ / 48) (hη0 : 0 < η)
    (y2 : η ≤ θ / 60) (y3 : η ≤ d / 2) (y4 : η ≤ 1)
    (y5 : η * (8 * (2 + 4 * (1 + δ⁻¹) / δ ^ 2 + 3 * (Real.pi ^ 2 / (2 * d ^ 2)) / d +
      2 * (Real.pi ^ 2 / (2 * d ^ 2)))) ≤ Real.pi ^ 2 / (2 * d ^ 2) * (θ / 48))
    (hh : 0 < h) (hhη : h ≤ η) (p : Site N) (v : Site N → ℝ) (hN : 2 * (d + 1) + 1 ≤ N * h)
    (hv1 : |latMass h v - 1| ≤ η) (hv2 : latGrad v ≤ boxLow h ⌊d / h⌋₊ + η)
    (hv3 : latMass h (fun x => if torusDist x p ≤ ⌊d / h⌋₊ then 0 else v x) ≤ η)
    (H2 : ∑ x, (boxState p ⌊(d + δ) / h⌋₊ x - boxState p ⌊d / h⌋₊ x) ^ 2 ≤ θ / 12) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      latMass h (fun x => v x - s * (h⁻¹ * boxState p ⌊d / h⌋₊ x)) ≤ θ := by
  have hh1 : h ≤ 1 := hhη.trans y4
  have hhd : h ≤ d / 2 := hhη.trans y3
  obtain ⟨n1, n2, -⟩ := near_floor hh (by linarith : h ≤ d)
  obtain ⟨m1, m2, m3⟩ := near_floor (d := d + δ) hh (by linarith)
  have hfit : 2 * ⌊d / h⌋₊ + 2 ≤ N := by
    simpa using near_fits hd hh hh1 hN le_rfl (by norm_num)
  have hfit' : 2 * ⌊(d + δ) / h⌋₊ + 2 ≤ N := near_fits hd hh hh1 hN hδ0.le t2
  have hcut : ∀ x : Site N, ¬torusDist x p ≤ ⌊(d + δ) / h⌋₊ →
      boxCut h δ p ⌊d / h⌋₊ x = 0 := fun x hx => near_cut_zero hd hh hδ0 p hx
  generalize ⌊d / h⌋₊ = n at *
  generalize ⌊(d + δ) / h⌋₊ = n' at *
  obtain ⟨-, sn, -, -⟩ := boxState_spec hh p hfit
  obtain ⟨-, sn', -, -⟩ := boxState_spec hh p hfit'
  obtain ⟨-, l2, -⟩ := boxLow_bounds hh n1
  obtain ⟨-, k2, k3⟩ := boxLow_bounds hh m1
  -- the lowest energies and the gap
  have low := near_low hd hh hδ0.le m1 m2 m3
  have hΛ0 : 0 < Real.pi ^ 2 / (2 * d ^ 2) := by positivity
  have l3 : boxLow h n ≤ Real.pi ^ 2 / (2 * d ^ 2) := l2.trans (by gcongr)
  have l3' : boxLow h n' ≤ Real.pi ^ 2 / (2 * d ^ 2) := k2.trans (by gcongr; linarith)
  have l0' : 0 ≤ boxLow h n' := by unfold boxLow; positivity
  have gap : Real.pi ^ 2 / (2 * d ^ 2) / 4 ≤ boxGap h n' := by
    refine le_trans ?_ k3
    have : Real.pi ^ 2 / (2 * d ^ 2) / 4 = Real.pi ^ 2 / (2 * (2 * d) ^ 2) := by
      field_simp; norm_num
    have hq2 : ((n' : ℝ) + 1) * h ≤ 2 * d := by linarith
    rw [this]; gcongr
  -- the cut function
  obtain ⟨W, hW⟩ : ∃ W : Site N → ℝ, W = fun x => boxCut h δ p n x * v x := ⟨_, rfl⟩
  have en : latGrad W ≤ (1 + δ) * latGrad v + 4 * (1 + δ⁻¹) / δ ^ 2 *
      latMass h (fun x => if torusDist x p ≤ n then 0 else v x) := by
    rw [hW]; exact boxCut_energy hh hδ0 hδ0 p n v
  have hWs : SuppIn (boxSet p n') W := fun x hx => by
    rw [hW]; simp only; rw [hcut x hx, zero_mul]
  have hg := box_gap hh p hfit' hWs
  obtain ⟨c, hc⟩ : ∃ c, c = h * ∑ y, boxState p n' y * W y := ⟨_, rfl⟩
  have hexp := near_mass_orth hh (boxState p n') W sn'
  have hc2 : h ^ 2 * (∑ y, boxState p n' y * W y) ^ 2 = c ^ 2 := by rw [hc]; ring
  rw [hc2] at hg hexp
  have hpos : 0 ≤ latMass h W - c ^ 2 := hexp ▸ near_mass_nonneg _ _
  have hdiff : latMass h (fun x => v x - W x) ≤
      latMass h (fun x => if torusDist x p ≤ n then 0 else v x) := near_mass_mono fun x => by
    simp only [hW]
    split_ifs with hx
    · rw [near_cut_one hh hδ0 p hx]; simp
    · have b := near_cut_mem h δ p n x
      have : v x - boxCut h δ p n x * v x = (1 - boxCut h δ p n x) * v x := by ring
      rw [this, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  have hWle : latMass h W ≤ latMass h v := near_mass_mono fun x => by
    have b := near_cut_mem h δ p n x
    simp only [hW]; rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ b.1 b.2)
  have hWge : latMass h v ≤
      latMass h W + latMass h (fun x => if torusDist x p ≤ n then 0 else v x) := by
    unfold latMass
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
    simp only [hW]
    split_ifs with hx
    · rw [near_cut_one hh hδ0 p hx]; simp
    · nlinarith [sq_nonneg (boxCut h δ p n x * v x)]
  have hv := abs_le.1 hv1
  -- the distance from the ground state
  have key : latMass h W - c ^ 2 ≤ θ / 48 := by
    refine near_excess (lam := boxLow h n) (lam' := boxLow h n') (μ := latMass h W)
      (K := 4 * (1 + δ⁻¹) / δ ^ 2) hΛ0 hd hδ0 hη0 hhη t2 t4 y5 l3 l3' l0' low
      (by linarith) ?_
    have hK0 : 0 < 4 * (1 + δ⁻¹) / δ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right gap hpos
    have a1 := mul_le_mul_of_nonneg_left hv2 (by linarith : 0 ≤ 1 + δ)
    have a2 := mul_le_mul_of_nonneg_left hv3 hK0.le
    linarith
  -- the sign
  obtain ⟨s, hs, hcs⟩ := near_sign c
  have hcs' : (c - s) ^ 2 ≤ 2 * η + θ / 48 :=
    hcs.trans (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨s, hs, ?_⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e : (fun x => v x - s * (h⁻¹ * boxState p n x)) = fun x =>
      ((v x - W x) + s * (h⁻¹ * (boxState p n' x - boxState p n x))) +
        ((W x - h * (∑ y, boxState p n' y * W y) * (h⁻¹ * boxState p n' x)) +
          (c - s) * (h⁻¹ * boxState p n' x)) := by
    funext x; rw [← hc]; ring
  have p1 := near_mass_add h
    (fun x => (v x - W x) + s * (h⁻¹ * (boxState p n' x - boxState p n x)))
    (fun x => (W x - h * (∑ y, boxState p n' y * W y) * (h⁻¹ * boxState p n' x)) +
      (c - s) * (h⁻¹ * boxState p n' x))
  have p2 := near_mass_add h (fun x => v x - W x)
    fun x => s * (h⁻¹ * (boxState p n' x - boxState p n x))
  have p3 := near_mass_add h
    (fun x => W x - h * (∑ y, boxState p n' y * W y) * (h⁻¹ * boxState p n' x))
    fun x => (c - s) * (h⁻¹ * boxState p n' x)
  have p4 : latMass h (fun x => s * (h⁻¹ * (boxState p n' x - boxState p n x))) ≤ θ / 12 := by
    refine le_trans (le_of_eq ?_) H2
    unfold latMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow s, hs2, one_mul, ← mul_pow, mul_inv_cancel_left₀ hh.ne']
  have p5 := near_mass_unit hh (boxState p n') sn' (c - s)
  rw [e]
  refine p1.trans ?_
  rw [hexp] at p3
  rw [p5] at p3
  linarith

/-- The approximation of `e^{-Y} f` by the free ground state of `D`, up to sign, in quantitative
form, §71.3 [ss:support:3]. -/
theorem near_ground {d θ : ℝ} (hd : 0 < d) (hθ : 0 < θ) : ∃ η : ℝ, 0 < η ∧
    ∀ h : ℝ, 0 < h → h ≤ η → ∀ (N : ℕ) [NeZero N] (p : Site N) (v : Site N → ℝ),
      2 * (d + 1) + 1 ≤ N * h → |latMass h v - 1| ≤ η → latGrad v ≤ boxLow h ⌊d / h⌋₊ + η →
      latMass h (fun x => if torusDist x p ≤ ⌊d / h⌋₊ then 0 else v x) ≤ η →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          latMass h (fun x => v x - s * (h⁻¹ * boxState p ⌊d / h⌋₊ x)) ≤ θ := by
  obtain ⟨δ₀, hδ₀, H2⟩ := boxState_dist hd (show 0 < θ / 12 by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ,
      δ = min (min δ₀ (1 / 2)) (min (d / 2) (θ / 48 / (8 * (1 + 2 / d)))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have t1 : δ ≤ δ₀ := hδ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have t2 : δ ≤ 1 / 2 := hδ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have t3 : δ ≤ d / 2 := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have t4 : δ ≤ θ / 48 / (8 * (1 + 2 / d)) := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at t4
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.pi ^ 2 / (2 * d ^ 2) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * (1 + δ⁻¹) / δ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (min δ₀ (θ / 60)) (min (min (d / 2) 1)
      (Λ * (θ / 48) / (8 * (2 + K + 3 * Λ / d + 2 * Λ)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have y1 : η ≤ δ₀ := hη ▸ (min_le_left _ _).trans (min_le_left _ _)
  have y2 : η ≤ θ / 60 := hη ▸ (min_le_left _ _).trans (min_le_right _ _)
  have y3 : η ≤ d / 2 :=
    hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have y4 : η ≤ 1 := hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have y5 : η ≤ Λ * (θ / 48) / (8 * (2 + K + 3 * Λ / d + 2 * Λ)) :=
    hη ▸ (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity), hK, hΛ] at y5
  exact ⟨η, hη0, fun h hh hhη N _ p v hN hv1 hv2 hv3 =>
    near_close hd hδ0 t2 t3 t4 hη0 y2 y3 y4 y5 hh hhη p v hN hv1 hv2 hv3
      (H2 h δ hh (hhη.trans y1) hδ0 t1 N p hN)⟩

end AndersonEdge
