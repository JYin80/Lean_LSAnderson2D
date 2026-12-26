module

public import AndersonEdge.Lift.FreeHt
public import AndersonEdge.Lift.Map
public import AndersonEdge.Restart.Decay
public import AndersonEdge.Restart.FreeDiff

/-!
# The free inverses of the two grids at distinct representatives

§23.2 [sub:warm-lift-2], free comparison: the split at the scaled frequency `R`, the row sums over
the representatives, and (23.7) [eq:G46].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Fourier Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Positions on the two grids -/

section Positions

variable {l l' : ℕ} [NeZero l] [NeZero l']

omit [NeZero l'] in
/-- One step on the circle before the last site. -/
private lemma freeOff_val_succ {z : ZMod l'} (h : z.val + 1 < l') : (z + 1).val = z.val + 1 := by
  have : Fact (1 < l') := ⟨by omega⟩
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_one]
  exact h

/-- Two sites of the circle and their images under the map of §23.1 [sub:warm-lift-1] have signed
scaled displacements within `h'`, if the arc between the images is not almost the whole circle. -/
private lemma freeOff_pos_arc {h h' η : ℝ} {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀)
    (t s : ZMod l) (hq : (a₀ s - a₀ t).val + 1 < l') :
    ∃ N : ℤ, s - t = (N : ZMod l) ∧ |h * N - h' * (a₀ s - a₀ t).val| ≤ h' := by
  obtain ⟨q, hqe⟩ : ∃ q, q = (a₀ s - a₀ t).val := ⟨_, rfl⟩
  rw [← hqe] at hq ⊢
  have hh := hm.mesh.1
  obtain ⟨A, hA⟩ := hm.preimage (a₀ t) (q + 1) hq.le
  have harc := hm.arc (a₀ t) (q + 1) hq.le
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.filter fun u => (a₀ u - a₀ t).val < q + 1).card :=
    ⟨_, rfl⟩
  rw [← hn] at harc
  simp only [← hn] at hA
  have hnl : n ≤ l := by
    rw [hn]
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_univ, ZMod.card]
  have hval : ∀ i, i < n → (A + (i : ZMod l) - A).val = i := fun i hi => by
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hi.trans_le hnl)]
  have hback : ∀ u : ZMod l, A + (((u - A).val : ℕ) : ZMod l) = u := fun u => by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, v = fun i : ℕ => (a₀ (A + (i : ZMod l)) - a₀ t).val := ⟨_, rfl⟩
  have hvu : ∀ u : ZMod l, v (u - A).val = (a₀ u - a₀ t).val := fun u => by
    rw [hv]; simp only [hback]
  have hvq : ∀ i, i < n → v i < q + 1 := fun i hi => by
    rw [hv]
    exact (hA _).2 (by rw [hval i hi]; exact hi)
  have hmono : ∀ i j, i ≤ j → j < n → v i ≤ v j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have h1 := hvq j (by omega)
      have e : A + ((j + 1 : ℕ) : ZMod l) = A + (j : ZMod l) + 1 := by push_cast; ring
      rw [hv] at h1 ⊢
      simp only at h1 ⊢
      rw [e]
      rcases hm.step (A + (j : ZMod l)) with h2 | h2
      · rw [h2]
      · rw [h2, add_sub_right_comm, freeOff_val_succ (by omega)]
        omega
  have ht : (t - A).val < n := (hA t).1 (by simp)
  have hs : (s - A).val < n := (hA s).1 (by omega)
  have hvt : v (t - A).val = 0 := by rw [hvu]; simp
  have hvs : v (s - A).val = q := by rw [hvu, hqe]
  refine ⟨((s - A).val : ℤ) - (t - A).val, ?_, ?_⟩
  · push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have harc1 := (abs_le.1 harc).2
  have harc2 := (abs_le.1 harc).1
  push_cast at harc1 harc2 ⊢
  have htR : ((t - A).val : ℝ) + 1 ≤ n := by exact_mod_cast ht
  have hsR : ((s - A).val : ℝ) + 1 ≤ n := by exact_mod_cast hs
  have ht0 : (0 : ℝ) ≤ (t - A).val := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (s - A).val := Nat.cast_nonneg _
  have hup : h * ((s - A).val - (t - A).val : ℝ) ≤ h * (n - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hh.le
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · have hlow : h * ((t - A).val - (s - A).val : ℝ) ≤ h * (n - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    rw [h0] at harc1 ⊢
    push_cast at harc1 ⊢
    rw [abs_le]
    constructor <;> linarith
  -- the sites strictly between the two arcs
  have hin := (abs_le.1 (hm.arc (a₀ t + 1) (q - 1) (by omega))).1
  obtain ⟨F, hF⟩ : ∃ F, F = Finset.univ.filter fun u => (a₀ u - (a₀ t + 1)).val < q - 1 :=
    ⟨_, rfl⟩
  rw [← hF] at hin
  have hcard : F.card ≤ (Finset.Ioo (t - A).val (s - A).val).card := by
    refine Finset.card_le_card_of_injOn (fun u => (u - A).val) (fun u hu => ?_) ?_
    · have hu' : (a₀ u - (a₀ t + 1)).val < q - 1 := by
        have := Finset.mem_coe.1 hu
        rw [hF] at this
        exact (Finset.mem_filter.1 this).2
      have e : (a₀ u - a₀ t).val = (a₀ u - (a₀ t + 1)).val + 1 := by
        rw [← freeOff_val_succ (by omega)]
        congr 1
        ring
      have hun : (u - A).val < n := (hA u).1 (by omega)
      rw [Finset.mem_coe, Finset.mem_Ioo]
      constructor
      · by_contra hc
        have := hmono _ _ (not_lt.1 hc) ht
        rw [hvt, hvu] at this
        omega
      · by_contra hc
        have := hmono _ _ (not_lt.1 hc) hun
        rw [hvs, hvu] at this
        omega
    · intro u _ w _ huw
      have : u - A = w - A := ZMod.val_injective l huw
      exact sub_left_injective this
  have hlt : (t - A).val < (s - A).val := by
    by_contra hc
    have := hmono _ _ (not_lt.1 hc) ht
    rw [hvt, hvs] at this
    omega
  rw [Nat.card_Ioo] at hcard
  have hcR : (F.card : ℝ) + 1 ≤ (s - A).val - (t - A).val := by
    have : F.card + 1 + (t - A).val ≤ (s - A).val := by omega
    have : (F.card : ℝ) + 1 + (t - A).val ≤ (s - A).val := by exact_mod_cast this
    linarith
  have hq1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub h0, Nat.cast_one]
  rw [hq1] at hin
  have := mul_le_mul_of_nonneg_left hcR hh.le
  rw [abs_le]
  constructor <;> linarith

/-- Two sites of the circle and their images under the map of §23.1 [sub:warm-lift-1] have signed
scaled displacements within `h'`. -/
private lemma freeOff_pos {h h' η : ℝ} {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀)
    (hl : 3 ≤ l') (t s : ZMod l) :
    ∃ N N' : ℤ, s - t = (N : ZMod l) ∧ a₀ s - a₀ t = (N' : ZMod l') ∧ |h * N - h' * N'| ≤ h' := by
  by_cases hq : (a₀ s - a₀ t).val + 1 < l'
  · obtain ⟨N, h1, h2⟩ := freeOff_pos_arc hm t s hq
    exact ⟨N, (a₀ s - a₀ t).val, h1, by push_cast; rw [ZMod.natCast_zmod_val], by exact_mod_cast h2⟩
  · have hne : a₀ s - a₀ t ≠ 0 := fun h0 => by
      rw [h0, ZMod.val_zero] at hq
      omega
    have hneg : (a₀ t - a₀ s).val + 1 < l' := by
      have : NeZero (a₀ s - a₀ t) := ⟨hne⟩
      rw [← neg_sub, ZMod.val_neg_of_ne_zero]
      omega
    obtain ⟨N, h1, h2⟩ := freeOff_pos_arc hm s t hneg
    refine ⟨-N, -((a₀ t - a₀ s).val : ℤ), ?_, ?_, ?_⟩
    · rw [Int.cast_neg, ← h1, neg_sub]
    · push_cast
      rw [ZMod.natCast_zmod_val, neg_sub]
    · push_cast
      rw [← abs_neg]
      refine le_of_eq_of_le ?_ h2
      congr 1
      ring

omit [NeZero l'] in
/-- The periodic distance as the least absolute value of a representative. -/
private lemma freeOff_cyc (x y : ZMod l) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l'] in
/-- The periodic distance is at most the size of any integer representative. -/
private lemma freeOff_cyc_le {x y : ZMod l} {N : ℤ} (h : x - y = (N : ZMod l)) :
    (cyclicDist x y : ℝ) ≤ |(N : ℝ)| := by
  have h1 := ZMod.natAbs_min_of_le_div_two l (x - y).valMinAbs N
    (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le _)
  rw [freeOff_cyc, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

omit [NeZero l'] in
/-- The periodic distance is the size of an integer representative. -/
private lemma freeOff_cyc_rep {x y : ZMod l} {N : ℤ} (h : x - y = (N : ZMod l)) :
    ∃ z : ℤ, (cyclicDist x y : ℝ) = |(N : ℝ) + l * z| := by
  have h1 : (((x - y).valMinAbs : ℤ) : ZMod l) = (N : ZMod l) := by rw [ZMod.coe_valMinAbs, h]
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub N _ l).1 h1.symm
  refine ⟨z, ?_⟩
  have h2 : (x - y).valMinAbs = N + l * z := by linarith
  rw [freeOff_cyc, Nat.cast_natAbs, h2]
  push_cast
  rfl

/-- The scaled distances of two sites and of their images differ by at most `h'`. -/
private lemma freeOff_dist {h h' η : ℝ} {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀)
    (hl : 3 ≤ l') (x y : Site l) :
    |h * (torusDist x y : ℝ) - h' * torusDist (fibreSite a₀ x) (fibreSite a₀ y)| ≤ h' := by
  have hh := hm.mesh.1
  have hh' := hh.trans_le hm.mesh.2.1
  have key : ∀ s t : ZMod l,
      |h * (cyclicDist s t : ℝ) - h' * cyclicDist (a₀ s) (a₀ t)| ≤ h' := by
    intro s t
    obtain ⟨N, N', h1, h2, h3⟩ := freeOff_pos hm hl t s
    obtain ⟨z, hz⟩ := freeOff_cyc_rep h1
    obtain ⟨z', hz'⟩ := freeOff_cyc_rep h2
    have b1 : ∀ w : ℤ, (cyclicDist s t : ℝ) ≤ |(N : ℝ) + l * w| := fun w => by
      have := freeOff_cyc_le (x := s) (y := t) (N := N + l * w) (by rw [h1]; push_cast; simp)
      push_cast at this
      exact this
    have b2 : ∀ w : ℤ, (cyclicDist (a₀ s) (a₀ t) : ℝ) ≤ |(N' : ℝ) + l' * w| := fun w => by
      have := freeOff_cyc_le (x := a₀ s) (y := a₀ t) (N := N' + l' * w)
        (by rw [h2]; push_cast; simp)
      push_cast at this
      exact this
    have e : ∀ w : ℤ, |h * (|(N : ℝ) + l * w|) - h' * (|(N' : ℝ) + l' * w|)| ≤ h' := fun w => by
      have e1 : h * |(N : ℝ) + l * w| = |h * (N + l * w)| := by rw [abs_mul, abs_of_pos hh]
      have e2 : h' * |(N' : ℝ) + l' * w| = |h' * (N' + l' * w)| := by rw [abs_mul, abs_of_pos hh']
      rw [e1, e2]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq_of_le ?_ h3)
      congr 1
      linear_combination (w : ℝ) * hm.side
    have c1 := mul_le_mul_of_nonneg_left (b1 z') hh.le
    have c2 := mul_le_mul_of_nonneg_left (b2 z) hh'.le
    have d1 := abs_le.1 (e z)
    have d2 := abs_le.1 (e z')
    rw [← hz] at d1
    rw [← hz'] at d2
    rw [abs_le]
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2]
  have k1 := key x.1 y.1
  have k2 := key x.2 y.2
  simp only [torusDist, fibreSite]
  rw [Nat.cast_max, Nat.cast_max, mul_max_of_nonneg _ _ hh.le, mul_max_of_nonneg _ _ hh'.le]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le k1 k2)

omit [NeZero l'] in
/-- The character of the circle at integer representatives. -/
private lemma freeOff_char (j N : ℤ) : (ZMod.stdAddChar ((j : ZMod l) * (N : ZMod l)) : ℂ) =
    Complex.exp (Complex.I * ((2 * Real.pi * (j * N / l) : ℝ) : ℂ)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- At one scaled frequency the characters of the two grids differ by the displacement times the
frequency. -/
private lemma freeOff_phase {h h' η : ℝ} {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀)
    (hl : 3 ≤ l') (x y : Site l) (j : ℤ × ℤ) :
    ‖phase l ((j.1 : ZMod l), (j.2 : ZMod l)) (x - y) -
        phase l' ((j.1 : ZMod l'), (j.2 : ZMod l')) (fibreSite a₀ x - fibreSite a₀ y)‖ ≤
      2 * Real.pi * h' / (h * l) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|) := by
  have hh := hm.mesh.1
  have hh' := hh.trans_le hm.mesh.2.1
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hl0' : (0 : ℝ) < l' := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l'))
  have hS : 0 < h * l := by positivity
  have hπ := Real.pi_pos
  have key : ∀ (i : ℤ) (s t : ZMod l), ‖(ZMod.stdAddChar ((i : ZMod l) * (s - t)) : ℂ) -
      ZMod.stdAddChar ((i : ZMod l') * (a₀ s - a₀ t))‖ ≤
        2 * Real.pi * h' / (h * l) * |(i : ℝ)| := by
    intro i s t
    obtain ⟨N, N', h1, h2, h3⟩ := freeOff_pos hm hl t s
    rw [h1, h2, freeOff_char, freeOff_char]
    have e0 : ∀ a b : ℝ, ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤
        |a - b| := fun a b => by
      have e1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
          Complex.exp (Complex.I * (b : ℂ)) *
            (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [e1, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (e0 _ _).trans ?_
    have e2 : 2 * Real.pi * (i * N / l) - 2 * Real.pi * (i * N' / l') =
        2 * Real.pi / (h * l) * i * (h * N - h' * N') := by
      have e3 : (N' : ℝ) / l' = h' * N' / (h * l) := by
        rw [hm.side]
        field_simp
      have e4 : (N : ℝ) / l = h * N / (h * l) := by field_simp
      rw [mul_div_assoc, mul_div_assoc, e3, e4]
      ring
    rw [e2, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (h * l))]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    ring
  have hn : ∀ {m : ℕ} [NeZero m] (z : ZMod m), ‖(ZMod.stdAddChar z : ℂ)‖ = 1 := fun z => by
    simp [ZMod.stdAddChar_apply]
  simp only [phase, fibreSite, Prod.fst_sub, Prod.snd_sub]
  have k1 := key j.1 x.1 y.1
  have k2 := key j.2 x.2 y.2
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ZMod.stdAddChar ((j.1 : ZMod l) * (x.1 - y.1)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ZMod.stdAddChar ((j.2 : ZMod l) * (x.2 - y.2)) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℂ, a' = ZMod.stdAddChar ((j.1 : ZMod l') * (a₀ x.1 - a₀ y.1)) :=
    ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℂ, b' = ZMod.stdAddChar ((j.2 : ZMod l') * (a₀ x.2 - a₀ y.2)) :=
    ⟨_, rfl⟩
  have na' : ‖a'‖ = 1 := by rw [ha']; exact hn _
  have nb : ‖b‖ = 1 := by rw [hb]; exact hn _
  rw [← ha, ← ha'] at k1
  rw [← hb, ← hb'] at k2
  rw [← ha, ← hb, ← ha', ← hb']
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, nb, na', mul_one, one_mul, mul_add]
  exact add_le_add k1 k2

end Positions
/-! ### The massive free kernel away from the diagonal -/

section Mass

variable {l : ℕ} [NeZero l]

/-- The triangle inequality for the periodic distance of the torus. -/
private lemma freeOff_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    intro a b c
    have h1 := freeOff_cyc_le (x := a) (y := c) (N := (a - b).valMinAbs + (b - c).valMinAbs)
      (by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring)
    have h2 : |(((a - b).valMinAbs + (b - c).valMinAbs : ℤ) : ℝ)| ≤
        ((cyclicDist a b + cyclicDist b c : ℕ) : ℝ) := by
      rw [freeOff_cyc a b, freeOff_cyc b c]
      push_cast
      rw [Nat.cast_natAbs, Nat.cast_natAbs]
      push_cast
      exact abs_add_le _ _
    exact_mod_cast h1.trans h2
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The massive kernel against its average on a square of side `ρd` near the point, from the
weighted sum of squares (8.6) [disp:proxy:6] and the bound of the first difference before (22.4)
[eq:G30]. -/
private lemma freeOff_mass_avg : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (m ρ : ℝ),
    0 < m → m ≤ 1 → 2 ≤ m * l → 0 < ρ → ρ ≤ 1 / 2 → ∀ x y : Site l, 1 ≤ torusDist x y →
      ‖freeMass l m x y‖ ≤
        C * (ρ + Real.exp (-(c * (m * torusDist x y))) / (ρ * (m * torusDist x y))) := by
  obtain ⟨C₁, hC₁, H1⟩ := freeMass_bounds
  obtain ⟨c, hc, H2⟩ := massKernel_sq_le
  obtain ⟨C₂, hC₂, H2⟩ := H2 1 le_rfl
  refine ⟨c / 4, C₁ + (C₂ + 1), by positivity, by positivity, ?_⟩
  intro l _ m ρ hm hm1 hS hρ hρ2 x y hd
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨d, hdd⟩ : ∃ d : ℕ, d = torusDist x y := ⟨_, rfl⟩
  rw [← hdd] at hd ⊢
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hxy : x ≠ y := fun h => by
    rw [hdd, h] at hd
    simp [torusDist, cyclicDist] at hd
  have hscale : RestartScale l (1 + Real.log (1 / m)) m 4 := by
    have h0 : 0 ≤ Real.log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
    exact ⟨by linarith, ⟨hm, hm1⟩, hS, by linarith, by linarith [sq_nonneg m], le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ρ * d⌋₊ := ⟨_, rfl⟩
  have hnle : (n : ℝ) ≤ ρ * d := hn ▸ Nat.floor_le (by positivity)
  have hnlt : ρ * d < n + 1 := hn ▸ Nat.lt_floor_add_one _
  have hn2 : (n : ℝ) * 2 ≤ d := by
    have := mul_le_mul_of_nonneg_right hρ2 hd0.le
    linarith
  have hn2' : n * 2 ≤ d := by exact_mod_cast hn2
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ → Site l,
      p = fun i => (x.1 + (i.1 : ZMod l), x.2 + (i.2 : ZMod l)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Finset.range (n + 1) ×ˢ Finset.range (n + 1) := ⟨_, rfl⟩
  have hBcard : (B.card : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [hB, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hdl : (d : ℝ) ≤ l / 2 := by
    have h1 : d ≤ l / 2 := by
      rw [hdd, torusDist, freeOff_cyc, freeOff_cyc]
      exact max_le (ZMod.natAbs_valMinAbs_le _) (ZMod.natAbs_valMinAbs_le _)
    have h2 : d * 2 ≤ l := (Nat.le_div_iff_mul_le two_pos).1 h1
    have h3 : (d : ℝ) * 2 ≤ l := by exact_mod_cast h2
    linarith
  have hnl : n + 1 ≤ l := by
    have : (n : ℝ) < l := by linarith
    exact_mod_cast this
  have hpd : ∀ i ∈ B, torusDist x (p i) ≤ n := by
    intro i hi
    rw [hB, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
    have k : ∀ (a : ZMod l) (j : ℕ), j < n + 1 → cyclicDist a (a + (j : ZMod l)) ≤ n := by
      intro a j hj
      have := freeOff_cyc_le (x := a) (y := a + (j : ZMod l)) (N := -(j : ℤ)) (by push_cast; ring)
      have e : |((-(j : ℤ) : ℤ) : ℝ)| = j := by
        push_cast
        rw [abs_neg, Nat.abs_cast]
      rw [e] at this
      have : cyclicDist a (a + (j : ZMod l)) ≤ j := by exact_mod_cast this
      omega
    rw [hp]
    exact max_le (k _ _ hi.1) (k _ _ hi.2)
  have hpinj : Set.InjOn p B := by
    intro i hi j hj hij
    rw [Finset.mem_coe, hB, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi hj
    rw [hp] at hij
    have k : ∀ (a : ZMod l) (s t : ℕ), s < n + 1 → t < n + 1 →
        a + (s : ZMod l) = a + (t : ZMod l) → s = t := by
      intro a s t hs ht h
      have := congrArg ZMod.val (add_left_cancel h)
      rwa [ZMod.val_natCast_of_lt (hs.trans_le hnl), ZMod.val_natCast_of_lt (ht.trans_le hnl)]
        at this
    exact Prod.ext (k _ _ _ hi.1 hj.1 (Prod.ext_iff.1 hij).1)
      (k _ _ _ hi.2 hj.2 (Prod.ext_iff.1 hij).2)
  obtain ⟨g, hg⟩ : ∃ g, g = ‖freeMass l m x y‖ := ⟨_, rfl⟩
  rw [← hg]
  have hE : 0 < Real.exp (-(c / 4 * (m * d))) := Real.exp_pos _
  have hY : 0 < Real.exp (-(c / 4 * (m * d))) / (ρ * (m * d)) := by positivity
  rcases le_or_gt g (C₁ * ρ) with h0 | h0
  · refine h0.trans ?_
    have := mul_pos (show 0 < C₁ + (C₂ + 1) by positivity) hY
    have := mul_pos (show 0 < C₂ + 1 by positivity) hρ
    linarith
  -- every point of the square carries the excess
  have hpt : ∀ i ∈ B, (g - C₁ * ρ) ^ 2 * Real.exp (c * m * (d / 2)) ≤
      Real.exp (c * m * torusDist (p i - y) 0) * ‖freeMass l m (p i) y‖ ^ 2 := by
    intro i hi
    have h1 := (H1 l _ m 4 hscale x (p i) y).2.2 hxy (by
      have := hpd i hi
      omega)
    rw [← hdd] at h1
    have h2 : C₁ * (torusDist x (p i) : ℝ) / d ≤ C₁ * ρ := by
      rw [div_le_iff₀ hd0, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hnle) hC₁.le
      exact_mod_cast hpd i hi
    have h3 : g ≤ ‖freeMass l m (p i) y‖ + C₁ * ρ := by
      have := norm_sub_norm_le (freeMass l m x y) (freeMass l m (p i) y)
      rw [← hg] at this
      linarith
    have h4 : (d : ℝ) / 2 ≤ torusDist (p i - y) 0 := by
      have e : torusDist (p i - y) 0 = torusDist (p i) y := by
        simp only [torusDist, cyclicDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
          Prod.snd_zero, sub_zero, zero_sub, neg_sub]
      have h5 := freeOff_tri x (p i) y
      rw [← hdd] at h5
      have h6 := hpd i hi
      have h7 : d ≤ 2 * torusDist (p i) y := by omega
      have h8 : (d : ℝ) ≤ 2 * torusDist (p i) y := by exact_mod_cast h7
      rw [e]
      linarith
    rw [mul_comm]
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 (by positivity)))
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (Real.exp_pos _).le
  have hker : ∀ z : Site l, Real.exp (c * m * torusDist (z - y) 0) * ‖freeMass l m z y‖ ^ 2 =
      m⁻¹ ^ 4 * (Real.exp (c * m * torusDist (z - y) 0) * massKernel (l * m) (z - y) ^ 2) := by
    intro z
    rw [(freeMass_kernel hm).2.1 z y, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hsum : ∑ i ∈ B, Real.exp (c * m * torusDist (p i - y) 0) * ‖freeMass l m (p i) y‖ ^ 2 ≤
      C₂ * m⁻¹ ^ 2 := by
    have h1 := H2 l m hm hm1 (by linarith)
    rw [← Finset.sum_image (s := B) (g := p)
      (f := fun z => Real.exp (c * m * torusDist (z - y) 0) * ‖freeMass l m z y‖ ^ 2) hpinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      positivity).trans ?_
    simp only [hker]
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.subRight y) _
      (fun z => Real.exp (c * m * torusDist z 0) * massKernel (l * m) z ^ 2) fun z => by
        simp only [Equiv.subRight_apply]]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have htot := (Finset.sum_le_sum hpt).trans hsum
  rw [Finset.sum_const, nsmul_eq_mul, hBcard] at htot
  have hδ : 0 < g - C₁ * ρ := by linarith
  have hEE : Real.exp (c * m * (d / 2)) * Real.exp (-(c / 4 * (m * d))) ^ 2 = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  have hsq : ((g - C₁ * ρ) * (ρ * (m * d))) ^ 2 ≤
      ((C₂ + 1) * Real.exp (-(c / 4 * (m * d)))) ^ 2 := by
    have h1 : (ρ * d) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hnlt.le 2
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (g - C₁ * ρ) ^ 2 * Real.exp (c * m * (d / 2)) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans htot)
      (show 0 ≤ m ^ 2 * Real.exp (-(c / 4 * (m * d))) ^ 2 by positivity)
    have e1 : m ^ 2 * Real.exp (-(c / 4 * (m * d))) ^ 2 *
        ((ρ * d) ^ 2 * ((g - C₁ * ρ) ^ 2 * Real.exp (c * m * (d / 2)))) =
        ((g - C₁ * ρ) * (ρ * (m * d))) ^ 2 *
          (Real.exp (c * m * (d / 2)) * Real.exp (-(c / 4 * (m * d))) ^ 2) := by ring
    have e2 : m ^ 2 * Real.exp (-(c / 4 * (m * d))) ^ 2 * (C₂ * m⁻¹ ^ 2) =
        C₂ * Real.exp (-(c / 4 * (m * d))) ^ 2 := by field_simp
    rw [e1, e2, hEE, mul_one] at h3
    refine h3.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hfin := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  rw [← le_div_iff₀ (by positivity), mul_div_assoc] at hfin
  have := mul_pos hC₁ hY
  have := mul_pos (show 0 < C₂ + 1 by positivity) hρ
  linarith

/-- The massive kernel is at most `C_N(md)^{−N}` at the distance `d ≥ 1`. -/
private lemma freeOff_mass (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (m : ℝ),
    0 < m → m ≤ 1 → 2 ≤ m * l → ∀ x y : Site l, 1 ≤ torusDist x y →
      ‖freeMass l m x y‖ ≤ C * (m * torusDist x y)⁻¹ ^ N := by
  obtain ⟨c, C, hc, hC, H⟩ := freeOff_mass_avg
  refine ⟨C * (1 + 2 * (1 + (2 * N).factorial * (1 / c) ^ (2 * N))), by positivity, ?_⟩
  intro l _ m hm hm1 hS x y hd
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m * torusDist x y := ⟨_, rfl⟩
  have hdR : (1 : ℝ) ≤ torusDist x y := by exact_mod_cast hd
  have ht0 : 0 < t := by rw [ht]; positivity
  have hQ : (0 : ℝ) ≤ (2 * N).factorial * (1 / c) ^ (2 * N) := by positivity
  have key := fun ρ h1 h2 => H l m ρ hm hm1 hS h1 h2 x y hd
  rw [← ht] at key ⊢
  have htN : 0 < t⁻¹ ^ N := by positivity
  rw [mul_assoc]
  rcases le_or_gt t 1 with h1 | h1
  · refine (key (1 / 2) (by norm_num) le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h2 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 h1
    have h3 : t⁻¹ ≤ t⁻¹ ^ N := le_self_pow₀ h2 (by omega)
    have h4 : Real.exp (-(c * t)) / (1 / 2 * t) ≤ 2 * t⁻¹ := by
      have h5 : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      rw [div_le_iff₀ (by positivity)]
      have : 2 * t⁻¹ * (1 / 2 * t) = 1 := by field_simp
      rw [this]
      exact h5
    have h6 := mul_nonneg hQ htN.le
    linarith
  · have h2 : t⁻¹ ^ N ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1.le)
    refine (key (t⁻¹ ^ N / 2) (by positivity) (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h3 := Real.pow_div_factorial_le_exp (c * t) (by positivity) (2 * N)
    have h4 : Real.exp (-(c * t)) ≤
        (2 * N).factorial * (1 / c) ^ (2 * N) * (t⁻¹ ^ N * t⁻¹ ^ N) := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) h3).trans_eq ?_
      rw [inv_div, mul_pow, ← pow_add, ← two_mul, one_div, inv_pow, inv_pow]
      field_simp
    have h5 : Real.exp (-(c * t)) / (t⁻¹ ^ N / 2 * t) ≤
        2 * ((2 * N).factorial * (1 / c) ^ (2 * N)) * t⁻¹ ^ N := by
      rw [div_le_iff₀ (by positivity)]
      refine h4.trans ?_
      have h6 : 0 ≤ (2 * N).factorial * (1 / c) ^ (2 * N) * (t⁻¹ ^ N * t⁻¹ ^ N) := by positivity
      have h7 := mul_le_mul_of_nonneg_left h1.le h6
      refine (h7.trans_eq' (by ring)).trans_eq ?_
      ring
    linarith

end Mass

/-! ### The sum over the frequencies -/

section Frequencies

/-- `∑_{1 ≤ n ≤ M}(1 + n/S)^{−3/2} ≤ 2S`. -/
private lemma freeOff_line {S : ℝ} (hS : 0 < S) (M : ℕ) :
    (∀ n : ℕ, √(1 + ((n + 1 : ℕ) : ℝ) / S) ^ 3 ≠ 0) ∧
      ∑ n ∈ Finset.range M, (√(1 + ((n + 1 : ℕ) : ℝ) / S) ^ 3)⁻¹ ≤ 2 * S := by
  refine ⟨fun n => by positivity, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun n : ℕ => √(1 + (n : ℝ) / S) := ⟨_, rfl⟩
  have hr1 : ∀ n, 1 ≤ r n := fun n => by
    rw [hr]
    refine Real.one_le_sqrt.2 ?_
    have : (0 : ℝ) ≤ (n : ℝ) / S := by positivity
    linarith
  have hr2 : ∀ n, r n ^ 2 = 1 + (n : ℝ) / S := fun n => by
    rw [hr]
    exact Real.sq_sqrt (by positivity)
  have key : ∀ n, (r (n + 1) ^ 3)⁻¹ ≤ 2 * S * ((r n)⁻¹ - (r (n + 1))⁻¹) := by
    intro n
    have a := hr1 n
    have b := hr1 (n + 1)
    have ha : 0 < r n := by linarith
    have hb : 0 < r (n + 1) := by linarith
    have e : r (n + 1) ^ 2 - r n ^ 2 = 1 / S := by
      rw [hr2, hr2]
      push_cast
      ring
    have hle : r n ≤ r (n + 1) := by
      have h1 : 0 < 1 / S := by positivity
      exact (pow_le_pow_iff_left₀ ha.le hb.le two_ne_zero).1 (by linarith)
    have e2 : 2 * S * ((r n)⁻¹ - (r (n + 1))⁻¹) =
        2 / (r n * r (n + 1) * (r n + r (n + 1))) := by
      have e3 : r (n + 1) - r n = 1 / S / (r n + r (n + 1)) := by
        rw [eq_div_iff (by positivity), ← e]
        ring
      have e4 : (r n)⁻¹ - (r (n + 1))⁻¹ = (r (n + 1) - r n) / (r n * r (n + 1)) := by
        field_simp
      rw [e4, e3]
      field_simp
    rw [e2, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : r n * r (n + 1) ≤ r (n + 1) * r (n + 1) := mul_le_mul_of_nonneg_right hle hb.le
    have h2 := mul_le_mul h1 (add_le_add hle (le_refl (r (n + 1)))) (by positivity)
      (by positivity)
    linarith
  have hsum : ∑ n ∈ Finset.range M, (r (n + 1) ^ 3)⁻¹ ≤ 2 * S := by
    refine (Finset.sum_le_sum fun n _ => key n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n => (r n)⁻¹)]
    have h0 : r 0 = 1 := by rw [hr]; simp
    have : 0 < (r M)⁻¹ := inv_pos.2 (by linarith [hr1 M])
    rw [h0, inv_one]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  rw [hr] at hsum
  exact hsum

variable {l : ℕ} [NeZero l]

/-- The sum of `(1 + |k|/S)^{−3/2}` over the frequencies of one coordinate is at most `6S`. -/
private lemma freeOff_circle {S : ℝ} (hS : 1 ≤ S) :
    (∀ z : ZMod l, √(1 + |(z.valMinAbs : ℝ)| / S) ^ 3 ≠ 0) ∧
      ∑ z : ZMod l, (√(1 + |(z.valMinAbs : ℝ)| / S) ^ 3)⁻¹ ≤ 6 * S := by
  have hS0 : 0 < S := by linarith
  refine ⟨fun z => by positivity, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun n : ℕ => (√(1 + (n : ℝ) / S) ^ 3)⁻¹ := ⟨_, rfl⟩
  have hF0 : ∀ n, 0 ≤ F n := fun n => by rw [hF]; positivity
  have h1 : ∀ z : ZMod l, (√(1 + |(z.valMinAbs : ℝ)| / S) ^ 3)⁻¹ ≤ F z.val + F (-z).val := by
    intro z
    have e : (√(1 + |(z.valMinAbs : ℝ)| / S) ^ 3)⁻¹ = F z.valMinAbs.natAbs := by
      rw [hF]
      simp only
      rw [Nat.cast_natAbs, Int.cast_abs]
    have e2 : z.valMinAbs.natAbs = min z.val (-z).val := by
      have := freeOff_cyc z 0
      rw [sub_zero] at this
      rw [← this, cyclicDist, sub_zero, zero_sub]
    rw [e, e2]
    rcases min_choice z.val (-z).val with h | h
    · rw [h]; linarith [hF0 (-z).val]
    · rw [h]; linarith [hF0 z.val]
  have h2 : ∑ z : ZMod l, F z.val ≤ 3 * S := by
    rw [← Finset.sum_image (s := Finset.univ) (g := (ZMod.val : ZMod l → ℕ)) (f := F)
      (ZMod.val_injective l).injOn]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (l + 1)) (fun n hn => ?_)
      fun n _ _ => hF0 n).trans ?_
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 ((ZMod.val_lt z).trans (Nat.lt_succ_self l))
    · rw [Finset.sum_range_succ']
      have h3 := (freeOff_line hS0 l).2
      have h4 : F 0 = 1 := by rw [hF]; simp
      have h5 : ∑ n ∈ Finset.range l, F (n + 1) =
          ∑ n ∈ Finset.range l, (√(1 + ((n + 1 : ℕ) : ℝ) / S) ^ 3)⁻¹ := by rw [hF]
      rw [h4, h5]
      linarith
  have h3 : ∑ z : ZMod l, F (-z).val = ∑ z : ZMod l, F z.val :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun z => rfl
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_add_distrib, h3]
  linarith

/-- The sum of `(1 + |k|²/S²)^{−3/2}` over the frequencies is at most `108S²`. -/
private lemma freeOff_plane {S : ℝ} (hS : 1 ≤ S) :
    (∀ k : Site l, √(1 + freqSq k / S ^ 2) ^ 3 ≠ 0) ∧
      ∑ k : Site l, (√(1 + freqSq k / S ^ 2) ^ 3)⁻¹ ≤ 108 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  refine ⟨fun k => by rw [freqSq]; positivity, ?_⟩
  have h1 : ∀ k : Site l, (√(1 + freqSq k / S ^ 2) ^ 3)⁻¹ ≤
      3 * ((√(1 + |(k.1.valMinAbs : ℝ)| / S) ^ 3)⁻¹ *
        (√(1 + |(k.2.valMinAbs : ℝ)| / S) ^ 3)⁻¹) := by
    intro k
    obtain ⟨a, ha⟩ : ∃ a, a = |(k.1.valMinAbs : ℝ)| / S := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = |(k.2.valMinAbs : ℝ)| / S := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have e : freqSq k / S ^ 2 = a ^ 2 + b ^ 2 := by
      rw [ha, hb, div_pow, div_pow, sq_abs, sq_abs, freqSq, add_div]
    rw [← ha, ← hb, e, ← mul_inv, ← mul_pow, ← Real.sqrt_mul (by positivity)]
    obtain ⟨p, hp⟩ : ∃ p, p = √((1 + a) * (1 + b)) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = √(1 + (a ^ 2 + b ^ 2)) := ⟨_, rfl⟩
    have hp0 : 0 < p := hp ▸ Real.sqrt_pos.2 (by positivity)
    have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
    have hp2 : p ^ 2 = (1 + a) * (1 + b) := by rw [hp]; exact Real.sq_sqrt (by positivity)
    have hs2 : s ^ 2 = 1 + (a ^ 2 + b ^ 2) := by rw [hs]; exact Real.sq_sqrt (by positivity)
    rw [← hp, ← hs]
    have h2 : p ^ 2 ≤ 2 * s ^ 2 := by
      rw [hp2, hs2]
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]
    have h3 : (p ^ 3) ^ 2 ≤ (3 * s ^ 3) ^ 2 := by
      have h4 := pow_le_pow_left₀ (by positivity) h2 3
      have h5 : 0 ≤ (s ^ 3) ^ 2 := by positivity
      calc (p ^ 3) ^ 2 = (p ^ 2) ^ 3 := by ring
        _ ≤ (2 * s ^ 2) ^ 3 := h4
        _ = 8 * (s ^ 3) ^ 2 := by ring
        _ ≤ (3 * s ^ 3) ^ 2 := by linarith
    have h6 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h3
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum]
  have h2 := (freeOff_circle (l := l) hS).2
  have h3 : 0 ≤ ∑ z : ZMod l, (√(1 + |(z.valMinAbs : ℝ)| / S) ^ 3)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h4 := mul_le_mul h2 h2 h3 (by positivity)
  linarith

end Frequencies

/-! ### The multiplier of the smooth part -/

section Multiplier

/-- The multiplier `(w + ζ)^{−1} − (w + Q²)^{−1}` of the difference of the two resolvents, §23.2
[sub:warm-lift-2]. -/
def freeOff_b (ζ : ℂ) (Q w : ℝ) : ℂ :=
  ((w : ℂ) + ζ)⁻¹ - ((w : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹

variable {ζ : ℂ} {Q : ℝ}

/-- The size of the multiplier and of its increment, for `|w + ζ| ≥ (1 + w)/3`. -/
private lemma freeOff_b_bounds (hQ : 1 ≤ Q) (h1 : ∀ w : ℝ, 0 ≤ w → (1 + w) / 3 ≤ ‖(w : ℂ) + ζ‖)
    (h2 : ‖((Q ^ 2 : ℝ) : ℂ) - ζ‖ ≤ 3 * Q ^ 2) {w w' s : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (hs : 0 < s) (hsw : s ≤ 1 + w) (hsw' : s ≤ 1 + w') :
    ‖freeOff_b ζ Q w‖ ≤ 9 * Q ^ 2 / s ^ 2 ∧
      ‖freeOff_b ζ Q w - freeOff_b ζ Q w'‖ ≤ 36 * Q ^ 2 * |w - w'| / s ^ 3 := by
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have A : ∀ v : ℝ, 0 ≤ v → s ≤ 1 + v → (v : ℂ) + ζ ≠ 0 ∧ ‖((v : ℂ) + ζ)⁻¹‖ ≤ 3 / s := by
    intro v hv hsv
    have h3 : s / 3 ≤ ‖(v : ℂ) + ζ‖ := le_trans (by linarith) (h1 v hv)
    refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3), ?_⟩
    rw [norm_inv]
    exact (inv_anti₀ (by positivity) h3).trans_eq (inv_div _ _)
  have D : ∀ v : ℝ, 0 ≤ v → s ≤ 1 + v → (v : ℂ) + ((Q ^ 2 : ℝ) : ℂ) ≠ 0 ∧
      ‖((v : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹‖ ≤ 1 / s := by
    intro v hv hsv
    have h3 : ‖(v : ℂ) + ((Q ^ 2 : ℝ) : ℂ)‖ = v + Q ^ 2 := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨norm_pos_iff.1 (by rw [h3]; positivity), ?_⟩
    rw [norm_inv, h3, one_div]
    exact inv_anti₀ hs (by linarith)
  obtain ⟨n1, a1⟩ := A w hw hsw
  obtain ⟨n1', a1'⟩ := A w' hw' hsw'
  obtain ⟨n2, a2⟩ := D w hw hsw
  obtain ⟨n2', a2'⟩ := D w' hw' hsw'
  constructor
  · have e : freeOff_b ζ Q w = (((Q ^ 2 : ℝ) : ℂ) - ζ) *
        (((w : ℂ) + ζ)⁻¹ * ((w : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹) := by
      rw [freeOff_b, inv_sub_inv n1 n2, div_eq_mul_inv, mul_inv]
      ring
    rw [e, norm_mul, norm_mul]
    refine (mul_le_mul h2 (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) (by positivity)
      (by positivity)).trans_eq ?_
    field_simp
    ring
  · have e : freeOff_b ζ Q w - freeOff_b ζ Q w' = (((Q ^ 2 : ℝ) : ℂ) - ζ) * ((w' - w : ℝ) : ℂ) *
        (((w : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹ * ((w' : ℂ) + ζ)⁻¹ * ((w' : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹ +
          ((w : ℂ) + ζ)⁻¹ * ((w : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹ * ((w' : ℂ) + ζ)⁻¹) := by
      rw [freeOff_b, freeOff_b]
      field_simp
      push_cast
      ring
    have hd : ‖((w' - w : ℝ) : ℂ)‖ = |w - w'| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [e, norm_mul, norm_mul, hd]
    have b1 := mul_le_mul (mul_le_mul a2 a1' (norm_nonneg _) (by positivity)) a2' (norm_nonneg _)
      (by positivity)
    have b2 := mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) a1' (norm_nonneg _)
      (by positivity)
    rw [← norm_mul, ← norm_mul] at b1 b2
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      ((norm_add_le _ _).trans (add_le_add b1 b2)) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

/-- `|sin²t − t²| ≤ |t|³`. -/
private lemma freeOff_sin (t : ℝ) : |Real.sin t ^ 2 - t ^ 2| ≤ |t| ^ 3 := by
  have key : ∀ x : ℝ, 0 ≤ x → |Real.sin x ^ 2 - x ^ 2| ≤ x ^ 3 := by
    intro x hx
    have h1 : Real.sin x ^ 2 ≤ x ^ 2 := by
      have := Real.abs_sin_le_abs (x := x)
      exact sq_le_sq.2 this
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases le_or_gt x 1 with h | h
    · rcases hx.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have h2 := Real.sin_gt_sub_cube h0
        have h3 := Real.sin_le hx
        have h4 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx
          (by linarith [Real.pi_gt_three])
        have h5 : (x - Real.sin x) * (x + Real.sin x) ≤ x ^ 3 / 6 * (2 * x) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        have h6 : x ^ 3 * x ≤ x ^ 3 * 1 := mul_le_mul_of_nonneg_left h (by positivity)
        nlinarith
    · have h2 : x ^ 2 * 1 ≤ x ^ 2 * x := mul_le_mul_of_nonneg_left h.le (by positivity)
      nlinarith [sq_nonneg (Real.sin x)]
  rcases abs_choice t with h | h
  · rw [h]; exact key t (by rw [← h]; exact abs_nonneg t)
  · have := key (-t) (by rw [← h]; exact abs_nonneg t)
    rw [Real.sin_neg, neg_sq, neg_sq] at this
    rwa [h]

/-- The scaled symbol at an integer frequency is `|2πj/S|²` up to `8h(π|j|/S)³`. -/
private lemma freeOff_symbol {l : ℕ} [NeZero l] {h S σ : ℝ} (hh : 0 < h) (hS : S = h * l)
    (j : ℤ × ℤ) (hσ1 : |(j.1 : ℝ)| / S ≤ σ) (hσ2 : |(j.2 : ℝ)| / S ≤ σ) :
    |gridSymbol (((j.1 : ZMod l), (j.2 : ZMod l)) : Site l) / S ^ 2 -
        4 * Real.pi ^ 2 * (((j.1 : ℝ) / S) ^ 2 + ((j.2 : ℝ) / S) ^ 2)| ≤ 256 * h * σ ^ 3 := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hS0 : 0 < S := by rw [hS]; positivity
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ1
  have hπ := Real.pi_pos
  have hsin : ∀ i : ℤ, Real.sin (Real.pi * ((i : ZMod l).val : ℝ) / l) ^ 2 =
      Real.sin (h * (Real.pi * (i / S))) ^ 2 := by
    intro i
    have e1 : (((i : ZMod l).val : ℤ) : ℝ) = i - l * ((i / (l : ℤ) : ℤ) : ℝ) := by
      rw [ZMod.val_intCast]
      have := Int.emod_def i l
      rw [this]
      push_cast
      ring
    rw [Int.cast_natCast] at e1
    have e2 : Real.pi * ((i : ZMod l).val : ℝ) / l =
        h * (Real.pi * (i / S)) - ((i / (l : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [e1, hS]
      field_simp
    have e3 : ∀ z : ℤ, ((-1 : ℝ) ^ z) ^ 2 = 1 := fun z => by
      rw [← zpow_natCast, _root_.zpow_comm]
      simp
    rw [e2, Real.sin_sub_int_mul_pi, mul_pow, e3, one_mul]
  have one : ∀ i : ℤ, |(i : ℝ)| / S ≤ σ → |Real.sin (h * (Real.pi * (i / S))) ^ 2 -
      (h * (Real.pi * (i / S))) ^ 2| ≤ 32 * h ^ 3 * σ ^ 3 := by
    intro i hi
    refine (freeOff_sin _).trans ?_
    have e : |h * (Real.pi * (i / S))| = h * (Real.pi * (|(i : ℝ)| / S)) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hh, abs_of_pos hπ, abs_of_pos hS0]
    rw [e]
    have h1 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hπ.le) hh.le) 3
    refine h1.trans ?_
    have h2 : Real.pi ^ 3 ≤ 32 :=
      (pow_le_pow_left₀ hπ.le Real.pi_lt_d2.le 3).trans (by norm_num)
    have h3 : 0 ≤ h ^ 3 * σ ^ 3 := by positivity
    nlinarith
  have k1 := one j.1 hσ1
  have k2 := one j.2 hσ2
  have e : gridSymbol (((j.1 : ZMod l), (j.2 : ZMod l)) : Site l) / S ^ 2 -
        4 * Real.pi ^ 2 * (((j.1 : ℝ) / S) ^ 2 + ((j.2 : ℝ) / S) ^ 2) =
      4 / h ^ 2 * ((Real.sin (h * (Real.pi * (j.1 / S))) ^ 2 - (h * (Real.pi * (j.1 / S))) ^ 2) +
        (Real.sin (h * (Real.pi * (j.2 / S))) ^ 2 - (h * (Real.pi * (j.2 / S))) ^ 2)) := by
    rw [gridSymbol]
    simp only
    rw [hsin, hsin]
    have : 4 * (l : ℝ) ^ 2 = 4 / h ^ 2 * S ^ 2 := by rw [hS]; field_simp
    rw [this]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 4 / h ^ 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 k2))
    (by positivity)).trans_eq ?_
  field_simp
  ring

end Multiplier

/-! ### The smooth part of the free inverse on the two grids -/

section Smooth

/-- The part `S^{−2}∑_ξ e^{iξ·w}((W(ξ) + ζ)^{−1} − (W(ξ) + Q²)^{−1})` of the free inverse, §23.2
[sub:warm-lift-2], with `W` the scaled symbol. -/
def freeOff_low (l : ℕ) [NeZero l] (S Q : ℝ) (ζ : ℂ) (w : Site l) : ℂ :=
  ((S : ℂ) ^ 2)⁻¹ * ∑ k : Site l, phase l k w * freeOff_b ζ Q (gridSymbol k / S ^ 2)

private lemma freeOff_phase_norm {l : ℕ} [NeZero l] (k w : Site l) : ‖phase l k w‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

/-- The smooth parts on the two grids differ by at most `Ch'Q²`: the displacement of the positions,
the expansion of the symbol, and the frequencies of the fine grid alone. -/
private lemma freeOff_low_compare {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η Q : ℝ} {ζ : ℂ}
    {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀) (hl : 3 ≤ l') (hS1 : 1 ≤ h * l) (hQ : 1 ≤ Q)
    (hζ1 : ∀ w : ℝ, 0 ≤ w → (1 + w) / 3 ≤ ‖(w : ℂ) + ζ‖)
    (hζ2 : ‖((Q ^ 2 : ℝ) : ℂ) - ζ‖ ≤ 3 * Q ^ 2) (x y : Site l) :
    ‖freeOff_low l (h * l) Q ζ (x - y) -
        freeOff_low l' (h * l) Q ζ (fibreSite a₀ x - fibreSite a₀ y)‖ ≤ 2100000 * (h' * Q ^ 2) := by
  have hh := hm.mesh.1
  have hh' := hh.trans_le hm.mesh.2.1
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hl0' : (0 : ℝ) < l' := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l'))
  have hπ := Real.pi_pos
  have hll : l' ≤ l := by
    have h1 : h' * (l' : ℝ) ≤ h' * l := by
      rw [← hm.side]
      exact mul_le_mul_of_nonneg_right hm.mesh.2.1 hl0.le
    exact_mod_cast le_of_mul_le_mul_left h1 hh'
  have hphase := freeOff_phase hm hl x y
  obtain ⟨S, hS⟩ : ∃ S, S = h * l := ⟨_, rfl⟩
  have hS' : S = h' * l' := hS.trans hm.side
  rw [← hS] at hS1 hphase ⊢
  have hS0 : 0 < S := by linarith
  -- the common frequencies
  obtain ⟨e, he⟩ : ∃ e : Site l' → Site l, e = fun k =>
    (((k.1.valMinAbs : ℤ) : ZMod l), ((k.2.valMinAbs : ℤ) : ZMod l)) := ⟨_, rfl⟩
  have hval : ∀ i : ZMod l', ((i.valMinAbs : ℤ) : ZMod l).valMinAbs = i.valMinAbs := by
    intro i
    have h1 := ZMod.valMinAbs_mem_Ioc i
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc] at h1 ⊢
    omega
  have hval2 : ∀ i : ℤ, 2 * i.natAbs < l' → ((i : ℤ) : ZMod l').valMinAbs = i := by
    intro i hi
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    omega
  have heinj : Function.Injective e := by
    intro k k' hk
    rw [he] at hk
    have h1 := congrArg ZMod.valMinAbs (Prod.ext_iff.1 hk).1
    have h2 := congrArg ZMod.valMinAbs (Prod.ext_iff.1 hk).2
    simp only [hval] at h1 h2
    exact Prod.ext (ZMod.injective_valMinAbs h1) (ZMod.injective_valMinAbs h2)
  have hfreq : ∀ k, freqSq (e k) = freqSq k := by
    intro k
    rw [he]
    simp only [freqSq, hval]
  -- the weight of a frequency
  have hσ : ∀ {m : ℕ} (k : Site m), 1 ≤ √(1 + freqSq k / S ^ 2) ∧
      √(1 + freqSq k / S ^ 2) ^ 2 = 1 + freqSq k / S ^ 2 ∧
      |(k.1.valMinAbs : ℝ)| / S ≤ √(1 + freqSq k / S ^ 2) ∧
      |(k.2.valMinAbs : ℝ)| / S ≤ √(1 + freqSq k / S ^ 2) := by
    intro m k
    have e1 : freqSq k / S ^ 2 =
        (|(k.1.valMinAbs : ℝ)| / S) ^ 2 + (|(k.2.valMinAbs : ℝ)| / S) ^ 2 := by
      rw [div_pow, div_pow, sq_abs, sq_abs, freqSq, add_div]
    have h1 := sq_nonneg (|(k.1.valMinAbs : ℝ)| / S)
    have h2 := sq_nonneg (|(k.2.valMinAbs : ℝ)| / S)
    rw [e1]
    exact ⟨Real.one_le_sqrt.2 (by linarith), Real.sq_sqrt (by linarith),
      Real.le_sqrt_of_sq_le (by linarith), Real.le_sqrt_of_sq_le (by linarith)⟩
  have hW : ∀ {m : ℕ} [NeZero m] (k : Site m), 0 ≤ gridSymbol k / S ^ 2 ∧
      √(1 + freqSq k / S ^ 2) ^ 2 ≤ 1 + gridSymbol k / S ^ 2 := by
    intro m _ k
    have h1 := (gridSymbol_bounds k).1
    have h0 : 0 ≤ freqSq k := by rw [freqSq]; positivity
    rw [(hσ k).2.1]
    have h2 : freqSq k / S ^ 2 ≤ gridSymbol k / S ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact ⟨(by positivity : 0 ≤ freqSq k / S ^ 2).trans h2, by linarith⟩
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℂ,
    F = fun k => phase l k (x - y) * freeOff_b ζ Q (gridSymbol k / S ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Site l' → ℂ, G = fun k =>
    phase l' k (fibreSite a₀ x - fibreSite a₀ y) * freeOff_b ζ Q (gridSymbol k / S ^ 2) :=
    ⟨_, rfl⟩
  -- one common frequency
  have hcommon : ∀ k, ‖F (e k) - G k‖ ≤
      18600 * (h' * Q ^ 2) * (√(1 + freqSq k / S ^ 2) ^ 3)⁻¹ := by
    intro k
    obtain ⟨σ1, σ2, σ3, σ4⟩ := hσ k
    obtain ⟨w1, w2⟩ := hW (e k)
    obtain ⟨w1', w2'⟩ := hW k
    rw [hfreq] at w2
    have hp := hphase (k.1.valMinAbs, k.2.valMinAbs)
    have hs1 := freeOff_symbol hh hS (k.1.valMinAbs, k.2.valMinAbs) σ3 σ4
    have hs2 := freeOff_symbol hh' hS' (k.1.valMinAbs, k.2.valMinAbs) σ3 σ4
    simp only [ZMod.coe_valMinAbs] at hp hs2
    have ek : (((k.1.valMinAbs : ℤ) : ZMod l), ((k.2.valMinAbs : ℤ) : ZMod l)) = e k := by rw [he]
    rw [ek] at hp hs1
    obtain ⟨σ, hσe⟩ : ∃ σ, σ = √(1 + freqSq k / S ^ 2) := ⟨_, rfl⟩
    rw [← hσe] at σ1 σ3 σ4 w2 w2' hs1 hs2 ⊢
    have hσ0 : 0 < σ := by linarith
    obtain ⟨b1, b2⟩ := freeOff_b_bounds hQ hζ1 hζ2 w1 w1' (by positivity) w2 w2'
    have hdW : |gridSymbol (e k) / S ^ 2 - gridSymbol k / S ^ 2| ≤ 512 * h' * σ ^ 3 := by
      have h1 := abs_sub_le (gridSymbol (e k) / S ^ 2)
        (4 * Real.pi ^ 2 * (((k.1.valMinAbs : ℝ) / S) ^ 2 + ((k.2.valMinAbs : ℝ) / S) ^ 2))
        (gridSymbol k / S ^ 2)
      rw [abs_sub_comm (4 * Real.pi ^ 2 * _) (gridSymbol k / S ^ 2)] at h1
      have h2 : 256 * h * σ ^ 3 ≤ 256 * h' * σ ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [hm.mesh.2.1]) (by positivity)
      have h3 : gridSymbol k = gridSymbol ((k.1, k.2) : Site l') := by rw [Prod.mk.eta]
      rw [← h3] at hs2
      linarith
    have hpos : 2 * Real.pi * h' / S * (|(k.1.valMinAbs : ℝ)| + |(k.2.valMinAbs : ℝ)|) ≤
        13 * h' * σ := by
      have e1 : 2 * Real.pi * h' / S * (|(k.1.valMinAbs : ℝ)| + |(k.2.valMinAbs : ℝ)|) =
          2 * Real.pi * h' * (|(k.1.valMinAbs : ℝ)| / S + |(k.2.valMinAbs : ℝ)| / S) := by ring
      rw [e1]
      refine (mul_le_mul_of_nonneg_left (add_le_add σ3 σ4) (by positivity)).trans ?_
      have := Real.pi_lt_d2
      have h1 : 0 ≤ h' * σ := by positivity
      nlinarith
    have e2 : F (e k) - G k = (phase l (e k) (x - y) -
          phase l' (k.1, k.2) (fibreSite a₀ x - fibreSite a₀ y)) *
            freeOff_b ζ Q (gridSymbol (e k) / S ^ 2) +
        phase l' (k.1, k.2) (fibreSite a₀ x - fibreSite a₀ y) *
          (freeOff_b ζ Q (gridSymbol (e k) / S ^ 2) - freeOff_b ζ Q (gridSymbol k / S ^ 2)) := by
      rw [hF, hG]
      ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, freeOff_phase_norm, one_mul]
    have c1 := mul_le_mul (hp.trans hpos) b1 (norm_nonneg _) (by positivity)
    have c2 := b2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdW (show 0 ≤ 36 * Q ^ 2 by positivity)) (by positivity))
    refine (add_le_add c1 c2).trans ?_
    have e3 : 13 * h' * σ * (9 * Q ^ 2 / (σ ^ 2) ^ 2) + 36 * Q ^ 2 * (512 * h' * σ ^ 3) /
        (σ ^ 2) ^ 3 = 18549 * (h' * Q ^ 2) * (σ ^ 3)⁻¹ := by
      field_simp
      ring
    rw [e3]
    have h4 : 0 ≤ (h' * Q ^ 2) * (σ ^ 3)⁻¹ := by positivity
    linarith
  -- one frequency of the fine grid alone
  have htail : ∀ k, k ∉ Finset.univ.image e → ‖F k‖ ≤
      18 * (h' * Q ^ 2) * (√(1 + freqSq k / S ^ 2) ^ 3)⁻¹ := by
    intro k hk
    obtain ⟨σ1, σ2, σ3, σ4⟩ := hσ k
    obtain ⟨w1, w2⟩ := hW k
    have hlarge : l' ≤ 2 * k.1.valMinAbs.natAbs ∨ l' ≤ 2 * k.2.valMinAbs.natAbs := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      refine hk (Finset.mem_image.2 ⟨((k.1.valMinAbs : ZMod l'), (k.2.valMinAbs : ZMod l')),
        Finset.mem_univ _, ?_⟩)
      rw [he]
      simp only
      rw [hval2 _ hc.1, hval2 _ hc.2, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    have hσl : 1 ≤ 2 * h' * √(1 + freqSq k / S ^ 2) := by
      have key : ∀ i : ZMod l, l' ≤ 2 * i.valMinAbs.natAbs →
          |(i.valMinAbs : ℝ)| / S ≤ √(1 + freqSq k / S ^ 2) →
          1 ≤ 2 * h' * √(1 + freqSq k / S ^ 2) := by
        intro i hi h1
        have h2 : (l' : ℝ) ≤ 2 * |(i.valMinAbs : ℝ)| := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast hi
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * h' by positivity)
        refine le_trans ?_ h3
        rw [hS', ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, mul_right_comm, mul_comm 2]
        have := mul_le_mul_of_nonneg_left h2 hh'.le
        linarith
      exact hlarge.elim (fun h1 => key _ h1 σ3) (fun h1 => key _ h1 σ4)
    obtain ⟨σ, hσe⟩ : ∃ σ, σ = √(1 + freqSq k / S ^ 2) := ⟨_, rfl⟩
    rw [← hσe] at σ1 w2 hσl ⊢
    have hσ0 : 0 < σ := by linarith
    have b1 := (freeOff_b_bounds hQ hζ1 hζ2 w1 w1 (by positivity) w2 w2).1
    rw [hF]
    simp only
    rw [norm_mul, freeOff_phase_norm, one_mul]
    refine b1.trans ?_
    have e1 : 9 * Q ^ 2 / (σ ^ 2) ^ 2 = 9 * Q ^ 2 * (σ ^ 3)⁻¹ * σ⁻¹ := by field_simp
    have e2 : σ⁻¹ ≤ 2 * h' := by
      rw [inv_eq_one_div, div_le_iff₀ hσ0]
      exact hσl
    rw [e1]
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq ?_
    ring
  have hsplit : ∑ k, F k = (∑ k, F (e k)) + ∑ k ∈ (Finset.univ.image e)ᶜ, F k := by
    rw [← Finset.sum_add_sum_compl (Finset.univ.image e) F, Finset.sum_image heinj.injOn]
  have p1 := (freeOff_plane (l := l') hS1).2
  have p2 := (freeOff_plane (l := l) hS1).2
  have hdiff : ‖(∑ k, F k) - ∑ k, G k‖ ≤ 2100000 * (h' * Q ^ 2) * S ^ 2 := by
    rw [hsplit, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine (norm_add_le _ _).trans ?_
    have q1 : ‖∑ k, (F (e k) - G k)‖ ≤ 18600 * (h' * Q ^ 2) * (108 * S ^ 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hcommon k).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left p1 (by positivity)
    have q2 : ‖∑ k ∈ (Finset.univ.image e)ᶜ, F k‖ ≤ 18 * (h' * Q ^ 2) * (108 * S ^ 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk =>
        htail k (Finset.mem_compl.1 hk)).trans ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ p2) (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
        positivity
    have : 0 ≤ (h' * Q ^ 2) * S ^ 2 := by positivity
    linarith
  have e5 : freeOff_low l S Q ζ (x - y) - freeOff_low l' S Q ζ (fibreSite a₀ x - fibreSite a₀ y) =
      ((S : ℂ) ^ 2)⁻¹ * ((∑ k, F k) - ∑ k, G k) := by
    rw [freeOff_low, freeOff_low, mul_sub, hF, hG]
  rw [e5, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS0.le,
    inv_mul_le_iff₀ (by positivity)]
  exact hdiff.trans_eq (by ring)

/-- The dispersion of the grid in terms of the symbol of `4 − A`. -/
private lemma freeOff_dispersion {l : ℕ} [NeZero l] (k : Site l) :
    dispersion l k = 4 - gridSymbol k / (l : ℝ) ^ 2 := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have key : ∀ i : ZMod l, 2 * Real.cos (freq l i) =
      2 - 4 * Real.sin (Real.pi * (i.val : ℝ) / l) ^ 2 := by
    intro i
    have e : freq l i = 2 * (Real.pi * (i.val : ℝ) / l) := by rw [freq]; ring
    rw [e, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [dispersion, symbol, gridSymbol]
  simp only
  rw [key, key]
  field_simp
  ring

/-- The free inverse is minus the massive kernel minus the smooth part, symmetrized in the two
sites. -/
private lemma freeOff_split {l : ℕ} [NeZero l] {h Q : ℝ} {ζ : ℂ} (hh : 0 < h) (hQ : 0 < Q)
    (hζ : 0 < ζ.im) (x y : Site l) :
    freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) x y = -freeMass l (Q * h) x y -
      (freeOff_low l (h * l) Q ζ (x - y) + freeOff_low l (h * l) Q ζ (y - x)) / 2 := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have hl0c : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have hQc : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hQ.ne'
  obtain ⟨W, hW⟩ : ∃ W : Site l → ℝ, W = fun k => gridSymbol k / (h * l) ^ 2 := ⟨_, rfl⟩
  have hW0 : ∀ k, 0 ≤ W k := fun k => by
    rw [hW]
    have h1 := (gridSymbol_bounds k).1
    have h0 : 0 ≤ freqSq k := by rw [freqSq]; positivity
    exact div_nonneg (by linarith) (by positivity)
  have hsym : ∀ k, gridSymbol k = W k * (h * l) ^ 2 := fun k => by
    rw [hW]
    field_simp
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℂ,
    A = fun w => (((h * l : ℝ) : ℂ) ^ 2)⁻¹ * ∑ k, phase l k w * ((W k : ℂ) + ζ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Site l → ℂ, D = fun w => (((h * l : ℝ) : ℂ) ^ 2)⁻¹ *
    ∑ k, phase l k w * ((W k : ℂ) + ((Q ^ 2 : ℝ) : ℂ))⁻¹ := ⟨_, rfl⟩
  have hlow : ∀ w, freeOff_low l (h * l) Q ζ w = A w - D w := by
    intro w
    rw [freeOff_low, hA, hD]
    simp only
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [freeOff_b, mul_sub, hW]
  have hK : ∀ a b : Site l, freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) a b = -A (a - b) := by
    intro a b
    rw [freeKernel, Matrix.of_apply, hA]
    simp only
    rw [← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : (W k : ℂ) + ζ ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at this
      exact hζ.ne' this
    have e : (dispersion l k : ℂ) - (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) = -((h : ℂ) ^ 2 * (W k + ζ)) := by
      rw [freeOff_dispersion, hsym]
      push_cast
      field_simp
      ring
    rw [e]
    push_cast
    field_simp
  have hconj : ∀ k w : Site l, (starRingEnd ℂ) (phase l k w) = phase l k (-w) := fun k w => by
    simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]
  have hG : freeMass l (Q * h) x y = (D (x - y) + D (y - x)) / 2 := by
    rw [(freeMass_kernel (by positivity : 0 < Q * h)).2.1 x y, massKernel, Complex.ofReal_mul,
      Complex.re_eq_add_conj, map_mul, map_sum, hD]
    simp only [map_mul, hconj, Complex.conj_ofReal, neg_sub, map_inv₀, map_pow, map_natCast]
    rw [mul_div_assoc', mul_add]
    congr 2 <;>
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (0 : ℝ) < W k + Q ^ 2 := by have := hW0 k; positivity
      have h2 : ((W k : ℂ) + (Q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1.ne'
      have h3 : ((l * (Q * h)) ^ 2 / ((l * (Q * h)) ^ 2 + gridSymbol k) : ℝ) =
          Q ^ 2 / (W k + Q ^ 2) := by
        rw [hsym]
        have h4 : (l * (Q * h)) ^ 2 + W k * (h * l) ^ 2 = (h * l) ^ 2 * (W k + Q ^ 2) := by ring
        have h5 : ((l : ℝ) * (Q * h)) ^ 2 = (h * l) ^ 2 * Q ^ 2 := by ring
        rw [h4, h5, mul_div_mul_left _ _ (by positivity)]
      rw [h3]
      push_cast
      field_simp
  have hsymm := (freeHt_kernel (l := l) (ζ := ((h ^ 2 : ℝ) : ℂ) * ζ) (by
    rw [Complex.im_ofReal_mul]
    positivity)).2.2.2 x y
  have h1 := hK x y
  have h2 := hK y x
  rw [← hsymm] at h2
  rw [hG, hlow, hlow]
  linear_combination (h1 + h2) / 2

end Smooth

/-! ### The off-diagonal comparison -/

section Offdiag

/-- The free inverse of the pencils of §23.2 [sub:warm-lift-2] as a Fourier kernel. -/
private lemma freeOff_kernel {l : ℕ} [NeZero l] {h H : ℝ} (hh : 0 < h) (hH : 1 ≤ H) (a : ℝ) :
    unitG 4 (stdHt h H a) 0 =
      freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ((H : ℂ) * Complex.I - (a : ℂ))) := by
  have e : stdHt (l := l) h H a = fun _ => ((h ^ 2 : ℝ) : ℂ) * ((H : ℂ) * Complex.I - (a : ℂ)) := by
    funext x
    rw [stdHt]
  rw [e]
  refine (freeHt_kernel ?_).2.1
  rw [Complex.im_ofReal_mul]
  have : ((H : ℂ) * Complex.I - (a : ℂ)).im = H := by simp
  rw [this]
  positivity

/-- The off-diagonal comparison before (23.7) [eq:G46], with a free cutoff `R ≥ √H`: the frequencies
above `R` cost `(Rr)^{−N}` on each grid, and those below cost `h'R³` by the expansion of the symbol
and the rounding of positions. -/
theorem free_offdiag (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 < C ∧ ∀ (l l' : ℕ) [NeZero l] [NeZero l']
    (h h' η H a R : ℝ) (a₀ : ZMod l → ZMod l'), LiftMap h h' η a₀ → 1 ≤ h * l → 1 ≤ H → 0 ≤ a →
    a ≤ 1 → Real.sqrt H ≤ R → R * h' ≤ 1 → ∀ x y : Site l, 4 * h' ≤ h * torusDist x y →
      ‖unitG 4 (stdHt h H a) 0 x y -
          unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y)‖ ≤
        C * ((R * (h * torusDist x y))⁻¹ ^ N + h' * R ^ 3) := by
  obtain ⟨Cm, hCm, Hm⟩ := freeOff_mass N hN
  refine ⟨Cm * (1 + 2 ^ N) + 8400000, by positivity, ?_⟩
  intro l l' _ _ h h' η H a R a₀ hm hS hH ha0 ha1 hHR hRh x y hr
  have hh := hm.mesh.1
  have hh' := hh.trans_le hm.mesh.2.1
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hR1 : 1 ≤ R := (Real.one_le_sqrt.2 hH).trans hHR
  have hR0 : 0 < R := by linarith
  have hHR2 : H ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg H) hHR 2
    rwa [Real.sq_sqrt (by linarith)] at this
  -- the side is at least eight primed steps
  have hdl : (torusDist x y : ℝ) * 2 ≤ l := by
    have h1 : torusDist x y ≤ l / 2 := by
      rw [torusDist, freeOff_cyc, freeOff_cyc]
      exact max_le (ZMod.natAbs_valMinAbs_le _) (ZMod.natAbs_valMinAbs_le _)
    exact_mod_cast (Nat.le_div_iff_mul_le two_pos).1 h1
  have hS8 : 8 * h' ≤ h * l := by
    have := mul_le_mul_of_nonneg_left hdl hh.le
    linarith
  have hl8 : 3 ≤ l' := by
    rw [hm.side, mul_comm 8] at hS8
    have : (8 : ℝ) ≤ l' := le_of_mul_le_mul_left hS8 hh'
    have : 8 ≤ l' := by exact_mod_cast this
    omega
  have hS0 : 0 < h * l := by linarith
  -- the mass
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max R (2 / (h * l)) := ⟨_, rfl⟩
  have hRQ : R ≤ Q := hQ ▸ le_max_left _ _
  have hQ1 : 1 ≤ Q := hR1.trans hRQ
  have hQ0 : 0 < Q := by linarith
  have hQ2 : Q ≤ 2 * R := by
    rw [hQ]
    refine max_le (by linarith) ?_
    rw [div_le_iff₀ hS0]
    have := one_le_mul_of_one_le_of_one_le hR1 hS
    linarith
  have hQS : 2 ≤ Q * (h * l) := by
    rw [← div_le_iff₀ hS0, hQ]
    exact le_max_right _ _
  have hQh' : Q * h' ≤ 1 := by
    rw [hQ, max_mul_of_nonneg _ _ hh'.le]
    refine max_le hRh ?_
    rw [div_mul_eq_mul_div, div_le_one hS0]
    linarith
  have hQh : Q * h ≤ 1 := (mul_le_mul_of_nonneg_left hm.mesh.2.1 hQ0.le).trans hQh'
  -- the spectral term
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (H : ℂ) * Complex.I - (a : ℂ) := ⟨_, rfl⟩
  have him : ζ.im = H := by rw [hζ]; simp
  have hre : ζ.re = -a := by rw [hζ]; simp
  have hζ1 : ∀ w : ℝ, 0 ≤ w → (1 + w) / 3 ≤ ‖(w : ℂ) + ζ‖ := by
    intro w hw
    have h1 := (Complex.abs_im_le_norm ((w : ℂ) + ζ))
    have h2 := (Complex.abs_re_le_norm ((w : ℂ) + ζ))
    rw [Complex.add_im, Complex.ofReal_im, zero_add, him] at h1
    rw [Complex.add_re, Complex.ofReal_re, hre] at h2
    have h3 := (le_abs_self H).trans h1
    have h4 := (le_abs_self (w + -a)).trans h2
    linarith
  have hζ2 : ‖((Q ^ 2 : ℝ) : ℂ) - ζ‖ ≤ 3 * Q ^ 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (((Q ^ 2 : ℝ) : ℂ) - ζ)
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, him, hre, zero_sub,
      abs_neg, abs_of_nonneg (by linarith : 0 ≤ H),
      abs_of_nonneg (by nlinarith : 0 ≤ Q ^ 2 - -a)] at h1
    have h2 : R ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hR0.le hRQ 2
    have h3 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
    linarith
  have hζim : 0 < ζ.im := by rw [him]; linarith
  -- the distances
  have hdist := abs_le.1 (freeOff_dist hm hl8 x y)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = h * torusDist x y := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = h' * torusDist (fibreSite a₀ x) (fibreSite a₀ y) := ⟨_, rfl⟩
  rw [← ht, ← ht'] at hdist
  rw [← ht] at hr ⊢
  have ht0 : 0 < t := by linarith
  have htt : t / 2 ≤ t' := by linarith [hdist.2]
  have ht0' : 0 < t' := by linarith
  have hd : 1 ≤ torusDist x y := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [ht, h0, Nat.cast_zero, mul_zero] at ht0
    exact lt_irrefl _ ht0
  have hd' : 1 ≤ torusDist (fibreSite a₀ x) (fibreSite a₀ y) := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [ht', h0, Nat.cast_zero, mul_zero] at ht0'
    exact lt_irrefl _ ht0'
  have m1 := Hm l (Q * h) (by positivity) hQh (by rw [mul_assoc]; exact hQS) x y hd
  have m2 := Hm l' (Q * h') (by positivity) hQh' (by rw [mul_assoc, ← hm.side]; exact hQS) _ _ hd'
  rw [mul_assoc, ← ht] at m1
  rw [mul_assoc, ← ht'] at m2
  have m1' : (Q * t)⁻¹ ^ N ≤ (R * t)⁻¹ ^ N :=
    pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hRQ ht0.le)) N
  have m2' : (Q * t')⁻¹ ^ N ≤ 2 ^ N * (R * t)⁻¹ ^ N := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have h1 : R * t / 2 ≤ Q * t' := by
      have := mul_le_mul hRQ htt (by positivity) hQ0.le
      linarith
    refine (inv_anti₀ (by positivity) h1).trans_eq ?_
    rw [inv_div, div_eq_mul_inv]
  -- the smooth parts
  have s1 := freeOff_low_compare hm hl8 hS hQ1 hζ1 hζ2 x y
  have s2 := freeOff_low_compare hm hl8 hS hQ1 hζ1 hζ2 y x
  have hsm : h' * Q ^ 2 ≤ 4 * (h' * R ^ 3) := by
    have h1 := pow_le_pow_left₀ hQ0.le hQ2 2
    have h2 : R ^ 2 * 1 ≤ R ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : (2 * R) ^ 2 ≤ 4 * R ^ 3)) hh'.le
    linarith
  rw [freeOff_kernel hh hH, freeOff_kernel hh' hH, ← hζ, freeOff_split hh hQ0 hζim,
    freeOff_split hh' hQ0 hζim, ← hm.side]
  obtain ⟨p1, hp1⟩ : ∃ p, p = freeMass l (Q * h) x y := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, p = freeMass l' (Q * h') (fibreSite a₀ x) (fibreSite a₀ y) := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ p, p = freeOff_low l (h * l) Q ζ (x - y) := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ p, p = freeOff_low l (h * l) Q ζ (y - x) := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ p, p = freeOff_low l' (h * l) Q ζ (fibreSite a₀ x - fibreSite a₀ y) :=
    ⟨_, rfl⟩
  obtain ⟨q4, hq4⟩ : ∃ p, p = freeOff_low l' (h * l) Q ζ (fibreSite a₀ y - fibreSite a₀ x) :=
    ⟨_, rfl⟩
  rw [← hp1] at m1
  rw [← hp2] at m2
  rw [← hq1, ← hq3] at s1
  rw [← hq2, ← hq4] at s2
  rw [← hp1, ← hp2, ← hq1, ← hq2, ← hq3, ← hq4]
  have e : -p1 - (q1 + q2) / 2 - (-p2 - (q3 + q4) / 2) =
      -p1 + p2 + (-(q1 - q3) / 2 + -(q2 - q4) / 2) := by ring
  rw [e]
  have n1 := norm_add_le (-p1 + p2) (-(q1 - q3) / 2 + -(q2 - q4) / 2)
  have n2 := norm_add_le (-p1) p2
  have n3 := norm_add_le (-(q1 - q3) / 2) (-(q2 - q4) / 2)
  rw [norm_neg] at n2
  rw [norm_div, norm_div, norm_neg, norm_neg, Complex.norm_ofNat] at n3
  have hX : 0 ≤ (R * t)⁻¹ ^ N := by positivity
  have hY : 0 ≤ h' * R ^ 3 := by positivity
  have z1 := m1.trans (mul_le_mul_of_nonneg_left m1' hCm.le)
  have z2 := m2.trans (mul_le_mul_of_nonneg_left m2' hCm.le)
  have z3 := mul_nonneg (show 0 ≤ Cm * (1 + 2 ^ N) by positivity) hY
  linarith

end Offdiag

/-! ### The rows on the representatives -/

section Rows

/-- The representatives within the scaled distance `r` of a site, for the packing before (23.7)
[eq:G46]: at most `C(r + 1)²δ^{−2}`. -/
private lemma freeOff_count : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h n r : ℝ) (cg : CellGrid l)
    (o : Site l → Site l), 0 < h → 0 ≤ r → CellSampling cg o n → h * n ≤ 1 → ∀ x : Site l,
      ((Finset.univ.filter fun y => o y = y ∧ h * torusDist x y ≤ r).card : ℝ) ≤
        C * (h * n)⁻¹ ^ 2 * (r + 1) ^ 2 := by
  obtain ⟨C, hC, Hn⟩ := sampling_near
  refine ⟨16 * C, by positivity, ?_⟩
  intro l _ h n r cg o hh hr hs hhn x
  have hn1 : 1 ≤ n := hs.side.1
  have hn0 : 0 < n := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = Finset.univ.filter fun y => o y = y ∧ h * torusDist x y ≤ r := ⟨_, rfl⟩
  rw [← hA]
  have hcell : ∀ y, n ^ 2 / 16 ≤
      ((Finset.univ.filter fun z => cg.cell z = cg.cell y).card : ℝ) := by
    intro y
    have h1 : (1 : ℝ) ≤ ((Finset.univ.filter fun z => cg.cell z = cg.cell y).card : ℝ) := by
      have : 0 < (Finset.univ.filter fun z => cg.cell z = cg.cell y).card :=
        Finset.card_pos.2 ⟨y, by simp⟩
      exact_mod_cast this
    rcases le_or_gt n 4 with h4 | h4
    · nlinarith
    · have h2 := (sampling_cell_sum hs y (fun _ => 1) (S := 1) (ω := 0) (by simp) (by simp)).1
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, mul_zero, zero_add, mul_one] at h2
      have h3 := (Complex.abs_re_le_norm _).trans h2
      have e : (((Finset.univ.filter fun z => cg.cell z = cg.cell y).card : ℂ) - (n : ℂ) ^ 2).re =
          ((Finset.univ.filter fun z => cg.cell z = cg.cell y).card : ℝ) - n ^ 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re]
      rw [e] at h3
      have := (abs_le.1 h3).1
      nlinarith
  have hsub : (A.biUnion fun y => Finset.univ.filter fun z => cg.cell z = cg.cell y) ⊆
      Finset.univ.filter fun z => ∃ y, cg.cell y = cg.cell z ∧ h * torusDist y x ≤ r := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 hz
    rw [hA] at hy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, y, (Finset.mem_filter.1 hzy).2.symm, ?_⟩
    have e : torusDist y x = torusDist x y := by
      simp only [torusDist, cyclicDist, min_comm]
    rw [e]
    exact (Finset.mem_filter.1 hy).2.2
  have hdisj : (A : Set (Site l)).PairwiseDisjoint fun y =>
      Finset.univ.filter fun z => cg.cell z = cg.cell y := by
    intro y hy w hw hyw
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_coe, hA, Finset.mem_filter] at hy hw
    have h1 := (Finset.mem_filter.1 hz).2
    have h2 := (Finset.mem_filter.1 hz').2
    have h3 := hs.rep_const y w (h1.symm.trans h2)
    rw [hy.2.1, hw.2.1] at h3
    exact hyw h3
  have h1 : (A.card : ℝ) * (n ^ 2 / 16) ≤ ((Finset.univ.filter fun z =>
      ∃ y, cg.cell y = cg.cell z ∧ h * torusDist y x ≤ r).card : ℝ) := by
    refine le_trans ?_ (Nat.cast_le.2 (Finset.card_le_card hsub))
    rw [Finset.card_biUnion hdisj, Nat.cast_sum, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun y _ => hcell y
  have h2 := Hn l h n r cg o hh hr hs x
  have h3 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans h2
  have h4 : C * (r + h * n) ^ 2 ≤ C * (r + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC.le
  have h5 := h3.trans h4
  have e1 : 16 * C * (h * n)⁻¹ ^ 2 * (r + 1) ^ 2 = 16 * (C * (r + 1) ^ 2) / (h * n) ^ 2 := by
    field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  linarith

/-- An exponential sum over points whose number within `t` is at most `D(t + 1)²`. -/
private lemma freeOff_shell {ι : Type*} (A : Finset ι) (r : ι → ℝ) {D s : ℝ}
    (hr : ∀ y ∈ A, 0 ≤ r y) (hs : 0 < s) (hs1 : s ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ t : ℝ, 0 ≤ t → ((A.filter fun y => r y ≤ t).card : ℝ) ≤ D * (t + 1) ^ 2) :
    ∑ y ∈ A, Real.exp (-(s * r y)) ≤ 100 * D / s ^ 3 := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = A.image fun y => ⌊r y⌋₊ := ⟨_, rfl⟩
  have h1 : ∑ y ∈ A, Real.exp (-(s * r y)) ≤ ∑ j ∈ J, D * ((j : ℝ) + 2) ^ 2 *
      Real.exp (-(s * j)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := J) (g := fun y => ⌊r y⌋₊)
      fun y hy => hJ ▸ Finset.mem_image_of_mem _ hy]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : ∑ y ∈ A.filter (fun y => ⌊r y⌋₊ = j), Real.exp (-(s * r y)) ≤
        (A.filter fun y => ⌊r y⌋₊ = j).card • Real.exp (-(s * j)) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
      obtain ⟨hyA, hyj⟩ := Finset.mem_filter.1 hy
      have h3 : (j : ℝ) ≤ r y := hyj ▸ Nat.floor_le (hr y hyA)
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hs.le))
    refine h2.trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h4 := hc ((j : ℝ) + 1) (by positivity)
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)) (h4.trans_eq (by ring))
    obtain ⟨hyA, hyj⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨hyA, by rw [← hyj]; exact (Nat.lt_floor_add_one _).le⟩
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : ∀ j : ℕ, D * ((j : ℝ) + 2) ^ 2 * Real.exp (-(s * j)) ≤
      24 * D / s ^ 2 * Real.exp (-(s / 2)) ^ j := by
    intro j
    have h3 := Real.pow_div_factorial_le_exp (s * ((j : ℝ) + 2) / 2) (by positivity) 2
    have h4 : ((j : ℝ) + 2) ^ 2 ≤ 8 / s ^ 2 * Real.exp (s * ((j : ℝ) + 2) / 2) := by
      have e : ((j : ℝ) + 2) ^ 2 =
          8 / s ^ 2 * ((s * ((j : ℝ) + 2) / 2) ^ 2 / (Nat.factorial 2 : ℝ)) := by
        rw [Nat.factorial_two]
        push_cast
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : Real.exp (s * ((j : ℝ) + 2) / 2) * Real.exp (-(s * j)) ≤
        3 * Real.exp (-(s / 2)) ^ j := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      have e : s * ((j : ℝ) + 2) / 2 + -(s * j) = s + (j : ℝ) * -(s / 2) := by ring
      rw [e, Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hs1).trans hexp3) (Real.exp_pos _).le
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hD)
      (Real.exp_pos (-(s * (j : ℝ)))).le
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ D * (8 / s ^ 2) by positivity)
    refine h6.trans ?_
    calc _ = D * (8 / s ^ 2) * (Real.exp (s * ((j : ℝ) + 2) / 2) * Real.exp (-(s * j))) := by ring
      _ ≤ _ := h7
      _ = _ := by ring
  have hq0 : 0 ≤ Real.exp (-(s / 2)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(s / 2)) ≤ 1 - s / 4 := by
    have h3 := Real.add_one_le_exp (s / 2)
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h3).trans ?_
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hgeo : ∑ j ∈ J, Real.exp (-(s / 2)) ^ j ≤ 4 / s := by
    have hlt : Real.exp (-(s / 2)) < 1 := by linarith
    refine ((summable_geometric_of_lt_one hq0 hlt).sum_le_tsum J fun j _ => by positivity).trans ?_
    rw [tsum_geometric_of_lt_one hq0 hlt]
    refine (inv_anti₀ (by positivity : 0 < s / 4) (by linarith)).trans_eq (inv_div _ _)
  refine h1.trans ((Finset.sum_le_sum fun j _ => h2 j).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans ?_
  have e : 24 * D / s ^ 2 * (4 / s) = 96 * D / s ^ 3 := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The rows of the free inverse on the representatives, before (23.7) [eq:G46]: at most
`u^{C₀}δ^{−2}`, and beyond the scaled distance `ϱ` at most `u^{C₀}δ^{−2}e^{−u^{−C₀}ϱ}`. -/
theorem free_row (D₀ : ℝ) (hD₀ : 0 ≤ D₀) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (l : ℕ) [NeZero l]
    (u h n H a : ℝ) (cg : CellGrid l) (o : Site l → Site l), 2 ≤ u → RestartScale l u h 4 →
    CellSampling cg o n → h * n ≤ 1 → 1 ≤ H → H ≤ u ^ D₀ → 0 ≤ a → a ≤ 1 → ∀ (x : Site l) (ϱ : ℝ),
    0 ≤ ϱ →
      ∑ y with o y = y ∧ ϱ ≤ h * torusDist x y, ‖unitG 4 (stdHt h H a) 0 x y‖ ≤
        u ^ C₀ * (h * n)⁻¹ ^ 2 * Real.exp (-(u ^ (-C₀) * ϱ)) := by
  have _ := hD₀
  obtain ⟨C, hC, Hd⟩ := restart_decay
  obtain ⟨Cs, hCs, Hc⟩ := freeOff_count
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c, hc⟩ : ∃ c, c = C * (1 + 1 / Real.log 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 800 * Cs + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hk]; linarith
  have hlk : 0 ≤ Real.log k / Real.log 2 := div_nonneg (Real.log_nonneg hk1) hlog2.le
  refine ⟨4 * c + 1 + Real.log k / Real.log 2, by positivity, ?_⟩
  intro l _ u h n H a cg o hu hs hcs hhn hH _ ha0 ha1 x ϱ hϱ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 4 * c + 1 + Real.log k / Real.log 2 := ⟨_, rfl⟩
  rw [← hC₀]
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh := hs.mesh.1
  have hn0 : 0 < n := by linarith [hcs.side.1]
  have hkpow : k ≤ u ^ (Real.log k / Real.log 2) := by
    have h3 : (2 : ℝ) ^ (Real.log k / Real.log 2) = k := by
      rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by linarith)]
    calc k = 2 ^ (Real.log k / Real.log 2) := h3.symm
      _ ≤ _ := Real.rpow_le_rpow two_pos.le hu hlk
  -- the decay of the free inverse
  have hre : ∀ z : Site l, (stdHt h H a z).re = h ^ 2 * -a := fun z => by
    rw [stdHt, Complex.re_ofReal_mul]
    simp
  have him : ∀ z : Site l, (stdHt h H a z).im = h ^ 2 * H := fun z => by
    rw [stdHt, Complex.im_ofReal_mul]
    simp
  have hdec := (Hd l u h 4 1 1 1 0 (stdHt h H a) hs le_rfl le_rfl one_pos le_rfl
    (edgeDefs_potForm_of_le fun z => by
      rw [Pi.zero_apply, abs_zero]
      positivity)
    (fun z => by
      rw [hre, abs_mul, abs_neg, abs_of_nonneg ha0, abs_of_pos (by positivity), one_mul]
      exact mul_le_of_le_one_right (by positivity) ha1)
    (fun z => by
      rw [him, one_mul]
      exact le_mul_of_one_le_right (by positivity) hH)).2
  have hb : C * (1 + Real.log u + Real.log 1 + Real.log 1 + Real.log (1 / 1)) ≤
      c * Real.log u := by
    have h1 : 1 ≤ Real.log u / Real.log 2 := by
      rw [le_div_iff₀ hlog2, one_mul]
      exact Real.log_le_log two_pos hu
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C by linarith)
    rw [div_one, Real.log_one, hc]
    have e : C * (1 + 1 / Real.log 2) * Real.log u =
        C * Real.log u + C * (Real.log u / Real.log 2) := by ring
    rw [e]
    linarith
  have hE := hdec.mono hh.le hb
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = u ^ (-c) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Real.rpow_pos_of_pos hu0 _
  have hσ1 : σ ≤ 1 := hσ ▸ Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have e1 : Real.exp (c * Real.log u) = u ^ c := by
    rw [Real.rpow_def_of_pos hu0, mul_comm]
  have e2 : Real.exp (-(c * Real.log u)) = σ := by
    rw [hσ, Real.rpow_def_of_pos hu0]
    congr 1
    ring
  have hent : ∀ y, ‖unitG 4 (stdHt h H a) 0 x y‖ ≤
      u ^ c * Real.exp (-(σ * (h * torusDist x y))) := fun y => by
    have := hE x y
    rwa [e1, e2] at this
  -- the sum over the representatives
  obtain ⟨A, hA⟩ : ∃ A : Finset (Site l),
    A = Finset.univ.filter fun y => o y = y ∧ ϱ ≤ h * torusDist x y := ⟨_, rfl⟩
  rw [← hA]
  have hsum := freeOff_shell A (fun y => h * torusDist x y) (D := Cs * (h * n)⁻¹ ^ 2) (s := σ / 2)
    (fun y _ => by positivity) (by positivity) (by linarith) (by positivity) fun t ht => by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_))
        (Hc l h n t cg o hh ht hcs hhn x)
      obtain ⟨hyA, hyt⟩ := Finset.mem_filter.1 hy
      rw [hA] at hyA
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hyA).2.1, hyt⟩
  have hterm : ∀ y ∈ A, ‖unitG 4 (stdHt h H a) 0 x y‖ ≤
      u ^ c * Real.exp (-(σ / 2 * ϱ)) * Real.exp (-(σ / 2 * (h * torusDist x y))) := by
    intro y hy
    rw [hA] at hy
    have h1 := (Finset.mem_filter.1 hy).2.2
    refine (hent y).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hu0.le _)
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ σ / 2 by positivity)
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hσ3 : (σ ^ 3)⁻¹ = u ^ (3 * c) := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
    congr 1
    push_cast
    ring
  have hrate : u ^ (-C₀) ≤ σ / 2 := by
    have h1 : u ^ (-C₀) ≤ u ^ (-c + -1) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by rw [hC₀]; linarith)
    rw [Real.rpow_add hu0, ← hσ, Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos hu) hσ0.le
  have hpre : u ^ c * (800 * Cs * u ^ (3 * c)) ≤ u ^ C₀ := by
    have e3 : u ^ C₀ = u ^ c * u ^ (3 * c) * u * u ^ (Real.log k / Real.log 2) := by
      conv_rhs => rw [← Real.rpow_add hu0, ← Real.rpow_add_one hu0.ne', ← Real.rpow_add hu0]
      rw [hC₀]
      congr 1
      ring
    rw [e3]
    have h1 : 800 * Cs ≤ u * u ^ (Real.log k / Real.log 2) := by
      have h2 : 800 * Cs ≤ k := by rw [hk]; linarith
      have h3 := le_mul_of_one_le_left (Real.rpow_nonneg hu0.le (Real.log k / Real.log 2)) hu1
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u ^ c * u ^ (3 * c) by positivity)
    refine (le_of_eq ?_).trans (h4.trans_eq ?_) <;> ring
  have e4 : u ^ c * Real.exp (-(σ / 2 * ϱ)) * (100 * (Cs * (h * n)⁻¹ ^ 2) / (σ / 2) ^ 3) =
      u ^ c * (800 * Cs * u ^ (3 * c)) * (h * n)⁻¹ ^ 2 * Real.exp (-(σ / 2 * ϱ)) := by
    rw [← hσ3]
    field_simp
    ring
  rw [e4]
  refine mul_le_mul (mul_le_mul_of_nonneg_right hpre (by positivity))
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrate hϱ))) (Real.exp_pos _).le
    (by positivity)

end Rows

/-! ### The comparison on the representatives -/

section Compare

open Filter

/-- The size after which the constants and the exponential errors of (23.7) [eq:G46] are
absorbed. -/
private lemma freeOff_large (k₁ k₂ k₃ p₂ p₃ D₂ : ℝ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → 64 ≤ u ∧
    k₁ * u ^ (-(D₂ + 1)) ≤ u ^ (-D₂) / 3 ∧
    k₂ * (u ^ p₂ * Real.exp (-Real.sqrt u)) ≤ u ^ (-D₂) / 3 ∧
    k₃ * (u ^ p₃ * Real.exp (-(u / 2))) ≤ u ^ (-D₂) / 3 := by
  have t2 : Tendsto (fun u : ℝ => k₂ * (u ^ (p₂ + D₂) * Real.exp (-Real.sqrt u))) atTop
      (nhds 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (p₂ + D₂)) 1 one_pos).comp
      Real.tendsto_sqrt_atTop
    rw [← mul_zero k₂]
    refine (h1.congr' ?_).const_mul k₂
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    simp only [Function.comp_apply]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu, neg_mul, one_mul]
    congr 2
    ring
  have t3 : Tendsto (fun u : ℝ => k₃ * (u ^ (p₃ + D₂) * Real.exp (-(1 / 2) * u))) atTop
      (nhds 0) := by
    rw [← mul_zero k₃]
    exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num)).const_mul k₃
  have ev := ((eventually_ge_atTop (64 : ℝ)).and (eventually_ge_atTop (3 * k₁))).and
    ((t2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)).and
      (t3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)))
  obtain ⟨u₀, H⟩ := eventually_atTop.1 ev
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨⟨h64, h1⟩, h2, h3⟩ := H u hu
  have hu0 : 0 < u := by linarith
  have hD : 0 < u ^ (-D₂) := Real.rpow_pos_of_pos hu0 _
  have hup : ∀ p : ℝ, u ^ p = u ^ (p + D₂) * u ^ (-D₂) := fun p => by
    rw [← Real.rpow_add hu0]
    congr 1
    ring
  refine ⟨h64, ?_, ?_, ?_⟩
  · have e : u ^ (-(D₂ + 1)) = u ^ (-D₂) * u⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]
      congr 1
      ring
    have h4 : k₁ * u⁻¹ ≤ 1 / 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hu0]
      linarith
    rw [e]
    have := mul_le_mul_of_nonneg_right h4 hD.le
    linarith
  · rw [hup p₂]
    have := mul_le_mul_of_nonneg_right h2 hD.le
    linarith
  · rw [hup p₃, show -(u / 2) = -(1 / 2) * u by ring]
    have := mul_le_mul_of_nonneg_right h3 hD.le
    linarith

/-- (23.7) [eq:G46]: `K = K' + cI + E₀` on the representatives, with row sums of `E₀` at most
`u^{−D₂}`, for `B` large after `b` and `D₂`. The scaled side enters only through `S ≥ e^{√u}` and
`log L ≤ C_lu`. -/
theorem free_compare (Cl D₀ b D₂ : ℝ) (hCl : 0 < Cl) (hD₀ : 0 ≤ D₀) (hb : 1 ≤ b) (hD₂ : 0 < D₂) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∃ u₀ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l']
    (u h h' η δ H a : ℝ) (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (o : Site l → Site l)
    (o' : Site l' → Site l') (p : ℕ), u₀ ≤ u → RestartScale l u h 4 → RestartScale l' u h' 4 →
    Real.log l ≤ Cl * u → Real.exp (Real.sqrt u) ≤ h * l → h' ≤ 2 * u ^ (-B) →
    LiftMap h h' η a₀ →
    u ^ (-b) / 2 ≤ δ → δ ≤ 2 * u ^ (-b) → CellPair h h' δ a₀ cg' o o' p → 1 ≤ H → H ≤ u ^ D₀ →
    0 ≤ a → a ≤ 1 → ∀ x : Site l, o x = x →
      ∑ y with o y = y, ‖unitG 4 (stdHt h H a) 0 x y -
          unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) -
            (if x = y then (liftShift h h' : ℂ) else 0)‖ ≤ u ^ (-D₂) := by
  have _ := hCl
  obtain ⟨C₀, hC₀, Hrow⟩ := free_row D₀ hD₀
  obtain ⟨C₁, hC₁, Hoff⟩ := free_offdiag 1 le_rfl
  obtain ⟨C₂, hC₂, Hlead⟩ := free_lead 1
  obtain ⟨Cc, hCc, Hcount⟩ := freeOff_count
  obtain ⟨D₃, hD₃⟩ : ∃ D₃, D₃ = C₀ + 1 := ⟨_, rfl⟩
  obtain ⟨Dh, hDh⟩ : ∃ Dh, Dh = D₀ / 2 + 3 * b + 2 * D₃ + D₂ + 1 := ⟨_, rfl⟩
  refine ⟨6 * D₀ + 3 * Dh + 2 * D₃ + 2 * b + D₂ + 1, fun B hB => ?_⟩
  obtain ⟨u₀, Hlarge⟩ := freeOff_large (128 * C₂ + 256 * C₁ * Cc) (512 * C₂) 8 (8 * D₀)
    (C₀ + 2 * b) D₂
  refine ⟨u₀, ?_⟩
  intro l l' _ _ u h h' η δ H a a₀ cg' o o' p hu hs hs' _ hS hh'B hm hδ1 hδ2 hp hH hHu ha0 ha1 x hx
  obtain ⟨hu64, L1, L2, L3⟩ := Hlarge u hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh := hs.mesh.1
  have hh' := hs'.mesh.1
  have hpow : ∀ q : ℝ, 0 < u ^ q := fun q => Real.rpow_pos_of_pos hu0 q
  have hmono : ∀ {q r : ℝ}, q ≤ r → u ^ q ≤ u ^ r := fun hqr =>
    Real.rpow_le_rpow_of_exponent_le hu1 hqr
  have hinv : u ^ (-1 : ℝ) ≤ 1 / 64 := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hu64
  -- the scales
  have hδ0 : 0 < δ := lt_of_lt_of_le (half_pos (hpow _)) hδ1
  have hδle : δ ≤ 1 := by
    have := hmono (show -b ≤ -1 by linarith)
    linarith
  have h16 : 16 * h' ≤ δ := by
    have h1 : u ^ (-B) ≤ u ^ (-b) * u ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu0]
      exact hmono (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hinv (hpow (-b)).le
    linarith
  have hS1 : 1 ≤ h * l := le_trans (by norm_num) hs.side
  have hl3 : 3 ≤ l' := by
    have h1 : (2 : ℝ) ≤ h' * l' := hs'.side
    by_contra hc
    have h2 : (l' : ℝ) ≤ 2 := by exact_mod_cast (by omega : l' ≤ 2)
    have h3 := mul_le_mul_of_nonneg_left h2 hh'.le
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = δ / h := ⟨_, rfl⟩
  have hhn : h * n = δ := by rw [hn]; exact mul_div_cancel₀ _ hh.ne'
  have hfine : CellSampling (liftCells a₀ cg') o n := hn ▸ hp.fine
  have hhp : h' * p = δ := hp.size.2.symm
  have hδinv : δ⁻¹ ^ 2 ≤ 4 * u ^ (2 * b) := by
    have h1 : δ⁻¹ ≤ 2 * u ^ b := by
      refine (inv_anti₀ (half_pos (hpow _)) hδ1).trans_eq ?_
      rw [inv_div, Real.rpow_neg hu0.le, div_inv_eq_mul]
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (u ^ b), ← Real.rpow_mul hu0.le, mul_comm b]
    norm_num
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = u ^ D₃ := ⟨_, rfl⟩
  have hϱ1 : 64 ≤ ϱ := by
    have : u ^ (1 : ℝ) ≤ u ^ D₃ := hmono (by rw [hD₃]; linarith)
    rw [Real.rpow_one] at this
    rw [hϱ]
    linarith
  -- the images of the representatives
  have himg : ∀ y, o y = y → o' (fibreSite a₀ y) = fibreSite a₀ y := fun y hy => by
    rw [← hp.rep, hy]
  have hinj : ∀ y z, o y = y → o z = z → fibreSite a₀ y = fibreSite a₀ z → y = z := by
    intro y z hy hz hyz
    have h1 : a₀ y.1 = a₀ z.1 := (Prod.ext_iff.1 hyz).1
    have h2 : a₀ y.2 = a₀ z.2 := (Prod.ext_iff.1 hyz).2
    have h3 : (liftCells a₀ cg').cell y = (liftCells a₀ cg').cell z := by
      simp only [CellGrid.cell, liftCells, h1, h2]
    have := hfine.rep_const y z h3
    rwa [hy, hz] at this
  have hdist : ∀ y, |h * (torusDist x y : ℝ) -
      h' * torusDist (fibreSite a₀ x) (fibreSite a₀ y)| ≤ h' := fun y => freeOff_dist hm hl3 x y
  have hfar : ∀ y, o y = y → x ≠ y → δ / 4 ≤ h * torusDist x y := by
    intro y hy hxy
    have h1 := hp.sep _ _ (himg x hx) (himg y hy) fun h0 => hxy (hinj x y hx hy h0)
    have h2 := mul_le_mul_of_nonneg_left h1 hh'.le
    have h3 := (abs_le.1 (hdist y)).1
    have e : h' * ((p : ℝ) / 2) = δ / 2 := by rw [← hhp]; ring
    rw [e] at h2
    linarith
  obtain ⟨T, hT⟩ : ∃ T : Site l → ℂ, T = fun y => unitG 4 (stdHt h H a) 0 x y -
      unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) -
        (if x = y then (liftShift h h' : ℂ) else 0) := ⟨_, rfl⟩
  -- the diagonal
  have hdiag : ‖T x‖ ≤ 128 * C₂ * u ^ (-(D₂ + 1)) +
      512 * C₂ * (u ^ (8 * D₀) * Real.exp (-Real.sqrt u)) := by
    obtain ⟨Lam, hLam⟩ : ∃ Lam, Lam = 2 * u ^ D₀ := ⟨_, rfl⟩
    have hu1D : 1 ≤ u ^ D₀ := Real.one_le_rpow hu1 hD₀
    have hLam1 : 1 ≤ Lam := by rw [hLam]; linarith
    have hnorm : ‖(H : ℂ) * Complex.I - (a : ℂ)‖ ≤ Lam := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha0, hLam]
      linarith
    have him : 1 / Lam ≤ ((H : ℂ) * Complex.I - (a : ℂ)).im := by
      have e : ((H : ℂ) * Complex.I - (a : ℂ)).im = H := by simp
      rw [e]
      exact (div_le_one_of_le₀ hLam1 (by linarith)).trans hH
    have key := Hlead l l' h h' Lam _ hh hm.mesh.2.1 hm.mesh.2.2 hS1 (hm.side ▸ hS1) hLam1 hnorm
      him x (fibreSite a₀ x)
    have e1 : T x = freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ((H : ℂ) * Complex.I - (a : ℂ))) x x -
        freeKernel l' (4 + ((h' ^ 2 : ℝ) : ℂ) * ((H : ℂ) * Complex.I - (a : ℂ)))
          (fibreSite a₀ x) (fibreSite a₀ x) - (liftShift h h' : ℂ) := by
      rw [hT]
      simp only [ite_true]
      rw [freeOff_kernel hh hH, freeOff_kernel hh' hH]
    rw [e1]
    refine key.trans ?_
    have f1 : h' ^ 2 * (1 + Real.log (1 / h')) ≤ 2 * u ^ (-B) := by
      have g1 := Real.log_le_sub_one_of_pos (show 0 < 1 / h' by positivity)
      have g2 : h' ^ 2 * (1 + Real.log (1 / h')) ≤ h' ^ 2 * (1 / h') :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have g3 : h' ^ 2 * (1 / h') = h' := by field_simp
      linarith
    have f2 : Lam ^ 6 = 64 * u ^ (6 * D₀) := by
      rw [hLam, mul_pow, ← Real.rpow_natCast (u ^ D₀), ← Real.rpow_mul hu0.le, mul_comm D₀]
      norm_num
    have f3 : Lam ^ (2 * 1 + 6) = 256 * u ^ (8 * D₀) := by
      rw [hLam, mul_pow, ← Real.rpow_natCast (u ^ D₀), ← Real.rpow_mul hu0.le, mul_comm D₀]
      norm_num
    have f4 : ((h * l) ^ 1)⁻¹ ≤ Real.exp (-Real.sqrt u) := by
      rw [pow_one, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hS
    have f5 : u ^ (6 * D₀) * u ^ (-B) ≤ u ^ (-(D₂ + 1)) := by
      rw [← Real.rpow_add hu0]
      exact hmono (by linarith)
    have f6 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 64 * u ^ (6 * D₀) by positivity)
    have f7 := mul_le_mul_of_nonneg_left (add_le_add f4 f4)
      (show 0 ≤ 256 * u ^ (8 * D₀) by positivity)
    rw [f2, f3, ← hm.side]
    refine (mul_le_mul_of_nonneg_left (add_le_add f6 f7) hC₂.le).trans ?_
    have f8 := mul_le_mul_of_nonneg_left f5 (show 0 ≤ 128 * C₂ by positivity)
    linarith
  -- the middle range
  obtain ⟨M, hM⟩ : ∃ M, M = 16 * C₁ * u ^ (-(2 * D₃ + 2 * b + D₂ + 1)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hmid : ∀ y, o y = y → x ≠ y → ‖T y‖ ≤ M := by
    intro y hy hxy
    have hr := hfar y hy hxy
    have hDhB : u ^ Dh * u ^ (-B) ≤ u ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu0]
      exact hmono (by linarith)
    have hsq : Real.sqrt H ≤ u ^ Dh := by
      refine Real.sqrt_le_iff.2 ⟨(hpow _).le, hHu.trans ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      exact hmono (by push_cast; linarith)
    have hRh : u ^ Dh * h' ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hh'B (hpow Dh).le
      linarith
    have key := Hoff l l' h h' η H a (u ^ Dh) a₀ hm hS1 hH ha0 ha1 hsq hRh x y (by linarith)
    have e1 : T y = unitG 4 (stdHt h H a) 0 x y -
        unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) := by
      rw [hT]
      simp only [hxy, ite_false, sub_zero]
    rw [e1]
    refine key.trans ?_
    have f1 : (u ^ Dh * (h * torusDist x y))⁻¹ ^ 1 ≤
        8 * u ^ (-(2 * D₃ + 2 * b + D₂ + 1)) := by
      have g1 : u ^ Dh * (u ^ (-b) / 8) ≤ u ^ Dh * (h * torusDist x y) :=
        mul_le_mul_of_nonneg_left (by linarith) (hpow _).le
      have hb8 := hpow (-b)
      rw [pow_one]
      refine (inv_anti₀ (by positivity) g1).trans ?_
      have e2 : (u ^ Dh * (u ^ (-b) / 8))⁻¹ = 8 * u ^ (b - Dh) := by
        rw [Real.rpow_neg hu0.le, Real.rpow_sub hu0]
        have := hpow b
        have := hpow Dh
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_left (hmono (by linarith)) (by norm_num)
    have f2 : h' * (u ^ Dh) ^ 3 ≤ 8 * u ^ (-(2 * D₃ + 2 * b + D₂ + 1)) := by
      have e2 : (u ^ Dh) ^ 3 = u ^ (3 * Dh) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, mul_comm]
        norm_num
      rw [e2]
      refine (mul_le_mul_of_nonneg_right hh'B (hpow _).le).trans ?_
      rw [mul_assoc, ← Real.rpow_add hu0]
      have g1 := hmono (show -B + 3 * Dh ≤ -(2 * D₃ + 2 * b + D₂ + 1) by linarith)
      have g2 := hpow (-(2 * D₃ + 2 * b + D₂ + 1))
      linarith
    refine (mul_le_mul_of_nonneg_left (add_le_add f1 f2) hC₁.le).trans_eq ?_
    rw [hM]
    ring
  -- the tails
  have hexp : ∀ r : ℝ, ϱ / 2 ≤ r → u ^ C₀ * δ⁻¹ ^ 2 * Real.exp (-(u ^ (-C₀) * r)) ≤
      4 * (u ^ (C₀ + 2 * b) * Real.exp (-(u / 2))) := by
    intro r hr
    have g1 : u / 2 ≤ u ^ (-C₀) * r := by
      have g2 := mul_le_mul_of_nonneg_left hr (hpow (-C₀)).le
      have g3 : u ^ (-C₀) * (ϱ / 2) = u / 2 := by
        rw [hϱ, ← mul_div_assoc, ← Real.rpow_add hu0, hD₃, neg_add_cancel_left, Real.rpow_one]
      linarith
    have g4 := mul_le_mul (mul_le_mul_of_nonneg_left hδinv (hpow C₀).le)
      (Real.exp_le_exp.2 (neg_le_neg g1)) (Real.exp_pos _).le (by positivity)
    refine g4.trans_eq ?_
    rw [Real.rpow_add hu0]
    ring
  have htail := (Hrow l u h n H a (liftCells a₀ cg') o (by linarith) hs hfine
    (by rw [hhn]; exact hδle) hH hHu ha0 ha1 x ϱ (by linarith)).trans
    (hhn ▸ hexp ϱ (by linarith))
  have htail' := (Hrow l' u h' p H a cg' o' (by linarith) hs' hp.coarse
    (by rw [hhp]; exact hδle) hH hHu ha0 ha1 (fibreSite a₀ x) (ϱ / 2) (by linarith)).trans
    (hhp ▸ hexp (ϱ / 2) le_rfl)
  obtain ⟨A, hA⟩ : ∃ A : Finset (Site l),
    A = Finset.univ.filter fun y => o y = y ∧ ϱ ≤ h * torusDist x y := ⟨_, rfl⟩
  rw [← hA] at htail
  have himgsum : ∑ y ∈ A, ‖unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y)‖ ≤
      4 * (u ^ (C₀ + 2 * b) * Real.exp (-(u / 2))) := by
    refine le_trans ?_ htail'
    have hinjA : Set.InjOn (fibreSite a₀) (A : Set (Site l)) := by
      intro y hy z hz hyz
      rw [Finset.mem_coe, hA, Finset.mem_filter] at hy hz
      exact hinj y z hy.2.1 hz.2.1 hyz
    rw [← Finset.sum_image (g := fibreSite a₀)
      (f := fun w => ‖unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) w‖) hinjA]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => norm_nonneg _
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
    rw [hA, Finset.mem_filter] at hy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, himg y hy.2.1, ?_⟩
    have := (abs_le.1 (hdist y)).2
    linarith [hy.2.2]
  -- the row
  obtain ⟨N, hN⟩ : ∃ N : Finset (Site l),
    N = Finset.univ.filter fun y => o y = y ∧ h * torusDist x y ≤ ϱ := ⟨_, rfl⟩
  have hNcard : (N.card : ℝ) * M ≤ 256 * C₁ * Cc * u ^ (-(D₂ + 1)) := by
    have g1 := Hcount l h n ϱ _ o hh (by linarith) hfine (by rw [hhn]; exact hδle) x
    rw [← hN, hhn] at g1
    have g2 : (ϱ + 1) ^ 2 ≤ 4 * u ^ (2 * D₃) := by
      refine (pow_le_pow_left₀ (by linarith) (by linarith : ϱ + 1 ≤ 2 * ϱ) 2).trans_eq ?_
      rw [mul_pow, hϱ, ← Real.rpow_natCast (u ^ D₃), ← Real.rpow_mul hu0.le, mul_comm D₃]
      norm_num
    have g3 := g1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hδinv hCc.le) g2 (by positivity)
      (by positivity))
    refine (mul_le_mul_of_nonneg_right g3 hM0).trans_eq ?_
    have e1 : u ^ (-(D₂ + 1)) =
        u ^ (2 * b) * u ^ (2 * D₃) * u ^ (-(2 * D₃ + 2 * b + D₂ + 1)) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
      congr 1
      ring
    rw [e1, hM]
    ring
  have hTe : ∑ y with o y = y, ‖T y‖ ≤ ‖T x‖ + ((N.card : ℝ) * M +
      ((∑ y ∈ A, ‖unitG 4 (stdHt h H a) 0 x y‖) +
        ∑ y ∈ A, ‖unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y)‖)) := by
    have hxm : x ∈ Finset.univ.filter fun y : Site l => o y = y :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    rw [← Finset.add_sum_erase _ _ hxm]
    refine add_le_add le_rfl ?_
    have hcover : (Finset.univ.filter fun y : Site l => o y = y).erase x ⊆
        (N.erase x) ∪ (A.erase x) := by
      intro y hy
      obtain ⟨hyx, hy2⟩ := Finset.mem_erase.1 hy
      have hoy := (Finset.mem_filter.1 hy2).2
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase, hN, hA, Finset.mem_filter,
        Finset.mem_filter]
      rcases le_total (h * (torusDist x y : ℝ)) ϱ with h1 | h1
      · exact Or.inl ⟨hyx, Finset.mem_univ _, hoy, h1⟩
      · exact Or.inr ⟨hyx, Finset.mem_univ _, hoy, h1⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => norm_nonneg _).trans ?_
    refine (Finset.sum_union_inter (s₁ := N.erase x) (s₂ := A.erase x)
      (f := fun y => ‖T y‖) ▸ le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
    refine add_le_add ?_ ?_
    · have g1 : ∑ y ∈ N.erase x, ‖T y‖ ≤ (N.erase x).card • M := by
        refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
        obtain ⟨hyx, hy2⟩ := Finset.mem_erase.1 hy
        rw [hN, Finset.mem_filter] at hy2
        exact hmid y hy2.2.1 (Ne.symm hyx)
      rw [nsmul_eq_mul] at g1
      refine g1.trans (mul_le_mul_of_nonneg_right ?_ hM0)
      exact Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset _ _))
    · rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum fun y hy => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x A) fun _ _ _ => by
          positivity)
      have hyx := (Finset.mem_erase.1 hy).1
      have e1 : T y = unitG 4 (stdHt h H a) 0 x y -
          unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) := by
        rw [hT]
        simp only [Ne.symm hyx, ite_false, sub_zero]
      rw [e1]
      exact norm_sub_le _ _
  have hgoal : ∑ y with o y = y, ‖unitG 4 (stdHt h H a) 0 x y -
      unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) -
        (if x = y then (liftShift h h' : ℂ) else 0)‖ = ∑ y with o y = y, ‖T y‖ := by rw [hT]
  rw [hgoal]
  linarith

end Compare

end AndersonEdge
