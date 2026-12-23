module

public import Anderson2D.Assign.Defs

/-!
# The frame of the host

Matching cells on the host and on the primary squares, the numerical consequences of a frame in
the two windows, and the dependence on the past.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

/-! ### The parts of an axis -/

/-- Coordinates whose values differ by at most `d` are at cyclic distance at most `d`. -/
private lemma frame_cyclicDist_le {l : ℕ} [NeZero l] {x y : ZMod l} {d : ℕ}
    (h1 : x.val ≤ y.val + d) (h2 : y.val ≤ x.val + d) : cyclicDist x y ≤ d := by
  unfold cyclicDist
  rcases le_total x.val y.val with h | h
  · refine (min_le_right _ _).trans ?_
    rw [ZMod.val_sub h]
    omega
  · refine (min_le_left _ _).trans ?_
    rw [ZMod.val_sub h]
    omega

/-- A cyclic ball of radius `R` lies in the union of three intervals of integers. -/
private lemma frame_ball {l : ℕ} [NeZero l] {x z : ZMod l} {R : ℕ} (h : cyclicDist x z ≤ R) :
    ∃ e ∈ Finset.Icc (-1 : ℤ) 1, (x.val : ℤ) + e * l - R ≤ z.val ∧
      (z.val : ℤ) ≤ x.val + e * l + R := by
  have hx := ZMod.val_lt x
  have hz := ZMod.val_lt z
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · have e1 : x.val = (z.val + (x - z).val) % l := by
      rw [← ZMod.val_add, add_sub_cancel]
    rcases lt_or_ge (z.val + (x - z).val) l with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at e1
      exact ⟨0, by simp, by omega, by omega⟩
    · have hd := ZMod.val_lt (x - z)
      rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at e1
      exact ⟨1, by simp, by omega, by omega⟩
  · have e1 : z.val = (x.val + (z - x).val) % l := by
      rw [← ZMod.val_add, add_sub_cancel]
    rcases lt_or_ge (x.val + (z - x).val) l with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at e1
      exact ⟨0, by simp, by omega, by omega⟩
    · have hd := ZMod.val_lt (z - x)
      rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at e1
      exact ⟨-1, by simp, by omega, by omega⟩

/-- The quotients by `s` over an integer interval of radius `R` take at most `2R/s + 2` values. -/
private lemma frame_card_quot {s : ℕ} (hs : 0 < s) (β : ℤ) (R : ℕ) :
    (Finset.Icc ((β - R) / (s : ℤ)) ((β + R) / s)).card ≤ 2 * R / s + 2 := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * R / s := ⟨_, rfl⟩
  rw [← hq]
  have h1 : (β + R) / (s : ℤ) < (β - R) / s + q + 2 := by
    rw [Int.ediv_lt_iff_lt_mul hs']
    have a1 := Int.lt_ediv_add_one_mul_self (β - R) hs'
    have a2 : 2 * R < (q + 1) * s := by
      have := Nat.lt_div_mul_add (a := 2 * R) hs
      rw [← hq] at this
      linarith
    have a3 : (2 * R : ℤ) < (q + 1) * s := by exact_mod_cast a2
    linarith
  rw [Int.card_Icc]
  omega

/-- The tile starts increase with the tile index (Section 17.1). -/
private lemma frame_start_mono {L k : ℕ} (hk : 0 < k) {i j : ℤ} (h : i ≤ j) :
    Host.tileStart L k i ≤ Host.tileStart L k j :=
  Int.ediv_le_ediv (by exact_mod_cast hk) (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))

/-- Two tiles that contain the same integer have the same index. -/
private lemma frame_start_unique {L k : ℕ} (hk : 0 < k) {i j z : ℤ}
    (h1 : Host.tileStart L k i ≤ z) (h2 : z < Host.tileStart L k (i + 1))
    (h3 : Host.tileStart L k j ≤ z) (h4 : z < Host.tileStart L k (j + 1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := frame_start_mono (L := L) hk (show i + 1 ≤ j by omega)
    omega
  · exact h
  · have := frame_start_mono (L := L) hk (show j + 1 ≤ i by omega)
    omega

/-- The tile starts are periodic with period `k` up to the shift `L` (Section 17.1). -/
private lemma frame_start_period {L k : ℕ} (hk : 0 < k) (j m : ℤ) :
    Host.tileStart L k (j + m * k) = Host.tileStart L k j + m * L := by
  unfold Host.tileStart
  rw [add_mul, mul_right_comm, Int.add_mul_ediv_right _ _ (by omega : (k : ℤ) ≠ 0)]

/-- The parts of a host axis: every tile is cut into consecutive pieces of length `s`, the last
one taking the remainder. A part lies in one tile, has cyclic diameter at most `2s`, stays
together in every window of three tiles, and an interval of radius `R` of a window meets at most
`3(2R/s + 2)` parts (Sections 15.1 and 17.1). -/
private lemma frame_axis {L k s : ℕ} [NeZero L] (hk : 4 ≤ k) (hs : 0 < s) :
    ∃ f : ZMod L → ZMod L,
      (∀ t t', f t = f t' → Host.tileOf L k t = Host.tileOf L k t') ∧
      (∀ t t', f t = f t' → cyclicDist t t' ≤ 2 * s) ∧
      (∀ i < k, ∀ a < Host.winLen L k i, ∀ b < Host.winLen L k i,
        f ((Host.tileStart L k ((i : ℤ) - 1) : ZMod L) + a) =
          f ((Host.tileStart L k ((i : ℤ) - 1) : ZMod L) + b) → a ≤ b + 2 * s) ∧
      ∀ i < k, ∀ (β : ℤ) (R : ℕ),
        (((Finset.range (Host.winLen L k i)).filter
            fun a : ℕ => β - R ≤ a ∧ (a : ℤ) ≤ β + R).image
          fun a : ℕ => f ((Host.tileStart L k ((i : ℤ) - 1) : ZMod L) + a)).card ≤
            3 * (2 * R / s + 2) := by
  have hk0 : 0 < k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, hc⟩ : ∃ c : ZMod L → ℤ, ∀ t, c t = Host.tileStart L k (Host.tileOf L k t) +
      ((min ((t.val - Host.tileStart L k (Host.tileOf L k t)).toNat / s)
        ((Host.tileStart L k (Host.tileOf L k t + 1) -
          Host.tileStart L k (Host.tileOf L k t)).toNat / s - 1) * s : ℕ) : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ t : ZMod L, 0 ≤ c t ∧ Host.tileStart L k (Host.tileOf L k t) ≤ c t ∧
      c t ≤ t.val ∧ (t.val : ℤ) ≤ c t + 2 * s ∧
      c t < Host.tileStart L k (Host.tileOf L k t + 1) := by
    intro t
    obtain ⟨-, h1, h2⟩ := Host.tileOf_spec (L := L) hk1 t
    have h0 : 0 ≤ Host.tileStart L k (Host.tileOf L k t) :=
      Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)
    obtain ⟨o, ho⟩ : ∃ o : ℕ, o = (t.val - Host.tileStart L k (Host.tileOf L k t)).toNat :=
      ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ, w = (Host.tileStart L k (Host.tileOf L k t + 1) -
        Host.tileStart L k (Host.tileOf L k t)).toNat := ⟨_, rfl⟩
    rw [hc, ← ho, ← hw]
    have how : o < w := by omega
    have e1 : min (o / s) (w / s - 1) * s ≤ o :=
      (Nat.mul_le_mul_right s (min_le_left _ _)).trans (Nat.div_mul_le_self o s)
    have e2 : o ≤ min (o / s) (w / s - 1) * s + 2 * s := by
      rcases le_total (o / s) (w / s - 1) with h | h
      · rw [min_eq_left h]
        have := Nat.lt_div_mul_add (a := o) hs
        omega
      · rw [min_eq_right h]
        have := Nat.lt_div_mul_add (a := w) hs
        have h' : w / s * s ≤ (w / s - 1) * s + s := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right s (by omega)
        omega
    omega
  have hv : ∀ t t' : ZMod L, (c t : ZMod L) = (c t' : ZMod L) → c t = c t' := by
    intro t t' h
    have b : ∀ u : ZMod L, c u < (L : ℤ) := fun u => by
      have := ZMod.val_lt u
      have := (hA u).2.2.1
      omega
    rw [ZMod.intCast_eq_intCast_iff'] at h
    rwa [Int.emod_eq_of_lt (hA t).1 (b t), Int.emod_eq_of_lt (hA t').1 (b t')] at h
  have htile : ∀ t t' : ZMod L, (c t : ZMod L) = (c t' : ZMod L) →
      Host.tileOf L k t = Host.tileOf L k t' := by
    intro t t' h
    have e := hv t t' h
    obtain ⟨-, a1, -, -, a2⟩ := hA t
    obtain ⟨-, b1, -, -, b2⟩ := hA t'
    rw [← e] at b1 b2
    exact_mod_cast frame_start_unique hk0 a1 a2 b1 b2
  have hQ : ∀ (n : ℤ) (o : ℕ),
      (o : ℤ) < Host.tileStart L k (n + 1) - Host.tileStart L k n →
      ∀ u : ZMod L, u = ((Host.tileStart L k n + o : ℤ) : ZMod L) →
      (Host.tileOf L k u : ℤ) = n % k ∧ (u.val : ℤ) = Host.tileStart L k (n % k) + o ∧
        (c u : ZMod L) = (Host.tileStart L k n : ZMod L) +
          ((min (o / s) ((Host.tileStart L k (n + 1) - Host.tileStart L k n).toNat / s - 1)
            * s : ℕ) : ZMod L) := by
    intro n o ho u hu
    obtain ⟨r, m, hn, hr0, hrk, hr⟩ : ∃ r m : ℤ, n = r + m * k ∧ 0 ≤ r ∧ r < k ∧ n % k = r :=
      ⟨n % k, n / k, (Int.emod_add_ediv_mul n k).symm, Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ (by omega), rfl⟩
    have p1 : Host.tileStart L k n = Host.tileStart L k r + m * L := by
      rw [hn]
      exact frame_start_period hk0 r m
    have p2 : Host.tileStart L k (n + 1) = Host.tileStart L k (r + 1) + m * L := by
      rw [hn, add_right_comm]
      exact frame_start_period hk0 (r + 1) m
    have h0 : 0 ≤ Host.tileStart L k r :=
      Int.ediv_nonneg (mul_nonneg hr0 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    have htop : Host.tileStart L k (r + 1) ≤ L := by
      have h1 := frame_start_mono (L := L) hk0 (show r + 1 ≤ k by omega)
      have h2 : Host.tileStart L k k = L :=
        Int.mul_ediv_cancel_left _ (by omega : (k : ℤ) ≠ 0)
      omega
    have hu' : u = ((Host.tileStart L k r + o : ℤ) : ZMod L) := by
      rw [hu, p1]
      push_cast
      rw [ZMod.natCast_self]
      ring
    have huv : (u.val : ℤ) = Host.tileStart L k r + o := by
      rw [hu', ZMod.val_intCast]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have htl : (Host.tileOf L k u : ℤ) = r := by
      obtain ⟨-, h1, h2⟩ := Host.tileOf_spec (L := L) hk1 u
      exact frame_start_unique hk0 h1 h2 (by omega) (by omega)
    refine ⟨by rw [htl, hr], by rw [huv, hr], ?_⟩
    rw [hc, htl, huv]
    have e1 : (Host.tileStart L k r + (o : ℤ) - Host.tileStart L k r).toNat = o := by omega
    have e2 : Host.tileStart L k (r + 1) - Host.tileStart L k r =
        Host.tileStart L k (n + 1) - Host.tileStart L k n := by omega
    rw [e1, e2, p1, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, add_zero]
  have hW : ∀ (i : ℕ), ∀ a < Host.winLen L k i, ∃ n ∈ Finset.Icc ((i : ℤ) - 1) ((i : ℤ) + 1),
      ∃ o : ℕ, (o : ℤ) < Host.tileStart L k (n + 1) - Host.tileStart L k n ∧
        (a : ℤ) = Host.tileStart L k n - Host.tileStart L k ((i : ℤ) - 1) + o := by
    intro i a ha
    unfold Host.winLen at ha
    have m1 := frame_start_mono (L := L) hk0 (show (i : ℤ) - 1 ≤ i by omega)
    have m2 := frame_start_mono (L := L) hk0 (show (i : ℤ) ≤ i + 1 by omega)
    have e0 : (i : ℤ) - 1 + 1 = i := by omega
    have e2 : (i : ℤ) + 1 + 1 = i + 2 := by omega
    by_cases h1 : (a : ℤ) < Host.tileStart L k i - Host.tileStart L k ((i : ℤ) - 1)
    · refine ⟨(i : ℤ) - 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, a, ?_, by omega⟩
      rw [e0]
      exact h1
    by_cases h2 : (a : ℤ) < Host.tileStart L k ((i : ℤ) + 1) - Host.tileStart L k ((i : ℤ) - 1)
    · refine ⟨i, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        ((a : ℤ) - (Host.tileStart L k i - Host.tileStart L k ((i : ℤ) - 1))).toNat, ?_, ?_⟩ <;>
        omega
    · refine ⟨(i : ℤ) + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩,
        ((a : ℤ) - (Host.tileStart L k ((i : ℤ) + 1) -
          Host.tileStart L k ((i : ℤ) - 1))).toNat, ?_, ?_⟩
      · rw [e2]
        omega
      · omega
  have hS : ∀ (i : ℕ) (n : ℤ) (a o : ℕ),
      (a : ℤ) = Host.tileStart L k n - Host.tileStart L k ((i : ℤ) - 1) + o →
      (Host.tileStart L k ((i : ℤ) - 1) : ZMod L) + a =
        ((Host.tileStart L k n + o : ℤ) : ZMod L) := by
    intro i n a o h
    have : Host.tileStart L k n + (o : ℤ) = Host.tileStart L k ((i : ℤ) - 1) + a := by omega
    rw [this, Int.cast_add, Int.cast_natCast]
  refine ⟨fun t => (c t : ZMod L), htile, fun t t' h => ?_, fun i _ a ha b hb hf => ?_,
    fun i _ β R => ?_⟩
  · have e := hv t t' h
    obtain ⟨-, -, a1, a2, -⟩ := hA t
    obtain ⟨-, -, b1, b2, -⟩ := hA t'
    exact frame_cyclicDist_le (by omega) (by omega)
  · obtain ⟨n, hn, o, ho, ha'⟩ := hW i a ha
    obtain ⟨n', hn', o', ho', hb'⟩ := hW i b hb
    rw [hS i n a o ha', hS i n' b o' hb'] at hf
    have htl := htile _ _ hf
    obtain ⟨q1, q2, -⟩ := hQ n o ho _ rfl
    obtain ⟨q1', q2', -⟩ := hQ n' o' ho' _ rfl
    have hmod : n' % k = n % k := by rw [← q1, ← q1', htl]
    have hnn : n = n' := by
      rw [Finset.mem_Icc] at hn hn'
      have := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd hmod)
        (abs_lt.2 ⟨by omega, by omega⟩ : |n - n'| < (k : ℤ))
      omega
    subst hnn
    have e := hv _ _ hf
    have a1 := (hA ((Host.tileStart L k n + o : ℤ) : ZMod L)).2.2
    have b1 := (hA ((Host.tileStart L k n + o' : ℤ) : ZMod L)).2.2
    omega
  · have hs' : (0 : ℤ) < s := by exact_mod_cast hs
    refine (Finset.card_le_card
      (t := (Finset.Icc ((i : ℤ) - 1) ((i : ℤ) + 1)).biUnion fun n =>
        (Finset.Icc
          ((β - (Host.tileStart L k n - Host.tileStart L k ((i : ℤ) - 1)) - R) / (s : ℤ))
          ((β - (Host.tileStart L k n - Host.tileStart L k ((i : ℤ) - 1)) + R) / s)).image
          fun q : ℤ => (Host.tileStart L k n : ZMod L) +
            ((min q.toNat ((Host.tileStart L k (n + 1) - Host.tileStart L k n).toNat / s - 1)
              * s : ℕ) : ZMod L)) ?_).trans ?_
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨ha, hlo, hhi⟩ := ha
      obtain ⟨n, hn, o, ho, ha'⟩ := hW i a ha
      refine Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image.2 ⟨(o : ℤ) / s, Finset.mem_Icc.2
        ⟨Int.ediv_le_ediv hs' (by omega), Int.ediv_le_ediv hs' (by omega)⟩, ?_⟩⟩
      obtain ⟨-, -, q3⟩ := hQ n o ho _ (hS i n a o ha')
      refine Eq.trans ?_ q3.symm
      rw [← Int.natCast_ediv, Int.toNat_natCast]
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 * R / s + 2)
        fun n _ => Finset.card_image_le.trans (frame_card_quot hs _ R)).trans_eq ?_)
      rw [Int.card_Icc, smul_eq_mul, show ((i : ℤ) + 1 + 1 - ((i : ℤ) - 1)).toNat = 3 by omega]

/-! ### Cells -/

/-- Such cells exist with an absolute constant. -/
theorem cells_exist : ∃ Cc : ℝ, 0 < Cc ∧ Cells Cc := by
  refine ⟨1440, by norm_num, fun L k np _ _ hk hkL hnp h hh hh1 _ => ?_⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 1 / Real.sqrt h := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, le_div_iff₀ (Real.sqrt_pos.2 hh), one_mul]
    exact Real.sqrt_le_one.2 hh1
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌊ℓ⌋₊ := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact Nat.floor_pos.2 hℓ1
  have hsℓ : (s : ℝ) ≤ ℓ := by
    rw [hsdef]
    exact Nat.floor_le (by linarith)
  have hℓs : ℓ ≤ 2 * s := by
    have h1 : ℓ < (s : ℝ) + 1 := by
      rw [hsdef]
      exact Nat.lt_floor_add_one ℓ
    have h2 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hCc : ∀ D : ℕ, D ≤ 2 * s → (D : ℝ) ≤ 1440 / Real.sqrt h := by
    intro D hD
    have h1 : (D : ℝ) ≤ 2 * s := by exact_mod_cast hD
    have h2 : (1440 : ℝ) / Real.sqrt h = 1440 * ℓ := by rw [hℓ, mul_one_div]
    rw [h2]
    linarith
  have hT : 2 ≤ Host.tileLen L k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨f, h1, h2, h3, h4⟩ := frame_axis (L := L) hk hs
  have hw : ∀ i : Fin k, Host.winLen L k i + (np - Host.winLen L k i) / 2 ≤ np ∧
      Host.winLen L k i < L := by
    intro i
    obtain ⟨-, w2, w3⟩ := Host.winLen_bounds (L := L) hk (i : ℕ)
    omega
  obtain ⟨W, hW⟩ : ∃ W : Fin k → ZMod np → Prop, ∀ i y, W i y ↔
      (np - Host.winLen L k i) / 2 ≤ y.val ∧
        y.val < (np - Host.winLen L k i) / 2 + Host.winLen L k i :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin k → ZMod np → ZMod L, ∀ i y, g i y =
      f ((Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L) +
        ((y.val - (np - Host.winLen L k i) / 2 : ℕ) : ZMod L)) :=
    ⟨_, fun _ _ => rfl⟩
  classical
  obtain ⟨cP, hcP⟩ : ∃ cP : Tl k → Site np → Site L ⊕ Site np, ∀ a y, cP a y =
      if W a.1 y.1 ∧ W a.2 y.2 then Sum.inl (g a.1 y.1, g a.2 y.2)
      else Sum.inr (((y.1.val / s : ℕ) : ZMod np), ((y.2.val / s : ℕ) : ZMod np)) :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨fun x => Sum.inl (f x.1, f x.2), cP, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x z hxz a ha
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hxz
    exact ⟨(h1 _ _ hxz.1).symm.trans ha.1, (h1 _ _ hxz.2).symm.trans ha.2⟩
  · intro a x hx
    have key : ∀ (i : Fin k) (t : ZMod L),
        (t - (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L)).val < Host.winLen L k i →
        W i (Host.axisEmb L k np i t) ∧ g i (Host.axisEmb L k np i t) = f t := by
      intro i t ht
      have hwi := (hw i).1
      have hval : (Host.axisEmb L k np i t).val =
          (t - (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L)).val +
            (np - Host.winLen L k i) / 2 := by
        unfold Host.axisEmb
        rw [ZMod.val_natCast_of_lt]
        omega
      refine ⟨(hW _ _).2 (by omega), ?_⟩
      rw [hg, hval, Nat.add_sub_cancel, ZMod.natCast_zmod_val, add_sub_cancel]
    have k1 := key a.1 x.1 hx.1
    have k2 := key a.2 x.2 hx.2
    rw [hcP]
    exact (ite_eq_left ⟨k1.1, k2.1⟩).trans (congrArg Sum.inl (Prod.ext k1.2 k2.2))
  · intro a y hy x hxy
    rw [hcP] at hxy
    split_ifs at hxy with hin
    have key : ∀ (i : Fin k) (z : ZMod np), W i z →
        ∃ t : ZMod L,
          (t - (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L)).val < Host.winLen L k i ∧
            Host.axisEmb L k np i t = z := by
      intro i z hz
      rw [hW] at hz
      have hwi := (hw i).2
      refine ⟨(Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L) +
        ((z.val - (np - Host.winLen L k i) / 2 : ℕ) : ZMod L), ?_⟩
      have hval : (((z.val - (np - Host.winLen L k i) / 2 : ℕ) : ZMod L)).val =
          z.val - (np - Host.winLen L k i) / 2 := ZMod.val_natCast_of_lt (by omega)
      unfold Host.axisEmb
      rw [add_sub_cancel_left, hval, Nat.sub_add_cancel hz.1, ZMod.natCast_zmod_val]
      exact ⟨by omega, rfl⟩
    obtain ⟨t1, t1w, t1e⟩ := key a.1 y.1 hin.1
    obtain ⟨t2, t2w, t2e⟩ := key a.2 y.2 hin.2
    exact hy (t1, t2) ⟨t1w, t2w⟩ (Prod.ext t1e t2e)
  · intro x z hxz
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hxz
    exact hCc _ (max_le (h2 _ _ hxz.1) (h2 _ _ hxz.2))
  · intro a d hd
    unfold CellGeom
    rw [hd]
    refine ⟨fun y z hyz => hCc _ ?_, fun x₀ t ht => ?_⟩
    · have axis : ∀ (i : Fin k) (u v : ZMod np), W i u → W i v → g i u = g i v →
          cyclicDist u v ≤ 2 * s := by
        intro i u v hu hv e
        rw [hW] at hu hv
        rw [hg, hg] at e
        have c1 := h3 i i.isLt (u.val - (np - Host.winLen L k i) / 2) (by omega)
          (v.val - (np - Host.winLen L k i) / 2) (by omega) e
        have c2 := h3 i i.isLt (v.val - (np - Host.winLen L k i) / 2) (by omega)
          (u.val - (np - Host.winLen L k i) / 2) (by omega) e.symm
        exact frame_cyclicDist_le (by omega) (by omega)
      have priv : ∀ u v : ZMod np, ((u.val / s : ℕ) : ZMod np) = ((v.val / s : ℕ) : ZMod np) →
          cyclicDist u v ≤ 2 * s := by
        intro u v e
        have e' := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt u)),
          ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt v))] at e'
        have a1 := Nat.div_add_mod u.val s
        have a2 := Nat.div_add_mod v.val s
        have a3 := Nat.mod_lt u.val hs
        have a4 := Nat.mod_lt v.val hs
        rw [e'] at a1
        exact frame_cyclicDist_le (by omega) (by omega)
      rw [hcP, hcP] at hyz
      split_ifs at hyz with hy hz
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hyz
        exact max_le (axis a.1 _ _ hy.1 hz.1 hyz.1) (axis a.2 _ _ hy.2 hz.2 hyz.2)
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at hyz
        exact max_le (priv _ _ hyz.1) (priv _ _ hyz.2)
    · obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊t * ℓ⌋₊ := ⟨_, rfl⟩
      have hR : (R : ℝ) ≤ t * ℓ := by
        rw [hRdef]
        exact Nat.floor_le (mul_nonneg ht (by linarith))
      obtain ⟨B, hB⟩ : ∃ B : ZMod np → Finset (ZMod np),
          ∀ x z, z ∈ B x ↔ cyclicDist x z ≤ R :=
        ⟨fun x => Finset.univ.filter fun z => cyclicDist x z ≤ R, fun x z => by simp⟩
      have hWc : ∀ (i : Fin k) (x : ZMod np),
          (((B x).filter (W i)).image (g i)).card ≤ 9 * (2 * R / s + 2) := by
        intro i x
        refine (Finset.card_le_card (t := (Finset.Icc (-1 : ℤ) 1).biUnion fun e =>
          ((Finset.range (Host.winLen L k i)).filter fun a : ℕ =>
              ((x.val : ℤ) + e * np - ((np - Host.winLen L k i) / 2 : ℕ)) - R ≤ a ∧
                (a : ℤ) ≤ ((x.val : ℤ) + e * np - ((np - Host.winLen L k i) / 2 : ℕ)) + R).image
            fun a : ℕ => f ((Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L) + a)) ?_).trans ?_
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          rw [Finset.mem_filter, hB, hW] at hz
          obtain ⟨hz, hz1, hz2⟩ := hz
          obtain ⟨e, he, b1, b2⟩ := frame_ball hz
          refine Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2
            ⟨z.val - (np - Host.winLen L k i) / 2, Finset.mem_filter.2
              ⟨Finset.mem_range.2 (by omega), by omega, by omega⟩, (hg _ _).symm⟩⟩
        · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _
            (3 * (2 * R / s + 2)) fun e _ => h4 i i.isLt _ R).trans_eq ?_)
          rw [Int.card_Icc, smul_eq_mul, show ((1 : ℤ) + 1 - -1).toNat = 3 from rfl]
          omega
      have hVc : ∀ x : ZMod np,
          ((B x).image fun z => ((z.val / s : ℕ) : ZMod np)).card ≤ 3 * (2 * R / s + 2) := by
        intro x
        have hs' : (0 : ℤ) < s := by exact_mod_cast hs
        refine (Finset.card_le_card (t := (Finset.Icc (-1 : ℤ) 1).biUnion fun e =>
          (Finset.Icc (((x.val : ℤ) + e * np - R) / (s : ℤ))
              (((x.val : ℤ) + e * np + R) / s)).image
            fun q : ℤ => ((q.toNat : ℕ) : ZMod np)) ?_).trans ?_
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨e, he, b1, b2⟩ := frame_ball ((hB _ _).1 hz)
          refine Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2 ⟨(z.val : ℤ) / s,
            Finset.mem_Icc.2 ⟨Int.ediv_le_ediv hs' b1, Int.ediv_le_ediv hs' b2⟩, ?_⟩⟩
          rw [← Int.natCast_ediv, Int.toNat_natCast]
        · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 * R / s + 2)
            fun e _ => Finset.card_image_le.trans (frame_card_quot hs _ R)).trans_eq ?_)
          rw [Int.card_Icc, smul_eq_mul, show ((1 : ℤ) + 1 - -1).toNat = 3 from rfl]
      have hsub : (Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt h).image
          (cP a) ⊆
          (((((B x₀.1).filter (W a.1)).image (g a.1)) ×ˢ
              (((B x₀.2).filter (W a.2)).image (g a.2))).image Sum.inl) ∪
          ((((B x₀.1).image fun z => ((z.val / s : ℕ) : ZMod np)) ×ˢ
              ((B x₀.2).image fun z => ((z.val / s : ℕ) : ZMod np))).image Sum.inr) := by
        intro q hq
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
        have hz' : torusDist x₀ z ≤ R := by
          rw [hRdef]
          refine Nat.le_floor ?_
          have := (Finset.mem_filter.1 hz).2
          rwa [hℓ, mul_one_div]
        have m1 : z.1 ∈ B x₀.1 := (hB _ _).2 ((le_max_left _ _).trans hz')
        have m2 : z.2 ∈ B x₀.2 := (hB _ _).2 ((le_max_right _ _).trans hz')
        rw [hcP, Finset.mem_union]
        split_ifs with hin
        · refine Or.inl (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨?_, ?_⟩))
          · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨m1, hin.1⟩)
          · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨m2, hin.2⟩)
        · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_product.2
            ⟨Finset.mem_image_of_mem _ m1, Finset.mem_image_of_mem _ m2⟩))
      obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2 * R / s + 2 := ⟨_, rfl⟩
      rw [← hQ] at hWc hVc
      have hcard : ((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt h).image
          (cP a)).card ≤ 9 * Q * (9 * Q) + 3 * Q * (3 * Q) := by
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add ?_ ?_))
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul (hWc _ _) (hWc _ _)
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul (hVc _) (hVc _)
      have hQt : (Q : ℝ) ≤ 4 * (1 + t) := by
        have h5 : ((2 * R / s : ℕ) : ℝ) ≤ 4 * t := by
          refine Nat.cast_div_le.trans ?_
          rw [div_le_iff₀ (by exact_mod_cast hs)]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hℓs ht]
        have h6 : (Q : ℝ) = ((2 * R / s : ℕ) : ℝ) + 2 := by
          rw [hQ]
          norm_cast
        linarith
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have hreal : ((9 * Q * (9 * Q) + 3 * Q * (3 * Q) : ℕ) : ℝ) ≤ 1440 * (1 + t) ^ 2 := by
        push_cast
        nlinarith [mul_le_mul hQt hQt hQ0 (by linarith : (0 : ℝ) ≤ 4 * (1 + t))]
      refine le_trans ?_ hreal
      exact_mod_cast (le_of_eq (by congr!)).trans hcard

/-! ### The frame in a window -/

/-- Node times do not decrease along the grid. -/
private lemma frame_time_mono {n : ℕ} (g : GridNodes n) {i j : ℕ} (hij : i ≤ j) :
    gridTime g i ≤ gridTime g j := by
  unfold gridTime
  exact g.strictMono.monotone (by rw [Fin.le_def]; exact min_le_min hij le_rfl)

/-- Node times increase strictly up to the last node. -/
private lemma frame_time_lt {n : ℕ} (g : GridNodes n) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    gridTime g i < gridTime g j := by
  unfold gridTime
  exact g.strictMono (by rw [Fin.lt_def]; change min i n < min j n; omega)

/-- The step variances between two nodes add to the difference of the remaining variances. -/
private lemma frame_sum_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n) : (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then g.stepVar γ i else 0) =
      remVar γ (gridTime g a) - remVar γ (gridTime g b) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ i, r i = remVar γ (gridTime g i) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ i : Fin n, g.stepVar γ i = r i - r (i + 1) := by
    intro i
    have h1 : (⟨min (i : ℕ) n, Nat.lt_succ_of_le (min_le_right _ n)⟩ : Fin (n + 1)) =
        i.castSucc := Fin.ext (min_eq_left i.isLt.le)
    have h2 : (⟨min ((i : ℕ) + 1) n, Nat.lt_succ_of_le (min_le_right _ n)⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (min_eq_left i.isLt)
    rw [hr, hr, GridNodes.stepVar]
    unfold gridTime
    rw [h1, h2]
  rw [← hr, ← hr]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then r i - r (i + 1) else 0) n,
    ← Finset.sum_filter]
  have : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_range_sub' (fun i => r (a + i)) (b - a)).trans ?_
  rw [Nat.add_zero, Nat.add_sub_cancel' hab]

/-- A stage division gives a nonempty first stage and `0 < var_j ≤ 𝔟^{b_j} e^{−s_j}/𝔪`, the
bound of (27.10) [low:C:10]. -/
private lemma frame_vars {n : ℕ} (F : Fr n) {L₀ : ℝ} (h𝔪0 : 0 < F.𝔪) (h𝔟0 : 0 < F.𝔟)
    (hlb0 : 0 < Real.log F.𝔟) (hbL : 2 * L₀ ≤ bjExp * Real.log F.𝔟) (hk : StrictMono F.k)
    (hkn : F.k F.N ≤ n) (hs0 : gridTime F.g (F.k 0) = dExp * Real.log F.𝔟)
    (hstage : ∀ j < F.N, gridTime F.g (F.k (j + 1)) - gridTime F.g (F.k j) ≤ 2 * L₀) :
    0 < F.k 0 ∧ ∀ j ≤ F.N, 0 < F.var j ∧
      F.var j ≤ F.𝔟 ^ bjExp * remVar (1 / F.𝔪) (gridTime F.g (F.k j)) := by
  have h00 : gridTime F.g 0 = 0 := by
    unfold gridTime
    refine (congrArg F.g.time (Fin.ext ?_)).trans F.g.time_zero
    simp
  have hk00 : 0 < F.k 0 := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, h00] at hs0
    have : (0 : ℝ) < dExp * Real.log F.𝔟 := mul_pos (by unfold dExp; norm_num) hlb0
    linarith
  refine ⟨hk00, fun j hj => ?_⟩
  have hkj : F.k j ≤ n := (hk.monotone hj).trans hkn
  have hlo : F.lo j < F.k j := by
    cases j with
    | zero => exact hk00
    | succ j => exact hk (Nat.lt_succ_self j)
  have e : F.var j = remVar (1 / F.𝔪) (gridTime F.g (F.lo j)) -
      remVar (1 / F.𝔪) (gridTime F.g (F.k j)) := frame_sum_stepVar _ _ hlo.le hkj
  have htlt := frame_time_lt F.g hlo hkj
  have hdt : gridTime F.g (F.k j) - gridTime F.g (F.lo j) ≤ bjExp * Real.log F.𝔟 := by
    cases j with
    | zero =>
      change gridTime F.g (F.k 0) - gridTime F.g 0 ≤ _
      rw [h00, hs0, sub_zero]
      exact mul_le_mul_of_nonneg_right (by unfold dExp bjExp; norm_num) hlb0.le
    | succ j => exact (hstage j (by omega)).trans hbL
  have hγ : (0 : ℝ) < 1 / F.𝔪 := by positivity
  rw [e]
  unfold remVar
  refine ⟨sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ), ?_⟩
  have h1 : Real.exp (-gridTime F.g (F.lo j)) ≤
      F.𝔟 ^ bjExp * Real.exp (-gridTime F.g (F.k j)) := by
    rw [Real.rpow_def_of_pos h𝔟0, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
  have h3 : 0 ≤ 1 / F.𝔪 * Real.exp (-gridTime F.g (F.k j)) := by positivity
  linarith

/-- `e^{−60 log 𝔪} = 𝔪^{−60}`: the remaining variance at the warm time. -/
private lemma frame_exp {𝔪 : ℝ} (h𝔪0 : 0 < 𝔪) :
    Real.exp (-(60 * Real.log 𝔪)) = (𝔪 ^ 60)⁻¹ := by
  rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
    Real.exp_log h𝔪0]

/-- The sizes of `β_j/K` at the joins of a frame, with `M = t^{20}` and `Y ≤ t^2/4`. -/
private lemma frame_rows {n : ℕ} (F : Fr n) {cY Cc M t : ℝ} (hcY : 0 < cY) (hY : cY ≤ F.m.im)
    (hU : F.m.im ≤ t ^ 2 / 4) (ht1 : 1 ≤ t) (ht20 : t ^ 20 = M) (hM : 20000 ≤ M)
    (hCc : |Cc| ≤ M) (hMc : 8 / cY ^ 3 ≤ M) (h𝔪1 : M / 2 ≤ F.𝔪) (h𝔪M : F.𝔪 ≤ M)
    (hsj : ∀ j ≤ F.N, 0 ≤ gridTime F.g (F.k j) ∧ gridTime F.g (F.k j) ≤ 60 * Real.log F.𝔪)
    (hvar : ∀ j ≤ F.N, 0 < F.var j) :
    ∀ j ≤ F.N, 0 < F.sig j ∧ 0 < F.bet j / F.K ∧ F.bet j / F.K ≤ 1 ∧
      1 / Real.sqrt (F.bet j / F.K) ≤ M ^ 32 ∧ Cc / Real.sqrt (F.bet j / F.K) ≤ M ^ 33 := by
  intro j hj
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = F.m.im := ⟨_, rfl⟩
  rw [← hYd] at hY hU
  have hY0 : 0 < Y := hcY.trans_le hY
  have hM0 : (0 : ℝ) < M := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have hsig : 0 < F.sig j := by
    unfold Fr.sig
    exact mul_pos (hYd ▸ hY0) (Real.sqrt_pos.2 (hvar j hj))
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = F.bet j / F.K := ⟨_, rfl⟩
  have hbK : x = Y ^ 3 * Real.exp (-gridTime F.g (F.k j)) / F.𝔪 ^ 2 := by
    rw [hx]
    unfold Fr.bet Fr.K remVar
    rw [← hYd]
    field_simp
  have hx0 : 0 < x := by
    rw [hbK]
    positivity
  have hx1 : x ≤ 1 := by
    have h1 : Y ^ 3 ≤ F.𝔪 ^ 2 := by
      have h2 : Y ^ 3 ≤ (t ^ 2 / 4) ^ 3 := pow_le_pow_left₀ hY0.le hU 3
      have h3 : t ^ 6 ≤ M ^ 2 := by
        rw [← ht20, ← pow_mul]
        exact pow_le_pow_right₀ ht1 (by norm_num)
      have h4 : (M / 2) ^ 2 ≤ F.𝔪 ^ 2 := pow_le_pow_left₀ (by positivity) h𝔪1 2
      have h5 : (t ^ 2 / 4) ^ 3 = t ^ 6 / 64 := by ring
      have h6 : (M / 2) ^ 2 = M ^ 2 / 4 := by ring
      have h7 : 0 ≤ M ^ 2 := sq_nonneg M
      linarith
    have h5 : Real.exp (-gridTime F.g (F.k j)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [(hsj j hj).1])
    rw [hbK, div_le_one (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) h5).trans h1
  have hx32 : 1 / Real.sqrt x ≤ M ^ 32 := by
    have h1 : 1 ≤ (M ^ 32) ^ 2 * x := by
      have h2 : (F.𝔪 ^ 60)⁻¹ ≤ Real.exp (-gridTime F.g (F.k j)) := by
        rw [← frame_exp h𝔪0]
        exact Real.exp_le_exp.2 (by linarith [(hsj j hj).2])
      have h3 : cY ^ 3 / F.𝔪 ^ 62 ≤ x := by
        have h4 : cY ^ 3 / F.𝔪 ^ 62 = cY ^ 3 * (F.𝔪 ^ 60)⁻¹ / F.𝔪 ^ 2 := by
          field_simp
        rw [h4, hbK]
        gcongr
      have h5 : F.𝔪 ^ 62 ≤ M ^ 62 := pow_le_pow_left₀ h𝔪0.le h𝔪M 62
      have h6 : 1 ≤ M * cY ^ 3 := by
        rw [div_le_iff₀ (by positivity)] at hMc
        linarith
      have h7 : (1 : ℝ) ≤ M ^ 2 * cY ^ 3 := by
        have h8 : M * cY ^ 3 ≤ M ^ 2 * cY ^ 3 :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (by positivity)
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      calc F.𝔪 ^ 62 ≤ M ^ 62 * 1 := by rw [mul_one]; exact h5
        _ ≤ M ^ 62 * (M ^ 2 * cY ^ 3) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = (M ^ 32) ^ 2 * cY ^ 3 := by ring
    have h9 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h9
    rw [div_le_iff₀ (Real.sqrt_pos.2 hx0)]
    exact h9
  rw [← hx]
  refine ⟨hsig, hx0, hx1, hx32, ?_⟩
  calc Cc / Real.sqrt x = Cc * (1 / Real.sqrt x) := by rw [mul_one_div]
    _ ≤ M * M ^ 32 := mul_le_mul ((le_abs_self _).trans hCc) hx32 (by positivity) hM0.le
    _ = M ^ 33 := by ring

/-- The rows of `WinOK` for a scale `Y_o` and a scalar `w` near the free root, within the
tolerance `𝔪^{−10}` of `Fr.Near` (Section 18.2). -/
private lemma frame_near {n : ℕ} (F : Fr n) {cY Cν M t : ℝ} (hcY : 0 < cY) (hY : cY ≤ F.m.im)
    (hm : ‖F.m‖ ≤ Cν * F.m.im) (hU : F.m.im ≤ t ^ 2 / 4) (ht1 : 1 ≤ t) (ht20 : t ^ 20 = M)
    (hM : 20000 ≤ M) (hMa : 4 / cY ≤ M) (hMb : 4 / cY ^ 2 ≤ M) (hMc : 8 / cY ^ 3 ≤ M)
    (h𝔪1 : M / 2 ≤ F.𝔪) (h𝔪M : F.𝔪 ≤ M) (Yo : ℝ) (w : ℂ) (hN : F.Near Yo w) :
    ‖w‖ ≤ Cν + 1 ∧ 0 < Yo ∧ M ^ (9 / 10 : ℝ) ≤ F.Ko Yo ∧ F.Ko Yo ≤ M ^ 2 ∧ 0 < F.bo Yo ∧
      (F.bo Yo)⁻¹ ≤ M ^ 62 ∧ 1 ≤ F.Ko Yo / F.bo Yo ∧ F.Ko Yo / F.bo Yo ≤ M ^ 100 := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = F.m.im := ⟨_, rfl⟩
  obtain ⟨-, hYo, hwm⟩ := hN
  rw [← hYd] at hY hm hU hYo hwm
  have hY0 : 0 < Y := hcY.trans_le hY
  have hM0 : (0 : ℝ) < M := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have h𝔪1' : (1 : ℝ) ≤ F.𝔪 := by linarith
  have ht2 : t ^ 2 ≤ M := (pow_le_pow_right₀ ht1 (by norm_num : 2 ≤ 20)).trans_eq ht20
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = F.𝔪 ^ (-(10 : ℝ)) := ⟨_, rfl⟩
  rw [← hε] at hYo hwm
  have hε1 : ε ≤ 1 / F.𝔪 := by
    rw [hε, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1' (by norm_num)
  have hεc : ε ≤ cY / 2 := by
    refine hε1.trans ?_
    rw [div_le_iff₀ h𝔪0]
    rw [div_le_iff₀ hcY] at hMa
    have h1 := mul_le_mul_of_nonneg_left h𝔪1 hcY.le
    linarith
  have hε2 : ε ≤ 1 := hε1.trans (by rw [div_le_one h𝔪0]; exact h𝔪1')
  obtain ⟨a1, a2⟩ := abs_le.1 hYo
  have hYo0 : 0 < Yo := by linarith
  have hYoc : cY / 2 ≤ Yo := by linarith
  have hYot : Yo ≤ t ^ 2 / 2 := by linarith
  have hw : ‖w‖ ≤ Cν + 1 := by
    have h1 : ‖F.m / (Y : ℂ)‖ ≤ Cν := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le, div_le_iff₀ hY0]
      exact hm
    have h2 := norm_le_norm_add_norm_sub' w (F.m / (Y : ℂ))
    linarith
  have hKo : F.Ko Yo = F.𝔪 / Yo := rfl
  have hbo : F.bo Yo = Yo ^ 2 / F.𝔪 ^ 61 := by
    unfold Fr.bo remVar
    rw [frame_exp h𝔪0]
    field_simp
  have hKb : F.Ko Yo / F.bo Yo = F.𝔪 ^ 62 / Yo ^ 3 := by
    rw [hKo, hbo]
    field_simp
  have h𝔪61 : F.𝔪 ^ 61 ≤ M ^ 61 := pow_le_pow_left₀ h𝔪0.le h𝔪M 61
  have h𝔪62 : F.𝔪 ^ 62 ≤ M ^ 62 := pow_le_pow_left₀ h𝔪0.le h𝔪M 62
  refine ⟨hw, hYo0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKo, le_div_iff₀ hYo0]
    have h1 : M ^ (9 / 10 : ℝ) = t ^ 18 := by
      rw [← ht20, ← Real.rpow_natCast t 20, ← Real.rpow_mul (by linarith),
        ← Real.rpow_natCast t 18]
      norm_num
    rw [h1]
    calc t ^ 18 * Yo ≤ t ^ 18 * (t ^ 2 / 2) := mul_le_mul_of_nonneg_left hYot (by positivity)
      _ = t ^ 20 / 2 := by ring
      _ ≤ F.𝔪 := by
        rw [ht20]
        exact h𝔪1
  · rw [hKo, div_le_iff₀ hYo0]
    rw [div_le_iff₀ hcY] at hMa
    have h1 : 2 ≤ M * Yo := by
      have h2 := mul_le_mul_of_nonneg_left hYoc hM0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hM0.le
    have h4 : M * (M * Yo) = M ^ 2 * Yo := by ring
    linarith
  · rw [hbo]
    positivity
  · rw [hbo, inv_div, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ M * Yo ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hMb
      have h2 : (cY / 2) ^ 2 ≤ Yo ^ 2 := pow_le_pow_left₀ (by positivity) hYoc 2
      have h3 := mul_le_mul_of_nonneg_left h2 hM0.le
      have h4 : M * (cY / 2) ^ 2 = M * cY ^ 2 / 4 := by ring
      linarith
    calc F.𝔪 ^ 61 ≤ M ^ 61 * 1 := by rw [mul_one]; exact h𝔪61
      _ ≤ M ^ 61 * (M * Yo ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M ^ 62 * Yo ^ 2 := by ring
  · rw [hKb, le_div_iff₀ (by positivity), one_mul]
    have h1 : Yo ≤ F.𝔪 := by linarith
    exact (pow_le_pow_left₀ hYo0.le h1 3).trans (pow_le_pow_right₀ h𝔪1' (by norm_num))
  · rw [hKb, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ M * Yo ^ 3 := by
      rw [div_le_iff₀ (by positivity)] at hMc
      have h2 : (cY / 2) ^ 3 ≤ Yo ^ 3 := pow_le_pow_left₀ (by positivity) hYoc 3
      have h3 := mul_le_mul_of_nonneg_left h2 hM0.le
      have h4 : M * (cY / 2) ^ 3 = M * cY ^ 3 / 8 := by ring
      linarith
    calc F.𝔪 ^ 62 ≤ M ^ 99 * 1 := by
          rw [mul_one]
          exact h𝔪62.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ ≤ M ^ 99 * (M * Yo ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M ^ 100 * Yo ^ 3 := by ring

/-- The height of a free root that is at most `C₁(1 + log M)` is at most `t^2/4`, `t = M^{1/20}`,
once `t` is large. -/
private lemma frame_height {C₁ M t Y : ℝ} (hC₁ : 0 < C₁) (hM0 : 0 < M) (ht : t = M ^ (1 / 20 : ℝ))
    (hΛ : 1 ≤ Real.log M) (ht160 : 160 * C₁ ≤ t) (hY : Y ≤ C₁ * (1 + Real.log M)) :
    Y ≤ t ^ 2 / 4 := by
  have h1 : Real.log M ≤ 20 * t := by
    have := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 1 / 20)
    rw [← ht] at this
    linarith
  have h2 : Y ≤ C₁ * (2 * Real.log M) :=
    hY.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁.le)
  have h3 : 0 ≤ t := by linarith
  have h4 := mul_le_mul_of_nonneg_left h1 hC₁.le
  have h5 := mul_le_mul_of_nonneg_right ht160 h3
  have h6 : C₁ * (2 * Real.log M) = 2 * (C₁ * Real.log M) := by ring
  have h7 : C₁ * (20 * t) = 160 * C₁ * t / 8 := by ring
  have h8 : t * t = t ^ 2 := by ring
  linarith

/-- The conclusions of `WinOK` follow from two-sided bounds on the height of the free root that
are uniform in the frame (Section 27; (24.1) [rg:ranges]). -/
private lemma frame_winOK {win : ℝ → ℝ → Prop} {cY Cν C₁ : ℝ} (hcY : 0 < cY)
    (hC₁ : 0 < C₁)
    (hroot : ∀ aρ B₀ L₀ : ℝ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (Ag : ℝ) {n : ℕ} (F : Fr n) (l : ℕ)
      [NeZero l], F.At win aρ B₀ L₀ Ag M l →
      cY ≤ F.m.im ∧ F.m.im ≤ C₁ * (1 + Real.log M) ∧ ‖F.m‖ ≤ Cν * F.m.im) :
    WinOK win cY Cν := by
  intro aρ B₀ L₀ Cc hL₀
  obtain ⟨M₀, h₀⟩ := hroot aρ B₀ L₀
  have hbj : (0 : ℝ) < bjExp := by
    unfold bjExp
    norm_num
  have ev : ∀ᶠ M : ℝ in Filter.atTop, M₀ ≤ M ∧ 20000 ≤ M ∧ |Cc| ≤ M ∧ 4 / cY ≤ M ∧
      4 / cY ^ 2 ≤ M ∧ 8 / cY ^ 3 ≤ M ∧ 2 * L₀ * 10000 / bjExp ≤ Real.log (M / 2) ∧
      max (2 * C₁) 1 ≤ Real.log M ∧ 160 * C₁ ≤ M ^ (1 / 20 : ℝ) := by
    have h1 : Filter.Tendsto (fun M : ℝ => Real.log (M / 2)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const two_pos)
    exact (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (h1.eventually_ge_atTop _).and <| (Real.tendsto_log_atTop.eventually_ge_atTop _).and <|
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually_ge_atTop _
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max B 1, le_max_right _ _, fun M hM Ag n F l _ hAt => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hB M ((le_max_left _ _).trans hM)
  obtain ⟨hcY', hYC, hmC⟩ := h₀ M e1 Ag F l hAt
  obtain ⟨h𝔪M, hM2, h𝔟0, -, h𝔪𝔟, -, -, -, -, -, -, -, hdiv⟩ := hAt
  obtain ⟨hk, hkn, hs0, hsN, hstage⟩ := hdiv
  have hY0 : 0 < F.m.im := hcY.trans_le hcY'
  have hM0 : (0 : ℝ) < M := by linarith
  have h𝔪1 : M / 2 ≤ F.𝔪 := by linarith
  have h𝔪 : 10000 ≤ F.𝔪 := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have h𝔟1 : 1 ≤ F.𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟0.le (le_of_lt (not_le.1 h)) (by norm_num : (0 : ℝ) ≤ 10000)
    linarith
  have hlb : Real.log (M / 2) ≤ 10000 * Real.log F.𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log (by positivity) (h𝔪1.trans h𝔪𝔟)
  have hbL : 2 * L₀ ≤ bjExp * Real.log F.𝔟 := by
    have h1 := e7.trans hlb
    rw [div_le_iff₀ hbj] at h1
    have h2 : 10000 * Real.log F.𝔟 * bjExp = 10000 * (bjExp * Real.log F.𝔟) := by ring
    linarith
  have hlb0 : 0 < Real.log F.𝔟 := pos_of_mul_pos_right (by linarith : 0 < bjExp * Real.log F.𝔟)
    hbj.le
  have hΛ1 : 1 ≤ Real.log M := (le_max_right _ _).trans e8
  have hΛC : 2 * C₁ ≤ Real.log M := (le_max_left _ _).trans e8
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = M ^ (1 / 20 : ℝ) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have ht20 : t ^ 20 = M := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  have hU : F.m.im ≤ t ^ 2 / 4 := frame_height hC₁ hM0 ht hΛ1 (ht ▸ e9) hYC
  have h00 : gridTime F.g 0 = 0 := by
    unfold gridTime
    refine (congrArg F.g.time (Fin.ext ?_)).trans F.g.time_zero
    simp
  have hsj : ∀ j ≤ F.N, 0 ≤ gridTime F.g (F.k j) ∧
      gridTime F.g (F.k j) ≤ 60 * Real.log F.𝔪 := by
    intro j hj
    refine ⟨?_, hsN ▸ frame_time_mono _ (hk.monotone hj)⟩
    exact h00 ▸ frame_time_mono F.g (Nat.zero_le _)
  obtain ⟨hk00, hvar⟩ := frame_vars F h𝔪0 h𝔟0 hlb0 hbL hk hkn hs0 fun j hj => (hstage j hj).2
  have hNlog : (F.N : ℝ) + 1 ≤ 61 * Real.log M := by
    have hNs : ∀ j ≤ F.N, (j : ℝ) * L₀ ≤ gridTime F.g (F.k j) - gridTime F.g (F.k 0) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := (hstage j (by omega)).1
        push_cast
        linarith
    have h1 := hNs F.N le_rfl
    rw [hsN, hs0] at h1
    have h2 : (F.N : ℝ) ≤ F.N * L₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) hL₀
    have h3 : Real.log F.𝔪 ≤ Real.log M := Real.log_le_log h𝔪0 h𝔪M
    have h4 : (0 : ℝ) ≤ dExp * Real.log F.𝔟 := mul_nonneg (by unfold dExp; norm_num) hlb0.le
    linarith
  have hNM : (F.N : ℝ) ≤ M := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = M ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      positivity
    have hr2 : r * r = M := by
      rw [hr, ← Real.rpow_add hM0]
      norm_num
    have h6 : Real.log M ≤ 2 * r := by
      have := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← hr] at this
      linarith
    have h7 : 122 ≤ r := by
      by_contra h
      have h8 := mul_le_mul (le_of_lt (not_le.1 h)) (le_of_lt (not_le.1 h)) hr0 (by norm_num)
      linarith
    have h9 := mul_le_mul_of_nonneg_right h7 hr0
    linarith
  refine ⟨?_, ?_, ?_, ?_, hmC, hNlog, hNM,
    fun Yo w hN => frame_near F hcY hcY' hmC hU ht1 ht20 e2 e4 e5 e6 h𝔪1 h𝔪M Yo w hN⟩
  · refine ⟨by linarith, h𝔟1, hcY, hcY', hk, hkn, hk00, fun j hj => ?_⟩
    unfold Fr.sig Fr.bet
    rw [mul_pow, Real.sq_sqrt (hvar j hj).1.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hvar j hj).2 (sq_nonneg _)
  · exact frame_rows F hcY hcY' hU ht1 ht20 e2 e3 e6 h𝔪1 h𝔪M hsj fun j hj => (hvar j hj).1
  · have h1 : F.m.im ≤ (2 * C₁) * Real.log M := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 + Real.log M ≤ 2 * Real.log M by linarith)
        hC₁.le
      linarith
    rw [sq]
    exact h1.trans (mul_le_mul_of_nonneg_right hΛC (by linarith))
  · have ht2 : t ^ 2 ≤ M := (pow_le_pow_right₀ ht1 (by norm_num : 2 ≤ 20)).trans_eq ht20
    linarith [sq_nonneg t]

/-- The frame in the central window. -/
theorem winOK_central : ∃ cY Cν : ℝ, 0 < cY ∧ 1 ≤ Cν ∧ WinOK winC cY Cν := by
  refine ⟨1, 2, one_pos, one_le_two, frame_winOK (C₁ := 3) one_pos three_pos
    fun aρ B₀ L₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1.5e-7 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    norm_num
  have ha1 : a ≤ 1 := by
    rw [ha]
    norm_num
  obtain ⟨𝔪₀, h𝔪₀⟩ := freeRoot_central a ha0 (1 / 2) one_half_pos
  have ev : ∀ᶠ M : ℝ in Filter.atTop, 2 * 𝔪₀ ≤ M ∧ 4 ≤ M ∧ 3 ≤ (M / 2) ^ a ∧
      16 / a ≤ Real.log (M / 2) := by
    have h1 : Filter.Tendsto (fun M : ℝ => M / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const two_pos
    exact (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (((tendsto_rpow_atTop ha0).comp h1).eventually_ge_atTop _).and <|
      (Real.tendsto_log_atTop.comp h1).eventually_ge_atTop _
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ev
  refine ⟨B, fun M hM Ag n F l _ hAt => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hB M hM
  obtain ⟨h𝔪M, hM2, h𝔟0, -, h𝔪𝔟, -, -, hl1, -, hwin, hfree, -, -⟩ := hAt
  have h𝔪2 : M / 2 ≤ F.𝔪 := by linarith
  have h𝔪1 : 1 ≤ F.𝔪 := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have hlb : Real.log F.𝔪 ≤ 10000 * Real.log F.𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have h3 : 3 ≤ F.𝔪 ^ a := e3.trans (Real.rpow_le_rpow (by linarith) h𝔪2 ha0.le)
  have hEa : |F.E| ≤ F.𝔪 ^ (-a) := by
    have h1 : F.𝔟 ^ (-(0.003 : ℝ)) ≤ F.𝔪 ^ (-a) * F.𝔪 ^ (-a) := by
      rw [← Real.rpow_add h𝔪0, Real.rpow_def_of_pos h𝔟0, Real.rpow_def_of_pos h𝔪0, ha]
      refine Real.exp_le_exp.2 ?_
      norm_num
      linarith
    have h2 : F.𝔪 ^ (-a) * 3 ≤ 1 := by
      rw [Real.rpow_neg h𝔪0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h𝔪0 _), mul_one]
      exact h3
    have h4 : 0 ≤ F.𝔪 ^ (-a) := (Real.rpow_pos_of_pos h𝔪0 _).le
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : |F.E| ≤ 3 * F.𝔟 ^ (-(0.003 : ℝ)) := hwin
    nlinarith
  have hl4 : F.𝔪 ^ 4 ≤ (l : ℝ) :=
    ((pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 32)).trans
      (pow_le_pow_left₀ h𝔪0.le h𝔪M 32)).trans hl1
  obtain ⟨-, hroot⟩ := h𝔪₀ F.𝔪 (by linarith) l hl4 F.E hEa
  obtain ⟨-, hH, hre, -⟩ := hroot F.m hfree
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = freeHeight F.E (1 / F.𝔪) := ⟨_, rfl⟩
  rw [← hHdef] at hH
  have hγ : (0 : ℝ) < 1 / F.𝔪 := by positivity
  have hden : 0 < |F.E| + 1 / F.𝔪 := by positivity
  have hHlo : a * Real.log F.𝔪 ≤ H := by
    rw [hHdef, freeHeight, ← Real.log_rpow h𝔪0]
    refine Real.log_le_log (Real.rpow_pos_of_pos h𝔪0 _) ?_
    have h1 : 1 / F.𝔪 ≤ F.𝔪 ^ (-a) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    rw [le_div_iff₀ hden]
    have h2 : F.𝔪 ^ a * F.𝔪 ^ (-a) = 1 := by
      rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hEa h1)
      (Real.rpow_pos_of_pos h𝔪0 a).le
    rw [mul_add (F.𝔪 ^ a) (F.𝔪 ^ (-a)), h2] at h4
    linarith
  have hHhi : H ≤ 3 + Real.log M := by
    have h1 : H ≤ Real.log (16 * F.𝔪) := by
      rw [hHdef, freeHeight]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hden]
      have h2 : 16 * F.𝔪 * (1 / F.𝔪) = 16 := by field_simp
      nlinarith [mul_nonneg h𝔪0.le (abs_nonneg F.E)]
    have h3' : Real.log 16 ≤ 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      norm_num
      linarith
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h1
    have h4 := Real.log_le_log h𝔪0 h𝔪M
    linarith
  have h16 : 16 ≤ H := by
    have h1 : 16 ≤ a * Real.log (M / 2) := by
      rw [div_le_iff₀ ha0] at e4
      linarith
    have h2 := Real.log_le_log (by linarith : (0 : ℝ) < M / 2) h𝔪2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 ha0.le).trans hHlo)
  obtain ⟨b1, b2⟩ := abs_le.1 hH
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hY1 : 1 ≤ F.m.im := by
    by_contra h
    have h1 : Real.pi * F.m.im ≤ Real.pi * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 h)) Real.pi_pos.le
    linarith
  have hYH : F.m.im ≤ H := by
    have h1 : 3 * F.m.im ≤ Real.pi * F.m.im :=
      mul_le_mul_of_nonneg_right hπ3.le (by linarith)
    linarith
  have hre' : |F.m.re| ≤ 1 / 2 := by
    have h1 : ((F.E : ℂ) + ((1 / F.𝔪 : ℝ) : ℂ) * F.m).re - F.E = 1 / F.𝔪 * F.m.re := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      ring
    rw [h1, abs_mul, abs_of_pos hγ, div_eq_mul_one_div (1 / F.𝔪)] at hre
    exact le_of_mul_le_mul_left hre hγ
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  refine ⟨hY1, by linarith, ?_⟩
  have h1 := Complex.norm_le_abs_re_add_abs_im F.m
  rw [abs_of_nonneg (by linarith : 0 ≤ F.m.im)] at h1
  linarith

/-- The frame in the transition window (12.4). -/
theorem winOK_transition (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) :
    ∃ cY Cν : ℝ, 0 < cY ∧ 1 ≤ Cν ∧ WinOK (TsWindow κ) cY Cν := by
  obtain ⟨c, C, hc, hC, h⟩ := ts_free κ hκ
  refine ⟨c, max 1 C, hc, le_max_left _ _,
    frame_winOK (C₁ := C) hc hC fun aρ B₀ L₀ => ?_⟩
  obtain ⟨𝔪₀, h𝔪₀⟩ := h (max 7 (2 * |B₀ + 1|)) 10000 (le_max_left _ _) (by norm_num)
  refine ⟨max (2 * 𝔪₀) 4, fun M hM Ag n F l _ hAt => ?_⟩
  have e1 : 2 * 𝔪₀ ≤ M := (le_max_left _ _).trans hM
  have e2 : 4 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨h𝔪M, hM2, h𝔟0, h𝔟2, h𝔪𝔟, -, hEven, hl1, hl2, hwin, hfree, -, -⟩ := hAt
  have h𝔪2 : 2 ≤ F.𝔪 := by linarith
  have h𝔪1 : 1 ≤ F.𝔪 := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have hl7 : F.𝔪 ^ 7 ≤ (l : ℝ) :=
    ((pow_le_pow_right₀ h𝔪1 (by norm_num : 7 ≤ 32)).trans
      (pow_le_pow_left₀ h𝔪0.le h𝔪M 32)).trans hl1
  have hlC : (l : ℝ) ≤ F.𝔪 ^ (max 7 (2 * |B₀ + 1|)) := by
    have hM𝔪 : M ≤ F.𝔪 ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    refine hl2.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)).trans ?_)
    refine (Real.rpow_le_rpow (by linarith) hM𝔪 (abs_nonneg _)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (le_max_right _ _)
  obtain ⟨-, hall⟩ := h𝔪₀ F.𝔪 F.𝔟 (by linarith) h𝔟0 h𝔟2 h𝔪𝔟 l hEven hl7 hlC F.E hwin
  have h13 : F.𝔪 ^ (1 / 3 : ℝ) ≤ F.𝔪 :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans_eq (Real.rpow_one _)
  obtain ⟨-, hlo, hhi, hnorm, -⟩ := ((hall F.m hfree).2 F.𝔪 h13 le_rfl F.m hfree).1
  have hh1 := Defs_one_le_heightFn F.𝔪 F.E
  have hh2 : heightFn F.𝔪 F.E ≤ 1 + Real.log M := by
    have h1 : Real.log (1 / (|F.E| + 1 / F.𝔪)) ≤ Real.log M := by
      have h2 : 0 < |F.E| + 1 / F.𝔪 := by positivity
      refine Real.log_le_log (by positivity) (le_trans ?_ h𝔪M)
      rw [div_le_iff₀ h2]
      have h3 : F.𝔪 * (1 / F.𝔪) = 1 := by field_simp
      nlinarith [mul_nonneg h𝔪0.le (abs_nonneg F.E)]
    have h4 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    unfold heightFn
    have := max_le h4 h1
    linarith
  have hYc : c ≤ F.m.im := le_trans (le_mul_of_one_le_right hc.le hh1) hlo
  refine ⟨hYc, hhi.trans (mul_le_mul_of_nonneg_left hh2 hC.le), hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-! ### Dependence on the past -/

variable {l : ℕ} [NeZero l] {n : ℕ} {κ : Type}

/-- The incoming states, the state at `s_w` and the matrix at `s_w` read the past only. -/
theorem hist_past {F : Fr n} (hk : StrictMono F.k) {h h' : Hist l n κ} (H : h.Agree F h') :
    (∀ j ≤ F.N, h.pre F j = h'.pre F j) ∧ h.dat F (F.k F.N) = h'.dat F (F.k F.N) ∧
      ∀ Yo, refMat Yo F h.c () h.G = refMat Yo F h'.c () h'.G := by
  have hX : ∀ i ≤ F.k F.N, gridX F.g (1 / F.𝔪) i (ptOf h.G) =
      gridX F.g (1 / F.𝔪) i (ptOf h'.G) := by
    intro i hi
    funext x
    unfold gridX ptOf
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · simp only [H.G j (hj.trans_le hi)]
    · rfl
  have hE : ∀ j ≤ F.N, stageCorrE' h.lift j (ptOf h.G) = stageCorrE' h'.lift j (ptOf h'.G) := by
    intro j hj
    unfold stageCorrE' Hist.lift
    simp only [H.cell j hj, H.V j hj, H.Φ j hj]
  have hB : ∀ j ≤ F.N + 1, stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) j =
      stageBaseE F.m.im (stageCorrE' h'.lift) (ptOf h'.G) j := by
    intro j hj
    unfold stageBaseE
    rw [Finset.sum_congr rfl fun j' hj' => hE j' (by have := Finset.mem_range.1 hj'; omega)]
  have hroot : ∀ i ≤ F.k F.N,
      rootPath F.E (1 / F.𝔪) (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (ptOf h.G) i =
        rootPath F.E (1 / F.𝔪) (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (ptOf h'.G) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [rootPath, hX 0 hi]
    | succ i ih =>
      intro hi
      simp only [rootPath, ih (by omega), hX (i + 1) hi]
  have hrun : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (k₀ : ℕ) (ν₀ : Option (Site l → ℂ)) (r : ℕ),
      k₀ + r ≤ F.k F.N →
      baseRun H0 F.E (1 / F.𝔪) (((l : ℝ) ^ 2) ^ (-F.aρ)) F.g (ptOf h.G) k₀ ν₀ r =
        baseRun H0 F.E (1 / F.𝔪) (((l : ℝ) ^ 2) ^ (-F.aρ)) F.g (ptOf h'.G) k₀ ν₀ r := by
    intro H0 k₀ ν₀ r
    induction r with
    | zero =>
      intro _
      rfl
    | succ r ih =>
      intro hr
      simp only [baseRun, ih (by omega), hX (k₀ + r + 1) (by omega)]
  have hO : ∀ j ≤ F.N, ∀ ν,
      stagePreOfE F.E F.𝔪 F.m F.g (stageCorrE' h.lift) F.k (ptOf h.G) j ν =
        stagePreOfE F.E F.𝔪 F.m F.g (stageCorrE' h'.lift) F.k (ptOf h'.G) j ν := by
    intro j hj ν
    unfold stagePreOfE
    rw [hB j (by omega), hX (F.k j) (hk.monotone hj)]
  have hP : ∀ j ≤ F.N, ∀ ν,
      stagePostE F.E F.𝔪 F.𝔟 F.m F.g (stageCorrE' h.lift) F.k (ptOf h.G) j ν =
        stagePostE F.E F.𝔪 F.𝔟 F.m F.g (stageCorrE' h'.lift) F.k (ptOf h'.G) j ν := by
    intro j hj ν
    unfold stagePostE
    rw [hO j hj ν, hE j hj]
  have hR : ∀ j ≤ F.N, stagePreRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (stageCorrE' h.lift) F.k (ptOf h.G) j =
      stagePreRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
        (stageCorrE' h'.lift) F.k (ptOf h'.G) j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hroot _ (hk.monotone (Nat.zero_le _))
    | succ j ih =>
      intro hj
      have hj' : j ≤ F.N := by omega
      simp only [stagePreRootE, ih hj', hP j hj', hB (j + 1) (by omega)]
      refine hrun _ _ _ _ ?_
      have h1 := hk.monotone hj
      have h2 := hk.monotone (Nat.le_succ j)
      simp only [Nat.succ_eq_add_one] at h2
      omega
  refine ⟨fun j hj => ?_, ?_, fun Yo => ?_⟩
  · change stagePreE _ _ _ _ _ _ (stageCorrE' h.lift) _ (ptOf h.G) j =
      stagePreE _ _ _ _ _ _ (stageCorrE' h'.lift) _ (ptOf h'.G) j
    unfold stagePreE
    rw [hR j hj, hO j hj]
  · have h0 : ¬ F.k F.N < F.k 0 := not_lt.2 (hk.monotone (Nat.zero_le _))
    change stageDataE _ _ _ _ _ _ (stageCorrE' h.lift) _ (ptOf h.G) _ =
      stageDataE _ _ _ _ _ _ (stageCorrE' h'.lift) _ (ptOf h'.G) _
    unfold stageDataE stageRootE
    simp only [ite_eq_right h0, lastJoin_self hk, Nat.sub_self, baseRun]
    rw [hB (F.N + 1) le_rfl, hX _ le_rfl, hR F.N le_rfl, hP F.N le_rfl]
  · change (Yo : ℂ) • (respHam' (stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) (F.N + 1))
        (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G)) - (F.E : ℂ) • 1) =
      (Yo : ℂ) • (respHam' (stageBaseE F.m.im (stageCorrE' h'.lift) (ptOf h'.G) (F.N + 1))
        (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h'.G)) - (F.E : ℂ) • 1)
    rw [hB (F.N + 1) le_rfl, hX _ le_rfl]

end Anderson2D.Assign
