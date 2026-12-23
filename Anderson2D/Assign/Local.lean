module

public import Anderson2D.Assign.Defs

/-!
# The dependence on the mask

The dependence radius of the assignment and the number of supertiles near a tile, §27.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {k : ℕ} [NeZero k]

/-- On one axis the coordinates within the dependence radius of `s` lie in at most three intervals
of the balanced division, the interval of `s` and its two neighbours. -/
private lemma local_axis (q N mt : ℕ) (h : SuperOK k q N mt) (s : ZMod k) :
    ∃ T : Finset ℕ, T.card ≤ 3 ∧
      ∀ t : ZMod k, cyclicDist s t ≤ 200 * (N + 1) → Host.tileOf k q t ∈ T := by
  obtain ⟨hmk, hq, hR⟩ := h
  have hmt : 0 < mt := by omega
  have hq1 : 1 ≤ q := by
    rw [hq, Host.tileCount]
    exact (Nat.le_div_iff_mul_le hmt).2 (by omega)
  have hlen : mt ≤ Host.tileLen k q := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < q)).2 ?_
    rw [hq, Nat.mul_comm]
    exact Nat.div_mul_le_self k mt
  -- consecutive starts differ by at least `mt`
  have hstep : ∀ j : ℤ, Host.tileStart k q j + mt ≤ Host.tileStart k q (j + 1) := fun j => by
    rcases (Host.tileStart_step (L := k) hq1 j).1 with h | h <;> omega
  have hmono : Monotone (Host.tileStart k q) :=
    monotone_int_of_le_succ fun j => by have := hstep j; omega
  have hshift : ∀ j n : ℤ, Host.tileStart k q (j + n * q) = Host.tileStart k q j + n * k := by
    intro j n
    unfold Host.tileStart
    rw [show (j + n * q) * (k : ℤ) = j * k + n * k * q by ring,
      Int.add_mul_ediv_right _ _ (by omega : (q : ℤ) ≠ 0)]
  obtain ⟨-, hs1, hs2⟩ := Host.tileOf_spec (L := k) hq1 s
  set i := Host.tileOf k q s
  refine ⟨({(i : ℤ) - 1, (i : ℤ), (i : ℤ) + 1} : Finset ℤ).image fun z : ℤ => (z % (q : ℤ)).toNat,
    Finset.card_image_le.trans Finset.card_le_three, fun t ht => ?_⟩
  obtain ⟨hjq, ht1, ht2⟩ := Host.tileOf_spec (L := k) hq1 t
  set j := Host.tileOf k q t
  -- a representative of `t` within the radius of `s`, across the boundary of the axis if needed
  obtain ⟨n, hu1, hu2⟩ : ∃ n : ℤ, (s.val : ℤ) - (200 * (N + 1) : ℕ) ≤ t.val + n * k ∧
      (t.val : ℤ) + n * k ≤ s.val + (200 * (N + 1) : ℕ) := by
    have hs := ZMod.val_lt s
    have ht' := ZMod.val_lt t
    rcases min_le_iff.1 ht with hd | hd
    · have hd' := ZMod.val_lt (s - t)
      have e : s.val = (t.val + (s - t).val) % k := by
        rw [← ZMod.val_add, add_sub_cancel]
      rcases lt_or_ge (t.val + (s - t).val) k with hc | hc
      · rw [Nat.mod_eq_of_lt hc] at e
        exact ⟨0, by omega, by omega⟩
      · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at e
        exact ⟨-1, by omega, by omega⟩
    · have hd' := ZMod.val_lt (t - s)
      have e : t.val = (s.val + (t - s).val) % k := by
        rw [← ZMod.val_add, add_sub_cancel]
      rcases lt_or_ge (s.val + (t - s).val) k with hc | hc
      · rw [Nat.mod_eq_of_lt hc] at e
        exact ⟨0, by omega, by omega⟩
      · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at e
        exact ⟨1, by omega, by omega⟩
  -- the index of that representative is a neighbour of `i`
  have hm1 : Host.tileStart k q (j + n * q) ≤ t.val + n * k := by
    rw [hshift]
    omega
  have hm2 : (t.val : ℤ) + n * k < Host.tileStart k q (j + n * q + 1) := by
    rw [add_right_comm, hshift]
    omega
  have hlo : (i : ℤ) - 1 ≤ j + n * q := by
    by_contra hc
    have h1 := hmono (show (j : ℤ) + n * q + 1 ≤ i - 1 by omega)
    have h2 := hstep ((i : ℤ) - 1)
    rw [sub_add_cancel] at h2
    omega
  have hhi : (j : ℤ) + n * q ≤ i + 1 := by
    by_contra hc
    have h1 := hmono (show (i : ℤ) + 1 + 1 ≤ j + n * q by omega)
    have h2 := hstep ((i : ℤ) + 1)
    omega
  refine Finset.mem_image.2 ⟨(j : ℤ) + n * q, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- At most nine supertiles meet a neighbourhood of radius below `m_tile`. -/
theorem supertile_nine (q N mt : ℕ) (h : SuperOK k q N mt) (a : Tl k) :
    Nat.card {A : Tl q // ∃ b, tdist a b ≤ 200 * (N + 1) ∧ InSuper k q A b} ≤ 9 := by
  obtain ⟨T1, h1, m1⟩ := local_axis q N mt h ((a.1.val : ℕ) : ZMod k)
  obtain ⟨T2, h2, m2⟩ := local_axis q N mt h ((a.2.val : ℕ) : ZMod k)
  have hmem : ∀ A : Tl q, (∃ b, tdist a b ≤ 200 * (N + 1) ∧ InSuper k q A b) →
      (A.1.val, A.2.val) ∈ T1 ×ˢ T2 := by
    rintro A ⟨b, hb, hA1, hA2⟩
    rw [tdist, torusDist, max_le_iff] at hb
    exact Finset.mem_product.2 ⟨hA1 ▸ m1 _ hb.1, hA2 ▸ m2 _ hb.2⟩
  have hinj : Function.Injective
      fun A : {A : Tl q // ∃ b, tdist a b ≤ 200 * (N + 1) ∧ InSuper k q A b} =>
        (⟨(A.val.1.val, A.val.2.val), hmem A.val A.property⟩ : ↥(T1 ×ˢ T2)) := by
    intro A B hAB
    have h' := Subtype.ext_iff.1 hAB
    simp only [Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [Nat.card_eq_finsetCard, Finset.card_product]
  exact Nat.mul_le_mul h1 h2

end Anderson2D.Assign
