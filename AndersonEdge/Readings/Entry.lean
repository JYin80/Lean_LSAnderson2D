module

public import AndersonEdge.Readings.Absorbers

/-!
# A nonzero entry at complex coefficients

The sparse set, the entry of the free form with sparse absorbers, and the lower bound (49.5)
[eq:P69] with its logarithm displayed, §49.4 [sub:readings-4].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Readings

open Packet Pins

/-! ### Distances and squares on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

private lemma entry_cyc (a b : ZMod N) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma entry_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, entry_cyc, entry_cyc]

private lemma entry_self (y : Site N) : torusDist y y = 0 := by
  simp [entry_dist]

omit [NeZero N] in
private lemma entry_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private lemma entry_tri (x y z : Site N) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    rw [← sub_add_sub_cancel a b c]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  simp only [entry_dist]
  omega

private lemma entry_cast_le (t : ℤ) : (t : ZMod N).valMinAbs.natAbs ≤ t.natAbs :=
  ZMod.natAbs_min_of_le_div_two N _ t (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private lemma entry_cast_eq {t : ℤ} (h : 2 * t.natAbs < N) : (t : ZMod N).valMinAbs = t := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by omega, by omega⟩

/-- A step to one of the four neighbours changes the distance by at most one. -/
private lemma entry_step (x y : Site N) {v : Site N}
    (hv : v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1)) :
    torusDist (x + v) y ≤ torusDist x y + 1 ∧ torusDist x y ≤ torusDist (x + v) y + 1 := by
  have hp : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by simpa using entry_cast_le (N := N) 1
  have h1 : torusDist (x + v) x ≤ 1 := by
    rw [entry_dist]
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hp]
  have a := entry_tri (x + v) x y
  have b := entry_tri x (x + v) y
  rw [entry_comm x (x + v)] at b
  omega

/-- The distance of two sites with given integer coordinates about `y`. -/
private lemma entry_shift (y : Site N) (s t : ℤ × ℤ) (h1 : 2 * (s.1 - t.1).natAbs < N)
    (h2 : 2 * (s.2 - t.2).natAbs < N) :
    torusDist (y + ((s.1 : ZMod N), (s.2 : ZMod N))) (y + ((t.1 : ZMod N), (t.2 : ZMod N))) =
      max (s.1 - t.1).natAbs (s.2 - t.2).natAbs := by
  rw [entry_dist]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub, ← Int.cast_sub,
    entry_cast_eq h1, entry_cast_eq h2]

/-- Integer coordinates of a site about `y`. -/
private lemma entry_coord (x y : Site N) : ∃ a : ℤ × ℤ,
    x = y + ((a.1 : ZMod N), (a.2 : ZMod N)) ∧ torusDist x y = max a.1.natAbs a.2.natAbs :=
  ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), by ext <;> simp, entry_dist x y⟩

/-- The square of radius `r` as a rectangle of sites. -/
private lemma entry_mem_sq (z x : Site N) (r : ℕ) :
    x ∈ latBox (z.1 - (r : ZMod N), z.2 - (r : ZMod N)) (2 * r + 1) (2 * r + 1) ↔
      torusDist x z ≤ r := by
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    rw [entry_dist]
    have e : ∀ (a : ZMod N) (n : ℕ), a - (r : ZMod N) + n - a = ((n - r : ℤ) : ZMod N) :=
      fun a n => by push_cast; ring
    simp only [e]
    have a := entry_cast_le (N := N) ((i.1 : ℤ) - r)
    have b := entry_cast_le (N := N) ((i.2 : ℤ) - r)
    omega
  · intro h
    rw [entry_dist] at h
    refine ⟨(((x.1 - z.1).valMinAbs + r).toNat, ((x.2 - z.2).valMinAbs + r).toNat), by
      dsimp only; omega, ?_⟩
    have e : ∀ a b : ZMod N, (a - b).valMinAbs.natAbs ≤ r →
        b - (r : ZMod N) + (((a - b).valMinAbs + r).toNat : ZMod N) = a := fun a b hab => by
      have : ((((a - b).valMinAbs + r).toNat : ℕ) : ZMod N) =
          (((a - b).valMinAbs + r : ℤ) : ZMod N) := by
        rw [← Int.cast_natCast (R := ZMod N) ((a - b).valMinAbs + r).toNat,
          Int.toNat_of_nonneg (by omega)]
      rw [this]
      push_cast [ZMod.coe_valMinAbs]
      ring
    exact Prod.ext (e _ _ (by omega)) (e _ _ (by omega))

omit [NeZero N] in
private lemma entry_sq_box {h b C : ℝ} (z : Site N) {r : ℕ} (hr : 2 * r < N)
    (h1 : b / C ≤ h * (2 * r + 1)) (h2 : h * (2 * r + 1) ≤ C * b) :
    IsBox h b C (latBox (z.1 - (r : ZMod N), z.2 - (r : ZMod N)) (2 * r + 1) (2 * r + 1)) := by
  have e : ((2 * r + 1 : ℕ) : ℝ) = 2 * r + 1 := by push_cast; ring
  exact ⟨_, _, _, rfl, by omega, by omega, by omega, by omega, by rwa [e], by rwa [e], by rwa [e],
    by rwa [e]⟩

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma entry_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 := key a.1 _ _ _ i1 j1
  have h2 := key a.2 _ _ _ i2 j2
  rw [sdist, torusDist]
  rcases le_total (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)))
    (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N))) with hm | hm
  · rw [max_eq_right hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hh.le).trans u2
  · rw [max_eq_left hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) hh.le).trans u1

omit [NeZero N] in
private lemma entry_box_ne {h b C : ℝ} {Q : Finset (Site N)} (hQ : IsBox h b C Q) :
    Q.Nonempty := by
  obtain ⟨a, m₁, m₂, rfl, h1, h2, -⟩ := hQ
  exact Finset.Nonempty.image ⟨(0, 0), by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨h1, h2⟩⟩ _

end Torus

/-! ### Larger constants -/

section Mono

variable {N : ℕ} {κ : Type*}

private lemma entry_box_mono {h b C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hb : 0 ≤ b)
    {Q : Finset (Site N)} (hQ : IsBox h b C Q) : IsBox h b C' Q := by
  obtain ⟨a, m₁, m₂, e, h1, h2, h3, h4, l1, u1, l2, u2⟩ := hQ
  have a1 : b / C' ≤ b / C := div_le_div_of_nonneg_left hb hC hCC
  have a2 : C * b ≤ C' * b := mul_le_mul_of_nonneg_right hCC hb
  exact ⟨a, m₁, m₂, e, h1, h2, h3, h4, a1.trans l1, u1.trans a2, a1.trans l2, u2.trans a2⟩

private lemma entry_bump_mono [NeZero N] {h ρ C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hρ : 0 < ρ)
    {Q : Finset (Site N)} {e : Site N → ℝ} (he : IsBump h ρ C Q e) : IsBump h ρ C' Q e := by
  obtain ⟨T, hT, hb, hz⟩ := he.supp
  refine ⟨⟨T, hT, entry_box_mono hC hCC hρ.le hb, hz⟩, he.mass.trans ?_⟩
  gcongr

private lemma entry_read_mono [NeZero N] {h ρ C C' η η' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (hη : η ≤ η') (hρ : 0 < ρ) {Q : Finset (Site N)} {e : Site N → ℝ}
    (he : IsReading h ρ C η Q e) : IsReading h ρ C' η' Q e where
  toIsBump := entry_bump_mono hC hCC hρ he.toIsBump
  total := he.total.trans hη
  margin x hx y hy := (div_le_div_of_nonneg_left hρ.le hC hCC).trans (he.margin x hx y hy)

private lemma entry_patch_mono [NeZero N] {C C' η η' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (hη : η ≤ η') {p : Patch N κ} (hp : IsPatch C η p) : IsPatch C' η' p := by
  have hρ : 0 < p.ρ := hp.mesh_pos.trans_le hp.mesh_le
  exact ⟨hp.mesh_pos, hp.mesh_le, hp.scale_le, hp.side,
    fun l => entry_box_mono hC hCC hρ.le (hp.box l), hp.disj,
    fun l => entry_read_mono hC hCC hη hρ (hp.read l),
    hp.read_o.imp fun _ h => entry_read_mono hC hCC hη hρ h, hp.room⟩

end Mono

/-! ### The sparse set -/

/-- The sparse set of §49.4 [sub:readings-4] about the site `y`, with a hole of radius `b`. -/
theorem exists_sparse : ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Patch N κ) (η : ℝ) (T : Finset κ) (y : Site N) (b R : ℝ),
    IsPatch C η p → K₀ * p.ρ ≤ b → K₀ * b ≤ R → R ≤ 1 → 2 * K₀ * R ≤ p.h * N →
    (∀ x, sdist p.h x y ≤ K₀ * R → x ∈ p.regionOf T) →
    ∃ (Q : Finset (Site N)) (K : Finset κ), K ⊆ T ∧ (K.card : ℝ) ≤ K₀ * (R / b) ^ 2 ∧
      p.SparseGeo K₀ η b R Q K ∧ (∀ x, sdist p.h x y ≤ R → x ∈ Q) ∧
      (∀ x ∈ Q, sdist p.h x y ≤ K₀ * R ∧ x ∈ p.regionOf T) ∧
      ∀ l ∈ K, ∀ x ∈ p.cell l, b ≤ sdist p.h x y ∧ sdist p.h x y ≤ K₀ * R := by
  intro C hC
  refine ⟨25 * C, by linarith, ?_⟩
  intro N _ κ _ _ p η T y b R hp hρb hbR hR hN hreg
  classical
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  have hb1 : 25 * (C * p.ρ) ≤ b := by linarith
  have hCρ : p.ρ ≤ C * p.ρ := le_mul_of_one_le_left hρ.le hC
  have hb : 0 < b := by linarith
  have hCb : b ≤ C * b := le_mul_of_one_le_left hb.le hC
  have hR1 : 25 * b ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hCR : R ≤ C * R := le_mul_of_one_le_left hR0.le hC
  have hN1 : 50 * R ≤ p.h * N := by linarith
  -- the scales in sites
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ⌈2 * b / p.h⌉₊ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⌊R / p.h⌋₊ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ⌊C * p.ρ / p.h⌋₊ := ⟨_, rfl⟩
  have Λ1 : 2 * b ≤ p.h * Λ := by
    have := Nat.le_ceil (2 * b / p.h)
    rw [← hΛ, div_le_iff₀ hh] at this
    linarith
  have Λ2 : p.h * Λ ≤ 3 * b := by
    have := Nat.ceil_lt_add_one (a := 2 * b / p.h) (by positivity)
    rw [← hΛ, div_add_one hh.ne', lt_div_iff₀ hh] at this
    linarith [hp.mesh_le]
  have toN : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℕ, p.h * n ≤ t ↔ n ≤ ⌊t / p.h⌋₊ := fun {t} ht n => by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hh, mul_comm]
  have L1 : p.h * L ≤ R := (toN hR0.le L).2 hL.le
  have c1 : p.h * c ≤ C * p.ρ := (toN (by positivity) c).2 hc.le
  have cL : ∀ {m n : ℕ}, p.h * m ≤ p.h * n → m ≤ n := fun {m n} h => by
    exact_mod_cast le_of_mul_le_mul_left h hh
  have hΛ0 : 0 < Λ := by
    rw [hΛ, Nat.ceil_pos]; positivity
  have n1 : 50 * c ≤ Λ := cL (by push_cast; linarith)
  have n2 : 8 * Λ ≤ L := by
    rw [hL]; exact (toN hR0.le _).1 (by push_cast; linarith)
  have n3 : 50 * L ≤ N := cL (by push_cast; linarith)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * L / Λ + 1 := ⟨_, rfl⟩
  have n4 : Λ * n ≤ 3 * L := by
    have := Nat.mul_div_le (2 * L) Λ
    rw [hn, mul_add, mul_one]
    omega
  have n5 : 2 * L < Λ * n := by
    have := Nat.lt_mul_div_succ (2 * L) hΛ0
    rwa [hn]
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_add_left 1 _
  have dR : ∀ x, sdist p.h x y ≤ R ↔ torusDist x y ≤ L := fun x => by
    rw [hL]; exact toN hR0.le _
  have dC : ∀ l, ∀ x ∈ p.cell l, ∀ x' ∈ p.cell l, torusDist x x' ≤ c := fun l x hx x' hx' => by
    rw [hc]; exact (toN (by positivity) _).1 (entry_diam hh (hp.box l) hx hx')
  have dK : ∀ x, torusDist x y ≤ 4 * L → sdist p.h x y ≤ 25 * C * R := fun x hx => by
    have : (torusDist x y : ℝ) ≤ 4 * L := by exact_mod_cast hx
    rw [sdist]
    nlinarith
  -- the lattice
  set I : Finset (ℤ × ℤ) := (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).erase (0, 0)
    with hI
  have small : ∀ s : ℤ, -(n : ℤ) ≤ s → s ≤ n → ((Λ : ℤ) * s).natAbs ≤ 3 * L := fun s h1 h2 => by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left Λ (by omega : s.natAbs ≤ n)).trans n4
  have memI : ∀ i, i ∈ I ↔ i ≠ (0, 0) ∧ (-(n : ℤ) ≤ i.1 ∧ i.1 ≤ n) ∧ -(n : ℤ) ≤ i.2 ∧ i.2 ≤ n :=
    fun i => by rw [hI, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  set P : ℤ × ℤ → Site N := fun i =>
    y + ((((Λ : ℤ) * i.1 : ℤ) : ZMod N), (((Λ : ℤ) * i.2 : ℤ) : ZMod N)) with hP
  have distP : ∀ (a i : ℤ × ℤ), a.1.natAbs ≤ 13 * L → a.2.natAbs ≤ 13 * L → i ∈ I →
      torusDist (y + ((a.1 : ZMod N), (a.2 : ZMod N))) (P i) =
        max (a.1 - Λ * i.1).natAbs (a.2 - Λ * i.2).natAbs := fun a i h1 h2 hi => by
    obtain ⟨-, ⟨i1, i2⟩, i3, i4⟩ := (memI i).1 hi
    have a1 := small _ i1 i2
    have a2 := small _ i3 i4
    exact entry_shift y a ((Λ : ℤ) * i.1, (Λ : ℤ) * i.2) (by dsimp only; omega)
      (by dsimp only; omega)
  have mulΛ : ∀ s : ℤ, s ≠ 0 → Λ ≤ ((Λ : ℤ) * s).natAbs := fun s hs => by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right Λ (Int.natAbs_pos.2 hs)
  have distPy : ∀ i ∈ I, Λ ≤ torusDist (P i) y ∧ torusDist (P i) y ≤ 3 * L := fun i hi => by
    obtain ⟨i0, ⟨i1, i2⟩, i3, i4⟩ := (memI i).1 hi
    have a1 := small _ i1 i2
    have a2 := small _ i3 i4
    have e := distP (0, 0) i (by simp) (by simp) hi
    have e0 : y + (((0 : ℤ) : ZMod N), ((0 : ℤ) : ZMod N)) = y := by ext <;> simp
    dsimp only at e
    rw [e0, zero_sub, zero_sub, Int.natAbs_neg, Int.natAbs_neg] at e
    rw [entry_comm, e]
    refine ⟨?_, by omega⟩
    by_cases h1 : i.1 = 0
    · have h2 : i.2 ≠ 0 := fun h2 => i0 (Prod.ext h1 h2)
      exact (mulΛ _ h2).trans (le_max_right _ _)
    · exact (mulΛ _ h1).trans (le_max_left _ _)
  have distPP : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Λ ≤ torusDist (P i) (P j) := fun i hi j hj hij => by
    obtain ⟨-, ⟨i1, i2⟩, i3, i4⟩ := (memI i).1 hi
    have a1 := small _ i1 i2
    have a2 := small _ i3 i4
    have e := distP ((Λ : ℤ) * i.1, (Λ : ℤ) * i.2) j (by dsimp only; omega)
      (by dsimp only; omega) hj
    rw [show P i = y + ((((Λ : ℤ) * i.1 : ℤ) : ZMod N), (((Λ : ℤ) * i.2 : ℤ) : ZMod N)) from rfl,
      e]
    dsimp only
    rw [← mul_sub, ← mul_sub]
    by_cases h1 : i.1 = j.1
    · have h2 : i.2 ≠ j.2 := fun h2 => hij (Prod.ext h1 h2)
      exact (mulΛ _ (sub_ne_zero.2 h2)).trans (le_max_right _ _)
    · exact (mulΛ _ (sub_ne_zero.2 h1)).trans (le_max_left _ _)
  have cell : ∀ i ∈ I, ∃ l ∈ T, P i ∈ p.cell l := fun i hi =>
    hreg _ (dK _ ((distPy i hi).2.trans (by omega)))
  have hIne : I.Nonempty := ⟨(1, 0), (memI _).2 ⟨by simp, by simp; omega, by simp⟩⟩
  have : Nonempty κ := by
    obtain ⟨i, hi⟩ := hIne
    exact ⟨(cell i hi).choose⟩
  choose! lam lamT lamP using cell
  have inj : Set.InjOn lam (I : Set (ℤ × ℤ)) := fun i hi j hj h => by
    by_contra hij
    have a := distPP i hi j hj hij
    have hj' := lamP j hj
    rw [← h] at hj'
    have b := dC _ _ (lamP i hi) _ hj'
    omega
  set mu : κ → ℤ × ℤ := Function.invFunOn lam I with hmu
  have mulam : ∀ i ∈ I, mu (lam i) = i := fun i hi => inj.leftInvOn_invFunOn hi
  set K : Finset κ := I.image lam with hK
  have memK : ∀ l ∈ K, ∃ i ∈ I, lam i = l := fun l hl => Finset.mem_image.1 hl
  have r2 : 2 * (2 * Λ) < N := by omega
  set t : κ → Finset (Site N) := fun l =>
    latBox ((P (mu l)).1 - ((2 * Λ : ℕ) : ZMod N), (P (mu l)).2 - ((2 * Λ : ℕ) : ZMod N))
      (2 * (2 * Λ) + 1) (2 * (2 * Λ) + 1) with ht
  have memt : ∀ i ∈ I, ∀ x, x ∈ t (lam i) ↔ torusDist x (P i) ≤ 2 * Λ := fun i hi x => by
    simp only [ht, mulam i hi]
    exact entry_mem_sq (P i) x _
  set Q : Finset (Site N) := Finset.univ.filter fun x =>
    ∃ l ∈ T, x ∈ p.cell l ∧ ∃ x' ∈ p.cell l, torusDist x' y ≤ L with hQ
  have memQ : ∀ x, x ∈ Q ↔ ∃ l ∈ T, x ∈ p.cell l ∧ ∃ x' ∈ p.cell l, torusDist x' y ≤ L :=
    fun x => by rw [hQ, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]
  have Qd : ∀ x ∈ Q, torusDist x y ≤ L + c := fun x hx => by
    obtain ⟨l, -, h1, x', h2, h3⟩ := (memQ x).1 hx
    have := dC l x h1 x' h2
    have := entry_tri x x' y
    omega
  have rL : (Λ : ℝ) * p.h ≤ p.h * L := by
    have : (Λ : ℝ) ≤ L := by exact_mod_cast (show Λ ≤ L by omega)
    nlinarith
  refine ⟨Q, K, ?_, ?_, ⟨?_, ?_, ?_, ?_, ⟨⟨t, ?_, ?_, ?_⟩, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := memK l hl
    exact lamT i hi
  · -- the number of absorbers
    have k1 : K.card ≤ (2 * n + 1) ^ 2 := by
      refine Finset.card_image_le.trans ((Finset.card_le_card (Finset.erase_subset _ _)).trans ?_)
      rw [Finset.card_product, Int.card_Icc, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have k2 : (n : ℝ) ≤ R / b + 1 := by
      have : ((2 * L / Λ : ℕ) : ℝ) ≤ R / b := by
        refine Nat.cast_div_le.trans ?_
        rw [div_le_div_iff₀ (by exact_mod_cast hΛ0) hb]
        push_cast
        refine le_of_mul_le_mul_left ?_ hh
        nlinarith
      rw [hn]; push_cast; linarith
    have k3 : 25 ≤ R / b := by rw [le_div_iff₀ hb]; linarith
    calc (K.card : ℝ) ≤ (2 * n + 1) ^ 2 := by exact_mod_cast k1
      _ ≤ (5 * (R / b)) ^ 2 := by gcongr; linarith
      _ = 25 * 1 * (R / b) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · exact entry_patch_mono hC0 (by linarith) le_rfl hp
  · exact ⟨by linarith, by linarith, hR⟩
  · -- the square
    have r3 : 2 * (2 * L) < N := by omega
    refine ⟨_, entry_sq_box y r3 ?_ ?_, fun x hx => (entry_mem_sq y x _).2 ?_⟩
    · have : R / p.h < L + 1 := by rw [hL]; exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hh] at this
      have h1 : R / (25 * C) ≤ R := div_le_self hR0.le (by linarith)
      have : (0 : ℝ) ≤ p.h * L := by positivity
      push_cast
      linarith
    · have := hp.mesh_le
      push_cast
      linarith
    · have := Qd x hx
      omega
  · linarith
  · -- the tiles
    intro l hl
    obtain ⟨i, hi, rfl⟩ := memK l hl
    refine ⟨entry_sq_box (P (mu (lam i))) r2 ?_ ?_, fun x hx => (memt i hi x).2 ?_⟩
    · have h1 : b / (25 * C) ≤ b := div_le_self hb.le (by linarith)
      push_cast
      linarith
    · have := hp.mesh_le
      push_cast
      linarith
    · have := dC _ x hx _ (lamP i hi)
      omega
  · -- the tiles cover the domain
    intro x hx
    obtain ⟨a, ha, hd⟩ := entry_coord x y
    have hx' := Qd x hx
    have near : ∀ s : ℤ, s.natAbs ≤ L + c → ∃ i : ℤ, (-(n : ℤ) ≤ i ∧ i ≤ n) ∧
        2 * (s - Λ * i).natAbs ≤ Λ + 1 := fun s hs => by
      have hΛz : (0 : ℤ) < Λ := by exact_mod_cast hΛ0
      have e1 := Int.mul_ediv_self_le (x := s + Λ / 2) hΛz.ne'
      have e2 := Int.lt_mul_ediv_self_add (x := s + Λ / 2) hΛz
      set i := (s + Λ / 2) / (Λ : ℤ)
      refine ⟨i, ?_, by omega⟩
      have e3 : (Λ : ℤ) * i < Λ * n := by
        have : 2 * (L : ℤ) < Λ * n := by exact_mod_cast n5
        omega
      have e4 : (Λ : ℤ) * (-n) < Λ * i := by
        have : 2 * (L : ℤ) < Λ * n := by exact_mod_cast n5
        rw [mul_neg]
        omega
      have := lt_of_mul_lt_mul_left e3 hΛz.le
      have := lt_of_mul_lt_mul_left e4 hΛz.le
      omega
    obtain ⟨i₁, r1, s1⟩ := near a.1 (by omega)
    obtain ⟨i₂, r2', s2⟩ := near a.2 (by omega)
    have fin : ∀ i ∈ I, (a.1 - Λ * i.1).natAbs ≤ 2 * Λ → (a.2 - Λ * i.2).natAbs ≤ 2 * Λ →
        ∃ l ∈ K, x ∈ t l := fun i hi h1 h2 => by
      refine ⟨lam i, Finset.mem_image_of_mem lam hi, (memt i hi x).2 ?_⟩
      rw [ha, distP a i (by omega) (by omega) hi]
      exact max_le h1 h2
    by_cases h0 : (i₁, i₂) = ((0 : ℤ), (0 : ℤ))
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h0
      rw [e1, mul_zero] at s1
      rw [e2, mul_zero] at s2
      exact fin (1, 0) ((memI _).2 ⟨by simp, by simp; omega, by simp⟩)
        (by dsimp only; rw [mul_one]; omega) (by dsimp only; rw [mul_zero]; omega)
    · exact fin (i₁, i₂) ((memI _).2 ⟨h0, r1, r2'⟩) (by dsimp only; omega) (by dsimp only; omega)
  · -- the overlap
    intro x
    obtain ⟨a, ha, hd⟩ := entry_coord x y
    set J : Finset (ℤ × ℤ) := Finset.Icc (a.1 / Λ - 2) (a.1 / Λ + 2) ×ˢ
      Finset.Icc (a.2 / Λ - 2) (a.2 / Λ + 2) with hJ
    have cJ : J.card = 25 := by
      rw [hJ, Finset.card_product, Int.card_Icc, Int.card_Icc]
      have : ∀ m : ℤ, (m + 2 + 1 - (m - 2)).toNat = 5 := fun m => by omega
      rw [this, this]
    have sub : (K.filter fun l => x ∈ t l) ⊆ J.image lam := by
      intro l hl
      obtain ⟨hl, hx⟩ := Finset.mem_filter.1 hl
      obtain ⟨i, hi, rfl⟩ := memK l hl
      refine Finset.mem_image_of_mem lam ?_
      rw [memt i hi] at hx
      have h1 := entry_tri x (P i) y
      have h2 := (distPy i hi).2
      have h3 := distP a i (by omega) (by omega) hi
      rw [ha, h3] at hx
      have one : ∀ s j : ℤ, (s - Λ * j).natAbs ≤ 2 * Λ → j ∈ Finset.Icc (s / Λ - 2) (s / Λ + 2) :=
        fun s j hs => by
          have hΛz : (0 : ℤ) < Λ := by exact_mod_cast hΛ0
          have e1 := Int.mul_ediv_self_le (x := s) hΛz.ne'
          have e2 := Int.lt_mul_ediv_self_add (x := s) hΛz
          have e3 : (Λ : ℤ) * (s / Λ - 2) ≤ Λ * j := by rw [mul_sub]; omega
          have e4 : (Λ : ℤ) * j < Λ * (s / Λ + 3) := by rw [mul_add]; omega
          have := le_of_mul_le_mul_left e3 hΛz
          have := lt_of_mul_lt_mul_left e4 hΛz.le
          rw [Finset.mem_Icc]
          omega
      exact Finset.mem_product.2 ⟨one _ _ ((le_max_left _ _).trans hx),
        one _ _ ((le_max_right _ _).trans hx)⟩
    have := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [cJ] at this
    rw [Finset.sum_boole]
    have : ((K.filter fun l => x ∈ t l).card : ℝ) ≤ 25 := by exact_mod_cast this
    linarith
  · -- complete cells
    intro l
    by_cases h0 : ∃ x ∈ p.cell l, x ∈ Q
    · obtain ⟨x, hx, hxQ⟩ := h0
      obtain ⟨m, hm, h1, h2⟩ := (memQ x).1 hxQ
      have : m = l := by
        by_contra hml
        exact Finset.disjoint_left.1 (hp.disj m l hml) h1 hx
      subst this
      exact Or.inl fun x' hx' => (memQ x').2 ⟨m, hm, hx', h2⟩
    · push Not at h0
      exact Or.inr (Finset.disjoint_left.2 h0)
  · intro x hx
    obtain ⟨l, hl, hxl⟩ := hreg x (hx.trans (by nlinarith))
    exact (memQ x).2 ⟨l, hl, hxl, x, hxl, (dR x).1 hx⟩
  · intro x hx
    obtain ⟨l, hl, hxl, -⟩ := (memQ x).1 hx
    exact ⟨dK x ((Qd x hx).trans (by omega)), l, hl, hxl⟩
  · intro l hl x hx
    obtain ⟨i, hi, rfl⟩ := memK l hl
    have h1 := dC _ x hx _ (lamP i hi)
    have h2 := distPy i hi
    have h3 := entry_tri x (P i) y
    have h4 := entry_tri (P i) x y
    rw [entry_comm (P i) x] at h4
    refine ⟨?_, dK x (by omega)⟩
    have h5 : (Λ : ℝ) ≤ 2 * torusDist x y := by exact_mod_cast (show Λ ≤ 2 * torusDist x y by omega)
    rw [sdist]
    nlinarith


/-! ### Cutoffs -/

section Cut

variable {N : ℕ} [NeZero N]

/-- The number of sites within distance `r`. -/
private lemma entry_count (y : Site N) (r : ℕ) {c : ℝ} (hc : 0 ≤ c) {F : Site N → ℝ}
    (hF : ∀ x, F x ≤ if torusDist x y ≤ r then c else 0) : ∑ x, F x ≤ c * (2 * r + 1) ^ 2 := by
  have hcard : (Finset.univ.filter fun x : Site N => torusDist x y ≤ r).card ≤
      (2 * r + 1) ^ 2 := by
    have hsub : (Finset.univ.filter fun x : Site N => torusDist x y ≤ r) ⊆
        (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
          fun t => (y.1 + (t.1 : ZMod N), y.2 + (t.2 : ZMod N)) := by
      intro x hx
      rw [Finset.mem_filter, entry_dist] at hx
      rw [Finset.mem_image]
      refine ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega
      · simp
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    rw [Finset.card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  refine (Finset.sum_le_sum fun x _ => hF x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hc

private lemma entry_sq_add (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

/-- The gradient on an annulus of a function which is harmonic there, by the cutoff test of §49.4
[sub:readings-4]. -/
private lemma entry_annulus {m : ℕ} (y : Site N) (hm : 8 ≤ m)
    (g : Site N → ℝ) (hg : ∀ x, m / 8 / 2 < torusDist x y → torusDist x y ≤ m → latLap 1 g x = 0)
    {C₀ : ℝ} (hC₀ : ∀ z, m / 8 / 2 ≤ torusDist z y → torusDist z y ≤ m + 1 → |g z| ≤ C₀) :
    ∑ z, (if m / 8 ≤ torusDist z y ∧ torusDist z y ≤ m / 2 + 1 then
      (g (z + (1, 0)) - g z) ^ 2 + (g (z + (0, 1)) - g z) ^ 2 else 0) ≤ 5248 * C₀ ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = m / 8 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = m / 2 := ⟨_, rfl⟩
  rw [← hk, ← hq]
  rw [← hk] at hC₀
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hqR : 2 * (q : ℝ) ≤ m := by exact_mod_cast (show 2 * q ≤ m by omega)
  set a : ℕ := k / 2 with ha
  have haR : 2 * (a : ℝ) ≤ k := by exact_mod_cast (show 2 * a ≤ k by omega)
  set s : ℝ := (k : ℝ) - a with hs
  set t : ℝ := (m : ℝ) - q - 1 with ht
  have hs0 : 0 < s := by linarith
  have hsk : (k : ℝ) ≤ 2 * s := by linarith
  have ht3 : 3 * (m : ℝ) ≤ 8 * t := by linarith
  have ht0 : 0 < t := by linarith
  set cl : ℝ → ℝ := fun u => max 0 (min 1 u) with hcl
  have cl01 : ∀ u, 0 ≤ cl u ∧ cl u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cl0 : ∀ u, u ≤ 0 → cl u = 0 := fun u hu =>
    max_eq_left ((min_le_right _ _).trans hu)
  have cl1 : ∀ u, 1 ≤ u → cl u = 1 := fun u hu => by
    simp only [hcl, min_eq_left hu, max_eq_right zero_le_one]
  have cllip : ∀ u v, |cl u - cl v| ≤ |u - v| := fun u v => by
    simp only [hcl]
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  set α : ℕ → ℝ := fun n => cl (((n : ℝ) - a) / s) with hα
  set β : ℕ → ℝ := fun n => cl (((m : ℝ) - n) / t) with hβ
  have α0 : ∀ n, n ≤ a → α n = 0 := fun n hn => by
    refine cl0 _ (div_nonpos_of_nonpos_of_nonneg ?_ hs0.le)
    have : (n : ℝ) ≤ a := by exact_mod_cast hn
    linarith
  have α1 : ∀ n, k ≤ n → α n = 1 := fun n hn => by
    refine cl1 _ ?_
    have : (k : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ hs0]
    linarith
  have β0 : ∀ n, m ≤ n → β n = 0 := fun n hn => by
    refine cl0 _ (div_nonpos_of_nonpos_of_nonneg ?_ ht0.le)
    have : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have β1 : ∀ n, n ≤ q + 1 → β n = 1 := fun n hn => by
    refine cl1 _ ?_
    have : (n : ℝ) ≤ q + 1 := by exact_mod_cast hn
    rw [le_div_iff₀ ht0]
    linarith
  set χ : Site N → ℝ := fun x => α (torusDist x y) * β (torusDist x y) with hχ
  have χ1 : ∀ x, k ≤ torusDist x y → torusDist x y ≤ q + 1 → χ x = 1 := fun x h1 h2 => by
    simp only [hχ, α1 _ h1, β1 _ h2, mul_one]
  have hf : ∀ x, χ x ≠ 0 → latLap 1 g x = 0 := by
    intro x hx
    have h1 : a < torusDist x y := by
      by_contra h
      exact hx (by simp only [hχ, α0 _ (not_lt.1 h), zero_mul])
    have h2 : torusDist x y < m := by
      by_contra h
      exact hx (by simp only [hχ, β0 _ (not_lt.1 h), mul_zero])
    exact hg x (by omega) h2.le
  set A : ℝ := 4 * C₀ ^ 2 / s ^ 2 with hA
  set B : ℝ := 4 * C₀ ^ 2 / t ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set R : Site N → ℝ := fun x => (if torusDist x y ≤ k + 1 then A else 0) +
    if torusDist x y ≤ m + 1 then B else 0 with hR
  have hR0 : ∀ x, 0 ≤ R x := fun x => by
    simp only [hR]
    exact add_nonneg (by split_ifs <;> [exact hA0; exact le_rfl])
      (by split_ifs <;> [exact hB0; exact le_rfl])
  have bond : ∀ x v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) →
      (χ (x + v) - χ x) ^ 2 * (g x ^ 2 + g (x + v) ^ 2) ≤ R x := by
    intro x v hv
    have st := entry_step x y hv
    by_cases heq : χ (x + v) = χ x
    · rw [heq, sub_self, zero_pow two_ne_zero, zero_mul]
      exact hR0 x
    set n := torusDist x y with hn
    set n' := torusDist (x + v) y with hn'
    have hχx : χ x = α n * β n := rfl
    have hχv : χ (x + v) = α n' * β n' := rfl
    have far : a ≤ n ∧ a ≤ n' := by
      by_contra h
      have h1 : n ≤ a := by omega
      have h2 : n' ≤ a := by omega
      exact heq (by rw [hχx, hχv, α0 _ h1, α0 _ h2, zero_mul, zero_mul])
    have close : n ≤ m ∧ n' ≤ m := by
      by_contra h
      have h1 : m ≤ n := by omega
      have h2 : m ≤ n' := by omega
      exact heq (by rw [hχx, hχv, β0 _ h1, β0 _ h2, mul_zero, mul_zero])
    have gsq : ∀ z : Site N, a ≤ torusDist z y → torusDist z y ≤ m → g z ^ 2 ≤ C₀ ^ 2 :=
      fun z hz hz' => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ z hz (hz'.trans (Nat.le_succ m))) 2
    have gx := gsq x far.1 close.1
    have gv := gsq (x + v) far.2 close.2
    have hdist : |(n' : ℝ) - n| ≤ 1 := by
      have h1 : (n' : ℝ) ≤ n + 1 := by exact_mod_cast st.1
      have h2 : (n : ℝ) ≤ n' + 1 := by exact_mod_cast st.2
      rw [abs_le]
      constructor <;> linarith
    have da : (α n' - α n) ^ 2 ≤ if n ≤ k + 1 then 1 / s ^ 2 else 0 := by
      split_ifs with h
      · have h1 : |α n' - α n| ≤ 1 / s := by
          refine (cllip _ _).trans ?_
          rw [← sub_div, abs_div, abs_of_pos hs0, sub_sub_sub_cancel_right]
          exact div_le_div_of_nonneg_right hdist hs0.le
        rw [← sq_abs, ← one_pow 2, ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · rw [α1 n (by omega), α1 n' (by omega), sub_self, zero_pow two_ne_zero]
    have db : (β n' - β n) ^ 2 ≤ if n ≤ m + 1 then 1 / t ^ 2 else 0 := by
      split_ifs with h
      · have h1 : |β n' - β n| ≤ 1 / t := by
          refine (cllip _ _).trans ?_
          rw [← sub_div, abs_div, abs_of_pos ht0, sub_sub_sub_cancel_left, abs_sub_comm]
          exact div_le_div_of_nonneg_right hdist ht0.le
        rw [← sq_abs, ← one_pow 2, ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · rw [β0 n (by omega), β0 n' (by omega), sub_self, zero_pow two_ne_zero]
    have dχ : (χ (x + v) - χ x) ^ 2 ≤ 2 * (α n' - α n) ^ 2 + 2 * (β n' - β n) ^ 2 := by
      have e : χ (x + v) - χ x = α n' * (β n' - β n) + β n * (α n' - α n) := by
        rw [hχv, hχx]; ring
      have h1 : α n' ^ 2 ≤ 1 := pow_le_one₀ (cl01 _).1 (cl01 _).2
      have h2 : β n ^ 2 ≤ 1 := pow_le_one₀ (cl01 _).1 (cl01 _).2
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (β n' - β n))
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (α n' - α n))
      rw [e]
      refine (entry_sq_add _ _).trans ?_
      rw [mul_pow, mul_pow]
      linarith only [h3, h4]
    have dχ' : (χ (x + v) - χ x) ^ 2 ≤ 2 * (if n ≤ k + 1 then 1 / s ^ 2 else 0) +
        2 * (if n ≤ m + 1 then 1 / t ^ 2 else 0) := by
      linarith
    have gg : g x ^ 2 + g (x + v) ^ 2 ≤ 2 * C₀ ^ 2 := by linarith
    refine (mul_le_mul dχ' gg (by positivity) ((sq_nonneg _).trans dχ')).trans (le_of_eq ?_)
    simp only [hR, hA, hB, ← hn]
    split_ifs <;> ring
  have hc := harmonic_cutoff hf
  have h1 : ∑ x, (if k ≤ torusDist x y ∧ torusDist x y ≤ q + 1 then
        (g (x + (1, 0)) - g x) ^ 2 + (g (x + (0, 1)) - g x) ^ 2 else 0) ≤
      ∑ x, ((χ x ^ 2 + χ (x + (1, 0)) ^ 2) * (g (x + (1, 0)) - g x) ^ 2 +
        (χ x ^ 2 + χ (x + (0, 1)) ^ 2) * (g (x + (0, 1)) - g x) ^ 2) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · rw [χ1 x h.1 h.2, one_pow]
      exact add_le_add
        (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
        (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
    · positivity
  have h2 : ∑ x, ((χ (x + (1, 0)) - χ x) ^ 2 * (g x ^ 2 + g (x + (1, 0)) ^ 2) +
        (χ (x + (0, 1)) - χ x) ^ 2 * (g x ^ 2 + g (x + (0, 1)) ^ 2)) ≤
      ∑ x, (R x + R x) :=
    Finset.sum_le_sum fun x _ => add_le_add (bond x _ (Or.inl rfl))
      (bond x _ (Or.inr (Or.inr (Or.inl rfl))))
  have h3 : ∑ x, R x ≤ A * (2 * (k + 1 : ℕ) + 1) ^ 2 + B * (2 * (m + 1 : ℕ) + 1) ^ 2 := by
    simp only [hR, Finset.sum_add_distrib]
    exact add_le_add (entry_count y (k + 1) hA0 fun _ => le_rfl)
      (entry_count y (m + 1) hB0 fun _ => le_rfl)
  have h4 : A * (2 * (k + 1 : ℕ) + 1) ^ 2 ≤ 400 * C₀ ^ 2 := by
    have e1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 100 * s ^ 2 := by
      have : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 10 * s := by push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left e1 hA0).trans_eq ?_
    rw [hA]; field_simp; ring
  have h5 : B * (2 * (m + 1 : ℕ) + 1) ^ 2 ≤ 256 * C₀ ^ 2 := by
    have e1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 64 * t ^ 2 := by
      have : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ 8 * t := by push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left e1 hB0).trans_eq ?_
    rw [hB]; field_simp; ring
  have h6 : ∑ x, (R x + R x) = (∑ x, R x) + ∑ x, R x := Finset.sum_add_distrib
  rw [h6] at h2
  linarith

/-- A cutoff on the integers with bounded second differences: an interval averaged twice. -/
private lemma entry_prof (k : ℕ) (hk : 1 ≤ k) : ∃ φ : ℤ → ℝ, (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧
    (∀ t : ℤ, t.natAbs ≤ k + 1 → φ t = 1) ∧ (∀ t : ℤ, 3 * k ≤ t.natAbs → φ t = 0) ∧
    (∀ t, |φ (t + 1) - φ t| ≤ 1 / (k : ℝ)) ∧
    ∀ t, |φ (t + 1) - 2 * φ t + φ (t - 1)| ≤ 2 / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set I : ℤ → ℝ := fun s => if s.natAbs ≤ 2 * k then 1 else 0 with hI
  have I01 : ∀ s, 0 ≤ I s ∧ I s ≤ 1 := fun s => by
    simp only [hI]; split_ifs <;> norm_num
  set S : ℤ → ℝ := fun t => ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, I (t + i - j) with hS
  set D : ℤ → ℝ := fun t => ∑ j ∈ Finset.range k, (I (t + k - j) - I (t - j)) with hD
  have hcount : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (1 : ℝ) = (k : ℝ) ^ 2 := by
    simp [sq]
  have h1 : ∀ t, S (t + 1) - S t = D t := by
    intro t
    simp only [hS, hD]
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Finset.sum_range_sub (fun i : ℕ => I (t + i - j)) k
    simp only [Nat.cast_zero, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm (i : ℤ), ← add_assoc]
  have h2 : ∀ t, D t - D (t - 1) = I (t + k) - 2 * I t + I (t - k) := by
    intro t
    have a := Finset.sum_range_sub' (fun j : ℕ => I (t + k - j)) k
    have b := Finset.sum_range_sub' (fun j : ℕ => I (t - j)) k
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at a b
    have e : D t - D (t - 1) =
        (∑ j ∈ Finset.range k, (I (t + k - j) - I (t + k - (j + 1)))) -
          ∑ j ∈ Finset.range k, (I (t - j) - I (t - (j + 1))) := by
      simp only [hD]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : t - 1 + (k : ℤ) - j = t + k - (j + 1) := by ring
      have e2 : t - 1 - (j : ℤ) = t - (j + 1) := by ring
      rw [e1, e2]
      ring
    rw [e, a, b]
    ring
  refine ⟨fun t => S t / (k : ℝ) ^ 2, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t => ?_, fun t => ?_⟩
  all_goals dsimp only
  · have a : 0 ≤ S t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (I01 _).1
    have b : S t ≤ (k : ℝ) ^ 2 := by
      rw [← hcount]
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (I01 _).2
    exact ⟨div_nonneg a hk2.le, div_le_one_of_le₀ b hk2.le⟩
  · have : S t = (k : ℝ) ^ 2 := by
      rw [← hcount]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      exact ite_eq_left (by omega)
    rw [this, div_self hk2.ne']
  · have : S t = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      exact ite_eq_right (by omega)
    rw [this, zero_div]
  · have a : |D t| ≤ k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ j ∈ Finset.range k, (1 : ℝ) = k := by simp
      refine le_of_le_of_eq (Finset.sum_le_sum fun j _ => ?_) this
      rw [abs_le]
      constructor <;> linarith [(I01 (t + k - j)).1, (I01 (t + k - j)).2, (I01 (t - j)).1,
        (I01 (t - j)).2]
    rw [← sub_div, h1, abs_div, abs_of_pos hk2, div_le_div_iff₀ hk2 hk0, one_mul, sq]
    exact mul_le_mul_of_nonneg_right a hk0.le
  · have e : S (t + 1) / (k : ℝ) ^ 2 - 2 * (S t / (k : ℝ) ^ 2) + S (t - 1) / (k : ℝ) ^ 2 =
        (D t - D (t - 1)) / (k : ℝ) ^ 2 := by
      rw [← h1 t, ← h1 (t - 1), sub_add_cancel]
      ring
    rw [e, h2, abs_div, abs_of_pos hk2]
    refine div_le_div_of_nonneg_right ?_ hk2.le
    rw [abs_le]
    constructor <;> linarith [(I01 (t + k)).1, (I01 (t + k)).2, (I01 t).1, (I01 t).2,
      (I01 (t - k)).1, (I01 (t - k)).2]

/-- The one-variable cutoff on the cycle. -/
private lemma entry_bump (N : ℕ) [NeZero N] (k : ℕ) (hk : 1 ≤ k) (hN : 8 * k ≤ N) :
    ∃ ψ : ZMod N → ℝ, (∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) ∧
      (∀ a : ZMod N, a.valMinAbs.natAbs ≤ k + 1 → ψ a = 1) ∧
      (∀ a : ZMod N, 3 * k ≤ a.valMinAbs.natAbs → ψ a = 0) ∧
      (∀ a, |ψ (a + 1) - ψ a| ≤ 1 / (k : ℝ)) ∧
      ∀ a, |ψ (a + 1) - 2 * ψ a + ψ (a - 1)| ≤ 2 / (k : ℝ) ^ 2 := by
  obtain ⟨φ, h01, h1, h0, hd1, hd2⟩ := entry_prof k hk
  have wrap : ∀ (a : ZMod N) (s : ℤ), s.natAbs ≤ 1 →
      φ (a + (s : ZMod N)).valMinAbs = φ (a.valMinAbs + s) := by
    intro a s hs
    by_cases h : (a + (s : ZMod N)).valMinAbs = a.valMinAbs + s
    · rw [h]
    have hdvd : (N : ℤ) ∣ a.valMinAbs + s - (a + (s : ZMod N)).valMinAbs := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    have hge : N ≤ (a.valMinAbs + s - (a + (s : ZMod N)).valMinAbs).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 (Ne.symm h))) (Int.natCast_dvd.1 hdvd)
    have b1 := ZMod.natAbs_valMinAbs_le a
    have b2 := ZMod.natAbs_valMinAbs_le (a + (s : ZMod N))
    rw [h0 _ (by omega), h0 _ (by omega)]
  have up : ∀ a : ZMod N, φ (a + 1).valMinAbs = φ (a.valMinAbs + 1) := fun a => by
    simpa using wrap a 1 (by decide)
  have down : ∀ a : ZMod N, φ (a - 1).valMinAbs = φ (a.valMinAbs - 1) := fun a => by
    simpa [← sub_eq_add_neg] using wrap a (-1) (by decide)
  refine ⟨fun a => φ a.valMinAbs, fun a => h01 _, fun a ha => h1 _ ha, fun a ha => h0 _ ha,
    fun a => ?_, fun a => ?_⟩
  · simp only [up]; exact hd1 _
  · simp only [up, down]; exact hd2 _

/-- The square of the commutator at one site. -/
private lemma entry_commsq {κ p₁ p₂ p₃ p₄ r₁ r₂ r₃ r₄ u : ℝ}
    (h1 : |p₁| ≤ κ) (h2 : |p₂| ≤ κ) (h3 : |p₃| ≤ κ) (h4 : |p₄| ≤ κ)
    (hs : |p₁ + p₂ + p₃ + p₄| ≤ 4 * κ ^ 2) :
    (p₁ * (u + r₁) + p₂ * (u + r₂) + p₃ * (u + r₃) + p₄ * (u + r₄)) ^ 2 ≤
      8 * κ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2) + 32 * κ ^ 4 * u ^ 2 := by
  have sq : ∀ {p b : ℝ}, |p| ≤ b → p ^ 2 ≤ b ^ 2 := fun {p b} h => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  set X := p₁ * r₁ + p₂ * r₂ + p₃ * r₃ + p₄ * r₄ with hX
  set Y := p₁ + p₂ + p₃ + p₄ with hY
  have e : p₁ * (u + r₁) + p₂ * (u + r₂) + p₃ * (u + r₃) + p₄ * (u + r₄) = X + u * Y := by
    rw [hX, hY]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    ![p₁, p₂, p₃, p₄] ![r₁, r₂, r₃, r₄]
  simp only [Fin.sum_univ_four, Matrix.cons_val] at cs
  have hP : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 ≤ 4 * κ ^ 2 := by
    linarith [sq h1, sq h2, sq h3, sq h4]
  have hXsq : X ^ 2 ≤ 4 * κ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2) :=
    cs.trans (mul_le_mul_of_nonneg_right hP (by positivity))
  have hYsq : (u * Y) ^ 2 ≤ 16 * κ ^ 4 * u ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((sq hs).trans_eq (by ring)) (sq_nonneg _)
  rw [e]
  exact (entry_sq_add _ _).trans (by linarith only [hXsq, hYsq])

private lemma entry_len (u : Plane) :
    ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) ≤ latLen u ∧
      latLen u ≤ 2 * ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) := by
  have h1 : ∀ t : ℤ, (t : ℝ) ^ 2 = (t.natAbs : ℝ) ^ 2 := fun t => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [latLen, h1, h1]
  have a : (u.1.natAbs : ℝ) ≤ (max u.1.natAbs u.2.natAbs : ℕ) := by
    exact_mod_cast le_max_left _ _
  have b : (u.2.natAbs : ℝ) ≤ (max u.1.natAbs u.2.natAbs : ℕ) := by
    exact_mod_cast le_max_right _ _
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rcases max_choice u.1.natAbs u.2.natAbs with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [Real.sqrt_le_left (by positivity)]
    have c := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
    have d := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
    rw [mul_pow]
    linarith only [c, d, sq_nonneg ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ)]

/-- The cutoff about `y`: one up to the distance `k + 1`, zero from the distance `3 k` on, with
bounded first and second differences. -/
private lemma entry_cutoff {k : ℕ} (hk1 : 1 ≤ k) (hN : 8 * k ≤ N) (y : Site N) :
    ∃ χ : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, torusDist x y ≤ k + 1 → χ x = 1) ∧
      (∀ x, 3 * k ≤ torusDist x y → χ x = 0) ∧
      (∀ x, |χ (x + (1, 0)) - χ x| ≤ 1 / (k : ℝ) ∧ |χ (x - (1, 0)) - χ x| ≤ 1 / (k : ℝ) ∧
        |χ (x + (0, 1)) - χ x| ≤ 1 / (k : ℝ) ∧ |χ (x - (0, 1)) - χ x| ≤ 1 / (k : ℝ)) ∧
      ∀ x, |(χ (x + (1, 0)) - χ x) + (χ (x - (1, 0)) - χ x) + (χ (x + (0, 1)) - χ x) +
        (χ (x - (0, 1)) - χ x)| ≤ 4 * (1 / (k : ℝ)) ^ 2 := by
  obtain ⟨ψ, ψ01, ψ1, ψ0, ψd, ψdd⟩ := entry_bump N k hk1 hN
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  rw [← hκ] at ψd ⊢
  have hκ2 : 2 / (k : ℝ) ^ 2 = 2 * κ ^ 2 := by rw [hκ]; ring
  rw [hκ2] at ψdd
  obtain ⟨χ, hχ⟩ : ∃ χ : Site N → ℝ, χ = fun x => ψ (x.1 - y.1) * ψ (x.2 - y.2) := ⟨_, rfl⟩
  have c1 : ∀ (x : Site N), (x + (1, 0)).1 - y.1 = x.1 - y.1 + 1 ∧
      (x + (1, 0)).2 - y.2 = x.2 - y.2 := fun x => by
    constructor <;> simp [add_sub_right_comm]
  have c2 : ∀ (x : Site N), (x + (0, 1)).1 - y.1 = x.1 - y.1 ∧
      (x + (0, 1)).2 - y.2 = x.2 - y.2 + 1 := fun x => by
    constructor <;> simp [add_sub_right_comm]
  have c3 : ∀ (x : Site N), (x - (1, 0)).1 - y.1 = x.1 - y.1 - 1 ∧
      (x - (1, 0)).2 - y.2 = x.2 - y.2 := fun x => by
    constructor <;> simp [sub_right_comm _ _ y.1]
  have c4 : ∀ (x : Site N), (x - (0, 1)).1 - y.1 = x.1 - y.1 ∧
      (x - (0, 1)).2 - y.2 = x.2 - y.2 - 1 := fun x => by
    constructor <;> simp [sub_right_comm _ _ y.2]
  have χd1 : ∀ x, |χ (x + (1, 0)) - χ x| ≤ κ := by
    intro x
    simp only [hχ, (c1 x).1, (c1 x).2]
    rw [← sub_mul, abs_mul, abs_of_nonneg (ψ01 (x.2 - y.2)).1]
    exact (mul_le_mul (ψd _) (ψ01 _).2 (ψ01 _).1 hκ0).trans_eq (mul_one _)
  have χd2 : ∀ x, |χ (x + (0, 1)) - χ x| ≤ κ := by
    intro x
    simp only [hχ, (c2 x).1, (c2 x).2]
    rw [← mul_sub, abs_mul, abs_of_nonneg (ψ01 (x.1 - y.1)).1]
    exact (mul_le_mul (ψ01 _).2 (ψd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have χd3 : ∀ x, |χ (x - (1, 0)) - χ x| ≤ κ := fun x => by
    have := χd1 (x - (1, 0))
    rwa [sub_add_cancel, abs_sub_comm] at this
  have χd4 : ∀ x, |χ (x - (0, 1)) - χ x| ≤ κ := fun x => by
    have := χd2 (x - (0, 1))
    rwa [sub_add_cancel, abs_sub_comm] at this
  have χlap : ∀ x, |(χ (x + (1, 0)) - χ x) + (χ (x - (1, 0)) - χ x) +
      (χ (x + (0, 1)) - χ x) + (χ (x - (0, 1)) - χ x)| ≤ 4 * κ ^ 2 := by
    intro x
    have e : (χ (x + (1, 0)) - χ x) + (χ (x - (1, 0)) - χ x) + (χ (x + (0, 1)) - χ x) +
        (χ (x - (0, 1)) - χ x) =
        (ψ (x.1 - y.1 + 1) - 2 * ψ (x.1 - y.1) + ψ (x.1 - y.1 - 1)) * ψ (x.2 - y.2) +
          ψ (x.1 - y.1) *
            (ψ (x.2 - y.2 + 1) - 2 * ψ (x.2 - y.2) + ψ (x.2 - y.2 - 1)) := by
      simp only [hχ, (c1 x).1, (c1 x).2, (c2 x).1, (c2 x).2, (c3 x).1, (c3 x).2, (c4 x).1,
        (c4 x).2]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ψ01 (x.2 - y.2)).1,
      abs_of_nonneg (ψ01 (x.1 - y.1)).1]
    have a := (mul_le_mul (ψdd (x.1 - y.1)) (ψ01 (x.2 - y.2)).2 (ψ01 _).1
      (by positivity)).trans_eq (mul_one _)
    have b := (mul_le_mul (ψ01 (x.1 - y.1)).2 (ψdd (x.2 - y.2)) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    linarith
  refine ⟨χ, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x => ⟨χd1 x, χd3 x, χd2 x, χd4 x⟩, χlap⟩
  · simp only [hχ]
    exact ⟨mul_nonneg (ψ01 _).1 (ψ01 _).1,
      (mul_le_of_le_one_left (ψ01 _).1 (ψ01 _).2).trans (ψ01 _).2⟩
  · rw [entry_dist] at hx
    simp only [hχ]
    rw [ψ1 _ (by omega), ψ1 _ (by omega), mul_one]
  · rw [entry_dist] at hx
    simp only [hχ]
    rcases le_max_iff.1 hx with h | h
    · rw [ψ0 _ h, zero_mul]
    · rw [ψ0 _ h, mul_zero]

/-- The commutator of the Laplacian with unit mesh and the cutoff `χ`, applied to `g`. -/
def entry_T (χ g : Site N → ℝ) (x : Site N) : ℝ :=
  (χ (x + (1, 0)) - χ x) * g (x + (1, 0)) + (χ (x - (1, 0)) - χ x) * g (x - (1, 0)) +
    (χ (x + (0, 1)) - χ x) * g (x + (0, 1)) + (χ (x - (0, 1)) - χ x) * g (x - (0, 1))

omit [NeZero N] in
private lemma entry_lap (f : Site N → ℝ) (x : Site N) : latLap 1 f x =
    4 * f x - (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))) := by
  simp [latLap]

omit [NeZero N] in
private lemma entry_lap_cut (χ g : Site N → ℝ) (x : Site N) :
    latLap 1 (fun x => χ x * g x) x = χ x * latLap 1 g x - entry_T χ g x := by
  simp only [entry_lap, entry_T]
  ring

private lemma entry_T_supp {k : ℕ} {y : Site N} {χ : Site N → ℝ}
    (χ1 : ∀ x, torusDist x y ≤ k + 1 → χ x = 1) (χ0 : ∀ x, 3 * k ≤ torusDist x y → χ x = 0)
    (g : Site N → ℝ) (x : Site N) (hx : entry_T χ g x ≠ 0) :
    k + 1 ≤ torusDist x y ∧ torusDist x y ≤ 3 * k := by
  have s1 := entry_step x y (Or.inl rfl)
  have s2 := entry_step x y (Or.inr (Or.inl rfl))
  have s3 := entry_step x y (Or.inr (Or.inr (Or.inl rfl)))
  have s4 := entry_step x y (Or.inr (Or.inr (Or.inr rfl)))
  rw [← sub_eq_add_neg] at s2 s4
  constructor
  · by_contra hc
    refine hx ?_
    rw [entry_T, χ1 x (by omega), χ1 (x + (1, 0)) (by omega), χ1 (x - (1, 0)) (by omega),
      χ1 (x + (0, 1)) (by omega), χ1 (x - (0, 1)) (by omega)]
    ring
  · by_contra hc
    refine hx ?_
    rw [entry_T, χ0 x (by omega), χ0 (x + (1, 0)) (by omega), χ0 (x - (1, 0)) (by omega),
      χ0 (x + (0, 1)) (by omega), χ0 (x - (0, 1)) (by omega)]
    ring

/-- The second norm of the commutator, for a function which is harmonic and bounded on an
annulus. -/
private lemma entry_T_sq {k : ℕ} (hk : 1 ≤ k) {y : Site N} {χ : Site N → ℝ}
    (χ1 : ∀ x, torusDist x y ≤ k + 1 → χ x = 1) (χ0 : ∀ x, 3 * k ≤ torusDist x y → χ x = 0)
    (χd : ∀ x, |χ (x + (1, 0)) - χ x| ≤ 1 / (k : ℝ) ∧ |χ (x - (1, 0)) - χ x| ≤ 1 / (k : ℝ) ∧
        |χ (x + (0, 1)) - χ x| ≤ 1 / (k : ℝ) ∧ |χ (x - (0, 1)) - χ x| ≤ 1 / (k : ℝ))
    (χlap : ∀ x, |(χ (x + (1, 0)) - χ x) + (χ (x - (1, 0)) - χ x) + (χ (x + (0, 1)) - χ x) +
        (χ (x - (0, 1)) - χ x)| ≤ 4 * (1 / (k : ℝ)) ^ 2) {g : Site N → ℝ}
    (hg : ∀ x, k / 2 < torusDist x y → torusDist x y ≤ 8 * k → latLap 1 g x = 0) {M : ℝ}
    (hM : ∀ x, k / 2 ≤ torusDist x y → torusDist x y ≤ 8 * k + 1 → |g x| ≤ M) :
    ∑ x, entry_T χ g x ^ 2 ≤ 90000 * M ^ 2 / (k : ℝ) ^ 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  rw [← hκ] at χd χlap
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * k := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1 : (Site N → ℝ) → Site N → ℝ,
      d1 = fun u z => (u (z + (1, 0)) - u z) ^ 2 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2 : (Site N → ℝ) → Site N → ℝ,
      d2 = fun u z => (u (z + (0, 1)) - u z) ^ 2 := ⟨_, rfl⟩
  have d10 : ∀ u z, 0 ≤ d1 u z := fun u z => by rw [hd1]; exact sq_nonneg _
  have d20 : ∀ u z, 0 ≤ d2 u z := fun u z => by rw [hd2]; exact sq_nonneg _
  have hGA : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
      d1 g z + d2 g z else 0) ≤ 5248 * M ^ 2 := by
    have e1 : 8 * k / 8 = k := by omega
    have e2 : 8 * k / 2 = q := by omega
    have h1 := entry_annulus (m := 8 * k) y (by omega) g (fun x h1 h2 => hg x (by omega) h2)
      (C₀ := M) fun z h1 h2 => hM z (by omega) h2
    rw [e1, e2] at h1
    simp only [hd1, hd2]
    exact h1
  have hSA : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then g z ^ 2 else 0) ≤
      M ^ 2 * (2 * (q + 1 : ℕ) + 1) ^ 2 := by
    refine entry_count y (q + 1) (sq_nonneg M) fun x => ?_
    by_cases hx : torusDist x y ≤ q + 1
    · rw [ite_eq_left hx]
      split_ifs with h'
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x (by omega) (by omega)) 2
      · exact sq_nonneg M
    · rw [ite_eq_right hx, ite_eq_right fun h' => hx h'.2]
  obtain ⟨T, hTd⟩ : ∃ T : Site N → ℝ, T = entry_T χ g := ⟨_, rfl⟩
  have hTsupp : ∀ x, T x ≠ 0 → k + 1 ≤ torusDist x y ∧ torusDist x y ≤ 3 * k := fun x hx =>
    entry_T_supp χ1 χ0 g x (by rwa [hTd] at hx)
  rw [← hTd]
  have pt : ∀ x, T x ^ 2 ≤
      8 * κ ^ 2 * ((if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d1 g x else 0) +
        (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d1 g (x - (1, 0)) else 0) +
        (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d2 g x else 0) +
        (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d2 g (x - (0, 1)) else 0)) +
      32 * κ ^ 4 *
        (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then g x ^ 2 else 0) := by
    intro x
    by_cases hx : k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q
    swap
    · have h0 : T x = 0 := by
        by_contra h0
        have := hTsupp x h0
        omega
      simp only [ite_eq_right hx, h0]
      linarith
    simp only [ite_eq_left hx]
    have h1 := entry_commsq (κ := κ) (u := g x)
      (r₁ := g (x + (1, 0)) - g x) (r₂ := g (x - (1, 0)) - g x)
      (r₃ := g (x + (0, 1)) - g x) (r₄ := g (x - (0, 1)) - g x)
      (χd x).1 (χd x).2.1 (χd x).2.2.1 (χd x).2.2.2
      (by
        have := χlap x
        convert this using 2)
    simp only [add_sub_cancel] at h1
    have e2 : d1 g (x - (1, 0)) = (g (x - (1, 0)) - g x) ^ 2 := by
      simp only [hd1, sub_add_cancel]; ring
    have e4 : d2 g (x - (0, 1)) = (g (x - (0, 1)) - g x) ^ 2 := by
      simp only [hd2, sub_add_cancel]; ring
    rw [e2, e4]
    simp only [hd1, hd2, hTd, entry_T]
    exact h1
  have shift : ∀ (d : Site N → ℝ) (v : Site N), (∀ z, 0 ≤ d z) →
      (∀ x, k + 1 ≤ torusDist x y → torusDist x y ≤ q →
        k ≤ torusDist (x - v) y ∧ torusDist (x - v) y ≤ q + 1) →
      ∑ x, (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d (x - v) else 0) ≤
        ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d z else 0) := by
    intro d v hd0 hv
    rw [← Equiv.sum_comp (Equiv.subRight v)
      (fun z => if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d z else 0)]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Equiv.subRight_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hv x h1.1 h1.2) h2
    · exact hd0 _
    · exact le_rfl
  have mono : ∀ d : Site N → ℝ, (∀ z, 0 ≤ d z) →
      ∑ x, (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d x else 0) ≤
        ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d z else 0) := by
    intro d hd0
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (show k ≤ torusDist x y ∧ torusDist x y ≤ q + 1 by omega) h2
    · exact hd0 _
    · exact le_rfl
  have near : ∀ v : Site N, v = (1, 0) ∨ v = (0, 1) → ∀ x : Site N,
      k + 1 ≤ torusDist x y → torusDist x y ≤ q →
      k ≤ torusDist (x - v) y ∧ torusDist (x - v) y ≤ q + 1 := by
    intro v hv x h1 h2
    have st := entry_step x y (v := -v) (by
      rcases hv with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))])
    rw [← sub_eq_add_neg] at st
    omega
  have m1 := mono (d1 g) (d10 g)
  have m3 := mono (d2 g) (d20 g)
  have m2 := shift (d1 g) (1, 0) (d10 g) (near _ (Or.inl rfl))
  have m4 := shift (d2 g) (0, 1) (d20 g) (near _ (Or.inr rfl))
  have m5 := mono (fun z => g z ^ 2) (fun z => sq_nonneg _)
  have split : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
        d1 g z + d2 g z else 0) =
      (∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d1 g z else 0)) +
        ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d2 g z else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  have total := Finset.sum_le_sum (s := Finset.univ) fun x _ => pt x
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  have e4 : κ ^ 4 * (2 * ((q + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 121 * κ ^ 2 := by
    have a : κ * (2 * ((q + 1 : ℕ) : ℝ) + 1) ≤ 11 := by
      rw [hκ, one_div, inv_mul_le_iff₀ (by linarith), hq]
      push_cast
      linarith
    have b := pow_le_pow_left₀ (by positivity) a 2
    calc _ = κ ^ 2 * (κ * (2 * ((q + 1 : ℕ) : ℝ) + 1)) ^ 2 := by ring
      _ ≤ κ ^ 2 * 11 ^ 2 := mul_le_mul_of_nonneg_left b (sq_nonneg κ)
      _ = _ := by ring
  have f1 := mul_le_mul_of_nonneg_left hGA (show 0 ≤ 16 * κ ^ 2 by positivity)
  have f2 := mul_le_mul_of_nonneg_left hSA (show 0 ≤ 32 * κ ^ 4 by positivity)
  have f3 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 32 * M ^ 2 by positivity)
  have f4 : 90000 * M ^ 2 / (k : ℝ) ^ 2 = 90000 * M ^ 2 * κ ^ 2 := by rw [hκ]; ring
  rw [f4]
  have f5 : 0 ≤ κ ^ 2 * M ^ 2 := by positivity
  rw [split] at f1
  have g1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add m1 m2) m3) m4)
    (show 0 ≤ 8 * κ ^ 2 by positivity)
  have g2 := mul_le_mul_of_nonneg_left m5 (show 0 ≤ 32 * κ ^ 4 by positivity)
  linarith

end Cut

/-! ### The kernel -/

/-- The kernel against the logarithm of the distance, at every point. -/
private lemma entry_kernel_value : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ u : Plane,
    |latLog u - (2 * Real.pi)⁻¹ *
      Real.log (1 + ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ))| ≤ C₁ := by
  obtain ⟨c₀, C, hC, H⟩ := latLog_value
  have habs := abs_nonneg c₀
  refine ⟨|c₀| + C + 1, by linarith, fun u => ?_⟩
  by_cases hu : u = 0
  · subst hu
    simp only [(latLog_lap 0).1, Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, max_self,
      Nat.cast_zero, add_zero, Real.log_one, mul_zero, sub_zero, abs_zero]
    positivity
  have hκ0 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hκ1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have m1 : 1 ≤ max u.1.natAbs u.2.natAbs := by
    have : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (Prod.ext h.1 h.2)
    omega
  have hlen := entry_len u
  have m1' : (1 : ℝ) ≤ ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) := by exact_mod_cast m1
  set m : ℝ := ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ)
  have l1 : 1 ≤ latLen u := m1'.trans hlen.1
  have v := (H u hu).trans (div_le_self hC.le l1)
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by simp)]
  have a : Real.log (latLen u) ≤ Real.log (1 + m) + 1 := by
    refine (Real.log_le_log (by linarith) (hlen.2.trans (by linarith :
      2 * m ≤ 2 * (1 + m)))).trans ?_
    rw [Real.log_mul two_ne_zero (by linarith)]
    linarith
  have b : Real.log (1 + m) ≤ Real.log (latLen u) + 1 := by
    refine (Real.log_le_log (by linarith) (by linarith [hlen.1] :
      1 + m ≤ 2 * latLen u)).trans ?_
    rw [Real.log_mul two_ne_zero (by linarith)]
    linarith
  have d : |(2 * Real.pi)⁻¹ * (Real.log (latLen u) - Real.log (1 + m))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hκ0]
    exact (mul_le_mul hκ1 (abs_le.2 ⟨by linarith, by linarith⟩ :
      |Real.log (latLen u) - Real.log (1 + m)| ≤ 1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [show latLog u - (2 * Real.pi)⁻¹ * Real.log (1 + m) =
    (latLog u - ((2 * Real.pi)⁻¹ * Real.log (latLen u) + c₀)) +
      ((2 * Real.pi)⁻¹ * (Real.log (latLen u) - Real.log (1 + m)) + c₀) by ring]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((2 * Real.pi)⁻¹ * (Real.log (latLen u) - Real.log (1 + m))) c₀
  linarith

/-- The change of the kernel under a shift which is small against the distance. -/
private lemma entry_kernel_diff : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ u s : Plane,
    1 ≤ max u.1.natAbs u.2.natAbs →
    2 * max s.1.natAbs s.2.natAbs ≤ max u.1.natAbs u.2.natAbs →
    |latLog (u - s) - latLog u| ≤ C₂ * (((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) + 1) /
      ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) := by
  obtain ⟨c₀, C, hC, H⟩ := latLog_value
  refine ⟨3 * C + 4, by linarith, fun u s hu hs => ?_⟩
  have hκ0 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hκ1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hd : max u.1.natAbs u.2.natAbs ≤ 2 * max (u - s).1.natAbs (u - s).2.natAbs := by
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : u - s ≠ 0 := by
    intro h
    rw [h] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, max_self] at hd
    omega
  have a1 := entry_len u
  have a2 := entry_len (u - s)
  have a3 := entry_len s
  have hu' : (1 : ℝ) ≤ ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) := by exact_mod_cast hu
  have hd' : ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) ≤
      2 * ((max (u - s).1.natAbs (u - s).2.natAbs : ℕ) : ℝ) := by exact_mod_cast hd
  set m : ℝ := ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ)
  set m' : ℝ := ((max (u - s).1.natAbs (u - s).2.natAbs : ℕ) : ℝ)
  have hn0 : 0 ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
  set n : ℝ := ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ)
  have nrm : ∀ w : Plane, latLen w = ‖(w.1 : ℂ) + (w.2 : ℂ) * Complex.I‖ := fun w => by
    have := Complex.norm_add_mul_I (w.1 : ℝ) (w.2 : ℝ)
    rw [latLen, ← this]
    push_cast
    rfl
  have lip : |latLen (u - s) - latLen u| ≤ 2 * n := by
    refine le_trans ?_ a3.2
    rw [nrm, nrm, nrm]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [← norm_neg]
    refine congrArg _ ?_
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have L1 : m / 2 ≤ latLen (u - s) := by linarith [a2.1]
  have L2 : m / 2 ≤ latLen u := by linarith [a1.1]
  have hm2 : 0 < m / 2 := by linarith
  have one : ∀ a b : ℝ, m / 2 ≤ a → m / 2 ≤ b → |a - b| ≤ 2 * n →
      Real.log a - Real.log b ≤ 4 * n / m := fun a b ha hb hab => by
    have b0 : 0 < b := by linarith
    have a0 : 0 < a := by linarith
    rw [← Real.log_div a0.ne' b0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one b0.ne', div_le_div_iff₀ b0 (by linarith)]
    have := (le_abs_self _).trans hab
    nlinarith
  have lg : |Real.log (latLen (u - s)) - Real.log (latLen u)| ≤ 4 * n / m := by
    refine abs_le.2 ⟨?_, one _ _ L1 L2 lip⟩
    have := one _ _ L2 L1 (by rwa [abs_sub_comm])
    linarith
  have e1 := H (u - s) hv0
  have e2 := H u hu0
  have f1 : C / latLen (u - s) ≤ 2 * C / m := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have f2 : C / latLen u ≤ C / m := div_le_div_of_nonneg_left hC.le (by linarith) a1.1
  have f3 : |(2 * Real.pi)⁻¹ * (Real.log (latLen (u - s)) - Real.log (latLen u))| ≤
      4 * n / m := by
    rw [abs_mul, abs_of_nonneg hκ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hκ1).trans lg
  rw [show latLog (u - s) - latLog u =
    (latLog (u - s) - ((2 * Real.pi)⁻¹ * Real.log (latLen (u - s)) + c₀)) -
      (latLog u - ((2 * Real.pi)⁻¹ * Real.log (latLen u) + c₀)) +
        (2 * Real.pi)⁻¹ * (Real.log (latLen (u - s)) - Real.log (latLen u)) by ring]
  refine (abs_add_le _ _).trans ?_
  have g1 := abs_sub (latLog (u - s) - ((2 * Real.pi)⁻¹ * Real.log (latLen (u - s)) + c₀))
    (latLog u - ((2 * Real.pi)⁻¹ * Real.log (latLen u) + c₀))
  have g2 : 2 * C / m + C / m + 4 * n / m ≤ (3 * C + 4) * (n + 1) / m := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    nlinarith
  linarith

section Potential

variable {N : ℕ} [NeZero N]

private lemma entry_cen (x w : Site N) :
    max (cen (x - w)).1.natAbs (cen (x - w)).2.natAbs = torusDist x w := by
  rw [entry_dist]
  rfl

/-- The equation of the kernel about the site `w` of the torus. -/
private lemma entry_kernel_lap (x w : Site N) (hx : 2 * (torusDist x w + 1) < N) :
    latLap 1 (fun x => latLog (cen (x - w))) x = if x = w then -1 else 0 := by
  have hcoord : ∀ (a : ZMod N) (s : ℤ), a.valMinAbs.natAbs ≤ torusDist x w → s.natAbs ≤ 1 →
      (a + (s : ZMod N)).valMinAbs = a.valMinAbs + s := by
    intro a s ha hs
    have h1 : a + (s : ZMod N) = ((a.valMinAbs + s : ℤ) : ZMod N) := by
      rw [Int.cast_add, ZMod.coe_valMinAbs]
    rw [h1]
    exact entry_cast_eq (by omega)
  have h1 : (x.1 - w.1).valMinAbs.natAbs ≤ torusDist x w := by
    rw [entry_dist]; exact le_max_left _ _
  have h2 : (x.2 - w.2).valMinAbs.natAbs ≤ torusDist x w := by
    rw [entry_dist]; exact le_max_right _ _
  have e1 : cen (x + (1, 0) - w) = cen (x - w) + (1, 0) := by
    have := hcoord _ 1 h1 (by decide)
    rw [Int.cast_one] at this
    simp only [cen, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero,
      Prod.mk_add_mk, add_sub_right_comm, this]
  have e2 : cen (x - (1, 0) - w) = cen (x - w) - (1, 0) := by
    have := hcoord _ (-1) h1 (by decide)
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    simp only [cen, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk, sub_right_comm _ _ w.1,
      this]
  have e3 : cen (x + (0, 1) - w) = cen (x - w) + (0, 1) := by
    have := hcoord _ 1 h2 (by decide)
    rw [Int.cast_one] at this
    simp only [cen, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero,
      Prod.mk_add_mk, add_sub_right_comm, this]
  have e4 : cen (x - (0, 1) - w) = cen (x - w) - (0, 1) := by
    have := hcoord _ (-1) h2 (by decide)
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    simp only [cen, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk, sub_right_comm _ _ w.2,
      this]
  have hk := (latLog_lap (cen (x - w))).2.2
  have h0 : cen (x - w) = 0 ↔ x = w := by
    rw [Prod.ext_iff, Prod.ext_iff]
    simp only [cen, Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_eq_zero, Prod.fst_sub,
      Prod.snd_sub, sub_eq_zero]
  rw [entry_lap, e1, e2, e3, e4, hk]
  simp only [h0]

/-- The potential of `g` with the kernel `A - latLog`. -/
def entry_U (h A : ℝ) (g : Site N → ℝ) (x : Site N) : ℝ :=
  h ^ 2 * ∑ w, g w * (A - latLog (cen (x - w)))

private lemma entry_U_lap (h A : ℝ) {g : Site N → ℝ} {x : Site N}
    (hg : ∀ w, g w ≠ 0 → 2 * (torusDist x w + 1) < N) :
    latLap 1 (entry_U h A g) x = h ^ 2 * g x := by
  have key : ∀ w, g w * latLap 1 (fun x => latLog (cen (x - w))) x = if x = w then -g w else 0 :=
    fun w => by
      by_cases h0 : g w = 0
      · simp [h0]
      · rw [entry_kernel_lap x w (hg w h0)]
        split_ifs <;> simp
  have e : latLap 1 (entry_U h A g) x =
      -(h ^ 2 * ∑ w, g w * latLap 1 (fun x => latLog (cen (x - w))) x) := by
    simp only [entry_lap, entry_U, ← mul_add, ← Finset.sum_add_distrib]
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_neg,
      ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun w _ => by ring)
  rw [e]
  simp only [key, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private lemma entry_U_sub (h A : ℝ) (g g' : Site N → ℝ) (x : Site N) :
    entry_U h A g x - entry_U h A g' x = entry_U h A (fun w => g w - g' w) x := by
  simp only [entry_U, sub_mul, Finset.sum_sub_distrib, mul_sub]
  ring

/-- The first norm of a bump. -/
private lemma entry_l1 {h ρ C : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hC : 0 < C) {Q : Finset (Site N)}
    {e : Site N → ℝ} (he : IsBump h ρ C Q e) : h ^ 2 * ∑ x, |e x| ≤ C ^ 2 := by
  obtain ⟨T, -, hb, hz⟩ := he.supp
  have hm := he.mass
  have hc : h ^ 2 * (T.card : ℝ) ≤ (C * ρ) ^ 2 := by
    obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hb
    have : ((latBox a m₁ m₂).card : ℝ) ≤ m₁ * m₂ := by
      have := Finset.card_image_le (s := Finset.range m₁ ×ˢ Finset.range m₂)
        (f := fun i => (a.1 + (i.1 : ZMod N), a.2 + (i.2 : ZMod N)))
      rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
      exact_mod_cast this
    calc _ ≤ h ^ 2 * (m₁ * m₂) := by gcongr
      _ = h * m₁ * (h * m₂) := by ring
      _ ≤ C * ρ * (C * ρ) := by gcongr
      _ = _ := by ring
  have e1 : ∑ x, |e x| = ∑ x ∈ T, |e x| :=
    (Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by rw [hz x hx, abs_zero]).symm
  have e2 : ∑ x ∈ T, |e x| ^ 2 ≤ ∑ x, e x ^ 2 := by
    simp only [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) fun x => |e x|
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
  have s0 : 0 ≤ ∑ x ∈ T, |e x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [e1]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [latMass] at hm
  calc (h ^ 2 * ∑ x ∈ T, |e x|) ^ 2 = h ^ 4 * (∑ x ∈ T, |e x|) ^ 2 := by ring
    _ ≤ h ^ 4 * (T.card * ∑ x, e x ^ 2) := by
      gcongr
      exact cs.trans (by gcongr)
    _ = h ^ 2 * T.card * (h ^ 2 * ∑ x, e x ^ 2) := by ring
    _ ≤ (C * ρ) ^ 2 * (C / ρ) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The potential is bounded where the kernel is. -/
private lemma entry_U_le {h A B M : ℝ} {g : Site N → ℝ} {x : Site N}
    (hg : h ^ 2 * ∑ w, |g w| ≤ B) (hM : 0 ≤ M)
    (H : ∀ w, g w ≠ 0 → |A - latLog (cen (x - w))| ≤ M) : |entry_U h A g x| ≤ B * M := by
  rw [entry_U, abs_mul, abs_of_nonneg (sq_nonneg h)]
  calc _ ≤ h ^ 2 * ∑ w, |g w| * M := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun w _ => ?_)) (sq_nonneg h)
        rw [abs_mul]
        by_cases h0 : g w = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (H w h0) (abs_nonneg _)
    _ = h ^ 2 * (∑ w, |g w|) * M := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hM

end Potential

/-! ### The logarithm at two readings -/

section First

variable {N : ℕ} [NeZero N]

private lemma entry_sqrt_sum (m : ℕ) : (∀ j : ℕ, Real.sqrt ((j : ℝ) + 1) ≠ 0) ∧
    ∑ j ∈ Finset.range m, (Real.sqrt ((j : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt m := by
  refine ⟨fun j => (Real.sqrt_pos.2 (by positivity)).ne', ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have a0 : (0 : ℝ) < m + 1 := by positivity
    have a := Real.sq_sqrt a0.le
    have b := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    have c := Real.sqrt_pos.2 a0
    have : (Real.sqrt ((m : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) := by
      rw [inv_le_iff_one_le_mul₀ c]
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m)]
    linarith

/-- The sum of the reciprocal distance over a square of radius `n`. -/
private lemma entry_sum_inv (x : Site N) (n : ℕ) :
    ∑ w, (if torusDist x w ≤ n then (1 + (torusDist x w : ℝ))⁻¹ else 0) ≤ 16 * (n + 1) := by
  set F : ℕ → ℝ := fun j => if j ≤ n then (Real.sqrt ((j : ℝ) + 1))⁻¹ else 0 with hF
  have F0 : ∀ j, 0 ≤ F j := fun j => by simp only [hF]; split_ifs <;> positivity
  have rng : ∑ z : ZMod N, F z.val ≤ 2 * Real.sqrt (n + 1) := by
    have e : ∑ z : ZMod N, F z.val = ∑ k ∈ Finset.range N, F k := by
      refine Finset.sum_nbij ZMod.val (fun z _ => Finset.mem_range.2 (ZMod.val_lt z))
        (ZMod.val_injective N).injOn (fun k hk => ?_) fun _ _ => rfl
      exact ⟨(k : ZMod N), Finset.mem_coe.2 (Finset.mem_univ _),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hk))⟩
    have h := (entry_sqrt_sum (n + 1)).2
    rw [Nat.cast_succ] at h
    refine le_trans ?_ h
    rw [e, ← Finset.sum_filter_add_sum_filter_not _ (fun k => k ≤ n)]
    have z0 : ∑ k ∈ (Finset.range N).filter (fun k => ¬k ≤ n), F k = 0 :=
      Finset.sum_eq_zero fun k hk => ite_eq_right (Finset.mem_filter.1 hk).2
    rw [z0, add_zero]
    calc _ = ∑ k ∈ (Finset.range N).filter (fun k => k ≤ n), (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
          Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_filter.1 hk).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2))
            fun _ _ _ => by positivity
  have cyc : ∀ a : ZMod N, ∑ t, F (cyclicDist a t) ≤ 4 * Real.sqrt (n + 1) := fun a => by
    have s1 : ∑ t, F (a - t).val = ∑ z : ZMod N, F z.val :=
      Equiv.sum_comp (Equiv.subLeft a) fun z => F z.val
    have s2 : ∑ t, F (t - a).val = ∑ z : ZMod N, F z.val :=
      Equiv.sum_comp (Equiv.subRight a) fun z => F z.val
    calc _ ≤ ∑ t, (F (a - t).val + F (t - a).val) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [cyclicDist]
          rcases min_choice (a - t).val (t - a).val with h | h <;> rw [h]
          · exact le_add_of_nonneg_right (F0 _)
          · exact le_add_of_nonneg_left (F0 _)
      _ ≤ _ := by rw [Finset.sum_add_distrib, s1, s2]; linarith
  calc _ ≤ ∑ w : Site N, F (cyclicDist x.1 w.1) * F (cyclicDist x.2 w.2) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have m1 : cyclicDist x.1 w.1 ≤ torusDist x w := le_max_left _ _
        have m2 : cyclicDist x.2 w.2 ≤ torusDist x w := le_max_right _ _
        split_ifs with h
        · simp only [hF, ite_eq_left (m1.trans h), ite_eq_left (m2.trans h)]
          have k1 : (cyclicDist x.1 w.1 : ℝ) ≤ torusDist x w := by exact_mod_cast m1
          have k2 : (cyclicDist x.2 w.2 : ℝ) ≤ torusDist x w := by exact_mod_cast m2
          rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
          refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [sq]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        · exact mul_nonneg (F0 _) (F0 _)
    _ = (∑ t, F (cyclicDist x.1 t)) * ∑ t, F (cyclicDist x.2 t) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    _ ≤ 4 * Real.sqrt (n + 1) * (4 * Real.sqrt (n + 1)) :=
        mul_le_mul (cyc _) (cyc _) (Finset.sum_nonneg fun _ _ => F0 _) (by positivity)
    _ = 16 * (Real.sqrt (n + 1) * Real.sqrt (n + 1)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

/-- A bump against the square root of the reciprocal distance. -/
private lemma entry_bump_sqrt {h ρ C : ℝ} (hh : 0 < h) (hhρ : h ≤ ρ) (hC : 0 < C)
    {Q : Finset (Site N)} {e : Site N → ℝ} (he : IsBump h ρ C Q e) (x : Site N) :
    h ^ 2 * ∑ w, |e w| * Real.sqrt (ρ / (h * (1 + torusDist x w))) ≤ C * (32 + C ^ 2) := by
  have hρ : 0 < ρ := hh.trans_le hhρ
  obtain ⟨T, -, hb, hz⟩ := he.supp
  have hm := he.mass
  rw [latMass] at hm
  have hc : h ^ 2 * (T.card : ℝ) ≤ (C * ρ) ^ 2 := by
    obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hb
    have : ((latBox a m₁ m₂).card : ℝ) ≤ m₁ * m₂ := by
      have := Finset.card_image_le (s := Finset.range m₁ ×ˢ Finset.range m₂)
        (f := fun i => (a.1 + (i.1 : ZMod N), a.2 + (i.2 : ZMod N)))
      rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
      exact_mod_cast this
    calc _ ≤ h ^ 2 * (m₁ * m₂) := by gcongr
      _ = h * m₁ * (h * m₂) := by ring
      _ ≤ C * ρ * (C * ρ) := by gcongr
      _ = _ := by ring
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have n1 : (n : ℝ) ≤ ρ / h := by rw [hn]; exact Nat.floor_le (by positivity)
  have n2 : ρ / h < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have n3 : 1 ≤ ρ / h := (one_le_div hh).2 hhρ
  have r0 : 0 < ρ / h := by positivity
  have inv : ∑ w ∈ T, (1 + (torusDist x w : ℝ))⁻¹ ≤ (32 + C ^ 2) * (ρ / h) := by
    calc _ ≤ ∑ w ∈ T, ((if torusDist x w ≤ n then (1 + (torusDist x w : ℝ))⁻¹ else 0) +
          (ρ / h)⁻¹) := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with h'
          · exact le_add_of_nonneg_right (by positivity)
          · rw [zero_add]
            refine inv_anti₀ r0 ?_
            have : (n : ℝ) + 1 ≤ torusDist x w := by exact_mod_cast not_le.1 h'
            linarith
      _ ≤ 16 * (n + 1) + T.card * (ρ / h)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          refine add_le_add_left (le_trans ?_ (entry_sum_inv x n)) _
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => by
            split_ifs <;> positivity
      _ ≤ 32 * (ρ / h) + C ^ 2 * (ρ / h) := by
          refine add_le_add (by linarith) ?_
          rw [← div_eq_mul_inv, div_le_iff₀ r0]
          have : (T.card : ℝ) = h ^ 2 * T.card / h ^ 2 := by field_simp
          rw [this, div_le_iff₀ (by positivity)]
          refine hc.trans (le_of_eq ?_)
          field_simp
      _ = _ := by ring
  have e1 : ∑ w, |e w| * Real.sqrt (ρ / (h * (1 + torusDist x w))) =
      ∑ w ∈ T, |e w| * Real.sqrt (ρ / (h * (1 + torusDist x w))) :=
    (Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by
      rw [hz x hx, abs_zero, zero_mul]).symm
  have e2 : ∑ w ∈ T, |e w| ^ 2 ≤ ∑ w, e w ^ 2 := by
    simp only [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _
  have e3 : ∑ w ∈ T, Real.sqrt (ρ / (h * (1 + torusDist x w))) ^ 2 =
      ρ / h * ∑ w ∈ T, (1 + (torusDist x w : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun w => |e w|)
    fun w => Real.sqrt (ρ / (h * (1 + torusDist x w)))
  rw [e3] at cs
  have s0 : 0 ≤ ∑ w ∈ T, |e w| * Real.sqrt (ρ / (h * (1 + torusDist x w))) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have i0 : 0 ≤ ∑ w ∈ T, (1 + (torusDist x w : ℝ))⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  rw [e1]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ = h ^ 4 * (∑ w ∈ T, |e w| * Real.sqrt (ρ / (h * (1 + torusDist x w)))) ^ 2 := by ring
    _ ≤ h ^ 4 * ((∑ w, e w ^ 2) * (ρ / h * ((32 + C ^ 2) * (ρ / h)))) := by
        gcongr
        exact cs.trans (by gcongr)
    _ = h ^ 2 * (∑ w, e w ^ 2) * (ρ ^ 2 * (32 + C ^ 2)) := by field_simp
    _ ≤ (C / ρ) ^ 2 * (ρ ^ 2 * (32 + C ^ 2)) := by gcongr
    _ = C ^ 2 * (32 + C ^ 2) * 1 := by field_simp
    _ ≤ C ^ 2 * (32 + C ^ 2) * (32 + C ^ 2) := by gcongr; linarith [sq_nonneg C]
    _ = _ := by ring

private lemma entry_log_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at h
  linarith

/-- The kernel at two sites against its value at the common scale `Δ = ρ + s`. -/
private lemma entry_point {h ρ C C₁ κ b s a t : ℝ} (hh : 0 < h) (hhρ : h ≤ ρ) (hC : 1 ≤ C)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hb : 0 < b) (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (v : |a - κ * Real.log (1 + t)| ≤ C₁) (t1 : h * t ≤ s + 2 * (C * ρ))
    (t2 : s ≤ h * t + 2 * (C * ρ)) :
    |κ * Real.log (b / h) - a - κ * Real.log (b / (ρ + s))| ≤ C₁ + 4 + Real.log (2 * C + 1) +
      2 * (4 * C + 1) * Real.sqrt (ρ / (h * (1 + t))) := by
  have hρ : 0 < ρ := hh.trans_le hhρ
  have hC0 : 0 < C := by linarith
  have lC : 0 ≤ Real.log (2 * C + 1) := Real.log_nonneg (by linarith)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ρ + s := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + t := ⟨_, rfl⟩
  rw [← hΔ, ← hM]
  rw [← hM] at v
  have M0 : 0 < M := by linarith
  have hhM : h * M = h + h * t := by rw [hM]; ring
  have hM0 : 0 < h * M := by positivity
  have Cρ : ρ ≤ C * ρ := le_mul_of_one_le_left hρ.le hC
  have lo : -Real.log (2 * C + 1) ≤ Real.log (Δ / (h * M)) := by
    rw [← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hM0, one_mul, hhM]
    have : 0 ≤ C * s := by positivity
    nlinarith
  have q0 : 0 ≤ ρ / (h * M) := by positivity
  have hi : Real.log (Δ / (h * M)) ≤ 4 + (2 * (4 * C + 1)) * Real.sqrt (ρ / (h * M)) := by
    refine (entry_log_sqrt (by positivity)).trans ?_
    have a : Δ / (h * M) ≤ 4 + (4 * C + 1) * (ρ / (h * M)) := by
      rw [← mul_div_assoc, div_le_iff₀ hM0, add_mul, div_mul_cancel₀ _ hM0.ne', hhM]
      rcases le_total (4 * (C * ρ)) s with h4 | h4
      · have : 0 ≤ C * ρ := by positivity
        nlinarith
      · have : 0 ≤ h * t := by positivity
        nlinarith
    have b : Real.sqrt (Δ / (h * M)) ≤ 2 + (4 * C + 1) * Real.sqrt (ρ / (h * M)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, a.trans ?_⟩
      have e := Real.sq_sqrt q0
      have r0 := Real.sqrt_nonneg (ρ / (h * M))
      have : (4 * C + 1) * (ρ / (h * M)) ≤ (4 * C + 1) ^ 2 * (ρ / (h * M)) := by
        gcongr
        nlinarith
      nlinarith [mul_nonneg hC0.le r0]
    linarith
  have ab : |Real.log (Δ / (h * M))| ≤ 4 + Real.log (2 * C + 1) +
      (2 * (4 * C + 1)) * Real.sqrt (ρ / (h * M)) := by
    have := Real.sqrt_nonneg (ρ / (h * M))
    have : 0 ≤ (2 * (4 * C + 1)) * Real.sqrt (ρ / (h * M)) := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : κ * Real.log (b / h) - a - κ * Real.log (b / Δ) =
      κ * Real.log (Δ / (h * M)) - (a - κ * Real.log M) := by
    rw [Real.log_div hb.ne' hh.ne', Real.log_div hb.ne' Δ0.ne',
      Real.log_div Δ0.ne' hM0.ne', Real.log_mul hh.ne' M0.ne']
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hκ0]
  have := (mul_le_of_le_one_left (abs_nonneg (Real.log (Δ / (h * M)))) hκ1)
  linarith

/-- The pairing of a reading with the potential of a second reading. -/
private lemma entry_first : ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
    (h ρ η b R d : ℝ) (Q Q' : Finset (Site N)) (g g' : Site N → ℝ), 0 < h → h ≤ ρ → 0 ≤ η →
    η ≤ 1 / 2 → 0 ≤ d → 2 * (d + ρ) ≤ b → b ≤ R → IsBox h ρ C Q → IsBox h ρ C Q' →
    IsReading h ρ C η Q g → IsReading h ρ C η Q' g' → (∀ x ∈ Q', ∀ w ∈ Q, sdist h x w ≤ 2 * d) →
    (2 * Real.pi)⁻¹ * Real.log (b / (d + ρ)) - K * (1 + η * (1 + Real.log (R / ρ))) ≤
      latPair h g' (entry_U h ((2 * Real.pi)⁻¹ * Real.log (b / h)) g) := by
  intro C hC
  obtain ⟨C₁, hC₁, HV⟩ := entry_kernel_value
  have hC0 : 0 < C := by linarith
  set K₁ := C₁ + 4 + Real.log (2 * C + 1) with hK₁
  have lC : 0 ≤ Real.log (2 * C + 1) := Real.log_nonneg (by linarith)
  set K₂ := 2 * (4 * C + 1) with hK₂
  set K₃ := C ^ 2 * (K₁ * C ^ 2 + K₂ * (C * (32 + C ^ 2))) with hK₃
  have K₁0 : 0 ≤ K₁ := by linarith
  have K₂0 : 0 ≤ K₂ := by linarith
  have K₃0 : 0 ≤ K₃ := by positivity
  refine ⟨K₃ + 2, by linarith, ?_⟩
  intro N _ h ρ η b R d Q Q' g g' hh hhρ hη hη2 hd hdb hbR hQ hQ' hg hg' hsep
  have hρ : 0 < ρ := hh.trans_le hhρ
  have hκ0 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hκ1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  set κ : ℝ := (2 * Real.pi)⁻¹
  have hb : 0 < b := by linarith
  have hR : 0 < R := by linarith
  obtain ⟨w₀, hw₀⟩ := entry_box_ne hQ
  obtain ⟨x₀, hx₀⟩ := entry_box_ne hQ'
  have stri : ∀ x y z : Site N, sdist h x z ≤ sdist h x y + sdist h y z := fun x y z => by
    have : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast entry_tri x y z
    simp only [sdist]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left this hh.le
  set s := sdist h x₀ w₀ with hs
  have s0 : 0 ≤ s := mul_nonneg hh.le (Nat.cast_nonneg _)
  have s1 : s ≤ 2 * d := hsep x₀ hx₀ w₀ hw₀
  set Δ := ρ + s with hΔ
  have Δ0 : 0 < Δ := by linarith
  have Δb : Δ ≤ b := by linarith
  have supp : ∀ {Q : Finset (Site N)} {e : Site N → ℝ}, IsReading h ρ C η Q e → ∀ x, e x ≠ 0 →
      x ∈ Q := fun {Q e} he x hx => by
    obtain ⟨T, hT, -, hz⟩ := he.supp
    by_contra h0
    exact hx (hz x fun h' => h0 (hT h'))
  -- the kernel against its value at the common scale
  set A := κ * Real.log (b / h) with hA
  set D := κ * Real.log (b / Δ) with hD
  have pt : ∀ x ∈ Q', ∀ w ∈ Q, |A - latLog (cen (x - w)) - D| ≤
      K₁ + K₂ * Real.sqrt (ρ / (h * (1 + torusDist x w))) := by
    intro x hx w hw
    have v := HV (cen (x - w))
    rw [entry_cen] at v
    have b1 := entry_diam hh hQ' hx hx₀
    have b2 := entry_diam hh hQ' hx₀ hx
    have b3 := entry_diam hh hQ hw hw₀
    have b4 := entry_diam hh hQ hw₀ hw
    have t1 : h * torusDist x w ≤ s + 2 * (C * ρ) := by
      have := stri x x₀ w
      have := stri x₀ w₀ w
      change sdist h x w ≤ _
      linarith
    have t2 : s ≤ h * torusDist x w + 2 * (C * ρ) := by
      have := stri x₀ x w₀
      have := stri x w w₀
      change s ≤ sdist h x w + _
      linarith
    exact entry_point hh hhρ hC hκ0 hκ1 hb s0 (Nat.cast_nonneg _) v t1 t2
  -- the main part and the rest
  set I := latPair h g (fun _ => 1) with hI
  set I' := latPair h g' (fun _ => 1) with hI'
  have iI : I = h ^ 2 * ∑ w, g w := by rw [hI, latPair]; simp only [mul_one]
  have iI' : I' = h ^ 2 * ∑ w, g' w := by rw [hI', latPair]; simp only [mul_one]
  set r : Site N → ℝ := fun x => h ^ 2 * ∑ w, g w * (A - latLog (cen (x - w)) - D) with hr
  have dec : latPair h g' (entry_U h A g) = D * (I * I') + h ^ 2 * ∑ x, g' x * r x := by
    have e : ∀ x, entry_U h A g x = D * I + r x := fun x => by
      rw [entry_U, hr, iI]
      dsimp only
      rw [mul_left_comm, ← mul_add]
      refine congrArg _ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp only [latPair, e, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, iI']
    ring
  have rx : ∀ x, g' x ≠ 0 → |r x| ≤ K₁ * C ^ 2 + K₂ * (C * (32 + C ^ 2)) := fun x hx => by
    have hx' := supp hg' x hx
    rw [hr]
    dsimp only
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc _ ≤ h ^ 2 * ∑ w, (K₁ * |g w| +
          K₂ * (|g w| * Real.sqrt (ρ / (h * (1 + torusDist x w))))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun w _ => ?_)) (sq_nonneg h)
          rw [abs_mul]
          by_cases h0 : g w = 0
          · simp [h0]
          · refine (mul_le_mul_of_nonneg_left (pt x hx' w (supp hg w h0))
              (abs_nonneg _)).trans (le_of_eq (by ring))
      _ = K₁ * (h ^ 2 * ∑ w, |g w|) +
          K₂ * (h ^ 2 * ∑ w, |g w| * Real.sqrt (ρ / (h * (1 + torusDist x w)))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          have a1 := entry_l1 hh hρ hC0 hg.toIsBump
          have a2 := entry_bump_sqrt hh hhρ hC0 hg.toIsBump x
          gcongr
  have rest : |h ^ 2 * ∑ x, g' x * r x| ≤ K₃ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc _ ≤ h ^ 2 * ∑ x, |g' x| * (K₁ * C ^ 2 + K₂ * (C * (32 + C ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ => ?_)) (sq_nonneg h)
          rw [abs_mul]
          by_cases h0 : g' x = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (rx x h0) (abs_nonneg _)
      _ = h ^ 2 * (∑ x, |g' x|) * (K₁ * C ^ 2 + K₂ * (C * (32 + C ^ 2))) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ _ := by
          rw [hK₃]
          have := entry_l1 hh hρ hC0 hg'.toIsBump
          gcongr
  have t1 := (abs_le.1 hg.total).1
  have t2 := (abs_le.1 hg'.total).1
  have hII : 1 - 2 * η ≤ I * I' := by nlinarith
  have L0 : 0 ≤ Real.log (b / Δ) := Real.log_nonneg ((one_le_div Δ0).2 Δb)
  have D0 : 0 ≤ D := mul_nonneg hκ0 L0
  have L1 : Real.log (b / Δ) ≤ Real.log (R / ρ) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ Δ0 hρ]
    exact mul_le_mul hbR (by linarith) hρ.le hR.le
  have D1 : D ≤ Real.log (R / ρ) := (mul_le_of_le_one_left L0 hκ1).trans L1
  have D2 : κ * Real.log (b / (d + ρ)) - 1 ≤ D := by
    have l2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by simp)]
    have : Real.log (b / (d + ρ)) ≤ Real.log (b / Δ) + 1 := by
      have a : Real.log (b / (d + ρ)) ≤ Real.log (b / Δ * 2) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) Δ0]
        nlinarith
      rw [Real.log_mul (by positivity) two_ne_zero] at a
      linarith
    have := mul_le_mul_of_nonneg_left this hκ0
    rw [mul_add, mul_one] at this
    linarith
  have m1 : D * (1 - 2 * η) ≤ D * (I * I') := mul_le_mul_of_nonneg_left hII D0
  have m2 : D * η ≤ Real.log (R / ρ) * η := mul_le_mul_of_nonneg_right D1 hη
  have m3 := (abs_le.1 rest).1
  have lR : 0 ≤ Real.log (R / ρ) := L0.trans L1
  rw [dec]
  have m4 : 0 ≤ K₃ * (η * (1 + Real.log (R / ρ))) := by positivity
  nlinarith

end First

/-! ### The free form -/

section Form

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma entry_shift_sum {M : Type*} [AddCommMonoid M] (F : Site N → M) (v : Site N) :
    ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

private lemma entry_bond (f : Site N → ℂ) : bondOn Set.univ f =
    ∑ x, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2) := by
  simp [bondOn]

private lemma entry_bond_nonneg (f : Site N → ℂ) : 0 ≤ bondOn Set.univ f := by
  rw [entry_bond]
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- The sum over bonds of the products of the differences. -/
private lemma entry_kin (f g : Site N → ℂ) :
    ∑ x, f x * lapC 1 g x = ∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x)) := by
  have key : ∀ v : Site N, ∑ x, (f (x + v) - f x) * (g (x + v) - g x) =
      ∑ x, f x * (2 * g x - g (x + v) - g (x - v)) := by
    intro v
    have h1 := entry_shift_sum (fun x => f x * g x) v
    have h2 := entry_shift_sum (fun x => f x * g (x - v)) v
    simp only [add_sub_cancel_right] at h2
    have e1 : ∀ x, (f (x + v) - f x) * (g (x + v) - g x) =
        f (x + v) * g (x + v) - f (x + v) * g x + (f x * g x - f x * g (x + v)) :=
      fun x => by ring
    have e2 : ∀ x, f x * (2 * g x - g (x + v) - g (x - v)) =
        f x * g x - f x * g (x - v) + (f x * g x - f x * g (x + v)) := fun x => by ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  rw [Finset.sum_add_distrib, key, key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [lapC, Complex.ofReal_one, one_pow, inv_one, one_mul]
  ring

private lemma entry_kin_symm (f g : Site N → ℂ) :
    ∑ x, f x * lapC 1 g x = ∑ x, g x * lapC 1 f x := by
  rw [entry_kin, entry_kin]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma entry_kin_diag (f : Site N → ℂ) :
    ∑ x, star (f x) * lapC 1 f x = ((bondOn Set.univ f : ℝ) : ℂ) := by
  have e : ∀ c : ℂ, star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [entry_kin (fun x => star (f x)), entry_bond]
  simp only [← star_sub, e]
  push_cast
  rfl

omit [NeZero N] in
private lemma entry_lapC_real (u : Site N → ℝ) (x : Site N) :
    lapC 1 (fun x => (u x : ℂ)) x = ((latLap 1 u x : ℝ) : ℂ) := by
  simp only [lapC, latLap]
  push_cast
  ring

omit [NeZero N] in
private lemma entry_lapC_one {h : ℝ} (hh : h ≠ 0) (f : Site N → ℂ) (x : Site N) :
    (h : ℂ) ^ 2 * lapC h f x = lapC 1 f x := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  simp only [lapC, Complex.ofReal_one, one_pow, inv_one, one_mul]
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hc)]

/-- The free form with sparse absorbers. -/
private lemma entry_form0 (p : Patch N κ) (hh : p.h ≠ 0) (K : Finset κ) (f g : Site N → ℂ) :
    p.sparseForm (fun _ => 0) (fun _ => 0) 0 K f g = (∑ x, f x * lapC 1 g x) -
      Complex.I * ∑ l ∈ K, pairC p.h (p.e l) f * pairC p.h (p.e l) g := by
  have e1 : ∑ l, ((0 : ℂ) - if l ∈ K then Complex.I else 0) *
      (pairC p.h (p.e l) f * pairC p.h (p.e l) g) =
      -(Complex.I * ∑ l ∈ K, pairC p.h (p.e l) f * pairC p.h (p.e l) g) := by
    simp only [zero_sub, neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.mul_sum]
  rw [Patch.sparseForm, e1, Finset.mul_sum, ← sub_eq_add_neg]
  refine congrArg (· - _) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← entry_lapC_one hh g x]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  ring

private lemma entry_pair_star (h : ℝ) (e : Site N → ℝ) (f : Site N → ℂ) :
    pairC h e (fun x => star (f x)) = star (pairC h e f) := by
  simp [pairC]

/-- The real part of the free form with sparse absorbers is the kinetic energy. -/
private lemma entry_form0_diag (p : Patch N κ) (hh : p.h ≠ 0) (K : Finset κ) (f : Site N → ℂ) :
    (p.sparseForm (fun _ => 0) (fun _ => 0) 0 K (fun x => star (f x)) f).re =
      bondOn Set.univ f := by
  have e : ∀ c : ℂ, star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [entry_form0 p hh, entry_kin_diag]
  simp only [entry_pair_star, e]
  rw [← Complex.ofReal_sum, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, sub_zero]

private lemma entry_pairC_sub (h : ℝ) (e : Site N → ℝ) (f g : Site N → ℂ) :
    pairC h e (fun x => f x - g x) = pairC h e f - pairC h e g := by
  simp only [pairC, mul_sub, Finset.sum_sub_distrib]

private lemma entry_pairC_zero {h : ℝ} {e : Site N → ℝ} {f : Site N → ℂ}
    (H : ∀ x, e x ≠ 0 → f x = 0) : pairC h e f = 0 := by
  rw [pairC, Finset.sum_eq_zero, mul_zero]
  intro x _
  by_cases hx : e x = 0
  · rw [hx, Complex.ofReal_zero, zero_mul]
  · rw [H x hx, mul_zero]

omit [Fintype κ] [DecidableEq κ] in
/-- A reading is zero outside its cell. -/
private lemma entry_supp {h ρ C η : ℝ} {Q : Finset (Site N)} {e : Site N → ℝ}
    (he : IsReading h ρ C η Q e) (x : Site N) (hx : e x ≠ 0) : x ∈ Q := by
  obtain ⟨T, hT, -, hz⟩ := he.supp
  by_contra h0
  exact hx (hz x fun h' => h0 (hT h'))

/-- The dual bound for a function at the scale `b` in a square of scale `R`. -/
private lemma entry_dual : ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
    (h ρ b R a : ℝ) (Q : Finset (Site N)) (k : ℕ) (y : Site N) (e : Site N → ℝ), 0 < h → 0 < ρ →
    ρ ≤ b → b ≤ R → (C + 4) * h ≤ b → IsBox h R C Q → 2 * C * R ≤ h * N → b ≤ 32 * (h * k) →
    16 * (h * k) ≤ b → 2 * (3 * k) < N → (∀ x, torusDist x y ≤ 3 * k → x ∈ Q) →
    (∀ x, e x ≠ 0 → torusDist x y ≤ 3 * k) → 0 < a → latMass h e ≤ (a / b) ^ 2 →
    ∀ v : Site N → ℂ, (∀ x ∉ Q, v x = 0) →
      ‖pairC h e v‖ ^ 2 ≤ K * a ^ 2 * (1 + Real.log (R / ρ)) * bondOn Set.univ v := by
  intro C hC
  have hC0 : 0 < C := by linarith
  set C' := C + 4 with hC'
  obtain ⟨K, hK, H⟩ := reading_dual C' (by linarith)
  have lC : 0 ≤ Real.log C := Real.log_nonneg hC
  refine ⟨1 + K * (1 + Real.log C), by
    have : 0 ≤ K * (1 + Real.log C) := by positivity
    linarith, ?_⟩
  intro N _ h ρ b R a Q k y e hh hρ hρb hbR hhb hQ hN k1 k2 k3 hball hsupp ha hm v hv
  have hb : 0 < b := hρ.trans_le hρb
  have hR : 0 < R := hb.trans_le hbR
  have hC'0 : 0 < C' := by linarith
  have lR : 0 ≤ Real.log (R / ρ) := Real.log_nonneg ((one_le_div hρ).2 (hρb.trans hbR))
  have CR : b ≤ C * R := hbR.trans (le_mul_of_one_le_left hR.le hC)
  have eb : C' * (C * R / C') = C * R := by field_simp
  have eρ : C' * (b / C') = b := by field_simp
  have box : IsBox h (C * R / C') C' Q := by
    obtain ⟨c, m₁, m₂, e', h1, h2, h3, h4, l1, u1, l2, u2⟩ := hQ
    have a1 : C * R / C' / C' ≤ R / C := by
      rw [div_div, div_le_div_iff₀ (by positivity) hC0]
      have : C * C ≤ C' * C' := by gcongr <;> linarith
      nlinarith
    exact ⟨c, m₁, m₂, e', h1, h2, h3, h4, a1.trans l1, by rwa [eb], a1.trans l2, by rwa [eb]⟩
  have bump : IsBump h (b / C') C' Q (fun x => a⁻¹ * e x) := by
    refine ⟨⟨_, fun x hx => hball x ((entry_mem_sq y x (3 * k)).1 hx),
      entry_sq_box y k3 ?_ ?_, fun x hx => ?_⟩, ?_⟩
    · have : b / C' / C' ≤ b / 16 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hb.le (by norm_num) (by nlinarith)
      push_cast
      linarith
    · rw [eρ]
      push_cast
      nlinarith
    · have : e x = 0 := by
        by_contra h0
        exact hx ((entry_mem_sq y x (3 * k)).2 (hsupp x h0))
      rw [this, mul_zero]
    · have e1 : latMass h (fun x => a⁻¹ * e x) = (a⁻¹) ^ 2 * latMass h e := by
        simp only [latMass, mul_pow, ← Finset.mul_sum]
        ring
      rw [e1]
      calc _ ≤ (a⁻¹) ^ 2 * (a / b) ^ 2 := by gcongr
        _ = (1 / b) ^ 2 := by field_simp
        _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [div_div_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith) hb.le
  have r := H N h (b / C') (C * R / C') Q _ hh (by rwa [le_div_iff₀ hC'0, mul_comm])
    (div_le_div_of_nonneg_right CR hC'0.le) box
    (by rw [mul_assoc, eb]; linarith) bump v hv
  have e2 : pairC h (fun x => a⁻¹ * e x) v = ((a⁻¹ : ℝ) : ℂ) * pairC h e v := by
    simp only [pairC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha), mul_pow,
    inv_pow, inv_mul_le_iff₀ (by positivity)] at r
  have D0 := entry_bond_nonneg v
  have lg : 1 + Real.log (C * R / C' / (b / C')) ≤ (1 + Real.log C) * (1 + Real.log (R / ρ)) := by
    have e3 : C * R / C' / (b / C') = C * (R / b) := by field_simp
    rw [e3, Real.log_mul hC0.ne' (by positivity)]
    have : Real.log (R / b) ≤ Real.log (R / ρ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR.le hρ hρb)
    nlinarith
  refine r.trans ?_
  calc _ ≤ a ^ 2 * (K * ((1 + Real.log C) * (1 + Real.log (R / ρ))) * bondOn Set.univ v) := by
        gcongr
    _ = K * (1 + Real.log C) * (a ^ 2 * (1 + Real.log (R / ρ)) * bondOn Set.univ v) := by ring
    _ ≤ (1 + K * (1 + Real.log C)) * (a ^ 2 * (1 + Real.log (R / ρ)) * bondOn Set.univ v) := by
        gcongr
        linarith
    _ = _ := by ring

end Form

/-! ### The free entry -/

/-- The potentials of two readings on the annulus about `y`, and their difference. -/
private lemma entry_U_bounds : ∀ C : ℝ, 1 ≤ C → ∃ M K : ℝ, 1 ≤ M ∧ 1 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
    (h ρ η b d : ℝ) (k : ℕ) (y : Site N) (Q Q' : Finset (Site N)) (g g' : Site N → ℝ), 0 < h →
    h ≤ ρ → 0 ≤ η → 0 ≤ d → b ≤ 32 * (h * k) → 16 * (h * k) ≤ b → 8 ≤ k → 32 * k ≤ N →
    IsReading h ρ C η Q g → IsReading h ρ C η Q' g' →
    (∀ w, g w ≠ 0 ∨ g' w ≠ 0 → 8 * torusDist w y ≤ k ∧ h * torusDist w y ≤ d) →
    ∀ x, k / 2 ≤ torusDist x y → torusDist x y ≤ 8 * k + 1 →
      |entry_U h ((2 * Real.pi)⁻¹ * Real.log (b / h)) g x| ≤ M ∧
      |entry_U h ((2 * Real.pi)⁻¹ * Real.log (b / h)) g' x| ≤ M ∧
      |entry_U h ((2 * Real.pi)⁻¹ * Real.log (b / h)) (fun w => g w - g' w) x| ≤
        K * (η + (d + ρ) / b) := by
  intro C hC
  obtain ⟨C₁, hC₁, HV⟩ := entry_kernel_value
  obtain ⟨C₂, hC₂, HD⟩ := entry_kernel_diff
  have hC0 : 0 < C := by linarith
  have C21 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  set M₀ := C₁ + 256 with hM₀
  have M₀0 : 0 ≤ M₀ := by linarith
  refine ⟨C ^ 2 * M₀, 256 * C ^ 2 * C₂ + 2 * M₀, by nlinarith, by
    have : 0 ≤ C ^ 2 * C₂ := by positivity
    linarith, ?_⟩
  intro N _ h ρ η b d k y Q Q' g g' hh hhρ hη hd k1 k2 hk hN hg hg' hsep x x1 x2
  have hρ : 0 < ρ := hh.trans_le hhρ
  have hκ0 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hκ1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  set κ : ℝ := (2 * Real.pi)⁻¹
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hhk : 0 < h * k := by positivity
  have hb : 0 < b := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = κ * Real.log (b / h) := ⟨_, rfl⟩
  rw [← hA]
  have near : ∀ t : ℕ, k ≤ 8 * (1 + t) → 1 + t ≤ 10 * k →
      ∀ u : Plane, max u.1.natAbs u.2.natAbs = t → |A - latLog u| ≤ M₀ := by
    intro t t1 t2 u hu
    have v := HV u
    rw [hu] at v
    have r1 : (k : ℝ) ≤ 8 * (1 + t) := by exact_mod_cast t1
    have r2 : 1 + (t : ℝ) ≤ 10 * k := by exact_mod_cast t2
    have t0 : 0 < 1 + (t : ℝ) := by positivity
    have e : A - latLog u =
        κ * Real.log (b / (h * (1 + t))) - (latLog u - κ * Real.log (1 + t)) := by
      rw [hA, Real.log_div hb.ne' hh.ne', Real.log_div hb.ne' (by positivity),
        Real.log_mul hh.ne' t0.ne']
      ring
    have l1 : 0 ≤ Real.log (b / (h * (1 + t))) := by
      refine Real.log_nonneg ((one_le_div (by positivity)).2 ?_)
      nlinarith
    have l2 : Real.log (b / (h * (1 + t))) ≤ 256 := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have : b / (h * (1 + t)) ≤ 256 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hκ0 l1)]
    have := (mul_le_of_le_one_left l1 hκ1).trans l2
    linarith
  have nearw : ∀ w, 8 * torusDist w y ≤ k → |A - latLog (cen (x - w))| ≤ M₀ := fun w hw => by
    have h1 := entry_tri x w y
    have h2 := entry_tri x y w
    rw [entry_comm y w] at h2
    exact near _ (by omega) (by omega) _ (entry_cen x w)
  have l1 := entry_l1 hh hρ hC0 hg.toIsBump
  have l1' := entry_l1 hh hρ hC0 hg'.toIsBump
  refine ⟨entry_U_le l1 M₀0 fun w hw => nearw w (hsep w (Or.inl hw)).1,
    entry_U_le l1' M₀0 fun w hw => nearw w (hsep w (Or.inr hw)).1, ?_⟩
  -- the difference
  have dy : (k : ℝ) ≤ 4 * torusDist x y := by exact_mod_cast (show k ≤ 4 * torusDist x y by omega)
  have shift : ∀ w, g w - g' w ≠ 0 →
      |latLog (cen (x - w)) - latLog (cen (x - y))| ≤ C₂ * 128 * ((d + ρ) / b) := by
    intro w hw
    have hw' : g w ≠ 0 ∨ g' w ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hw (by rw [h0.1, h0.2, sub_zero])
    obtain ⟨w1, w2⟩ := hsep w hw'
    have e1 := entry_dist x y
    have e2 := entry_dist w y
    have e : cen (x - w) = cen (x - y) - cen (w - y) := by
      have one : ∀ a b c : ZMod N, 2 * ((a - c).valMinAbs.natAbs + (b - c).valMinAbs.natAbs) < N →
          (a - b).valMinAbs = (a - c).valMinAbs - (b - c).valMinAbs := fun a b c hN => by
        have : a - b = (((a - c).valMinAbs - (b - c).valMinAbs : ℤ) : ZMod N) := by
          push_cast [ZMod.coe_valMinAbs]
          ring
        rw [this]
        exact entry_cast_eq (by omega)
      exact Prod.ext (one x.1 w.1 y.1 (by omega)) (one x.2 w.2 y.2 (by omega))
    have a := HD (cen (x - y)) (cen (w - y)) (by rw [entry_cen]; omega)
      (by rw [entry_cen, entry_cen]; omega)
    rw [entry_cen, entry_cen, ← e] at a
    refine a.trans ?_
    have t0 : (0 : ℝ) < torusDist x y := by linarith
    rw [mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← mul_div_assoc, div_le_div_iff₀ t0 hb]
    have a1 : ((torusDist w y : ℝ) + 1) * (h * k) ≤ (d + ρ) * k := by
      have : h * ((torusDist w y : ℝ) + 1) ≤ d + ρ := by linarith
      nlinarith
    have a2 : (d + ρ) * k ≤ (d + ρ) * (4 * torusDist x y) := by gcongr
    have a3 : ((torusDist w y : ℝ) + 1) * b ≤ ((torusDist w y : ℝ) + 1) * (32 * (h * k)) := by
      gcongr
    linarith
  have hB := near (torusDist x y) (by omega) (by omega) (cen (x - y)) (entry_cen x y)
  set B := A - latLog (cen (x - y))
  have dec : entry_U h A (fun w => g w - g' w) x =
      h ^ 2 * (∑ w, (g w - g' w) * (latLog (cen (x - y)) - latLog (cen (x - w)))) +
        B * (latPair h g (fun _ => 1) - latPair h g' fun _ => 1) := by
    simp only [entry_U, latPair, mul_one]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, ← mul_add]
    refine congrArg _ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have s1 : |h ^ 2 * (∑ w, (g w - g' w) * (latLog (cen (x - y)) - latLog (cen (x - w))))| ≤
      2 * C ^ 2 * (C₂ * 128 * ((d + ρ) / b)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc _ ≤ h ^ 2 * ∑ w, (|g w| + |g' w|) * (C₂ * 128 * ((d + ρ) / b)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun w _ => ?_)) (sq_nonneg h)
          rw [abs_mul]
          by_cases h0 : g w - g' w = 0
          · rw [h0, abs_zero, zero_mul]
            positivity
          · rw [abs_sub_comm (latLog _)]
            exact mul_le_mul (abs_sub _ _) (shift w h0) (abs_nonneg _) (by positivity)
      _ = (h ^ 2 * (∑ w, |g w|) + h ^ 2 * ∑ w, |g' w|) * (C₂ * 128 * ((d + ρ) / b)) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]; ring
      _ ≤ _ := by gcongr; linarith
  have s2 : |B * (latPair h g (fun _ => 1) - latPair h g' fun _ => 1)| ≤ M₀ * (2 * η) := by
    rw [abs_mul]
    refine mul_le_mul hB ?_ (abs_nonneg _) M₀0
    have t1 := abs_le.1 hg.total
    have t2 := abs_le.1 hg'.total
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [dec]
  refine (abs_add_le _ _).trans ((add_le_add s1 s2).trans ?_)
  have q0 : 0 ≤ (d + ρ) / b := by positivity
  have p1 : 0 ≤ C ^ 2 * C₂ * η := by positivity
  have p2 : 0 ≤ M₀ * ((d + ρ) / b) := by positivity
  nlinarith

/-- The pairing of the commutator with a function bounded on its support. -/
private lemma entry_mid {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k) {y : Site N} {T v : Site N → ℝ}
    {M : ℝ} (hT : ∑ x, T x ^ 2 ≤ 90000 * M ^ 2 / (k : ℝ) ^ 2)
    (H : ∀ x, T x ≠ 0 → torusDist x y ≤ 3 * k ∧ |v x| ≤ M) : |∑ x, T x * v x| ≤ 2100 * M ^ 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ T fun x => if T x ≠ 0 then v x else 0
  have e1 : ∑ x, T x * (if T x ≠ 0 then v x else 0) = ∑ x, T x * v x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : T x = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [ite_eq_left h0]
  have e2 : ∑ x, (if T x ≠ 0 then v x else 0) ^ 2 ≤ M ^ 2 * (2 * (3 * k : ℕ) + 1) ^ 2 := by
    refine entry_count y (3 * k) (sq_nonneg M) fun x => ?_
    by_cases h0 : T x = 0
    · rw [ite_eq_right (not_not.2 h0), zero_pow two_ne_zero]
      split_ifs <;> positivity
    · rw [ite_eq_left h0, ite_eq_left (H x h0).1, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H x h0).2 2
  have e3 : (2 * ((3 * k : ℕ) : ℝ) + 1) ^ 2 ≤ (7 * k) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    push_cast
    linarith
  rw [e1] at cs
  refine abs_le_of_sq_le_sq (cs.trans ?_) (by positivity)
  calc _ ≤ 90000 * M ^ 2 / (k : ℝ) ^ 2 * (M ^ 2 * (7 * k) ^ 2) :=
        mul_le_mul hT (e2.trans (mul_le_mul_of_nonneg_left e3 (sq_nonneg M)))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- The dual bound for the commutator. -/
private lemma entry_dual_T : ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
    (h ρ b R a : ℝ) (Q : Finset (Site N)) (k : ℕ) (y : Site N) (T : Site N → ℝ), 0 < h → 0 < ρ →
    ρ ≤ b → b ≤ R → (C + 4) * h ≤ b → IsBox h R C Q → 2 * C * R ≤ h * N → b ≤ 32 * (h * k) →
    16 * (h * k) ≤ b → 2 * (3 * k) < N → (∀ x, torusDist x y ≤ 3 * k → x ∈ Q) →
    (∀ x, T x ≠ 0 → torusDist x y ≤ 3 * k) → 0 < a → ∑ x, T x ^ 2 ≤ 90000 * a ^ 2 / (k : ℝ) ^ 2 →
    ∀ v : Site N → ℂ, (∀ x ∉ Q, v x = 0) →
      ‖∑ x, (T x : ℂ) * v x‖ ^ 2 ≤
        K * (9600 * a) ^ 2 * (1 + Real.log (R / ρ)) * bondOn Set.univ v := by
  intro C hC
  obtain ⟨K, hK, H⟩ := entry_dual C hC
  refine ⟨K, hK, ?_⟩
  intro N _ h ρ b R a Q k y T hh hρ hρb hbR hhb hQ hN k3 k1 kN ball hT ha hsq v hv
  have hb : 0 < b := hρ.trans_le hρb
  have hhk : 0 < h * k := by linarith
  have hk : (0 : ℝ) < k := pos_of_mul_pos_right hhk hh.le
  have m : latMass h (fun x => (h ^ 2)⁻¹ * T x) ≤ (9600 * a / b) ^ 2 := by
    have e : latMass h (fun x => (h ^ 2)⁻¹ * T x) = (h ^ 2)⁻¹ * ∑ x, T x ^ 2 := by
      simp only [latMass, mul_pow, ← Finset.mul_sum]
      field_simp
    have f : 1 / (h * k) ≤ 32 / b := by
      rw [div_le_div_iff₀ hhk hb]
      linarith
    rw [e]
    calc _ ≤ (h ^ 2)⁻¹ * (90000 * a ^ 2 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 90000 * a ^ 2 * ((1 / (h * k)) ^ 2) := by field_simp
      _ ≤ 90000 * a ^ 2 * ((32 / b) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f 2) (by positivity)
      _ = _ := by ring
  have r := H N h ρ b R (9600 * a) Q k y (fun x => (h ^ 2)⁻¹ * T x) hh hρ hρb hbR hhb hQ hN k3 k1
    kN ball (fun x hx => hT x fun h0 => hx (by rw [h0, mul_zero])) (by positivity) m v hv
  have e : pairC h (fun x => (h ^ 2)⁻¹ * T x) v = ∑ x, (T x : ℂ) * v x := by
    have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [pairC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    field_simp
  rwa [e] at r

private lemma entry_close {K L δ ℓ D X : ℝ} (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hD : 0 ≤ D) (h : X ^ 2 ≤ K * (9600 * (L * δ)) ^ 2 * ℓ * D) :
    -(K * (9600 * L) ^ 2 * (δ * ℓ)) ≤ D - X := by
  set c := K * (9600 * (L * δ)) ^ 2 * ℓ with hc
  have c0 : 0 ≤ c := by positivity
  have a : X ≤ c + D := by
    refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
    nlinarith
  have : c ≤ K * (9600 * L) ^ 2 * (δ * ℓ) := by
    have e : c = K * (9600 * L) ^ 2 * ℓ * (δ * δ) := by rw [hc]; ring
    have : δ * δ ≤ δ := by nlinarith
    rw [e]
    calc _ ≤ K * (9600 * L) ^ 2 * ℓ * δ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  linarith

/-- The entry of the Dirichlet inverse of the free form with sparse absorbers, for two readings in
the hole at distance at most `d` from its centre `y`. -/
theorem free_entry : ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Patch N κ) (η b R d : ℝ) (y : Site N) (Q : Finset (Site N))
    (K : Finset κ) (l l' : κ) (g g' : Site N → ℝ) (f₀ : Site N → ℂ), 0 ≤ η → η ≤ 1 / 2 →
    p.SparseGeo C η b R Q K → (∀ x, sdist p.h x y ≤ b → x ∈ Q) →
    (∀ m ∈ K, ∀ x ∈ p.cell m, b ≤ sdist p.h x y) → 0 ≤ d → K₀ * (d + p.ρ) ≤ b →
    IsReading p.h p.ρ C η (p.cell l) g → IsReading p.h p.ρ C η (p.cell l') g' →
    (∀ x, x ∈ p.cell l ∨ x ∈ p.cell l' → sdist p.h x y ≤ d) → (∀ x ∉ Q, f₀ x = 0) →
    (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
      p.sparseForm (fun _ => 0) (fun _ => 0) 0 K f' f₀ = pairC p.h g' f') →
    (2 * Real.pi)⁻¹ * Real.log (b / (d + p.ρ)) -
        K₀ * (1 + (η + (d + p.ρ) / b) * (1 + Real.log (R / p.ρ))) ≤ (pairC p.h g f₀).re := by
  intro C hC
  have hC0 : 0 < C := by linarith
  obtain ⟨M, K₅, hM, hK₅, HU⟩ := entry_U_bounds C hC
  obtain ⟨K₁, hK₁, H₁⟩ := entry_first C hC
  obtain ⟨K₂, hK₂, H₂⟩ := entry_dual_T C hC
  refine ⟨256 + C + K₁ + 2100 * M ^ 2 + K₂ * (9600 * K₅) ^ 2, by
    have : 0 ≤ K₂ * (9600 * K₅) ^ 2 := by positivity
    have : 0 ≤ M ^ 2 := sq_nonneg M
    linarith, ?_⟩
  set K₀ := 256 + C + K₁ + 2100 * M ^ 2 + K₂ * (9600 * K₅) ^ 2 with hK₀
  have M20 : 0 ≤ M ^ 2 := sq_nonneg M
  have K₂0 : 0 ≤ K₂ * (9600 * K₅) ^ 2 := by positivity
  intro N _ κ _ _ p η b R d y Q K l l' g g' f₀ hη hη2 hG hQb hKb hd hdb hg hg' hcell hf₀ heq
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hhρ := hp.mesh_le
  have hρ : 0 < p.ρ := hh.trans_le hhρ
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hb : 0 < b := hρ.trans_le r1
  have hR : 0 < R := hb.trans_le r2
  obtain ⟨Q', hQ', hsub⟩ := hG.square
  have hq : 0 < d + p.ρ := by linarith
  have b1 : 256 * (d + p.ρ) ≤ b := le_trans (by gcongr; linarith) hdb
  have b2 : (C + 4) * p.h ≤ b := by
    calc _ ≤ K₀ * (d + p.ρ) := by gcongr <;> linarith
      _ ≤ b := hdb
  set h := p.h with hhdef
  -- the scale of the cutoff
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊b / (16 * h)⌋₊ := ⟨_, rfl⟩
  have k1 : 16 * (h * k) ≤ b := by
    have : (k : ℝ) ≤ b / (16 * h) := by rw [hk]; exact Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have k2 : b < 16 * (h * (k + 1)) := by
    have : b / (16 * h) < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have cL : ∀ {m n : ℕ}, h * m ≤ h * n → m ≤ n := fun {m n} h' => by
    exact_mod_cast le_of_mul_le_mul_left h' hh
  have k8 : 8 ≤ k := by
    have : h * ((8 : ℕ) : ℝ) < h * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : (8 : ℕ) < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_left this hh.le
    omega
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast k8
  have k3 : b ≤ 32 * (h * k) := by nlinarith
  have hN : 32 * k ≤ N := cL (by
    have : 2 * R ≤ 2 * C * R := by nlinarith
    push_cast
    linarith [hG.half])
  have near : ∀ w, w ∈ p.cell l ∨ w ∈ p.cell l' → 8 * torusDist w y ≤ k ∧ h * torusDist w y ≤ d :=
    fun w hw => by
      have a : h * torusDist w y ≤ d := hcell w hw
      exact ⟨cL (by push_cast; linarith), a⟩
  have nearg : ∀ w, g w ≠ 0 ∨ g' w ≠ 0 → 8 * torusDist w y ≤ k ∧ h * torusDist w y ≤ d :=
    fun w hw => near w (hw.imp (entry_supp hg w) (entry_supp hg' w))
  -- the potentials and the cutoff
  obtain ⟨A, hA⟩ : ∃ A, A = (2 * Real.pi)⁻¹ * Real.log (b / h) := ⟨_, rfl⟩
  have bd := HU N h p.ρ η b d k y _ _ g g' hh hhρ hη hd k3 k1 k8 hN hg hg' nearg
  have fst := H₁ N h p.ρ η b R d (p.cell l) (p.cell l') g g' hh hhρ hη hη2 hd (by linarith) r2
    (hp.box l) (hp.box l') hg hg' fun x hx w hw => by
      have a := hcell x (Or.inr hx)
      have a' := hcell w (Or.inl hw)
      have t : (torusDist x w : ℝ) ≤ torusDist x y + torusDist w y := by
        rw [entry_comm w y]
        exact_mod_cast entry_tri x y w
      simp only [sdist] at a a' ⊢
      nlinarith
  rw [← hA] at bd fst
  obtain ⟨χ, χ01, χ1, χ0, χd, χlap⟩ := entry_cutoff (N := N) (k := k) (by omega) (by omega) y
  set δ := η + (d + p.ρ) / b with hδ
  have q0 : 0 < (d + p.ρ) / b := by positivity
  have δ0 : 0 < δ := by linarith
  have δ1 : δ ≤ 1 := by
    have : (d + p.ρ) / b ≤ 1 / 2 := by rw [div_le_iff₀ hb]; linarith
    linarith
  set u : Site N → ℝ := entry_U h A g with hu
  set u' : Site N → ℝ := entry_U h A g' with hu'
  set w : Site N → ℝ := entry_U h A (fun x => g x - g' x) with hw
  have lapU : ∀ e : Site N → ℝ, (∀ x, e x ≠ 0 → 8 * torusDist x y ≤ k) → ∀ x,
      torusDist x y ≤ 8 * k → latLap 1 (entry_U h A e) x = h ^ 2 * e x := fun e he x hx =>
    entry_U_lap h A fun v hv => by
      have := he v hv
      have := entry_tri x y v
      rw [entry_comm y v] at this
      omega
  have sg : ∀ x, g x ≠ 0 → 8 * torusDist x y ≤ k := fun x hx => (nearg x (Or.inl hx)).1
  have sg' : ∀ x, g' x ≠ 0 → 8 * torusDist x y ≤ k := fun x hx => (nearg x (Or.inr hx)).1
  have sd : ∀ x, g x - g' x ≠ 0 → 8 * torusDist x y ≤ k := fun x hx => by
    by_cases h0 : g x = 0
    · exact sg' x fun h1 => hx (by rw [h0, h1, sub_zero])
    · exact sg x h0
  have harm : ∀ e : Site N → ℝ, (∀ x, e x ≠ 0 → 8 * torusDist x y ≤ k) → ∀ x,
      k / 2 < torusDist x y → torusDist x y ≤ 8 * k → latLap 1 (entry_U h A e) x = 0 :=
    fun e he x h1 h2 => by
      have : e x = 0 := by
        by_contra h0
        have := he x h0
        omega
      rw [lapU e he x h2, this, mul_zero]
  have hk1 : 1 ≤ k := by omega
  have Tu := entry_T_sq hk1 χ1 χ0 χd χlap (harm g sg) fun x h1 h2 => (bd x h1 h2).1
  have Tw := entry_T_sq hk1 χ1 χ0 χd χlap (harm _ sd) fun x h1 h2 => (bd x h1 h2).2.2
  have suppT := fun e : Site N → ℝ => entry_T_supp χ1 χ0 e
  -- the Laplacian of the cut potential
  have lapcut : ∀ e : Site N → ℝ, (∀ x, e x ≠ 0 → 8 * torusDist x y ≤ k) → ∀ x,
      latLap 1 (fun x => χ x * entry_U h A e x) x = h ^ 2 * e x - entry_T χ (entry_U h A e) x := by
    intro e he x
    rw [entry_lap_cut]
    refine congrArg (· - _) ?_
    by_cases hx : torusDist x y ≤ k + 1
    · rw [χ1 x hx, one_mul, lapU e he x (by omega)]
    · have e0 : e x = 0 := by
        by_contra h0
        have := he x h0
        omega
      rw [e0, mul_zero]
      by_cases hx' : torusDist x y ≤ 8 * k
      · rw [lapU e he x hx', e0, mul_zero, mul_zero]
      · rw [χ0 x (by omega), zero_mul]
  -- the cut potentials are test functions which meet no absorber
  have ball : ∀ x, torusDist x y ≤ 3 * k → x ∈ Q := fun x hx => hQb x (by
    have : (torusDist x y : ℝ) ≤ 3 * k := by exact_mod_cast hx
    rw [sdist]
    nlinarith)
  have cut0 : ∀ v : Site N → ℝ, ∀ x ∉ Q, ((χ x * v x : ℝ) : ℂ) = 0 := fun v x hx => by
    have : ¬torusDist x y ≤ 3 * k := fun h' => hx (ball x h')
    rw [χ0 x (by omega), zero_mul, Complex.ofReal_zero]
  have cutK : ∀ v : Site N → ℝ, ∀ m ∈ K, pairC h (p.e m) (fun x => ((χ x * v x : ℝ) : ℂ)) = 0 :=
    fun v m hm => entry_pairC_zero fun x hx => by
      have a : b ≤ h * torusDist x y := hKb m hm x (entry_supp (hp.read m) x hx)
      have : 3 * k ≤ torusDist x y := cL (by push_cast; linarith)
      rw [χ0 x this, zero_mul, Complex.ofReal_zero]
  have hh0 : h ≠ 0 := hh.ne'
  -- the first test
  have id1 : pairC h g' (fun x => ((χ x * u x : ℝ) : ℂ)) =
      pairC h g f₀ - ∑ x, (entry_T χ u x : ℂ) * f₀ x := by
    have a := heq (fun x => ((χ x * u x : ℝ) : ℂ)) (cut0 u)
    rw [entry_form0 p hh0, Finset.sum_eq_zero (s := K) fun m hm => by rw [cutK u m hm, zero_mul],
      mul_zero, sub_zero, entry_kin_symm] at a
    rw [← a, pairC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [entry_lapC_real, lapcut g sg]
    push_cast
    ring
  -- the remainder
  set s : Site N → ℂ := fun x => f₀ x - ((χ x * u' x : ℝ) : ℂ) with hs
  have s0 : ∀ x ∉ Q, s x = 0 := fun x hx => by simp only [hs, hf₀ x hx, cut0 u' x hx, sub_zero]
  have id2 : ∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
      p.sparseForm (fun _ => 0) (fun _ => 0) 0 K f' s = ∑ x, (entry_T χ u' x : ℂ) * f' x := by
    intro f' hf'
    have a := heq f' hf'
    rw [entry_form0 p hh0] at a ⊢
    have e1 : ∑ m ∈ K, pairC p.h (p.e m) f' * pairC p.h (p.e m) s =
        ∑ m ∈ K, pairC p.h (p.e m) f' * pairC p.h (p.e m) f₀ :=
      Finset.sum_congr rfl fun m hm => by
        rw [hs, entry_pairC_sub, cutK u' m hm, sub_zero]
    have e2 : ∑ x, f' x * lapC 1 s x = (∑ x, f' x * lapC 1 f₀ x) -
        ∑ x, f' x * ((h : ℂ) ^ 2 * g' x - entry_T χ u' x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := entry_lapC_real (fun x => χ x * u' x) x
      rw [lapcut g' sg'] at this
      push_cast at this
      rw [← this]
      simp only [hs, lapC]
      push_cast
      ring
    have e3 : ∑ x, f' x * ((h : ℂ) ^ 2 * g' x - entry_T χ u' x) =
        pairC h g' f' - ∑ x, (entry_T χ u' x : ℂ) * f' x := by
      rw [pairC, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, e3, ← a]
    ring
  have hD : (∑ x, (entry_T χ u' x : ℂ) * s x).re = bondOn Set.univ s := by
    rw [← entry_form0_diag p hh0 K s, id2 _ fun x hx => by rw [s0 x hx, star_zero]]
    simp only [Complex.re_sum, Complex.star_def, Complex.re_ofReal_mul, Complex.conj_re]
  -- the entry
  have Tlin : ∀ x, entry_T χ u x = entry_T χ u' x + entry_T χ w x := fun x => by
    have e : ∀ x, w x = u x - u' x := fun x => (entry_U_sub h A g g' x).symm
    simp only [entry_T, e]
    ring
  have id3 : pairC h g f₀ = pairC h g' (fun x => ((χ x * u x : ℝ) : ℂ)) +
      ((∑ x, entry_T χ u x * (χ x * u' x) : ℝ) : ℂ) + (∑ x, (entry_T χ u' x : ℂ) * s x) +
        ∑ x, (entry_T χ w x : ℂ) * s x := by
    have e1 : ∑ x, (entry_T χ u x : ℂ) * f₀ x =
        ((∑ x, entry_T χ u x * (χ x * u' x) : ℝ) : ℂ) + (∑ x, (entry_T χ u' x : ℂ) * s x) +
          ∑ x, (entry_T χ w x : ℂ) * s x := by
      rw [Complex.ofReal_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (entry_T χ u x : ℂ) = entry_T χ u' x + entry_T χ w x := by
        rw [Tlin x, Complex.ofReal_add]
      simp only [hs]
      rw [Complex.ofReal_mul, this]
      ring
    rw [id1, e1]
    ring
  have t1 : (pairC h g' (fun x => ((χ x * u x : ℝ) : ℂ))).re = latPair h g' u := by
    have : pairC h g' (fun x => ((χ x * u x : ℝ) : ℂ)) = ((latPair h g' u : ℝ) : ℂ) := by
      rw [pairC, latPair]
      push_cast
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      by_cases h0 : g' x = 0
      · simp [h0]
      · have := sg' x h0
        rw [χ1 x (by omega), Complex.ofReal_one, one_mul]
    rw [this, Complex.ofReal_re]
  -- the middle term and the last term
  have t2 : |∑ x, entry_T χ u x * (χ x * u' x)| ≤ 2100 * M ^ 2 :=
    entry_mid hk1 Tu fun x hx => by
      have a := suppT u x hx
      refine ⟨a.2, ?_⟩
      rw [abs_mul, abs_of_nonneg (χ01 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ01 x).2).trans
        (bd x (by omega) (by omega)).2.1
  have t3 : ‖∑ x, (entry_T χ w x : ℂ) * s x‖ ^ 2 ≤
      K₂ * (9600 * (K₅ * δ)) ^ 2 * (1 + Real.log (R / p.ρ)) * bondOn Set.univ s :=
    H₂ N h p.ρ b R (K₅ * δ) Q' k y (entry_T χ w) hh hρ r1 r2 b2 hQ' hG.half k3 k1 (by omega)
      (fun x hx => hsub (ball x hx)) (fun x hx => (suppT w x hx).2) (by positivity) Tw s
      fun x hx => s0 x fun h' => hx (hsub h')
  have D0 := entry_bond_nonneg s
  set D := bondOn Set.univ s
  have lR : 0 ≤ Real.log (R / p.ρ) := Real.log_nonneg ((one_le_div hρ).2 (r1.trans r2))
  set ℓ := 1 + Real.log (R / p.ρ) with hℓ
  have t4 : -(K₂ * (9600 * K₅) ^ 2 * (δ * ℓ)) ≤ D - ‖∑ x, (entry_T χ w x : ℂ) * s x‖ :=
    entry_close (by linarith) (by linarith) δ0.le δ1 D0 t3
  rw [id3, Complex.add_re, Complex.add_re, Complex.add_re, t1, Complex.ofReal_re, hD]
  have t5 := (abs_le.1 (Complex.abs_re_le_norm (∑ x, (entry_T χ w x : ℂ) * s x))).1
  have t6 := (abs_le.1 t2).1
  have ℓ0 : 0 ≤ ℓ := by linarith
  have t7 : K₁ * (1 + η * ℓ) + 2100 * M ^ 2 + K₂ * (9600 * K₅) ^ 2 * (δ * ℓ) ≤
      K₀ * (1 + δ * ℓ) := by
    have a1 : η * ℓ ≤ δ * ℓ := by gcongr; linarith
    have a2 : 0 ≤ δ * ℓ := by positivity
    have a3 : K₁ * (1 + η * ℓ) ≤ K₁ * (1 + δ * ℓ) := by gcongr
    have a4 : 0 ≤ (256 + C + 2100 * M ^ 2) * (δ * ℓ) := by positivity
    rw [hK₀]
    linarith
  linarith


/-! ### Solutions of the Dirichlet problem -/

section Solve

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Poincaré inequality for functions zero off a rectangle that covers at most half of the torus
in the first direction. -/
private lemma entry_poincare {h R C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h R C Q)
    (hN : 2 * C * R ≤ h * N) {f : Site N → ℂ} (hf : ∀ x ∉ Q, f x = 0) :
    massOn h Set.univ f ≤ (C * R) ^ 2 * bondOn Set.univ f := by
  obtain ⟨a, m, m₂, rfl, h1, -, -, -, -, u1, -, -⟩ := hQ
  have m2 : 2 * m ≤ N := by
    have : h * ((2 * m : ℕ) : ℝ) ≤ h * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left this hh
  set d : Site N → ℝ := fun x => ‖f (x + (1, 0)) - f x‖ ^ 2 with hd
  have out : ∀ x ∈ latBox a m m₂, f (x + ((m : ZMod N), 0)) = 0 := by
    intro x hx
    refine hf _ fun hx' => ?_
    simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hx'
    obtain ⟨i, ⟨i1, -⟩, rfl⟩ := hx
    obtain ⟨j, ⟨j1, -⟩, e⟩ := hx'
    have e1 := congrArg Prod.fst e
    simp only [Prod.fst_add, add_assoc] at e1
    have e2 : ((j.1 : ℕ) : ZMod N) = ((i.1 + m : ℕ) : ZMod N) := by
      push_cast
      exact add_left_cancel e1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at e2
    omega
  have step : ∀ x, ‖f x‖ ^ 2 ≤ m * ∑ k ∈ Finset.range m, d (x + ((k : ZMod N), 0)) := by
    intro x
    by_cases hx : x ∈ latBox a m m₂
    · have tel := Finset.sum_range_sub (fun k : ℕ => f (x + ((k : ZMod N), 0))) m
      have z0 : x + (((0 : ℕ) : ZMod N), 0) = x := by ext <;> simp
      rw [out x hx, z0, zero_sub] at tel
      have e : ∀ k : ℕ, x + (((k + 1 : ℕ) : ZMod N), 0) = x + ((k : ZMod N), 0) + (1, 0) := by
        intro k
        ext <;> simp [add_assoc]
      have n1 : ‖f x‖ ≤ ∑ k ∈ Finset.range m,
          ‖f (x + ((k : ZMod N), 0) + (1, 0)) - f (x + ((k : ZMod N), 0))‖ := by
        rw [← norm_neg, ← tel]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        rw [e]
      have n2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ)) fun k =>
        ‖f (x + ((k : ZMod N), 0) + (1, 0)) - f (x + ((k : ZMod N), 0))‖
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at n2
      exact (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans n2
    · rw [hf x hx, norm_zero, sq, mul_zero]
      have : 0 ≤ ∑ k ∈ Finset.range m, d (x + ((k : ZMod N), 0)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
  have tot : ∑ x, ‖f x‖ ^ 2 ≤ (m : ℝ) ^ 2 * bondOn Set.univ f := by
    calc _ ≤ ∑ x, m * ∑ k ∈ Finset.range m, d (x + ((k : ZMod N), 0)) :=
          Finset.sum_le_sum fun x _ => step x
      _ = m * ∑ k ∈ Finset.range m, ∑ x, d x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun k _ => entry_shift_sum d _)
      _ = (m : ℝ) ^ 2 * ∑ x, d x := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [entry_bond]
          exact Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _)
  have h0 : 0 ≤ h * (m : ℝ) := by positivity
  have em : massOn h Set.univ f = h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by simp [massOn]
  rw [em]
  calc _ ≤ h ^ 2 * ((m : ℝ) ^ 2 * bondOn Set.univ f) := by gcongr
    _ = (h * m) ^ 2 * bondOn Set.univ f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 u1 2) (entry_bond_nonneg f)

/-- The operator of the form with sparse absorbers. -/
def entry_op (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (g : Site N → ℂ) (x : Site N) : ℂ :=
  (p.h : ℂ) ^ 2 * (lapC p.h g x + ((V x : ℂ) - (ε : ℂ) * Complex.I) * g x) +
    ∑ l, (z l - if l ∈ K then Complex.I else 0) * ((p.h : ℂ) ^ 2 * p.e l x * pairC p.h (p.e l) g)

private lemma entry_op_form (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (f g : Site N → ℂ) : p.sparseForm V z ε K f g = ∑ x, f x * entry_op p V z ε K g x := by
  simp only [Patch.sparseForm, entry_op, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ _ ?_ ?_
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pairC, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

private lemma entry_op_add (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (f g : Site N → ℂ) (x : Site N) :
    entry_op p V z ε K (f + g) x = entry_op p V z ε K f x + entry_op p V z ε K g x := by
  have h1 : ∀ l, pairC p.h (p.e l) (f + g) = pairC p.h (p.e l) f + pairC p.h (p.e l) g :=
    fun l => by simp [pairC, mul_add, Finset.sum_add_distrib]
  simp only [entry_op, h1, lapC, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma entry_op_smul (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (c : ℂ) (g : Site N → ℂ) (x : Site N) :
    entry_op p V z ε K (c • g) x = c * entry_op p V z ε K g x := by
  have h1 : ∀ l, pairC p.h (p.e l) (c • g) = c * pairC p.h (p.e l) g := fun l => by
    simp only [pairC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [entry_op, h1, lapC, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun l _ => ?_) <;> ring

/-- Existence of the solution with zero values off `Q`, from uniqueness. -/
private lemma entry_solve (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    {Q : Finset (Site N)} (H : ∀ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) →
      (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) → p.sparseForm V z ε K f' f = 0) → ∀ x, f x = 0)
    (e : Site N → ℝ) : ∃ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) ∧ ∀ f' : Site N → ℂ,
      (∀ x ∉ Q, f' x = 0) → p.sparseForm V z ε K f' f = pairC p.h e f' := by
  let L : (Site N → ℂ) →ₗ[ℂ] (Site N → ℂ) :=
    { toFun := fun g x => if x ∈ Q then entry_op p V z ε K g x else g x
      map_add' := fun f g => by
        ext x; simp only [Pi.add_apply, entry_op_add]; split_ifs <;> rfl
      map_smul' := fun c g => by
        ext x; simp only [Pi.smul_apply, entry_op_smul, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> rfl }
  have hL : ∀ g x, L g x = if x ∈ Q then entry_op p V z ε K g x else g x := fun _ _ => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    refine funext (H g (fun x hx => ?_) fun f' hf' => ?_)
    · have := congrFun hg x
      rwa [hL, ite_eq_right hx] at this
    · rw [entry_op_form]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ Q
      · have := congrFun hg x
        rw [hL, ite_eq_left hx] at this
        rw [this, Pi.zero_apply, mul_zero]
      · rw [hf' x hx, zero_mul]
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun x =>
    if x ∈ Q then (p.h : ℂ) ^ 2 * e x else 0
  refine ⟨f, fun x hx => ?_, fun f' hf' => ?_⟩
  · have := congrFun hf x
    rwa [hL, ite_eq_right hx, ite_eq_right hx] at this
  · rw [entry_op_form, pairC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Q
    · have := congrFun hf x
      rw [hL, ite_eq_left hx, ite_eq_left hx] at this
      rw [this]
      ring
    · rw [hf' x hx]
      ring

omit [Fintype κ] [DecidableEq κ] in
/-- A function without kinetic energy which is zero off the domain is zero. -/
private lemma entry_zero {h R C : ℝ} (hh : 0 < h) {Q Q' : Finset (Site N)} (hQ : IsBox h R C Q')
    (hsub : Q ⊆ Q') (hN : 2 * C * R ≤ h * N) {f : Site N → ℂ} (hf : ∀ x ∉ Q, f x = 0)
    (h0 : bondOn Set.univ f ≤ 0) (x : Site N) : f x = 0 := by
  have a := entry_poincare hh hQ hN (f := f) fun x hx => hf x fun h' => hx (hsub h')
  rw [le_antisymm h0 (entry_bond_nonneg f), mul_zero] at a
  have em : massOn h Set.univ f = h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by simp [massOn]
  rw [em] at a
  have b : ∑ x, ‖f x‖ ^ 2 ≤ 0 := by
    by_contra hc
    exact absurd a (not_le.2 (mul_pos (pow_pos hh 2) (not_le.1 hc)))
  have c := Finset.single_le_sum (fun x _ => sq_nonneg ‖f x‖) (Finset.mem_univ x)
  have d : ‖f x‖ ^ 2 ≤ 0 := c.trans b
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm d (sq_nonneg _)))

end Solve

/-! ### The cutoff on the collar -/

/-- A cutoff of slope `1/R`, one near `y` and zero from the distance `9 R / 10` on, which is
constant on the support of each reading in a cell. -/
private lemma entry_flat {N : ℕ} [NeZero N] {κ : Type*} [Finite κ] {C η R : ℝ} (hC : 1 ≤ C)
    {p : Patch N κ} (hp : IsPatch C η p) (y : Site N) (hR : 20 * (C * p.ρ) ≤ R) :
    ∃ χ : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, sdist p.h x y ≤ 3 / 5 * R → χ x = 1) ∧
      (∀ x, 9 / 10 * R ≤ sdist p.h x y → χ x = 0) ∧
      (∀ l e, IsReading p.h p.ρ C η (p.cell l) e → ∃ m : ℝ, ∀ x, e x ≠ 0 → χ x = m) ∧
      ∀ v : Site N, v = (1, 0) ∨ v = (0, 1) → ∀ x,
        |χ (x + v) - χ x| ≤ 4 * (1 + C ^ 2) * p.h / R := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have stri : ∀ x y z : Site N, sdist p.h x z ≤ sdist p.h x y + sdist p.h y z := fun x y z => by
    have : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast entry_tri x y z
    simp only [sdist]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left this hh.le
  have scomm : ∀ x y : Site N, sdist p.h x y = sdist p.h y x := fun x y => by
    rw [sdist, entry_comm, ← sdist]
  have s0 : ∀ x y : Site N, 0 ≤ sdist p.h x y := fun x y => mul_nonneg hh.le (Nat.cast_nonneg _)
  have sself : ∀ x : Site N, sdist p.h x x = 0 := fun x => by
    rw [sdist, entry_self, Nat.cast_zero, mul_zero]
  -- the inner part of a cell
  set W : κ → Set (Site N) := fun l => {x | ∀ z ∉ p.cell l, p.ρ / C ≤ sdist p.h x z} with hW
  have Wcell : ∀ l, ∀ x ∈ W l, x ∈ p.cell l := fun l x hx => by
    by_contra h0
    have a := hx x h0
    rw [sself] at a
    exact absurd a (not_le.2 (by positivity))
  have Wread : ∀ l e, IsReading p.h p.ρ C η (p.cell l) e → ∀ x, e x ≠ 0 → x ∈ W l :=
    fun l e he x hx z hz => he.margin x hx z hz
  set D : Site N → ℝ := fun x => sdist p.h x y with hD
  have hW' : ∀ l, ∃ (yl : Site N) (δ : Site N → ℝ), (W l).Nonempty →
      (yl ∈ W l ∧ ∀ x ∈ W l, D yl ≤ D x) ∧
        ∀ x, (∀ z ∈ W l, δ x ≤ sdist p.h x z) ∧ ∃ z ∈ W l, δ x = sdist p.h x z := fun l => by
    by_cases hne : (W l).Nonempty
    · obtain ⟨yl, h1, h2⟩ := Set.exists_min_image (W l) D (Set.toFinite _) hne
      have H : ∀ x, ∃ z ∈ W l, ∀ z' ∈ W l, sdist p.h x z ≤ sdist p.h x z' := fun x =>
        Set.exists_min_image (W l) (sdist p.h x) (Set.toFinite _) hne
      choose z hz hm using H
      exact ⟨yl, fun x => sdist p.h x (z x), fun _ => ⟨⟨h1, h2⟩, fun x => ⟨hm x, z x, hz x, rfl⟩⟩⟩
    · exact ⟨y, fun _ => 0, fun h' => absurd h' hne⟩
  choose yl δ hδ using hW'
  set J : Type _ := {l : κ // (W l).Nonempty} with hJ
  have diam : ∀ l, ∀ x ∈ W l, ∀ z ∈ W l, sdist p.h x z ≤ C * p.ρ := fun l x hx z hz =>
    entry_diam hh (hp.box l) (Wcell l x hx) (Wcell l z hz)
  have δ0 : ∀ (l : J) x, 0 ≤ δ l x := fun l x => by
    obtain ⟨z, -, e⟩ := ((hδ l l.property).2 x).2
    rw [e]
    exact s0 _ _
  have δlip : ∀ (l : J) x z, δ l x ≤ δ l z + sdist p.h x z := fun l x z => by
    obtain ⟨w, hw, e⟩ := ((hδ l l.property).2 z).2
    have a := ((hδ l l.property).2 x).1 w hw
    have b := stri x z w
    linarith
  have cmp : ∀ (l : J) x, D x ≤ D (yl l) + δ l x + C * p.ρ := fun l x => by
    obtain ⟨z, hz, e⟩ := ((hδ l l.property).2 x).2
    have a := stri x z y
    have b := stri z (yl l) y
    have c := diam l z hz _ (hδ l l.property).1.1
    change sdist p.h x y ≤ sdist p.h (yl l) y + _ + _
    linarith
  have H : ∀ x, ∃ v : ℝ, v ≤ D x ∧ (∀ l : J, v ≤ D (yl l) + (1 + C ^ 2) * δ l x) ∧
      (v = D x ∨ ∃ l : J, v = D (yl l) + (1 + C ^ 2) * δ l x) := fun x => by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option J =>
      o.elim (D x) fun l => D (yl l) + (1 + C ^ 2) * δ l x
    refine ⟨_, ho none, fun l => ho (some l), ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some l => exact Or.inr ⟨l, rfl⟩
  choose φ h1 h2 h3 using H
  have φlow : ∀ x, D x - C * p.ρ ≤ φ x := fun x => by
    have : 0 < C * p.ρ := by positivity
    rcases h3 x with e | ⟨l, e⟩ <;> rw [e]
    · linarith
    · have := cmp l x
      have := mul_nonneg (sq_nonneg C) (δ0 l x)
      linarith
  have φlip : ∀ x z, φ x ≤ φ z + (1 + C ^ 2) * sdist p.h x z := fun x z => by
    have d0 := s0 x z
    have : 0 ≤ C ^ 2 * sdist p.h x z := by positivity
    rcases h3 z with e | ⟨l, e⟩ <;> rw [e]
    · have a := h1 x
      have b : D x ≤ sdist p.h x z + D z := stri x z y
      linarith
    · have a := h2 x l
      have : (1 + C ^ 2) * δ l x ≤ (1 + C ^ 2) * (δ l z + sdist p.h x z) :=
        mul_le_mul_of_nonneg_left (δlip l x z) (by positivity)
      linarith
  have φW : ∀ (l : J), ∀ x ∈ W l, φ x = D (yl l) := fun l x hx => by
    have a := ((hδ l l.property).2 x).1 x hx
    rw [sself] at a
    have b : δ l x = 0 := le_antisymm a (δ0 l x)
    have c := h2 x l
    rw [b, mul_zero, add_zero] at c
    refine le_antisymm c ?_
    rcases h3 x with e | ⟨m, e⟩ <;> rw [e]
    · exact (hδ l l.property).1.2 x hx
    · by_cases hlm : m = l
      · rw [hlm, b, mul_zero, add_zero]
      · obtain ⟨z, hz, e'⟩ := ((hδ m m.property).2 x).2
        have hxm : x ∉ p.cell m := fun h' =>
          Finset.disjoint_left.1 (hp.disj m l fun h' => hlm (Subtype.ext h')) h' (Wcell l x hx)
        have d := hz x hxm
        rw [scomm, ← e', div_le_iff₀ hC0] at d
        have := cmp m x
        have := (hδ l l.property).1.2 x hx
        nlinarith
  set cl : ℝ → ℝ := fun u => max 0 (min 1 u) with hcl
  have cl0 : ∀ u, u ≤ 0 → cl u = 0 := fun u hu => max_eq_left ((min_le_right _ _).trans hu)
  have cl1 : ∀ u, 1 ≤ u → cl u = 1 := fun u hu => by
    simp only [hcl, min_eq_left hu, max_eq_right zero_le_one]
  have cllip : ∀ u v, |cl u - cl v| ≤ |u - v| := fun u v => by
    simp only [hcl]
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine ⟨fun x => cl ((17 / 20 * R - φ x) / (R / 4)), fun x => ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, fun x hx => ?_, fun x hx => ?_, fun l e he => ?_,
    fun v hv x => ?_⟩
  · refine cl1 _ ?_
    rw [le_div_iff₀ (by positivity)]
    have : φ x ≤ sdist p.h x y := h1 x
    linarith
  · refine cl0 _ (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have : sdist p.h x y - C * p.ρ ≤ φ x := φlow x
    linarith
  · by_cases hne : (W l).Nonempty
    · exact ⟨_, fun x hx => by dsimp only; rw [φW ⟨l, hne⟩ x (Wread l e he x hx)]⟩
    · exact ⟨0, fun x hx => absurd ⟨x, Wread l e he x hx⟩ hne⟩
  · refine (cllip _ _).trans ?_
    have st : sdist p.h (x + v) x ≤ p.h := by
      have a := (entry_step x x (v := v) (by rcases hv with rfl | rfl <;> simp)).1
      rw [entry_self] at a
      have : (torusDist (x + v) x : ℝ) ≤ 1 := by exact_mod_cast a
      rw [sdist]
      nlinarith
    have a1 := φlip (x + v) x
    have a2 := φlip x (x + v)
    rw [scomm x] at a2
    have a3 : (1 + C ^ 2) * sdist p.h (x + v) x ≤ (1 + C ^ 2) * p.h := by gcongr
    rw [← sub_div, abs_div, abs_of_pos (show 0 < R / 4 by positivity),
      div_le_div_iff₀ (by positivity) hR0]
    have a4 : |17 / 20 * R - φ (x + v) - (17 / 20 * R - φ x)| ≤ (1 + C ^ 2) * p.h :=
      abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ (1 + C ^ 2) * p.h * R := by gcongr
      _ = _ := by ring

/-! ### The equation of the cut solution -/

section Cutting

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Cauchy-Schwarz inequality for sums of products of norms. -/
private lemma entry_cs {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑ i ∈ s, f i ^ 2 ≤ A ^ 2) (h2 : ∑ i ∈ s, g i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, f i * g i ≤ A * B := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (Finset.sum_mul_sq_le_sq_mul_sq s f g).trans ?_
  rw [mul_pow]
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- The commutator with a cutoff is antisymmetric on the bonds. -/
private lemma entry_anti (χ : Site N → ℝ) (f v : Site N → ℂ) :
    ∑ x, f x * (lapC 1 (fun x => (χ x : ℂ) * v x) x - χ x * lapC 1 v x) =
      ∑ x, (((χ (x + (1, 0)) - χ x : ℝ) : ℂ) *
          ((f (x + (1, 0)) - f x) * v x - f x * (v (x + (1, 0)) - v x)) +
        ((χ (x + (0, 1)) - χ x : ℝ) : ℂ) *
          ((f (x + (0, 1)) - f x) * v x - f x * (v (x + (0, 1)) - v x))) := by
  have e1 : ∑ x, f x * (lapC 1 (fun x => (χ x : ℂ) * v x) x - χ x * lapC 1 v x) =
      (∑ x, f x * lapC 1 (fun x => (χ x : ℂ) * v x) x) - ∑ x, (f x * χ x) * lapC 1 v x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, entry_kin f, entry_kin (fun x => f x * χ x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- The commutator as a forcing in the dual of the bond norm. -/
private lemma entry_force {h a P Γ : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ)
    {Y : Set (Site N)} {χ : Site N → ℝ} {f v : Site N → ℂ}
    (hχ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x, |χ (x + e) - χ x| ≤ a * h ∧
      (χ (x + e) - χ x ≠ 0 → x ∈ Y ∧ x + e ∈ Y))
    (hf : massOn h Set.univ f ≤ P ^ 2 * bondOn Set.univ f)
    (hv : bondOn Y v + massOn h Y v ≤ Γ ^ 2) :
    ‖∑ x, f x * (lapC 1 (fun x => (χ x : ℂ) * v x) x - χ x * lapC 1 v x)‖ ≤
      2 * a * (1 + P) * Γ * Real.sqrt (bondOn Set.univ f) := by
  classical
  have D0 := entry_bond_nonneg f
  set D := bondOn Set.univ f with hD
  have rD := Real.sq_sqrt D0
  set r := Real.sqrt D
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have B0 : 0 ≤ bondOn Y v := by
    rw [bondOn]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have M0 : 0 ≤ massOn h Y v := by
    rw [massOn]
    exact mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have mf : ∑ x, ‖f x‖ ^ 2 ≤ (P * r / h) ^ 2 := by
    have em : massOn h Set.univ f = h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by simp [massOn]
    rw [em, ← rD] at hf
    rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
    linarith
  have mv : ∑ x, (if x ∈ Y then ‖v x‖ else 0) ^ 2 ≤ (Γ / h) ^ 2 := by
    have e : ∑ x, (if x ∈ Y then ‖v x‖ else 0) ^ 2 = ∑ x, if x ∈ Y then ‖v x‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have : h ^ 2 * (∑ x, if x ∈ Y then ‖v x‖ ^ 2 else 0) ≤ Γ ^ 2 := by
      have : massOn h Y v ≤ Γ ^ 2 := by linarith
      rw [massOn] at this
      convert this
    rw [e, div_pow, le_div_iff₀ (by positivity)]
    linarith
  -- one direction
  have one : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ x, ‖((χ (x + e) - χ x : ℝ) : ℂ) * ((f (x + e) - f x) * v x - f x * (v (x + e) - v x))‖ ≤
        a * (1 + P) * Γ * r := by
    intro e he
    have gf : ∑ x, ‖f (x + e) - f x‖ ^ 2 ≤ r ^ 2 := by
      rw [rD, hD, entry_bond]
      refine Finset.sum_le_sum fun x _ => ?_
      rcases he with rfl | rfl
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have gv : ∑ x, (if x ∈ Y ∧ x + e ∈ Y then ‖v (x + e) - v x‖ else 0) ^ 2 ≤ Γ ^ 2 := by
      refine le_trans ?_ (show bondOn Y v ≤ Γ ^ 2 by linarith)
      rw [bondOn]
      refine Finset.sum_le_sum fun x _ => ?_
      have k : ∀ e : Site N, (if x ∈ Y ∧ x + e ∈ Y then ‖v (x + e) - v x‖ else 0) ^ 2 =
          if x ∈ Y ∧ x + e ∈ Y then ‖v (x + e) - v x‖ ^ 2 else 0 := fun e => by
        split_ifs <;> simp
      rw [k]
      rcases he with rfl | rfl
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by split_ifs <;> positivity))
        congr
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by split_ifs <;> positivity))
        congr
    have pt : ∀ x, ‖((χ (x + e) - χ x : ℝ) : ℂ) *
        ((f (x + e) - f x) * v x - f x * (v (x + e) - v x))‖ ≤
        a * h * (‖f (x + e) - f x‖ * (if x ∈ Y then ‖v x‖ else 0) +
          ‖f x‖ * if x ∈ Y ∧ x + e ∈ Y then ‖v (x + e) - v x‖ else 0) := by
      intro x
      obtain ⟨h1, h2⟩ := hχ e he x
      by_cases h0 : χ (x + e) - χ x = 0
      · rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
        refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (norm_nonneg _) ?_)
          (mul_nonneg (norm_nonneg _) ?_)) <;> split_ifs <;> positivity
      · have h3 := h2 h0
        rw [ite_eq_left h3.1, ite_eq_left h3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul h1 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
        rw [norm_mul, norm_mul]
    refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have c1 := entry_cs Finset.univ (fun x => ‖f (x + e) - f x‖)
      (fun x => if x ∈ Y then ‖v x‖ else 0) r0 (by positivity) gf mv
    have c2 := entry_cs Finset.univ (fun x => ‖f x‖)
      (fun x => if x ∈ Y ∧ x + e ∈ Y then ‖v (x + e) - v x‖ else 0) (by positivity) hΓ mf gv
    calc _ ≤ a * h * (r * (Γ / h) + P * r / h * Γ) := by gcongr
      _ = _ := by field_simp
  rw [entry_anti]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ x, (‖((χ (x + (1, 0)) - χ x : ℝ) : ℂ) *
          ((f (x + (1, 0)) - f x) * v x - f x * (v (x + (1, 0)) - v x))‖ +
        ‖((χ (x + (0, 1)) - χ x : ℝ) : ℂ) *
          ((f (x + (0, 1)) - f x) * v x - f x * (v (x + (0, 1)) - v x))‖) :=
        Finset.sum_le_sum fun x _ => norm_add_le _ _
    _ ≤ a * (1 + P) * Γ * r + a * (1 + P) * Γ * r := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (one _ (Or.inl rfl)) (one _ (Or.inr rfl))
    _ = _ := by ring

/-- A row of `h² (L_h + V)`. -/
private lemma entry_row {h : ℝ} (hh : h ≠ 0) (V : Site N → ℝ) (v : Site N → ℂ) (x : Site N) :
    ∑ y, latForm h V x y * v y = (h : ℂ) ^ 2 * (lapC h v x + (V x : ℂ) * v x) := by
  have hhop : ∑ y, hopping N x y * v y =
      v (x + (1, 0)) + v (x - (1, 0)) + v (x + (0, 1)) + v (x - (0, 1)) := by
    simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ y, latForm h V x y * v y = (4 * if x = y then v y else 0) - hopping N x y * v y +
      if x = y then ((h ^ 2 * V x : ℝ) : ℂ) * v y else 0 := fun y => by
    simp only [latForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have h0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hhop,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, lapC]
  push_cast
  field_simp

/-- The equation of the pencil on the cells in `T`, with the coefficients displayed. -/
private lemma entry_pencil {C η ε : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hε : 0 < ε)
    {T : Finset κ} {z₀ : ℂ} {Z : Matrix (Site N) (Site N) ℂ} (hZ : p.IsExt T z₀ Z) {z : κ → ℂ}
    (hz : ∀ l, (z l).im ≤ 0) (e : Site N → ℝ) (x : Site N) (hx : x ∈ p.regionOf T) :
    let v : Site N → ℂ := Matrix.mulVec (arrG (p.matOf ε Z) (p.colsOf T) z) fun x =>
      ((p.h ^ 2 * e x : ℝ) : ℂ)
    lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x = e x -
      z₀ * pairC p.h p.o v * p.o x - ∑ l ∈ T, z l * pairC p.h (p.e l) v * p.e l x := by
  intro v
  have hh := hp.mesh_pos
  have hH := (ext_solves hp hε hZ).1
  have hu := (arr_isUnit (by positivity) hH (p.colsOf T) hz).1
  have hAv : Matrix.mulVec (arrA (p.matOf ε Z) (p.colsOf T) z) v =
      fun x => ((p.h ^ 2 * e x : ℝ) : ℂ) := by
    simp only [v, arrG]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have read : ∀ l ∈ T, ∑ y, (p.colsOf T y l : ℂ) * v y = pairC p.h (p.e l) v := fun l hl => by
    simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hl, pairC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by push_cast; ring
  have row := congrFun hAv x
  have r1 : Matrix.mulVec (arrA (p.matOf ε Z) (p.colsOf T) z) v x =
      (∑ y, Z x y * v y) - ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * v x +
        ∑ l ∈ T, (p.h : ℂ) ^ 2 * p.e l x * (z l * pairC p.h (p.e l) v) := by
    have s1 : Matrix.mulVec (colC (p.colsOf T) * Matrix.diagonal z *
        Matrix.transpose (colC (p.colsOf T))) v x =
        ∑ l, (p.colsOf T x l : ℂ) * (z l * ∑ y, (p.colsOf T y l : ℂ) * v y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, colC, Matrix.map_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [arrA, Matrix.add_mulVec, Pi.add_apply, s1, Patch.matOf, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    refine congrArg _ ?_
    rw [← Finset.sum_subset (Finset.subset_univ T) fun l _ hl => by
      simp only [Patch.colsOf, Matrix.of_apply, ite_eq_right hl, Complex.ofReal_zero, zero_mul]]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [read l hl]
    simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hl]
    push_cast
    ring
  have r2 : ∑ y, Z x y * v y = (p.h : ℂ) ^ 2 * (lapC p.h v x + (p.V x : ℂ) * v x) +
      z₀ * (p.h : ℂ) ^ 2 * p.o x * pairC p.h p.o v := by
    rw [← entry_row hh.ne', pairC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hZ.loc x hx y]
    push_cast
    ring
  rw [r1, r2] at row
  have h2 : (p.h : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hh.ne')
  refine mul_left_cancel₀ h2 ?_
  have s2 : (p.h : ℂ) ^ 2 * ∑ l ∈ T, z l * pairC p.h (p.e l) v * p.e l x =
      ∑ l ∈ T, (p.h : ℂ) ^ 2 * p.e l x * (z l * pairC p.h (p.e l) v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [mul_sub, s2]
  push_cast at row
  linear_combination row

private lemma entry_pair_flat {h m : ℝ} {e w : Site N → ℝ} (hw : ∀ x, e x ≠ 0 → w x = m)
    (f : Site N → ℂ) : pairC h e (fun x => (w x : ℂ) * f x) = (m : ℂ) * pairC h e f := by
  simp only [pairC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : e x = 0
  · rw [hx, Complex.ofReal_zero]; ring
  · rw [hw x hx]; ring

/-- The form at the cut solution: the source, the central term and the commutator. -/
private lemma entry_test {C η ε : ℝ} {p : Patch N κ} (hp : IsPatch C η p) {T K : Finset κ}
    {Q : Finset (Site N)} (hcells : ∀ l, p.cell l ⊆ Q ∨ Disjoint (p.cell l) Q)
    (hQT : ∀ x ∈ Q, x ∈ p.regionOf T) {z₀ : ℂ} {z : κ → ℂ} {e : Site N → ℝ} {v : Site N → ℂ}
    (heq : ∀ x ∈ p.regionOf T, lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x = e x -
      z₀ * pairC p.h p.o v * p.o x -
        ∑ l ∈ T, (z l - if l ∈ K then Complex.I else 0) * pairC p.h (p.e l) v * p.e l x)
    {χ : Site N → ℝ} (he : ∀ x, e x ≠ 0 → χ x = 1)
    (hflat : ∀ l e, IsReading p.h p.ρ C η (p.cell l) e → ∃ m : ℝ, ∀ x, e x ≠ 0 → χ x = m)
    {f : Site N → ℂ} (hf : ∀ x ∉ Q, f x = 0) :
    p.sparseForm p.V z ε K f (fun x => (χ x : ℂ) * v x) = pairC p.h e f -
      z₀ * pairC p.h p.o f * pairC p.h p.o (fun x => (χ x : ℂ) * v x) +
        ∑ x, f x * (lapC 1 (fun x => (χ x : ℂ) * v x) x - χ x * lapC 1 v x) := by
  have hh := hp.mesh_pos
  set c : κ → ℂ := fun l => z l - if l ∈ K then Complex.I else 0 with hc
  -- the cells outside `T` do not meet the domain
  have out : ∀ l ∉ T, pairC p.h (p.e l) f = 0 := by
    intro l hl
    refine entry_pairC_zero fun x hx => ?_
    have hxl := entry_supp (hp.read l) x hx
    rcases hcells l with h' | h'
    · obtain ⟨m, hm, hxm⟩ := hQT x (h' hxl)
      have hlm : l ≠ m := by rintro rfl; exact hl hm
      exact absurd hxm (Finset.disjoint_left.1 (hp.disj l m hlm) hxl)
    · exact hf x (Finset.disjoint_left.1 h' hxl)
  have sT : ∑ l, c l * (pairC p.h (p.e l) f * pairC p.h (p.e l) fun x => (χ x : ℂ) * v x) =
      ∑ l ∈ T, c l * (pairC p.h (p.e l) f * pairC p.h (p.e l) fun x => (χ x : ℂ) * v x) :=
    (Finset.sum_subset (Finset.subset_univ T) fun l _ hl => by
      rw [out l hl, zero_mul, mul_zero]).symm
  -- a coefficient may be moved to the other factor
  have move : ∀ (l : κ) (e : Site N → ℝ), IsReading p.h p.ρ C η (p.cell l) e →
      pairC p.h e f * pairC p.h e (fun x => (χ x : ℂ) * v x) =
        pairC p.h e v * pairC p.h e fun x => (χ x : ℂ) * f x := by
    intro l e he
    obtain ⟨m, hm⟩ := hflat l e he
    rw [entry_pair_flat hm, entry_pair_flat hm]
    ring
  obtain ⟨lo, hlo⟩ := hp.read_o
  have src : pairC p.h e f = pairC p.h e fun x => (χ x : ℂ) * f x := by
    rw [entry_pair_flat (m := 1) he, Complex.ofReal_one, one_mul]
  have sw : ∀ e : Site N → ℝ, pairC p.h e (fun x => (χ x : ℂ) * f x) =
      (p.h : ℂ) ^ 2 * ∑ x, f x * χ x * e x := fun e => by
    rw [pairC]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  -- the equation against `χ f`
  have main : (p.h : ℂ) ^ 2 * ∑ x, f x * χ x *
      (lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x) =
      pairC p.h e f - z₀ * (pairC p.h p.o f * pairC p.h p.o fun x => (χ x : ℂ) * v x) -
        ∑ l ∈ T, c l * (pairC p.h (p.e l) f * pairC p.h (p.e l) fun x => (χ x : ℂ) * v x) := by
    have e1 : ∑ x, f x * χ x * (lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x) =
        ∑ x, (f x * χ x * e x - z₀ * pairC p.h p.o v * (f x * χ x * p.o x) -
          ∑ l ∈ T, c l * pairC p.h (p.e l) v * (f x * χ x * p.e l x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ Q
      · rw [heq x (hQT x hx), mul_sub, mul_sub, Finset.mul_sum]
        refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun l _ => by simp only [hc]; ring)
      · simp [hf x hx]
    rw [e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm, mul_sub, mul_sub,
      ← Finset.mul_sum, src, sw, move lo p.o hlo, sw]
    refine congrArg₂ _ (by ring) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [move l _ (hp.read l), sw, ← Finset.mul_sum]
    ring
  have comm : (p.h : ℂ) ^ 2 * ∑ x, f x * (lapC p.h (fun x => (χ x : ℂ) * v x) x +
      ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * (χ x * v x)) =
      (p.h : ℂ) ^ 2 * (∑ x, f x * χ x *
        (lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x)) +
        ∑ x, f x * (lapC 1 (fun x => (χ x : ℂ) * v x) x - χ x * lapC 1 v x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← entry_lapC_one hh.ne', ← entry_lapC_one hh.ne']
    ring
  have sT' : ∑ l, (z l - if l ∈ K then Complex.I else 0) *
      (pairC p.h (p.e l) f * pairC p.h (p.e l) fun x => (χ x : ℂ) * v x) =
      ∑ l ∈ T, c l * (pairC p.h (p.e l) f * pairC p.h (p.e l) fun x => (χ x : ℂ) * v x) := sT
  rw [Patch.sparseForm, sT', comm, main]
  ring

end Cutting

/-! ### Responses to a reading and to the forcing on the collar -/

/-- The exponential factor of the decay. -/
def entry_E (c b ρ s : ℝ) : ℝ :=
  Real.exp (-(c * s / (b * Real.sqrt (1 + Real.log (b / ρ)))))

private lemma entry_E_add (c b ρ s t : ℝ) :
    entry_E c b ρ s * entry_E c b ρ t = entry_E c b ρ (s + t) := by
  rw [entry_E, entry_E, entry_E, ← Real.exp_add]
  refine congrArg _ ?_
  ring

private lemma entry_E_anti {c b ρ s t : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (h : s ≤ t) :
    entry_E c b ρ t ≤ entry_E c b ρ s := by
  refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact mul_le_mul_of_nonneg_left h hc

private lemma entry_E_le {c b ρ s : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    entry_E c b ρ s ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- Solutions of the Dirichlet problem with a reading as source exist, and they decay. -/
private lemma entry_resp : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 1 ≤ K₀ ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ b R S ε : ℝ)
    (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ), p.SparseGeo C (1 / 2) b R Q K →
    p.SparseSmall Cg c₁ m₀ R S Q z → 0 ≤ ε →
    (∀ e : Site N → ℝ, ∃ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) ∧ ∀ f' : Site N → ℂ,
      (∀ x ∉ Q, f' x = 0) → p.sparseForm p.V z ε K f' f = pairC p.h e f') ∧
    (∀ (e g : Site N → ℝ) (f : Site N → ℂ) (s : ℝ), IsBump p.h p.ρ C Q e → IsBump p.h p.ρ C Q g →
      0 ≤ s → (∀ x ∉ Q, f x = 0) → (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
        p.sparseForm p.V z ε K f' f = pairC p.h e f') →
      (∀ x, g x ≠ 0 → ∀ y, e y ≠ 0 → s ≤ sdist p.h x y) →
      ‖pairC p.h g f‖ ≤ K₀ * (1 + Real.log (R / p.ρ)) * entry_E c b p.ρ s) ∧
    ∀ (G : Site N → ℂ) (Y : Set (Site N)) (g : Site N → ℝ) (f : Site N → ℂ) (s t : ℝ),
      IsBump p.h p.ρ C Q g → 0 ≤ s → 0 ≤ t → (∀ x ∉ Q, f x = 0) → (∀ x ∉ Y, G x = 0) →
      (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) → p.sparseForm p.V z ε K f' f = ∑ x, f' x * G x ∧
        ‖∑ x, f' x * G x‖ ≤ t * Real.sqrt (bondOn Set.univ f')) →
      (∀ x, g x ≠ 0 → ∀ y ∈ Y, s ≤ sdist p.h x y) →
      ‖pairC p.h g f‖ ≤ K₀ * Real.sqrt (1 + Real.log (R / p.ρ)) * entry_E c b p.ρ s * t := by
  intro C Cg hC hCg
  have hC0 : 0 < C := by linarith
  obtain ⟨a₁, A, ha₁, hA, HA⟩ := sparse_coercive C Cg hC hCg
  obtain ⟨b₁, c, B, hb₁, hc, hB, HB⟩ := sparse_decay C Cg hC hCg
  obtain ⟨D, hD, HD⟩ := reading_dual C hC
  refine ⟨min a₁ b₁, c, 1 + B + B * Real.sqrt D, lt_min ha₁ hb₁, hc, by
    have : 0 ≤ B * Real.sqrt D := by positivity
    linarith, ?_⟩
  intro N _ κ _ _ p m₀ b R S ε Q K z hG hS hε
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hb : 0 < b := hρ.trans_le r1
  obtain ⟨Q', hQ', hsub⟩ := hG.square
  have weak : ∀ c', min a₁ b₁ ≤ c' → p.SparseSmall Cg c' m₀ R S Q z := fun c' h' =>
    ⟨hS.guard, hS.small_form.trans h', hS.passive, hS.coeff.1, hS.coeff.2.trans h'⟩
  have hB' := HB N κ p m₀ b R S ε Q K z hG (weak _ (min_le_right _ _)) hε
  have lR : 0 ≤ Real.log (R / p.ρ) := Real.log_nonneg ((one_le_div hρ).2 (r1.trans r2))
  set ℓ := 1 + Real.log (R / p.ρ) with hℓ
  have ℓ0 : 0 ≤ ℓ := by linarith
  have h2 : (p.h : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hh.ne')
  have sD : 0 ≤ B * Real.sqrt D := by positivity
  refine ⟨entry_solve p p.V z ε K fun f hf H x => ?_, ?_, ?_⟩
  · refine entry_zero hh hQ' hsub hG.half hf ?_ x
    have a := (HA N κ p m₀ b R S ε Q K z hG (weak _ (min_le_left _ _)) hε f hf).1
    rw [H _ fun x hx => by rw [hf x hx, star_zero], mul_zero, Complex.zero_re, mul_zero,
      Patch.sparseSq] at a
    have : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · intro e g f s he hg hs hf heq hsep
    have bump' : IsBump p.h p.ρ C Q' e := by
      obtain ⟨T, hT, h1, h3⟩ := he.supp
      exact ⟨⟨T, hT.trans hsub, h1, h3⟩, he.mass⟩
    have r := hB' f (fun x => (e x : ℂ)) {x | e x ≠ 0} (Real.sqrt (D * ℓ)) s g hf
      (fun x hx => by
        have : e x = 0 := by simpa using hx
        rw [this, Complex.ofReal_zero]) (Real.sqrt_nonneg _) hs (fun f' hf' => by
        have e1 : (p.h : ℂ) ^ 2 * ∑ x, f' x * (e x : ℂ) = pairC p.h e f' := by
          rw [pairC]
          exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_comm _ _)
        rw [e1]
        refine ⟨heq f' hf', ?_⟩
        have d := HD N p.h p.ρ R Q' e hh hp.mesh_le (r1.trans r2) hQ' hG.half bump' f'
          fun x hx => hf' x fun h' => hx (hsub h')
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le d) hg hsep
    refine r.trans ?_
    rw [Real.sqrt_mul hD.le]
    calc _ = B * Real.sqrt D * (Real.sqrt ℓ * Real.sqrt ℓ) * entry_E c b p.ρ s := by
          rw [entry_E]; ring
      _ ≤ _ := by
          rw [Real.mul_self_sqrt ℓ0]
          have : 0 ≤ entry_E c b p.ρ s := (Real.exp_pos _).le
          gcongr
          linarith
  · intro G Y g f s t hg hs ht hf hG0 heq hsep
    have e1 : ∀ f' : Site N → ℂ, (p.h : ℂ) ^ 2 * ∑ x, f' x * (((p.h : ℂ) ^ 2)⁻¹ * G x) =
        ∑ x, f' x * G x := fun f' => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm (f' x), mul_inv_cancel_left₀ h2]
    have r := hB' f (fun x => ((p.h : ℂ) ^ 2)⁻¹ * G x) Y t s g hf
      (fun x hx => by rw [hG0 x hx, mul_zero]) ht hs (fun f' hf' => by
        rw [e1]
        exact heq f' hf') hg hsep
    refine r.trans ?_
    have : 0 ≤ entry_E c b p.ρ s := (Real.exp_pos _).le
    rw [← entry_E]
    gcongr
    linarith

/-- The central term and the forcing in the entry. -/
private lemma entry_central {K₃ S ℓ r t E E₁ E₂ : ℝ} {z₀ gf gf₁ gf₂ gw oo of₁ of₂ ow : ℂ}
    (hK : 1 ≤ K₃) (hℓ : 1 ≤ ℓ) (hr : 0 ≤ r) (ht : 0 ≤ t) (hz : ‖z₀‖ ≤ S)
    (hsm : K₃ * (S * ℓ) ≤ 1 / 2) (hE₂ : 0 ≤ E₂) (hE₂1 : E₂ ≤ 1) (hE : E₁ * E₂ ≤ E) (hE₁ : 0 ≤ E₁)
    (h1 : gf = gf₁ + gf₂ - z₀ * oo * gw) (h2 : oo = of₁ + of₂ - z₀ * oo * ow)
    (b1 : ‖gf₂‖ ≤ K₃ * r * E * t) (b2 : ‖gw‖ ≤ K₃ * ℓ * E₂) (b3 : ‖ow‖ ≤ K₃ * ℓ)
    (b4 : ‖of₁‖ ≤ K₃ * ℓ) (b5 : ‖of₂‖ ≤ K₃ * r * E₁ * t) :
    ‖gf - gf₁‖ ≤ 2 * K₃ ^ 2 * (S * ℓ * ℓ) + 2 * K₃ * (r * t * E) := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans hz
  have K0 : 0 ≤ K₃ := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith
  have a1 : ‖z₀ * oo * ow‖ ≤ 1 / 2 * ‖oo‖ := by
    rw [norm_mul, norm_mul]
    calc _ ≤ S * ‖oo‖ * (K₃ * ℓ) := by gcongr
      _ = K₃ * (S * ℓ) * ‖oo‖ := by ring
      _ ≤ _ := by gcongr
  have a2 : ‖oo‖ ≤ 2 * (K₃ * ℓ + K₃ * r * E₁ * t) := by
    have : ‖oo‖ ≤ ‖of₁‖ + ‖of₂‖ + ‖z₀ * oo * ow‖ := by
      calc ‖oo‖ = ‖of₁ + of₂ - z₀ * oo * ow‖ := congrArg _ h2
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  have a3 : ‖z₀ * oo * gw‖ ≤ S * (2 * (K₃ * ℓ + K₃ * r * E₁ * t)) * (K₃ * ℓ * E₂) := by
    rw [norm_mul, norm_mul]
    gcongr
  have a4 : S * (2 * (K₃ * ℓ + K₃ * r * E₁ * t)) * (K₃ * ℓ * E₂) =
      2 * K₃ ^ 2 * (S * ℓ * ℓ) * E₂ + 2 * (K₃ * (S * ℓ)) * (K₃ * (r * t * (E₁ * E₂))) := by ring
  have a5 : 2 * K₃ ^ 2 * (S * ℓ * ℓ) * E₂ ≤ 2 * K₃ ^ 2 * (S * ℓ * ℓ) :=
    mul_le_of_le_one_right (by positivity) hE₂1
  have a6 : 2 * (K₃ * (S * ℓ)) * (K₃ * (r * t * (E₁ * E₂))) ≤ 1 * (K₃ * (r * t * E)) := by
    gcongr
    linarith
  have a7 : gf - gf₁ = gf₂ - z₀ * oo * gw := by rw [h1]; ring
  rw [a7]
  refine (norm_sub_le _ _).trans ?_
  have a8 : K₃ * r * E * t = K₃ * (r * t * E) := by ring
  linarith

/-- The solution of the pencil cut on the collar, against the solution of the Dirichlet problem with
the same source. -/
private lemma entry_cut : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 1 ≤ K₀ ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (T : Finset κ)
    (z₀ : ℂ) (b R d m₀ S ε Γ : ℝ) (y : Site N) (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ)
    (l : κ) (g e : Site N → ℝ) (v f₁ : Site N → ℂ), p.SparseGeo C (1 / 2) b R Q K →
    p.SparseSmall Cg c₁ m₀ R S Q z → ‖z₀‖ ≤ S → 0 ≤ ε → (∀ x ∈ Q, x ∈ p.regionOf T) →
    (∀ x, sdist p.h x y ≤ R → x ∈ Q) → 80 * (C * p.ρ) ≤ R → 40 * d ≤ R → p.cell l ⊆ Q →
    IsReading p.h p.ρ C (1 / 2) (p.cell l) g → IsBump p.h p.ρ C Q e →
    (∀ x ∈ p.cell l, sdist p.h x y ≤ d) → (∀ x, e x ≠ 0 → sdist p.h x y ≤ d) →
    (∀ x ∈ p.regionOf T, lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x = e x -
      z₀ * pairC p.h p.o v * p.o x -
        ∑ l ∈ T, (z l - if l ∈ K then Complex.I else 0) * pairC p.h (p.e l) v * p.e l x) →
    (∀ x ∉ Q, f₁ x = 0) → (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
      p.sparseForm p.V z ε K f' f₁ = pairC p.h e f') → 0 ≤ Γ →
    bondOn {x | x ∈ Q ∧ R / 2 ≤ sdist p.h x y} v +
      massOn p.h {x | x ∈ Q ∧ R / 2 ≤ sdist p.h x y} v ≤ Γ ^ 2 →
    ‖pairC p.h g v - pairC p.h g f₁‖ ≤ K₀ * (S * (1 + Real.log (R / p.ρ)) *
      (1 + Real.log (R / p.ρ)) + p.ρ⁻¹ * Γ * entry_E c b p.ρ (R / 2)) := by
  intro C Cg hC hCg
  have hC0 : 0 < C := by linarith
  obtain ⟨c₁, c, K₃, hc₁, hc, hK₃, H⟩ := entry_resp C Cg hC hCg
  have K0 : 0 < K₃ := by linarith
  refine ⟨min c₁ (1 / (2 * K₃)), c, 2 * K₃ ^ 2 + 2 * K₃ * (8 * (1 + C ^ 2) * (1 + C)),
    lt_min hc₁ (by positivity), hc, by
      have : 0 ≤ 2 * K₃ * (8 * (1 + C ^ 2) * (1 + C)) := by positivity
      nlinarith, ?_⟩
  intro N _ κ _ _ p T z₀ b R d m₀ S ε Γ y Q K z l g e v f₁ hG hS hz₀ hε hQT hRQ hρR hdR hlQ hg he
    hld hed heq hf₁ hsol hΓ hΓv
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hb : 0 < b := hρ.trans_le r1
  have hR : 0 < R := hb.trans_le r2
  have hhR : 40 * p.h ≤ R := by nlinarith [hp.mesh_le]
  obtain ⟨Q', hQ', hsub⟩ := hG.square
  have hS' : p.SparseSmall Cg c₁ m₀ R S Q z :=
    ⟨hS.guard, hS.small_form.trans (min_le_left _ _), hS.passive, hS.coeff.1,
      hS.coeff.2.trans (min_le_left _ _)⟩
  obtain ⟨Hex, Hr, HF⟩ := H N κ p m₀ b R S ε Q K z hG hS' hε
  have Cρ : 0 < C * p.ρ := by positivity
  obtain ⟨χ, χ01, χ1, χ0, χflat, χlip⟩ := entry_flat (R := R) hC hp y (by linarith)
  have stri : ∀ x y z : Site N, sdist p.h x z ≤ sdist p.h x y + sdist p.h y z := fun x y z => by
    have : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast entry_tri x y z
    simp only [sdist]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left this hh.le
  have scomm : ∀ x y : Site N, sdist p.h x y = sdist p.h y x := fun x y => by
    rw [sdist, entry_comm, ← sdist]
  have step : ∀ (x v : Site N), v = (1, 0) ∨ v = (0, 1) → sdist p.h (x + v) x ≤ p.h :=
    fun x v hv => by
      have a := (entry_step x x (v := v) (by rcases hv with rfl | rfl <;> simp)).1
      rw [entry_self] at a
      have : (torusDist (x + v) x : ℝ) ≤ 1 := by exact_mod_cast a
      rw [sdist]
      nlinarith
  have lR : 0 ≤ Real.log (R / p.ρ) := Real.log_nonneg ((one_le_div hρ).2 (r1.trans r2))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 1 + Real.log (R / p.ρ) := ⟨_, rfl⟩
  have ℓ1 : 1 ≤ ℓ := by linarith
  have ℓR : ℓ ≤ R / p.ρ := by
    have := Real.log_le_sub_one_of_pos (show 0 < R / p.ρ by positivity)
    linarith
  -- the cut solution
  set f : Site N → ℂ := fun x => (χ x : ℂ) * v x with hf
  have f0 : ∀ x ∉ Q, f x = 0 := fun x hx => by
    have : 9 / 10 * R ≤ sdist p.h x y := by
      by_contra h'
      exact hx (hRQ x (by linarith))
    simp only [hf, χ0 x this, Complex.ofReal_zero, zero_mul]
  set G : Site N → ℂ := fun x => lapC 1 f x - χ x * lapC 1 v x with hGd
  have e1 : ∀ x, e x ≠ 0 → χ x = 1 := fun x hx => χ1 x (by have := hed x hx; linarith)
  have test : ∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) → p.sparseForm p.V z ε K f' f =
      pairC p.h e f' - z₀ * pairC p.h p.o f' * pairC p.h p.o f + ∑ x, f' x * G x :=
    fun f' hf' => entry_test hp hG.isSparse.cells hQT heq e1 χflat hf'
  -- the forcing
  set Y : Set (Site N) := {x | x ∈ Q ∧ R / 2 ≤ sdist p.h x y} with hY
  have jump : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x, χ (x + e) - χ x ≠ 0 →
      (11 / 20 * R ≤ sdist p.h x y ∧ 11 / 20 * R ≤ sdist p.h (x + e) y) ∧ x ∈ Q ∧ x + e ∈ Q := by
    intro e he x hx
    have s1 := step x e he
    have s2 := stri (x + e) x y
    have s3 := stri x (x + e) y
    rw [scomm x (x + e)] at s3
    have u1 : 3 / 5 * R < sdist p.h x y ∨ 3 / 5 * R < sdist p.h (x + e) y := by
      by_contra h'
      push Not at h'
      exact hx (by rw [χ1 x h'.1, χ1 _ h'.2, sub_self])
    have u2 : sdist p.h x y < 9 / 10 * R ∨ sdist p.h (x + e) y < 9 / 10 * R := by
      by_contra h'
      push Not at h'
      exact hx (by rw [χ0 x h'.1, χ0 _ h'.2, sub_self])
    refine ⟨?_, hRQ _ ?_, hRQ _ ?_⟩
    · rcases u1 with u1 | u1 <;> constructor <;> linarith
    · rcases u2 with u2 | u2 <;> linarith
    · rcases u2 with u2 | u2 <;> linarith
  set a := 4 * (1 + C ^ 2) / R with ha
  have a0 : 0 ≤ a := by positivity
  set t := 2 * a * (1 + C * R) * Γ with ht
  have t0 : 0 ≤ t := by positivity
  have force : ∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
      ‖∑ x, f' x * G x‖ ≤ t * Real.sqrt (bondOn Set.univ f') := fun f' hf' =>
    entry_force hh a0 (by positivity) hΓ (Y := Y) (fun e he x => ⟨(χlip e he x).trans_eq (by
        rw [ha]; ring), fun h' => by
        obtain ⟨⟨u1, u2⟩, u3, u4⟩ := jump e he x h'
        exact ⟨⟨u3, by linarith⟩, u4, by linarith⟩⟩)
      (entry_poincare hh hQ' hG.half fun x hx => hf' x fun h' => hx (hsub h')) hΓv
  have G0 : ∀ x ∉ {x | 11 / 20 * R ≤ sdist p.h x y}, G x = 0 := by
    intro x hx
    have hx' : ¬11 / 20 * R ≤ sdist p.h x y := hx
    have k1 : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → χ (x + e) = χ x := fun e he => by
      by_contra h'
      exact hx' (jump e he x (sub_ne_zero.2 h')).1.1
    have k2 : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → χ (x - e) = χ x := fun e he => by
      by_contra h'
      have := (jump e he (x - e) (by
        rw [sub_add_cancel]
        exact sub_ne_zero.2 (Ne.symm h'))).1.2
      rw [sub_add_cancel] at this
      exact hx' this
    simp only [hGd, hf, lapC, k1 _ (Or.inl rfl), k1 _ (Or.inr rfl), k2 _ (Or.inl rfl),
      k2 _ (Or.inr rfl)]
    ring
  -- the pairing with `g`
  have hgQ : IsBump p.h p.ρ C Q g := by
    obtain ⟨T, hT, h1, h3⟩ := hg.supp
    exact ⟨⟨T, hT.trans hlQ, h1, h3⟩, hg.mass⟩
  have gd : ∀ x, g x ≠ 0 → sdist p.h x y ≤ d := fun x hx => hld x (entry_supp hg x hx)
  have gv : pairC p.h g f = pairC p.h g v := by
    rw [hf, entry_pair_flat (m := 1) fun x hx => χ1 x (by have := gd x hx; linarith),
      Complex.ofReal_one, one_mul]
  have E0 : ∀ s, 0 ≤ entry_E c b p.ρ s := fun s => (Real.exp_pos _).le
  have far : ∀ x, g x ≠ 0 → ∀ w ∈ {x | 11 / 20 * R ≤ sdist p.h x y},
      R / 2 ≤ sdist p.h x w := fun x hx w hw => by
    have hw' : 11 / 20 * R ≤ sdist p.h w y := hw
    have s1 := stri w x y
    rw [scomm w x] at s1
    have := gd x hx
    linarith
  have main : ‖pairC p.h g f - pairC p.h g f₁‖ ≤ 2 * K₃ ^ 2 * (S * ℓ * ℓ) +
      2 * K₃ * (Real.sqrt ℓ * t * entry_E c b p.ρ (R / 2)) := by
    obtain ⟨lo, hlo⟩ := hp.read_o
    have S0 : 0 ≤ S := (norm_nonneg _).trans hz₀
    rcases hG.isSparse.cells lo with ho | ho
    · -- the central cell lies in the domain
      have hoQ : IsBump p.h p.ρ C Q p.o := by
        obtain ⟨T, hT, h1, h3⟩ := hlo.supp
        exact ⟨⟨T, hT.trans ho, h1, h3⟩, hlo.mass⟩
      obtain ⟨w, w0, hw⟩ := Hex p.o
      set oo := pairC p.h p.o f with hoo
      set f₂ : Site N → ℂ := fun x => f x - (f₁ x - z₀ * oo * w x) with hf₂
      have f₂0 : ∀ x ∉ Q, f₂ x = 0 := fun x hx => by
        simp only [hf₂, f0 x hx, hf₁ x hx, w0 x hx]; ring
      have lin : ∀ u : Site N → ℝ, pairC p.h u f₂ =
          pairC p.h u f - (pairC p.h u f₁ - z₀ * oo * pairC p.h u w) := fun u => by
        have : pairC p.h u (fun x => z₀ * oo * w x) = z₀ * oo * pairC p.h u w := by
          simp only [pairC, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hf₂, entry_pairC_sub, entry_pairC_sub, this]
      have sol₂ : ∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
          p.sparseForm p.V z ε K f' f₂ = ∑ x, f' x * G x := fun f' hf' => by
        have : p.sparseForm p.V z ε K f' f₂ = p.sparseForm p.V z ε K f' f -
            (p.sparseForm p.V z ε K f' f₁ - z₀ * oo * p.sparseForm p.V z ε K f' w) := by
          have h3 : f₂ = f + ((-1 : ℂ) • f₁ + (z₀ * oo) • w) := by
            ext x
            simp only [hf₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          simp only [entry_op_form]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [h3, entry_op_add, entry_op_add, entry_op_smul, entry_op_smul]
          ring
        rw [this, test f' hf', hsol f' hf', hw f' hf']
        ring
      have B2 : ∀ (u : Site N → ℝ) (s : ℝ), IsBump p.h p.ρ C Q u → 0 ≤ s →
          (∀ x, u x ≠ 0 → ∀ w ∈ {x | 11 / 20 * R ≤ sdist p.h x y}, s ≤ sdist p.h x w) →
          ‖pairC p.h u f₂‖ ≤ K₃ * Real.sqrt ℓ * entry_E c b p.ρ s * t := fun u s hu hs h' => by
        rw [hℓ]
        exact HF G _ u f₂ s t hu hs t0 f₂0 G0 (fun f' hf' => ⟨sol₂ f' hf', force f' hf'⟩) h'
      have low : ∀ (u : Site N → ℝ) (q : Site N → ℂ), IsBump p.h p.ρ C Q u →
          (∀ x ∉ Q, q x = 0) → (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
            p.sparseForm p.V z ε K f' q = pairC p.h u f') → ‖pairC p.h p.o q‖ ≤ K₃ * ℓ :=
        fun u q hu q0 hq => by
          have := Hr u p.o q 0 hu hoQ le_rfl q0 hq fun x _ y _ =>
            mul_nonneg hh.le (Nat.cast_nonneg _)
          rw [← hℓ] at this
          exact this.trans (mul_le_of_le_one_right (by positivity) (entry_E_le hc.le hb.le le_rfl))
      -- the two distances
      obtain ⟨o₀, ho₀⟩ := entry_box_ne (hp.box lo)
      have odist : ∀ x, p.o x ≠ 0 → |sdist p.h x y - sdist p.h o₀ y| ≤ C * p.ρ := fun x hx => by
        have h1 := entry_diam hh (hp.box lo) (entry_supp hlo x hx) ho₀
        have h2 := stri x o₀ y
        have h3 := stri o₀ x y
        rw [scomm o₀ x] at h3
        exact abs_le.2 ⟨by linarith, by linarith⟩
      set s₁ := max 0 (11 / 20 * R - sdist p.h o₀ y - C * p.ρ) with hs₁
      set s₂ := max 0 (sdist p.h o₀ y - d - C * p.ρ) with hs₂
      have s12 : R / 2 ≤ s₁ + s₂ := by
        have h1 : 11 / 20 * R - sdist p.h o₀ y - C * p.ρ ≤ s₁ := le_max_right _ _
        have h2 : sdist p.h o₀ y - d - C * p.ρ ≤ s₂ := le_max_right _ _
        linarith
      have s10 : 0 ≤ s₁ := le_max_left _ _
      have s20 : 0 ≤ s₂ := le_max_left _ _
      have dn : ∀ x w : Site N, 0 ≤ sdist p.h x w := fun x w => mul_nonneg hh.le (Nat.cast_nonneg _)
      refine entry_central (E₁ := entry_E c b p.ρ s₁) (E₂ := entry_E c b p.ρ s₂)
        (gf₂ := pairC p.h g f₂) (gw := pairC p.h g w) (oo := oo) (of₁ := pairC p.h p.o f₁)
        (of₂ := pairC p.h p.o f₂) (ow := pairC p.h p.o w) hK₃ ℓ1 (Real.sqrt_nonneg _) t0 hz₀ ?_
        (E0 _) (entry_E_le hc.le hb.le s20) ?_ (E0 _) ?_ ?_ (B2 g _ hgQ (by positivity) far) ?_
        (low p.o w hoQ w0 hw) (low e f₁ he hf₁ hsol) (B2 p.o s₁ hoQ s10 ?_)
      · have h1 := hS.coeff.2.trans (min_le_right _ _)
        rw [← hℓ, le_div_iff₀ (by positivity)] at h1
        linarith
      · rw [entry_E_add]
        exact entry_E_anti hc.le hb.le s12
      · rw [lin g]; ring
      · rw [lin p.o]; ring
      · have := Hr p.o g w s₂ hoQ hgQ s20 w0 hw fun x hx u hu => by
          refine max_le (dn _ _) ?_
          have h1 := (abs_le.1 (odist u hu)).1
          have h2 := stri u x y
          have h3 := gd x hx
          rw [scomm u x] at h2
          linarith
        rwa [← hℓ] at this
      · intro x hx u hu
        have hu' : 11 / 20 * R ≤ sdist p.h u y := hu
        refine max_le (dn _ _) ?_
        have h1 := (abs_le.1 (odist x hx)).2
        have h2 := stri u x y
        rw [scomm u x] at h2
        linarith
    · -- the central cell does not meet the domain
      have o0 : pairC p.h p.o f = 0 := entry_pairC_zero fun x hx =>
        f0 x (Finset.disjoint_left.1 ho (entry_supp hlo x hx))
      set f₂ : Site N → ℂ := fun x => f x - f₁ x with hf₂
      have sol₂ : ∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
          p.sparseForm p.V z ε K f' f₂ = ∑ x, f' x * G x := fun f' hf' => by
        have : p.sparseForm p.V z ε K f' f₂ = p.sparseForm p.V z ε K f' f -
            p.sparseForm p.V z ε K f' f₁ := by
          have h3 : f₂ = f + (-1 : ℂ) • f₁ := by
            ext x
            simp only [hf₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          simp only [entry_op_form]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [h3, entry_op_add, entry_op_smul]
          ring
        rw [this, test f' hf', hsol f' hf', o0]
        ring
      have r := HF G _ g f₂ (R / 2) t hgQ (by positivity) t0
        (fun x hx => by simp only [hf₂, f0 x hx, hf₁ x hx, sub_zero]) G0
        (fun f' hf' => ⟨sol₂ f' hf', force f' hf'⟩) far
      rw [← hℓ, hf₂, entry_pairC_sub] at r
      refine r.trans ?_
      have h1 : 0 ≤ 2 * K₃ ^ 2 * (S * ℓ * ℓ) := by positivity
      have h2 : 0 ≤ K₃ * (Real.sqrt ℓ * t * entry_E c b p.ρ (R / 2)) := by
        have := E0 (R / 2)
        positivity
      linarith
  rw [← gv, ← hℓ]
  refine main.trans ?_
  have sq : Real.sqrt ℓ * t ≤ 8 * (1 + C ^ 2) * (1 + C) * (p.ρ⁻¹ * Γ) := by
    have h1 : Real.sqrt ℓ ≤ R / p.ρ :=
      (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : Real.sqrt ℓ ≤ ℓ).trans ℓR
    calc _ ≤ R / p.ρ * (2 * (4 * (1 + C ^ 2) / R) * (1 + C * 1) * Γ) := by
          rw [ht, ha]
          gcongr
      _ = _ := by field_simp; ring
  have S0 : 0 ≤ S := (norm_nonneg _).trans hz₀
  have e0 := E0 (R / 2)
  have h1 : Real.sqrt ℓ * t * entry_E c b p.ρ (R / 2) ≤
      8 * (1 + C ^ 2) * (1 + C) * (p.ρ⁻¹ * Γ) * entry_E c b p.ρ (R / 2) := by gcongr
  have h2 : 0 ≤ 2 * K₃ * (8 * (1 + C ^ 2) * (1 + C)) * (S * ℓ * ℓ) := by positivity
  have h3 : 0 ≤ 2 * K₃ ^ 2 * (p.ρ⁻¹ * Γ * entry_E c b p.ρ (R / 2)) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * K₃ by positivity)
  linarith

/-- (49.5) [eq:P69] with the logarithm displayed. The pencil is a passive extension of the patch
with small passive coefficients `z` and the coefficients `-i` at the sparse set; `Γ` bounds the
local norm of the solution on the collar. For literal sites `ρ` is the mesh. -/
theorem full_entry : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 1 ≤ K₀ ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (T : Finset κ)
    (z₀ : ℂ) (Z : Matrix (Site N) (Site N) ℂ) (η b R d m₀ S ε Γ : ℝ) (y : Site N)
    (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ) (l j : κ) (g : Site N → ℝ), 0 ≤ η →
    η ≤ 1 / 2 → p.SparseGeo C η b R Q K → p.SparseSmall Cg c₁ m₀ R S Q z → ‖z₀‖ ≤ S →
    z₀.im ≤ 0 → 0 < ε → ε ≤ 1 → p.IsExt T z₀ Z → K ⊆ T → j ∈ T → (∀ x ∈ Q, x ∈ p.regionOf T) →
    (∀ x, sdist p.h x y ≤ R → x ∈ Q) → (∀ m ∈ K, ∀ x ∈ p.cell m, b ≤ sdist p.h x y) → 0 ≤ d →
    K₀ * (d + p.ρ) ≤ b → K₀ * b ≤ R → IsReading p.h p.ρ C η (p.cell l) g →
    (∀ x, x ∈ p.cell l ∨ x ∈ p.cell j → sdist p.h x y ≤ d) →
    let z' : κ → ℂ := fun m => z m - if m ∈ K then Complex.I else 0
    let v : Site N → ℂ := Matrix.mulVec (arrG (p.matOf ε Z) (p.colsOf T) z') fun x =>
      ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
    let Y : Set (Site N) := {x | x ∈ Q ∧ R / 2 ≤ sdist p.h x y}
    0 ≤ Γ → bondOn Y v + massOn p.h Y v ≤ Γ ^ 2 →
    let ℓ := 1 + Real.log (R / p.ρ)
    (2 * Real.pi)⁻¹ * Real.log (b / (d + p.ρ)) -
        K₀ * (1 + (η + (d + p.ρ) / b + m₀ * R + S * ℓ + ε) * ℓ + p.ρ ^ (-K₀) * Γ *
          Real.exp (-(c * (R / b) / Real.sqrt (1 + Real.log (b / p.ρ))))) ≤
      ‖arrE (p.matOf ε Z) (p.colsOf T) z' (fun x => p.h ^ 2 * g x) j‖ := by
  intro C Cg hC hCg
  have hC0 : 0 < C := by linarith
  obtain ⟨K₁, hK₁, H₁⟩ := free_entry C hC
  obtain ⟨a₂, c, K₂, ha₂, hc, hK₂, H₂⟩ := entry_cut C Cg hC hCg
  obtain ⟨a₃, K₃, ha₃, hK₃, H₃⟩ := sparse_remove C Cg hC hCg
  obtain ⟨a₄, _, _, ha₄, _, _, H₄⟩ := entry_resp C Cg hC hCg
  set K₀ := 80 * C + K₁ + K₂ + K₃ with hK₀
  have K80 : 80 ≤ K₀ := by linarith
  refine ⟨min a₂ (min a₃ a₄), c / 2, K₀, lt_min ha₂ (lt_min ha₃ ha₄), by positivity, by linarith,
    ?_⟩
  intro N _ κ _ _ p T z₀ Z η b R d m₀ S ε Γ y Q K z l j g hη hη2 hG hS hz₀ _ hε hε1 hZ _ hjT hQT
    hRQ hKb hd hdb hbR hg hcell z' v Y hΓ hΓv ℓ
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hb : 0 < b := hρ.trans_le r1
  have hR : 0 < R := hb.trans_le r2
  have hq : 0 < d + p.ρ := by linarith
  have hG' : p.SparseGeo C (1 / 2) b R Q K :=
    ⟨entry_patch_mono hC0 le_rfl hη2 hp, hG.scales, hG.square, hG.half, hG.isSparse⟩
  have weak : ∀ c', min a₂ (min a₃ a₄) ≤ c' → p.SparseSmall Cg c' m₀ R S Q z := fun c' h' =>
    ⟨hS.guard, hS.small_form.trans h', hS.passive, hS.coeff.1, hS.coeff.2.trans h'⟩
  have b1 : 40 * d ≤ b := by nlinarith
  have b2 : 80 * (C * p.ρ) ≤ b := by
    have : 80 * C * p.ρ ≤ K₀ * (d + p.ρ) := by gcongr <;> linarith
    linarith
  have near : ∀ x, sdist p.h x y ≤ d → x ∈ Q := fun x hx => hRQ x (by linarith)
  have hlQ : p.cell l ⊆ Q := fun x hx => near x (hcell x (Or.inl hx))
  have hjQ : p.cell j ⊆ Q := fun x hx => near x (hcell x (Or.inr hx))
  have bump : ∀ (m : κ) (e : Site N → ℝ), p.cell m ⊆ Q → IsReading p.h p.ρ C η (p.cell m) e →
      IsBump p.h p.ρ C Q e := fun m e hm he => by
    obtain ⟨T, hT, h1, h3⟩ := he.supp
    exact ⟨⟨T, hT.trans hm, h1, h3⟩, he.mass⟩
  have bg := bump l g hlQ hg
  have bj := bump j (p.e j) hjQ (hp.read j)
  -- the solutions of the Dirichlet problems
  obtain ⟨f₁, f₁0, hf₁⟩ := (H₄ N κ p m₀ b R S ε Q K z hG'
    (weak _ ((min_le_right _ _).trans (min_le_right _ _))) hε.le).1 (p.e j)
  obtain ⟨Q', hQ', hsub⟩ := hG.square
  obtain ⟨f₀, f₀0, hf₀⟩ := entry_solve p (fun _ => 0) (fun _ => 0) 0 K (Q := Q)
    (fun f hf H x => by
      refine entry_zero hh hQ' hsub hG.half hf ?_ x
      rw [← entry_form0_diag p hh.ne' K f, H _ fun x hx => by rw [hf x hx, star_zero],
        Complex.zero_re]) (p.e j)
  -- the equation of the pencil
  have hz' : ∀ m, (z' m).im ≤ 0 := fun m => by
    have := hS.passive m
    simp only [z', Complex.sub_im]
    split_ifs <;> simp <;> linarith
  have heq : ∀ x ∈ p.regionOf T, lapC p.h v x + ((p.V x : ℂ) - (ε : ℂ) * Complex.I) * v x =
      p.e j x - z₀ * pairC p.h p.o v * p.o x -
        ∑ l ∈ T, (z l - if l ∈ K then Complex.I else 0) * pairC p.h (p.e l) v * p.e l x :=
    fun x hx => entry_pencil hp hε hZ hz' (p.e j) x hx
  have s1 := H₁ N κ p η b R d y Q K l j g (p.e j) f₀ hη hη2 hG (fun x hx => hRQ x (hx.trans r2)) hKb
    hd (le_trans (by gcongr; linarith) hdb) hg (hp.read j) hcell f₀0 hf₀
  have s2 := H₂ N κ p T z₀ b R d m₀ S ε Γ y Q K z l g (p.e j) v f₁ hG' (weak _ (min_le_left _ _))
    hz₀ hε.le hQT hRQ (by linarith) (by linarith) hlQ (entry_read_mono hC0 le_rfl hη2 hρ hg) bj
    (fun x hx => hcell x (Or.inl hx))
    (fun x hx => hcell x (Or.inr (entry_supp (hp.read j) x hx))) heq f₁0 hf₁ hΓ hΓv
  have s3 := H₃ N κ p m₀ b R S ε Q K z hG' (weak _ ((min_le_right _ _).trans (min_le_left _ _)))
    hε.le hε1 f₁ f₀ g (p.e j) bg bj (fun x hx => ⟨f₁0 x hx, f₀0 x hx⟩)
    fun f' hf' => ⟨hf₁ f' hf', hf₀ f' hf'⟩
  -- the entry
  have ent : arrE (p.matOf ε Z) (p.colsOf T) z' (fun x => p.h ^ 2 * g x) j = pairC p.h g v := by
    have hq' : (fun x => (p.colsOf T x j : ℂ)) = fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ) := by
      ext x
      simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hjT]
    rw [arrE, arrV, hq', pairC, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  have hE : entry_E c b p.ρ (R / 2) =
      Real.exp (-(c / 2 * (R / b) / Real.sqrt (1 + Real.log (b / p.ρ)))) := by
    rw [entry_E]
    refine congrArg (fun t => Real.exp (-t)) ?_
    rw [← div_div]
    ring
  have hpow : p.ρ⁻¹ ≤ p.ρ ^ (-K₀) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hp.scale_le (by linarith)
  have lR : 0 ≤ Real.log (R / p.ρ) := Real.log_nonneg ((one_le_div hρ).2 (r1.trans r2))
  have ℓ0 : 0 ≤ ℓ := by simp only [ℓ]; linarith
  have S0 : 0 ≤ S := (norm_nonneg _).trans hz₀
  have m0 : 0 ≤ m₀ * R := mul_nonneg (by linarith [hS.guard.1]) hR.le
  rw [ent]
  rw [hE] at s2
  set E := Real.exp (-(c / 2 * (R / b) / Real.sqrt (1 + Real.log (b / p.ρ))))
  have E0 : 0 ≤ E := (Real.exp_pos _).le
  change _ ≤ K₂ * (S * ℓ * ℓ + p.ρ⁻¹ * Γ * E) at s2
  change _ ≤ K₃ * (m₀ * R + S * ℓ + ε) * ℓ at s3
  change _ - K₁ * (1 + (η + (d + p.ρ) / b) * ℓ) ≤ _ at s1
  have n1 : (pairC p.h g f₀).re ≤ ‖pairC p.h g v‖ + ‖pairC p.h g v - pairC p.h g f₁‖ +
      ‖pairC p.h g f₁ - pairC p.h g f₀‖ := by
    refine (Complex.re_le_norm _).trans ?_
    have e : pairC p.h g f₀ = pairC p.h g v - (pairC p.h g v - pairC p.h g f₁) -
        (pairC p.h g f₁ - pairC p.h g f₀) := by ring
    calc _ = ‖pairC p.h g v - (pairC p.h g v - pairC p.h g f₁) -
          (pairC p.h g f₁ - pairC p.h g f₀)‖ := congrArg _ e
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  -- the constants
  have q0 : 0 ≤ (d + p.ρ) / b := by positivity
  set A := (η + (d + p.ρ) / b) * ℓ with hA
  set B := (m₀ * R + S * ℓ + ε) * ℓ with hB
  set W := p.ρ ^ (-K₀) * Γ * E with hW
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have P0 : 0 ≤ p.ρ ^ (-K₀) := Real.rpow_nonneg hρ.le _
  have W0 : 0 ≤ W := by positivity
  have w1 : p.ρ⁻¹ * Γ * E ≤ W := by rw [hW]; gcongr
  have w2 : S * ℓ * ℓ ≤ B := by
    rw [hB]
    gcongr
    linarith
  have t1 : K₂ * (S * ℓ * ℓ + p.ρ⁻¹ * Γ * E) ≤ K₂ * (B + W) := by gcongr
  have t2 : (η + (d + p.ρ) / b + m₀ * R + S * ℓ + ε) * ℓ = A + B := by rw [hA, hB]; ring
  have t3 : K₃ * (m₀ * R + S * ℓ + ε) * ℓ = K₃ * B := by rw [hB]; ring
  have k1 : K₁ * (1 + A) ≤ K₁ * (1 + A + B + W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k2 : K₂ * (B + W) ≤ K₂ * (1 + A + B + W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k3 : K₃ * B ≤ K₃ * (1 + A + B + W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k4 : 0 ≤ 80 * C * (1 + A + B + W) := by positivity
  have k5 : K₀ * (1 + (A + B) + W) = 80 * C * (1 + A + B + W) + K₁ * (1 + A + B + W) +
      K₂ * (1 + A + B + W) + K₃ * (1 + A + B + W) := by rw [hK₀]; ring
  rw [t2, k5]
  rw [t3] at s3
  linarith

end AndersonEdge.Readings
