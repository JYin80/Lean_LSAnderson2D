module

public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Support.Near
public import AndersonEdge.Well.Event

/-!
# The ground state with a barrier on the local event

On (71.3) [disp:support:3] the ground state of `K_{h,Λ} - b_h` plus a nonnegative barrier outside
the square `D` has a bounded energy and is close to the free ground state of `D`,
§71.3 [ss:support:3].
-/

@[expose] public section

open AndersonEdge.Packet AndersonEdge.Well

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- (71.3) [disp:support:3] for real tests on a set of sites of a torus, with mass `h²` per site and
the multiplier `Y`. -/
def LatGauge (h ε : ℝ) (D : Set (Site N)) (P Y : Site N → ℝ) : Prop :=
  (∀ x ∈ D, |Y x| ≤ ε) ∧ ∀ v, SuppIn D v →
    |potForm h P (fun x => Real.exp (Y x) * v x) - latGrad v| ≤ ε * (latGrad v + latMass h v)

/-- The potential of `K_h - b` for the field `U`, at the upper edge. -/
def latPot (h b : ℝ) (U : Site N → ℝ) (x : Site N) : ℝ := edgeShift h - U x / h - b

/-- The potential of `K_{h,Λ} - b + m² 1_{Λ∖D}`, §71.3 [ss:support:3], with `D` the square of scaled
half side `d` and centre `p`. -/
def trialPot (h b d m : ℝ) (p : Site N) (U : Site N → ℝ) (x : Site N) : ℝ :=
  latPot h b U x + if torusDist x p ≤ ⌊d / h⌋₊ then 0 else m ^ 2

/-! ### Squares of the plane and of the torus -/

/-- The cyclic distance is the modulus of the least representative of the difference. -/
private lemma gauge_cyclic (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The distance of two sites by the least representatives of the differences. -/
private lemma gauge_dist (y p : Site N) :
    torusDist y p = max (y.1 - p.1).valMinAbs.natAbs (y.2 - p.2).valMinAbs.natAbs := by
  simp only [torusDist, gauge_cyclic]

/-- The distance of the site `p + z` from `p`. -/
private lemma gauge_torus (p : Site N) (z : Plane) :
    torusDist (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) p =
      max (z.1 : ZMod N).valMinAbs.natAbs (z.2 : ZMod N).valMinAbs.natAbs := by
  simp only [gauge_dist, add_sub_cancel_left]

/-- An integer of modulus less than half the side is the least representative of its class. -/
private lemma gauge_rep {m : ℤ} (hm : 2 * m.natAbs < N) : (m : ZMod N).valMinAbs = m :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

omit [NeZero N] in
/-- An integer of modulus at most `R` whose class is within `L` of zero has modulus at most `L`,
for a side larger than `R + L`. -/
private lemma gauge_wrap {m : ℤ} {R L : ℕ} (hm : m.natAbs ≤ R) (hN : R + L < N)
    (h : (m : ZMod N).valMinAbs.natAbs ≤ L) : m.natAbs ≤ L := by
  have h1 : m - (m : ZMod N).valMinAbs = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ)) ?_ ?_
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (show (m - (m : ZMod N).valMinAbs).natAbs < N by omega)
  omega

/-- The square of the plane of half side `R` about the origin. -/
private lemma gauge_mem_square {R : ℕ} {z : Plane} :
    z ∈ square (-(R : ℤ), -(R : ℤ)) (2 * R + 1) ↔ z.1.natAbs ≤ R ∧ z.2.natAbs ≤ R := by
  simp only [square, Finset.mem_product, Finset.mem_Ico]
  omega

/-- A sum over the torus of a function that is zero farther than `R` from `p` is a sum over the
square of the plane of half side `R`. -/
private lemma gauge_sum {R : ℕ} (hN : 2 * R < N) (p : Site N) {F : Site N → ℝ}
    (hF : ∀ y, R < torusDist y p → F y = 0) :
    ∑ z ∈ square (-(R : ℤ), -(R : ℤ)) (2 * R + 1),
      F (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) = ∑ y, F y := by
  have h1 : ∑ y ∈ Finset.univ.filter (fun y => torusDist y p ≤ R), F y = ∑ y, F y :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
      hF y (not_le.1 fun h => hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩))
  have h2 : ∀ z ∈ square (-(R : ℤ), -(R : ℤ)) (2 * R + 1),
      (z.1 : ZMod N).valMinAbs = z.1 ∧ (z.2 : ZMod N).valMinAbs = z.2 := fun z hz => by
    rw [gauge_mem_square] at hz
    exact ⟨gauge_rep (by omega), gauge_rep (by omega)⟩
  rw [← h1]
  refine Finset.sum_bij' (fun z _ => (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)))
    (fun y _ => cen (y - p)) (fun z hz => ?_) (fun y hy => ?_) (fun z hz => ?_)
    (fun y _ => ?_) fun _ _ => rfl
  · rw [Finset.mem_filter, gauge_torus, (h2 z hz).1, (h2 z hz).2]
    rw [gauge_mem_square] at hz
    exact ⟨Finset.mem_univ _, max_le hz.1 hz.2⟩
  · have h3 := (Finset.mem_filter.1 hy).2
    rw [gauge_dist, max_le_iff] at h3
    exact gauge_mem_square.2 h3
  · simp only [cen, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, (h2 z hz).1, (h2 z hz).2]
  · simp [cen]

/-! ### The extension by zero to the plane, §71.2 [ss:support:2] -/

/-- The extension by zero of a function on the square about `p` agrees with the function two layers
outside the square. -/
private lemma gauge_ext {L : ℕ} (hL : 2 * L + 3 ≤ N) (p : Site N) {f : Site N → ℝ}
    (hf : SuppIn (boxSet p L) f) {w : Plane → ℂ}
    (hw : ∀ z : Plane, w z = if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
      (f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0)
    (z : Plane) (h1 : z.1.natAbs ≤ L + 2) (h2 : z.2.natAbs ≤ L + 2) :
    w z = (f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) := by
  rw [hw]
  split_ifs with h
  · rfl
  · have h0 : f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) = 0 := hf _ fun hm => h (by
      have hm' : torusDist (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) p ≤ L := hm
      rw [gauge_torus, max_le_iff] at hm'
      exact gauge_mem_square.2 ⟨gauge_wrap h1 (by omega) hm'.1, gauge_wrap h2 (by omega) hm'.2⟩)
    rw [h0, Complex.ofReal_zero]

/-- The counting norm of the extension. -/
private lemma gauge_mass {L : ℕ} (hL : 2 * L + 3 ≤ N) (p : Site N) (h : ℝ) {f : Site N → ℝ}
    (hf : SuppIn (boxSet p L) f) {w : Plane → ℂ}
    (hw : ∀ z : Plane, w z = if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
      (f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0) :
    latMass h f = h ^ 2 * mass w := by
  have hs := gauge_sum (R := L) (by omega) p (F := fun y => f y ^ 2) fun y hy => by
    simp [hf y fun hm => not_le.2 hy hm]
  rw [latMass, mass, tsum_eq_sum (s := square (-(L : ℤ), -(L : ℤ)) (2 * L + 1))
    (fun z hz => by simp [hw z, hz]), ← hs]
  refine congrArg _ (Finset.sum_congr rfl fun z hz => ?_)
  rw [hw z, ite_eq_left hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- One step changes the distance from zero on a cycle by at most one. -/
private lemma gauge_step {L : ℕ} (hN : 3 ≤ N) {a : ZMod N} (h : (a + 1).valMinAbs.natAbs ≤ L) :
    a.valMinAbs.natAbs ≤ L + 1 := by
  have h1 : ((-1 : ℤ) : ZMod N).valMinAbs = -1 := gauge_rep (by omega)
  have h2 := ZMod.natAbs_valMinAbs_add_le (a + 1) ((-1 : ℤ) : ZMod N)
  rw [h1, Int.cast_neg, Int.cast_one, add_neg_cancel_right] at h2
  omega

/-- The neighbours of a site farther than `L + 1` from `p` are farther than `L` from `p`. -/
private lemma gauge_far {L : ℕ} (hN : 3 ≤ N) {y p : Site N} (hy : L + 1 < torusDist y p) :
    L < torusDist (y + (1, 0)) p ∧ L < torusDist (y + (0, 1)) p := by
  rw [gauge_dist] at hy
  constructor
  · by_contra hc
    rw [not_lt, gauge_dist, max_le_iff, Prod.fst_add, Prod.snd_add, add_zero,
      add_sub_right_comm] at hc
    have h1 := gauge_step hN hc.1
    omega
  · by_contra hc
    rw [not_lt, gauge_dist, max_le_iff, Prod.fst_add, Prod.snd_add, add_zero,
      add_sub_right_comm y.2] at hc
    have h1 := gauge_step hN hc.2
    omega

/-- The kinetic form of the extension is the discrete gradient. -/
private lemma gauge_kinetic {L : ℕ} (hL : 2 * L + 3 ≤ N) (p : Site N) {h : ℝ} (hh : h ≠ 0)
    {f : Site N → ℝ} (hf : SuppIn (boxSet p L) f) {w : Plane → ℂ}
    (hw : ∀ z : Plane, w z = if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
      (f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0) :
    latGrad f = h ^ 2 * kinetic h w := by
  have hs := gauge_sum (R := L + 1) (by omega) p
    (F := fun y => (f (y + (1, 0)) - f y) ^ 2 + (f (y + (0, 1)) - f y) ^ 2) fun y hy => by
      obtain ⟨h1, h2⟩ := gauge_far (by omega) hy
      have h0 : L < torusDist y p := by omega
      simp [hf y fun hm => not_le.2 h0 hm, hf (y + (1, 0)) fun hm => not_le.2 h1 hm,
        hf (y + (0, 1)) fun hm => not_le.2 h2 hm]
  have hz : ∀ z ∉ square (-((L + 1 : ℕ) : ℤ), -((L + 1 : ℕ) : ℤ)) (2 * (L + 1) + 1),
      ‖w (z + (1, 0)) - w z‖ ^ 2 + ‖w (z + (0, 1)) - w z‖ ^ 2 = 0 := fun z hz => by
    rw [gauge_mem_square] at hz
    have h0 : ∀ x : Plane, ¬(x.1.natAbs ≤ L ∧ x.2.natAbs ≤ L) → w x = 0 := fun x hx => by
      rw [hw, ite_eq_right fun h => hx (gauge_mem_square.1 h)]
    rw [h0 z (by omega), h0 (z + (1, 0)) (by simp only [Prod.fst_add, Prod.snd_add]; omega),
      h0 (z + (0, 1)) (by simp only [Prod.fst_add, Prod.snd_add]; omega)]
    simp
  rw [kinetic, mul_inv_cancel_left₀ (pow_ne_zero 2 hh), tsum_eq_sum hz, latGrad, ← hs]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [gauge_mem_square] at hz
  have e := gauge_ext hL p hf hw
  have n1 : (p.1 + (((z + (1, 0) : Plane)).1 : ZMod N),
      p.2 + (((z + (1, 0) : Plane)).2 : ZMod N)) =
      (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) + (1, 0) :=
    Prod.ext (by simp [add_assoc]) (by simp)
  have n2 : (p.1 + (((z + (0, 1) : Plane)).1 : ZMod N),
      p.2 + (((z + (0, 1) : Plane)).2 : ZMod N)) =
      (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) + (0, 1) :=
    Prod.ext (by simp) (by simp [add_assoc])
  rw [e z (by omega) (by omega),
    e (z + (1, 0)) (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega),
    e (z + (0, 1)) (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega),
    n1, n2, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The form of `K_h`, (3.1) [gauge:units], of the extension at the field of the torus and the
offset `b` is the form of the potential `latPot` on the torus. -/
private lemma gauge_local {L : ℕ} (hL : 2 * L + 3 ≤ N) (p : Site N) {h : ℝ} (hh : 0 < h) (b : ℝ)
    (U : Site N → ℝ) {f : Site N → ℝ} (hf : SuppIn (boxSet p L) f) {w : Plane → ℂ}
    (hw : ∀ z : Plane, w z = if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
      (f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0) :
    potForm h (latPot h b U) f =
      h ^ 2 * localForm h h (fun x => torusPull p U x + h * b) w := by
  set T : Site N → ℝ := fun y => f y * (latLap h f y + latPot h b U y * f y) with hT
  have hT0 : ∀ y, L < torusDist y p → T y = 0 := fun y hy => by
    simp [hT, hf y fun hm => not_le.2 hy hm]
  have hsq : Real.sqrt (invDisorder h) = h⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hh.le]
  have hterm : ∀ z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1),
      star (w z) * ((shiftedEdge h : ℂ) * w z -
          planeApply (invDisorder h) (fun x => torusPull p U x + h * b) w z) =
        ((h ^ 2 * T (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℝ) : ℂ) := by
    intro z hz
    rw [gauge_mem_square] at hz
    have e := gauge_ext hL p hf hw
    have n1 : (p.1 + (((z + (1, 0) : Plane)).1 : ZMod N),
        p.2 + (((z + (1, 0) : Plane)).2 : ZMod N)) =
        (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) + (1, 0) :=
      Prod.ext (by simp [add_assoc]) (by simp)
    have n2 : (p.1 + (((z - (1, 0) : Plane)).1 : ZMod N),
        p.2 + (((z - (1, 0) : Plane)).2 : ZMod N)) =
        (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) - (1, 0) :=
      Prod.ext (by simp [add_sub_assoc]) (by simp)
    have n3 : (p.1 + (((z + (0, 1) : Plane)).1 : ZMod N),
        p.2 + (((z + (0, 1) : Plane)).2 : ZMod N)) =
        (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) + (0, 1) :=
      Prod.ext (by simp) (by simp [add_assoc])
    have n4 : (p.1 + (((z - (0, 1) : Plane)).1 : ZMod N),
        p.2 + (((z - (0, 1) : Plane)).2 : ZMod N)) =
        (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) - (0, 1) :=
      Prod.ext (by simp) (by simp [add_sub_assoc])
    rw [planeApply, e z (by omega) (by omega),
      e (z + (1, 0)) (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega),
      e (z - (1, 0)) (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega),
      e (z + (0, 1)) (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega),
      e (z - (0, 1)) (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega),
      n1, n2, n3, n4, Complex.star_def, Complex.conj_ofReal]
    simp only [torusPull, hsq, shiftedEdge, hT, latLap, latPot]
    have h0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
    push_cast
    field_simp
    ring
  rw [potForm, latPair, localForm, tsum_eq_sum (s := square (-(L : ℤ), -(L : ℤ)) (2 * L + 1))
    (fun z hz => by simp [hw z, hz]), Finset.sum_congr rfl hterm, ← Complex.ofReal_sum,
    Complex.ofReal_re, ← Finset.mul_sum, gauge_sum (by omega) p hT0,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hh.ne')]

/-- The event (71.3) [disp:support:3] for the field around `p` gives the form on the torus. -/
theorem gauge_of_form {h ε b : ℝ} (hh : 0 < h) (p : Site N) {L : ℕ} (hL : 2 * L + 3 ≤ N)
    {U : Site N → ℝ} (H : FormClose h h ε (square (-(L : ℤ), -(L : ℤ)) (2 * L + 1))
      fun x => torusPull p U x + h * b) : ∃ Y, LatGauge h ε (boxSet p L) (latPot h b U) Y := by
  obtain ⟨Y, hY, hform⟩ := H
  refine ⟨fun y => Y (cen (y - p)), fun y hy => hY _ (gauge_mem_square.2 ?_), fun v hv => ?_⟩
  · have hy' : torusDist y p ≤ L := hy
    rwa [gauge_dist, max_le_iff] at hy'
  set f : Site N → ℝ := fun y => Real.exp (Y (cen (y - p))) * v y with hf
  set w : Plane → ℂ := fun z => if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
    (v (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0 with hw
  have hw' : ∀ z : Plane, w z = if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
      (v (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0 := fun z => by
    simp only [hw]
  have hfs : SuppIn (boxSet p L) f := fun y hy => by simp [hf, hv y hy]
  have hgw : ∀ z : Plane, gaugeMul Y w z =
      if z ∈ square (-(L : ℤ), -(L : ℤ)) (2 * L + 1) then
        (f (p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) : ℂ) else 0 := fun z => by
    rw [gaugeMul, hw' z]
    split_ifs with hz
    · have hc : cen ((p.1 + (z.1 : ZMod N), p.2 + (z.2 : ZMod N)) - p) = z := by
        rw [gauge_mem_square] at hz
        simp only [cen, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
        exact Prod.ext (gauge_rep (by omega)) (gauge_rep (by omega))
      simp only [hf, hc, Complex.ofReal_mul]
    · rw [mul_zero]
  have h1 := hform w fun z hz => by rw [hw' z, ite_eq_right hz]
  rw [gauge_local hL p hh b U hfs hgw, gauge_kinetic hL p hh.ne' hv hw', gauge_mass hL p h hv hw',
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg h), ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg h)

/-! ### Sums with mass `h²` -/

/-- The norm with mass `h²` is nonnegative. -/
private lemma gauge_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f := by
  unfold latMass
  positivity

/-- The discrete gradient is nonnegative. -/
private lemma gauge_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f := by
  unfold latGrad
  positivity

/-- The triangle inequality for the squared norm. -/
private lemma gauge_mass_add_le (h : ℝ) (f g : Site N → ℝ) :
    latMass h (fun x => f x + g x) ≤ 2 * latMass h f + 2 * latMass h g := by
  unfold latMass
  have h1 : ∑ x, (f x + g x) ^ 2 ≤ 2 * (∑ x, f x ^ 2) + 2 * (∑ x, g x ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - g x)]
  calc _ ≤ h ^ 2 * (2 * (∑ x, f x ^ 2) + 2 * (∑ x, g x ^ 2)) := by gcongr
    _ = _ := by ring

/-- The norm of `h⁻¹` times a unit vector is one. -/
private lemma gauge_mass_unit {h : ℝ} (hh : h ≠ 0) {u : Site N → ℝ} (hu : ∑ x, u x ^ 2 = 1) :
    latMass h (fun x => h⁻¹ * u x) = 1 := by
  unfold latMass
  simp only [mul_pow]
  rw [← Finset.mul_sum, hu, mul_one, ← mul_pow, mul_inv_cancel₀ hh, one_pow]

/-- A potential that is a sum splits the form. -/
private lemma gauge_split (h : ℝ) (P B f : Site N → ℝ) :
    potForm h (fun x => P x + B x) f = potForm h P f + h ^ 2 * ∑ x, B x * f x ^ 2 := by
  unfold potForm latPair
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => by ring)

/-- The energy of a ground state is its eigenvalue. -/
private lemma gauge_ground_form {h a : ℝ} {D : Set (Site N)} {P φ : Site N → ℝ}
    (hφ : IsGround h D P a φ) : potForm h P φ = a := by
  have h1 : potForm h P φ = a * latMass h φ := by
    unfold potForm latPair latMass
    rw [mul_left_comm a, Finset.mul_sum Finset.univ _ a]
    refine congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : x ∈ D
    · beta_reduce
      rw [hφ.eqn x hx]
      ring
    · beta_reduce
      rw [hφ.supp x hx]
      ring
  rw [h1, hφ.norm, mul_one]

/-! ### The multiplier -/

/-- `e^y` for a multiplier of size at most `ε`. -/
private lemma gauge_exp {ε y : ℝ} (hε' : ε ≤ 1 / 4) (hy : |y| ≤ ε) :
    |Real.exp y - 1| ≤ 2 * ε ∧ Real.exp y ^ 2 ≤ Real.exp (2 * ε) := by
  constructor
  · exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
  · rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith [(abs_le.1 hy).2])

/-- `e^{2ε} ≤ 1 + 4ε` for `0 ≤ ε ≤ 1/4`. -/
private lemma gauge_exp_small {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) :
    Real.exp (2 * ε) ≤ 1 + 4 * ε := by
  have h1 := Real.one_sub_le_exp_neg (2 * ε)
  have h2 : Real.exp (2 * ε) * Real.exp (-(2 * ε)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := Real.exp_pos (2 * ε)
  nlinarith

/-- The function `v = e^{-Y} f`: energy, mass and distance from `f`, §71.3 [ss:support:3]. -/
theorem trial_form {h ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) {D : Set (Site N)}
    {P Y B φ : Site N → ℝ} (hY : LatGauge h ε D P Y) (hφ : IsGround h D (fun x => P x + B x) a φ) :
    (1 - ε) * latGrad (fun x => Real.exp (-Y x) * φ x) + h ^ 2 * ∑ x, B x * φ x ^ 2 ≤
        a + ε * latMass h (fun x => Real.exp (-Y x) * φ x) ∧
      |latMass h (fun x => Real.exp (-Y x) * φ x) - 1| ≤ 4 * ε ∧
      latMass h (fun x => φ x - Real.exp (-Y x) * φ x) ≤ 4 * ε ^ 2 ∧
      ∀ x, (Real.exp (-Y x) * φ x) ^ 2 ≤ 2 * φ x ^ 2 := by
  have hv : SuppIn D fun x => Real.exp (-Y x) * φ x := fun x hx => by
    beta_reduce
    rw [hφ.supp x hx, mul_zero]
  have e1 : (fun x => Real.exp (Y x) * (Real.exp (-Y x) * φ x)) = φ := by
    funext x
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h1 := (abs_le.1 (hY.2 _ hv)).1
  rw [e1] at h1
  have h2 := gauge_ground_form hφ
  rw [gauge_split] at h2
  have e4 := gauge_exp_small hε hε'
  have cut : ∀ (c : ℝ) (f : Site N → ℝ), (∀ x ∈ D, f x ^ 2 ≤ c * φ x ^ 2) →
      (∀ x ∉ D, f x = 0) → latMass h f ≤ c := fun c f hf hf0 => by
    have h3 : latMass h f ≤ c * latMass h φ := by
      unfold latMass
      rw [mul_left_comm, Finset.mul_sum Finset.univ (fun x => φ x ^ 2) c]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
      by_cases hx : x ∈ D
      · exact hf x hx
      · rw [hf0 x hx, hφ.supp x hx]
        simp
    rwa [hφ.norm, mul_one] at h3
  have hYn : ∀ x ∈ D, |-Y x| ≤ ε := fun x hx => by
    rw [abs_neg]
    exact hY.1 x hx
  have u1 : latMass h (fun x => Real.exp (-Y x) * φ x) ≤ 1 + 4 * ε :=
    (cut _ _ (fun x hx => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (gauge_exp hε' (hYn x hx)).2 (sq_nonneg _))
      fun x hx => hv x hx).trans e4
  have u2 : 1 ≤ Real.exp (2 * ε) * latMass h (fun x => Real.exp (-Y x) * φ x) := by
    rw [← hφ.norm]
    unfold latMass
    rw [mul_left_comm, Finset.mul_sum Finset.univ (fun x => (Real.exp (-Y x) * φ x) ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
    by_cases hx : x ∈ D
    · calc φ x ^ 2 = Real.exp (Y x) ^ 2 * (Real.exp (-Y x) * φ x) ^ 2 := by
            rw [← mul_pow, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (gauge_exp hε' (hY.1 x hx)).2 (sq_nonneg _)
    · rw [hφ.supp x hx]
      norm_num
  refine ⟨by linarith, ?_, ?_, fun x => ?_⟩
  · rw [abs_le]
    refine ⟨?_, by linarith⟩
    have m0 := gauge_mass_nonneg h fun x => Real.exp (-Y x) * φ x
    have e5 : Real.exp (2 * ε) * latMass h (fun x => Real.exp (-Y x) * φ x) ≤
        (1 + 4 * ε) * latMass h (fun x => Real.exp (-Y x) * φ x) :=
      mul_le_mul_of_nonneg_right e4 m0
    have e6 : ε * latMass h (fun x => Real.exp (-Y x) * φ x) ≤ ε * (1 + 4 * ε) :=
      mul_le_mul_of_nonneg_left u1 hε
    nlinarith
  · refine cut _ _ (fun x hx => ?_) fun x hx => by
      rw [hφ.supp x hx]
      ring
    have h4 := (gauge_exp hε' (hYn x hx)).1
    rw [show φ x - Real.exp (-Y x) * φ x = -(Real.exp (-Y x) - 1) * φ x by ring, mul_pow, neg_sq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    calc |Real.exp (-Y x) - 1| ^ 2 ≤ (2 * ε) ^ 2 := by gcongr
      _ = 4 * ε ^ 2 := by ring
  · by_cases hx : x ∈ D
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((gauge_exp hε' (hYn x hx)).2.trans (by linarith)) (sq_nonneg _)
    · rw [hφ.supp x hx]
      norm_num

/-- The ground energy is bounded: the upper bound by the test `e^Y u`, the lower bound by the
nonnegative barrier, §71.3 [ss:support:3]. -/
theorem trial_energy {h ε a : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) {D : Set (Site N)}
    {P Y B φ u : Site N → ℝ} (hY : LatGauge h ε D P Y) (hB : ∀ x, 0 ≤ B x)
    (hφ : IsGround h D (fun x => P x + B x) a φ) (hu : SuppIn D u) (hu1 : latMass h u = 1)
    (hBu : ∀ x, B x * u x = 0) :
    -(2 * ε) ≤ a ∧ a ≤ Real.exp (2 * ε) * ((1 + ε) * latGrad u + ε) := by
  have e4 := gauge_exp_small hε hε'
  obtain ⟨t1, t2, -, -⟩ := trial_form hε hε' hY hφ
  constructor
  · have g0 := gauge_grad_nonneg fun x => Real.exp (-Y x) * φ x
    have b0 : 0 ≤ h ^ 2 * ∑ x, B x * φ x ^ 2 :=
      mul_nonneg (pow_pos hh 2).le (Finset.sum_nonneg fun x _ => mul_nonneg (hB x) (sq_nonneg _))
    have t3 := (abs_le.1 t2).2
    have e6 : ε * latMass h (fun x => Real.exp (-Y x) * φ x) ≤ ε * (1 + 4 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hε
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) g0]
  · have hw : SuppIn D fun x => Real.exp (Y x) * u x := fun x hx => by
      beta_reduce
      rw [hu x hx, mul_zero]
    have h1 := hφ.min _ hw
    rw [gauge_split] at h1
    have z : ∑ x, B x * (Real.exp (Y x) * u x) ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by
      rw [show B x * (Real.exp (Y x) * u x) ^ 2 = Real.exp (Y x) ^ 2 * u x * (B x * u x) by ring,
        hBu x, mul_zero]
    rw [z, mul_zero, add_zero] at h1
    have h2 := (abs_le.1 (hY.2 u hu)).2
    rw [hu1] at h2
    have g0 := gauge_grad_nonneg u
    have K0 : 0 ≤ (1 + ε) * latGrad u + ε := by positivity
    have h3 : a * latMass h (fun x => Real.exp (Y x) * u x) ≤ (1 + ε) * latGrad u + ε := by
      linarith
    have h4 : 1 ≤ Real.exp (2 * ε) * latMass h fun x => Real.exp (Y x) * u x := by
      rw [← hu1]
      unfold latMass
      rw [mul_left_comm, Finset.mul_sum Finset.univ (fun x => (Real.exp (Y x) * u x) ^ 2)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
      by_cases hx : x ∈ D
      · calc u x ^ 2 = Real.exp (-Y x) ^ 2 * (Real.exp (Y x) * u x) ^ 2 := by
              rw [← mul_pow, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (gauge_exp hε' (by rw [abs_neg]; exact hY.1 x hx)).2 (sq_nonneg _)
      · rw [hu x hx]
        simp
    rcases le_or_gt a 0 with ha | ha
    · exact ha.trans (mul_nonneg (Real.exp_pos _).le K0)
    · calc a ≤ a * (Real.exp (2 * ε) * latMass h fun x => Real.exp (Y x) * u x) :=
            le_mul_of_one_le_right ha.le h4
        _ = Real.exp (2 * ε) * (a * latMass h fun x => Real.exp (Y x) * u x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- The ground state is close to the free ground state of `D` up to sign, for small `ε`, a high
barrier and a fine grid, §71.3 [ss:support:3]. The bounds do not depend on the offset. -/
theorem trial_near {d θ : ℝ} (hd : 0 < d) (hθ : 0 < θ) : ∃ A ε₀ M₀ h₀ : ℝ, 1 ≤ A ∧ 0 < ε₀ ∧
    ε₀ ≤ 1 / 4 ∧ 0 < M₀ ∧ 0 < h₀ ∧ ∀ h ε m : ℝ, 0 < h → h ≤ h₀ → 0 ≤ ε → ε ≤ ε₀ → M₀ ≤ m →
      ∀ (N : ℕ) [NeZero N] (p : Site N) (L : ℕ), 2 * (d + 1) + 1 ≤ N * h → ⌊d / h⌋₊ ≤ L →
      ∀ (b : ℝ) (U Y : Site N → ℝ), LatGauge h ε (boxSet p L) (latPot h b U) Y → ∀ a φ,
        IsGround h (boxSet p L) (trialPot h b d m p U) a φ → -1 ≤ a ∧ a ≤ A ∧
          ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
            latMass h (fun x => φ x - s * (h⁻¹ * boxState p ⌊d / h⌋₊ x)) ≤ θ := by
  obtain ⟨η, hη, H1⟩ := near_ground hd (show 0 < θ / 4 by positivity)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.pi ^ 2 / (2 * d ^ 2) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by
    rw [hΛ]
    positivity
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ,
      ε₀ = min (1 / 4) (min (η / 4) (min (η / (11 * Λ + 6)) (θ / 4))) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    positivity
  refine ⟨3 * Λ + 1, ε₀, max 1 (2 * (3 * Λ + 2) / η), min η (min d 1), by linarith, hε₀0,
    hε₀ ▸ min_le_left _ _, lt_max_of_lt_left one_pos, lt_min hη (lt_min hd one_pos), ?_⟩
  intro h ε m hh hhh hε hεε hm N _ p L hN hnL b U Y hY a φ hφ
  have e1 : ε ≤ 1 / 4 := hεε.trans (hε₀ ▸ min_le_left _ _)
  have e2 : ε ≤ η / 4 := hεε.trans (hε₀ ▸ (min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ η / (11 * Λ + 6) :=
    hεε.trans (hε₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 : ε ≤ θ / 4 :=
    hεε.trans (hε₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at e3
  have i1 : h ≤ η := hhh.trans (min_le_left _ _)
  have i2 : h ≤ d := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have i3 : h ≤ 1 := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have m1 : 1 ≤ m := (le_max_left _ _).trans hm
  have m2 : 2 * (3 * Λ + 2) / η ≤ m := (le_max_right _ _).trans hm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊d / h⌋₊ = n := ⟨_, rfl⟩
  rw [hn] at hnL
  have n1 : 1 ≤ n := hn ▸ (Nat.one_le_floor_iff _ |>.2 ((one_le_div hh).2 i2))
  have n2 : d ≤ ((n : ℝ) + 1) * h :=
    hn ▸ (div_le_iff₀ hh).1 (Nat.lt_floor_add_one (d / h)).le
  have n3 : (n : ℝ) * h ≤ d := hn ▸ (le_div_iff₀ hh).1 (Nat.floor_le (by positivity))
  have hfit : 2 * n + 2 ≤ N := by
    have h1 : (2 * (n : ℝ) + 2) * h ≤ N * h := by nlinarith only [hN, n3, i3]
    exact_mod_cast le_of_mul_le_mul_right h1 hh
  obtain ⟨s1, s2, -, s4⟩ := boxState_spec hh p hfit
  obtain ⟨-, l2, -⟩ := boxLow_bounds hh n1
  have l0 : 0 ≤ boxLow h n := by
    unfold boxLow
    positivity
  have l3 : boxLow h n ≤ Λ := l2.trans (by rw [hΛ]; gcongr)
  obtain ⟨B, hB⟩ : ∃ B : Site N → ℝ, B = fun x => if torusDist x p ≤ n then 0 else m ^ 2 :=
    ⟨_, rfl⟩
  have hP : trialPot h b d m p U = fun x => latPot h b U x + B x := by
    funext x
    simp only [trialPot, hB, hn]
  rw [hP] at hφ
  have hB0 : ∀ x, 0 ≤ B x := fun x => by
    simp only [hB]
    split_ifs <;> positivity
  obtain ⟨a1, a2⟩ := trial_energy hh hε e1 (u := fun x => h⁻¹ * boxState p n x) hY hB0 hφ
    (fun x hx => by
      have h1 : boxState p n x = 0 := s1 x fun hx' => hx (le_trans hx' hnL)
      simp only [h1, mul_zero])
    (gauge_mass_unit hh.ne' s2) (fun x => by
      by_cases hx : torusDist x p ≤ n
      · simp [hB, hx]
      · rw [s1 x hx]
        simp)
  rw [s4] at a2
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, boxLow h n = lam := ⟨_, rfl⟩
  rw [hlam] at a2 l0 l3
  have a3 : a ≤ lam + (6 * lam + 2) * ε := by
    refine a2.trans ((mul_le_mul_of_nonneg_right (gauge_exp_small hε e1)
      (by positivity)).trans ?_)
    nlinarith only [mul_nonneg hε (sub_nonneg.2 e1),
      mul_nonneg (mul_nonneg hε l0) (sub_nonneg.2 e1)]
  have a4 : a ≤ 3 * Λ + 1 := by
    have h1 : ε * lam ≤ 1 / 4 * Λ := mul_le_mul e1 l3 l0 (by norm_num)
    linarith only [a3, h1, e1, l3, hΛ0]
  refine ⟨by linarith, a4, ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := trial_form hε e1 hY hφ
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℝ, v = fun x => Real.exp (-Y x) * φ x := ⟨_, rfl⟩
  have f4' : ∀ x, v x ^ 2 ≤ 2 * φ x ^ 2 := fun x => by
    rw [hv]
    exact f4 x
  rw [← hv] at f1 f2
  have hG := gauge_grad_nonneg v
  have hBs : 0 ≤ h ^ 2 * ∑ x, B x * φ x ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => mul_nonneg (hB0 x) (sq_nonneg _))
  have f5 := abs_le.1 f2
  have f6 : ε * latMass h v ≤ 2 * ε := by
    have h1 : latMass h v ≤ 2 := by linarith only [f5.2, e1]
    exact (mul_le_mul_of_nonneg_left h1 hε).trans_eq (mul_comm _ _)
  have g1 : latGrad v ≤ lam + η := by
    have k0 : (1 - ε) * latGrad v ≤ lam + (6 * lam + 4) * ε := by
      linarith only [f1, hBs, a3, f6]
    have k : latGrad v ≤ lam + (11 * lam + 6) * ε := by
      by_contra hc
      push Not at hc
      nlinarith only [mul_lt_mul_of_pos_left hc (by linarith only [e1] : 0 < 1 - ε), k0, hε,
        mul_nonneg hε l0, mul_nonneg hε (sub_nonneg.2 e1),
        mul_nonneg (mul_nonneg hε l0) (sub_nonneg.2 e1)]
    have h1 : ε * lam ≤ ε * Λ := mul_le_mul_of_nonneg_left l3 hε
    linarith only [k, h1, e3]
  have g2 : latMass h (fun x => if torusDist x p ≤ n then 0 else v x) ≤ η := by
    have k1 : m ^ 2 * latMass h (fun x => if torusDist x p ≤ n then 0 else v x) ≤
        2 * (h ^ 2 * ∑ x, B x * φ x ^ 2) := by
      have h1 : m ^ 2 * ∑ x, (if torusDist x p ≤ n then 0 else v x) ^ 2 ≤
          2 * ∑ x, B x * φ x ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [hB]
        split_ifs
        · simp
        · nlinarith only [mul_le_mul_of_nonneg_left (f4' x) (sq_nonneg m)]
      unfold latMass
      calc _ = h ^ 2 * (m ^ 2 * ∑ x, (if torusDist x p ≤ n then 0 else v x) ^ 2) := by ring
        _ ≤ h ^ 2 * (2 * ∑ x, B x * φ x ^ 2) := by gcongr
        _ = _ := by ring
    have k2 : 2 * (h ^ 2 * ∑ x, B x * φ x ^ 2) ≤ 2 * (3 * Λ + 2) := by
      have h1 : 0 ≤ (1 - ε) * latGrad v := mul_nonneg (by linarith) hG
      linarith
    rw [div_le_iff₀ hη] at m2
    have h2 := gauge_mass_nonneg h (fun x => if torusDist x p ≤ n then 0 else v x)
    have h3 : m * η ≤ m ^ 2 * η := by
      nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans m1) (sub_nonneg.2 m1)) hη.le]
    exact le_of_mul_le_mul_left (k1.trans (k2.trans (m2.trans h3))) (by positivity)
  rw [hn]
  have H2 := H1 h hh i1 N p v hN (f2.trans (by linarith))
  rw [hn, hlam] at H2
  obtain ⟨s, hs, H3⟩ := H2 g1 g2
  refine ⟨s, hs, ?_⟩
  have e : (fun x => φ x - s * (h⁻¹ * boxState p n x)) = fun x =>
      (φ x - v x) + (v x - s * (h⁻¹ * boxState p n x)) := by
    funext x
    ring
  have f7 : latMass h (fun x => φ x - v x) ≤ 4 * ε ^ 2 := by
    rw [hv]
    exact f3
  rw [e]
  refine (gauge_mass_add_le _ _ _).trans ?_
  have h1 : ε * ε ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left e1 hε
  nlinarith only [f7, H3, e4, h1]

end AndersonEdge
