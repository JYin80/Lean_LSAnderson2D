module

public import AndersonEdge.Annular.Local

/-!
# Charts of the host

A function on the host torus restricted to a periodic chart: the equation away from the seam, the
law of the field, and the sign of the pencil (§§25.2 [sub:common-path-2], 25.5
[sub:common-path-5], 43.4 [sub:joint-4]).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

variable {N L : ℕ} [NeZero N] [NeZero L]

/-- The site of the host with the centred coordinates `x` in the chart with centre `p`
(§25.2 [sub:common-path-2]). -/
def chartMap (p : Site L) (x : Site N) : Site L :=
  (p.1 + ((Packet.cen x).1 : ZMod L), p.2 + ((Packet.cen x).2 : ZMod L))

/-- The centred representative of a class is the integer in the centred window. -/
private lemma valMinAbs_int {n : ℕ} [NeZero n] (z : ℤ) (h1 : -(n : ℤ) < z * 2)
    (h2 : z * 2 ≤ n) : (z : ZMod n).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, h1, h2⟩

/-- The periodic distance of two classes whose difference is an integer of size at most half the
side. -/
private lemma cyclicDist_eq_natAbs {n : ℕ} [NeZero n] (a b : ZMod n) (D : ℤ) (h : a - b = D)
    (hD : 2 * |D| ≤ n) : cyclicDist a b = D.natAbs := by
  have hn : 0 < n := NeZero.pos n
  have e : cyclicDist a b = (a - b).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [e, h]
  rcases le_total 0 D with h0 | h0
  · rw [abs_of_nonneg h0] at hD
    rw [valMinAbs_int D (by omega) (by omega)]
  · rw [abs_of_nonpos h0] at hD
    rw [← ZMod.natAbs_valMinAbs_neg, ← Int.cast_neg, valMinAbs_int (-D) (by omega) (by omega),
      Int.natAbs_neg]

omit [NeZero L] in
/-- The chart is injective in one coordinate when the side of the chart is at most that of the
host. -/
private lemma chart_coord_inj (hNL : N ≤ L) (a b : ZMod N)
    (h : (a.valMinAbs : ZMod L) = (b.valMinAbs : ZMod L)) : a = b := by
  have ha := a.valMinAbs_mem_Ioc
  have hb := b.valMinAbs_mem_Ioc
  have hd : (L : ℤ) ∣ a.valMinAbs - b.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  have h0 : a.valMinAbs - b.valMinAbs = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨?_, ?_⟩) <;>
      · have := ha.1
        have := ha.2
        have := hb.1
        have := hb.2
        omega
  exact ZMod.injective_valMinAbs (sub_eq_zero.1 h0)

/-- The periodic distance of one coordinate is preserved on the inner half of the chart. -/
private lemma chart_coord_dist (hNL : N ≤ L) (c : ZMod L) (a b : ZMod N)
    (ha : 4 * |a.valMinAbs| ≤ N) (hb : 4 * |b.valMinAbs| ≤ N) :
    cyclicDist (c + (a.valMinAbs : ZMod L)) (c + (b.valMinAbs : ZMod L)) = cyclicDist a b := by
  have hD : 2 * |a.valMinAbs - b.valMinAbs| ≤ (N : ℤ) := by
    have := abs_sub a.valMinAbs b.valMinAbs
    omega
  rw [cyclicDist_eq_natAbs a b (a.valMinAbs - b.valMinAbs) (by
      rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]) hD,
    cyclicDist_eq_natAbs _ _ (a.valMinAbs - b.valMinAbs) (by
      rw [Int.cast_sub, add_sub_add_left_eq_sub]) (by omega)]

/-- The chart is injective, and it preserves distances on its inner half
(§25.2 [sub:common-path-2]). -/
theorem chartMap_dist (hNL : N ≤ L) (p : Site L) :
    Function.Injective (chartMap p : Site N → Site L) ∧ ∀ x y : Site N,
      4 * |(Packet.cen x).1| ≤ N → 4 * |(Packet.cen x).2| ≤ N → 4 * |(Packet.cen y).1| ≤ N →
      4 * |(Packet.cen y).2| ≤ N → torusDist (chartMap p x) (chartMap p y) = torusDist x y := by
  refine ⟨fun x y hxy => ?_, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  · have h1 := add_left_cancel (congrArg Prod.fst hxy)
    have h2 := add_left_cancel (congrArg Prod.snd hxy)
    exact Prod.ext (chart_coord_inj hNL _ _ h1) (chart_coord_inj hNL _ _ h2)
  · exact congrArg₂ max (chart_coord_dist hNL p.1 x.1 y.1 hx1 hy1)
      (chart_coord_dist hNL p.2 x.2 y.2 hx2 hy2)

/-- The coordinates of a product of equal probability laws at a subset of the indices, listed by
an equivalence, have the product law. -/
private lemma measurePreserving_coords {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → Prop)
    (e : κ ≃ {i // q i}) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (X : ι → ℝ) (x : κ) => X (e x)) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : κ => μ) := by
  classical
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) q
  have h2 := measurePreserving_piCongrLeft (fun _ : κ => μ) e.symm
  have h := h2.comp (measurePreserving_fst.comp h1)
  have hf : (fun (X : ι → ℝ) (x : κ) => X (e x)) =
      MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm ∘ Prod.fst ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) q := by
    funext X x
    have hx := Equiv.piCongrLeft_apply_apply (fun _ : κ => ℝ) e.symm
      (fun i : {i // q i} => X i.val) (e x)
    rw [e.symm_apply_apply] at hx
    exact hx.symm
  rw [hf]
  exact h

/-- The marginal of the field on a chart is the field of Lemma 20 [lem:annular]
(§21.6.1, §25.5 [sub:common-path-5]). -/
theorem chartMap_law (hNL : N ≤ L) (p : Site L) :
    MeasurePreserving (fun (X : Site L → ℝ) (x : Site N) => X (chartMap p x)) (noiseLaw L)
      (noiseLaw N) := by
  classical
  exact measurePreserving_coords (fun y => y ∈ Set.range (chartMap p : Site N → Site L))
    (Equiv.ofInjective _ (chartMap_dist hNL p).1) (ProbabilityTheory.gaussianReal 0 1)

/-- One step of the centred coordinate, away from the seam. -/
private lemma valMinAbs_step {n : ZMod N} (h : 2 * |n.valMinAbs| + 2 < N) :
    (n + 1).valMinAbs = n.valMinAbs + 1 ∧ (n - 1).valMinAbs = n.valMinAbs - 1 := by
  have h' := abs_le.1 (le_refl |n.valMinAbs|)
  constructor
  · rw [ZMod.valMinAbs_spec]
    refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one], ?_, ?_⟩ <;> omega
  · rw [ZMod.valMinAbs_spec]
    refine ⟨by rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_one], ?_, ?_⟩ <;> omega

omit [NeZero L] in
/-- The equation on the chart is the equation on the host, away from the seam of the chart
(§25.5 [sub:common-path-5]). -/
theorem annPen_chart (h m₀ : ℝ) (Z : Site L → ℝ) (v : Site L → ℂ) (p : Site L) {x : Site N}
    (h1 : 2 * |(Packet.cen x).1| + 2 < N) (h2 : 2 * |(Packet.cen x).2| + 2 < N) :
    annPen h 1 m₀ (fun y : Site N => Z (chartMap p y)) (fun y => v (chartMap p y)) x =
      annPen h 1 m₀ Z v (chartMap p x) := by
  obtain ⟨a1, a2⟩ := valMinAbs_step h1
  obtain ⟨b1, b2⟩ := valMinAbs_step h2
  have e1 : chartMap p (x + (1, 0)) = chartMap p x + (1, 0) := by
    simp only [chartMap, Packet.cen, Prod.fst_add, Prod.snd_add, a1, add_zero, Prod.mk_add_mk]
    rw [Int.cast_add, Int.cast_one, add_assoc]
  have e2 : chartMap p (x - (1, 0)) = chartMap p x - (1, 0) := by
    simp only [chartMap, Packet.cen, Prod.fst_sub, Prod.snd_sub, a2, sub_zero, Prod.mk_sub_mk]
    rw [Int.cast_sub, Int.cast_one, add_sub_assoc]
  have e3 : chartMap p (x + (0, 1)) = chartMap p x + (0, 1) := by
    simp only [chartMap, Packet.cen, Prod.fst_add, Prod.snd_add, b1, add_zero, Prod.mk_add_mk]
    rw [Int.cast_add, Int.cast_one, add_assoc]
  have e4 : chartMap p (x - (0, 1)) = chartMap p x - (0, 1) := by
    simp only [chartMap, Packet.cen, Prod.fst_sub, Prod.snd_sub, b2, sub_zero, Prod.mk_sub_mk]
    rw [Int.cast_sub, Int.cast_one, add_sub_assoc]
  simp only [annPen, annLap, e1, e2, e3, e4]

/-- `𝒫 = -h⁻² (H - E)` for the real pencil at the variance factor `γ`, `E = 4 - d`,
`h² = u/M` (§25.5 [sub:common-path-5], before (25.7) [eq:G101]). -/
theorem annPen_pencil {M d h u γ : ℝ} (hM : 0 < M) (hu : 0 < u) (hh : h = Real.sqrt (u / M))
    (X : Site N → ℝ) (v : Site N → ℂ) (x : Site N) :
    annPen h 1 (d / h ^ 2) (noiseZ h u γ X) v x = -((h : ℂ) ^ 2)⁻¹ *
      ((hamiltonian M fun y => Real.sqrt γ * X y).mulVec v x - ((4 - d : ℝ) : ℂ) * v x) := by
  have hpos : 0 < h := hh ▸ Real.sqrt_pos.mpr (by positivity)
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hs : Real.sqrt u = h * Real.sqrt M := by
    rw [hh, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hM.ne']
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hop : (hopping N).mulVec v x =
      v (x + (1, 0)) + v (x - (1, 0)) + v (x + (0, 1)) + v (x - (0, 1)) := by
    simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, hop, Matrix.mulVec_diagonal]
  have hz : noiseZ h u γ X x = (h ^ 2)⁻¹ * (Real.sqrt γ * X x / Real.sqrt M) := by
    rw [noiseZ, hs]
    field_simp
  simp only [annPen, annLap, hz, inv_one, one_mul]
  push_cast
  field_simp
  ring

end AndersonEdge.Annular
