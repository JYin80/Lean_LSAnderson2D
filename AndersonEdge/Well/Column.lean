module

public import AndersonEdge.Incident.Column
public import AndersonEdge.Well.Tile

/-!
# The column relation at bounded shifted energy

(47.3) [eq:P53] on a tile, for energies on both sides of four and a free inverse variance, and for
the tile of §60. The relation on the core square is `column_fine`, whose exponent `Λ` is free.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Well

open Packet Filter

/-! ### Extension from the core to the tile -/

section Extension

variable {N r q : ℕ} [NeZero N] [NeZero q]

private theorem column_val (hN : N = 2 * r + 1) (x : ZMod N) :
    -(r : ℤ) ≤ x.valMinAbs ∧ x.valMinAbs ≤ r := by
  have h := ZMod.valMinAbs_mem_Ioc x
  simp only [Set.mem_Ioc] at h
  omega

private theorem column_val_add (hN : N = 2 * r + 1) (x : ZMod N) (t : ℤ)
    (h : -(r : ℤ) ≤ x.valMinAbs + t) (h' : x.valMinAbs + t ≤ r) :
    (x + (t : ZMod N)).valMinAbs = x.valMinAbs + t := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs], ?_⟩
  simp only [Set.mem_Ioc]
  omega

/-- The coordinates of the positions of the core in the tile. -/
private theorem column_pos (hN : N = 2 * r + 1) (hr : r + 2 ≤ 50 * q) (z : Site N) :
    ((coreAt 100 q z).1.val : ℤ) = (100 / 2 * q : ℕ) + (cen z).1 ∧
      ((coreAt 100 q z).2.val : ℤ) = (100 / 2 * q : ℕ) + (cen z).2 := by
  have key : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r →
      ((Fin.ofNat (100 * q) (((100 / 2 * q : ℕ) : ℤ) + x).toNat).val : ℤ) =
        (100 / 2 * q : ℕ) + x := by
    intro x hx hx'
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨key _ (column_val hN z.1).1 (column_val hN z.1).2,
    key _ (column_val hN z.2).1 (column_val hN z.2).2⟩

/-- The positions of the core: one-to-one onto the square, with the centre at the centre. -/
private theorem column_at (hN : N = 2 * r + 1) (hr : r + 2 ≤ 50 * q) :
    Function.Injective (coreAt 100 q : Site N → _) ∧
      Set.range (coreAt 100 q : Site N → _) = tileSquare 100 q r ∧
      coreAt 100 q (0 : Site N) = tileCtr 100 q := by
  subst hN
  obtain ⟨h1, h2, h3, -⟩ := coreAt_spec (b := 100) (q := q) (r := r) (by omega) (by omega)
  exact ⟨h1, h2, h3⟩

/-- Two integers with moduli of sum one. -/
private theorem column_one (a b : ℤ) : |a| + |b| = 1 ↔
    (a = -1 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = 0 ∧ b = 1) := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases b with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rw [h, h'] <;> omega

/-- The hopping of the tile between a site and a position of the core. -/
private theorem column_hop (hN : N = 2 * r + 1) (hr : r + 2 ≤ 50 * q)
    (i : Fin (100 * q) × Fin (100 * q)) (z : Site N) :
    tileHop (100 * q) i (coreAt 100 q z) =
      if |(i.1.val : ℤ) - (100 / 2 * q : ℕ) - (cen z).1| +
        |(i.2.val : ℤ) - (100 / 2 * q : ℕ) - (cen z).2| = 1 then 1 else 0 := by
  have h := column_pos hN hr z
  rw [tileHop, Matrix.of_apply, h.1, h.2, sub_add_eq_sub_sub, sub_add_eq_sub_sub]

/-- A sum over the tile against a function extended by zero from the core. -/
private theorem column_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {j : ι → κ}
    (hj : Function.Injective j) (g : κ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) (f : ι → ℝ) :
    ∑ i, g i (Function.extend j f 0 i) = ∑ z, g (j z) (f z) := by
  symm
  refine Finset.sum_of_injOn j hj.injOn (fun z _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun i _ hi => ?_) fun z _ => ?_
  · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ =>
      hi ⟨z, Finset.mem_coe.2 (Finset.mem_univ _), hz⟩]
    exact hg i
  · rw [hj.extend_apply]

/-- The site `z'` is the neighbour of `z` in one of the four directions, read on the coordinates,
when `z'` is not next to the boundary of the core. -/
private theorem column_shift (hN : N = 2 * r + 1) {z z' : Site N}
    (h1 : |(cen z').1| + 1 ≤ r) (h2 : |(cen z').2| + 1 ≤ r) :
    (z' = z + (1, 0) ↔ (cen z).1 - (cen z').1 = -1 ∧ (cen z).2 - (cen z').2 = 0) ∧
    (z' = z - (1, 0) ↔ (cen z).1 - (cen z').1 = 1 ∧ (cen z).2 - (cen z').2 = 0) ∧
    (z' = z + (0, 1) ↔ (cen z).1 - (cen z').1 = 0 ∧ (cen z).2 - (cen z').2 = -1) ∧
    (z' = z - (0, 1) ↔ (cen z).1 - (cen z').1 = 0 ∧ (cen z).2 - (cen z').2 = 1) := by
  have a1 := abs_le.1 (le_sub_iff_add_le.2 h1)
  have a2 := abs_le.1 (le_sub_iff_add_le.2 h2)
  simp only [cen] at a1 a2 ⊢
  have key : ∀ x y : ZMod N, ∀ t : ℤ, -(r : ℤ) ≤ y.valMinAbs + t → y.valMinAbs + t ≤ r →
      (y = x - (t : ZMod N) ↔ x.valMinAbs - y.valMinAbs = t) := by
    intro x y t ht ht'
    have h := column_val_add hN y t ht ht'
    constructor
    · intro hy
      have e : y + (t : ZMod N) = x := by rw [hy, sub_add_cancel]
      rw [e] at h
      omega
    · intro hy
      refine eq_sub_of_add_eq (ZMod.injective_valMinAbs (n := N) ?_)
      rw [h]
      omega
  have k0 : ∀ x y : ZMod N, y = x ↔ x.valMinAbs - y.valMinAbs = 0 := fun x y =>
    ⟨fun h => by rw [h, sub_self], fun h => ZMod.injective_valMinAbs (n := N) (by omega)⟩
  have b1 := key z.1 z'.1 (-1) (by omega) (by omega)
  have b2 := key z.1 z'.1 1 (by omega) (by omega)
  have b3 := key z.2 z'.2 (-1) (by omega) (by omega)
  have b4 := key z.2 z'.2 1 (by omega) (by omega)
  rw [Int.cast_neg, Int.cast_one, sub_neg_eq_add] at b1 b3
  rw [Int.cast_one] at b2 b4
  rw [← b1, ← b2, ← b3, ← b4, ← k0, ← k0]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero,
    sub_zero, and_self]

/-- The hopping of the tile at a position of the core is the periodic one, for a function which
vanishes next to the boundary of the core. -/
private theorem column_hop_in (hN : N = 2 * r + 1) (hr : r + 2 ≤ 50 * q) {f : Site N → ℝ}
    (hf : ∀ z, f z ≠ 0 → |(cen z).1| + 1 ≤ r ∧ |(cen z).2| + 1 ≤ r) (z : Site N) :
    ∑ i, tileHop (100 * q) (coreAt 100 q z) i * Function.extend (coreAt 100 q) f 0 i =
      f (z + (1, 0)) + f (z - (1, 0)) + f (z + (0, 1)) + f (z - (0, 1)) := by
  classical
  rw [column_sum (column_at hN hr).1 (fun i t => tileHop (100 * q) (coreAt 100 q z) i * t)
    (fun _ => mul_zero _) f]
  have hpt : ∀ z', tileHop (100 * q) (coreAt 100 q z) (coreAt 100 q z') * f z' =
      (if z' = z + (1, 0) then f z' else 0) + (if z' = z - (1, 0) then f z' else 0) +
        (if z' = z + (0, 1) then f z' else 0) + (if z' = z - (0, 1) then f z' else 0) := by
    intro z'
    by_cases h0 : f z' = 0
    · simp only [h0, mul_zero, ite_self, add_zero]
    · obtain ⟨h1, h2⟩ := hf z' h0
      obtain ⟨c1, c2, c3, c4⟩ := column_shift hN (z := z) h1 h2
      have hp := column_pos hN hr z
      rw [column_hop hN hr, hp.1, hp.2, add_sub_cancel_left, add_sub_cancel_left]
      simp only [c1, c2, c3, c4, column_one]
      generalize (cen z).1 - (cen z').1 = a
      generalize (cen z).2 - (cen z').2 = b
      split_ifs <;> first | omega | ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Outside the core the hopping of the tile does not see such a function. -/
private theorem column_hop_out (hN : N = 2 * r + 1) (hr : r + 2 ≤ 50 * q) {f : Site N → ℝ}
    (hf : ∀ z, f z ≠ 0 → |(cen z).1| + 1 ≤ r ∧ |(cen z).2| + 1 ≤ r)
    {i : Fin (100 * q) × Fin (100 * q)} (hi : i ∉ tileSquare 100 q r) :
    ∑ j, tileHop (100 * q) i j * Function.extend (coreAt 100 q) f 0 j = 0 := by
  rw [column_sum (column_at hN hr).1 (fun j t => tileHop (100 * q) i j * t)
    (fun _ => mul_zero _) f]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h0 : f z = 0
  · rw [h0, mul_zero]
  · obtain ⟨h1, h2⟩ := hf z h0
    rw [column_hop hN hr]
    refine mul_eq_zero_of_left (ite_eq_right_iff.2 fun h => (hi ?_).elim) _
    have a1 := abs_le.1 (le_sub_iff_add_le.2 h1)
    have a2 := abs_le.1 (le_sub_iff_add_le.2 h2)
    have hq : (tileCtr 100 q).1.val = 100 / 2 * q ∧ (tileCtr 100 q).2.val = 100 / 2 * q :=
      ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
    rw [column_one] at h
    simp only [tileSquare, Set.mem_ofPred_eq, hq.1, hq.2, abs_le]
    omega

/-- The operator of the tile on a function of the tile. -/
private theorem column_mulVec {P : ℕ} (M E : ℝ) (x f : TileField P) (i : Fin P × Fin P) :
    (siteMat M E x).mulVec f i =
      (∑ j, tileHop P i j * f j) + (x i / Real.sqrt M - E) * f i := by
  rw [siteMat, Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply,
    Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  unfold Matrix.mulVec dotProduct
  ring

end Extension

/-- The operator of §45.1 [sub:packet-1], multiplied by `-h²`, is the hopping minus a multiple of
the identity plus the field `X` in the units of the tile. -/
private theorem column_op {N : ℕ} [NeZero N] {M d : ℝ} (hM : 0 < M) (hu : 0 < edgeU M (4 - d))
    (X f : Site N → ℝ) (z : Site N) :
    -(packH M d ^ 2 * packOp M d X f z) =
      f (z + (1, 0)) + f (z - (1, 0)) + f (z + (0, 1)) + f (z - (0, 1)) +
        (d + X z / Real.sqrt M - 4) * f z := by
  have hs : 0 < Real.sqrt (edgeU M (4 - d)) := Real.sqrt_pos.2 hu
  have hm : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hh : packH M d = Real.sqrt (edgeU M (4 - d)) / Real.sqrt M := by
    rw [packH, Real.sqrt_div hu.le]
  have hh0 : packH M d ≠ 0 := by rw [hh]; positivity
  have h1 : packH M d ^ 2 * (X z / (packH M d * Real.sqrt (edgeU M (4 - d)))) =
      X z / Real.sqrt M := by
    rw [hh]
    field_simp
  have h2 : packH M d ^ 2 * (d / packH M d ^ 2) = d := by field_simp
  have h3 : packH M d ^ 2 * (packH M d ^ 2)⁻¹ = 1 := by field_simp
  rw [packOp, latLap]
  linear_combination (-(4 * f z - (f (z + (1, 0)) + f (z - (1, 0)) + f (z + (0, 1)) +
    f (z - (0, 1))))) * h3 + f z * h2 + f z * h1

/-- The side of the core. -/
private theorem column_side (M : ℝ) : coreSide M = 2 * ⌈8 * Real.sqrt M⌉₊ + 1 := by
  rw [coreSide]

/-- The square `D₀` is far from the boundary of the core. -/
private theorem column_far {N : ℕ} {M d : ℝ} (hM : 1 ≤ M) (hu : 0 < edgeU M (4 - d))
    {z : Site N} (hz : z ∈ (innerSq M d 0 : Set (Site N))) :
    |(cen z).1| + 1 ≤ (⌈8 * Real.sqrt M⌉₊ : ℤ) ∧ |(cen z).2| + 1 ≤ (⌈8 * Real.sqrt M⌉₊ : ℤ) := by
  have hs : 0 < Real.sqrt (edgeU M (4 - d)) := Real.sqrt_pos.2 hu
  have hm : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have hm0 : 0 < Real.sqrt M := one_pos.trans_le hm
  have hc := Nat.le_ceil (8 * Real.sqrt M)
  have key : ∀ a : ℤ, packH M d * |(a : ℝ)| ≤ 4 * Real.sqrt (edgeU M (4 - d)) - 0 →
      |a| + 1 ≤ (⌈8 * Real.sqrt M⌉₊ : ℤ) := by
    intro a ha
    rw [packH, Real.sqrt_div hu.le, sub_zero, div_mul_eq_mul_div, div_le_iff₀ hm0, mul_assoc,
      mul_left_comm] at ha
    have h1 : |(a : ℝ)| ≤ 4 * Real.sqrt M := le_of_mul_le_mul_left ha hs
    have h2 : ((|a| + 1 : ℤ) : ℝ) ≤ ((⌈8 * Real.sqrt M⌉₊ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  exact ⟨key _ hz.1, key _ hz.2⟩

/-- The form bounds and the witness of (45.2) [eq:P42] with a residual in `L²` satisfy the
hypotheses of `column_fine`, §60.4 [ss:well:4]. -/
theorem witness_dual {N : ℕ} [NeZero N] {M d t : ℝ} {X ψ : Site N → ℝ} (ht : 0 ≤ t)
    (hF : FormOK (3 / 4) (edgeU M (4 - d) ^ 6 / 2) M d X) (hψ : IsWitness t M d X ψ) :
    FormOK (1 / 2) (edgeU M (4 - d) ^ 6) M d X ∧ IsDualWitness t M d X ψ := by
  have hm : ∀ f : Site N → ℝ, 0 ≤ latMass (packH M d) f := fun f =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg : ∀ f : Site N → ℝ, 0 ≤ latGrad f := fun f =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 0 ≤ edgeU M (4 - d) ^ 6 := (show Even 6 by decide).pow_nonneg _
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  refine ⟨fun f g hf hg' => ?_, h1, h2, h3, fun f _ => ?_⟩
  · obtain ⟨a1, a2⟩ := hF f g hf hg'
    refine ⟨?_, a2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
    linarith [hg f, mul_nonneg hb (hm f)]
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (packOp M d X ψ)
    have h5 : latPair (packH M d) f (packOp M d X ψ) ^ 2 ≤
        latMass (packH M d) f * latMass (packH M d) (packOp M d X ψ) := by
      unfold latPair latMass
      calc (packH M d ^ 2 * ∑ x, f x * packOp M d X ψ x) ^ 2
          = (packH M d ^ 2) ^ 2 * (∑ x, f x * packOp M d X ψ x) ^ 2 := by ring
        _ ≤ (packH M d ^ 2) ^ 2 * ((∑ x, f x ^ 2) * ∑ x, packOp M d X ψ x ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring
    have h6 : latMass (packH M d) f ≤ latH1 (packH M d) f := by
      unfold latH1
      linarith [hg f]
    have h7 : 0 ≤ latH1 (packH M d) f := (hm f).trans h6
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg ht (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt h7, mul_comm]
    exact h5.trans (mul_le_mul h6 h4 (hm _) h7)

/-- A column relation on the periodic core square gives one on the tile, §§47.2, 60.4 [ss:well:4],
for a free inverse variance: the function and the errors stay away from the boundary of the core.
The field `X` of the frame at the distance `d` and the field `x` of the tile at the energy `E` give
the same operator. -/
theorem pinColumn_of_core {q : ℕ} [NeZero q] {M d E H δ ε : ℝ} (hM : 1 ≤ M)
    (hq : Real.sqrt M ≤ q) (hu : 0 < edgeU M (4 - d)) (hu' : edgeU M (4 - d) ≤ 4 * M) {J : Type}
    {pos : J → Fin (100 * q) × Fin (100 * q)} {x : TileField (100 * q)}
    {X w₀ c e : Site (coreSide M) → ℝ}
    (hX : ∀ z, d + X z / Real.sqrt M = 4 - E + coreField (coreSide M) x z / Real.sqrt M)
    (h0 : w₀ 0 = 1) (hs : SuppIn (innerSq M d 0) w₀) (hH : ∀ z, |w₀ z| ≤ H)
    (heq : ∀ z, -(packH M d ^ 2 * packOp M d X w₀ z) = c z + e z)
    (hc : ∀ z, coreAt 100 q z ∉ Set.range pos → c z = 0) (hc1 : ∑ z, |c z| ≤ δ)
    (he : Real.sqrt (∑ z, e z ^ 2) ≤ ε) :
    PinColumn M E pos (tileCtr 100 q) (tileSquare 100 q ⌈8 * Real.sqrt M⌉₊) H δ ε x := by
  classical
  have hm : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have hN := column_side M
  have hr0 : ⌈8 * Real.sqrt M⌉₊ ≤ 8 * q := Nat.ceil_le.2 (by push_cast; linarith)
  have hq1 : 1 ≤ q := NeZero.one_le
  have hr : ⌈8 * Real.sqrt M⌉₊ + 2 ≤ 50 * q := by omega
  obtain ⟨i1, i2, i3⟩ := column_at hN hr
  have hf : ∀ z, w₀ z ≠ 0 → |(cen z).1| + 1 ≤ (⌈8 * Real.sqrt M⌉₊ : ℤ) ∧
      |(cen z).2| + 1 ≤ (⌈8 * Real.sqrt M⌉₊ : ℤ) := fun z hz =>
    column_far hM hu (by_contra fun h => hz (hs z h))
  have hout : ∀ (f : Site (coreSide M) → ℝ), ∀ i ∉ tileSquare 100 q ⌈8 * Real.sqrt M⌉₊,
      Function.extend (coreAt 100 q) f 0 i = 0 := fun f i hi =>
    Function.extend_apply' _ _ _ fun h => hi (i2 ▸ h)
  refine ⟨Function.extend (coreAt 100 q) w₀ 0, Function.extend (coreAt 100 q) c 0,
    Function.extend (coreAt 100 q) e 0, ?_, hout w₀, fun i => ?_, funext fun i => ?_,
    fun i hi => ?_, ?_, hout e, ?_⟩
  · rw [← i3, i1.extend_apply, h0]
  · by_cases hi : i ∈ tileSquare 100 q ⌈8 * Real.sqrt M⌉₊
    · obtain ⟨z, rfl⟩ := i2.symm ▸ hi
      rw [i1.extend_apply]
      exact hH z
    · rw [hout _ _ hi, abs_zero]
      exact (abs_nonneg _).trans (hH 0)
  · rw [column_mulVec, Pi.add_apply]
    by_cases hi : i ∈ tileSquare 100 q ⌈8 * Real.sqrt M⌉₊
    · obtain ⟨z, rfl⟩ := i2.symm ▸ hi
      rw [column_hop_in hN hr hf, i1.extend_apply, i1.extend_apply, i1.extend_apply, ← heq z,
        column_op (by linarith) hu, hX z, coreField]
      ring
    · rw [column_hop_out hN hr hf hi, hout _ _ hi, hout _ _ hi, hout _ _ hi]
      ring
  · by_cases h : i ∈ tileSquare 100 q ⌈8 * Real.sqrt M⌉₊
    · obtain ⟨z, rfl⟩ := i2.symm ▸ h
      rw [i1.extend_apply]
      exact hc z hi
    · exact hout _ _ h
  · rw [column_sum i1 (fun _ t => |t|) (fun _ => abs_zero)]
    exact hc1
  · rw [column_sum i1 (fun _ t => t ^ 2) (fun _ => zero_pow two_ne_zero)]
    exact he

/-! ### The tile of §60 -/

/-- The inverse variance of the tile of §60. -/
private theorem column_near_M (A k u a₀ Bch CΘ C₀ : ℝ) :
    (nearTile A k u a₀ Bch CΘ C₀).M = (meshInv A k : ℝ) ^ 2 := rfl

/-- The energy of the tile of §60. -/
private theorem column_near_E (A k u a₀ Bch CΘ C₀ : ℝ) :
    (nearTile A k u a₀ Bch CΘ C₀).E = meshEnergy (meshInv A k : ℝ)⁻¹ u := rfl

/-- The radius of the core of the tile of §60. -/
private theorem column_near_rc (A k u a₀ Bch CΘ C₀ : ℝ) :
    (nearTile A k u a₀ Bch CΘ C₀).rc = 8 * meshInv A k := rfl

private theorem column_mesh_ge (A k : ℝ) : Real.exp (A * k) ≤ meshInv A k := Nat.le_ceil _

private theorem column_mesh_pos (A k : ℝ) : 1 ≤ meshInv A k := (well_meshInv_neZero A k).one_le

private theorem column_mesh_log {A k : ℝ} (hA : 0 < A) (hk : 0 ≤ k) :
    0 ≤ Real.log (meshInv A k) ∧ Real.log (meshInv A k) ≤ A * k + 1 := by
  have h0 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast column_mesh_pos A k
  have h1 : (meshInv A k : ℝ) ≤ Real.exp (A * k) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have h2 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨Real.log_nonneg h0, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
  nlinarith

private theorem column_mesh_sq {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∀ᶠ k : ℝ in atTop, c * k ≤ (meshInv A k : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (|c| / A ^ 2), eventually_gt_atTop 0] with k h1 hk
  have h2 : A * k ≤ meshInv A k := by
    linarith [Real.add_one_le_exp (A * k), column_mesh_ge A k]
  rw [div_le_iff₀ (by positivity)] at h1
  calc c * k ≤ |c| * k := by gcongr; exact le_abs_self c
    _ ≤ k * A ^ 2 * k := by gcongr
    _ = (A * k) ^ 2 := by ring
    _ ≤ _ := by gcongr

private theorem column_wellD {A d₀ : ℝ} (hA : 0 < A) (hd : 0 < d₀) :
    ∀ᶠ k : ℝ in atTop, |wellD (meshInv A k) k| ≤ d₀ := by
  filter_upwards [column_mesh_sq hA ((A + 2) / d₀), eventually_ge_atTop 1] with k h1 h2
  have hk : 0 < k := by linarith
  have hq0 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast column_mesh_pos A k
  have hq : (0 : ℝ) < (meshInv A k : ℝ) ^ 2 := by positivity
  have hl := column_mesh_log hA hk.le
  have hpi := Real.pi_gt_three
  have h3 : 0 ≤ Real.log (meshInv A k) / (2 * Real.pi) := div_nonneg hl.1 (by positivity)
  have h4 : Real.log (meshInv A k) / (2 * Real.pi) ≤ A * k + 1 :=
    (div_le_self hl.1 (by linarith)).trans hl.2
  rw [wellD, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at h1
  have h5 : |k - Real.log (meshInv A k) / (2 * Real.pi)| ≤ (A + 2) * k := by
    rw [abs_le]
    constructor <;> nlinarith [mul_pos hA hk]
  linarith

/-- `e^{-k^{0.005}}` is below every power of `k`. -/
private theorem column_ev_power (C : ℝ) :
    ∀ᶠ k : ℝ in atTop, Real.exp (-k ^ (0.005 : ℝ)) ≤ k ^ (-C) := by
  filter_upwards [(isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.005 by norm_num)).bound
    (show 0 < (|C| + 1)⁻¹ by positivity), eventually_ge_atTop 1] with k h1 hk
  have h2 : 0 ≤ Real.log k := Real.log_nonneg hk
  rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  rw [Real.rpow_def_of_pos (by linarith : 0 < k) (-C)]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self C) h2]

/-- `e^{-c k^{19.5}}` is below every exponential. -/
private theorem column_ev_exp {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ k : ℝ in atTop, K * k ≤ c * k ^ (19.5 : ℝ) := by
  have h0 := tendsto_rpow_atTop (show (0 : ℝ) < 18.5 by norm_num)
  filter_upwards [h0.eventually_ge_atTop (K / c), eventually_gt_atTop 0] with k h1 hk
  rw [div_le_iff₀' hc] at h1
  have h2 : k ^ (19.5 : ℝ) = k ^ (18.5 : ℝ) * k := by
    rw [← Real.rpow_add_one hk.ne']
    norm_num
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 hk.le

/-- The error of (47.3) [eq:P53] on the rows next to `D₀` against `e^{-D₁ k}`. -/
private theorem column_error {A k C D₁ c h ε : ℝ} (hA : 0 < A) (hk : 1 ≤ k) (hC : 0 < C)
    (hh : h = Real.sqrt k / meshInv A k) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hK : (C + A + 1 + |D₁|) * k ≤ c * k ^ (19.5 : ℝ)) :
    C * h⁻¹ * Real.exp (-(c * k ^ (19.5 : ℝ))) * ε ≤ Real.exp (-(D₁ * k)) := by
  have hq1 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast column_mesh_pos A k
  have hq0 : (0 : ℝ) < meshInv A k := by linarith
  have hs : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk
  have h1 : h⁻¹ ≤ Real.exp (A * k + 1) := by
    rw [hh, inv_div]
    exact (div_le_self hq0.le hs).trans
      ((Real.log_le_iff_le_exp hq0).1 (column_mesh_log hA (by linarith)).2)
  have h2 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have h0 : 0 ≤ h⁻¹ := by rw [hh]; positivity
  calc C * h⁻¹ * Real.exp (-(c * k ^ (19.5 : ℝ))) * ε
      ≤ Real.exp C * Real.exp (A * k + 1) * Real.exp (-(c * k ^ (19.5 : ℝ))) * 1 := by gcongr
    _ = Real.exp (C + (A * k + 1) + -(c * k ^ (19.5 : ℝ))) := by
        rw [Real.exp_add (C + (A * k + 1)), Real.exp_add C, mul_one]
    _ ≤ _ := Real.exp_le_exp.2 (by
        linarith [mul_le_mul_of_nonneg_right (le_abs_self D₁) (by linarith : 0 ≤ k),
          mul_le_mul_of_nonneg_left hk hC.le])

/-- The two operators agree in the frame of §60: the reference energy at the size `k` with the field
`wellX` and the energy of the tile. -/
private theorem column_frame {q : ℕ} (hq : 1 ≤ q) (k u : ℝ) {ι : Type*} (V : ι → ℝ) (i : ι) :
    wellD q k + wellX q k u V i / Real.sqrt ((q : ℝ) ^ 2) =
      4 - meshEnergy (q : ℝ)⁻¹ u + V i / Real.sqrt ((q : ℝ) ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.sqrt_sq hq0.le, wellX, wellD, meshEnergy, one_div, inv_inv]
  field_simp
  ring

/-- (47.3) [eq:P53] for the tile with pins of §60, for almost every field of the base law: the error
on the rows next to `D₀` is below `e^{-D₁ k}` for every fixed `D₁`, and `‖c‖₁` is below the
amplitude `k^{-W}` for every fixed `W`. -/
theorem near_column (A U : ℝ) (hA : 0 < A) (Cn : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ D₁ W a₀ Bch CΘ C₀ D' a' : ℝ, ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
    ∀ p : PinTile 100 (meshInv A k),
      let s := nearTile A k u a₀ Bch CΘ C₀
      IsNearTile s k u D' a' Cn W p → ∀ᵐ w ∂p.base, PinColumn s.M s.E p.pos
        (tileCtr 100 (meshInv A k)) (tileSquare 100 (meshInv A k) s.rc) (k ^ C') p.amp
        (Real.exp (-(D₁ * k))) w.2 := by
  classical
  obtain ⟨d₀, c₀, hd₀, hc₀, H⟩ := Incident.column_fine (2 * A + 2) (by positivity)
  obtain ⟨C', u₀, hC', H⟩ := H Cn
  refine ⟨C', hC', fun D₁ W a₀ Bch CΘ C₀ D' a' => ?_⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((column_wellD hA hd₀).and ((column_mesh_sq hA 1).and
    ((column_ev_power C').and ((column_ev_power (C' + W)).and
      ((column_ev_exp hc₀ (C' + A + 1 + |D₁|)).and
        ((eventually_ge_atTop 1).and (eventually_ge_atTop u₀)))))))
  refine ⟨k₀, ?_⟩
  intro k u hk _ p s hp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hk₀ k hk
  have hk0 : 0 < k := by linarith
  have hq0 := column_mesh_pos A k
  have hq1 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast hq0
  have hk4 : k ≤ 4 * (meshInv A k : ℝ) ^ 2 := by
    rw [one_mul] at b2
    linarith [sq_nonneg (meshInv A k : ℝ)]
  obtain ⟨e1, e2, -⟩ := frame_size hq0 hk0 hk4
  have hsq : Real.sqrt ((meshInv A k : ℝ) ^ 2) = meshInv A k := Real.sqrt_sq (by linarith)
  have hce : ⌈8 * Real.sqrt ((meshInv A k : ℝ) ^ 2)⌉₊ = 8 * meshInv A k := by
    rw [hsq]
    exact_mod_cast Nat.ceil_natCast (8 * meshInv A k)
  obtain ⟨i1, -, i3⟩ := column_at (N := coreSide ((meshInv A k : ℝ) ^ 2)) (q := meshInv A k)
    (r := ⌈8 * Real.sqrt ((meshInv A k : ℝ) ^ 2)⌉₊) (column_side _) (by omega)
  obtain ⟨hn0, hnet⟩ := hp.net
  let Q : Finset (Site (coreSide ((meshInv A k : ℝ) ^ 2))) :=
    Finset.univ.filter fun z => coreAt 100 (meshInv A k) z ∈ Set.range p.pos
  have hmem : ∀ z, z ∈ Q ↔ coreAt 100 (meshInv A k) z ∈ Set.range p.pos := fun z => by
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (Q.card : ℝ) ≤ k ^ Cn := by
    refine le_trans ?_ hp.law.card_le
    have h8 : (Q.image (coreAt 100 (meshInv A k))).card ≤ (Finset.univ.image p.pos).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj⟩ := (hmem z).1 hz
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    rw [Finset.card_image_of_injective _ i1] at h8
    exact_mod_cast h8.trans Finset.card_image_le
  have hlog : Real.log ((meshInv A k : ℝ) ^ 2) ≤ (2 * A + 2) * k := by
    rw [Real.log_pow]
    push_cast
    linarith [(column_mesh_log hA hk0.le).2]
  have hh : packH ((meshInv A k : ℝ) ^ 2) (wellD (meshInv A k) k) ≤ k ^ (-20 : ℝ) := by
    refine hnet.1.trans ?_
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le b6 (by norm_num)
  have hpin : IsPinNet ((meshInv A k : ℝ) ^ 2) (wellD (meshInv A k) k) (k ^ (-20 : ℝ))
      {z | z ∈ Q} := by
    simp only [hmem]
    exact hnet.isPinNet
  have hε1 : Real.exp (-k ^ (0.005 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg hk0.le _))
  have H := H ((meshInv A k : ℝ) ^ 2) (wellD (meshInv A k) k) (Real.exp (-k ^ (0.005 : ℝ)))
    (one_le_pow₀ hq1) b1 (by rwa [e1])
  rw [e1] at H
  have H := H hlog (Real.exp_pos _) b3 Q hcard (fun h => hn0 (i3 ▸ (hmem 0).1 h)) hh hpin
  refine hp.witness.mono fun w hw => ?_
  obtain ⟨-, hw1, ψ, hψ⟩ := hw
  obtain ⟨g1, g2⟩ := witness_dual (Real.exp_pos _).le (by rwa [e1]) hψ
  rw [e1] at g1
  obtain ⟨w₀, c, e, a1, a2, a3, a4, a5, a6, -, -, a9⟩ := H _ ψ g1 g2
  have hamp : k ^ C' * Real.exp (-k ^ (0.005 : ℝ)) ≤ p.amp := by
    rw [hp.law.amp_eq]
    calc k ^ C' * Real.exp (-k ^ (0.005 : ℝ)) ≤ k ^ C' * k ^ (-(C' + W)) := by gcongr
      _ = k ^ (-W) := by
        rw [← Real.rpow_add hk0]
        congr 1
        ring
  have hfin := pinColumn_of_core (E := meshEnergy (meshInv A k : ℝ)⁻¹ u) (pos := p.pos) (x := w.2)
    (one_le_pow₀ hq1) hsq.le (by rwa [e1]) (by rwa [e1])
    (fun z => column_frame hq0 k u _ z) a1 a2 a3 a4
    (fun z hz => a5 z fun h => hz ((hmem z).1 h))
    (a6.trans hamp) (a9.trans (column_error hA b6 hC' e2 (Real.exp_pos _).le hε1 b5))
  rw [hce] at hfin
  rw [column_near_M, column_near_E, column_near_rc]
  exact hfin

end AndersonEdge.Well
