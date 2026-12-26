module

public import AndersonEdge.Form.Grid
public import AndersonEdge.Packet.Space

/-!
# The operator of the packet and its two properties

The physical operator on the periodic square of the core of a tile, the massive corrector with the
bounds (45.4) [eq:P44], and the form bounds and the witness (45.2) [eq:P42].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Packet

/-- The side `2 ⌈8 √M⌉ + 1` of the core in sites (§44.2); `16 √u + O(h)` in the unit `h⁻¹`. -/
def coreSide (M : ℝ) : ℕ := 2 * ⌈8 * Real.sqrt M⌉₊ + 1

/-- The side of the core is positive. -/
instance coreSide_neZero (M : ℝ) : NeZero (coreSide M) := ⟨by unfold coreSide; omega⟩

/-- `h = √(u/M)` with `u = M d + log M / (4π)` (§45.1). -/
def packH (M d : ℝ) : ℝ := Real.sqrt (edgeU M (4 - d) / M)

variable {N : ℕ} [NeZero N]

/-- `𝒜_X = h⁻² (E - H) = L_h - d/h² - Z`, `Z = X / (h √u)` (§45.1). -/
def packOp (M d : ℝ) (X f : Site N → ℝ) (x : Site N) : ℝ :=
  latLap (packH M d) f x - (d / packH M d ^ 2 +
    X x / (packH M d * Real.sqrt (edgeU M (4 - d)))) * f x

/-- `Y = (u + L_h)⁻¹ Z` (§45.2). -/
def packY (M d : ℝ) (X : Site N → ℝ) : Site N → ℝ :=
  gridMult (fun k => (((packH M d * Real.sqrt (edgeU M (4 - d)) * N *
    (edgeU M (4 - d) + gridSymbol k / (packH M d * N) ^ 2))⁻¹ : ℝ) : ℂ)) X

/-- `Q(x) = (2h²)⁻¹ Σ_{y ∼ x} (Y y - Y x)²` (§45.2). -/
def packQ (h : ℝ) (Y : Site N → ℝ) (x : Site N) : ℝ :=
  (2 * h ^ 2)⁻¹ * nbrSum (fun a b => (Y b - Y a) ^ 2) x

/-- The bounds (45.4) [eq:P44] with constant `C`. The conjugated form is compared on the whole
periodic square. -/
structure BackgroundOK (C M d : ℝ) (X : Site N → ℝ) : Prop where
  /-- The supremum of the corrector. -/
  sup : ∀ x, |packY M d X x| ≤ C * Real.sqrt (Real.log (edgeU M (4 - d))) / edgeU M (4 - d)
  /-- The local norms of the gradient, of `V = uY` and of `Q` on unit boxes. -/
  loc : ∀ a : Site N, packH M d ^ 2 * ∑ x with packH M d * torusDist a x ≤ 1,
    (((packY M d X (x + (1, 0)) - packY M d X x) / packH M d) ^ 4 +
      ((packY M d X (x + (0, 1)) - packY M d X x) / packH M d) ^ 4 +
      (edgeU M (4 - d) * packY M d X x) ^ 2 + packQ (packH M d) (packY M d X) x ^ 2) ≤ C
  /-- The conjugated operator is close to `L_h - 1`. -/
  form : ∀ f g : Site N → ℝ,
    |latPair (packH M d) f (fun x => Real.exp (packY M d X x) *
        packOp M d X (fun y => Real.exp (packY M d X y) * g y) x) -
      latPair (packH M d) f (fun x => latLap (packH M d) g x - g x)| ≤
    C * edgeU M (4 - d) ^ (-0.47 : ℝ) *
      (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g))

/-! ### The corrector on characters -/

/-- The characters of `ℤ/N` at `j` and `-j` add up to `2 - 4 sin²(π j / N)`. -/
private lemma stdAddChar_add_neg (j : ZMod N) :
    (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) =
      ((2 - 4 * Real.sin (Real.pi * j.val / N) ^ 2 : ℝ) : ℂ) := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (((2 * Real.pi * j.val / N : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have e : Real.cos (2 * Real.pi * j.val / N) =
      1 - 2 * Real.sin (Real.pi * j.val / N) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub,
      show 2 * (Real.pi * j.val / N) = 2 * Real.pi * j.val / N by ring]
    ring
  rw [AddChar.map_neg_eq_conj, Complex.add_conj, h, Complex.exp_ofReal_mul_I_re, e]
  congr 1
  ring

/-- A character is an eigenfunction of `4 - A` with eigenvalue `ρ(k) / N²`. -/
private lemma phase_lap (k x : Site N) :
    4 * Anderson2D.Fourier.phase N k x - (Anderson2D.Fourier.phase N k (x + (1, 0)) +
        Anderson2D.Fourier.phase N k (x - (1, 0)) + Anderson2D.Fourier.phase N k (x + (0, 1)) +
        Anderson2D.Fourier.phase N k (x - (0, 1))) =
      ((gridSymbol k / (N : ℝ) ^ 2 : ℝ) : ℂ) * Anderson2D.Fourier.phase N k x := by
  have hadd : ∀ v : Site N, Anderson2D.Fourier.phase N k (x + v) =
      Anderson2D.Fourier.phase N k x * Anderson2D.Fourier.phase N k v := by
    intro v
    simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have a1 : Anderson2D.Fourier.phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [Anderson2D.Fourier.phase]
  have a2 : Anderson2D.Fourier.phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [Anderson2D.Fourier.phase]
  have b1 : Anderson2D.Fourier.phase N k (-(1, 0)) = ZMod.stdAddChar (-k.1) := by
    simp [Anderson2D.Fourier.phase]
  have b2 : Anderson2D.Fourier.phase N k (-(0, 1)) = ZMod.stdAddChar (-k.2) := by
    simp [Anderson2D.Fourier.phase]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have s1 := stdAddChar_add_neg k.1
  have s2 := stdAddChar_add_neg k.2
  have hρ : ((gridSymbol k / (N : ℝ) ^ 2 : ℝ) : ℂ) =
      4 * ((Real.sin (Real.pi * k.1.val / N) : ℂ) ^ 2 +
        (Real.sin (Real.pi * k.2.val / N) : ℂ) ^ 2) := by
    unfold gridSymbol
    push_cast
    field_simp
  rw [sub_eq_add_neg x, sub_eq_add_neg x, hadd, hadd, hadd, hadd, a1, a2, b1, b2, hρ]
  push_cast at s1 s2 ⊢
  linear_combination (-(Anderson2D.Fourier.phase N k x)) * s1 -
    Anderson2D.Fourier.phase N k x * s2

/-- The equation of the corrector. -/
theorem packY_eq {M d : ℝ} (hM : 1 ≤ M) (hu : 0 < edgeU M (4 - d)) (X : Site N → ℝ) (x : Site N) :
    latLap (packH M d) (packY M d X) x + edgeU M (4 - d) * packY M d X x =
      X x / (packH M d * Real.sqrt (edgeU M (4 - d))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hh : 0 < packH M d := Real.sqrt_pos.2 (div_pos hu (by linarith))
  set u := edgeU M (4 - d) with hu_def
  set h := packH M d with hh_def
  set c : Site N → ℂ := fun k =>
    (((h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2))⁻¹ : ℝ) : ℂ) *
      gridHat (fun y => ((N * X y : ℝ) : ℂ)) k with hc
  have hY : packY M d X = fun y => (∑ k, c k * Anderson2D.Fourier.phase N k y).re := rfl
  have hlap : 4 * (∑ k, c k * Anderson2D.Fourier.phase N k x).re -
      ((∑ k, c k * Anderson2D.Fourier.phase N k (x + (1, 0))).re +
        (∑ k, c k * Anderson2D.Fourier.phase N k (x - (1, 0))).re +
        (∑ k, c k * Anderson2D.Fourier.phase N k (x + (0, 1))).re +
        (∑ k, c k * Anderson2D.Fourier.phase N k (x - (0, 1))).re) =
      (∑ k, c k * (((gridSymbol k / (N : ℝ) ^ 2 : ℝ) : ℂ) *
        Anderson2D.Fourier.phase N k x)).re := by
    have e4 : ∑ k, c k * (4 * Anderson2D.Fourier.phase N k x) =
        4 * ∑ k, c k * Anderson2D.Fourier.phase N k x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [← phase_lap, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Complex.sub_re, Complex.add_re, e4]
    simp [Complex.mul_re]
  have hhat : ∀ k, gridHat (fun y => ((N * X y : ℝ) : ℂ)) k =
      (N : ℂ) * gridHat (fun y => (X y : ℂ)) k := by
    intro k
    simp only [gridHat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  have key : ∀ k, (((h ^ 2)⁻¹ : ℝ) : ℂ) * (c k * (((gridSymbol k / (N : ℝ) ^ 2 : ℝ) : ℂ) *
        Anderson2D.Fourier.phase N k x)) + (u : ℂ) * (c k * Anderson2D.Fourier.phase N k x) =
      (((h * Real.sqrt u)⁻¹ : ℝ) : ℂ) *
        (gridHat (fun y => (X y : ℂ)) k * Anderson2D.Fourier.phase N k x) := by
    intro k
    have hρ : 0 ≤ gridSymbol k := by
      unfold gridSymbol
      positivity
    have hden : u + gridSymbol k / (h * N) ^ 2 ≠ 0 := by positivity
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    have hr : (h ^ 2)⁻¹ * ((h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2))⁻¹ * N *
          (gridSymbol k / (N : ℝ) ^ 2)) +
        u * ((h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2))⁻¹ * N) =
        (h * Real.sqrt u)⁻¹ := by
      have e : (h ^ 2)⁻¹ * (gridSymbol k / (N : ℝ) ^ 2) = gridSymbol k / (h * N) ^ 2 := by
        field_simp
      have e' : ∀ a : ℝ, (h ^ 2)⁻¹ * (a * N * (gridSymbol k / (N : ℝ) ^ 2)) + u * (a * N) =
          a * N * (u + gridSymbol k / (h * N) ^ 2) := fun a => by
        rw [← e]
        ring
      rw [e', mul_inv, mul_inv]
      field_simp
    simp only [hc, hhat]
    generalize (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2))⁻¹ = a at hr ⊢
    have hrc := congrArg Complex.ofReal hr
    push_cast at hrc ⊢
    linear_combination (gridHat (fun y => (X y : ℂ)) k * Anderson2D.Fourier.phase N k x) * hrc
  unfold latLap
  rw [hY]
  simp only []
  rw [hlap, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.add_re, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => key k,
    ← Finset.mul_sum, gridHat_inversion, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]

/-- The square `D₀` of radius `4 √u - ρ` about the centre (§45.1). -/
def innerSq (M d ρ : ℝ) : Set (Site N) :=
  {x | packH M d * |((cen x).1 : ℝ)| ≤ 4 * Real.sqrt (edgeU M (4 - d)) - ρ ∧
    packH M d * |((cen x).2 : ℝ)| ≤ 4 * Real.sqrt (edgeU M (4 - d)) - ρ}

/-- The form bounds of (45.2) [eq:P42] on `D₀` with the constants `a` of the gradient and `b` of the
mass and of the upper bound. -/
def FormOK (a b M d : ℝ) (X : Site N → ℝ) : Prop :=
  ∀ f g : Site N → ℝ, SuppIn (innerSq M d 0) f → SuppIn (innerSq M d 0) g →
    a * latGrad f - b * latMass (packH M d) f ≤ latPair (packH M d) f (packOp M d X f) ∧
      |latPair (packH M d) f (packOp M d X g)| ≤
        b * (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g))

/-- The witness of (45.2) [eq:P42]: a function supported at distance at least one inside `D₀`, with
value one at the centre, `H¹` norm at most `u⁶` and residual at most `t` in `L²`. -/
def IsWitness (t M d : ℝ) (X ψ : Site N → ℝ) : Prop :=
  SuppIn (innerSq M d 1) ψ ∧ ψ 0 = 1 ∧ latH1 (packH M d) ψ ≤ (edgeU M (4 - d) ^ 6) ^ 2 ∧
    latMass (packH M d) (packOp M d X ψ) ≤ t ^ 2

/-- The witness with the residual measured in `H⁻¹(D₀)`, end of §45.1 [sub:packet-1]. -/
def IsDualWitness (t M d : ℝ) (X ψ : Site N → ℝ) : Prop :=
  SuppIn (innerSq M d 1) ψ ∧ ψ 0 = 1 ∧ latH1 (packH M d) ψ ≤ (edgeU M (4 - d) ^ 6) ^ 2 ∧
    DualLe (packH M d) (innerSq M d 0) (packOp M d X ψ) t

end AndersonEdge.Packet
