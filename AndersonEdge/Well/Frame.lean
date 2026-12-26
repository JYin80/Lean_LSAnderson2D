module

public import AndersonEdge.Packet.Forms
public import AndersonEdge.Removal.TileInputs

/-!
# The shifted energy in the frame of the packet

The operator `D = L_h + c_h - u - V/h` of §60 at mesh `h = 1/q`, divided by the auxiliary size `k`,
is the operator of §45.1 [sub:packet-1] at size `k`: the reference energy is that of the shifted
energy `k`, and the difference `k - u` goes into the field as a constant. The statements hold for
both signs of `u` and of `4 - E`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Well

open Packet

/-- `d_k = 4 - E_k = (k - c_h)/q²`, the reference energy at size `k` (§60). -/
def wellD (q : ℕ) (k : ℝ) : ℝ := (k - Real.log q / (2 * Real.pi)) / (q : ℝ) ^ 2

/-- The field `V - (k - u) h` at the reference energy (§60). -/
def wellX {ι : Type*} (q : ℕ) (k u : ℝ) (V : ι → ℝ) (i : ι) : ℝ := V i - (k - u) / q

/-- The sizes of the frame: the parameter of §45.1 [sub:packet-1] is `k`, the mesh is `η = h √k`,
and the core has `16 q + 1` sites on a side. -/
theorem frame_size {q : ℕ} {k : ℝ} (hq : 1 ≤ q) (hk : 0 < k) (hkq : k ≤ 4 * (q : ℝ) ^ 2) :
    edgeU ((q : ℝ) ^ 2) (4 - wellD q k) = k ∧
      packH ((q : ℝ) ^ 2) (wellD q k) = Real.sqrt k / q ∧
      coreSide ((q : ℝ) ^ 2) = 16 * q + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : 0 ≤ Real.log q / (2 * Real.pi) :=
    div_nonneg (Real.log_natCast_nonneg q) (by positivity)
  have hd : wellD q k ≤ 4 := by
    rw [wellD, div_le_iff₀ (by positivity)]
    linarith
  have hU : edgeU ((q : ℝ) ^ 2) (4 - wellD q k) = k := by
    rw [edgeU, abs_of_nonneg (by linarith), Real.log_pow, wellD]
    field_simp
    ring
  refine ⟨hU, ?_, ?_⟩
  · rw [packH, hU, Real.sqrt_div hk.le, Real.sqrt_sq hq'.le]
  · rw [coreSide, Real.sqrt_sq hq'.le, show (8 : ℝ) * q = ((8 * q : ℕ) : ℝ) by push_cast; ring,
      Nat.ceil_natCast]
    ring

/-- The square of the mesh `η = h √k`. -/
private lemma frame_mesh_sq {q : ℕ} {k : ℝ} (hq : 1 ≤ q) (hk : 0 < k)
    (hkq : k ≤ 4 * (q : ℝ) ^ 2) : packH ((q : ℝ) ^ 2) (wellD q k) ^ 2 = k / (q : ℝ) ^ 2 := by
  rw [(frame_size hq hk hkq).2.1, div_pow, Real.sq_sqrt hk.le]

variable {N : ℕ} [NeZero N]

/-- The operator of §45.1 [sub:packet-1] at the reference energy is `D/k` (§60), and `-η²` times it
is `H - E` at the energy `E` of the tile. -/
theorem frame_op {q : ℕ} {k : ℝ} (hq : 1 ≤ q) (hk : 0 < k) (hkq : k ≤ 4 * (q : ℝ) ^ 2) (u : ℝ)
    (V f : Site N → ℝ) (x : Site N) :
    packOp ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) f x =
        k⁻¹ * (latLap (q : ℝ)⁻¹ f x + (Real.log q / (2 * Real.pi) - u - q * V x) * f x) ∧
      -(packH ((q : ℝ) ^ 2) (wellD q k) ^ 2 *
          packOp ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) f x) =
        f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) +
          (V x / q - meshEnergy (q : ℝ)⁻¹ u) * f x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hU, hH, -⟩ := frame_size hq hk hkq
  have hH2 := frame_mesh_sq hq hk hkq
  have hHs : packH ((q : ℝ) ^ 2) (wellD q k) * Real.sqrt k = k / q := by
    rw [hH, div_mul_eq_mul_div, Real.mul_self_sqrt hk.le]
  have h1 : packOp ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) f x =
      k⁻¹ * (latLap (q : ℝ)⁻¹ f x + (Real.log q / (2 * Real.pi) - u - q * V x) * f x) := by
    simp only [packOp, latLap]
    rw [hU, hHs, hH2, wellD, wellX]
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hH2, meshEnergy, latLap, one_div, inv_inv]
  field_simp
  ring

/-- The scaling of the mass: `‖f‖²_{2,η} = k ‖f‖²_{2,h}`. -/
private lemma frame_mass {q : ℕ} {k : ℝ} (hq : 1 ≤ q) (hk : 0 < k)
    (hkq : k ≤ 4 * (q : ℝ) ^ 2) (f : Site N → ℝ) :
    latMass (packH ((q : ℝ) ^ 2) (wellD q k)) f = k * latMass (q : ℝ)⁻¹ f := by
  rw [latMass, latMass, frame_mesh_sq hq hk hkq, inv_pow]
  ring

/-- The form of the operator at size `k` is the form of `D` at mesh `h`. -/
private lemma frame_pair {q : ℕ} {k : ℝ} (hq : 1 ≤ q) (hk : 0 < k)
    (hkq : k ≤ 4 * (q : ℝ) ^ 2) (u : ℝ) (V f g : Site N → ℝ) :
    latPair (packH ((q : ℝ) ^ 2) (wellD q k)) f
        (packOp ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) g) =
      latPair (q : ℝ)⁻¹ f (latLap (q : ℝ)⁻¹ g) +
        (Real.log q / (2 * Real.pi) - u) * latPair (q : ℝ)⁻¹ f g -
        latPair (q : ℝ)⁻¹ f fun x => q * V x * g x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : ∑ x, f x * (k⁻¹ * (latLap (q : ℝ)⁻¹ g x +
        (Real.log q / (2 * Real.pi) - u - q * V x) * g x)) =
      k⁻¹ * ((∑ x, f x * latLap (q : ℝ)⁻¹ g x) +
        (Real.log q / (2 * Real.pi) - u) * (∑ x, f x * g x) - ∑ x, f x * (q * V x * g x)) := by
    rw [Finset.mul_sum Finset.univ (fun x => f x * g x), ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  unfold latPair
  simp only [(frame_op hq hk hkq u V g _).1]
  rw [hsum, frame_mesh_sq hq hk hkq, inv_pow]
  field_simp

/-- The Cauchy-Schwarz inequality for the Dirichlet form, with the two bond directions. -/
private lemma frame_dirichlet (f g : Site N → ℝ) :
    |∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
        (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))| ≤
      Real.sqrt (latGrad f) * Real.sqrt (latGrad g) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x : Site N => (f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))
    (f := fun x => (f (x + (1, 0)) - f x) ^ 2 + (f (x + (0, 1)) - f x) ^ 2)
    (g := fun x => (g (x + (1, 0)) - g x) ^ 2 + (g (x + (0, 1)) - g x) ^ 2)
    (fun x _ => by positivity) (fun x _ => by positivity) (fun x _ => by
      nlinarith [sq_nonneg ((f (x + (1, 0)) - f x) * (g (x + (0, 1)) - g x) -
        (f (x + (0, 1)) - f x) * (g (x + (1, 0)) - g x))])
  have hf : 0 ≤ latGrad f := by unfold latGrad; positivity
  rw [← Real.sqrt_mul hf]
  exact Real.abs_le_sqrt h

/-- The Cauchy-Schwarz inequality for the pairing with mass `h²` per site. -/
private lemma frame_cauchy (h : ℝ) (f g : Site N → ℝ) :
    |latPair h f g| ≤ Real.sqrt (latMass h f) * Real.sqrt (latMass h g) := by
  have hf : 0 ≤ latMass h f := by unfold latMass; positivity
  rw [← Real.sqrt_mul hf]
  refine Real.abs_le_sqrt ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  unfold latPair latMass
  calc (h ^ 2 * ∑ x, f x * g x) ^ 2 = (h ^ 2) ^ 2 * (∑ x, f x * g x) ^ 2 := by ring
    _ ≤ (h ^ 2) ^ 2 * ((∑ x, f x ^ 2) * ∑ x, g x ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-- The form bounds of (45.2) [eq:P42] at size `k` from (60.1) [disp:well:1] on the core. -/
theorem frame_form {q : ℕ} {k u S : ℝ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hkq : k ≤ 4 * (q : ℝ) ^ 2)
    (hS0 : 0 ≤ S) (hS : 1 + S + |Real.log q / (2 * Real.pi) - u| ≤ k ^ 6 / 2) {V : Site N → ℝ}
    (h1 : ∀ f : Site N → ℝ, |latPair (q : ℝ)⁻¹ f fun x => q * V x * f x| ≤
      latGrad f / 4 + S * latMass (q : ℝ)⁻¹ f)
    (h2 : ∀ f g : Site N → ℝ, |latPair (q : ℝ)⁻¹ f fun x => q * V x * g x| ≤
      S * (Real.sqrt (latH1 (q : ℝ)⁻¹ f) * Real.sqrt (latH1 (q : ℝ)⁻¹ g))) :
    FormOK (3 / 4) (k ^ 6 / 2) ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) := by
  intro f g _ _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk0 : 0 < k := by linarith
  have hh : (q : ℝ)⁻¹ ≠ 0 := inv_ne_zero hq'.ne'
  have hmass0 : ∀ φ : Site N → ℝ, 0 ≤ latMass (q : ℝ)⁻¹ φ := fun φ => by
    unfold latMass; positivity
  have hgrad0 : ∀ φ : Site N → ℝ, 0 ≤ latGrad φ := fun φ => by unfold latGrad; positivity
  constructor
  · have hE : latPair (q : ℝ)⁻¹ f (latLap (q : ℝ)⁻¹ f) = latGrad f := by
      rw [latPair_latLap hh, latGrad]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hM : latPair (q : ℝ)⁻¹ f f = latMass (q : ℝ)⁻¹ f := by
      rw [latPair, latMass]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
    rw [frame_pair hq hk0 hkq, frame_mass hq hk0 hkq, hE, hM]
    have hm := hmass0 f
    have hP := (abs_le.1 (h1 f)).2
    have hc : -|Real.log q / (2 * Real.pi) - u| * latMass (q : ℝ)⁻¹ f ≤
        (Real.log q / (2 * Real.pi) - u) * latMass (q : ℝ)⁻¹ f :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) hm
    have hb : S + |Real.log q / (2 * Real.pi) - u| ≤ k ^ 6 / 2 * k :=
      (show _ ≤ k ^ 6 / 2 by linarith).trans (le_mul_of_one_le_right (by positivity) hk)
    have hbm := mul_le_mul_of_nonneg_right hb hm
    linear_combination hP + hc + hbm
  · have hH0 : ∀ φ : Site N → ℝ, latGrad φ ≤ latH1 (q : ℝ)⁻¹ φ ∧
        latMass (q : ℝ)⁻¹ φ ≤ latH1 (q : ℝ)⁻¹ φ ∧
        latH1 (q : ℝ)⁻¹ φ ≤ latH1 (packH ((q : ℝ) ^ 2) (wellD q k)) φ := fun φ => by
      have hm := hmass0 φ
      have hg := hgrad0 φ
      refine ⟨by unfold latH1; linarith, by unfold latH1; linarith, ?_⟩
      rw [latH1, latH1, frame_mass hq hk0 hkq]
      linarith [le_mul_of_one_le_left hm hk]
    set X := Real.sqrt (latH1 (q : ℝ)⁻¹ f) * Real.sqrt (latH1 (q : ℝ)⁻¹ g) with hX
    have hE : |latPair (q : ℝ)⁻¹ f (latLap (q : ℝ)⁻¹ g)| ≤ X := by
      rw [latPair_latLap hh]
      exact (frame_dirichlet f g).trans (mul_le_mul (Real.sqrt_le_sqrt (hH0 f).1)
        (Real.sqrt_le_sqrt (hH0 g).1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hM : |latPair (q : ℝ)⁻¹ f g| ≤ X :=
      (frame_cauchy _ f g).trans (mul_le_mul (Real.sqrt_le_sqrt (hH0 f).2.1)
        (Real.sqrt_le_sqrt (hH0 g).2.1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hXη : X ≤ Real.sqrt (latH1 (packH ((q : ℝ) ^ 2) (wellD q k)) f) *
        Real.sqrt (latH1 (packH ((q : ℝ) ^ 2) (wellD q k)) g) :=
      mul_le_mul (Real.sqrt_le_sqrt (hH0 f).2.2) (Real.sqrt_le_sqrt (hH0 g).2.2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [frame_pair hq hk0 hkq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hXη (by positivity))
    have hcM : |(Real.log q / (2 * Real.pi) - u) * latPair (q : ℝ)⁻¹ f g| ≤
        |Real.log q / (2 * Real.pi) - u| * X := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)
    calc _ ≤ X + |Real.log q / (2 * Real.pi) - u| * X + S * X :=
          (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hE hcM)) (h2 f g))
      _ = (1 + S + |Real.log q / (2 * Real.pi) - u|) * X := by ring
      _ ≤ k ^ 6 / 2 * X := mul_le_mul_of_nonneg_right hS hX0

/-- The distance to the origin of a coordinate is the modulus of its least representative. -/
private lemma frame_cyclic (a : ZMod N) : cyclicDist a 0 = a.valMinAbs.natAbs := by
  rw [cyclicDist, sub_zero, zero_sub, ZMod.neg_val, ZMod.valMinAbs_natAbs_eq_min]
  split_ifs with h
  · simp [h]
  · rfl

/-- The witness of (45.2) [eq:P42] at size `k` from a function in the square of radius two about the
centre, in the unit `h⁻¹`, §60.2 [ss:well:2]. -/
theorem frame_witness {q : ℕ} {k u t B₀ B₁ : ℝ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hkq : k ≤ 4 * (q : ℝ) ^ 2) {V ψ : Site N → ℝ} (hψ : ∀ x, 2 * q < torusDist x 0 → ψ x = 0)
    (h0 : ψ 0 = 1) (hm : latMass (q : ℝ)⁻¹ ψ ≤ B₀) (hg : latGrad ψ ≤ B₁)
    (hB : k * B₀ + B₁ ≤ (k ^ 6) ^ 2)
    (hr : latMass (q : ℝ)⁻¹ (fun x => latLap (q : ℝ)⁻¹ ψ x +
      (Real.log q / (2 * Real.pi) - u - q * V x) * ψ x) ≤ k * t ^ 2) :
    IsWitness t ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) ψ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk0 : 0 < k := by linarith
  obtain ⟨hU, hH, -⟩ := frame_size hq hk0 hkq
  refine ⟨fun x hx => ?_, h0, ?_, ?_⟩
  · by_contra hne
    have hdist : torusDist x 0 ≤ 2 * q := not_lt.1 fun h => hne (hψ x h)
    have hsqrt : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk
    have hcoord : ∀ a : ZMod N, cyclicDist a 0 ≤ 2 * q →
        Real.sqrt k / q * |(a.valMinAbs : ℝ)| ≤ 4 * Real.sqrt k - 1 := fun a ha => by
      rw [frame_cyclic] at ha
      have hab : |(a.valMinAbs : ℝ)| ≤ 2 * q := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast ha
      calc Real.sqrt k / q * |(a.valMinAbs : ℝ)| ≤ Real.sqrt k / q * (2 * q) :=
            mul_le_mul_of_nonneg_left hab (by positivity)
        _ = 2 * Real.sqrt k := by field_simp
        _ ≤ 4 * Real.sqrt k - 1 := by linarith
    refine hx ?_
    rw [innerSq, Set.mem_ofPred_eq, hH, hU]
    exact ⟨hcoord x.1 ((le_max_left _ _).trans hdist), hcoord x.2 ((le_max_right _ _).trans hdist)⟩
  · rw [latH1, frame_mass hq hk0 hkq, hU]
    exact (add_le_add (mul_le_mul_of_nonneg_left hm hk0.le) hg).trans hB
  · have hop : latMass (q : ℝ)⁻¹ (packOp ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) ψ) =
        (k⁻¹) ^ 2 * latMass (q : ℝ)⁻¹ (fun x => latLap (q : ℝ)⁻¹ ψ x +
          (Real.log q / (2 * Real.pi) - u - q * V x) * ψ x) := by
      simp only [latMass, (frame_op hq hk0 hkq u V ψ _).1, mul_pow, ← Finset.mul_sum]
      ring
    rw [frame_mass hq hk0 hkq, hop]
    calc _ ≤ k * ((k⁻¹) ^ 2 * (k * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) hk0.le
      _ = t ^ 2 := by field_simp

end AndersonEdge.Well
