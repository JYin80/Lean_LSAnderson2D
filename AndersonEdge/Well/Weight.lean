module

public import AndersonEdge.Packet.Space
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The identity with a weight and the decay in a trap

The discrete IMS identity of §60.2 [ss:well:2] on a finite graph, and its three uses for a real
eigenvector of a Dirichlet square: exponential decay in the trap, the kinetic energy behind a
cutoff, and the commutator with a cutoff. No sign of the eigenvector is used.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Well

open Packet

variable {N : ℕ} [NeZero N]

/-- A sum over the periodic square is invariant under a translation. -/
private theorem weight_shift (e : Site N) (F : Site N → ℝ) : ∑ x, F (x + e) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight e) F

/-- A backward step in a sum is a forward step. -/
private theorem weight_back (e : Site N) (F : Site N → Site N → ℝ) :
    ∑ x, F x (x - e) = ∑ x, F (x + e) x := by
  rw [← weight_shift e fun x => F x (x - e)]
  simp only [add_sub_cancel_right]

/-- Green's formula on the periodic square. -/
private theorem weight_green {h : ℝ} (hh : h ≠ 0) (f : Site N → ℝ) :
    latPair h f (latLap h f) = latGrad f := by
  have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have e1 : latPair h f (latLap h f) = ∑ x, (4 * f x ^ 2 - f x * f (x + (1, 0)) -
      f x * f (x - (1, 0)) - f x * f (x + (0, 1)) - f x * f (x - (0, 1))) := by
    unfold latPair latLap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
    ring
  have e2 : latGrad f = ∑ x, (f (x + (1, 0)) ^ 2 - 2 * (f x * f (x + (1, 0))) + f x ^ 2 +
      (f (x + (0, 1)) ^ 2 - 2 * (f x * f (x + (0, 1))) + f x ^ 2)) := by
    unfold latGrad
    exact Finset.sum_congr rfl fun x _ => by ring
  have b1 := weight_back (1, 0) fun x y => f x * f y
  have b2 := weight_back (0, 1) fun x y => f x * f y
  have c1 : ∑ x, f (x + (1, 0)) * f x = ∑ x, f x * f (x + (1, 0)) :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  have c2 : ∑ x, f (x + (0, 1)) * f x = ∑ x, f x * f (x + (0, 1)) :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  have s1 := weight_shift (1, 0) fun x => f x ^ 2
  have s2 := weight_shift (0, 1) fun x => f x ^ 2
  rw [e1, e2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [b1, b2, c1, c2, s1, s2]
  ring

/-- The pairing of `f` with `u + c f`. -/
private theorem weight_pair_add (h : ℝ) (f u c : Site N → ℝ) :
    latPair h f (fun x => u x + c x * f x) = latPair h f u + h ^ 2 * ∑ x, c x * f x ^ 2 := by
  unfold latPair
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

/-- The identity with a weight on the periodic square, one term for each unoriented bond. -/
private theorem weight_ims {h a : ℝ} (hh : h ≠ 0) {P φ : Site N → ℝ}
    (heq : ∀ x, φ x ≠ 0 → latLap h φ x + P x * φ x = a * φ x) (g : Site N → ℝ) :
    latPair h (fun x => g x * φ x)
        (fun x => latLap h (fun y => g y * φ y) x + (P x - a) * (g x * φ x)) =
      ∑ x, ((g (x + (1, 0)) - g x) ^ 2 * (φ x * φ (x + (1, 0))) +
        (g (x + (0, 1)) - g x) ^ 2 * (φ x * φ (x + (0, 1)))) := by
  have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  set F : Site N → Site N → ℝ := fun x y => g x * (g x - g y) * (φ x * φ y) with hF
  have e1 : latPair h (fun x => g x * φ x)
        (fun x => latLap h (fun y => g y * φ y) x + (P x - a) * (g x * φ x)) =
      ∑ x, (F x (x + (1, 0)) + F x (x - (1, 0)) + F x (x + (0, 1)) + F x (x - (0, 1))) := by
    unfold latPair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : φ x = 0
    · simp [hF, hx]
    have h1 : (P x - a) * φ x = -latLap h φ x := by linear_combination heq x hx
    dsimp only
    rw [show (P x - a) * (g x * φ x) = g x * ((P x - a) * φ x) by ring, h1]
    simp only [latLap, hF]
    field_simp
    ring
  have b1 := weight_back (1, 0) F
  have b2 := weight_back (0, 1) F
  have key : ∀ e : Site N, (∑ x, F x (x + e)) + ∑ x, F (x + e) x =
      ∑ x, (g (x + e) - g x) ^ 2 * (φ x * φ (x + e)) := by
    intro e
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [hF]; ring
  rw [e1]
  simp only [Finset.sum_add_distrib]
  rw [b1, b2, ← key, ← key]
  ring

/-- One bond of the identity, bounded by the values of `g φ` at its two ends. -/
private theorem weight_bond {K g g' p p' : ℝ} (h1 : (g' - g) ^ 2 ≤ K * g ^ 2)
    (h2 : (g' - g) ^ 2 ≤ K * g' ^ 2) :
    (g' - g) ^ 2 * (p * p') ≤ K / 2 * ((g * p) ^ 2 + (g' * p') ^ 2) := by
  have h3 : p * p' ≤ (p ^ 2 + p' ^ 2) / 2 := by nlinarith [sq_nonneg (p - p')]
  calc (g' - g) ^ 2 * (p * p') ≤ (g' - g) ^ 2 * ((p ^ 2 + p' ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = ((g' - g) ^ 2 * p ^ 2 + (g' - g) ^ 2 * p' ^ 2) / 2 := by ring
    _ ≤ (K * g ^ 2 * p ^ 2 + K * g' ^ 2 * p' ^ 2) / 2 := by
        gcongr
    _ = K / 2 * ((g * p) ^ 2 + (g' * p') ^ 2) := by ring

/-- The increment of an exponential weight on a bond where the exponent changes by at most
`δ ≤ 1/4`. -/
private theorem weight_exp {s t δ : ℝ} (hδ : δ ≤ 1 / 4) (hst : |t - s| ≤ δ) :
    (Real.exp t - Real.exp s) ^ 2 ≤ 2 * δ ^ 2 * Real.exp s ^ 2 := by
  set d := t - s with hd
  have hd1 : |d| ≤ 1 / 4 := hst.trans hδ
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := d) (hd1.trans (by norm_num))
  have h2 : |Real.exp d - 1| ≤ 5 / 4 * |d| := by
    have h3 : |Real.exp d - 1| ≤ |Real.exp d - 1 - d| + |d| := by
      have := abs_add_le (Real.exp d - 1 - d) d
      rwa [sub_add_cancel] at this
    have h4 : d ^ 2 ≤ 1 / 4 * |d| := by
      rw [← sq_abs d, pow_two]
      exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg d)
    linarith
  have h5 : (Real.exp d - 1) ^ 2 ≤ 2 * δ ^ 2 := by
    have h6 : |Real.exp d - 1| ^ 2 ≤ (5 / 4 * δ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (h2.trans (by gcongr)) 2
    rw [sq_abs] at h6
    nlinarith [sq_nonneg δ]
  have h7 : Real.exp t - Real.exp s = Real.exp s * (Real.exp d - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, hd, add_sub_cancel]
  rw [h7, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

/-- Decay in the trap, §60.2 [ss:well:2]: `D` is the Dirichlet region, `I` the region without the
trap `m²`, `ρ` a function that vanishes on `I` and changes by at most `h` on a bond, for example the
scaled distance to `I`. If the form without the trap is at least `-b` and the eigenvalue is at most
`b ≤ m²/16`, the weight `e^{m ρ/4}` costs a factor two in mass. -/
theorem trap_decay {h m a b : ℝ} (hh : 0 < h) (hm : 0 < m) (hmh : m * h ≤ 1)
    (hb : 16 * b ≤ m ^ 2) {D I : Set (Site N)} {P φ ρ : Site N → ℝ} [DecidablePred (· ∈ I)]
    (hφ : SuppIn D φ)
    (hlow : ∀ f, SuppIn D f → -b * latMass h f ≤ latPair h f fun x => latLap h f x + P x * f x)
    (ha : a ≤ b)
    (heq : ∀ x ∈ D, latLap h φ x + (P x + if x ∈ I then 0 else m ^ 2) * φ x = a * φ x)
    (hρ : ∀ x, 0 ≤ ρ x) (hρI : ∀ x ∈ I, ρ x = 0)
    (hρh : ∀ x, |ρ (x + (1, 0)) - ρ x| ≤ h ∧ |ρ (x + (0, 1)) - ρ x| ≤ h) :
    latMass h (fun x => Real.exp (m * ρ x / 4) * φ x) ≤ 2 * latMass h φ := by
  set g : Site N → ℝ := fun x => Real.exp (m * ρ x / 4) with hg
  set f : Site N → ℝ := fun x => g x * φ x with hf
  set T : Site N → ℝ := fun x => if x ∈ I then 0 else m ^ 2 with hT
  change latMass h f ≤ 2 * latMass h φ
  have hfD : SuppIn D f := fun x hx => by simp [hf, hφ x hx]
  have hid := weight_ims (a := a) (P := fun x => P x + T x) hh.ne' (φ := φ)
    (fun x hx => heq x (by_contra fun hxD => hx (hφ x hxD))) g
  have hsplit : latPair h f (fun x => latLap h f x + (P x + T x - a) * f x) =
      latPair h f (fun x => latLap h f x + P x * f x) + h ^ 2 * ∑ x, (T x - a) * f x ^ 2 := by
    rw [← weight_pair_add h f (fun x => latLap h f x + P x * f x) (fun x => T x - a)]
    exact congrArg _ (funext fun x => by ring)
  have htrap : (m ^ 2 - a) * latMass h f - m ^ 2 * latMass h φ ≤
      h ^ 2 * ∑ x, (T x - a) * f x ^ 2 := by
    have e : (m ^ 2 - a) * latMass h f - m ^ 2 * latMass h φ =
        h ^ 2 * ∑ x, ((m ^ 2 - a) * f x ^ 2 - m ^ 2 * φ x ^ 2) := by
      unfold latMass
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
    by_cases hx : x ∈ I
    · have h1 : f x = φ x := by simp [hf, hg, hρI x hx]
      have h2 : T x = 0 := by simp [hT, hx]
      rw [h1, h2]
      exact le_of_eq (by ring)
    · have h2 : T x = m ^ 2 := by simp [hT, hx]
      rw [h2]
      nlinarith [sq_nonneg (m * φ x)]
  have hmh0 : 0 ≤ m * h := by positivity
  set K : ℝ := (m * h) ^ 2 / 8 with hK
  have hexp : ∀ x y : Site N, |ρ y - ρ x| ≤ h → (g y - g x) ^ 2 ≤ K * g x ^ 2 := by
    intro x y hxy
    have h1 : |m * ρ y / 4 - m * ρ x / 4| ≤ m * h / 4 := by
      rw [show m * ρ y / 4 - m * ρ x / 4 = m / 4 * (ρ y - ρ x) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < m / 4)]
      calc m / 4 * |ρ y - ρ x| ≤ m / 4 * h := by gcongr
        _ = m * h / 4 := by ring
    have h2 := weight_exp (by linarith : m * h / 4 ≤ 1 / 4) h1
    refine h2.trans (le_of_eq ?_)
    simp only [hK, hg]
    ring
  have hbond : ∀ x y : Site N, |ρ y - ρ x| ≤ h →
      (g y - g x) ^ 2 * (φ x * φ y) ≤ K / 2 * (f x ^ 2 + f y ^ 2) := by
    intro x y hxy
    refine weight_bond (hexp x y hxy) ?_
    have h1 := hexp y x (by rwa [abs_sub_comm])
    rwa [show (g x - g y) ^ 2 = (g y - g x) ^ 2 by ring] at h1
  have hR : ∑ x, ((g (x + (1, 0)) - g x) ^ 2 * (φ x * φ (x + (1, 0))) +
      (g (x + (0, 1)) - g x) ^ 2 * (φ x * φ (x + (0, 1)))) ≤ m ^ 2 / 4 * latMass h f := by
    refine (Finset.sum_le_sum fun x _ => add_le_add (hbond x _ (hρh x).1)
      (hbond x _ (hρh x).2)).trans (le_of_eq ?_)
    have s1 := weight_shift (1, 0) fun x => f x ^ 2
    have s2 := weight_shift (0, 1) fun x => f x ^ 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, s1, s2]
    simp only [latMass, hK]
    ring
  have hM : 0 ≤ latMass h f := mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have h1 : latPair h f (fun x => latLap h f x + (P x + T x - a) * f x) ≤
      m ^ 2 / 4 * latMass h f := hid.le.trans hR
  have h2 := hlow f hfD
  have h3 : (a + b) * latMass h f ≤ m ^ 2 / 8 * latMass h f :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  have h4 : 5 / 8 * m ^ 2 * latMass h f ≤ m ^ 2 * latMass h φ := by
    nlinarith [mul_nonneg (sq_nonneg m) hM]
  have h5 : 5 / 8 * latMass h f ≤ latMass h φ := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hm 2)
    linarith
  linarith

/-- The kinetic energy behind a cutoff `θ`, §60.2 [ss:well:2]: under the bound (60.1) [disp:well:1]
with `ε = 1/2` and constant `S`, and for a trap `T ≥ 0`, the energy of `θ φ` is bounded by the mass
of `φ` on a set `Z` that contains the support of `θ` and every bond on which `θ` changes. The case
`θ = 1`, `L = 0` is the bound of `𝒟(φ)`. -/
theorem cutoff_gradient {h a S L : ℝ} (hh : 0 < h) (hS : 0 ≤ S) (hL : 0 ≤ L)
    {D Z : Set (Site N)} {P T φ θ : Site N → ℝ} [DecidablePred (· ∈ Z)] (hφ : SuppIn D φ)
    (hP : ∀ f, SuppIn D f → |latPair h f fun x => P x * f x| ≤ latGrad f / 2 + S * latMass h f)
    (hT : ∀ x, 0 ≤ T x) (heq : ∀ x ∈ D, latLap h φ x + (P x + T x) * φ x = a * φ x)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hθZ : ∀ x, θ x ≠ 0 → x ∈ Z)
    (hθL : ∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)), |θ (x + e) - θ x| ≤ L * h ∧
      (θ (x + e) ≠ θ x → x ∈ Z ∧ x + e ∈ Z)) :
    latGrad (fun x => θ x * φ x) ≤
      (2 * (S + |a|) + 4 * L ^ 2) * latMass h fun x => if x ∈ Z then φ x else 0 := by
  set f : Site N → ℝ := fun x => θ x * φ x with hf
  set z : Site N → ℝ := fun x => if x ∈ Z then φ x else 0 with hz
  have hfD : SuppIn D f := fun x hx => by simp [hf, hφ x hx]
  have hid := weight_ims (a := a) (P := fun x => P x + T x) hh.ne' (φ := φ)
    (fun x hx => heq x (by_contra fun hxD => hx (hφ x hxD))) θ
  have hsplit : latPair h f (fun x => latLap h f x + (P x + T x - a) * f x) =
      latGrad f + latPair h f (fun x => P x * f x) + h ^ 2 * ∑ x, (T x - a) * f x ^ 2 := by
    have e1 := weight_pair_add h f (fun x => latLap h f x + P x * f x) (fun x => T x - a)
    have e2 := weight_pair_add h f (latLap h f) P
    have e3 : latPair h f (fun x => P x * f x) = h ^ 2 * ∑ x, P x * f x ^ 2 := by
      unfold latPair
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
    rw [← weight_green hh.ne' f, e3, ← e2, ← e1]
    exact congrArg _ (funext fun x => by ring)
  have hMf : 0 ≤ latMass h f := mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hpot : -|a| * latMass h f ≤ h ^ 2 * ∑ x, (T x - a) * f x ^ 2 := by
    unfold latMass
    rw [show -|a| * (h ^ 2 * ∑ x, f x ^ 2) = h ^ 2 * ∑ x, -|a| * f x ^ 2 by
      rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
    exact mul_le_mul_of_nonneg_right (by linarith [hT x, le_abs_self a]) (sq_nonneg _)
  have hmass : latMass h f ≤ latMass h z := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
    by_cases hx : θ x = 0
    · simp [hf, hx, sq_nonneg]
    · have h1 : z x = φ x := by simp [hz, hθZ x hx]
      simp only [hf, h1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hθ x).1 (hθ x).2)
  have hbond : ∀ x : Site N, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)),
      (θ (x + e) - θ x) ^ 2 * (φ x * φ (x + e)) ≤ (L * h) ^ 2 / 2 * (z x ^ 2 + z (x + e) ^ 2) := by
    intro x e he
    obtain ⟨h1, h2⟩ := hθL x e he
    by_cases h3 : θ (x + e) = θ x
    · rw [h3, sub_self, zero_pow two_ne_zero, zero_mul]
      positivity
    obtain ⟨hx, hxe⟩ := h2 h3
    have hzx : z x = φ x := by simp [hz, hx]
    have hzxe : z (x + e) = φ (x + e) := by simp [hz, hxe]
    have h4 : (θ (x + e) - θ x) ^ 2 ≤ (L * h) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h5 : φ x * φ (x + e) ≤ (φ x ^ 2 + φ (x + e) ^ 2) / 2 := by
      nlinarith [sq_nonneg (φ x - φ (x + e))]
    rw [hzx, hzxe]
    calc (θ (x + e) - θ x) ^ 2 * (φ x * φ (x + e))
        ≤ (θ (x + e) - θ x) ^ 2 * ((φ x ^ 2 + φ (x + e) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ ≤ (L * h) ^ 2 * ((φ x ^ 2 + φ (x + e) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (L * h) ^ 2 / 2 * (φ x ^ 2 + φ (x + e) ^ 2) := by ring
  have hR : ∑ x, ((θ (x + (1, 0)) - θ x) ^ 2 * (φ x * φ (x + (1, 0))) +
      (θ (x + (0, 1)) - θ x) ^ 2 * (φ x * φ (x + (0, 1)))) ≤ 2 * L ^ 2 * latMass h z := by
    refine (Finset.sum_le_sum fun x _ => add_le_add (hbond x (1, 0) (Or.inl rfl))
      (hbond x (0, 1) (Or.inr rfl))).trans (le_of_eq ?_)
    have s1 := weight_shift (1, 0) fun x => z x ^ 2
    have s2 := weight_shift (0, 1) fun x => z x ^ 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, s1, s2]
    simp only [latMass]
    ring
  have h1 : latPair h f (fun x => latLap h f x + (P x + T x - a) * f x) ≤
      2 * L ^ 2 * latMass h z := hid.le.trans hR
  have h2 := (abs_le.1 (hP f hfD)).1
  have h3 : (S + |a|) * latMass h f ≤ (S + |a|) * latMass h z :=
    mul_le_mul_of_nonneg_left hmass (add_nonneg hS (abs_nonneg a))
  linarith

/-- The commutator with a cutoff `χ` that is constant near the set `{θ ≠ 1}`, §60.2 [ss:well:2]:
first differences of `φ`, first and second differences of `χ`. -/
theorem commutator_le {h L L₂ : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (hL₂ : 0 ≤ L₂)
    {φ χ θ : Site N → ℝ} (h2 : ∀ x, |latLap h χ x| ≤ L₂)
    (h1 : ∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)), |χ (x + e) - χ x| ≤ L * h ∧
      (χ (x + e) ≠ χ x → θ x = 1 ∧ θ (x + e) = 1)) :
    latMass h (fun x => latLap h (fun y => χ y * φ y) x - χ x * latLap h φ x) ≤
      2 * L₂ ^ 2 * latMass h (fun x => θ x * φ x) +
        16 * L ^ 2 * latGrad fun x => θ x * φ x := by
  have h2h : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Site N → ℝ, ψ = fun x => θ x * φ x := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Site N → Site N → ℝ, δ = fun x y => (ψ y - ψ x) ^ 2 := ⟨_, rfl⟩
  rw [← hψ]
  have hpt : ∀ x, (latLap h (fun y => χ y * φ y) x - χ x * latLap h φ x) ^ 2 ≤
      2 * L₂ ^ 2 * ψ x ^ 2 + 8 * L ^ 2 * (h ^ 2)⁻¹ *
        (δ x (x + (1, 0)) + δ x (x - (1, 0)) + δ x (x + (0, 1)) + δ x (x - (0, 1))) := by
    intro x
    obtain ⟨a, ha⟩ : ∃ a : Site N → ℝ, a = fun y => (χ x - χ y) * (φ y - φ x) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (h ^ 2)⁻¹ *
      (a (x + (1, 0)) + a (x - (1, 0)) + a (x + (0, 1)) + a (x - (0, 1))) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = φ x * latLap h χ x := ⟨_, rfl⟩
    have hsplit : latLap h (fun y => χ y * φ y) x - χ x * latLap h φ x = A + B := by
      simp only [latLap, hA, hB, ha]
      ring
    have hnb : ∀ y, (y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) →
        |χ y - χ x| ≤ L * h ∧ (χ y ≠ χ x → θ x = 1 ∧ θ y = 1) := by
      have hback : ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)),
          |χ (x - e) - χ x| ≤ L * h ∧ (χ (x - e) ≠ χ x → θ x = 1 ∧ θ (x - e) = 1) := by
        intro e he
        obtain ⟨c1, c2⟩ := h1 (x - e) e he
        rw [sub_add_cancel] at c1 c2
        exact ⟨by rwa [abs_sub_comm], fun hne => (c2 hne.symm).symm⟩
      rintro y (rfl | rfl | rfl | rfl)
      · exact h1 x (1, 0) (Or.inl rfl)
      · exact hback (1, 0) (Or.inl rfl)
      · exact h1 x (0, 1) (Or.inr rfl)
      · exact hback (0, 1) (Or.inr rfl)
    have hasq : ∀ y, (y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) →
        a y ^ 2 ≤ (L * h) ^ 2 * δ x y := by
      intro y hy
      obtain ⟨c1, c2⟩ := hnb y hy
      by_cases he : χ y = χ x
      · simp only [ha, he, sub_self, zero_mul, zero_pow two_ne_zero]
        rw [hδ]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      obtain ⟨t1, t2⟩ := c2 he
      have e1 : ψ x = φ x := by simp [hψ, t1]
      have e2 : ψ y = φ y := by simp [hψ, t2]
      have c3 : (χ x - χ y) ^ 2 ≤ (L * h) ^ 2 := by
        rw [← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) c1 2
      simp only [ha, hδ, e1, e2, mul_pow]
      rw [← mul_pow L h]
      exact mul_le_mul_of_nonneg_right c3 (sq_nonneg _)
    have hAsq : A ^ 2 ≤ 4 * L ^ 2 * (h ^ 2)⁻¹ *
        (δ x (x + (1, 0)) + δ x (x - (1, 0)) + δ x (x + (0, 1)) + δ x (x - (0, 1))) := by
      have c1 := hasq _ (Or.inl rfl)
      have c2 := hasq _ (Or.inr (Or.inl rfl))
      have c3 := hasq _ (Or.inr (Or.inr (Or.inl rfl)))
      have c4 := hasq _ (Or.inr (Or.inr (Or.inr rfl)))
      have c5 : (a (x + (1, 0)) + a (x - (1, 0)) + a (x + (0, 1)) + a (x - (0, 1))) ^ 2 ≤
          4 * (a (x + (1, 0)) ^ 2 + a (x - (1, 0)) ^ 2 + a (x + (0, 1)) ^ 2 +
            a (x - (0, 1)) ^ 2) := by
        nlinarith [sq_nonneg (a (x + (1, 0)) - a (x - (1, 0))),
          sq_nonneg (a (x + (1, 0)) - a (x + (0, 1))),
          sq_nonneg (a (x + (1, 0)) - a (x - (0, 1))),
          sq_nonneg (a (x - (1, 0)) - a (x + (0, 1))),
          sq_nonneg (a (x - (1, 0)) - a (x - (0, 1))),
          sq_nonneg (a (x + (0, 1)) - a (x - (0, 1)))]
      have c6 : (a (x + (1, 0)) + a (x - (1, 0)) + a (x + (0, 1)) + a (x - (0, 1))) ^ 2 ≤
          4 * ((L * h) ^ 2 * (δ x (x + (1, 0)) + δ x (x - (1, 0)) + δ x (x + (0, 1)) +
            δ x (x - (0, 1)))) := by
        linarith
      rw [hA, mul_pow]
      refine (mul_le_mul_of_nonneg_left c6 (sq_nonneg _)).trans (le_of_eq ?_)
      field_simp
    have hBsq : B ^ 2 ≤ L₂ ^ 2 * ψ x ^ 2 := by
      by_cases h0 : latLap h χ x = 0
      · rw [hB, h0, mul_zero, zero_pow two_ne_zero]
        positivity
      have hθx : θ x = 1 := by
        by_contra hθx
        have c : ∀ y, (y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) →
            χ y = χ x :=
          fun y hy => by_contra fun hne => hθx ((hnb y hy).2 hne).1
        apply h0
        unfold latLap
        rw [c _ (Or.inl rfl), c _ (Or.inr (Or.inl rfl)), c _ (Or.inr (Or.inr (Or.inl rfl))),
          c _ (Or.inr (Or.inr (Or.inr rfl)))]
        ring
      have e1 : ψ x = φ x := by simp [hψ, hθx]
      have c3 : latLap h χ x ^ 2 ≤ L₂ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h2 x) 2
      rw [hB, e1, mul_pow, mul_comm (L₂ ^ 2)]
      exact mul_le_mul_of_nonneg_left c3 (sq_nonneg _)
    rw [hsplit]
    have c : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    linarith
  have hsum : ∑ x, (δ x (x + (1, 0)) + δ x (x - (1, 0)) + δ x (x + (0, 1)) + δ x (x - (0, 1))) =
      2 * latGrad ψ := by
    have key : ∀ e : Site N, ∑ x, δ x (x - e) = ∑ x, δ x (x + e) := by
      intro e
      rw [weight_back e δ]
      exact Finset.sum_congr rfl fun x _ => by simp only [hδ]; ring
    have e1 : latGrad ψ = (∑ x, δ x (x + (1, 0))) + ∑ x, δ x (x + (0, 1)) := by
      rw [← Finset.sum_add_distrib, hδ]
      rfl
    rw [e1]
    simp only [Finset.sum_add_distrib]
    rw [key, key]
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x)
    (sq_nonneg h)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  simp only [latMass]
  field_simp
  ring

/-- The second difference of the square of the positive part. -/
private theorem weight_possq (s d : ℝ) :
    0 ≤ max (s + d) 0 ^ 2 + max (s - d) 0 ^ 2 - 2 * max s 0 ^ 2 ∧
      max (s + d) 0 ^ 2 + max (s - d) 0 ^ 2 - 2 * max s 0 ^ 2 ≤ 2 * d ^ 2 := by
  rcases le_total s 0 with h1 | h1 <;> rcases le_total (s + d) 0 with h2 | h2 <;>
    rcases le_total (s - d) 0 with h3 | h3 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, h3] <;> constructor <;>
    nlinarith [sq_nonneg (s - d), sq_nonneg (s + d), sq_nonneg s, sq_nonneg d]

/-- A profile that is one up to `0`, zero from `1` on, piecewise quadratic, with its bounds. -/
private theorem weight_profile : ∃ q : ℝ → ℝ, (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧
    (∀ s : ℝ, s ≤ 0 → q s = 1) ∧ (∀ s, 1 ≤ s → q s = 0) ∧ (∀ s t, |q s - q t| ≤ 4 * |s - t|) ∧
    ∀ s d, |q (s + d) + q (s - d) - 2 * q s| ≤ 8 * d ^ 2 := by
  set q : ℝ → ℝ := fun s => 1 - 2 * max s 0 ^ 2 + 4 * max (s - 1 / 2) 0 ^ 2 -
    2 * max (s - 1) 0 ^ 2 with hq
  have hlow : ∀ s : ℝ, s ≤ 0 → q s = 1 := by
    intro s hs
    simp only [hq]
    rw [max_eq_right hs, max_eq_right (by linarith : s - 1 / 2 ≤ 0),
      max_eq_right (by linarith : s - 1 ≤ 0)]
    ring
  have hhigh : ∀ s, 1 ≤ s → q s = 0 := by
    intro s hs
    simp only [hq]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ s), max_eq_left (by linarith : 0 ≤ s - 1 / 2),
      max_eq_left (by linarith : 0 ≤ s - 1)]
    ring
  have hclamp : ∀ s, q s = q (max 0 (min s 1)) := by
    intro s
    rcases le_total s 0 with h0 | h0
    · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0, hlow s h0, hlow 0 le_rfl]
    rcases le_total s 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0]
    · rw [min_eq_right h1, max_eq_right zero_le_one, hhigh s h1, hhigh 1 le_rfl]
  have hmem : ∀ s : ℝ, 0 ≤ max 0 (min s 1) ∧ max 0 (min s 1) ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hmid : ∀ t : ℝ, t ≤ 1 → q t = 1 - 2 * max t 0 ^ 2 + 4 * max (t - 1 / 2) 0 ^ 2 := by
    intro t ht
    simp only [hq]
    rw [max_eq_right (by linarith : t - 1 ≤ 0)]
    ring
  have hrange : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ q t ∧ q t ≤ 1 := by
    intro t t0 t1
    rw [hmid t t1, max_eq_left t0]
    rcases le_total t (1 / 2) with h | h
    · rw [max_eq_right (by linarith : t - 1 / 2 ≤ 0)]
      constructor <;> nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ t - 1 / 2)]
      constructor <;> nlinarith
  have hlip : ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 → |q t - q u| ≤ 4 * (u - t) := by
    intro t u t0 tu u1
    rw [hmid t (tu.trans u1), hmid u u1, max_eq_left t0, max_eq_left (t0.trans tu), abs_le]
    rcases le_total t (1 / 2) with h | h <;> rcases le_total u (1 / 2) with k | k <;>
      simp only [max_eq_left, max_eq_right, sub_nonpos, sub_nonneg, h, k] <;>
      constructor <;> nlinarith
  refine ⟨q, fun s => ?_, hlow, hhigh, fun s t => ?_, fun s d => ?_⟩
  · rw [hclamp s]
    exact hrange _ (hmem s).1 (hmem s).2
  · have hc : |max 0 (min s 1) - max 0 (min t 1)| ≤ |s - t| := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have key : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → |q t - q u| ≤ 4 * |t - u| := by
      intro t u t0 t1 u0 u1
      rcases le_total t u with h | h
      · rw [abs_sub_comm t u, abs_of_nonneg (sub_nonneg.2 h)]
        exact hlip t u t0 h u1
      · rw [abs_sub_comm (q t), abs_of_nonneg (sub_nonneg.2 h)]
        exact hlip u t u0 h t1
    rw [hclamp s, hclamp t]
    exact (key _ _ (hmem s).1 (hmem s).2 (hmem t).1 (hmem t).2).trans (by gcongr)
  · have c1 := weight_possq s d
    have c2 := weight_possq (s - 1 / 2) d
    have c3 := weight_possq (s - 1) d
    rw [show s - 1 / 2 + d = s + d - 1 / 2 by ring,
      show s - 1 / 2 - d = s - d - 1 / 2 by ring] at c2
    rw [show s - 1 + d = s + d - 1 by ring, show s - 1 - d = s - d - 1 by ring] at c3
    simp only [hq]
    rw [abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

/-- The cyclic distance on `ℤ/Nℤ` is the absolute value of the least representative. -/
private theorem weight_cyclic (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show y - x = -(x - y) by ring, ZMod.neg_val']
  have hv := ZMod.val_lt (x - y)
  rcases Nat.eq_zero_or_pos (x - y).val with h0 | h0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- One coordinate of the cutoff: a profile on `ℤ/Nℤ` with first and second differences bounded by
the width `r₂ - r₁ ≥ h`. -/
private theorem weight_line (h r₁ r₂ : ℝ) (hh : 0 < h) (hr : 0 < r₁) (hr₁₂ : r₁ + h ≤ r₂)
    (hper : 2 * r₂ + 4 * h ≤ h * N) : ∃ G : ZMod N → ℝ, (∀ t, 0 ≤ G t ∧ G t ≤ 1) ∧
    (∀ t, h * |(t.valMinAbs : ℝ)| ≤ r₁ → G t = 1) ∧
    (∀ t, r₂ ≤ h * |(t.valMinAbs : ℝ)| → G t = 0) ∧
    (∀ t, |G (t + 1) - G t| ≤ 4 * (h / (r₂ - r₁))) ∧
    ∀ t, |G (t + 1) + G (t - 1) - 2 * G t| ≤ 16 * (h / (r₂ - r₁)) ^ 2 := by
  obtain ⟨q, q01, qlow, qhigh, qlip, qsec⟩ := weight_profile
  set w := r₂ - r₁ with hw
  have hw0 : 0 < w := by linarith
  set Q : ℝ → ℝ := fun u => q ((|u| - r₁) / w) with hQ
  have Qone : ∀ u, |u| ≤ r₁ → Q u = 1 := fun u hu =>
    qlow _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le)
  have Qzero : ∀ u, r₂ ≤ |u| → Q u = 0 := fun u hu =>
    qhigh _ ((one_le_div hw0).2 (by linarith))
  have habs : ∀ n : ℝ, |h * n| = h * |n| := fun n => by rw [abs_mul, abs_of_pos hh]
  set G : ZMod N → ℝ := fun t => Q (h * (t.valMinAbs : ℝ)) with hG
  have hper' : ∀ (t : ZMod N) (k : ℤ), (k : ZMod N) = t → 2 * |k| ≤ (N : ℤ) + 2 →
      G t = Q (h * (k : ℝ)) := by
    intro t k hk hk2
    by_cases he : t.valMinAbs = k
    · simp only [hG, he]
    have hm2 : 2 * |t.valMinAbs| ≤ (N : ℤ) := by
      have := ZMod.natAbs_valMinAbs_le t
      rw [Int.abs_eq_natAbs]
      omega
    have hdvd : (N : ℤ) ∣ k - t.valMinAbs :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by rw [ZMod.coe_valMinAbs, hk])
    have hbig : (N : ℤ) ≤ |k| + |t.valMinAbs| :=
      (Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (Ne.symm he)))
        ((dvd_abs _ _).2 hdvd)).trans (abs_sub _ _)
    have hfar : ∀ n : ℤ, (N : ℤ) - 2 ≤ 2 * |n| → Q (h * (n : ℝ)) = 0 := by
      intro n hn
      refine Qzero _ ?_
      have hn' : (N : ℝ) - 2 ≤ 2 * |(n : ℝ)| := by exact_mod_cast hn
      rw [habs]
      nlinarith [mul_le_mul_of_nonneg_left hn' hh.le]
    simp only [hG]
    rw [hfar _ (by omega), hfar k (by omega)]
  have hstep : ∀ t : ZMod N, G (t + 1) = Q (h * (t.valMinAbs : ℝ) + h) ∧
      G (t - 1) = Q (h * (t.valMinAbs : ℝ) - h) := by
    intro t
    have hm2 : 2 * |t.valMinAbs| ≤ (N : ℤ) := by
      have := ZMod.natAbs_valMinAbs_le t
      rw [Int.abs_eq_natAbs]
      omega
    constructor
    · rw [hper' (t + 1) (t.valMinAbs + 1) (by push_cast [ZMod.coe_valMinAbs]; ring) (by
        have := abs_add_le t.valMinAbs 1
        rw [abs_one] at this
        omega)]
      push_cast
      ring_nf
    · rw [hper' (t - 1) (t.valMinAbs - 1) (by push_cast [ZMod.coe_valMinAbs]; ring) (by
        have := abs_sub t.valMinAbs 1
        rw [abs_one] at this
        omega)]
      push_cast
      ring_nf
  refine ⟨G, fun t => q01 _, fun t ht => Qone _ (by rwa [habs]),
    fun t ht => Qzero _ (by rwa [habs]), fun t => ?_, fun t => ?_⟩
  · rw [(hstep t).1]
    simp only [hG, hQ]
    refine (qlip _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [div_sub_div_same, abs_div, abs_of_pos hw0]
    refine div_le_div_of_nonneg_right ?_ hw0.le
    rw [sub_sub_sub_cancel_right]
    refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, abs_of_pos hh]
  · set p : ℝ → ℝ := fun u => q ((u - r₁) / w) with hp
    have hQp : ∀ u, Q u = p u + p (-u) - 1 := by
      intro u
      have hneg : ∀ v : ℝ, 0 ≤ v → p (-v) = 1 := fun v hv =>
        qlow _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le)
      rcases le_total 0 u with hu | hu
      · rw [hneg u hu]
        simp only [hQ, hp, abs_of_nonneg hu]
        ring
      · have c := hneg (-u) (by linarith)
        rw [neg_neg] at c
        rw [c]
        simp only [hQ, hp, abs_of_nonpos hu]
        ring
    have hp2 : ∀ u, |p (u + h) + p (u - h) - 2 * p u| ≤ 8 * (h / w) ^ 2 := by
      intro u
      have c := qsec ((u - r₁) / w) (h / w)
      rwa [show (u - r₁) / w + h / w = (u + h - r₁) / w by ring,
        show (u - r₁) / w - h / w = (u - h - r₁) / w by ring] at c
    set u := h * (t.valMinAbs : ℝ) with hu
    have c1 := hp2 u
    have c2 := hp2 (-u)
    rw [show -u + h = -(u - h) by ring, show -u - h = -(u + h) by ring] at c2
    have e : G (t + 1) + G (t - 1) - 2 * G t =
        (p (u + h) + p (u - h) - 2 * p u) + (p (-(u - h)) + p (-(u + h)) - 2 * p (-u)) := by
      have e0 : G t = Q u := by simp only [hG, hu]
      rw [(hstep t).1, (hstep t).2, e0, ← hu, hQp (u + h), hQp (u - h), hQp u]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith

/-- Cutoffs on a periodic square: one up to the scaled distance `r₁` from `z`, zero from `r₂` on,
with first and second differences bounded by the width `r₂ - r₁ ≥ h`. -/
theorem exists_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h r₁ r₂ : ℝ) (z : Site N), 0 < h →
    0 < r₁ → r₁ + h ≤ r₂ → 2 * r₂ + 4 * h ≤ h * N → ∃ χ : Site N → ℝ,
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, h * torusDist x z ≤ r₁ → χ x = 1) ∧
      (∀ x, r₂ ≤ h * torusDist x z → χ x = 0) ∧
      (∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)),
        |χ (x + e) - χ x| ≤ C / (r₂ - r₁) * h) ∧
      ∀ x, |latLap h χ x| ≤ C / (r₂ - r₁) ^ 2 := by
  refine ⟨32, by norm_num, ?_⟩
  intro N _ h r₁ r₂ z hh hr hr₁₂ hper
  obtain ⟨G, G01, Gone, Gzero, G1, G2⟩ := weight_line (N := N) h r₁ r₂ hh hr hr₁₂ hper
  have hw0 : 0 < r₂ - r₁ := by linarith
  set χ : Site N → ℝ := fun x => G (x.1 - z.1) * G (x.2 - z.2) with hχ
  have hdist : ∀ x : Site N, h * (torusDist x z : ℝ) =
      max (h * |((x.1 - z.1).valMinAbs : ℝ)|) (h * |((x.2 - z.2).valMinAbs : ℝ)|) := by
    intro x
    rw [torusDist, weight_cyclic, weight_cyclic, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs,
      Int.cast_abs, Int.cast_abs, mul_max_of_nonneg _ _ hh.le]
  have s1 : ∀ x : Site N, χ (x + (1, 0)) = G (x.1 - z.1 + 1) * G (x.2 - z.2) := by
    intro x
    simp only [hχ, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
  have s2 : ∀ x : Site N, χ (x + (0, 1)) = G (x.1 - z.1) * G (x.2 - z.2 + 1) := by
    intro x
    simp only [hχ, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
  have s3 : ∀ x : Site N, χ (x - (1, 0)) = G (x.1 - z.1 - 1) * G (x.2 - z.2) := by
    intro x
    simp only [hχ, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_right_comm _ (1 : ZMod N)]
  have s4 : ∀ x : Site N, χ (x - (0, 1)) = G (x.1 - z.1) * G (x.2 - z.2 - 1) := by
    intro x
    simp only [hχ, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_right_comm _ (1 : ZMod N)]
  have hmul : ∀ (c : ℝ) (t : ZMod N) (d B : ℝ), c = G t → |d| ≤ B → |c * d| ≤ B := by
    intro c t d B hc hd
    rw [abs_mul, hc, abs_of_nonneg (G01 t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (G01 t).2).trans hd
  refine ⟨χ, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x e he => ?_, fun x => ?_⟩
  · exact ⟨mul_nonneg (G01 _).1 (G01 _).1,
      (mul_le_of_le_one_left (G01 _).1 (G01 _).2).trans (G01 _).2⟩
  · rw [hdist, max_le_iff] at hx
    simp only [hχ, Gone _ hx.1, Gone _ hx.2, mul_one]
  · rw [hdist, le_max_iff] at hx
    rcases hx with hx | hx
    · simp only [hχ, Gzero _ hx, zero_mul]
    · simp only [hχ, Gzero _ hx, mul_zero]
  · have hb : 4 * (h / (r₂ - r₁)) ≤ 32 / (r₂ - r₁) * h := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hh.le hw0.le)
    refine le_trans ?_ hb
    rcases he with rfl | rfl
    · rw [s1, show χ x = G (x.1 - z.1) * G (x.2 - z.2) by simp only [hχ], ← sub_mul, mul_comm]
      exact hmul _ _ _ _ rfl (G1 _)
    · rw [s2, show χ x = G (x.1 - z.1) * G (x.2 - z.2) by simp only [hχ], ← mul_sub]
      exact hmul _ _ _ _ rfl (G1 _)
  · have e : latLap h χ x = -((h ^ 2)⁻¹ *
        (G (x.2 - z.2) * (G (x.1 - z.1 + 1) + G (x.1 - z.1 - 1) - 2 * G (x.1 - z.1)) +
          G (x.1 - z.1) * (G (x.2 - z.2 + 1) + G (x.2 - z.2 - 1) - 2 * G (x.2 - z.2)))) := by
      unfold latLap
      rw [s1, s2, s3, s4, show χ x = G (x.1 - z.1) * G (x.2 - z.2) by simp only [hχ]]
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg h))]
    have c1 := hmul _ (x.2 - z.2) _ _ rfl (G2 (x.1 - z.1))
    have c2 := hmul _ (x.1 - z.1) _ _ rfl (G2 (x.2 - z.2))
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add c1 c2))
      (inv_nonneg.2 (sq_nonneg h))).trans (le_of_eq ?_)
    have hh0 : h ≠ 0 := hh.ne'
    field_simp
    ring

end AndersonEdge.Well
