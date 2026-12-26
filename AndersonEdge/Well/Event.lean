module

public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Packet.Space

/-!
# The well event and the trapped ground state

The Dirichlet square of radius one about a site, at mesh `h = 1/q`; the event of §60.2
[ss:well:2] on which its form is bounded below and has a test function of bounded energy in the
middle eighth, from Proposition 10 [gauge:form] at `s = 1`; and the ground state of a Dirichlet
form, given by its minimum property.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Well

open Packet

variable {N : ℕ} [NeZero N]

/-- The square of radius `r` sites about `z`. -/
def ballSq (z : Site N) (r : ℕ) : Set (Site N) := {x | torusDist x z ≤ r}

/-- The potential of `L_h + c_h - V/h` at `h = 1/q`, `c_h = log q / (2π)` (§60). -/
def wellPot (q : ℕ) (V : Site N → ℝ) (x : Site N) : ℝ :=
  Real.log q / (2 * Real.pi) - q * V x

/-- The trap `m²` on `|x|_∞ > 1/4`, seen from the site `z` at mesh `1/q` (§60.2 [ss:well:2]). -/
def wellTrap (m : ℝ) (q : ℕ) (z x : Site N) : ℝ := if 4 * torusDist x z ≤ q then 0 else m ^ 2

/-- The energy form of `L_h + P`. -/
def potForm (h : ℝ) (P f : Site N → ℝ) : ℝ := latPair h f fun x => latLap h f x + P x * f x

/-- The event of §60.2 [ss:well:2]: the form of `L_h + c_h - V/h` on the square of radius one about
`z` is at least `-C`, and some function of norm one in the middle eighth has energy at most `C`. -/
def IsWell (C : ℝ) (q : ℕ) (z : Site N) (V : Site N → ℝ) : Prop :=
  (∀ f, SuppIn (ballSq z q) f → -C * latMass (q : ℝ)⁻¹ f ≤ potForm (q : ℝ)⁻¹ (wellPot q V) f) ∧
    ∃ f, SuppIn {x | 8 * torusDist x z ≤ q} f ∧ latMass (q : ℝ)⁻¹ f = 1 ∧
      potForm (q : ℝ)⁻¹ (wellPot q V) f ≤ C

/-- `φ` is a normalized real eigenfunction of `L_h + P` with Dirichlet condition on `D`, with the
eigenvalue `a`, and `a` is the minimum of the form. -/
structure IsGround (h : ℝ) (D : Set (Site N)) (P : Site N → ℝ) (a : ℝ) (φ : Site N → ℝ) :
    Prop where
  /-- The function is zero outside `D`. -/
  supp : SuppIn D φ
  /-- The norm is one. -/
  norm : latMass h φ = 1
  /-- The equation holds in `D`. -/
  eqn : ∀ x ∈ D, latLap h φ x + P x * φ x = a * φ x
  /-- The eigenvalue is the minimum of the form. -/
  min : ∀ f, SuppIn D f → a * latMass h f ≤ potForm h P f

/-! ### The quadratic form -/

private lemma event_latMass_continuous (h : ℝ) : Continuous (latMass (N := N) h) := by
  unfold latMass
  fun_prop

/-- The energy form is jointly continuous in the potential and the function. -/
private lemma event_potForm_continuous (h : ℝ) {α : Type*} [TopologicalSpace α]
    {P f : α → Site N → ℝ} (hP : Continuous P) (hf : Continuous f) :
    Continuous fun t => potForm h (P t) (f t) := by
  unfold potForm latPair latLap
  fun_prop

/-- The part of the potential is a diagonal sum. -/
private lemma event_potForm_eq (h : ℝ) (P f : Site N → ℝ) :
    potForm h P f = latPair h f (latLap h f) + h ^ 2 * ∑ x, P x * f x ^ 2 := by
  rw [potForm, latPair, latPair, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => by ring)

private lemma event_latMass_smul (h s : ℝ) (f : Site N → ℝ) :
    latMass h (fun x => s * f x) = s ^ 2 * latMass h f := by
  simp only [latMass, mul_pow, ← Finset.mul_sum]
  ring

private lemma event_potForm_smul (h s : ℝ) (P f : Site N → ℝ) :
    potForm h P (fun x => s * f x) = s ^ 2 * potForm h P f := by
  simp only [potForm, latPair, latLap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma event_latMass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f := by
  unfold latMass
  positivity

private lemma event_eq_zero {h : ℝ} (hh : 0 < h) {f : Site N → ℝ} (hf : latMass h f = 0) :
    f = 0 := by
  have h1 : ∑ x, f x ^ 2 = 0 := (mul_eq_zero.1 hf).resolve_left (by positivity)
  funext x
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 h1 x (Finset.mem_univ x))

/-- A bound of the form on functions of norm one is a bound on all functions. -/
private lemma event_min_of_unit {h a : ℝ} (hh : 0 < h) {D : Set (Site N)} {P : Site N → ℝ}
    (H : ∀ f, SuppIn D f → latMass h f = 1 → a ≤ potForm h P f) (f : Site N → ℝ)
    (hf : SuppIn D f) : a * latMass h f ≤ potForm h P f := by
  rcases (event_latMass_nonneg h f).eq_or_lt with h0 | h0
  · rw [← h0, event_eq_zero hh h0.symm]
    simp [potForm, latPair]
  · set t := latMass h f with ht
    have hs : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt h0.le]
    have h1 := H (fun x => (Real.sqrt t)⁻¹ * f x) (fun x hx => by simp [hf x hx])
      (by rw [event_latMass_smul, hs, ← ht, inv_mul_cancel₀ h0.ne'])
    rw [event_potForm_smul, hs, inv_mul_eq_div, le_div_iff₀ h0] at h1
    exact h1

/-- The functions of norm one supported in `D` form a compact set. -/
private lemma event_sphere_compact {h : ℝ} (hh : 0 < h) (D : Set (Site N)) :
    IsCompact {f : Site N → ℝ | SuppIn D f ∧ latMass h f = 1} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Site N => isCompact_Icc (a := -h⁻¹) (b := h⁻¹)) ?_ ?_
  · rw [Set.ofPred_and]
    refine IsClosed.inter ?_ (isClosed_eq (event_latMass_continuous h) continuous_const)
    simp only [SuppIn, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const
  · rintro f ⟨-, hf⟩ x -
    refine abs_le.1 (abs_le_of_sq_le_sq ?_ (by positivity))
    have h1 : f x ^ 2 ≤ ∑ y, f y ^ 2 :=
      Finset.single_le_sum (f := fun y => f y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have h2 : h ^ 2 * f x ^ 2 ≤ 1 := hf ▸ mul_le_mul_of_nonneg_left h1 (by positivity)
    rwa [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]

/-- The form at `φ + s δ_x`. -/
private lemma event_potForm_add {h : ℝ} (hh : h ≠ 0) (P φ : Site N → ℝ) (x : Site N) (s : ℝ) :
    potForm h P (fun y => φ y + s * (Pi.single x (1 : ℝ) : Site N → ℝ) y) =
      potForm h P φ + s * (2 * (h ^ 2 * (latLap h φ x + P x * φ x))) +
        s ^ 2 * potForm h P (Pi.single x 1) := by
  set δ : Site N → ℝ := Pi.single x 1 with hδ
  have hlap : ∀ y, latLap h (fun y => φ y + s * δ y) y = latLap h φ y + s * latLap h δ y :=
    fun y => by unfold latLap; ring
  have hsymm : latPair h φ (latLap h δ) = latPair h δ (latLap h φ) := by
    rw [latPair_latLap hh, latPair_latLap hh]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hpair : ∀ g : Site N → ℝ, latPair h δ g = h ^ 2 * g x := fun g => by
    simp [latPair, hδ, Pi.single_apply]
  have h1 : potForm h P (fun y => φ y + s * δ y) = potForm h P φ +
      s * (latPair h δ (fun y => latLap h φ y + P y * φ y) + (latPair h φ (latLap h δ) +
        latPair h δ fun y => P y * φ y)) + s ^ 2 * potForm h P δ := by
    simp only [potForm, latPair, hlap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h1, hsymm, hpair, hpair, hpair]
  ring

/-- A linear term that is bounded below by a quadratic one vanishes. -/
private lemma event_linear_zero {b c : ℝ} (H : ∀ s : ℝ, 0 ≤ s * b + s ^ 2 * c) : b = 0 := by
  have hK : 0 < |c| + 1 := by positivity
  have h1 := H (-b / (|c| + 1))
  have h2 : -b / (|c| + 1) * b + (-b / (|c| + 1)) ^ 2 * c =
      b ^ 2 * (c - (|c| + 1)) / (|c| + 1) ^ 2 := by
    field_simp
    ring
  rw [h2, le_div_iff₀ (by positivity), zero_mul] at h1
  have h3 := le_abs_self c
  nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) (sub_nonneg.2 h3)]

/-- A ground state exists. -/
theorem exists_ground {h : ℝ} (hh : 0 < h) {D : Set (Site N)} (hD : D.Nonempty)
    (P : Site N → ℝ) : ∃ a φ, IsGround h D P a φ := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hsupp : ∀ x ∈ D, SuppIn D (Pi.single x (1 : ℝ)) := fun x hx y hy =>
    Pi.single_eq_of_ne (fun e => hy (by rwa [e])) _
  have hne : {f : Site N → ℝ | SuppIn D f ∧ latMass h f = 1}.Nonempty := by
    refine ⟨fun y => h⁻¹ * (Pi.single x₀ (1 : ℝ) : Site N → ℝ) y,
      fun y hy => by simp [hsupp x₀ hx₀ y hy], ?_⟩
    rw [event_latMass_smul]
    have : ∑ y, (Pi.single x₀ (1 : ℝ) : Site N → ℝ) y ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [latMass, this]
    field_simp
  obtain ⟨φ, ⟨hφ, h1⟩, hmin⟩ := (event_sphere_compact hh D).exists_isMinOn hne
    (event_potForm_continuous h (continuous_const (y := P)) continuous_id).continuousOn
  have hmin' : ∀ f, SuppIn D f → potForm h P φ * latMass h f ≤ potForm h P f :=
    event_min_of_unit hh fun f hf hm => hmin ⟨hf, hm⟩
  refine ⟨potForm h P φ, φ, hφ, h1, fun x hx => ?_, hmin'⟩
  set a := potForm h P φ with ha
  have hmass : ∀ s : ℝ, latMass h (fun y => φ y + s * (Pi.single x (1 : ℝ) : Site N → ℝ) y) =
      1 + s * (2 * (h ^ 2 * φ x)) + s ^ 2 * h ^ 2 := by
    intro s
    have e : ∑ y, (φ y + s * (Pi.single x (1 : ℝ) : Site N → ℝ) y) ^ 2 =
        (∑ y, φ y ^ 2) + (2 * s * φ x + s ^ 2) := by
      have : ∀ y, (φ y + s * (Pi.single x (1 : ℝ) : Site N → ℝ) y) ^ 2 =
          φ y ^ 2 + (if y = x then 2 * s * φ x + s ^ 2 else 0) := by
        intro y
        by_cases hy : y = x
        · subst hy; simp; ring
        · simp [hy]
      simp [this, Finset.sum_add_distrib]
    have h1' : h ^ 2 * ∑ y, φ y ^ 2 = 1 := h1
    rw [latMass, e, mul_add, h1']
    ring
  have h2 := event_linear_zero (b := 2 * (h ^ 2 * (latLap h φ x + P x * φ x - a * φ x)))
    (c := potForm h P (Pi.single x 1) - a * h ^ 2) fun s => by
      have h3 := hmin' (fun y => φ y + s * (Pi.single x (1 : ℝ) : Site N → ℝ) y)
        fun y hy => by simp [hφ y hy, hsupp x hx y hy]
      rw [hmass, event_potForm_add hh.ne', ← ha] at h3
      linarith
  have h4 : h ^ 2 * (latLap h φ x + P x * φ x - a * φ x) = 0 := by linarith
  have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
  linarith

/-- The energy of a ground state is its eigenvalue. -/
private lemma event_ground_form {h a : ℝ} {D : Set (Site N)} {P φ : Site N → ℝ}
    (hφ : IsGround h D P a φ) : potForm h P φ = a := by
  have h1 : potForm h P φ = a * latMass h φ := by
    have e : ∑ x, φ x * (latLap h φ x + P x * φ x) = a * ∑ x, φ x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ D
      · rw [hφ.eqn x hx]
        ring
      · simp [hφ.supp x hx]
    rw [potForm, latPair, latMass, e]
    ring
  rw [h1, hφ.norm, mul_one]

/-! ### The square on the plane -/

/-- The cyclic distance is the absolute value of the representative of least absolute value. -/
private lemma event_cyclic (a b : ZMod N) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- An offset of at most half the side is the periodic distance. -/
private lemma event_cyclic_add (a : ZMod N) {m : ℤ} (hm : 2 * m.natAbs ≤ N) :
    cyclicDist (a + (m : ZMod N)) a = m.natAbs := by
  rw [event_cyclic, add_sub_cancel_left]
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases h : m * 2 = -(N : ℤ)
  · have h1 : ((-m : ℤ) : ZMod N).valMinAbs = -m :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
    rw [← ZMod.natAbs_valMinAbs_neg, ← Int.cast_neg, h1, Int.natAbs_neg]
  · rw [(ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩]

/-- Offsets of at most half the side keep their distance to the centre. -/
private lemma event_dist (z : Site N) {x : Plane} (hx : 2 * planeDist x 0 ≤ N) :
    torusDist (z.1 + (x.1 : ZMod N), z.2 + (x.2 : ZMod N)) z = planeDist x 0 := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hx ⊢
  rw [torusDist, event_cyclic_add _ (by omega), event_cyclic_add _ (by omega)]

private lemma event_cen_dist (z y : Site N) : planeDist (cen (y - z)) 0 = torusDist y z := by
  simp only [planeDist, cen, torusDist, event_cyclic, Prod.fst_zero, Prod.snd_zero, sub_zero,
    Prod.fst_sub, Prod.snd_sub]

omit [NeZero N] in
private lemma event_cen_add (z y : Site N) :
    (z.1 + ((cen (y - z)).1 : ZMod N), z.2 + ((cen (y - z)).2 : ZMod N)) = y := by
  simp [cen]

private lemma event_cen_cast (z : Site N) {x : Plane} (hx : 2 * planeDist x 0 < N) :
    cen ((z.1 + (x.1 : ZMod N), z.2 + (x.2 : ZMod N)) - z) = x := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hx
  simp only [cen, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
  exact Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)
    ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)

private lemma event_mem_square {r : ℕ} {x : Plane} :
    x ∈ square (-(r : ℤ), -(r : ℤ)) (2 * r + 1) ↔ planeDist x 0 ≤ r := by
  simp only [square, planeDist, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero,
    sub_zero]
  omega

private lemma event_square_card (a : Plane) (m : ℕ) : (square a m).card = m * m := by
  simp [square, Finset.card_product, Int.card_Ico]

/-- A sum over the torus of a function that is zero off the square of radius `q` about `z`, as a
sum over the square of the plane. -/
private lemma event_sum {q : ℕ} (hN : 2 * q < N) (z : Site N) {F : Site N → ℝ}
    (hF : SuppIn (ballSq z q) F) :
    ∑ x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), torusPull z F x = ∑ y, F y := by
  have h1 : ∑ y ∈ Finset.univ.filter (fun y => torusDist y z ≤ q), F y = ∑ y, F y :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
      hF y fun h => hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩)
  rw [← h1]
  refine Finset.sum_bij' (fun x _ => (z.1 + (x.1 : ZMod N), z.2 + (x.2 : ZMod N)))
    (fun y _ => cen (y - z)) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y _ => ?_)
    fun x _ => rfl
  · rw [event_mem_square] at hx
    rw [Finset.mem_filter, event_dist z (by omega)]
    exact ⟨Finset.mem_univ _, hx⟩
  · rw [event_mem_square, event_cen_dist]
    exact (Finset.mem_filter.1 hy).2
  · rw [event_mem_square] at hx
    exact event_cen_cast z (by omega)
  · exact event_cen_add z y

/-- The shift of (2.1) [eq:shift] at `λ = 1/q` is the constant `c_h` of §60. -/
private lemma event_edgeShift (q : ℕ) : edgeShift (q : ℝ)⁻¹ = Real.log q / (2 * Real.pi) := by
  rw [edgeShift, invDisorder, inv_pow, inv_inv, Real.log_pow]
  push_cast
  field_simp
  ring

/-- The form (3.1) [gauge:units] at `λ = h = 1/q` of a function carried from the torus. The empty
layer around the square makes the two Dirichlet conditions agree. -/
private lemma event_localForm {q : ℕ} (hq : 1 ≤ q) (hN : 2 * q + 2 ≤ N) (z : Site N)
    (V : Site N → ℝ) {f : Site N → ℝ} (hf : SuppIn (ballSq z q) f) {v : Plane → ℂ}
    (hv : ∀ x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), v x = (torusPull z f x : ℝ))
    (hv0 : ∀ x ∉ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), v x = 0) :
    localForm (q : ℝ)⁻¹ (q : ℝ)⁻¹ (torusPull z V) v =
      (q : ℝ) ^ 2 * potForm (q : ℝ)⁻¹ (wellPot q V) f := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hnear : ∀ x : Plane, planeDist x 0 ≤ q + 1 → v x = (torusPull z f x : ℝ) := by
    intro x hx
    by_cases h : x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1)
    · exact hv x h
    · rw [hv0 x h, torusPull, hf, Complex.ofReal_zero]
      intro hm
      have h2 : torusDist (z.1 + (x.1 : ZMod N), z.2 + (x.2 : ZMod N)) z ≤ q := hm
      rw [event_dist z (by omega)] at h2
      exact h (event_mem_square.2 h2)
  have hsq : Real.sqrt (invDisorder (q : ℝ)⁻¹) = q := by
    rw [invDisorder, inv_pow, inv_inv, Real.sqrt_sq (Nat.cast_nonneg q)]
  set T : Site N → ℝ := fun y => ((q : ℝ)⁻¹) ^ 2 *
    (f y * (latLap (q : ℝ)⁻¹ f y + wellPot q V y * f y)) with hT
  have hterm : ∀ x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1),
      star (v x) * ((shiftedEdge (q : ℝ)⁻¹ : ℂ) * v x -
        planeApply (invDisorder (q : ℝ)⁻¹) (torusPull z V) v x) = (torusPull z T x : ℝ) := by
    intro x hx
    have hx' := event_mem_square.1 hx
    have hd : ∀ e : Plane, planeDist e 0 ≤ 1 → planeDist (x + e) 0 ≤ q + 1 := by
      intro e he
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add,
        Prod.snd_add] at he hx' ⊢
      omega
    have h1 := hnear (x + (1, 0)) (hd _ (by decide))
    have h2 := hnear (x - (1, 0)) (by rw [sub_eq_add_neg]; exact hd _ (by decide))
    have h3 := hnear (x + (0, 1)) (hd _ (by decide))
    have h4 := hnear (x - (0, 1)) (by rw [sub_eq_add_neg]; exact hd _ (by decide))
    rw [planeApply, h1, h2, h3, h4, hv x hx, hsq, shiftedEdge, event_edgeShift, Complex.star_def,
      Complex.conj_ofReal]
    simp only [torusPull, hT, latLap, wellPot, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.mk_add_mk, Prod.mk_sub_mk, Int.cast_add, Int.cast_sub, Int.cast_one,
      add_zero, sub_zero, ← add_assoc, ← add_sub_assoc]
    norm_cast
    field_simp
    ring
  have hTs : SuppIn (ballSq z q) T := fun y hy => by simp [hT, hf y hy]
  rw [localForm, tsum_eq_sum (s := square (-(q : ℤ), -(q : ℤ)) (2 * q + 1))
    (fun x hx => by simp [hv0 x hx]), Finset.sum_congr rfl hterm, ← Complex.ofReal_sum,
    Complex.ofReal_re, event_sum (by omega) z hTs, hT, ← Finset.mul_sum, inv_pow, inv_inv,
    potForm, latPair, inv_pow]

/-- The mass of a function carried from the torus. -/
private lemma event_mass {q : ℕ} (hq : 1 ≤ q) (hN : 2 * q < N) (z : Site N) {f : Site N → ℝ}
    (hf : SuppIn (ballSq z q) f) {v : Plane → ℂ}
    (hv : ∀ x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), v x = (torusPull z f x : ℝ))
    (hv0 : ∀ x ∉ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), v x = 0) :
    mass v = (q : ℝ) ^ 2 * latMass (q : ℝ)⁻¹ f := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 := event_sum hN z (F := fun y => f y ^ 2) fun y hy => by simp [hf y hy]
  rw [mass, tsum_eq_sum (s := square (-(q : ℤ), -(q : ℤ)) (2 * q + 1))
    (fun x hx => by simp [hv0 x hx]), latMass, ← h1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0,
    one_pow, one_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hv x hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

private lemma event_kinetic_nonneg (h : ℝ) (v : Plane → ℂ) : 0 ≤ kinetic h v :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

/-- The gauge changes the mass by at most the factor `W`. -/
private lemma event_mass_gauge {D : Finset Plane} {W : ℝ} {Y : Plane → ℝ}
    (hY : ∀ x ∈ D, Real.exp (2 * |Y x|) ≤ W) {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0) :
    mass v ≤ W * mass (gaugeMul Y v) := by
  rw [mass, mass, tsum_eq_sum (s := D) (fun x hx => by simp [hv x hx]),
    tsum_eq_sum (s := D) (fun x hx => by simp [gaugeMul, hv x hx]), Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  have h1 : 1 ≤ Real.exp (2 * |Y x|) * Real.exp (Y x) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.one_le_exp_iff]
    push_cast
    linarith [neg_abs_le (Y x)]
  exact h1.trans (mul_le_mul_of_nonneg_right (hY x hx) (sq_nonneg _))

/-! ### The test function in the middle eighth -/

/-- The function `(1 - 8 |x|_∞ / q)₊` on the plane, the bump of §60.2 [ss:well:2]. -/
def event_bump (q : ℕ) (x : Plane) : ℝ := max 0 (1 - 8 * (planeDist x 0 : ℝ) / q)

private lemma event_bump_zero {q : ℕ} (hq : 1 ≤ q) {x : Plane} (hx : q ≤ 8 * planeDist x 0) :
    event_bump q x = 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine max_eq_left (sub_nonpos.2 ?_)
  rw [le_div_iff₀ hq0, one_mul]
  exact_mod_cast hx

/-- The increments of the bump along a bond. -/
private lemma event_bump_diff {q : ℕ} (hq : 1 ≤ q) (x : Plane) {e : Plane}
    (he : planeDist e 0 ≤ 1) :
    ‖((event_bump q (x + e) : ℝ) : ℂ) - (event_bump q x : ℝ)‖ ^ 2 ≤ (8 / q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : planeDist (x + e) 0 ≤ planeDist x 0 + 1 ∧
      planeDist x 0 ≤ planeDist (x + e) 0 + 1 := by
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add,
      Prod.snd_add] at he ⊢
    omega
  have h2 : (planeDist (x + e) 0 : ℝ) ≤ planeDist x 0 + 1 := by exact_mod_cast h1.1
  have h3 : (planeDist x 0 : ℝ) ≤ planeDist (x + e) 0 + 1 := by exact_mod_cast h1.2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have h4 := abs_max_sub_max_le_abs (1 - 8 * (planeDist (x + e) 0 : ℝ) / q)
    (1 - 8 * (planeDist x 0 : ℝ) / q) 0
  rw [event_bump, event_bump, max_comm 0, max_comm 0]
  refine h4.trans ?_
  have h5 : 1 - 8 * (planeDist (x + e) 0 : ℝ) / q - (1 - 8 * (planeDist x 0 : ℝ) / q) =
      8 / q * (planeDist x 0 - planeDist (x + e) 0) := by ring
  rw [h5, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The kinetic energy of the bump is at most a numerical multiple of its mass, for every mesh. -/
private lemma event_bump_energy {q : ℕ} (hq : 1 ≤ q) :
    0 < mass (fun x => (event_bump q x : ℂ)) ∧
      kinetic (q : ℝ)⁻¹ (fun x => (event_bump q x : ℂ)) ≤
        9216 * mass (fun x => (event_bump q x : ℂ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set r := q / 8 with hr
  set r' := q / 16 with hr'
  have hkin : kinetic (q : ℝ)⁻¹ (fun x => (event_bump q x : ℂ)) ≤
      128 * (2 * (r : ℝ) + 2) ^ 2 := by
    have hout : ∀ x ∉ square (-((r : ℤ) + 1), -((r : ℤ) + 1)) (2 * r + 2),
        ∀ e : Plane, (e = 0 ∨ e = (1, 0) ∨ e = (0, 1)) → event_bump q (x + e) = 0 := by
      intro x hx e he
      refine event_bump_zero hq ?_
      simp only [square, Finset.mem_product, Finset.mem_Ico] at hx
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add, Prod.snd_add]
      rcases he with rfl | rfl | rfl <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    rw [kinetic, tsum_eq_sum (s := square (-((r : ℤ) + 1), -((r : ℤ) + 1)) (2 * r + 2))]
    · have h1 : ∑ x ∈ square (-((r : ℤ) + 1), -((r : ℤ) + 1)) (2 * r + 2),
          (‖(event_bump q (x + (1, 0)) : ℂ) - event_bump q x‖ ^ 2 +
            ‖(event_bump q (x + (0, 1)) : ℂ) - event_bump q x‖ ^ 2) ≤
          ∑ _x ∈ square (-((r : ℤ) + 1), -((r : ℤ) + 1)) (2 * r + 2), 2 * (8 / q : ℝ) ^ 2 :=
        Finset.sum_le_sum fun x _ => by
          have h2 := event_bump_diff hq x (e := (1, 0)) (by decide)
          have h3 := event_bump_diff hq x (e := (0, 1)) (by decide)
          linarith
      rw [Finset.sum_const, event_square_card, nsmul_eq_mul] at h1
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      push_cast
      field_simp
      ring
    · intro x hx
      have h0 := hout x hx 0 (by simp)
      rw [add_zero] at h0
      rw [hout x hx (1, 0) (by simp), hout x hx (0, 1) (by simp), h0]
      simp
  have hmass : (2 * (r' : ℝ) + 1) ^ 2 / 4 ≤ mass (fun x => (event_bump q x : ℂ)) := by
    have hs : Summable fun x => ‖(event_bump q x : ℂ)‖ ^ 2 :=
      summable_of_ne_finset_zero (s := square (-(q : ℤ), -(q : ℤ)) (2 * q + 1)) fun x hx => by
        rw [event_mem_square] at hx
        simp [event_bump_zero hq (x := x) (by omega)]
    have h1 := hs.sum_le_tsum (square (-(r' : ℤ), -(r' : ℤ)) (2 * r' + 1))
      fun _ _ => sq_nonneg _
    refine le_trans ?_ h1
    have h2 : ∑ _x ∈ square (-(r' : ℤ), -(r' : ℤ)) (2 * r' + 1), (1 / 4 : ℝ) ≤
        ∑ x ∈ square (-(r' : ℤ), -(r' : ℤ)) (2 * r' + 1), ‖(event_bump q x : ℂ)‖ ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [event_mem_square] at hx
      have h3 : 16 * planeDist x 0 ≤ q := by omega
      have h4 : 16 * (planeDist x 0 : ℝ) ≤ q := by exact_mod_cast h3
      have h5 : 8 * (planeDist x 0 : ℝ) / q ≤ 1 / 2 := by
        rw [div_le_iff₀ hq0]
        linarith
      have h6 : 1 / 2 ≤ event_bump q x := le_max_of_le_right (by linarith)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [Finset.sum_const, event_square_card, nsmul_eq_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    push_cast
    ring
  have hrr : (r : ℝ) ≤ 2 * r' + 1 := by
    have : r ≤ 2 * r' + 1 := by omega
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr0' : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
  refine ⟨lt_of_lt_of_le (by positivity) hmass, hkin.trans ?_⟩
  have h7 : (2 * (r : ℝ) + 2) ^ 2 ≤ (4 * (2 * r' + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith

/-! ### The well event -/

/-- An admissible weight in (3.3) [gauge:moment-form] on the square gives the well event. -/
private lemma event_isWell {q : ℕ} (hq : 1 ≤ q) (hN : 2 * q + 2 ≤ N) (z : Site N) (V : Site N → ℝ)
    {W : ℝ} (hW : FormWeight (q : ℝ)⁻¹ (q : ℝ)⁻¹ (square (-(q : ℤ), -(q : ℤ)) (2 * q + 1))
      (torusPull z V) W) : IsWell (9217 * W ^ 2) q z V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hW1, Y, hY, -, hform⟩ := hW
  have hW0 : 0 < W := by linarith
  constructor
  · intro f hf
    set u : Plane → ℂ := fun x => if x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1) then
      ((Real.exp (-Y x) * torusPull z f x : ℝ) : ℂ) else 0 with hu
    have hu0 : ∀ x ∉ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), u x = 0 := fun x hx => by
      simp [hu, hx]
    have hg : ∀ x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1),
        gaugeMul Y u x = (torusPull z f x : ℝ) := fun x hx => by
      simp only [gaugeMul, hu, ite_eq_left hx]
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul]
    have hg0 : ∀ x ∉ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), gaugeMul Y u x = 0 :=
      fun x hx => by simp [gaugeMul, hu0 x hx]
    have h1 := (hform u hu0).1
    have h2 := event_mass_gauge hY hu0
    rw [event_localForm hq hN z V hf hg hg0] at h1
    rw [event_mass hq (by omega) z hf hg hg0] at h2
    have h3 : 0 ≤ W⁻¹ * kinetic (q : ℝ)⁻¹ u :=
      mul_nonneg (inv_nonneg.2 hW0.le) (event_kinetic_nonneg _ _)
    have h4 := mul_le_mul_of_nonneg_left h2 hW0.le
    have h5 : (q : ℝ) ^ 2 * (-W ^ 2 * latMass (q : ℝ)⁻¹ f) ≤
        (q : ℝ) ^ 2 * potForm (q : ℝ)⁻¹ (wellPot q V) f := by linarith
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    nlinarith [mul_nonneg (sq_nonneg W) (event_latMass_nonneg (q : ℝ)⁻¹ f)]
  · set v : Plane → ℂ := fun x => (event_bump q x : ℂ) with hv
    obtain ⟨hm0, hk⟩ := event_bump_energy hq
    set f : Site N → ℝ := fun y => Real.exp (Y (cen (y - z))) * event_bump q (cen (y - z)) with hf
    have hf8 : SuppIn {x | 8 * torusDist x z ≤ q} f := fun y hy => by
      have h1 : ¬ 8 * torusDist y z ≤ q := hy
      simp only [hf]
      rw [event_bump_zero hq (by rw [event_cen_dist]; omega), mul_zero]
    have hfb : SuppIn (ballSq z q) f := fun y hy => hf8 y fun h => hy (by
      simp only [Set.mem_ofPred_eq, ballSq] at h ⊢
      omega)
    have hv0 : ∀ x ∉ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), v x = 0 := fun x hx => by
      rw [event_mem_square] at hx
      simp [hv, event_bump_zero hq (x := x) (by omega)]
    have hg : ∀ x ∈ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1),
        gaugeMul Y v x = (torusPull z f x : ℝ) := fun x hx => by
      rw [event_mem_square] at hx
      simp only [torusPull, hf]
      rw [event_cen_cast z (by omega), gaugeMul, Complex.ofReal_mul]
    have hg0 : ∀ x ∉ square (-(q : ℤ), -(q : ℤ)) (2 * q + 1), gaugeMul Y v x = 0 :=
      fun x hx => by simp [gaugeMul, hv0 x hx]
    have h1 := (le_abs_self _).trans (hform v hv0).2
    have h2 := event_mass_gauge hY hv0
    rw [event_localForm hq hN z V hfb hg hg0] at h1
    rw [event_mass hq (by omega) z hfb hg hg0] at h2
    set t := latMass (q : ℝ)⁻¹ f with ht
    have ht0 : 0 < t := by
      have h3 := hm0.trans_le h2
      exact pos_of_mul_pos_right (pos_of_mul_pos_right h3 hW0.le) (by positivity)
    have h4 : (q : ℝ) ^ 2 * potForm (q : ℝ)⁻¹ (wellPot q V) f ≤
        (q : ℝ) ^ 2 * (9217 * W ^ 2 * t) := by
      have h5 : W * (kinetic (q : ℝ)⁻¹ v + mass v) ≤ W * (9217 * (W * ((q : ℝ) ^ 2 * t))) :=
        mul_le_mul_of_nonneg_left (by linarith) hW0.le
      linarith
    have h6 := le_of_mul_le_mul_left h4 (by positivity)
    have hs : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt ht0.le]
    refine ⟨fun x => (Real.sqrt t)⁻¹ * f x, fun x hx => by simp [hf8 x hx], ?_, ?_⟩
    · rw [event_latMass_smul, hs, ← ht, inv_mul_cancel₀ ht0.ne']
    · rw [event_potForm_smul, hs, inv_mul_eq_div, div_le_iff₀ ht0]
      exact h6

/-- The well event has probability at least `9/10`, uniformly in the mesh, §60.2 [ss:well:2]. -/
theorem isWell_prob : ∃ C : ℝ, 1 ≤ C ∧ ∀ (q N : ℕ) [NeZero N] (z : Site N), 1 ≤ q → 2 * q + 2 ≤ N →
    noiseLaw N {V | ¬ IsWell C q z V} ≤ ENNReal.ofReal (1 / 10) := by
  obtain ⟨C, hC⟩ := localForm_weight (a₀ := 3) (by norm_num)
  set W₀ := 10 * max (C 1) 1 with hW₀
  have hW1 : 10 ≤ W₀ := by linarith [le_max_right (C 1) 1]
  refine ⟨9217 * W₀ ^ 2, by nlinarith, fun q N _ z hq hN => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hh : (0 : ℝ) < (q : ℝ)⁻¹ := by positivity
  set D := square (-(q : ℤ), -(q : ℤ)) (2 * q + 1) with hD
  have h1 := hC (q : ℝ)⁻¹ 1 hh (inv_le_one_of_one_le₀ hq1) le_rfl
    (by rw [Real.sqrt_one, mul_one]; exact inv_le_one_of_one_le₀ hq1)
    (-(q : ℤ), -(q : ℤ)) (2 * q + 1)
    (by
      rw [Real.sqrt_one, mul_one, formLen, one_div, inv_inv, Nat.ceil_natCast]
      push_cast
      linarith) 1
  simp only [Real.sqrt_one, mul_one, pow_one] at h1
  have hmeas : Measurable fun ω => ENNReal.ofReal (formWeight (q : ℝ)⁻¹ (q : ℝ)⁻¹ D ω) :=
    (formWeight_isClosed hh D 1).2.ennreal_ofReal
  have hpull : Measurable (torusPull z) := by
    unfold torusPull
    fun_prop
  rw [← lintegral_torusPull z (a := (-(q : ℤ), -(q : ℤ))) (m := 2 * q + 1) (by omega) hmeas
    fun ω ω' hω => by rw [(form_congr (ε := 1) hω).2]] at h1
  have h2 := (mul_meas_ge_le_lintegral₀ (hmeas.comp hpull).aemeasurable
    (ENNReal.ofReal W₀)).trans h1
  have hsub : {V : Site N → ℝ | ¬ IsWell (9217 * W₀ ^ 2) q z V} ⊆ {V | ENNReal.ofReal W₀ ≤
      ((fun ω => ENNReal.ofReal (formWeight (q : ℝ)⁻¹ (q : ℝ)⁻¹ D ω)) ∘ torusPull z) V} := by
    intro V hV
    by_contra hlt
    refine hV (event_isWell hq hN z V ((formWeight_spec hh D _).2 ?_))
    have h3 : ENNReal.ofReal (formWeight (q : ℝ)⁻¹ (q : ℝ)⁻¹ D (torusPull z V)) <
        ENNReal.ofReal W₀ := not_le.1 hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h3).le
  refine (measure_mono hsub).trans ?_
  have hW0 : ENNReal.ofReal W₀ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    linarith
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos (by linarith)] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by linarith)]
  linarith [le_max_left (C 1) 1]

/-- On the well event the trapped ground energy is bounded, §60.2 [ss:well:2]. -/
theorem IsWell.level {C m a : ℝ} {q : ℕ} {z : Site N} {V φ : Site N → ℝ} (hq : 1 ≤ q)
    (h : IsWell C q z V) (hφ : IsGround (q : ℝ)⁻¹ (ballSq z q)
      (fun x => wellPot q V x + wellTrap m q z x) a φ) : |a| ≤ C := by
  have hsplit : ∀ f : Site N → ℝ, potForm (q : ℝ)⁻¹ (fun x => wellPot q V x + wellTrap m q z x) f =
      potForm (q : ℝ)⁻¹ (wellPot q V) f + (q : ℝ)⁻¹ ^ 2 * ∑ x, wellTrap m q z x * f x ^ 2 := by
    intro f
    simp only [event_potForm_eq, add_mul, Finset.sum_add_distrib, mul_add, add_assoc]
  obtain ⟨hlow, f, hf, hf1, hfC⟩ := h
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 := hlow φ hφ.supp
    have h2 : 0 ≤ ∑ x, wellTrap m q z x * φ x ^ 2 := Finset.sum_nonneg fun x _ => by
      unfold wellTrap
      split_ifs <;> positivity
    rw [hφ.norm, mul_one] at h1
    rw [← event_ground_form hφ, hsplit]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := hφ.min f fun x hx => hf x fun h8 => hx (by
      simp only [Set.mem_ofPred_eq, ballSq] at h8 ⊢
      omega)
    have h2 : ∑ x, wellTrap m q z x * f x ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by
      by_cases hx : 8 * torusDist x z ≤ q
      · rw [wellTrap, ite_eq_left (by omega), zero_mul]
      · rw [hf x hx]
        simp
    rw [hf1, mul_one, hsplit, h2, mul_zero, add_zero] at h1
    exact h1.trans hfC

/-- A change of the potential by `-c` on a part `S` of `D` lowers the ground energy by at least `c`
times the mass of the first ground state on `S`; it replaces the derivative of the eigenvalue in
§60.3 [ss:well:3]. -/
theorem IsGround.lower {h a a' c : ℝ} {D : Set (Site N)} {S : Finset (Site N)}
    {P P' φ φ' : Site N → ℝ} (hφ : IsGround h D P a φ) (hφ' : IsGround h D P' a' φ')
    (hS : ∀ x ∈ D, P' x = P x - if x ∈ S then c else 0) :
    c * (h ^ 2 * ∑ x ∈ S, φ x ^ 2) ≤ a - a' := by
  have h1 := hφ'.min φ hφ.supp
  have h2 : potForm h P' φ = potForm h P φ - c * (h ^ 2 * ∑ x ∈ S, φ x ^ 2) := by
    have e : ∑ x, P' x * φ x ^ 2 = (∑ x, P x * φ x ^ 2) - c * ∑ x ∈ S, φ x ^ 2 := by
      have e1 : ∑ x ∈ S, φ x ^ 2 = ∑ x, if x ∈ S then φ x ^ 2 else 0 := by simp
      rw [e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ D
      · rw [hS x hx]
        split_ifs <;> ring
      · simp [hφ.supp x hx]
    rw [event_potForm_eq, event_potForm_eq, e]
    ring
  rw [hφ.norm, mul_one, h2, event_ground_form hφ] at h1
  linarith

end AndersonEdge.Well
