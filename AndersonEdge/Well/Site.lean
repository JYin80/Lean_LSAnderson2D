module

public import AndersonEdge.Removal.TileInputs
public import AndersonEdge.Well.Crude
public import AndersonEdge.Well.Event
public import AndersonEdge.Well.Weight

/-!
# The trial state and its site

The estimates of the trapped ground state of §60.2 [ss:well:2], the deterministic site at which it
is large with probability at least `c k⁻³`, and the translation of the field that adds the shifted
energy, the trap and the tuning variable. The trap is `m² = k^{0.08}` and the mesh is
`h = 1/⌈e^{Ak}⌉`.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Well

open Packet

variable {N : ℕ} [NeZero N]

/-- The trapped ground state of the square of radius one about `z` with the estimates of §60.2
[ss:well:2] at size `k`: the energy, the kinetic energy, the supremum, and a cutoff `χ` equal to one
up to the distance `0.56` and zero from `0.8` on, whose commutator is exponentially small. -/
structure IsTrial (C B k : ℝ) (q : ℕ) (z : Site N) (V : Site N → ℝ) (a : ℝ)
    (φ χ : Site N → ℝ) : Prop where
  /-- The ground state of the pencil with the trap. -/
  ground : IsGround (q : ℝ)⁻¹ (ballSq z q)
    (fun x => wellPot q V x + wellTrap (k ^ (0.04 : ℝ)) q z x) a φ
  /-- The ground energy is bounded. -/
  level : |a| ≤ C
  /-- The kinetic energy is `O(k²)`. -/
  grad : latGrad φ ≤ B * k ^ 2
  /-- The supremum is `O(k^{3/2})`. -/
  sup : ∀ x, φ x ^ 2 ≤ B * k ^ 3
  /-- The cutoff is between zero and one. -/
  cut : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  /-- The cutoff is one up to the distance `0.56`. -/
  cut_one : ∀ x, 100 * torusDist x z ≤ 56 * q → χ x = 1
  /-- The cutoff is zero from the distance `0.8` on. -/
  cut_zero : ∀ x, 80 * q ≤ 100 * torusDist x z → χ x = 0
  /-- The kinetic energy after the cutoff. -/
  cut_grad : latGrad (fun x => χ x * φ x) ≤ B * k ^ 2
  /-- The commutator with the cutoff. -/
  comm : latMass (q : ℝ)⁻¹ (fun x => latLap (q : ℝ)⁻¹ (fun y => χ y * φ y) x -
    χ x * latLap (q : ℝ)⁻¹ φ x) ≤ Real.exp (-k ^ (0.03 : ℝ))

/-- The translation of the field that adds `u`, the trap and the tuning variable `s` to the pencil
inside the square of radius one about `z`, §60.2 [ss:well:2]. -/
def wellShift (m : ℝ) (q : ℕ) (z : Site N) (u s : ℝ) (x : Site N) : ℝ :=
  if torusDist x z ≤ q then -(u + wellTrap m q z x + s) / q else 0

/-! ### The periodic distance -/

private theorem site_cyclic (a b : ZMod N) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  have h : (b - a).val = if a - b = 0 then 0 else N - (a - b).val := by
    rw [← ZMod.neg_val, neg_sub]
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, h]
  by_cases h0 : a - b = 0
  · simp [h0]
  · rw [ite_eq_right h0]

omit [NeZero N] in
private theorem site_dist_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private theorem site_dist_triangle (x y z : Site N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod N, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    intro a b c
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h1
    simp only [site_cyclic]
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

omit [NeZero N] in
private theorem site_dist_shift (w x z : Site N) : torusDist (x + w) (z + w) = torusDist x z := by
  simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- A step changes the distance by at most one. -/
private theorem site_dist_step (x z : Site N) {e : Site N}
    (he : e ∈ ({(1, 0), (0, 1)} : Set (Site N))) :
    torusDist (x + e) z ≤ torusDist x z + 1 ∧ torusDist x z ≤ torusDist (x + e) z + 1 := by
  have h1 : (1 : ZMod N).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h2 : torusDist e 0 ≤ 1 := by
    rcases he with rfl | rfl <;> simp [torusDist, cyclicDist, h1]
  have h3 : torusDist (x + e) x = torusDist e 0 := by
    rw [add_comm]
    simpa only [zero_add] using site_dist_shift x e 0
  have h4 := site_dist_triangle (x + e) x z
  have h5 := site_dist_triangle x (x + e) z
  rw [site_dist_comm x (x + e)] at h5
  omega

private theorem site_mem_box {q : ℕ} {x z : ZMod N} (h : cyclicDist x z ≤ q) :
    ∃ i < 2 * q + 1, z - q + (i : ZMod N) = x := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · refine ⟨q + (x - z).val, by omega, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · refine ⟨q - (z - x).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring

/-- The square of radius `q` about `z` is contained in a box of side `2 q + 1`. -/
private theorem site_ball_sub (q : ℕ) (z : Site N) :
    ballSq z q ⊆ (latBox (z - ((q : ZMod N), (q : ZMod N))) (2 * q + 1) (2 * q + 1) :
      Set (Site N)) := by
  intro x hx
  have hx : torusDist x z ≤ q := hx
  obtain ⟨i, hi, h1⟩ := site_mem_box ((le_max_left _ _).trans hx)
  obtain ⟨j, hj, h2⟩ := site_mem_box ((le_max_right _ _).trans hx)
  rw [latBox, Finset.coe_image]
  exact ⟨(i, j), by simp [hi, hj], Prod.ext h1 h2⟩

/-- A square of radius `r` has at most `(2 r + 1)²` sites. -/
private theorem site_ball_card (z : Site N) (r : ℕ) :
    (Finset.univ.filter fun x : Site N => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site N => torusDist x z ≤ r) ⊆
      latBox (z - ((r : ZMod N), (r : ZMod N))) (2 * r + 1) (2 * r + 1) := fun x hx =>
    site_ball_sub r z (Finset.mem_filter.1 hx).2
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_range, pow_two]

/-! ### Norms -/

private theorem site_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f := by
  unfold latMass
  positivity

private theorem site_mass_mono {h : ℝ} {f g : Site N → ℝ} (H : ∀ x, f x ^ 2 ≤ g x ^ 2) :
    latMass h f ≤ latMass h g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => H x) (sq_nonneg h)

private theorem site_mass_smul (h c : ℝ) (f : Site N → ℝ) :
    latMass h (fun x => c * f x) = c ^ 2 * latMass h f := by
  simp only [latMass, mul_pow, ← Finset.mul_sum]
  ring

private theorem site_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f := by
  unfold latGrad
  positivity

private theorem site_grad_smul (c : ℝ) (f : Site N → ℝ) :
    latGrad (fun x => c * f x) = c ^ 2 * latGrad f := by
  simp only [latGrad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [NeZero N] in
private theorem site_lap_smul (h c : ℝ) (f : Site N → ℝ) (x : Site N) :
    latLap h (fun x => c * f x) x = c * latLap h f x := by
  unfold latLap
  ring

/-- The squared length of the translation is `O(1 + u² + m⁴)`, and its part on a mask `F` has the
factor `h² #F` (§§60.2, 60.3 [ss:well:3]). -/
theorem wellShift_sq {C m u s : ℝ} {q : ℕ} (hq : 1 ≤ q) (hs : |s| ≤ C + 2) (hC : 0 ≤ C)
    (z : Site N) :
    ∑ x, wellShift m q z u s x ^ 2 ≤ 27 * (u ^ 2 + m ^ 4 + (C + 2) ^ 2) ∧
      ∀ F : Finset (Site N), ∑ x ∈ F, wellShift m q z u s x ^ 2 ≤
        3 * (u ^ 2 + m ^ 4 + (C + 2) ^ 2) * (((q : ℝ)⁻¹) ^ 2 * F.card) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set K := u ^ 2 + m ^ 4 + (C + 2) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ x, wellShift m q z u s x ^ 2 ≤
      if torusDist x z ≤ q then 3 * K * ((q : ℝ)⁻¹) ^ 2 else 0 := by
    intro x
    unfold wellShift
    split_ifs with hx
    · set T := wellTrap m q z x with hT
      have hT2 : T ^ 2 ≤ m ^ 4 := by
        rw [hT, wellTrap]
        split_ifs
        · rw [zero_pow two_ne_zero]
          positivity
        · exact le_of_eq (by ring)
      have hs2 : s ^ 2 ≤ (C + 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hs).1]) (abs_le.1 hs).2
      rw [div_eq_mul_inv, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (u - T), sq_nonneg (u - s), sq_nonneg (T - s)]
    · simp
  have h3 : 0 ≤ 3 * K * ((q : ℝ)⁻¹) ^ 2 := by positivity
  constructor
  · refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h4 : ((Finset.univ.filter fun x : Site N => torusDist x z ≤ q).card : ℝ) ≤
        (3 * q) ^ 2 := by
      have h5 : (2 * q + 1) ^ 2 ≤ (3 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact_mod_cast (site_ball_card z q).trans h5
    refine (mul_le_mul_of_nonneg_right h4 h3).trans (le_of_eq ?_)
    field_simp
    ring
  · intro F
    have h4 : ∀ x ∈ F, wellShift m q z u s x ^ 2 ≤ 3 * K * ((q : ℝ)⁻¹) ^ 2 := fun x _ => by
      refine (hpt x).trans ?_
      split_ifs
      exacts [le_rfl, h3]
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring

/-- The state after the translation, §60.2 [ss:well:2]: `ψ = χ φ / φ(o)` has value one at the
origin, support in the square of radius two, and residual at most `16 (ε² + e^{-k^{0.03}})` for the
pencil `L_h + c_h - u - V'/h` with the translated field `V'`. -/
theorem IsTrial.witness {C B k a s u ε : ℝ} {q : ℕ} {z : Site N} {V φ χ : Site N → ℝ} (hq : 1 ≤ q)
    (hB : 0 ≤ B) (h : IsTrial C B k q z V a φ χ) (h0 : 1 / 2 ≤ |φ 0|)
    (hz : 20 * torusDist 0 z ≤ 9 * q) (hs : |a + s| ≤ ε) :
    let V' := V + wellShift (k ^ (0.04 : ℝ)) q z u s
    ∃ ψ : Site N → ℝ, (∀ x, 2 * q < torusDist x 0 → ψ x = 0) ∧ ψ 0 = 1 ∧
      latMass (q : ℝ)⁻¹ ψ ≤ 4 ∧ latGrad ψ ≤ 4 * B * k ^ 2 ∧
      latMass (q : ℝ)⁻¹ (fun x => latLap (q : ℝ)⁻¹ ψ x + (wellPot q V' x - u) * ψ x) ≤
        16 * (ε ^ 2 + Real.exp (-k ^ (0.03 : ℝ))) := by
  intro V'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ0 : φ 0 ≠ 0 := fun h1 => by
    rw [h1, abs_zero] at h0
    linarith
  set c := (φ 0)⁻¹ with hc
  have hc2 : c ^ 2 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ φ 0 ^ 2 := by
      rw [← sq_abs (φ 0)]
      exact pow_le_pow_left₀ (by norm_num) h0 2
    rw [hc, inv_pow]
    refine (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  set F : Site N → ℝ := fun x => χ x * φ x with hF
  have hz' : torusDist 0 z = torusDist z 0 := site_dist_comm _ _
  have hsupp : ∀ x, q < torusDist x z → φ x = 0 := fun x hx =>
    h.ground.supp x fun hm => absurd (show torusDist x z ≤ q from hm) (by omega)
  have hmass : latMass (q : ℝ)⁻¹ F ≤ 1 := by
    rw [← h.ground.norm]
    refine site_mass_mono fun x => ?_
    rw [hF, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h.cut x).1 (h.cut x).2)
  have hε : 0 ≤ ε := (abs_nonneg _).trans hs
  refine ⟨fun x => c * F x, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := site_dist_triangle x z 0
    rw [hF]
    simp only [hsupp x (by omega), mul_zero]
  · simp only [hF, h.cut_one 0 (by omega), one_mul, hc]
    exact inv_mul_cancel₀ hφ0
  · rw [site_mass_smul]
    nlinarith [site_mass_nonneg (q : ℝ)⁻¹ F, sq_nonneg c]
  · rw [site_grad_smul]
    have h1 : latGrad F ≤ B * k ^ 2 := h.cut_grad
    nlinarith [mul_le_mul hc2 h1 (site_grad_nonneg F) (by norm_num)]
  · set R : Site N → ℝ := fun x => latLap (q : ℝ)⁻¹ F x - χ x * latLap (q : ℝ)⁻¹ φ x with hR
    have hpt : ∀ x, latLap (q : ℝ)⁻¹ (fun x => c * F x) x + (wellPot q V' x - u) * (c * F x) =
        c * (R x + (a + s) * F x) := by
      intro x
      rw [site_lap_smul]
      by_cases hx : torusDist x z ≤ q
      · have h1 : latLap (q : ℝ)⁻¹ φ x + (wellPot q V x + wellTrap (k ^ (0.04 : ℝ)) q z x) * φ x =
            a * φ x := h.ground.eqn x hx
        have h2 : wellPot q V' x - u = wellPot q V x + wellTrap (k ^ (0.04 : ℝ)) q z x + s := by
          simp only [V', wellPot, Pi.add_apply, wellShift, ite_eq_left hx]
          field_simp
          ring
        rw [h2]
        simp only [hR, hF]
        linear_combination c * χ x * h1
      · have hx' : q < torusDist x z := by omega
        have e1 : F x = 0 := by simp only [hF, hsupp x hx', mul_zero]
        have e2 : χ x = 0 := h.cut_zero x (by omega)
        simp only [hR, e1, e2]
        ring
    have hR1 : latMass (q : ℝ)⁻¹ R ≤ Real.exp (-k ^ (0.03 : ℝ)) := h.comm
    have hs2 : (a + s) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs (a + s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have h5 : latMass (q : ℝ)⁻¹ (fun x => R x + (a + s) * F x) ≤
        2 * latMass (q : ℝ)⁻¹ R + 2 * ε ^ 2 * latMass (q : ℝ)⁻¹ F := by
      have e : 2 * latMass (q : ℝ)⁻¹ R + 2 * ε ^ 2 * latMass (q : ℝ)⁻¹ F =
          ((q : ℝ)⁻¹) ^ 2 * ∑ x, (2 * R x ^ 2 + 2 * ε ^ 2 * F x ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, latMass, latMass]
        ring
      rw [e, latMass]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg (F x))
      nlinarith [sq_nonneg (R x - (a + s) * F x)]
    simp only [hpt]
    rw [site_mass_smul]
    have h7 : latMass (q : ℝ)⁻¹ (fun x => R x + (a + s) * F x) ≤
        2 * (ε ^ 2 + Real.exp (-k ^ (0.03 : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_left hmass (sq_nonneg ε)]
    have h8 : 0 ≤ ε ^ 2 + Real.exp (-k ^ (0.03 : ℝ)) := by positivity
    nlinarith [mul_le_mul hc2 h7 (site_mass_nonneg _ _) (by norm_num)]

/-- The pairs of a field and a tuning variable with a trial state at which the tuned energy is at
most `ε` form a closed set. -/
theorem trial_isClosed (C B k ε : ℝ) {q : ℕ} (hq : 1 ≤ q) (z : Site N) :
    IsClosed {p : (Site N → ℝ) × ℝ | ∃ a φ χ, IsTrial C B k q z p.1 a φ χ ∧ 1 / 2 ≤ |φ 0| ∧
      |a + p.2| ≤ ε} := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  let K : Set (ℝ × (Site N → ℝ) × (Site N → ℝ)) := Set.Icc (-C) C ×ˢ
    ((Set.univ.pi fun _ : Site N => Set.Icc (-h⁻¹) h⁻¹) ×ˢ
      (Set.univ.pi fun _ : Site N => Set.Icc (0 : ℝ) 1))
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  let S : Set ((ℝ × (Site N → ℝ) × (Site N → ℝ)) × ((Site N → ℝ) × ℝ)) :=
    {p | IsTrial C B k q z p.2.1 p.1.1 p.1.2.1 p.1.2.2 ∧ 1 / 2 ≤ |p.1.2.1 0| ∧ |p.1.1 + p.2.2| ≤ ε}
  have hS : IsClosed S := by
    have hS' : S = {p | (∀ x ∉ ballSq z q, p.1.2.1 x = 0) ∧ latMass h p.1.2.1 = 1 ∧
        (∀ x ∈ ballSq z q, latLap h p.1.2.1 x +
          (wellPot q p.2.1 x + wellTrap (k ^ (0.04 : ℝ)) q z x) * p.1.2.1 x =
            p.1.1 * p.1.2.1 x) ∧
        (∀ f, SuppIn (ballSq z q) f → p.1.1 * latMass h f ≤
          potForm h (fun x => wellPot q p.2.1 x + wellTrap (k ^ (0.04 : ℝ)) q z x) f) ∧
        |p.1.1| ≤ C ∧ latGrad p.1.2.1 ≤ B * k ^ 2 ∧ (∀ x, p.1.2.1 x ^ 2 ≤ B * k ^ 3) ∧
        (∀ x, 0 ≤ p.1.2.2 x) ∧ (∀ x, p.1.2.2 x ≤ 1) ∧
        (∀ x, 100 * torusDist x z ≤ 56 * q → p.1.2.2 x = 1) ∧
        (∀ x, 80 * q ≤ 100 * torusDist x z → p.1.2.2 x = 0) ∧
        latGrad (fun x => p.1.2.2 x * p.1.2.1 x) ≤ B * k ^ 2 ∧
        latMass h (fun x => latLap h (fun y => p.1.2.2 y * p.1.2.1 y) x -
          p.1.2.2 x * latLap h p.1.2.1 x) ≤ Real.exp (-k ^ (0.03 : ℝ)) ∧
        1 / 2 ≤ |p.1.2.1 0| ∧ |p.1.1 + p.2.2| ≤ ε} := by
      ext p
      constructor
      · rintro ⟨⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8, a9, a10, a11, a12⟩, a13, a14⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, fun x => (a8 x).1, fun x => (a8 x).2, a9, a10, a11,
          a12, a13, a14⟩
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7, b8, a8, a9, a10, a11, a12, a13, a14⟩
        exact ⟨⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, fun x => ⟨b8 x, a8 x⟩, a9, a10, a11, a12⟩, a13, a14⟩
    rw [hS']
    simp only [Set.ofPred_and, Set.ofPred_forall]
    unfold potForm latPair latMass latGrad latLap wellPot
    refine (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ ?_).inter
      ((isClosed_eq ?_ ?_).inter
      ((isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ ?_).inter
      ((isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le ?_ ?_).inter
      ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun x => isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun x => isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun x => isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ ?_).inter
      ((isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ ?_).inter
      ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter
      ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)))))))))))))) <;> fun_prop
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf : Continuous fun p : K × ((Site N → ℝ) × ℝ) =>
      ((p.1 : ℝ × (Site N → ℝ) × (Site N → ℝ)), p.2) := by fun_prop
  have hcl := isClosedMap_snd_of_compactSpace (X := K) (Y := (Site N → ℝ) × ℝ) _ (hS.preimage hf)
  convert hcl using 1
  ext p
  constructor
  · rintro ⟨a, φ, χ, h1, h2, h3⟩
    refine ⟨(⟨(a, φ, χ), abs_le.1 h1.level, fun x _ => ?_, fun x _ => h1.cut x⟩, p),
      ⟨h1, h2, h3⟩, rfl⟩
    refine abs_le.1 (abs_le_of_sq_le_sq ?_ (by positivity))
    have h4 : φ x ^ 2 ≤ ∑ y, φ y ^ 2 :=
      Finset.single_le_sum (f := fun y => φ y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have h5 : h ^ 2 * φ x ^ 2 ≤ 1 :=
      h1.ground.norm ▸ mul_le_mul_of_nonneg_left h4 (by positivity)
    rwa [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]
  · rintro ⟨⟨⟨⟨a, φ, χ⟩, _⟩, p'⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨a, φ, χ, h1, h2, h3⟩

/-! ### The sizes and the trial state -/

/-- The mesh: `log q ≤ 1 + A k`, and `q ≥ e^{Ak}`. -/
private theorem site_mesh {A k : ℝ} (hA : 0 < A) (hk : 1 ≤ k) :
    1 ≤ meshInv A k ∧ Real.exp (A * k) ≤ meshInv A k ∧
      Real.log (meshInv A k) ≤ 1 + A * k ∧ 0 ≤ Real.log (meshInv A k) := by
  have h1 : 1 ≤ meshInv A k := Nat.ceil_pos.2 (Real.exp_pos _)
  have h1' : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast h1
  have h2 : Real.exp (A * k) ≤ meshInv A k := Nat.le_ceil _
  have h3 : (meshInv A k : ℝ) < Real.exp (A * k) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h4 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
  refine ⟨h1, h2, ?_, Real.log_nonneg h1'⟩
  rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
  have := Real.add_one_le_exp (1 : ℝ)
  nlinarith

open Filter in
/-- The sizes of §60.2 [ss:well:2] for large `k`: the mesh against the trap, the trap against the
form bound, and the exponentially small factors against powers of `k`. -/
private theorem site_large {A : ℝ} (hA : 0 < A) (C C₆ : ℝ) : ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    1 ≤ k ∧ (100 : ℝ) ≤ meshInv A k ∧ 1 ≤ k ^ (0.04 : ℝ) ∧ k ^ (0.04 : ℝ) ≤ meshInv A k ∧
      16 * C ≤ (k ^ (0.04 : ℝ)) ^ 2 ∧ 2 * Real.exp (-(k ^ (0.04 : ℝ) / 10)) ≤ 1 / 4 ∧
      C₆ * k ^ 2 * Real.exp (-(k ^ (0.04 : ℝ) / 10)) ≤ Real.exp (-k ^ (0.03 : ℝ)) := by
  have ht : Tendsto (fun k : ℝ => k ^ (0.01 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h200 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 200).const_mul |C₆|
  rw [mul_zero] at h200
  have hy := ht.eventually ((h200.eventually (Iic_mem_nhds one_pos)).and
    (eventually_ge_atTop (max 30 (16 * |C|))))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hy.and
    (eventually_ge_atTop (max 1 (max (100 / A) (2 / A ^ 2)))))
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk₀ k hk
  have hk1 : 1 ≤ k := (le_max_left _ _).trans h3
  have hk2 : 100 / A ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans h3)
  have hk3 : 2 / A ^ 2 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans h3)
  have hk0 : 0 ≤ k := by linarith
  set y := k ^ (0.01 : ℝ) with hydef
  have hy30 : 30 ≤ y := (le_max_left _ _).trans h2
  have hyC : 16 * |C| ≤ y := (le_max_right _ _).trans h2
  have e4 : k ^ (0.04 : ℝ) = y ^ 4 := by
    rw [hydef, ← Real.rpow_mul_natCast hk0]
    norm_num
  have e3 : k ^ (0.03 : ℝ) = y ^ 3 := by
    rw [hydef, ← Real.rpow_mul_natCast hk0]
    norm_num
  have e1 : k = y ^ 100 := by
    rw [hydef, ← Real.rpow_mul_natCast hk0]
    norm_num
  have hy1 : 1 ≤ y := by linarith
  have hy4 : y ≤ y ^ 4 := le_self_pow₀ hy1 (by norm_num)
  obtain ⟨-, hq, -, -⟩ := site_mesh hA hk1
  have hAk : 100 ≤ A * k := by
    rw [div_le_iff₀ hA] at hk2
    linarith
  have hkq : k ≤ meshInv A k := by
    refine le_trans ?_ hq
    have h4 := Real.quadratic_le_exp_of_nonneg (x := A * k) (by linarith)
    rw [div_le_iff₀ (by positivity)] at hk3
    nlinarith
  rw [e4, e3]
  refine ⟨hk1, ?_, hy1.trans hy4, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hq
    linarith [Real.add_one_le_exp (A * k)]
  · refine le_trans ?_ hkq
    conv_rhs => rw [e1]
    exact pow_le_pow_right₀ hy1 (by norm_num)
  · have h5 : y ^ 4 ≤ (y ^ 4) ^ 2 := le_self_pow₀ (hy1.trans hy4) (by norm_num)
    linarith [le_abs_self C]
  · have h6 : 30 * 30 ^ 3 ≤ y ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hy30 4
      linarith
    have h7 : Real.exp (-(y ^ 4 / 10)) ≤ Real.exp (-7) := Real.exp_le_exp.2 (by linarith)
    have h8 : Real.exp (-7) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (7 : ℝ)])
    linarith
  · have h9 : 2 * y ^ 3 ≤ y ^ 4 / 10 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ y) 3]
    have h10 : y ≤ y ^ 3 := le_self_pow₀ hy1 (by norm_num)
    have h11 : Real.exp (-(y ^ 4 / 10)) ≤ Real.exp (-y) * Real.exp (-y ^ 3) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h12 : k ^ 2 = y ^ 200 := by
      rw [e1, ← pow_mul]
    rw [h12]
    calc C₆ * y ^ 200 * Real.exp (-(y ^ 4 / 10))
        ≤ |C₆| * y ^ 200 * (Real.exp (-y) * Real.exp (-y ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) h11
            (Real.exp_pos _).le (by positivity)
      _ = |C₆| * (y ^ 200 * Real.exp (-y)) * Real.exp (-y ^ 3) := by ring
      _ ≤ 1 * Real.exp (-y ^ 3) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-y ^ 3) := one_mul _

/-- The mass of the trapped ground state beyond the distance `0.45`, §60.2 [ss:well:2]. -/
private theorem site_decay {C m a : ℝ} {q : ℕ} {z : Site N} {V φ : Site N → ℝ} (hq : 1 ≤ q)
    (hm : 0 < m) (hmq : m ≤ q) (hC : 16 * C ≤ m ^ 2) (hW : IsWell C q z V)
    (hφ : IsGround (q : ℝ)⁻¹ (ballSq z q) (fun x => wellPot q V x + wellTrap m q z x) a φ) :
    latMass (q : ℝ)⁻¹ (fun x => if 9 * q < 20 * torusDist x z then φ x else 0) ≤
      2 * Real.exp (-(m / 10)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  set ρ : Site N → ℝ := fun x => max (h * torusDist x z - 1 / 4) 0 with hρ
  have hstep : ∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)), |ρ (x + e) - ρ x| ≤ h := by
    intro x e he
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    obtain ⟨h1, h2⟩ := site_dist_step x z he
    have h1' : (torusDist (x + e) z : ℝ) ≤ torusDist x z + 1 := by exact_mod_cast h1
    have h2' : (torusDist x z : ℝ) ≤ torusDist (x + e) z + 1 := by exact_mod_cast h2
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hh0]
    exact mul_le_of_le_one_right hh0.le (abs_le.2 ⟨by linarith, by linarith⟩)
  have h1 := trap_decay (h := h) (m := m) (a := a) (b := C) (I := {x | 4 * torusDist x z ≤ q})
    (P := wellPot q V) (ρ := ρ) hh0 hm (by rwa [hh, ← div_eq_mul_inv, div_le_one hq0]) hC hφ.supp
    hW.1 (abs_le.1 (hW.level hq hφ)).2 (fun x hx => hφ.eqn x hx) (fun x => le_max_right _ _)
    (fun x hx => ?_) fun x => ⟨hstep x _ (by simp), hstep x _ (by simp)⟩
  · rw [hφ.norm, mul_one] at h1
    have h2 : Real.exp (m / 10) * latMass h (fun x => if 9 * q < 20 * torusDist x z then φ x
        else 0) ≤ latMass h fun x => Real.exp (m * ρ x / 4) * φ x := by
      unfold latMass
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
      beta_reduce
      split_ifs with hx
      · rw [mul_pow, ← Real.exp_natCast_mul]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        have h3 : (9 * q : ℝ) < 20 * torusDist x z := by exact_mod_cast hx
        have h4 : 9 / 20 < h * torusDist x z := by
          rw [hh, inv_mul_eq_div, lt_div_iff₀ hq0]
          linarith
        have h5 : 1 / 5 ≤ ρ x := le_max_of_le_left (by linarith)
        push_cast
        nlinarith
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h2.trans h1
  · have h3 : (4 * torusDist x z : ℝ) ≤ q := by exact_mod_cast hx
    refine max_eq_right ?_
    have h4 : h * torusDist x z ≤ 1 / 4 := by
      rw [hh, inv_mul_eq_div, div_le_iff₀ hq0]
      linarith
    linarith

/-- The area on which the state is at least `1/2`, §60.2 [ss:well:2]. -/
private theorem site_area {q : ℕ} {z : Site N} {φ : Site N → ℝ} {t : ℝ} (hq : 100 ≤ q)
    (h1 : latMass (q : ℝ)⁻¹ φ = 1) (hsup : ∀ x, φ x ^ 2 ≤ t)
    (hout : latMass (q : ℝ)⁻¹ (fun x => if 9 * q < 20 * torusDist x z then φ x else 0) ≤ 1 / 4) :
    1 / 2 ≤ t * (((q : ℝ)⁻¹) ^ 2 *
      ({x | 20 * torusDist x z ≤ 9 * q ∧ 1 / 2 ≤ |φ x|} : Set (Site N)).ncard) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ht : 0 ≤ t := (sq_nonneg _).trans (hsup 0)
  set G := Finset.univ.filter fun x : Site N => 20 * torusDist x z ≤ 9 * q ∧ 1 / 2 ≤ |φ x| with hG
  set T := Finset.univ.filter fun x : Site N => 20 * torusDist x z ≤ 9 * q with hT
  have hGc : ({x | 20 * torusDist x z ≤ 9 * q ∧ 1 / 2 ≤ |φ x|} : Set (Site N)).ncard = G.card := by
    rw [← Set.ncard_coe_finset]
    simp [hG]
  have hTc : (T.card : ℝ) ≤ (91 / 100 * q) ^ 2 := by
    have h2 : T.card ≤ (2 * (9 * q / 20) + 1) ^ 2 := by
      refine (Finset.card_le_card fun x hx => ?_).trans (site_ball_card z (9 * q / 20))
      have := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have h3 : (T.card : ℝ) ≤ (2 * ((9 * q / 20 : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast h2
    refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h4 : (100 : ℝ) ≤ q := by exact_mod_cast hq
    have h5 : ((9 * q / 20 : ℕ) : ℝ) ≤ 9 * q / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (9 * q) 20
    linarith
  have hpt : ∀ x, φ x ^ 2 ≤ (if 9 * q < 20 * torusDist x z then φ x else 0) ^ 2 +
      ((if x ∈ T then 1 / 4 else 0) + if x ∈ G then t else 0) := by
    intro x
    by_cases hx : 9 * q < 20 * torusDist x z
    · rw [ite_eq_left hx]
      refine le_add_of_nonneg_right (add_nonneg ?_ ?_) <;> split_ifs <;> linarith
    · have hxT : x ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      rw [ite_eq_right hx, ite_eq_left hxT]
      by_cases hx2 : 1 / 2 ≤ |φ x|
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hx2⟩)]
        linarith [hsup x]
      · have h6 : φ x ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hx2).le 2
        have h7 : 0 ≤ if x ∈ G then t else 0 := by split_ifs <;> linarith
        linarith
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x)
    (sq_nonneg (q : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_add, mul_add] at hsum
  have h8 : ((q : ℝ)⁻¹) ^ 2 * ∑ x, φ x ^ 2 = 1 := h1
  have h9 : ((q : ℝ)⁻¹) ^ 2 *
      ∑ x, (if 9 * q < 20 * torusDist x z then φ x else 0) ^ 2 ≤ 1 / 4 := hout
  have h10 : ((q : ℝ)⁻¹) ^ 2 * (T.card * (1 / 4)) ≤ 1 / 4 := by
    have h11 : ((q : ℝ)⁻¹) ^ 2 * ((91 / 100 * q) ^ 2 * (1 / 4)) = (91 / 100) ^ 2 * (1 / 4) := by
      field_simp
    have h12 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTc
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) (sq_nonneg (q : ℝ)⁻¹)
    rw [h11] at h12
    linarith
  rw [hGc]
  linarith

/-- The cutoffs of §60.2 [ss:well:2]: `χ` is one up to the distance `0.56` and zero from `0.8` on;
`θ` is zero up to `0.46` and one from `0.55` on. Every bond on which `χ` changes lies where `θ` is
one, and every bond on which `θ` changes lies beyond the distance `0.45`. -/
private theorem site_cutoffs : ∃ L : ℝ, 0 < L ∧ ∀ (N : ℕ) [NeZero N] (q : ℕ) (z : Site N),
    100 ≤ q → 4 * q ≤ N → ∃ χ θ : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, 100 * torusDist x z ≤ 56 * q → χ x = 1) ∧
      (∀ x, 80 * q ≤ 100 * torusDist x z → χ x = 0) ∧
      (∀ x, |latLap (q : ℝ)⁻¹ χ x| ≤ L) ∧
      (∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)), |χ (x + e) - χ x| ≤ L * (q : ℝ)⁻¹ ∧
        (χ (x + e) ≠ χ x → θ x = 1 ∧ θ (x + e) = 1)) ∧
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x, θ x ≠ 0 → 9 * q < 20 * torusDist x z) ∧
      ∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)), |θ (x + e) - θ x| ≤ L * (q : ℝ)⁻¹ ∧
        (θ (x + e) ≠ θ x → 9 * q < 20 * torusDist x z ∧ 9 * q < 20 * torusDist (x + e) z) := by
  obtain ⟨C, hC, hcut⟩ := exists_cutoff
  refine ⟨18 * C, by positivity, fun N _ q z hq hN => ?_⟩
  have hq100 : (100 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqN : (4 * q : ℝ) ≤ N := by exact_mod_cast hN
  set h : ℝ := (q : ℝ)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  have hh100 : h ≤ 1 / 100 := by
    rw [hh, one_div]
    exact inv_anti₀ (by norm_num) hq100
  have hhN : 4 ≤ h * N := by
    rw [hh, inv_mul_eq_div, le_div_iff₀ hq0]
    exact hqN
  have hL : ∀ w : ℝ, 1 / 18 ≤ w → C / w ≤ 18 * C := fun w hw => by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨χ, χ01, χone, χzero, χ1, χ2⟩ := hcut N h 0.56 0.8 z hh0 (by norm_num) (by linarith)
    (by linarith)
  obtain ⟨θ₀, t01, tone, tzero, t1, -⟩ := hcut N h 0.46 0.55 z hh0 (by norm_num) (by linarith)
    (by linarith)
  have hdist : ∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)),
      h * torusDist (x + e) z ≤ h * torusDist x z + 1 / 100 ∧
        h * torusDist x z ≤ h * torusDist (x + e) z + 1 / 100 := by
    intro x e he
    obtain ⟨h1, h2⟩ := site_dist_step x z he
    have h1' : (torusDist (x + e) z : ℝ) ≤ torusDist x z + 1 := by exact_mod_cast h1
    have h2' : (torusDist x z : ℝ) ≤ torusDist (x + e) z + 1 := by exact_mod_cast h2
    have h3 := mul_le_mul_of_nonneg_left h1' hh0.le
    have h4 := mul_le_mul_of_nonneg_left h2' hh0.le
    constructor <;> linarith
  have hZ : ∀ x, 0.45 < h * torusDist x z → 9 * q < 20 * torusDist x z := by
    intro x hx
    rw [hh, inv_mul_eq_div, lt_div_iff₀ hq0] at hx
    have : (9 * q : ℝ) < 20 * torusDist x z := by linarith
    exact_mod_cast this
  have hθ0 : ∀ x, 1 - θ₀ x ≠ 0 → 0.46 < h * torusDist x z := fun x hx => by
    by_contra h1
    exact hx (by rw [tone x (not_lt.1 h1), sub_self])
  have hθ1 : ∀ x, 0.55 ≤ h * torusDist x z → 1 - θ₀ x = 1 := fun x hx => by
    rw [tzero x hx, sub_zero]
  refine ⟨χ, fun x => 1 - θ₀ x, χ01, fun x hx => χone x ?_, fun x hx => χzero x ?_,
    fun x => (χ2 x).trans (hL _ (by norm_num)), fun x e he => ⟨(χ1 x e he).trans
      (mul_le_mul_of_nonneg_right (hL _ (by norm_num)) hh0.le), fun hne => ?_⟩,
    fun x => ⟨sub_nonneg.2 (t01 x).2, sub_le_self _ (t01 x).1⟩,
    fun x hx => hZ x (by linarith [hθ0 x hx]), fun x e he => ⟨?_, fun hne => ?_⟩⟩
  · have h1 : (100 * torusDist x z : ℝ) ≤ 56 * q := by exact_mod_cast hx
    rw [hh, inv_mul_eq_div, div_le_iff₀ hq0]
    linarith
  · have h1 : (80 * q : ℝ) ≤ 100 * torusDist x z := by exact_mod_cast hx
    rw [hh, inv_mul_eq_div, le_div_iff₀ hq0]
    linarith
  · obtain ⟨d1, d2⟩ := hdist x e he
    have h2 : 0.56 < h * torusDist x z ∨ 0.56 < h * torusDist (x + e) z := by
      by_contra h3
      rw [not_or, not_lt, not_lt] at h3
      exact hne ((χone _ h3.2).trans (χone _ h3.1).symm)
    exact ⟨hθ1 x (by rcases h2 with h2 | h2 <;> linarith),
      hθ1 (x + e) (by rcases h2 with h2 | h2 <;> linarith)⟩
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (t1 x e he).trans (mul_le_mul_of_nonneg_right (hL _ (by norm_num)) hh0.le)
  · obtain ⟨d1, d2⟩ := hdist x e he
    have h2 : 0.46 < h * torusDist x z ∨ 0.46 < h * torusDist (x + e) z := by
      by_contra h3
      rw [not_or] at h3
      exact hne ((not_not.1 (mt (hθ0 _) h3.2)).trans (not_not.1 (mt (hθ0 _) h3.1)).symm)
    exact ⟨hZ x (by rcases h2 with h2 | h2 <;> linarith),
      hZ (x + e) (by rcases h2 with h2 | h2 <;> linarith)⟩

/-- The estimates of §60.2 [ss:well:2] on the well event and on the bound (60.1) [disp:well:1] with
`ε = 1/2`, together with the lower bound of the area on which the state is at least `1/2`. -/
theorem trial_estimates (C : ℝ) (hC : 1 ≤ C) : ∀ A S : ℝ, 0 < A → 0 < S → ∃ B k₀ : ℝ, 0 < B ∧
    ∀ (k : ℝ) (N : ℕ) [NeZero N] (z : Site N) (V : Site N → ℝ), k₀ ≤ k →
    4 * meshInv A k ≤ N → IsWell C (meshInv A k) z V →
    (∀ f, SuppIn (ballSq z (meshInv A k)) f →
      |latPair (meshInv A k : ℝ)⁻¹ f fun x => wellPot (meshInv A k) V x * f x| ≤
        latGrad f / 2 + S * k ^ 2 * latMass (meshInv A k : ℝ)⁻¹ f) →
    ∃ a φ χ, IsTrial C B k (meshInv A k) z V a φ χ ∧
      (B * k ^ 3)⁻¹ ≤ ((meshInv A k : ℝ)⁻¹) ^ 2 *
        ({x | 20 * torusDist x z ≤ 9 * meshInv A k ∧ 1 / 2 ≤ |φ x|} : Set (Site N)).ncard := by
  intro A S hA hS
  obtain ⟨C₂, hC₂, hsup⟩ := sup_le_side
  obtain ⟨L, hL, hcut⟩ := site_cutoffs
  set B₀ : ℝ := C₂ * (A + 2) * (2 * (S + C) + 1) with hB₀
  have hB₀0 : 0 < B₀ := by positivity
  set B₁ : ℝ := 2 * (S + C) + 4 * L ^ 2 with hB₁
  set C₆ : ℝ := 2 * (2 * L ^ 2 + 16 * L ^ 2 * (2 * (S + C) + 4 * L ^ 2)) with hC₆
  obtain ⟨k₀, hk₀⟩ := site_large hA C C₆
  refine ⟨2 * B₀ + B₁, k₀, by positivity, ?_⟩
  intro k N _ z V hk hN hW hP
  obtain ⟨hk1, hq100, hm1, hmq, hmC, hδ1, hδ2⟩ := hk₀ k hk
  obtain ⟨hq, -, hlog, hlog0⟩ := site_mesh hA hk1
  set q := meshInv A k with hqdef
  set m := k ^ (0.04 : ℝ) with hmdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqN : (4 * q : ℝ) ≤ N := by exact_mod_cast hN
  set h : ℝ := (q : ℝ)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  have hh100 : h ≤ 1 / 100 := by
    rw [hh, one_div]
    exact inv_anti₀ (by norm_num) hq100
  have hhq : h * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hhN : 4 ≤ h * N := by
    have := mul_le_mul_of_nonneg_left hqN hh0.le
    linarith
  have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk1
  -- the ground state
  obtain ⟨a, φ, hφ⟩ := exists_ground hh0 (D := ballSq z q)
    ⟨z, by simp [ballSq, torusDist, cyclicDist]⟩ fun x => wellPot q V x + wellTrap m q z x
  have ha : |a| ≤ C := hW.level hq hφ
  have hT0 : ∀ x, 0 ≤ wellTrap m q z x := fun x => by
    unfold wellTrap
    split_ifs <;> positivity
  have hSa : S * k ^ 2 + |a| ≤ (S + C) * k ^ 2 := by nlinarith
  have hSk : 0 ≤ S * k ^ 2 := by positivity
  -- cutoffs with no restriction
  have hgrad : ∀ (θ : Site N → ℝ) (L : ℝ), 0 ≤ L → (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) →
      (∀ x, ∀ e ∈ ({(1, 0), (0, 1)} : Set (Site N)), |θ (x + e) - θ x| ≤ L * h) →
      latGrad (fun x => θ x * φ x) ≤ (2 * (S + C) + 4 * L ^ 2) * k ^ 2 := by
    intro θ L hL hθ hθL
    have h1 := cutoff_gradient (Z := Set.univ) hh0 hSk hL hφ.supp hP hT0 hφ.eqn hθ
      (fun x _ => Set.mem_univ x) fun x e he =>
        ⟨hθL x e he, fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
    simp only [Set.mem_univ, ite_true] at h1
    rw [hφ.norm, mul_one] at h1
    nlinarith [sq_nonneg L]
  have hgφ : latGrad φ ≤ 2 * (S + C) * k ^ 2 := by
    have h1 := hgrad (fun _ => 1) 0 le_rfl (fun _ => ⟨zero_le_one, le_rfl⟩) fun x e _ => by simp
    simpa using h1
  have hsupφ : ∀ x, φ x ^ 2 ≤ B₀ * k ^ 3 := by
    intro x
    have h1 := hsup N q h hq (by omega) hh0 φ x
    rw [hhq, one_pow, inv_one, one_mul, hφ.norm] at h1
    have h2 : 1 + Real.log q ≤ (A + 2) * k := by nlinarith
    have h3 : latGrad φ + 1 ≤ (2 * (S + C) + 1) * k ^ 2 := by linarith
    refine h1.trans ?_
    calc C₂ * (1 + Real.log q) * (latGrad φ + 1)
        ≤ C₂ * ((A + 2) * k) * ((2 * (S + C) + 1) * k ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hC₂.le) h3
            (by linarith [site_grad_nonneg φ]) (by positivity)
      _ = B₀ * k ^ 3 := by rw [hB₀]; ring
  -- the mass beyond the distance 0.45
  set δ := latMass h (fun x => if 9 * q < 20 * torusDist x z then φ x else 0) with hδ
  have hδ0 : 0 ≤ δ := site_mass_nonneg _ _
  have hδe : δ ≤ 2 * Real.exp (-(m / 10)) := site_decay hq (by linarith) hmq hmC hW hφ
  -- the two cutoffs
  obtain ⟨χ, θ, χ01, χone, χzero, χ2, χ1, hθ01, hθ0, hθ1⟩ := hcut N q z (by exact_mod_cast hq100) hN
  have hθgrad : latGrad (fun x => θ x * φ x) ≤ (2 * (S + C) + 4 * L ^ 2) * k ^ 2 * δ := by
    have h1 := cutoff_gradient (Z := {x | 9 * q < 20 * torusDist x z}) hh0 hSk hL.le
      hφ.supp hP hT0 hφ.eqn hθ01 hθ0 hθ1
    simp only [Set.mem_ofPred_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
    nlinarith [sq_nonneg L]
  have hθmass : latMass h (fun x => θ x * φ x) ≤ δ := by
    refine site_mass_mono fun x => ?_
    split_ifs with hx
    · rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hθ01 x).1 (hθ01 x).2)
    · have h1 : θ x = 0 := by
        by_contra h2
        exact hx (hθ0 x h2)
      rw [h1, zero_mul]
  -- the commutator
  have hcomm : latMass h (fun x => latLap h (fun y => χ y * φ y) x - χ x * latLap h φ x) ≤
      Real.exp (-k ^ (0.03 : ℝ)) := by
    have h1 := commutator_le (φ := φ) hh0 hL.le hL.le χ2 χ1
    refine h1.trans (le_trans ?_ hδ2)
    have h3 : 2 * L ^ 2 * latMass h (fun x => θ x * φ x) ≤ 2 * L ^ 2 * (k ^ 2 * δ) :=
      mul_le_mul_of_nonneg_left (hθmass.trans (le_mul_of_one_le_left hδ0 hk2)) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hθgrad (by positivity : 0 ≤ 16 * L ^ 2)
    have h5 : 0 ≤ C₆ / 2 * k ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left hδe h5
    have h7 : 2 * L ^ 2 * (k ^ 2 * δ) +
        16 * L ^ 2 * ((2 * (S + C) + 4 * L ^ 2) * k ^ 2 * δ) = C₆ / 2 * k ^ 2 * δ := by
      rw [hC₆]
      ring
    linarith
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hle : ∀ t b : ℝ, 0 ≤ t → b ≤ 2 * B₀ + B₁ → b * t ≤ (2 * B₀ + B₁) * t :=
    fun t b ht hb => mul_le_mul_of_nonneg_right hb ht
  refine ⟨a, φ, χ, ⟨hφ, ha, ?_, ?_, χ01, χone, χzero, ?_, hcomm⟩, ?_⟩
  · exact hgφ.trans (hle _ _ (sq_nonneg k) (by nlinarith [sq_nonneg L]))
  · exact fun x => (hsupφ x).trans (hle _ _ (by positivity) (by linarith))
  · exact (hgrad χ L hL.le χ01 fun x e he => (χ1 x e he).1).trans
      (hle _ _ (sq_nonneg k) (by linarith))
  · have h1 := site_area (z := z) (by exact_mod_cast hq100) hφ.norm hsupφ (hδe.trans hδ1)
    have hk3 : 0 < k ^ 3 := by positivity
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    set G := h ^ 2 * (({x | 20 * torusDist x z ≤ 9 * q ∧ 1 / 2 ≤ |φ x|} : Set (Site N)).ncard : ℝ)
      with hG
    have hG0 : 0 ≤ G := by positivity
    have h2 := mul_nonneg (mul_nonneg hB₁0 hk3.le) hG0
    linarith

/-! ### The site -/

/-- The two premises of `trial_estimates`, the well event and the bound (60.1) [disp:well:1] with
`ε = 1/2` on the square of radius one, hold together with probability at least `3/4`. -/
theorem site_premises : ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 < A → ∃ S : ℝ, 0 < S ∧
    ∀ (k : ℝ) (N : ℕ) [NeZero N] (z : Site N), 1 ≤ k → 4 * meshInv A k ≤ N →
      stdGauss (Site N) {V | ¬ (IsWell C (meshInv A k) z V ∧
        ∀ f, SuppIn (ballSq z (meshInv A k)) f →
          |latPair (meshInv A k : ℝ)⁻¹ f fun x => wellPot (meshInv A k) V x * f x| ≤
            latGrad f / 2 + S * k ^ 2 * latMass (meshInv A k : ℝ)⁻¹ f)} ≤
        ENNReal.ofReal (1 / 4) := by
  obtain ⟨C, hC, hW⟩ := isWell_prob
  obtain ⟨C₁, hC₁, hF⟩ := crude_form
  refine ⟨C, hC, fun A hA => ⟨C₁ * (2 * (A + 7) ^ 2 + (A + 7)) + (A + 1), by positivity, ?_⟩⟩
  intro k N _ z hk hN
  obtain ⟨hq, -, hlogq, hlogq0⟩ := site_mesh hA hk
  set q := meshInv A k with hqdef
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := hW q N z hq (by omega)
  have h2 := hF N (z - ((q : ZMod N), (q : ZMod N))) (2 * q + 1) (q : ℝ)⁻¹ 3
    (by omega) (by omega) (by positivity) (by norm_num)
  have e : noiseLaw N = stdGauss (Site N) := by rw [noiseLaw, stdGauss]
  rw [e] at h1
  have hexp3 : Real.exp (-3) ≤ 3 / 20 := by
    have h3 : (20 / 3 : ℝ) ≤ Real.exp 3 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 3) (by norm_num)
      linarith
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  have h3 : ENNReal.ofReal (1 / 10) + ENNReal.ofReal (Real.exp (-3)) ≤ ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num) (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans (measure_mono fun V hV => ?_)
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans h3))
  by_contra hV'
  rw [Set.mem_union, not_or] at hV'
  obtain ⟨hV1, hV2⟩ := hV'
  refine hV ⟨not_not.1 hV1, fun f hf => ?_⟩
  have h7 := not_not.1 hV2 f (1 / 2) (fun x hx => hf x fun h => hx (site_ball_sub q z h))
    (by norm_num)
  have hk2 : k ≤ k ^ 2 := le_self_pow₀ hk two_ne_zero
  have hlogm : Real.log ((2 * q + 1 : ℕ) : ℝ) ≤ 2 + (1 + A * k) := by
    have h5 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h6 : (q : ℝ) ≤ Real.exp (1 + A * k) := by
      rw [← Real.log_le_iff_le_exp (by linarith)]
      exact hlogq
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    push_cast
    nlinarith
  have hlogm0 : 0 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hc0 : 0 ≤ Real.log q / (2 * Real.pi) := by positivity
  have hc1 : Real.log q / (2 * Real.pi) ≤ (A + 1) * k ^ 2 := by
    have hpi := Real.pi_gt_three
    refine (div_le_self hlogq0 (by linarith)).trans ?_
    nlinarith
  have h8 : latPair (q : ℝ)⁻¹ f (fun x => wellPot q V x * f x) =
      Real.log q / (2 * Real.pi) * latMass (q : ℝ)⁻¹ f -
        latPair (q : ℝ)⁻¹ f fun x => V x / (q : ℝ)⁻¹ * f x := by
    have e : ∑ x, f x * (wellPot q V x * f x) = (Real.log q / (2 * Real.pi) * ∑ x, f x ^ 2) -
        ∑ x, f x * (V x / (q : ℝ)⁻¹ * f x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_inv_eq_mul, wellPot]
      ring
    unfold latPair latMass
    rw [e]
    ring
  have hm := site_mass_nonneg (q : ℝ)⁻¹ f
  set T := 1 + Real.log ((2 * q + 1 : ℕ) : ℝ) + 3 with hT
  have hT0 : 0 ≤ T := by linarith
  have hT1 : T ≤ (A + 7) * k := by nlinarith
  have h9 : C₁ * (T ^ 2 / (1 / 2) + T / ((q : ℝ)⁻¹ * ((2 * q + 1 : ℕ) : ℝ))) ≤
      C₁ * (2 * (A + 7) ^ 2 + (A + 7)) * k ^ 2 := by
    have e1 : (1 : ℝ) ≤ (q : ℝ)⁻¹ * ((2 * q + 1 : ℕ) : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
      push_cast
      linarith
    have e2 : T / ((q : ℝ)⁻¹ * ((2 * q + 1 : ℕ) : ℝ)) ≤ T := div_le_self hT0 e1
    have e3 : T ^ 2 ≤ ((A + 7) * k) ^ 2 := pow_le_pow_left₀ hT0 hT1 2
    have e4 : (A + 7) * k ≤ (A + 7) * k ^ 2 := mul_le_mul_of_nonneg_left hk2 (by positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [div_div_eq_mul_div, div_one]
    linarith
  rw [h8]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hc0 hm)]
  have h11 := mul_le_mul_of_nonneg_right h9 hm
  have h12 := mul_le_mul_of_nonneg_right hc1 hm
  linarith

/-! ### Translations -/

private theorem site_sum_shift (w : Site N) (F : Site N → ℝ) : ∑ x, F (x + w) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight w) F

private theorem site_mass_shift (h : ℝ) (w : Site N) (f : Site N → ℝ) :
    latMass h (fun x => f (x + w)) = latMass h f := by
  unfold latMass
  rw [site_sum_shift w fun x => f x ^ 2]

omit [NeZero N] in
private theorem site_lap_shift (h : ℝ) (w : Site N) (f : Site N → ℝ) (x : Site N) :
    latLap h (fun y => f (y + w)) x = latLap h f (x + w) := by
  unfold latLap
  simp only [add_right_comm _ _ w, sub_add_eq_add_sub]

private theorem site_grad_shift (w : Site N) (f : Site N → ℝ) :
    latGrad (fun x => f (x + w)) = latGrad f := by
  unfold latGrad
  rw [← site_sum_shift w fun x => (f (x + (1, 0)) - f x) ^ 2 + (f (x + (0, 1)) - f x) ^ 2]
  simp only [add_right_comm _ _ w]

private theorem site_form_shift (h : ℝ) (w : Site N) (P f : Site N → ℝ) :
    potForm h (fun x => P (x + w)) (fun x => f (x + w)) = potForm h P f := by
  unfold potForm latPair
  simp only [site_lap_shift]
  rw [site_sum_shift w fun x => f x * (latLap h f x + P x * f x)]

/-- The trial state of the translated field, §60.2 [ss:well:2]. -/
private theorem site_trial_shift {C B k a : ℝ} {q : ℕ} {z : Site N} {V φ χ : Site N → ℝ}
    (H : IsTrial C B k q z V a φ χ) (w : Site N) :
    IsTrial C B k q (z - w) (fun x => V (x + w)) a (fun x => φ (x + w)) fun x => χ (x + w) := by
  have hd : ∀ x, torusDist (x + w) z = torusDist x (z - w) := fun x => by
    rw [← site_dist_shift w x (z - w), sub_add_cancel]
  have hP : ∀ x, wellPot q (fun x => V (x + w)) x + wellTrap (k ^ (0.04 : ℝ)) q (z - w) x =
      wellPot q V (x + w) + wellTrap (k ^ (0.04 : ℝ)) q z (x + w) := fun x => by
    simp only [wellPot, wellTrap, hd]
  have hball : ∀ x, x + w ∈ ballSq z q ↔ x ∈ ballSq (z - w) q := fun x => by
    simp only [ballSq, Set.mem_ofPred_eq, hd]
  refine ⟨⟨fun x hx => H.ground.supp _ fun h => hx ((hball x).1 h), ?_, fun x hx => ?_,
    fun f hf => ?_⟩, H.level, ?_, fun x => H.sup _, fun x => H.cut _, fun x hx => ?_,
    fun x hx => ?_, ?_, ?_⟩
  · rw [site_mass_shift]
    exact H.ground.norm
  · rw [hP, site_lap_shift]
    exact H.ground.eqn _ ((hball x).2 hx)
  · obtain ⟨g, hg⟩ : ∃ g : Site N → ℝ, ∀ y, g y = f (y - w) := ⟨fun y => f (y - w), fun _ => rfl⟩
    have e : f = fun x => g (x + w) := by
      funext x
      rw [hg, add_sub_cancel_right]
    have h1 := H.ground.min g fun x hx => (hg x).trans (hf _ fun h => hx (by
      have h2 := (hball (x - w)).2 h
      rwa [sub_add_cancel] at h2))
    simp only [hP]
    rw [e, site_mass_shift, site_form_shift (q : ℝ)⁻¹ w
      (fun x => wellPot q V x + wellTrap (k ^ (0.04 : ℝ)) q z x)]
    exact h1
  · rw [site_grad_shift]
    exact H.grad
  · exact H.cut_one _ (by rwa [hd])
  · exact H.cut_zero _ (by rwa [hd])
  · rw [site_grad_shift w fun x => χ x * φ x]
    exact H.cut_grad
  · simp only [site_lap_shift (q : ℝ)⁻¹ w fun x => χ x * φ x, site_lap_shift (q : ℝ)⁻¹ w φ]
    rw [site_mass_shift (q : ℝ)⁻¹ w fun x => latLap (q : ℝ)⁻¹ (fun y => χ y * φ y) x -
      χ x * latLap (q : ℝ)⁻¹ φ x]
    exact H.comm

/-- The law of the field is invariant under a translation; the set need not be measurable. -/
private theorem site_law_shift (w : Site N) (E : Set (Site N → ℝ)) :
    stdGauss (Site N) {V | (fun x => V (x + w)) ∈ E} = stdGauss (Site N) E := by
  have h1 := measurePreserving_piCongrLeft
    (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (Equiv.subRight w)
  have h2 := h1.measure_preimage_equiv E
  have h3 : {V : Site N → ℝ | (fun x => V (x + w)) ∈ E} =
      MeasurableEquiv.piCongrLeft (fun _ : Site N => ℝ) (Equiv.subRight w) ⁻¹' E := by
    ext V
    rw [Set.mem_ofPred_eq, Set.mem_preimage]
    have h4 : (fun x => V (x + w)) =
        MeasurableEquiv.piCongrLeft (fun _ : Site N => ℝ) (Equiv.subRight w) V := by
      funext x
      have h5 := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.subRight w)
        (β := fun _ : Site N => ℝ) V (x + w)
      rw [Equiv.subRight_apply, add_sub_cancel_right] at h5
      exact h5.symm
    rw [h4]
  rw [h3, stdGauss]
  exact h2

/-- The average over a finite set of sites: if on an event of probability at least `3/4` at least
`t` of the sets `E x` occur, some `E x` has probability at least `3 t / (4 #T)`. No set need be
measurable. -/
private theorem site_average {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (T : Finset ι) (E : ι → Set α) {G : Set α} {t p : ℝ}
    (hG : μ Gᶜ ≤ ENNReal.ofReal (1 / 4)) (ht : 0 < t) (hp : 0 < p)
    (hpt : T.card * p < t * (3 / 4))
    (hcount : ∀ V ∈ G, ∃ T' ⊆ T, t ≤ T'.card ∧ ∀ x ∈ T', V ∈ E x) :
    ∃ x ∈ T, ENNReal.ofReal p ≤ μ (E x) := by
  classical
  by_contra hcon
  have hlt : ∀ x ∈ T, μ (E x) ≤ ENNReal.ofReal p := fun x hx => by
    by_contra h1
    exact hcon ⟨x, hx, (not_le.1 h1).le⟩
  set F : α → ENNReal := fun V => ∑ x ∈ T, (toMeasurable μ (E x)).indicator 1 V with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun x _ =>
    measurable_one.indicator (measurableSet_toMeasurable _ _)
  have h1 : ∫⁻ V, F V ∂μ ≤ ENNReal.ofReal (T.card * p) := by
    rw [hF, lintegral_finsetSum _ fun x _ =>
      measurable_one.indicator (measurableSet_toMeasurable _ _)]
    have h2 : ∀ x ∈ T, ∫⁻ V, (toMeasurable μ (E x)).indicator 1 V ∂μ ≤ ENNReal.ofReal p := by
      intro x hx
      rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact hlt x hx
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hsub : G ⊆ {V | ENNReal.ofReal t ≤ F V} := by
    intro V hV
    obtain ⟨T', hT', h2, h3⟩ := hcount V hV
    have h4 : ENNReal.ofReal t ≤ (T'.card : ENNReal) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h2
    refine h4.trans ?_
    calc (T'.card : ENNReal) = ∑ _x ∈ T', 1 := by simp
      _ ≤ ∑ x ∈ T', (toMeasurable μ (E x)).indicator 1 V := Finset.sum_le_sum fun x hx => by
          rw [Set.indicator_of_mem (subset_toMeasurable μ _ (h3 x hx)), Pi.one_apply]
      _ ≤ F V := Finset.sum_le_sum_of_subset hT'
  have h5 : ENNReal.ofReal (3 / 4) ≤ μ {V | ENNReal.ofReal t ≤ F V} := by
    have h6 : (1 : ENNReal) ≤ μ {V | ENNReal.ofReal t ≤ F V} + ENNReal.ofReal (1 / 4) := by
      rw [← measure_univ (μ := μ), ← Set.union_compl_self {V | ENNReal.ofReal t ≤ F V}]
      exact (measure_union_le _ _).trans
        (add_le_add le_rfl ((measure_mono (Set.compl_subset_compl.2 hsub)).trans hG))
    have h7 : (1 : ENNReal) = ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [h7] at h6
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h6
  have h8 := ((mul_le_mul_right h5 _).trans
    (mul_meas_ge_le_lintegral hFm (ENNReal.ofReal t))).trans h1
  rw [← ENNReal.ofReal_mul ht.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
  linarith

/-- The deterministic site of §60.2 [ss:well:2]: the square can be placed about a site `z` at
distance at most `0.45` from the origin so that the state at the origin is at least `1/2` with
probability at least `c k⁻³`. The site depends neither on `u` nor on the mask. -/
theorem trial_site : ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 < A → ∃ B c k₀ : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (k : ℝ) (N : ℕ) [NeZero N], k₀ ≤ k → 4 * meshInv A k ≤ N →
    ∃ z : Site N, 20 * torusDist 0 z ≤ 9 * meshInv A k ∧
      ENNReal.ofReal (c * k ^ (-3 : ℝ)) ≤ stdGauss (Site N)
        {V | ∃ a φ χ, IsTrial C B k (meshInv A k) z V a φ χ ∧ 1 / 2 ≤ |φ 0|} := by
  obtain ⟨C, hC, hprem⟩ := site_premises
  refine ⟨C, hC, fun A hA => ?_⟩
  obtain ⟨S, hS, hprem⟩ := hprem A hA
  obtain ⟨B, k₁, hB, htr⟩ := trial_estimates C hC A S hA hS
  obtain ⟨k₂, hk₂⟩ := site_large hA 0 0
  refine ⟨B, 1 / (2 * B), max k₁ k₂, hB, by positivity, fun k N _ hk hN => ?_⟩
  obtain ⟨hk1, hq100, -⟩ := hk₂ k ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := by linarith
  have hq0 : (0 : ℝ) < meshInv A k := by linarith
  have hprob := hprem k N 0 hk1 hN
  set q := meshInv A k with hq
  have : IsProbabilityMeasure (stdGauss (Site N)) := by
    unfold stdGauss
    infer_instance
  set T := Finset.univ.filter fun x : Site N => 20 * torusDist x 0 ≤ 9 * q with hT
  have hTc : (T.card : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hq100' : 100 ≤ q := by exact_mod_cast hq100
    have h2 : T.card ≤ q ^ 2 := by
      refine (Finset.card_le_card fun x hx => ?_).trans
        ((site_ball_card (0 : Site N) (9 * q / 20)).trans (Nat.pow_le_pow_left (by omega) 2))
      have := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    exact_mod_cast h2
  have hkr : k ^ (-3 : ℝ) = (k ^ 3)⁻¹ := by
    rw [Real.rpow_neg hk0.le]
    norm_cast
  obtain ⟨x, hx, hE⟩ := site_average (μ := stdGauss (Site N)) T
    (fun x => {V | ∃ a φ χ, IsTrial C B k q 0 V a φ χ ∧ 1 / 2 ≤ |φ x|})
    (G := {V | IsWell C q 0 V ∧ ∀ f, SuppIn (ballSq 0 q) f →
      |latPair (q : ℝ)⁻¹ f fun x => wellPot q V x * f x| ≤
        latGrad f / 2 + S * k ^ 2 * latMass (q : ℝ)⁻¹ f})
    (t := (q : ℝ) ^ 2 * (B * k ^ 3)⁻¹) (p := 1 / (2 * B) * k ^ (-3 : ℝ)) hprob (by positivity)
    (by positivity) (by
      have h1 : 0 < (q : ℝ) ^ 2 * (B * k ^ 3)⁻¹ := by positivity
      have h2 : 0 ≤ 1 / (2 * B) * k ^ (-3 : ℝ) := by positivity
      have h3 : (q : ℝ) ^ 2 * (1 / (2 * B) * k ^ (-3 : ℝ)) =
          (q : ℝ) ^ 2 * (B * k ^ 3)⁻¹ * (1 / 2) := by
        rw [hkr]
        field_simp
      have h4 := mul_le_mul_of_nonneg_right hTc h2
      linarith) (by
      rintro V ⟨h1, h2⟩
      obtain ⟨a, φ, χ, h3, h4⟩ := htr k N 0 V ((le_max_left _ _).trans hk) hN h1 h2
      refine ⟨T.filter fun x => 1 / 2 ≤ |φ x|, Finset.filter_subset _ _, ?_, fun x hx =>
        ⟨a, φ, χ, h3, (Finset.mem_filter.1 hx).2⟩⟩
      have h5 : ({x | 20 * torusDist x 0 ≤ 9 * q ∧ 1 / 2 ≤ |φ x|} : Set (Site N)).ncard =
          (T.filter fun x => 1 / 2 ≤ |φ x|).card := by
        rw [← Set.ncard_coe_finset]
        simp [hT]
      rw [h5, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h4
      linarith)
  refine ⟨0 - x, ?_, hE.trans ?_⟩
  · have h1 := site_dist_shift x 0 (0 - x)
    rw [zero_add, sub_add_cancel] at h1
    rw [← h1]
    exact (Finset.mem_filter.1 hx).2
  · refine (measure_mono ?_).trans (site_law_shift x _).le
    rintro V ⟨a, φ, χ, h1, h2⟩
    exact ⟨a, _, _, site_trial_shift h1 x, by rwa [zero_add]⟩

end AndersonEdge.Well
