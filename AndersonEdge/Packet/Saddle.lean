module

public import AndersonEdge.Packet.Space
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The constrained linear problem

The saddle system (45.7) [eq:P48] on a union of boxes with one linear constraint in each box, and
the fixed point of the perturbation (45.8) [eq:P49].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Packet

variable {N : ℕ} [NeZero N] {J : Type*} [Fintype J]

/-- The boxes and the control profiles of §45.3 [sub:packet-3]: disjoint rectangles with sides
between `ℓ` and `2ℓ`, and functions `0 ≤ χ_j ≤ 1` supported in them with mean at least `1/C₁` and
gradient at most `C₁/ℓ`. -/
structure ControlSystem (h ℓ C₁ : ℝ) (D : Finset (Site N)) (a : J → Site N) (m₁ m₂ : J → ℕ)
    (χ : J → Site N → ℝ) : Prop where
  /-- The first side. -/
  side₁ : ∀ j, m₁ j ≤ N ∧ ℓ ≤ h * m₁ j ∧ h * m₁ j ≤ 2 * ℓ
  /-- The second side. -/
  side₂ : ∀ j, m₂ j ≤ N ∧ ℓ ≤ h * m₂ j ∧ h * m₂ j ≤ 2 * ℓ
  /-- The rectangles are disjoint. -/
  disj : ∀ i j, i ≠ j → Disjoint (latBox (a i) (m₁ i) (m₂ i)) (latBox (a j) (m₁ j) (m₂ j))
  /-- They cover `D` exactly. -/
  cover : ∀ x, x ∈ D ↔ ∃ j, x ∈ latBox (a j) (m₁ j) (m₂ j)
  /-- The range of the profiles. -/
  range : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1
  /-- The supports. -/
  supp : ∀ j, ∀ x ∉ latBox (a j) (m₁ j) (m₂ j), χ j x = 0
  /-- The means. -/
  mean : ∀ j, (m₁ j * m₂ j : ℝ) ≤ C₁ * ∑ x, χ j x
  /-- The gradients. -/
  lip : ∀ j x, |χ j (x + (1, 0)) - χ j x| ≤ C₁ * h / ℓ ∧ |χ j (x + (0, 1)) - χ j x| ≤ C₁ * h / ℓ

/-- `B ξ = W (L_h - 1 + V) W⁻¹ ξ`. -/
def conjOp (h : ℝ) (W V ξ : Site N → ℝ) (x : Site N) : ℝ :=
  W x * (latLap h (fun y => (W y)⁻¹ * ξ y) x + (V x - 1) * ((W x)⁻¹ * ξ x))

/-- The weight varies by at most `ε h` in the logarithm on each bond, and the potential is at most
`ε`. -/
def SlowWeight (h ε : ℝ) (W V : Site N → ℝ) : Prop :=
  (∀ x, 0 < W x) ∧ (∀ x, |Real.log (W (x + (1, 0))) - Real.log (W x)| ≤ ε * h ∧
    |Real.log (W (x + (0, 1))) - Real.log (W x)| ≤ ε * h) ∧ ∀ x, |V x| ≤ ε

/-! ### The form of the conjugated operator -/

private lemma sum_shift_add (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

/-- Each part of the squared norm is at most the whole. -/
private lemma h1_parts (h : ℝ) (f : Site N → ℝ) :
    ∑ x, (h * f x) ^ 2 ≤ latH1 h f ∧
      (∑ x, (h * f (x + (1, 0))) ^ 2 ≤ latH1 h f ∧ ∑ x, (h * f (x + (0, 1))) ^ 2 ≤ latH1 h f) ∧
      ∑ x, (f (x + (1, 0)) - f x) ^ 2 ≤ latH1 h f ∧
      ∑ x, (f (x + (0, 1)) - f x) ^ 2 ≤ latH1 h f := by
  have hM : ∑ x, (h * f x) ^ 2 = latMass h f := by
    simp only [latMass, mul_pow, Finset.mul_sum]
  have hM0 : 0 ≤ latMass h f := by rw [← hM]; positivity
  have h1 : 0 ≤ ∑ x, (f (x + (1, 0)) - f x) ^ 2 := by positivity
  have h2 : 0 ≤ ∑ x, (f (x + (0, 1)) - f x) ^ 2 := by positivity
  have hG : latGrad f =
      (∑ x, (f (x + (1, 0)) - f x) ^ 2) + ∑ x, (f (x + (0, 1)) - f x) ^ 2 := by
    rw [latGrad, Finset.sum_add_distrib]
  rw [sum_shift_add (fun x => (h * f x) ^ 2), sum_shift_add (fun x => (h * f x) ^ 2), hM, latH1, hG]
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma latH1_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latH1 h f :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (h1_parts h f).1

private lemma cs_le {a b : Site N → ℝ} {A B : ℝ} (ha : ∑ x, a x ^ 2 ≤ A)
    (hb : ∑ x, b x ^ 2 ≤ B) : ∑ x, |a x * b x| ≤ Real.sqrt A * Real.sqrt B := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => |a x|) (fun x => |b x|)
  simp only [sq_abs, ← abs_mul] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))

/-- The paired product rule on one bond, with weight ratio `e^s`. -/
private lemma bond_diff {w w' δ u u' v v' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (hs : |Real.log w' - Real.log w| ≤ δ) (hδ : δ ≤ 1) :
    |(w' * u' - w * u) * (w'⁻¹ * v' - w⁻¹ * v) - (u' - u) * (v' - v)| ≤
      δ * (|(u' - u) * v| + |u * (v' - v)|) + δ ^ 2 * (|u' * v| + |u * v'|) := by
  set s := Real.log w' - Real.log w with hsdef
  have e1 : w' * w⁻¹ = Real.exp s := by
    rw [hsdef, Real.exp_sub, Real.exp_log hw, Real.exp_log hw', div_eq_mul_inv]
  have e2 : w * w'⁻¹ = Real.exp (-s) := by
    rw [hsdef, neg_sub, Real.exp_sub, Real.exp_log hw, Real.exp_log hw', div_eq_mul_inv]
  have hs2 : s ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have r1 := (Real.abs_exp_sub_one_sub_id_le (hs.trans hδ)).trans hs2
  have r2 := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rw [abs_neg]; exact hs.trans hδ)
  rw [neg_sq] at r2
  replace r2 := r2.trans hs2
  have key : (w' * u' - w * u) * (w'⁻¹ * v' - w⁻¹ * v) - (u' - u) * (v' - v) =
      -(s * ((u' - u) * v) - s * (u * (v' - v)) + (Real.exp s - 1 - s) * (u' * v) +
        (Real.exp (-s) - 1 - -s) * (u * v')) := by
    rw [← e1, ← e2]
    field_simp
    ring
  rw [key, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul s, abs_mul s, abs_mul (Real.exp s - 1 - s), abs_mul (Real.exp (-s) - 1 - -s)]
  have a1 := mul_le_mul_of_nonneg_right hs (abs_nonneg ((u' - u) * v))
  have a2 := mul_le_mul_of_nonneg_right hs (abs_nonneg (u * (v' - v)))
  have a3 := mul_le_mul_of_nonneg_right r1 (abs_nonneg (u' * v))
  have a4 := mul_le_mul_of_nonneg_right r2 (abs_nonneg (u * v'))
  linarith

/-- The bonds in one direction. -/
private lemma dir_diff {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hε1 : ε * h ≤ 1) {W : Site N → ℝ}
    (hW : ∀ x, 0 < W x) (e : Site N)
    (hs : ∀ x, |Real.log (W (x + e)) - Real.log (W x)| ≤ ε * h) (f g : Site N → ℝ) {F G : ℝ}
    (f0 : ∑ x, (h * f x) ^ 2 ≤ F) (f1 : ∑ x, (h * f (x + e)) ^ 2 ≤ F)
    (f2 : ∑ x, (f (x + e) - f x) ^ 2 ≤ F)
    (g0 : ∑ x, (h * g x) ^ 2 ≤ G) (g1 : ∑ x, (h * g (x + e)) ^ 2 ≤ G)
    (g2 : ∑ x, (g (x + e) - g x) ^ 2 ≤ G) :
    |(∑ x, (W (x + e) * f (x + e) - W x * f x) * ((W (x + e))⁻¹ * g (x + e) - (W x)⁻¹ * g x)) -
        ∑ x, (f (x + e) - f x) * (g (x + e) - g x)| ≤
      (2 * ε + 2 * ε ^ 2) * (Real.sqrt F * Real.sqrt G) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun x _ => bond_diff (hW x) (hW _) (hs x) hε1).trans ?_)
  have e1 : ∀ x, ε * h * (|(f (x + e) - f x) * g x| + |f x * (g (x + e) - g x)|) +
      (ε * h) ^ 2 * (|f (x + e) * g x| + |f x * g (x + e)|) =
      ε * (|(f (x + e) - f x) * (h * g x)| + |h * f x * (g (x + e) - g x)|) +
        ε ^ 2 * (|h * f (x + e) * (h * g x)| + |h * f x * (h * g (x + e))|) := by
    intro x
    simp only [abs_mul, abs_of_pos hh]
    ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have c1 := cs_le f2 g0
  have c2 := cs_le f0 g2
  have c3 := cs_le f1 g0
  have c4 := cs_le f0 g1
  have a1 := mul_le_mul_of_nonneg_left (add_le_add c1 c2) hε
  have a2 := mul_le_mul_of_nonneg_left (add_le_add c3 c4) (sq_nonneg ε)
  linarith

/-- The conjugation by a slow weight and the potential change the form by a small multiple of the
product of the two norms. -/
private lemma form_diff {h ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {W V : Site N → ℝ} (hW : SlowWeight h ε W V) (f g : Site N → ℝ) :
    |latPair h f (conjOp h W V g) -
        ((∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
          (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))) - latPair h f g)| ≤
      9 * ε * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
  obtain ⟨hpos, hlog, hV⟩ := hW
  obtain ⟨f0, ⟨f1, f1'⟩, f2, f2'⟩ := h1_parts h f
  obtain ⟨g0, ⟨g1, g1'⟩, g2, g2'⟩ := h1_parts h g
  have hεh : ε * h ≤ 1 := by nlinarith
  have d1 := dir_diff hh hε hεh hpos (1, 0) (fun x => (hlog x).1) f g f0 f1 f2 g0 g1 g2
  have d2 := dir_diff hh hε hεh hpos (0, 1) (fun x => (hlog x).2) f g f0 f1' f2' g0 g1' g2'
  have hid : latPair h f (conjOp h W V g) =
      latPair h (fun x => W x * f x) (latLap h fun y => (W y)⁻¹ * g y) +
        ((∑ x, V x * (h * f x * (h * g x))) - latPair h f g) := by
    simp only [latPair, conjOp, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := (hpos x).ne'
    field_simp
  have hVb : |∑ x, V x * (h * f x * (h * g x))| ≤
      ε * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cs_le f0 g0) hε)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul (V x)]
    exact mul_le_mul_of_nonneg_right (hV x) (abs_nonneg _)
  rw [hid, latPair_latLap hh.ne', Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hP : 0 ≤ Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) := by positivity
  have hε2 : ε ^ 2 * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) ≤
      ε * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hP
  rw [abs_le] at d1 d2 hVb ⊢
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, hVb.1, hVb.2]

/-- The form is bounded on all pairs of functions. -/
private lemma form_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {W V : Site N → ℝ}
    (hW : SlowWeight h (1 / 36) W V) (f g : Site N → ℝ) :
    |latPair h f (conjOp h W V g)| ≤ 4 * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
  have hd := form_diff hh hh1 (by norm_num) (by norm_num) hW f g
  obtain ⟨f0, -, f2, f2'⟩ := h1_parts h f
  obtain ⟨g0, -, g2, g2'⟩ := h1_parts h g
  have c0 := (Finset.abs_sum_le_sum_abs _ _).trans (cs_le f0 g0)
  have c1 := (Finset.abs_sum_le_sum_abs _ _).trans (cs_le f2 g2)
  have c2 := (Finset.abs_sum_le_sum_abs _ _).trans (cs_le f2' g2')
  have e0 : latPair h f g = ∑ x, h * f x * (h * g x) := by
    rw [latPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hP : 0 ≤ Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) := by positivity
  rw [e0, Finset.sum_add_distrib] at hd
  rw [abs_le] at hd c0 c1 c2 ⊢
  constructor <;> linarith [hd.1, hd.2, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]

/-- The form is coercive on functions whose mass is at most a quarter of the energy. -/
private lemma form_ge {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {W V : Site N → ℝ}
    (hW : SlowWeight h (1 / 36) W V) (g : Site N → ℝ) (hP : latMass h g ≤ latGrad g / 4) :
    latH1 h g ≤ 4 * latPair h g (conjOp h W V g) := by
  have hd := form_diff hh hh1 (by norm_num) (by norm_num) hW g g
  have e1 : ∑ x, ((g (x + (1, 0)) - g x) * (g (x + (1, 0)) - g x) +
      (g (x + (0, 1)) - g x) * (g (x + (0, 1)) - g x)) = latGrad g :=
    Finset.sum_congr rfl fun x _ => by ring
  have e2 : latPair h g g = latMass h g := by
    simp only [latPair, latMass, sq]
  rw [e1, e2, Real.mul_self_sqrt (latH1_nonneg h g)] at hd
  have := (abs_le.1 hd).1
  have hG : 0 ≤ latGrad g := Finset.sum_nonneg fun x _ => by positivity
  unfold latH1 at this ⊢
  linarith

/-! ### The boxes -/

private lemma sq_sum_of_disj {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i j, i ≠ j → a i * a j = 0) : (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => ha i j hj.symm)
    (fun hi => absurd (Finset.mem_univ i) hi),
    sq]

omit [NeZero N] in
private lemma card_latBox_le (a : Site N) (m₁ m₂ : ℕ) :
    ((latBox a m₁ m₂).card : ℝ) ≤ m₁ * m₂ := by
  have h : (latBox a m₁ m₂).card ≤ m₁ * m₂ :=
    Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, Finset.card_range])
  exact_mod_cast h

section Boxes

variable {h ℓ C₁ : ℝ} {D : Finset (Site N)} {a : J → Site N} {m₁ m₂ : J → ℕ} {χ : J → Site N → ℝ}

omit [Fintype J] in
/-- The two sides of a box are positive, comparable, and the area lies between `ℓ²` and `4ℓ²`. -/
private lemma box_sides (hh : 0 < h) (hℓ : 0 < ℓ) (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) (j : J) :
    1 ≤ m₁ j ∧ 1 ≤ m₂ j ∧ m₁ j ≤ 8 * m₂ j ∧ m₂ j ≤ 8 * m₁ j ∧
      ℓ ^ 2 ≤ h ^ 2 * (m₁ j * m₂ j) ∧ h ^ 2 * (m₁ j * m₂ j) ≤ 4 * ℓ ^ 2 := by
  obtain ⟨-, a1, b1⟩ := hS.side₁ j
  obtain ⟨-, a2, b2⟩ := hS.side₂ j
  have p1 : (0 : ℝ) < m₁ j := pos_of_mul_pos_right (hℓ.trans_le a1) hh.le
  have p2 : (0 : ℝ) < m₂ j := pos_of_mul_pos_right (hℓ.trans_le a2) hh.le
  have q1 : (m₁ j : ℝ) ≤ 8 * m₂ j := le_of_mul_le_mul_left (by nlinarith) hh
  have q2 : (m₂ j : ℝ) ≤ 8 * m₁ j := le_of_mul_le_mul_left (by nlinarith) hh
  refine ⟨by exact_mod_cast p1, by exact_mod_cast p2, by exact_mod_cast q1, by exact_mod_cast q2,
    ?_, ?_⟩
  · have := mul_le_mul a1 a2 hℓ.le (hℓ.le.trans a1)
    linarith [show h * m₁ j * (h * m₂ j) = h ^ 2 * (m₁ j * m₂ j) by ring]
  · have := mul_le_mul b1 b2 (hℓ.le.trans a2) (by linarith)
    linarith [show h * m₁ j * (h * m₂ j) = h ^ 2 * (m₁ j * m₂ j) by ring]

omit [Fintype J] in
private lemma profile_disj (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) (x : Site N) {i j : J}
    (hij : i ≠ j) : χ i x * χ j x = 0 := by
  by_cases hx : x ∈ latBox (a i) (m₁ i) (m₂ i)
  · rw [hS.supp j x (Finset.disjoint_left.1 (hS.disj i j hij) hx), mul_zero]
  · rw [hS.supp i x hx, zero_mul]

/-- The Poincaré inequality on the constrained space. -/
private lemma mass_le (hh : 0 < h) (hℓ : 0 < ℓ) (hC₁ : 1 ≤ C₁) {P : ℝ} (hP : 0 < P)
    (hPC : ∀ (a : Site N) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ N → m₂ ≤ N → m₁ ≤ 8 * m₂ →
      m₂ ≤ 8 * m₁ → ∀ χ f : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      1 / C₁ * (m₁ * m₂) ≤ ∑ x ∈ latBox a m₁ m₂, χ x → ∑ x ∈ latBox a m₁ m₂, χ x * f x = 0 →
      ∑ x ∈ latBox a m₁ m₂, f x ^ 2 ≤ P * (m₁ * m₂) * gradOn (latBox a m₁ m₂) f)
    (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) {ξ : Site N → ℝ} (hξ : SuppIn D ξ)
    (h0 : ∀ j, latPair h (χ j) ξ = 0) : latMass h ξ ≤ 4 * P * ℓ ^ 2 * latGrad ξ := by
  classical
  have hD : D = Finset.univ.biUnion fun j => latBox (a j) (m₁ j) (m₂ j) := by
    ext x
    simp [hS.cover x]
  have hdis : Set.PairwiseDisjoint (Finset.univ : Finset J) fun j => latBox (a j) (m₁ j) (m₂ j) :=
    fun i _ j _ hij => hS.disj i j hij
  have hbox : ∀ (j : J) (F : Site N → ℝ), (∀ x ∉ latBox (a j) (m₁ j) (m₂ j), F x = 0) →
      ∑ x ∈ latBox (a j) (m₁ j) (m₂ j), F x = ∑ x, F x := fun j F hF =>
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hF x hx
  have hj : ∀ j, h ^ 2 * ∑ x ∈ latBox (a j) (m₁ j) (m₂ j), ξ x ^ 2 ≤
      4 * P * ℓ ^ 2 * gradOn (latBox (a j) (m₁ j) (m₂ j)) ξ := by
    intro j
    obtain ⟨s1, s2, s3, s4, -, s6⟩ := box_sides hh hℓ hS j
    have hG : 0 ≤ gradOn (latBox (a j) (m₁ j) (m₂ j)) ξ :=
      Finset.sum_nonneg fun x _ => by positivity
    have hp := hPC (a j) (m₁ j) (m₂ j) s1 s2 (hS.side₁ j).1 (hS.side₂ j).1 s3 s4 (χ j) ξ
      (hS.range j) (by
        rw [hbox j _ (hS.supp j), one_div, inv_mul_le_iff₀ (by linarith)]
        exact hS.mean j) (by
        rw [hbox j _ fun x hx => by rw [hS.supp j x hx, zero_mul]]
        exact (mul_eq_zero.1 (h0 j)).resolve_left (by positivity))
    calc _ ≤ h ^ 2 * (P * (m₁ j * m₂ j) * gradOn (latBox (a j) (m₁ j) (m₂ j)) ξ) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = h ^ 2 * (m₁ j * m₂ j) * (P * gradOn (latBox (a j) (m₁ j) (m₂ j)) ξ) := by ring
      _ ≤ 4 * ℓ ^ 2 * (P * gradOn (latBox (a j) (m₁ j) (m₂ j)) ξ) :=
          mul_le_mul_of_nonneg_right s6 (by positivity)
      _ = _ := by ring
  have e1 : latMass h ξ = ∑ j, h ^ 2 * ∑ x ∈ latBox (a j) (m₁ j) (m₂ j), ξ x ^ 2 := by
    rw [latMass, ← Finset.mul_sum, ← Finset.sum_biUnion hdis, ← hD]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      rw [hξ x (by simpa using hx)]; ring).symm
  have e2 : ∑ j, gradOn (latBox (a j) (m₁ j) (m₂ j)) ξ ≤ latGrad ξ := by
    calc _ ≤ ∑ j, ∑ x ∈ latBox (a j) (m₁ j) (m₂ j),
            ((ξ (x + (1, 0)) - ξ x) ^ 2 + (ξ (x + (0, 1)) - ξ x) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => ?_
          refine add_le_add ?_ ?_ <;> split_ifs
          exacts [le_rfl, sq_nonneg _, le_rfl, sq_nonneg _]
      _ = ∑ x ∈ D, ((ξ (x + (1, 0)) - ξ x) ^ 2 + (ξ (x + (0, 1)) - ξ x) ^ 2) := by
          rw [← Finset.sum_biUnion hdis, ← hD]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
  rw [e1]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left e2 (by positivity)

/-- The mass of a combination of the profiles is comparable to the squares of the coefficients. -/
private lemma comb_mass (hh : 0 < h) (hℓ : 0 < ℓ) (hC₁ : 1 ≤ C₁)
    (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) (c : J → ℝ) :
    ℓ ^ 2 / C₁ ^ 2 * ∑ j, c j ^ 2 ≤ latMass h (fun x => ∑ j, c j * χ j x) ∧
      latMass h (fun x => ∑ j, c j * χ j x) ≤ 4 * ℓ ^ 2 * ∑ j, c j ^ 2 := by
  have e : latMass h (fun x => ∑ j, c j * χ j x) = ∑ j, c j ^ 2 * (h ^ 2 * ∑ x, χ j x ^ 2) := by
    have e1 : ∀ x, (∑ j, c j * χ j x) ^ 2 = ∑ j, (c j * χ j x) ^ 2 := fun x =>
      sq_sum_of_disj fun i j hij => by
        rw [show c i * χ i x * (c j * χ j x) = c i * c j * (χ i x * χ j x) by ring,
          profile_disj hS x hij, mul_zero]
    simp only [latMass, e1, mul_pow]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hj : ∀ j, ℓ ^ 2 / C₁ ^ 2 ≤ h ^ 2 * ∑ x, χ j x ^ 2 ∧ h ^ 2 * ∑ x, χ j x ^ 2 ≤ 4 * ℓ ^ 2 := by
    intro j
    obtain ⟨s1, s2, -, -, s5, s6⟩ := box_sides hh hℓ hS j
    have hbox : ∀ F : Site N → ℝ, (∀ x ∉ latBox (a j) (m₁ j) (m₂ j), F x = 0) →
        ∑ x ∈ latBox (a j) (m₁ j) (m₂ j), F x = ∑ x, F x := fun F hF =>
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hF x hx
    have hsq := hbox (fun x => χ j x ^ 2) fun x hx => by rw [hS.supp j x hx]; ring
    have hcard := card_latBox_le (a j) (m₁ j) (m₂ j)
    have hS0 : 0 ≤ ∑ x, χ j x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA : (0 : ℝ) < (m₁ j : ℝ) * m₂ j := by
      have p1 : (0 : ℝ) < m₁ j := by exact_mod_cast s1
      have p2 : (0 : ℝ) < m₂ j := by exact_mod_cast s2
      positivity
    constructor
    · have hcs : (∑ x, χ j x) ^ 2 ≤ (m₁ j * m₂ j : ℝ) * ∑ x, χ j x ^ 2 := by
        rw [← hbox _ (hS.supp j), ← hsq]
        have hc := Finset.sum_mul_sq_le_sq_mul_sq (latBox (a j) (m₁ j) (m₂ j)) (fun _ => (1 : ℝ))
          (χ j)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
        refine hc.trans ?_
        exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 : (m₁ j * m₂ j : ℝ) ^ 2 ≤ (C₁ * ∑ x, χ j x) ^ 2 :=
        pow_le_pow_left₀ hA.le (hS.mean j) 2
      have h2 : (m₁ j * m₂ j : ℝ) ≤ C₁ ^ 2 * ∑ x, χ j x ^ 2 := by
        refine le_of_mul_le_mul_left ?_ hA
        have := mul_le_mul_of_nonneg_left hcs (sq_nonneg C₁)
        linarith [mul_pow C₁ (∑ x, χ j x) 2]
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
      linarith
    · have h1 : ∑ x, χ j x ^ 2 ≤ m₁ j * m₂ j := by
        rw [← hsq]
        refine le_trans ?_ hcard
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have := hS.range j x
        push_cast
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans s6
  rw [e, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun j _ => ?_
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hj j).1 (sq_nonneg _)
  · rw [mul_comm (4 * ℓ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hj j).2 (sq_nonneg _)

/-- The differences in one direction of a combination of the profiles. -/
private lemma comb_dir (hh : 0 < h) (hℓ : 0 < ℓ) (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ)
    (e : Site N) (he : ∀ j x, |χ j (x + e) - χ j x| ≤ C₁ * h / ℓ) (c : J → ℝ) :
    ∑ x, ((∑ j, c j * χ j (x + e)) - ∑ j, c j * χ j x) ^ 2 ≤ 16 * C₁ ^ 2 * ∑ j, c j ^ 2 := by
  classical
  set d : J → Site N → ℝ := fun j x => χ j (x + e) - χ j x with hd
  set B : J → Finset (Site N) := fun j => latBox (a j) (m₁ j) (m₂ j) with hB
  have hdisj : ∀ (x : Site N) i j, i ≠ j → x ∈ B i → x ∉ B j := fun x i j hij hx =>
    Finset.disjoint_left.1 (hS.disj i j hij) hx
  have hpt : ∀ x, ((∑ j, c j * χ j (x + e)) - ∑ j, c j * χ j x) ^ 2 ≤
      2 * ∑ j, c j ^ 2 * d j x ^ 2 := by
    intro x
    have e1 : (∑ j, c j * χ j (x + e)) - ∑ j, c j * χ j x =
        (∑ j, if x ∈ B j then c j * d j x else 0) + ∑ j, if x ∈ B j then 0 else c j * d j x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp only [hd] <;> ring
    have e2 := sq_sum_of_disj (a := fun j => if x ∈ B j then c j * d j x else 0) fun i j hij => by
      by_cases hi : x ∈ B i
      · simp [hdisj x i j hij hi]
      · simp [hi]
    have e3 := sq_sum_of_disj (a := fun j => if x ∈ B j then 0 else c j * d j x) fun i j hij => by
      by_cases hi : x ∈ B i
      · simp [hi]
      by_cases hj : x ∈ B j
      · simp [hj]
      simp only [hi, hj, ite_false, hd, hS.supp i x hi, hS.supp j x hj, sub_zero]
      rw [show c i * χ i (x + e) * (c j * χ j (x + e)) = c i * c j * (χ i (x + e) * χ j (x + e)) by
        ring, profile_disj hS _ hij, mul_zero]
    have e4 : (∑ j, (if x ∈ B j then c j * d j x else 0) ^ 2) +
        ∑ j, (if x ∈ B j then 0 else c j * d j x) ^ 2 = ∑ j, c j ^ 2 * d j x ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e1, ← e4, ← e2, ← e3]
    exact add_sq_le
  have hj : ∀ j, ∑ x, d j x ^ 2 ≤ 8 * C₁ ^ 2 := by
    intro j
    obtain ⟨-, -, -, -, -, s6⟩ := box_sides hh hℓ hS j
    have hb : ∀ x, d j x ^ 2 ≤ (C₁ * h / ℓ) ^ 2 *
        ((if x ∈ B j then 1 else 0) + if x + e ∈ B j then 1 else 0) := by
      intro x
      have h1 : d j x ^ 2 ≤ (C₁ * h / ℓ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (he j x) 2
      have h0 : 0 ≤ (C₁ * h / ℓ) ^ 2 := sq_nonneg _
      by_cases hx : x ∈ B j <;> by_cases hy : x + e ∈ B j <;>
        simp only [hx, hy, ite_true, ite_false]
      · linarith
      · linarith
      · linarith
      · simp only [hd, hS.supp j x hx, hS.supp j _ hy]
        norm_num
    have hc : ∑ x, (if x ∈ B j then (1 : ℝ) else 0) ≤ m₁ j * m₂ j := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact card_latBox_le _ _ _
    calc _ ≤ ∑ x, (C₁ * h / ℓ) ^ 2 *
          ((if x ∈ B j then 1 else 0) + if x + e ∈ B j then 1 else 0) :=
          Finset.sum_le_sum fun x _ => hb x
      _ = (C₁ * h / ℓ) ^ 2 * (2 * ∑ x, (if x ∈ B j then (1 : ℝ) else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib,
            sum_shift_add (fun x => if x ∈ B j then (1 : ℝ) else 0) e, two_mul]
      _ ≤ (C₁ * h / ℓ) ^ 2 * (2 * (m₁ j * m₂ j)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 * C₁ ^ 2 / ℓ ^ 2 * (h ^ 2 * (m₁ j * m₂ j)) := by ring
      _ ≤ 2 * C₁ ^ 2 / ℓ ^ 2 * (4 * ℓ ^ 2) := mul_le_mul_of_nonneg_left s6 (by positivity)
      _ = 8 * C₁ ^ 2 := by field_simp; ring
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (hj j) (sq_nonneg (c j))
  linarith

/-- The `H¹` norm of a combination of the profiles. -/
private lemma comb_h1 (hh : 0 < h) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hC₁ : 1 ≤ C₁)
    (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) (c : J → ℝ) :
    Real.sqrt (latH1 h fun x => ∑ j, c j * χ j x) ≤ 6 * C₁ * Real.sqrt (∑ j, c j ^ 2) := by
  have h1 := (comb_mass hh hℓ hC₁ hS c).2
  have h2 := comb_dir hh hℓ hS (1, 0) (fun j x => (hS.lip j x).1) c
  have h3 := comb_dir hh hℓ hS (0, 1) (fun j x => (hS.lip j x).2) c
  have hc : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 4 * ℓ ^ 2 * ∑ j, c j ^ 2 ≤ 4 * C₁ ^ 2 * ∑ j, c j ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hc
  rw [show 6 * C₁ * Real.sqrt (∑ j, c j ^ 2) = Real.sqrt ((6 * C₁) ^ 2 * ∑ j, c j ^ 2) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]]
  refine Real.sqrt_le_sqrt ?_
  rw [latH1, latGrad, Finset.sum_add_distrib]
  linarith

/-! ### Bound, uniqueness and existence -/

/-- The solution and the coefficients are bounded by the dual size of the data. -/
private lemma solve_bound (hh : 0 < h) (hh1 : h ≤ 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hC₁ : 1 ≤ C₁)
    (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) {W V : Site N → ℝ}
    (hW : SlowWeight h (1 / 36) W V)
    (hP : ∀ ξ : Site N → ℝ, SuppIn D ξ → (∀ j, latPair h (χ j) ξ = 0) →
      latMass h ξ ≤ latGrad ξ / 4)
    {f : Site N → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : DualLe h D f t) {ξ : Site N → ℝ} {c : J → ℝ}
    (hξ : SuppIn D ξ) (h0 : ∀ j, latPair h (χ j) ξ = 0)
    (heq : ∀ x ∈ D, conjOp h W V ξ x + ∑ j, c j * χ j x = f x) :
    Real.sqrt (latH1 h ξ) + Real.sqrt (∑ j, c j ^ 2) ≤ (4 + 102 * C₁ ^ 3 / ℓ ^ 2) * t := by
  set g : Site N → ℝ := fun x => ∑ j, c j * χ j x with hg
  have htest : ∀ φ : Site N → ℝ, SuppIn D φ →
      latPair h φ (conjOp h W V ξ) + latPair h φ g = latPair h φ f := by
    intro φ hφ
    simp only [latPair]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : x ∈ D
    · rw [← heq x hx, hg]
      ring
    · rw [hφ x (by simpa using hx)]
      ring
  have hgD : SuppIn D g := fun x hx => Finset.sum_eq_zero fun j _ => by
    rw [hS.supp j x fun hxj => hx (by simpa using (hS.cover x).2 ⟨j, hxj⟩), mul_zero]
  have horth : latPair h ξ g = 0 := by
    have e : latPair h ξ g = ∑ j, c j * latPair h (χ j) ξ := by
      simp only [latPair, hg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    exact Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]
  set H := Real.sqrt (latH1 h ξ) with hH
  set G := Real.sqrt (latH1 h g) with hG
  set c' := Real.sqrt (∑ j, c j ^ 2) with hc'
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c' := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = latH1 h ξ := Real.sq_sqrt (latH1_nonneg h ξ)
  have hcsq : c' ^ 2 = ∑ j, c j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have b1 : H ≤ 4 * t := by
    have h1 := form_ge hh hh1 hW ξ (hP ξ hξ h0)
    have h2 := htest ξ hξ
    rw [horth, add_zero] at h2
    have h3 := (le_abs_self _).trans (hf ξ hξ)
    rw [h2, ← hHsq] at h1
    rcases hH0.eq_or_lt with h4 | h4
    · linarith
    · refine le_of_mul_le_mul_right ?_ h4
      nlinarith
  have b2 : G ≤ 6 * C₁ * c' := comb_h1 hh hℓ hℓ1 hC₁ hS c
  have b3 : ℓ ^ 2 / C₁ ^ 2 * c' ^ 2 ≤ 17 * t * G := by
    have h1 := (comb_mass hh hℓ hC₁ hS c).1
    have h2 := htest g hgD
    have h3 := (le_abs_self _).trans (hf g hgD)
    have h4 := (abs_le.1 (form_le hh hh1 hW g ξ)).1
    have h5 : latPair h g g = latMass h g := by simp only [latPair, latMass, sq]
    rw [← hcsq] at h1
    have h6 : G * H ≤ G * (4 * t) := mul_le_mul_of_nonneg_left b1 hG0
    linarith
  have hC0 : 0 < C₁ := by linarith
  have b4 : c' ≤ 102 * C₁ ^ 3 / ℓ ^ 2 * t := by
    have h1 : ℓ ^ 2 / C₁ ^ 2 * c' ^ 2 ≤ 17 * t * (6 * C₁ * c') :=
      b3.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
    rcases hc0.eq_or_lt with h4 | h4
    · rw [← h4]
      positivity
    · have h2 : c' * (ℓ ^ 2 / C₁ ^ 2) ≤ 102 * C₁ * t := by
        refine le_of_mul_le_mul_right ?_ h4
        linarith
      calc c' = c' * (ℓ ^ 2 / C₁ ^ 2) * (C₁ ^ 2 / ℓ ^ 2) := by field_simp
        _ ≤ 102 * C₁ * t * (C₁ ^ 2 / ℓ ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
  linarith

omit [NeZero N] in
private lemma conjOp_add (h : ℝ) (W V f g : Site N → ℝ) (x : Site N) :
    conjOp h W V (f + g) x = conjOp h W V f x + conjOp h W V g x := by
  simp only [conjOp, latLap, Pi.add_apply]
  ring

omit [NeZero N] in
private lemma conjOp_smul (h : ℝ) (W V : Site N → ℝ) (r : ℝ) (f : Site N → ℝ) (x : Site N) :
    conjOp h W V (r • f) x = r * conjOp h W V f x := by
  simp only [conjOp, latLap, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero N] in
private lemma conjOp_sub (h : ℝ) (W V f g : Site N → ℝ) (x : Site N) :
    conjOp h W V (f - g) x = conjOp h W V f x - conjOp h W V g x := by
  simp only [conjOp, latLap, Pi.sub_apply]
  ring

private lemma latPair_sub (h : ℝ) (φ f g : Site N → ℝ) :
    latPair h φ (f - g) = latPair h φ f - latPair h φ g := by
  simp only [latPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dualLe_zero (h : ℝ) (D : Set (Site N)) : DualLe h D (fun _ => 0) 0 := fun f _ => by
  simp [latPair]

private lemma eq_zero_of_h1 (hh : 0 < h) {ξ : Site N → ℝ} (h1 : Real.sqrt (latH1 h ξ) = 0) :
    ξ = 0 := by
  have h2 := (h1_parts h ξ).1
  rw [(Real.sqrt_eq_zero (latH1_nonneg h ξ)).1 h1] at h2
  funext x
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (h * ξ x)).1
    (le_antisymm h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) x (Finset.mem_univ x)
  exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)).resolve_left hh.ne'

private lemma eq_zero_of_l2 {c : J → ℝ} (h1 : Real.sqrt (∑ j, c j ^ 2) = 0) : c = 0 := by
  have h2 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h1
  funext j
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c j)).1 h2 j (Finset.mem_univ j))

/-- Unique solvability from the bound at size zero: a square linear system. -/
private lemma solve_exists (hh : 0 < h) (W V : Site N → ℝ)
    (h0 : ∀ (ξ : Site N → ℝ) (c : J → ℝ), SuppIn D ξ → (∀ j, latPair h (χ j) ξ = 0) →
      (∀ x ∈ D, conjOp h W V ξ x + ∑ j, c j * χ j x = 0) →
      Real.sqrt (latH1 h ξ) + Real.sqrt (∑ j, c j ^ 2) ≤ 0) (f : Site N → ℝ) :
    ∃! p : (Site N → ℝ) × (J → ℝ), SuppIn D p.1 ∧ (∀ j, latPair h (χ j) p.1 = 0) ∧
      ∀ x ∈ D, conjOp h W V p.1 x + ∑ j, p.2 j * χ j x = f x := by
  classical
  have hz : ∀ (ξ : Site N → ℝ) (c : J → ℝ), SuppIn D ξ → (∀ j, latPair h (χ j) ξ = 0) →
      (∀ x ∈ D, conjOp h W V ξ x + ∑ j, c j * χ j x = 0) → ξ = 0 ∧ c = 0 := by
    intro ξ c h1 h2 h3
    have h4 := h0 ξ c h1 h2 h3
    have h5 := Real.sqrt_nonneg (latH1 h ξ)
    have h6 := Real.sqrt_nonneg (∑ j, c j ^ 2)
    exact ⟨eq_zero_of_h1 hh (by linarith), eq_zero_of_l2 (by linarith)⟩
  let A : ((Site N → ℝ) × (J → ℝ)) →ₗ[ℝ] (Site N → ℝ) × (J → ℝ) :=
    { toFun := fun p => (fun x => if x ∈ D then conjOp h W V p.1 x + ∑ j, p.2 j * χ j x else p.1 x,
        fun j => latPair h (χ j) p.1)
      map_add' := by
        intro p q
        refine Prod.ext (funext fun x => ?_) (funext fun j => ?_)
        · by_cases hx : x ∈ D
          · simp only [hx, ite_true, Prod.fst_add, Prod.snd_add, Pi.add_apply, conjOp_add, add_mul,
              Finset.sum_add_distrib]
            ring
          · simp only [hx, ite_false, Prod.fst_add, Pi.add_apply]
        · simp only [latPair, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
            Finset.sum_add_distrib]
      map_smul' := by
        intro r p
        refine Prod.ext (funext fun x => ?_) (funext fun j => ?_)
        · by_cases hx : x ∈ D
          · simp only [hx, ite_true, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, conjOp_smul,
              smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply, mul_add]
          · simp only [hx, ite_false, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
        · simp only [latPair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring }
  have hA1 : ∀ p x, (A p).1 x =
      if x ∈ D then conjOp h W V p.1 x + ∑ j, p.2 j * χ j x else p.1 x := fun _ _ => rfl
  have hA2 : ∀ p j, (A p).2 j = latPair h (χ j) p.1 := fun _ _ => rfl
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : ∀ x, (A p).1 x = 0 := fun x => by rw [hp]; rfl
    have h2 : ∀ j, (A p).2 j = 0 := fun j => by rw [hp]; rfl
    obtain ⟨a1, a2⟩ := hz p.1 p.2 (fun x hx => by
        have := h1 x
        rwa [hA1, ite_eq_right (by simpa using hx)] at this) (fun j => by rw [← hA2, h2])
      fun x hx => by
        have := h1 x
        rwa [hA1, ite_eq_left hx] at this
    exact Prod.ext a1 a2
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective.1 hinj)
    (fun x => if x ∈ D then f x else 0, 0)
  have hp1 : ∀ x, (A p).1 x = if x ∈ D then f x else 0 := fun x => by rw [hp]
  have p1 : SuppIn D p.1 := fun x hx => by
    have hx' : x ∉ D := by simpa using hx
    have := hp1 x
    rwa [hA1, ite_eq_right hx', ite_eq_right hx'] at this
  have p2 : ∀ j, latPair h (χ j) p.1 = 0 := fun j => by
    rw [← hA2, hp]
    rfl
  have p3 : ∀ x ∈ D, conjOp h W V p.1 x + ∑ j, p.2 j * χ j x = f x := fun x hx => by
    have := hp1 x
    rwa [hA1, ite_eq_left hx, ite_eq_left hx] at this
  refine ⟨p, ⟨p1, p2, p3⟩, fun p' ⟨q1, q2, q3⟩ => ?_⟩
  obtain ⟨a1, a2⟩ := hz (p'.1 - p.1) (p'.2 - p.2)
    (fun x hx => by rw [Pi.sub_apply, q1 x hx, p1 x hx, sub_zero])
    (fun j => by rw [latPair_sub, q2 j, p2 j, sub_zero]) fun x hx => by
      simp only [conjOp_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      linarith [q3 x hx, p3 x hx]
  exact Prod.ext (sub_eq_zero.1 a1) (sub_eq_zero.1 a2)

end Boxes

/-! ### The norm of the pairs and the contraction -/

/-- The norm `‖ξ‖_{H¹} + ‖c‖_{ℓ²}`. -/
private lemma exists_seminorm {h : ℝ} (hh : 0 < h) :
    ∃ q : Seminorm ℝ ((Site N → ℝ) × (J → ℝ)),
      (∀ p, q p = Real.sqrt (latH1 h p.1) + Real.sqrt (∑ j, p.2 j ^ 2)) ∧
        ∀ p, q p = 0 → p = 0 := by
  let Φ : (Site N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Site N ⊕ (Site N ⊕ Site N)) :=
    { toFun := fun f => WithLp.toLp 2 (Sum.elim (fun x => h * f x)
        (Sum.elim (fun x => f (x + (1, 0)) - f x) fun x => f (x + (0, 1)) - f x))
      map_add' := by
        intro f g
        ext (x | x | x) <;> simp <;> ring
      map_smul' := by
        intro r f
        ext (x | x | x) <;> simp <;> ring }
  let Ψ : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J :=
    { toFun := fun c => WithLp.toLp 2 c
      map_add' := fun _ _ => WithLp.toLp_add _ _ _
      map_smul' := fun _ _ => WithLp.toLp_smul _ _ _ }
  have hΦ : ∀ f, ‖Φ f‖ = Real.sqrt (latH1 h f) := by
    intro f
    rw [EuclideanSpace.norm_eq]
    refine congrArg _ ?_
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Real.norm_eq_abs, sq_abs, latH1, latMass, latGrad, mul_pow, Finset.mul_sum,
      Finset.sum_add_distrib]
  have hΨ : ∀ c, ‖Ψ c‖ = Real.sqrt (∑ j, c j ^ 2) := by
    intro c
    rw [EuclideanSpace.norm_eq]
    refine congrArg _ ?_
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
  refine ⟨Seminorm.of (fun p => ‖Φ p.1‖ + ‖Ψ p.2‖) (fun p p' => ?_) (fun r p => ?_), fun p => ?_,
    fun p hp => ?_⟩
  · have a1 := norm_add_le (Φ p.1) (Φ p'.1)
    have a2 := norm_add_le (Ψ p.2) (Ψ p'.2)
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    linarith
  · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul]
    ring
  · exact congrArg₂ (· + ·) (hΦ _) (hΨ _)
  · have h1 : Real.sqrt (latH1 h p.1) + Real.sqrt (∑ j, p.2 j ^ 2) = 0 := by
      rw [← hΦ, ← hΨ]
      exact hp
    have h2 := Real.sqrt_nonneg (latH1 h p.1)
    have h3 := Real.sqrt_nonneg (∑ j, p.2 j ^ 2)
    exact Prod.ext (eq_zero_of_h1 hh (by linarith)) (eq_zero_of_l2 (by linarith))

/-- A contraction of a ball of a subspace, in a norm on a space of finite dimension. -/
private lemma exists_fixed {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (q : Seminorm ℝ E) (hq : ∀ x, q x = 0 → x = 0) (M : Submodule ℝ E) {R : ℝ} (hR : 0 ≤ R)
    (T : E → E) (hT : ∀ x ∈ M, q x ≤ R → T x ∈ M ∧ q (T x) ≤ R)
    (hL : ∀ x ∈ M, ∀ y ∈ M, q x ≤ R → q y ≤ R → q (T x - T y) ≤ 1 / 2 * q (x - y)) :
    ∃ x ∈ M, q x ≤ R ∧ T x = x ∧ ∀ y ∈ M, q y ≤ R → T y = y → y = x := by
  let : Norm E := ⟨q⟩
  have hnorm : ∀ x : E, ‖x‖ = q x := fun _ => rfl
  have core : NormedSpace.Core ℝ E :=
    { norm_nonneg := fun x => apply_nonneg q x
      norm_smul := fun r x => map_smul_eq_mul q r x
      norm_triangle := fun x y => map_add_le_add q x y
      norm_eq_zero_iff := fun x => ⟨hq x, fun hx => by rw [hnorm, hx, map_zero]⟩ }
  let : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  let : NormedSpace ℝ E := NormedSpace.ofCore core
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set s : Set E := (M : Set E) ∩ Metric.closedBall 0 R with hs
  have hmem : ∀ x, x ∈ s ↔ x ∈ M ∧ q x ≤ R := fun x => by
    rw [hs, Set.mem_inter_iff, mem_closedBall_zero_iff, hnorm, SetLike.mem_coe]
  have hsc : IsComplete s :=
    (M.isClosed_of_finiteDimensional.inter Metric.isClosed_closedBall).isComplete
  have hmaps : Set.MapsTo T s s := fun x hx =>
    (hmem _).2 (hT x ((hmem x).1 hx).1 ((hmem x).1 hx).2)
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hnorm, hnorm]
    have h := hL x ((hmem x).1 x.property).1 y ((hmem y).1 y.property).1
      ((hmem x).1 x.property).2 ((hmem y).1 y.property).2
    simpa using h
  have h0 : (0 : E) ∈ s := (hmem 0).2 ⟨M.zero_mem, by rw [map_zero]; exact hR⟩
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' hsc hmaps hcon h0 (edist_ne_top _ _)
  obtain ⟨x1, x2⟩ := (hmem x).1 hx
  refine ⟨x, x1, x2, hfix, fun y y1 y2 hy => sub_eq_zero.1 (hq _ ?_)⟩
  have h := hL y y1 x x1 y2 x2
  rw [hy, hfix.eq] at h
  linarith [apply_nonneg q (y - x)]

private lemma dualLe_mono {h s t : ℝ} {D : Set (Site N)} {f : Site N → ℝ} (hf : DualLe h D f s)
    (hst : s ≤ t) : DualLe h D f t := fun φ hφ =>
  (hf φ hφ).trans (mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _))

private lemma dualLe_add {h s t : ℝ} {D : Set (Site N)} {f g : Site N → ℝ} (hf : DualLe h D f s)
    (hg : DualLe h D g t) : DualLe h D (fun x => f x + g x) (s + t) := fun φ hφ => by
  have e : latPair h φ (fun x => f x + g x) = latPair h φ f + latPair h φ g := by
    simp only [latPair, mul_add, Finset.sum_add_distrib]
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf φ hφ) (hg φ hφ))

private lemma dualLe_neg {h s : ℝ} {D : Set (Site N)} {f : Site N → ℝ} (hf : DualLe h D f s) :
    DualLe h D (fun x => -f x) s := fun φ hφ => by
  have e : latPair h φ (fun x => -f x) = -latPair h φ f := by
    simp only [latPair, mul_neg, Finset.sum_neg_distrib]
  rw [e, abs_neg]
  exact hf φ hφ

/-- (45.7) [eq:P48]: for small boxes the constrained problem is uniquely solvable, with a bound of
the solution and of the coefficients by the dual norm of the data. -/
theorem saddle_solve (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
    ∃ C ε₀ h₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ 0 < h₀ ∧
    ∀ (N : ℕ) [NeZero N] (J : Type) [Fintype J] (h : ℝ) (D : Finset (Site N)) (a : J → Site N)
      (m₁ m₂ : J → ℕ) (χ : J → Site N → ℝ) (W V : Site N → ℝ), 0 < h → h ≤ h₀ →
      ControlSystem h ℓ C₁ D a m₁ m₂ χ → SlowWeight h ε₀ W V → ∀ f : Site N → ℝ,
      (∃! p : (Site N → ℝ) × (J → ℝ), SuppIn D p.1 ∧ (∀ j, latPair h (χ j) p.1 = 0) ∧
        ∀ x ∈ D, conjOp h W V p.1 x + ∑ j, p.2 j * χ j x = f x) ∧
      ∀ (t : ℝ) (p : (Site N → ℝ) × (J → ℝ)), 0 ≤ t → DualLe h D f t →
        SuppIn D p.1 →
        (∀ j, latPair h (χ j) p.1 = 0) →
        (∀ x ∈ D, conjOp h W V p.1 x + ∑ j, p.2 j * χ j x = f x) →
        Real.sqrt (latH1 h p.1) + Real.sqrt (∑ j, p.2 j ^ 2) ≤ C * t := by
  have hC0 : 0 < C₁ := by linarith
  obtain ⟨P, hP, hPC⟩ := box_poincare (1 / C₁) (by positivity)
  refine ⟨min 1 (1 / (16 * P)), by positivity, fun ℓ hℓ hℓ₀ => ?_⟩
  have hℓ1 : ℓ ≤ 1 := hℓ₀.trans (min_le_left _ _)
  have hℓP : 16 * P * ℓ ≤ 1 := by
    have := hℓ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨4 + 102 * C₁ ^ 3 / ℓ ^ 2, 1 / 36, 1, by positivity, by norm_num, by norm_num, ?_⟩
  intro N _ J _ h D a m₁ m₂ χ W V hh hh1 hS hW f
  have hpoin : ∀ ξ : Site N → ℝ, SuppIn D ξ → (∀ j, latPair h (χ j) ξ = 0) →
      latMass h ξ ≤ latGrad ξ / 4 := by
    intro ξ hξ h0
    have hG : 0 ≤ latGrad ξ := Finset.sum_nonneg fun x _ => by positivity
    have h1 := mass_le hh hℓ hC₁ hP (hPC N) hS hξ h0
    have h2 : 4 * P * ℓ ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hG
    linarith
  refine ⟨solve_exists hh W V (fun ξ c h1 h2 h3 => ?_) f, fun t p ht hf h1 h2 h3 =>
    solve_bound hh hh1 hℓ hℓ1 hC₁ hS hW hpoin ht hf h1 h2 h3⟩
  have h4 := solve_bound hh hh1 hℓ hℓ1 hC₁ hS hW hpoin le_rfl (dualLe_zero h _) h1 h2 h3
  rwa [mul_zero] at h4

/-- The fixed point of §45.3 [sub:packet-3]: a perturbation of the constrained problem by a source
of size `t`, a linear term in the solution and a linear term in the coefficients of size `η`, and a
bilinear term of size `K`, as in (45.8) [eq:P49]. The solution is unique in the ball. -/
theorem saddle_fixed (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ K : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
    0 < K → ∃ C ε₀ h₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ 0 < h₀ ∧
    ∀ (N : ℕ) [NeZero N] (J : Type) [Fintype J] (h : ℝ) (D : Finset (Site N)) (a : J → Site N)
      (m₁ m₂ : J → ℕ) (χ : J → Site N → ℝ) (W V : Site N → ℝ), 0 < h → h ≤ h₀ →
      ControlSystem h ℓ C₁ D a m₁ m₂ χ → SlowWeight h ε₀ W V →
      ∀ (t η : ℝ) (f : Site N → ℝ) (P₁ : (Site N → ℝ) →ₗ[ℝ] Site N → ℝ)
        (P₂ : (J → ℝ) →ₗ[ℝ] Site N → ℝ) (P₃ : (J → ℝ) →ₗ[ℝ] (Site N → ℝ) →ₗ[ℝ] Site N → ℝ),
      0 ≤ t → t ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → DualLe h D f t →
      (∀ ξ, SuppIn D ξ → DualLe h D (P₁ ξ) (η * Real.sqrt (latH1 h ξ))) →
      (∀ c, DualLe h D (P₂ c) (η * Real.sqrt (∑ j, c j ^ 2))) →
      (∀ c ξ, SuppIn D ξ →
        DualLe h D (P₃ c ξ) (K * Real.sqrt (∑ j, c j ^ 2) * Real.sqrt (latH1 h ξ))) →
      ∃! p : (Site N → ℝ) × (J → ℝ), SuppIn D p.1 ∧ (∀ j, latPair h (χ j) p.1 = 0) ∧
        Real.sqrt (latH1 h p.1) + Real.sqrt (∑ j, p.2 j ^ 2) ≤ C * t ∧
        ∀ x ∈ D, conjOp h W V p.1 x + (∑ j, p.2 j * χ j x) + P₁ p.1 x + P₂ p.2 x +
          P₃ p.2 p.1 x = f x := by
  obtain ⟨ℓ₀, hℓ₀, hsol⟩ := saddle_solve C₁ hC₁
  refine ⟨ℓ₀, hℓ₀, fun ℓ K hℓ hℓ1 hK => ?_⟩
  obtain ⟨C, ε₁, h₀, hC, hε₁, hh₀, hsol⟩ := hsol ℓ hℓ hℓ1
  set ε₀ := min ε₁ (1 / (4 * C * (1 + 2 * K * C))) with hε₀
  have hε0 : 0 < ε₀ := by positivity
  have hεC : 4 * C * (1 + 2 * K * C) * ε₀ ≤ 1 := by
    have := min_le_right ε₁ (1 / (4 * C * (1 + 2 * K * C)))
    rw [← hε₀, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨2 * C, ε₀, h₀, by positivity, hε0, hh₀, ?_⟩
  intro N _ J _ h D a m₁ m₂ χ W V hh hhh hS hW t η f P₁ P₂ P₃ ht ht1 hη hη1 hf hP₁ hP₂ hP₃
  have hW' : SlowWeight h ε₁ W V := by
    have hle : ε₀ ≤ ε₁ := min_le_left _ _
    have hle' : ε₀ * h ≤ ε₁ * h := mul_le_mul_of_nonneg_right hle hh.le
    exact ⟨hW.1, fun x => ⟨(hW.2.1 x).1.trans hle', (hW.2.1 x).2.trans hle'⟩,
      fun x => (hW.2.2 x).trans hle⟩
  have hsol := hsol N J h D a m₁ m₂ χ W V hh hhh hS hW'
  choose S hSol hSuniq using fun g => (hsol g).1
  obtain ⟨q, hq, hq0⟩ := exists_seminorm (N := N) (J := J) hh
  -- The bound of a difference of two solutions.
  have hdiff : ∀ (g g' : Site N → ℝ) (s : ℝ), 0 ≤ s → DualLe h D (fun x => g x - g' x) s →
      q (S g - S g') ≤ C * s := by
    intro g g' s hs hd
    obtain ⟨a1, a2, a3⟩ := hSol g
    obtain ⟨b1, b2, b3⟩ := hSol g'
    rw [hq]
    refine (hsol _).2 s (S g - S g') hs hd
      (fun x hx => by rw [Prod.fst_sub, Pi.sub_apply, a1 x hx, b1 x hx, sub_zero])
      (fun j => by rw [Prod.fst_sub, latPair_sub, a2 j, b2 j, sub_zero]) fun x hx => ?_
    simp only [Prod.fst_sub, Prod.snd_sub, conjOp_sub, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
    linarith [a3 x hx, b3 x hx]
  let F : (Site N → ℝ) × (J → ℝ) → Site N → ℝ := fun p x =>
    f x - P₁ p.1 x - P₂ p.2 x - P₃ p.2 p.1 x
  have hF : ∀ p x, F p x = f x - P₁ p.1 x - P₂ p.2 x - P₃ p.2 p.1 x := fun _ _ => rfl
  let M : Submodule ℝ ((Site N → ℝ) × (J → ℝ)) :=
    { carrier := {p | SuppIn D p.1}
      add_mem' := fun {p p'} hp hp' x hx => by
        rw [Prod.fst_add, Pi.add_apply, hp x hx, hp' x hx, add_zero]
      zero_mem' := fun x _ => by rw [Prod.fst_zero, Pi.zero_apply]
      smul_mem' := fun r p hp x hx => by
        rw [Prod.smul_fst, Pi.smul_apply, hp x hx, smul_zero] }
  have hM : ∀ p, p ∈ M ↔ SuppIn D p.1 := fun _ => Iff.rfl
  have hn1 : ∀ p : (Site N → ℝ) × (J → ℝ), 0 ≤ Real.sqrt (latH1 h p.1) := fun _ =>
    Real.sqrt_nonneg _
  have hn2 : ∀ p : (Site N → ℝ) × (J → ℝ), 0 ≤ Real.sqrt (∑ j, p.2 j ^ 2) := fun _ =>
    Real.sqrt_nonneg _
  have hR : 0 ≤ 2 * C * t := by positivity
  have hKR : 2 * (C * (η + K * (2 * C * t))) ≤ 1 := by
    have h1 : K * (2 * C * t) ≤ K * (2 * C * ε₀) := by gcongr
    have h2 : C * (η + K * (2 * C * t)) ≤ C * (ε₀ + K * (2 * C * ε₀)) := by gcongr
    linarith
  have hSz : ∀ (g : Site N → ℝ) (s : ℝ), 0 ≤ s → DualLe h D g s → q (S g) ≤ C * s := by
    intro g s hs hg
    rw [hq]
    exact (hsol g).2 s (S g) hs hg (hSol g).1 (hSol g).2.1 (hSol g).2.2
  -- The self-map.
  have hself : ∀ p ∈ M, q p ≤ 2 * C * t → S (F p) ∈ M ∧ q (S (F p)) ≤ 2 * C * t := by
    intro p hp hpq
    refine ⟨(hM _).2 (hSol _).1, ?_⟩
    rw [hq] at hpq
    have u1 := hn1 p
    have u2 := hn2 p
    set n₁ := Real.sqrt (latH1 h p.1)
    set n₂ := Real.sqrt (∑ j, p.2 j ^ 2)
    have hd := dualLe_add (dualLe_add (dualLe_add hf (dualLe_neg (hP₁ p.1 hp)))
      (dualLe_neg (hP₂ p.2))) (dualLe_neg (hP₃ p.2 p.1 hp))
    have hd' : DualLe h D (F p) (t + (η + K * (2 * C * t)) * (2 * C * t)) := by
      have e : F p = fun x => f x + -P₁ p.1 x + -P₂ p.2 x + -P₃ p.2 p.1 x := by
        funext x
        rw [hF]
        ring
      rw [e]
      refine dualLe_mono hd ?_
      have h1 : η * (n₁ + n₂) ≤ η * (2 * C * t) := mul_le_mul_of_nonneg_left hpq hη
      have h2 : n₂ * n₁ ≤ 2 * C * t * (2 * C * t) :=
        mul_le_mul (by linarith) (by linarith) u1 hR
      have h3 := mul_le_mul_of_nonneg_left h2 hK.le
      linarith
    refine (hSz _ _ (by positivity) hd').trans ?_
    have h4 := mul_le_mul_of_nonneg_right hKR (by positivity : 0 ≤ C * t)
    linarith
  -- The contraction.
  have hlip : ∀ p ∈ M, ∀ p' ∈ M, q p ≤ 2 * C * t → q p' ≤ 2 * C * t →
      q (S (F p) - S (F p')) ≤ 1 / 2 * q (p - p') := by
    intro p hp p' hp' hpq hpq'
    have hsub : SuppIn D (p' - p).1 := (hM _).1 (M.sub_mem hp' hp)
    have hsym : q (p - p') = q (p' - p) := by rw [← map_neg_eq_map, neg_sub]
    have u1 := hn1 (p' - p)
    have u2 := hn2 (p' - p)
    have v1 := hn1 p
    have v2 := hn2 p'
    have hd := dualLe_add (dualLe_add (dualLe_add (hP₁ _ hsub) (hP₂ (p' - p).2))
      (hP₃ (p' - p).2 p.1 hp)) (hP₃ p'.2 (p' - p).1 hsub)
    rw [hsym]
    have hqd := hq (p' - p)
    rw [hq] at hpq hpq'
    have hw1 := hn1 p'
    have hw2 := hn2 p
    set n₁ := Real.sqrt (latH1 h (p' - p).1)
    set n₂ := Real.sqrt (∑ j, (p' - p).2 j ^ 2)
    have hd' : DualLe h D (fun x => F p x - F p' x)
        ((η + K * (2 * C * t)) * q (p' - p)) := by
      have e : (fun x => F p x - F p' x) = fun x => P₁ (p' - p).1 x + P₂ (p' - p).2 x +
          P₃ (p' - p).2 p.1 x + P₃ p'.2 (p' - p).1 x := by
        funext x
        simp only [hF, Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply, Pi.sub_apply]
        ring
      rw [e]
      refine dualLe_mono hd ?_
      have h1 : n₂ * Real.sqrt (latH1 h p.1) ≤ n₂ * (2 * C * t) :=
        mul_le_mul_of_nonneg_left (by linarith) u2
      have h2 : Real.sqrt (∑ j, p'.2 j ^ 2) * n₁ ≤ 2 * C * t * n₁ :=
        mul_le_mul_of_nonneg_right (by linarith) u1
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK.le
      rw [hqd]
      linarith
    have hq1 : 0 ≤ q (p' - p) := apply_nonneg q _
    refine (hdiff _ _ _ (by positivity) hd').trans ?_
    have h4 := mul_le_mul_of_nonneg_right hKR hq1
    linarith
  obtain ⟨p, hpM, hpR, hpT, hpu⟩ := exists_fixed q hq0 M hR (fun p => S (F p)) hself hlip
  have hiff : ∀ p, (∀ x ∈ D, conjOp h W V p.1 x + (∑ j, p.2 j * χ j x) + P₁ p.1 x + P₂ p.2 x +
      P₃ p.2 p.1 x = f x) ↔ ∀ x ∈ D, conjOp h W V p.1 x + ∑ j, p.2 j * χ j x = F p x := by
    intro p
    refine forall₂_congr fun x _ => ?_
    rw [hF]
    constructor <;> intro h1 <;> linarith
  have hpS := hSol (F p)
  rw [hpT] at hpS
  refine ⟨p, ⟨hpS.1, hpS.2.1, by rw [← hq]; exact hpR, (hiff p).2 hpS.2.2⟩, ?_⟩
  rintro p' ⟨h1, h2, h3, h4⟩
  exact hpu p' h1 (by rw [hq]; exact h3) (hSuniq (F p') p' ⟨h1, h2, (hiff p').1 h4⟩).symm

end AndersonEdge.Packet
