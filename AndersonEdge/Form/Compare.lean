module

public import AndersonEdge.Form.Counter
public import AndersonEdge.Form.Identity
public import AndersonEdge.Form.Sobolev
public import AndersonEdge.Form.Weight

/-!
# Comparison of the local form with the free kinetic energy

The pathwise part of the proof of Proposition 10 [gauge:form]: a square `D` of side `m` is placed
in an auxiliary periodic square of side `N ≥ m + 2`, and the form is bounded by the two random
variables `T` and `U` of §3.2 [ext:2.2].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The potential on the auxiliary periodic square with lower left corner `a - (1, 1)`. -/
def auxNoise (a : Plane) (ω : Plane → ℝ) (y : Site N) : ℝ :=
  ω (a.1 - 1 + y.1.val, a.2 - 1 + y.2.val)

variable (N) in
/-- The site of the auxiliary periodic square that carries `x`. -/
def auxSite (a x : Plane) : Site N := ((x.1 - a.1 + 1 : ℤ), (x.2 - a.2 + 1 : ℤ))

/-- `T = ‖Y‖_{C^{3/4}}` with `Y = λN X`, §3.2 [ext:2.2]. -/
def gaugeT (lam : ℝ) (V : Site N → ℝ) : ℝ :=
  holderNorm (3 / 4) fun x => lam * N * gridField V x

/-- `U = σ² ‖Z‖_{H^{-1/4}}` with `σ = λN`, §3.2 [ext:2.2]. -/
def gaugeU (lam : ℝ) (V : Site N → ℝ) : ℝ :=
  (lam * N) ^ 2 * Real.sqrt (sobSq (-(1 / 4)) fun x : Site N =>
    ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ))

variable (N) in
/-- The multiplier `Y` of the proof of Proposition 10 [gauge:form], read on the plane. -/
def auxGauge (lam : ℝ) (a : Plane) (ω : Plane → ℝ) (x : Plane) : ℝ :=
  lam * N * gridField (auxNoise N a ω) (auxSite N a x)

/-! ### The embedding of the auxiliary square -/

/-- The site of the plane that carries `y` on the auxiliary periodic square with lower left corner
`a - (1, 1)`, §3.1 [ext:2.1]. -/
def compare_place (a : Plane) (y : Site N) : Plane := (a.1 - 1 + y.1.val, a.2 - 1 + y.2.val)

private lemma compare_site_place (a : Plane) (y : Site N) :
    auxSite N a (compare_place a y) = y := by
  refine Prod.ext ?_ ?_ <;> simp [auxSite, compare_place] <;> ring

private lemma compare_place_injective (a : Plane) :
    Function.Injective (compare_place a : Site N → Plane) :=
  Function.LeftInverse.injective (compare_site_place a)

private lemma compare_place_site (a x : Plane) :
    compare_place a (auxSite N a x) =
      (a.1 - 1 + (x.1 - a.1 + 1) % N, a.2 - 1 + (x.2 - a.2 + 1) % N) := by
  simp only [compare_place, auxSite, ZMod.val_intCast]

/-- A step of the plane is a step of the auxiliary periodic square. -/
private lemma compare_site_step (a : Plane) (y : Site N) :
    auxSite N a (compare_place a y + (1, 0)) = y + (1, 0) ∧
      auxSite N a (compare_place a y - (1, 0)) = y - (1, 0) ∧
      auxSite N a (compare_place a y + (0, 1)) = y + (0, 1) ∧
      auxSite N a (compare_place a y - (0, 1)) = y - (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [auxSite, compare_place] <;> ring

/-- Two representatives of one class agree when one lies in `[1, m]` and the other is at most one
step outside the period. -/
private lemma compare_mod {n b c p : ℤ} {m : ℕ} (hm : (m : ℤ) + 2 ≤ n) (h1 : b - 2 ≤ p)
    (h2 : p ≤ b - 1 + n) (hc : c = b - 1 + (p - b + 1) % n)
    (h : (b ≤ p ∧ p < b + m) ∨ (b ≤ c ∧ c < b + m)) : c = p := by
  have hn : 0 < n := by omega
  have e1 := Int.emod_nonneg (p - b + 1) hn.ne'
  have e2 := Int.emod_lt_of_pos (p - b + 1) hn
  have hd : n ∣ p - c := by
    have h3 := Int.dvd_self_sub_emod (x := p - b + 1) (m := n)
    have h4 : p - b + 1 - (p - b + 1) % n = p - c := by rw [hc]; ring
    rwa [h4] at h3
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

private lemma compare_mem_square {a x : Plane} {m : ℕ} :
    x ∈ square a m ↔ (a.1 ≤ x.1 ∧ x.1 < a.1 + m) ∧ (a.2 ≤ x.2 ∧ x.2 < a.2 + m) := by
  simp [square]

/-- A function supported in the square of side `m ≤ N - 2` is read on the periodic square at every
site at most one step outside the period. -/
private lemma compare_eval {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) {x : Plane} (h1 : a.1 - 2 ≤ x.1 ∧ x.1 ≤ a.1 - 1 + N)
    (h2 : a.2 - 2 ≤ x.2 ∧ x.2 ≤ a.2 - 1 + N) : v x = v (compare_place a (auxSite N a x)) := by
  have hm' : (m : ℤ) + 2 ≤ N := by exact_mod_cast hm
  rw [compare_place_site]
  set z : Plane := (a.1 - 1 + (x.1 - a.1 + 1) % N, a.2 - 1 + (x.2 - a.2 + 1) % N) with hz
  by_cases hx : x ∈ square a m
  · rw [compare_mem_square] at hx
    have e : z = x := Prod.ext (compare_mod hm' h1.1 h1.2 rfl (Or.inl hx.1))
      (compare_mod hm' h2.1 h2.2 rfl (Or.inl hx.2))
    rw [e]
  · by_cases hz' : z ∈ square a m
    · rw [compare_mem_square] at hz'
      have e : z = x := Prod.ext (compare_mod hm' h1.1 h1.2 rfl (Or.inr hz'.1))
        (compare_mod hm' h2.1 h2.2 rfl (Or.inr hz'.2))
      rw [e]
    · rw [hv x hx, hv z hz']

/-- The four neighbours of a site, read on the periodic square. -/
private lemma compare_eval_step {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) (y : Site N) :
    v (compare_place a y + (1, 0)) = v (compare_place a (y + (1, 0))) ∧
      v (compare_place a y - (1, 0)) = v (compare_place a (y - (1, 0))) ∧
      v (compare_place a y + (0, 1)) = v (compare_place a (y + (0, 1))) ∧
      v (compare_place a y - (0, 1)) = v (compare_place a (y - (0, 1))) := by
  have h1 : (y.1.val : ℤ) < N := by exact_mod_cast ZMod.val_lt y.1
  have h2 : (y.2.val : ℤ) < N := by exact_mod_cast ZMod.val_lt y.2
  obtain ⟨s1, s2, s3, s4⟩ := compare_site_step a y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← s1]
    refine compare_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_add, Prod.snd_add] <;> omega
  · rw [← s2]
    refine compare_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [← s3]
    refine compare_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_add, Prod.snd_add] <;> omega
  · rw [← s4]
    refine compare_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- A plane sum is a sum over the periodic square if the summand vanishes outside the square and
its left and lower layer. -/
private lemma compare_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {a : Plane} {m : ℕ}
    (hm : m + 2 ≤ N) {F : Plane → E}
    (hF : ∀ x, x ∉ square a m → x + (1, 0) ∉ square a m → x + (0, 1) ∉ square a m → F x = 0) :
    ∑' x, F x = ∑ y : Site N, F (compare_place a y) := by
  have hm' : (m : ℤ) + 2 ≤ N := by exact_mod_cast hm
  rw [← tsum_fintype (L := .unconditional _)]
  refine ((compare_place_injective a).tsum_eq fun x hx => ?_).symm
  have hbox : (a.1 - 1 ≤ x.1 ∧ x.1 < a.1 + m) ∧ (a.2 - 1 ≤ x.2 ∧ x.2 < a.2 + m) := by
    by_contra h
    refine hx (hF x ?_ ?_ ?_) <;> rw [compare_mem_square]
    · omega
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
  refine ⟨auxSite N a x, ?_⟩
  rw [compare_place_site, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)]
  exact Prod.ext (by ring) (by ring)

/-- The potential on the auxiliary square has the law of independent standard Gaussians. -/
theorem auxNoise_measurePreserving (a : Plane) :
    MeasurePreserving (auxNoise N a) planeLaw (noiseLaw N) := by
  have hmeas : Measurable (auxNoise N a) :=
    Measurable.of_eval fun y => measurable_pi_apply (compare_place a y)
  refine ⟨hmeas, ?_⟩
  rw [noiseLaw, ← Measure.infinitePi_eq_pi]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hset : auxNoise N a ⁻¹' (s : Set (Site N)).pi t =
      ((s.image (compare_place a) : Finset Plane) : Set Plane).pi fun x => t (auxSite N a x) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
      compare_site_place]
    rfl
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hset, planeLaw,
    Measure.infinitePi_pi _ fun x _ => ht _,
    Finset.prod_image fun x _ y _ h => compare_place_injective a h]
  simp only [compare_site_place]

/-! ### The multiplier -/

private lemma compare_exp_sub_le {a b T : ℝ} (ha : a ≤ T) (hb : b ≤ T) :
    |Real.exp a - Real.exp b| ≤ Real.exp T * |a - b| := by
  have key : ∀ {a b : ℝ}, a ≤ T → b ≤ a → |Real.exp a - Real.exp b| ≤ Real.exp T * |a - b| := by
    intro a b ha hba
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp a * Real.exp (b - a) = Real.exp b := by
      rw [← Real.exp_add, add_sub_cancel]
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hba)), abs_of_nonneg (sub_nonneg.2 hba)]
    calc Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by rw [← h2]; ring
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos a).le
      _ ≤ Real.exp T * (a - b) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (sub_nonneg.2 hba)
  rcases le_total b a with h | h
  · exact key ha h
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact key hb h

/-- The periodic distance of the classes of two integers is at most their distance. -/
private lemma compare_cyclicDist_le (p q : ℤ) : cyclicDist (p : ZMod N) q ≤ (p - q).natAbs := by
  have hval : ∀ z : ℤ, 0 ≤ z → ((z : ZMod N)).val ≤ z.natAbs := by
    intro z hz
    have h1 := ZMod.val_intCast (n := N) z
    have h2 : z % N ≤ z := by
      have h3 := Int.mul_ediv_add_emod z N
      have h4 := Int.ediv_nonneg hz (Int.natCast_nonneg N)
      nlinarith [mul_nonneg (Int.natCast_nonneg N) h4]
    omega
  rw [cyclicDist, ← Int.cast_sub, ← Int.cast_sub]
  rcases le_total q p with h | h
  · exact (min_le_left _ _).trans (hval _ (by omega))
  · exact (min_le_right _ _).trans ((hval _ (by omega)).trans (by omega))

private lemma compare_gridDist_le {h : ℝ} (hN : 1 ≤ h * N) (a x y : Plane) :
    gridDist (auxSite N a x) (auxSite N a y) ≤ h * planeDist x y := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hd : torusDist (auxSite N a x) (auxSite N a y) ≤ planeDist x y := by
    refine max_le_max ?_ ?_
    · refine (compare_cyclicDist_le _ _).trans (le_of_eq ?_)
      congr 1
      ring
    · refine (compare_cyclicDist_le _ _).trans (le_of_eq ?_)
      congr 1
      ring
  have hd' : (torusDist (auxSite N a x) (auxSite N a y) : ℝ) ≤ planeDist x y := by exact_mod_cast hd
  rw [gridDist, div_le_iff₀ hN0]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (planeDist x y)) (sub_nonneg.2 hN)]

private lemma compare_gaugeT_nonneg (lam : ℝ) (V : Site N → ℝ) : 0 ≤ gaugeT lam V := by
  have h := holderNorm_bounds (α := 3 / 4) (by norm_num) (fun x => lam * N * gridField V x) 0 0
  exact h.2.2.1.trans h.2.2.2

private lemma compare_gaugeU_nonneg (lam : ℝ) (V : Site N → ℝ) : 0 ≤ gaugeU lam V := by
  unfold gaugeU
  positivity

private lemma compare_abs_le (lam : ℝ) (V : Site N → ℝ) (x : Site N) :
    |lam * N * gridField V x| ≤ gaugeT lam V :=
  (holderNorm_bounds (α := 3 / 4) (by norm_num) (fun x => lam * N * gridField V x) x 0).1

set_option linter.unusedVariables false in
/-- Size and Hölder bound of the multiplier on `D`. -/
theorem auxGauge_bounds {lam h : ℝ} (hh : 0 < h) (hN : 1 ≤ h * N) {a : Plane} {m : ℕ}
    (hm : m + 2 ≤ N) (ω : Plane → ℝ) {x y : Plane} (hx : x ∈ square a m) (hy : y ∈ square a m) :
    |auxGauge N lam a ω x| ≤ gaugeT lam (auxNoise N a ω) ∧
      |Real.exp (auxGauge N lam a ω x) - Real.exp (auxGauge N lam a ω y)| ≤
        gaugeT lam (auxNoise N a ω) * Real.exp (gaugeT lam (auxNoise N a ω)) *
          (h * planeDist x y) ^ (3 / 4 : ℝ) := by
  set T := gaugeT lam (auxNoise N a ω) with hT
  have hT0 : 0 ≤ T := compare_gaugeT_nonneg lam _
  have hxT : |auxGauge N lam a ω x| ≤ T := compare_abs_le lam _ _
  have hyT : |auxGauge N lam a ω y| ≤ T := compare_abs_le lam _ _
  refine ⟨hxT, (compare_exp_sub_le (le_of_abs_le hxT) (le_of_abs_le hyT)).trans ?_⟩
  obtain ⟨-, h2, h3, h4⟩ := holderNorm_bounds (α := 3 / 4) (by norm_num)
    (fun z => lam * N * gridField (auxNoise N a ω) z) (auxSite N a x) (auxSite N a y)
  have hd0 : 0 ≤ gridDist (auxSite N a x) (auxSite N a y) := by
    unfold gridDist
    positivity
  have hdiff : |auxGauge N lam a ω x - auxGauge N lam a ω y| ≤
      T * (h * planeDist x y) ^ (3 / 4 : ℝ) :=
    h2.trans (mul_le_mul h4 (Real.rpow_le_rpow hd0 (compare_gridDist_le hN a x y) (by norm_num))
      (Real.rpow_nonneg hd0 _) hT0)
  calc Real.exp T * |auxGauge N lam a ω x - auxGauge N lam a ω y|
      ≤ Real.exp T * (T * (h * planeDist x y) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_pos T).le
    _ = T * Real.exp T * (h * planeDist x y) ^ (3 / 4 : ℝ) := by ring

/-! ### The form on the auxiliary square -/

private lemma compare_mass_eq {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) : mass v = ∑ y : Site N, ‖v (compare_place a y)‖ ^ 2 := by
  exact compare_tsum (a := a) hm (F := fun x => ‖v x‖ ^ 2) fun x hx _ _ => by simp [hv x hx]

private lemma compare_kinetic_eq (h : ℝ) {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) :
    kinetic h v = (h ^ 2)⁻¹ * gridEnergy fun y : Site N => v (compare_place a y) := by
  have e := compare_tsum (a := a) hm
    (F := fun x => ‖v (x + (1, 0)) - v x‖ ^ 2 + ‖v (x + (0, 1)) - v x‖ ^ 2)
    fun x h1 h2 h3 => by simp only [hv x h1, hv _ h2, hv _ h3, sub_zero, norm_zero]; norm_num
  unfold kinetic gridEnergy
  rw [e]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  obtain ⟨s1, -, s3, -⟩ := compare_eval_step hm hv y
  simp only [s1, s3]

private lemma compare_mulVec (M : ℝ) (V : Site N → ℝ) (u : Site N → ℂ) (y : Site N) :
    (hamiltonian M V).mulVec u y =
      u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)) +
        ((V y / Real.sqrt M : ℝ) : ℂ) * u y := by
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The form of `K_h` on functions supported in the square is the form of the periodic operator. -/
private lemma compare_localForm_torus (lam h : ℝ) (ω : Plane → ℝ) {a : Plane} {m : ℕ}
    (hm : m + 2 ≤ N) {u : Plane → ℂ} (hu : ∀ x ∉ square a m, u x = 0) :
    localForm lam h ω u = (h ^ 2)⁻¹ * (∑ y : Site N, star (u (compare_place a y)) *
      ((shiftedEdge lam : ℂ) * u (compare_place a y) -
        (hamiltonian (invDisorder lam) (auxNoise N a ω)).mulVec
          (fun z => u (compare_place a z)) y)).re := by
  rw [localForm, compare_tsum (a := a) hm fun x h1 _ _ => by simp [hu x h1]]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨s1, s2, s3, s4⟩ := compare_eval_step hm hu y
  rw [compare_mulVec, planeApply, s1, s2, s3, s4]
  rfl

/-- The weighted kinetic term of (3.6) [gauge:identity] for one function. -/
def compare_energy (Y : Site N → ℝ) (w : Site N → ℂ) : ℝ :=
  ∑ x, (Real.exp (Y x + Y (x + (1, 0))) * ‖w (x + (1, 0)) - w x‖ ^ 2 +
    Real.exp (Y x + Y (x + (0, 1))) * ‖w (x + (0, 1)) - w x‖ ^ 2)

private lemma compare_gaugeEnergy (Y : Site N → ℝ) (w : Site N → ℂ) :
    gaugeEnergy Y w w = (compare_energy Y w : ℂ) := by
  rw [gaugeEnergy, compare_energy, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul']
  push_cast
  ring

/-- The weighted mass `∑ e^{2Y} |w|² F`, with counting measure. -/
def compare_pair (Y F : Site N → ℝ) (w : Site N → ℂ) : ℝ :=
  ∑ x, Real.exp (2 * Y x) * ‖w x‖ ^ 2 * F x

/-- (3.6) [gauge:identity] in counting measure and the units of `K_h`, with `c_λ` in place of
`c_N`. -/
private lemma compare_identity {lam : ℝ} (hlam : 0 < lam) (h : ℝ) (ω : Plane → ℝ) {a : Plane}
    {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ} (hv : ∀ x ∉ square a m, v x = 0)
    {V Y : Site N → ℝ} {w : Site N → ℂ} (hV : V = auxNoise N a ω)
    (hY : Y = fun y => lam * N * gridField V y) (hw : w = fun y => v (compare_place a y)) :
    localForm lam h ω (gaugeMul (auxGauge N lam a ω) v) =
      (h ^ 2)⁻¹ * (compare_energy Y w -
        ((N : ℝ) ^ 2)⁻¹ * (compare_pair Y Y w +
          compare_pair Y (fun x => (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N)) w +
          compare_pair Y (gridRem Y) w) +
        lam ^ 2 * (edgeShift lam - gridCounter N) * compare_pair Y (fun _ => 1) w) := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hu : ∀ x ∉ square a m, gaugeMul (auxGauge N lam a ω) v x = 0 := fun x hx => by
    simp [gaugeMul, hv x hx]
  have hval : ∀ y : Site N, gaugeMul (auxGauge N lam a ω) v (compare_place a y) =
      (Real.exp (Y y) : ℂ) * w y := fun y => by
    simp only [gaugeMul, auxGauge, compare_site_place, hY, hw, hV]
  have key := gauge_identity hlam V w
  have hYe : ∀ y, lam * N * gridField V y = Y y := fun y => by rw [hY]
  simp only [hYe] at key
  rw [compare_gaugeEnergy, Finset.mul_sum] at key
  have hterm : ∀ y : Site N, star ((Real.exp (Y y) : ℂ) * w y) *
      ((shiftedEdge lam : ℂ) * ((Real.exp (Y y) : ℂ) * w y) -
        (hamiltonian (invDisorder lam) V).mulVec (fun z => (Real.exp (Y z) : ℂ) * w z) y) =
      ((N : ℂ) ^ 2)⁻¹ * (star ((Real.exp (Y y) : ℂ) * w y) *
        ((N : ℂ) ^ 2 * (((4 + lam ^ 2 * gridCounter N : ℝ) : ℂ) * ((Real.exp (Y y) : ℂ) * w y) -
          (hamiltonian (invDisorder lam) V).mulVec
            (fun z => (Real.exp (Y z) : ℂ) * w z) y))) +
      ((lam ^ 2 * (edgeShift lam - gridCounter N) *
        (Real.exp (2 * Y y) * ‖w y‖ ^ 2 * 1) : ℝ) : ℂ) := by
    intro y
    have e1 : ((Real.exp (2 * Y y) * ‖w y‖ ^ 2 : ℝ) : ℂ) =
        star ((Real.exp (Y y) : ℂ) * w y) * ((Real.exp (Y y) : ℂ) * w y) := by
      rw [Complex.star_def, Complex.conj_mul', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, two_mul, Real.exp_add]
      push_cast
      ring
    rw [mul_one, Complex.ofReal_mul (lam ^ 2 * _), e1, mul_left_comm (((N : ℂ) ^ 2)⁻¹),
      inv_mul_cancel_left₀ hN, shiftedEdge]
    push_cast
    ring
  rw [compare_localForm_torus lam h ω hm hu]
  simp only [hval, ← hV]
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, key, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hsplit : ∑ x, Real.exp (2 * Y x) * ‖w x‖ ^ 2 *
      (Y x + (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N) + gridRem Y x) =
      compare_pair Y Y w +
        compare_pair Y (fun x => (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N)) w +
        compare_pair Y (gridRem Y) w := by
    simp only [compare_pair, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hreal : ∀ p q r t : ℝ, ((p : ℂ) - ((N : ℂ) ^ 2)⁻¹ * (q : ℂ) + (r : ℂ)).re =
      p - ((N : ℝ) ^ 2)⁻¹ * q + r := by
    intro p q r _
    have e : (p : ℂ) - ((N : ℂ) ^ 2)⁻¹ * (q : ℂ) + (r : ℂ) =
        ((p - ((N : ℝ) ^ 2)⁻¹ * q + r : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]
  rw [hreal _ _ _ 0, hsplit]
  rfl

/-! ### The error terms -/

/-- A potential bounded by `R` costs `R e^{2T}` times the mass. -/
private lemma compare_pair_le {Y F : Site N → ℝ} {T R : ℝ} (hY : ∀ x, |Y x| ≤ T)
    (hF : ∀ x, |F x| ≤ R) (w : Site N → ℂ) :
    |compare_pair Y F w| ≤ Real.exp (2 * T) * R * ∑ x, ‖w x‖ ^ 2 := by
  rw [compare_pair, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 : Real.exp (2 * Y x) ≤ Real.exp (2 * T) :=
    Real.exp_le_exp.2 (by linarith [le_of_abs_le (hY x)])
  calc Real.exp (2 * Y x) * ‖w x‖ ^ 2 * |F x| ≤ Real.exp (2 * T) * ‖w x‖ ^ 2 * R :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hF x) (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- The weight in the kinetic term lies between `e^{-2T}` and `1 ± 2T e^{2T}`. -/
private lemma compare_energy_bounds {Y : Site N → ℝ} {T : ℝ} (hY : ∀ x, |Y x| ≤ T)
    (w : Site N → ℂ) :
    Real.exp (-(2 * T)) * gridEnergy w ≤ compare_energy Y w ∧
      |compare_energy Y w - gridEnergy w| ≤ Real.exp (2 * T) * (2 * T) * gridEnergy w := by
  have hs : ∀ x y, |Y x + Y y| ≤ 2 * T := fun x y =>
    (abs_add_le _ _).trans (by linarith [hY x, hY y])
  have hT : 0 ≤ 2 * T := (abs_nonneg _).trans (hs 0 0)
  have h1 : ∀ x y, Real.exp (-(2 * T)) ≤ Real.exp (Y x + Y y) := fun x y =>
    Real.exp_le_exp.2 (abs_le.1 (hs x y)).1
  have h2 : ∀ x y, |Real.exp (Y x + Y y) - 1| ≤ Real.exp (2 * T) * (2 * T) := by
    intro x y
    have h := compare_exp_sub_le (le_of_abs_le (hs x y)) hT
    rw [Real.exp_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hs x y) (Real.exp_pos _).le)
  constructor
  · rw [gridEnergy, compare_energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (h1 _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (h1 _ _) (sq_nonneg _))
  · rw [gridEnergy, compare_energy, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have e : ∀ p q r t : ℝ, p * r + q * t - (r + t) = (p - 1) * r + (q - 1) * t := by
      intro p q r t
      ring
    rw [e, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖_‖)] <;>
      exact mul_le_mul_of_nonneg_right (h2 _ _) (sq_nonneg _)

private lemma compare_sobSq_nonneg (α : ℝ) (f : Site N → ℂ) : 0 ≤ sobSq α f := by
  unfold sobSq freqSq
  positivity

/-- The term of (3.6) [gauge:identity] that contains `Z`, by duality and (3.10) [gauge:dual]. -/
private lemma compare_quad_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (lam : ℝ) (V : Site N → ℝ)
    (w : Site N → ℂ),
    |((N : ℝ) ^ 2)⁻¹ * compare_pair (fun y => lam * N * gridField V y)
        (fun x => (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N)) w| ≤
      C * Real.exp (4 * gaugeT lam V) * gaugeU lam V * sobSq (3 / 4) w := by
  obtain ⟨C₀, hC₀, hprod⟩ := sobSq_mul_le
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.2 hC₀, fun N _ lam V w => ?_⟩
  set Y : Site N → ℝ := fun y => lam * N * gridField V y with hY
  set f : Site N → ℂ := fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ) with hf
  set g : Site N → ℂ := fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) * star (w x) * w x with hg
  have hS := compare_sobSq_nonneg (3 / 4) w
  have hdual := sobSq_duality (1 / 4) f g
  have hg1 : Real.sqrt (sobSq (1 / 4) g) ≤
      Real.sqrt C₀ * Real.exp (4 * gaugeT lam V) * sobSq (3 / 4) w := by
    have h1 := hprod N (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) w w
    have h2 : holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) ≤
        Real.exp (4 * gaugeT lam V) := holderNorm_exp_le Y
    have h0 : 0 ≤ holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) :=
      (norm_nonneg ((Real.exp (2 * Y 0) : ℝ) : ℂ)).trans (holderNorm_bounds (α := 3 / 4)
        (by norm_num) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) 0 0).1
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    have e : (Real.sqrt C₀ * Real.exp (4 * gaugeT lam V) * sobSq (3 / 4) w) ^ 2 =
        C₀ * Real.exp (4 * gaugeT lam V) ^ 2 * sobSq (3 / 4) w * sobSq (3 / 4) w := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC₀.le]
      ring
    rw [e]
    have h3 := pow_le_pow_left₀ h0 h2 2
    gcongr
  have hpair : ((((N : ℝ) ^ 2)⁻¹ * compare_pair Y
      (fun x => (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N)) w : ℝ) : ℂ) =
      (((lam * N) ^ 2 : ℝ) : ℂ) * (((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * g x) := by
    rw [compare_pair, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : star (w x) * w x = ((‖w x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    rw [hf, hg]
    dsimp only
    rw [mul_assoc _ (star (w x)), e1, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hpair, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc (lam * N) ^ 2 * ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * g x‖
      ≤ (lam * N) ^ 2 * (Real.sqrt (sobSq (-(1 / 4)) f) *
          (Real.sqrt C₀ * Real.exp (4 * gaugeT lam V) * sobSq (3 / 4) w)) :=
        mul_le_mul_of_nonneg_left (hdual.trans
          (mul_le_mul_of_nonneg_left hg1 (Real.sqrt_nonneg _))) (sq_nonneg _)
    _ = Real.sqrt C₀ * Real.exp (4 * gaugeT lam V) * gaugeU lam V * sobSq (3 / 4) w := by
        rw [gaugeU]
        ring

private lemma compare_mass_nonneg (v : Plane → ℂ) : 0 ≤ mass v :=
  tsum_nonneg fun _ => by positivity

private lemma compare_kinetic_nonneg (h : ℝ) (v : Plane → ℂ) : 0 ≤ kinetic h v :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

/-- The interpolation of the `H^{3/4}` norm in the units of `K_h`; no power of `h` is left. -/
private lemma compare_interpolation {q b d : ℝ} (hq : 0 ≤ q) {w : Site N → ℂ}
    (hd : q * gridEnergy w = d) (hb : q * gridMass w ≤ b) (hd0 : 0 ≤ d) :
    q * sobSq (3 / 4) w ≤ (d + b) ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
  have h0 : sobSq 0 w = gridMass w := by
    rw [← gridHat_parseval]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.rpow_zero, one_mul]
  have hM : 0 ≤ gridMass w := h0 ▸ compare_sobSq_nonneg 0 w
  have hS := compare_sobSq_nonneg 1 w
  have h1 : q * sobSq 1 w ≤ d + b := by
    have := mul_le_mul_of_nonneg_left (sobSq_one_le w) hq
    rw [mul_add] at this
    linarith
  have hq1 : q = q ^ (3 / 4 : ℝ) * q ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hq (by norm_num) (by norm_num)]
    norm_num
  calc q * sobSq (3 / 4) w
      ≤ q * (sobSq 1 w ^ (3 / 4 : ℝ) * sobSq 0 w ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sobSq_interpolation w) hq
    _ = (q ^ (3 / 4 : ℝ) * q ^ (1 / 4 : ℝ)) *
          (sobSq 1 w ^ (3 / 4 : ℝ) * gridMass w ^ (1 / 4 : ℝ)) := by rw [← hq1, h0]
    _ = (q * sobSq 1 w) ^ (3 / 4 : ℝ) * (q * gridMass w) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hq hS, Real.mul_rpow hq hM]
        ring
    _ ≤ (d + b) ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
        have h2 : 0 ≤ q * gridMass w := mul_nonneg hq hM
        exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg hq hS) h1 (by norm_num))
          (Real.rpow_le_rpow h2 hb (by norm_num)) (Real.rpow_nonneg h2 _)
          (Real.rpow_nonneg (by linarith) _)

/-- Young's inequality with exponents `4/3` and `4`. -/
private lemma compare_young {A b X η : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hX : 0 ≤ X) (hη : 0 < η) :
    X * (A ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ)) ≤ η * A + (η ^ 3)⁻¹ * X ^ 4 * b := by
  have hη3 : 0 ≤ (η ^ 3)⁻¹ := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4) (by norm_num)
    (by norm_num) (mul_nonneg hη.le hA) (mul_nonneg (mul_nonneg hη3 (pow_nonneg hX 4)) hb)
    (by norm_num)
  have e1 : (X ^ 4) ^ (1 / 4 : ℝ) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  have e2 : η ^ (3 / 4 : ℝ) * ((η ^ 3)⁻¹) ^ (1 / 4 : ℝ) = 1 := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast η 3, ← Real.rpow_mul hη.le,
      ← Real.rpow_neg hη.le, ← Real.rpow_add hη]
    norm_num
  rw [Real.mul_rpow hη.le hA, Real.mul_rpow (mul_nonneg hη3 (pow_nonneg hX 4)) hb,
    Real.mul_rpow hη3 (pow_nonneg hX 4), e1] at h
  have e3 : η ^ (3 / 4 : ℝ) * A ^ (3 / 4 : ℝ) * (((η ^ 3)⁻¹) ^ (1 / 4 : ℝ) * X * b ^ (1 / 4 : ℝ)) =
      (η ^ (3 / 4 : ℝ) * ((η ^ 3)⁻¹) ^ (1 / 4 : ℝ)) *
        (X * (A ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ))) := by ring
  rw [e3, e2, one_mul] at h
  have h1 := mul_nonneg hη.le hA
  have h2 := mul_nonneg (mul_nonneg hη3 (pow_nonneg hX 4)) hb
  linarith

/-- The form as a kinetic part `k`, the term `z` that contains `Z`, and the terms `r` bounded by
the mass: the estimates common to (3.2) [gauge:close] and (3.3) [gauge:moment-form]. -/
private lemma compare_split {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam → 1 ≤ s → 1 ≤ lam * Real.sqrt s * N →
      lam * Real.sqrt s * N ≤ K → ∀ (a : Plane) (m : ℕ), m + 2 ≤ N → ∀ (ω : Plane → ℝ)
      (v : Plane → ℂ), (∀ x ∉ square a m, v x = 0) → ∃ k z r : ℝ,
        localForm lam (lam * Real.sqrt s) ω (gaugeMul (auxGauge N lam a ω) v) = k - z + r ∧
        Real.exp (-(2 * gaugeT lam (auxNoise N a ω))) * kinetic (lam * Real.sqrt s) v ≤ k ∧
        |k - kinetic (lam * Real.sqrt s) v| ≤ Real.exp (2 * gaugeT lam (auxNoise N a ω)) *
          (2 * gaugeT lam (auxNoise N a ω)) * kinetic (lam * Real.sqrt s) v ∧
        |z| ≤ C * Real.exp (4 * gaugeT lam (auxNoise N a ω)) * gaugeU lam (auxNoise N a ω) *
          ((kinetic (lam * Real.sqrt s) v + mass v) ^ (3 / 4 : ℝ) * mass v ^ (1 / 4 : ℝ)) ∧
        |r| ≤ Real.exp (3 * gaugeT lam (auxNoise N a ω)) * (gaugeT lam (auxNoise N a ω) +
          gaugeT lam (auxNoise N a ω) ^ 3 + C * ((1 + Real.log s) / s)) * mass v := by
  obtain ⟨C₀, hC₀, hquad⟩ := compare_quad_le
  obtain ⟨C₁, hC₁, hoff⟩ := gridCounter_offset hK
  refine ⟨C₀ + C₁ + 1, by positivity, fun lam s N _ hlam hs h1 h2 a m hm ω v hv => ?_⟩
  set h := lam * Real.sqrt s with hh
  set V := auxNoise N a ω with hV
  set Y : Site N → ℝ := fun y => lam * N * gridField V y with hY
  set w : Site N → ℂ := fun y => v (compare_place a y) with hw
  set T := gaugeT lam V with hT
  have hs0 : 0 < s := one_pos.trans_le hs
  have hh0 : 0 < h := mul_pos hlam (Real.sqrt_pos.2 hs0)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hT0 : 0 ≤ T := compare_gaugeT_nonneg lam V
  have hU0 := compare_gaugeU_nonneg lam V
  have hYT : ∀ x, |Y x| ≤ T := compare_abs_le lam V
  have hb0 := compare_mass_nonneg v
  have hd0 := compare_kinetic_nonneg h v
  have hmass : ∑ y, ‖w y‖ ^ 2 = mass v := (compare_mass_eq hm hv).symm
  have hkin : (h ^ 2)⁻¹ * gridEnergy w = kinetic h v := (compare_kinetic_eq h hm hv).symm
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs
  have hq0 : 0 ≤ (h ^ 2)⁻¹ := by positivity
  have hunit : (h ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ ≤ 1 := by
    rw [← mul_inv, ← mul_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hcoup : (h ^ 2)⁻¹ * lam ^ 2 = s⁻¹ := by
    rw [hh, mul_pow, Real.sq_sqrt hs0.le]
    field_simp
  have hrem : ∀ x, |gridRem Y x| ≤ Real.exp T * T ^ 3 := by
    intro x
    obtain ⟨-, -, hS0, hST⟩ := holderNorm_bounds (α := 3 / 4) (by norm_num) Y x x
    have hpow : (N : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hp0 : 0 ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hN0.le _
    have hST' : holderSemi (3 / 4) Y ≤ T := hST
    calc |gridRem Y x| ≤ Real.exp (holderSemi (3 / 4) Y) * holderSemi (3 / 4) Y ^ 3 *
          (N : ℝ) ^ (-(1 / 4) : ℝ) := gridRem_le Y x
      _ ≤ Real.exp (holderSemi (3 / 4) Y) * holderSemi (3 / 4) Y ^ 3 :=
          mul_le_of_le_one_right (by positivity) hpow
      _ ≤ Real.exp T * T ^ 3 := by gcongr
  obtain ⟨hE1, hE2⟩ := compare_energy_bounds hYT w
  set F₂ : Site N → ℝ :=
    fun x => (lam * N) ^ 2 * (gridQuad (gridField V) x - gridCounter N) with hF₂
  have hZ := hquad N lam V w
  have hPY := compare_pair_le hYT hYT w
  have hPR := compare_pair_le hYT hrem w
  have hP1 := compare_pair_le (F := fun _ => 1) hYT (fun _ => (abs_one).le) w
  rw [hmass] at hPY hPR hP1
  refine ⟨(h ^ 2)⁻¹ * compare_energy Y w, (h ^ 2)⁻¹ * (((N : ℝ) ^ 2)⁻¹ * compare_pair Y F₂ w),
    -((h ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ * (compare_pair Y Y w + compare_pair Y (gridRem Y) w)) +
      s⁻¹ * (edgeShift lam - gridCounter N) * compare_pair Y (fun _ => 1) w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [compare_identity hlam h ω hm hv hV hY hw, ← hcoup]
    ring
  · rw [← hkin, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hE1 hq0
  · rw [← hkin, ← mul_sub, abs_mul, abs_of_nonneg hq0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hE2 hq0
  · have hint := compare_interpolation (b := mass v) hq0 hkin (by
      rw [gridMass, hmass, ← mul_assoc]
      exact mul_le_of_le_one_left hb0 hunit) hd0
    rw [abs_mul, abs_of_nonneg hq0]
    calc (h ^ 2)⁻¹ * |((N : ℝ) ^ 2)⁻¹ * compare_pair Y F₂ w|
        ≤ (h ^ 2)⁻¹ * (C₀ * Real.exp (4 * T) * gaugeU lam V * sobSq (3 / 4) w) :=
          mul_le_mul_of_nonneg_left hZ hq0
      _ = C₀ * Real.exp (4 * T) * gaugeU lam V * ((h ^ 2)⁻¹ * sobSq (3 / 4) w) := by ring
      _ ≤ (C₀ + C₁ + 1) * Real.exp (4 * T) * gaugeU lam V * _ :=
          mul_le_mul (by gcongr; linarith) hint
            (mul_nonneg hq0 (compare_sobSq_nonneg _ w)) (by positivity)
  · set L := (1 + Real.log s) / s with hL
    have hL0 : 0 ≤ L := by positivity
    have hoff' : |s⁻¹ * (edgeShift lam - gridCounter N)| ≤ (C₀ + C₁ + 1) * L := by
      have h3 := hoff lam s N hlam hs h1 h2
      have h4 : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s⁻¹), abs_sub_comm, ← div_eq_inv_mul]
      refine h3.trans ?_
      rw [hL, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hs0.le
      nlinarith [mul_le_mul_of_nonneg_right h4 hlog, mul_nonneg hC₀.le hlog,
        mul_nonneg hC₁.le hlog]
    have he3 : Real.exp (3 * T) = Real.exp (2 * T) * Real.exp T := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he23 : Real.exp (2 * T) ≤ Real.exp (3 * T) := Real.exp_le_exp.2 (by linarith)
    have hsum : |(h ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ *
        (compare_pair Y Y w + compare_pair Y (gridRem Y) w)| ≤
        Real.exp (3 * T) * (T + T ^ 3) * mass v := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹)]
      refine (mul_le_of_le_one_left (abs_nonneg _) hunit).trans ((abs_add_le _ _).trans ?_)
      have h5 : Real.exp (2 * T) * T * mass v ≤ Real.exp (3 * T) * T * mass v := by gcongr
      have h6 : Real.exp (2 * T) * (Real.exp T * T ^ 3) * mass v =
          Real.exp (3 * T) * T ^ 3 * mass v := by rw [he3]; ring
      rw [h6] at hPR
      linarith
    have hone : |s⁻¹ * (edgeShift lam - gridCounter N) * compare_pair Y (fun _ => 1) w| ≤
        Real.exp (3 * T) * ((C₀ + C₁ + 1) * L) * mass v := by
      rw [abs_mul]
      calc _ ≤ (C₀ + C₁ + 1) * L * (Real.exp (2 * T) * 1 * mass v) :=
            mul_le_mul hoff' hP1 (abs_nonneg _) (by positivity)
        _ ≤ (C₀ + C₁ + 1) * L * (Real.exp (3 * T) * 1 * mass v) := by gcongr
        _ = _ := by ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith

/-! ### The two comparisons -/

/-- The error bound in the proof of (3.2) [gauge:close]. -/
theorem auxGauge_close {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam → 1 ≤ s → 1 ≤ lam * Real.sqrt s * N →
      lam * Real.sqrt s * N ≤ K → ∀ (a : Plane) (m : ℕ), m + 2 ≤ N → ∀ (ω : Plane → ℝ)
      (v : Plane → ℂ), (∀ x ∉ square a m, v x = 0) →
        |localForm lam (lam * Real.sqrt s) ω (gaugeMul (auxGauge N lam a ω) v) -
            kinetic (lam * Real.sqrt s) v| ≤
          C * Real.exp (C * gaugeT lam (auxNoise N a ω)) *
            (gaugeT lam (auxNoise N a ω) + gaugeU lam (auxNoise N a ω) +
              gaugeT lam (auxNoise N a ω) ^ 3 + (1 + Real.log s) / s) *
            (kinetic (lam * Real.sqrt s) v + mass v) := by
  obtain ⟨C, hC, h⟩ := compare_split hK
  refine ⟨C + 4, by positivity, fun lam s N _ hlam hs h1 h2 a m hm ω v hv => ?_⟩
  obtain ⟨k, z, r, hf, -, hk, hz, hr⟩ := h lam s N hlam hs h1 h2 a m hm ω v hv
  have hT := compare_gaugeT_nonneg lam (auxNoise N a ω)
  have hU := compare_gaugeU_nonneg lam (auxNoise N a ω)
  have hb := compare_mass_nonneg v
  have hd := compare_kinetic_nonneg (lam * Real.sqrt s) v
  have hs0 : 0 < s := one_pos.trans_le hs
  have hL : 0 ≤ (1 + Real.log s) / s :=
    div_nonneg (by linarith [Real.log_nonneg hs]) hs0.le
  rw [hf]
  set T := gaugeT lam (auxNoise N a ω)
  set U := gaugeU lam (auxNoise N a ω)
  set d := kinetic (lam * Real.sqrt s) v
  set b := mass v
  set L := (1 + Real.log s) / s
  have hA : (d + b) ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) ≤ d + b := by
    calc (d + b) ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ)
        ≤ (d + b) ^ (3 / 4 : ℝ) * (d + b) ^ (1 / 4 : ℝ) := by
          gcongr
          linarith
      _ = d + b := by
          rw [← Real.rpow_add_of_nonneg (add_nonneg hd hb) (by norm_num) (by norm_num)]
          norm_num
  have hexp : ∀ c : ℝ, c ≤ 4 → Real.exp (c * T) ≤ Real.exp ((C + 4) * T) := fun c hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hT)
  set E := Real.exp ((C + 4) * T)
  have hE : 0 < E := Real.exp_pos _
  have b1 : |k - d| ≤ E * (2 * T) * (d + b) := hk.trans (by
    have := hexp 2 (by norm_num)
    gcongr
    linarith)
  have b2 : |z| ≤ C * E * U * (d + b) := hz.trans (by
    have := hexp 4 le_rfl
    gcongr)
  have b3 : |r| ≤ E * (T + T ^ 3 + C * L) * (d + b) := hr.trans (by
    have := hexp 3 (by norm_num)
    gcongr
    linarith)
  have hsplit : |k - z + r - d| ≤ |k - d| + |z| + |r| := by
    have e : k - z + r - d = (k - d) - z + r := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  have hfin : 0 ≤ E * (d + b) * ((C + 1) * T + 4 * U + (C + 3) * T ^ 3 + 4 * L) := by positivity
  calc |k - z + r - d| ≤ |k - d| + |z| + |r| := hsplit
    _ ≤ E * (2 * T) * (d + b) + C * E * U * (d + b) + E * (T + T ^ 3 + C * L) * (d + b) :=
        add_le_add (add_le_add b1 b2) b3
    _ = (C + 4) * E * (T + U + T ^ 3 + L) * (d + b) -
          E * (d + b) * ((C + 1) * T + 4 * U + (C + 3) * T ^ 3 + 4 * L) := by ring
    _ ≤ _ := sub_le_self _ hfin

/-- The lower bound on all samples in the proof of (3.3) [gauge:moment-form]: half of the kinetic
term is kept and `U` enters with the power `4` of Young's inequality. -/
theorem auxGauge_lower {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam → 1 ≤ s → 1 ≤ lam * Real.sqrt s * N →
      lam * Real.sqrt s * N ≤ K → ∀ (a : Plane) (m : ℕ), m + 2 ≤ N → ∀ (ω : Plane → ℝ)
      (v : Plane → ℂ), (∀ x ∉ square a m, v x = 0) →
        Real.exp (-(2 * gaugeT lam (auxNoise N a ω))) / 2 * kinetic (lam * Real.sqrt s) v -
            C * Real.exp (C * gaugeT lam (auxNoise N a ω)) *
              (1 + gaugeU lam (auxNoise N a ω) ^ 4 + gaugeT lam (auxNoise N a ω) ^ 3) * mass v ≤
          localForm lam (lam * Real.sqrt s) ω (gaugeMul (auxGauge N lam a ω) v) := by
  obtain ⟨C, hC, h⟩ := compare_split hK
  refine ⟨22 + C + 8 * C ^ 4, by positivity, fun lam s N _ hlam hs h1 h2 a m hm ω v hv => ?_⟩
  obtain ⟨k, z, r, hf, hk, -, hz, hr⟩ := h lam s N hlam hs h1 h2 a m hm ω v hv
  have hT := compare_gaugeT_nonneg lam (auxNoise N a ω)
  have hU := compare_gaugeU_nonneg lam (auxNoise N a ω)
  have hb := compare_mass_nonneg v
  have hd := compare_kinetic_nonneg (lam * Real.sqrt s) v
  have hs0 : 0 < s := one_pos.trans_le hs
  have hL : (1 + Real.log s) / s ≤ 1 := by
    rw [div_le_one hs0]
    linarith [Real.log_le_sub_one_of_pos hs0]
  rw [hf]
  set T := gaugeT lam (auxNoise N a ω)
  set U := gaugeU lam (auxNoise N a ω)
  set d := kinetic (lam * Real.sqrt s) v
  set b := mass v
  set L := (1 + Real.log s) / s
  set B := 22 + C + 8 * C ^ 4 with hB
  have hC4 : 0 < C ^ 4 := by positivity
  have hB22 : 22 ≤ B := by linarith
  have hexp : ∀ c : ℝ, c ≤ 22 → Real.exp (c * T) ≤ Real.exp (B * T) := fun c hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hT)
  have hyoung := compare_young (A := d + b) (b := b) (X := C * Real.exp (4 * T) * U)
    (η := Real.exp (-(2 * T)) / 2) (add_nonneg hd hb) hb (by positivity) (by positivity)
  have hcoef : ((Real.exp (-(2 * T)) / 2) ^ 3)⁻¹ * (C * Real.exp (4 * T) * U) ^ 4 =
      8 * C ^ 4 * U ^ 4 * Real.exp (22 * T) := by
    have e1 : (Real.exp (-(2 * T))) ^ 3 = (Real.exp (6 * T))⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (4 * T) ^ 4 = Real.exp (16 * T) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have e3 : Real.exp (22 * T) = Real.exp (6 * T) * Real.exp (16 * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_pow, e1, mul_pow, mul_pow, e2, e3, inv_div, div_inv_eq_mul]
    ring
  rw [hcoef] at hyoung
  have hE22 := hexp 22 le_rfl
  have hE3 := hexp 3 (by norm_num)
  have hE1 : 1 ≤ Real.exp (B * T) := Real.one_le_exp (mul_nonneg (by linarith) hT)
  have hη1 : Real.exp (-(2 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set E := Real.exp (B * T)
  have hE : 0 < E := Real.exp_pos _
  have hT3 : T ≤ 1 + T ^ 3 := by nlinarith [sq_nonneg (T - 1), mul_nonneg hT (sq_nonneg (T - 1))]
  have m1 : Real.exp (-(2 * T)) / 2 * b ≤ E * 1 * b :=
    mul_le_mul_of_nonneg_right (by linarith) hb
  have m2 : 8 * C ^ 4 * U ^ 4 * Real.exp (22 * T) * b ≤ E * (8 * C ^ 4 * U ^ 4) * b := by
    rw [mul_comm E]
    gcongr
  have m3 : |r| ≤ E * (1 + T ^ 3 + T ^ 3 + C) * b := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hb)
    have h5 : C * L ≤ C := mul_le_of_le_one_right hC.le hL
    calc Real.exp (3 * T) * (T + T ^ 3 + C * L)
        ≤ Real.exp (3 * T) * (1 + T ^ 3 + T ^ 3 + C) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ E * (1 + T ^ 3 + T ^ 3 + C) := mul_le_mul_of_nonneg_right hE3 (by positivity)
  have hfin : 0 ≤ E * b * (20 + 8 * C ^ 4 + (22 + C) * U ^ 4 + (20 + C + 8 * C ^ 4) * T ^ 3) := by
    positivity
  have hsum : E * 1 * b + E * (8 * C ^ 4 * U ^ 4) * b + E * (1 + T ^ 3 + T ^ 3 + C) * b =
      B * E * (1 + U ^ 4 + T ^ 3) * b -
        E * b * (20 + 8 * C ^ 4 + (22 + C) * U ^ 4 + (20 + C + 8 * C ^ 4) * T ^ 3) := by
    rw [hB]
    ring
  have hz' := (le_abs_self z).trans hz
  have hr' := neg_abs_le r
  linarith

end AndersonEdge
