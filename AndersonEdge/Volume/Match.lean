module

public import AndersonEdge.Curve.Plane
public import AndersonEdge.Volume.Project
public import AndersonEdge.Volume.Transplant

/-!
# The matching of states between two tori

The matching of §69.4 [ss:limit:4] with the curves and the local masses of a matched pair. The
source is a localized solution of the equation in a ball of the plane: a state of a torus, of a
box, or of the plane. The two tori may have different sides and different signs of the bonds.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge


/-- The `ℓ²` norm of a vector with finitely many entries. -/
local notation "nrm " ψ:max => vecOn ψ Finset.univ

/-- The `ℓ²` norm of a function on the plane. -/
local notation "pnrm " ψ:max => Real.sqrt (∑' y : Plane, ‖ψ y‖ ^ 2)

/-! ### Norms -/

/-- A vector close to a unit vector is nonzero and close to its normalization. -/
private theorem match_normalize_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f φ : E} {τ : ℝ} (hf : ‖f‖ = 1) (h : ‖f - φ‖ ≤ τ) (hτ : τ < 1) :
    0 < ‖φ‖ ∧ ‖((‖φ‖⁻¹ : ℝ) : ℂ) • φ‖ = 1 ∧ ‖φ - ((‖φ‖⁻¹ : ℝ) : ℂ) • φ‖ ≤ τ := by
  have h1 : |‖φ‖ - 1| ≤ τ := by
    rw [← hf, abs_sub_comm]; exact (abs_norm_sub_norm_le f φ).trans h
  have h2 : 0 < ‖φ‖ := by have := (abs_le.1 h1).1; linarith
  refine ⟨h2, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']
  · have : φ - ((‖φ‖⁻¹ : ℝ) : ℂ) • φ = ((1 - ‖φ‖⁻¹ : ℝ) : ℂ) • φ := by
      push_cast; rw [sub_smul, one_smul]
    rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |1 - ‖φ‖⁻¹| * ‖φ‖ = |(1 - ‖φ‖⁻¹) * ‖φ‖| := by rw [abs_mul, abs_norm]
      _ = |‖φ‖ - 1| := by rw [sub_mul, inv_mul_cancel₀ h2.ne', one_mul]
      _ ≤ τ := h1

section

variable {n : Type*} [Fintype n]

/-- The norm of a vector is the Euclidean one. -/
private theorem match_norm_eq (ψ : n → ℂ) : nrm ψ = ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq, vecOn]

/-- The triangle inequality for differences. -/
private theorem match_norm_tri (ψ φ χ : n → ℂ) :
    nrm (ψ - χ) ≤ nrm (ψ - φ) + nrm (φ - χ) := by
  simp only [match_norm_eq, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The norm of a difference is symmetric. -/
private theorem match_norm_comm (ψ φ : n → ℂ) : nrm (ψ - φ) = nrm (φ - ψ) := by
  simp only [match_norm_eq, WithLp.toLp_sub]; exact norm_sub_rev _ _

/-- The norm is nonnegative. -/
private theorem match_norm_nonneg (ψ : n → ℂ) : 0 ≤ nrm ψ := Real.sqrt_nonneg _

omit [Fintype n] in
/-- The square of the norm on a set is the mass of the set. -/
private theorem match_vecOn_sq (ψ : n → ℂ) (S : Finset n) : vecOn ψ S ^ 2 = ∑ x ∈ S, ‖ψ x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

/-- Norm one means total mass one. -/
private theorem match_norm_one_iff (ψ : n → ℂ) : nrm ψ = 1 ↔ ∑ x, ‖ψ x‖ ^ 2 = 1 := by
  rw [← match_vecOn_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [match_norm_nonneg ψ]

/-- A vector close to a unit vector is close to a multiple of norm one. -/
private theorem match_norm_normalize {f φ : n → ℂ} {τ : ℝ} (hf : nrm f = 1)
    (h : nrm (f - φ) ≤ τ) (hτ : τ < 1) :
    ∃ c : ℂ, nrm (c • φ) = 1 ∧ nrm (φ - c • φ) ≤ τ := by
  simp only [match_norm_eq, WithLp.toLp_sub, WithLp.toLp_smul] at *
  obtain ⟨-, h1, h2⟩ := match_normalize_close hf h hτ
  exact ⟨_, h1, h2⟩

omit [Fintype n] in
/-- The norm on a set is monotone in the set. -/
private theorem match_vecOn_mono (ψ : n → ℂ) {S T : Finset n} (h : S ⊆ T) : vecOn ψ S ≤ vecOn ψ T :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity)

/-- The norms of two vectors on one set differ by at most the norm of the difference. -/
private theorem match_vecOn_sub_le (ψ φ : n → ℂ) (S : Finset n) :
    |vecOn ψ S - vecOn φ S| ≤ nrm (ψ - φ) := by
  classical
  have e : ∀ χ : n → ℂ, vecOn χ S = nrm (fun x => if x ∈ S then χ x else 0) := fun χ => by
    unfold vecOn
    refine congrArg Real.sqrt ?_
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S) (fun x hx => ?_) fun x hx => ?_
    · simp [(Finset.mem_sdiff.1 hx).2]
    · simp [hx]
  rw [e, e]
  have h1 : |nrm (fun x => if x ∈ S then ψ x else 0) - nrm (fun x => if x ∈ S then φ x else 0)| ≤
      nrm ((fun x => if x ∈ S then ψ x else 0) - fun x => if x ∈ S then φ x else 0) := by
    simp only [match_norm_eq, WithLp.toLp_sub]; exact abs_norm_sub_norm_le _ _
  refine h1.trans ?_
  have : ((fun x => if x ∈ S then ψ x else 0) - fun x => if x ∈ S then φ x else 0) =
      fun x => if x ∈ S then (ψ - φ) x else 0 := by
    funext x; simp only [Pi.sub_apply]; split_ifs <;> simp
  rw [this, ← e]; exact match_vecOn_mono _ (Finset.subset_univ _)

/-- Masses on a set of two vectors of norm at most one. -/
private theorem match_mass_sub_le {ψ φ : n → ℂ} (hψ : nrm ψ ≤ 1) (hφ : nrm φ ≤ 1)
    (S : Finset n) : |(∑ x ∈ S, ‖ψ x‖ ^ 2) - ∑ x ∈ S, ‖φ x‖ ^ 2| ≤ 2 * nrm (ψ - φ) := by
  rw [← match_vecOn_sq, ← match_vecOn_sq, sq_sub_sq, abs_mul]
  have a := (match_vecOn_mono ψ (Finset.subset_univ S)).trans hψ
  have b := (match_vecOn_mono φ (Finset.subset_univ S)).trans hφ
  have a0 : 0 ≤ vecOn ψ S := Real.sqrt_nonneg _
  have b0 : 0 ≤ vecOn φ S := Real.sqrt_nonneg _
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) (match_vecOn_sub_le ψ φ S) (abs_nonneg _) (by norm_num)

end

/-- The norm on the plane is that of the space of square summable functions. -/
private theorem match_plane_eq {ψ : Plane → ℂ} (h : Memℓp ψ 2) :
    pnrm ψ = ‖(⟨ψ, h⟩ : lp (fun _ : Plane => ℂ) 2)‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp [Real.sqrt_eq_rpow]

/-- Membership in this space is summability of the squares. -/
private theorem match_memlp_summable {ψ : Plane → ℂ} : Memℓp ψ 2 ↔ Summable fun x => ‖ψ x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]; simp

/-- A unit vector on the plane has norm one. -/
private theorem match_plane_one_iff {ψ : Plane → ℂ} : IsUnitVec ψ ↔ Memℓp ψ 2 ∧ pnrm ψ = 1 := by
  unfold IsUnitVec; rw [Real.sqrt_eq_one]

/-- A function close to a unit vector is close to a multiple that is a unit vector. -/
private theorem match_plane_normalize {f φ : Plane → ℂ} {τ : ℝ} (hf : IsUnitVec f) (hφ : Memℓp φ 2)
    (h : pnrm (f - φ) ≤ τ) (hτ : τ < 1) :
    ∃ c : ℂ, IsUnitVec (c • φ) ∧ pnrm (φ - c • φ) ≤ τ := by
  have hf' := match_plane_one_iff.1 hf
  rw [match_plane_eq hf.1] at hf'
  rw [match_plane_eq (hf.1.sub hφ)] at h
  have h' : ‖(⟨f, hf.1⟩ : lp (fun _ : Plane => ℂ) 2) - ⟨φ, hφ⟩‖ ≤ τ := h
  obtain ⟨-, h1, h2⟩ := match_normalize_close hf'.2 h' hτ
  refine ⟨((‖(⟨φ, hφ⟩ : lp (fun _ : Plane => ℂ) 2)‖⁻¹ : ℝ) : ℂ),
    match_plane_one_iff.2 ⟨hφ.const_smul _, ?_⟩, ?_⟩
  · rw [match_plane_eq (hφ.const_smul _)]; exact h1
  · rw [match_plane_eq (hφ.sub (hφ.const_smul _))]; exact h2

/-- The triangle inequality on the plane. -/
private theorem match_plane_tri {ψ φ χ : Plane → ℂ} (h1 : Memℓp ψ 2) (h2 : Memℓp φ 2)
    (h3 : Memℓp χ 2) :
    pnrm (ψ - χ) ≤ pnrm (ψ - φ) + pnrm (φ - χ) := by
  rw [match_plane_eq (h1.sub h3), match_plane_eq (h1.sub h2), match_plane_eq (h2.sub h3)]
  have := norm_add_le ((⟨ψ, h1⟩ : lp (fun _ : Plane => ℂ) 2) - ⟨φ, h2⟩) (⟨φ, h2⟩ - ⟨χ, h3⟩)
  rwa [sub_add_sub_cancel] at this

/-! ### Lifts -/

section

variable {l : ℕ} [NeZero l]

/-- The lift of a difference. -/
private theorem match_lift_sub (sg : ℝ) (a : Site l) (f g : Site l → ℂ) :
    torusLift sg a f - torusLift sg a g = torusLift sg a (f - g) := by
  funext y; simp only [Pi.sub_apply, torusLift]; split_ifs <;> ring

/-- The lift of a multiple. -/
private theorem match_lift_smul (sg : ℝ) (a : Site l) (f : Site l → ℂ) (c : ℂ) :
    torusLift sg a (c • f) = c • torusLift sg a f := by
  funext y; simp only [Pi.smul_apply, smul_eq_mul, torusLift]; split_ifs <;> ring

/-- The lift keeps the norm. -/
private theorem match_lift_norm (sg : ℝ) (a : Site l) (f : Site l → ℂ) :
    pnrm (torusLift sg a f) = nrm f := by
  have := (torusLift_sum sg a f).2 fun _ => 1
  simp only [one_mul] at this
  rw [vecOn, this]

/-- The lift of a unit vector is a unit vector. -/
private theorem match_lift_unit (sg : ℝ) (a : Site l) {f : Site l → ℂ}
    (hf : ∑ x, ‖f x‖ ^ 2 = 1) : IsUnitVec (torusLift sg a f) :=
  match_plane_one_iff.2 ⟨(torusLift_sum sg a f).1, by
    rw [match_lift_norm]; exact (match_norm_one_iff f).2 hf⟩

end

/-- The error of the matching is at least the tail. -/
private theorem match_err_ge {h s W δ τ : ℝ} {r₁ r₂ : ℕ} (hh : 0 < h) (hs : 0 < s) (hW : 0 ≤ W)
    (hδ : 0 < δ) (hτ : 0 ≤ τ) (hr : r₁ < r₂) : τ ≤ matchErr h s W δ τ r₁ r₂ := by
  unfold matchErr
  have h1 : (r₁ : ℝ) < r₂ := by exact_mod_cast hr
  have : 0 ≤ W / (h * (r₂ - r₁) * s * δ) := by
    have : 0 < (r₂ : ℝ) - r₁ := by linarith
    positivity
  nlinarith

/-- The masses of a square summable function on the sites with a property are summable. -/
private theorem match_tsum_ite_mono {ψ : Plane → ℂ} (h : Memℓp ψ 2) (p : Plane → Prop)
    [DecidablePred p] : Summable fun y => if p y then ‖ψ y‖ ^ 2 else 0 :=
  (match_memlp_summable.1 h).of_nonneg_of_le (fun y => by split_ifs <;> positivity)
    fun y => by split_ifs <;> [exact le_rfl; positivity]

/-- The mass inside and outside a ball. -/
private theorem match_tsum_split {ψ : Plane → ℂ} (h : Memℓp ψ 2) (r : ℕ) :
    (∑' y, if planeDist y 0 ≤ r then ‖ψ y‖ ^ 2 else 0) +
      (∑' y, if r < planeDist y 0 then ‖ψ y‖ ^ 2 else 0) = ∑' y, ‖ψ y‖ ^ 2 := by
  rw [← (match_tsum_ite_mono h _).tsum_add (match_tsum_ite_mono h _)]
  refine tsum_congr fun y => ?_
  by_cases h1 : planeDist y 0 ≤ r
  · simp [h1, not_lt.2 h1]
  · simp [h1, not_le.1 h1]

/-- The restriction to a ball is square summable. -/
private theorem match_planeCut_mem {ψ : Plane → ℂ} (h : Memℓp ψ 2) (r : ℕ) :
    Memℓp (planeCut r ψ) 2 := by
  rw [match_memlp_summable]
  refine (match_tsum_ite_mono h fun y => planeDist y 0 ≤ r).congr fun y => ?_
  unfold planeCut; split_ifs <;> simp

/-- Masses on the torus of the transplant of a restricted function. -/
private theorem match_drop_sum {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l)
    {r : ℕ} (hr : 2 * r + 1 ≤ l) (ψ : Plane → ℂ) (S : Finset (Site l))
    (p : ℕ → Prop) [DecidablePred p] (hS : ∀ x, x ∈ S ↔ p (torusDist x a)) :
    vecOn (torusDrop sg a (planeCut r ψ)) S ^ 2 =
      ∑' y, if p (planeDist y 0) ∧ planeDist y 0 ≤ r then ‖ψ y‖ ^ 2 else 0 := by
  have h1 := (torusLift_sum sg a (torusDrop sg a (planeCut r ψ))).2 fun k => if p k then 1 else 0
  rw [torusLift_drop sg a hr fun y hy => by simp [planeCut, not_le.2 hy]] at h1
  rw [match_vecOn_sq]
  have h2 : ∑ x ∈ S, ‖torusDrop sg a (planeCut r ψ) x‖ ^ 2 =
      ∑ x, (if p (torusDist x a) then 1 else 0) * ‖torusDrop sg a (planeCut r ψ) x‖ ^ 2 := by
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S) (fun x hx => ?_) fun x hx => ?_
    · have := mt (hS x).2 (Finset.mem_sdiff.1 hx).2
      simp [this]
    · simp [(hS x).1 hx]
  rw [h2, ← h1]
  refine tsum_congr fun y => ?_
  unfold planeCut
  by_cases a1 : p (planeDist y 0) <;> by_cases a2 : planeDist y 0 ≤ r <;> simp [a1, a2]

/-- The curves of two unit vectors on the torus, §69.3 [ss:limit:3]. -/
private theorem match_torus_dist {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) {f g : Site l → ℂ}
    (hf : nrm f = 1) (hg : nrm g = 1) :
    dist (torusCurve h f) (torusCurve h g) ≤ 2 * nrm (f - g) := by
  have := torusCurve_dist hh ((match_norm_one_iff f).1 hf) ((match_norm_one_iff g).1 hg)
  simpa only [vecOn, Pi.sub_apply] using this

/-- The curves of two unit vectors on the plane, §69.3 [ss:limit:3]. -/
private theorem match_plane_dist {h : ℝ} (hh : 0 < h) {ψ φ : Plane → ℂ} (hψ : IsUnitVec ψ)
    (hφ : IsUnitVec φ) : dist (planeCurve h ψ) (planeCurve h φ) ≤ 2 * pnrm (ψ - φ) := by
  simpa only [Pi.sub_apply] using planeCurve_dist hh hψ hφ

/-! ### The three statements -/

/-- A state on the torus with norm at most `τ` outside a ball of radius `ρ`, `4ρ + 2 ≤ l`, has
almost the curve of its lift to the plane: "for radii through `R/25` every ball can be lifted; the
other balls have negligible mass", §69.4 [ss:limit:4]. -/
theorem torusCurve_tail {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) (sg : ℝ) (a : Site l) {ρ : ℕ}
    (hρ : 4 * ρ + 2 ≤ l) {f : Site l → ℂ} (hf : ∑ x, ‖f x‖ ^ 2 = 1) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    (ht : vecOn f (tball a ρ)ᶜ ≤ τ) :
    dist (torusCurve h f) (planeCurve h (torusLift sg a f)) ≤ 8 * τ := by
  have hf1 := (match_norm_one_iff f).2 hf
  set φ : Site l → ℂ := fun x => if x ∈ tball a ρ then f x else 0 with hφ
  have h1 : nrm (f - φ) ≤ τ := by
    refine le_trans (le_of_eq ?_) ht
    unfold vecOn
    refine congrArg Real.sqrt ?_
    rw [← Finset.sum_subset (Finset.subset_univ (tball a ρ)ᶜ)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [hφ, Finset.mem_compl.1 hx]
    · intro x _ hx
      have : x ∈ tball a ρ := by simpa using hx
      simp [hφ, this]
  obtain ⟨c, h2, h3⟩ := match_norm_normalize hf1 h1 (by linarith)
  have h4 : nrm (f - c • φ) ≤ 2 * τ := (match_norm_tri f φ _).trans (by linarith)
  have h5 : torusCurve h (c • φ) = planeCurve h (torusLift sg a (c • φ)) := by
    refine torusCurve_lift hh sg a hρ _ ((match_norm_one_iff _).1 h2) fun y hy => ?_
    have : y ∉ tball a ρ := by simp [tball, hy]
    simp [hφ, this]
  have h6 : dist (planeCurve h (torusLift sg a (c • φ))) (planeCurve h (torusLift sg a f)) ≤
      2 * nrm (c • φ - f) := by
    refine (match_plane_dist hh (match_lift_unit sg a ((match_norm_one_iff _).1 h2))
      (match_lift_unit sg a hf)).trans ?_
    rw [← match_lift_norm sg a (c • φ - f), ← match_lift_sub]
  have h7 := match_torus_dist hh hf1 h2
  have h8 := dist_triangle (torusCurve h f) (torusCurve h (c • φ)) (planeCurve h (torusLift sg a f))
  rw [match_norm_comm (c • φ) f] at h6
  rw [← h5] at h6
  linarith

/-- **The matching of a local solution on the plane with a state of a torus,**
§69.4 [ss:limit:4]. A unit vector `ψ` on the plane with norm at most `τ` outside radius `r₀` that
solves the equation at `u` inside radius `r₃`, and a torus whose field agrees with that of
`ψ` there: the torus has a state within `δ` of `u` whose curve, whose masses on the central balls
and whose values are those of `ψ` up to the error `matchErr`. -/
theorem local_match : ∃ C : ℝ, 0 < C ∧ ∀ sg h s W u δ τ : ℝ, IsEdgeSign sg → 0 < h → 20 * h ≤ s →
    s ≤ 1 → 1 ≤ W → u ≤ W → 0 < δ → δ ≤ 1 → 0 ≤ τ → ∀ r₀ r₁ r₂ r₃ : ℕ, r₀ + ⌈s / h⌉₊ < r₁ →
    r₁ < r₂ → r₂ + ⌈s / h⌉₊ < r₃ → ∀ (l : ℕ) [NeZero l], 4 * ⌈s / h⌉₊ + 2 ≤ l → 4 * r₁ + 2 ≤ l →
    2 * r₃ + 1 ≤ l → ∀ (a : Site l) (V : Site l → ℝ) (ω : Plane → ℝ) (ψ : Plane → ℂ), IsUnitVec ψ →
    (∑' y, if r₀ < planeDist y 0 then ‖ψ y‖ ^ 2 else 0) ≤ τ ^ 2 → LocalEq h ω u r₃ ψ →
    (∀ y, planeDist y 0 < r₃ → torusPull a V y = ω y) →
    (∀ x, r₁ ≤ torusDist x a → torusDist x a ≤ r₂ →
      FormGE (scaledK sg h 0 V) W (tball x ⌈s / h⌉₊)) →
    ∀ hK : (scaledK sg h 0 V).IsHermitian,
    (∀ i j, |hK.eigenvalues i - u| ≤ δ → |hK.eigenvalues j - u| ≤ δ → i = j) →
    C * matchErr h s W δ τ r₁ r₂ ≤ 1 →
      ∃ (i : Site l) (g : Site l → ℂ), |hK.eigenvalues i - u| ≤ δ ∧ ∑ x, ‖g x‖ ^ 2 = 1 ∧
        scaledK sg h 0 V *ᵥ g = (hK.eigenvalues i : ℂ) • g ∧
        dist (planeCurve h ψ) (torusCurve h g) ≤ C * matchErr h s W δ τ r₁ r₂ ∧
        (∀ m ≤ r₁, |(∑' y, if planeDist y 0 ≤ m then ‖ψ y‖ ^ 2 else 0) -
          ∑ x ∈ tball a m, ‖g x‖ ^ 2| ≤ C * matchErr h s W δ τ r₁ r₂) ∧
        vecOn (torusDrop sg a (planeCut r₃ ψ) - g) Finset.univ ≤
          C * matchErr h s W δ τ r₁ r₂ := by
  obtain ⟨C₁, hC₁, H⟩ := torus_match
  refine ⟨2 * C₁ + 8, by positivity, ?_⟩
  intro sg h s W u δ τ hsg hh hs hs1 hW huW hδ hδ1 hτ r₀ r₁ r₂ r₃ hr1 hr2 hr3 l _ hl1 hl2 hl3 a V
    ω ψ hψ ht hE hV hF hK hu hsm
  set err := matchErr h s W δ τ r₁ r₂ with herr
  have he : τ ≤ err := match_err_ge hh (by linarith) (by linarith) hδ hτ hr2
  have he0 : 0 ≤ err := hτ.trans he
  have hCe : C₁ * err ≤ 1 := le_trans (by nlinarith) hsm
  have hτ8 : τ ≤ 1 / 8 := by nlinarith
  have hψs := hψ.1
  have hψ1 := hψ.2
  set φ := torusDrop sg a (planeCut r₃ ψ) with hφ
  have hlift : torusLift sg a φ = planeCut r₃ ψ :=
    torusLift_drop sg a hl3 fun y hy => by simp [planeCut, not_le.2 hy]
  have hsplit0 := match_tsum_split hψs r₀
  rw [hψ1] at hsplit0
  -- norms of the dropped vector
  have n1 : nrm φ ≤ 1 := by
    refine (abs_le_one_iff_mul_self_le_one.2 ?_ |> fun h => (abs_le.1 h).2)
    rw [← sq, hφ, match_drop_sum sg a hl3 ψ Finset.univ (fun _ => True) (by simp), ← hψ1]
    refine (match_tsum_ite_mono hψs _).tsum_le_tsum (fun y => ?_) (match_memlp_summable.1 hψs)
    split_ifs <;> [exact le_rfl; positivity]
  have mball : ∀ m ≤ r₃, vecOn φ (tball a m) ^ 2 =
      ∑' y, if planeDist y 0 ≤ m then ‖ψ y‖ ^ 2 else 0 := fun m hm => by
    rw [hφ, match_drop_sum sg a hl3 ψ (tball a m) (fun k => k ≤ m) (by simp [tball])]
    refine tsum_congr fun y => ?_
    by_cases h1 : planeDist y 0 ≤ m
    · simp [h1, h1.trans hm]
    · simp [h1]
  have hr₀₁ : r₀ ≤ r₁ := by omega
  have n2 : 1 - τ ≤ vecOn φ (tball a r₁) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← match_vecOn_sq, mball r₁ (by omega)]
    have : (∑' y, if planeDist y 0 ≤ r₀ then ‖ψ y‖ ^ 2 else 0) ≤
        ∑' y, if planeDist y 0 ≤ r₁ then ‖ψ y‖ ^ 2 else 0 := by
      refine (match_tsum_ite_mono hψs _).tsum_le_tsum (fun y => ?_) (match_tsum_ite_mono hψs _)
      by_cases h1 : planeDist y 0 ≤ r₀
      · simp [h1, h1.trans hr₀₁]
      · simp only [h1, ite_false]; split_ifs <;> positivity
    nlinarith
  have n3 : vecOn φ (tball a r₀)ᶜ ≤ τ := by
    refine Real.sqrt_le_iff.2 ⟨hτ, ?_⟩
    rw [← match_vecOn_sq, hφ, match_drop_sum sg a hl3 ψ (tball a r₀)ᶜ (fun k => r₀ < k)
      (by simp [tball])]
    refine le_trans ?_ ht
    refine (match_tsum_ite_mono hψs _).tsum_le_tsum (fun y => ?_) (match_tsum_ite_mono hψs _)
    by_cases h1 : r₀ < planeDist y 0
    · simp only [h1, true_and, ite_true]; split_ifs <;> [exact le_rfl; positivity]
    · simp [h1]
  have heq : ∀ x, torusDist x a < r₃ → (scaledK sg h 0 V *ᵥ φ) x = (u : ℂ) * φ x := by
    refine (torusLift_eq hsg hh a hl3 hV u φ).2 ?_
    rw [hlift]; exact (localEq_cut h ω u r₃ ψ).2 hE
  obtain ⟨i, g, g1, g2, g3, g4⟩ := H sg h s W u δ τ hsg hh hs hs1 hW huW hδ hδ1 r₀ r₁ r₂ r₃ hr1
    hr2 hr3 l hl1 a V φ n1 n2 n3 heq hF hK hu hCe
  have g4' : nrm (φ - g) ≤ C₁ * err := g4
  have g2' := (match_norm_one_iff g).2 g2
  refine ⟨i, g, g1, g2, g3, ?_, fun m hm => ?_, g4'.trans (by nlinarith)⟩
  · -- the curves
    set ψ₁ := planeCut r₁ ψ with hψ₁
    set φ₁ := torusDrop sg a ψ₁ with hφ₁
    have hl4 : 2 * r₁ + 1 ≤ l := by omega
    have l1 : torusLift sg a φ₁ = ψ₁ := torusLift_drop sg a hl4 fun y hy => by
      simp [hψ₁, planeCut, not_le.2 hy]
    have c1 : ∀ r, r₀ ≤ r → pnrm (ψ - planeCut r ψ) ≤ τ := fun r hr => by
      refine Real.sqrt_le_iff.2 ⟨hτ, le_trans ?_ ht⟩
      refine Summable.tsum_le_tsum (fun y => ?_) ?_ (match_tsum_ite_mono hψs _)
      · unfold planeCut
        by_cases h1 : planeDist y 0 ≤ r
        · simp only [Pi.sub_apply, h1, ite_true, sub_self]; split_ifs <;> simp
        · simp [h1, hr.trans_lt (not_le.1 h1)]
      · exact match_memlp_summable.1 (hψs.sub (match_planeCut_mem hψs r))
    obtain ⟨c, u1, u2⟩ := match_plane_normalize hψ (match_planeCut_mem hψs r₁)
      (c1 r₁ hr₀₁) (by linarith)
    have e1 : c • ψ₁ = torusLift sg a (c • φ₁) := by rw [match_lift_smul, l1]
    have u3 : nrm (c • φ₁) = 1 := by
      rw [← match_lift_norm sg a, ← e1]; exact (match_plane_one_iff.1 u1).2
    have u4 : nrm (φ₁ - c • φ₁) ≤ τ := by
      rw [← match_lift_norm sg a, ← match_lift_sub, ← e1, l1]; exact u2
    have u5 : nrm (φ₁ - φ) ≤ τ := by
      rw [← match_lift_norm sg a, ← match_lift_sub, l1, hlift]
      refine Real.sqrt_le_iff.2 ⟨hτ, le_trans ?_ ht⟩
      refine Summable.tsum_le_tsum (fun y => ?_) ?_ (match_tsum_ite_mono hψs _)
      · simp only [hψ₁, planeCut, Pi.sub_apply]
        by_cases h1 : planeDist y 0 ≤ r₁
        · simp only [h1, h1.trans (by omega : r₁ ≤ r₃), ite_true, sub_self]; split_ifs <;> simp
        · have h2 : r₀ < planeDist y 0 := by omega
          simp only [h1, ite_false, h2, ite_true, zero_sub, norm_neg]
          split_ifs <;> simp
      · exact match_memlp_summable.1 ((match_planeCut_mem hψs r₁).sub (match_planeCut_mem hψs r₃))
    have u6 : torusCurve h (c • φ₁) = planeCurve h (c • ψ₁) := by
      rw [e1]
      refine torusCurve_lift hh sg a hl2 _ ((match_norm_one_iff _).1 u3) fun y hy => ?_
      have hz := (torusLift_sum sg a φ₁).2 fun k => if r₁ < k then 1 else 0
      rw [l1] at hz
      have hz0 : ∑' y, (if r₁ < planeDist y 0 then (1 : ℝ) else 0) * ‖ψ₁ y‖ ^ 2 = 0 := by
        rw [← tsum_zero (α := ℝ) (β := Plane)]
        refine tsum_congr fun y => ?_
        by_cases h1 : r₁ < planeDist y 0
        · simp [hψ₁, planeCut, not_le.2 h1]
        · simp [h1]
      rw [hz0] at hz
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => by split_ifs <;> positivity)).1 hz.symm y (Finset.mem_univ y)
      simp only [hy, ite_true, one_mul] at this
      have h0 : φ₁ y = 0 := norm_eq_zero.1 (by simpa using this)
      simp [h0]
    have d1 : dist (planeCurve h ψ) (planeCurve h (c • ψ₁)) ≤ 4 * τ := by
      refine (match_plane_dist hh hψ u1).trans ?_
      have h1 : pnrm (ψ - c • ψ₁) ≤ pnrm (ψ - ψ₁) + pnrm (ψ₁ - c • ψ₁) :=
        match_plane_tri hψs (match_planeCut_mem hψs r₁) u1.1
      have h2 : pnrm (ψ - ψ₁) ≤ τ := c1 r₁ hr₀₁
      have h3 : pnrm (ψ₁ - c • ψ₁) ≤ τ := u2
      have h4 : pnrm (ψ - c • ψ₁) ≤ 2 * τ := by linarith
      linarith
    have d2 : dist (torusCurve h (c • φ₁)) (torusCurve h g) ≤ 2 * (2 * τ + C₁ * err) := by
      refine (match_torus_dist hh u3 g2').trans ?_
      have t1 := match_norm_tri (c • φ₁) φ₁ g
      have t2 := match_norm_tri φ₁ φ g
      rw [match_norm_comm (c • φ₁) φ₁] at t1
      linarith
    rw [u6] at d2
    have := dist_triangle (planeCurve h ψ) (planeCurve h (c • ψ₁)) (torusCurve h g)
    nlinarith
  · rw [← mball m (by omega), match_vecOn_sq]
    refine (match_mass_sub_le n1 g2'.le _).trans ?_
    nlinarith

/-- **The matching of states of two tori,** §69.4 [ss:limit:4], also for the boxes of
§70.2 [ss:conditional:2]: two matrices whose fields agree on the ball of radius `r₃` about the
centres `a₁`, `a₂`, with any two signs of the bonds. A state `f` of the first one at `u` with norm
at most `τ` outside radius `r₀` has a partner `g` of the second one within `δ` of `u`; the curves
and the masses on the central balls differ by at most `C matchErr`. -/
theorem pair_match : ∃ C : ℝ, 0 < C ∧ ∀ sg₁ sg₂ h s W u δ τ : ℝ, IsEdgeSign sg₁ → IsEdgeSign sg₂ →
    0 < h → 20 * h ≤ s → s ≤ 1 → 1 ≤ W → u ≤ W → 0 < δ → δ ≤ 1 → ∀ r₀ r₁ r₂ r₃ : ℕ,
    r₀ + ⌈s / h⌉₊ < r₁ → r₁ < r₂ → r₂ + ⌈s / h⌉₊ < r₃ → ∀ (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂],
    4 * ⌈s / h⌉₊ + 2 ≤ l₂ → 4 * r₁ + 2 ≤ l₁ → 4 * r₁ + 2 ≤ l₂ → 2 * r₃ + 1 ≤ l₁ → 2 * r₃ + 1 ≤ l₂ →
    ∀ (a₁ : Site l₁) (a₂ : Site l₂) (V₁ : Site l₁ → ℝ) (V₂ : Site l₂ → ℝ),
    (∀ y, planeDist y 0 < r₃ → torusPull a₁ V₁ y = torusPull a₂ V₂ y) →
    ∀ f : Site l₁ → ℂ, ∑ x, ‖f x‖ ^ 2 = 1 → scaledK sg₁ h 0 V₁ *ᵥ f = (u : ℂ) • f →
    vecOn f (tball a₁ r₀)ᶜ ≤ τ →
    (∀ x, r₁ ≤ torusDist x a₂ → torusDist x a₂ ≤ r₂ →
      FormGE (scaledK sg₂ h 0 V₂) W (tball x ⌈s / h⌉₊)) →
    ∀ hK : (scaledK sg₂ h 0 V₂).IsHermitian,
    (∀ i j, |hK.eigenvalues i - u| ≤ δ → |hK.eigenvalues j - u| ≤ δ → i = j) →
    C * matchErr h s W δ τ r₁ r₂ ≤ 1 →
      ∃ (i : Site l₂) (g : Site l₂ → ℂ), |hK.eigenvalues i - u| ≤ δ ∧ ∑ x, ‖g x‖ ^ 2 = 1 ∧
        scaledK sg₂ h 0 V₂ *ᵥ g = (hK.eigenvalues i : ℂ) • g ∧
        dist (torusCurve h f) (torusCurve h g) ≤ C * matchErr h s W δ τ r₁ r₂ ∧
        ∀ m ≤ r₁, |(∑ x ∈ tball a₁ m, ‖f x‖ ^ 2) - ∑ x ∈ tball a₂ m, ‖g x‖ ^ 2| ≤
          C * matchErr h s W δ τ r₁ r₂ := by
  obtain ⟨C₁, hC₁, H⟩ := local_match
  refine ⟨C₁ + 8, by positivity, ?_⟩
  intro sg₁ sg₂ h s W u δ τ hsg₁ hsg₂ hh hs hs1 hW huW hδ hδ1 r₀ r₁ r₂ r₃ hr1 hr2 hr3 l₁ l₂ _ _
    hl1 hl2 hl3 hl4 hl5 a₁ a₂ V₁ V₂ hV f hf hfe ht hF hK hu hsm
  have hτ : 0 ≤ τ := (Real.sqrt_nonneg _).trans ht
  set err := matchErr h s W δ τ r₁ r₂ with herr
  have he : τ ≤ err := match_err_ge hh (by linarith) (by linarith) hδ hτ hr2
  have he0 : 0 ≤ err := hτ.trans he
  have hCe : C₁ * err ≤ 1 := le_trans (by nlinarith) hsm
  have hτ8 : τ ≤ 1 / 8 := by nlinarith
  have hψ := match_lift_unit sg₁ a₁ hf
  have hE : LocalEq h (torusPull a₁ V₁) u r₃ (torusLift sg₁ a₁ f) :=
    (torusLift_eq hsg₁ hh a₁ hl4 (fun _ _ => rfl) u f).1 fun x _ => by
      rw [hfe, Pi.smul_apply, smul_eq_mul]
  have ht' : (∑' y, if r₀ < planeDist y 0 then ‖torusLift sg₁ a₁ f y‖ ^ 2 else 0) ≤ τ ^ 2 := by
    have := (torusLift_sum sg₁ a₁ f).2 fun k => if r₀ < k then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at this
    rw [this]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2)
    rw [← vecOn, match_vecOn_sq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp [tball]
  obtain ⟨i, g, g1, g2, g3, g4, g5, -⟩ := H sg₂ h s W u δ τ hsg₂ hh hs hs1 hW huW hδ hδ1 hτ r₀ r₁
    r₂ r₃ hr1 hr2 hr3 l₂ hl1 hl3 hl5 a₂ V₂ (torusPull a₁ V₁) _ hψ ht' hE
    (fun y hy => (hV y hy).symm) hF hK hu hCe
  refine ⟨i, g, g1, g2, g3, ?_, fun m hm => ?_⟩
  · have hball : vecOn f (tball a₁ r₁)ᶜ ≤ τ := by
      refine (match_vecOn_mono f ?_).trans ht
      rw [Finset.compl_subset_compl]
      intro x hx
      simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    have d1 := torusCurve_tail hh sg₁ a₁ hl2 hf (by linarith) hball
    have := dist_triangle (torusCurve h f) (planeCurve h (torusLift sg₁ a₁ f)) (torusCurve h g)
    nlinarith
  · have := (torusLift_sum sg₁ a₁ f).2 fun k => if k ≤ m then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at this
    have h1 := g5 m hm
    rw [this, ← Finset.sum_filter] at h1
    exact h1.trans (by nlinarith)

end AndersonEdge
