module

public import AndersonEdge.Count.FarMark
public import AndersonEdge.Count.Tail
public import AndersonEdge.Plane.Lift
public import AndersonEdge.Plane.States
public import AndersonEdge.Rare.Shape

/-!
# One packet, on tori and on the plane

(5.4) [pt:lower], (5.7) [pt:upper], (5.8) [pt:shape] and the bound of the radius for every space,
with the set of all minimizers. On the plane they follow from the tori by §6.1 [ext:5.1]. No
uniqueness of the minimizer is used.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The parameters of §5.3 [ext:4.3] near a limit point `(h₀, τ₀)` on any space: the mesh
`h = λ√s` is within `δ` of `h₀`, `s ≥ s₀`, the scaled energies in the Borel set `J` are within `δ`
of `τ₀`, and a torus has side at least `S / h`. -/
structure SpaceWindow (h₀ τ₀ δ s₀ S sg lam s : ℝ) (J : Set ℝ) (X : Space) : Prop where
  /-- The edge. -/
  sign : IsEdgeSign sg
  /-- The disorder is positive. -/
  lam_pos : 0 < lam
  /-- The parameter `s` is at least one. -/
  one_le : 1 ≤ s
  /-- The parameter `s` is above the threshold. -/
  s_ge : s₀ ≤ s
  /-- The mesh is at most one. -/
  h_le : lam * Real.sqrt s ≤ 1
  /-- The mesh is near its limit. -/
  h_near : |lam * Real.sqrt s - h₀| ≤ δ
  /-- The window is a Borel set. -/
  meas : MeasurableSet J
  /-- The scaled energies are near their limit. -/
  energy : ∀ E ∈ J, |sg * E - (shiftedEdge lam + τ₀ * (lam ^ 2 * s))| ≤ δ * (lam ^ 2 * s)
  /-- The side of a torus. -/
  side : X.SideGE (S / (lam * Real.sqrt s))

/-! ### The mark of the distance -/

/-- The ramp of slope `2 / γ` from `0` at `γ / 2` to `1` at `γ`, for the transfer of
(5.8) [pt:shape] to the plane. -/
def packet_ramp (γ r : ℝ) : ℝ := min 1 (max 0 (2 / γ * (r - γ / 2)))

/-- The ramp has values in `[0, 1]`. -/
private lemma packet_ramp_mem (γ r : ℝ) : 0 ≤ packet_ramp γ r ∧ packet_ramp γ r ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- The ramp is Lipschitz with constant `2 / γ`. -/
private lemma packet_ramp_add {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) (r : ℝ) :
    packet_ramp γ (r + d) ≤ packet_ramp γ r + 2 / γ * d := by
  have h1 : 0 ≤ 2 / γ * d := by positivity
  have h2 : 2 / γ * (r + d - γ / 2) = 2 / γ * (r - γ / 2) + 2 / γ * d := by ring
  unfold packet_ramp
  rw [h2, ← min_add_add_right, ← max_add_add_right]
  exact min_le_min (by linarith) (max_le_max (by linarith) le_rfl)

/-- The ramp vanishes at `γ / 2`. -/
private lemma packet_ramp_half (γ : ℝ) : packet_ramp γ (γ / 2) = 0 := by
  simp [packet_ramp]

/-- The ramp is one from `γ` on. -/
private lemma packet_ramp_one {γ r : ℝ} (hγ : 0 < γ) (hr : γ ≤ r) : packet_ramp γ r = 1 := by
  have h1 : 2 / γ * (γ - γ / 2) = 1 := by field_simp; ring
  have h2 : 2 / γ * (γ - γ / 2) ≤ 2 / γ * (r - γ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact min_eq_left ((h1.symm.trans_le h2).trans (le_max_right _ _))

/-- The condition of (5.8) [pt:shape] is monotone in the tolerance. -/
private lemma packet_near_mono {h₀ τ₀ h ε ε' : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ ε') {g : Plane → ℂ}
    (hg : NearSet h₀ τ₀ h ε g) : NearSet h₀ τ₀ h ε' g := by
  have h1 : ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (ε' ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε hle 2)
  unfold NearSet at hg ⊢
  split_ifs at hg ⊢
  · obtain ⟨w, w₁, w₂, hw, h2⟩ := hg
    exact ⟨w, w₁, w₂, hw, h2.trans h1⟩
  · obtain ⟨f, hf, hm, h2⟩ := hg
    exact ⟨f, hf, hm, h2.trans h1⟩

open Classical in
/-- The ramp at the distance of `g` to the set of minimizers in (5.8) [pt:shape]: the infimum of
its values at the rational tolerances within which `g` is near the set. -/
def packet_dist (h₀ τ₀ h γ : ℝ) (g : Plane → ℂ) : ℝ :=
  ⨅ r : {r : ℚ // 0 < r}, if NearSet h₀ τ₀ h (r : ℚ) g then packet_ramp γ (r : ℚ) else 1

open Classical in
/-- The family of the infimum is bounded below by zero. -/
private lemma packet_term_nonneg (h₀ τ₀ h γ : ℝ) (g : Plane → ℂ) (r : {r : ℚ // 0 < r}) :
    0 ≤ if NearSet h₀ τ₀ h (r : ℚ) g then packet_ramp γ (r : ℚ) else 1 := by
  split_ifs
  · exact (packet_ramp_mem _ _).1
  · exact zero_le_one

open Classical in
/-- The infimum is at most each member of the family. -/
private lemma packet_dist_le (h₀ τ₀ h γ : ℝ) (g : Plane → ℂ) (r : {r : ℚ // 0 < r}) :
    packet_dist h₀ τ₀ h γ g ≤
      if NearSet h₀ τ₀ h (r : ℚ) g then packet_ramp γ (r : ℚ) else 1 :=
  ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact packet_term_nonneg h₀ τ₀ h γ g r⟩ r

/-- The set of positive rationals is not empty. -/
private lemma packet_rat : Nonempty {r : ℚ // 0 < r} := ⟨⟨1, one_pos⟩⟩

/-- The mark has values in `[0, 1]`. -/
private lemma packet_dist_mem (h₀ τ₀ h γ : ℝ) (g : Plane → ℂ) :
    0 ≤ packet_dist h₀ τ₀ h γ g ∧ packet_dist h₀ τ₀ h γ g ≤ 1 := by
  have := packet_rat
  refine ⟨le_ciInf (packet_term_nonneg h₀ τ₀ h γ g),
    (packet_dist_le h₀ τ₀ h γ g ⟨1, one_pos⟩).trans ?_⟩
  split_ifs
  · exact (packet_ramp_mem _ _).2
  · exact le_rfl

/-- The mark is at most the ramp at every tolerance within which the function is near the set. -/
private lemma packet_dist_le_ramp {h₀ τ₀ h γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) {g : Plane → ℂ}
    (hg : NearSet h₀ τ₀ h ρ g) : packet_dist h₀ τ₀ h γ g ≤ packet_ramp γ ρ := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ρ < ρ + η * γ / 2 by
    linarith [mul_pos hη hγ])
  have hq0 : 0 < q := by exact_mod_cast hρ.trans_lt hq1
  have h1 := packet_dist_le h₀ τ₀ h γ g ⟨q, hq0⟩
  rw [ite_eq_left (packet_near_mono hρ hq1.le hg)] at h1
  have h2 := packet_ramp_add hγ (sub_nonneg.2 hq1.le) ρ
  rw [add_sub_cancel] at h2
  have h3 : 2 / γ * ((q : ℝ) - ρ) ≤ 2 / γ * (η * γ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 2 / γ * (η * γ / 2) = η := by field_simp
  exact h1.trans (h2.trans (by linarith))

/-- The mark is one at a function that is not within `γ` of the set. -/
private lemma packet_dist_far {h₀ τ₀ h γ : ℝ} (hγ : 0 < γ) {g : Plane → ℂ}
    (hg : ¬NearSet h₀ τ₀ h γ g) : packet_dist h₀ τ₀ h γ g = 1 := by
  have := packet_rat
  refine le_antisymm (packet_dist_mem h₀ τ₀ h γ g).2 (le_ciInf fun r => ?_)
  split_ifs with h1
  · have hr : (0 : ℝ) < (r : ℚ) := by exact_mod_cast r.property
    refine (packet_ramp_one hγ ?_).ge
    by_contra h2
    exact hg (packet_near_mono hr.le (not_le.1 h2).le h1)
  · exact le_rfl

/-- The mark is Lipschitz with constant `2 / γ`, one direction. -/
private lemma packet_dist_close {h₀ τ₀ h γ : ℝ} (hτ₀ : 0 < τ₀) (hh : 0 < h) (hγ : 0 < γ)
    {g g' : Plane → ℂ} (hg : Memℓp g 2) (hg' : Memℓp g' 2) :
    packet_dist h₀ τ₀ h γ g' ≤
      packet_dist h₀ τ₀ h γ g + 2 / γ * Real.sqrt (mass fun x => g' x - g x) := by
  have := packet_rat
  set d := Real.sqrt (mass fun x => g' x - g x) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hm : (mass fun x => g' x - g x) ≤ d ^ 2 := by
    have h1 : 0 ≤ mass fun x => g' x - g x := tsum_nonneg fun _ => sq_nonneg _
    exact (Real.sq_sqrt h1).ge
  have h0 : 0 ≤ 2 / γ * d := by positivity
  refine sub_le_iff_le_add.1 (le_ciInf fun r => ?_)
  rw [sub_le_iff_le_add]
  split_ifs with h1
  · have hr : (0 : ℝ) < (r : ℚ) := by exact_mod_cast r.property
    exact (packet_dist_le_ramp hγ (by positivity)
      (nearSet_close hτ₀ hh hr.le hd0 hg hg' hm h1)).trans (packet_ramp_add hγ hd0 _)
  · linarith [(packet_dist_mem h₀ τ₀ h γ g').2]

/-- The mark of the state on the plane: the ramp at the distance (5.8) [pt:shape] of its lift at
the origin. -/
def packet_mark (h₀ τ₀ h γ sg : ℝ) (ψ : Plane → ℂ) : ℝ :=
  packet_dist h₀ τ₀ h γ (planeLift sg 0 ψ)

/-- The alternating sign has modulus one. -/
private lemma packet_stagger (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The values of the lift at the origin. -/
private lemma packet_lift_apply (sg : ℝ) (ψ : Plane → ℂ) (y : Plane) :
    planeLift sg 0 ψ y = stagger sg y * ψ y := by
  rw [planeLift, zero_add]

/-- The alternating sign does not change the mass of a difference. -/
private lemma packet_mass (sg : ℝ) (ψ φ : Plane → ℂ) :
    (mass fun x => planeLift sg 0 ψ x - planeLift sg 0 φ x) = mass fun x => ψ x - φ x := by
  unfold mass
  refine tsum_congr fun x => ?_
  simp only [packet_lift_apply]
  rw [← mul_sub, norm_mul, packet_stagger, one_mul]

/-- The alternating sign does not change square summability. -/
private lemma packet_memℓp (sg : ℝ) {ψ : Plane → ℂ} (hψ : Memℓp ψ 2) :
    Memℓp (planeLift sg 0 ψ) 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2] at hψ ⊢
  refine hψ.congr fun x => ?_
  rw [packet_lift_apply, norm_mul, packet_stagger, one_mul]

/-- The mark satisfies the conditions for the passage to the plane, §6.1 [ext:5.1]. -/
private lemma packet_mark_whole {h₀ τ₀ h γ : ℝ} (hh₀ : 0 ≤ h₀) (hτ₀ : 0 < τ₀) (hh : 0 < h)
    (hγ : 0 < γ) (sg : ℝ) : WholeMark (packet_mark h₀ τ₀ h γ sg) where
  meas := by
    classical
    have h1 : Measurable (planeLift sg 0) :=
      measurable_pi_iff.2 fun y => measurable_const.mul (measurable_pi_apply (0 + y))
    have h2 : Measurable (packet_dist h₀ τ₀ h γ) := by
      unfold packet_dist
      refine Measurable.iInf fun r => ?_
      have hr : (0 : ℝ) < (r : ℚ) := by exact_mod_cast r.property
      exact Measurable.ite (nearSet_measurable hh₀ hτ₀ hr).1 measurable_const measurable_const
    exact h2.comp h1
  mem ψ := packet_dist_mem _ _ _ _ _
  smul c ψ hc := by
    have h1 : planeLift sg 0 (c • ψ) = c • planeLift sg 0 ψ := by
      funext y
      simp only [planeLift, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : ∀ r : {r : ℚ // 0 < r}, NearSet h₀ τ₀ h (r : ℚ) (c • planeLift sg 0 ψ) ↔
        NearSet h₀ τ₀ h (r : ℚ) (planeLift sg 0 ψ) := by
      intro r
      have hr : (0 : ℝ) < (r : ℚ) := by exact_mod_cast r.property
      have h3 := (nearSet_measurable (h := h) hh₀ hτ₀ hr).2
      refine ⟨fun h4 => ?_, h3 _ c hc⟩
      have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
      have h5 := h3 _ c⁻¹ (by rw [norm_inv, hc, inv_one]) h4
      rwa [inv_smul_smul₀ hc0] at h5
    rw [packet_mark, packet_mark, h1, packet_dist, packet_dist]
    refine iInf_congr fun r => ?_
    by_cases h3 : NearSet h₀ τ₀ h (r : ℚ) (planeLift sg 0 ψ)
    · rw [ite_eq_left h3, ite_eq_left ((h2 r).2 h3)]
    · rw [ite_eq_right h3, ite_eq_right (mt (h2 r).1 h3)]
  lipschitz := ⟨2 / γ, fun ψ φ hψ hφ => by
    have h1 := packet_dist_close (h₀ := h₀) hτ₀ hh hγ (packet_memℓp sg hψ) (packet_memℓp sg hφ)
    have h2 := packet_dist_close (h₀ := h₀) hτ₀ hh hγ (packet_memℓp sg hφ) (packet_memℓp sg hψ)
    rw [packet_mass] at h1 h2
    have h3 : (mass fun x => φ x - ψ x) = mass fun x => ψ x - φ x :=
      tsum_congr fun x => by rw [norm_sub_rev]
    rw [h3] at h1
    rw [packet_mark, packet_mark, abs_le]
    constructor <;> linarith⟩

/-! ### The marks on tori -/

/-- The lift with the alternating sign removed is the lift times the sign. -/
private lemma packet_lift {l : ℕ} [NeZero l] (sg : ℝ) (ψ : Site l → ℂ) :
    planeLift sg 0 (torusLift 1 0 ψ) = torusLift sg 0 ψ := by
  have h1 : ∀ y : Plane, stagger 1 y = 1 := fun y => by
    rw [stagger, ite_eq_right]
    rintro ⟨h, -⟩
    norm_num at h
  funext y
  rw [planeLift, zero_add]
  unfold torusLift
  split_ifs
  · rw [h1, one_mul]
  · rw [mul_zero]

/-- The lift of a translated function is the lift at the translated centre. -/
private lemma packet_lift_shift {l : ℕ} [NeZero l] (sg : ℝ) (a b : Site l) (ψ : Site l → ℂ) :
    torusLift sg a (fun y => ψ (y + b)) = torusLift sg (a + b) ψ := by
  funext y
  unfold torusLift
  rw [add_right_comm]

/-- The lift commutes with phases. -/
private lemma packet_lift_smul {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) (c : ℂ)
    (ψ : Site l → ℂ) : torusLift sg a (c • ψ) = c • torusLift sg a ψ := by
  funext y
  simp only [torusLift, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The lift is a Borel function. -/
private lemma packet_lift_meas {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) :
    Measurable (torusLift (l := l) sg a) := by
  refine measurable_pi_iff.2 fun y => ?_
  unfold torusLift
  split_ifs
  · exact measurable_const.mul (measurable_pi_apply _)
  · exact measurable_const

open Classical in
/-- The mean of the mass at the origin of the states without a near lift is their mean number per
site, for (5.8) [pt:shape]. -/
private lemma packet_site {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (sg : ℝ) {P : (Plane → ℂ) → Prop} (hP : MeasurableSet {g | P g})
    (hph : ∀ g (c : ℂ), ‖c‖ = 1 → P g → P (c • g)) :
    ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) =>
        ‖ψ 0‖ₑ ^ 2 * if ∃ a, P (torusLift sg a ψ) then 0 else 1) V ∂noiseLaw l =
      (∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) =>
        if ∃ a, P (torusLift sg a ψ) then 0 else 1) V ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
  refine lintegral_torusSum_site hM hJ (g := fun _ (ψ : Site l → ℂ) =>
    if ∃ a, P (torusLift sg a ψ) then (0 : ℝ≥0∞) else 1) ?_ (fun _ ψ c hc => ?_)
    (fun _ ψ b => ?_) 0
  · refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : {p : ℝ × (Site l → ℂ) | ∃ a, P (torusLift sg a p.2)} =
        ⋃ a, (fun p : ℝ × (Site l → ℂ) => torusLift sg a p.2) ⁻¹' {g | P g} := by
      ext p
      simp
    rw [h1]
    exact MeasurableSet.iUnion fun a => (packet_lift_meas sg a).comp measurable_snd hP
  · have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
    have h1 : (∃ a, P (torusLift sg a (c • ψ))) ↔ ∃ a, P (torusLift sg a ψ) := by
      refine exists_congr fun a => ?_
      rw [packet_lift_smul]
      refine ⟨fun h2 => ?_, hph _ c hc⟩
      have h3 := hph _ c⁻¹ (by rw [norm_inv, hc, inv_one]) h2
      rwa [inv_smul_smul₀ hc0] at h3
    simp only [h1]
  · have h1 : (∃ a, P (torusLift sg a fun y => ψ (y + b))) ↔ ∃ a, P (torusLift sg a ψ) := by
      simp only [packet_lift_shift]
      exact (Equiv.addRight b).exists_congr_left.trans (by simp)
    simp only [h1]

/-! ### The window on tori and around the energies -/

/-- The disorder parameter is positive. -/
private lemma packet_inv_pos {lam : ℝ} (h : 0 < lam) : 0 < invDisorder lam := by
  unfold invDisorder
  positivity

/-- The window on a torus. -/
private lemma packet_win_torus {h₀ τ₀ δ s₀ S sg lam s δ' s' S' : ℝ} {J : Set ℝ} {l : ℕ}
    {hl : 0 < l} (h : SpaceWindow h₀ τ₀ δ s₀ S sg lam s J (Space.torus l hl)) (hδ : δ ≤ δ')
    (hs : s' ≤ s₀) (hS : S' ≤ S) : WindowAt h₀ τ₀ δ' s' S' sg lam s J l := by
  have h1 : 0 < lam * Real.sqrt s := mul_pos h.lam_pos (Real.sqrt_pos.2 (by linarith [h.one_le]))
  have h2 : 0 < lam ^ 2 * s := mul_pos (pow_pos h.lam_pos 2) (by linarith [h.one_le])
  exact ⟨h.sign, h.lam_pos, h.one_le, hs.trans h.s_ge, h.h_le, h.h_near.trans hδ, h.meas,
    fun E hE => (h.energy E hE).trans (mul_le_mul_of_nonneg_right hδ h2.le),
    hS.trans ((div_le_iff₀ h1).1 h.side)⟩

/-- The open window around `J`, on which the bounds of all large tori hold. -/
def packet_nbhd (τ₀ δ sg lam s : ℝ) : Set ℝ :=
  {E | |sg * E - (shiftedEdge lam + τ₀ * (lam ^ 2 * s))| < δ * (lam ^ 2 * s)}

/-- The window around `J` is open. -/
private lemma packet_nbhd_open (τ₀ δ sg lam s : ℝ) : IsOpen (packet_nbhd τ₀ δ sg lam s) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The set `J` is in every larger open window. -/
private lemma packet_nbhd_sub {h₀ τ₀ δ s₀ S sg lam s δ' : ℝ} {J : Set ℝ} {X : Space}
    (h : SpaceWindow h₀ τ₀ δ s₀ S sg lam s J X) (hδ : δ < δ') : J ⊆ packet_nbhd τ₀ δ' sg lam s :=
  fun E hE => (h.energy E hE).trans_lt (mul_lt_mul_of_pos_right hδ
    (mul_pos (pow_pos h.lam_pos 2) (by linarith [h.one_le])))

/-- The parameters of §5.3 [ext:4.3] hold on all large tori, for the Borel subsets of the
window. -/
private lemma packet_win_all {h₀ τ₀ δ s₀ S sg lam s δ' s' S' : ℝ} {J : Set ℝ} {X : Space}
    (h : SpaceWindow h₀ τ₀ δ s₀ S sg lam s J X) (hδ : δ ≤ δ') (hs : s' ≤ s₀) {l : ℕ}
    (hl : ⌈S' / (lam * Real.sqrt s)⌉₊ ≤ l) {J' : Set ℝ} (hJ' : J' ⊆ packet_nbhd τ₀ δ' sg lam s)
    (hm : MeasurableSet J') : WindowAt h₀ τ₀ δ' s' S' sg lam s J' l := by
  have h1 : 0 < lam * Real.sqrt s := mul_pos h.lam_pos (Real.sqrt_pos.2 (by linarith [h.one_le]))
  exact ⟨h.sign, h.lam_pos, h.one_le, hs.trans h.s_ge, h.h_le, h.h_near.trans hδ, hm,
    fun E hE => (hJ' hE).le, (div_le_iff₀ h1).1 (Nat.ceil_le.1 hl)⟩

/-- The window is monotone in its width. -/
private lemma packet_nbhd_mono {τ₀ δ δ' sg lam s : ℝ} (hl : 0 < lam) (hs : 1 ≤ s) (h : δ ≤ δ') :
    packet_nbhd τ₀ δ sg lam s ⊆ packet_nbhd τ₀ δ' sg lam s := fun _ hE => lt_of_lt_of_le hE
  (mul_le_mul_of_nonneg_right h (mul_pos (pow_pos hl 2) (by linarith)).le)

/-- Tightness on the open window. -/
private lemma packet_nbhd_tight {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ lam s δ sg : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → IsEdgeSign sg → δ ≤ τ₀ / 2 →
      ToriTight (invDisorder lam) (packet_nbhd τ₀ δ sg lam s) := by
  obtain ⟨s₀, hs₀, h⟩ := tori_tight (half_pos hτ₀)
  refine ⟨s₀, hs₀, fun lam s δ sg hl hs hh hsg hδ J hJ hm hb => ?_⟩
  refine h lam s hl hs hh sg hsg J (fun E hE => ?_) hm hb
  have h1 := (abs_lt.1 (show |sg * E - (shiftedEdge lam + τ₀ * (lam ^ 2 * s))| <
    δ * (lam ^ 2 * s) from hJ hE)).1
  have h2 : 0 < lam ^ 2 * s := mul_pos (pow_pos hl 2) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right hδ h2.le
  have h4 : τ₀ / 2 * (lam ^ 2 * s) < sg * E - shiftedEdge lam := by linarith
  exact h4

/-! ### The statements -/

/-- The profile clause (5.8) [pt:shape] passes to the plane, with the tolerance `γ² / 192` on the
tori and `γ` on the plane, and the same ratio `q`. -/
theorem plane_farBound {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) (ht : ToriTight M G)
    {h₀ τ₀ h γ sg q : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hh : 0 < h) (hγ : 0 < γ)
    (l₀ : ℕ) (hF : ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      (Space.torus l hl).FarBound M J sg (NearSet h₀ τ₀ h (γ ^ 2 / 192)) q) {J : Set ℝ}
    (hJG : J ⊆ G) (hJ : MeasurableSet J) :
    Space.plane.FarBound M J sg (NearSet h₀ τ₀ h γ) q := by
  classical
  have h192 : 0 < γ ^ 2 / 192 := by positivity
  obtain ⟨m1, m2⟩ := nearSet_measurable (h := h) hh₀ hτ₀ h192
  obtain ⟨n1, n2⟩ := nearSet_measurable (h := h) hh₀ hτ₀ hγ
  refine ⟨aemeasurable_planeFar hM hJ sg n1 n2, ?_⟩
  have key := whole_mark_le hM hG ht (packet_mark_whole hh₀ hτ₀ hh hγ sg)
    (N := fun l _ ψ => if ∃ a, NearSet h₀ τ₀ h (γ ^ 2 / 192) (torusLift sg a ψ) then 0 else 1)
    (fun ε _ => ⟨(γ ^ 2 / 192) ^ 2, by positivity, fun R => ?_⟩) (q := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top l₀ (fun l _ hll J' hJ' hm => ?_) hJG hJ
  · refine le_trans (lintegral_mono fun ω => tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_) key
    dsimp only
    split_ifs with h1
    · exact zero_le
    · rw [packet_mark, packet_dist_far hγ fun h2 => h1 ⟨0, h2⟩, ENNReal.ofReal_one, mul_one]
  · obtain ⟨l₁, h1⟩ := nearSet_lift hh₀ hh₀' hτ₀ hh (half_pos hγ) sg R
    have e : (γ / 2) ^ 2 / 48 = γ ^ 2 / 192 := by ring
    rw [e] at h1
    refine ⟨l₁, fun l _ hl ψ hψ htail => ?_⟩
    split_ifs with h2
    · have h3 := packet_dist_le_ramp hγ (half_pos hγ).le (h1 l hl ψ hψ htail h2)
      rw [packet_ramp_half] at h3
      rw [packet_mark, packet_lift, ENNReal.ofReal_eq_zero.2 h3]
      exact zero_le
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (packet_dist_mem _ _ _ _ _).2
  · rw [packet_site hM hm sg m1 m2]
    exact (hF l (NeZero.pos l) hll J' hJ' hm).2

/-- (5.4) [pt:lower] and (5.7) [pt:upper] on tori and on the plane. -/
theorem space_density {h₀ τ₀ ε : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hε : 0 < ε) :
    ∃ δ s₀ S : ℝ, 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (X : Space),
      SpaceWindow h₀ τ₀ δ s₀ S sg lam s J X →
        ENNReal.ofReal (Real.exp (-((meshRate h₀ τ₀ + ε) * s))) * volume J ≤
            X.total (invDisorder lam) J (fun _ => 1) ∧
          X.total (invDisorder lam) J (fun _ => 1) ≤
            ENNReal.ofReal (Real.exp (-((meshRate h₀ τ₀ - ε) * s))) * volume J := by
  obtain ⟨δ₁, s₁, S₁, hδ₁, hL⟩ := packet_lower hh₀ hh₀' hτ₀ hε
  obtain ⟨δ₂, s₂, S₂, hδ₂, hU⟩ := packet_upper hh₀ hh₀' hτ₀ hε
  have h1 := min_le_left δ₁ δ₂
  have h2 := min_le_right δ₁ δ₂
  have h0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂ / 2, max s₁ s₂, max S₁ S₂, by linarith, fun sg lam s J X hw => ?_⟩
  cases X with
  | torus l hl =>
    exact ⟨hL sg lam s J l hl
        (packet_win_torus hw (by linarith) (le_max_left _ _) (le_max_left _ _)),
      hU sg lam s J l hl (packet_win_torus hw (by linarith) (le_max_right _ _) (le_max_right _ _))⟩
  | plane =>
    refine total_of_tori (packet_inv_pos hw.lam_pos) (packet_nbhd_open τ₀ (min δ₁ δ₂) sg lam s)
      ENNReal.ofReal_ne_top (max ⌈S₁ / (lam * Real.sqrt s)⌉₊ ⌈S₂ / (lam * Real.sqrt s)⌉₊)
      (fun l hl hll J' hJ' hm => ?_) (packet_nbhd_sub hw (by linarith)) hw.meas
    have hs1 : J' ⊆ packet_nbhd τ₀ δ₁ sg lam s :=
      hJ'.trans (packet_nbhd_mono hw.lam_pos hw.one_le h1)
    have hs2 : J' ⊆ packet_nbhd τ₀ δ₂ sg lam s :=
      hJ'.trans (packet_nbhd_mono hw.lam_pos hw.one_le h2)
    exact ⟨hL sg lam s J' l hl (packet_win_all hw (by linarith) (le_max_left _ _)
        ((le_max_left _ _).trans hll) hs1 hm),
      hU sg lam s J' l hl (packet_win_all hw (by linarith) (le_max_right _ _)
        ((le_max_right _ _).trans hll) hs2 hm)⟩

/-- (5.8) [pt:shape] on tori and on the plane, with the set of all minimizers. -/
theorem space_shape {h₀ τ₀ γ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∃ c δ s₀ S : ℝ, 0 < c ∧ 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (X : Space),
      SpaceWindow h₀ τ₀ δ s₀ S sg lam s J X →
        X.FarBound (invDisorder lam) J sg (NearSet h₀ τ₀ (lam * Real.sqrt s) γ)
          (Real.exp (-(c * s))) := by
  obtain ⟨c₁, δ₁, s₁, S₁, hc₁, hδ₁, h₁⟩ := packet_shape hh₀ hh₀' hτ₀ hγ
  obtain ⟨c₂, δ₂, s₂, S₂, hc₂, hδ₂, h₂⟩ :=
    packet_shape hh₀ hh₀' hτ₀ (show 0 < γ ^ 2 / 192 by positivity)
  obtain ⟨s₃, hs₃, h₃⟩ := packet_nbhd_tight hτ₀
  set δ := min δ₁ (min δ₂ (τ₀ / 2)) with hδdef
  have d1 : δ ≤ δ₁ := min_le_left _ _
  have d2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have d0 : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (by linarith))
  refine ⟨min c₁ c₂, δ / 2, max s₁ (max s₂ s₃), max S₁ S₂, lt_min hc₁ hc₂, by linarith,
    fun sg lam s J X hw => ?_⟩
  have hM := packet_inv_pos hw.lam_pos
  have hh : 0 < lam * Real.sqrt s :=
    mul_pos hw.lam_pos (Real.sqrt_pos.2 (by linarith [hw.one_le]))
  obtain ⟨m1, m2⟩ := nearSet_measurable (h := lam * Real.sqrt s) hh₀ hτ₀ hγ
  have hq : ∀ c' : ℝ, min c₁ c₂ ≤ c' → Real.exp (-(c' * s)) ≤ Real.exp (-(min c₁ c₂ * s)) :=
    fun c' hc' => Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hc' (by linarith [hw.one_le])))
  cases X with
  | torus l hl =>
    exact (h₁ sg lam s J l hl (packet_win_torus hw (by linarith) (le_max_left _ _)
      (le_max_left _ _))).mono hM hw.meas m1 m2 (fun _ h => h) (hq _ (min_le_left _ _))
  | plane =>
    refine Space.FarBound.mono (plane_farBound hM (packet_nbhd_open τ₀ δ sg lam s)
      (h₃ lam s δ sg hw.lam_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hw.s_ge)
        hw.h_le hw.sign d3) hh₀ hh₀' hτ₀ hh hγ ⌈S₂ / (lam * Real.sqrt s)⌉₊
      (fun l hl hll J' hJ' hm => ?_) (packet_nbhd_sub hw (by linarith)) hw.meas) hM hw.meas m1 m2
      (fun _ h => h) (hq _ (min_le_right _ _))
    refine h₂ sg lam s J' l hl (packet_win_all hw (by linarith)
      ((le_max_left _ _).trans (le_max_right _ _)) hll
      (hJ'.trans (packet_nbhd_mono hw.lam_pos hw.one_le d2)) hm)

/-- The upper bound of the radius at the end of §5.5 [ext:4.5], on tori and on the plane. -/
theorem space_radius {h₀ τ₀ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ R c δ s₀ S : ℝ, 0 < c ∧ 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (X : Space),
      SpaceWindow h₀ τ₀ δ s₀ S sg lam s J X → 0 < volume J →
        X.IntensityTail (invDisorder lam) J (fun _ r => R < lam * Real.sqrt s * r)
          (Real.exp (-(c * s))) := by
  obtain ⟨R, c, δ₁, s₁, S₁, hc, hδ₁, h₁⟩ := packet_radius hh₀ hh₀' hτ₀
  obtain ⟨s₃, hs₃, h₃⟩ := packet_nbhd_tight hτ₀
  have d1 : min δ₁ (τ₀ / 2) ≤ δ₁ := min_le_left _ _
  have d3 : min δ₁ (τ₀ / 2) ≤ τ₀ / 2 := min_le_right _ _
  have d0 : 0 < min δ₁ (τ₀ / 2) := lt_min hδ₁ (by linarith)
  refine ⟨R, c, min δ₁ (τ₀ / 2) / 2, max s₁ s₃, S₁, hc, by linarith,
    fun sg lam s J X hw hv => ?_⟩
  have hM := packet_inv_pos hw.lam_pos
  have hh : 0 < lam * Real.sqrt s :=
    mul_pos hw.lam_pos (Real.sqrt_pos.2 (by linarith [hw.one_le]))
  cases X with
  | torus l hl =>
    exact h₁ sg lam s J l hl (packet_win_torus hw (by linarith) (le_max_left _ _) le_rfl) hv
  | plane =>
    have hF : ∀ r : ℕ, MeasurableSet {e : ℝ | R < lam * Real.sqrt s * r} :=
      fun r => MeasurableSet.const _
    rw [Space.intensityTail_iff _ hM hw.meas hv hF]
    have e1 : (fun (_ : ℝ) (r : ℕ) => R < lam * Real.sqrt s * r) =
        fun _ (r : ℕ) => R / (lam * Real.sqrt s) < (r : ℝ) := by
      funext e r
      exact propext (by rw [div_lt_iff₀ hh, mul_comm (r : ℝ)])
    rw [e1]
    refine plane_radius_le hM (packet_nbhd_open τ₀ (min δ₁ (τ₀ / 2)) sg lam s)
      (h₃ lam s _ sg hw.lam_pos ((le_max_right _ _).trans hw.s_ge) hw.h_le hw.sign d3)
      ENNReal.ofReal_ne_top ⌈S₁ / (lam * Real.sqrt s)⌉₊ (fun l hl hll J' hJ' hm => ?_)
      (packet_nbhd_sub hw (by linarith)) hw.meas
    rcases eq_or_ne (volume J') 0 with h0 | h0
    · refine le_trans ?_ bot_le
      obtain ⟨ρ, hρ, -, hρ'⟩ := Space.exists_density (Space.torus l hl) hM
      have h4 := Space.intensity_le_total (Space.torus l hl) hM hm (w := fun _ => 1)
        measurable_const
      rw [hρ' J' _ hm measurable_const, setLIntegral_measure_zero _ _ h0] at h4
      refine le_trans ?_ h4
      refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
      refine tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun _ => ?_
      simp only [Space.ind]
      split_ifs <;> simp
    · have h5 := h₁ sg lam s J' l hl (packet_win_all hw (by linarith) (le_max_left _ _) hll
        (hJ'.trans (packet_nbhd_mono hw.lam_pos hw.one_le d1)) hm)
        (pos_iff_ne_zero.2 h0)
      rw [Space.intensityTail_iff _ hM hm (pos_iff_ne_zero.2 h0) hF, e1] at h5
      exact h5

end AndersonEdge
