module

public import Anderson2D.Return.TransferData
public import Anderson2D.Return.Lists
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.SourceObjects

/-!
# Ordinary data of Section 18.1

One component of the ordinary data (18.1), separation of supports, the identity for the outstanding
changes, and the fact that near a small cell the restored sum is one component.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma ordinary_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma ordinary_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The triangle inequality for the cyclic distance. -/
private lemma ordinary_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [ordinary_cyclicDist_eq, ordinary_cyclicDist_eq, ordinary_cyclicDist_eq]
  have h := ordinary_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The triangle inequality for the torus distance. -/
private lemma ordinary_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := ordinary_cyclicDist_triangle x.1 y.1 z.1
  have h2 := ordinary_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The cyclic distance is symmetric. -/
private lemma ordinary_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [ordinary_cyclicDist_eq, ordinary_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The torus distance is symmetric. -/
private lemma ordinary_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, ordinary_cyclicDist_comm x.1, ordinary_cyclicDist_comm x.2]

/-- Two sites within `e^{4T}` of points of a set of diameter `≤ e^T` are at distance
`< e^{10T}` from each other, when `T ≥ 1`. -/
private lemma ordinary_near_lt {T : ℝ} (hT : 1 ≤ T) {u u' x x' : Site l}
    (huu : (torusDist u u' : ℝ) ≤ Real.exp T) (hx : (torusDist x u : ℝ) ≤ Real.exp (4 * T))
    (hx' : (torusDist x' u' : ℝ) ≤ Real.exp (4 * T)) :
    (torusDist x x' : ℝ) < Real.exp (10 * T) := by
  have h1 : torusDist x x' ≤ torusDist x u + torusDist u u' + torusDist u' x' :=
    (ordinary_torusDist_triangle x u' x').trans <| by
      have := ordinary_torusDist_triangle x u u'
      omega
  have h1' : (torusDist x x' : ℝ) ≤ torusDist x u + torusDist u u' + torusDist u' x' := by
    exact_mod_cast h1
  rw [ordinary_torusDist_comm u' x'] at h1'
  have hE : Real.exp T ≤ Real.exp (4 * T) := Real.exp_le_exp.mpr (by linarith)
  have hP : 0 < Real.exp (4 * T) := Real.exp_pos _
  have h6 : 7 ≤ Real.exp (6 * T) := by
    have := Real.add_one_le_exp (6 * T)
    linarith
  have h10 : Real.exp (10 * T) = Real.exp (4 * T) * Real.exp (6 * T) := by
    rw [← Real.exp_add]; ring_nf
  rw [h10]
  nlinarith

/-- (18.1): one component with support `F`, a real symmetric patch `Δ = P_FΔP_F`,
`rank Δ ≤ r`, `|F| + ‖Δ‖ ≤ K_pol`, range and off-diagonal row sums `≤ K_pol`. -/
def OrdComp (Δ : Matrix (Site l) (Site l) ℂ) (F : Finset (Site l)) (r : ℕ) (Kpol : ℝ) : Prop :=
  IsPatch Δ F Kpol ∧ HopRange Δ Kpol ∧ Δ.rank ≤ r

/-- (18.1): supports at distance `> e^{10T}`. -/
def Separated (F F' : Finset (Site l)) (T : ℝ) : Prop :=
  ∀ x ∈ F, ∀ z ∈ F', Real.exp (10 * T) < (torusDist x z : ℝ)

/-- §18.1: near a cell of diameter `≤ e^T` the restored sum is one component. -/
theorem local_change {ι : Type*} [Fintype ι] [Nonempty ι] (Δ : ι → Matrix (Site l) (Site l) ℂ)
    (F : ι → Finset (Site l)) (T : ℝ) (hT : 1 ≤ T)
    (hsupp : ∀ c x z, (x ∉ F c ∨ z ∉ F c) → Δ c x z = 0)
    (hsep : Pairwise fun c c' => Separated (F c) (F c') T) (U : Finset (Site l))
    (hU : ∀ u ∈ U, ∀ v ∈ U, (torusDist u v : ℝ) ≤ Real.exp T) :
    ∃ c₀ : ι, ∀ x z, (∃ u ∈ U, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) →
      (∑ c, Δ c) x z = Δ c₀ x z := by
  classical
  by_cases hex : ∃ c x, (∃ u ∈ U, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) ∧ x ∈ F c
  · obtain ⟨c₀, x₀, ⟨u₀, hu₀, hx₀⟩, hx₀F⟩ := hex
    refine ⟨c₀, fun x z ⟨u, hu, hxu⟩ => ?_⟩
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_single c₀ (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ c₀) h)
    refine hsupp c x z (Or.inl fun hxc => ?_)
    exact hsep hc x hxc x₀ hx₀F |>.not_ge (ordinary_near_lt hT (hU u hu u₀ hu₀) hxu hx₀).le
  · push Not at hex
    obtain ⟨c₀⟩ := ‹Nonempty ι›
    refine ⟨c₀, fun x z hx => ?_⟩
    rw [Matrix.sum_apply, Finset.sum_eq_zero fun c _ => hsupp c x z (Or.inl (hex c x hx))]
    exact (hsupp c₀ x z (Or.inl (hex c₀ x hx))).symm

end Anderson2D.Unif
