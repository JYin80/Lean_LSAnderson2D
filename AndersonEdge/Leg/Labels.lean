module

public import AndersonEdge.Leg.Record

/-!
# Transfer from labels to sites

(15.2) [eq:labels]: the case of all sites, the transfer of the bounds of `log y`, of the masses, of
the rows and of the entries from the labels to all sites, the counts, and labels chosen as
functions of the past.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- (15.2) [eq:labels] for all sites: the identity map satisfies the comparison with `b_* = 0` at
every state. -/
theorem labels_id (d : RespData l) {p : ℝ} (hp : 0 < p) (orders : Finset ℕ) :
    LabelCmp d id p 0 orders := by
  refine ⟨fun x => ?_, fun j _ x => ?_, fun x z => ⟨x, z, ?_⟩⟩
  · simp only [id_eq, sub_self, abs_zero]
    positivity
  · simp only [id_eq, sub_self, abs_zero]
    positivity
  · simp only [id_eq, Real.exp_zero, one_mul]
    linarith

/-- §15.3 [sub:continuation-3]: a bound of the change of `log y` at the labels holds at all sites
with the additional error `2p⁻¹√(p/u)`. -/
theorem labels_logy {d d' : RespData l} {o : Site l → Site l} {p bs η : ℝ} {orders : Finset ℕ}
    (hm : d'.m = d.m) (h : LabelCmp d o p bs orders) (h' : LabelCmp d' o p bs orders)
    (hη : ∀ x, |Real.log (d'.y (o x)) - Real.log (d.y (o x))| ≤ η) (x : Site l) :
    |Real.log (d'.y x) - Real.log (d.y x)| ≤ η + 2 * p⁻¹ * Real.sqrt (p / d.m) := by
  have h1 := abs_le.1 (h.logy x)
  have h2 := abs_le.1 (h'.logy x)
  rw [hm] at h2
  have h3 := abs_le.1 (hη x)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- §15.5 [sub:continuation-5]: bounds of the rows at the labels give the bound of `J_j` with the
additional error `p⁻¹`. -/
theorem labels_row {d : RespData l} {o : Site l → Site l} {p bs K : ℝ} {orders : Finset ℕ}
    (hD : ∀ a b, d.D a b = d.D b a) (h : LabelCmp d o p bs orders) {j : ℕ} (hj : j ∈ orders)
    (hK : ∀ x, rowF d j (o x) ≤ K) : d.J j ≤ K + p⁻¹ := by
  have hρ : ∀ a b, d.rho a b = d.rho b a := fun a b => by
    simp only [RespData.rho, torusDist, cyclicDist, min_comm]
  unfold RespData.J
  refine ciSup_le fun a => ?_
  have e : ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 = rowF d j a := by
    unfold rowF
    exact Finset.sum_congr rfl fun b _ => by rw [hρ a b, hD a b]
  rw [e]
  have h1 := (abs_le.1 (h.row j hj a)).2
  linarith [hK a]

/-- §15.3 [sub:continuation-3]: a bound of the entries at pairs of labels bounds all entries. -/
theorem labels_entry {d : RespData l} {o : Site l → Site l} {p bs M : ℝ} {orders : Finset ℕ}
    (h : LabelCmp d o p bs orders) (hM : ∀ x z, ‖d.G (o x) (o z)‖ ≤ M) (x z : Site l) :
    ‖d.G x z‖ ≤ Real.exp bs * (1 + M) := by
  obtain ⟨x', z', h1⟩ := h.entry x z
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  linarith [hM x' z']

end AndersonEdge

end

end
