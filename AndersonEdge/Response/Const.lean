module

public import AndersonEdge.Response.Objects
public import AndersonEdge.Lower.Volume

/-!
# The choice of the small constant

§34.1 [sub:response-1]: after the low data, the failure powers and the constants of the estimates,
`c_*` is chosen so small that `p/u ≤ C_J c_*` meets the fixed tolerances and that the failures
`e^{−bu + O(T) + o(u)}` are at most `e^{−(A+2)T}`.
-/

@[expose] public section

open Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- The constants of §34.1 [sub:response-1] that are fixed before `c_*`. -/
structure StarData where
  /-- `C_J` in `p ≤ C_J T`. -/
  CJ : ℝ
  /-- The failure power `A`. -/
  A : ℝ
  /-- The constant `C_{*,D₀}` of the errors of Proposition 17 [pr:continuation]. -/
  CD : ℝ
  /-- The bound of `p/u` in Proposition 17 [pr:continuation]. -/
  ε : ℝ
  /-- The number of legs over which the empirical error is summed. -/
  Nleg : ℝ
  /-- The tolerance of the empirical error. -/
  eM : ℝ
  /-- The rate `b₀` of (34.3) [eq:L16]. -/
  b₀ : ℝ
  /-- The rate `c₀` of Lemma 25 [lem:rank]. -/
  c₀ : ℝ
  /-- The bound `J_ref` of (11.3) [eq:meshbudget]. -/
  J : ℝ

/-- The ranges of the constants fixed before `c_*`. -/
structure StarData.Ok (R : StarData) : Prop where
  /-- `C_J ≥ 1`. -/
  volume : 1 ≤ R.CJ
  /-- `A ≥ 0`. -/
  power : 0 ≤ R.A
  /-- The constants of Proposition 17 [pr:continuation]. -/
  leg : 0 < R.CD ∧ 0 < R.ε
  /-- The number of legs and the tolerance. -/
  emp : 1 ≤ R.Nleg ∧ 0 < R.eM
  /-- The rates. -/
  rate : 0 < R.b₀ ∧ 0 < R.c₀
  /-- `J_ref ≥ 1`. -/
  mesh : 1 ≤ R.J

/-- The conditions on `c_*` of §34.1 [sub:response-1]. -/
structure StarOK (R : StarData) (cs : ℝ) : Prop where
  /-- `0 < c_* ≤ 1`. -/
  pos : 0 < cs ∧ cs ≤ 1
  /-- `C_J c_* ≤ ε`. -/
  small : R.CJ * cs ≤ R.ε
  /-- `C_D²C_J c_* ≤ 1/1600`. -/
  gap : R.CD ^ 2 * (R.CJ * cs) ≤ 1 / 1600
  /-- `N C_D √(C_J c_*) ≤ e/2`. -/
  emp : R.Nleg * (R.CD * √(R.CJ * cs)) ≤ R.eM / 2
  /-- `12 C_J c_* ≤ b₀`. -/
  pairs : 12 * (R.CJ * cs) ≤ R.b₀
  /-- `6(A + 2)c_* ≤ b₀`. -/
  source : 6 * ((R.A + 2) * cs) ≤ R.b₀
  /-- `2(A + 2)c_* ≤ c₀`. -/
  rank : 2 * ((R.A + 2) * cs) ≤ R.c₀
  /-- `4 C_J c_* ≤ c₀`. -/
  parts : 4 * (R.CJ * cs) ≤ R.c₀
  /-- `J_ref c_* ≤ π`. -/
  mesh : R.J * cs ≤ Real.pi

/-- Every small `c_*` satisfies all conditions. -/
theorem star_exists (R : StarData) (hR : R.Ok) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ c₁ → StarOK R cs := by
  obtain ⟨hCJ, hA, ⟨hCD, hε⟩, ⟨hN, heM⟩, ⟨hb, hc⟩, hJ⟩ := hR
  have hCJ0 : 0 < R.CJ := by linarith
  have hA0 : 0 < R.A + 2 := by linarith
  have hN0 : 0 < R.Nleg := by linarith
  have hJ0 : 0 < R.J := by linarith
  have hpi := Real.pi_pos
  refine ⟨min 1 (min (R.ε / R.CJ) (min (1 / 1600 / (R.CD ^ 2 * R.CJ))
    (min ((R.eM / (2 * (R.Nleg * R.CD))) ^ 2 / R.CJ) (min (R.b₀ / (12 * R.CJ))
    (min (R.b₀ / (6 * (R.A + 2))) (min (R.c₀ / (2 * (R.A + 2)))
    (min (R.c₀ / (4 * R.CJ)) (Real.pi / R.J)))))))), by positivity, fun cs h0 h => ?_⟩
  simp only [le_min_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨⟨h0, h1⟩, by linarith, by linarith, ?_, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩
  have h10 : √(R.CJ * cs) ≤ R.eM / (2 * (R.Nleg * R.CD)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rw [le_div_iff₀ (by positivity)] at h10
  linarith

/-- The tolerances of a leg: with `T = c_*u` and `p ≤ C_J T` the hypothesis `p ≤ εu`, the error
`C_D√(p/u) ≤ 1/40` for the gap `1/16`, and the sum of the empirical errors over the legs. -/
theorem star_leg {R : StarData} (hR : R.Ok) {cs u T p : ℝ} (h : StarOK R cs) (hu : 0 < u)
    (hT : T = cs * u) (hp : 0 ≤ p ∧ p ≤ R.CJ * T) :
    p ≤ R.ε * u ∧ R.CD * √(p / u) ≤ 1 / 40 ∧ R.Nleg * (R.CD * √(p / u)) ≤ R.eM / 2 := by
  have h1 : p ≤ R.CJ * cs * u := by have := hp.2; rwa [hT, ← mul_assoc] at this
  have h2 : √(p / u) ≤ √(R.CJ * cs) := Real.sqrt_le_sqrt ((div_le_iff₀ hu).2 h1)
  have h3 : R.CD * √(p / u) ≤ R.CD * √(R.CJ * cs) := mul_le_mul_of_nonneg_left h2 hR.leg.1.le
  have hx : 0 ≤ R.CJ * cs := mul_nonneg (by linarith [hR.volume]) h.pos.1.le
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right h.small hu.le), h3.trans ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow, Real.sq_sqrt hx]
    linarith [h.gap]
  · exact (mul_le_mul_of_nonneg_left h3 (by linarith [hR.emp.1])).trans h.emp

end AndersonEdge
