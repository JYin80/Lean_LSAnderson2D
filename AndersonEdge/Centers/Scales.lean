module

public import AndersonEdge.Jump.Scales

/-!
# The scales of the selection of the sites

§36 [sec:centers]: the precision `U = e^{10L}` of the charts, the local parameter `M'` of a late
time, the size of the squares, the number of the candidates, and the exponent rows of §36.
-/

@[expose] public section

open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The precision `U = e^{10L}` of the charts, §36.1 [inw:30.1]. -/
def precU (u : ℝ) : ℝ := Real.exp (10 * listCost u)

/-- The local parameter `M'` of a late time `t`: `(M')^{−1} = γ(1 − e^{−t})`, `γ = h²/u`, §36.1
[inw:30.1]. -/
def lateM (u h t : ℝ) : ℝ := u / (h ^ 2 * (1 - Real.exp (-t)))

/-- The number `N = ⌊√M' U^{−24B}⌋` of the small square at a late time, §36.1 [inw:30.1]. -/
def locN (B u h t : ℝ) : ℕ := ⌊√(lateM u h t) * precU u ^ (-(24 * B))⌋₊

/-- One less than the number `⌈u^{120}⌉` of the candidates in a box, §36.1 [inw:30.1]. -/
def candLast (u : ℝ) : ℕ := ⌈u ^ 120⌉₊ - 1

/-- The size `s` of the new part in the change from the time `r` to the time `t`:
`s² = (e^{−r} − e^{−t})/(1 − e^{−t})`, §39.1 [inw:33.1]. -/
def newAmp (r t : ℝ) : ℝ := √((Real.exp (-r) - Real.exp (-t)) / (1 - Real.exp (-t)))

end AndersonEdge
