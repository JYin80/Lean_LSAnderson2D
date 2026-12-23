module

public import Anderson2D.Resp.Defs
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Trans.Scale
public import Anderson2D.Resp.Sources
public import Anderson2D.Trans.Rows

/-!
# The transfer at one round

The transfer of §30.3 at the scales of a round of §34, with one set of constants for all rounds.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Free
open Anderson2D.Inner
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-- The transfer of §30.3 at the round `s`: `b = c₂a_s`, `τ_s = c₃a_s`, `α = τ_s/100`, `T
= t_s`, charge `(2m d_s + 1)/K` for `m ≤ C m_prev` pieces and `d_s = ⌊a_sK⌋`; one set of constants
for all rounds. -/
def RoundTransferStmt : Prop :=
  ∀ κm κp clo chi : ℝ, 0 < κm ∧ κm ≤ κp → 0 < clo ∧ clo ≤ chi →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol cvol ε₁ An : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 → 0 < ε₁ → 0 < An → ∃ Ak C : ℝ, 0 < Ak ∧ 0 < C ∧
    ∀ c₂ c₃ Cc C₁ Rs : ℝ, 0 < c₂ → 0 < c₃ → c₃ ≤ c₂ / 200 → 1 ≤ Cc → 1 < C₁ → 1 < Rs →
    ∀ᶠ M in atTop, ∀ (s : ℕ), 1 ≤ s → s ≤ 500 →
      ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l) (cg : Spatial.CellGrid l)
      (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (m : ℕ),
      TrnRange Cc M d.m (pVol l) → pVol l ≤ cvol * d.m →
      roundTime C₁ Rs M s ≤ pVol l / 100 → (m : ℝ) ≤ Cc * mPrev M s → (m : ℝ) ≤ M ^ 2 →
      TransferHypResp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An (c₂ * roundA M s)
        (c₃ * roundA M s) (c₃ * roundA M s / 100) (roundTime C₁ Rs M s) (d.m ^ Cpol) m
        ⌊roundA M s * d.m⌋₊ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C ((2 * m * ⌊roundA M s * d.m⌋₊ + 1) / d.m)
          ρ₀ (c₃ * roundA M s) (roundTime C₁ Rs M s) (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁

/-- `RoundTransferStmt` from the root transfer of §30.3. -/
theorem trn_roundTransfer (hE : TransferRootStmt) : RoundTransferStmt := by
  intro κm κp clo chi hκ hc
  obtain ⟨Cj, hCj, h⟩ := resp_transfer hE κm κp clo chi hκ hc
  refine ⟨Cj, hCj,
    fun k S hk hS hS1 ρ₀ q Hn Cpol cvol ε₁ An hρ hq hq1 hHn hCp hcv hcv1 hε hAn => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h k S hk hS hS1 ρ₀ q Hn Cpol cvol ε₁ hρ hq hq1 hHn hCp hcv hcv1 hε
  obtain ⟨Ak, C, s₀, m₀, hAk, hC, hs, h⟩ := h An hAn
  refine ⟨Ak, C, hAk, hC, fun c₂ c₃ Cc C₁ Rs hc₂ hc₃ hc₂₃ hCc hC₁ hRs => ?_⟩
  filter_upwards [trn_transfer_rows k C₀ s₀ m₀ c₂ c₃ Cc C₁ Rs hC₁ hRs hC₀ hs hc₂ hc₃ hc₂₃ hCc]
    with M hM
  intro s h1s hs5 l _ H Δall E d cg Δc Sc m hr hp hT hm hm2 hTH hx hy
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hM d.m (pVol l) s m hr h1s hs5 hm hm2
  exact h _ _ _ b1 b2 b3 b4 (by positivity) le_rfl l H Δall E d cg Δc Sc _ m _ b5 b6 b7 b8 hT hp
    hTH hx hy b9

end Anderson2D.Trans
