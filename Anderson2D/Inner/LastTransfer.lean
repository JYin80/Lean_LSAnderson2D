module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.Rows
public import Anderson2D.Inner.Run
public import Anderson2D.Resp.Sources
public import Anderson2D.Resp.TransferUnif

/-!
# The last transfer

The transfer of §30.3 at the last time and the data of the native matrix, §33.7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### The transfer of §30.3 at the last time -/

/-- local part, O5: the transfer of §30.3 at `b' = c_2a_*`, `τ_* = c_3a_*`, `α = τ_*/100` with the
charge `(2md_* + 1)/K` for `m ≤ D^{.000073}` pieces. -/
def LastTransferStmt : Prop :=
  ∀ κm κp clo chi : ℝ, 0 < κm ∧ κm ≤ κp → 0 < clo ∧ clo ≤ chi →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol cvol ε₁ An : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 → 0 < ε₁ → 0 < An → ∃ Ak C : ℝ, 0 < Ak ∧ 0 < C ∧
    ∀ c₂ c₃ Cc : ℝ, 0 < c₂ → 0 < c₃ → c₃ ≤ c₂ / 200 → 1 ≤ Cc →
    ∀ᶠ M in atTop, ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l) (cg : Spatial.CellGrid l)
      (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (m : ℕ),
      CenRange Cc M d.m (pVol l) → pVol l ≤ cvol * d.m → lastTime M ≤ pVol l / 100 →
      (m : ℝ) ≤ dPow M (73 / 1000000) →
      TransferHypResp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An (c₂ * aStar M) (cenTau c₃ M)
        (cenTau c₃ M / 100) (lastTime M) (d.m ^ Cpol) m ⌊aStar M * d.m⌋₊ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C ((2 * m * ⌊aStar M * d.m⌋₊ + 1) / d.m) ρ₀
          (cenTau c₃ M) (lastTime M) (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁

/-- The scalar premises of the transfer of §30.3 at the last time, from the rows of the last
return and (33.8)
[inner:terminal]. -/
theorem inner_transfer_rows (k : ℕ) (C₀ s m₀ c₂ c₃ Cc : ℝ) (hC₀ : 1 ≤ C₀) (hs : 0 < s)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₂₃ : c₃ ≤ c₂ / 200) (hCc : 1 ≤ Cc) :
    ∀ᶠ M in atTop, ∀ (K p : ℝ) (m : ℕ), CenRange Cc M K p → (m : ℝ) ≤ dPow M (73 / 1000000) →
      0 < c₂ * aStar M ∧ c₂ * aStar M ≤ 1 / 200 ∧ 0 < cenTau c₃ M ∧
      cenTau c₃ M ≤ min (c₂ * aStar M / 200) (1 / (1000 * ((k : ℝ) + 15))) ∧
      1 ≤ ⌊aStar M * K⌋₊ ∧ m₀ ≤ K ∧
      C₀ * Real.log (Real.exp 1 * K) ≤ cenTau c₃ M / 100 * lastTime M ∧
      Real.log m ≤ c₂ * aStar M / 8 * lastTime M ∧
      (2 * m * ⌊aStar M * K⌋₊ + 1 : ℝ) / K ≤ s := by
  have lin : ∀ a b : ℝ, 0 < b → ∀ᶠ δ : ℝ in 𝓝[>] 0, a * δ ≤ b := fun a b hb => by
    have : Tendsto (fun δ : ℝ => a * δ) (𝓝[>] 0) (𝓝 (a * 0)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hb)).mono fun _ h => h.le
  have hk15 : (0 : ℝ) < 1 / (1000 * ((k : ℝ) + 15)) := by positivity
  obtain ⟨δ, d1, d2, d3, d4, d5, d6, d7, hδ⟩ :=
    ((lin 1 1 one_pos).and ((lin 3 s hs).and ((lin c₂ (1 / 200) (by norm_num)).and
      ((lin c₃ _ hk15).and ((lin (C₀ * (2 + Real.log Cc)) (c₃ / 100) (by positivity)).and
      ((lin 8 c₂ hc₂).and ((lin m₀ 1 one_pos).and self_mem_nhdsWithin))))))).exists
  have hδ0 : 0 < δ := hδ
  filter_upwards [inner_rows (C₁ := 2) (Rs := 2) (c₃ := c₃) (B := Cc) (δ := δ) (by norm_num)
    (by norm_num) hc₃ hCc hδ0, eventually_ge_atTop (1 : ℝ)] with M hM hM1
  intro K p m hr hm
  obtain ⟨r1, r2, r3, r4, -⟩ := hM K p hr
  obtain ⟨hΛ, hK1, hK2, hp1, -⟩ := hr
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hD1 : 1 ≤ Transmission.transD M := by
    unfold Transmission.transD; exact Real.one_le_rpow hM1 (by norm_num)
  have hDM : Transmission.transD M ≤ M := by
    unfold Transmission.transD
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one M)
  have hD73 : 1 ≤ dPow M (73 / 1000000) := Real.one_le_rpow hD1 (by norm_num)
  have hD73' : dPow M (73 / 1000000) ≤ M :=
    ((Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one _)).trans hDM
  have ha0 : 0 < aStar M := Real.rpow_pos_of_pos (by linarith) _
  have ha1 : aStar M ≤ δ := by
    refine le_trans ?_ r2
    have : 1 ≤ Cc * dPow M (73 / 1000000) := one_le_mul_of_one_le_of_one_le hCc hD73
    nlinarith
  have hK0 : 0 < K := by
    have : 0 < Cc * K := (div_pos hM0 hΛ0).trans_le hK1
    exact pos_of_mul_pos_right this (by linarith)
  have hsq : 1 ≤ δ * √K := r4.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)) hδ0.le)
  have hsq1 : 1 ≤ √K := hsq.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith))
  have hsK : √K ≤ K := by
    nlinarith [Real.mul_self_sqrt hK0.le]
  have hδK : 1 ≤ δ * K := hsq.trans (mul_le_mul_of_nonneg_left hsK hδ0.le)
  have haK : 1 ≤ aStar M * K := by
    have h1 : 1 ≤ aStar M * √K := r4.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact h1.trans (mul_le_mul_of_nonneg_left hsK ha0.le)
  have hT0 : 0 ≤ lastTime M := mul_nonneg hM0.le (Real.rpow_nonneg (by linarith) _)
  have hTJ : 0 ≤ levelTime 2 2 M (cenJ 2 2 M) := by unfold levelTime; positivity
  have hΛT : Real.log M ≤ δ * (aStar M * lastTime M) := by linarith
  have haT : 0 ≤ aStar M * lastTime M := by positivity
  have hcen : cenTau c₃ M = c₃ * aStar M := rfl
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left ha1 hc₂.le).trans d3, by rw [hcen]; positivity,
    le_min (by rw [hcen]; nlinarith)
      (by rw [hcen]; exact (mul_le_mul_of_nonneg_left ha1 hc₃.le).trans d4),
    Nat.le_floor (by exact_mod_cast haK), ?_, ?_, ?_, ?_⟩
  · -- `m₀ ≤ K`
    rcases le_or_gt m₀ 0 with h0 | h0
    · linarith
    · have : m₀ * 1 ≤ m₀ * (δ * K) := mul_le_mul_of_nonneg_left hδK h0.le
      nlinarith
  · -- the logarithm of `K`
    have hlK : Real.log K ≤ Real.log Cc + Real.log M := by
      rw [← Real.log_mul (by linarith) hM0.ne']
      refine Real.log_le_log hK0 (hK2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
      exact div_le_self hM0.le hΛ
    have hlC : 0 ≤ Real.log Cc := Real.log_nonneg hCc
    rw [Real.log_mul (Real.exp_pos 1).ne' hK0.ne', Real.log_exp, hcen]
    have h1 : 1 + Real.log K ≤ (2 + Real.log Cc) * Real.log M := by nlinarith
    calc C₀ * (1 + Real.log K) ≤ C₀ * ((2 + Real.log Cc) * (δ * (aStar M * lastTime M))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left hΛT (by linarith)
      _ = C₀ * (2 + Real.log Cc) * δ * (aStar M * lastTime M) := by ring
      _ ≤ c₃ / 100 * (aStar M * lastTime M) := mul_le_mul_of_nonneg_right d5 haT
      _ = _ := by ring
  · -- the number of pieces
    have h1 : Real.log m ≤ Real.log M := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; simpa using hΛ0.le
      · exact Real.log_le_log (by exact_mod_cast h0) (hm.trans hD73')
    calc Real.log m ≤ δ * (aStar M * lastTime M) := h1.trans hΛT
      _ ≤ c₂ / 8 * (aStar M * lastTime M) := mul_le_mul_of_nonneg_right (by linarith) haT
      _ = _ := by ring
  · -- the charge
    rw [div_le_iff₀ hK0]
    have hn : (⌊aStar M * K⌋₊ : ℝ) ≤ aStar M * K := Nat.floor_le (by positivity)
    have hma : (m : ℝ) * aStar M ≤ δ := by
      refine le_trans ?_ r2
      have : (m : ℝ) ≤ Cc * dPow M (73 / 1000000) :=
        hm.trans (le_mul_of_one_le_left (by linarith) hCc)
      exact mul_le_mul_of_nonneg_right this ha0.le
    have h1 : (m : ℝ) * ⌊aStar M * K⌋₊ ≤ δ * K := by
      calc (m : ℝ) * ⌊aStar M * K⌋₊ ≤ m * (aStar M * K) :=
            mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
        _ = m * aStar M * K := by ring
        _ ≤ δ * K := mul_le_mul_of_nonneg_right hma hK0.le
    have h2 : 3 * δ * K ≤ s * K := mul_le_mul_of_nonneg_right d2 hK0.le
    linarith

/-- the local transfer from the root transfer. -/
theorem inner_lastTransfer (hE : TransferRootStmt) : LastTransferStmt := by
  intro κm κp clo chi hκ hc
  obtain ⟨Cj, hCj, h⟩ := resp_transfer hE κm κp clo chi hκ hc
  refine ⟨Cj, hCj, fun k S hk hS hS1 ρ₀ q Hn Cpol cvol ε₁ An hρ hq hq1 hHn hCp hcv hcv1 hε
    hAn => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h k S hk hS hS1 ρ₀ q Hn Cpol cvol ε₁ hρ hq hq1 hHn hCp hcv hcv1 hε
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, h⟩ := h An hAn
  refine ⟨Ak, C, hAk, hC, fun c₂ c₃ Cc hc₂ hc₃ hc₂₃ hCc => ?_⟩
  filter_upwards [inner_transfer_rows k C₀ s m₀ c₂ c₃ Cc hC₀ hs hc₂ hc₃ hc₂₃ hCc] with M hM
  intro l _ H Δall E d cg Δc Sc m hr hp hT hm hTH hx hy
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hM d.m (pVol l) m hr hm
  exact h _ _ _ b1 b2 b3 b4 (by positivity) le_rfl l H Δall E d cg Δc Sc _ m _ b5 b6 b7 b8 hT hp
    hTH hx hy b9

/-- The last transfer with the source ceilings `srcOf sl Hs` gives `J₀, J₆₀ ≤ c` after the
restoration, for every order `k`, every `Hs ≥ sl` and all later constants. -/
def LowRestored (κm κp clo chi sl c : ℝ) : Prop :=
    ∀ (k : ℕ) (Hs : ℝ), 120 ≤ k → sl ≤ Hs →
    ∀ ρ₀ q Hn Cpol cvol ε₁ An : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 → 0 < ε₁ → 0 < An →
    ∀ c₂ c₃ Cc : ℝ, 0 < c₂ → 0 < c₃ → c₃ ≤ c₂ / 200 → 1 ≤ Cc →
    ∀ᶠ M in atTop, ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l) (cg : Spatial.CellGrid l)
      (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (m : ℕ),
      CenRange Cc M d.m (pVol l) → pVol l ≤ cvol * d.m → lastTime M ≤ pVol l / 100 →
      (m : ℝ) ≤ dPow M (73 / 1000000) →
      TransferHypResp H E d cg Δall Δc Sc κm κp clo chi k (srcOf sl Hs) q Hn An (c₂ * aStar M)
        (cenTau c₃ M) (cenTau c₃ M / 100) (lastTime M) (d.m ^ Cpol) m ⌊aStar M * d.m⌋₊ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        (restored H Δall E d ν').J 0 ≤ c ∧ (restored H Δall E d ν').J 60 ≤ c

/-- **Low ceilings after the restoration.** From `resp_transfer` through `LastTransferStmt`: the
bound `J₀, J₆₀ ≤ c` holds for every `c` beyond a threshold that depends on `κ_±`, the cell masses
and `sl` only. So `c` is fixed before `k`, `Hs` and the operator constants. -/
theorem inner_restored_low (hL : LastTransferStmt) (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) (sl : ℝ) (hsl : 1 ≤ sl) :
    ∀ᶠ c : ℝ in atTop, LowRestored κm κp clo chi sl c := by
  obtain ⟨Cj, -, h⟩ := hL κm κp clo chi hκ hc
  filter_upwards [eventually_ge_atTop (4 * (Cj 0 * (1 + sl) ^ (2 * 0 + 6) + 1) ^ 4),
    eventually_ge_atTop (4 * (Cj 30 * (1 + sl) ^ (2 * 30 + 6) + 1) ^ 4)] with c c0 c30
  intro k Hs hk hHs ρ₀ q Hn Cpol cvol ε₁ An p1 p2 p3 p4 p5 p6 p7 p8 p9 c₂ c₃ Cc q1 q2 q3 q4
  obtain ⟨Ak, C, -, -, h⟩ := h k (srcOf sl Hs) hk (srcOf_mono hHs) (srcOf_one hsl hHs) ρ₀ q Hn Cpol
    cvol ε₁ An p1 p2 p3 p4 p5 p6 p7 p8 p9
  filter_upwards [h c₂ c₃ Cc q1 q2 q3 q4] with M h
  intro l _ H Δall E d cg Δc Sc m r1 r2 r3 r4 r5 r6 r7
  obtain ⟨u, v⟩ := h l H Δall E d cg Δc Sc m r1 r2 r3 r4 r5 r6 r7
  refine ⟨u, fun ν' hν => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hJ, -⟩ := v ν' hν
  exact ⟨(hJ 0 (by omega)).trans c0, (hJ 30 (by omega)).trans c30⟩

/-! ### The data of a restored state -/

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The `ℓ²` triangle inequality on a finite set. -/
private theorem lastTransfer_l2_add (s : Finset (Site l)) (u v w : Site l → ℂ) {a b : ℝ}
    (h1 : Real.sqrt (∑ x ∈ s, ‖u x - v x‖ ^ 2) ≤ a)
    (h2 : Real.sqrt (∑ x ∈ s, ‖v x - w x‖ ^ 2) ≤ b) :
    Real.sqrt (∑ x ∈ s, ‖u x - w x‖ ^ 2) ≤ a + b := by
  refine le_trans ?_ (add_le_add h1 h2)
  have h := Real.Lp_add_le (p := 2) s (fun x => ‖u x - v x‖) (fun x => ‖v x - w x‖) (by norm_num)
  simp only [abs_norm, Real.rpow_two] at h
  simp only [← Real.sqrt_eq_rpow] at h
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) h
  rw [abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h3 := norm_add_le (u x - v x) (v x - w x)
  rwa [sub_add_sub_cancel] at h3

/-- The cell form is nonnegative. -/
private theorem lastTransfer_form_nonneg (G : Spatial.CellGrid l) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- `J_j ≤ J_0 + J_n` for `j ≤ n` at positive masses. -/
private theorem lastTransfer_J_le (d : RespData l) (hc : ∀ a, 0 < d.mass a) {j n : ℕ}
    (hjn : j ≤ n) : d.J j ≤ d.J 0 + d.J n := by
  refine ciSup_le fun a => ?_
  refine le_trans ?_ (add_le_add (rootCorrect_J_le d 0 a) (rootCorrect_J_le d n a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := detect_rho_nonneg d a b
  have hp : d.rho a b ^ (2 * j) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * n) := by
    rw [Nat.mul_zero, pow_zero]
    rcases le_total (d.rho a b) 1 with h | h
    · linarith [pow_le_one₀ hρ h (n := 2 * j), pow_nonneg hρ (2 * n)]
    · linarith [pow_le_pow_right₀ h (by omega : 2 * j ≤ 2 * n)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (hc b).le) (sq_nonneg (d.D a b))
  linarith

/-- (9.3) holds at a lower order and with a larger constant. -/
private theorem lastTransfer_cell_mono (d : RespData l) (hc : ∀ a, 0 < d.mass a) {k n : ℕ}
    (hkn : k ≤ n) {A A' : ℝ} (hA : A ≤ A') {G : Spatial.CellGrid l} (h : CellWeighted d n A G) :
    CellWeighted d k A' G := by
  intro S hS I x
  refine le_trans (transferSquares_w4_mono _ hc _ _ fun a => ?_) ((h S hS I x).trans
    (mul_le_mul_of_nonneg_right hA (detect_wNorm_nonneg _ _ hc _)))
  have hr : 0 ≤ rhoSet d (cellSet G I) a := by
    unfold Probe.rhoSet
    split_ifs with h0
    · exact (Finset.le_inf'_iff _ _).2 fun b _ => detect_rho_nonneg d a b
    · exact le_rfl
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hkn) (norm_nonneg _)

/-- The data (23.4)–(23.6) after a jump with a small charge, from the low data with slack one half
before it. -/
private theorem lastTransfer_sharp (clo qg e b B C : ℝ) (hclo : 0 < clo) (hqg : 0 < qg)
    (he : 0 < e) (hb : 0 < b) (hB : 0 < B) (hC : 0 < C) : ∃ s : ℝ, 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (cg : Spatial.CellGrid l) (d ds : RespData l)
      (κm κp ρ₀ Cent Cm : ℝ) (m : ℂ) (k : ℕ) (ρ τ T : ℝ) (Dc : ℕ → ℝ) (Ak ε₁ H₃ : ℝ) (J' : Finset ℕ)
      (K' : ℕ → ℝ), ds.m = d.m → ds.β = d.β → 0 < d.m → 0 < d.β → (∀ a, 0 < ds.y a) → 0 ≤ ρ →
      ρ ≤ s →
      EntranceLow d T (1 / 2 * qg) Cent (Real.exp Cent) Cm 1 m ρ₀ (1 / 2 * e) (b / (1 / 2))
        (1 / 2 * B) κm κp cg J' K' →
      (∀ I, clo ≤ cg.cellMass d.mass I) → TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak ε₁ →
      7 * τ ≤ 1 → 1 ≤ Cent → 0 ≤ T → ds.J 0 ≤ Cent → ds.J 60 ≤ Cent →
      4 * (Dc k + 1) ^ 4 ≤ H₃ → Ak ≤ H₃ →
      EntranceLow ds T qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp cg {0, 60} (fun _ => Cent) ∧
        EntranceHigh ds k H₃ cg := by
  obtain ⟨CJ, hCJ, hJF⟩ := Spatial.spatial_jumpForm clo hclo
  set s₀ : ℝ := min 1 (min (qg / 2) (min (e / 2) (min (b / (2 * b * CJ + 1))
    (B / 2 / (B / 2 * CJ + 1))))) with hs₀
  have hs0 : 0 < s₀ := by
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min ?_ ?_))) <;>
      positivity
  refine ⟨s₀ / C, by positivity, ?_⟩
  intro l _ cg d ds κm κp ρ₀ Cent Cm m k ρ τ T Dc Ak ε₁ H₃ J' K' hm hβ hm0 hβ0 hy hρ hρs hlow
    hmass hT hτ hCent hT0 hJ0 hJ60 hDk hAk
  obtain ⟨a1, a2, ⟨a3, a4, a5⟩, a6, a7, -⟩ := hlow
  obtain ⟨-, -, -, c4, c5, c6, c7, c8, c9, c10, -, -⟩ := hT
  set x := C * ρ with hx
  have hx0 : 0 ≤ x := by positivity
  have hxs : x ≤ s₀ := by
    rw [hx]
    calc C * ρ ≤ C * (s₀ / C) := mul_le_mul_of_nonneg_left hρs hC.le
      _ = s₀ := by field_simp
  have hx1 : x ≤ 1 := hxs.trans (min_le_left _ _)
  have hx2 : x ≤ qg / 2 := hxs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : x ≤ e / 2 := hxs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hx4 : x ≤ b / (2 * b * CJ + 1) := hxs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hx5 : x ≤ B / 2 / (B / 2 * CJ + 1) := hxs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  rw [le_div_iff₀ (by positivity)] at hx4 hx5
  have hh : ds.h = d.h := by unfold RespData.h; rw [hm, hβ]
  have hh0 : 0 < d.h := div_pos hβ0 hm0
  have hell : ellOf ds = ellOf d := by unfold ellOf; rw [hh]
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh0 (pow_pos (a2 a).1 2)
  have hc' : ∀ a, 0 < ds.mass a := fun a => mul_pos (hh ▸ hh0) (pow_pos (hy a) 2)
  refine ⟨⟨?_, fun a => ⟨hy a, ?_⟩, ⟨a3, a4, fun x₀ y₀ R hR => ?_⟩, hell ▸ a6, fun f => ?_,
    fun j hj => ?_⟩, ?_, ?_⟩
  · have h := rootFixed_op_add (by positivity) hx0 a1 c4
    rw [add_sub_cancel] at h
    exact continuationTheoremSteps_opNorm_mono h (by positivity) (by linarith)
  · refine (c6 a).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 7 * τ * T ≤ 1 * T := mul_le_mul_of_nonneg_right hτ hT0
    nlinarith
  · rw [hell] at hR
    refine (lastTransfer_l2_add _ _ _ _ (c7 x₀ y₀ R hR) (a5 x₀ y₀ R hR)).trans ?_
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  · have hF := lastTransfer_form_nonneg cg (fun a => (hc' a).le) f
    have h1 := hJF l cg κm κp (ellOf d) d.mass ds.mass x a6 hc hc' hmass hx0 hx1 (fun I => ?_) f
    swap
    · rw [← Finset.sum_filter]
      exact (Real.sqrt_le_left hx0).2 (c5 I)
    have h2 := c8 f
    obtain ⟨h3, h4⟩ := a7 (cg.jumpMap d.mass ds.mass f)
    change |lapForm ds f - lapForm d (cg.jumpMap d.mass ds.mass f)| ≤ _ at h2
    rw [abs_le] at h1 h2
    set F := cg.form ds.mass f
    set F0 := cg.form d.mass (cg.jumpMap d.mass ds.mass f)
    set L := lapForm d (cg.jumpMap d.mass ds.mass f)
    have h5 : b / (1 / 2) * F0 = 2 * b * F0 := by ring
    rw [h5] at h3
    have k1 := mul_le_mul_of_nonneg_right hx4 hF
    have k2 := mul_le_mul_of_nonneg_right hx5 hF
    have k3 : 2 * b * (F - CJ * x * F) ≤ 2 * b * F0 :=
      mul_le_mul_of_nonneg_left (by linarith [h1.1]) (by positivity)
    have k4 : 1 / 2 * B * F0 ≤ 1 / 2 * B * (F + CJ * x * F) :=
      mul_le_mul_of_nonneg_left (by linarith [h1.2]) (by positivity)
    constructor
    · linarith [h2.1]
    · linarith [h2.2]
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hJ0
    · rw [Finset.mem_singleton.1 hj]; exact hJ60
  · exact (c9 k le_rfl).trans hDk
  · intro S hS I v
    have hne : (cellSet cg I).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := hmass I
      have h2 : cg.cellMass d.mass I = ∑ a ∈ cellSet cg I, d.mass a := by
        unfold Spatial.CellGrid.cellMass Probe.cellSet
        rw [Finset.sum_filter]
      rw [h2, h0, Finset.sum_empty] at h1
      linarith
    have h3 : WeightedOpLe ds (cellSet cg I) (fun a => (1 + rhoSet ds (cellSet cg I) a) ^ k) S
        Ak := by
      rcases hS with rfl | hS
      · exact (c10 _ hne).1
      · rw [Set.mem_singleton_iff.1 hS]; exact (c10 _ hne).2
    refine (h3 (restrictTo (cellSet cg I) v) fun a ha => ite_eq_right ha).trans ?_
    exact mul_le_mul_of_nonneg_right hAk (detect_wNorm_nonneg _ _ hc' _)

/-- The low data with slack one half and the high bounds of order `4k` give the data (23.4)–(23.6)
at the same state. -/
private theorem lastTransfer_same {d : RespData l} {cg : Spatial.CellGrid l}
    {κm κp ρ₀ Cent Cm qg e b B T H₂ H₃ : ℝ} {m : ℂ} {k : ℕ} (hd : 0 < d.h) (hqg : 0 ≤ qg)
    (he : 0 < e) (hb : 0 < b) (hB : 0 < B) (hC : 0 ≤ Cent) (hH : H₂ ≤ H₃)
    (hlow : EntranceLow d T (1 / 2 * qg) Cent (Real.exp Cent) Cm 1 m ρ₀ (1 / 2 * e) (b / (1 / 2))
      (1 / 2 * B) κm κp cg {0, 60} fun _ => 1 / 2 * Cent)
    (hJ : d.J 0 + d.J (2 * (4 * k)) ≤ H₂) (hw : CellWeighted d (4 * k) H₂ cg) :
    EntranceLow d T qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp cg {0, 60} (fun _ => Cent) ∧
      EntranceHigh d k H₃ cg := by
  obtain ⟨a1, a2, ⟨a3, a4, a5⟩, a6, a7, a8⟩ := hlow
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hd (pow_pos (a2 a).1 2)
  refine ⟨⟨continuationTheoremSteps_opNorm_mono a1 (by positivity) (by linarith), a2,
    ⟨a3, a4, fun x₀ y₀ R hR => (a5 x₀ y₀ R hR).trans ?_⟩, a6, fun f => ?_, fun j hj =>
      (a8 j hj).trans (by linarith)⟩, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have hF := lastTransfer_form_nonneg cg (fun a => (hc a).le) f
    obtain ⟨h1, h2⟩ := a7 f
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hF) h1,
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hF)⟩
    linarith [show b / (1 / 2) = 2 * b by ring]
  · exact ((lastTransfer_J_le d hc (by omega)).trans hJ).trans hH
  · exact lastTransfer_cell_mono d hc (by omega) hH hw

end State

/-! ### The residuals of a set of supertiles -/

section Residuals

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
  {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of one supertile vanishes off its residual cells. -/
private theorem lastTransfer_tile_zero (h : ResidOK D₂ M K tile C r) {A : TileIndex N₁ N₂}
    {x z : Site L} (hx : x ∉ r.cells A ∨ z ∉ r.cells A) : (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, hl, hd, -⟩ := h A
  rw [Matrix.add_apply, hl x z hx, zero_add, rdiag, diagonal_apply]
  split_ifs with hxz
  · subst hxz
    rw [hd x (by tauto), Complex.ofReal_zero]
  · rfl

/-- One supertile meets each row. -/
private theorem lastTransfer_apply (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x z : Site L) :
    r.Δ S x z = if tile x ∈ S then (r.lr (tile x) + rdiag (r.dg (tile x))) x z else 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  have h0 : ∀ A ∈ S, A ≠ tile x → (r.lr A + rdiag (r.dg A)) x z = 0 := fun A _ hA =>
    lastTransfer_tile_zero h (Or.inl fun hx => hA ((h A).2.2.1 x hx).symm)
  split_ifs with hS
  · exact Finset.sum_eq_single_of_mem _ hS h0
  · exact Finset.sum_eq_zero fun A hA => h0 A hA fun e => hS (e ▸ hA)

/-- The change vanishes off the residual cells. -/
private theorem lastTransfer_supp (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (hx : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  classical
  rw [lastTransfer_apply h]
  split_ifs with hS
  · refine lastTransfer_tile_zero h (hx.imp ?_ ?_) <;>
      exact fun h1 h2 => h1 (Finset.mem_biUnion.2 ⟨_, hS, h2⟩)
  · rfl

/-- The change is real symmetric. -/
private theorem lastTransfer_sym (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) := by
  refine ⟨?_, fun x z => ?_⟩
  · refine isSelfAdjoint_sum S fun A _ => ?_
    exact IsSelfAdjoint.add (h A).2.1.1
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (r.dg A x)))
  · rw [lastTransfer_apply h]
    split_ifs
    · rw [Matrix.add_apply, Complex.add_im, (h _).2.1.2, zero_add, rdiag, diagonal_apply]
      split_ifs <;> simp
    · rfl

/-- The range and the row sums of the change. -/
private theorem lastTransfer_hop (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M)
    (S : Finset (TileIndex N₁ N₂)) {Kp : ℝ} (hK : M ^ D₂ ≤ Kp) : HopRange (r.Δ S) Kp := by
  have hP : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM _
  have hoff : ∀ x z, x ≠ z → ‖r.Δ S x z‖ ≤ ‖r.lr (tile x) x z‖ := fun x z hxz => by
    rw [lastTransfer_apply h]
    split_ifs
    · rw [Matrix.add_apply, rdiag, diagonal_apply_ne _ hxz, add_zero]
    · rw [norm_zero]; exact norm_nonneg _
  have hh := fun A => (h A).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    have h1 := hoff x z hne
    rw [(hh (tile x)).1 x z (hK.trans_lt hxz), norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  · refine le_trans (Finset.sum_le_sum fun z hz => ?_) (((hh (tile x)).2 x).trans hK)
    exact hoff x z (Finset.ne_of_mem_erase hz).symm

/-- The number of residual cells and the norm of the change. -/
private theorem lastTransfer_size (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) + ‖r.Δ S‖ ≤ M ^ D₂ * S.card +
      (2 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * ∑ A ∈ S, r.B A := by
  classical
  have hc : 0 ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (Real.rpow_nonneg hM _) _)
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) := by
    have h0 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h0.trans (Finset.sum_le_sum fun A _ => ?_)
    exact (h A).2.2.2.2.2.2.2.2.1
  have h2 : ‖r.Δ S‖ ≤ ∑ A ∈ S, (M ^ D₂ * r.B A +
      K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (norm_add_le _ _).trans ?_)
    obtain ⟨hB, -, -, -, -, hm, hu, -, -, -, hn, -⟩ := h A
    refine add_le_add hn ?_
    unfold rdiag
    rw [l2_opNorm_diagonal]
    by_cases hAC : A ∈ C
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun x => |r.dg A x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)).trans (hm hAC).2
    · rw [(hu hAC).1]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      simpa using mul_nonneg hc hB
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- The change of `S` agrees with that of a larger set on a row without other residual cells. -/
private theorem lastTransfer_local (h : ResidOK D₂ M K tile C r) {S O : Finset (TileIndex N₁ N₂)}
    (hSO : S ⊆ O) {x : Site L} (hx : x ∈ r.cells (tile x) → tile x ∈ O → tile x ∈ S)
    (z : Site L) : r.Δ O x z = r.Δ S x z := by
  rw [lastTransfer_apply h, lastTransfer_apply h]
  by_cases h1 : x ∈ r.cells (tile x)
  · by_cases h2 : tile x ∈ O
    · rw [ite_eq_left h2, ite_eq_left (hx h1 h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (hSO h3)]
  · rw [lastTransfer_tile_zero h (Or.inl h1)]
    simp

/-- The range of the change lies in the coordinates of the support. -/
private theorem lastTransfer_src (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x : Site L) : srcSpace (r.Δ S) x ⊆ srcSpace (projOn (r.supp S)) x := by
  rintro ξ ⟨u, t, rfl⟩
  refine ⟨r.Δ S *ᵥ u, t, ?_⟩
  congr 1
  funext y
  unfold projOn
  rw [mulVec_diagonal]
  split_ifs with hy
  · rw [one_mul]
  · rw [zero_mul]
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun z _ => by rw [lastTransfer_supp h S (Or.inl hy), zero_mul]

end Residuals

/-- A family of at most `m` sets, numbered by `Fin m` with gaps. -/
private theorem lastTransfer_enum {β : Type*} {m : ℕ} (F : Finset β) (hF : F.card ≤ m) :
    ∃ g : Fin m → Option β, (∀ c Q, g c = some Q → Q ∈ F) ∧ (∀ Q ∈ F, ∃ c, g c = some Q) ∧
      ∀ c c' Q, g c = some Q → g c' = some Q → c = c' := by
  classical
  refine ⟨fun c => if h : (c : ℕ) < F.card then some (F.equivFin.symm ⟨c, h⟩ : β) else none,
    fun c Q hc => ?_, fun Q hQ => ?_, fun c c' Q h1 h2 => ?_⟩
  · simp only at hc
    split_ifs at hc with h
    rw [← Option.some.inj hc]
    exact Subtype.property _
  · refine ⟨⟨F.equivFin ⟨Q, hQ⟩, (Fin.is_lt _).trans_le hF⟩, ?_⟩
    simp
  · simp only at h1 h2
    split_ifs at h1 h2 with h3 h4
    have := F.equivFin.symm.injective (Subtype.ext ((Option.some.inj h1).trans
      (Option.some.inj h2).symm))
    exact Fin.ext (by simpa using this)

/-- The residual cells of `S` as `m` disjoint pieces, each a part of `S` or empty. -/
private theorem lastTransfer_pieces {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
    {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}
    (h : ResidOK D₂ M K tile C r) (G : SimpleGraph (TileIndex N₁ N₂))
    (S : Finset (TileIndex N₁ N₂)) {m : ℕ} (hm : (comps G S).card ≤ m) :
    ∃ Sp : Fin m → Finset (Site L), r.supp S = Finset.univ.biUnion Sp ∧
      (∀ c c', c ≠ c' → Disjoint (Sp c) (Sp c')) ∧
      ∀ c, Sp c = ∅ ∨ ∃ Q ∈ comps G S, Sp c = r.supp Q := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := lastTransfer_enum (comps G S) hm
  have hcell : ∀ (P : Finset (TileIndex N₁ N₂)) x, x ∈ r.supp P → tile x ∈ P := by
    intro P x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
    rw [(h A).2.2.1 x hxA]
    exact hA
  refine ⟨fun c => (g c).elim ∅ r.supp, ?_, fun c c' hcc => ?_, fun c => ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc⟩ := g2 _ (graphs_mem_comps.2 ⟨A, hA, rfl⟩)
      refine ⟨c, ?_⟩
      rw [hc]
      exact Finset.mem_biUnion.2 ⟨A, graphs_self_mem _ hA, hxA⟩
    · rintro ⟨c, hx⟩
      rcases hc : g c with _ | Q
      · rw [hc] at hx
        exact absurd hx (Finset.notMem_empty x)
      · rw [hc] at hx
        obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
        exact Finset.mem_biUnion.2 ⟨A, graphs_subset (g1 c Q hc) hA, hxA⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => hcc ?_
    simp only at hx hx'
    rcases hc : g c with _ | Q
    · rw [hc] at hx
      exact absurd hx (Finset.notMem_empty x)
    rcases hc' : g c' with _ | Q'
    · rw [hc'] at hx'
      exact absurd hx' (Finset.notMem_empty x)
    rw [hc] at hx
    rw [hc'] at hx'
    have e : Q = Q' := (graphs_eq_compOf (g1 c Q hc) (hcell _ _ hx)).symm.trans
      (graphs_eq_compOf (g1 c' Q' hc') (hcell _ _ hx'))
    exact g3 c c' Q hc (e ▸ hc')
  · simp only
    rcases hc : g c with _ | Q
    · exact Or.inl rfl
    · exact Or.inr ⟨Q, g1 c Q hc, rfl⟩

/-- `OpNormLe` at the operator norm. -/
private theorem lastTransfer_op_norm {l : ℕ} [NeZero l] (A : Matrix (Site l) (Site l) ℂ) :
    OpNormLe A ‖A‖ := by
  refine rootFixed_op_of_nrm fun v => ?_
  rw [transferSquares_nrm_eq, transferSquares_nrm_eq]
  exact l2_opNorm_mulVec A (WithLp.toLp 2 v)

/-- A gapped positive root of a real symmetric matrix gives the state at the potential `0`. -/
private theorem lastTransfer_state {l : ℕ} [NeZero l] {N : Matrix (Site l) (Site l) ℂ}
    (hN : RealSym N) {γ T q : ℝ} (hγ : 0 < γ) {ν : Site l → ℂ}
    (hν : IsGappedRoot N 0 (remVar γ T) q ν) :
    ((0 : Site l → ℝ), T) ∈ rootDomain' N 0 γ ∧ stateData' N 0 γ (0, T) =
      ⟨1 / γ, remVar γ T, (fieldPencil N 0 (remVar γ T) ν)⁻¹, ν⟩ := by
  have h0 : respHam' N (0 : Site l → ℝ) = N := by
    unfold respHam'
    simp
  have hν' : IsGappedRoot (respHam' N ((0 : Site l → ℝ), T).1) 0 (remVar γ ((0 : Site l → ℝ), T).2)
      q ν := by
    change IsGappedRoot (respHam' N (0 : Site l → ℝ)) 0 (remVar γ T) q ν
    rw [h0]
    exact hν
  obtain ⟨h1, h2⟩ := rootField_eq' hN hν' hγ
  refine ⟨h1, ?_⟩
  unfold stateData' stateG'
  rw [h2]
  change (⟨1 / γ, remVar γ T, (fieldPencil (respHam' N (0 : Site l → ℝ)) 0 (remVar γ T) ν)⁻¹, ν⟩ :
    RespData l) = _
  rw [h0]

/-- A real symmetric matrix shifted by a real diagonal is real symmetric. -/
private theorem lastTransfer_sym_ham {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add, diagonal_apply]
  split_ifs <;> simp

/-- A real diagonal does not change the range and the row sums. -/
private theorem lastTransfer_hop_ham {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {K₁ K₂ : ℝ} (hK : 0 ≤ K₁) (hK2 : K₁ ≤ K₂) (hH : HopRange H0 K₁) (Z : Site l → ℝ) :
    HopRange (respHam' H0 Z) K₂ := by
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    rw [respHam', Matrix.add_apply, hH.1 x z (hK2.trans_lt hxz), diagonal_apply_ne _ hne, add_zero]
  · refine le_trans (le_of_eq ?_) ((hH.2 x).trans hK2)
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ (Finset.ne_of_mem_erase hz).symm, add_zero]

/-! ### The rows of the last transfer on the evolution -/

/-- The separation `e^{10T}` of the last components exceeds the locality range and a cell. -/
private theorem lastTransfer_exp {κp Cc M K T : ℝ} (hM : 0 < M) (hκ : 0 ≤ κp) (hT : 1 ≤ T)
    (h : Real.exp (T / 2) * M ^ 2 ≤ Real.exp (3 * T)) (hK : K ≤ Cc * M) (hc : κp * Cc ≤ M) :
    2 * Real.exp (4 * T) + κp * Spatial.ellAt K T ≤ Real.exp (10 * T) := by
  have h1 : κp * Spatial.ellAt K T ≤ Real.exp (3 * T) := by
    refine le_trans ?_ h
    calc κp * (K * Real.exp (T / 2)) = Real.exp (T / 2) * (κp * K) := by ring
      _ ≤ Real.exp (T / 2) * (κp * (Cc * M)) := by gcongr
      _ = Real.exp (T / 2) * (κp * Cc * M) := by ring
      _ ≤ Real.exp (T / 2) * (M * M) := by gcongr
      _ = _ := by ring
  have h2 : Real.exp (3 * T) ≤ Real.exp (4 * T) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (10 * T) = Real.exp (4 * T) * Real.exp (6 * T) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : 3 ≤ Real.exp (6 * T) := by linarith [Real.add_one_le_exp (6 * T)]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (4 * T)).le
  rw [h3]
  linarith

/-- There is an ordinary level. -/
private theorem lastTransfer_J {C₁ Rs M : ℝ} (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hΛ : 1 ≤ Real.log M) : 1 ≤ cenJ C₁ Rs M := by
  have hne : {l : ℕ | 1 ≤ l ∧ M * dPow M (-(136 / 100000)) ≤ levelTime C₁ Rs M l}.Nonempty := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M * dPow M (-(136 / 100000))) hRs
    refine ⟨n + 1, by omega, hn.le.trans ?_⟩
    unfold levelTime
    rw [Nat.add_sub_cancel]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC₁.le hΛ)
  exact (Nat.sInf_mem hne).1

/-- The polynomial size of the change of a last component. -/
private theorem lastTransfer_poly {Cc D₂ H₃ M K p : ℝ} (hCc : 1 ≤ Cc) (hD : 10 ≤ D₂) (hH : 1 ≤ H₃)
    (hM1 : 1 ≤ M) (hK1' : 1 ≤ K) (hKM : K ≤ Cc * M) (hpM : p ≤ Cc * M) (hp1 : 1 ≤ p)
    (hM6 : (3 + Cc) * H₃ * Cc ≤ M) :
    (3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (H₃ * p) ≤ M ^ D₂ * M ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hMD : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hD1 : 1 ≤ Transmission.transD M := by
    unfold Transmission.transD; exact Real.one_le_rpow hM1 (by norm_num)
  have hDM : Transmission.transD M ≤ M := by
    unfold Transmission.transD
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one M)
  have h1 : K ^ (0.02 : ℝ) ≤ Cc * M :=
    ((Real.rpow_le_rpow_of_exponent_le hK1' (by norm_num)).trans_eq (Real.rpow_one K)).trans hKM
  have h2 : dPow M (1 / 320000) ≤ M :=
    ((Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one _)).trans hDM
  have h3 : M ^ 2 ≤ M ^ D₂ := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h4 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ Cc * M ^ D₂ := by
    calc K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ Cc * M * M :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = Cc * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : 3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ (3 + Cc) * M ^ D₂ := by linarith
  calc _ ≤ (3 + Cc) * M ^ D₂ * (H₃ * (Cc * M)) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_left hpM (by linarith)) (by nlinarith) (by positivity)
    _ = M ^ D₂ * ((3 + Cc) * H₃ * Cc * M) := by ring
    _ ≤ M ^ D₂ * (M * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM6 hM0.le) hMD.le
    _ = _ := by ring

/-- The scalar facts at the last time: `K ≥ 1`, the polynomial cap `K^{2D₂+4}`, the entries, the
separation of the last components, the size of the cells. -/
private theorem lastTransfer_rows {Cc D₂ H₃ c₃ C₁ Rs κp ρ₁ : ℝ} (hCc : 1 ≤ Cc) (hD : 10 ≤ D₂)
    (hH : 1 ≤ H₃) (hc₃ : 0 < c₃) (hC₁ : 1 < C₁) (hRs : 1 < Rs) (hκ : 0 < κp) (hρ : 0 < ρ₁) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, CenRange Cc M K p →
      1 ≤ M ∧ 1 ≤ K ∧ 1 ≤ cenJ C₁ Rs M ∧ 1 ≤ lastTime M ∧ cenTau c₃ M ≤ 1 / 7 ∧
      M ^ D₂ ≤ K ^ (2 * D₂ + 4) ∧ K ^ (2 * D₂) ≤ K ^ (2 * D₂ + 4) ∧
      (3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (H₃ * p) ≤ K ^ (2 * D₂ + 4) ∧
      H₃ * (levelTime C₁ Rs M (cenJ C₁ Rs M) + √(lastTime M) + lastTime M / √K + Real.log M) + 1 ≤
        cenTau c₃ M / 100 * lastTime M ∧
      2 * Real.exp (4 * lastTime M) + κp * Spatial.ellAt K (lastTime M) ≤
        Real.exp (10 * lastTime M) ∧
      1 ≤ ρ₁ * Spatial.ellAt K (lastTime M) ∧
      Spatial.ellAt K (lastTime M) ≤ Real.exp (3 * lastTime M) := by
  have hB : 1 ≤ max Cc H₃ := hCc.trans (le_max_left _ _)
  have hlog : ∀ᶠ M : ℝ in atTop, Cc ^ 2 * Real.log M ^ 2 ≤ M := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show (0 : ℝ) < (Cc ^ 2)⁻¹ by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M h h1
    rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδ : (0 : ℝ) < min 1 (1 / (7 * c₃)) := lt_min one_pos (by positivity)
  filter_upwards [inner_rows hC₁ hRs hc₃ hB hδ, eventually_ge_atTop (1 : ℝ), hlog,
    eventually_ge_atTop Cc, eventually_ge_atTop (κp * Cc), eventually_ge_atTop ((1 / ρ₁) ^ 2),
    eventually_ge_atTop ((3 + Cc) * H₃ * Cc)] with M hM hM1 hM2 hM3 hM4 hM5 hM6 K p hr
  obtain ⟨hΛ, hK1, hK2, hp1, hp2⟩ := hr
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hX : 0 < M / Real.log M := div_pos hM0 hΛ0
  have hXM : M / Real.log M ≤ M := div_le_self hM0.le hΛ
  have hK0 : 0 < K := pos_of_mul_pos_right (hX.trans_le hK1) (by linarith)
  have hr' : CenRange (max Cc H₃) M K p :=
    ⟨hΛ, hK1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le),
      hK2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le), hp1,
      hp2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)⟩
  have hrow := hM K p hr'
  simp only at hrow
  obtain ⟨r1, r2, -, -, -, -, -, r8, -⟩ := hrow
  set T := lastTime M with hT
  set TJ := levelTime C₁ Rs M (cenJ C₁ Rs M) with hTJ
  have hD1 : 1 ≤ Transmission.transD M := by
    unfold Transmission.transD; exact Real.one_le_rpow hM1 (by norm_num)
  have ha0 : 0 < aStar M := Real.rpow_pos_of_pos (by linarith) _
  have ha1 : aStar M ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have ha2 : aStar M ≤ min 1 (1 / (7 * c₃)) := by
    refine le_trans ?_ r2
    have h1 : 1 ≤ dPow M (73 / 1000000) := Real.one_le_rpow hD1 (by norm_num)
    have : 1 ≤ max Cc H₃ * dPow M (73 / 1000000) := one_le_mul_of_one_le_of_one_le hB h1
    exact le_mul_of_one_le_left ha0.le this
  have hT0 : 0 ≤ T := mul_nonneg hM0.le (Real.rpow_nonneg (by linarith) _)
  have hTJ0 : 0 ≤ TJ := by rw [hTJ]; unfold levelTime; positivity
  have hΛT : Real.log M ≤ T := by
    have h1 : aStar M * T ≤ T := mul_le_of_le_one_left hT0 ha1
    have h2 : min 1 (1 / (7 * c₃)) * (aStar M * T) ≤ aStar M * T :=
      mul_le_of_le_one_left (by positivity) (min_le_left _ _)
    linarith
  have hT1 : 1 ≤ T := hΛ.trans hΛT
  have hexpΛ : Real.exp (Real.log M) = M := Real.exp_log hM0
  have hMK : M ≤ K ^ 2 := by
    have h1 : M ≤ Cc * K * Real.log M := (div_le_iff₀ hΛ0).1 hK1
    have h2 : M ^ 2 ≤ (Cc * K * Real.log M) ^ 2 := pow_le_pow_left₀ hM0.le h1 2
    have h3 : (Cc * K * Real.log M) ^ 2 = Cc ^ 2 * Real.log M ^ 2 * K ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg K)
    nlinarith
  have hK1' : 1 ≤ K := by nlinarith
  have hKM : K ≤ Cc * M := hK2.trans (mul_le_mul_of_nonneg_left hXM (by linarith))
  have hpM : p ≤ Cc * M := hp2.trans (mul_le_mul_of_nonneg_left hXM (by linarith))
  have hMD : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hpow : M ^ D₂ * M ^ 2 ≤ K ^ (2 * D₂ + 4) := by
    rw [Real.rpow_add hK0, Real.rpow_mul hK0.le]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow hM0.le (by rw [Real.rpow_two]; exact hMK) (by linarith)
    · have h1 : K ^ (4 : ℝ) = (K ^ 2) ^ 2 := by
        rw [← pow_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1]
      exact pow_le_pow_left₀ hM0.le hMK 2
  have hell : Spatial.ellAt K T = K * Real.exp (T / 2) := rfl
  have he4 : Real.exp (T / 2) * M ^ 2 ≤ Real.exp (3 * T) := by
    have h1 : M ^ 2 ≤ Real.exp (2 * T) := by
      calc M ^ 2 = Real.exp (2 * Real.log M) := by
            rw [two_mul, Real.exp_add, hexpΛ]; ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (T / 2) * M ^ 2 ≤ Real.exp (T / 2) * Real.exp (2 * T) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (T / 2 + 2 * T) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine ⟨hM1, hK1', ?_, hT1, ?_, ?_, Real.rpow_le_rpow_of_exponent_le hK1' (by linarith), ?_, ?_,
    ?_, ?_, ?_⟩
  · exact lastTransfer_J hC₁ hRs hΛ
  · have h1 : c₃ * aStar M ≤ c₃ * (1 / (7 * c₃)) :=
      mul_le_mul_of_nonneg_left (ha2.trans (min_le_right _ _)) hc₃.le
    refine (show cenTau c₃ M = c₃ * aStar M from rfl).trans_le (h1.trans_eq ?_)
    field_simp
  · refine le_trans ?_ hpow
    exact le_mul_of_one_le_right hMD.le (one_le_pow₀ hM1)
  · exact (lastTransfer_poly hCc hD hH hM1 hK1' hKM hpM hp1 hM6).trans hpow
  · set z := TJ + √T + T / √K + Real.log M with hz
    have hz1 : 1 ≤ z := by
      have h1 : 0 ≤ √T := Real.sqrt_nonneg _
      have h2 : 0 ≤ T / √K := div_nonneg hT0 (Real.sqrt_nonneg _)
      linarith
    have h1 : H₃ * z ≤ max Cc H₃ * z := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    have h2 : max Cc H₃ * z ≤ max Cc H₃ * z * Real.log M :=
      le_mul_of_one_le_right (by nlinarith) hΛ
    have hR0 : 0 ≤ cenR c₃ M := by
      unfold cenR cenTau
      have : 0 ≤ dPow M (-(8 / 100000)) := ha0.le
      positivity
    have h3 : min 1 (1 / (7 * c₃)) * cenR c₃ M ≤ cenR c₃ M :=
      mul_le_of_le_one_left hR0 (min_le_left _ _)
    have h4 : 1 ≤ max Cc H₃ * z := one_le_mul_of_one_le_of_one_le hB hz1
    have h5 : cenR c₃ M = cenTau c₃ M * T / 1000 := rfl
    linarith
  · exact lastTransfer_exp hM0 hκ.le hT1 he4 hKM hM4
  · have h1 : 1 / ρ₁ ≤ K := le_of_pow_le_pow_left₀ two_ne_zero hK0.le (hM5.trans hMK)
    rw [div_le_iff₀ hρ] at h1
    have h2 : 1 ≤ Real.exp (T / 2) := Real.one_le_exp (by linarith)
    rw [hell]
    nlinarith
  · refine le_trans ?_ he4
    rw [hell]
    calc K * Real.exp (T / 2) = Real.exp (T / 2) * K := mul_comm _ _
      _ ≤ Real.exp (T / 2) * (Cc * M) := by gcongr
      _ ≤ Real.exp (T / 2) * (M * M) := by gcongr
      _ = _ := by ring

/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem lastTransfer_sym_add {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

/-! ### The premises of the last transfer on the evolution -/

section Host

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ} {ω : h.Ω}

/-- The scales of the incoming state at `T`. -/
private theorem lastTransfer_scale (hok : h.OK lo pr e M) (hK : 0 < h.K M) (ω : h.Ω) :
    (h.dT pr M ω).m = h.K M ∧ (h.dT pr M ω).β = remVar (1 / h.K M) (lastTime M) ∧
      ellOf (h.dT pr M ω) = Spatial.ellAt (h.K M) (lastTime M) := by
  obtain ⟨h1, h2, h3, -⟩ := hok.coh
  obtain ⟨-, hγ, -, hg, -⟩ := h3 (pr.J M)
  have hlt := h1 (Nat.lt_succ_self (pr.J M))
  have ht : (h.R.leg (pr.J M)).t (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M)) = lastTime M := by
    rw [← hok.nodes.2.1]
    unfold Run.t tN
    rw [hg, h2]
    congr 1
    simp only [Nat.succ_eq_add_one] at hlt
    omega
  have hm : (h.dT pr M ω).m = h.K M := by
    change 1 / (h.R.leg (pr.J M)).γ = _
    rw [hγ, hok.scale.2, one_div_one_div]
  have hβ : (h.dT pr M ω).β = remVar (1 / h.K M) (lastTime M) := by
    change remVar (h.R.leg (pr.J M)).γ
      ((h.R.leg (pr.J M)).t (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))) = _
    rw [ht, hγ, hok.scale.2]
  refine ⟨hm, hβ, ?_⟩
  unfold ellOf RespData.h Spatial.ellAt
  rw [hm, hβ]
  have h4 : remVar (1 / h.K M) (lastTime M) / h.K M =
      (Real.exp (-(lastTime M / 2)) / h.K M) ^ 2 := by
    have : Real.exp (-lastTime M) = Real.exp (-(lastTime M / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    unfold remVar
    rw [this]
    field_simp
  rw [h4, Real.sqrt_sq (by positivity), Real.exp_neg]
  field_simp

/-- The incoming state at `T` is the state of the reference matrix of the last leg. -/
private theorem lastTransfer_root (hok : h.OK lo pr e M) (hK : 0 < h.K M)
    (hlow : ω ∈ h.LowT lo pr e M) :
    RealSym (h.Href ω (pr.J M) (h.kT pr M)) ∧
      IsPositiveRoot (h.Href ω (pr.J M) (h.kT pr M)) 0 (h.dT pr M ω).β (h.dT pr M ω).ν ∧
      (h.dT pr M ω).G =
        (fieldPencil (h.Href ω (pr.J M) (h.kT pr M)) 0 (h.dT pr M ω).β (h.dT pr M ω).ν)⁻¹ := by
  obtain ⟨Ng, hN⟩ := hok.hyps
  obtain ⟨-, -, -, hbase, -⟩ := hN (pr.J M)
  have hE : (h.R.leg (pr.J M)).E = 0 := (hok.coh.2.2.1 (pr.J M)).1.trans hok.scale.1
  have hγ : 0 < (h.R.leg (pr.J M)).γ := by
    rw [(hok.coh.2.2.1 (pr.J M)).2.1, hok.scale.2]
    positivity
  have hsym : RealSym ((h.R.leg (pr.J M)).H0 ω) := (hbase ω).1
  refine ⟨lastTransfer_sym_ham hsym _, ?_⟩
  have hdom := uniform_entranceLow_root ((h.R.leg (pr.J M)).H0 ω) (h.R.leg (pr.J M)).E
    (h.R.leg (pr.J M)).γ (((h.R.leg (pr.J M)).st ω (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))).2,
      (h.R.leg (pr.J M)).t (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M)))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlow
  obtain ⟨ν, q, hν⟩ := hdom
  have hrf := (rootField_eq' hsym hν hγ).2
  have hd : (h.dT pr M ω).ν = ν := hrf
  have h1 := hν.1
  rw [hE] at h1
  constructor
  · rw [hd]
    exact h1
  · have hG : (h.dT pr M ω).G = (fieldPencil (h.Href ω (pr.J M) (h.kT pr M))
        (h.R.leg (pr.J M)).E (h.dT pr M ω).β (h.dT pr M ω).ν)⁻¹ := rfl
    rwa [hE] at hG

/-- Each cell has a last component that contains every supertile with a residual site within
`e^{4T}` of the cell. -/
private theorem lastTransfer_choice (hok : h.OK lo pr e M) (hJ : 1 ≤ pr.J M) {κm κp ℓ : ℝ}
    {cg : Spatial.CellGrid h.L} (hcg : cg.Comparable κm κp ℓ)
    (hgeo : 2 * Real.exp (4 * lastTime M) + κp * ℓ ≤ Real.exp (10 * lastTime M))
    {S₀ : Finset (TileIndex h.N₁ h.N₂)} (hS₀ : S₀ ∈ h.last pr M ω) (I : Fin cg.k₁ × Fin cg.k₂) :
    ∃ S ∈ h.last pr M ω, ∀ x : Site h.L, h.tile x ∈ h.out pr M ω (pr.J M) →
      (∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * lastTime M)) → h.tile x ∈ S := by
  classical
  have hlast : h.last pr M ω = comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) := rfl
  by_cases hex : ∃ x : Site h.L, h.tile x ∈ h.out pr M ω (pr.J M) ∧
      ∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * lastTime M)
  swap
  · exact ⟨S₀, hS₀, fun x h1 h2 => absurd ⟨x, h1, h2⟩ hex⟩
  obtain ⟨x, hx, u, hu, hxu⟩ := hex
  refine ⟨compOf ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) (h.tile x), ?_, ?_⟩
  · rw [hlast]
    exact graphs_mem_comps.2 ⟨_, hx, rfl⟩
  · rintro z hz ⟨v, hv, hzv⟩
    by_cases hxz : h.tile x = h.tile z
    · rw [← hxz]
      exact graphs_self_mem _ hx
    have hdist : (torusDist x z : ℝ) ≤ Real.exp (10 * tN h.R (pr.J M + 1)) := by
      rw [hok.nodes.2.1]
      have t1 : (torusDist x z : ℝ) ≤ torusDist x u + torusDist u z := by
        exact_mod_cast transferSquares_torusDist_triangle x u z
      have t2 : (torusDist u z : ℝ) ≤ torusDist u v + torusDist v z := by
        exact_mod_cast transferSquares_torusDist_triangle u v z
      have t3 := uniform_cell_diam cg hcg I u hu v hv
      rw [transferSquares_torusDist_comm] at hzv
      linarith
    have hadj : ((h.gd pr M ω).act (pr.J M + 1)).Adj (h.tile x) (h.tile z) :=
      Or.inl ((hok.edges (pr.J M + 1) (by omega) _ _).2.2 ⟨hxz, x, z, rfl, rfl, hdist⟩)
    rw [← graphs_compOf_adj hx hz hadj]
    exact graphs_self_mem _ hz

/-- The premises of the transfer of §30.3 at the last time, when a last component exists. -/
theorem lastTransfer_hyp' (hok : h.OK lo pr e M) (hlo : lo.gp.q = 1 / 8 ∧ 1 ≤ lo.gp.J ∧ 1 ≤
    lo.gp.Ac ∧
      0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp ∧ 0 < lo.ρ₀ ∧ lo.ρ₀ ≤ 1 / 16 ∧ True) {clo chi : ℝ}
    (hclo : clo ≤ (3 / 4) ^ 2 * min lo.ρ₀ lo.κm ^ 2)
    (hchi : (lo.Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 ≤ chi) (hH₃ : 0 ≤ pr.H₃) (hK : 1 ≤ h.K M)
    (hM : 1 ≤ M) (hJ : 1 ≤ pr.J M) (hT : 1 ≤ lastTime M)
    (hp1 : M ^ lo.D₂ ≤ h.K M ^ (2 * lo.D₂ + 4))
    (hp2 : h.K M ^ (2 * lo.D₂) ≤ h.K M ^ (2 * lo.D₂ + 4))
    (hp3 : (3 * M ^ lo.D₂ + h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (pr.H₃ * pVol h.L) ≤
      h.K M ^ (2 * lo.D₂ + 4))
    (hZ : h.logZ pr M + 1 ≤ cenTau pr.c₃ M / 100 * lastTime M)
    (hgeo : 2 * Real.exp (4 * lastTime M) + lo.κp * Spatial.ellAt (h.K M) (lastTime M) ≤
      Real.exp (10 * lastTime M))
    (hℓ1 : 1 ≤ min lo.ρ₀ lo.κm * Spatial.ellAt (h.K M) (lastTime M))
    (hℓ2 : Spatial.ellAt (h.K M) (lastTime M) ≤ Real.exp (3 * lastTime M))
    (hd : 1 ≤ ⌊aStar M * h.K M⌋₊) (hω : ω ∈ h.PreT lo pr M) (hpass : ω ∈ h.LastPass pr M)
    (hlow : ω ∈ h.LowT lo pr e M) (hne : (h.last pr M ω).Nonempty) :
    ∃ Δc Sc, TransferHypResp (h.Href ω (pr.J M) (h.kT pr M)) 0 (h.dT pr M ω) (h.cg (pr.J M + 1))
      ((h.rs ω).Δ (h.out pr M ω (pr.J M))) Δc Sc lo.κm lo.κp clo chi pr.k (srcOf lo.Sl pr.Hs)
      (1 / 8) pr.H₂ pr.H₂ (pr.c₂ * aStar M) (cenTau pr.c₃ M) (cenTau pr.c₃ M / 100) (lastTime M)
      ((h.dT pr M ω).m ^ (2 * lo.D₂ + 4)) ⌊dPow M (73 / 1000000)⌋₊
      ⌊aStar M * (h.dT pr M ω).m⌋₊ := by
  classical
  have hK0 : 0 < h.K M := by linarith
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨hm, hβ, hell⟩ := lastTransfer_scale (pr := pr) hok hK0 ω
  obtain ⟨hsym, hroot, hG⟩ := lastTransfer_root hok hK0 hlow
  obtain ⟨hq, -, -, hκ0, hκ4, hκp, hρ0, hρ16, -⟩ := hlo
  obtain ⟨-, -, hrun, -, hforest, hcap, hall⟩ := hω
  obtain ⟨-, hgood⟩ := hrun (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  obtain ⟨⟨-, ⟨hQ, -, hJJ, hcw⟩, -, -⟩, hemp, -⟩ := hgood
  have hres := hok.resid ω
  obtain ⟨S₀, hS₀⟩ := hne
  have hlow' := hlow
  obtain ⟨-, l2, ⟨l3, l4, -⟩, l5, -, -⟩ := hlow'
  have hlast : h.last pr M ω = comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) := rfl
  have hgeo' : 2 * Real.exp (4 * lastTime M) + lo.κp * ellOf (h.dT pr M ω) ≤
      Real.exp (10 * lastTime M) := by rw [hell]; exact hgeo
  choose Sf hSf hSloc using fun I => lastTransfer_choice (ω := ω) hok hJ l5 hgeo' hS₀ I
  have hβ' : (h.dT pr M ω).β = Real.exp (-lastTime M) / (h.dT pr M ω).m := by
    rw [hm, hβ]
    unfold remVar
    ring
  have hh : 0 < (h.dT pr M ω).h := by
    unfold RespData.h
    rw [hβ', hm]
    positivity
  have hΛ : 1 ≤ Real.log M := hok.range.1.1
  have hsub : ∀ I, Sf I ⊆ h.out pr M ω (pr.J M) := fun I => graphs_subset (hlast ▸ hSf I)
  refine ⟨fun I => (h.rs ω).Δ (Sf I), fun I => (h.rs ω).supp (Sf I), hsym, hroot, hG,
    by rw [hm]; exact hK0, hβ', l5, fun I => ?_, ⟨?_, fun x x' z => ?_, hJJ, hcw⟩,
    lastTransfer_sym hres _, ?_, ?_, fun I => ⟨⟨fun x z hx => ?_, lastTransfer_sym hres _,
      ‖(h.rs ω).Δ (Sf I)‖, norm_nonneg _, lastTransfer_op_norm _, ?_⟩, ?_, ?_⟩,
    fun I x z hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · -- the cell masses
    have hL : ellOf (h.dT pr M ω) ≤ h.L := by
      rw [hell]
      have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
      refine hℓ2.trans ((Real.le_log_iff_exp_le hL0).1 ?_)
      have h1 : pVol h.L = 1 + 2 * Real.log h.L := by
        unfold pVol
        rw [Real.log_pow]
        push_cast
        ring
      have h2 := hok.vol.2
      rw [h1] at h2
      linarith
    have h1 := uniform_cellMass_bounds (h.dT pr M ω) h.ms (min lo.ρ₀ lo.κm) (1 / 4) 1 lo.Cm lo.κm
      lo.κp (h.cg (pr.J M + 1)) hh (lt_min hρ0 hκ0) (min_le_right _ _) (by linarith)
      ((min_le_left _ _).trans (by linarith)) (by rw [hell]; exact hℓ1) hL l5 hemp (by norm_num) l4
      (by norm_num) l3 I
    refine ⟨hclo.trans (le_trans (le_of_eq (by norm_num)) h1.1), h1.2.trans hchi⟩
  · rw [← hq]
    exact hQ
  · -- the entries
    have h1 := hcap x x' z
    have h2 := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
    have h3 := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
    refine (add_le_add h2 h3).trans (le_trans ?_ (Real.exp_le_exp.2 hZ))
    rw [Real.exp_add]
    have := Real.exp_one_gt_d9
    nlinarith [Real.exp_pos (h.logZ pr M)]
  · rw [hm]
    exact lastTransfer_hop_ham (by positivity) hp2 (hok.hop (pr.J M) ω) _
  · rw [hm]
    exact lastTransfer_hop hres hM0 _ hp1
  · exact lastTransfer_supp hres _ hx
  · -- the size of the patch
    rw [hm]
    refine (lastTransfer_size hres hM0 hK0.le (Sf I)).trans (le_trans ?_ hp3)
    obtain ⟨⟨-, -, -, w1, w2, -⟩, -⟩ := hforest _ (hSf I)
    have hp0 : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg hH₃ (by linarith [hok.range.1.2.2.2.1])
    have w3 : ((Sf I).card : ℝ) ≤ pr.H₃ * pVol h.L := w2.trans (div_le_self hp0 hΛ)
    have hP : 0 ≤ M ^ lo.D₂ := Real.rpow_nonneg hM0 _
    have hc : 0 ≤ h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
      mul_nonneg (Real.rpow_nonneg hK0.le _) (Real.rpow_nonneg (Real.rpow_nonneg hM0 _) _)
    have k1 := mul_le_mul_of_nonneg_left w3 hP
    have k2 := mul_le_mul_of_nonneg_left w1 (add_nonneg (mul_nonneg zero_le_two hP) hc)
    linarith
  · rw [hm]
    exact lastTransfer_hop hres hM0 _ hp1
  · -- the pieces
    obtain ⟨⟨-, -, -, -, -, -, -, -, w⟩, -⟩ := hforest _ (hSf I)
    obtain ⟨Sp, p1, p2, p3⟩ := lastTransfer_pieces hres ((h.gd pr M ω).act (pr.J M)) (Sf I)
      (Nat.le_floor w)
    refine ⟨Sp, p1, p2, fun c => ?_⟩
    rcases p3 c with h1 | ⟨Q, hQ, h1⟩
    · rw [h1, hm]
      exact singLe_of_card _ _ (by rw [Finset.card_empty]; omega) (Real.exp_pos _).le
    · rw [h1, hm]
      exact (hall _ (hSf I)).2.1.2 Q hQ
  · refine lastTransfer_local hres (hsub I) (fun _ h2 => hSloc I x h2 hx) z
  · -- the sources
    intro i ξ hξ
    have hs := (hall _ (hSf ((h.cg (pr.J M + 1)).cell x))).2.1.1 x i
    obtain ⟨h1, h2⟩ := hs ξ (lastTransfer_src hres _ x hξ)
    exact ⟨h1, fun j hj hj' ζ hζ => h2 j hj hj' ζ (lastTransfer_src hres _ x hζ)⟩
  · have h1 := hpass _ (hSf ((h.cg (pr.J M + 1)).cell x)) x
    rw [hok.nodes.2.1] at h1
    exact h1

end Host

/-- The data (23.4)–(23.6) at time `T` of a real symmetric matrix from those of its gapped positive
root. -/
private theorem lastTransfer_data {l : ℕ} [NeZero l] {N : Matrix (Site l) (Site l) ℂ}
    (hN : RealSym N) {ds : RespData l} {K T qg Cent Cm ρ₀ e b B κm κp Ck : ℝ} {m : ℂ}
    {G : Spatial.CellGrid l} {k : ℕ} (hK : 0 < K) (hm : ds.m = K) (hβ : ds.β = remVar (1 / K) T)
    (hG : ds.G = (fieldPencil N 0 ds.β ds.ν)⁻¹) (hν : IsPositiveRoot N 0 ds.β ds.ν)
    (hqg : 0 ≤ qg) (hqg1 : qg < 1)
    (h : EntranceLow ds T qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp G {0, 60} (fun _ => Cent) ∧
      EntranceHigh ds k Ck G) :
    SharpData N (1 / K) T qg Cent Cm ρ₀ e b B κm κp m G k Ck := by
  have hgap : IsGappedRoot N 0 (remVar (1 / K) T) qg ds.ν := by
    refine ⟨hβ ▸ hν, hqg, hqg1, ?_⟩
    have h1 := h.1.1
    rw [hG, hβ] at h1
    exact h1
  obtain ⟨h1, h2⟩ := lastTransfer_state hN (one_div_pos.2 hK) hgap
  have h3 : stateData' N 0 (1 / K) (0, T) = ds := by
    rw [h2, one_div_one_div]
    rcases ds with ⟨m', β', G', ν'⟩
    simp only at hm hβ hG
    subst hm hβ
    rw [hG]
  refine ⟨h1, ?_⟩
  rw [h3]
  exact h

/-! ### The data of the native matrix at the last time -/

/-- on the evolution: with all tests passed, the restored matrix is the native matrix at `T` and
has the data (23.4)–(23.6). -/
theorem inner_restored' (lo : LowPar) (hlo : lo.OK) (hE : TransferRootStmt) :
    ForHosts' lo fun lo pr e M h =>
    ∀ ω ∈ h.PreT lo pr M ∩ h.LastPass pr M ∩ h.LowT lo pr e M,
      SharpData (ctNative h.Y h.u (h.v ω (h.kT pr M))) (h.Y / h.mass M) (lastTime M) lo.qg lo.Cent
        lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms (h.cg (pr.J M + 1)) pr.k pr.H₃ := by
  have hL := inner_lastTransfer hE
  have hnat := inner_native_id' lo hlo
  have hlo' := hlo
  obtain ⟨-, -, -, hκ0, hκ4, hκp, hρ0, hρ16, hqg0, hqg8, -, hb0, hbB, -, -, hCq, -, -, hD₂, -⟩ :=
    hlo'
  have hκ : 0 < lo.κm ∧ lo.κm ≤ lo.κp := ⟨hκ0, by linarith⟩
  have hρ₁ : 0 < min lo.ρ₀ lo.κm := lt_min hρ0 hκ0
  have hB0 : 0 < lo.B := by linarith
  set clo : ℝ := (3 / 4) ^ 2 * min lo.ρ₀ lo.κm ^ 2 with hclo
  set chi : ℝ := max clo ((lo.Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) with hchi
  have hc : 0 < clo ∧ clo ≤ chi := ⟨by positivity, le_max_left _ _⟩
  obtain ⟨Cj, hCj, hT⟩ := hL lo.κm lo.κp clo chi hκ hc
  suffices main : ForHosts' lo fun lo pr e M h => ∀ ω ∈ h.PreT lo pr M ∩ h.LastPass pr M ∩
      h.LowT lo pr e M, ctNative h.Y h.u (h.v ω (h.kT pr M)) =
        h.Href ω (pr.J M) (h.kT pr M) + (h.rs ω).Δ (h.out pr M ω (pr.J M)) →
      SharpData (ctNative h.Y h.u (h.v ω (h.kT pr M))) (h.Y / h.mass M) (lastTime M) lo.qg lo.Cent
        lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms (h.cg (pr.J M + 1)) pr.k pr.H₃ by
    refine (hnat.and main).mono fun lo pr e M h H ω hω => H.2 ω hω ?_
    obtain ⟨-, hu, hrun, -⟩ := hω.1.1
    exact H.1.2 ω hu (pr.J M) le_rfl (hrun (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1
  refine ForHosts'.of_out (Q := fun lo pr e M h => ∀ ω ∈ h.PreT lo pr M ∩ h.LastPass pr M ∩
      h.LowT lo pr e M, ctNative h.Y h.u (h.v ω (h.kT pr M)) =
        h.Href ω (pr.J M) (h.kT pr M) + (h.rs ω).Δ (h.out pr M ω (pr.J M)) →
      SharpData (ctNative h.Y h.u (h.v ω (h.kT pr M))) (h.Y / h.mass M) (lastTime M) lo.qg lo.Cent
        lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms (h.cg (pr.J M + 1)) pr.k pr.H₃) hlo ?_
  unfold InLow InOrder
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl hsl
  filter_upwards [inner_restored_low hL lo.κm lo.κp clo chi hκ hc sl hsl,
    eventually_ge_atTop (2 * kt)] with c hlowR hckt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  have hc1' : 1 ≤ c := by linarith
  have hbc : 0 < 1 / c := by positivity
  filter_upwards [eventually_ge_atTop 600] with k hk
  refine Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  have hlow := hlo.out (sl := sl) (cx := cx) (H := H₂) hkt hckt
  filter_upwards [eventually_ge_atTop sl] with Hs hHs
  obtain ⟨Ak, C, hAk, hC, hT⟩ := hT k (srcOf sl Hs) (by omega) (srcOf_mono hHs) (srcOf_one hsl hHs)
    lo.ρ₀ (1 / 8) H₂ (2 * lo.D₂ + 4) 1 1 H₂ hρ0 (by norm_num) (by norm_num) (by linarith)
    (by linarith) one_pos le_rfl one_pos (by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hRs
  filter_upwards [self_mem_nhdsWithin] with c₂ (hc₂ : 0 < c₂)
  filter_upwards [Ioc_mem_nhdsGT (div_pos hc₂ (by norm_num : (0 : ℝ) < 200))] with c₃ hc₃
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop H₂, eventually_ge_atTop Ak,
    eventually_ge_atTop (4 * (Cj k * (1 + srcOf sl Hs k) ^ (2 * k + 6) + 1) ^ 4)]
    with H₃ hH₃ hH₂₃ hAk₃ hD₃ e he
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with cv hcv
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  have hrows := lastTransfer_rows (Cc := lo.Cq + 1) (by linarith) hD₂ hH₃ hc₃.1 hC₁ hRs
    (show 0 < lo.κp by linarith) hρ₁
  have hqg : (0 : ℝ) < 1 / 4 := by norm_num
  have hB0 : 0 < c := by linarith
  obtain ⟨s, hs, hsharp⟩ := lastTransfer_sharp clo (1 / 4) e (1 / c) c C hc.1 hqg he hbc hB0 hC
  filter_upwards [hrows, hT c₂ c₃ (lo.Cq + 1) hc₂ hc₃.1 hc₃.2 (by linarith),
    hlowR k Hs (by omega) hHs lo.ρ₀ (1 / 8) H₂ (2 * lo.D₂ + 4) 1 1 H₂ hρ0 (by norm_num)
      (by norm_num) (by linarith) (by linarith) one_pos le_rfl one_pos (by linarith) c₂ c₃
      (lo.Cq + 1) hc₂ hc₃.1 hc₃.2 (by linarith),
    inner_transfer_rows k 1 s 1 c₂ c₃ (lo.Cq + 1) le_rfl hs hc₂ hc₃.1 hc₃.2 (by linarith)]
    with M hM hTM hlowM hrM h hok ω hω hN
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  have hrange : CenRange (lo.Cq + 1) M (h.K M) (pVol h.L) := hok.range.1
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hM _ _ hrange
  have hK0 : 0 < h.K M := by linarith
  obtain ⟨⟨hpre, hpass⟩, hlT⟩ := hω
  obtain ⟨hdm, hdβ, hell⟩ := lastTransfer_scale hok hK0 ω
  obtain ⟨hsym, hroot, hG⟩ := lastTransfer_root hok hK0 hlT
  have hYK : h.Y / h.mass M = 1 / h.K M := by unfold CenHost.K; rw [one_div_div]
  have hh : 0 < (h.dT pr M ω).h := by
    unfold RespData.h
    rw [hdβ, hdm]
    unfold remVar
    positivity
  rw [hYK, hN]
  have hq1 : (lo.out kt sl c cx H₂).qg < 1 := hlow.2.1
  have hc1 : 1 ≤ (lo.out kt sl c cx H₂).Cent := hc1'
  have hlow' : (lo.out kt sl c cx H₂).gp.q = 1 / 8 ∧ 1 ≤ (lo.out kt sl c cx H₂).gp.J ∧
      1 ≤ (lo.out kt sl c cx H₂).gp.Ac ∧ 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp ∧ 0 < lo.ρ₀ ∧
      lo.ρ₀ ≤ 1 / 16 ∧ True := ⟨hlo.1, hc1', hH₂, hκ0, hκ4, hκp, hρ0, hρ16, trivial⟩
  have hsymN := lastTransfer_sym_add hsym (lastTransfer_sym (hok.resid ω) (h.out pr M ω (pr.J M)))
  rcases (h.last pr M ω).eq_empty_or_nonempty with hne | hne
  · have h0 : h.out pr M ω (pr.J M) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun A hA => ?_
      have h1 : compOf ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) A ∈ h.last pr M ω :=
        graphs_mem_comps.2 ⟨A, hA, rfl⟩
      rw [hne] at h1
      exact Finset.notMem_empty _ h1
    have hΔ : (h.rs ω).Δ (h.out pr M ω (pr.J M)) = 0 := by rw [h0]; exact Finset.sum_empty
    rw [hΔ, add_zero]
    obtain ⟨-, ⟨⟨-, ⟨-, -, hJJ, hcw⟩, -, -⟩, -⟩⟩ :=
      hpre.2.2.1 (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    exact lastTransfer_data hsym hK0 hdm hdβ hG hroot hqg.le hq1
      (lastTransfer_same hh hqg.le he hbc hB0 (by linarith) hH₂₃ hlT hJJ hcw)
  · obtain ⟨r1, r2, r3, r4, r5, -, r7, -, r9⟩ := hrM _ _ ⌊dPow M (73 / 1000000)⌋₊ hrange
      (Nat.floor_le (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _))
    obtain ⟨Δc, Sc, hyp⟩ := lastTransfer_hyp' hok hlow' (clo := clo) (chi := chi) hclo.le
      (le_max_right _ _) (by linarith) m2 m1 m3 m4 m6 m7 m8 m9 m10 m11 m12 r5 hpre hpass hlT hne
    have hvol := hok.vol
    have a1 : CenRange (lo.Cq + 1) M (h.dT pr M ω).m (pVol h.L) := by rw [hdm]; exact hrange
    have a2 : pVol h.L ≤ 1 * (h.dT pr M ω).m := by
      rw [hdm]
      exact hvol.1.trans (mul_le_mul_of_nonneg_right hcv.2 hK0.le)
    have a3 : lastTime M ≤ pVol h.L / 100 := by linarith
    have a4 : ((⌊dPow M (73 / 1000000)⌋₊ : ℕ) : ℝ) ≤ dPow M (73 / 1000000) :=
      Nat.floor_le (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
    have hcells := (hok.cells (pr.J M + 1)).2
    obtain ⟨⟨ν', hν', -⟩, hconcl⟩ := hTM h.L _ _ 0 (h.dT pr M ω) (h.cg (pr.J M + 1)) Δc Sc _ a1 a2
      a3 a4 hyp hcells.1 hcells.2
    obtain ⟨j0, j60⟩ := (hlowM h.L _ _ 0 (h.dT pr M ω) (h.cg (pr.J M + 1)) Δc Sc _ a1 a2
      a3 a4 hyp hcells.1 hcells.2).2 ν' hν'
    have hmass := fun I => (hyp.2.2.2.2.2.2.1 I).1
    have hdβ0 : 0 < (h.dT pr M ω).β := by rw [hdβ]; unfold remVar; positivity
    refine lastTransfer_data (ds := restored (h.Href ω (pr.J M) (h.kT pr M))
      ((h.rs ω).Δ (h.out pr M ω (pr.J M))) 0 (h.dT pr M ω) ν') hsymN hK0 hdm hdβ rfl hν' hqg.le
      hq1 ?_
    exact hsharp h.L (h.cg (pr.J M + 1)) (h.dT pr M ω) _ _ _ _ _ _ _ k _ _ _ _ Ak 1 H₃ _ _ rfl rfl
      (by rw [hdm]; exact hK0) hdβ0 hν'.2.2 (div_nonneg (by positivity) (hdm ▸ hK0.le))
      (by rw [hdm]; exact r9) hlT hmass
      (hconcl ν' hν') (by linarith) hc1 (by linarith) j0 j60 hD₃ hAk₃

end Anderson2D.Inner
