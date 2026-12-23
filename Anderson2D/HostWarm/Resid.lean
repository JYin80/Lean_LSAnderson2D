module

public import Anderson2D.Assign.Defs
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Assign.Frame
public import Anderson2D.HostWarm.ResidTools

/-!
# The residuals of the installation

(27.2) [low:C:2], (27.5) [low:C:5], (27.6) [low:C:6] and (27.10) [low:C:10].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {l : ℕ} [NeZero l] {n : ℕ}

/-! ### The metric of a host cell and the facts on one copy -/

section Host

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω Q I : Type} [DecidableEq Q]

omit [DecidableEq Q] in
open Classical in
/-- A host cell lies in every window that meets it, and its metric is the sum of the copies
carried by those windows. -/
private lemma resid_host_data (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k}
    {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω Q I} (hA : IsAsg F Hact mk la nat A)
    (ω : Ω) (j : ℕ) {q : Q} {x₀ : Site L} (hx₀ : A.c.cell j x₀ = q) :
    (∀ x, A.c.cell j x = q → ∀ a : Tl k,
      Host.inWindow L k (ix a) x ↔ Host.inWindow L k (ix a) x₀) ∧
    (∀ a : Tl k, Host.inWindow L k (ix a) x₀ →
      Function.Injective (fun x : {x // A.c.cell j x = q} => Host.primEmb L k np (ix a) x.1) ∧
      ∀ x : {x // A.c.cell j x = q}, (A.cp a).cell j (Host.primEmb L k np (ix a) x.1) = q) ∧
    (A.c.V j ω q).submatrix (Subtype.val : {x // A.c.cell j x = q} → Site L) Subtype.val =
      cellMetric
        (fun (t : {a : Tl k // Host.inWindow L k (ix a) x₀}) (x : {x // A.c.cell j x = q}) =>
          Real.sqrt (((A.hp ω t.1).pre F j).β *
            ((A.hp ω t.1).pre F j).y (Host.primEmb L k np (ix t.1) x.1)))
        (fun t => (cellZ ((A.hp ω t.1).pre F j) ((A.cp t.1).cell j) q).submatrix
          (fun x : {x // A.c.cell j x = q} => Host.primEmb L k np (ix t.1) x.1)
          (fun x : {x // A.c.cell j x = q} => Host.primEmb L k np (ix t.1) x.1)) := by
  have hsame : ∀ x, A.c.cell j x = q → Host.tileOf L k x.1 = Host.tileOf L k x₀.1 ∧
      Host.tileOf L k x.2 = Host.tileOf L k x₀.2 := by
    intro x hx
    obtain ⟨a, ha⟩ := resid_exists_tile hk x₀
    have h := (hA.cells j).1 x₀ x (hx₀.trans hx.symm) a ha
    exact ⟨h.1.trans ha.1.symm, h.2.trans ha.2.symm⟩
  have hwin : ∀ x, A.c.cell j x = q → ∀ a : Tl k,
      Host.inWindow L k (ix a) x ↔ Host.inWindow L k (ix a) x₀ := fun x hx a =>
    ⟨fun h => resid_window_tile hk _ x x₀ (hsame x hx).1.symm (hsame x hx).2.symm h,
      fun h => resid_window_tile hk _ x₀ x (hsame x hx).1 (hsame x hx).2 h⟩
  refine ⟨hwin, fun a ha => ⟨fun x y h => ?_, fun x => ?_⟩, ?_⟩
  · exact Subtype.ext (Host.primEmb_injOn hk hkL hnp (ix a) ((hwin x.1 x.2 a).2 ha)
      ((hwin y.1 y.2 a).2 ha) h)
  · have h : (A.cp a).cell j (Host.primEmb L k np (ix a) x.1) = A.c.cell j x.1 :=
      (hA.cells j).2.1 a x.1 ((hwin x.1 x.2 a).2 ha)
    exact h.trans x.2
  · ext x z
    have h := hA.met ω j x.1 z.1 (x.2.trans z.2.symm)
    rw [x.2] at h
    rw [submatrix_apply, h]
    simp only [cellMetric, of_apply]
    rw [Finset.sum_congr rfl fun a _ => if_congr (hwin x.1 x.2 a) rfl rfl, ← Finset.sum_filter,
      Finset.sum_subtype (p := fun a : Tl k => Host.inWindow L k (ix a) x₀)
        (Finset.univ.filter fun a : Tl k => Host.inWindow L k (ix a) x₀) (by simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [ownV, cellMetric]

omit [DecidableEq Q] in
private lemma resid_copy {np : ℕ} [NeZero np] (d : RespData np) (cell : Site np → Q) (q : Q)
    {CZ : ℝ} (h : MetOK CZ d cell) (hm : 0 < d.m) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Site np) (he : Function.Injective e) (hq : ∀ x, cell (e x) = q) :
    (∀ x, 0 < Real.sqrt (d.β * d.y (e x)) ∧ d.β / 2 ≤ Real.sqrt (d.β * d.y (e x)) ^ 2 ∧
      Real.sqrt (d.β * d.y (e x)) ^ 2 ≤ 2 * d.β) ∧
    ((cellZ d cell q).submatrix e e).PosDef ∧
    (∀ u, u ⬝ᵥ ((cellZ d cell q).submatrix e e *ᵥ u) ≤ ∑ x, u x ^ 2) ∧
    (∀ x, ((cellZ d cell q).submatrix e e * (cellZ d cell q).submatrix e e) x x ≤
      CZ * Real.sqrt (d.β * d.y (e x)) ^ 4 / d.β) ∧
    ∀ u, d.β / d.m * ∑ x, u x ^ 2 ≤ u ⬝ᵥ ((cellZ d cell q).submatrix e e *ᵥ u) := by
  obtain ⟨hβ, hy, hZ⟩ := h
  obtain ⟨hs, h1, hlow, hsq⟩ := hZ q
  have hy0 : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hβ (by linarith [(hy x).1])
  set E := (1 : Matrix (Site np) (Site np) ℝ).submatrix id e with hE
  have hiso : ∀ u : ι → ℝ, ∑ x, (E *ᵥ u) x ^ 2 = ∑ x, u x ^ 2 := fun u =>
    resid_isometry (resid_emb_isometry he) u
  have hquad : ∀ u : ι → ℝ, u ⬝ᵥ ((cellZ d cell q).submatrix e e *ᵥ u) =
      (E *ᵥ u) ⬝ᵥ (cellZ d cell q *ᵥ (E *ᵥ u)) := fun u => by
    rw [resid_emb_compress, ← hE, resid_emb_quad]
  have hsupp : ∀ u : ι → ℝ, ∀ x, cell x ≠ q → (E *ᵥ u) x = 0 := fun u x hx => by
    refine Finset.sum_eq_zero fun i _ => ?_
    change E x i * u i = 0
    rw [hE, resid_emb_row (fun i h => hx (by rw [← h]; exact hq i)), zero_mul]
  have hlo : ∀ u : ι → ℝ, d.β / d.m * ∑ x, u x ^ 2 ≤
      u ⬝ᵥ ((cellZ d cell q).submatrix e e *ᵥ u) := fun u => by
    rw [hquad, ← hiso]
    exact hlow _ (hsupp u)
  refine ⟨fun x => ?_, ?_, fun u => ?_, fun x => ?_, hlo⟩
  · rw [Real.sq_sqrt (hy0 _).le]
    refine ⟨Real.sqrt_pos.2 (hy0 _), ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hy (e x)).1 hβ.le
      linarith
    · have := mul_le_mul_of_nonneg_left (hy (e x)).2 hβ.le
      linarith
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hs.submatrix e
    · rw [star_trivial]
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
      have h2 : 0 < ∑ x, u x ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, pow_two_pos_of_ne_zero hx⟩
      exact lt_of_lt_of_le (mul_pos (div_pos hβ hm) h2) (hlo u)
  · have h2 := h1.dotProduct_mulVec_nonneg (E *ᵥ u)
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h2
    have h3 : (E *ᵥ u) ⬝ᵥ (E *ᵥ u) = ∑ x, u x ^ 2 := by
      rw [← hiso]
      simp [dotProduct, sq]
    rw [hquad]
    linarith
  · have h2 : ((cellZ d cell q).submatrix e e * (cellZ d cell q).submatrix e e) x x ≤
        (cellZ d cell q * cellZ d cell q) (e x) (e x) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have h3 : ∀ y, cellZ d cell q (e x) y * cellZ d cell q y (e x) =
          cellZ d cell q (e x) y ^ 2 := fun y => by rw [hs.apply (e x) y, sq]
      simp only [submatrix_apply, h3]
      exact resid_emb_contract he fun y => cellZ d cell q (e x) y
    refine h2.trans ((hsq (e x)).trans_eq ?_)
    rw [show Real.sqrt (d.β * d.y (e x)) ^ 4 = (d.β * d.y (e x)) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hy0 _).le]]

omit [DecidableEq Q] in
private lemma resid_pre_m (F : Fr n) (h : Hist l n Q) (j : ℕ) : (h.pre F j).m = F.K := by
  change 1 / (1 / F.𝔪 * F.m.im) = F.𝔪 / F.m.im
  rw [one_div_mul_eq_div, one_div_div]

open Classical in
/-- The three conclusions on a host cell from `MetOK` on the incident primary copies. -/
private lemma resid_host_cell (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k}
    {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω Q I} (hA : IsAsg F Hact mk la nat A)
    (ω : Ω) (j : ℕ) (q : Q) {CZ : ℝ} (hCZ : 0 ≤ CZ) (hβ : 0 < F.bet j) (hK : 0 < F.K)
    (hmet : ∀ a, MetOK CZ ((A.hp ω a).pre F j) ((A.cp a).cell j)) :
    (∀ (δ' : ℝ) (z : Site L → ℝ), 0 < δ' → (∀ x, A.c.cell j x ≠ q → z x = 0) →
      δ' ^ 2 * ((rest (cellBlock (A.c.cell j) q (A.c.V j ω q)) δ' z).rank : ℝ) ≤
        81 * CZ * ((F.bet j)⁻¹ * ∑ x, z x ^ 2)) ∧
    (∀ (δ' T : ℝ) (z : Site L → ℝ), 0 ≤ T → (∀ x, A.c.cell j x ≠ q → z x = 0) →
      (∀ x, |z x| ≤ T) → T * (18 / F.bet j) ≤ δ' →
      rest (cellBlock (A.c.cell j) q (A.c.V j ω q)) δ' z = 0) ∧
    (0 < F.bet j / F.K → ∀ (δ : ℝ) (Φ : Matrix (Site L) (Site L) ℝ), 0 ≤ δ →
      SymOpLe (Φ.submatrix (Subtype.val : {x // A.c.cell j x = q} → Site L) Subtype.val) δ →
      SymOpLe (install (cellBlock (A.c.cell j) q (A.c.V j ω q)) Φ)
        (2 * F.bet j * δ / (F.bet j / F.K))) := by
  refine resid_cell (A.c.cell j) q (A.c.V j ω q) hβ hCZ fun ⟨x₀, hx₀⟩ => ?_
  obtain ⟨hwin, hemb, hV⟩ := resid_host_data hk hkL hnp hA ω j hx₀
  have hcopy := fun t : {a : Tl k // Host.inWindow L k (ix a) x₀} =>
    resid_copy ((A.hp ω t.1).pre F j) ((A.cp t.1).cell j) q (hmet t.1)
      (by rw [resid_pre_m]; exact hK) _ (hemb t.1 t.2).1 (hemb t.1 t.2).2
  obtain ⟨a₀, ha₀⟩ := resid_exists_tile hk x₀
  refine ⟨_, inferInstance, _, _, ⟨⟨a₀, resid_window_self hk ha₀⟩⟩, ?_,
    fun t x => (hcopy t).1 x, fun t => ⟨(hcopy t).2.1, (hcopy t).2.2.1, (hcopy t).2.2.2.1,
      fun u => ?_⟩, hV⟩
  · rw [Fintype.card_subtype]
    exact resid_card_windows hk x₀
  · have := (hcopy t).2.2.2.2 u
    rwa [resid_pre_m] at this

end Host

/-! ### The exponents -/

private lemma resid_const_room (C : ℝ) (hC : 0 < C) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ 𝔪 𝔟 : ℝ, M ≤ 2 * 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ (10000 : ℝ) →
    324 * C ≤ 𝔟 ^ (3.75e-7 : ℝ) := by
  refine ⟨2 * (324 * C) ^ (3.75e-11 : ℝ)⁻¹, fun M hM 𝔪 𝔟 h1 h2 h3 => ?_⟩
  have h4 : (324 * C) ^ (3.75e-11 : ℝ)⁻¹ ≤ 𝔟 ^ (10000 : ℝ) := by linarith
  have h5 : 0 ≤ (324 * C) ^ (3.75e-11 : ℝ)⁻¹ := Real.rpow_nonneg (by positivity) _
  have h6 := Real.rpow_le_rpow h5 h4 (by norm_num : (0 : ℝ) ≤ 3.75e-11)
  rw [Real.rpow_inv_rpow (by positivity) (by norm_num), ← Real.rpow_mul h2.le] at h6
  refine h6.trans_eq ?_
  norm_num

private lemma resid_rank_price {rk β σ S 𝔟 C : ℝ} (h𝔟 : 1 ≤ 𝔟) (hβ : 0 < β) (hσ : 0 < σ)
    (hS : 0 ≤ S) (hσβ : σ ^ 2 ≤ 𝔟 ^ bjExp * β) (hC : 324 * C ≤ 𝔟 ^ (3.75e-7 : ℝ))
    (h : (𝔟 ^ (-bcExp)) ^ 2 * rk ≤ 324 * C * (β⁻¹ * S)) :
    rk ≤ 𝔟 ^ (0.000016 : ℝ) * (S / σ ^ 2) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hd : 0 < 𝔟 ^ (-bcExp) := Real.rpow_pos_of_pos h𝔟0 _
  have hinv : β⁻¹ ≤ 𝔟 ^ bjExp / σ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hσ 2), inv_mul_eq_div, div_le_iff₀ hβ]
    exact hσβ
  have hprod : 𝔟 ^ (0.000016 : ℝ) * (𝔟 ^ (-bcExp)) ^ 2 =
      𝔟 ^ (3.75e-7 : ℝ) * 𝔟 ^ bjExp := by
    rw [← Real.rpow_natCast (𝔟 ^ (-bcExp)) 2, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_add h𝔟0,
      ← Real.rpow_add h𝔟0]
    congr 1
    norm_num [bcExp, bjExp]
  have h1 : (𝔟 ^ (-bcExp)) ^ 2 * rk ≤
      (𝔟 ^ (-bcExp)) ^ 2 * (𝔟 ^ (0.000016 : ℝ) * (S / σ ^ 2)) := by
    refine h.trans ?_
    have h2 : 324 * C * (β⁻¹ * S) ≤ 𝔟 ^ (3.75e-7 : ℝ) * (𝔟 ^ bjExp / σ ^ 2 * S) :=
      mul_le_mul hC (mul_le_mul_of_nonneg_right hinv hS)
        (mul_nonneg (inv_nonneg.2 hβ.le) hS) (Real.rpow_nonneg h𝔟0.le _)
    refine h2.trans_eq ?_
    calc 𝔟 ^ (3.75e-7 : ℝ) * (𝔟 ^ bjExp / σ ^ 2 * S)
        = (𝔟 ^ (3.75e-7 : ℝ) * 𝔟 ^ bjExp) * (S / σ ^ 2) := by ring
      _ = (𝔟 ^ (0.000016 : ℝ) * (𝔟 ^ (-bcExp)) ^ 2) * (S / σ ^ 2) := by rw [hprod]
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1 (pow_pos hd 2)

private lemma resid_clip_room : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ 𝔪 Y 𝔟 : ℝ,
    M ≤ 2 * 𝔪 → 0 < Y → Y ≤ Real.log M ^ 2 → 1 ≤ 𝔟 → 𝔟 ≤ 2 * M →
    36 * (𝔪 / Y) ^ (-(0.02 : ℝ)) ≤ 𝔟 ^ (-bcExp) := by
  have h144 : (1 : ℝ) ≤ 144 ^ (200 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  refine ⟨144 ^ (200 : ℝ), h144, fun M hM 𝔪 Y 𝔟 h𝔪 hY hYM h𝔟 h𝔟M => ?_⟩
  have hM1 : 1 ≤ M := h144.trans hM
  have hM0 : 0 < M := by linarith
  have hlog : Real.log M ≤ 4 * M ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hsq : Real.log M ^ 2 ≤ 16 * M ^ (1 / 2 : ℝ) := by
    have h0 : 0 ≤ Real.log M := Real.log_nonneg hM1
    have h1 := pow_le_pow_left₀ h0 hlog 2
    have h2 : (M ^ (1 / 4 : ℝ)) ^ 2 = M ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      norm_num
    rw [mul_pow, h2] at h1
    linarith
  have hK : M ^ (1 / 2 : ℝ) / 32 ≤ 𝔪 / Y := by
    rw [le_div_iff₀ hY]
    have h1 : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
      rw [← Real.rpow_add hM0]
      norm_num
    have h2 : 0 ≤ M ^ (1 / 2 : ℝ) := Real.rpow_nonneg hM0.le _
    have h3 := mul_le_mul_of_nonneg_left (hYM.trans hsq) h2
    nlinarith
  have hK0 : 0 < 𝔪 / Y := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hM0 _) (by norm_num)) hK
  have hKp : M ^ (0.01 : ℝ) / 2 ≤ (𝔪 / Y) ^ (0.02 : ℝ) := by
    have h1 := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hM0.le _) (by norm_num)) hK
      (by norm_num : (0 : ℝ) ≤ 0.02)
    rw [Real.div_rpow (Real.rpow_nonneg hM0.le _) (by norm_num), ← Real.rpow_mul hM0.le] at h1
    have h2 : (32 : ℝ) ^ (0.02 : ℝ) ≤ 2 := by
      calc (32 : ℝ) ^ (0.02 : ℝ) ≤ ((2 : ℝ) ^ (50 : ℝ)) ^ (0.02 : ℝ) := by
            refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
            rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
        _ = 2 := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
    rw [show (1 / 2 : ℝ) * 0.02 = 0.01 by norm_num] at h1
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hM0.le _)
      (Real.rpow_pos_of_pos (by norm_num) _) h2
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hbc0 : (0 : ℝ) ≤ bcExp := by norm_num [bcExp]
  have hbc1 : bcExp ≤ 1 := by norm_num [bcExp]
  have h𝔟p : 𝔟 ^ bcExp ≤ 2 * M ^ bcExp := by
    refine (Real.rpow_le_rpow h𝔟0.le h𝔟M hbc0).trans ?_
    rw [Real.mul_rpow (by norm_num) hM0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM0.le _)
    calc (2 : ℝ) ^ bcExp ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hbc1
      _ = 2 := Real.rpow_one 2
  have h144M : 144 * M ^ bcExp ≤ M ^ (0.01 : ℝ) := by
    have h1 : (144 : ℝ) ≤ M ^ (0.005 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) hM (by norm_num : (0 : ℝ) ≤ 0.005)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 144),
        show (200 : ℝ) * 0.005 = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    calc 144 * M ^ bcExp ≤ M ^ (0.005 : ℝ) * M ^ (0.005 : ℝ) :=
          mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num [bcExp]))
            (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg hM0.le _)
      _ = M ^ (0.01 : ℝ) := by
          rw [← Real.rpow_add hM0]
          norm_num
  have h36 : 36 * 𝔟 ^ bcExp ≤ (𝔪 / Y) ^ (0.02 : ℝ) := by linarith
  have hA : 0 < 𝔟 ^ bcExp := Real.rpow_pos_of_pos h𝔟0 _
  have hB : 0 < (𝔪 / Y) ^ (0.02 : ℝ) := Real.rpow_pos_of_pos hK0 _
  rw [Real.rpow_neg hK0.le, Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ hB hA]
  linarith

/-- Every entry of the table is symmetric of norm at most `δ`, for every metric and every
displacement (27.6) [low:C:6]. -/
theorem install_block (V : Matrix (Site l) (Site l) ℝ) (δ t : ℝ) (hδ : 0 ≤ δ) (mk : Prop)
    (v w : Site l → ℝ) : SymOpLe (primPhi V δ t mk v) δ ∧ SymOpLe (auxPhi V δ t mk v w) δ := by
  have h2 : 0 ≤ δ / 2 := by linarith
  have half : ∀ g : Site l → ℝ, SymOpLe (phi V (δ / 2) g) δ := fun g =>
    resid_symOpLe_mono (resid_phi_symOpLe V g h2) h2 (by linarith)
  unfold primPhi auxPhi
  split_ifs with hm
  · exact ⟨half _, resid_symOpLe_add (resid_phi_symOpLe V _ h2) (resid_phi_symOpLe V _ h2)⟩
  · exact ⟨resid_phi_symOpLe V _ hδ, half _⟩

/-- The clipped part of a marked displacement in `ℓ¹`. -/
theorem clip_l1 {ι : Type} [Fintype ι] (t : ℝ) (ht : 0 < t) (v : ι → ℝ) :
    ∑ x, |v x - clip t v x| ≤ (∑ x, v x ^ 2) / t := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold clip
  split_ifs with h
  · simp only [sub_self, abs_zero]; positivity
  · rw [sub_zero, le_div_iff₀ ht, ← sq_abs]
    have := (not_le.1 h).le
    nlinarith [abs_nonneg (v x)]

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-- The blocks of the assignment are allowed at every point, on the primary and on the auxiliary
squares. -/
theorem install_allowed (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) (F : Fr n)
    {cY Hact : ℝ} (hF : F.OK cY) {mk : Finset (Tl k)} {la : I → Tl k}
    {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω κ I} (hA : IsAsg F Hact mk la nat A) (ω : Ω)
    (j : ℕ) (hj : j ≤ F.N) :
    (∀ a, (A.hp ω a).c.AllowedAt' F.dl j () ((A.hp ω a).pre F j)) ∧
    ∀ i, (A.hx ω i).c.AllowedAt' F.dl j () ((A.hx ω i).pre F j) := by
  classical
  have _ := hj
  have hδ : 0 ≤ F.dl := Real.rpow_nonneg (le_trans zero_le_one hF.2.1) _
  have hZ : ∀ (d : RespData np) (cell : Site np → κ) (q : κ),
      (∀ x z, cellZ d cell q x z ≠ 0 → cell x = q ∧ cell z = q) ∧ (cellZ d cell q).PosSemidef := by
    intro d cell q
    set P := dpow 0.98 (realL d) with hPdef
    have hP : P.PosSemidef :=
      resid_posSemidef_cfc _ _ fun t _ => Real.rpow_nonneg (by positivity) _
    have h0 : cellZ d cell q =
        (1 : Matrix (Site np) (Site np) ℝ).submatrix id
          (Subtype.val : {x // cell x = q} → Site np) *
        cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) (P.submatrix Subtype.val Subtype.val) *
        ((1 : Matrix (Site np) (Site np) ℝ).submatrix id
          (Subtype.val : {x // cell x = q} → Site np))ᵀ := by
      unfold cellZ
      rw [← hPdef, resid_cellBlock_eq]
      exact resid_cfc_conj _ (resid_emb_isometry Subtype.val_injective)
        (fun t : ℝ => t ^ (3 / 4 : ℝ)) (Real.zero_rpow (by norm_num)) _
    have hP0 := hP.submatrix (Subtype.val : {x // cell x = q} → Site np)
    constructor
    · intro x z hxz
      rw [h0] at hxz
      by_contra hc
      refine hxz (resid_emb_zero _ ?_)
      by_cases hx : cell x = q
      · exact Or.inr fun i h => hc ⟨hx, h ▸ i.2⟩
      · exact Or.inl fun i h => hx (h ▸ i.2)
    · rw [h0, ← conjTranspose_eq_transpose_of_trivial]
      refine PosSemidef.mul_mul_conjTranspose_same ?_ _
      refine resid_posSemidef_cfc _ _ fun t ht => Real.rpow_nonneg ?_ _
      rw [hP0.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hP0.eigenvalues_nonneg i
  have hown : ∀ (d : RespData np) (cell : Site np → κ) (q : κ),
      (∀ x z, ownV d cell q x z ≠ 0 → cell x = q ∧ cell z = q) ∧ (ownV d cell q).PosSemidef := by
    intro d cell q
    have hentry : ∀ x z, ownV d cell q x z = cellZ d cell q x z /
        (Real.sqrt (d.β * d.y x) * Real.sqrt (d.β * d.y z)) := fun x z => by
      simp [ownV, cellMetric]
    refine ⟨fun x z h => (hZ d cell q).1 x z fun h0 => h (by rw [hentry, h0, zero_div]), ?_⟩
    have h1 : ownV d cell q = diagonal (fun x => (Real.sqrt (d.β * d.y x))⁻¹) * cellZ d cell q *
        (diagonal (fun x => (Real.sqrt (d.β * d.y x))⁻¹))ᴴ := by
      ext x z
      rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose, mul_diagonal, diagonal_mul,
        hentry, div_eq_mul_inv, mul_inv]
      ring
    rw [h1]
    exact (hZ d cell q).2.mul_mul_conjTranspose_same _
  have hzero : ∀ (cell : Site np → κ) (q : κ), (∀ y, cell y ≠ q) →
      ∀ (d : RespData np) (W : Matrix (Site np) (Site np) ℝ),
      cellBlock cell q W - ownV d cell q = 0 := by
    intro cell q h d W
    ext x z
    have h1 : cellBlock cell q W x z = 0 :=
      not_not.1 fun h0 => h x (resid_cellBlock_supp h0).1
    have h2 : ownV d cell q x z = 0 := not_not.1 fun h0 => h x ((hown d cell q).1 x z h0).1
    simp [h1, h2]
  refine ⟨fun a q => ?_, fun i q => ?_⟩
  · change SymOpLe ((A.cp a).Φ j ω q) F.dl ∧
      cellBlock ((A.cp a).cell j) q ((A.cp a).Φ j ω q) = (A.cp a).Φ j ω q ∧
      (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q) -
        ownV ((A.hp ω a).pre F j) ((A.cp a).cell j) q).PosSemidef
    have hsupp : cellBlock ((A.cp a).cell j) q ((A.cp a).Φ j ω q) = (A.cp a).Φ j ω q :=
      resid_cellBlock_self (hA.phis ω j a q)
    suffices h : SymOpLe ((A.cp a).Φ j ω q) F.dl ∧
        (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q) -
          ownV ((A.hp ω a).pre F j) ((A.cp a).cell j) q).PosSemidef from ⟨h.1, hsupp, h.2⟩
    have hsymm0 : SymOpLe (0 : Matrix (Site np) (Site np) ℝ) F.dl :=
      ⟨transpose_zero, fun v => by
        simp only [zero_mulVec, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
    by_cases hne : ∃ y, (A.cp a).cell j y = q
    swap
    · have hΦ : (A.cp a).Φ j ω q = 0 := by
        ext y y'
        exact not_not.1 fun h0 => hne ⟨y, (hA.phis ω j a q y y' h0).1⟩
      rw [hΦ, hzero _ q (not_exists.1 hne)]
      exact ⟨hsymm0, PosSemidef.zero⟩
    obtain ⟨y, hy⟩ := hne
    by_cases hpriv : ∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y
    · have hΦ := hA.phiq ω j a y hpriv
      have hV := hA.metq ω j a y hpriv
      rw [hy] at hΦ hV
      rw [hΦ, hV, resid_cellBlock_self (hown _ _ q).1, sub_self]
      exact ⟨hsymm0, PosSemidef.zero⟩
    push Not at hpriv
    obtain ⟨x₀, hx₀w, hx₀y⟩ := hpriv
    have hcp : ∀ x, Host.inWindow L k (ix a) x →
        (A.cp a).cell j (Host.primEmb L k np (ix a) x) = A.c.cell j x :=
      fun x hx => (hA.cells j).2.1 a x hx
    have hx₀ : A.c.cell j x₀ = q := by
      rw [← hcp x₀ hx₀w, hx₀y, hy]
    obtain ⟨hwin, hemb, hV⟩ := resid_host_data hk hkL hnp hA ω j hx₀
    have haw : ∀ x : {x // A.c.cell j x = q}, Host.inWindow L k (ix a) x.1 := fun x =>
      (hwin x.1 x.2 a).2 hx₀w
    set e : {x // A.c.cell j x = q} → Site np := fun x => Host.primEmb L k np (ix a) x.1 with he
    have hei : Function.Injective e := (hemb a hx₀w).1
    have hrange : ∀ y', (A.cp a).cell j y' = q → ∃ x : {x // A.c.cell j x = q}, e x = y' := by
      intro y' hy'
      by_cases hp : ∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y'
      · exact absurd (hy'.trans hx₀.symm) ((hA.cells j).2.2 a y' hp x₀)
      · push Not at hp
        obtain ⟨x, hxw, hxy⟩ := hp
        refine ⟨⟨x, ?_⟩, hxy⟩
        rw [← hcp x hxw, hxy, hy']
    have hext : ∀ N : Matrix (Site np) (Site np) ℝ,
        (∀ x z, N x z ≠ 0 → (A.cp a).cell j x = q ∧ (A.cp a).cell j z = q) →
        N = (1 : Matrix (Site np) (Site np) ℝ).submatrix id e * N.submatrix e e *
          ((1 : Matrix (Site np) (Site np) ℝ).submatrix id e)ᵀ := fun N hN =>
      resid_emb_ext hei N fun x z h => ⟨hrange x (hN x z h).1, hrange z (hN x z h).2⟩
    constructor
    · have hsub : ((A.cp a).Φ j ω q).submatrix e e =
          (A.c.Φ j ω q).submatrix Subtype.val Subtype.val := by
        ext x z
        have h := hA.phip ω j a x₀ x.1 z.1 hx₀w (hx₀.trans x.2.symm) (hx₀.trans z.2.symm)
        rw [hx₀] at h
        exact h
      have hhost : SymOpLe (A.c.Φ j ω q) F.dl := by
        have h := hA.phi ω j x₀
        rw [hx₀] at h
        rw [h]
        exact (install_block _ _ _ hδ _ _ 0).1
      rw [hext _ (hA.phis ω j a q), hsub]
      exact resid_symOpLe_emb hei (resid_symOpLe_compress Subtype.val_injective hhost)
    · have hown_a := hext _ (hown ((A.hp ω a).pre F j) ((A.cp a).cell j) q).1
      have hVp : (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q)).submatrix e e =
          (A.c.V j ω q).submatrix Subtype.val Subtype.val := by
        ext x z
        have h := hA.metp ω j a x.1 z.1 (haw x) (x.2.trans z.2.symm)
        rw [x.2] at h
        have h2 : (A.cp a).cell j (e x) = q := (hemb a hx₀w).2 x
        have h3 : (A.cp a).cell j (e z) = q := (hemb a hx₀w).2 z
        change (if (A.cp a).cell j (e x) = q ∧ (A.cp a).cell j (e z) = q then
          (A.cp a).V j ω q (e x) (e z) else 0) = A.c.V j ω q x.1 z.1
        rw [ite_eq_left ⟨h2, h3⟩]
        exact h
      have hsum : (A.c.V j ω q).submatrix Subtype.val Subtype.val =
          ∑ b ∈ Finset.univ.filter (fun b : Tl k => Host.inWindow L k (ix b) x₀),
            (ownV ((A.hp ω b).pre F j) ((A.cp b).cell j) q).submatrix
              (fun x : {x // A.c.cell j x = q} => Host.primEmb L k np (ix b) x.1)
              (fun x : {x // A.c.cell j x = q} => Host.primEmb L k np (ix b) x.1) := by
        rw [hV]
        ext x z
        rw [Matrix.sum_apply, Finset.sum_subtype
          (p := fun b : Tl k => Host.inWindow L k (ix b) x₀)
          (Finset.univ.filter fun b : Tl k => Host.inWindow L k (ix b) x₀) (by simp)]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [ownV, cellMetric]
      have ha : a ∈ Finset.univ.filter (fun b : Tl k => Host.inWindow L k (ix b) x₀) := by
        simp [hx₀w]
      rw [← Finset.add_sum_erase _ _ ha] at hsum
      rw [hext (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q))
          (fun x z h => resid_cellBlock_supp h), hVp, hown_a, hsum, ← he, Matrix.mul_add,
        Matrix.add_mul, add_sub_cancel_left, ← conjTranspose_eq_transpose_of_trivial]
      refine PosSemidef.mul_mul_conjTranspose_same ?_ _
      exact posSemidef_sum _ fun b _ => (hown _ _ q).2.submatrix _
  · change SymOpLe ((A.cx i).Φ j ω q) F.dl ∧
      cellBlock ((A.cx i).cell j) q ((A.cx i).Φ j ω q) = (A.cx i).Φ j ω q ∧
      (cellBlock ((A.cx i).cell j) q ((A.cx i).V j ω q) -
        ownV ((A.hx ω i).pre F j) ((A.cx i).cell j) q).PosSemidef
    have hsupp : cellBlock ((A.cx i).cell j) q ((A.cx i).Φ j ω q) = (A.cx i).Φ j ω q :=
      resid_cellBlock_self (hA.phixs ω j i q)
    refine ⟨?_, hsupp, ?_⟩
    · by_cases hne : ∃ y, (A.cx i).cell j y = q
      · obtain ⟨y, hy⟩ := hne
        have h := hA.phix ω j i y
        simp only [hy] at h
        rw [h]
        exact (install_block _ _ _ hδ _ _ _).2
      · have hΦ : (A.cx i).Φ j ω q = 0 := by
          ext y y'
          exact not_not.1 fun h0 => hne ⟨y, (hA.phixs ω j i q y y' h0).1⟩
        rw [hΦ]
        refine ⟨transpose_zero, fun v => ?_⟩
        simp only [zero_mulVec, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · by_cases hne : ∃ y, (A.cx i).cell j y = q
      · rw [hA.metx ω j i q, resid_cellBlock_self (hown _ _ q).1, sub_self]
        exact PosSemidef.zero
      · rw [hzero _ q (not_exists.1 hne)]
        exact PosSemidef.zero

/-- Central price from `rank_le`: (27.5) [low:C:5] with (27.10) [low:C:10] gives `𝔟^{.000016}` per
unit cost with any ceiling. -/
theorem price_central (bmax : ℝ → ℝ → ℝ) : PriceAt winC MtC (fun _ _ => 0)
    (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ)) bmax fun _ _ => 0 := by
  intro Cc aρ B₀ L₀ θ _ hL₀ hθ1 _
  obtain ⟨cY, Cν, hcY, -, hW⟩ := winOK_central
  obtain ⟨M₁, hM₁, hW'⟩ := hW aρ B₀ L₀ Cc hL₀
  obtain ⟨M₂, hC⟩ := resid_const_room θ.1 hθ1
  obtain ⟨M₃, -, hclip⟩ := resid_clip_room
  refine ⟨max M₁ (max M₂ (max M₃ (max 1 (2 / cY)))),
    fun M hM Ag n F L k np _ _ hk hkL hnp hAt => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨hMa, hMb, hMc, hMd, hMe⟩ := hM
  have h𝔟0 : 0 < F.𝔟 := hAt.2.2.1
  refine ⟨le_rfl, by simp, Real.rpow_nonneg h𝔟0.le _,
    fun Ω κ I mk la nat A hA ω hmt hmtx => ?_⟩
  classical
  obtain ⟨hOK, hσ, hY2, -, -, -, -, -⟩ := hW' M hMa Ag F np hAt
  have h𝔪1 : 1 ≤ F.𝔪 := hOK.1
  have h𝔟1 : 1 ≤ F.𝔟 := hOK.2.1
  have hYc : cY ≤ F.m.im := hOK.2.2.2.1
  have hY0 : 0 < F.m.im := lt_of_lt_of_le hcY hYc
  have hK0 : 0 < F.K := div_pos (by linarith) hY0
  have hdl0 : 0 < F.dl := Real.rpow_pos_of_pos h𝔟0 _
  have hdl1 : F.dl ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num [bcExp])
  have hβ : ∀ j ≤ F.N, 0 < F.bet j := fun j hj => by
    have h := (hσ j hj).2.1
    exact lt_of_lt_of_le (mul_pos h hK0) (le_of_eq (div_mul_cancel₀ _ hK0.ne'))
  have h324 := hC M hMb F.𝔪 F.𝔟 hAt.2.1 h𝔟0 hAt.2.2.2.2.1
  have h36 : 36 * F.K ^ (-(0.02 : ℝ)) ≤ F.dl :=
    hclip M hMc F.𝔪 F.m.im F.𝔟 hAt.2.1 hY0 hY2 h𝔟1
      (hAt.2.2.2.1.trans (mul_le_mul_of_nonneg_left hAt.1 (by norm_num)))
  have hKM : 2 * F.K ≤ M ^ 3 := by
    have h1 : F.K ≤ M / cY := by
      unfold Fr.K
      exact div_le_div₀ (by linarith) hAt.1 hcY hYc
    have h2 : 2 / cY ≤ M := hMe
    have h3 : 2 * (M / cY) = (2 / cY) * M := by ring
    have h4 : (2 / cY) * M ≤ M * M := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : M * M ≤ M ^ 3 := by
      rw [pow_succ, sq]
      exact le_mul_of_one_le_right (mul_self_nonneg M) hMd
    linarith
  have price : ∀ (j : ℕ), j ≤ F.N → ∀ {N : ℕ} [NeZero N] (cell : Site N → κ) (q : κ)
      (V : Matrix (Site N) (Site N) ℝ),
      (∀ (δ' : ℝ) (z : Site N → ℝ), 0 < δ' → (∀ x, cell x ≠ q → z x = 0) →
        δ' ^ 2 * ((rest (cellBlock cell q V) δ' z).rank : ℝ) ≤
          81 * θ.1 * ((F.bet j)⁻¹ * ∑ x, z x ^ 2)) →
      (∀ (δ' T : ℝ) (z : Site N → ℝ), 0 ≤ T → (∀ x, cell x ≠ q → z x = 0) → (∀ x, |z x| ≤ T) →
        T * (18 / F.bet j) ≤ δ' → rest (cellBlock cell q V) δ' z = 0) →
      PriceOn F (F.𝔟 ^ (0.000016 : ℝ)) (bmax M F.𝔟) 0 (cellBlock cell q V)
        (fun x => cell x = q) j := by
    intro j hj N _ cell q V hrk hex
    have hσj := (hσ j hj).1
    have hσ2 := hOK.2.2.2.2.2.2.2 j hj
    refine ⟨fun δ' z hδ' hz => ⟨fun _ => ?_, fun h0 => ?_⟩, fun z hz hzc => ?_⟩
    · have hδ'0 : 0 < δ' := by rcases hδ' with h | h <;> linarith
      have hhalf : F.dl / 2 ≤ δ' := by rcases hδ' with h | h <;> linarith
      refine resid_rank_price h𝔟1 (hβ j hj) hσj (Finset.sum_nonneg fun _ _ => sq_nonneg _) hσ2
        h324 ?_
      change F.dl ^ 2 * _ ≤ _
      have h1 := hrk δ' z hδ'0 hz
      have h2 : F.dl ^ 2 ≤ 4 * δ' ^ 2 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ F.dl / 2) hhalf 2
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2
        (Nat.cast_nonneg (α := ℝ) (rest (cellBlock cell q V) δ' z).rank)
      nlinarith
    · have h1 : ∑ x, z x ^ 2 ≤ 0 := by
        have := (div_le_iff₀ (pow_pos hσj 2)).1 h0
        linarith
      have h2 : z = 0 := by
        funext x
        have h3 : z x ^ 2 ≤ ∑ x, z x ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ x)
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h3.trans h1) (sq_nonneg _))
      rw [h2]
      exact (phi_zero _ _).2
    · have hclp : 0 ≤ F.clp j := mul_nonneg (Real.rpow_nonneg hK0.le _) (hβ j hj).le
      refine hex _ (F.clp j) z hclp hz hzc ?_
      have h1 : F.clp j * (18 / F.bet j) = 18 * F.K ^ (-(0.02 : ℝ)) := by
        unfold Fr.clp
        have := (hβ j hj).ne'
        field_simp
      rw [h1]
      linarith
  have host := fun (j : ℕ) (hj : j ≤ F.N) (q : κ) =>
    resid_host_cell hk hkL hnp hA ω j q hθ1.le (hβ j hj) hK0 fun a => hmt a j hj
  refine ⟨fun j hj => ⟨fun q => price j hj _ q _ (host j hj q).1 (host j hj q).2.1,
    fun i q => ?_⟩, fun j hj q => ?_⟩
  · have aux := resid_cell ((A.cx i).cell j) q ((A.cx i).V j ω q) (c := F.bet j / F.K)
      (hβ j hj) hθ1.le fun _ => by
        have h := resid_copy ((A.hx ω i).pre F j) ((A.cx i).cell j) q (hmtx i j hj)
          (by rw [resid_pre_m]; exact hK0)
          (Subtype.val : {y // (A.cx i).cell j y = q} → Site np) Subtype.val_injective
          (fun y => y.2)
        refine ⟨Unit, inferInstance, fun _ x => Real.sqrt (((A.hx ω i).pre F j).β *
          ((A.hx ω i).pre F j).y x.1),
          fun _ => (cellZ ((A.hx ω i).pre F j) ((A.cx i).cell j) q).submatrix Subtype.val
            Subtype.val, inferInstance, by simp, fun _ x => h.1 x,
          fun _ => ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun u => ?_⟩, ?_⟩
        · have := h.2.2.2.2 u
          rwa [resid_pre_m] at this
        · rw [hA.metx ω j i q]
          ext x z
          simp [ownV, cellMetric]
    exact price j hj _ q _ aux.1 aux.2.1
  · have hc : 0 < F.bet j / F.K := div_pos (hβ j hj) hK0
    have hΦ : SymOpLe ((A.c.Φ j ω q).submatrix
        (Subtype.val : {x // A.c.cell j x = q} → Site L) Subtype.val) F.dl := by
      by_cases hne : ∃ x, A.c.cell j x = q
      · obtain ⟨x, hx⟩ := hne
        have h := hA.phi ω j x
        rw [hx] at h
        refine resid_symOpLe_compress Subtype.val_injective ?_
        rw [h]
        exact (install_block _ _ _ hdl0.le _ _ 0).1
      · have : IsEmpty {x // A.c.cell j x = q} := ⟨fun x => hne ⟨x.1, x.2⟩⟩
        exact resid_symOpLe_isEmpty _ _
    have h := (host j hj q).2.2 hc F.dl (A.c.Φ j ω q) hdl0.le hΦ
    have h1 : 2 * F.bet j * F.dl / (F.bet j / F.K) = 2 * F.K * F.dl := by
      have := (hβ j hj).ne'
      have := hK0.ne'
      field_simp
    rw [h1] at h
    refine resid_symOpLe_mono h (mul_nonneg (by linarith) hdl0.le) ?_
    exact le_trans (mul_le_of_le_one_right (by linarith) hdl1) hKM

/-- The unrestricted price `𝔟^{.000016}` in both ranges, from `rank_le` and the lines `MetOK`:
(27.5) [low:C:5] with (27.10) [low:C:10]. -/
theorem price_free (win : ℝ → ℝ → Prop) (Mt : MtTy) (cY Cν : ℝ) (hcY : 0 < cY)
    (hF : WinOK win cY Cν) (hM : HasMet Mt) : FreeAt win Mt fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ) := by
  intro Cc aρ B₀ L₀ θ _ hL₀ hθ1 _
  obtain ⟨CZ, hCZ, hmet⟩ := hM
  obtain ⟨M₁, hM₁, hW⟩ := hF aρ B₀ L₀ Cc hL₀
  obtain ⟨M₂, hC⟩ := resid_const_room (CZ θ) (hCZ θ hθ1)
  refine ⟨max M₁ M₂, fun M hMM Ag n F L k np _ _ hk hkL hnp hAt => ?_⟩
  have h𝔟0 : 0 < F.𝔟 := hAt.2.2.1
  refine ⟨Real.rpow_nonneg h𝔟0.le _, fun Ω κ I Hact mk la nat A hA ω hmt j hj q δ' z hδ' hz => ?_⟩
  classical
  obtain ⟨hOK, hσ, -⟩ := hW M (le_trans (le_max_left _ _) hMM) Ag F np hAt
  have h𝔪1 : 1 ≤ F.𝔪 := hOK.1
  have h𝔟1 : 1 ≤ F.𝔟 := hOK.2.1
  have hY0 : 0 < F.m.im := lt_of_lt_of_le hcY hOK.2.2.2.1
  have hK0 : 0 < F.K := div_pos (by linarith) hY0
  have hdl0 : 0 < F.dl := Real.rpow_pos_of_pos h𝔟0 _
  have hβ : 0 < F.bet j := by
    have h := (hσ j hj).2.1
    exact lt_of_lt_of_le (mul_pos h hK0) (le_of_eq (div_mul_cancel₀ _ hK0.ne'))
  have h324 := hC M (le_trans (le_max_right _ _) hMM) F.𝔪 F.𝔟 hAt.2.1 h𝔟0 hAt.2.2.2.2.1
  have host := resid_host_cell hk hkL hnp hA ω j q (hCZ θ hθ1).le hβ hK0 fun a =>
    hmet Cc θ F np κ (A.hp ω a) F.N (hmt a) j hj
  have hδ'0 : 0 < δ' := by rcases hδ' with h | h <;> linarith
  have hhalf : F.dl / 2 ≤ δ' := by rcases hδ' with h | h <;> linarith
  refine resid_rank_price h𝔟1 hβ (hσ j hj).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hOK.2.2.2.2.2.2.2 j hj) h324 ?_
  change F.dl ^ 2 * _ ≤ _
  have h1 := host.1 δ' z hδ'0 hz
  have h2 : F.dl ^ 2 ≤ 4 * δ' ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ F.dl / 2) hhalf 2
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2
    (Nat.cast_nonneg (α := ℝ) (rest (cellBlock (A.c.cell j) q (A.c.V j ω q)) δ' z).rank)
  nlinarith

/-! ### The residual of a cell, the stages and the balls -/

private lemma resid_res_supp {F : Fr n} {A : Asg L k np n Ω κ I} {nat : Ω → Fin n → Site L → ℝ}
    {ω : Ω} {j : ℕ} {q : κ} {x z : Site L} (h : A.res F nat ω j q x z ≠ 0) :
    A.c.cell j x = q ∧ A.c.cell j z = q := by
  classical
  by_contra hc
  apply h
  have h1 : diagonal (cut (A.c.cell j) q fun x => F.sig j * A.dv F nat ω j x) x z = 0 := by
    by_cases hxz : x = z
    · subst hxz
      rw [diagonal_apply_eq]
      exact ite_eq_right fun h => hc ⟨h, h⟩
    · exact diagonal_apply_ne _ hxz
  have h2 : install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q) x z = 0 := by
    rw [resid_cellBlock_eq,
      resid_install_conj _ (resid_emb_isometry Subtype.val_injective)]
    refine resid_emb_zero _ ?_
    by_cases hx : A.c.cell j x = q
    · exact Or.inr fun i h => hc ⟨hx, h ▸ i.2⟩
    · exact Or.inl fun i h => hx (h ▸ i.2)
  unfold Asg.res
  rw [Matrix.sub_apply, h1, h2, sub_zero]

private lemma resid_partition (F : Fr n) (hk : StrictMono F.k) (i : ℕ) (f : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), if F.lo j ≤ i ∧ i < F.k j then f else 0) =
      if i < F.k N then f else 0 := by
  induction N with
  | zero => simp [Fr.lo]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h : F.k N < F.k (N + 1) := hk (Nat.lt_succ_self N)
    change (if i < F.k N then f else 0) + (if F.k N ≤ i ∧ i < F.k (N + 1) then f else 0) =
      if i < F.k (N + 1) then f else 0
    by_cases h1 : i < F.k N
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => by omega), ite_eq_left (by omega), add_zero]
    · rw [ite_eq_right h1, zero_add]
      exact if_congr ⟨fun h2 => h2.2, fun h2 => ⟨by omega, h2⟩⟩ rfl rfl

private lemma resid_var_le (F : Fr n) (h𝔪 : 0 < F.𝔪) (j : ℕ) : F.var j ≤ 1 / F.𝔪 := by
  have h0 : ∀ i : Fin n, 0 ≤ F.g.stepVar (1 / F.𝔪) i := fun i => by
    unfold GridNodes.stepVar remVar
    have h1 := F.g.strictMono (Fin.castSucc_lt_succ (i := i))
    have h2 : 0 ≤ 1 / F.𝔪 := (one_div_pos.2 h𝔪).le
    have h3 := Real.exp_le_exp.2 (neg_le_neg h1.le)
    have := mul_le_mul_of_nonneg_left h3 h2
    linarith
  have hsum : ∑ i : Fin n, F.g.stepVar (1 / F.𝔪) i =
      remVar (1 / F.𝔪) (F.g.time 0) - remVar (1 / F.𝔪) (F.g.time (Fin.last n)) := by
    unfold GridNodes.stepVar
    have h1 := Fin.sum_univ_succ (fun i : Fin (n + 1) => remVar (1 / F.𝔪) (F.g.time i))
    have h2 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => remVar (1 / F.𝔪) (F.g.time i))
    rw [Finset.sum_sub_distrib]
    linarith
  unfold Fr.var
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_trans (le_of_eq hsum) ?_)
  · split_ifs
    exacts [le_rfl, h0 i]
  · rw [F.g.time_zero]
    unfold remVar
    have h2 : 0 ≤ 1 / F.𝔪 := (one_div_pos.2 h𝔪).le
    have := mul_nonneg h2 (Real.exp_pos (-F.g.time (Fin.last n))).le
    simp only [neg_zero, Real.exp_zero, mul_one]
    linarith

open Classical in
private lemma resid_card_ball (x : Site l) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ R).card : ℝ) ≤ (2 * R + 2) ^ 2 := by
  set m := ⌊R⌋₊ with hm
  set B : ZMod l → Finset (ZMod l) := fun t =>
    (Finset.range (m + 1)).image (fun d : ℕ => t - (d : ZMod l)) ∪
      (Finset.range (m + 1)).image (fun d : ℕ => t + (d : ZMod l)) with hB
  have hcard : ∀ t, (B t).card ≤ 2 * (m + 1) := fun t => by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun d : ℕ => t - (d : ZMod l))
    have h2 := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun d : ℕ => t + (d : ZMod l))
    rw [Finset.card_range] at h1 h2
    omega
  have hmem : ∀ t s : ZMod l, cyclicDist t s ≤ m → s ∈ B t := fun t s h => by
    rcases min_le_iff.1 h with h | h
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(t - s).val,
        Finset.mem_range.2 (by omega), ?_⟩)
      rw [ZMod.natCast_zmod_val]
      ring
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s - t).val,
        Finset.mem_range.2 (by omega), ?_⟩)
      rw [ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ R) ⊆ B x.1 ×ˢ B x.2 := by
    intro z hz
    have h : torusDist x z ≤ m := Nat.le_floor (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2 ⟨hmem _ _ (le_trans (le_max_left _ _) h),
      hmem _ _ (le_trans (le_max_right _ _) h)⟩
  have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
  have h2 := h1.trans (Nat.mul_le_mul (hcard x.1) (hcard x.2))
  have h3 : (m : ℝ) ≤ R := Nat.floor_le hR
  calc ((Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ R).card : ℝ)
      ≤ ((2 * (m + 1) * (2 * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast h2
    _ = (2 * (m : ℝ) + 2) ^ 2 := by push_cast; ring
    _ ≤ (2 * R + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The residual bounds from the two prices, the host bounds, unit bounds on the installed blocks,
cells of diameter at most `M^{33}` and the budget `max_a tc ≤ a_cap K`. -/
theorem residuals_of_price (cY acap : ℝ) (hcY : 0 < cY) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ {n : ℕ} (F : Fr n), F.OK cY → F.𝔪 ≤ M → M ≤ 2 * F.𝔪 → F.m.im ≤ M → (F.N : ℝ) ≤ M →
    (∀ j ≤ F.N, 0 < F.sig j) → ∀ (L k np : ℕ) [NeZero L] [NeZero np], 4 ≤ k → k ≤ L →
    np = 6 * Host.tileLen L k →
    ∀ (Ω κ I : Type) (Hact pr pu bmax ex Yo : ℝ) (mk : Finset (Tl k)) (la : I → Tl k)
      (nat : Ω → Fin n → Site L → ℝ) (A : Asg L k np n Ω κ I), IsAsg F Hact mk la nat A →
    0 ≤ Hact → Hact ≤ ex → 0 ≤ pr → 0 ≤ pu → |Yo - F.m.im| ≤ F.𝔪 ^ (-(10 : ℝ)) → ∀ ω,
    Price F pr bmax ex A ω → FreePrice F pu A ω → (∀ a, A.tc F nat Hact ω a ≤ acap * F.K) →
    Host.RangeLe (A.host Yo F ω) (M ^ 100) → Host.RowSumLe (A.host Yo F ω) (M ^ 100) →
    (∀ j ≤ F.N, ∀ x z, A.c.cell j x = A.c.cell j z → (torusDist x z : ℝ) ≤ M ^ 33) →
    BlockOK M F A ω → Residuals F Hact pr pu bmax Yo M mk nat A ω := by
  refine ⟨max 1 (2 * (1 + 1 / cY) * (max acap 0 + 5)), fun M hM n F hOK h𝔪M hM2 hYM hNM hsig
    L k np _ _ hk hkL hnp Ω κ I Hact pr pu bmax ex Yo mk la nat A hA hH0 hHex hpr hpu hYo ω
    hPr hFP htc hrange hrow hdiam hB => ?_⟩
  classical
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM0 : 0 ≤ M := by linarith
  have h𝔪1 : 1 ≤ F.𝔪 := hOK.1
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have h𝔟1 : 1 ≤ F.𝔟 := hOK.2.1
  have h𝔟0 : 0 < F.𝔟 := by linarith
  have hYc : cY ≤ F.m.im := hOK.2.2.2.1
  have hY0 : 0 < F.m.im := lt_of_lt_of_le hcY hYc
  have hmono : StrictMono F.k := hOK.2.2.2.2.1
  have hK0 : 0 < F.K := div_pos h𝔪0 hY0
  have hdl0 : 0 ≤ F.dl := Real.rpow_nonneg h𝔟0.le _
  have hvar : ∀ j ≤ F.N, 0 < F.var j := fun j hj => by
    have h := hsig j hj
    unfold Fr.sig at h
    exact Real.sqrt_pos.1 (pos_of_mul_pos_right h hY0.le)
  have hβ : ∀ j ≤ F.N, 0 < F.bet j := fun j hj => by
    have h1 := hOK.2.2.2.2.2.2.2 j hj
    have h2 : 0 < F.sig j ^ 2 := pow_pos (hsig j hj) 2
    exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) (Real.rpow_nonneg h𝔟0.le _)
  have hclp : ∀ j ≤ F.N, 0 < F.clp j := fun j hj =>
    mul_pos (Real.rpow_pos_of_pos hK0 _) (hβ j hj)
  have htile : ∀ (j : ℕ) (x z : Site L) (a : Tl k), A.c.cell j x = A.c.cell j z →
      InTile L k a x → InTile L k a z := fun j x z a h => (hA.cells j).1 x z h a
  have hbig : ∀ (j : ℕ) (x : Site L) (a : Tl k), InTile L k a x →
      (A.big F nat Hact mk ω j x ↔ a ∈ mk ∧ Hact < tcost L k (A.dv F nat ω j) a) := by
    intro j x a ha
    constructor
    · rintro ⟨b, hb, hbx, hlt⟩
      obtain rfl := resid_tile_unique ha hbx
      exact ⟨hb, hlt⟩
    · exact fun h => ⟨a, h.1, ha, h.2⟩
  have htc_eq : ∀ a, ∑ j ∈ Finset.range (F.N + 1),
      (if Hact < tcost L k (A.dv F nat ω j) a then tcost L k (A.dv F nat ω j) a else 0) =
      A.tc F nat Hact ω a := fun a => rfl
  have htcost : ∀ (u : Site L → ℝ) (a : Tl k),
      tcost L k u a = ∑ x ∈ Finset.univ.filter (InTile L k a), u x ^ 2 := fun u a => by
    unfold tcost
    exact Finset.sum_congr (by congr) fun _ _ => rfl
  have hcutsum : ∀ (j : ℕ) (q : κ) (a : Tl k) (x₀ : Site L), InTile L k a x₀ →
      A.c.cell j x₀ = q → ∀ v : Site L → ℝ,
      ∑ x, cut (A.c.cell j) q v x ^ 2 ≤ ∑ x ∈ Finset.univ.filter (InTile L k a), v x ^ 2 := by
    intro j q a x₀ ha hq v
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : A.c.cell j x = q
    · have h1 : InTile L k a x := htile j x₀ x a (hq.trans hx.symm) ha
      rw [ite_eq_left h1]
      unfold cut
      rw [ite_eq_left hx]
    · have : cut (A.c.cell j) q v x = 0 := ite_eq_right hx
      rw [this]
      split_ifs <;> simp [sq_nonneg]
  have hcutq : ∀ (j : ℕ) (q : κ) (v : Site L → ℝ) (x : Site L), A.c.cell j x ≠ q →
      cut (A.c.cell j) q v x = 0 := fun j q v x h => ite_eq_right h
  -- the two forms of the residual on a cell with a site
  have hsmall : ∀ (j : ℕ) (x₀ : Site L), ¬ A.big F nat Hact mk ω j x₀ →
      A.res F nat ω j (A.c.cell j x₀) =
        rest (cellBlock (A.c.cell j) (A.c.cell j x₀) (A.c.V j ω (A.c.cell j x₀))) F.dl
          (cut (A.c.cell j) (A.c.cell j x₀) fun z => F.sig j * A.dv F nat ω j z) := by
    intro j x₀ h
    have hΦ := hA.phi ω j x₀
    unfold primPhi at hΦ
    rw [ite_eq_right h] at hΦ
    unfold Asg.res rest
    rw [hΦ]
  have hlarge : ∀ j ≤ F.N, ∀ x₀ : Site L, A.big F nat Hact mk ω j x₀ →
      A.res F nat ω j (A.c.cell j x₀) = diagonal (fun x =>
        cut (A.c.cell j) (A.c.cell j x₀) (fun z => F.sig j * A.dv F nat ω j z) x -
        clip (F.clp j) (cut (A.c.cell j) (A.c.cell j x₀) fun z => F.sig j * A.dv F nat ω j z) x)
      := by
    intro j hj x₀ h
    have hΦ := hA.phi ω j x₀
    unfold primPhi at hΦ
    rw [ite_eq_left h] at hΦ
    set v := cut (A.c.cell j) (A.c.cell j x₀) fun z => F.sig j * A.dv F nat ω j z with hv
    have hz : ∀ x, A.c.cell j x ≠ A.c.cell j x₀ → clip (F.clp j) v x = 0 := fun x hx => by
      unfold clip
      rw [hv, hcutq j _ _ x hx, ite_self]
    have hle : ∀ x, |clip (F.clp j) v x| ≤ F.clp j := fun x => by
      unfold clip
      split_ifs with h1
      · exact h1
      · rw [abs_zero]
        exact (hclp j hj).le
    have h0 := ((hPr j hj).1 (A.c.cell j x₀)).2 _ hz hle
    unfold rest at h0
    rw [sub_eq_zero] at h0
    unfold Asg.res
    rw [hΦ, ← hv, ← h0, diagonal_sub]
  have hzero : ∀ j ≤ F.N, ∀ (a : Tl k) (x₀ : Site L), InTile L k a x₀ →
      ¬ Hact < tcost L k (A.dv F nat ω j) a → A.res F nat ω j (A.c.cell j x₀) = 0 := by
    intro j hj a x₀ ha h
    have hnb : ¬ A.big F nat Hact mk ω j x₀ := fun hb => h ((hbig j x₀ a ha).1 hb).2
    rw [hsmall j x₀ hnb]
    set v := fun z => F.sig j * A.dv F nat ω j z with hv
    have hσ := hsig j hj
    have hb : (∑ x, cut (A.c.cell j) (A.c.cell j x₀) v x ^ 2) / F.sig j ^ 2 ≤ ex := by
      rw [div_le_iff₀ (pow_pos hσ 2)]
      have h1 := hcutsum j _ a x₀ ha rfl v
      have h2 : ∑ x ∈ Finset.univ.filter (InTile L k a), v x ^ 2 =
          F.sig j ^ 2 * tcost L k (A.dv F nat ω j) a := by
        rw [htcost, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [hv]; ring
      have h3 := mul_le_mul_of_nonneg_left (le_trans (not_lt.1 h) hHex) (sq_nonneg (F.sig j))
      linarith
    exact (((hPr j hj).1 (A.c.cell j x₀)).1 F.dl _ (Or.inl rfl)
      (fun x hx => hcutq j _ v x hx)).2 hb
  have hsum_tiles : ∀ (𝒯 : Finset (Tl k)) (f : Site L → ℝ),
      ∑ x ∈ Finset.univ.filter (fun x => ∃ a ∈ 𝒯, InTile L k a x), f x =
        ∑ a ∈ 𝒯, ∑ x ∈ Finset.univ.filter (InTile L k a), f x := by
    intro 𝒯 f
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      exact hab (resid_tile_unique (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2)
  unfold Residuals
  refine ⟨?_, fun 𝒯 h𝒯 => ?_, fun 𝒯 h𝒯 => ⟨fun j hj x hx z hz => ?_, ?_⟩, fun Z hZ => ?_⟩
  · -- the identity
    set X : (Fin n → Site L → ℝ) → Site L → ℝ := fun G =>
      gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G) with hX
    have hXsum : ∀ (G : Fin n → Site L → ℝ) (x : Site L),
        X G x = ∑ j ∈ Finset.range (F.N + 1), Real.sqrt (F.var j) * F.stEnd j G x := by
      intro G x
      have h1 : ∀ j ∈ Finset.range (F.N + 1), Real.sqrt (F.var j) * F.stEnd j G x =
          ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
            Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * G i x else 0 := by
        intro j hj
        have h2 := Real.sqrt_pos.2 (hvar j (by have := Finset.mem_range.1 hj; omega))
        unfold Fr.stEnd
        rw [mul_div_cancel₀ _ h2.ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (resid_partition F hmono i _ F.N).symm
    have hdiff : ∀ x, ∑ j ∈ Finset.range (F.N + 1), F.sig j * A.dv F nat ω j x =
        F.m.im * (X (nat ω) x - X (A.G ω) x) := by
      intro x
      rw [hXsum, hXsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Fr.sig Asg.dv
      ring
    have hsymm : ∀ j ≤ F.N, ∀ x, (A.c.Φ j ω (A.c.cell j x)).IsSymm := fun j _ x => by
      rw [hA.phi ω j x]
      exact (install_block _ _ _ hdl0 _ _ 0).1.1
    have hE : ∀ j ∈ Finset.range (F.N + 1), stageCorrE' A.c j ω =
        ∑ q ∈ Finset.univ.image (A.c.cell j),
          install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q) := by
      intro j hj
      unfold stageCorrE'
      refine Finset.sum_congr (by congr) fun q hq => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
      have h := hsymm j (by have := Finset.mem_range.1 hj; omega) x
      rw [h.eq, ← two_smul ℝ (A.c.Φ j ω (A.c.cell j x)), smul_smul]
      norm_num
    have hdiag : ∀ j (x z : Site L), ∑ q ∈ Finset.univ.image (A.c.cell j),
        diagonal (cut (A.c.cell j) q fun x => F.sig j * A.dv F nat ω j x) x z =
        diagonal (fun x => F.sig j * A.dv F nat ω j x) x z := by
      intro j x z
      by_cases hxz : x = z
      · subst hxz
        simp only [diagonal_apply_eq]
        unfold cut
        rw [Finset.sum_ite_eq]
        exact ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      · simp [diagonal_apply_ne _ hxz]
    have hkey : ∀ x z, (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (A.c.cell j),
        A.res F nat ω j q) x z =
        diagonal (fun x => F.m.im * (X (nat ω) x - X (A.G ω) x)) x z -
          (∑ j ∈ Finset.range (F.N + 1), stageCorrE' A.c j ω) x z := by
      intro x z
      have h1 : ∀ j ∈ Finset.range (F.N + 1),
          (∑ q ∈ Finset.univ.image (A.c.cell j), A.res F nat ω j q) x z =
          diagonal (fun x => F.sig j * A.dv F nat ω j x) x z - stageCorrE' A.c j ω x z := by
        intro j hj
        rw [hE j hj, Matrix.sum_apply, Matrix.sum_apply, ← hdiag j x z,
          ← Finset.sum_sub_distrib]
        rfl
      rw [Matrix.sum_apply, Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Matrix.sum_apply]
      congr 1
      by_cases hxz : x = z
      · subst hxz
        simp only [diagonal_apply_eq]
        exact hdiff x
      · simp [diagonal_apply_ne _ hxz]
    ext x z
    have hmap : (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (A.c.cell j),
        A.res F nat ω j q).map Complex.ofReal x z =
        ((diagonal (fun x => F.m.im * (X (nat ω) x - X (A.G ω) x)) x z -
          (∑ j ∈ Finset.range (F.N + 1), stageCorrE' A.c j ω) x z : ℝ) : ℂ) := by
      rw [map_apply, hkey]
    have hY : (F.m.im : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
    rw [Matrix.smul_apply, hmap]
    unfold natMat Asg.host refMat stageBase' stageBaseE
    change _ = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, respHam', Matrix.add_apply, map_apply,
      smul_eq_mul]
    have hd : ∀ G : Fin n → Site L → ℝ, diagonal (fun x => ((gridX F.g (1 / F.𝔪) (F.k F.N)
        (ptOf G) x : ℝ) : ℂ)) x z = ((diagonal (X G) x z : ℝ) : ℂ) := fun G => by
      by_cases hxz : x = z
      · subst hxz; simp [hX]
      · simp [diagonal_apply_ne _ hxz]
    have hd2 : diagonal (fun x => F.m.im * (X (nat ω) x - X (A.G ω) x)) x z =
        F.m.im * (diagonal (X (nat ω)) x z - diagonal (X (A.G ω)) x z) := by
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [diagonal_apply_ne _ hxz]
    rw [hd, hd, hd2]
    push_cast
    field_simp
    ring
  · -- ranks on unmarked tiles
    intro rk
    have hper : ∀ j ∈ Finset.range (F.N + 1), ∀ a ∈ 𝒯, ∀ (c : ℝ), 0 ≤ c →
        (∀ x₀, InTile L k a x₀ → Hact < tcost L k (A.dv F nat ω j) a →
          ((A.res F nat ω j (A.c.cell j x₀)).rank : ℝ) ≤
          c * ((∑ x, cut (A.c.cell j) (A.c.cell j x₀)
            (fun z => F.sig j * A.dv F nat ω j z) x ^ 2) / F.sig j ^ 2)) →
        ∑ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
          ((A.res F nat ω j q).rank : ℝ) ≤
          c * if Hact < tcost L k (A.dv F nat ω j) a then
            tcost L k (A.dv F nat ω j) a else 0 := by
      intro j hj a _ c hc h
      have hjN : j ≤ F.N := by have := Finset.mem_range.1 hj; omega
      have hσ := hsig j hjN
      split_ifs with hlt
      swap
      · rw [mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun q hq => ?_)
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hq
        rw [hzero j hjN a x₀ (Finset.mem_filter.1 hx₀).2 hlt, rank_zero, Nat.cast_zero]
      set v := fun z => F.sig j * A.dv F nat ω j z with hv
      have hpart : ∑ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
          ∑ x, cut (A.c.cell j) q v x ^ 2 =
          F.sig j ^ 2 * tcost L k (A.dv F nat ω j) a := by
        have h1 : ∀ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
            ∑ x, cut (A.c.cell j) q v x ^ 2 =
            ∑ x ∈ Finset.univ.filter (InTile L k a),
              if A.c.cell j x = q then v x ^ 2 else 0 := by
          intro q hq
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hq
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : A.c.cell j x = A.c.cell j x₀
          · have h2 : InTile L k a x :=
              htile j x₀ x a hx.symm (Finset.mem_filter.1 hx₀).2
            unfold cut
            simp only [hx, h2, ite_true]
          · unfold cut
            simp [hx]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, htcost, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ hx), hv]
        ring
      calc ∑ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
            ((A.res F nat ω j q).rank : ℝ)
          ≤ ∑ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
            c * ((∑ x, cut (A.c.cell j) q v x ^ 2) / F.sig j ^ 2) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hq
            exact h x₀ (Finset.mem_filter.1 hx₀).2 hlt
        _ = c * tcost L k (A.dv F nat ω j) a := by
            rw [← Finset.mul_sum, ← Finset.sum_div, hpart,
              mul_div_cancel_left₀ _ (pow_pos hσ 2).ne']
    have hsplit : ∀ j, ∑ q ∈ (Finset.univ.filter fun x => ∃ a ∈ 𝒯, InTile L k a x).image
          (A.c.cell j), ((A.res F nat ω j q).rank : ℝ) =
        ∑ a ∈ 𝒯, ∑ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
          ((A.res F nat ω j q).rank : ℝ) := by
      intro j
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
          exact ⟨a, ha, x, hx, rfl⟩
        · rintro ⟨a, ha, x, hx, rfl⟩
          exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq hq'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hq'
        have h1 := htile j x y a hxy.symm (Finset.mem_filter.1 hx).2
        exact hab (resid_tile_unique h1 (Finset.mem_filter.1 hy).2)
    have htotal : ∀ c : ℝ, 0 ≤ c → (∀ j ∈ Finset.range (F.N + 1), ∀ a ∈ 𝒯, ∀ x₀,
        InTile L k a x₀ → Hact < tcost L k (A.dv F nat ω j) a →
          ((A.res F nat ω j (A.c.cell j x₀)).rank : ℝ) ≤
          c * ((∑ x, cut (A.c.cell j) (A.c.cell j x₀)
            (fun z => F.sig j * A.dv F nat ω j z) x ^ 2) / F.sig j ^ 2)) →
        rk ≤ c * ∑ a ∈ 𝒯, A.tc F nat Hact ω a := by
      intro c hc h
      have h1 : rk = ∑ j ∈ Finset.range (F.N + 1), ∑ a ∈ 𝒯,
          ∑ q ∈ (Finset.univ.filter (InTile L k a)).image (A.c.cell j),
            ((A.res F nat ω j q).rank : ℝ) :=
        Finset.sum_congr rfl fun j _ => hsplit j
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← htc_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => hper j hj a ha c hc (h j hj a ha)
    have hnb : ∀ j, ∀ a ∈ 𝒯, ∀ x₀, InTile L k a x₀ → ¬ A.big F nat Hact mk ω j x₀ :=
      fun j a ha x₀ hx₀ hb =>
        Finset.disjoint_left.1 h𝒯 ha ((hbig j x₀ a hx₀).1 hb).1
    refine ⟨htotal pu hpu fun j hj a ha x₀ hx₀ _ => ?_, fun hmax => htotal pr hpr
      fun j hj a ha x₀ hx₀ hlt => ?_⟩
    · have hjN : j ≤ F.N := by have := Finset.mem_range.1 hj; omega
      rw [hsmall j x₀ (hnb j a ha x₀ hx₀)]
      exact hFP j hjN _ F.dl _ (Or.inl rfl) fun x hx => hcutq j _ _ x hx
    · have hjN : j ≤ F.N := by have := Finset.mem_range.1 hj; omega
      have hσ := hsig j hjN
      rw [hsmall j x₀ (hnb j a ha x₀ hx₀)]
      refine (((hPr j hjN).1 _).1 F.dl _ (Or.inl rfl) fun x hx => hcutq j _ _ x hx).1 ?_
      refine le_trans ?_ (hmax a ha j hjN hlt)
      rw [div_le_iff₀ (pow_pos hσ 2)]
      refine (hcutsum j _ a x₀ hx₀ rfl _).trans_eq ?_
      rw [htcost, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
  · -- marked tiles are diagonal
    obtain ⟨a, ha, hax⟩ := hx
    by_cases hb : A.big F nat Hact mk ω j x
    · rw [hlarge j hj x hb, diagonal_apply_ne _ (Ne.symm hz)]
    · have hlt : ¬ Hact < tcost L k (A.dv F nat ω j) a := fun h =>
        hb ((hbig j x a hax).2 ⟨h𝒯 ha, h⟩)
      rw [hzero j hj a x hax hlt, Matrix.zero_apply]
  · -- the `ℓ¹` norm on marked tiles
    have hper : ∀ j ∈ Finset.range (F.N + 1), ∀ a ∈ 𝒯,
        ∑ x ∈ Finset.univ.filter (InTile L k a), |A.res F nat ω j (A.c.cell j x) x x| ≤
        F.K ^ (0.02 : ℝ) * F.𝔟 ^ bjExp * if Hact < tcost L k (A.dv F nat ω j) a then
          tcost L k (A.dv F nat ω j) a else 0 := by
      intro j hj a ha
      have hjN : j ≤ F.N := by have := Finset.mem_range.1 hj; omega
      split_ifs with hlt
      swap
      · rw [mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_)
        rw [hzero j hjN a x (Finset.mem_filter.1 hx).2 hlt, Matrix.zero_apply, abs_zero]
      set v := fun z => F.sig j * A.dv F nat ω j z with hv
      have h1 : ∀ x ∈ Finset.univ.filter (InTile L k a),
          |A.res F nat ω j (A.c.cell j x) x x| = |v x - clip (F.clp j) v x| := by
        intro x hx
        have hax := (Finset.mem_filter.1 hx).2
        rw [hlarge j hjN x ((hbig j x a hax).2 ⟨h𝒯 ha, hlt⟩), diagonal_apply_eq]
        have h2 : cut (A.c.cell j) (A.c.cell j x) v x = v x := ite_eq_left rfl
        have h3 : clip (F.clp j) (cut (A.c.cell j) (A.c.cell j x) v) x = clip (F.clp j) v x := by
          unfold clip
          rw [h2]
        rw [← hv, h2, h3]
      rw [Finset.sum_congr rfl h1, Finset.sum_subtype (p := InTile L k a)
        (Finset.univ.filter (InTile L k a)) (by simp)]
      refine (clip_l1 (F.clp j) (hclp j hjN) (fun x : {x // InTile L k a x} => v x.1)).trans ?_
      have h2 : ∑ x : {x // InTile L k a x}, v x.1 ^ 2 =
          F.sig j ^ 2 * tcost L k (A.dv F nat ω j) a := by
        rw [htcost, Finset.mul_sum, Finset.sum_subtype (p := InTile L k a)
          (Finset.univ.filter (InTile L k a)) (by simp)]
        exact Finset.sum_congr rfl fun x _ => by rw [hv]; ring
      have h3 : 0 ≤ tcost L k (A.dv F nat ω j) a := by
        rw [htcost]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h4 := mul_le_mul_of_nonneg_right (hOK.2.2.2.2.2.2.2 j hjN) h3
      rw [h2, div_le_iff₀ (hclp j hjN)]
      refine h4.trans_eq ?_
      have h5 : F.K ^ (0.02 : ℝ) * F.K ^ (-(0.02 : ℝ)) = 1 := by
        rw [← Real.rpow_add hK0, add_neg_cancel, Real.rpow_zero]
      unfold Fr.clp
      linear_combination (-(F.𝔟 ^ bjExp * F.bet j * tcost L k (A.dv F nat ω j) a)) * h5
    rw [Finset.sum_congr rfl fun j _ => hsum_tiles 𝒯
      (fun x => |A.res F nat ω j (A.c.cell j x) x x|), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← htc_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => hper j hj a ha
  · -- partial restorations
    intro R
    have hRe : ∀ x z, R x z = A.host Yo F ω x z +
        ((Yo / F.m.im : ℝ) : ℂ) * ((∑ p ∈ Z, A.res F nat ω p.1 p.2 x z : ℝ) : ℂ) := fun x z => by
      change (A.host Yo F ω + ((Yo / F.m.im : ℝ) : ℂ) •
        (∑ p ∈ Z, A.res F nat ω p.1 p.2).map Complex.ofReal) x z = _
      rw [Matrix.add_apply, Matrix.smul_apply, map_apply, Matrix.sum_apply, smul_eq_mul]
    have hM33 : M ^ 33 ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
    refine ⟨fun x z h => ?_, fun x => ?_⟩
    · have h0 : ∑ p ∈ Z, A.res F nat ω p.1 p.2 x z = 0 := by
        refine Finset.sum_eq_zero fun p hp => not_not.1 fun h0 => ?_
        have h1 := resid_res_supp h0
        have h2 := hdiam p.1 (hZ p hp) x z (h1.1.trans h1.2.symm)
        linarith
      rw [hRe, hrange x z h, h0]
      simp
    · set f : ℕ × κ → ℝ := fun p => ∑ z, |A.res F nat ω p.1 p.2 x z| with hf
      set G := max acap 0 + 5 with hG
      have hG0 : 5 ≤ G := by have := le_max_right acap 0; linarith
      have hM36 : M ≤ M ^ 36 := le_self_pow₀ hM1 (by norm_num)
      have hfj : ∀ j ∈ Finset.range (F.N + 1), f (j, A.c.cell j x) ≤ G * M ^ 36 := by
        intro j hj
        have hjN : j ≤ F.N := by have := Finset.mem_range.1 hj; omega
        obtain ⟨a, ha⟩ := resid_exists_tile hk x
        by_cases hlt : Hact < tcost L k (A.dv F nat ω j) a
        swap
        · have h0 : f (j, A.c.cell j x) = 0 := by
            refine Finset.sum_eq_zero fun z _ => ?_
            change |A.res F nat ω j (A.c.cell j x) x z| = 0
            rw [hzero j hjN a x ha hlt, Matrix.zero_apply, abs_zero]
          rw [h0]
          exact mul_nonneg (by linarith) (pow_nonneg hM0 _)
        set q := A.c.cell j x with hq
        set E := install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q) with hEd
        have hEop : SymOpLe E (M ^ 3) := hB j hjN q
        have hv : |F.sig j * A.dv F nat ω j x| ≤ (max acap 0 + 1) * M := by
          have h1 : A.dv F nat ω j x ^ 2 ≤ tcost L k (A.dv F nat ω j) a := by
            rw [htcost]
            exact Finset.single_le_sum (fun i _ => sq_nonneg (A.dv F nat ω j i))
              (Finset.mem_filter.2 ⟨Finset.mem_univ x, ha⟩)
          have h2 := (tcost_le_tc A F nat hH0 ω a hjN hlt).trans (htc a)
          have h3 : F.sig j ^ 2 ≤ F.m.im ^ 2 * (1 / F.𝔪) := by
            unfold Fr.sig
            rw [mul_pow, Real.sq_sqrt (hvar j hjN).le]
            exact mul_le_mul_of_nonneg_left (resid_var_le F h𝔪0 j) (sq_nonneg _)
          have h4 : (F.sig j * A.dv F nat ω j x) ^ 2 ≤ max acap 0 * M := by
            rw [mul_pow]
            have h5 : A.dv F nat ω j x ^ 2 ≤ max acap 0 * F.K :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le)
            have h6 := mul_le_mul h3 h5 (sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (one_div_pos.2 h𝔪0).le)
            have h7 : F.m.im ^ 2 * (1 / F.𝔪) * (max acap 0 * F.K) = max acap 0 * F.m.im := by
              have := h𝔪0.ne'
              have := hY0.ne'
              unfold Fr.K
              field_simp
            exact h6.trans (h7.trans_le (mul_le_mul_of_nonneg_left hYM (le_max_right _ _)))
          have h8 : 0 ≤ max acap 0 * M := mul_nonneg (le_max_right _ _) hM0
          refine abs_le_of_sq_le_sq (h4.trans ?_) (mul_nonneg
            (by have := le_max_right acap 0; linarith) hM0)
          have h9 : max acap 0 * M ≤ (max acap 0 + 1) * M := by nlinarith
          have h10 : 1 ≤ (max acap 0 + 1) * M :=
            one_le_mul_of_one_le_of_one_le (by have := le_max_right acap 0; linarith) hM1
          nlinarith [mul_le_mul h9 h10 zero_le_one (h8.trans h9)]
        have hrowE : ∑ z, |E x z| ≤ 4 * M ^ 36 := by
          set s := Finset.univ.filter fun z => A.c.cell j z = q with hs
          have h1 : ∑ z, |E x z| = ∑ z ∈ s, |E x z| := by
            refine (Finset.sum_subset (Finset.subset_univ s) fun z _ hz => ?_).symm
            have h0 : E x z = 0 := by
              rw [hEd, resid_cellBlock_eq,
                resid_install_conj _ (resid_emb_isometry Subtype.val_injective)]
              refine resid_emb_zero _ (Or.inr fun i h => hz ?_)
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ i.2⟩
            rw [h0, abs_zero]
          have h2 : ∑ z, E x z ^ 2 ≤ (M ^ 3) ^ 2 := by
            have h3 := hEop.2 (Pi.single x 1)
            have h4 : ∑ y, (Pi.single x (1 : ℝ) : Site L → ℝ) y ^ 2 = 1 := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy
                simp [hy]
              · simp
            rw [h4, mul_one] at h3
            refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h3
            rw [mulVec_single_one, col_apply, hEop.1.apply x z]
          have hcard : (s.card : ℝ) ≤ (4 * M ^ 33) ^ 2 := by
            have h3 : s ⊆ Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ M ^ 33 := by
              intro z hz
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hdiam j hjN x z ?_⟩
              exact ((Finset.mem_filter.1 hz).2).symm
            have h4 := resid_card_ball (l := L) x (pow_nonneg hM0 33)
            refine le_trans (by exact_mod_cast Finset.card_le_card h3) (h4.trans ?_)
            have h5 : (1 : ℝ) ≤ M ^ 33 := one_le_pow₀ hM1
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            linarith
          have h6 : (∑ z ∈ s, |E x z|) ^ 2 ≤ (4 * M ^ 36) ^ 2 := by
            refine sq_sum_le_card_mul_sum_sq.trans ?_
            have h7 : ∑ z ∈ s, |E x z| ^ 2 ≤ (M ^ 3) ^ 2 := by
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                fun _ _ _ => sq_nonneg _) ?_
              simpa only [sq_abs] using h2
            refine le_trans (mul_le_mul hcard h7 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (sq_nonneg _)) (le_of_eq ?_)
            ring
          rw [h1]
          exact le_of_abs_le (abs_le_of_sq_le_sq h6 (by positivity))
        have hsum : f (j, q) ≤ |F.sig j * A.dv F nat ω j x| + ∑ z, |E x z| := by
          have h1 : ∀ z, |A.res F nat ω j q x z| ≤
              (if x = z then |F.sig j * A.dv F nat ω j x| else 0) + |E x z| := by
            intro z
            unfold Asg.res
            rw [Matrix.sub_apply, ← hEd]
            refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
            rw [diagonal_apply]
            split_ifs with hxz
            · have h2 : cut (A.c.cell j) q (fun z => F.sig j * A.dv F nat ω j z) x =
                  F.sig j * A.dv F nat ω j x := ite_eq_left hq.symm
              rw [h2]
            · rw [abs_zero]
          refine le_trans (Finset.sum_le_sum fun z _ => h1 z) (le_of_eq ?_)
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp
        refine hsum.trans ((add_le_add hv hrowE).trans ?_)
        have h1 : (max acap 0 + 1) * M ≤ (max acap 0 + 1) * M ^ 36 :=
          mul_le_mul_of_nonneg_left hM36 (by have := le_max_right acap 0; linarith)
        rw [hG]
        linarith
      have hfZ : ∑ p ∈ Z, f p ≤ ∑ j ∈ Finset.range (F.N + 1), f (j, A.c.cell j x) := by
        have hf0 : ∀ p, 0 ≤ f p := fun p => Finset.sum_nonneg fun _ _ => abs_nonneg _
        rw [← Finset.sum_filter_ne_zero Z]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (t := (Finset.range (F.N + 1)).image fun j => (j, A.c.cell j x)) (fun p hp => ?_)
          fun p _ _ => hf0 p) (Finset.sum_image_le_of_nonneg fun p _ => hf0 p)
        obtain ⟨hpZ, hp0⟩ := Finset.mem_filter.1 hp
        obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0
        have h1 := resid_res_supp (abs_ne_zero.1 hz)
        refine Finset.mem_image.2 ⟨p.1, Finset.mem_range.2 (by have := hZ p hpZ; omega), ?_⟩
        rw [h1.1]
      have htot : ∑ p ∈ Z, f p ≤ 2 * G * M ^ 37 := by
        refine hfZ.trans ((Finset.sum_le_sum hfj).trans ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h1 : ((F.N + 1 : ℕ) : ℝ) ≤ 2 * M := by
          push_cast
          linarith
        refine le_trans (mul_le_mul_of_nonneg_right h1
          (mul_nonneg (by linarith) (pow_nonneg hM0 _))) (le_of_eq ?_)
        ring
      have hratio : |Yo / F.m.im| ≤ 1 + 1 / cY := by
        have h1 : F.𝔪 ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
        have h2 : |Yo| ≤ F.m.im + 1 := by
          have h3 := abs_sub_abs_le_abs_sub Yo F.m.im
          rw [abs_of_pos hY0] at h3
          linarith
        rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0]
        have h4 : 1 ≤ 1 / cY * F.m.im := by
          rw [one_div_mul_eq_div, le_div_iff₀ hcY]
          linarith
        nlinarith
      have hfinal : (1 + 1 / cY) * (2 * G * M ^ 37) ≤ M ^ 100 := by
        have h1 : 2 * (1 + 1 / cY) * G ≤ M := le_trans (le_max_right _ _) hM
        have h2 : M ≤ M ^ 63 := le_self_pow₀ hM1 (by norm_num)
        calc (1 + 1 / cY) * (2 * G * M ^ 37) = 2 * (1 + 1 / cY) * G * M ^ 37 := by ring
          _ ≤ M ^ 63 * M ^ 37 := mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg hM0 _)
          _ = M ^ 100 := by rw [← pow_add]
      have hnorm : ∀ z, ‖R x z‖ ≤ ‖A.host Yo F ω x z‖ +
          |Yo / F.m.im| * ∑ p ∈ Z, |A.res F nat ω p.1 p.2 x z| := by
        intro z
        rw [hRe]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      refine le_trans (Finset.sum_le_sum fun z _ => hnorm z) ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, two_mul]
      refine add_le_add (hrow x) (le_trans ?_ hfinal)
      exact mul_le_mul hratio htot (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

end Anderson2D.Assign
