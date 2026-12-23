module

public import Anderson2D.Inner.Eligible
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.Run
public import Anderson2D.Inner.Witness
public import Anderson2D.ListTests.OfFail

/-!
# The buffer of an ordinary test

The premise (25.10) [low:A:10] of the ordinary list step at every eligible component.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Inner

/-! ### Powers of `D` and of `log M` -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem ord_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `A (log M)^n ≤ M^a` eventually, for `a > 0`. -/
private theorem ord_log_le (A : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, A * Real.log M ^ n ≤ M ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).def
    (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hl : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hM
  have h2 : A * Real.log M ^ n ≤ (|A| + 1) * Real.log M ^ n :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (pow_nonneg hl _)
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ |A| + 1)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3

/-- `M^{1/2} ≤ T` and `A log M ≤ √T` eventually. -/
private theorem ord_time (A : ℝ) : ∀ᶠ M in atTop, A * Real.log M ≤ √(lastTime M) ∧
    1 ≤ lastTime M ∧ √M ≤ lastTime M := by
  filter_upwards [ord_log_le A 1 (a := 1 / 4) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with M hA h1
  have hM0 : 0 < M := by linarith
  rw [pow_one] at hA
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [ord_dPow hM0.le]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have h2 : √M ≤ lastTime M := by
    rw [hT, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine ⟨hA.trans ?_, (Real.one_le_sqrt.2 h1).trans h2, h2⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow]
  norm_num

/-- The sizes of `M`, `log M`, of the block and of the list step. -/
private theorem ord_sizes : ∀ᶠ M in atTop, 32 ≤ M ∧ 3 ≤ Real.log M ∧ 2 ≤ listBlock M ∧
    ∀ η, 0 ≤ η → η ≤ M⁻¹ → stepM M η ≤ listStep M := by
  filter_upwards [eventually_ge_atTop (32 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 135 / 100000 / 10000 by norm_num)).eventually_ge_atTop 2]
    with M hM hΛ hD
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hHb : 2 ≤ listBlock M := by
    unfold listBlock
    rw [ord_dPow hM0.le]
    exact Nat.le_floor (by exact_mod_cast hD)
  refine ⟨hM, hΛ, hHb, fun η h0 h1 => ?_⟩
  obtain ⟨hm1, hm2⟩ := Regrade.massM_bounds hM1 h0 h1
  have hm0 : 0 < Regrade.massM M η := by linarith
  exact Nat.floor_le_floor
    (mul_le_mul_of_nonneg_left (Real.log_le_log hm0 hm2) (Nat.cast_nonneg _))

/-- The excess variance is at most `1/M` at the volumes of §33. -/
private theorem ord_excess : ∀ᶠ M in atTop, ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
    0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹ := by
  filter_upwards [excessVar_le_rpow 1 (b := 1) one_pos, ord_time 1, eventually_gt_atTop (1 : ℝ)]
    with M h1 hT hM o hp
  have hM0 : 0 < M := by linarith
  have h2 := h1 .transmission trivial
  rw [Real.rpow_neg_one] at h2
  cases o with
  | transmission => exact ⟨(Real.exp_pos _).le, h2⟩
  | spectral b E =>
    set L := hostSide (.spectral b E) M with hL
    have hL1 : 1 ≤ L := (hostSide_props (.spectral b E) hM0).1
    have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      positivity
    have he : excessVar (.spectral b E) M = ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := by
      unfold excessVar hostVol
      push_cast
      rfl
    rw [he]
    refine ⟨Real.rpow_nonneg hL0.le _, ?_⟩
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_log (inv_pos.2 hM0), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    unfold pVol at hp
    have h3 : √(lastTime M) ≤ lastTime M := by
      rw [Real.sqrt_le_left (by linarith [hT.2.1])]
      nlinarith [hT.2.1]
    linarith [hT.1, hT.2.1]

/-! ### The thresholds -/

/-- The lengths of the chains increase with the level. -/
private theorem ord_listLen_mono {ε C₁ Rs M : ℝ} (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hRs : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) {i j : ℕ} (hij : i ≤ j) :
    listLen ε C₁ Rs M i ≤ listLen ε C₁ Rs M j := by
  unfold listLen listCount levelTime
  refine Nat.mul_le_mul_right _ (Nat.floor_mono ?_)
  have h := pow_le_pow_right₀ hRs (Nat.sub_le_sub_right hij 1)
  have h0 : 0 ≤ C₁ * Real.log M := mul_nonneg hC₁ hM
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h0) hε
  linarith

/-- The level times increase. -/
private theorem ord_level {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs) (hM : 0 ≤ Real.log M)
    {i j : ℕ} (hij : i ≤ j) : levelTime C₁ Rs M i ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hij 1))
    (mul_nonneg hC hM)

/-- Every level time is at least `C₁ log M`. -/
private theorem ord_level_ge {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) (j : ℕ) : C₁ * Real.log M ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact le_mul_of_one_le_right (mul_nonneg hC hM) (one_le_pow₀ hR)

/-- `M^c ≤ e^T` when `c log M ≤ T`. -/
private theorem ord_exp_log {M : ℝ} (hM : 0 < M) {c T : ℝ} (h : c * Real.log M ≤ T) :
    M ^ c ≤ Real.exp T := by
  rw [Real.rpow_def_of_pos hM, mul_comm]
  exact Real.exp_le_exp.2 h

/-! ### Distances, squares and residual cells -/

/-- Two residues at cyclic distance zero are equal. -/
private theorem ord_cyc_eq_zero {L : ℕ} {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

/-- Two sites at distance zero are equal. -/
private theorem ord_dist_eq_zero {L : ℕ} {x y : Site L} (h : torusDist x y = 0) : x = y := by
  simp only [torusDist, Nat.max_eq_zero_iff] at h
  exact Prod.ext (ord_cyc_eq_zero h.1) (ord_cyc_eq_zero h.2)

/-- The forward square has at most `(2h + 2)²` sites. -/
private theorem ord_card_fwdSq (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    ((fwdSq h σ c).card : ℝ) ≤ (2 * h + 2) ^ 2 := by
  have h1 : (fwdSq h σ c).card ≤ (2 * h + 2) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Icc (0 : ℤ) (2 * h + 1) ×ˢ
      Finset.Icc (0 : ℤ) (2 * h + 1)) (fun x => (x.1 + x.2, x.1 - x.2)) ?_ ?_) (le_of_eq ?_)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      omega
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      ext <;> omega
    · have hc : (Finset.Icc (0 : ℤ) (2 * h + 1)).card = 2 * h + 2 := by
        rw [Int.card_Icc]; omega
      rw [Finset.card_product, hc, sq]
  exact_mod_cast h1

/-- A larger bound on the chains. -/
private theorem ord_chain_mono {w : ℤ × ℤ → ℝ} {n h : ℕ} {σ : ℤ} {root : ℤ × ℤ} {B B' : ℝ}
    (hB : B ≤ B') (hw : ChainLe w n h σ root B) : ChainLe w n h σ root B' :=
  fun m hm step hs => (hw m hm step hs).trans hB

/-- The field of a state has nonnegative imaginary part. -/
private theorem ord_root_im {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (x : Site l) : 0 ≤ (rootField' H0 E γ p x).im := by
  unfold rootField'
  split_ifs with h
  · obtain ⟨q, hq⟩ := (show ∃ ν q, _ from h).choose_spec
    exact (hq.1.2.2 x).le
  · simp

/-- The residual of one supertile lives on its cells. -/
private theorem ord_resid_cell {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
    {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}
    (hr : ResidOK D₂ M K tile C r) (A : TileIndex N₁ N₂) {x z : Site L}
    (h : x ∉ r.cells A ∨ z ∉ r.cells A) :
    (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hr A
  rw [Matrix.add_apply, h1 x z h, zero_add, rdiag, diagonal_apply]
  split_ifs with hx
  · subst hx
    rw [h2 x (h.elim id id), Complex.ofReal_zero]
  · rfl

/-! ### Edges near and far from a supertile -/

/-- Sites of two supertiles that are not adjacent at level `m` are at distance above `e^{10T_m}`. -/
private theorem ord_far {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (ω : h.Ω) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) {A B : TileIndex h.N₁ h.N₂} (hAB : A ≠ B)
    (hn : ¬ ((h.gd pr M ω).act m).Adj A B) {x z : Site h.L} (hx : h.tile x = A)
    (hz : h.tile z = B) : Real.exp (10 * tN h.R m) < torusDist x z := by
  have hM0 : 0 < M := by linarith
  have hG : ¬ (h.Ga m).Adj A B := fun hc => hn (Or.inl hc)
  rcases hm.lt_or_eq' with hm2 | rfl
  · refine lt_of_not_ge fun hc => hG ((hOK.edges m hm2 A B).2.2 ⟨hAB, x, z, hx, hz, hc⟩)
  · have h5 : 6 ≤ indexDist A B := by
      by_contra hc
      exact hG ((hOK.first A B).2.2 ⟨hAB, by omega⟩)
    have h6 := (hOK.tiles A B x z hx hz).1
    have hσ : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right (Real.rpow_nonneg hM0.le _) (one_le_pow₀ hlog)
    have hσ0 : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
    have h7 : (5 : ℝ) ≤ (indexDist A B : ℝ) - 1 := by
      have : (6 : ℝ) ≤ indexDist A B := by exact_mod_cast h5
      linarith
    have h8 : Real.exp (10 * tN h.R 1) = M ^ (10 * pr.C₁) := by
      rw [hOK.nodes.1 1 le_rfl hmJ, Real.rpow_def_of_pos hM0]
      congr 1
      simp [levelTime]
      ring
    have h9 : M ^ (10 * pr.C₁) ≤ M ^ (30 * pr.C₁) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h10 := mul_le_mul_of_nonneg_right h7 (hσ0.le.trans hσ)
    rw [h8]
    linarith

/-- Supertiles at index distance at most 5 are adjacent at every ordinary level. -/
private theorem ord_adj {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (ω : h.Ω) {m : ℕ}
    (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) {A B : TileIndex h.N₁ h.N₂} (hAB : A ≠ B)
    (h5 : indexDist A B ≤ 5) :
    ((h.gd pr M ω).act m).Adj A B := by
  have hM0 : 0 < M := by linarith
  refine Or.inl (show (h.Ga m).Adj A B from ?_)
  rcases hm.lt_or_eq' with hm2 | rfl
  · obtain ⟨x, hx⟩ := hOK.onto A
    obtain ⟨z, hz⟩ := hOK.onto B
    refine (hOK.edges m hm2 A B).2.2 ⟨hAB, x, z, hx, hz, ?_⟩
    have h6 := (hOK.tiles A B x z hx hz).2
    have hσ0 : 0 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hM0.le _) (sq_nonneg _)
    have h7 : 2 * ((indexDist A B : ℝ) + 1) ≤ 12 := by
      have : (indexDist A B : ℝ) ≤ 5 := by exact_mod_cast h5
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hσ0
    have h9 := mul_le_mul_of_nonneg_left h12 (Real.rpow_nonneg hM0.le (30 * pr.C₁))
    rw [← Real.rpow_add hM0] at h9
    have h10 : M ^ (30 * pr.C₁ + 2) ≤ M ^ (100 * pr.C₁) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h11 : M ^ (100 * pr.C₁) ≤ Real.exp (10 * tN h.R m) := by
      refine ord_exp_log hM0 ?_
      have h13 := ord_level (C₁ := pr.C₁) (Rs := pr.Rs) (M := M) (by linarith)
        (by linarith) (by linarith) (show 2 ≤ m from hm2)
      have h14 : levelTime pr.C₁ pr.Rs M 2 = pr.C₁ * Real.log M * pr.Rs := by simp [levelTime]
      have h15 := mul_le_mul_of_nonneg_left hRs
        (mul_nonneg (by linarith : (0 : ℝ) ≤ pr.C₁) (by linarith : (0 : ℝ) ≤ Real.log M))
      rw [hOK.nodes.1 m hm hmJ]
      linarith
    linarith
  · exact (hOK.first A B).2.2 ⟨hAB, h5⟩

/-- A supertile of positive cost within index distance 5 of an outstanding one is outstanding. -/
private theorem ord_mem_out {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (ω : h.Ω)
    (fail : ℕ → Finset (TileIndex h.N₁ h.N₂) → Prop) {x y : TileIndex h.N₁ h.N₂}
    (hy : 0 < (h.rs ω).B y) (h5 : indexDist x y ≤ 5) :
    ∀ j ≤ pr.J M, x ∈ (h.gd pr M ω).out fail j → y ∈ (h.gd pr M ω).out fail j := by
  intro j
  induction j with
  | zero => exact fun _ _ => ((h.gd pr M ω).graphs_mem_out_zero fail).2 hy
  | succ j ih =>
    intro hj hx
    rw [(h.gd pr M ω).graphs_mem_out_succ] at hx ⊢
    have hy' := ih (by omega) hx.1
    by_cases hxy : x = y
    · subst hxy
      exact hx
    have hadj := ord_adj h hOK hlog hM hC₁ hRs h12 ω (m := j + 1) (by omega) hj hxy h5
    rw [graphs_compOf_adj hx.1 hy' hadj]
    exact ⟨hy', hx.2⟩

/-! ### The native matrix at a return -/

section Run

/-- A sum over the outstanding set is the sum over the next one plus the sums over the light
components that pass. -/
private theorem ord_out_sum {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α]
    (D : GraphData α) (O : Finset α) (j : ℕ)
    (pass : Finset α → Prop) (a : α → M) :
    ∑ x ∈ O, a x = (∑ x ∈ run_out D O j pass, a x) +
      ∑ P, (by classical exact if run_elig D O j P ∧ pass P then ∑ x ∈ P, a x else 0) := by
  classical
  have h1 : O.filter (fun x => ¬ (¬ D.Light j (compOf (D.act j) O x) ∨
      ¬ pass (compOf (D.act j) O x))) = O.filter fun x => D.Light j (compOf (D.act j) O x) ∧
        pass (compOf (D.act j) O x) := Finset.filter_congr fun x _ => by tauto
  rw [← Finset.sum_filter_add_sum_filter_not O (fun x => ¬ D.Light j (compOf (D.act j) O x) ∨
    ¬ pass (compOf (D.act j) O x)) a, h1]
  refine congrArg₂ _ (Finset.sum_congr (by simp only [run_out]) fun _ _ => rfl) ?_
  rw [← Finset.sum_fiberwise _ (fun x => compOf (D.act j) O x)]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs with h
  · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, -⟩, rfl⟩
      exact graphs_self_mem _ hx
    · intro hx
      have e := graphs_eq_compOf h.1.1 hx
      exact ⟨⟨graphs_subset h.1.1 hx, by rw [e]; exact ⟨h.1.2, h.2⟩⟩, e⟩
  · refine Finset.sum_eq_zero fun x hx => absurd ?_ h
    simp only [Finset.mem_filter] at hx
    obtain ⟨⟨hx, h2, h3⟩, rfl⟩ := hx
    exact ⟨⟨graphs_mem_comps.2 ⟨x, hx, rfl⟩, h2⟩, h3⟩

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The accepted change at the end of leg `i < J` is the change of the light components of level
`i + 1` that pass: with the next outstanding set it makes up the last one. -/
private theorem ord_restored (R : LegRun L n Ωs) {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {τ : ℝ} {J : ℕ}
    (hC : CompOK R rs gd τ J) (ω : GridSpace (Site L) n Ωs) {i : ℕ} (hi : i < J) :
    (rs ω).Δ ((gd ω).out (failR R rs τ ω) i) =
      (rs ω).Δ ((gd ω).out (failR R rs τ ω) (i + 1)) + R.Δacc i ω := by
  classical
  obtain ⟨hnc, hc⟩ := hC.2.2 (i + 1) (by omega) hi
  simp only [Nat.add_sub_cancel] at hnc hc
  have h1 := ord_out_sum (gd ω) ((gd ω).out (failR R rs τ ω) i) (i + 1)
    (fun P => Tests R rs τ ω (i + 1) P) (fun A => (rs ω).lr A + rdiag ((rs ω).dg A))
  have h2 : run_out (gd ω) ((gd ω).out (failR R rs τ ω) i) (i + 1)
      (fun P => Tests R rs τ ω (i + 1) P) = (gd ω).out (failR R rs τ ω) (i + 1) := by
    ext x
    rw [GraphData.graphs_mem_out_succ]
    simp only [run_out, Finset.mem_filter]
    rfl
  rw [h2] at h1
  unfold Resid.Δ
  rw [h1]
  refine congrArg _ ?_
  unfold LegRun.Δacc
  rw [Finset.sum_filter, hnc, ← Fin.sum_univ_eq_sum_range (fun c => if R.acc i c ω then
    R.comp i c ω else 0), ← Equiv.sum_comp (Fintype.equivFin (Finset (TileIndex N₁ N₂)))]
  refine Finset.sum_congr rfl fun P _ => ?_
  obtain ⟨c1, c2, c3⟩ := hc P ω
  by_cases he : (gd ω).Elig (failR R rs τ ω) (i + 1) P
  · rw [ite_eq_left he] at c1 c2
    rw [c1, c2] at c3
    rw [c1]
    refine if_congr ?_ rfl rfl
    rw [c3]
    exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
  · rw [ite_eq_right he] at c1
    rw [c1, ite_self, ite_eq_right fun h => he h.1]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- While a run is alive its potential moves by the increments of the native diagonal. -/
private theorem ord_st_native (r : Run L n Ωs) (ω : GridSpace (Site L) n Ωs) (m : ℕ)
    (h : (r.st ω m).1 = true) (x : Site L) :
    (r.st ω m).2 x = r.z₀ ω x + (gridX r.g r.γ (r.k₀ + m) ω x - gridX r.g r.γ r.k₀ ω x) := by
  classical
  induction m with
  | zero => simp [Run.st, frozenSeq]
  | succ m ih =>
    have hs : r.st ω (m + 1) = if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
        (true, (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m))
        else (false, (r.st ω m).2) := by
      simp only [Run.st, frozenSeq]
      congr
    have hp : (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x := by
      by_contra hn
      rw [hs, ite_eq_right hn] at h
      exact absurd h (by simp)
    have hX : gridX r.g r.γ (r.k₀ + (m + 1)) ω x = gridX r.g r.γ (r.k₀ + m) ω x +
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * drawAt ω (r.k₀ + m) x := by
      by_cases hk : r.k₀ + m < n
      · have := congrFun (Grid.gridX_succ_sub r.g r.γ (r.k₀ + m) hk ω) x
        rw [Pi.sub_apply] at this
        rw [← this, ← add_assoc]
        ring
      · have hd : drawAt ω (r.k₀ + m) x = 0 := by simp [drawAt, hk]
        rw [hd, mul_zero, add_zero]
        unfold gridX
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [hs, ite_eq_left hp, hX]
    change (r.st ω m).2 x + _ * _ = _
    rw [ih hp.1]
    ring

/-- On a coherent run that reaches the return `j + 1 ≤ J` before the joint stop, the potential of
leg `j` there is the first start plus the increment of the native diagonal. -/
private theorem ord_reach_native (R : LegRun L n Ωs) (hR : R.OK) (ω : GridSpace (Site L) n Ωs)
    {j : ℕ} (hj : j < R.J) (hu : R.ret (j + 1) - R.ret 0 ≤ R.uStop ω) (x : Site L) :
    ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 x = (R.leg 0).z₀ ω x +
      (gridX (R.leg 0).g (R.leg 0).γ (R.ret (j + 1)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) := by
  obtain ⟨hret, hk, hc, -, -, hz⟩ := id hR
  have hs : ∀ i < R.J, R.ret (i + 1) - R.ret 0 ≤ R.uStop ω →
      ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 x = (R.leg i).z₀ ω x +
        (gridX (R.leg 0).g (R.leg 0).γ (R.ret (i + 1)) ω x -
          gridX (R.leg 0).g (R.leg 0).γ (R.ret i) ω x) := by
    intro i hi hu
    have hle : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
    have hal : ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).1 = true := by
      have h := jointRun_alive_of_uStop R hR ω (i + 1) (by omega) hu
      have h2 := (uniform_legIdx_ret R hret hi).2
      rw [Nat.add_sub_cancel' (hret.monotone (Nat.zero_le _))] at h2
      rw [h2] at h
      refine h i le_rfl (R.ret (i + 1)) hle ?_
      rw [ite_eq_right (lt_irrefl i), min_self]
    have hs := ord_st_native (R.leg i) ω _ hal x
    obtain ⟨-, hγ, -, hg, -⟩ := hc i
    rwa [hk, Nat.add_sub_cancel' hle, hγ, hg] at hs
  induction j with
  | zero => exact hs 0 hj hu
  | succ j ih =>
    have hle : R.ret (j + 1) ≤ R.ret (j + 1 + 1) := hret.monotone (Nat.le_succ _)
    rw [hs _ hj hu, hz, ih (by omega) (by omega)]
    ring

/-- The native matrix is affine in the potential. -/
private theorem ord_ctNative_add {Y : ℝ} (hY : Y ≠ 0) (u : ℝ) (v w : Site L → ℝ) :
    ctNative Y u (fun x => v x + w x / Y) = ctNative Y u v + diagonal fun x => ((w x : ℝ) : ℂ) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [ctNative, Sampling.torusHam, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.map_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast
    field_simp
    ring
  · simp

/-- On a coherent run with the tested components, a native matrix that is at the start the reference
plus the outstanding residuals is so at every return reached before the joint stop. -/
private theorem ord_native_id (R : LegRun L n Ωs) (hR : R.OK)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {τ : ℝ} {J : ℕ}
    (hC : CompOK R rs gd τ J) {Y u : ℝ} (hY : Y ≠ 0) (ω : GridSpace (Site L) n Ωs)
    (v₀ : Site L → ℝ) (h0 : ctNative Y u v₀ = respHam' ((R.leg 0).H0 ω) ((R.leg 0).z₀ ω) +
      (rs ω).Δ ((gd ω).out (failR R rs τ ω) 0)) {j : ℕ} (hj : j ≤ J)
    (hu : R.ret (j + 1) - R.ret 0 ≤ R.uStop ω) :
    ctNative Y u (fun x => v₀ x + (gridX (R.leg 0).g (R.leg 0).γ (R.ret (j + 1)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) / Y) =
      respHam' ((R.leg j).H0 ω) ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 +
        (rs ω).Δ ((gd ω).out (failR R rs τ ω) j) := by
  have hH : ∀ i ≤ J, (R.leg i).H0 ω + (rs ω).Δ ((gd ω).out (failR R rs τ ω) i) =
      (R.leg 0).H0 ω + (rs ω).Δ ((gd ω).out (failR R rs τ ω) 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega), ord_restored R hC ω (Nat.lt_of_succ_le hi), hR.2.2.2.2.1]
      abel
  have hZ := funext (ord_reach_native R hR ω (j := j) (by rw [hC.1]; omega) hu)
  rw [ord_ctNative_add hY, h0, hZ]
  unfold respHam'
  rw [add_right_comm _ _ ((rs ω).Δ _), add_right_comm _ _ ((rs ω).Δ _), hH j hj, add_assoc]
  congr 1
  rw [diagonal_add]
  congr 1
  funext x
  push_cast
  ring

end Run

/-! ### The premises of `BufferOK` -/

namespace CenHost

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- `𝔪 = (M⁻¹ + η_f)⁻¹` lies between `M/2` and `M`, and `K = 𝔪/Y > 0`. -/
private theorem ord_mass (ok : h.OK lo pr e M) (hM : 1 ≤ M) (hY : 0 < h.Y)
    (hη : ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
      0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹) :
    (0 ≤ excessVar h.o M ∧ excessVar h.o M ≤ M⁻¹) ∧ M / 2 ≤ h.mass M ∧ h.mass M ≤ M ∧
      0 < h.K M := by
  have h1 := hη h.o (by rw [← ok.side]; exact ok.vol.2)
  have h2 := Regrade.massM_bounds hM h1.1 h1.2
  have h3 : h.mass M = Regrade.massM M (excessVar h.o M) := rfl
  rw [← h3] at h2
  exact ⟨h1, h2.1, h2.2, div_pos (by linarith) hY⟩

/-- A site belongs to the buffer of a component iff it is near a residual cell. -/
private theorem ord_mem_nb {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} :
    x ∈ h.nb M ω S ↔ ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  unfold CenHost.nb
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- The supertiles of positive cost near a residual cell of an eligible component belong to it. -/
theorem nat_cost (ok : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (ω : h.Ω) {j : ℕ}
    (hj1 : 1 ≤ j) (hjJ : j ≤ pr.J M) {P : Finset (TileIndex h.N₁ h.N₂)}
    (hE : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) {x : Site h.L}
    (hx : x ∈ (h.rs ω).supp P) :
    ∑ A ∈ Finset.univ.filter (fun A => indexDist (h.tile x) A ≤ 1), (h.rs ω).B A ≤
      cenU (pr.τ / 200) pr.C₁ pr.Rs M j := by
  classical
  have hr := ok.resid ω
  obtain ⟨A₀, hA₀, hxA⟩ := Finset.mem_biUnion.1 hx
  have htx : h.tile x = A₀ := (hr A₀).2.2.1 x hxA
  rw [← Finset.sum_filter_ne_zero]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := P) (fun A hA => ?_)
    fun A _ _ => (hr A).1).trans hE.2.2
  rw [Finset.mem_filter, Finset.mem_filter, htx] at hA
  obtain ⟨⟨-, h1⟩, hBne⟩ := hA
  have hB : 0 < (h.rs ω).B A := lt_of_le_of_ne (hr A).1 (Ne.symm hBne)
  by_cases hA : A = A₀
  · exact hA ▸ hA₀
  have hA₀out := graphs_subset hE.1 hA₀
  have hAout := ord_mem_out h ok hlog hM hC₁ hRs h12 ω _ hB (by omega) (j - 1) (by omega)
    hA₀out
  have hadj := ord_adj h ok hlog hM hC₁ hRs h12 ω (m := j) hj1 hjJ (Ne.symm hA) (by omega)
  rw [← graphs_eq_compOf hE.1 hA₀, ← graphs_compOf_adj hA₀out hAout hadj]
  exact graphs_self_mem _ hAout

/-- The native rows near an eligible component of level `j`: its change alone restores them. -/
theorem nat_row (ok : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (hY : h.Y ≠ 0) {ω : h.Ω} {j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ pr.J M) (hr : h.Reach ω j)
    {P : Finset (TileIndex h.N₁ h.N₂)}
    (hE : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) {x z : Site h.L}
    (hx : x ∈ (h.rs ω).supp P) (hxz : (torusDist x z : ℝ) ≤ Real.exp (10 * tN h.R j)) :
    NativeRow (h.Href ω (j - 1) (h.R.ret j) + (h.rs ω).Δ P) h.Y
      (fun x => h.v ω (h.R.ret j) x - h.u) z := by
  classical
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  have hsub : P ⊆ h.out pr M ω (j - 1) := graphs_subset hE.1
  have hfar : ∀ A' ∈ h.out pr M ω (j - 1) \ P, z ∉ (h.rs ω).cells A' := by
    intro A' hA' hz
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.1 hA'
    have hne : A ≠ A' := fun h' => hn (h' ▸ hA)
    refine absurd hxz (not_le.2 (ord_far h ok hlog hM hC₁ ω hj1 hjJ hne (fun hadj => hn ?_)
      ((ok.resid ω A).2.2.1 x hxA) ((ok.resid ω A').2.2.1 z hz)))
    have h1 := graphs_compOf_adj (hsub hA) ho hadj
    rw [show compOf ((h.gd pr M ω).act j) (h.out pr M ω (j - 1)) A = P from
      graphs_eq_compOf hE.1 hA] at h1
    exact h1 ▸ graphs_self_mem _ ho
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hfar hsub ⊢
  have hid : ctNative h.Y h.u (h.v ω (h.R.ret (i + 1))) =
      h.Href ω i (h.R.ret (i + 1)) + (h.rs ω).Δ (h.out pr M ω i) :=
    ord_native_id h.R ok.coh ok.comp hY ω (h.v₀ ω) (ok.native ω) (by omega) hr
  intro z'
  have h2 := congrFun (congrFun hid z) z'
  have h3 : (h.rs ω).Δ (h.out pr M ω i) z z' = (h.rs ω).Δ P z z' := by
    unfold Resid.Δ
    rw [← Finset.sum_sdiff hsub, Matrix.add_apply, Matrix.sum_apply,
      Finset.sum_eq_zero fun A' hA' => ord_resid_cell (ok.resid ω) A' (Or.inl (hfar A' hA')),
      zero_add]
  rw [Matrix.add_apply] at h2 ⊢
  rw [← h3, ← h2]
  unfold ctNative Sampling.torusHam
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  have h4 : (((hopping h.L z z').re : ℝ) : ℂ) = hopping h.L z z' := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  rw [Complex.ofReal_add, h4]
  by_cases hzz : z = z'
  · subst hzz
    simp only [diagonal_apply_eq, Matrix.one_apply_eq, ite_true]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hzz, Matrix.one_apply_ne hzz, hzz, ite_false]
    push_cast
    ring

/-- The field term at `T_j`: `‖βν/Y‖ ≤ e^{−T_j/2}` on the cap `log‖ν‖ ≤ αT_j`, `α ≤ 1/2`. -/
theorem nat_field (ok : h.OK lo pr e M) (hY : 0 < h.Y) (hm : 1 ≤ h.mass M) (hα : pr.α ≤ 1 / 2)
    (ω : h.Ω) {j : ℕ} (hj1 : 1 ≤ j) (hT : 0 ≤ tN h.R j)
    (hcap : LogCapLe (h.R.datAt ω (j - 1) (h.R.ret j)) (pr.α * tN h.R j)) (x : Site h.L) :
    ‖((h.R.datAt ω (j - 1) (h.R.ret j)).β : ℂ) * (h.R.datAt ω (j - 1) (h.R.ret j)).ν x /
      (h.Y : ℂ)‖ ≤ Real.exp (-(tN h.R j / 2)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcap ⊢
  have hd : h.R.datAt ω i (h.R.ret (i + 1)) = stateData' ((h.R.leg i).H0 ω) 0 (1 / h.K M)
      (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) := by
    have h1 := (uniform_datAt_ret h.R ok.coh i ω).1
    rwa [ok.scale.1, ok.scale.2] at h1
  set d := h.R.datAt ω i (h.R.ret (i + 1)) with hdd
  set T := tN h.R (i + 1)
  have hν : ‖d.ν x‖ ≤ Real.exp (T / 2) := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    have h2 : 0 ≤ d.y x := by
      rw [hd]
      exact ord_root_im _ _ _ _ x
    have h3 : 0 ≤ 1 / d.y x := by positivity
    have h4 : Real.exp (pr.α * T) ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hdβ : d.β = 1 / h.K M * Real.exp (-T) := by rw [hd]; rfl
  have e1 : 1 / h.K M = h.Y / h.mass M := by unfold CenHost.K; rw [one_div_div]
  have hm0 : 0 < h.mass M := by linarith
  have hβ0 : 0 < d.β := by rw [hdβ, e1]; positivity
  have e2 : Real.exp (-T) * Real.exp (T / 2) = Real.exp (-(T / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
    Real.norm_of_nonneg hY.le, div_le_iff₀ hY, hdβ, e1]
  calc h.Y / h.mass M * Real.exp (-T) * ‖d.ν x‖
      ≤ h.Y / h.mass M * Real.exp (-T) * Real.exp (T / 2) := by gcongr
    _ = h.Y / h.mass M * Real.exp (-(T / 2)) := by rw [mul_assoc, e2]
    _ ≤ h.Y * Real.exp (-(T / 2)) := by
        gcongr
        exact div_le_self hY.le hm
    _ = _ := mul_comm _ _

end CenHost

/-- A constant added on a chain costs `4n(h+1)²` times it. -/
theorem nat_chain_add {f w : ℤ × ℤ → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hf : ∀ z, f z ≤ w z + c)
    {n h : ℕ} {σ : ℤ} {root : ℤ × ℤ} (hw : ChainLe w n h σ root B) :
    ChainLe f n h σ root (B + n * (4 * ((h : ℝ) + 1) ^ 2 * c)) := by
  intro m hm step hstep
  have h1 := hw m hm step hstep
  calc ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), f z
      ≤ ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), (w z + c) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun z _ => hf z
    _ = (∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), w z) +
          ∑ b, ((fwdSq h σ (chainPt root σ step b)).card : ℝ) * c := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ B + ∑ _b : Fin m, (4 * ((h : ℝ) + 1) ^ 2) * c := by
        gcongr with b
        refine (ord_card_fwdSq h σ _).trans (le_of_eq ?_)
        ring
    _ = B + m * (4 * ((h : ℝ) + 1) ^ 2 * c) := by simp
    _ ≤ _ := by gcongr

/-- The lengths: `20n_jh + 20h ≤ M²` at every ordinary level, uniformly in `η ≤ 1/M`. -/
theorem nat_len {ε C₁ R : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) (hR : 1 < R) : ∀ᶠ M in atTop,
    ∀ η, 0 ≤ η → η ≤ M⁻¹ → ∀ j ≤ cenJ C₁ R M,
      ((20 * listCount ε C₁ R M j * stepM M η + 20 * stepM M η : ℕ) : ℝ) ≤ M ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε * R / 10 + 1 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by rw [hc]; have : 0 < ε * R := by positivity
                         linarith
  filter_upwards [cen_schedule_eventually hε hC₁ hR, ord_sizes,
    ord_log_le (40 * c) 1 (by norm_num : (0 : ℝ) < 1 / 2)] with M hs hw hl η h0 h1 j hj
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := hs
  obtain ⟨hM32, hΛ, hH2, hst⟩ := hw
  have hst := hst η h0 h1
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  rw [pow_one] at hl
  have hH : 1 ≤ listBlock M := by omega
  have hn : (listCount ε C₁ R M j : ℝ) ≤ c * M := by
    have h2 : listCount ε C₁ R M j ≤ listLen ε C₁ R M (cenJ C₁ R M) :=
      (Nat.le_mul_of_pos_right _ hH).trans
        (ord_listLen_mono hε.le hC₁.le hR.le (by linarith) hj)
    have h3 : dPow M (-(1 / 100000)) ≤ 1 := by
      rw [ord_dPow hM0.le]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
    calc (listCount ε C₁ R M j : ℝ) ≤ listLen ε C₁ R M (cenJ C₁ R M) := by exact_mod_cast h2
      _ ≤ ε * R / 10 * M * dPow M (-(1 / 100000)) := hlen
      _ ≤ ε * R / 10 * M := mul_le_of_le_one_right (by positivity) h3
      _ ≤ c * M := by rw [hc]; linarith
  have hh : (stepM M η : ℝ) ≤ M ^ (1 / 4 : ℝ) * Real.log M := by
    have h2 : (listStep M : ℝ) ≤ listBlock M * Real.log M :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    have h3 : (listBlock M : ℝ) ≤ M ^ (1 / 4 : ℝ) := by
      refine (Nat.floor_le (by rw [ord_dPow hM0.le]; positivity)).trans ?_
      rw [ord_dPow hM0.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    exact (show (stepM M η : ℝ) ≤ listStep M by exact_mod_cast hst).trans
      (h2.trans (mul_le_mul_of_nonneg_right h3 (by linarith)))
  have hcM : 1 ≤ c * M := one_le_mul_of_one_le_of_one_le hc1 hM1
  push_cast
  calc (20 * listCount ε C₁ R M j * stepM M η + 20 * stepM M η : ℝ)
      = 20 * (listCount ε C₁ R M j + 1) * stepM M η := by ring
    _ ≤ 20 * (c * M + c * M) * (M ^ (1 / 4 : ℝ) * Real.log M) := by gcongr
    _ = M * M ^ (1 / 4 : ℝ) * (40 * c * Real.log M) := by ring
    _ ≤ M * M ^ (1 / 4 : ℝ) * M ^ (1 / 2 : ℝ) := by gcongr
    _ = M ^ (7 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one M]
        rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
        norm_num
    _ ≤ M ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    _ = M ^ 2 := Real.rpow_two M

/-- The conclusion at one history: `BufferOK` for every eligible component of every ordinary
level, with the `M²` neighbourhood of its support as buffer. -/
def CenHost.BufAll (h : CenHost) (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  ∀ j, 1 ≤ j → j ≤ pr.J M → h.Reach ω j →
    LogCapLe (h.R.datAt ω (j - 1) (h.R.ret j)) (pr.α * tN h.R j) → h.OrdGood pr M j ω →
    ∀ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P →
      let n := listCount (pr.τ / 200) pr.C₁ pr.Rs M j
      BufferOK (h.R.datAt ω (j - 1) (h.R.ret j)) (h.Href ω (j - 1) (h.R.ret j)) ((h.rs ω).Δ P)
        ((h.rs ω).supp P) (h.nb M ω P) h.Y (fun x => h.v ω (h.R.ret j) x - h.u) n (h.step M)
        (20 * n * h.step M + 20 * h.step M) 0

/-- The ranges of `τ, α, C₁, R` used here, with `M` chosen after all constants. -/
theorem nat_order {Q : CenPar → ℝ → ℝ → Prop}
    (hQ : ∀ pr : CenPar, 0 < pr.τ → pr.α ≤ 1 / 2 → 2 ≤ pr.C₁ → 10 ≤ pr.Rs → ∀ e : ℝ,
      ∀ᶠ M in atTop, Q pr e M) : InOrder Q := by
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  refine Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with C₁ hC
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with Rs hR
  exact Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => Eventually.of_forall
    fun H₃ e _ => Eventually.of_forall fun cv => Eventually.of_forall fun AF =>
    Eventually.of_forall fun N0 => hQ _ hτ hα.2 hC hR e

/-- The clause gives `BufferOK`, for low data that agree with `lo` in `c_q` only. -/
theorem nat_buffer_core (lo : LowPar) (hlo : lo.OK) : InOrder fun pr e M => ∀ (h : CenHost)
    (lw : LowPar), lw.cq = lo.cq → h.OK lw pr e M → h.NatDiag pr M →
      ∀ ω ∈ h.warm, h.BufAll pr M ω := by
  have hcq : 0 < lo.cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine nat_order fun pr hτ hα hC₁ hRs e => ?_
  have hε : 0 < pr.τ / 200 := by positivity
  filter_upwards [ord_sizes, ord_excess, nat_len hε (by linarith : 0 < pr.C₁)
      (by linarith : 1 < pr.Rs),
    cen_diag_rows (B := 4) (δ := 9 / 10 ^ 6) hε (by linarith : 1 < pr.C₁)
      (by linarith : 1 < pr.Rs) (by norm_num) (by norm_num),
    ord_log_le 12 2 two_pos] with M hs hη hlen hrow h12 h lw hlw ok hN ω hω j hj1 hjJ hr
      hcap hO P hE n
  obtain ⟨hM32, hΛ, -, -⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hY : 0 < h.Y := by
    have h1 : lw.cq * Real.log M ≤ h.Y := ok.range.2.1
    rw [hlw] at h1
    have : 0 < lo.cq * Real.log M := by positivity
    linarith
  obtain ⟨hη', hm1, -, hK⟩ := CenHost.ord_mass ok hM1 hY hη
  have hlen' : ((20 * n * h.step M + 20 * h.step M : ℕ) : ℝ) ≤ M ^ 2 :=
    hlen _ hη'.1 hη'.2 j hjJ
  have hTj : tN h.R j = levelTime pr.C₁ pr.Rs M j := ok.nodes.1 j hj1 hjJ
  have hTΛ : pr.C₁ * Real.log M ≤ tN h.R j := by
    rw [hTj]
    exact ord_level_ge (by linarith) (by linarith) (by linarith) j
  have hT0 : 2 * Real.log M ≤ tN h.R j := le_trans (by gcongr) hTΛ
  refine ⟨fun x hx z hxz => ⟨?_, ?_⟩, fun root hroot σ hσ => ?_⟩
  · refine CenHost.ord_mem_nb.2 ⟨x, hx, ?_⟩
    rw [transferSquares_torusDist_comm]
    exact le_trans (by exact_mod_cast hxz) hlen'
  · refine CenHost.nat_row ok (by linarith) hM1 hC₁ hY.ne' hj1 hjJ hr hE hx ?_
    refine (le_trans (by exact_mod_cast hxz) hlen').trans ?_
    rw [← Real.rpow_two]
    exact ord_exp_log hM0 (by linarith)
  · obtain ⟨x, hx, hxr⟩ := hroot
    have hxe : x = toSite h.L root :=
      ord_dist_eq_zero (Nat.le_zero.1 hxr)
    subst hxe
    have hc := hN ω hω j hj1 hjJ root σ hσ
      (CenHost.nat_cost ok (by linarith) hM1 hC₁ hRs h12 ω hj1 hjJ hE hx)
    have hu : |h.u| ≤ 3 * Regrade.baseD M ^ (-(0.003 : ℝ)) := by
      have h1 : |h.u| ≤ 3 * dPow M (-(3 / 1000)) := ok.energy
      refine h1.trans (le_of_eq ?_)
      rw [ord_dPow hM0.le, Regrade.baseD, ← Real.rpow_mul hM0.le]
      norm_num
    have hb := CenHost.nat_field ok hY (by linarith) hα ω hj1 (by linarith) hcap
    set bZ := Real.exp (-(tN h.R j / 2)) with hbZ
    have hc0 : 0 ≤ M ^ (-(10 : ℝ)) + |h.u| + bZ := by positivity
    have hret : h.R.ret 0 ≤ h.R.ret j := ok.coh.1.monotone (Nat.zero_le _)
    refine ord_chain_mono ?_ (nat_chain_add (w := fun z => |h.v₀ ω (toSite h.L z)|) hc0
      (fun z => ?_) hc)
    · have h1 := (hrow _ h.u hη'.1 hη'.2 hu).1 j hj1 hjJ bZ (Real.exp_pos _).le (by rw [hbZ, hTj])
      have h2 : 4 * ((h.step M : ℝ) + 1) ^ 2 * (M ^ (-(10 : ℝ)) + |h.u| + bZ) ≤ 9 / 10 ^ 6 := by
        refine le_trans ?_ h1
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        have : 0 ≤ Real.log M * M ^ (-(0.4 : ℝ)) := by positivity
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
      change (n : ℝ) / 10 ^ 6 + n * _ ≤ (n : ℝ) / 10 ^ 5
      linarith
    · have h1 := norm_sub_le (((h.R.datAt ω (j - 1) (h.R.ret j)).β : ℂ) *
        (h.R.datAt ω (j - 1) (h.R.ret j)).ν (toSite h.L z) / (h.Y : ℂ))
        ((h.v ω (h.R.ret j) (toSite h.L z) - h.u : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := abs_sub (h.v ω (h.R.ret j) (toSite h.L z)) h.u
      have h3 := hO.2 _ hret le_rfl (toSite h.L z)
      have h4 := abs_sub_abs_le_abs_sub (h.v ω (h.R.ret j) (toSite h.L z))
        (h.v₀ ω (toSite h.L z))
      have h5 := hb (toSite h.L z)
      linarith

end Anderson2D.Inner

end

end
