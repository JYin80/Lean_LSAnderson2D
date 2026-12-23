module

public import Anderson2D.HostWarm.Pot
public import Anderson2D.Inner.Eligible
public import Anderson2D.Inner.HostResid
public import Anderson2D.WarmEnd.ListRows

/-!
# The native diagonal of the warm stage

The clause (25.10) [low:A:10] for the native potential at the start, from the assignment.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Assign

namespace Anderson2D.Inner

/-! ### The native path as the sum of its stages -/

/-- The sums over the stages `0, …, N` are the sum over the nodes before the last join. -/
theorem stage_sum {n : ℕ} (F : Fr n) (hk : StrictMono F.k) (f : Fin n → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ∑ i : Fin n, (if F.lo j ≤ i ∧ (i : ℕ) < F.k j then f i else 0) =
      ∑ i : Fin n, if (i : ℕ) < F.k N then f i else 0 := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    exact Finset.sum_congr rfl fun i _ => by simp [Fr.lo]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : F.k N < F.k (N + 1) := hk (Nat.lt_succ_self N)
    change (if (i : ℕ) < F.k N then f i else 0) +
      (if F.k N ≤ i ∧ (i : ℕ) < F.k (N + 1) then f i else 0) = _
    by_cases h2 : (i : ℕ) < F.k N
    · simp [h2, not_le.2 h2, h2.trans h1]
    · simp [h2, not_lt.1 h2]

/-- The stage variances add up to at most `1/𝔪`. -/
theorem stage_var {n : ℕ} (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n) (hm : 0 < F.𝔪) :
    ∑ j ∈ Finset.range (F.N + 1), F.var j ≤ 1 / F.𝔪 := by
  unfold Fr.var
  rw [stage_sum F hk _ F.N, ← Finset.sum_filter]
  have h1 := Stage.stb_sum_stepVar F.g (one_div_nonneg.2 hm.le) 0 (F.k F.N)
  refine le_trans (le_of_eq ?_) h1
  rw [Finset.sum_filter, Finset.sum_congr rfl fun i _ => by
      rw [show F.g.stepVar (1 / F.𝔪) i = F.g.stepVarN (1 / F.𝔪) i by
        rw [GridNodes.stepVarN, dite_eq_left i.isLt]],
    Fin.sum_univ_eq_sum_range (fun i => if i < F.k F.N then F.g.stepVarN (1 / F.𝔪) i else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The path at the last join is the sum of `√var_j` times the standardized endpoints. -/
theorem stage_path {ι : Type} [Fintype ι] {n : ℕ} (F : Fr n) (hk : StrictMono F.k)
    (hv : ∀ j ≤ F.N, 0 < F.var j) (G : Fin n → ι → ℝ) (x : ι) :
    gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G) x =
      ∑ j ∈ Finset.range (F.N + 1), √(F.var j) * F.stEnd j G x := by
  change (∑ i : Fin n, if (i : ℕ) < F.k F.N then √(F.g.stepVar (1 / F.𝔪) i) * G i x else 0) = _
  rw [← stage_sum F hk (fun i => √(F.g.stepVar (1 / F.𝔪) i) * G i x) F.N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : √(F.var j) ≠ 0 := (Real.sqrt_pos.2 (hv j (by simpa [Nat.lt_succ_iff] using hj))).ne'
  unfold Fr.stEnd
  rw [mul_div_cancel₀ _ h1]

/-- Cauchy–Schwarz over the stages: the squared discrepancy of the native and the assigned path is
at most `(1/𝔪) Σ_j v_j²`. -/
theorem stage_cs {L k np n : ℕ} [NeZero L] [NeZero np] {κ I : Type} (F : Fr n)
    (hk : StrictMono F.k) (hN : F.k F.N ≤ n) (hm : 0 < F.𝔪) (hv : ∀ j ≤ F.N, 0 < F.var j)
    {Ωs : Fin (n + 1) → Type} (A : Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (ω : GridSpace (Site L) n Ωs) (x : Site L) :
    (gridX F.g (1 / F.𝔪) (F.k F.N) ω x - gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.G ω)) x) ^ 2 ≤
      1 / F.𝔪 * ∑ j ∈ Finset.range (F.N + 1), A.dv F natD ω j x ^ 2 := by
  have e : gridX F.g (1 / F.𝔪) (F.k F.N) ω x - gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.G ω)) x =
      ∑ j ∈ Finset.range (F.N + 1), √(F.var j) * A.dv F natD ω j x := by
    rw [show gridX F.g (1 / F.𝔪) (F.k F.N) ω x =
      gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (natD ω)) x from rfl, stage_path F hk hv,
      stage_path F hk hv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Asg.dv, mul_sub]
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (stage_var F hk hN hm)
  exact Real.sq_sqrt (hv j (by simpa [Nat.lt_succ_iff] using hj)).le

/-! ### The costs -/

open Classical in
/-- The discrepancies on the sites of a set of supertiles cost at most `Σ B_A` (`H_act = 0`). -/
theorem super_cost (P : Pre) (h0 : P.Hact = 0) {ω : P.Ω} (hω : ω ∈ P.good)
    (𝒜 : Finset (TileIndex P.q P.q)) :
    ∑ x ∈ Finset.univ.filter (fun x => P.tile x ∈ 𝒜), ∑ j ∈ Finset.range (P.F.N + 1),
      (P.As (smask P.k P.q ∅)).dv P.F natD ω j x ^ 2 ≤ ∑ A ∈ 𝒜, P.B ω A := by
  set mk := smask P.k P.q ∅
  set g : Site P.L → ℝ := fun x => ∑ j ∈ Finset.range (P.F.N + 1), (P.As mk).dv P.F natD ω j x ^ 2
  have hg : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk1 : 1 ≤ P.k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hq1 : 1 ≤ P.q := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  let fa : Site P.L → Tl P.k := fun x =>
    (⟨_, (Host.tileOf_spec hk1 x.1).1⟩, ⟨_, (Host.tileOf_spec hk1 x.2).1⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (t := 𝒜) (g := P.tile)
    fun x hx => (Finset.mem_filter.1 hx).2]
  refine Finset.sum_le_sum fun A _ => ?_
  have hB : P.B ω A = BA P.F natD P.Hact P.q P.As ω (P.tl A) := by
    simp only [Pre.B, hω, ite_true]
  rw [hB]
  refine le_trans ?_ (cost_sum P.F natD h0.ge P.q P.As ∅ (P.tl A) ω)
  have hmap : ∀ x ∈ (Finset.univ.filter fun x => P.tile x ∈ 𝒜).filter (fun x => P.tile x = A),
      fa x ∈ Finset.univ.filter (InSuper P.k P.q (P.tl A)) := by
    intro x hx
    have hx := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← hx]
      exact (ZMod.val_natCast_of_lt (Host.tileOf_spec (L := P.k) hq1 _).1).symm
    · rw [← hx]
      exact (ZMod.val_natCast_of_lt (Host.tileOf_spec (L := P.k) hq1 _).1).symm
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun a _ => ?_
  have e : (P.As mk).tc P.F natD P.Hact ω a = ∑ x ∈ Finset.univ.filter (InTile P.L P.k a), g x := by
    rw [Asg.tc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h0]
    have h1 : 0 ≤ tcost P.L P.k ((P.As mk).dv P.F natD ω j) a :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    split_ifs with h2
    · unfold tcost; congr!
    · exact (le_antisymm (not_lt.1 h2) h1).symm.trans (by unfold tcost; congr!)
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hg x
  rw [Finset.mem_filter] at hx
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [← hx.2]; exact ⟨rfl, rfl⟩⟩

/-! ### The box of the chains -/

/-- The sites of the forward squares of a chain of `m` forward steps: the oriented first
coordinate relative to the root lies in `[0, m (2h + 1)]`, the second in `[−m h, m h]`. -/
private theorem hostDiag_box {h m : ℕ} {σ : ℤ} (hσ : σ * σ = 1) (root : ℤ × ℤ)
    {step : Fin m → ℤ × ℤ} (hst : ∀ i, ForwardStep h (step i)) (b : Fin m) {z : ℤ × ℤ}
    (hz : z ∈ fwdSq h σ (chainPt root σ step b)) :
    0 ≤ σ * (z.1 - root.1) ∧ σ * (z.1 - root.1) ≤ m * (2 * h + 1) ∧
      -(m * h : ℤ) ≤ z.2 - root.2 ∧ z.2 - root.2 ≤ m * h := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
  simp only [Finset.mem_filter] at he
  have hbd : ∀ i, (0 ≤ (step i).1 ∧ (step i).1 ≤ 2 * (h : ℤ) + 1) ∧
      -(h : ℤ) ≤ (step i).2 ∧ (step i).2 ≤ h := by
    intro i
    have := hst i
    unfold ForwardStep at this
    omega
  have hfil : Finset.univ.filter (fun i : Fin m => i < b) = Finset.Iio b := by
    ext i
    simp
  have hsum : (∑ i : Fin m, if i < b then step i else 0) = ∑ i ∈ Finset.Iio b, step i := by
    rw [← Finset.sum_filter, hfil]
  have h1 : 0 ≤ ∑ i ∈ Finset.Iio b, (step i).1 := Finset.sum_nonneg fun i _ => (hbd i).1.1
  have h2 : ∑ i ∈ Finset.Iio b, (step i).1 ≤ (b : ℕ) * (2 * (h : ℤ) + 1) := by
    have := Finset.sum_le_card_nsmul (Finset.Iio b) (fun i => (step i).1) (2 * (h : ℤ) + 1)
      fun i _ => (hbd i).1.2
    rwa [Fin.card_Iio, nsmul_eq_mul] at this
  have h3 : ∑ i ∈ Finset.Iio b, (step i).2 ≤ (b : ℕ) * (h : ℤ) := by
    have := Finset.sum_le_card_nsmul (Finset.Iio b) (fun i => (step i).2) (h : ℤ)
      fun i _ => (hbd i).2.2
    rwa [Fin.card_Iio, nsmul_eq_mul] at this
  have h4 : -((b : ℕ) * (h : ℤ)) ≤ ∑ i ∈ Finset.Iio b, (step i).2 := by
    have := Finset.card_nsmul_le_sum (Finset.Iio b) (fun i => (step i).2) (-(h : ℤ))
      fun i _ => (hbd i).2.1
    rwa [Fin.card_Iio, nsmul_eq_mul, mul_neg] at this
  have hb : ((b : ℕ) : ℤ) + 1 ≤ m := by exact_mod_cast b.isLt
  have hx : σ * ((chainPt root σ step b).1 + σ * e.1 - root.1) =
      (∑ i ∈ Finset.Iio b, (step i).1) + e.1 := by
    simp only [chainPt, hsum, Prod.fst_sum]
    linear_combination ((∑ i ∈ Finset.Iio b, (step i).1) + e.1) * hσ
  have hy : (chainPt root σ step b).2 + e.2 - root.2 =
      (∑ i ∈ Finset.Iio b, (step i).2) + e.2 := by
    simp only [chainPt, hsum, Prod.snd_sum]
    ring
  have hw : (((b : ℕ) : ℤ) + 1) * (2 * (h : ℤ) + 1) ≤ m * (2 * (h : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  have ht : (((b : ℕ) : ℤ) + 1) * (h : ℤ) ≤ m * (h : ℤ) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  change 0 ≤ σ * ((chainPt root σ step b).1 + σ * e.1 - root.1) ∧
    σ * ((chainPt root σ step b).1 + σ * e.1 - root.1) ≤ m * (2 * h + 1) ∧
    -(m * h : ℤ) ≤ (chainPt root σ step b).2 + e.2 - root.2 ∧
    (chainPt root σ step b).2 + e.2 - root.2 ≤ m * h
  rw [hx, hy]
  have he1 : 0 ≤ e.1 ∧ e.1 ≤ 2 * (h : ℤ) + 1 := by omega
  have he2 : -(h : ℤ) ≤ e.2 ∧ e.2 ≤ h := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · linarith [he1.2]
  · linarith [he2.1]
  · linarith [he2.2]

/-- Two lifts at coordinate distance less than the side have different projections. -/
theorem box_inj {L : ℕ} [NeZero L] {B : ℤ} (hB : B < L) {z z' : ℤ × ℤ} (h1 : |z.1 - z'.1| ≤ B)
    (h2 : |z.2 - z'.2| ≤ B) (h : toSite L z = toSite L z') : z = z' := by
  have key : ∀ a b : ℤ, |a - b| ≤ B → (a : ZMod L) = b → a = b := by
    intro a b hab he
    have h3 : (L : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a L).1 he.symm
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h3 (hab.trans_lt hB))
  have h3 := Prod.ext_iff.1 h
  exact Prod.ext (key _ _ h1 h3.1) (key _ _ h2 h3.2)

/-- Projections of lifts at coordinate distance at most `B` have distance at most `B`. -/
theorem box_dist {L : ℕ} [NeZero L] {B : ℕ} {z z' : ℤ × ℤ} (h1 : |z.1 - z'.1| ≤ B)
    (h2 : |z.2 - z'.2| ≤ B) : torusDist (toSite L z) (toSite L z') ≤ B := by
  have key : ∀ a b : ℤ, |a - b| ≤ B → cyclicDist (a : ZMod L) (b : ZMod L) ≤ B := fun a b hab => by
    have h3 := combesThomas_cyc_le (a : ZMod L) (b - a)
    rw [Int.cast_sub, add_sub_cancel] at h3
    refine h3.trans ?_
    rw [abs_sub_comm, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  exact max_le (key _ _ h1) (key _ _ h2)

/-- The forward square has at most `(2h + 2)²` sites. -/
private theorem hostDiag_card (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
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

/-- A constant added on a chain costs `4n(h+1)²` times it. -/
private theorem hostDiag_add {f w : ℤ × ℤ → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hf : ∀ z, f z ≤ w z + c)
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
        refine (hostDiag_card h σ _).trans (le_of_eq ?_)
        ring
    _ = B + m * (4 * ((h : ℝ) + 1) ^ 2 * c) := by simp
    _ ≤ _ := by gcongr

/-- The estimate of the chain in terms of its three inputs: `|X| ≤ b`, the square sum of `v − X`
over the supertiles at index distance at most one from the root, and a box smaller than a
supertile. -/
theorem diag_core {L N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] (tile : Site L → TileIndex N₁ N₂)
    {s : ℝ} (hs0 : 0 ≤ s) (htile : ∀ x z, ((indexDist (tile x) (tile z) : ℝ) - 1) * s ≤ torusDist x
    z)
    {v X : Site L → ℝ} {b W : ℝ} (hb : 0 ≤ b) (hX : ∀ x, |X x| ≤ b) {n h : ℕ} (hh : 1 ≤ h)
    (hlen : ((n * (2 * h + 1) : ℕ) : ℝ) < s) (hL : n * (2 * h + 1) < L) (root : ℤ × ℤ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1)
    (hW : ∑ x ∈ Finset.univ.filter (fun x => indexDist (tile (toSite L root)) (tile x) ≤ 1),
      (v x - X x) ^ 2 ≤ W) :
    ChainLe (fun z => |v (toSite L z)|) n h σ root
      ((2 * h + 2) * √(7 * n * W) + n * (4 * ((h : ℝ) + 1) ^ 2 * b)) := by
  classical
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set B : ℕ := n * (2 * h + 1) with hBdef
  set Bx : Finset (ℤ × ℤ) := Finset.Icc (root.1 - B) (root.1 + B) ×ˢ
    Finset.Icc (root.2 - B) (root.2 + B)
  let S : Finset (ℤ × ℤ) := Bx.filter fun z => 0 ≤ σ * (z.1 - root.1) ∧
    σ * (z.1 - root.1) ≤ B ∧ -(n * h : ℤ) ≤ z.2 - root.2 ∧ z.2 - root.2 ≤ n * h
  have hnh : 2 * (n * h : ℤ) ≤ B := by
    rw [hBdef]; push_cast
    have : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have hS1 : ∀ z ∈ S, |z.1 - root.1| ≤ B ∧ |z.2 - root.2| ≤ B := by
    intro z hz
    have h1 := (Finset.mem_filter.1 hz).1
    simp only [Bx, Finset.mem_product, Finset.mem_Icc] at h1
    constructor <;> rw [abs_le] <;> omega
  have hS2 : ∀ z ∈ S, ∀ z' ∈ S, |z.1 - z'.1| ≤ B ∧ |z.2 - z'.2| ≤ B := by
    intro z hz z' hz'
    have h1 := (Finset.mem_filter.1 hz).2
    have h2 := (Finset.mem_filter.1 hz').2
    rw [abs_le, abs_le]
    rcases hσ with rfl | rfl <;> omega
  have hsub : ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) →
      ∀ b, fwdSq h σ (chainPt root σ step b) ⊆ S := by
    intro m hmn step hst b z hz
    obtain ⟨a1, a2, a3, a4⟩ := hostDiag_box hσ2 root hst b hz
    have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
    have b2 : (m : ℤ) * (2 * h + 1) ≤ B := by
      rw [hBdef]; push_cast
      exact mul_le_mul_of_nonneg_right hmn' (by positivity)
    have b3 : (m : ℤ) * h ≤ n * h := mul_le_mul_of_nonneg_right hmn' (by positivity)
    refine Finset.mem_filter.2 ⟨?_, a1, a2.trans b2, by omega, by omega⟩
    simp only [Bx, Finset.mem_product, Finset.mem_Icc]
    rcases hσ with rfl | rfl <;> omega
  have hinj : Set.InjOn (toSite L) (S : Set (ℤ × ℤ)) := fun z hz z' hz' he =>
    box_inj (B := B) (by exact_mod_cast hL) (hS2 z hz z' hz').1 (hS2 z hz z' hz').2 he
  have hnear : ∀ z ∈ S, indexDist (tile (toSite L root)) (tile (toSite L z)) ≤ 1 := by
    intro z hz
    by_contra hc
    have h1 := htile (toSite L root) (toSite L z)
    have h2 : (1 : ℝ) ≤ (indexDist (tile (toSite L root)) (tile (toSite L z)) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ indexDist (tile (toSite L root)) (tile (toSite L z)) := by
        exact_mod_cast (show 2 ≤ _ by omega)
      linarith
    have h3 : (torusDist (toSite L root) (toSite L z) : ℝ) ≤ B := by
      have h4 := hS1 z hz
      exact_mod_cast box_dist (B := B) (by rw [abs_sub_comm]; exact h4.1)
        (by rw [abs_sub_comm]; exact h4.2)
    have h5 := mul_le_mul_of_nonneg_right h2 hs0
    linarith
  set E : Site L → ℝ := fun x => |v x - X x|
  have hE : ∑ z ∈ S, E (toSite L z) ^ 2 ≤ W := by
    calc ∑ z ∈ S, E (toSite L z) ^ 2 = ∑ x ∈ S.image (toSite L), E x ^ 2 :=
          (Finset.sum_image (f := fun x => E x ^ 2) hinj).symm
      _ = ∑ x ∈ S.image (toSite L), (v x - X x) ^ 2 :=
          Finset.sum_congr rfl fun x _ => sq_abs _
      _ ≤ W := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
            fun _ _ _ => sq_nonneg _) hW
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hnear z hz⟩
  refine hostDiag_add (w := fun z => E (toSite L z)) hb (fun z => ?_)
    (chain_cs (fun z => abs_nonneg _) hh hσ hsub hE)
  have h1 := hX (toSite L z)
  have h2 := abs_sub_abs_le_abs_sub (v (toSite L z)) (X (toSite L z))
  change _ ≤ |v (toSite L z) - X (toSite L z)| + _
  linarith

/-- The clause at one history, one root and one length, on the evolution of the warm stage: the
potential test gives `b`, the costs of the supertiles near the root give the square sum. -/
theorem diag_point (P : Pre) {lo : LowPar} {pr : CenPar} {M : ℝ} (hF : P.Facts lo pr M)
    (h0 : P.Hact = 0) (hpot : PotOK P.F P.As P.Aw) {ω : P.Ω} (hω : ω ∈ P.good) {n h : ℕ}
    (hh : 1 ≤ h) (hlen : ((n * (2 * h + 1) : ℕ) : ℝ) ≤ M ^ 2) (hL : ((n * (2 * h + 1) : ℕ)) < P.L)
    (htile : M ^ 2 < M ^ (30 * pr.C₁) * Real.log M ^ 2) (root : ℤ × ℤ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {U : ℝ}
    (hU : ∑ A ∈ Finset.univ.filter (fun A => indexDist (P.tile (toSite P.L root)) A ≤ 1),
      P.B ω A ≤ U) :
    ChainLe (fun z => |P.v₀ ω (toSite P.L z)|) n h σ root
      ((2 * h + 2) * √(7 * n * (1 / P.F.𝔪 * U)) +
        n * (4 * ((h : ℝ) + 1) ^ 2 * ((1 + P.F.N) * P.F.𝔪 ^ (-(0.4 : ℝ))))) := by
  classical
  have hm : 0 < P.F.𝔪 := hF.frame.2.2.1
  have hv : ∀ j ≤ P.F.N, 0 < P.F.var j := fun j hj => by
    have h1 := (hF.powers.2.2.2 j hj).1
    unfold Fr.sig at h1
    exact Real.sqrt_pos.1 ((mul_pos_iff_of_pos_left hF.frame.2.2.2.1).1 h1)
  set mk := smask P.k P.q ∅
  refine diag_core P.tile ((sq_nonneg M).trans htile.le) (fun x z => (hF.tiles _ _ x z rfl rfl).1)
    (X := gridX P.F.g (1 / P.F.𝔪) (P.F.k P.F.N) (ptOf ((P.As mk).G ω))) (by positivity)
    (hpot ω hω.1 mk) hh (hlen.trans_lt htile) hL root hσ ?_
  have h1 := super_cost P h0 hω
    (Finset.univ.filter fun A => indexDist (P.tile (toSite P.L root)) A ≤ 1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  refine (Finset.sum_le_sum fun x _ =>
    stage_cs P.F hF.joins.1 hF.joins.2.1 hm hv (P.As mk) ω x).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h1.trans hU) (one_div_nonneg.2 hm.le)

/-- A larger bound on the chains. -/
private theorem hostDiag_mono {w : ℤ × ℤ → ℝ} {n h : ℕ} {σ : ℤ} {root : ℤ × ℤ} {B B' : ℝ}
    (hB : B ≤ B') (hw : ChainLe w n h σ root B) : ChainLe w n h σ root B' :=
  fun m hm step hs => (hw m hm step hs).trans hB

/-! ### The step and the lengths -/

/-- `D^x` as a power of `M`. -/
private theorem hostDiag_dPow {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

/-- `A log M ≤ M^a` eventually, for `a > 0`. -/
private theorem hostDiag_log (A : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, A * Real.log M ≤ M ^ a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).def (c := 1 / (|A| + 1)) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hl : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hM
  have := mul_le_mul_of_nonneg_right (le_abs_self A) hl
  linarith

/-- The step `h = ⌊H log 𝔪⌋` is at least one and at most `M^{1/4} log M`, uniformly in
`0 ≤ η ≤ 1/M`. -/
private theorem hostDiag_step : ∀ᶠ M in atTop, 32 ≤ M ∧ 3 ≤ Real.log M ∧ ∀ η, 0 ≤ η → η ≤ M⁻¹ →
    1 ≤ stepM M η ∧ (stepM M η : ℝ) ≤ M ^ (1 / 4 : ℝ) * Real.log M := by
  filter_upwards [eventually_ge_atTop (32 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)] with M hM hΛ
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hb : (1 : ℝ) ≤ listBlock M := by
    have : 1 ≤ listBlock M := by
      unfold listBlock
      refine Nat.le_floor ?_
      rw [hostDiag_dPow hM0, Nat.cast_one]
      exact Real.one_le_rpow hM1 (by norm_num)
    exact_mod_cast this
  have hb' : (listBlock M : ℝ) ≤ M ^ (1 / 4 : ℝ) := by
    unfold listBlock
    refine (Nat.floor_le (by rw [hostDiag_dPow hM0]; positivity)).trans ?_
    rw [hostDiag_dPow hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  refine ⟨hM, hΛ, fun η h0 h1 => ?_⟩
  obtain ⟨hm1, hm2⟩ := Regrade.massM_bounds hM1 h0 h1
  have hm0 : 0 < Regrade.massM M η := by linarith
  have hl : 1 ≤ Real.log (Regrade.massM M η) := by
    have h2 := Real.log_le_log (by positivity) hm1
    rw [Real.log_div hM0.ne' two_ne_zero] at h2
    linarith [Real.log_two_lt_d9]
  constructor
  · refine Nat.le_floor ?_
    push_cast
    exact one_le_mul_of_one_le_of_one_le hb hl
  · exact (Nat.floor_le (by positivity)).trans
      (mul_le_mul hb' (Real.log_le_log hm0 hm2) (by linarith) (by positivity))

/-- The box of a chain: `n_j(2h + 1) ≤ M²` at every ordinary level, uniformly in `η ≤ 1/M`. -/
private theorem hostDiag_len {ε C₁ R : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) (hR : 1 < R) :
    ∀ᶠ M in atTop, ∀ η, 0 ≤ η → η ≤ M⁻¹ → ∀ j ≤ cenJ C₁ R M,
      ((listCount ε C₁ R M j * (2 * stepM M η + 1) : ℕ) : ℝ) ≤ M ^ 2 := by
  filter_upwards [cen_schedule_eventually hε hC₁ hR, hostDiag_step,
    hostDiag_log (3 * (ε * R / 10)) (by norm_num : (0 : ℝ) < 1 / 2)] with M hs hw hl η h0 h1 j hj
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := hs
  obtain ⟨hM32, hΛ, hst⟩ := hw
  obtain ⟨hh1, hh⟩ := hst η h0 h1
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hH : 1 ≤ listBlock M := by
    unfold listBlock
    refine Nat.le_floor ?_
    rw [hostDiag_dPow hM0, Nat.cast_one]
    exact Real.one_le_rpow hM1 (by norm_num)
  have hn : (listCount ε C₁ R M j : ℝ) ≤ ε * R / 10 * M := by
    have h2 : listCount ε C₁ R M j ≤ listLen ε C₁ R M (cenJ C₁ R M) := by
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ hH)
      unfold listCount levelTime
      refine Nat.floor_mono ?_
      have h3 := pow_le_pow_right₀ hR.le (Nat.sub_le_sub_right hj 1)
      have h4 : 0 ≤ C₁ * Real.log M := by positivity
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4) hε.le
      linarith
    have h3 : dPow M (-(1 / 100000)) ≤ 1 := by
      rw [hostDiag_dPow hM0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
    calc (listCount ε C₁ R M j : ℝ) ≤ listLen ε C₁ R M (cenJ C₁ R M) := by exact_mod_cast h2
      _ ≤ ε * R / 10 * M * dPow M (-(1 / 100000)) := hlen
      _ ≤ ε * R / 10 * M := mul_le_of_le_one_right (by positivity) h3
  have hh1' : (1 : ℝ) ≤ stepM M η := by exact_mod_cast hh1
  push_cast
  calc (listCount ε C₁ R M j * (2 * stepM M η + 1) : ℝ)
      ≤ ε * R / 10 * M * (3 * (M ^ (1 / 4 : ℝ) * Real.log M)) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = M * M ^ (1 / 4 : ℝ) * (3 * (ε * R / 10) * Real.log M) := by ring
    _ ≤ M * M ^ (1 / 4 : ℝ) * M ^ (1 / 2 : ℝ) := by gcongr
    _ = M ^ (7 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one M]
        rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
        norm_num
    _ ≤ M ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    _ = M ^ 2 := Real.rpow_two M

/-! ### The clause -/

/-- **The producer.** On the evolution of the warm stage the clause holds, from the potential test
of the assigned runs and the costs. -/
theorem natDiag_of_pot {τ C₁ Rs : ℝ} (hτ : 0 < τ) (hC₁ : 2 ≤ C₁) (hRs : 1 < Rs) :
    ∀ᶠ M in atTop, ∀ (P : Pre) (lo : LowPar) (pr : CenPar) (R : LegRun P.L P.n (Sd P.n)),
      pr.τ = τ → pr.C₁ = C₁ → pr.Rs = Rs → P.Facts lo pr M → P.Hact = 0 →
      PotOK P.F P.As P.Aw → (P.F.N : ℝ) + 1 ≤ 61 * Real.log M →
      0 ≤ excessVar P.o M → excessVar P.o M ≤ M⁻¹ → (P.toCen pr R).NatDiag pr M := by
  have hε : 0 < τ / 200 := by positivity
  filter_upwards [hostDiag_step, hostDiag_len hε (by linarith : 0 < C₁) hRs,
    cen_diag_rows (B := 330) (δ := 1 / 10 ^ 6) hε (by linarith : 1 < C₁) hRs (by norm_num)
      (by norm_num)] with M hs hlen hrow P lo pr R e1 e2 e3 hF h0 hpot hN η0 η1
  subst e1 e2 e3
  obtain ⟨hM32, hΛ, hst⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  intro ω hω j hj1 hjJ root σ hσ hU
  set n := listCount (pr.τ / 200) pr.C₁ pr.Rs M j
  have hstep : (P.toCen pr R).step M = stepM M (excessVar P.o M) := rfl
  obtain ⟨hh, -⟩ := hst _ η0 η1
  have hlen := hlen _ η0 η1 j hjJ
  have hrow := (hrow _ 0 η0 η1 (by rw [abs_zero]; unfold Regrade.baseD; positivity)).1 j hj1 hjJ 0
    le_rfl (Real.exp_pos _).le
  rw [hstep]
  set h := stepM M (excessVar P.o M)
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : (1 : ℝ) ≤ Real.log M ^ 2 := one_le_pow₀ (by linarith)
  have htile : M ^ 2 < M ^ (30 * pr.C₁) * Real.log M ^ 2 := by
    have h1 : M ^ 2 < M ^ (30 * pr.C₁) := by
      rw [← Real.rpow_two]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    exact h1.trans_le (le_mul_of_one_le_right (Real.rpow_nonneg hM0.le _) hsq)
  have hL : n * (2 * h + 1) < P.L := by
    have h1 : M ^ (51 : ℕ) ≤ (P.L : ℝ) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) two_ne_zero).1 ?_
      rw [← pow_mul]
      exact hF.size.2
    have h2 : M ^ 2 < M ^ (51 : ℕ) := pow_lt_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast hlen.trans_lt (h2.trans_le h1)
  have hmain := diag_point P hF h0 hpot hω (n := n) hh hlen hL htile root hσ
    (U := cenU (pr.τ / 200) pr.C₁ pr.Rs M j) hU
  set U := cenU (pr.τ / 200) pr.C₁ pr.Rs M j
  obtain ⟨hm1, hm2⟩ := Regrade.massM_bounds hM1 η0 η1
  have hmass : P.F.𝔪 = Regrade.massM M (excessVar P.o M) := hF.frame.2.1
  rw [← hmass] at hm1 hm2
  have hm0 : 0 < P.F.𝔪 := by linarith
  have hU0 : 0 ≤ U := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    split_ifs <;> (rw [hostDiag_dPow hM0]; exact Real.rpow_nonneg hM0.le _)
  refine hostDiag_mono ?_ hmain
  -- the assigned part
  have hp : (1 + (P.F.N : ℝ)) * P.F.𝔪 ^ (-(0.4 : ℝ)) ≤ 81 * (Real.log M * M ^ (-(0.4 : ℝ))) := by
    have h1 : P.F.𝔪 ^ (-(0.4 : ℝ)) ≤ (M / 2) ^ (-(0.4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm1 (by norm_num)
    have h2 : (M / 2) ^ (-(0.4 : ℝ)) = 2 ^ (0.4 : ℝ) * M ^ (-(0.4 : ℝ)) := by
      rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    have h3 : (2 : ℝ) ^ (0.4 : ℝ) ≤ 81 / 61 := by
      have h4 : ((2 : ℝ) ^ (0.4 : ℝ)) ^ (5 : ℕ) ≤ (81 / 61) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h4
    have h5 : 0 ≤ M ^ (-(0.4 : ℝ)) := Real.rpow_nonneg hM0.le _
    calc (1 + (P.F.N : ℝ)) * P.F.𝔪 ^ (-(0.4 : ℝ))
        ≤ (61 * Real.log M) * (81 / 61 * M ^ (-(0.4 : ℝ))) := by
          refine mul_le_mul (by linarith) ((h1.trans_eq h2).trans
            (mul_le_mul_of_nonneg_right h3 h5)) (Real.rpow_nonneg hm0.le _) (by linarith)
      _ = _ := by ring
  -- the square sum part
  have hq : (2 * (h : ℝ) + 2) * √(7 * n * (1 / P.F.𝔪 * U)) ≤
      n * (15 * (h * √(U / (n * M)))) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 7 * n * (1 / P.F.𝔪 * U) ≤ (n * (3.75 * √(U / (n * M)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h2 : 1 / P.F.𝔪 ≤ 2 / M := by
        rw [div_le_div_iff₀ hm0 hM0]; linarith
      calc 7 * (n : ℝ) * (1 / P.F.𝔪 * U) ≤ 7 * n * (2 / M * U) := by gcongr
        _ ≤ 3.75 ^ 2 * (n * (1 / M * U)) := by
            have : 0 ≤ n * (1 / M * U) := by positivity
            have e : 7 * (n : ℝ) * (2 / M * U) = 14 * (n * (1 / M * U)) := by ring
            rw [e]
            nlinarith
        _ = (n : ℝ) ^ 2 * (3.75 ^ 2 * (U / (n * M))) := by field_simp
    have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    calc (2 * (h : ℝ) + 2) * √(7 * n * (1 / P.F.𝔪 * U))
        ≤ (4 * h) * (n * (3.75 * √(U / (n * M)))) :=
          mul_le_mul (by linarith) h2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have h7 : 0 ≤ (h : ℝ) * √(U / (n * M)) := by positivity
  have h8 : 0 ≤ ((h : ℝ) + 1) ^ 2 * (Real.log M * M ^ (-(0.4 : ℝ))) := by positivity
  have h9 : 0 ≤ ((h : ℝ) + 1) ^ 2 * M ^ (-(10 : ℝ)) := by positivity
  have h10 : 4 * ((h : ℝ) + 1) ^ 2 * ((1 + P.F.N) * P.F.𝔪 ^ (-(0.4 : ℝ))) ≤
      324 * (((h : ℝ) + 1) ^ 2 * (Real.log M * M ^ (-(0.4 : ℝ)))) := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * ((h : ℝ) + 1) ^ 2)
    linarith
  have h11 : 15 * ((h : ℝ) * √(U / (n * M))) +
      4 * ((h : ℝ) + 1) ^ 2 * ((1 + P.F.N) * P.F.𝔪 ^ (-(0.4 : ℝ))) ≤ 1 / 10 ^ 6 := by
    refine le_trans ?_ hrow
    rw [abs_zero, add_zero, add_zero]
    nlinarith
  have h12 := mul_le_mul_of_nonneg_left h11 hn0
  rw [mul_add] at h12
  refine (add_le_add hq le_rfl).trans (h12.trans (le_of_eq ?_))
  ring

end Anderson2D.Inner

end

end
