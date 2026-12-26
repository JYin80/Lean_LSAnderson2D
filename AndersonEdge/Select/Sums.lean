module

public import AndersonEdge.Select.Factor
public import AndersonEdge.Select.Charge

/-!
# Rank and absolute mass on a set of supertiles

§32.4 [sub:admission-5]: the rows (32.2) [eq:L7] summed over the unmarked tiles of a set of
supertiles, and the two norms (32.5) [eq:L10] of the marked residual in physical units.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- The site `x` lies in a supertile of the set `S`. -/
def InSet (L k q : ℕ) [NeZero L] (S : Finset (Tl q)) (x : Site L) : Prop :=
  ∃ A ∈ S, ∃ a : Tl k, InSuper k q A a ∧ InTile L k a x

/-- The absolute marked residual `d^{abs} = ∑_j|v_j − g_j|` of (32.5) [eq:L10] in physical units. It
is one vector for all masks. -/
def markAbs {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (u : ℝ) (F : Fr n)
    (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs) (x : Site L) : ℝ :=
  ∑ j ∈ Finset.range (F.N + 1), |markRes F (selAct u) (selClip u F) natD R ω j x|

/-! ### Tiles and charges -/

/-- Every site lies in exactly one fine tile. -/
private theorem sums_tile {L k : ℕ} [NeZero L] (hk : 1 ≤ k) (x : Site L) :
    ∃ t : Tl k, ∀ a : Tl k, InTile L k a x ↔ a = t := by
  refine ⟨(⟨Host.tileOf L k x.1, (Host.tileOf_spec hk x.1).1⟩,
    ⟨Host.tileOf L k x.2, (Host.tileOf_spec hk x.2).1⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
  · subst h
    exact ⟨rfl, rfl⟩

/-- The charges of a set of tiles that lie in supertiles of `S` are at most the charges of `S`; no
tile lies in two supertiles. -/
private theorem sums_charge {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k]
    {Ωs : Fin (n + 1) → Type} [∀ i, MeasurableSpace (Ωs i)] {κ : Type} {F : Fr n} {Hact : ℝ}
    (hH : 0 ≤ Hact) {q : ℕ} (hA : ∀ a : Tl k, ∃! A : Tl q, InSuper k q A a)
    (R : Reg L k np n (GridSpace (Site L) n Ωs) κ)
    (ω : GridSpace (Site L) n Ωs) (U : Finset (Tl k)) (S : Finset (Tl q))
    (hU : ∀ a ∈ U, ∃ A ∈ S, InSuper k q A a) :
    ∑ a ∈ U, tileSel F Hact R ω a ≤ ∑ A ∈ S, superSel F Hact q R ω A := by
  classical
  have h0 : ∀ a, 0 ≤ tileSel F Hact R ω a := fun a => Finset.sum_nonneg fun j _ =>
    (posPart_floor hH (by
      unfold tcost
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)).1
  have hdisj : (S : Set (Tl q)).PairwiseDisjoint
      fun A => Finset.univ.filter (InSuper k q A : Tl k → Prop) := fun A _ B _ hAB =>
    Finset.disjoint_left.2 fun a ha hb =>
      hAB ((hA a).unique (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
  unfold superSel
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => h0 a
  obtain ⟨A, hAS, hAa⟩ := hU a ha
  exact Finset.mem_biUnion.2 ⟨A, hAS, Finset.mem_filter.2 ⟨Finset.mem_univ a, hAa⟩⟩

/-! ### The ranks -/

/-- For the empty mask the masked layer is the whole layer. -/
private theorem sums_maskLayer_empty {L k np n : ℕ} [NeZero L] [NeZero np]
    {Ωs : Fin (n + 1) → Type} [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (ω : GridSpace (Site L) n Ωs) (j : ℕ) :
    maskLayer F A ∅ ω j = glueLayer F A ω j := by
  ext x z
  unfold maskLayer
  rw [Matrix.of_apply]
  exact ite_eq_right fun ⟨a, ha, _⟩ => Finset.notMem_empty a ha

/-- Zero charge gives no residual, and the rank rows of §32.4 [sub:admission-5] for the sum of the
individual ranks on the unmarked tiles of a set `S` of supertiles: at most `𝔟^{.000016}B(S)`, and at
most `𝔟^{−.00018}B(S)` when the endpoint charges in `S` are at most `u𝔟^{−.0105}`. -/
theorem rank_set (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω → ∀ q : ℕ, (∀ a : Tl k, ∃! A : Tl q, InSuper k q A a) →
    (∀ A : Tl q, superSel F (selAct u) q R ω A = 0 → ∀ a, InSuper k q A a → ∀ j ≤ F.N,
      signRes F R ω j a = 0 ∧ ∀ x, InTile L k a x →
        markRes F (selAct u) (selClip u F) natD R ω j x = 0) ∧
    ∀ (S : Finset (Tl q)) (M : Finset (Tl k)), open Classical in
      let U := Finset.univ.filter fun a => a ∉ M ∧ ∃ A ∈ S, InSuper k q A a
      let r : ℝ := ∑ a ∈ U, ∑ j ∈ Finset.range (F.N + 1), ((signRes F R ω j a).rank : ℝ)
      let BS := ∑ A ∈ S, superSel F (selAct u) q R ω A
      r ≤ F.𝔟 ^ (0.000016 : ℝ) * BS ∧ ((∀ a ∈ U, ∀ j ≤ F.N, posPart (selAct u)
        (tcost L k (R.dv F natD ω j) a) ≤ u * F.𝔟 ^ (-(0.0105 : ℝ))) →
          r ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * BS) := by
  obtain ⟨u₁, h1, H1⟩ := reg_mask CP C₁ L₀ hCP hC₁ hL
  obtain ⟨u₂, -, H2⟩ := glue_tiles_rank CP C₁ L₀ 512 hCP hC₁ hL
  refine ⟨max u₁ u₂, h1.trans (le_max_left _ _), ?_⟩
  intro u γ hu n L k np _ _ _ Ωs _ κ F R ω hP q hA
  have g1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have g2 : u₂ ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := h1.trans g1
  have hH : 0 ≤ selAct u := Real.rpow_nonneg (by linarith) _
  have h𝔟 : 0 ≤ F.𝔟 := by
    rw [hP.frame.base]
    exact Real.rpow_nonneg (by linarith) _
  obtain ⟨hk, hkL, hnp⟩ := hP.tiles
  have hcard : Fintype.card Bits = 512 :=
    (window_tiles (L := L) hk (by omega) (⟨0, by omega⟩, ⟨0, by omega⟩)).1
  have hMR := (H1 u γ g1 n L k np Ωs κ F R ω hP ∅).1
  -- the rows of (32.2) on one tile and one stage
  have rows : ∀ j ≤ F.N, ∀ a : Tl k,
      (tcost L k (R.dv F natD ω j) a ≤ selAct u → signRes F R ω j a = 0) ∧
      ((signRes F R ω j a).rank : ℝ) ≤
        F.𝔟 ^ (0.000016 : ℝ) * tcost L k (R.dv F natD ω j) a ∧
      (tcost L k (R.dv F natD ω j) a ≤ u * F.𝔟 ^ (-(0.0105 : ℝ)) →
        ((signRes F R ω j a).rank : ℝ) ≤
          F.𝔟 ^ (-(0.00018 : ℝ)) * tcost L k (R.dv F natD ω j) a) := by
    intro j hj a
    have h0 := (H2 u γ g2 n L k np Ωs κ Bits F (hcard ▸ by norm_num) hcard.le hk hkL hnp hP.frame
      (R.read ∅) ∅ (R.hs ω) ω hMR hP.states.1 j hj).2 a
    have e : signRes F R ω j a = tilePart k (maskLayer F (R.read ∅) ∅ ω j) a := by
      unfold signRes
      rw [sums_maskLayer_empty]
    simp only [(reg_read R F natD ∅).1 ω j] at h0
    rw [e]
    exact ⟨h0.1, h0.2.2 hP.states.2⟩
  refine ⟨fun A hA0 a ha j hj => ?_, fun S M => ?_⟩
  · have hsf := super_floor (F := F) hH R ω A
    have h2 := (hsf.2.2 a ha).2 j hj
    have h3 := h2.1.trans ((hsf.2.2 a ha).1.trans_eq hA0)
    have hb : tcost L k (R.dv F natD ω j) a ≤ selAct u := by
      by_contra h
      have h4 : posPart (selAct u) (tcost L k (R.dv F natD ω j) a) =
          tcost L k (R.dv F natD ω j) a := ite_eq_left (not_le.1 h)
      linarith
    refine ⟨(rows j hj a).1 hb, fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := sums_tile (by omega : 1 ≤ k) x
    unfold markRes
    refine ite_eq_right fun ⟨a', hx', hbig⟩ => ?_
    have e : a' = a := ((ht a').1 hx').trans ((ht a).1 hx).symm
    rw [e] at hbig
    exact not_lt.2 hb hbig
  · classical
    intro U r BS
    have hUS : ∀ a ∈ U, ∃ A ∈ S, InSuper k q A a := fun a ha => (Finset.mem_filter.1 ha).2.2
    -- a bound of each rank by the charge of its tile and stage gives the bound by `B(S)`
    have key : ∀ c : ℝ, 0 ≤ c → (∀ a ∈ U, ∀ j ≤ F.N, ((signRes F R ω j a).rank : ℝ) ≤
        c * posPart (selAct u) (tcost L k (R.dv F natD ω j) a)) → r ≤ c * BS := by
      intro c hc h
      have h2 : r ≤ ∑ a ∈ U, c * tileSel F (selAct u) R ω a := Finset.sum_le_sum fun a ha => by
        unfold tileSel
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => h a ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      rw [← Finset.mul_sum] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (sums_charge hH hA R ω U S hUS) hc)
    have zero : ∀ j ≤ F.N, ∀ a : Tl k, tcost L k (R.dv F natD ω j) a ≤ selAct u → ∀ c : ℝ,
        ((signRes F R ω j a).rank : ℝ) ≤
          c * posPart (selAct u) (tcost L k (R.dv F natD ω j) a) := by
      intro j hj a hb c
      have e : posPart (selAct u) (tcost L k (R.dv F natD ω j) a) = 0 :=
        ite_eq_right (not_lt.2 hb)
      rw [(rows j hj a).1 hb, e, Matrix.rank_zero, Nat.cast_zero, mul_zero]
    have pos : ∀ j a, selAct u < tcost L k (R.dv F natD ω j) a →
        posPart (selAct u) (tcost L k (R.dv F natD ω j) a) = tcost L k (R.dv F natD ω j) a :=
      fun j a h => ite_eq_left h
    refine ⟨key _ (Real.rpow_nonneg h𝔟 _) fun a _ j hj => ?_,
      fun hsmall => key _ (Real.rpow_nonneg h𝔟 _) fun a ha j hj => ?_⟩
    · rcases le_or_gt (tcost L k (R.dv F natD ω j) a) (selAct u) with hb | hb
      · exact zero j hj a hb _
      · rw [pos j a hb]
        exact (rows j hj a).2.1
    · rcases le_or_gt (tcost L k (R.dv F natD ω j) a) (selAct u) with hb | hb
      · exact zero j hj a hb _
      · have h2 := hsmall a ha j hj
        rw [pos j a hb] at h2 ⊢
        exact (rows j hj a).2.2 h2

/-! ### The two norms -/

/-- A clipped entry is small against the square, §32.4 [sub:admission-5]:
`|v_x − g_x| ≤ |v_x|²/θ` for the clip level `θ`. -/
theorem clip_entry {ι : Type} {θ : ℝ} (hθ : 0 < θ) (v : ι → ℝ) (x : ι) :
    |v x - clip θ v x| ≤ v x ^ 2 / θ ∧ |v x - clip θ v x| ≤ |v x| := by
  unfold clip
  split_ifs with h
  · rw [sub_self, abs_zero]
    exact ⟨div_nonneg (sq_nonneg _) hθ.le, abs_nonneg _⟩
  · rw [sub_zero]
    refine ⟨?_, le_rfl⟩
    rw [le_div_iff₀ hθ, ← sq_abs (v x), _root_.sq]
    exact mul_le_mul_of_nonneg_left (not_le.1 h).le (abs_nonneg _)

/-- The variances of the stages add to at most `β_{−1} = Y²γ`. -/
private theorem sums_var {n : ℕ} {F : Fr n} {γ : ℝ} (hγ : 0 < γ) (h𝔪 : F.𝔪 = γ⁻¹)
    (hk : StrictMono F.k) (hkn : F.k F.N ≤ n) :
    ∑ j ∈ Finset.range (F.N + 1), F.sig j ^ 2 ≤ F.m.im ^ 2 * γ := by
  have e𝔪 : 1 / F.𝔪 = γ := by rw [h𝔪, one_div, inv_inv]
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ i, r i = remVar γ (gridTime F.g i) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ i : Fin n, F.g.stepVar γ i = r i - r (i + 1) := by
    intro i
    have h1 : (⟨min (i : ℕ) n, Nat.lt_succ_of_le (min_le_right _ n)⟩ : Fin (n + 1)) =
        i.castSucc := Fin.ext (min_eq_left i.isLt.le)
    have h2 : (⟨min ((i : ℕ) + 1) n, Nat.lt_succ_of_le (min_le_right _ n)⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (min_eq_left i.isLt)
    rw [hr, hr, GridNodes.stepVar]
    unfold gridTime
    rw [h1, h2]
  have h0 : ∀ i : Fin n, 0 ≤ F.g.stepVar γ i := fun i => by
    have h := F.g.strictMono (Fin.castSucc_lt_succ (i := i))
    have h3 : Real.exp (-F.g.time i.succ) ≤ Real.exp (-F.g.time i.castSucc) :=
      Real.exp_le_exp.2 (by linarith)
    unfold GridNodes.stepVar remVar
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left h3 hγ.le)
  have hv0 : ∀ j, 0 ≤ F.var j := fun j => by
    unfold Fr.var
    rw [e𝔪]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact h0 i
    · exact le_rfl
  have hsum : ∀ m, ∑ j ∈ Finset.range (m + 1), F.var j =
      ∑ i : Fin n, if (i : ℕ) < F.k m then F.g.stepVar γ i else 0 := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_one]
      unfold Fr.var
      rw [e𝔪]
      exact Finset.sum_congr rfl fun i _ => by simp only [Fr.lo, Nat.zero_le, true_and]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold Fr.var
      rw [e𝔪, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : F.k m ≤ F.k (m + 1) := hk.monotone (Nat.le_succ m)
      have elo : F.lo (m + 1) = F.k m := by simp only [Fr.lo]
      simp only [elo]
      by_cases hi : (i : ℕ) < F.k m
      · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
      · rw [ite_eq_right hi, zero_add]
        by_cases hi' : (i : ℕ) < F.k (m + 1)
        · rw [ite_eq_left ⟨by omega, hi'⟩, ite_eq_left hi']
        · rw [ite_eq_right fun h => hi' h.2, ite_eq_right hi']
  have htel : ∑ i : Fin n, (if (i : ℕ) < F.k F.N then F.g.stepVar γ i else 0) =
      r 0 - r (F.k F.N) := by
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < F.k F.N then r i - r (i + 1) else 0) n,
      ← Finset.sum_filter]
    have e : (Finset.range n).filter (fun i => i < F.k F.N) = Finset.range (F.k F.N) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e, Finset.sum_range_sub' r]
  have hr0 : r 0 = γ := by
    have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
      Fin.ext (Nat.zero_min n)
    rw [hr]
    unfold remVar gridTime
    rw [e, F.g.time_zero, neg_zero, Real.exp_zero, mul_one]
  have hr1 : 0 ≤ r (F.k F.N) := by
    rw [hr]
    unfold remVar
    exact mul_nonneg hγ.le (Real.exp_pos _).le
  have hsig : ∀ j, F.sig j ^ 2 = F.m.im ^ 2 * F.var j := fun j => by
    unfold Fr.sig
    rw [mul_pow, Real.sq_sqrt (hv0 j)]
  rw [Finset.sum_congr rfl fun j _ => hsig j, ← Finset.mul_sum, hsum, htel, hr0]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hr1) (sq_nonneg _)

/-- (32.5) [eq:L10] in physical units for a set `S` of supertiles:
`‖d_S^{abs}‖₁ ≤ u^{.02}𝔟^{b_j}B(S)/Y` and `‖d_S^{abs}‖₂² ≤ γB(S)`. -/
theorem abs_set {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} {u γ : ℝ} (hu : 1 ≤ u) {F : Fr n} (hF : F.OK (1 / 8))
    (hγ : 0 < γ ∧ F.𝔪 = γ⁻¹) (R : Reg L k np n (GridSpace (Site L) n Ωs) κ)
    (ω : GridSpace (Site L) n Ωs) (hk : 4 ≤ k ∧ k ≤ L) (q : ℕ)
    (hA : ∀ a : Tl k, ∃! A : Tl q, InSuper k q A a) (S : Finset (Tl q)) : open Classical in
    let X := Finset.univ.filter (InSet L k q S)
    let BS := ∑ A ∈ S, superSel F (selAct u) q R ω A
    ∑ x ∈ X, markAbs u F R ω x ≤ F.m.im⁻¹ * u ^ (0.02 : ℝ) * F.𝔟 ^ bjExp * BS ∧
      ∑ x ∈ X, markAbs u F R ω x ^ 2 ≤ γ * BS := by
  classical
  intro X BS
  obtain ⟨-, h𝔟, -, hY, hmono, hkn, -, hsig⟩ := hF
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < F.m.im := by linarith
  have hH : 0 ≤ selAct u := Real.rpow_nonneg hu0.le _
  have hbet : ∀ j, 0 < F.bet j := fun j => by
    unfold Fr.bet remVar
    have : 1 / F.𝔪 = γ := by rw [hγ.2, one_div, inv_inv]
    rw [this]
    exact mul_pos (pow_pos hY0 2) (mul_pos hγ.1 (Real.exp_pos _))
  have hsig0 : ∀ j, 0 ≤ F.sig j := fun j => by
    unfold Fr.sig
    exact mul_nonneg hY0.le (Real.sqrt_nonneg _)
  choose t ht using fun x : Site L => sums_tile (L := L) (k := k) (by omega : 1 ≤ k) x
  -- the displacement on the tiles above the threshold
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Site L → ℝ, ∀ j x, w j x =
      if selAct u < tcost L k (R.dv F natD ω j) (t x) then R.dv F natD ω j x else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = F.m.im⁻¹ * u ^ (0.02 : ℝ) * F.𝔟 ^ bjExp := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 hY0.le) (Real.rpow_nonneg hu0.le _))
      (Real.rpow_nonneg (by linarith) _)
  have hres : ∀ j ≤ F.N, ∀ x,
      |markRes F (selAct u) (selClip u F) natD R ω j x| ≤ C * w j x ^ 2 ∧
      |markRes F (selAct u) (selClip u F) natD R ω j x| ≤ F.m.im⁻¹ * (F.sig j * |w j x|) := by
    intro j hj x
    have hiff : (∃ a, InTile L k a x ∧ selAct u < tcost L k (R.dv F natD ω j) a) ↔
        selAct u < tcost L k (R.dv F natD ω j) (t x) :=
      ⟨fun ⟨a, ha, h⟩ => (ht x a).1 ha ▸ h, fun h => ⟨t x, (ht x _).2 rfl, h⟩⟩
    by_cases h : selAct u < tcost L k (R.dv F natD ω j) (t x)
    · have hθ : 0 < selClip u F j := mul_pos (Real.rpow_pos_of_pos hu0 _) (hbet j)
      obtain ⟨c1, c2⟩ := clip_entry hθ (fun z => F.sig j * R.dv F natD ω j z) x
      unfold markRes
      rw [ite_eq_left (hiff.2 h), hw, ite_eq_left h, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hY0.le), hC]
      refine ⟨?_, mul_le_mul_of_nonneg_left (c2.trans_eq ?_) (inv_nonneg.2 hY0.le)⟩
      · rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left (c1.trans ?_) (inv_nonneg.2 hY0.le)
        have e : (F.sig j * R.dv F natD ω j x) ^ 2 / selClip u F j =
            u ^ (0.02 : ℝ) * (F.sig j ^ 2 / F.bet j) * R.dv F natD ω j x ^ 2 := by
          unfold selClip
          rw [Real.rpow_neg hu0.le]
          have := (Real.rpow_pos_of_pos hu0 (0.02 : ℝ)).ne'
          have := (hbet j).ne'
          field_simp
        rw [e, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          (Real.rpow_nonneg hu0.le _)
        rw [div_le_iff₀ (hbet j)]
        exact hsig j hj
      · rw [abs_mul, abs_of_nonneg (hsig0 j)]
    · have e : markRes F (selAct u) (selClip u F) natD R ω j x = 0 := by
        unfold markRes
        exact ite_eq_right fun h' => h (hiff.1 h')
      rw [e, abs_zero, hw, ite_eq_right h, abs_zero, zero_pow two_ne_zero, mul_zero, mul_zero,
        mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  -- the squares of the displacement add to at most `B(S)`
  have hmass : ∑ x ∈ X, ∑ j ∈ Finset.range (F.N + 1), w j x ^ 2 ≤ BS := by
    obtain ⟨T, hT⟩ : ∃ T : Finset (Tl k),
        T = Finset.univ.filter fun a => ∃ A ∈ S, InSuper k q A a := ⟨_, rfl⟩
    have hmap : ∀ x ∈ X, t x ∈ T := fun x hx => by
      obtain ⟨A, hAS, a, hAa, hax⟩ := (Finset.mem_filter.1 hx).2
      rw [hT]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, A, hAS, (ht x a).1 hax ▸ hAa⟩
    have htile : ∀ a ∈ T, ∑ x ∈ X with t x = a, ∑ j ∈ Finset.range (F.N + 1), w j x ^ 2 ≤
        tileSel F (selAct u) R ω a := by
      intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsub : X.filter (fun x => t x = a) ⊆ Finset.univ.filter (InTile L k a) := fun x hx =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (ht x a).2 (Finset.mem_filter.1 hx).2.symm⟩
      have e : ∀ x ∈ X.filter (fun x => t x = a), w j x ^ 2 =
          if selAct u < tcost L k (R.dv F natD ω j) a then R.dv F natD ω j x ^ 2 else 0 := by
        intro x hx
        rw [hw, (Finset.mem_filter.1 hx).2]
        split_ifs
        · rfl
        · exact zero_pow two_ne_zero
      rw [Finset.sum_congr rfl e]
      unfold posPart
      split_ifs with h
      · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans_eq ?_
        unfold tcost
        rfl
      · exact Finset.sum_const_zero.le
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine (Finset.sum_le_sum htile).trans (sums_charge hH hA R ω T S fun a ha => ?_)
    rw [hT] at ha
    exact (Finset.mem_filter.1 ha).2
  constructor
  · rw [← hC]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hC0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold markAbs
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      (hres j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) x).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hγ.1.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : markAbs u F R ω x ≤
        F.m.im⁻¹ * ∑ j ∈ Finset.range (F.N + 1), F.sig j * |w j x| := by
      unfold markAbs
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        (hres j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) x).2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (F.N + 1)) F.sig fun j => |w j x|
    simp only [sq_abs] at h2
    have h3 : 0 ≤ ∑ j ∈ Finset.range (F.N + 1), w j x ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : 0 ≤ markAbs u F R ω x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine (pow_le_pow_left₀ h4 h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
      (sums_var hγ.1 hγ.2 hmono hkn) h3)) (sq_nonneg _)).trans_eq ?_
    have := hY0.ne'
    field_simp

/-! ### The local second norm -/

/-- A run of `m` consecutive sites of an axis meets at most two tiles when `km ≤ L`. -/
private theorem sums_axis {L k m : ℕ} [NeZero L] (hk : 1 ≤ k) (hkm : k * m ≤ L) (t : ZMod L) :
    ((Finset.range m).image fun i : ℕ => Host.tileOf L k (t + (i : ZMod L))).card ≤ 2 := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hmL : m ≤ L := (Nat.le_mul_of_pos_left m hk).trans hkm
  refine (Finset.card_le_card (t := {Host.tileOf L k t, (Host.tileOf L k t + 1) % k})
    fun b hb => ?_).trans Finset.card_le_two
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
  rw [Finset.mem_range] at hi
  have hj0 := (Host.tileOf_spec hk t).1
  have hj1 := (Host.tileOf_spec hk (t + (i : ZMod L))).1
  have htv := ZMod.val_lt t
  have hki : k * i + k ≤ k * m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left k hi
  have hv : (t + (i : ZMod L)).val = (t.val + i) % L := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hpos : 1 ≤ k * (t.val + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_ge (t.val + i) L with h | h
  · rw [Nat.mod_eq_of_lt h] at hv
    have e : k * (t.val + i + 1) = k * (t.val + 1) + k * i := by ring
    have a1 : Host.tileOf L k t ≤ Host.tileOf L k (t + (i : ZMod L)) := by
      unfold Host.tileOf
      rw [hv, e]
      exact Nat.div_le_div_right (by omega)
    have a2 : Host.tileOf L k (t + (i : ZMod L)) ≤ Host.tileOf L k t + 1 := by
      unfold Host.tileOf
      rw [hv, e, ← Nat.add_div_right _ hL0]
      exact Nat.div_le_div_right (by omega)
    rcases a1.eq_or_lt with a3 | a3
    · exact Or.inl a3.symm
    · have a4 : Host.tileOf L k (t + (i : ZMod L)) = Host.tileOf L k t + 1 := by omega
      right
      rw [← a4, Nat.mod_eq_of_lt hj1]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hv
    have a1 : Host.tileOf L k (t + (i : ZMod L)) = 0 := by
      unfold Host.tileOf
      rw [hv]
      refine Nat.div_eq_of_lt ?_
      have : k * (t.val + i - L + 1) ≤ k * i := Nat.mul_le_mul_left k (by omega)
      omega
    have a2 : k - 1 ≤ Host.tileOf L k t := by
      unfold Host.tileOf
      rw [Nat.le_div_iff_mul_le hL0, Nat.sub_mul, one_mul]
      have e : k * (L + 1) ≤ k * (t.val + 1) + k * i := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_succ] at e
      omega
    have a3 : Host.tileOf L k t + 1 = k := by omega
    right
    rw [a1, a3, Nat.mod_self]

/-- The local second norm, the premise (23.1) [eq:localdiag] for the marked residual of every mask:
a unit square meets at most four tiles, so with charges at most `a_capu` the constant is
`4a_cap`. -/
theorem abs_local (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω → ∀ (acap h : ℝ) (q : ℕ), 0 ≤ acap → 0 < h → h ^ 2 = u * γ →
    1 ≤ h * Host.tileLen L k → (∀ a : Tl k, ∃! A : Tl q, InSuper k q A a) →
    (∀ A : Tl q, superSel F (selAct u) q R ω A ≤ acap * u) → ∀ M : Finset (Tl k),
      LocalDiag h (4 * acap) (glueDiag F (R.read M) M ω) := by
  obtain ⟨u₁, h1, H1⟩ := reg_mask CP C₁ L₀ hCP hC₁ hL
  obtain ⟨u₂, -, H2⟩ := frame_ok L₀ hL
  refine ⟨max u₁ u₂, h1.trans (le_max_left _ _), ?_⟩
  intro u γ hu n L k np _ _ _ Ωs _ κ F R ω hP acap h q hac hh hsq hlen hA hcap M x m _ _ hhm
  classical
  have g1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have g2 : u₂ ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := h1.trans g1
  obtain ⟨hk, hkL, -⟩ := hP.tiles
  have hk1 : 1 ≤ k := by omega
  have hγ := hP.frame.var
  -- the square has at most `N_t` sites on a side
  have hmN : m ≤ Host.tileLen L k := by
    exact_mod_cast le_of_mul_le_mul_left (hhm.trans hlen) hh
  have hkm : k * m ≤ L := (Nat.mul_le_mul_left k hmN).trans (Nat.mul_div_le L k)
  choose t ht using fun y : Site L => sums_tile (L := L) (k := k) hk1 y
  have hcover := hA
  choose sp hsp _ using hA
  obtain ⟨S, hS⟩ : ∃ S : Finset (Tl q), S = (Packet.latBox x m m).image fun y => sp (t y) :=
    ⟨_, rfl⟩
  -- the square meets at most four tiles
  have hcard : S.card ≤ 4 := by
    have e1 : S = ((Packet.latBox x m m).image t).image sp := by
      rw [hS, Finset.image_image]
      rfl
    have e2 : (((Packet.latBox x m m).image t).image ix).card ≤ 4 := by
      have hsub : ((Packet.latBox x m m).image t).image ix ⊆
          ((Finset.range m).image fun i : ℕ => Host.tileOf L k (x.1 + (i : ZMod L))) ×ˢ
            (Finset.range m).image fun i : ℕ => Host.tileOf L k (x.2 + (i : ZMod L)) := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
        unfold Packet.latBox at hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_product] at hi ⊢
        have h3 := (ht (x.1 + (i.1 : ZMod L), x.2 + (i.2 : ZMod L)) _).2 rfl
        exact ⟨Finset.mem_image.2 ⟨i.1, hi.1, h3.1⟩, Finset.mem_image.2 ⟨i.2, hi.2, h3.2⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (sums_axis hk1 hkm x.1) (sums_axis hk1 hkm x.2)
    have hix : Function.Injective (ix (k := k)) := fun a b h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    rw [Finset.card_image_of_injective _ hix] at e2
    rw [e1]
    exact Finset.card_image_le.trans e2
  have hbox : Packet.latBox x m m ⊆ Finset.univ.filter (InSet L k q S) := fun y hy => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, sp (t y), ?_, t y, hsp _, (ht y _).2 rfl⟩
    rw [hS]
    exact Finset.mem_image.2 ⟨y, hy, rfl⟩
  have habs := (abs_set hu1 (H2 u γ n F g2 hP.frame).1 ⟨hγ.1, hγ.2.2⟩ R ω ⟨hk, by omega⟩ q
    hcover S).2
  have hq : ∀ y, glueDiag F (R.read M) M ω y ^ 2 ≤ markAbs u F R ω y ^ 2 := fun y => by
    refine sq_le_sq' ?_ ?_ <;> rw [(H1 u γ g1 n L k np Ωs κ F R ω hP M).2 y] <;> split_ifs
    · unfold markAbs
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => neg_abs_le _
    · exact neg_nonpos.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · exact Finset.sum_le_sum fun j _ => le_abs_self _
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBS : ∑ A ∈ S, superSel F (selAct u) q R ω A ≤ 4 * (acap * u) := by
    refine (Finset.sum_le_card_nsmul S _ _ fun A _ => hcap A).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hac (by linarith))
  calc ∑ y ∈ Packet.latBox x m m, glueDiag F (R.read M) M ω y ^ 2
      ≤ ∑ y ∈ Packet.latBox x m m, markAbs u F R ω y ^ 2 := Finset.sum_le_sum fun y _ => hq y
    _ ≤ ∑ y ∈ Finset.univ.filter (InSet L k q S), markAbs u F R ω y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hbox fun _ _ _ => sq_nonneg _
    _ ≤ γ * ∑ A ∈ S, superSel F (selAct u) q R ω A := by convert habs
    _ ≤ γ * (4 * (acap * u)) := mul_le_mul_of_nonneg_left hBS hγ.1.le
    _ = 4 * acap * h ^ 2 := by rw [hsq]; ring

end AndersonEdge
