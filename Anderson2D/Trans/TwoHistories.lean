module

public import Anderson2D.Inner.ExactEq
public import Anderson2D.Inner.TwoHistories
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.Run

/-!
# Two histories with the same warm data

The difference of the two reference matrices is the native diagonal on the patch plus a remote
change. This is (33.15) [low:I:11] in the range of §34, §34.4 [trn:comparison].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### The base matrices and the outstanding residuals -/

section Base

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The accepted change at the end of leg `i < J` is the change of the light components of level
`i + 1` that pass, so with the next outstanding set it makes up the last one. -/
private theorem twoHist_restore (R : LegRun L n Ωs)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {θ : ℕ → ℝ} {J : ℕ}
    (hC : CompGen R rs gd θ J) (ω : GridSpace (Site L) n Ωs) {i : ℕ} (hi : i < J) :
    (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) i) =
      (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) (i + 1)) + R.Δacc i ω := by
  classical
  obtain ⟨hnc, hc⟩ := hC.2.2 (i + 1) (by omega) hi
  simp only [Nat.add_sub_cancel] at hnc hc
  set D := gd ω with hD
  set F : ℕ → Finset (TileIndex N₁ N₂) → Prop := fun j P => ¬ Tests R rs (θ j) ω j P with hF
  set O := D.out F i with hO
  set O₁ := D.out F (i + 1) with hO₁
  set T := (comps (D.act (i + 1)) O).filter fun P =>
    D.Light (i + 1) P ∧ Tests R rs (θ (i + 1)) ω (i + 1) P with hT
  have hacc : R.Δacc i ω = ∑ P ∈ T, (rs ω).Δ P := by
    have hP : ∀ P : Finset (TileIndex N₁ N₂),
        (if R.acc i (Fintype.equivFin (Finset (TileIndex N₁ N₂)) P : ℕ) ω then
          R.comp i (Fintype.equivFin (Finset (TileIndex N₁ N₂)) P : ℕ) ω else 0) =
        if P ∈ T then (rs ω).Δ P else 0 := by
      intro P
      obtain ⟨c1, c2, c3⟩ := hc P ω
      by_cases he : D.Elig F (i + 1) P
      · rw [ite_eq_left he] at c1 c2
        rw [c1, c2] at c3
        rw [c1]
        have he' := he
        unfold GraphData.Elig at he'
        rw [Nat.add_sub_cancel] at he'
        refine if_congr ?_ rfl rfl
        rw [c3, hT, Finset.mem_filter]
        exact ⟨fun h => ⟨he'.1, he'.2, h⟩, fun h => h.2.2⟩
      · rw [ite_eq_right he] at c1
        rw [c1, ite_self, ite_eq_right]
        intro hPT
        refine he ?_
        unfold GraphData.Elig
        rw [Nat.add_sub_cancel]
        have h := Finset.mem_filter.1 hPT
        exact ⟨h.1, h.2.1⟩
    unfold LegRun.Δacc
    rw [Finset.sum_filter, hnc, ← Fin.sum_univ_eq_sum_range (fun c => if R.acc i c ω then
      R.comp i c ω else 0), ← Equiv.sum_comp (Fintype.equivFin (Finset (TileIndex N₁ N₂))),
      Finset.sum_congr rfl fun P _ => hP P, Finset.sum_ite_mem, Finset.univ_inter]
  have hU : T.biUnion id = O \ O₁ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨P, hP, hx⟩
      obtain ⟨hPc, hl, ht⟩ := Finset.mem_filter.1 hP
      refine ⟨graphs_subset hPc hx, fun h1 => ?_⟩
      have h2 := ((D.graphs_mem_out_succ _ i).1 h1).2
      rw [← hO, graphs_eq_compOf hPc hx] at h2
      rcases h2 with h2 | h2
      · exact h2 hl
      · exact h2 ht
    · rintro ⟨hx, h1⟩
      refine ⟨compOf (D.act (i + 1)) O x, Finset.mem_filter.2
        ⟨graphs_mem_comps.2 ⟨x, hx, rfl⟩, ?_⟩, graphs_self_mem _ hx⟩
      have h2 : ¬ (¬ D.Light (i + 1) (compOf (D.act (i + 1)) O x) ∨
          F (i + 1) (compOf (D.act (i + 1)) O x)) :=
        fun h2 => h1 ((D.graphs_mem_out_succ _ i).2 ⟨hx, h2⟩)
      rw [not_or, not_not] at h2
      exact ⟨h2.1, not_not.1 h2.2⟩
  have hd : (T : Set (Finset (TileIndex N₁ N₂))).PairwiseDisjoint id := by
    intro P hP Q hQ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [← graphs_eq_compOf (Finset.mem_filter.1 hP).1 hx,
      ← graphs_eq_compOf (Finset.mem_filter.1 hQ).1 hx']
  have hsum : (rs ω).Δ (O \ O₁) = ∑ P ∈ T, (rs ω).Δ P := by
    unfold Resid.Δ
    rw [← hU, Finset.sum_biUnion hd]
    rfl
  have hsub : O₁ ⊆ O := D.graphs_out_anti _ (Nat.le_succ i)
  rw [hacc, ← hsum, add_comm]
  exact (Finset.sum_sdiff hsub).symm

/-- Up to the level `J` the base matrix of a leg plus the outstanding residuals does not depend on
the leg. -/
private theorem twoHist_base (R : LegRun L n Ωs) (hR : R.OK)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {θ : ℕ → ℝ} {J : ℕ}
    (hC : CompGen R rs gd θ J) (ω : GridSpace (Site L) n Ωs) {j : ℕ} (hj : j ≤ J) :
    (R.leg j).H0 ω + (rs ω).Δ ((gd ω).out (fun i P => ¬ Tests R rs (θ i) ω i P) j) =
      (R.leg 0).H0 ω + (rs ω).Δ ((gd ω).out (fun i P => ¬ Tests R rs (θ i) ω i P) 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega), twoHist_restore R hC ω (Nat.lt_of_succ_le hj), hR.2.2.2.2.1]
    abel

end Base

/-! ### The residuals off a component -/

section Far

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
  {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of a set of supertiles is real symmetric. -/
private theorem twoHist_realSym (hr : ResidOK D₂ M K tile C r) (P : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ P) := by
  refine Finset.sum_induction _ RealSym (fun A B hA hB => ?_)
    ⟨isHermitian_zero, fun _ _ => rfl⟩ fun A _ => ?_
  · exact ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩
  · have h1 : RealSym (rdiag (r.dg A)) := by
      refine ⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _),
        fun x z => ?_⟩
      rw [rdiag, diagonal_apply]
      split_ifs <;> simp
    have h2 := (hr A).2.1
    exact ⟨h2.1.add h1.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, h2.2, h1.2, add_zero]⟩

/-- A nonzero entry of the change of a set lies in one supertile of the set. -/
private theorem twoHist_tile (hr : ResidOK D₂ M K tile C r) {P : Finset (TileIndex N₁ N₂)}
    {x z : Site L} (h : r.Δ P x z ≠ 0) : ∃ A ∈ P, tile x = A ∧ tile z = A := by
  unfold Resid.Δ at h
  rw [Matrix.sum_apply] at h
  obtain ⟨A, hA, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, -, ht, h1, h2, -⟩ := hr A
  have h0 : ∀ x z, x ∉ r.cells A ∨ z ∉ r.cells A → (r.lr A + rdiag (r.dg A)) x z = 0 := by
    intro x z h
    rw [Matrix.add_apply, h1 x z h, zero_add, rdiag, diagonal_apply]
    split_ifs with hxz
    · subst hxz
      rw [h2 x (h.elim id id), Complex.ofReal_zero]
    · rfl
  have hx : x ∈ r.cells A := by_contra fun hx => hne (h0 x z (Or.inl hx))
  have hz : z ∈ r.cells A := by_contra fun hz => hne (h0 x z (Or.inr hz))
  exact ⟨A, hA, ht x hx, ht z hz⟩

end Far

/-- No edge leaves a component. -/
private theorem twoHist_sep {α : Type*} {G : SimpleGraph α} {X S : Finset α}
    (hS : S ∈ comps G X) {A B : α} (hA : A ∈ X) (hA' : A ∉ S) (hB : B ∈ S) : ¬ G.Adj B A := by
  intro hadj
  have h1 := graphs_compOf_adj (graphs_subset hS hB) hA hadj
  rw [graphs_eq_compOf hS hB] at h1
  exact hA' (h1 ▸ graphs_self_mem G hA)

/-- The torus distance is symmetric. -/
private theorem twoHist_torusDist_comm {L : ℕ} [NeZero L] (x y : Site L) :
    torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- Two native matrices differ by `Y` times the difference of the potentials, on the diagonal. -/
private theorem twoHist_ctNative_sub {L : ℕ} [NeZero L] (Y u : ℝ) (v w : Site L → ℝ) :
    ctNative Y u v - ctNative Y u w = rdiag fun z => Y * (v z - w z) := by
  ext a b
  simp only [ctNative, Sampling.torusHam, rdiag, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.add_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- A bound of the operator on vectors bounds the operator norm. -/
private theorem twoHist_norm_le {L : ℕ} [NeZero L] {A : Matrix (Site L) (Site L) ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hA : OpNormLe A t) : ‖A‖ ≤ t := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun v => ?_
  have h := hA v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact h

/-- (33.15) [low:I:11] for two realizations of the base matrices and of the outstanding sets, in
both of which `S` is a component of one graph joining the supertiles at distance at most `ρ`: the
two references differ by the difference of the native matrices plus a change at distance greater
than `ρ` from the support of `S`. -/
private theorem twoHist_core {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
    {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}
    (hr : ResidOK D₂ M K tile C r) {G : SimpleGraph (TileIndex N₁ N₂)} {ρ : ℝ}
    (hG : ∀ A A', A ≠ A' → (∃ x z, tile x = A ∧ tile z = A' ∧ (torusDist x z : ℝ) ≤ ρ) →
      G.Adj A A')
    {O O' O₀ S : Finset (TileIndex N₁ N₂)} (hS : S ∈ comps G O) (hS' : S ∈ comps G O')
    {B B' B₀ B₀' Hn Hn' Hr Hr' : Matrix (Site L) (Site L) ℂ}
    (h : Hn = Hr + r.Δ O) (h' : Hn' = Hr' + r.Δ O')
    (hb : B + r.Δ O = B₀ + r.Δ O₀) (hb' : B' + r.Δ O' = B₀' + r.Δ O₀)
    {t : ℝ} (hB : ‖B‖ ≤ t) (hB' : ‖B'‖ ≤ t) (hB₀ : ‖B₀‖ ≤ t) (hB₀' : ‖B₀'‖ ≤ t) :
    ∃ Dfar : Matrix (Site L) (Site L) ℂ, RealSym Dfar ∧ ‖Dfar‖ ≤ 4 * t ∧
      (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ r.supp S, ρ < torusDist z y ∧ ρ < torusDist z' y) ∧
      Hr - Hr' = (Hn - Hn') + Dfar := by
  have hSO := graphs_subset hS
  have hSO' := graphs_subset hS'
  refine ⟨r.Δ (O' \ S) - r.Δ (O \ S), ?_, ?_, ?_, ?_⟩
  · have ha := twoHist_realSym hr (O' \ S)
    have hb := twoHist_realSym hr (O \ S)
    exact ⟨ha.1.sub hb.1, fun x z => by
      rw [Matrix.sub_apply, Complex.sub_im, ha.2, hb.2, sub_zero]⟩
  · have hD : r.Δ (O' \ S) - r.Δ (O \ S) = (B - B') - (B₀ - B₀') := by
      have hsd : r.Δ (O' \ S) - r.Δ (O \ S) = r.Δ O' - r.Δ O := by
        unfold Resid.Δ
        rw [← Finset.sum_sdiff hSO, ← Finset.sum_sdiff hSO']
        abel
      rw [hsd, eq_sub_of_add_eq' hb, eq_sub_of_add_eq' hb']
      abel
    rw [hD]
    refine (norm_sub_le _ _).trans ?_
    have h3 := (norm_sub_le B B').trans (add_le_add hB hB')
    have h4 := (norm_sub_le B₀ B₀').trans (add_le_add hB₀ hB₀')
    linarith
  · intro z z' hz y hy
    obtain ⟨A₁, hA₁, hyA⟩ := Finset.mem_biUnion.1 hy
    have hty : tile y = A₁ := (hr A₁).2.2.1 y hyA
    have hfar : ∀ A (X : Finset (TileIndex N₁ N₂)), S ∈ comps G X → A ∈ X \ S →
        ∀ w : Site L, tile w = A → ρ < torusDist w y := by
      intro A X hX hA w hw
      obtain ⟨hAX, hAS⟩ := Finset.mem_sdiff.1 hA
      refine lt_of_not_ge fun hd => twoHist_sep hX hAX hAS hA₁
        (hG A₁ A (fun e => hAS (e ▸ hA₁)) ⟨y, w, hty, hw, ?_⟩)
      rwa [twoHist_torusDist_comm]
    by_cases hz' : r.Δ (O' \ S) z z' = 0
    · have hz0 : r.Δ (O \ S) z z' ≠ 0 := fun h0 => hz (by
        rw [Matrix.sub_apply, hz', h0, sub_zero])
      obtain ⟨A, hA, htz, htz'⟩ := twoHist_tile hr hz0
      exact ⟨hfar A O hS hA z htz, hfar A O hS hA z' htz'⟩
    · obtain ⟨A, hA, htz, htz'⟩ := twoHist_tile hr hz'
      exact ⟨hfar A O' hS' hA z htz, hfar A O' hS' hA z' htz'⟩
  · exact inner_twoHist_alg (fun A => r.lr A + rdiag (r.dg A)) hSO hSO' h h'

/-- The comparison of two histories of one evolution, given its native matrix at the returns. -/
private theorem twoHist_host {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}
    (hOK : h.OK lo pr e M)
    (H : ∀ ω ∈ h.warm ∩ h.Untr, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → h.Reach ω j →
      ctNative h.Y h.u (h.v ω (h.R.ret j)) =
        h.Href ω (j - 1) (h.R.ret j) + (h.rs ω).Δ (h.outAt pr M ω (j - 1))) :
    ∀ j, 2 ≤ j → j ≤ lvJ pr M + 500 →
    ∀ ω ∈ h.warm ∩ h.Untr, ∀ ω' ∈ h.warm ∩ h.Untr, h.Reach ω j → h.Reach ω' j → h.rs ω = h.rs ω' →
    ∀ S ∈ h.inAt pr M ω j, S ∈ h.inAt pr M ω' j → ∀ x : Site h.L,
    (∀ z, z ∉ insert x (h.nb M ω S) → h.v ω (h.R.ret j) z = h.v ω' (h.R.ret j) z) →
    ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧ ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
      (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
        Real.exp (10 * lvT pr M j) < torusDist z y ∧
          Real.exp (10 * lvT pr M j) < torusDist z' y) ∧
      h.Href ω (j - 1) (h.R.ret j) - h.Href ω' (j - 1) (h.R.ret j) =
        rdiag (fun z => h.Y * (h.v ω (h.R.ret j) z - h.v ω' (h.R.ret j) z)) + Dfar := by
  intro j hj2 hj ω hω ω' hω' hr hr' hrs S hS hS' x _
  have h1 : ctNative h.Y h.u (h.v ω (h.R.ret j)) =
      h.Href ω (j - 1) (h.R.ret j) + (h.rs ω).Δ (h.outAt pr M ω (j - 1)) :=
    H ω hω j (by omega) hj hr
  have h2 : ctNative h.Y h.u (h.v ω' (h.R.ret j)) =
      h.Href ω' (j - 1) (h.R.ret j) + (h.rs ω').Δ (h.outAt pr M ω' (j - 1)) :=
    H ω' hω' j (by omega) hj hr'
  rw [← hrs] at h2
  have hgd : h.gdT pr M ω' = h.gdT pr M ω := by
    unfold TrnHost.gdT
    rw [hrs]
  have h0 : h.outAt pr M ω' 0 = h.outAt pr M ω 0 := by
    ext A
    unfold TrnHost.outAt
    rw [GraphData.graphs_mem_out_zero, GraphData.graphs_mem_out_zero]
    change 0 < (h.rs ω').B A ↔ 0 < (h.rs ω).B A
    rw [hrs]
  have hb : (h.R.leg (j - 1)).H0 ω + (h.rs ω).Δ (h.outAt pr M ω (j - 1)) =
      (h.R.leg 0).H0 ω + (h.rs ω).Δ (h.outAt pr M ω 0) :=
    twoHist_base h.R hOK.coh hOK.comp ω (by omega)
  have hb' : (h.R.leg (j - 1)).H0 ω' + (h.rs ω').Δ (h.outAt pr M ω' (j - 1)) =
      (h.R.leg 0).H0 ω' + (h.rs ω').Δ (h.outAt pr M ω' 0) :=
    twoHist_base h.R hOK.coh hOK.comp ω' (by omega)
  rw [← hrs, h0] at hb'
  have hS1 : S ∈ comps ((h.gdT pr M ω).act j) (h.outAt pr M ω (j - 1)) := hS
  have hS2 : S ∈ comps ((h.gdT pr M ω').act j) (h.outAt pr M ω' (j - 1)) := hS'
  rw [hgd] at hS2
  have hnorm : ∀ (ω : h.Ω) (i : ℕ),
      ‖(h.R.leg i).H0 ω‖ ≤ ((h.L : ℝ) ^ 2) ^ lo.aH := by
    obtain ⟨Ng, hN⟩ := hOK.hyps
    exact fun ω i => twoHist_norm_le (Real.rpow_nonneg (sq_nonneg _) _) ((hN i).2.2.2.1 ω).2
  obtain ⟨Dfar, hR, hn, hfar, heq⟩ := twoHist_core (hOK.resid ω hω.1).1
    (G := (h.gdT pr M ω).act j) (ρ := Real.exp (10 * lvT pr M j))
    (fun A A' hne hnear => Or.inl ((hOK.edges.2.2 j hj2 A A').2 ⟨hne, hnear⟩))
    hS1 hS2 h1 h2 hb hb' (hnorm ω _) (hnorm ω' _) (hnorm ω 0) (hnorm ω' 0)
  refine ⟨Dfar, hR, hn, hfar, ?_⟩
  rw [heq]
  exact congrArg (· + Dfar) (twoHist_ctNative_sub h.Y h.u _ _)

/-- The comparison of two histories with the same warm data whose native potentials agree off the
patch and one further site: the reference matrices differ by the native diagonal on the patch and
a remote change. -/
theorem trn_twoHist' (lo : TrnLow) (hlo : lo.OK)
    : ForTrn' lo fun lo pr _ M h => ∀ j, 2 ≤ j → j ≤ lvJ pr M + 500 →
    ∀ ω ∈ h.warm ∩ h.Untr, ∀ ω' ∈ h.warm ∩ h.Untr, h.Reach ω j → h.Reach ω' j → h.rs ω = h.rs ω' →
    ∀ S ∈ h.inAt pr M ω j, S ∈ h.inAt pr M ω' j → ∀ x : Site h.L,
    (∀ z, z ∉ insert x (h.nb M ω S) → h.v ω (h.R.ret j) z = h.v ω' (h.R.ret j) z) →
    ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧ ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
      (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
        Real.exp (10 * lvT pr M j) < torusDist z y ∧
          Real.exp (10 * lvT pr M j) < torusDist z' y) ∧
      h.Href ω (j - 1) (h.R.ret j) - h.Href ω' (j - 1) (h.R.ret j) =
        rdiag (fun z => h.Y * (h.v ω (h.R.ret j) z - h.v ω' (h.R.ret j) z)) + Dfar := by
  exact InLow.mono (trn_native_id' lo hlo) fun kt _ c _ pr _ _ H h hOK =>
    twoHist_host (lo := lo.warm kt c pr.H₂) hOK (H h hOK).2

end Anderson2D.Trans
