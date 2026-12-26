module

public import Anderson2D.Host.Transfer
public import AndersonEdge.Glue.Assign
public import AndersonEdge.Glue.Cells
public import AndersonEdge.Glue.Prim

/-!
# The patched root and its bounds on the host

§25.3 [sub:common-path-3]: the primary roots agree on the overlaps, the patched field is close to a
positive root of the host, and the gap, the moments, the weighted mixed norms and the form on cells
pass from the primary squares to the host.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Spatial
open Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np : ℕ} [NeZero L] [NeZero np]

/-- The premises of the patching of §25.3 [sub:common-path-3] at one point: the host matrix `H` and
the primary matrices `Hp a` with their roots `νp a`, bounded by `Z`, equal on every shared
window. -/
structure HostIn (L k np : ℕ) [NeZero L] [NeZero np] (Z K β : ℝ) (w : ℂ) (𝔟 : ℝ) (c : PrimCst)
    (Mo : ℕ) (am ap : ℝ) {ι : Tl k → Type} {kk : ∀ a, ι a → ℕ}
    (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) (H : Matrix (Site L) (Site L) ℂ)
    (Hp : Tl k → Matrix (Site np) (Site np) ℂ) (νp : Tl k → Site np → ℂ) : Prop where
  /-- The scales. -/
  scale : 0 < β ∧ β⁻¹ ≤ Z ∧ 1 ≤ K / β ∧ K / β ≤ Z
  /-- The center. -/
  center : w.im = 1
  /-- The host matrix. -/
  host : RealSym H ∧ Host.RangeLe H Z ∧ Host.RowSumLe H Z
  /-- The ranges of the primary matrices. -/
  range : ∀ a, Host.RangeLe (Hp a) Z ∧ Host.RowSumLe (Hp a) Z
  /-- The bounds on the primary squares. -/
  prim : ∀ a, PrimEnd K β w 𝔟 c Mo am ap (S₀ a) (Hp a) (νp a)
  /-- The agreement on the windows. -/
  agree : ∀ a x z, Host.inWindow L k (ix a) x → Host.inWindow L k (ix a) z →
    Hp a (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) = H x z

/-- The positive root `ν` of the host with the gap `ε`, and its distance `e^{−Z⁵}` to the primary
roots near their tiles, §25.3 [sub:common-path-3]. -/
structure HostRoot (L k np : ℕ) [NeZero L] [NeZero np] (Z β : ℝ) (w : ℂ) (ε : ℝ)
    (H : Matrix (Site L) (Site L) ℂ) (νp : Tl k → Site np → ℂ) (ν : Site L → ℂ) : Prop where
  /-- The positive root. -/
  root : IsPositiveRoot H 0 β ν
  /-- The field is close to the center. -/
  near : ∀ x, ‖ν x - w‖ ≤ ε
  /-- The gap. -/
  gap : AnalyticGap (analyticQ (Host.green H β ν) β) ε
  /-- The comparison with the primary roots. -/
  close : ∀ (a : Tl k) (x : Site L), Host.NearTile L k (ix a) (Host.tileLen L k / 3) x →
    ‖ν x - νp a (Host.primEmb L k np (ix a) x)‖ ≤ Real.exp (-Z ^ 5)

/-! ### Entries of the installed corrections -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function of a real matrix is symmetric. -/
private theorem patch_cfc_symm (f : ℝ → ℝ) (A : Matrix ι ι ℝ) : (cfc f A)ᵀ = cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

/-- A function with `f(0) = 0` of a matrix with a zero row has that row zero. -/
private theorem patch_cfc_row {A : Matrix ι ι ℝ} {f : ℝ → ℝ} (hf : f 0 = 0) {x : ι}
    (hx : ∀ u, A x u = 0) (z : ι) : cfc f A x z = 0 := by
  by_cases hA : IsSelfAdjoint A
  · have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
    have h : cfc f A = cfc (fun t => t * (f t / t)) A := by
      refine cfc_congr fun t _ => ?_
      by_cases ht : t = 0
      · simp [ht, hf]
      · field_simp
    rw [h, cfc_mul (fun t => t) (fun t => f t / t) A continuousOn_id (hfin.continuousOn _),
      cfc_id' ℝ A hA, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [hx u, zero_mul]
  · rw [cfc_apply_of_not_predicate A hA, Matrix.zero_apply]

/-- The installation in a metric with a zero row has that row zero. -/
private theorem patch_install_row {V Φ : Matrix ι ι ℝ} {x : ι} (hx : ∀ u, V x u = 0) (z : ι) :
    Anderson2D.CommonJump.install V Φ x z = 0 := by
  have hf : (fun t : ℝ => (Real.sqrt t)⁻¹) 0 = 0 := by simp
  unfold Anderson2D.CommonJump.install
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun u _ => by rw [patch_cfc_row hf hx, zero_mul]

/-- The installation in a metric with a zero row has that column zero. -/
private theorem patch_install_col {V Φ : Matrix ι ι ℝ} {z : ι} (hz : ∀ u, V z u = 0) (x : ι) :
    Anderson2D.CommonJump.install V Φ x z = 0 := by
  have hf : (fun t : ℝ => (Real.sqrt t)⁻¹) 0 = 0 := by simp
  unfold Anderson2D.CommonJump.install
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  have h : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V u z = 0 := by
    rw [← transpose_apply (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V), patch_cfc_symm]
    exact patch_cfc_row hf hz u
  rw [h, mul_zero]

end Block

section Corr

variable {l : ℕ} [NeZero l] {Ω κ : Type}

/-- The installed correction vanishes between two cells. -/
private theorem patch_corr_zero (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω) {x z : Site l}
    (h : c.cell j x ≠ c.cell j z) : stageCorrE' c j ω x z = 0 := by
  classical
  rw [stageCorrE', Matrix.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : c.cell j x = q
  · refine patch_install_col (fun u => ?_) x
    simp only [cellBlock, of_apply]
    exact ite_eq_right fun hu => h (hq.trans hu.1.symm)
  · refine patch_install_row (fun u => ?_) z
    simp only [cellBlock, of_apply]
    exact ite_eq_right fun hu => hq hu.1

/-- The installed correction of symmetric blocks is symmetric. -/
private theorem patch_corr_symm (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω)
    (hs : ∀ x, (c.Φ j ω (c.cell j x)).IsSymm) : (stageCorrE' c j ω)ᵀ = stageCorrE' c j ω := by
  classical
  rw [stageCorrE', Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
  have h : (1 / 2 : ℝ) • (c.Φ j ω (c.cell j x) + (c.Φ j ω (c.cell j x))ᵀ) =
      c.Φ j ω (c.cell j x) := by
    rw [(hs x).eq, ← two_smul ℝ, smul_smul]
    norm_num
  rw [h]
  simp only [Anderson2D.CommonJump.install, transpose_mul, patch_cfc_symm, (hs x).eq,
    Matrix.mul_assoc]

end Corr

/-! ### The host matrix -/

/-- The entries of the hopping matrix are real. -/
private theorem patch_hopping_im {l : ℕ} [NeZero l] (x z : Site l) :
    (Anderson2D.hopping l x z).im = 0 := by
  simp only [Anderson2D.hopping, of_apply]
  split_ifs <;> simp

/-- The host matrix of a rule with symmetric blocks is real symmetric. -/
private theorem patch_host_real {Ω κ I : Type} {n : ℕ} (A : Asg L k np n Ω κ I) (Y : ℝ) (F : Fr n)
    (ω : Ω) (hs : ∀ j x, (A.c.Φ j ω (A.c.cell j x)).IsSymm) : RealSym (A.host Y F ω) := by
  obtain ⟨X, hX⟩ : ∃ X : Site L → ℝ,
      X = gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.G ω)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Site L → Site L → ℝ,
      E = fun x z => ∑ j ∈ Finset.range (F.N + 1), stageCorrE' A.c j ω x z := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Site L → Site L → ℝ, M = fun x z => Y * ((Anderson2D.hopping L x z).re +
      F.m.im⁻¹ * E x z + (if x = z then X x else 0) - F.E * (if x = z then 1 else 0)) :=
    ⟨_, rfl⟩
  have hH : ∀ x z, A.host Y F ω x z = (M x z : ℂ) := by
    intro x z
    have hop : Anderson2D.hopping L x z = ((Anderson2D.hopping L x z).re : ℂ) :=
      Complex.ext (by simp) (by simp [patch_hopping_im])
    rw [Asg.host, host_ref_apply, ← hX]
    simp only [hM, hE]
    conv_lhs => rw [hop]
    split_ifs <;> push_cast <;> ring
  have hsym : ∀ x z, M x z = M z x := by
    intro x z
    have h1 : Anderson2D.hopping L x z = Anderson2D.hopping L z x := by
      have h := congrFun (congrFun (Anderson2D.Stage.hopping_transpose_eq (l := L)) z) x
      rwa [transpose_apply] at h
    have h2 : E x z = E z x := by
      simp only [hE]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := congrFun (congrFun (patch_corr_symm A.c j ω (hs j)) z) x
      rwa [transpose_apply] at h
    simp only [hM]
    rw [h1, h2]
    by_cases h : x = z
    · subst h
      ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h)]
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · rw [hH z x, hH x z, Complex.star_def, Complex.conj_ofReal, hsym]
  · rw [hH x z, Complex.ofReal_im]

/-- An entry of the host matrix is zero when the two sites are apart and in different cells. -/
private theorem patch_host_zero {Ω κ I : Type} {n : ℕ} (A : Asg L k np n Ω κ I) (Y : ℝ) (F : Fr n)
    (ω : Ω) {x z : Site L} (hd : 1 < Anderson2D.torusDist x z)
    (hc : ∀ j, A.c.cell j x ≠ A.c.cell j z) : A.host Y F ω x z = 0 := by
  have hxz : x ≠ z := by
    rintro rfl
    simp [Anderson2D.torusDist, Anderson2D.cyclicDist] at hd
  have hop : Anderson2D.hopping L x z = 0 := by
    by_contra h
    exact absurd (host_hopping_range h) (not_le.2 hd)
  rw [Asg.host, host_ref_apply, hop,
    Finset.sum_eq_zero fun j _ => patch_corr_zero A.c j ω (hc j), ite_eq_right hxz,
    ite_eq_right hxz]
  simp

/-- On one axis the map into the primary square keeps the distance of two window coordinates up to
the tile length. -/
private theorem patch_axis_dist (hk : 4 ≤ k) (hT : 2 ≤ Host.tileLen L k)
    (hnp : np = 6 * Host.tileLen L k) (i : ℕ) {s t : ZMod L}
    (hs : (s - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i)
    (ht : (t - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i) :
    min (Anderson2D.cyclicDist s t) (Host.tileLen L k) ≤
      Anderson2D.cyclicDist (Host.axisEmb L k np i s) (Host.axisEmb L k np i t) := by
  obtain ⟨-, w2, -⟩ := Host.winLen_bounds (L := L) hk i
  obtain ⟨S, hS⟩ : ∃ S : ZMod L, S = (Host.tileStart L k ((i : ℤ) - 1) : ZMod L) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (np - Host.winLen L k i) / 2 := ⟨_, rfl⟩
  unfold Host.axisEmb
  rw [← hS] at hs ht ⊢
  rw [← hp]
  have key : ∀ a b : ZMod L, (a - S).val < Host.winLen L k i → (b - S).val < Host.winLen L k i →
      (b - S).val ≤ (a - S).val → min (Anderson2D.cyclicDist a b) (Host.tileLen L k) ≤
        Anderson2D.cyclicDist ((((a - S).val + p : ℕ)) : ZMod np)
          ((((b - S).val + p : ℕ)) : ZMod np) := by
    intro a b ha hb hab
    obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (a - S).val := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (b - S).val := ⟨_, rfl⟩
    have ea : a = S + (u : ZMod L) := by rw [hu, ZMod.natCast_zmod_val]; ring
    have eb : b = S + (v : ZMod L) := by rw [hv, ZMod.natCast_zmod_val]; ring
    rw [← hu] at ha hab ⊢
    rw [← hv] at hb hab ⊢
    have hhost : Anderson2D.cyclicDist a b ≤ u - v := by
      have e : a - b = ((u - v : ℕ) : ZMod L) := by
        rw [ea, eb, Nat.cast_sub hab]
        ring
      refine (min_le_left _ _).trans ?_
      rw [e, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have e : (((u + p : ℕ)) : ZMod np) - (((v + p : ℕ)) : ZMod np) = ((u - v : ℕ) : ZMod np) := by
      rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_add]
      ring
    have e' : (((v + p : ℕ)) : ZMod np) - (((u + p : ℕ)) : ZMod np) =
        -((u - v : ℕ) : ZMod np) := by
      rw [← e, neg_sub]
    have hval : (((u - v : ℕ)) : ZMod np).val = u - v := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    unfold Anderson2D.cyclicDist at hhost ⊢
    rw [e, e', ZMod.neg_val, hval]
    split_ifs with h0
    · have : u - v = 0 := by rw [← hval, h0, ZMod.val_zero]
      omega
    · omega
  have hcomm : ∀ {m : ℕ} [NeZero m] (a b : ZMod m),
      Anderson2D.cyclicDist a b = Anderson2D.cyclicDist b a := fun a b => min_comm _ _
  rcases le_total (t - S).val (s - S).val with h | h
  · exact key s t hs ht h
  · rw [hcomm s t, hcomm (((s - S).val + p : ℕ) : ZMod np)]
    exact key t s ht hs h

/-- The host matrix has the ranges and rows of the primary matrices: every row lies in one window,
§25.3 [sub:common-path-3], for every rule with symmetric blocks. -/
theorem patch_range (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k) {Z : ℝ}
    (hZ : 1 ≤ Z) (hZt : Z < Host.tileLen L k) {n : ℕ} {Ω κ I : Type} {F : Fr n}
    {A : Asg L k np n Ω κ I} (hA : WinAsg A) (ω : Ω)
    (hs : ∀ j x, (A.c.Φ j ω (A.c.cell j x)).IsSymm)
    (h : ∀ a, Host.RangeLe (A.prim F.m.im F ω a) Z ∧ Host.RowSumLe (A.prim F.m.im F ω a) Z) :
    RealSym (A.host F.m.im F ω) ∧ Host.RangeLe (A.host F.m.im F ω) Z ∧
      Host.RowSumLe (A.host F.m.im F ω) Z := by
  have hk1 : 1 ≤ k := by omega
  have hkL' : k ≤ L := by omega
  have hT : 2 ≤ Host.tileLen L k := by
    have h1 : (1 : ℝ) < (Host.tileLen L k : ℝ) := hZ.trans_lt hZt
    exact_mod_cast h1
  have htile : ∀ x : Site L, ∃ a : Tl k, InTile L k a x := fun x =>
    ⟨(⟨_, (Host.tileOf_spec hk1 x.1).1⟩, ⟨_, (Host.tileOf_spec hk1 x.2).1⟩), rfl, rfl⟩
  have hself : ∀ x : Site L, Anderson2D.torusDist x x = 0 := fun x => by
    simp [Anderson2D.torusDist, Anderson2D.cyclicDist]
  have hwin : ∀ (a : Tl k) (x : Site L), InTile L k a x → ∀ z,
      Anderson2D.torusDist x z ≤ Host.tileLen L k → Host.inWindow L k (ix a) z := fun a x hx z hz =>
    Host.window_depth hk (r := 0) (ρ := Host.tileLen L k) (x := x) (a := ix a)
      ⟨x, hx.1, hx.2, (hself x).le⟩ (by omega) z hz
  have hout : ∀ (a : Tl k) (x : Site L), InTile L k a x → ∀ z,
      ¬ Host.inWindow L k (ix a) z → A.host F.m.im F ω x z = 0 := by
    intro a x hx z hz
    have hd : Host.tileLen L k < Anderson2D.torusDist x z :=
      not_le.1 fun hle => hz (hwin a x hx z hle)
    refine patch_host_zero A F.m.im F ω (by omega) fun j hc => hz ?_
    exact hwin a z ((hA.cells j).1 x z hc a hx) z ((hself z).le.trans (Nat.zero_le _))
  have hin : ∀ (a : Tl k) (x : Site L), InTile L k a x → Host.inWindow L k (ix a) x :=
    fun a x hx => hwin a x hx x ((hself x).le.trans (Nat.zero_le _))
  have hagree : ∀ (a : Tl k) (x z : Site L), Host.inWindow L k (ix a) x →
      Host.inWindow L k (ix a) z → A.host F.m.im F ω x z =
        A.prim F.m.im F ω a (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) :=
    fun a x z hx hz => (glue_agree hk hkL hnp hA F.m.im ω a x z hx hz).symm
  refine ⟨patch_host_real A F.m.im F ω hs, fun x z hxz => ?_, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := htile x
    by_cases hz : Host.inWindow L k (ix a) z
    · rw [hagree a x z (hin a x ha) hz]
      refine (h a).1 _ _ ?_
      have h1 := patch_axis_dist hk hT hnp (ix a).1 (hin a x ha).1 hz.1
      have h2 := patch_axis_dist hk hT hnp (ix a).2 (hin a x ha).2 hz.2
      have h3 : min (Anderson2D.torusDist x z) (Host.tileLen L k) ≤
          Anderson2D.torusDist (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) := by
        unfold Anderson2D.torusDist Host.primEmb
        dsimp only
        omega
      have h4 : Z < ((min (Anderson2D.torusDist x z) (Host.tileLen L k) : ℕ) : ℝ) := by
        rw [Nat.cast_min]
        exact lt_min hxz hZt
      exact h4.trans_le (by exact_mod_cast h3)
    · exact hout a x ha z hz
  · classical
    obtain ⟨a, ha⟩ := htile x
    obtain ⟨W, hW⟩ : ∃ W : Finset (Site L),
        W = Finset.univ.filter fun z => Host.inWindow L k (ix a) z := ⟨_, rfl⟩
    have hmem : ∀ z, z ∈ W ↔ Host.inWindow L k (ix a) z := fun z => by simp [hW]
    have hinj : Set.InjOn (Host.primEmb L k np (ix a)) (W : Set (Site L)) := fun y hy y' hy' e =>
      Host.primEmb_injOn hk hkL' hnp (ix a) ((hmem y).1 (by simpa using hy))
        ((hmem y').1 (by simpa using hy')) e
    calc ∑ z, ‖A.host F.m.im F ω x z‖ = ∑ z ∈ W, ‖A.host F.m.im F ω x z‖ := by
          refine (Finset.sum_subset (Finset.subset_univ W) fun z _ hz => ?_).symm
          rw [hout a x ha z (fun hz' => hz ((hmem z).2 hz')), norm_zero]
      _ = ∑ z ∈ W, ‖A.prim F.m.im F ω a (Host.primEmb L k np (ix a) x)
            (Host.primEmb L k np (ix a) z)‖ :=
          Finset.sum_congr rfl fun z hz => by rw [hagree a x z (hin a x ha) ((hmem z).1 hz)]
      _ = ∑ y ∈ W.image (Host.primEmb L k np (ix a)),
            ‖A.prim F.m.im F ω a (Host.primEmb L k np (ix a) x) y‖ :=
          (Finset.sum_image (f := fun y => ‖A.prim F.m.im F ω a
            (Host.primEmb L k np (ix a) x) y‖) hinj).symm
      _ ≤ ∑ y, ‖A.prim F.m.im F ω a (Host.primEmb L k np (ix a) x) y‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
      _ ≤ Z := (h a).2 _

/-! ### The thresholds and the gap -/

/-- For large `u` the size `M₁` is above any `M₀` and the two primary errors are below any `δ`. -/
private theorem patch_large (B : ℝ) (hB : 0 < B) (c : PrimCst) (hc : c.Ok) (M₀ δ : ℝ)
    (hδ : 0 < δ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → M₀ ≤ glueM u B ∧
      glueBase u ^ (-c.ϑ) ≤ δ ∧ glueBase u ^ (-(dExp / 10000)) ≤ δ := by
  have key : ∀ s : ℝ, 0 < s → ∀ᶠ u : ℝ in Filter.atTop, glueBase u ^ (-s) ≤ δ := fun s hs =>
    ((tendsto_rpow_neg_atTop hs).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10000 by norm_num))).eventually_le_const hδ
  have hd : (0 : ℝ) < dExp / 10000 := by unfold dExp; norm_num
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (max M₀ 1)).and ((key _ hc.last.1).and (key _ hd)))
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := (le_max_right _ _).trans h1
  refine ⟨((le_max_left _ _).trans h1).trans ?_, h2, h3⟩
  calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
    _ ≤ glueM u B := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)

/-- A gap `q` is a gap `q'` for `q' ≥ q ≥ 0`. -/
private theorem patch_gap_mono {l : ℕ} [NeZero l] {Q : Matrix (Site l) (Site l) ℂ} {q q' : ℝ}
    (hq : 0 ≤ q) (h : q ≤ q') (hQ : AnalyticGap Q q) : AnalyticGap Q q' := fun v =>
  (hQ v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The patched root of §25.3 [sub:common-path-3] for `Z = u^{4B+200}` and tiles of side at least
`Z^{50}u⁵`: a positive root of the host with field and gap within `ε`, for every fixed `ε`. -/
theorem patch_root (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε ∧ ε ≤ 1 / 2) (c : PrimCst) (hc : c.Ok) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ (L k np : ℕ) [NeZero L] [NeZero np],
    k = glueCount u B L → 4 ≤ k → np = 6 * Host.tileLen L k → ∀ (K β : ℝ) (w : ℂ) (Mo : ℕ)
      (am ap : ℝ) (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
      (H : Matrix (Site L) (Site L) ℂ) (Hp : Tl k → Matrix (Site np) (Site np) ℂ)
      (νp : Tl k → Site np → ℂ),
    HostIn L k np (glueM u B ^ 100) K β w (glueBase u) c Mo am ap S₀ H Hp νp →
      ∃ ν : Site L → ℂ, HostRoot L k np (glueM u B ^ 100) β w ε H νp ν := by
  obtain ⟨M₀, -, hroot⟩ := Host.host_root 5003 (by norm_num) ε hε
  have hδ : 0 < min (ε / 4) (1 / 16) := lt_min (by linarith [hε.1]) (by norm_num)
  obtain ⟨u₀, hu₀, hlarge⟩ := patch_large B hB c hc M₀ _ hδ
  refine ⟨u₀, hu₀, fun u hu L k np _ _ hk hk4 hnp K β w Mo am ap ι kk S₀ H Hp νp hin => ?_⟩
  obtain ⟨hM, h1, h2⟩ := hlarge u hu
  have hb : 0 ≤ glueBase u := Real.rpow_nonneg (by linarith) _
  obtain ⟨ν, hν, hνw, hνg, -, hνc⟩ := hroot (glueM u B) hM L k hk hk4 np hnp β hin.scale.1
    hin.scale.2.1 w hin.center H Hp νp hin.host.1 hin.host.2.1 hin.host.2.2
    (fun a => ⟨(hin.prim a).root.1, (hin.range a).1, (hin.range a).2⟩) hin.agree fun a =>
    ⟨(hin.prim a).root.2, fun x => ((hin.prim a).near x).trans h1,
      patch_gap_mono (Real.rpow_nonneg hb _) h2 (hin.prim a).gap⟩
  exact ⟨ν, hν, hνw, hνg, hνc⟩

/-- The moments, the weighted mixed norms and the form on cells pass to the host, §25.3
[sub:common-path-3]. The constants depend on those of the primary squares only, and the form
comparison holds for every partition of the diffusion length and every wavelength up to the side of
the host. -/
theorem patch_spatial (Mo : ℕ) (hMo : 60 ≤ Mo) (Cm Cv : ℕ → ℝ) (am ap : ℝ)
    (ha : 0 < am ∧ am ≤ ap) : ∃ (Cb' Cv' : ℕ → ℝ) (am' ap' : ℝ), 0 < am' ∧ am' ≤ ap' ∧
    ∀ (B : ℝ) (c : PrimCst), 0 < B → c.Ok → c.Cm = Cm → c.Cv = Cv → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (L k np : ℕ) [NeZero L] [NeZero np], k = glueCount u B L → 4 ≤ k →
    np = 6 * Host.tileLen L k → ∀ (K β : ℝ) (w : ℂ) (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) (H : Matrix (Site L) (Site L) ℂ)
      (Hp : Tl k → Matrix (Site np) (Site np) ℂ) (νp : Tl k → Site np → ℂ) (ν : Site L → ℂ),
    HostIn L k np (glueM u B ^ 100) K β w (glueBase u) c Mo am ap S₀ H Hp νp →
    HostRoot L k np (glueM u B ^ 100) β w (1 / 4) H νp ν →
      Host.SpatialBounds (Host.resp K β H ν) (Finset.range (Mo + 1)) (Finset.range (Mo + 1)) Cb'
          Cv' ∧
        ∀ G : CellGrid L, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
          Host.FormEquiv (SpatialData.ofResp (Host.resp K β H ν)) G am' ap' := by
  obtain ⟨Cb', Cv', am', ap', ham', hap', hent⟩ :=
    Host.entrance (Finset.range (Mo + 1)) (Finset.range (Mo + 1)) Cm Cv am ap ha
  refine ⟨Cb', Cv', am', ap', ham', hap', fun B c hB hc hCm hCv => ?_⟩
  obtain ⟨δ, hδ, M₀, -, hmain⟩ := hent 5003 (by norm_num) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨u₀, hu₀, hlarge⟩ := patch_large B hB c hc M₀ δ hδ
  refine ⟨u₀, hu₀, fun u hu L k np _ _ hk hk4 hnp K β w ι kk S₀ H Hp νp ν hin hν => ?_⟩
  obtain ⟨hM, h1, h2⟩ := hlarge u hu
  have hb : 0 ≤ glueBase u := Real.rpow_nonneg (by linarith) _
  have h60 : insert 0 (insert 60 (Finset.range (Mo + 1))) ⊆ Finset.range (Mo + 1) := by
    simp only [Finset.insert_subset_iff, Finset.mem_range, Finset.Subset.refl, and_true]
    omega
  have h3 : insert 3 (Finset.range (Mo + 1)) ⊆ Finset.range (Mo + 1) := by
    simp only [Finset.insert_subset_iff, Finset.mem_range, Finset.Subset.refl, and_true]
    omega
  have hsp : ∀ a, Host.SpatialBounds (Host.resp K β (Hp a) (νp a))
      (insert 0 (insert 60 (Finset.range (Mo + 1)))) (insert 3 (Finset.range (Mo + 1))) Cm Cv := by
    intro a
    have := (hin.prim a).spatial _ _ h60 h3
    rwa [hCm, hCv] at this
  have hgrid : ∀ a, ∃ G : CellGrid np, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) ∧
      Host.FormEquiv (SpatialData.ofResp (Host.resp K β (Hp a) (νp a))) G am ap := by
    intro a
    obtain ⟨G, hG, -⟩ := Host.grid_cyclic_exists (l := np) (Real.sqrt (K / β))
      (Real.one_le_sqrt.2 hin.scale.2.2.1)
    exact ⟨G, hG, (hin.prim a).form G hG⟩
  obtain ⟨ν', hν', -, -, hsb, hform⟩ := hmain (glueM u B) hM L k hk hk4 np hnp K β hin.scale.1
    hin.scale.2.1 hin.scale.2.2.1 hin.scale.2.2.2 w hin.center H Hp νp hin.host.1 hin.host.2.1
    hin.host.2.2 (fun a => ⟨(hin.prim a).root.1, (hin.range a).1, (hin.range a).2⟩) hin.agree
    fun a => ⟨(hin.prim a).root.2, fun x => ((hin.prim a).near x).trans h1,
      patch_gap_mono (Real.rpow_nonneg hb _) h2 (hin.prim a).gap, hsp a, hgrid a⟩
  obtain rfl : ν = ν' := prop_asm_root_unique hin.host.1.1 hin.scale.1 hν' hν.root
  exact ⟨hsb, hform⟩

/-! ### The measurable root -/

/-- A measurable positive root, §25.3 [sub:common-path-3]: where a measurable real symmetric matrix
has a positive root in a fixed ball of the upper half plane, the root is a measurable function; it
is the only positive root. -/
theorem patch_measurable {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]
    {H : α → Matrix (Site l) (Site l) ℂ} (hH : Measurable H) (hs : ∀ ω, RealSym (H ω)) {S : Set α}
    (hS : MeasurableSet S) {E β r : ℝ} (hβ : 0 < β) {w : ℂ} (hw : r < w.im)
    (hr : ∀ ω ∈ S, ∃ ν : Site l → ℂ, IsPositiveRoot (H ω) E β ν ∧ ∀ x, ‖ν x - w‖ ≤ r) :
    ∃ ν : α → Site l → ℂ, Measurable ν ∧ ∀ ω ∈ S, IsPositiveRoot (H ω) E β (ν ω) ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H ω) E β ν' → ν' = ν ω := by
  classical
  -- the closed ball of the fields and the closed set of real symmetric matrices with a field in it
  obtain ⟨R, hR⟩ : ∃ R : Set (Site l → ℂ),
      R = Set.univ.pi fun _ => Metric.closedBall w r := ⟨_, rfl⟩
  have hRmem : ∀ ν, ν ∈ R ↔ ∀ x, ‖ν x - w‖ ≤ r := fun ν => by
    simp [hR, dist_eq_norm]
  have hRc : CompactSpace R := isCompact_iff_compactSpace.1
    (hR ▸ isCompact_univ_pi fun _ => isCompact_closedBall w r)
  obtain ⟨C, hC⟩ : ∃ C : Set (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)),
      C = {p | RealSym p.1 ∧ p.2 ∈ R} := ⟨_, rfl⟩
  have hCcl : IsClosed C := by
    have h1 : IsClosed {M : Matrix (Site l) (Site l) ℂ | RealSym M} := by
      have e : {M : Matrix (Site l) (Site l) ℂ | RealSym M} =
          {M | Mᴴ = M} ∩ ⋂ x, ⋂ z, {M | (M x z).im = 0} := by
        ext M
        simp only [RealSym, Matrix.IsHermitian, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_iInter]
      rw [e]
      exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
        (isClosed_iInter fun x => isClosed_iInter fun z => isClosed_eq
          (Complex.continuous_im.comp (continuous_id.matrix_elem x z)) continuous_const)
    have h2 : IsClosed R :=
      hR ▸ isClosed_set_pi fun _ _ => Metric.isClosed_closedBall
    rw [hC]
    exact (h1.preimage continuous_fst).inter (h2.preimage continuous_snd)
  have him : ∀ ν ∈ R, ∀ x, 0 < (ν x).im := by
    intro ν hν x
    have h1 := (Complex.abs_im_le_norm (ν x - w)).trans ((hRmem ν).1 hν x)
    rw [Complex.sub_im] at h1
    linarith [(abs_le.1 h1).1]
  have hdet : ∀ p ∈ C, (fieldPencil p.1 E β p.2).det ≠ 0 := by
    intro p hp
    rw [hC] at hp
    exact root_det_ne_zero hp.1.1 hβ (him _ hp.2)
  -- the graph of the root is closed
  have hpen : Continuous fun p : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      fieldPencil p.1 E β p.2 := by
    unfold fieldPencil
    exact (continuous_fst.sub continuous_const).sub
      (continuous_snd.matrix_diagonal.const_smul (β : ℂ))
  have hinv : ContinuousOn (fun p : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      (fieldPencil p.1 E β p.2)⁻¹) C := by
    intro p hp
    have h1 : ContinuousAt Inv.inv (fieldPencil p.1 E β p.2) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet p hp)
    exact (h1.comp (f := fun p : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      fieldPencil p.1 E β p.2) hpen.continuousAt).continuousWithinAt
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)),
      Γ = {p | p ∈ C ∧ ∀ x, p.2 x = (fieldPencil p.1 E β p.2)⁻¹ x x} := ⟨_, rfl⟩
  have hΓcl : IsClosed Γ := by
    have hf : ContinuousOn (fun p : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
        fun x => p.2 x - (fieldPencil p.1 E β p.2)⁻¹ x x) C := by
      refine continuousOn_pi.2 fun x => ?_
      exact ((continuous_apply x).comp continuous_snd).continuousOn.sub
        ((continuous_id.matrix_elem x x).comp_continuousOn hinv)
    have e : Γ = C ∩ (fun p : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
        fun x => p.2 x - (fieldPencil p.1 E β p.2)⁻¹ x x) ⁻¹' {0} := by
      ext p
      simp only [hΓ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
    rw [e]
    exact hf.preimage_isClosed_of_isClosed hCcl isClosed_singleton
  -- a point of the graph is a positive root
  have hroot : ∀ M ν, (M, ν) ∈ Γ → RealSym M ∧ IsPositiveRoot M E β ν := by
    intro M ν h
    rw [hΓ] at h
    have hMC : RealSym M ∧ ν ∈ R := by
      have := h.1
      rwa [hC] at this
    exact ⟨hMC.1, isUnit_iff_ne_zero.2 (hdet _ h.1), h.2, him _ hMC.2⟩
  -- its projection to the matrices
  obtain ⟨Γ', hΓ'⟩ : ∃ Γ' : Set (Matrix (Site l) (Site l) ℂ × R),
      Γ' = {q | (q.1, (q.2 : Site l → ℂ)) ∈ Γ} := ⟨_, rfl⟩
  have hΓ'cl : IsClosed Γ' := by
    rw [hΓ']
    exact hΓcl.preimage
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨D, hD⟩ : ∃ D : Set (Matrix (Site l) (Site l) ℂ), D = Prod.fst '' Γ' := ⟨_, rfl⟩
  have hDcl : IsClosed D := hD ▸ isClosedMap_fst_of_compactSpace _ hΓ'cl
  have hex : ∀ M : D, ∃ ν : R, (M.val, ν) ∈ Γ' := by
    rintro ⟨M, hM⟩
    rw [hD] at hM
    obtain ⟨⟨M', ν⟩, h, rfl⟩ := hM
    exact ⟨ν, h⟩
  choose g hg using hex
  have huniq : ∀ (M : D) (ν : R), (M.val, ν) ∈ Γ' → g M = ν := by
    intro M ν h
    have h1 := hg M
    rw [hΓ'] at h h1
    have r1 := hroot _ _ h
    have r2 := hroot _ _ h1
    exact Subtype.ext (prop_asm_root_unique r1.1.1 hβ r1.2 r2.2)
  have hgc : Continuous g := by
    refine continuous_of_isClosed_graph ?_
    have e : g.graph = (fun q : D × R => ((q.1 : Matrix (Site l) (Site l) ℂ), q.2)) ⁻¹' Γ' := by
      ext ⟨M, ν⟩
      exact ⟨fun h => (show g M = ν from h) ▸ hg M, fun h => huniq M ν h⟩
    rw [e]
    exact hΓ'cl.preimage
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Site l) (Site l) ℂ → Site l → ℂ,
      G = fun M => if h : M ∈ D then (g ⟨M, h⟩ : Site l → ℂ) else 0 := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact Measurable.dite (s := D) (f := fun M : D => (g M : Site l → ℂ))
      (g := fun _ => 0) (continuous_subtypeVal.comp hgc).measurable measurable_const
      hDcl.measurableSet
  refine ⟨fun ω => if ω ∈ S then G (H ω) else 0,
    Measurable.ite hS (hGm.comp hH) measurable_const, fun ω hω => ?_⟩
  obtain ⟨ν, hν, hνr⟩ := hr ω hω
  have hmem : (H ω, ν) ∈ Γ := by
    rw [hΓ]
    refine ⟨?_, hν.2.1⟩
    rw [hC]
    exact ⟨hs ω, (hRmem ν).2 hνr⟩
  have hmem' : (H ω, (⟨ν, (hRmem ν).2 hνr⟩ : R)) ∈ Γ' := by
    rw [hΓ']
    exact hmem
  have hHD : H ω ∈ D := by
    rw [hD]
    exact ⟨_, hmem', rfl⟩
  have hval : G (H ω) = ν := by
    have h := huniq ⟨H ω, hHD⟩ _ hmem'
    simp only [hG]
    rw [dite_eq_left hHD, h]
  simp only [ite_eq_left hω, hval]
  exact ⟨hν, fun ν' hν' => prop_asm_root_unique (hs ω).1 hβ hν hν'⟩

end AndersonEdge
