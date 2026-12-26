module

public import AndersonEdge.Glue.Units
public import AndersonEdge.Hybrid.HighWidth
public import AndersonEdge.Hybrid.PassiveLow
public import AndersonEdge.Lift.Direct

/-!
# The passive diagonal at every width

§33.5 [sub:hybrid-5], before (33.4) [eq:L14]: the physical state of every mask satisfies the
premises of the high widths, and with §33.4 [sub:hybrid-4] the passive diagonal is bounded at every
width, on the nonidentity lift and on the direct mesh.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The constants of the construction, with `C_* ≥ 0`, are in the ranges of §23.1
[sub:warm-lift-1]. -/
private lemma passiveAll_par {Cq : ℝ} (hq : 0 ≤ Cq) : (gluePar 1 Cq).Ok :=
  ⟨by norm_num [gluePar], by simp only [gluePar]; exact hq,
    by simp only [gluePar]; norm_num, by norm_num [gluePar]⟩

/-- The signed sum of §33.5 [sub:hybrid-5]: a sum of `n` operators of norm at most `K` has norm at
most `nK`. -/
private lemma passiveAll_sum {l n : ℕ} [NeZero l] {M : Fin n → Matrix (Site l) (Site l) ℂ} {K : ℝ}
    (hM : ∀ j, OpNormLe (M j) K) : OpNormLe (∑ j, M j) (n * K) := by
  intro v
  have h1 : ∀ a, ‖((∑ j, M j) *ᵥ v) a‖ ^ 2 ≤ n * ∑ j, ‖(M j *ᵥ v) a‖ ^ 2 := fun a => by
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hM j v)
    (Nat.cast_nonneg n)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The adjacency matrix minus a real symmetric residual of (23.3) [eq:G42] is real symmetric. -/
private lemma passiveAll_sym {l : ℕ} [NeZero l] {nl : ℕ}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : ∀ j, RealSym (D j)) (q : Site l → ℝ) :
    RealSym (Anderson2D.hopping l - residSum D q) := by
  have hhop : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  have hdiag : (diagonal fun x => ((q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (q x))
  have hsum : (∑ j, D j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD j).1
  refine ⟨hopping_isHermitian.sub (hsum.add hdiag), fun x y => ?_⟩
  have h1 : ((diagonal fun x => ((q x : ℝ) : ℂ)) x y).im = 0 := by
    by_cases h : x = y
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have h2 : ((∑ j, D j) x y).im = 0 := by
    rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => (hD j).2 x y
  unfold residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, hhop, h1, h2, add_zero,
    sub_zero]

/-- On one grid with the identity as the map, the lift of (23.3) [eq:G42] does not change a
block. -/
private lemma passiveAll_id {l : ℕ} [NeZero l] (T : Matrix (Site l) (Site l) ℂ) :
    liftMat (id : ZMod l → ZMod l) T = T := by
  have h1 : ∀ b : Site l, fibreCard (id : ZMod l → ZMod l) b = 1 := fun b => by
    unfold fibreCard fibreSite
    rw [Finset.card_eq_one]
    exact ⟨b, by ext x; simp⟩
  have h : liftU (id : ZMod l → ZMod l) = (1 : Matrix (Site l) (Site l) ℂ) := by
    ext x b
    unfold liftU
    rw [Matrix.of_apply, h1, Nat.cast_one, inv_one, Matrix.one_apply]
    rfl
  unfold liftMat
  rw [h, one_mul, transpose_one, mul_one]

/-- On one grid with the identity as the map, the lift of (23.3) [eq:G42] does not change the real
diagonal. -/
private lemma passiveAll_idDiag {l : ℕ} [NeZero l] (q : Site l → ℝ) :
    liftDiag (id : ZMod l → ZMod l) q = q := by
  funext x
  have h1 : fibreSite (id : ZMod l → ZMod l) x = x := rfl
  have h2 : fibreCard (id : ZMod l → ZMod l) x = 1 := by
    unfold fibreCard fibreSite
    rw [Finset.card_eq_one]
    exact ⟨x, by ext y; simp⟩
  unfold liftDiag
  rw [h1, h2, Nat.cast_one, div_one]

/-- The premises of §33.5 [sub:hybrid-5] at one point from the output of §23.3 [sub:warm-lift-3] at
the accuracy `u^{−1}`, the range of `y`, the primed inputs, the bounds of the lifted signed sum and
diagonal, and the test of the potential. -/
private lemma passiveAll_pt {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {Cg Cq Cq' : ℝ}
    {C₀ : ℝ} (hu : 16 ≤ P.u) (hs : RestartScale l P.u P.h 4) (hd : 0 ≤ P.d ∧ P.d ≤ P.h ^ 2)
    (hreal : RealSym P.base) (hX : LiftOut P C₀ 1)
    (hy : ∀ x, 1 / 32 ≤ P.dat.y x ∧ P.dat.y x ≤ 1) (hH : P.Host (gluePar 1 Cq))
    (hc : |P.c| ≤ P.u) (hS : OpNormLe (∑ j, liftMat P.a₀ (P.Bl j)) (32 * P.u ^ 128 * P.h ^ 2))
    (hdiag : LocalDiag P.h Cq' (liftDiag P.a₀ P.q)) (hF : HybridForm Cg P.u P.h P.X) :
    HybridPt Cg Cq' P := by
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hh := hs.mesh.1
  obtain ⟨ν, q, hν⟩ := hX.mem
  have hroot := (rootField_eq' (p := (P.X, liftTime P.u P.h)) hreal hν (one_div_pos.2 hu0)).2
  have hrem : Anderson2D.Grid.remVar (1 / P.u) (liftTime P.u P.h) = warmBeta P.u P.h :=
    (point_scale (l := l) hu1 hh).2.1.symm
  have hfield : P.dat.ν = ν := hroot
  have hG : P.dat.G = (P.pen P.dat.ν)⁻¹ := by
    have e : P.dat.G = (fieldPencil (respHam' P.base P.X) (4 - P.d)
        (Anderson2D.Grid.remVar (1 / P.u) (liftTime P.u P.h)) P.dat.ν)⁻¹ := rfl
    rw [e, hrem]
    rfl
  have hpos : IsPositiveRoot (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) P.dat.ν := by
    rw [hfield, ← hrem]
    exact hν.1
  have hcen := hH.center
  have hym : 1 / 8 ≤ P.m.im ∧ P.m.im ≤ 1 / 2 := ⟨hcen.1, hcen.2.1⟩
  have hinv : P.u ^ (-(1 : ℝ)) ≤ 1 / 16 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hu
  refine ⟨hs, hd, hreal, ⟨one_div_one_div P.u, hrem, hG, hpos⟩, hy,
    ⟨hym.1, hym.2, ?_⟩, fun x => ?_, hS, hdiag, hF⟩
  · have h1 : |P.m.re| ≤ P.u := (Complex.abs_re_le_norm _).trans hcen.2.2
    exact (abs_add_le _ _).trans (by linarith)
  · have h1 := (hX.field x).trans hinv
    have h2 : ‖P.ν (fibreSite P.a₀ x) - P.m‖ ≤ 1 / 16 := by
      refine (hH.near.2.2 _).trans (hH.near.2.1.trans ?_)
      norm_num [gluePar]
    have e : P.dat.ν x - (P.m + (P.c : ℂ)) =
        (P.dat.ν x - P.ν₀ x) + (P.ν (fibreSite P.a₀ x) - P.m) := by
      unfold LiftData.ν₀
      ring
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)

/-- The premises of §33.5 [sub:hybrid-5] after the lift of Lemma 21 [lem:warm-lift]: the constants
`κ = 64` and `1/8 ≤ Im m ≤ 1/2` of the construction give the signed norm `32u^{128}` and the marked
constant `32C_*`; the mesh is below `u^{−12}/8` for `B ≥ 13`. -/
theorem hybridPt_lift (Cq : ℝ) (hq : 0 ≤ Cq) :
    LiftFor (gluePar 1 Cq) fun _ l _ _ _ P => ∀ Cg : ℝ, HybridForm Cg P.u P.h P.X →
      HybridPt Cg (32 * Cq) P ∧ 8 * P.h ≤ P.u ^ (-(12 : ℝ)) := by
  have hc := passiveAll_par hq
  obtain ⟨C₀, -, hX⟩ := lift_exact _ hc
  obtain ⟨D, b₀, H⟩ := liftFor_and (hX 1 one_pos) (lift_mass _ hc 1 one_pos)
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 13, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have hB13 : 13 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ 16, fun l l' _ _ P hu hP Cg hF => ?_⟩
  have hu16 : 16 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hout, hmass⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hg := hP.grid
  have hH := hP.host
  have hh := hg.scale.mesh.1
  have hB13' : P.u ^ (-B) ≤ P.u ^ (-(13 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have h13 : P.u ^ (-(13 : ℝ)) ≤ 1 / 16 := by
    have h1 : P.u ^ (-(13 : ℝ)) ≤ P.u ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1.trans (inv_anti₀ (by norm_num) hu16)
  have hη : P.η ≤ 1 / 2 := by linarith [hg.tol]
  have hlay := lift_layers hg.map hη hH.layers
  have hκ : P.u ^ (gluePar 1 Cq).κ = P.u ^ 64 := Real.rpow_natCast P.u 64
  have hsum : OpNormLe (∑ j, liftMat P.a₀ (P.Bl j)) (32 * P.u ^ 128 * P.h ^ 2) := by
    have h1 := passiveAll_sum hlay.norm
    intro v
    refine (h1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)) (sq_nonneg _))
    · have hn : (P.nl : ℝ) ≤ P.u ^ 64 := hH.layers.layers.trans_eq hκ
      rw [hκ]
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
      ring
  refine ⟨passiveAll_pt hu16 hg.scale ⟨hg.energy.1, hg.energy.2.1⟩ (passiveAll_sym hlay.real _)
    hout (fun x => ?_) hH hg.scalar.2.2 hsum (lift_localDiag hg.map hη hc.diag hH.diag) hF, ?_⟩
  · have h1 := (hmass x).2.2
    simp only [gluePar] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have h1 : P.h ≤ 2 * P.u ^ (-(13 : ℝ)) :=
      hg.map.mesh.2.1.trans (hg.mesh.trans (by linarith))
    have e : P.u ^ (-(13 : ℝ)) = P.u ^ (-(12 : ℝ)) * P.u⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]
      norm_num
    have h2 : 16 * P.u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]
      exact hu16
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hu0 (-12)).le
    rw [e] at h1
    linarith

/-- The premises of §33.5 [sub:hybrid-5] on the direct mesh of §23.1 [sub:warm-lift-1], with the
same constants. -/
theorem hybridPt_direct (Cq : ℝ) (hq : 0 ≤ Cq) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l : ℕ) [NeZero l]
    (P : LiftData l l), u₀ ≤ P.u → P.Direct (gluePar 1 Cq) → ∀ Cg : ℝ, HybridForm Cg P.u P.h P.X →
      HybridPt Cg (32 * Cq) P := by
  have hc := passiveAll_par hq
  obtain ⟨C₀, u₀, -, H⟩ := direct_out _ hc
  refine ⟨max u₀ 16, le_trans (by norm_num) (le_max_right _ _), fun l _ P hu hP Cg hF => ?_⟩
  have hu16 : 16 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hout, -, -, hy⟩ := H l P ((le_max_left _ _).trans hu) hP
  obtain ⟨ha, hh', -, -⟩ := hP.same
  have hH := hP.host
  have hc0 : P.c = 0 :=
    (warm_direct P hP.scale.mesh.1 ha hh' hP.same.2.2.1 hP.same.2.2.2).1
  have hid : ∀ j, liftMat P.a₀ (P.Bl j) = P.Bl j := fun j => by rw [ha, passiveAll_id]
  have hqid : liftDiag P.a₀ P.q = P.q := by rw [ha, passiveAll_idDiag]
  have hκ : P.u ^ (gluePar 1 Cq).κ = P.u ^ 64 := Real.rpow_natCast P.u 64
  have hsum : OpNormLe (∑ j, liftMat P.a₀ (P.Bl j)) (32 * P.u ^ 128 * P.h ^ 2) := by
    simp only [hid]
    have h1 := passiveAll_sum hH.layers.norm
    intro v
    refine (h1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hu0.le _) (sq_nonneg _))
    · have hn : (P.nl : ℝ) ≤ P.u ^ 64 := hH.layers.layers.trans_eq hκ
      rw [hκ, hh']
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
      have h2 : 0 ≤ P.u ^ 128 * P.h ^ 2 := by positivity
      have e : P.u ^ 64 * (P.u ^ 64 * P.h ^ 2) = P.u ^ 128 * P.h ^ 2 := by ring
      rw [e]
      linarith
  have hdiag : LocalDiag P.h (32 * Cq) (liftDiag P.a₀ P.q) := by
    rw [hqid]
    intro x m h1 h2 h3
    have h4 := hH.diag x m h1 h2 (by rwa [hh'])
    rw [hh'] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right
      (show Cq ≤ 32 * Cq by linarith) (sq_nonneg _))
  have hreal : RealSym P.base := by
    have e : P.base = Anderson2D.hopping l - residSum P.Bl P.q := by
      unfold LiftData.base LiftData.resid
      simp only [hid, hqid]
    rw [e]
    exact passiveAll_sym hH.layers.real P.q
  refine passiveAll_pt hu16 hP.scale hP.energy hreal (hout 1) (fun x => ?_) hH
    (by rw [hc0, abs_zero]; exact hu0.le) hsum hdiag hF
  have h1 := (hy x).2
  simp only [gluePar] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The passive diagonal at every width after the lift, before (33.4) [eq:L14]: the widths up to
`u^{200}` come from the lattice of the construction and the larger ones from the high absorption.
The constant `C` of the second range depends on nothing. -/
theorem passive_all_lift : ∃ C : ℝ, 0 < C ∧ ∀ Cg Cq : ℝ, 1 ≤ Cg → 0 ≤ Cq →
    LiftFor (gluePar 1 Cq) fun _ _ _ _ _ P => HybridForm Cg P.u P.h P.X →
      P.MomIn' (gluePar 1 Cq) 21 → ∀ Cp : ℝ, Cp ≤ Real.sqrt P.u → PassiveDiagLine P.dat' Cp →
        PassiveDiagLine P.dat (max (4 * Cp) C) := by
  obtain ⟨C, hC, H⟩ := width_passive
  refine ⟨C, hC, fun Cg Cq hg hq => ?_⟩
  obtain ⟨u₀, -, H⟩ := H Cg (32 * Cq) hg (by linarith)
  obtain ⟨D, b₀, K⟩ := liftFor_and (lift_passive _ (passiveAll_par hq) 200 (by norm_num))
    (hybridPt_lift Cq hq)
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, K⟩ := K b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₁, K⟩ := K B hB j
  refine ⟨max u₀ u₁, fun l l' _ _ P hu hP hF hM Cp hCp hp ω hω x => ?_⟩
  obtain ⟨h1, h2⟩ := K l l' P ((le_max_right _ _).trans hu) hP
  obtain ⟨h3, h4⟩ := h2 Cg hF
  rcases le_total ω (P.u ^ (200 : ℝ)) with h | h
  · exact (h1 hM Cp hCp hp ω hω h x).trans (le_max_left _ _)
  · exact (H l l' P ((le_max_left _ _).trans hu) h3 h4 ω h x).trans (le_max_right _ _)

end AndersonEdge
