module

public import AndersonEdge.Glue.LiftLate
public import AndersonEdge.Hybrid.Couple

/-!
# The native interval at a selected mask

§33.6 [sub:hybrid-6]: the native interval that starts at `s_w` with the matrix `A − T_*(M)`, where
the mask `M` is any function of the past of `s_w`, has the low and the high data of Proposition 17
[pr:continuation].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The constants of the low data at `s_w` for the selection, §33.6 [sub:hybrid-6]: those of §25.3
[sub:common-path-3] with the incoming gap `min(q₁, 1/2)`; the bound
`q₁` of the tolerance `e₀` comes before the high orders. -/
def selLow (q₁ ρ₀ b B Clab : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) : LegLow :=
  { glueLow ρ₀ b B Clab 1 low K with qin := min q₁ (1 / 2) }

/-- The interval of Proposition 17 [pr:continuation] starts at `s_w` with the mask `mk ω`, §33.6
[sub:hybrid-6]: the mask enters only the matrix `A − T_*(mk ω)`; the partition, the center and the
scales are the same for every mask. -/
structure Leg.AtMask {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] (L : Leg l n Ωs) (X : GridSpace (Site l) n Ωs → Site l → ℝ)
    (W : SelObj (GridSpace (Site l) n Ωs) l l')
    (mk : GridSpace (Site l) n Ωs → Finset (Tl W.k)) (C₀ e₀ : ℝ) : Prop where
  /-- The size, the time and the energy. -/
  size : 0 < L.γ ∧ L.uSize = W.u ∧ L.t 0 = liftTime W.u W.h ∧ L.E = 4 - W.d
  /-- The event. -/
  event : L.A = W.A ∧ W.A.Nonempty
  /-- The potential and the matrix `A − T_*(mk ω)`. -/
  start : ∀ ω ∈ W.A, L.z₀ ω = X ω ∧ L.H0 ω = (W.pt X ω (mk ω)).base
  /-- The partition. -/
  part : L.part = liftCells W.a₀ W.part
  /-- The center `m + c`. -/
  center : ‖L.m₀ - W.m - (liftShift W.h W.h' : ℂ)‖ ≤ 1 / W.u
  /-- The scales `b_i` and `e_i`. -/
  scales : C₀ * Real.log W.u ≤ L.bi ∧ e₀ + 3 / W.u ≤ L.ei

/-! ### The point of a selection and its base matrix -/

/-- The scalars and the map of the grids at the point of a selection are those of the selection,
for every mask, §33.6 [sub:hybrid-6]. -/
private theorem mask_pt {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω)
    (M : Finset (Tl W.k)) : (W.pt X ω M).u = W.u ∧ (W.pt X ω M).h = W.h ∧ (W.pt X ω M).d = W.d ∧
      (W.pt X ω M).a₀ = W.a₀ ∧ (W.pt X ω M).X = X ω ∧ (W.pt X ω M).m = W.m ∧
      (W.pt X ω M).c = liftShift W.h W.h' := by
  simp only [LiftData.c, SelObj.pt, GluePar.point, and_self]

/-- The base matrix `A − T_*(M)` at the point of a selection, with `T_*` of (33.1) [eq:L11]. -/
private theorem mask_pt_base {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] (W : SelObj Ω l l')
    (X : Ω → Site l → ℝ) (ω : Ω) (M : Finset (Tl W.k)) : (W.pt X ω M).base =
      Anderson2D.hopping l -
        residSum (fun j => liftMat W.a₀ (W.lay ω M j)) (liftDiag W.a₀ (W.dg ω M)) := by
  dsimp only [LiftData.base, LiftData.resid, SelObj.pt, GluePar.point]

/-- The matrix at a fixed mask is measurable if the arrays of §32.3 [sub:admission-4] are. -/
private theorem mask_base_meas {Ω : Type} [MeasurableSpace Ω] {l l' : ℕ} [NeZero l] [NeZero l']
    {X : Ω → Site l → ℝ} {W : SelObj Ω l l'} (h1 : ∀ j a, Measurable fun ω => W.Bl ω j a)
    (h2 : ∀ j, Measurable fun ω => W.r ω j) (M : Finset (Tl W.k)) :
    Measurable fun ω => (W.pt X ω M).base := by
  have a1 : ∀ j x z, Measurable fun ω => W.lay ω M j x z := fun j x z => by
    unfold SelObj.lay
    simp only [Matrix.sum_apply]
    exact Finset.measurable_sum _ fun a _ =>
      (measurable_pi_iff.1 (measurable_pi_iff.1 (h1 j a) x) z)
  have a2 : ∀ x, Measurable fun ω => W.dg ω M x := fun x => by
    unfold SelObj.dg
    by_cases h : ∃ a ∈ M, InTile l' W.k a x
    · simp only [h, ite_true]
      exact Finset.measurable_sum _ fun j _ => measurable_pi_iff.1 (h2 j) x
    · simp only [h, ite_false]
      exact measurable_const
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z => ?_
  simp only [mask_pt_base, residSum, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply]
  refine measurable_const.sub ((Finset.measurable_sum _ fun j _ => ?_).add ?_)
  · unfold liftMat
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun b _ => ((Finset.measurable_sum _ fun a _ =>
      (a1 j a b).const_mul _).mul_const _)
  · by_cases h : x = z
    · subst h
      simp only [diagonal_apply_eq]
      exact Complex.measurable_ofReal.comp ((a2 _).div_const _)
    · simp only [diagonal_apply_ne _ h]
      exact measurable_const

/-- The entries of a lifted block, (23.3) [eq:G42]. -/
private theorem mask_lift_apply {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (T : Matrix (Site l') (Site l') ℂ) (x y : Site l) : liftMat a₀ T x y =
      ((fibreCard a₀ (fibreSite a₀ x) : ℂ))⁻¹ * T (fibreSite a₀ x) (fibreSite a₀ y) *
        ((fibreCard a₀ (fibreSite a₀ y) : ℂ))⁻¹ := by
  unfold liftMat liftU
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The lift (23.3) [eq:G42] of a real symmetric block is real symmetric. -/
private theorem mask_lift_real {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    {T : Matrix (Site l') (Site l') ℂ} (hT : RealSym T) : RealSym (liftMat a₀ T) := by
  constructor
  · ext x y
    have h := hT.1.apply (fibreSite a₀ x) (fibreSite a₀ y)
    rw [Matrix.conjTranspose_apply, mask_lift_apply, mask_lift_apply, star_mul', star_mul', h]
    simp only [star_inv₀, star_natCast]
    ring
  · intro x y
    rw [mask_lift_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.im_ofReal_mul, hT.2, mul_zero, zero_mul]

/-- The adjacency matrix minus real symmetric blocks and a real diagonal is real symmetric, for the
base matrix of §33.6 [sub:hybrid-6]. -/
private theorem mask_base_real {l : ℕ} [NeZero l] {nl : ℕ}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : ∀ j, RealSym (D j)) (q : Site l → ℝ) :
    RealSym (Anderson2D.hopping l - residSum D q) := by
  have h0 : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  have h1 : (∑ j, D j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD j).1
  have h2 : (diagonal fun x => ((q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  refine ⟨h0.1.sub (h1.add h2), fun x z => ?_⟩
  unfold residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, h0.2, Matrix.sum_apply,
    Complex.im_sum, Finset.sum_eq_zero fun j _ => (hD j).2 x z]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]
    norm_num
  · rw [diagonal_apply_ne _ h, Complex.zero_im]
    norm_num

/-! ### The statements of §33.6 [sub:hybrid-6] -/

/-- The matrix `A − T_*(mk ω)` is known at `s_w` if the mask is, §33.6 [sub:hybrid-6], and it is
real symmetric for every mask at every history. -/
theorem mask_base {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {l l' : ℕ} [NeZero l] [NeZero l'] {c : LiftPar} {b B e₀ CP acap aT T C : ℝ} {Mo : ℕ}
    {Ck : ℕ → ℝ} {X : Ω → Site l → ℝ} {W : SelObj Ω l l'}
    (hW : SelOut mp μ c b B e₀ CP acap aT T C Mo Ck X W) (mk : Ω → Finset (Tl W.k))
    (hm : ∀ M, MeasurableSet[mp] {ω | mk ω = M}) :
    (Measurable[mp] fun ω => (W.pt X ω (mk ω)).base) ∧
      ∀ ω M, RealSym (W.pt X ω M).base := by
  refine ⟨?_, fun ω M => ?_⟩
  swap
  · rw [mask_pt_base]
    exact mask_base_real (fun j => mask_lift_real _ ((hW.layers ω M).real j)) _
  refine fun s hs => ?_
  have h2 : (fun ω => (W.pt X ω (mk ω)).base) ⁻¹' s =
      ⋃ M : Finset (Tl W.k), {ω | mk ω = M} ∩ (fun ω => (W.pt X ω M).base) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨M, h1, h⟩ => h1 ▸ h⟩
  rw [h2]
  exact MeasurableSet.iUnion fun M => (hm M).inter
    ((@mask_base_meas Ω mp l l' _ _ X W hW.meas.2.1 hW.meas.2.2.1 M) hs)

/-- The entrance record of Lemma 21 [lem:warm-lift] at a selected mask, §33.6 [sub:hybrid-6]: every
field from the bounds that hold for all masks. -/
theorem mask_fromWarm (acap b' B' CP : ℝ) (Mo : ℕ) (Ck : ℕ → ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)] (k₀ : ℕ)
      (X : GridSpace (Site l) n Ωs → Site l → ℝ) (W : SelObj (GridSpace (Site l) n Ωs) l l')
      (mk : GridSpace (Site l) n Ωs → Finset (Tl W.k)) (L : Leg l n Ωs)
      (C₀ e₀ q₁ aT T C ρ₀ Clab : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (k : ℕ)
      (Good : LiftData l l' → Prop), u₀ ≤ W.u →
    SelOut (gridPast k₀) (gridMeasure P) (gluePar 1 (4 * acap)) b' B' e₀ CP acap aT T C Mo Ck X
      W →
    L.AtMask X W mk C₀ e₀ → e₀ ≤ q₁ → (∀ j ∈ low, j ≤ Mo ∧ Ck j ≤ K j) → 2 * k ≤ Mo →
    (∀ ω ∈ W.A, Good (W.pt X ω (mk ω))) →
      L.FromWarm (gluePar 1 (4 * acap)) (selLow q₁ ρ₀ b' B' Clab low K) Good k
        (fun ω => W.pt X ω (mk ω)) W.part W.h C₀ e₀ := by
  refine ⟨1 + ∑ j ∈ Finset.range (Mo + 1), |Ck j|, by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (Mo + 1)) => abs_nonneg (Ck j)], ?_⟩
  intro l l' n _ _ Ωs _ P _ k₀ X W mk L C₀ e₀ q₁ aT T C ρ₀ Clab low K k Good hu H hL hq hK hk hG
  have hS : 0 ≤ ∑ j ∈ Finset.range (Mo + 1), |Ck j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨s1, s2, s3, s4⟩ := hL.size
  have hu1 : 1 ≤ W.u := by linarith
  have hC : ∀ j ≤ Mo, Ck j ≤ W.u ^ (64 : ℝ) := fun j hj => by
    have a1 := Finset.single_le_sum (f := fun j => |Ck j|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have a2 : W.u ^ (1 : ℝ) ≤ W.u ^ (64 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_one] at a2
    have a3 := le_abs_self (Ck j)
    linarith
  have hA : ∀ ω ∈ L.A, ω ∈ W.A := fun ω h => hL.event.1 ▸ h
  have g := fun ω h => H.good ω (hA ω h) (mk ω)
  have e := fun ω => mask_pt W X ω (mk ω)
  refine ⟨s1, by rw [s3, s2], fun ω h => hG ω (hA ω h),
    fun ω _ => ⟨(e ω).1.trans s2.symm, (e ω).2.1, by rw [(e ω).2.2.1]; exact s4⟩,
    fun ω h => ?_, fun ω _ => ?_,
    fun ω h => ⟨(g ω h).gap.1.trans (min_le_min_right _ hq), (g ω h).gap.2⟩,
    fun ω h => ⟨(g ω h).center.1, (g ω h).center.2, ?_⟩,
    fun ω h => (g ω h).form, fun ω h => ⟨fun j hj => ?_, fun i hi => ⟨⟨?_, ?_⟩, (g ω h).range⟩⟩,
    ?_, ?_, ?_⟩
  · rw [(e ω).2.2.2.2.1]
    exact hL.start ω (hA ω h)
  · rw [(e ω).2.2.2.1]
    exact hL.part
  · rw [s2, (e ω).2.2.2.2.2.1, (e ω).2.2.2.2.2.2]
    exact hL.center
  · exact ((g ω h).moments j (hK j hj).1).trans (hK j hj).2
  · rw [(e ω).1]
    exact ((g ω h).moments 0 (Nat.zero_le _)).trans (hC 0 (Nat.zero_le _))
  · rw [(e ω).1]
    exact ((g ω h).moments (2 * i) (by omega)).trans (hC _ (by omega))
  · rw [s2]
    exact hL.scales.1
  · rw [s2]
    exact hL.scales.2
  · rw [hL.event.1]
    exact hL.event.2

/-- The low and the high data of Proposition 17 [pr:continuation] at a selected mask, on both
branches of §23.1 [sub:warm-lift-1], for §33.6 [sub:hybrid-6]: the thresholds of `b`, `B` come
before the orders, the low data come before the high orders `hi` and before the tolerance
`e₀ ≤ q₁`, and the mask is any function on the event. -/
theorem mask_entrance (acap : ℝ) (ha : 0 < acap) (low : Finset ℕ)
    (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) : ∃ C₀ D b₀ : ℝ, 0 < C₀ ∧
    ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ (K : ℕ → ℝ) (b' B' q₁ ρ₀ Clab η : ℝ),
    0 < b' → b' ≤ B' → 0 < q₁ → 0 < ρ₀ → ρ₀ ≤ 1 / 32 → 0 < Clab → 0 < η → η < min (1 / 8) b' →
    let cl := selLow q₁ ρ₀ b' B' Clab low K
    (cl.lifted η).Ok ∧ ∀ hi : Finset ℕ, ∃ Mo₀ : ℕ, ∀ Mo : ℕ, Mo₀ ≤ Mo → ∀ (Ck : ℕ → ℝ) (CP e₀ : ℝ),
    (∀ i, 0 ≤ Ck i) → (∀ j ∈ low, Ck j ≤ K j) → e₀ ≤ q₁ → ∃ u₀ : ℝ,
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)] (k₀ : ℕ)
      (X : GridSpace (Site l) n Ωs → Site l → ℝ)
      (W : SelObj (GridSpace (Site l) n Ωs) l l') (aT T C : ℝ), u₀ ≤ W.u →
    SelOut (gridPast k₀) (gridMeasure P) (gluePar 1 (4 * acap)) b' B' e₀ CP acap aT T C Mo Ck X
      W →
    SelBranch (gluePar 1 (4 * acap)) b B D X W →
    ∀ (mk : GridSpace (Site l) n Ωs → Finset (Tl W.k)) (L : Leg l n Ωs),
      L.AtMask X W mk C₀ e₀ → L.Low (cl.lifted η) ∧ ∀ k ∈ hi, L.High k (Ck k + 1) := by
  have hc : (gluePar 1 (4 * acap)).Ok := ⟨by norm_num [gluePar], by simp only [gluePar]; positivity,
    by simp only [gluePar]; norm_num, by norm_num [gluePar]⟩
  obtain ⟨C₁, D₁, b₁, k₁, hC₁, H₁⟩ := lift_low_late _ hc low (1 / 3) 23 (by norm_num)
    (by norm_num)
  obtain ⟨D₂, b₂, H₂⟩ := lift_high_late _ hc (1 / 3) 23 (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, H₃⟩ := direct_low_late _ hc
  refine ⟨max C₁ C₂, max D₁ D₂, max b₁ b₂, lt_max_of_lt_left hC₁, fun b hb => ?_⟩
  obtain ⟨B₁, H₁⟩ := H₁ b ((le_max_left _ _).trans hb)
  obtain ⟨B₂, H₂⟩ := H₂ b ((le_max_right _ _).trans hb)
  refine ⟨max B₁ B₂, fun B hB => ?_⟩
  have H₁ := H₁ B ((le_max_left _ _).trans hB)
  have H₂ := H₂ B ((le_max_right _ _).trans hB)
  intro K b' B' q₁ ρ₀ Clab η hb' hbB hq₁ hρ hρ' hlab hη hη' cl
  have hη1 : η < 1 / 8 := hη'.trans_le (min_le_left _ _)
  have hη2 : η < b' := hη'.trans_le (min_le_right _ _)
  have hq : cl.qin ≤ 1 / 2 := min_le_right _ _
  have hq0 : 0 ≤ cl.qin := le_min hq₁.le (by norm_num)
  have hcl : cl.Ok := ⟨⟨hq0, by linarith⟩, ⟨hρ, hρ'⟩, ⟨hb', hbB⟩, by norm_num [cl, selLow, glueLow],
    by norm_num [cl, selLow, glueLow], hlab.le, hlow⟩
  have g1 : cl.qin + η < 1 := by linarith
  have g2 : η < min 1 cl.b := lt_min (by linarith) hη2
  have g3 : η < cl.ym := hη1
  obtain ⟨hOk, u₁, U₁⟩ := H₁ cl hcl rfl rfl rfl η hη g1 g2 g3
  obtain ⟨-, u₃, U₃⟩ := H₃ cl hcl η hη g1 g2 g3
  refine ⟨hOk, fun hi => ⟨60 + low.sup id + 2 * k₁ + 8 * hi.sup id + 80, fun Mo hMo => ?_⟩⟩
  intro Ck CP e₀ hCk hCK heq
  choose u₂ U₂ using fun k => H₂ cl hcl rfl rfl k (Ck k) (hCk k)
  obtain ⟨u₄, hu₄, U₄⟩ := mask_fromWarm acap b' B' CP Mo Ck
  refine ⟨max u₁ (max u₃ (max u₄ (∑ k ∈ hi, |u₂ k|))), ?_⟩
  intro l l' n _ _ Ωs _ P _ k₀ X W aT T C hu hW hBr mk L hL
  have hu1 : u₁ ≤ W.u := (le_max_left _ _).trans hu
  have hu' := (le_max_right _ _).trans hu
  have hu3 : u₃ ≤ W.u := (le_max_left _ _).trans hu'
  have hu' := (le_max_right _ _).trans hu'
  have hu4 : u₄ ≤ W.u := (le_max_left _ _).trans hu'
  have hu' := (le_max_right _ _).trans hu'
  have hu2 : ∀ k ∈ hi, u₂ k ≤ W.u := fun k hk =>
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |u₂ k|)
      (fun i _ => abs_nonneg _) hk)).trans hu'
  have hu5 : 1 ≤ W.u := hu₄.trans hu4
  have hsz : L.uSize = W.u := hL.size.2.1
  have hlog : 0 ≤ Real.log W.u := Real.log_nonneg hu5
  have hAt : ∀ C, C ≤ max C₁ C₂ → L.AtMask X W mk C e₀ := fun C hC =>
    ⟨hL.size, hL.event, hL.start, hL.part, hL.center,
      (mul_le_mul_of_nonneg_right hC hlog).trans hL.scales.1, hL.scales.2⟩
  have hK : ∀ j ∈ low, j ≤ Mo ∧ Ck j ≤ K j := fun j hj => by
    have := Finset.le_sup (f := id) hj
    exact ⟨by simp only [id] at this; omega, hCK j hj⟩
  have hh : ∀ k ∈ hi, 2 * (4 * k + 40) ≤ Mo := fun k hk => by
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    omega
  have hEn : ∀ k ∈ hi, ∀ ω ∈ L.A, EntranceHigh (W.pt X ω (mk ω)).dat' k (Ck k) W.part :=
    fun k hk ω h => (hW.good ω (hL.event.1 ▸ h) (mk ω)).high k (by have := hh k hk; omega)
  rcases hBr with hOkP | ⟨e, hD⟩
  · have hm : ∀ D' ≤ max D₁ D₂, ∀ ω ∈ W.A, (W.pt X ω (mk ω)).Ok (gluePar 1 (4 * acap)) b B D' :=
      fun D' hD' ω h => liftOk_mono (by rw [(mask_pt W X ω (mk ω)).1]; exact hu5) hD'
        (hOkP ω h (mk ω))
    refine ⟨U₁ l n Ωs L l' (fun ω => W.pt X ω (mk ω)) W.part W.h e₀ (by rw [hsz]; exact hu1)
      (U₄ l l' n Ωs P k₀ X W mk L C₁ e₀ q₁ aT T C ρ₀ Clab low _ k₁ _ hu4 hW
        (hAt _ (le_max_left _ _)) heq hK (by omega) (hm D₁ (le_max_left _ _))), fun k hk => ?_⟩
    exact U₂ k l n Ωs L l' (fun ω => W.pt X ω (mk ω)) W.part W.h C₁ e₀
      (by rw [hsz]; exact hu2 k hk)
      (U₄ l l' n Ωs P k₀ X W mk L C₁ e₀ q₁ aT T C ρ₀ Clab low _ _ _ hu4 hW
        (hAt _ (le_max_left _ _)) heq hK (hh k hk) (hm D₂ (le_max_right _ _))) (hEn k hk)
  · subst e
    have F := U₄ l' l' n Ωs P k₀ X W mk L C₂ e₀ q₁ aT T C ρ₀ Clab low _ 0
      (fun Q => Q.Direct (gluePar 1 (4 * acap))) hu4 hW (hAt _ (le_max_right _ _)) heq hK
      (by omega) fun ω h => hD ω h (mk ω)
    refine ⟨U₃ l' n Ωs L (fun ω => W.pt X ω (mk ω)) W.part W.h e₀ 0 (by rw [hsz]; exact hu3) F,
      fun k hk => ?_⟩
    exact direct_high (gluePar 1 (4 * acap)) cl k 0 (Ck k) L (fun ω => W.pt X ω (mk ω)) W.part W.h
      C₂ e₀ F (hEn k hk)

end AndersonEdge
