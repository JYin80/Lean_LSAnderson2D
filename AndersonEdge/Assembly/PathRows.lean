module

public import AndersonEdge.Assembly.Gates
public import AndersonEdge.Lower.ScheduleReturns

/-!
# The components of the path

What the gates of a late round read of the structure of the path: a tested part is an incoming late
component of §31.4, the rank of its signed blocks is `o(uD^{−1.2})`, the selected sites are good for
it, and the number of the protected lists.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The triangle inequality on the torus. -/
theorem torusDist_tri {l : ℕ} [NeZero l] (x y z : Site l) :
    AndersonEdge.torusDist x z ≤ AndersonEdge.torusDist x y + AndersonEdge.torusDist y z := by
  have c : ∀ a b : ZMod l, AndersonEdge.cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [AndersonEdge.cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    by_cases h : a - b = 0
    · simp [h]
    · rw [ite_eq_right h]
  have h : ∀ a b d : ZMod l, AndersonEdge.cyclicDist a d ≤
      AndersonEdge.cyclicDist a b + AndersonEdge.cyclicDist b d := by
    intro a b d
    rw [c, c, c]
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at h1
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold AndersonEdge.torusDist
  omega

/-- The rank of a sum of matrices. -/
theorem rank_sum_le' {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (S : Finset α)
    (f : α → Matrix ι ι ℂ) : (∑ a ∈ S, f a).rank ≤ ∑ a ∈ S, (f a).rank := by
  have hadd : ∀ A B : Matrix ι ι ℂ, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

open Classical in
/-- A component of a finite set is contained in it. -/
theorem partsIn_subset {α : Type*} [Fintype α] {G : SimpleGraph α} {A P : Finset α}
    (h : P ∈ partsIn G A) : P ⊆ A := by
  unfold partsIn at h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
  unfold partOf
  exact Finset.filter_subset _ _

/-- The marked set of §31.2 on the schedule is the static set of the last ordinary level. -/
theorem marked_sched {α : Type*} [Fintype α] (u : ℝ) (τ : ℕ → ℝ) (ds : α → α → ℝ) (B : α → ℝ) :
    markedTiles (schedLevels u τ) ds B = staticSet (schedLevels u τ) ds B numOrd := by
  have h : (schedLevels u τ).ord = numOrd := by unfold schedLevels; rfl
  rw [markedTiles, h]

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}

/-- **A tested part is a late component of §31.4** on the event of the stage, the native events and
the event of the forest. -/
theorem lateComponent {A₀ κ a b ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D)
    (hT : 1 ≤ H.T)
    (hTu : H.T ≤ H.u) {𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)} {r : ℕ} (hr : numOrd < r)
    (hr' : r ≤ lastLevel) {S : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}
    (h1 : ω ∈ Q.Reach K H r) (h2 : ω ∈ ⋂ r, 𝒩 r) (h3 : ω ∈ Q.Forest K H 𝒩 a b (forestRate A₀))
    (h4 : Q.Tested K H r S ω) :
    LateComponent H.u H.T κ a b (forestRate A₀) Q.τ Q.ds (H.u ^ κ) (Q.B ω)
      (fun k S => ω ∈ Q.Fail K H k S) r S := by
  have h5 : Incoming (schedLevels H.u Q.τ) Q.ds (Q.B ω) (fun k S => ω ∈ Q.Fail K H k S) r S := by
    have h6 := h4.1
    rw [Q.out_eq_alive] at h6
    exact h6
  exact ⟨hQ.times.2.2.1, hT, hTu, hQ.tiles.2.1, le_rfl, hQ.charge.2.1 ω, hQ.charge.2.2 ω, hr, hr',
    h5, h3 r S (by omega) hr' ⟨h5, fun m _ hm => ⟨fun j hj => h1 j (by omega), Set.mem_iInter.1 h2
      m⟩⟩⟩

/-- The tiles of a tested part have a charge. -/
theorem charge_pos_of_tested {r : ℕ} {S : Finset (TileIndex kt kt)}
    {ω : GridSpace (Site l) n Ωs} (h : Q.Tested K H r S ω) : ∀ a ∈ S, 0 < Q.B ω a := by
  have hout : ∀ r, ∀ x ∈ Q.out K H ω r, 0 < Q.B ω x := by
    intro r
    induction r with
    | zero =>
      intro x hx
      rw [out] at hx
      exact (Finset.mem_filter.1 hx).2
    | succ r ih =>
      intro x hx
      rw [out] at hx
      simp only [Finset.mem_filter] at hx
      exact ih x hx.1
  exact fun a ha => hout _ a (partsIn_subset h.1 ha)

/-- **The rank of the unmarked blocks of a component**, (31.2) [eq:R2] with (31.11) [eq:R11]: the
marked tiles have no blocks, and the unmarked ones have the charge `uD^{−1.2}` in total, so that
each is in the range of the small rate `D^{−0.00018}`. -/
theorem rank_blocks {κ : ℝ} (hR : Q.Resid H κ) (hu : 1 ≤ H.u) (hB : ∀ ω a, 0 ≤ Q.B ω a)
    {S : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}
    (h : lostCharge (schedLevels H.u Q.τ) Q.ds (Q.B ω) numOrd S ≤
      H.u * scaleD H.u ^ (-(12 / 10) : ℝ)) :
    ((∑ a ∈ S, Q.Rs ω a).rank : ℝ) ≤ H.u * scaleD H.u ^ (-(120018 / 100000) : ℝ) := by
  classical
  have hD : 1 ≤ scaleD H.u := by unfold scaleD; exact Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < scaleD H.u := one_pos.trans_le hD
  unfold lostCharge at h
  rw [← marked_sched] at h
  generalize hM : markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) = M at h
  replace h : ∑ x ∈ S.filter (fun x => x ∉ M), Q.B ω x ≤ H.u * scaleD H.u ^ (-(12 / 10) : ℝ) := by
    convert h
  have hsplit := hR.split ω
  rw [hM] at hsplit
  have h0 : ∀ a ∈ S, a ∉ S.filter (fun x => x ∉ M) → (Q.Rs ω a).rank = 0 := by
    intro a ha hna
    have h1 : a ∈ M := by
      by_contra h2
      exact hna (Finset.mem_filter.2 ⟨ha, h2⟩)
    rw [(hsplit a).1 h1, Matrix.rank_zero]
  have hpow : scaleD H.u ^ (-(12 / 10) : ℝ) ≤ scaleD H.u ^ (-(0.0105 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have h1 : ∀ a ∈ S.filter (fun x => x ∉ M),
      ((Q.Rs ω a).rank : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * Q.B ω a := fun a ha =>
    (hR.rank ω a).2 ((Finset.single_le_sum (f := fun x => Q.B ω x) (fun x _ => hB ω x) ha).trans
      (h.trans (mul_le_mul_of_nonneg_left hpow (by linarith))))
  calc ((∑ a ∈ S, Q.Rs ω a).rank : ℝ) ≤ ((∑ a ∈ S, (Q.Rs ω a).rank : ℕ) : ℝ) := by
        exact_mod_cast rank_sum_le' S _
    _ = ∑ a ∈ S.filter (fun x => x ∉ M), ((Q.Rs ω a).rank : ℝ) := by
        rw [Nat.cast_sum]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => by
          rw [h0 a ha hna, Nat.cast_zero]).symm
    _ ≤ ∑ a ∈ S.filter (fun x => x ∉ M), scaleD H.u ^ (-(0.00018 : ℝ)) * Q.B ω a :=
        Finset.sum_le_sum h1
    _ = scaleD H.u ^ (-(0.00018 : ℝ)) * ∑ a ∈ S.filter (fun x => x ∉ M), Q.B ω a := by
        rw [← Finset.mul_sum]
    _ ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * (H.u * scaleD H.u ^ (-(12 / 10) : ℝ)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hD0.le _)
    _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hD0]; norm_num

/-- The powers of the size that the number and the charge of a component need. -/
theorem component_size (C : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u T : ℝ, u₀ ≤ u → 0 ≤ T → T ≤ u →
    C * T / actFloor u ≤ u ∧ C * T ≤ u ^ (1.004 : ℝ) := by
  have h1 : Filter.Tendsto (fun u : ℝ => u ^ (0.0001 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop (max C 1))
  refine ⟨max u₀ 1, le_max_right _ _, fun u T hu hT hTu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have h2 := hu₀ u ((le_max_left _ _).trans hu)
  have hact : actFloor u = u ^ (0.00014 : ℝ) := by
    unfold actFloor scaleD
    rw [← Real.rpow_mul hu0.le]; norm_num
  have h3 : max C 1 ≤ actFloor u := by
    rw [hact]
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
  have h4 : 0 < actFloor u := (lt_max_of_lt_right one_pos).trans_le h3
  have h5 : C * T ≤ max C 1 * u := mul_le_mul (le_max_left _ _) hTu hT (by positivity)
  constructor
  · rw [div_le_iff₀ h4]
    nlinarith
  · refine h5.trans ?_
    calc max C 1 * u ≤ u ^ (0.0001 : ℝ) * u := by gcongr
      _ = u ^ (1.0001 : ℝ) := by rw [← Real.rpow_add_one hu0.ne']; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)

/-- Measurability of a family of numbers by its entries, used in §43.1 [sub:joint-1]. -/
theorem meas_entries {Ω ι : Type} (mp : MeasurableSpace Ω) {f : Ω → ι → ℝ} :
    Measurable[mp] f ↔ ∀ i, Measurable[mp] fun ω => f ω i := measurable_pi_iff

/-- Measurability of a matrix by its entries, used in §43.1 [sub:joint-1]. -/
theorem meas_matrix {Ω α β : Type} (mp : MeasurableSpace Ω) {f : Ω → Matrix α β ℝ} :
    Measurable[mp] f ↔ ∀ x i, Measurable[mp] fun ω => f ω x i :=
  measurable_pi_iff.trans (forall_congr' fun _ => measurable_pi_iff)

/-- A finite sum of measurable functions, used in §43.1 [sub:joint-1]. -/
theorem meas_sum {Ω α : Type} (mp : MeasurableSpace Ω) {f : α → Ω → ℝ} (S : Finset α)
    (h : ∀ a, Measurable[mp] (f a)) : Measurable[mp] fun ω => ∑ a ∈ S, f a ω :=
  Finset.measurable_sum S fun a _ => h a

/-- The absolute mass of the moved diagonal is at most the one of the diagonal, (35.4) [eq:I4]. -/
theorem jump_mass {h Lc H₀ : ℝ} {d Pd : Site l → ℝ} (hJ : JumpRule h Lc H₀ d Pd) :
    ∑ x, |Pd x| ≤ ∑ x, |d x| := by
  classical
  rcases hJ with ⟨-, ι, J, corner, s₁, s₂, p, hC, rfl⟩ | ⟨-, rfl⟩
  swap; · exact le_rfl
  obtain ⟨n, hf, -⟩ := hC.family
  have h1 : ∀ x, |pointDiag J p (fun j => ∑ z ∈ Packet.latBox (corner j) (s₁ j) (s₂ j), d z) x| ≤
      ∑ j ∈ J, if p j = x then ∑ z ∈ Packet.latBox (corner j) (s₁ j) (s₂ j), |d z| else 0 := by
    intro x
    unfold pointDiag
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact Finset.abs_sum_le_sum_abs _ _
    · simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_biUnion hf.disjoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

end AsmPath

end AndersonEdge
