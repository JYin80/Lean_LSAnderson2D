module

public import Anderson2D.WarmEnd.Defs
public import Anderson2D.Regrade.Consumer
public import Anderson2D.Return.PathDet
public import Anderson2D.Unif.Dynamics
public import Anderson2D.Return.ListCount
public import Anderson2D.Source.FreeSource

/-!
# The geometry of a list and its protected space

The input `WarmLists` of §§25.4–25.7, the spaces of (25.3) [low:A:3] and the dimension counts.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Unif Anderson2D.Sharp
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

section Bridge

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The Gram form of a source under the Ward identity: `‖RGSv‖² = vᵀ𝒜v`. -/
theorem rq_colVec_src {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (S : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ) :
    Rq d (colVec S v) = v ⬝ᵥ (srcGram d S *ᵥ v) := by
  rw [Unif.dynGenR_ward_data hH d hβ hν hG]
  have e1 : v ⬝ᵥ (srcGram d S *ᵥ v) = (S *ᵥ v) ⬝ᵥ (d.G.map Complex.im *ᵥ (S *ᵥ v)) := by
    rw [srcGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e1]
  simp only [dotProduct, mulVec, colVec, map_apply, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  change (d.G x y * (((S *ᵥ v) y : ℝ) : ℂ)).im = (d.G x y).im * (S *ᵥ v) y
  rw [Complex.im_mul_ofReal]

/-- (26.1) [low:B:1] in the form (10.1) that the legs read: floor `1/(C_*²Y)` and fourth constant
`C_*` on the columns of the source. -/
theorem warmEnd_kept {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {p : Fin kk → Site l} {Cw Y dim : ℝ} (hCw : 0 < Cw)
    (hY : 0 < Y) {q : Src l kk} (h : WarmEnd d p Cw Y dim q) :
    KeptBound d q.1 (1 / (Cw ^ 2 * Y)) Cw := by
  obtain ⟨⟨-, hP, hSP, hA, hB, -⟩, hF⟩ := h
  intro v
  have e1 : Rq d (colVec q.1 v) = ∑ j, (q.2 *ᵥ v) j ^ 2 := by
    rw [rq_colVec_src hH d hβ hν hG, hA]
    have e2 : ∑ j, (q.2 *ᵥ v) j ^ 2 = (q.2 *ᵥ v) ⬝ᵥ (q.2 *ᵥ v) :=
      Finset.sum_congr rfl fun j _ => sq _
    have e3 : (q.2 *ᵥ v) ⬝ᵥ (q.2 *ᵥ v) = v ⬝ᵥ (q.2ᵀ *ᵥ (q.2 *ᵥ v)) := by
      conv_rhs => rw [dotProduct_mulVec, vecMul_transpose]
    rw [e2, e3, hP.1.eq, mulVec_mulVec, hP.2]
  have e4 : l2sq (colVec q.1 v) ≤ Cw ^ 2 * Y * ∑ j, (q.2 *ᵥ v) j ^ 2 := by
    have e5 : l2sq (colVec q.1 v) = ∑ x, (q.1 *ᵥ (q.2 *ᵥ v)) x ^ 2 := by
      rw [mulVec_mulVec, hSP]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [colVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e5]
    exact hB _
  refine ⟨?_, by rw [e1]; exact hF v⟩
  rw [e1, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-- The kept bound is monotone in the floor and in the fourth constant. -/
theorem keptBound_mono {d : RespData l} {S : Matrix (Site l) (Fin kk) ℝ} {b b' H H' : ℝ}
    (hb : b' ≤ b) (hH : H ≤ H') (h : KeptBound d S b H) : KeptBound d S b' H' := fun v =>
  ⟨(mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h v).1,
    (h v).2.trans (mul_le_mul_of_nonneg_right hH (sq_nonneg _))⟩

end Bridge

/-- The torus sites of a list. -/
def listSet (L : ℕ) [NeZero L] (D : List (ℤ × ℤ)) : Finset (Site L) := D.toFinset.image (toSite L)

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma geom_valMinAbs_add_le {L : ℕ} [NeZero L] (a : ZMod L) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two L (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma geom_cyclicDist_eq {L : ℕ} [NeZero L] (x y : ZMod L) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private lemma geom_cyclicDist_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [geom_cyclicDist_eq, geom_cyclicDist_eq, geom_cyclicDist_eq]
  have h := geom_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The cyclic distance of two projected integers is at most their integer distance. -/
private lemma geom_cyclicDist_cast_le {L : ℕ} [NeZero L] (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := geom_valMinAbs_add_le (0 : ZMod L) (a - b)
  rw [zero_add, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add, Int.cast_sub] at h
  rwa [geom_cyclicDist_eq]

/-- The geometry of §25.4: a list with root at distance at most `r` of a site stays within `r +
n(2h + 1)` of it. With `r = M²` and `n(2h + 1) = O(kΛ)` this gives the margin `e^{8T_j}/8` that
the locality of a restoration needs, and the inclusion of the lists of `F` in its buffer. -/
theorem list_margin {L : ℕ} [NeZero L] {root : ℤ × ℤ} {nn h H r : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root nn h H D) {x : Site L} (hx : torusDist x (toSite L root) ≤ r) :
    ∀ z ∈ listSet L D, torusDist x z ≤ r + nn * (2 * h + 1) := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  have hd := hD.dist_le (List.mem_toFinset.1 hw)
  have key : ∀ a b : ℤ, |b - a| ≤ nn * (2 * h + 1) →
      cyclicDist (a : ZMod L) (b : ZMod L) ≤ nn * (2 * h + 1) := by
    intro a b hab
    refine (geom_cyclicDist_cast_le a b).trans ?_
    rw [abs_sub_comm, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  have h1 := geom_cyclicDist_triangle x.1 (toSite L root).1 (toSite L w).1
  have h2 := geom_cyclicDist_triangle x.2 (toSite L root).2 (toSite L w).2
  have h3 : cyclicDist (toSite L root).1 (toSite L w).1 ≤ nn * (2 * h + 1) := key _ _ hd.1
  have h4 : cyclicDist (toSite L root).2 (toSite L w).2 ≤ nn * (2 * h + 1) := key _ _ hd.2
  simp only [torusDist] at hx ⊢
  omega

section Coord

variable {ι : Type*} [Fintype ι]

/-- The coordinate space of a set of sites. -/
def coordSp (s : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ z ∉ s, v z = 0}
  add_mem' := fun ha hb z hz => by simp [ha z hz, hb z hz]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv z hz => by simp [hv z hz]

/-- The dimension count of §25.7: the intersection of a space of vectors on `s` with the
coordinate space of `t ⊆ s` loses at most `|s| − |t|` dimensions. -/
theorem coord_inter [DecidableEq ι] {W : Submodule ℝ (ι → ℝ)} {s t : Finset ι}
    (hW : W ≤ coordSp s) (hts : t ⊆ s) :
    Module.finrank ℝ W + t.card ≤
      Module.finrank ℝ (W ⊓ coordSp t : Submodule ℝ (ι → ℝ)) + s.card := by
  let f : W →ₗ[ℝ] ((s \ t : Finset ι) → ℝ) :=
    { toFun := fun v z => (v : ι → ℝ) z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ (s \ t).card := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h3 : Module.finrank ℝ (LinearMap.ker f) ≤
      Module.finrank ℝ (W ⊓ coordSp t : Submodule ℝ (ι → ℝ)) := by
    have h4 : (LinearMap.ker f).map W.subtype ≤ W ⊓ coordSp t := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨v.property, fun z hz => ?_⟩
      by_cases hs : z ∈ s
      · have := congrFun (LinearMap.mem_ker.1 hv) ⟨z, Finset.mem_sdiff.2 ⟨hs, hz⟩⟩
        exact this
      · exact hW v.property z hs
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker f)]
    exact Submodule.finrank_mono h4
  have h5 := Finset.card_sdiff_add_card_eq_card hts
  omega

end Coord

section Compare

variable {L : ℕ} [NeZero L]

/-- The protected space of one list at a state: a real space on the sites of the list of dimension
at least `(1 − 1/100)k` with Gram floor `e^{−λ}`; (25.3) [low:A:3] at `λ = εT/2`. -/
def ListSpace (d : RespData L) (D : List (ℤ × ℤ)) (lam : ℝ) : Prop :=
  ∃ W : Submodule ℝ (Site L → ℝ), W ≤ coordSp (listSet L D) ∧
    (1 - 1 / 100) * (D.length : ℝ) ≤ Module.finrank ℝ W ∧
    ∀ v ∈ W, Real.exp (-lam) * ∑ z, v z ^ 2 ≤ Rq d (realVec v)

/-- From the legs to the comparison: a source pair of the warm node (support on the list, Gram the
projection `P`) whose columns keep the floor `b ≥ e^{−λ}` at a later state gives the space of
(25.3) [low:A:3] at that state. -/
theorem listSpace_of_kept {d₀ d : RespData L} {D : List (ℤ × ℤ)} {q : Src L D.length}
    {B b H lam : ℝ} (hq : SrcIn d₀ (listSite L D) B ((1 - 1 / 100) * D.length) q)
    (hk : KeptBound d q.1 b H) (hb : Real.exp (-lam) ≤ b) : ListSpace d D lam := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := hq
  refine ⟨LinearMap.range q.1.mulVecLin, ?_, h6.trans ?_, ?_⟩
  · rintro _ ⟨θ, rfl⟩ z hz
    have h7 : ∀ j, q.1 z j = 0 := h1 z fun i hi => hz <| by
      rw [listSet, Finset.mem_image]
      exact ⟨D.get i, List.mem_toFinset.2 (List.get_mem D i), hi⟩
    simp [mulVec, dotProduct, h7]
  · have h7 : (srcGram d₀ q.1).rank ≤ q.1.rank := by
      rw [srcGram]; exact rank_mul_le_right _ q.1
    rw [h4, ← finrank_range_mulVecLin q.1] at h7
    exact Nat.cast_le.2 h7
  · rintro _ ⟨θ, rfl⟩
    have h7 : ∑ z, (q.1.mulVecLin θ) z ^ 2 = l2sq (colVec q.1 θ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [colVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
    rw [h7]
    exact (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hk θ).1

end Compare

section Legs

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- **`WarmLists`**, the form in which §§25.4–25.7 read §27 [startC]: at the warm node `kw` of the
host, with state `d`, for every list of one family there is a past-measurable source which on the
budget event `Bud`, where the list is eligible, has (26.1) [low:B:1] on at least `(1 − 1/200)k`
directions. `Bud` and `Elig` are opaque. -/
def WarmLists (kw : ℕ) (d : GridSpace (Site l) n Ωs → RespData l) (Cw Y : ℝ) (nn h H : ℕ)
    (Bud : Set (GridSpace (Site l) n Ωs))
    (Elig : List (ℤ × ℤ) → Set (GridSpace (Site l) n Ωs)) : Prop :=
  MeasurableSet[gridPast kw] Bud ∧
  ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root nn h H D →
    MeasurableSet[gridPast kw] (Elig D) ∧
    ∃ q : GridSpace (Site l) n Ωs → Src l D.length, Measurable[gridPast kw] q ∧
      ∀ ω ∈ Bud ∩ Elig D, WarmEnd (d ω) (listSite l D) Cw Y ((1 - 1 / 200) * D.length) (q ω)

end Legs

end Anderson2D.RLists
