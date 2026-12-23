module

public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.Loss
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.PathSpaces
public import Anderson2D.Trans.Prefix
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.Run
public import Anderson2D.Trans.SegGap
public import Anderson2D.ShortPath.Count

/-!
# The floors of the diagonal path spaces

The spaces on the diagonal paths near a tested part keep the floor (34.16) [trn:gram] at every
round.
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

/-! ### One source in root states -/

/-- A state of a run inside the guard is a positive root: the Ward identity holds, `𝔪 = 1/γ`,
`β = γe^{−t}` as in (4.1) [eq:native], and `y > 0`. -/
private theorem pathFloor_root {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hb : r.BaseOK) (hγ : 0 < r.γ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hg : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (∀ ξ, Rq (r.dat ω j) ξ = (star ξ ⬝ᵥ (r.dat ω j).G *ᵥ ξ).im) ∧
      (r.dat ω j).m = 1 / r.γ ∧ (r.dat ω j).β = r.γ * Real.exp (-r.t j) ∧
      ∀ a, 0 < (r.dat ω j).y a := by
  obtain ⟨-, hβ, hroot, hG, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ (r.st ω j).2 (r.t j) (hb.2 ω) hγ
    hg.1
  have hH : (respHam' (r.H0 ω) (r.st ω j).2).IsHermitian :=
    (hb.2 ω).1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _))
  exact ⟨fun ξ => dynGenR_ward_data hH (r.dat ω j) hβ hroot hG ξ, rfl, rfl, hroot.2.2⟩

/-- A warm source (28.3) [low:M:3] in a root state keeps the Gram floor `1/(C²Y)` and the fourth
constant `C` on its whole range. -/
private theorem pathFloor_source {l kk : ℕ} [NeZero l] {d : RespData l}
    (hW : ∀ ξ, Rq d ξ = (star ξ ⬝ᵥ d.G *ᵥ ξ).im) {p : Fin kk → Site l} {C Y dim : ℝ}
    (hC : 0 < C) (hY : 0 < Y) {q : Src l kk} (hq : WarmEnd d p C Y dim q) :
    KeptBound d q.1 (1 / (C ^ 2 * Y)) C := by
  intro θ
  obtain ⟨⟨-, hP, hSP, hgram, hnorm, -⟩, hfour⟩ := hq
  have hR : Rq d (colVec q.1 θ) = ∑ j, (q.2 *ᵥ θ) j ^ 2 := by
    have him : (star (colVec q.1 θ) ⬝ᵥ d.G *ᵥ colVec q.1 θ).im
        = (q.1 *ᵥ θ) ⬝ᵥ (d.G.map Complex.im *ᵥ (q.1 *ᵥ θ)) := by
      change (∑ a, star (((q.1 *ᵥ θ) a : ℝ) : ℂ) * ∑ b, d.G a b * (((q.1 *ᵥ θ) b : ℝ) : ℂ)).im
        = ∑ a, (q.1 *ᵥ θ) a * ∑ b, (d.G a b).im * (q.1 *ᵥ θ) b
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_ofReal, Complex.im_ofReal_mul, Complex.im_sum]
      simp only [Complex.im_mul_ofReal]
    have hsq : (q.1 *ᵥ θ) ⬝ᵥ (d.G.map Complex.im *ᵥ (q.1 *ᵥ θ))
        = (q.2 *ᵥ θ) ⬝ᵥ (q.2 *ᵥ θ) := by
      have h1 : (q.1 *ᵥ θ) ⬝ᵥ (d.G.map Complex.im *ᵥ (q.1 *ᵥ θ)) = θ ⬝ᵥ (q.2 *ᵥ θ) := by
        rw [← hgram]
        unfold srcGram
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec θ, vecMul_transpose]
      have h2 : q.2 *ᵥ θ = q.2 *ᵥ (q.2 *ᵥ θ) := by rw [mulVec_mulVec, hP.2]
      have h3 : θ ⬝ᵥ (q.2 *ᵥ (q.2 *ᵥ θ)) = (q.2 *ᵥ θ) ⬝ᵥ (q.2 *ᵥ θ) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq]
      rw [h1]
      exact (congrArg (θ ⬝ᵥ ·) h2).trans h3
    rw [hW, him, hsq]
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have hl : l2sq (colVec q.1 θ) = ∑ a, (q.1 *ᵥ θ) a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by
      change ‖(((q.1 *ᵥ θ) a : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm' : ∑ a, (q.1 *ᵥ θ) a ^ 2 ≤ C ^ 2 * Y * ∑ j, (q.2 *ᵥ θ) j ^ 2 := by
    have h := hnorm (q.2 *ᵥ θ)
    rwa [mulVec_mulVec, hSP] at h
  refine ⟨?_, ?_⟩
  · rw [hR, hl, one_div, inv_mul_le_iff₀ (mul_pos (pow_pos hC 2) hY)]
    exact hnorm'
  · rw [hR]
    exact hfour θ

/-- A Gram floor on the range of a source gives a space on its path, of dimension at least the
rank of the Gram projection. -/
private theorem pathFloor_space {l kk : ℕ} [NeZero l] {d d₀ : RespData l} {p : Fin kk → Site l}
    {B dim lam : ℝ} {q : Src l kk} (hq : SrcIn d₀ p B dim q)
    (hfloor : ∀ θ, Real.exp (-lam) * l2sq (colVec q.1 θ) ≤ Rq d (colVec q.1 θ)) :
    PathSpace d p dim lam := by
  obtain ⟨hsupp, -, -, hgram, -, hdim⟩ := hq
  refine ⟨LinearMap.range q.1.mulVecLin, ?_, hdim.trans (Nat.cast_le.2 ?_), ?_⟩
  · rintro v ⟨θ, rfl⟩ z hz
    change ∑ j, q.1 z j * θ j = 0
    exact Finset.sum_eq_zero fun j _ => by
      rw [hsupp z (fun i hi => hz (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)) j, zero_mul]
  · rw [Matrix.finrank_range_mulVecLin, ← hgram]
    exact Matrix.rank_mul_le_right _ _
  · rintro v ⟨θ, rfl⟩
    refine le_of_eq_of_le (congrArg (Real.exp (-lam) * ·) ?_) (hfloor θ)
    exact Finset.sum_congr rfl fun a _ => by
      change (q.1 *ᵥ θ) a ^ 2 = ‖(((q.1 *ᵥ θ) a : ℝ) : ℂ)‖ ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- (10.22) (eq-B20-20-781) on a source supported on `U`, between two positive roots at one node
whose resolvents differ by at most `η` on `U`. -/
private theorem pathFloor_close {l md : ℕ} [NeZero l] {d ds : RespData l}
    (hW : ∀ ξ, Rq d ξ = (star ξ ⬝ᵥ d.G *ᵥ ξ).im)
    (hWs : ∀ ξ, Rq ds ξ = (star ξ ⬝ᵥ ds.G *ᵥ ξ).im)
    (hm : ds.m = d.m) (hβ : ds.β = d.β) (hm0 : 0 < d.m) (hβ0 : 0 < d.β) (hκ : d.β * d.m ≤ 1)
    (hy : ∀ a, 0 < d.y a) (hys : ∀ a, 0 < ds.y a)
    {S : Matrix (Site l) (Fin md) ℝ} {U : Finset (Site l)} (hS : ∀ x ∉ U, ∀ j, S x j = 0)
    {η : ℝ} (hη : 0 ≤ η) (hop : OpNormLe ((ds.G - d.G) * projOn U) η) (θ : Fin md → ℝ) :
    |Rq ds (colVec S θ) - Rq d (colVec S θ)| ≤ η * l2sq (colVec S θ) ∧
      |Fq ds (colVec S θ) ^ (1 / 4 : ℝ) - Fq d (colVec S θ) ^ (1 / 4 : ℝ)| ≤
        η * Real.sqrt (l2sq (colVec S θ)) := by
  set v := colVec S θ with hv
  set u := (ds.G - d.G) *ᵥ v with hu
  have hPv : projOn U *ᵥ v = v := by
    ext a
    unfold projOn
    rw [mulVec_diagonal]
    split_ifs with h
    · rw [one_mul]
    · have h0 : v a = 0 := by
        rw [hv]
        unfold colVec
        rw [Complex.ofReal_eq_zero]
        change ∑ j, S a j * θ j = 0
        exact Finset.sum_eq_zero fun j _ => by rw [hS a h j, zero_mul]
      rw [h0, mul_zero]
  have hv0 : 0 ≤ l2sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu0 : 0 ≤ l2sq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu2 : l2sq u ≤ η ^ 2 * l2sq v := by
    have h := hop v
    rw [← mulVec_mulVec, hPv] at h
    exact h
  have husq : Real.sqrt (l2sq u) ≤ η * Real.sqrt (l2sq v) := by
    refine (Real.sqrt_le_sqrt hu2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
  have hGs : ds.G *ᵥ v = d.G *ᵥ v + u := by
    rw [hu, sub_mulVec, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [hWs, hW, hGs, dotProduct_add, Complex.add_im, add_sub_cancel_left]
    refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∑ a, ‖star v a * u a‖ = ∑ a, ‖v a‖ * ‖u a‖ :=
      Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
    rw [h1]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    change Real.sqrt (l2sq v) * Real.sqrt (l2sq u) ≤ η * l2sq v
    refine (mul_le_mul_of_nonneg_left husq (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [mul_left_comm, Real.mul_self_sqrt hv0]
  · have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
    have hn : ∀ w : Site l → ℂ, ‖WithLp.toLp 4 w‖ = (∑ a, ‖w a‖ ^ 4) ^ (1 / 4 : ℝ) := by
      intro w
      rw [PiLp.norm_eq_sum (by norm_num)]
      norm_num [Real.rpow_natCast]
    have hF : ∀ f : RespData l, f.m = d.m → f.β = d.β → (∀ a, 0 < f.y a) →
        Fq f v ^ (1 / 4 : ℝ) = (d.β * d.m) ^ (1 / 4 : ℝ) * ‖WithLp.toLp 4 (f.G *ᵥ v)‖ := by
      intro f hfm hfβ hfy
      have h1 : Fq f v = d.β * d.m * ∑ a, ‖(f.G *ᵥ v) a‖ ^ 4 := by
        unfold Fq fourthC
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2 : ((Rmat f * f.G) *ᵥ v) a
            = (Real.sqrt (f.β * f.y a) : ℂ) * (f.G *ᵥ v) a := by
          rw [← mulVec_mulVec]
          unfold Rmat
          rw [mulVec_diagonal]
        have h3 : Real.sqrt (f.β * f.y a) ^ 4 = (f.β * f.y a) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
            Real.sq_sqrt (mul_nonneg (hfβ ▸ hβ0.le) (hfy a).le)]
        rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          h3]
        unfold RespData.mass RespData.h
        rw [hfm, hfβ]
        have h4 : f.y a ≠ 0 := (hfy a).ne'
        have h5 : d.β ≠ 0 := hβ0.ne'
        have h6 : d.m ≠ 0 := hm0.ne'
        field_simp
      rw [h1, hn, Real.mul_rpow (mul_nonneg hβ0.le hm0.le)
        (Finset.sum_nonneg fun _ _ => by positivity)]
    rw [hF ds hm hβ hys, hF d rfl rfl hy, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hβ0.le hm0.le) _)]
    have hle : (d.β * d.m) ^ (1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (mul_nonneg hβ0.le hm0.le) hκ (by norm_num)
    refine (mul_le_of_le_one_left (abs_nonneg _) hle).trans ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← WithLp.toLp_sub, show ds.G *ᵥ v - d.G *ᵥ v = u by rw [hu, sub_mulVec], hn]
    have h4 : ∑ a, ‖u a‖ ^ 4 ≤ l2sq u ^ 2 := by
      have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a => ‖u a‖ ^ 2)
        fun a _ => sq_nonneg _
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
      ring
    refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h4
      (by norm_num)) (le_trans (le_of_eq ?_) husq)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (l2sq u), ← Real.rpow_mul hu0]
    norm_num

/-! ### The distance of the restorations -/

/-- Every return time is at least the first level time `C₁ log M`. -/
private theorem pathFloor_le_lvT {pr : CenPar} {M : ℝ} (hM : 1 ≤ M) (hC₁ : 0 ≤ pr.C₁)
    (hRs : 1 ≤ pr.Rs) (j : ℕ) : pr.C₁ * Real.log M ≤ lvT pr M j := by
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have h : ∀ i, pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M i := fun i =>
    le_mul_of_one_le_right (mul_nonneg hC₁ hΛ) (one_le_pow₀ hRs)
  unfold lvT
  split_ifs
  · exact h j
  · unfold roundTime
    refine (h _).trans (le_mul_of_one_le_right ((mul_nonneg hC₁ hΛ).trans (h _)) ?_)
    exact Real.one_le_rpow (Real.one_le_rpow hM (by norm_num)) (by positivity)

/-- The restorations of the return `j` lie at distance at least `e^{8T_j}` from the patch of a
part that is still outstanding after the level `j`. -/
private theorem pathFloor_far {lo : TrnLow} {pr : CenPar} {e M : ℝ} (h : TrnHost)
    (ok : h.OK lo pr e M) (hM : 2 ≤ M) (hΛ : 1 ≤ Real.log M) (hC₁ : 4 ≤ pr.C₁)
    (hRs : 1 ≤ pr.Rs) (hH : 1 ≤ lvJ pr M) {ω : h.Ω} (hω : ω ∈ h.warm) {j : ℕ} (hj : 1 ≤ j)
    (hjt : j ≤ lvJ pr M + 499) {S : Finset (TileIndex h.N₁ h.N₂)} (hS : S ⊆ h.outAt pr M ω j)
    {x z u : Site h.L} (hxz : h.R.Δacc (j - 1) ω x z ≠ 0 ∨ h.R.Δacc (j - 1) ω z x ≠ 0)
    (hu : u ∈ h.nb M ω S) : Real.exp (8 * tN h.R j) ≤ torusDist x u := by
  classical
  have hres := (ok.resid ω hω).1
  have key : ∀ a b, h.R.Δacc (j - 1) ω a b ≠ 0 → ∃ P,
      (h.gdT pr M ω).Elig (h.failT pr M ω) j P ∧ ¬ h.failT pr M ω j P ∧
      ∃ A ∈ P, a ∈ (h.rs ω).cells A ∧ b ∈ (h.rs ω).cells A := by
    intro a b hab
    unfold LegRun.Δacc at hab
    rw [Matrix.sum_apply] at hab
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨-, -, hC⟩ := ok.comp
    obtain ⟨hnc, hP⟩ := hC j hj hjt
    obtain ⟨P, hce⟩ : ∃ P : Finset (TileIndex h.N₁ h.N₂),
        ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) P : Fin _) : ℕ) = c :=
      ⟨(Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))).symm ⟨c, hnc ▸ hc.1⟩, by
        rw [Equiv.apply_symm_apply]⟩
    have h3 := hP P ω
    dsimp only at h3
    rw [hce] at h3
    obtain ⟨hcomp, hsup, hacc⟩ := h3
    by_cases hel : (h.gdT pr M ω).Elig
        (fun i Q => ¬ Tests h.R h.rs (lvθ pr M i) ω i Q) j P
    swap
    · rw [ite_eq_right hel] at hcomp
      exact absurd (by rw [hcomp]; rfl) hne
    rw [ite_eq_left hel] at hcomp hsup
    have htests : Tests h.R h.rs (lvθ pr M j) ω j P := by
      intro x'
      rw [← hcomp, ← hsup]
      exact hacc.1 hc.2 x'
    rw [hcomp] at hne
    unfold Resid.Δ at hne
    rw [Matrix.sum_apply] at hne
    obtain ⟨A, hA, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨P, hel, fun hf => hf htests, A, hA, ?_⟩
    have hR := hres A
    by_contra hcon
    rw [not_and_or] at hcon
    apply hne'
    have h1 : (h.rs ω).lr A a b = 0 := hR.2.2.2.1 a b hcon
    have h2 : rdiag ((h.rs ω).dg A) a b = 0 := by
      unfold rdiag
      rcases eq_or_ne a b with rfl | hab'
      · rw [diagonal_apply_eq, hR.2.2.2.2.1 a (hcon.elim id id), Complex.ofReal_zero]
      · rw [diagonal_apply_ne _ hab']
    rw [Matrix.add_apply, h1, h2, add_zero]
  obtain ⟨P, hel, hnf, A, hAP, hxA⟩ : ∃ P, (h.gdT pr M ω).Elig (h.failT pr M ω) j P ∧
      ¬ h.failT pr M ω j P ∧ ∃ A ∈ P, x ∈ (h.rs ω).cells A := by
    rcases hxz with h1 | h1
    · obtain ⟨P, h2, h3, A, h4, h5, -⟩ := key x z h1
      exact ⟨P, h2, h3, A, h4, h5⟩
    · obtain ⟨P, h2, h3, A, h4, -, h5⟩ := key z x h1
      exact ⟨P, h2, h3, A, h4, h5⟩
  have hgone : ∀ y ∈ P, y ∉ (h.gdT pr M ω).out (h.failT pr M ω) j := by
    intro y hy hmem
    have hj' : j - 1 + 1 = j := by omega
    rw [← hj'] at hmem
    rw [GraphData.graphs_mem_out_succ, hj', graphs_eq_compOf hel.1 hy] at hmem
    exact hmem.2.elim (fun h' => h' hel.2) hnf
  unfold CenHost.nb at hu
  rw [Finset.mem_filter] at hu
  obtain ⟨-, z', hz', hzd⟩ := hu
  unfold Resid.supp at hz'
  rw [Finset.mem_biUnion] at hz'
  obtain ⟨B, hB, hz'B⟩ := hz'
  have hBout : B ∈ (h.gdT pr M ω).out (h.failT pr M ω) j := hS hB
  have hAB : A ≠ B := fun e => hgone A hAP (e ▸ hBout)
  have hnadj : ¬ ((h.gdT pr M ω).act j).Adj A B := by
    intro hadj
    have hBprev := (h.gdT pr M ω).graphs_out_anti (h.failT pr M ω) (Nat.sub_le j 1) hBout
    have h1 := graphs_compOf_adj (graphs_subset hel.1 hAP) hBprev hadj
    rw [graphs_eq_compOf hel.1 hAP] at h1
    exact hgone B (h1 ▸ graphs_self_mem _ hBprev) hBout
  have hGa : ¬ (h.Ga j).Adj A B := fun hg => hnadj (Or.inl hg)
  have htx : h.tile x = A := (hres A).2.2.1 x hxA
  have htz : h.tile z' = B := (hres B).2.2.1 z' hz'B
  have hT : tN h.R j = lvT pr M j := ok.nodes.1 j hj (by omega)
  have htri : (torusDist x z' : ℝ) ≤ torusDist x u + torusDist u z' := by
    exact_mod_cast transferSquares_torusDist_triangle x u z'
  have hM0 : 0 < M := by linarith
  have hexp : ∀ c : ℝ, Real.exp (c * Real.log M) = M ^ c := fun c => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hM2 : Real.exp (2 * Real.log M) = M ^ 2 := by rw [hexp, Real.rpow_two]
  rcases eq_or_lt_of_le hj with hj1 | hj2
  · subst hj1
    have h6 : 6 ≤ indexDist A B := by
      by_contra hc
      exact hGa ((ok.first A B).2.2 ⟨hAB, by omega⟩)
    have htile := (ok.tiles A B x z' htx htz).1
    have hpow : (0 : ℝ) ≤ M ^ (30 * pr.C₁) := Real.rpow_nonneg hM0.le _
    have h5 : 5 * M ^ (30 * pr.C₁) ≤ torusDist x z' := by
      refine le_trans ?_ htile
      have h1 : (5 : ℝ) ≤ (indexDist A B : ℝ) - 1 := by
        have : (6 : ℝ) ≤ (indexDist A B : ℝ) := by exact_mod_cast h6
        linarith
      have h2 : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
        le_mul_of_one_le_right hpow (one_le_pow₀ hΛ)
      exact mul_le_mul h1 h2 hpow (by linarith)
    have h8 : Real.exp (8 * tN h.R 1) ≤ M ^ (30 * pr.C₁) := by
      have h9 : lvT pr M 1 = pr.C₁ * Real.log M := by
        unfold lvT levelTime
        rw [ite_eq_left hH, Nat.sub_self, pow_zero, mul_one]
      rw [hT, h9, ← mul_assoc, hexp]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsq : M ^ 2 ≤ M ^ (30 * pr.C₁) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  · have h2j : 2 ≤ j := hj2
    have hfar : Real.exp (10 * lvT pr M j) < torusDist x z' := by
      by_contra hc
      exact hGa ((ok.edges.2.2 j h2j A B).2 ⟨hAB, x, z', htx, htz, not_lt.1 hc⟩)
    have hTlow := pathFloor_le_lvT (pr := pr) (M := M) (by linarith) (by linarith) hRs j
    have h4 : 4 * Real.log M ≤ pr.C₁ * Real.log M := mul_le_mul_of_nonneg_right hC₁ (by linarith)
    rw [hT]
    have h8 : M ^ 2 ≤ Real.exp (8 * lvT pr M j) := by
      rw [← hM2]
      exact Real.exp_le_exp.2 (by linarith)
    have h10 : 2 * Real.exp (8 * lvT pr M j) ≤ Real.exp (10 * lvT pr M j) := by
      have h2 : (2 : ℝ) ≤ Real.exp (2 * lvT pr M j) := by
        have h1 := Real.add_one_le_exp (2 * lvT pr M j)
        linarith
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      ring_nf
    linarith

/-! ### The floor along the legs -/

/-- The Gram floor along successive legs: each jump costs a factor `e` and each leg its loss
`e^{−c}`. -/
private theorem pathFloor_chain {a b d : ℕ → ℝ} {N F c : ℝ} (hN : 0 ≤ N)
    (h0 : Real.exp (-F) * N ≤ b 0) (m : ℕ) (hjump : ∀ i < m, b i - d i * N ≤ a (i + 1))
    (hleg : ∀ i < m, Real.exp (-c) * a (i + 1) ≤ b (i + 1))
    (hd : ∀ i < m, d i ≤ Real.exp (-(F + i * (1 + c) + 1))) :
    Real.exp (-(F + m * (1 + c))) * N ≤ b m := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have ih' := ih (fun i hi => hjump i (by omega)) (fun i hi => hleg i (by omega))
      (fun i hi => hd i (by omega))
    refine le_trans ?_ (hleg m (by omega))
    have e1 : Real.exp (-(F + ((m + 1 : ℕ) : ℝ) * (1 + c)))
        = Real.exp (-c) * (Real.exp (-(F + m * (1 + c))) * Real.exp (-1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf
    rw [e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hjump m (by omega))) (Real.exp_pos _).le
    have h1 : d m ≤ Real.exp (-(F + m * (1 + c))) * Real.exp (-1) := by
      refine (hd m (by omega)).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      ring_nf
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(F + m * (1 + c)))).le
    have h4 := mul_le_mul_of_nonneg_right h1 hN
    have h5 := mul_le_mul_of_nonneg_right h3 hN
    linarith

/-! ### The scalar bounds -/

/-- The return times of the round `s`: consecutive ones differ by a factor at least ten, none
exceeds `t_s`, the first is `C₁ log M` and the `H`-th is `T_H`. -/
private theorem pathFloor_times {pr : CenPar} {M : ℝ} {s : ℕ} (hM : 1 < M) (hΛ : 1 ≤ Real.log M)
    (hC₁ : 800 ≤ pr.C₁) (hRs : 10 ≤ pr.Rs) (hd : 10 ≤ dPow M (6 / 100000))
    (hH : 1 ≤ lvJ pr M) :
    (∀ i < lvJ pr M + s - 1, 10 * lvT pr M (i + 1) ≤ lvT pr M (i + 2)) ∧
      (∀ i ≤ lvJ pr M + s - 1, lvT pr M (i + 1) ≤ roundTime pr.C₁ pr.Rs M s) ∧
      lvT pr M 1 = pr.C₁ * Real.log M ∧
      lvT pr M (lvJ pr M) = levelTime pr.C₁ pr.Rs M (lvJ pr M) := by
  have hM0 : 0 < M := by linarith only [hM]
  have hdD : ∀ x : ℝ, 0 ≤ x → 1 ≤ dPow M x := fun x hx =>
    Real.one_le_rpow (Real.one_le_rpow hM.le (by norm_num)) hx
  have hCΛ : 0 ≤ pr.C₁ * Real.log M := mul_nonneg (by linarith only [hC₁]) (by linarith only [hΛ])
  have hTH0 : 0 ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) :=
    mul_nonneg hCΛ (pow_nonneg (by linarith only [hRs]) _)
  have hTround : ∀ m : ℕ, roundTime pr.C₁ pr.Rs M m
      = levelTime pr.C₁ pr.Rs M (lvJ pr M) * dPow M (6 / 100000 * m) := fun m => rfl
  have hlvL : ∀ j, j ≤ lvJ pr M → lvT pr M j = pr.C₁ * Real.log M * pr.Rs ^ (j - 1) := by
    intro j hj
    unfold lvT levelTime
    rw [ite_eq_left hj]
  have hlvH : ∀ m, lvT pr M (lvJ pr M + m)
      = levelTime pr.C₁ pr.Rs M (lvJ pr M) * dPow M (6 / 100000 * m) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.add_zero, hlvL _ le_rfl]
      simp [dPow, levelTime]
    · unfold lvT
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hTround]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rcases le_or_gt (i + 2) (lvJ pr M) with h2 | h2
    · rw [hlvL (i + 1) (by omega), hlvL (i + 2) h2, show i + 2 - 1 = i + 1 from rfl,
        show i + 1 - 1 = i from rfl, pow_succ]
      have h0 : 0 ≤ pr.C₁ * Real.log M * pr.Rs ^ i :=
        mul_nonneg hCΛ (pow_nonneg (by linarith only [hRs]) _)
      have := mul_le_mul_of_nonneg_left hRs h0
      linarith only [this]
    · obtain ⟨m, hm⟩ : ∃ m, i + 1 = lvJ pr M + m := ⟨i + 1 - lvJ pr M, by omega⟩
      rw [show i + 2 = lvJ pr M + (m + 1) by omega, hm, hlvH, hlvH]
      have e1 : dPow M (6 / 100000 * ((m + 1 : ℕ) : ℝ))
          = dPow M (6 / 100000 * (m : ℝ)) * dPow M (6 / 100000) := by
        unfold dPow Transmission.transD
        rw [← Real.rpow_add (Real.rpow_pos_of_pos hM0 _)]
        congr 1
        push_cast
        ring
      rw [e1]
      have h0 : 0 ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) * dPow M (6 / 100000 * (m : ℝ)) :=
        mul_nonneg hTH0 (le_trans zero_le_one (hdD _ (by positivity)))
      have := mul_le_mul_of_nonneg_left hd h0
      linarith only [this]
  · rw [hTround]
    rcases le_or_gt (i + 1) (lvJ pr M) with h2 | h2
    · rw [hlvL (i + 1) h2]
      have h3 : pr.C₁ * Real.log M * pr.Rs ^ (i + 1 - 1)
          ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hRs]) (by omega)) hCΛ
      exact h3.trans (le_mul_of_one_le_right hTH0 (hdD _ (by positivity)))
    · obtain ⟨m, hm⟩ : ∃ m, i + 1 = lvJ pr M + m := ⟨i + 1 - lvJ pr M, by omega⟩
      rw [hm, hlvH]
      refine mul_le_mul_of_nonneg_left ?_ hTH0
      refine Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hM.le (by norm_num)) ?_
      have h3 : (m : ℝ) ≤ s := by exact_mod_cast (show m ≤ s by omega)
      linarith only [h3]
  · rw [hlvL 1 hH, Nat.sub_self, pow_zero, mul_one]
  · rw [hlvL _ le_rfl]
    rfl

/-- The total loss of (34.16) [trn:gram] is at most `R_s/(H₃ log M)` once the row
`B (T_H + log M + √T + T √(k_*/K)) log M ≤ δ R_s` holds. -/
private theorem pathFloor_row {B C TH Λ T q R δ H₃ x cb : ℝ} (hC : 1 ≤ C)
    (hB : 1000 * C + 1000 ≤ B) (hΛ : 1 ≤ Λ) (hTH : 0 ≤ TH) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hH₃ : 1 ≤ H₃) (hδ : 0 < δ) (hδH : δ * H₃ ≤ 1) (hx : x ≤ 500)
    (hcb : cb = C * (Real.sqrt T + 2 * T * q))
    (hrow : B * (TH + Λ + Real.sqrt T + T * q) * Λ ≤ δ * R) :
    1 / 80 * TH / 2 + x * (1 + cb) ≤ R / (H₃ * Λ) := by
  have hsqT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hTq : 0 ≤ T * q := mul_nonneg hT hq
  have hB0 : 0 ≤ B := by linarith only [hC, hB]
  have hB1 : 1 ≤ B := by linarith only [hC, hB]
  have hcb0 : 0 ≤ cb := by
    rw [hcb]
    exact mul_nonneg (by linarith only [hC])
      (add_nonneg hsqT (mul_nonneg (by linarith only [hT]) hq))
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = TH + Λ + Real.sqrt T + T * q := ⟨_, rfl⟩
  rw [← hX] at hrow
  have hX0 : 0 ≤ X := by
    rw [hX]
    linarith only [hTH, hΛ, hsqT, hTq]
  have h1 : 1 / 80 * TH / 2 + x * (1 + cb) ≤ B * X := by
    have h0 : x * (1 + cb) ≤ 500 * (1 + cb) :=
      mul_le_mul_of_nonneg_right hx (by linarith only [hcb0])
    have h2 : TH ≤ B * TH := le_mul_of_one_le_left hTH hB1
    have h3 : 500 ≤ B * Λ := by
      have h4 : B ≤ B * Λ := le_mul_of_one_le_right hB0 hΛ
      linarith only [h4, hB, hC]
    have h5 : 500 * C * Real.sqrt T ≤ B * Real.sqrt T :=
      mul_le_mul_of_nonneg_right (by linarith only [hC, hB]) hsqT
    have h6 : 1000 * C * (T * q) ≤ B * (T * q) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC, hB]) hTq
    have h7 : 500 * (1 + cb) = 500 + 500 * C * Real.sqrt T + 1000 * C * (T * q) := by
      rw [hcb]
      ring
    have h8 : B * X = B * TH + B * Λ + B * Real.sqrt T + B * (T * q) := by
      rw [hX]
      ring
    linarith only [h0, h2, h3, h5, h6, h7, h8, hTH]
  have h9 : 0 ≤ B * X * Λ := mul_nonneg (mul_nonneg hB0 hX0) (by linarith only [hΛ])
  have hR0 : 0 ≤ R := nonneg_of_mul_nonneg_right (h9.trans hrow) hδ
  rw [le_div_iff₀ (mul_pos (by linarith only [hH₃]) (by linarith only [hΛ]))]
  have h10 : (1 / 80 * TH / 2 + x * (1 + cb)) * (H₃ * Λ) ≤ B * X * Λ * H₃ := by
    refine (mul_le_mul_of_nonneg_right h1
      (mul_nonneg (by linarith only [hH₃]) (by linarith only [hΛ]))).trans (le_of_eq ?_)
    ring
  refine h10.trans ((mul_le_mul_of_nonneg_right hrow (by linarith only [hH₃])).trans ?_)
  have h11 := mul_le_mul_of_nonneg_right hδH hR0
  linarith only [h11]

/-- The union over the short paths: `2 L² 4^{k_* − 1}` paths, `H + s ≤ M²` legs and the two leg
bounds together are at most `V^{−61}`, `V = L²`. -/
private theorem pathFloor_union {L k n : ℕ} [NeZero L] {M K Ce ce c cv B δ X Z : ℝ}
    (hM : 2 * Ce + 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hCe : 1 ≤ Ce)
    (hK : 0 < K) (hn : (n : ℝ) ≤ M ^ 2) (hvol : Real.log ((L : ℝ) ^ 2) ≤ cv * K)
    (hcv : cv ≤ min ce c / 124) (hrow : B * (Real.log M + k) ≤ δ * K) (hδ : δ ≤ min ce c / 2)
    (hB : Ce + 1000 ≤ B) (hX : X = Ce * (1 + M) * Real.exp (Ce * k - ce * K))
    (hZ : Z = Real.exp (-(c * K))) :
    ((2 * L ^ 2 * 4 ^ (k - 1) : ℕ) : ℝ) * ((n : ℝ) * (X + Z)) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
  have hM0 : 0 < M := by linarith only [hM, hCe]
  have hM1 : 1 ≤ M := by linarith only [hM, hCe]
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg (by linarith only [hCe]) (by linarith only [hM1]))
      (Real.exp_pos _).le
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact (Real.exp_pos _).le
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min ce c := ⟨_, rfl⟩
  rw [← hmdef] at hcv hδ
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = Real.exp (Ce * k - m * K) := ⟨_, rfl⟩
  have hE10 : 0 < E1 := by rw [hE1]; exact Real.exp_pos _
  have hXZ : X + Z ≤ M ^ 2 * E1 := by
    have h1 : X ≤ Ce * (1 + M) * E1 := by
      rw [hX, hE1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (mul_nonneg (by linarith only [hCe]) (by linarith only [hM1]))
      have := mul_le_mul_of_nonneg_right (hmdef.le.trans (min_le_left ce c)) hK.le
      linarith only [this]
    have h2 : Z ≤ E1 := by
      rw [hZ, hE1]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_right (hmdef.le.trans (min_le_right ce c)) hK.le
      have h4 : 0 ≤ Ce * (k : ℝ) := mul_nonneg (by linarith only [hCe]) (Nat.cast_nonneg _)
      linarith only [h3, h4]
    have h5 : Ce * (1 + M) + 1 ≤ M ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_right hM hM0.le
      have h7 : Ce ≤ Ce * M := le_mul_of_one_le_right (by linarith only [hCe]) hM1
      rw [sq]
      linarith only [h6, h7, hM, hCe]
    have h8 := mul_le_mul_of_nonneg_right h5 hE10.le
    linarith only [h1, h2, h8]
  have hcard : ((2 * L ^ 2 * 4 ^ (k - 1) : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 * (M * 4 ^ k) := by
    have h1 : (4 : ℝ) ^ (k - 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    push_cast
    have h2 : 2 * (4 : ℝ) ^ (k - 1) ≤ M * 4 ^ k :=
      mul_le_mul (by linarith only [hM, hCe]) h1 (by positivity) hM0.le
    have h3 := mul_le_mul_of_nonneg_left h2 hL2.le
    linarith only [h3]
  have hV : ((L : ℝ) ^ 2) ^ 62 ≤ Real.exp (m * K / 2) := by
    have h3 : cv * K ≤ m / 124 * K := mul_le_mul_of_nonneg_right hcv hK.le
    calc ((L : ℝ) ^ 2) ^ 62 = Real.exp (62 * Real.log ((L : ℝ) ^ 2)) := by
          rw [show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
            Real.exp_log hL2]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hvol, h3])
  have hexp : M ^ 5 * 4 ^ k * E1 ≤ Real.exp (-(m * K / 2)) := by
    have h1 : M ^ 5 = Real.exp (5 * Real.log M) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hM0]
    have h2 : (4 : ℝ) ^ k = Real.exp (k * Real.log 4) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [h1, h2, hE1, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith only [this]
    have h4 : (k : ℝ) * (Real.log 4 + Ce) ≤ B * k := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (by linarith only [h3, hB]) (Nat.cast_nonneg _)
    have h5 : 5 * Real.log M ≤ B * Real.log M :=
      mul_le_mul_of_nonneg_right (by linarith only [hB, hCe]) (by linarith only [hΛ])
    have h6 : δ * K ≤ m / 2 * K := mul_le_mul_of_nonneg_right hδ hK.le
    linarith only [h4, h5, h6, hrow]
  have hfin : (L : ℝ) ^ 2 * Real.exp (-(m * K / 2)) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
    have h1 : Real.exp (-(m * K / 2)) ≤ (((L : ℝ) ^ 2) ^ 62)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (pow_pos hL2 _) hV
    refine (mul_le_mul_of_nonneg_left h1 hL2.le).trans (le_of_eq ?_)
    rw [Real.rpow_neg hL2.le, show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      pow_succ' _ 61, mul_inv, ← mul_assoc, mul_inv_cancel₀ hL2.ne', one_mul]
  have h1 : (n : ℝ) * (X + Z) ≤ M ^ 2 * (M ^ 2 * E1) :=
    mul_le_mul hn hXZ (add_nonneg hX0 hZ0) (sq_nonneg _)
  refine (mul_le_mul hcard h1 (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hX0 hZ0))
    (mul_nonneg hL2.le (mul_nonneg hM0.le (by positivity)))).trans (le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left hexp hL2.le).trans hfin))
  ring

/-! ### One short path -/

/-- One short path of `k_*` sites at the round `s`: the histories of the warm event with local
unmarked cost at most `U_*`, the common estimates through the round and a part outstanding before
the round whose patch holds the path, on which the path space loses the floor of (34.16)
[trn:gram], have probability at most `(H + s)(P_K + P_L)`, where `P_K` bounds the first failing leg
of (25.3) [low:A:3] and `P_L` the loss of (25.8) [low:A:8] on one leg of a round. -/
private theorem pathFloor_path {lo : TrnLow} {pr : CenPar} {e M : ℝ} (h : TrnHost)
    (ok : h.OK lo pr e M) (s : ℕ) (hs : 1 ≤ s) (hs5 : s ≤ 500) (hM : 2 ≤ M)
    (hΛ : 1 ≤ Real.log M) (hC₁ : 800 ≤ pr.C₁) (hRs : 1 ≤ pr.Rs) (hH : 1 ≤ lvJ pr M)
    (hγ : 0 < (h.R.leg 0).γ) (p : Fin (termLen M) → Site h.L)
    (q : h.Ω → Src h.L (termLen M))
    (hq : ∀ ω ∈ h.warm ∩ {ω | h.pathCost pr M ω p ≤ termU M},
      WarmEnd (h.R.datAt ω 0 (h.R.ret 0)) p pr.H₁ h.Y (3 / 4 * lo.d₁ * termLen M) (q ω))
    (τs : ℕ → h.Ω → ℕ)
    (hτ : ∀ i ≤ lvJ pr M + s - 1, ∀ ω : h.Ω, (∀ j ≤ legLen h.R i,
      ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
      legLen h.R i < τs i ω)
    (G C cb lam : ℝ) (hcb : 0 ≤ cb)
    (hratio : ∀ i < lvJ pr M + s - 1, 10 * legEnd h.R i ≤ legEnd h.R (i + 1))
    (hloss : ∀ i, lvJ pr M ≤ i → i ≤ lvJ pr M + s - 1 →
      C * (Real.sqrt (legEnd h.R i - legEnd h.R (i - 1)) +
        (legEnd h.R i - legEnd h.R (i - 1)) *
          Real.sqrt ((termLen M + 1) * (h.R.leg i).γ)) ≤ cb)
    (hbig : ∀ i < lvJ pr M + s - 1, 1 / 80 * legEnd h.R (lvJ pr M - 1) / 2 + s * (1 + cb) + 1 ≤
      Real.exp (legEnd h.R i) / 10)
    (hlam : 1 / 80 * legEnd h.R (lvJ pr M - 1) / 2 + s * (1 + cb) ≤ lam)
    (PK PL : ENNReal)
    (hPK : ∀ i ≤ lvJ pr M + s - 1, h.μ ({ω | ω ∈ h.warm ∧ h.pathCost pr M ω p ≤ termU M ∧
        ((h.R.leg 0).st ω 0).2 ∈ (h.R.leg 0).guard ω ((h.R.leg 0).k₀ + 0)} ∩
      {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
        (∀ i' < i, JumpClose h.R (q ω).1 (1 / 10) i' ω) ∧
        (∀ i' < i, LegKept h.R (q ω).1 G (1 / 80) i' ω) ∧
        ¬ LegKept h.R (q ω).1 G (1 / 80) i ω}) ≤ PK)
    (hPL : ∀ i, lvJ pr M ≤ i → i ≤ lvJ pr M + s - 1 →
      h.μ ({ω | KeptBound ((h.R.leg i).dat ω 0) (q ω).1
          (Real.exp (-(1 / 80 * legEnd h.R i / 2))) G} ∩
        {ω | ∃ j < τs i ω,
          let a := (h.R.leg i).t j - (h.R.leg i).t 0
          1 ≤ a ∧ ∃ θ : Fin (termLen M) → ℝ,
            Rq ((h.R.leg i).dat ω j) (colVec (q ω).1 θ) <
              Real.exp (-(C * (Real.sqrt a +
                a * Real.sqrt ((termLen M + 1) * (h.R.leg i).γ)))) *
                Rq ((h.R.leg i).dat ω 0) (colVec (q ω).1 θ)}) ≤ PL) :
    h.μ {ω | ω ∈ h.warm ∧ h.pathCost pr M ω p ≤ termU M ∧
        GrowthGood (pr.grow lo.toLowPar) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (lvJ pr M + s) ∧
        (∃ S, S ⊆ h.outAt pr M ω (lvJ pr M + s - 1) ∧ ∀ i, p i ∈ h.nb M ω S) ∧
        ¬ PathSpace (h.dR ω (lvJ pr M + s)) p (3 / 4 * lo.d₁ * termLen M) lam}
      ≤ (lvJ pr M + s : ℕ) * (PK + PL) := by
  classical
  have hR := ok.coh
  have hJ1 : lvJ pr M + s - 1 + 1 = lvJ pr M + s := by omega
  have hk0 : ∀ i, (h.R.leg i).k₀ = h.R.ret i := hR.2.1
  have hγi : ∀ i, (h.R.leg i).γ = (h.R.leg 0).γ := fun i => (hR.2.2.1 i).2.1
  have htm : ∀ i j, (h.R.leg i).t j = gridTime (h.R.leg 0).g (h.R.ret i + j) := fun i j => by
    unfold Run.t
    rw [hk0 i, (hR.2.2.1 i).2.2.2.1]
  have hlen : ∀ i, h.R.ret i + legLen h.R i = h.R.ret (i + 1) := fun i => by
    have : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
    unfold legLen
    omega
  have htend : ∀ i, (h.R.leg i).t (legLen h.R i) = legEnd h.R i := fun i => by
    rw [htm, hlen]
    rfl
  have htstart : ∀ i, (h.R.leg (i + 1)).t 0 = legEnd h.R i := fun i => by
    rw [htm, Nat.add_zero]
    rfl
  have hend0 : ∀ i ≤ lvJ pr M + s - 1, pr.C₁ * Real.log M ≤ legEnd h.R i := by
    intro i hi
    have h1 : legEnd h.R i = lvT pr M (i + 1) := ok.nodes.1 (i + 1) (by omega) (by omega)
    rw [h1]
    exact pathFloor_le_lvT (by linarith) (by linarith) hRs _
  have h800 : 800 ≤ pr.C₁ * Real.log M := by
    have := mul_le_mul hC₁ hΛ zero_le_one (by linarith)
    linarith
  have hbase : ∀ i, (h.R.leg i).BaseOK := by
    obtain ⟨Ng, hh⟩ := ok.hyps
    exact fun i => (hh i).2.1
  let Kset : ℕ → Set h.Ω := fun i =>
    {ω | ω ∈ h.warm ∧ h.pathCost pr M ω p ≤ termU M ∧
        ((h.R.leg 0).st ω 0).2 ∈ (h.R.leg 0).guard ω ((h.R.leg 0).k₀ + 0)} ∩
      {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
        (∀ i' < i, JumpClose h.R (q ω).1 (1 / 10) i' ω) ∧
        (∀ i' < i, LegKept h.R (q ω).1 G (1 / 80) i' ω) ∧
        ¬ LegKept h.R (q ω).1 G (1 / 80) i ω}
  let Lset : ℕ → Set h.Ω := fun i =>
    {ω | KeptBound ((h.R.leg i).dat ω 0) (q ω).1
        (Real.exp (-(1 / 80 * legEnd h.R i / 2))) G} ∩
      {ω | ∃ j < τs i ω,
        let a := (h.R.leg i).t j - (h.R.leg i).t 0
        1 ≤ a ∧ ∃ θ : Fin (termLen M) → ℝ,
          Rq ((h.R.leg i).dat ω j) (colVec (q ω).1 θ) <
            Real.exp (-(C * (Real.sqrt a + a * Real.sqrt ((termLen M + 1) * (h.R.leg i).γ)))) *
              Rq ((h.R.leg i).dat ω 0) (colVec (q ω).1 θ)}
  have hsub : {ω | ω ∈ h.warm ∧ h.pathCost pr M ω p ≤ termU M ∧
        GrowthGood (pr.grow lo.toLowPar) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (lvJ pr M + s) ∧
        (∃ S, S ⊆ h.outAt pr M ω (lvJ pr M + s - 1) ∧ ∀ i, p i ∈ h.nb M ω S) ∧
        ¬ PathSpace (h.dR ω (lvJ pr M + s)) p (3 / 4 * lo.d₁ * termLen M) lam} ⊆
      (⋃ i ∈ Finset.range (lvJ pr M + s), Kset i) ∪
        (⋃ i ∈ Finset.Ico (lvJ pr M) (lvJ pr M + s), Lset i) := by
    rintro ω ⟨hw, hcost, hG, ⟨S, hS, hnb⟩, hnot⟩
    have hq' := hq ω ⟨hw, hcost⟩
    have halive : ∀ i ≤ lvJ pr M + s - 1, ∀ j ≤ legLen h.R i,
        ((h.R.leg i).st ω j).1 = true ∧
          ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j) := by
      intro i hi j hj
      obtain ⟨h1, h2, -⟩ := hG.1 i (by omega) j hj
      exact ⟨h1, h2⟩
    have hτω : ∀ i ≤ lvJ pr M + s - 1, legLen h.R i < τs i ω := fun i hi =>
      hτ i hi ω (halive i hi)
    have hjmp : ∀ i < lvJ pr M + s - 1, JumpClose h.R (q ω).1 (1 / 10) i ω := by
      intro i hi
      have hop := hG.2.2.1 (i + 1) (by omega) (by omega) (Finset.univ.image p)
        (fun x z u hxz hu => by
          obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
          have hSj : S ⊆ h.outAt pr M ω (i + 1) := hS.trans
            ((h.gdT pr M ω).graphs_out_anti (h.failT pr M ω) (by omega))
          exact pathFloor_far h ok hM hΛ (by linarith) hRs hH hw (by omega) (by omega) hSj hxz
            (hnb m))
      have hin : gIn h.R ω (i + 1) = (h.R.leg i).dat ω (legLen h.R i) := rfl
      have hout : gOut h.R ω (i + 1) = (h.R.leg (i + 1)).dat ω 0 := by
        unfold gOut LegRun.datAt
        rw [Nat.sub_self]
      rw [hin, hout] at hop
      obtain ⟨hW, hm, hβ, hy⟩ := pathFloor_root (h.R.leg i) (hbase i) (by rw [hγi]; exact hγ) ω
        (legLen h.R i) (halive i (by omega) _ le_rfl).2
      obtain ⟨hWs, hms, hβs, hys⟩ := pathFloor_root (h.R.leg (i + 1)) (hbase (i + 1))
        (by rw [hγi]; exact hγ) ω 0 (halive (i + 1) (by omega) 0 (Nat.zero_le _)).2
      rw [hγi] at hm hms
      rw [hγi, htend] at hβ
      rw [hγi, htstart] at hβs
      have ht0 : 0 ≤ legEnd h.R i := by
        have := hend0 i (by omega)
        linarith
      have hκ : ((h.R.leg i).dat ω (legLen h.R i)).β * ((h.R.leg i).dat ω (legLen h.R i)).m
          ≤ 1 := by
        rw [hβ, hm, mul_comm (h.R.leg 0).γ, mul_assoc, mul_one_div_cancel hγ.ne', mul_one]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 ht0)
      unfold JumpClose
      dsimp only
      intro θ
      have e1 : Real.exp (-(1 / 10 * Real.exp (legEnd h.R i)))
          = Real.exp (-(Real.exp (tN h.R (i + 1)) / 10)) := by
        rw [show tN h.R (i + 1) = legEnd h.R i from rfl]
        ring_nf
      rw [e1]
      exact pathFloor_close hW hWs (hms.trans hm.symm) (hβs.trans hβ.symm)
        (by rw [hm]; positivity) (by rw [hβ]; positivity) hκ hy hys (S := (q ω).1)
        (U := Finset.univ.image p)
        (fun x hx j => hq'.1.1 x
          (fun m hm' => hx (Finset.mem_image.2 ⟨m, Finset.mem_univ _, hm'⟩)) j)
        (Real.exp_pos _).le hop θ
    by_cases hkept : ∀ i ≤ lvJ pr M + s - 1, LegKept h.R (q ω).1 G (1 / 80) i ω
    swap
    · left
      push Not at hkept
      have hex : ∃ i, i ≤ lvJ pr M + s - 1 ∧ ¬ LegKept h.R (q ω).1 G (1 / 80) i ω := hkept
      obtain ⟨hi1, hi2⟩ := Nat.find_spec hex
      refine Set.mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_range.2 (by omega),
        ⟨hw, hcost, (halive 0 (by omega) 0 (Nat.zero_le _)).2⟩,
        fun i' hi' => hτω i' (by omega), fun i' hi' => hjmp i' (by omega), fun i' hi' => ?_, hi2⟩
      by_contra hc
      exact Nat.find_min hex hi' ⟨by omega, hc⟩
    right
    by_contra hno
    apply hnot
    have hleg : ∀ i, lvJ pr M ≤ i → i ≤ lvJ pr M + s - 1 → ∀ θ : Fin (termLen M) → ℝ,
        Real.exp (-cb) * Rq ((h.R.leg i).dat ω 0) (colVec (q ω).1 θ)
          ≤ Rq ((h.R.leg i).dat ω (legLen h.R i)) (colVec (q ω).1 θ) := by
      intro i hi1 hi2 θ
      have hi0 : i - 1 + 1 = i := by omega
      have htS : (h.R.leg i).t 0 = legEnd h.R (i - 1) := by
        have := htstart (i - 1)
        rwa [hi0] at this
      have haa : (h.R.leg i).t (legLen h.R i) - (h.R.leg i).t 0
          = legEnd h.R i - legEnd h.R (i - 1) := by rw [htend, htS]
      have ha1 : 1 ≤ legEnd h.R i - legEnd h.R (i - 1) := by
        have h1 := hratio (i - 1) (by omega)
        rw [hi0] at h1
        have h2 := hend0 (i - 1) (by omega)
        linarith
      have hgood : ¬ Rq ((h.R.leg i).dat ω (legLen h.R i)) (colVec (q ω).1 θ) <
          Real.exp (-(C * (Real.sqrt (legEnd h.R i - legEnd h.R (i - 1)) +
            (legEnd h.R i - legEnd h.R (i - 1)) *
              Real.sqrt ((termLen M + 1) * (h.R.leg i).γ)))) *
            Rq ((h.R.leg i).dat ω 0) (colVec (q ω).1 θ) := by
        intro hlt
        refine hno (Set.mem_iUnion₂.2 ⟨i, Finset.mem_Ico.2 ⟨hi1, by omega⟩,
          ((hkept i hi2).1 0 (Nat.zero_le _)), legLen h.R i, hτω i hi2, ?_⟩)
        dsimp only
        rw [haa]
        exact ⟨ha1, θ, hlt⟩
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (hloss i hi1 hi2))) ?_) (not_lt.1 hgood)
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfloor : ∀ θ : Fin (termLen M) → ℝ, Real.exp (-lam) * l2sq (colVec (q ω).1 θ)
        ≤ Rq (h.dR ω (lvJ pr M + s)) (colVec (q ω).1 θ) := by
      intro θ
      have hv0 : 0 ≤ l2sq (colVec (q ω).1 θ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h0 : Real.exp (-(1 / 80 * legEnd h.R (lvJ pr M - 1) / 2))
          * l2sq (colVec (q ω).1 θ)
          ≤ Rq ((h.R.leg (lvJ pr M - 1)).dat ω (legLen h.R (lvJ pr M - 1)))
            (colVec (q ω).1 θ) := ((hkept (lvJ pr M - 1) (by omega)).2 θ).1
      have hch : Real.exp (-(1 / 80 * legEnd h.R (lvJ pr M - 1) / 2 + s * (1 + cb)))
          * l2sq (colVec (q ω).1 θ)
          ≤ Rq ((h.R.leg (lvJ pr M - 1 + s)).dat ω (legLen h.R (lvJ pr M - 1 + s)))
            (colVec (q ω).1 θ) := by
        refine pathFloor_chain
          (a := fun m => Rq ((h.R.leg (lvJ pr M - 1 + m)).dat ω 0) (colVec (q ω).1 θ))
          (b := fun m => Rq ((h.R.leg (lvJ pr M - 1 + m)).dat ω
            (legLen h.R (lvJ pr M - 1 + m))) (colVec (q ω).1 θ))
          (d := fun m => Real.exp (-(1 / 10 * Real.exp (legEnd h.R (lvJ pr M - 1 + m)))))
          hv0 h0 s (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
        · have hj := (hjmp (lvJ pr M - 1 + m) (by omega) θ).1
          have := (abs_le.1 hj).1
          change Rq ((h.R.leg (lvJ pr M - 1 + m)).dat ω (legLen h.R (lvJ pr M - 1 + m)))
              (colVec (q ω).1 θ)
              - Real.exp (-(1 / 10 * Real.exp (legEnd h.R (lvJ pr M - 1 + m))))
                * l2sq (colVec (q ω).1 θ)
            ≤ Rq ((h.R.leg (lvJ pr M - 1 + m + 1)).dat ω 0) (colVec (q ω).1 θ)
          linarith
        · exact hleg (lvJ pr M - 1 + (m + 1)) (by omega) (by omega) θ
        · refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h1 := hbig (lvJ pr M - 1 + m) (by omega)
          have h2 : (m : ℝ) * (1 + cb) ≤ s * (1 + cb) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm.le) (by linarith)
          linarith
      have e1 : lvJ pr M - 1 + s = lvJ pr M + s - 1 := by omega
      rw [e1] at hch
      have hdR : h.dR ω (lvJ pr M + s)
          = (h.R.leg (lvJ pr M + s - 1)).dat ω (legLen h.R (lvJ pr M + s - 1)) := by
        rw [← hJ1]
        rfl
      rw [hdR]
      exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hlam)) hv0) hch
    exact pathFloor_space hq'.1 hfloor
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 : h.μ (⋃ i ∈ Finset.range (lvJ pr M + s), Kset i) ≤ (lvJ pr M + s : ℕ) * PK := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ PK
      fun i hi => hPK i ?_).trans (le_of_eq ?_))
    · rw [Finset.mem_range] at hi
      omega
    · rw [nsmul_eq_mul, Finset.card_range]
  have h2 : h.μ (⋃ i ∈ Finset.Ico (lvJ pr M) (lvJ pr M + s), Lset i)
      ≤ (lvJ pr M + s : ℕ) * PL := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ PL
      fun i hi => ?_).trans ?_)
    · rw [Finset.mem_Ico] at hi
      exact hPL i hi.1 (by omega)
    · rw [nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul' (Nat.cast_le.2 (Nat.sub_le _ _)) le_rfl
  rw [mul_add]
  exact add_le_add h1 h2

/-! ### The order of the constants -/

/-- The ranges of the low data that the path floors use. -/
private theorem pathFloor_low {lo : TrnLow} (hlo : lo.OK) : lo.gp.q = 1 / 8 ∧ 1 ≤ lo.gp.J ∧
    1 ≤ lo.gp.Ac ∧ 0 < lo.cq ∧ 1 ≤ lo.Cq ∧ 0 ≤ lo.CF ∧ 0 < lo.d₁ := by
  obtain ⟨⟨hq, hJ, hA, -, -, -, -, -, -, -, -, -, -, hcq, -, hCq, -, -, -, hCF, -⟩, -, -,
    hd₁, -⟩ := hlo
  exact ⟨hq, hJ, hA, hcq, hCq, hCF, hd₁⟩

set_option maxHeartbeats 600000 in
-- the order of the constants, the two leg statements and the union over paths in one proof
open Classical in
/-- (34.16) [trn:gram] in the order of the constants of §34, for evolutions whose tested parts bound
the local unmarked cost of the paths of their patch by their unmarked weight. The low data are a
function of `H₂`, and the coefficient of the two leg statements is chosen after `H₂`. -/
private theorem pathFloor_order_low (low : ℝ → TrnLow)
    (hlow : ∀ H, 1 ≤ H → (low H).gp.q = 1 / 8 ∧ 1 ≤ (low H).gp.J ∧ 1 ≤ (low H).gp.Ac ∧
      0 < (low H).cq ∧ 1 ≤ (low H).Cq ∧ 0 ≤ (low H).CF ∧ 0 < (low H).d₁) (hK : LegKeepStmt)
    (hL : LegLossStmt) : InOrder fun pr e M => ∀ h : TrnHost, h.OK (low pr.H₂) pr e M →
      (∀ ω ∈ h.warm, ∀ s, 1 ≤ s → s ≤ 500 → ∀ P, h.Tst pr M ω (lvJ pr M + s) P →
        ∀ p : Fin (termLen M) → Site h.L, (∀ i, p i ∈ h.nb M ω P) →
          h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A) →
      ∀ s, 1 ≤ s → s ≤ 500 →
      h.μ {ω | ω ∈ h.Base (low pr.H₂) pr M ∧ h.Prev (low pr.H₂) pr e M s ω ∧
        h.Arr (low pr.H₂) pr e M s ω ∧ h.Ent (low pr.H₂) pr M s ω ∧
        ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.FloorS (low pr.H₂) pr M s ω S}
        ≤ h.small := by
  unfold InOrder
  refine Eventually.of_forall fun k => ?_
  refine (eventually_ge_atTop (1 : ℝ)).mono fun H₁ hH₁ => ?_
  refine Eventually.of_forall fun τ => Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  have hlo := hlow H₂ hH₂
  obtain ⟨lo, elo⟩ : ∃ lo : TrnLow, lo = low H₂ := ⟨_, rfl⟩
  rw [← elo] at hlo
  obtain ⟨hq, hgpJ, hgpA, hcq, hCq, hCF, hd₁⟩ := hlo
  have hpow : 0 < lo.pow := by unfold LowPar.pow; linarith
  have hgp : 0 < lo.gp.q ∧ lo.gp.q < 1 ∧ 1 ≤ lo.gp.J ∧ 1 ≤ lo.gp.Ac :=
    ⟨by rw [hq]; norm_num, by rw [hq]; norm_num, hgpJ, hgpA⟩
  obtain ⟨H₀, -, hkeep0⟩ := hK lo.gp hgp lo.aH lo.pow hpow
  obtain ⟨H₀', -, hloss0⟩ := hL lo.gp hgp lo.aH lo.pow hpow
  obtain ⟨Ce, ce, γ₀, T₀, hCe, hce, hγ₀, -, AF0, hkeep1⟩ := hkeep0 (1 / 80) (1 / 10)
    (max H₀ (2 * H₁)) (by norm_num) (by norm_num) (by norm_num) (le_max_left _ _)
  obtain ⟨C, c, c₀, γ₁, hC, hc, hc₀, hγ₁, AF1, hloss1⟩ := hloss0
    (max H₀' (2 * max H₀ (2 * H₁))) (le_max_left _ _)
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (800 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc₃ : (0 : ℝ) < c₃)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min ce c / 124 by positivity)] with cv hcv
  filter_upwards [eventually_ge_atTop AF0, eventually_ge_atTop AF1] with AF hAF hAF'
  obtain ⟨N0k, hkeep2⟩ := hkeep1 AF hAF
  obtain ⟨N0l, hloss2⟩ := hloss1 AF hAF'
  filter_upwards [eventually_ge_atTop N0k, eventually_ge_atTop N0l] with N0 hN0 hN0'
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1000 * C + Ce + lo.Cq + 1000 + 1 / γ₀ + 1 / γ₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / H₃) (min (c₀ / 2) (min ce c / 2)) := ⟨_, rfl⟩
  have h1γ₀ : 0 ≤ 1 / γ₀ := by positivity
  have h1γ₁ : 0 ≤ 1 / γ₁ := by positivity
  have hB1 : 1 ≤ B := by linarith
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (one_div_pos.2 (by linarith)) (lt_min (by positivity)
      (div_pos (lt_min hce hc) two_pos))
  have hdL : ∀ᶠ M : ℝ in atTop, 10 ≤ dPow M (6 / 100000) := by
    filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10000 * (6 / 100000) by
      norm_num)).eventually_ge_atTop 10, eventually_ge_atTop (0 : ℝ)] with M h1 h2
    unfold dPow Transmission.transD
    rwa [← Real.rpow_mul h2]
  filter_upwards [trn_rows (C₁ := C₁) (Rs := Rs) (c₃ := c₃) (d₁ := lo.d₁) (B := B) (δ := δ)
      (by linarith) (by linarith) hc₃ hd₁ hB1 hδ,
    path_schedule_eventually (cp := 1) (C₁ := C₁) (R := Rs) (c₃ := c₃) one_pos (by linarith)
      (by linarith) hc₃,
    hdL, eventually_ge_atTop (2 * Ce + 1), eventually_ge_atTop (10 * (2000 * C + 502)),
    eventually_ge_atTop (H₁ ^ 2 * lo.Cq),
    Real.tendsto_log_atTop.eventually_ge_atTop (max T₀ 1)]
    with M hrow hsch hdp hMCe hMC hMH hlogM
  intro h ok hranks s hs hs5
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar,
      pr = ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ := ⟨_, rfl⟩
  rw [← hpr] at ok hranks ⊢
  rw [← elo] at ok ⊢
  have eC₁ : pr.C₁ = C₁ := by rw [hpr]
  have eRs : pr.Rs = Rs := by rw [hpr]
  have eH₁ : pr.H₁ = H₁ := by rw [hpr]
  have ec₃ : pr.c₃ = c₃ := by rw [hpr]
  have eH₃ : pr.H₃ = H₃ := by rw [hpr]
  have ecv : pr.cv = cv := by rw [hpr]
  have eAF : pr.AF = AF := by rw [hpr]
  have eN0 : pr.N0 = N0 := by rw [hpr]
  -- the size of `M` and the volumes
  have hC5 : 5000 ≤ M := by linarith
  have hM1 : (1 : ℝ) < M := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ : 1 ≤ Real.log M := (le_max_right _ _).trans hlogM
  have hT₀' : T₀ ≤ Real.log M := (le_max_left _ _).trans hlogM
  have hΛM : Real.log M ≤ M := Real.log_le_self hM0.le
  obtain ⟨-, hrK1, hrK2, hrp1, hrp2⟩ := ok.range.1
  have hK0 : 0 < h.K M := by
    by_contra hcon
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ lo.Cq + 1)
      (not_lt.1 hcon)
    have h2 : 0 < M / Real.log M := div_pos hM0 (by linarith)
    linarith
  have hCB : lo.Cq + 1 ≤ B := by linarith
  have hrange : TrnRange B M (h.K M) (pVol h.L) :=
    ⟨hΛ, hrK1.trans (mul_le_mul_of_nonneg_right hCB hK0.le),
      hrK2.trans (mul_le_mul_of_nonneg_right hCB hM0.le), hrp1,
      hrp2.trans (mul_le_mul_of_nonneg_right hCB hM0.le)⟩
  obtain ⟨hT0, ha0, -, -, -, -, -, hTlast, -, hrowb, -, -, hrowc, -⟩ :=
    hrow (h.K M) (pVol h.L) hrange s hs hs5
  have hH2 : 2 ≤ lvJ pr M := by
    unfold lvJ
    rw [eC₁, eRs]
    exact hsch.1
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact (min_le_left _ _).trans ((div_le_one (by linarith)).2 hH₃)
  have hδH : δ * H₃ ≤ 1 := by
    have h1 : δ ≤ 1 / H₃ := by rw [hδdef]; exact min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ H₃)
    rwa [one_div_mul_cancel (by linarith : H₃ ≠ 0)] at h2
  have hδc₀ : δ ≤ c₀ / 2 := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδm : δ ≤ min ce c / 2 := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hk1 : 1 ≤ termLen M := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    nth_rewrite 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    exact Real.one_le_rpow hM1.le (by norm_num)
  have hk1' : (1 : ℝ) ≤ termLen M := by exact_mod_cast hk1
  have hBΛ : B * Real.log M + B * termLen M ≤ δ * h.K M := by
    rw [← mul_add]
    exact hrowc
  have hBk0 : (termLen M : ℝ) ≤ B * termLen M := le_mul_of_one_le_left (Nat.cast_nonneg _) hB1
  have hΛB : Real.log M ≤ B * Real.log M := le_mul_of_one_le_left (by linarith) hB1
  have hBK : B ≤ h.K M := by
    have h1 : B ≤ B * Real.log M := le_mul_of_one_le_right (by linarith) hΛ
    have h2 : 0 ≤ B * (termLen M : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h3 : δ * h.K M ≤ h.K M := mul_le_of_le_one_left hK0.le hδ1
    linarith
  have hkK : (termLen M : ℝ) ≤ h.K M := by
    have h2 : 0 ≤ B * Real.log M := mul_nonneg (by linarith) (by linarith)
    have h3 : δ * h.K M ≤ h.K M := mul_le_of_le_one_left hK0.le hδ1
    linarith
  -- the times
  have hlast : lastTime M ≤ M := by
    unfold lastTime
    refine mul_le_of_le_one_right hM0.le ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM1.le (by norm_num))
      (by norm_num)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = roundTime C₁ Rs M s := ⟨_, rfl⟩
  obtain ⟨TH, hTHdef⟩ : ∃ TH : ℝ, TH = levelTime C₁ Rs M (lvJ pr M) := ⟨_, rfl⟩
  have eTH : levelTime C₁ Rs M (pathH C₁ Rs M) = TH := by
    rw [hTHdef]
    unfold lvJ
    rw [eC₁, eRs]
  rw [← hTdef] at hT0 hTlast hrowb
  rw [eTH] at hrowb
  have hTM : T ≤ M := hTlast.trans hlast
  have hCΛ : 800 * Real.log M ≤ C₁ * Real.log M := mul_le_mul_of_nonneg_right hC₁ (by linarith)
  have hTHlow : C₁ * Real.log M ≤ TH := by
    rw [hTHdef]
    exact le_mul_of_one_le_right (mul_nonneg (by linarith only [hC₁]) (by linarith only [hΛ]))
      (one_le_pow₀ (by linarith only [hRs]))
  have hTH0 : 0 ≤ TH := by linarith only [hTHlow, hCΛ, hΛ]
  obtain ⟨htr, htT, ht1, htH⟩ := pathFloor_times (pr := pr) (M := M) (s := s) hM1 hΛ
    (by rw [eC₁]; exact hC₁) (by rw [eRs]; exact hRs) hdp (by omega)
  have hend : ∀ i ≤ lvJ pr M + s - 1, legEnd h.R i = lvT pr M (i + 1) := fun i hi =>
    ok.nodes.1 (i + 1) (by omega) (by omega)
  have hratio : ∀ i < lvJ pr M + s - 1, 10 * legEnd h.R i ≤ legEnd h.R (i + 1) := by
    intro i hi
    rw [hend i (by omega), hend (i + 1) (by omega)]
    exact htr i hi
  have hendT : ∀ i ≤ lvJ pr M + s - 1, legEnd h.R i ≤ T := by
    intro i hi
    rw [hend i hi, hTdef, ← eC₁, ← eRs]
    exact htT i hi
  have hlow : ∀ i ≤ lvJ pr M + s - 1, C₁ * Real.log M ≤ legEnd h.R i := by
    intro i hi
    rw [hend i hi, ← eC₁]
    exact pathFloor_le_lvT hM1.le (by linarith only [eC₁, hC₁]) (by linarith only [eRs, hRs]) _
  have hend0 : legEnd h.R 0 = C₁ * Real.log M := by
    rw [hend 0 (by omega), ht1, eC₁]
  have hendH : legEnd h.R (lvJ pr M - 1) = TH := by
    rw [hend _ (by omega), show lvJ pr M - 1 + 1 = lvJ pr M by omega, htH, hTHdef, eC₁, eRs]
  have hTHT : TH ≤ T := hendH ▸ hendT _ (by omega)
  have hHM : ((lvJ pr M + s : ℕ) : ℝ) ≤ M ^ 2 := by
    have h1 : (lvJ pr M : ℝ) ≤ TH := by
      have h2 : lvJ pr M ≤ 10 ^ (lvJ pr M - 1) := by
        have := Nat.lt_pow_self (n := lvJ pr M - 1) (by norm_num : 1 < 10)
        omega
      have h3 : (lvJ pr M : ℝ) ≤ Rs ^ (lvJ pr M - 1) := by
        have h4 : (lvJ pr M : ℝ) ≤ (10 : ℝ) ^ (lvJ pr M - 1) := by exact_mod_cast h2
        exact h4.trans (pow_le_pow_left₀ (by norm_num) hRs _)
      refine h3.trans ?_
      rw [hTHdef]
      exact le_mul_of_one_le_left (pow_nonneg (by linarith) _) (by linarith)
    have h5 : (s : ℝ) ≤ 500 := by exact_mod_cast hs5
    have h6 := mul_le_mul_of_nonneg_right hC5 hM0.le
    push_cast
    linarith
  -- the data of the legs
  have hR := ok.coh
  have hk0 : ∀ i, (h.R.leg i).k₀ = h.R.ret i := hR.2.1
  have hγi : ∀ i, (h.R.leg i).γ = 1 / h.K M := fun i => (hR.2.2.1 i).2.1.trans ok.scale.2
  have hγpos : ∀ i, 0 < (h.R.leg i).γ := fun i => by
    rw [hγi]
    exact one_div_pos.2 hK0
  have hinvK : ∀ g : ℝ, 0 < g → 1 / g ≤ B → 1 / h.K M ≤ g := by
    intro g hg hgB
    rw [one_div_le hK0 hg]
    exact hgB.trans hBK
  have hγle₀ : ∀ i, (h.R.leg i).γ ≤ γ₀ := fun i =>
    (hγi i).le.trans (hinvK γ₀ hγ₀ (by linarith))
  have hγle₁ : ∀ i, (h.R.leg i).γ ≤ γ₁ := fun i =>
    (hγi i).le.trans (hinvK γ₁ hγ₁ (by linarith))
  obtain ⟨Ng, hhyps⟩ := ok.hyps
  have hRHk : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng N0k AF lo.pow := fun i => by
    obtain ⟨a, b, c', d, ⟨e1, e2, e3, e4, e5⟩, f⟩ := hhyps i
    rw [eAF] at e5
    exact ⟨a, b, c', d, ⟨e1, e2, e3, (hN0.trans_eq eN0.symm).trans e4, e5⟩, f⟩
  have hRHl : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng N0l AF lo.pow := fun i => by
    obtain ⟨a, b, c', d, ⟨e1, e2, e3, e4, e5⟩, f⟩ := hhyps i
    rw [eAF] at e5
    exact ⟨a, b, c', d, ⟨e1, e2, e3, (hN0'.trans_eq eN0.symm).trans e4, e5⟩, f⟩
  have hbase : ∀ i, (h.R.leg i).BaseOK := fun i => (hhyps i).2.1
  -- the stops
  have hstops : ∀ i, ∃ t : h.Ω → ℕ, i ≤ lvJ pr M + s - 1 →
      (h.R.leg i).IsStop t ∧ (h.R.leg i).AliveBefore t ∧
      (∀ ω j, j < t ω → j ≤ legLen h.R i) ∧
      (∀ ω : h.Ω, (∀ j ≤ legLen h.R i, ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
        legLen h.R i < t ω) := by
    intro i
    by_cases hi : i ≤ lvJ pr M + s - 1
    swap
    · exact ⟨fun _ => 0, fun h' => absurd h' hi⟩
    have hN : (h.R.leg i).k₀ + (legLen h.R i + 1) ≤ h.n := by
      have h1 : h.R.ret (i + 1) ≤ h.R.ret (lvJ pr M + 500) := hR.1.monotone (by omega)
      have h2 : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
      have h3 := ok.nodes.2
      rw [hk0]
      unfold legLen
      omega
    obtain ⟨t, h1, h2, h3, h4⟩ := unifLegGood_stop (h.R.leg i)
      (fun j ω => j ≤ legLen h.R i ∧ ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j))
      (legLen h.R i + 1)
      (fun j => (@MeasurableSet.const h.Ω (gridPast ((h.R.leg i).k₀ + j))
        (j ≤ legLen h.R i)).inter
        (unifLegGood_aliveGuard_meas (h.R.leg i) lo.gp lo.aH Ng N0k AF lo.pow (hRHk i) j))
      hN (fun _ _ h => h.2)
    refine ⟨t, fun _ => ⟨h1, h2, fun ω j hj => (h3 ω j hj).1, fun ω hω => ?_⟩⟩
    have := h4 ω fun j hj => ⟨by omega, hω j (by omega)⟩
    omega
  choose τs hτs using hstops
  -- the losses
  obtain ⟨cb, hcbdef⟩ : ∃ cb : ℝ,
      cb = C * (Real.sqrt T + 2 * T * Real.sqrt (termLen M / h.K M)) := ⟨_, rfl⟩
  have hsqT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hsqk : 0 ≤ Real.sqrt (termLen M / h.K M) := Real.sqrt_nonneg _
  have hcb0 : 0 ≤ cb := by
    rw [hcbdef]
    exact mul_nonneg (by linarith) (add_nonneg hsqT (mul_nonneg (by linarith) hsqk))
  have hlossb : ∀ i, lvJ pr M ≤ i → i ≤ lvJ pr M + s - 1 →
      C * (Real.sqrt (legEnd h.R i - legEnd h.R (i - 1)) +
        (legEnd h.R i - legEnd h.R (i - 1)) *
          Real.sqrt ((termLen M + 1) * (h.R.leg i).γ)) ≤ cb := by
    intro i hi1 hi2
    have h1 := hendT i hi2
    have h2 := hlow (i - 1) (by omega)
    have h3 := hratio (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h3
    have ha0 : 0 ≤ legEnd h.R i - legEnd h.R (i - 1) := by linarith
    have haT : legEnd h.R i - legEnd h.R (i - 1) ≤ T := by linarith
    have hs1 : Real.sqrt ((termLen M + 1) * (h.R.leg i).γ)
        ≤ 2 * Real.sqrt (termLen M / h.K M) := by
      have h4 : ((termLen M : ℝ) + 1) * (h.R.leg i).γ ≤ 2 ^ 2 * (termLen M / h.K M) := by
        rw [hγi, mul_one_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hK0.le
      refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hcbdef]
    refine mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt haT) ?_) (by linarith)
    refine (mul_le_mul haT hs1 (Real.sqrt_nonneg _) hT0.le).trans (le_of_eq ?_)
    ring
  have hsqTM : Real.sqrt T ≤ M := by
    refine (Real.sqrt_le_sqrt (hTM.trans ?_)).trans (le_of_eq (Real.sqrt_sq hM0.le))
    exact le_self_pow₀ hM1.le two_ne_zero
  have hsqk1 : Real.sqrt (termLen M / h.K M) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    exact (div_le_one hK0).2 hkK
  have hcbM : cb ≤ 3 * C * M := by
    have h1 : 2 * T * Real.sqrt (termLen M / h.K M) ≤ 2 * M :=
      (mul_le_of_le_one_right (by linarith) hsqk1).trans (by linarith)
    have h2 : Real.sqrt T + 2 * T * Real.sqrt (termLen M / h.K M) ≤ 3 * M := by linarith
    rw [hcbdef]
    refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (le_of_eq ?_)
    ring
  have hsR : (s : ℝ) ≤ 500 := by exact_mod_cast hs5
  have hscb : (s : ℝ) * (1 + cb) ≤ 500 * (1 + cb) :=
    mul_le_mul_of_nonneg_right hsR (by linarith)
  have hbig : ∀ i < lvJ pr M + s - 1,
      1 / 80 * legEnd h.R (lvJ pr M - 1) / 2 + s * (1 + cb) + 1 ≤ Real.exp (legEnd h.R i) / 10 := by
    intro i hi
    have h1 : M ^ 2 ≤ Real.exp (legEnd h.R i) := by
      have h2 := hlow i (by omega)
      have h3 : Real.exp (2 * Real.log M) = M ^ 2 := by
        rw [mul_comm, ← Real.rpow_def_of_pos hM0, Real.rpow_two]
      rw [← h3]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : 10 * (2000 * C + 502) * M ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hMC hM0.le
    have h5 : C ≤ C * M := le_mul_of_one_le_right (by linarith) hM1.le
    rw [hendH]
    linarith
  have hlam : 1 / 80 * legEnd h.R (lvJ pr M - 1) / 2 + s * (1 + cb)
      ≤ roundRtest pr.c₃ pr.C₁ pr.Rs M s / (pr.H₃ * Real.log M) := by
    rw [hendH, ec₃, eC₁, eRs, eH₃]
    exact pathFloor_row hC (by linarith only [hBdef, hCe, hCq, h1γ₀, h1γ₁]) hΛ hTH0 hT0.le hsqk hH₃
      hδ hδH hsR hcbdef hrowb
  -- the probability
  have hμ : IsProbabilityMeasure h.μ := by
    have : IsProbabilityMeasure (stdGauss (Site h.L)) := by unfold stdGauss; infer_instance
    unfold CenHost.μ gridMeasure
    infer_instance
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ,
      X = Ce * (1 + M) * Real.exp (Ce * termLen M - ce * h.K M) := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = Real.exp (-(c * h.K M)) := ⟨_, rfl⟩
  obtain ⟨Ev, hEv⟩ : ∃ Ev : (Fin (termLen M) → Site h.L) → Set h.Ω, Ev = fun p =>
      {ω | ω ∈ h.warm ∧ h.pathCost pr M ω p ≤ termU M ∧
        GrowthGood (pr.grow lo.toLowPar) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (lvJ pr M + s) ∧
        (∃ S, S ⊆ h.outAt pr M ω (lvJ pr M + s - 1) ∧ ∀ i, p i ∈ h.nb M ω S) ∧
        ¬ PathSpace (h.dR ω (lvJ pr M + s)) p (3 / 4 * lo.d₁ * termLen M)
          (roundRtest pr.c₃ pr.C₁ pr.Rs M s / (pr.H₃ * Real.log M))} := ⟨_, rfl⟩
  have hpath : ∀ p : Fin (termLen M) → Site h.L, IsShortPath p →
      h.μ (Ev p) ≤ (lvJ pr M + s : ℕ) * (ENNReal.ofReal X + ENNReal.ofReal Z) := by
    intro p hp
    obtain ⟨-, q, hqm, hq⟩ := ok.paths.2 p hp
    have hmeas : Measurable[gridPast (h.R.ret 0)] fun ω => (q ω).1 := measurable_fst.comp hqm
    rw [hEv]
    have hY0 : 0 < h.Y := lt_of_lt_of_le hcq ok.range.2.1
    have hkeepA : ∀ ω ∈ {ω | ω ∈ h.warm ∧ h.pathCost pr M ω p ≤ termU M ∧
          ((h.R.leg 0).st ω 0).2 ∈ (h.R.leg 0).guard ω ((h.R.leg 0).k₀ + 0)},
        KeptBound ((h.R.leg 0).dat ω 0) (q ω).1 (1 / (pr.H₁ ^ 2 * h.Y))
          (max H₀ (2 * H₁) / 2) := by
      rintro ω ⟨hw, hcost, hg⟩
      have hroot := pathFloor_root (h.R.leg 0) (hbase 0) (hγpos 0) ω 0 hg
      have hw' : WarmEnd (h.R.datAt ω 0 (h.R.ret 0)) p pr.H₁ h.Y
          (3 / 4 * lo.d₁ * termLen M) (q ω) := hq ω ⟨hw, hcost⟩
      have e1 : h.R.datAt ω 0 (h.R.ret 0) = (h.R.leg 0).dat ω 0 := by
        unfold LegRun.datAt
        rw [Nat.sub_self]
      rw [e1] at hw'
      refine keptBound_mono le_rfl ?_ (pathFloor_source hroot.1 (by rw [eH₁]; linarith) hY0 hw')
      have := le_max_right H₀ (2 * H₁)
      rw [eH₁]
      linarith
    have hb : Real.exp (-(1 / 80 * legEnd h.R 0 / 4)) ≤ 1 / (pr.H₁ ^ 2 * h.Y) := by
      have h1 : pr.H₁ ^ 2 * h.Y ≤ M ^ 2 := by
        have h2 : pr.H₁ ^ 2 * h.Y ≤ H₁ ^ 2 * lo.Cq * Real.log M := by
          rw [eH₁, mul_assoc]
          exact mul_le_mul_of_nonneg_left ok.range.2.2.1 (sq_nonneg _)
        have h3 : H₁ ^ 2 * lo.Cq * Real.log M ≤ M * M :=
          mul_le_mul hMH hΛM (by linarith) hM0.le
        rw [sq M]
        exact h2.trans h3
      have h4 : Real.exp (2 * Real.log M) = M ^ 2 := by
        rw [mul_comm, ← Real.rpow_def_of_pos hM0, Real.rpow_two]
      have h5 : 0 < pr.H₁ ^ 2 * h.Y := mul_pos (pow_pos (by rw [eH₁]; linarith) 2) hY0
      have h6 : Real.exp (-(1 / 80 * legEnd h.R 0 / 4)) ≤ (M ^ 2)⁻¹ := by
        rw [← h4, ← Real.exp_neg, hend0]
        exact Real.exp_le_exp.2 (by linarith)
      rw [one_div (pr.H₁ ^ 2 * h.Y)]
      exact h6.trans (inv_anti₀ h5 h1)
    have hgrid : gridTime (h.R.leg 0).g (h.R.ret 0) + 1 ≤ legEnd h.R 0 := by
      have h1 : gridTime (h.R.leg 0).g (h.R.ret 0) ≤ 61 * Real.log M := ok.start.2
      rw [hend0]
      linarith
    have hkeep := hkeep2 h.L h.n h.Ωs h.P h.R Ng τs hR hRHk (hγle₀ 0)
      (by rw [hend0]; linarith) hgrid (lvJ pr M + s - 1)
      (fun i hi => ⟨(hτs i hi).1, (hτs i hi).2.1⟩) hratio (termLen M) (fun ω => (q ω).1)
      (1 / (pr.H₁ ^ 2 * h.Y)) _ hmeas hb hkeepA
    refine pathFloor_path h ok s hs hs5 (by linarith) hΛ (by rw [eC₁]; exact hC₁)
      (by rw [eRs]; linarith) (by omega) (hγpos 0) p q hq τs
      (fun i hi ω hω => (hτs i hi).2.2.2 ω hω) (max H₀ (2 * H₁)) C cb _ hcb0 hratio hlossb hbig
      hlam _ _ (fun i hi => ?_) (fun i hi1 hi2 => ?_)
    · have h1 := hkeep i hi Set.univ MeasurableSet.univ
      rw [Set.univ_inter] at h1
      change _ ≤ _ * h.μ Set.univ at h1
      rw [measure_univ, mul_one] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : legEnd h.R i ≤ M := (hendT i hi).trans hTM
      have h3 : 0 ≤ legEnd h.R i :=
        le_trans (mul_nonneg (by linarith) (by linarith)) (hlow i hi)
      have h4 : ce / (h.R.leg 0).γ = ce * h.K M := by
        rw [hγi, div_div_eq_mul_div, div_one]
      rw [hXdef, h4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        (Real.exp_pos _).le
    · have hi0 : i - 1 + 1 = i := by omega
      have htm : ∀ j, (h.R.leg i).t j = gridTime (h.R.leg 0).g (h.R.ret i + j) := fun j => by
        unfold Run.t
        rw [hk0 i, (hR.2.2.1 i).2.2.2.1]
      have hstart : (h.R.leg i).t 0 = legEnd h.R (i - 1) := by
        have h1 : legEnd h.R (i - 1) = gridTime (h.R.leg 0).g (h.R.ret i) := by
          unfold legEnd
          rw [hi0]
        rw [htm, Nat.add_zero, h1]
      have h3 := hratio (i - 1) (by omega)
      rw [hi0] at h3
      have h4 := hlow (i - 1) (by omega)
      have h5 : 0 ≤ C₁ * Real.log M := mul_nonneg (by linarith) (by linarith)
      have hg0 : 0 ≤ legEnd h.R i - legEnd h.R (i - 1) := by linarith
      have hgb : ∀ ω j, j < τs i ω →
          (h.R.leg i).t j - (h.R.leg i).t 0 ≤ legEnd h.R i - legEnd h.R (i - 1) := by
        intro ω j hj
        have h1 := (hτs i hi2).2.2.1 ω j hj
        have h2 : (h.R.leg i).t j ≤ legEnd h.R i := by
          rw [htm]
          refine gridTime_mono _ ?_
          have h6 : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
          unfold legLen at h1
          omega
        rw [hstart]
        linarith
      have hcK : ∀ x : ℝ, x / (h.R.leg i).γ = x * h.K M := fun x => by
        rw [hγi, div_div_eq_mul_div, div_one]
      have hBk1 : B * (termLen M : ℝ) ≤ δ * h.K M := by
        have : 0 ≤ B * Real.log M := mul_nonneg (by linarith) (by linarith)
        linarith
      have hBΛ1 : B * Real.log M ≤ δ * h.K M := by
        have : 0 ≤ B * (termLen M : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        linarith
      have hδK : δ * h.K M ≤ c₀ / 2 * h.K M := mul_le_mul_of_nonneg_right hδc₀ hK0.le
      have hc₀K : 0 ≤ c₀ * h.K M := mul_nonneg hc₀.le hK0.le
      have hmd : (termLen M : ℝ) ≤ c₀ / (h.R.leg i).γ := by
        rw [hcK]
        linarith
      have hlog : Real.log (1 + (legEnd h.R i - legEnd h.R (i - 1))) ≤ c₀ / (h.R.leg i).γ := by
        have h1 : 1 + (legEnd h.R i - legEnd h.R (i - 1)) ≤ 2 * M := by
          have := (hendT i hi2).trans hTM
          linarith
        have h2 : Real.log (2 * M) ≤ 2 * Real.log M := by
          rw [Real.log_mul two_ne_zero hM0.ne']
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        have h3 := (Real.log_le_log (by linarith) h1).trans h2
        rw [hcK]
        linarith
      have h1 := hloss2 h.L h.n h.Ωs h.P (h.R.leg i) Ng (τs i) (hRHl i) (hγle₁ i) (hτs i hi2).1
        (hτs i hi2).2.1 (termLen M) (fun ω => (q ω).1)
        (Real.exp (-(1 / 80 * legEnd h.R i / 2)))
        {ω | KeptBound ((h.R.leg i).dat ω 0) (q ω).1
          (Real.exp (-(1 / 80 * legEnd h.R i / 2))) (max H₀ (2 * H₁))}
        (hmeas.mono (gridPast_mono (by rw [hk0]; exact hR.1.monotone (Nat.zero_le i))) le_rfl)
        (Real.exp_pos _) _ hg0 hgb hmd hlog
        (fun ω hω => keptBound_mono le_rfl
          (by have := le_max_right H₀' (2 * max H₀ (2 * H₁)); linarith) hω)
        Set.univ MeasurableSet.univ
      rw [Set.univ_inter] at h1
      change _ ≤ _ * h.μ Set.univ at h1
      rw [measure_univ, mul_one, hcK] at h1
      rw [hZdef]
      exact h1
  -- the union over the short paths
  classical
  have hsub : {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧
      h.Ent lo pr M s ω ∧ ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.FloorS lo pr M s ω S} ⊆
      ⋃ p ∈ Finset.univ.filter (fun p : Fin (termLen M) → Site h.L => IsShortPath p), Ev p := by
    rintro ω ⟨hB, hP, -, hE, S, hS, hnf⟩
    unfold TrnHost.FloorS at hnf
    push Not at hnf
    obtain ⟨p, hp, hnb, hnps⟩ := hnf
    have hw : ω ∈ h.warm := hB.1
    have hcand := hB.2.2.2.2 s (Finset.mem_Icc.2 ⟨hs, hs5⟩)
      (fun s' h1 h2 => (hP s' h1 h2).2.2) S hS
    have hcost : h.pathCost pr M ω p ≤ termU M :=
      (hranks ω hw s hs hs5 S hS p hnb).trans hcand.2.2.2.2.2.1
    have hSout : S ⊆ h.outAt pr M ω (lvJ pr M + s - 1) := graphs_subset hS.1
    refine Set.mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, ?_⟩
    rw [hEv]
    exact ⟨hw, hcost, hE.2.2.2, ⟨S, hSout, hnb⟩, hnps⟩
  have hcount : (Finset.univ.filter (fun p : Fin (termLen M) → Site h.L => IsShortPath p)).card
      ≤ 2 * h.L ^ 2 * 4 ^ (termLen M - 1) := by
    have h1 := Anderson2D.ShortPath.short_count h.L (termLen M) hk1
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  have hZ0 : 0 ≤ Z := by
    rw [hZdef]
    exact (Real.exp_pos _).le
  have hreal : ((2 * h.L ^ 2 * 4 ^ (termLen M - 1) : ℕ) : ℝ) *
      (((lvJ pr M + s : ℕ) : ℝ) * (X + Z)) ≤ ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) := by
    refine pathFloor_union hMCe hΛ hCe hK0 hHM ?_ (cv := cv) hcv.2 hrowc hδm
      (by linarith only [hBdef, hC, hCq, h1γ₀, h1γ₁]) hXdef hZdef
    have h2 := ok.vol.1
    rw [ecv] at h2
    unfold pVol at h2
    linarith only [h2]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _
    ((lvJ pr M + s : ℕ) * (ENNReal.ofReal X + ENNReal.ofReal Z))
    fun p hp => hpath p (Finset.mem_filter.1 hp).2).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul' (Nat.cast_le.2 hcount) le_rfl).trans ?_
  unfold CenHost.small
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hreal)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_add hX0 hZ0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- (34.16) [trn:gram] for the diagonal paths near every tested component, through all remote
jumps. -/
theorem trn_floors' (lo : TrnLow) (hlo : lo.OK)
    (hK : LegKeepStmt) (hL : LegLossStmt) : ForTrn' lo fun lo pr e M h =>
    ∀ s, 1 ≤ s → s ≤ 500 →
    h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Ent lo pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.FloorS lo pr M s ω S} ≤ h.small := by
  classical
  have hmain : ForTrn' lo fun lo pr e M h =>
      (∀ ω ∈ h.warm, ∀ s, 1 ≤ s → s ≤ 500 → ∀ P, h.Tst pr M ω (lvJ pr M + s) P →
        ∀ p : Fin (termLen M) → Site h.L, (∀ i, p i ∈ h.nb M ω P) →
          h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A) →
      ∀ s, 1 ≤ s → s ≤ 500 →
      h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧
        h.Ent lo pr M s ω ∧ ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.FloorS lo pr M s ω S}
        ≤ h.small := by
    refine run_of_out hlo ?_
    refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    exact Eventually.of_forall fun cx => pathFloor_order_low (fun H => lo.out kt sl c cx H)
      (fun H hH => pathFloor_low (lo := lo.warm kt c H) (hlo.warm kt hc hH)) hK hL
  refine (hmain.and (trn_ranks' lo hlo)).mono fun lo' pr e M h H => H.1 fun ω hω s _ h5 P hP p hp =>
    (H.2 ω hω (lvJ pr M + s) (by omega) (by omega) P hP).2 _ p hp

end Anderson2D.Trans
