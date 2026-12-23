module

public import Anderson2D.Trans.RoundCore
public import Anderson2D.Trans.RoundTransfer
public import Anderson2D.Trans.Rows
public import Anderson2D.Unif.UniformEst

/-!
# The transfers at the returns of a run

The conclusions (10.9)–(10.12) and the entries of the restored state at an ordinary return and at a
round (§10.2.1, §18.2 [re:uniform], §30.3), in the form used along a run of legs.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-! ### The entries of the restored state -/

section Cap

variable {l : ℕ} [NeZero l]

/-- `S_b = Δ(I + GΔ)⁻¹` vanishes on the coordinates where `Δ` vanishes. -/
private theorem roundTrans_sB_supp {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ}
    {S : Finset (Site l)} (hS : ∀ x z, (x ∉ S ∨ z ∉ S) → Δ x z = 0)
    (hinv : IsUnit (1 + d.G * Δ).det) {a b : Site l} (h : a ∉ S ∨ b ∉ S) : sB d Δ a b = 0 := by
  rcases h with h | h
  · rw [sB, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hS a c (Or.inl h), zero_mul]
  · have h0 : Δ *ᵥ Pi.single b 1 = 0 := by
      funext c
      rw [mulVec_single_one, Matrix.col_apply]
      exact hS c b (Or.inr h)
    have h1 : (1 + d.G * Δ) *ᵥ Pi.single b 1 = Pi.single b (1 : ℂ) := by
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec, h0, mulVec_zero, add_zero]
    have h2 : (1 + d.G * Δ)⁻¹ *ᵥ Pi.single b 1 = Pi.single b (1 : ℂ) := by
      conv_lhs => rw [← h1]
      rw [mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec]
    have h3 : sB d Δ *ᵥ Pi.single b 1 = 0 := by
      rw [sB, ← mulVec_mulVec, h2, h0]
    have := congrFun h3 a
    rwa [mulVec_single_one, Matrix.col_apply] at this

/-- The entries of `G^b = G − GS_bG` for a patch with the inverse test. -/
private theorem roundTrans_patch {H Δ : Matrix (Site l) (Site l) ℂ} {E K t Z : ℝ}
    {S : Finset (Site l)} (d : RespData l) (x₀ : Site l) (hH : RealSym H) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hΔ : IsPatch Δ S K) (hK0 : 0 ≤ K) (ht : 0 ≤ t) (hZ : ∀ x z, ‖d.G x z‖ ≤ Z)
    (htest : OpNormLe (projOn (insert x₀ S) * gB d Δ * projOn (insert x₀ S)) t) (x z : Site l) :
    ‖gB d Δ x z‖ ≤ Z + K ^ 2 * (Z ^ 2 * (K + K ^ 2 * t)) := by
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ x z)
  obtain ⟨hsupp, hsym, tt, htt0, htt, hcard⟩ := id hΔ
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hK : OpNormLe Δ K := fun v => (htt v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ htt0 (by linarith) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hinv : IsUnit (1 + d.G * Δ).det := by
    have e : 1 + d.G * Δ = d.G * fieldPencil (H + Δ) E d.β d.ν := by
      rw [← transferSquares_pencil_add, mul_add, hG, nonsing_inv_mul _ hν.1]
    rw [e, det_mul]
    refine IsUnit.mul ?_ (isUnit_iff_ne_zero.2
      (root_det_ne_zero (transferSquares_rs_add hH hsym).1 hβ hν.2.2))
    rw [hG]
    exact isUnit_nonsing_inv_det _ hν.1
  have hSb := (scatter_bounds d x₀ hH hβ hν hG hΔ hK hK0 ht hinv htest).1
  have hs0 : 0 ≤ K + K ^ 2 * t := by positivity
  have hgB : gB d Δ = d.G - d.G * sB d Δ * d.G := by
    have e : gB d Δ = d.G * (1 - sB d Δ * d.G) := by
      have h1 : (1 + d.G * Δ) * gB d Δ = d.G := by
        rw [rootCorrect_gB_eq hν.1 hG]
        have e : 1 + d.G * Δ = d.G * fieldPencil (H + Δ) E d.β d.ν := by
          rw [← transferSquares_pencil_add, mul_add, hG, nonsing_inv_mul _ hν.1]
        rw [e, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2
          (root_det_ne_zero (transferSquares_rs_add hH hsym).1 hβ hν.2.2)), Matrix.mul_one]
      have h2 : gB d Δ = (1 + d.G * Δ)⁻¹ * d.G := by
        rw [← nonsing_inv_mul_cancel_left _ (gB d Δ) hinv, h1]
      have h3 : d.G * sB d Δ = 1 - (1 + d.G * Δ)⁻¹ := by
        rw [sB, ← Matrix.mul_assoc, eq_sub_iff_add_eq]
        nth_rw 2 [← Matrix.one_mul (1 + d.G * Δ)⁻¹]
        rw [← Matrix.add_mul, add_comm, mul_nonsing_inv _ hinv]
      rw [mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h3, Matrix.sub_mul, Matrix.one_mul, h2]
      abel
    rw [e, mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [hgB, Matrix.sub_apply, Matrix.mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add (hZ x z) ?_)
  have hcK : (S.card : ℝ) ≤ K := by linarith
  have hin : ∀ a, ‖(sB d Δ * d.G) a z‖ ≤ if a ∈ S then K * ((K + K ^ 2 * t) * Z) else 0 := by
    intro a
    rw [Matrix.mul_apply]
    split_ifs with ha
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ b, ‖sB d Δ a b * d.G b z‖ = ∑ b ∈ S, ‖sB d Δ a b * d.G b z‖ :=
            (Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by
              rw [roundTrans_sB_supp hsupp hinv (Or.inr hb), zero_mul, norm_zero]).symm
        _ ≤ ∑ _b ∈ S, (K + K ^ 2 * t) * Z := Finset.sum_le_sum fun b _ => by
              rw [norm_mul]
              exact mul_le_mul (rootCorrect_entry hSb hs0 a b) (hZ b z) (norm_nonneg _) hs0
        _ ≤ _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcK (mul_nonneg hs0 hZ0)
    · rw [Finset.sum_eq_zero fun b _ => by
        rw [roundTrans_sB_supp hsupp hinv (Or.inl ha), zero_mul], norm_zero]
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖d.G x a * (sB d Δ * d.G) a z‖
      ≤ ∑ a, if a ∈ S then Z * (K * ((K + K ^ 2 * t) * Z)) else 0 :=
        Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          refine (mul_le_mul (hZ x a) (hin a) (norm_nonneg _) hZ0).trans (le_of_eq ?_)
          split_ifs <;> simp
    _ = S.card * (Z * (K * ((K + K ^ 2 * t) * Z))) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * (Z * (K * ((K + K ^ 2 * t) * Z))) :=
        mul_le_mul_of_nonneg_right hcK (by positivity)
    _ = _ := by ring

/-- The Ward identity for the rows: `β ∑_z |G_xz|² ≤ W Y` when `Im G_xx ≤ W` and `1/y ≤ Y`. -/
private theorem roundTrans_row {H : Matrix (Site l) (Site l) ℂ} {E β W Y : ℝ} {ν : Site l → ℂ}
    (hH : RealSym H) (hβ : 0 < β) (hν : ∀ x, 0 < (ν x).im) (hY : ∀ x, 1 / (ν x).im ≤ Y)
    (x : Site l) (hW : ((fieldPencil H E β ν)⁻¹ x x).im ≤ W) :
    β * ∑ z, ‖(fieldPencil H E β ν)⁻¹ x z‖ ^ 2 ≤ W * Y := by
  have hdet := isUnit_iff_ne_zero.2 (root_det_ne_zero hH.1 (E := E) hβ hν)
  have hK : (H - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z)) * (fieldPencil H E β ν)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hdet
  have hw := Ward.weighted_row hH.1 hK x
  have e : ∀ z, ((E : ℂ) + (β : ℂ) * ν z).im = β * (ν z).im := fun z => by simp
  simp only [e] at hw
  have hY0 : 0 ≤ Y := (one_div_pos.2 (hν x)).le.trans (hY x)
  calc β * ∑ z, ‖(fieldPencil H E β ν)⁻¹ x z‖ ^ 2
      ≤ ∑ z, β * (ν z).im * ‖(fieldPencil H E β ν)⁻¹ x z‖ ^ 2 * Y := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 : 1 ≤ (ν z).im * Y := by
          have := (div_le_iff₀ (hν z)).1 (hY z)
          linarith
        have h2 : 0 ≤ β * ‖(fieldPencil H E β ν)⁻¹ x z‖ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    _ = ((fieldPencil H E β ν)⁻¹ x x).im * Y := by rw [← Finset.sum_mul, ← hw]
    _ ≤ W * Y := mul_le_mul_of_nonneg_right hW hY0

set_option maxHeartbeats 800000 in
-- the matrix identities and the numerical bounds are assembled in one declaration
/-- The entry bound of (10.26) at the restored state: under the hypotheses of §10.2.1, with the
field bound `|ν^#| + 1/y^# ≤ e^{7τT}` of (10.12), `log max(2, |ν^#| + 1/y^#, |G^#|) ≤ 24τT`. The
entries of `G^b` are those of a patch, `G^b = G − GS_bG`, and
`G^# − G^b = βG^b diag(ν^# − ν)G^#`. -/
theorem roundTrans_cap {κm κp clo chi q Hn An b τ α T Cpol cvol C₀ κ E : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {H Δall : Matrix (Site l) (Site l) ℂ} {d : RespData l} {cg : Spatial.CellGrid l}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000) (hα : 0 < α)
    (hατ : α ≤ τ / 100) (hCpol : 0 < Cpol) (hcvol : cvol ≤ 1) (hC₀ : 1 ≤ C₀) (hCC : Cpol ≤ C₀)
    (hm1 : 1 ≤ d.m) (hT : C₀ * Real.log (Real.exp 1 * d.m) ≤ α * T) (hvol : pVol l ≤ cvol * d.m)
    (hTH : TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ)
    {ν' : Site l → ℂ} (hν' : IsPositiveRoot (H + Δall) E d.β ν')
    (hf : ∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * T)) :
    LogCapLe (restored H Δall E d ν') (24 * τ * T) := by
  obtain ⟨hHs, hroot, hG, -, hβT, -, -, ⟨-, hcap, -, -⟩, hAs, -, -, hpatch, -, hsite⟩ := id hTH
  have hm0 : 0 < d.m := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hlm : 0 ≤ Real.log d.m := Real.log_nonneg hm1
  have hle : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  have hrest := transferCells_restored hτ hτ1 hα hατ hCpol hcvol (Clog := C₀ / α)
    (div_le_div_of_nonneg_right hCC hα.le) (by
      rw [div_le_div_iff₀ (by positivity) hα]
      nlinarith) hm1 (by
      rw [div_mul_eq_mul_div, div_le_iff₀ hα]
      linarith) hvol hTH
  rw [hle] at hT
  have hαT : 1 ≤ α * T := by nlinarith
  have hT0 : 0 < T := pos_of_mul_pos_right (one_pos.trans_le hαT) hα.le
  have hτT : 100 * (α * T) ≤ τ * T := by nlinarith
  -- the caps `Z`, `K`, `t`, `F`
  obtain ⟨u, hu⟩ : ∃ u, u = τ * T := ⟨_, rfl⟩
  have hu100 : 100 ≤ u := by rw [hu]; linarith
  set Z := Real.exp (α * T) with hZ
  have hZ1 : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hZu : Z ^ 7 ≤ Real.exp u := by
    rw [hZ, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; rw [hu]; linarith)
  set K := d.m ^ Cpol with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg hm0.le _
  have hKZ : K ≤ Z := by
    rw [hK, Real.rpow_def_of_pos hm0, hZ]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  set t := Real.exp (5 * τ * T) with ht
  have ht1 : 1 ≤ t := Real.one_le_exp (by positivity)
  set F := Real.exp (7 * τ * T) with hF
  have hZF : Z ≤ F := Real.exp_le_exp.2 (by nlinarith)
  have hGZ : ∀ x z, ‖d.G x z‖ ≤ Z := fun x z => by
    have h1 := hcap x x z
    have h2 := one_div_pos.2 (hroot.2.2 x)
    change ‖d.ν x‖ + 1 / (d.ν x).im + ‖d.G x z‖ ≤ Z at h1
    linarith [norm_nonneg (d.ν x)]
  have hνZ : ∀ x, ‖d.ν x‖ ≤ Z ∧ 1 / (d.ν x).im ≤ Z := fun x => by
    have h1 := hcap x x x
    have h2 := one_div_pos.2 (hroot.2.2 x)
    change ‖d.ν x‖ + 1 / (d.ν x).im + ‖d.G x x‖ ≤ Z at h1
    constructor <;> linarith [norm_nonneg (d.ν x), norm_nonneg (d.G x x)]
  have hν'F : ∀ x, ‖ν' x‖ ≤ F ∧ 1 / (ν' x).im ≤ F := fun x => by
    have h1 := hf x
    have h2 := one_div_pos.2 (hν'.2.2 x)
    constructor <;> linarith [norm_nonneg (ν' x)]
  -- the entries of `G^b`
  obtain ⟨W, hW⟩ : ∃ W, W = 4 * Z ^ 6 * t := ⟨_, rfl⟩
  have hGb : ∀ x z, ‖gB d Δall x z‖ ≤ W := fun x z => by
    have h1 := hrest (cg.cell x) x (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) z
    have h2 := roundTrans_patch (t := t) d x hHs hβ hroot hG (hpatch (cg.cell x)).1 hK0
      (by linarith) hGZ (hsite x).2.1 x z
    have h3 : Real.exp (-Real.exp (2 * T)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (2 * T)])
    have h4 : ‖gB d Δall x z‖ ≤ ‖gB d Δall x z - gB d (Δc (cg.cell x)) x z‖ +
        ‖gB d (Δc (cg.cell x)) x z‖ := by
      have := norm_add_le (gB d Δall x z - gB d (Δc (cg.cell x)) x z) (gB d (Δc (cg.cell x)) x z)
      rwa [sub_add_cancel] at this
    have h5 : K ^ 2 * (Z ^ 2 * (K + K ^ 2 * t)) ≤ Z ^ 2 * (Z ^ 2 * (Z ^ 2 * t + Z ^ 2 * t)) := by
      have k1 : K ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hK0 hKZ 2
      have k2 : K ≤ Z ^ 2 * t := hKZ.trans (by
        nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg Z)])
      have k3 : K ^ 2 * t ≤ Z ^ 2 * t := mul_le_mul_of_nonneg_right k1 (by linarith)
      gcongr
    have h6 : Z ≤ Z ^ 6 * t := by
      have : Z ≤ Z ^ 6 := le_self_pow₀ hZ1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0 ≤ Z ^ 6 by positivity)]
    have h7 : 1 ≤ Z ^ 6 * t := hZ1.trans h6
    rw [hW]
    nlinarith
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  -- the difference of the two inverses
  have hHA : RealSym (H + Δall) := transferSquares_rs_add hHs hAs
  have hgBe := rootCorrect_gB_eq hroot.1 hG Δall
  have hdb := isUnit_iff_ne_zero.2 (root_det_ne_zero hHA.1 (E := E) hβ hroot.2.2)
  have hdiff : (fieldPencil (H + Δall) E d.β ν')⁻¹ - gB d Δall =
      gB d Δall * (diagonal fun a => (d.β : ℂ) * (ν' a - d.ν a)) *
        (fieldPencil (H + Δall) E d.β ν')⁻¹ := by
    rw [hgBe, ← neg_sub, transferSquares_resolvent _ _ hdb hν'.1, ← Matrix.neg_mul,
      ← Matrix.mul_neg]
    congr 2
    ext a c
    by_cases h : a = c
    · subst h
      simp [fieldPencil]
      ring
    · simp [fieldPencil, h]
  have hdent : ∀ x z, ‖((fieldPencil (H + Δall) E d.β ν')⁻¹ - gB d Δall) x z‖ ≤
      F * (W * Z + F * F) := fun x z => by
    set G' := (fieldPencil (H + Δall) E d.β ν')⁻¹ with hG'
    have hr1 : d.β * ∑ a, ‖gB d Δall x a‖ ^ 2 ≤ W * Z := by
      rw [hgBe]
      refine roundTrans_row hHA hβ hroot.2.2 (fun a => (hνZ a).2) x ?_
      rw [← hgBe]
      exact (Complex.im_le_norm _).trans (hGb x x)
    have hr2 : d.β * ∑ a, ‖G' a z‖ ^ 2 ≤ F * F := by
      have e : ∀ a, G' a z = G' z a := fun a => by
        have := congrFun (congrFun (transferSquares_G_symm (E := E) (β := d.β) (ν := ν') hHA) a) z
        rw [Matrix.transpose_apply] at this
        exact this.symm
      simp only [e]
      refine roundTrans_row hHA hβ hν'.2.2 (fun a => (hν'F a).2) z ?_
      rw [← hν'.2.1 z]
      exact (Complex.im_le_norm _).trans (hν'F z).1
    rw [hdiff, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖(gB d Δall * diagonal fun a => (d.β : ℂ) * (ν' a - d.ν a)) x a * G' a z‖
        ≤ ∑ a, F * (d.β * ‖gB d Δall x a‖ ^ 2 + d.β * ‖G' a z‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => by
            rw [mul_diagonal, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hβ.le]
            have h1 : ‖ν' a - d.ν a‖ ≤ 2 * F :=
              (norm_sub_le _ _).trans (by linarith [(hν'F a).1, (hνZ a).1])
            have h2 := two_mul_le_add_sq ‖gB d Δall x a‖ ‖G' a z‖
            have h3 : 0 ≤ ‖gB d Δall x a‖ * ‖G' a z‖ := by positivity
            have hF0 : 0 < F := Real.exp_pos _
            calc ‖gB d Δall x a‖ * (d.β * ‖ν' a - d.ν a‖) * ‖G' a z‖
                = d.β * (‖gB d Δall x a‖ * ‖G' a z‖) * ‖ν' a - d.ν a‖ := by ring
              _ ≤ d.β * (‖gB d Δall x a‖ * ‖G' a z‖) * (2 * F) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ.le h3)
              _ = d.β * F * (2 * ‖gB d Δall x a‖ * ‖G' a z‖) := by ring
              _ ≤ d.β * F * (‖gB d Δall x a‖ ^ 2 + ‖G' a z‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = _ := by ring
      _ = F * (d.β * (∑ a, ‖gB d Δall x a‖ ^ 2) + d.β * ∑ a, ‖G' a z‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) (Real.exp_pos _).le
  -- the final bound
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp u := ⟨_, rfl⟩
  have hX9 : 9 ≤ X := by
    rw [hX]
    linarith [Real.add_one_le_exp u]
  have hX1 : 1 ≤ X := by linarith
  have hXt : t = X ^ 5 := by
    rw [ht, hX, ← Real.exp_natCast_mul]
    congr 1
    rw [hu]
    push_cast
    ring
  have hXF : F = X ^ 7 := by
    rw [hF, hX, ← Real.exp_natCast_mul]
    congr 1
    rw [hu]
    push_cast
    ring
  have hX24 : Real.exp (24 * τ * T) = X ^ 24 := by
    rw [hX, ← Real.exp_natCast_mul]
    congr 1
    rw [hu]
    push_cast
    ring
  rw [← hX] at hZu
  have hWZ : W * Z ≤ 4 * X ^ 6 := by
    rw [hW, hXt]
    calc 4 * Z ^ 6 * X ^ 5 * Z = 4 * (Z ^ 7 * X ^ 5) := by ring
      _ ≤ 4 * (X * X ^ 5) := by gcongr
      _ = _ := by ring
  have hW6 : W ≤ 4 * X ^ 6 := le_trans (le_mul_of_one_le_right hW0 hZ1) hWZ
  have hpw : ∀ n : ℕ, n ≤ 21 → X ^ n ≤ X ^ 21 := fun n hn => pow_le_pow_right₀ hX1 hn
  have h21 : 9 * X ^ 21 ≤ X ^ 24 := by
    have h1 : 9 ≤ X ^ 3 := hX9.trans (le_self_pow₀ hX1 (by norm_num))
    calc 9 * X ^ 21 ≤ X ^ 3 * X ^ 21 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  intro x x' z
  rw [hX24]
  refine max_le ?_ (max_le ?_ ?_)
  · have := hpw 0 (by norm_num)
    rw [pow_zero] at this
    linarith
  · refine (hf x).trans ?_
    rw [hXF]
    have := hpw 7 (by norm_num)
    have : 0 ≤ X ^ 21 := by positivity
    linarith
  · change ‖(fieldPencil (H + Δall) E d.β ν')⁻¹ x' z‖ ≤ _
    have h1 := norm_add_le (((fieldPencil (H + Δall) E d.β ν')⁻¹ - gB d Δall) x' z)
      (gB d Δall x' z)
    rw [Matrix.sub_apply, sub_add_cancel, ← Matrix.sub_apply] at h1
    have h2 := hdent x' z
    have h3 := hGb x' z
    have h4 : F * (W * Z + F * F) ≤ 4 * X ^ 13 + X ^ 21 := by
      rw [hXF]
      calc X ^ 7 * (W * Z + X ^ 7 * X ^ 7) ≤ X ^ 7 * (4 * X ^ 6 + X ^ 7 * X ^ 7) := by gcongr
        _ = _ := by ring
    have h5 := hpw 13 (by norm_num)
    have h6 := hpw 6 (by norm_num)
    linarith

end Cap

/-! ### The state after a return -/

section Finish

variable {l : ℕ} [NeZero l]

/-- The conclusions (10.9)–(10.12) increase in `Cρ`, `ρ₀`, `τ`, the column constants and `A′_k`. -/
theorem roundTrans_mono {cg : Spatial.CellGrid l} {d ds : RespData l} {k : ℕ}
    {C C' ρ ρ' ρ₀ ρ₀' τ τ' T Ak Ak' ε₁ : ℝ} {Dc Dc' : ℕ → ℝ} (hm : ∀ a, 0 < ds.mass a)
    (hCρ0 : 0 ≤ C * ρ) (hCρ : C * ρ ≤ C' * ρ') (hρ₀ : ρ₀ ≤ ρ₀')
    (hτ : τ ≤ τ') (hT : 0 ≤ T)
    (hDc0 : ∀ j, 0 ≤ Dc j) (hDc : ∀ j ≤ k, Dc j ≤ Dc' j) (hAk : Ak ≤ Ak')
    (h : TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak ε₁) :
    TransferConcl cg d ds k C' ρ' ρ₀' τ' T Dc' Ak' ε₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hsq : (C * ρ) ^ 2 ≤ (C' * ρ') ^ 2 := pow_le_pow_left₀ hCρ0 hCρ 2
  have hgr : ∀ {s : ℝ} {A : Matrix (Site l) (Site l) ℂ}, GridNormLe cg s A (C * ρ) →
      GridNormLe cg s A (C' * ρ') := fun {s A} hA I J v => (hA I J v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hCρ0 (Real.rpow_nonneg
      (by positivity) _)) (div_le_div_of_nonneg_right hCρ (Real.rpow_nonneg (by positivity) _)) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hw : ∀ {U : Finset (Site l)} {wt : Site l → ℝ} {S : Matrix (Site l) (Site l) ℂ}
      {A A' : ℝ}, A ≤ A' → WeightedOpLe ds U wt S A → WeightedOpLe ds U wt S A' :=
    fun {U wt S A A'} hA hS v hv => (hS v hv).trans (mul_le_mul_of_nonneg_right hA
      (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hm a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _))
  refine ⟨fun I => (h1 I).trans hsq, hgr h2, hgr h3, fun v => (h4 v).trans
    (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    fun I => (h5 I).trans hsq, fun x => (h6 x).trans (Real.exp_le_exp.2 ?_),
    fun x₀ y₀ R hR => (h7 x₀ y₀ R ((mul_le_mul_of_nonneg_right hρ₀
      (one_div_nonneg.2 (Real.sqrt_nonneg _))).trans hR)).trans
      (mul_le_mul_of_nonneg_right hCρ (Nat.cast_nonneg _)),
    fun f => (h8 f).trans (mul_le_mul_of_nonneg_right hCρ ?_),
    fun j hj => (h9 j hj).trans ?_, fun U hU => ⟨hw hAk (h10 U hU).1, hw hAk (h10 U hU).2⟩, h11,
    fun U hU S hS => ⟨(h12 U hU S hS).1, hw (by linarith) (h12 U hU S hS).2⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hT
  · unfold Spatial.CellGrid.form
    exact add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hm a).le (sq_nonneg _))
      (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity)
  · have h1 := hDc0 j
    have h2 := hDc j hj
    gcongr

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state after the return `i + 1` is the restored state at a positive root, when the root of
the restored matrix is unique and the jump of the analytic matrix keeps the gap below one. -/
theorem roundTrans_finish (R : LegRun l n Ωs) (hR : R.OK) (i : ℕ) (ω : GridSpace (Site l) n Ωs)
    (H : Matrix (Site l) (Site l) ℂ) (d : RespData l) (c q : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hcq : c + q < 1) (hd : d = R.datAt ω i (R.ret (i + 1)))
    (hH : H = respHam' ((R.leg i).H0 ω) ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2)
    (hex : ∃ ν', IsPositiveRoot (H + R.Δacc i ω) (R.leg 0).E d.β ν')
    (hQ : OpNormLe (analyticQ d.G d.β) q)
    (hjump : ∀ ν', IsPositiveRoot (H + R.Δacc i ω) (R.leg 0).E d.β ν' →
      OpNormLe (analyticQ (restored H (R.Δacc i ω) (R.leg 0).E d ν').G d.β - analyticQ d.G d.β)
        c) :
    ∃ ν', IsPositiveRoot (H + R.Δacc i ω) (R.leg 0).E d.β ν' ∧
      R.datAt ω (i + 1) (R.ret (i + 1)) = restored H (R.Δacc i ω) (R.leg 0).E d ν' := by
  obtain ⟨e1, e2⟩ := uniform_datAt_ret R hR i ω
  set Z := ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 with hZ
  set T := gridTime (R.leg 0).g (R.ret (i + 1)) with hT
  set H0 := (R.leg i).H0 ω with hH0
  set Δall := R.Δacc i ω with hΔ
  have hHam : respHam' (H0 + Δall) Z = H + Δall := by
    rw [hH]
    unfold respHam'
    abel
  obtain ⟨ν', hν'⟩ := hex
  have hdβ : d.β = (stateData' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T)).β := by
    rw [hd, e1]
    rfl
  have hdom : (Z, T) ∈ rootDomain' (H0 + Δall) (R.leg 0).E (R.leg 0).γ := by
    refine ⟨ν', c + q, ?_⟩
    have h1 := rootFixed_op_add hc hq (hjump ν' hν') hQ
    rw [sub_add_cancel] at h1
    change IsGappedRoot (respHam' (H0 + Δall) Z) (R.leg 0).E
      (stateData' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T)).β (c + q) ν'
    rw [hHam, ← hdβ]
    exact ⟨hν', by linarith, hcq, h1⟩
  have hroot : IsPositiveRoot (H + Δall) (R.leg 0).E d.β
      (rootField' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T)) := by
    have e : rootField' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    rw [e, ← hHam, hdβ]
    exact hdom.choose_spec.choose_spec.1
  refine ⟨_, hroot, ?_⟩
  rw [e2, hd, e1]
  simp only [stateData', restored, stateG', hHam]

end Finish

/-! ### The transfer at an ordinary return -/

section Ordinary

/-- The regularizer row of the charge: with `K ≥ 1`, `K ≤ e^a`, `τ ≤ 1/40000`,
`α ≤ τ/10⁵` and `5a + 8 ≤ T/250`, `e^{−T/200}(K + K²e^{5τT})²(Ke^{αT} + e^{−T/200}) ≤ 1`. -/
private theorem roundTrans_rowReg {K a τ α T : ℝ} (hK : 1 ≤ K) (hKa : K ≤ Real.exp a) (ha : 0 ≤ a)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 40000) (hα : 0 ≤ α) (hατ : α ≤ τ / 10 ^ 5)
    (hT : 5 * a + 8 ≤ T / 250) :
    Real.exp (-(1 / 200 * T)) * (K + K ^ 2 * Real.exp (5 * τ * T)) ^ 2 *
      (K * Real.exp (α * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
  have hT0 : 0 ≤ T := by linarith
  set X := Real.exp (5 * τ * T) with hX
  set Y := Real.exp (α * T) with hY
  set W := Real.exp (-(1 / 200 * T)) with hW
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
  have hW0 : 0 < W := Real.exp_pos _
  have hW1 : W ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hK0 : 0 < K := by linarith
  have h1 : K + K ^ 2 * X ≤ 2 * (K ^ 2 * X) := by nlinarith
  have h2 : K * Y + W ≤ 2 * (K * Y) := by nlinarith
  have h3 : (K + K ^ 2 * X) ^ 2 ≤ (2 * (K ^ 2 * X)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hK5 : K ^ 5 ≤ Real.exp (5 * a) := by
    rw [show 5 * a = (5 : ℕ) * a by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hK0.le hKa 5
  have hexp : X ^ 2 * Y * W ≤ Real.exp (-(T / 250)) := by
    rw [hX, hY, hW, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have h8 : 8 * Real.exp (-8) ≤ 1 := by
    have := Real.add_one_le_exp 8
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 8)]
    linarith
  calc W * (K + K ^ 2 * X) ^ 2 * (K * Y + W)
      ≤ W * (2 * (K ^ 2 * X)) ^ 2 * (2 * (K * Y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 hW0.le) h2 (by positivity) (by positivity)
    _ = 8 * K ^ 5 * (X ^ 2 * Y * W) := by ring
    _ ≤ 8 * Real.exp (5 * a) * Real.exp (-(T / 250)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hK5 (by norm_num)) hexp (by positivity)
          (by positivity)
    _ = 8 * Real.exp (5 * a + -(T / 250)) := by rw [Real.exp_add]; ring
    _ ≤ 8 * Real.exp (-8) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
    _ ≤ 1 := h8

/-- The rows of the transfer at a time `T ≥ C₁(1 + t_w)`, `log(1/γ) ≤ t_w`, `T ≤ p/100`. -/
private theorem roundTrans_window {κp ρ₁ cK C1 γ tw T τ αret : ℝ} {l : ℕ} [NeZero l]
    (hκp : 4 ≤ κp) (hρ₁0 : 0 < ρ₁) (hC1reg : 1250 * max cK 1 + 2000 ≤ C1) (hC1κ : 2 * κp + 2 ≤ C1)
    (hC1ρ : 2 / ρ₁ ≤ C1) (hC11 : 1 ≤ C1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hl2 : (2 : ℝ) ≤ l)
    (hlogtw : Real.log (1 / γ) ≤ tw) (hTbig : C1 * (1 + tw) ≤ T) (hTJ : T ≤ pVol l / 100)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 40000) (hα : 0 < αret) (hατ : αret ≤ τ / 10 ^ 5) :
    1 ≤ T ∧ tw ≤ T ∧ κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T ∧
      1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T ∧ Spatial.ellAt (1 / γ) T ≤ l ∧
      Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 +
        ((1 / γ) ^ max cK 1) ^ 2 * Real.exp (5 * τ * T)) ^ 2 *
        ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
  have hκp0 : 0 ≤ κp := by linarith only [hκp]
  have hKc0 : 0 < max cK 1 := lt_max_of_lt_right one_pos
  have hm1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ, one_mul]; exact hγ1
  have htw0 : 0 ≤ tw := (Real.log_nonneg hm1).trans hlogtw
  -- the time of the return
  have hTC1 : (1250 * max cK 1 + 2000) * (1 + tw) ≤ T :=
    (mul_le_mul_of_nonneg_right hC1reg (by linarith only [htw0])).trans hTbig
  have hC1tw : 0 ≤ C1 * tw := mul_nonneg (by linarith only [hC11]) htw0
  have hT1' : 1 ≤ T := by linarith only [hTbig, hC11, hC1tw]
  have hTtw : tw ≤ T := by
    linarith only [hTbig, hC11, mul_nonneg (sub_nonneg.2 hC11) htw0]
  have hC1T : C1 ≤ T := by linarith only [hTbig, hC1tw]
  have hmexp : 1 / γ ≤ Real.exp tw := by
    rw [← Real.exp_log (one_div_pos.2 hγ)]
    exact Real.exp_le_exp.2 hlogtw
  -- the rows of the transfer
  have hdiam : κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T := by
    have hκe : κp ≤ Real.exp κp := by linarith only [Real.add_one_le_exp κp]
    have h2 : (2 * κp + 2) * (1 + tw) ≤ T :=
      (mul_le_mul_of_nonneg_right hC1κ (by linarith only [htw0])).trans hTbig
    unfold Spatial.ellAt
    calc κp * (1 / γ * Real.exp (T / 2))
        ≤ Real.exp κp * (Real.exp tw * Real.exp (T / 2)) :=
          mul_le_mul hκe (mul_le_mul_of_nonneg_right hmexp (Real.exp_pos _).le)
            (mul_nonneg (one_div_pos.2 hγ).le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (κp + tw + T / 2) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp T :=
          Real.exp_le_exp.2 (by linarith only [h2, mul_nonneg hκp0 htw0])
  have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T := by
    have h1 : T / 2 ≤ Spatial.ellAt (1 / γ) T := by
      unfold Spatial.ellAt
      have h4 := Real.add_one_le_exp (T / 2)
      have h5 := le_mul_of_one_le_left (Real.exp_pos (T / 2)).le hm1
      linarith only [h4, h5]
    have h2 : 2 / ρ₁ ≤ T := hC1ρ.trans hC1T
    have h3 : 1 / ρ₁ ≤ T / 2 := by
      rw [div_le_iff₀ hρ₁0] at h2 ⊢
      linarith only [h2]
    calc (1 : ℝ) = ρ₁ * (1 / ρ₁) := (mul_one_div_cancel hρ₁0.ne').symm
      _ ≤ ρ₁ * (T / 2) := mul_le_mul_of_nonneg_left h3 hρ₁0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hρ₁0.le
  have hℓl : Spatial.ellAt (1 / γ) T ≤ l :=
    uniform_window l (1 / γ) T T (one_div_pos.2 hγ) (hlogtw.trans hTtw) hTJ hl2 le_rfl
  have hch : Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 +
      ((1 / γ) ^ max cK 1) ^ 2 * Real.exp (5 * τ * T)) ^ 2 *
      ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
    refine roundTrans_rowReg (Real.one_le_rpow hm1 hKc0.le) ?_ (mul_nonneg hKc0.le htw0) hτ hτ1
      hα.le hατ ?_
    · rw [Real.rpow_def_of_pos (one_div_pos.2 hγ)]
      refine Real.exp_le_exp.2 ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlogtw hKc0.le
    · linarith only [hTC1, hKc0, htw0]
  exact ⟨hT1', hTtw, hdiam, hρℓ, hℓl, hch⟩

/-- *The incoming state of a return.* From the common event of §18.2 [re:uniform] and (9.2) at
`ρ₁`: the field is a positive root of the matrix of the leg, the cell masses are between constants,
and the matrix has polynomial range. -/
theorem roundTrans_base (κm κp ρ₁ ym Cm cK : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hym : 1 ≤ ym) (hCm : 0 ≤ Cm) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ (k : ℕ) (S : ℕ → ℝ) (Hn An τ αret : ℝ), 0 < τ → τ ≤ 1 / 40000 →
      0 < αret → αret ≤ τ / 10 ^ 5 →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (R : LegRun l n Ωs) (i : ℕ) (ω : GridSpace (Site l) n Ωs) (T tw : ℝ) (cg : Spatial.CellGrid l)
      (N : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ) (m : ℂ) (ρ₀ : ℝ),
      R.OK → RealSym ((R.leg i).H0 ω) → 0 < (R.leg 0).γ → (R.leg 0).γ ≤ 1 → (2 : ℝ) ≤ l →
      T = gridTime (R.leg 0).g (R.ret (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
      C1 * (1 + tw) ≤ T → T ≤ pVol l / 100 →
      HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK) →
      cg.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) T) → ym ≤ m.im → ‖m‖ ≤ Cm →
      ∀ (d : RespData l) (H : Matrix (Site l) (Site l) ℂ), d = R.datAt ω i (R.ret (i + 1)) →
      H = respHam' ((R.leg i).H0 ω) ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 →
      UnifGood d cg N Δ αret T (1 / 8) Hn An (4 * k) (k + 10) S m ρ₀ (1 / 4) →
      EmpErr d m ρ₁ (1 / 4) →
      (∀ x, SourceBoundOn d (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T / 200)))
        (k + 10) S) →
      RealSym H ∧ IsPositiveRoot H (R.leg 0).E d.β d.ν ∧
        d.G = (fieldPencil H (R.leg 0).E d.β d.ν)⁻¹ ∧ d.m = 1 / (R.leg 0).γ ∧
        d.β = Real.exp (-T) / d.m ∧ cg.Comparable κm κp (ellOf d) ∧ κp * ellOf d ≤ Real.exp T ∧
        (∀ I, min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2) ≤
            cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ (Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2) ∧
        HopRange H (d.m ^ max cK 1) := by
  classical
  refine ⟨max (1250 * max cK 1 + 2000) (max (2 * κp + 2) (max (2 / ρ₁) 1)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro k S Hn An τ αret hτ hτ1 hα hατ l _ n Ωs _ R i ω T tw cg N Δ m ρ₀ hOK hRS hγ hγ1 hl2 hTT
    hlogtw hTbig hTJ hHop hcg hymm hmC d H hd hH hUG hEmp hsrc
  obtain ⟨hT1, -, hdiam, hρℓ, hℓl, hch⟩ := roundTrans_window (cK := cK) hκ.2.2 hρ₁.1
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hγ hγ1 hl2 hlogtw
    hTbig hTJ hτ hτ1 hα hατ
  obtain ⟨e1, -⟩ := uniform_datAt_ret R hOK i ω
  rw [← hTT, ← hd] at e1
  have hm : d.m = 1 / (R.leg 0).γ := by rw [e1]; rfl
  subst e1
  obtain ⟨-, ⟨Δc, Sc, hTH⟩, -⟩ := uniform_transferHyp κm κp ρ₁ ym Cm cK hκ hρ₁ hym hCm k S (1 / 8)
    Hn An τ αret hτ hα (hατ.trans (by linarith only [hτ])) l ((R.leg i).H0 ω) (R.leg 0).E
    (R.leg 0).γ T ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 cg 0 0 (fun _ => 0) (fun _ => ∅)
    (fun _ => True) m ρ₀ hRS hγ hγ1 hT1 hdiam hch hρℓ hℓl hHop
    (fun c hc => absurd hc (Nat.not_lt_zero c)) (fun c _ hc => absurd hc (Nat.not_lt_zero c))
    (fun c hc => absurd hc (Nat.not_lt_zero c)) hcg hymm hmC
    ⟨hUG.1, hUG.2.1, hUG.2.2.1, fun c hc => absurd hc (Nat.not_lt_zero c)⟩ hEmp hsrc
  rw [← hH] at hTH
  obtain ⟨h1, h2, h3, -, h5, h6, h7, -, -, h10, -⟩ := hTH
  refine ⟨h1, h2, h3, hm, h5, h6, ?_, h7, h10⟩
  rwa [Spatial.empiricalLineRun_ellOf _ _ hγ]

set_option maxHeartbeats 800000 in
-- the rows of the transfer and the outgoing state are assembled in one declaration
open Classical in
/-- *One ordinary return.* From the common event of §18.2 [re:uniform] at the return `i + 1` of a
run, with the changes accepted by the tests of §10.2.1, the fields are positive before and after
the return, (10.9)–(10.12) hold on the given cells with the charge `2r`, and the entries after it
satisfy `log max(2, |ν| + 1/y, |G|) ≤ (2 + 7τ)T + log 2`. -/
theorem roundTrans_ord (hE : TransferRootStmt) (κm κp ρ₁ ym Cm cK : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hym : 1 ≤ ym) (hCm : 0 ≤ Cm) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ) (Hn τ αret : ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) → 0 < Hn →
      0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) → 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ An : ℝ, 0 < An → ∃ Ak C a0 m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < a0 ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (R : LegRun l n Ωs) (i : ℕ) (ω : GridSpace (Site l) n Ωs) (T tw : ℝ) (cg : Spatial.CellGrid l)
      (N r : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ) (F : ℕ → Finset (Site l)) (acc : ℕ → Prop)
      (m : ℂ) (ρ₀ : ℝ),
      R.OK → RealSym ((R.leg i).H0 ω) → 0 < (R.leg 0).γ → (R.leg 0).γ ≤ 1 →
      m₀ ≤ 1 / (R.leg 0).γ → (2 : ℝ) ≤ l → T = gridTime (R.leg 0).g (R.ret (i + 1)) →
      Real.log (1 / (R.leg 0).γ) ≤ tw → C1 * (1 + tw) ≤ T → T ≤ pVol l / 100 →
      pVol l ≤ 1 / (R.leg 0).γ → (r : ℝ) * (R.leg 0).γ ≤ a0 →
      HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK) →
      (∀ c < N, OrdComp (Δ c) (F c) r ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T) →
      (∀ c < N, (acc c ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1))) (Δ c) (F c) x
        (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))) →
      R.Δacc i ω = ∑ c ∈ (Finset.range N).filter acc, Δ c →
      cg.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) T) →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      ym ≤ m.im → ‖m‖ ≤ Cm →
      UnifGood (R.datAt ω i (R.ret (i + 1))) cg N Δ αret T (1 / 8) Hn An (4 * k) (k + 10) S m ρ₀
        (1 / 4) →
      EmpErr (R.datAt ω i (R.ret (i + 1))) m ρ₁ (1 / 4) →
      (∀ x, SourceBoundOn (R.datAt ω i (R.ret (i + 1)))
        (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T / 200))) (k + 10) S) →
      (∀ a, 0 < (R.datAt ω i (R.ret (i + 1))).y a) ∧
      (∀ a, 0 < (R.datAt ω (i + 1) (R.ret (i + 1))).y a) ∧
      LogCapLe (R.datAt ω (i + 1) (R.ret (i + 1))) ((2 + 7 * τ) * T + Real.log 2) ∧
      TransferConcl cg (R.datAt ω i (R.ret (i + 1))) (R.datAt ω (i + 1) (R.ret (i + 1))) k C
        (2 * (r : ℝ) * (R.leg 0).γ) ρ₁ τ T (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak
        (1 / 10 ^ 12) := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  obtain ⟨hρ₁0, hρ₁κ⟩ := hρ₁
  have hκp0 : 0 ≤ κp := by linarith only [hκp]
  have hchi0 : 0 < (Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2 := by
    have h1 : 0 < Cm + 1 / 4 := by linarith only [hCm]
    have h2 : 0 < κp + 1 := by linarith only [hκp]
    positivity
  have hclo0 : 0 < min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2) :=
    lt_min (by
      have : 0 < ym - 1 / 4 := by linarith only [hym]
      positivity) hchi0
  obtain ⟨Cj, hCj, hTR⟩ := hE κm κp
    (min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2))
    ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2) ⟨hκ0, by linarith only [hκ14, hκp]⟩ ⟨hclo0, min_le_right _ _⟩
  refine ⟨Cj, hCj, ?_⟩
  intro k S Hn τ αret hk hSm hS1 hHn hτ hτb hα hατ
  have hτ1 : τ ≤ 1 / 40000 := hτb.trans (min_le_left _ _)
  have hατ100 : αret ≤ τ / 100 := hατ.trans (by linarith only [hτ])
  have hKc0 : 0 < max cK 1 := lt_max_of_lt_right one_pos
  obtain ⟨C₀, hC₀, hA⟩ := hTR k S hk hSm hS1 ρ₁ (1 / 8) Hn (max cK 1) 1 (1 / 10 ^ 12) hρ₁0
    (by norm_num) (by norm_num) hHn hKc0 one_pos le_rfl (by norm_num)
  refine ⟨max (max (C₀ / αret) (1250 * max cK 1 + 2000)) (max (2 * κp + 2) (max (2 / ρ₁) 1)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro An hAn
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, hT⟩ := hA An hAn
  refine ⟨Ak, C, min (s / 2) (1 / (8 * C)), m₀, hAk, hC,
    lt_min (half_pos hs) (by positivity), ?_⟩
  intro l _ n Ωs _ R i ω T tw cg N r Δ F acc m ρ₀ hOK hRS hγ hγ1 hm₀ hl2 hTT hlogtw hTbig hTJ
    hvol hra hHop hcomp hsep hacc hΔ hcg hox hoy hymm hmC hUG hEmp hsrc
  set C1 := max (max (C₀ / αret) (1250 * max cK 1 + 2000)) (max (2 * κp + 2) (max (2 / ρ₁) 1))
    with hC1
  have hC1log : C₀ / αret ≤ C1 := (le_max_left _ _).trans (le_max_left _ _)
  have hC1reg : 1250 * max cK 1 + 2000 ≤ C1 := (le_max_right _ _).trans (le_max_left _ _)
  have hC1κ : 2 * κp + 2 ≤ C1 := (le_max_left _ _).trans (le_max_right _ _)
  have hC1ρ : 2 / ρ₁ ≤ C1 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC11 : 1 ≤ C1 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm1 : 1 ≤ 1 / (R.leg 0).γ := by rw [le_div_iff₀ hγ, one_mul]; exact hγ1
  have htw0 : 0 ≤ tw := (Real.log_nonneg hm1).trans hlogtw
  obtain ⟨e1, e2⟩ := uniform_datAt_ret R hOK i ω
  rw [← hTT] at e1 e2
  rw [e1] at hUG hEmp hsrc hacc
  obtain ⟨hT1', hTtw, hdiam, hρℓ, hℓl, hch⟩ := roundTrans_window (cK := cK) hκp hρ₁0 hC1reg hC1κ
    hC1ρ hC11 hγ hγ1 hl2 hlogtw hTbig hTJ hτ hτ1 hα hατ
  -- §10.2.1 at the incoming trace
  obtain ⟨hroot, ⟨Δc, Sc, hTH⟩, hκ01⟩ := uniform_transferHyp κm κp ρ₁ ym Cm cK
    ⟨hκ0, hκ14, hκp⟩ ⟨hρ₁0, hρ₁κ⟩ hym hCm k S (1 / 8) Hn An τ αret hτ hα hατ100 l
    ((R.leg i).H0 ω) (R.leg 0).E (R.leg 0).γ T
    ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 cg N r Δ F acc m ρ₀
    hRS hγ hγ1 hT1' hdiam hch hρℓ hℓl hHop hcomp hsep hacc hcg hymm hmC hUG hEmp hsrc
  set H := respHam' ((R.leg i).H0 ω) ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 with hH
  have hdγ : (R.datAt ω i (R.ret (i + 1))).m = 1 / (R.leg 0).γ := by rw [e1]; rfl
  rw [← e1] at hroot hTH hUG
  obtain ⟨d, hd⟩ : ∃ d, d = R.datAt ω i (R.ret (i + 1)) := ⟨_, rfl⟩
  rw [← hd] at hroot hTH hUG hdγ ⊢
  rw [← hΔ] at hTH hκ01
  have hρe : (2 * (r : ℝ)) / d.m = 2 * (r : ℝ) * (R.leg 0).γ := by
    rw [hdγ, div_div_eq_mul_div, div_one]
  have hκs : (2 * (r : ℝ)) / d.m ≤ s := by
    rw [hρe]
    have := hra.trans (min_le_left _ _)
    linarith only [this]
  have hlog' : C₀ * Real.log (Real.exp 1 * d.m) ≤ αret * T := by
    rw [hdγ, Real.log_mul (Real.exp_pos 1).ne' (one_div_pos.2 hγ).ne', Real.log_exp]
    have h1 : C₀ / αret * (1 + tw) ≤ T :=
      (mul_le_mul_of_nonneg_right hC1log (by linarith only [htw0])).trans hTbig
    rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
    have h2 : C₀ * (1 + Real.log (1 / (R.leg 0).γ)) ≤ C₀ * (1 + tw) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogtw]) (by linarith only [hC₀])
    linarith only [h1, h2]
  have hτb' : τ ≤ min (1 / 200 / 200) (1 / (1000 * ((k : ℝ) + 15))) := by
    rw [show (1 : ℝ) / 200 / 200 = 1 / 40000 by norm_num]
    exact hτb
  obtain ⟨⟨ν', hν', -⟩, hconc⟩ := hT (1 / 200) τ αret (by norm_num) le_rfl hτ hτb' hα hατ100 l H
    (R.Δacc i ω) (R.leg 0).E d cg Δc Sc T (2 * (r : ℝ)) (hm₀.trans hdγ.ge) hlog' hTJ
    (by rw [hdγ, one_mul]; exact hvol) hTH hox hoy hκ01 hκs
  simp only [hρe] at hconc
  have hρ0 : 0 ≤ C * (2 * (r : ℝ) * (R.leg 0).γ) := by positivity
  have hgap : C * (2 * (r : ℝ) * (R.leg 0).γ) + 1 / 8 < 1 := by
    have h1 := hra.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  obtain ⟨ν'', hν'', e3⟩ := roundTrans_finish R hOK i ω H d _ (1 / 8) hρ0 (by norm_num) hgap hd hH
    ⟨ν', hν'⟩ hUG.2.1.1 fun w hw => (hconc w hw).2.2.2.1
  have hcon := hconc ν'' hν''
  rw [← e3] at hcon
  have hy' : ∀ a, 0 < (R.datAt ω (i + 1) (R.ret (i + 1))).y a := by rw [e3]; exact hν''.2.2
  refine ⟨hroot.2.2, hy', ?_, hcon⟩
  have hsym : RealSym ((R.leg i).H0 ω + R.Δacc i ω) :=
    transferSquares_rs_add hRS hTH.2.2.2.2.2.2.2.2.1
  rw [e2] at hy' hcon ⊢
  obtain ⟨hcap, -⟩ := roundCore_startCap _ (R.leg 0).E (R.leg 0).γ T (7 * τ * T) _ hsym hγ
    (by positivity) (by linarith only [hT1', Real.log_nonneg hm1]) hy' hcon.2.2.2.2.2.1
  exact fun x x' z => (hcap x x' z).trans
    (Real.exp_le_exp.2 (by linarith only [hlogtw, hTtw]))

end Ordinary

/-! ### The transfer at a round -/

section Round

set_option maxHeartbeats 400000 in
-- the rows of the transfer and the outgoing state are assembled in one declaration
/-- *One round.* From the hypotheses of the transfer of §30.3 at `t_s`, for the change accepted at
the return `i + 1` of a run at energy `0`, the fields are positive before and after the return,
(10.9)–(10.12) hold with the charge `(2m⌊a_sK⌋ + 1)/K` and `τ_s = c₃a_s`, and the entries after it
satisfy `log max(2, |ν| + 1/y, |G|) ≤ 24τ_st_s`. -/
theorem roundTrans_round (hE : TransferRootStmt) (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₁ Hn Cpol An : ℝ, 0 < ρ₁ → 0 < Hn → 0 < Cpol → 0 < An → ∃ Ak C : ℝ, 0 < Ak ∧ 0 < C ∧
    ∀ c₂ c₃ Cc C₁ Rs : ℝ, 0 < c₂ → 0 < c₃ → c₃ ≤ c₂ / 200 → 1 ≤ Cc → 1 < C₁ → 1 < Rs →
    ∀ᶠ M in atTop, ∀ (s : ℕ), 1 ≤ s → s ≤ 500 →
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (R : LegRun l n Ωs) (i : ℕ) (ω : GridSpace (Site l) n Ωs) (cg : Spatial.CellGrid l)
      (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (m : ℕ) (d : RespData l),
      R.OK → d = R.datAt ω i (R.ret (i + 1)) → (R.leg 0).E = 0 →
      TrnRange Cc M d.m (pVol l) → pVol l ≤ d.m →
      roundTime C₁ Rs M s ≤ pVol l / 100 → (m : ℝ) ≤ Cc * mPrev M s → (m : ℝ) ≤ M ^ 2 →
      TransferHypResp (respHam' ((R.leg i).H0 ω) ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2) 0 d
        cg (R.Δacc i ω) Δc Sc κm κp clo chi k S (1 / 8) Hn An (c₂ * roundA M s)
        (c₃ * roundA M s) (c₃ * roundA M s / 100) (roundTime C₁ Rs M s) (d.m ^ Cpol) m
        ⌊roundA M s * d.m⌋₊ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (∀ a, 0 < d.y a) ∧ (∀ a, 0 < (R.datAt ω (i + 1) (R.ret (i + 1))).y a) ∧
      LogCapLe (R.datAt ω (i + 1) (R.ret (i + 1)))
        (24 * (c₃ * roundA M s) * roundTime C₁ Rs M s) ∧
      TransferConcl cg d (R.datAt ω (i + 1) (R.ret (i + 1))) k C
        ((2 * m * ⌊roundA M s * d.m⌋₊ + 1) / d.m) ρ₁ (c₃ * roundA M s) (roundTime C₁ Rs M s)
        (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak (1 / 10 ^ 12) := by
  obtain ⟨Cj, hCj, hT⟩ := trn_roundTransfer hE κm κp clo chi hκ hc
  refine ⟨Cj, hCj, fun k S hk hS hS1 ρ₁ Hn Cpol An hρ hHn hCp hAn => ?_⟩
  obtain ⟨Ak, C, hAk, hC, hT⟩ := hT k S hk hS hS1 ρ₁ (1 / 8) Hn Cpol 1 (1 / 10 ^ 12) An hρ
    (by norm_num) (by norm_num) hHn hCp one_pos le_rfl (by norm_num) hAn
  refine ⟨Ak, C, hAk, hC, fun c₂ c₃ Cc C₁ Rs hc₂ hc₃ hc₂₃ hCc hC₁ hRs => ?_⟩
  filter_upwards [hT c₂ c₃ Cc C₁ Rs hc₂ hc₃ hc₂₃ hCc hC₁ hRs,
    trn_transfer_rows k (2 + Cpol) (1 / (2 * C)) 1 c₂ c₃ Cc C₁ Rs hC₁ hRs (by linarith)
      (by positivity) hc₂ hc₃ hc₂₃ hCc] with M hT hM
  intro s h1s hs5 l _ n Ωs _ R i ω cg Δc Sc m d hOK hd hE0 hr hp hTJ hm hm2 hyp hx hy
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hM d.m (pVol l) s m hr h1s hs5 hm hm2
  set T := roundTime C₁ Rs M s with hTdef
  set a := roundA M s with ha
  set H := respHam' ((R.leg i).H0 ω) ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 with hH
  have hm0 : 0 < d.m := by linarith
  obtain ⟨⟨ν', hν', -⟩, hconc⟩ := hT s h1s hs5 l H (R.Δacc i ω) 0 d cg Δc Sc m hr
    (by rw [one_mul]; exact hp) hTJ hm hm2 hyp hx hy
  have hgap : C * ((2 * m * ⌊a * d.m⌋₊ + 1) / d.m) + 1 / 8 < 1 := by
    have h1 := mul_le_mul_of_nonneg_left b9 hC.le
    rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at h1
    linarith
  have hρ0 : 0 ≤ C * ((2 * m * ⌊a * d.m⌋₊ + 1) / d.m) := by positivity
  obtain ⟨ν'', hν'', e3⟩ := roundTrans_finish R hOK i ω H d _ (1 / 8) hρ0 (by norm_num) hgap hd hH
    ⟨ν', by rw [hE0]; exact hν'⟩ hyp.2.2.2.2.2.2.2.1.1 fun w hw => by
      rw [hE0] at hw ⊢
      exact (hconc w hw).2.2.2.1
  rw [hE0] at hν'' e3
  have hcon := hconc ν'' hν''
  -- the polynomial rows
  have hlm : 0 ≤ Real.log d.m := Real.log_nonneg b6
  have hle : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  have hK1 : 1 ≤ d.m ^ Cpol := Real.one_le_rpow b6 hCp.le
  have hT0 : 0 ≤ T := by
    by_contra hneg
    have h1 : c₃ * a / 100 * T ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 hneg).le
    have h2 : 0 < (2 + Cpol) * Real.log (Real.exp 1 * d.m) := by
      rw [hle]
      positivity
    linarith
  have hKT : 4 * Real.log (4 * d.m ^ Cpol) ≤ c₃ * a * T := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hm0]
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    rw [hle] at b7
    nlinarith [mul_nonneg hCp.le hlm]
  have hTH := transferHyp_of_resp hc.1 hyp b5 hK1 hT0 b1 b2 b3 (b4.trans (min_le_left _ _))
    (by positivity) le_rfl hKT b8
  have hτ1 : c₃ * a ≤ 1 / 1000 := by
    refine (b4.trans (min_le_right _ _)).trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hcap := roundTrans_cap (cvol := 1) b3 hτ1 (by positivity) le_rfl hCp le_rfl
    (by linarith) (by linarith) b6 b7 (by rw [one_mul]; exact hp) hTH hν'' hcon.2.2.2.2.2.1
  rw [e3]
  exact ⟨hyp.2.1.2.2, hν''.2.2, hcap, hcon⟩

end Round

end Anderson2D.Trans

end

end
