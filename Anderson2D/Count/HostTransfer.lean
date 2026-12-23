module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Count.DensityDefs

/-!
# Transfer between two periodic sides

The Poisson diagonal on two sides, §48.1 [win:mass].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The potential of the host on the side-`N` square at `x` has the law of the side-`N` torus. -/
theorem hostTransfer_law {N l : ℕ} [NeZero N] [NeZero l] (hNl : N ≤ l) (x : Site l) :
    MeasurePreserving (fun ω : Site l → ℝ => ω ∘ restriction_site (L := N) x)
      (noiseLaw l) (noiseLaw N) := by
  have key : ∀ a b : ZMod N, ((a.valMinAbs : ℤ) : ZMod l) = ((b.valMinAbs : ℤ) : ZMod l) →
      a = b := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have ha := a.valMinAbs_mem_Ioc
    have hb := b.valMinAbs_mem_Ioc
    simp only [Set.mem_Ioc] at ha hb
    have h0 : b.valMinAbs - a.valMinAbs = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hab ?_
      rw [abs_lt]
      constructor <;> omega
    exact ZMod.valMinAbs_inj.1 (by omega)
  have hs : Function.Injective (restriction_site (L := N) x) := by
    intro i j h
    simp only [restriction_site, add_right_inj, Prod.mk.injEq] at h
    exact Prod.ext (key _ _ h.1) (key _ _ h.2)
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (restriction_site x i), ?_⟩
  have h := (noiseLaw_iIndepFun (l := l)).precomp hs
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (measurable_pi_apply (restriction_site x i)).aemeasurable] at h
  refine h.trans ?_
  unfold noiseLaw
  congr 1
  funext i
  exact (measurePreserving_eval (μ := fun _ : Site l => gaussianReal 0 1)
    (restriction_site x i)).map_eq

/-- The column at `x` of the resolvent at `E + iτ` solves `(H − E − iτ) g = δ_x`. -/
private theorem hostTransfer_col (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (ω : Site l → ℝ) (x : Site l) :
    combesThomas_op (fun y => ω y / Real.sqrt M) (fun _ => 0) E τ
      (fun y => (hamiltonian M ω - ((E : ℂ) + (τ : ℂ) * Complex.I) •
        (1 : Matrix (Site l) (Site l) ℂ))⁻¹ y x) =
      fun y => if y = x then ((1 : ℝ) : ℂ) else 0 := by
  funext y
  have hz : ((E : ℂ) + (τ : ℂ) * Complex.I).im ≠ 0 := by simp [hτ.ne']
  have h := coupling_row M ω hz y x
  simp only at h
  simp only [combesThomas_op, combesThomas_nbr, Complex.ofReal_one, Complex.ofReal_zero]
  rw [← h]
  ring

/-- The diagonal entry of the resolvent has imaginary part between `0` and `1/τ`. -/
private theorem hostTransfer_diag_mem (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (ω : Site l → ℝ)
    (x : Site l) : 0 ≤ poissonDiag M E τ ω x ∧ poissonDiag M E τ ω x ≤ 1 / τ := by
  have him : ((E : ℂ) + (τ : ℂ) * Complex.I).im = τ := by simp
  have hz : ((E : ℂ) + (τ : ℂ) * Complex.I).im ≠ 0 := by rw [him]; exact hτ.ne'
  constructor
  · unfold poissonDiag
    rw [← coupling_im_mul_sum M ω hz x, him]
    exact mul_nonneg hτ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have h := coupling_entry_le M ω hz x x
    rw [him, abs_of_pos hτ] at h
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h

/-- For `2|k|_∞ < N` the offset `k` on the side-`N` torus is read at the host site `x + k`. -/
private theorem hostTransfer_site {N : ℕ} [NeZero N] {R : ℕ} (hR : 2 * R < N) (x : Site l)
    {k : ℤ × ℤ} (hk : k ∈ combesThomas_box R) :
    restriction_site (L := N) x (combesThomas_emb 0 k) = combesThomas_emb x k := by
  rw [combesThomas_mem_box] at hk
  have key : ∀ a : ℤ, -(R : ℤ) ≤ a → a ≤ R → ((a : ZMod N)).valMinAbs = a := fun a h1 h2 =>
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  simp only [restriction_site, combesThomas_emb, Prod.fst_zero, Prod.snd_zero, zero_add,
    key _ hk.1 hk.2.1, key _ hk.2.2.1 hk.2.2.2]
  rfl

/-- The two diagonals differ by at most `8τ⁻²e^{-τR/16}` when `2R + 5 ≤ N ≤ l`, §48.1
[win:mass]. -/
private theorem hostTransfer_window {N : ℕ} [NeZero N] (R : ℕ) (hN : 2 * R + 5 ≤ N)
    (hNl : N ≤ l) (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ω : Site l → ℝ) (x : Site l) :
    |poissonDiag M E τ ω x -
        poissonDiag M E τ (ω ∘ restriction_site (L := N) x) 0| ≤
      8 / τ ^ 2 * Real.exp (-(τ * R / 16)) := by
  set ω' : Site N → ℝ := ω ∘ restriction_site (L := N) x with hω'
  have hgl := hostTransfer_col M E hτ ω x
  have hgN := hostTransfer_col M E hτ ω' 0
  set gl : Site l → ℂ := fun y => (hamiltonian M ω - ((E : ℂ) + (τ : ℂ) * Complex.I) •
    (1 : Matrix (Site l) (Site l) ℂ))⁻¹ y x with hgl_def
  set gN : Site N → ℂ := fun y => (hamiltonian M ω' - ((E : ℂ) + (τ : ℂ) * Complex.I) •
    (1 : Matrix (Site N) (Site N) ℂ))⁻¹ y 0 with hgN_def
  -- the truncated column on the side-`N` torus and its residual
  obtain ⟨h, hh⟩ : ∃ h : Site N → ℂ, h = fun z => if torusDist z 0 ≤ R then gN z else 0 :=
    ⟨_, rfl⟩
  have hres := combesThomas_residual _ _ (fun _ => le_rfl) E τ hτ hτ1 R 0 1 (by simp) gN hgN
  rw [← hh] at hres
  obtain ⟨r, hr⟩ : ∃ r : Site N → ℂ, r = fun y => combesThomas_op
      (fun y => ω' y / Real.sqrt M) (fun _ => 0) E τ h y -
      (if y = 0 then ((1 : ℝ) : ℂ) else 0) := ⟨_, rfl⟩
  rw [← hr] at hres
  have hf : ∀ y, h y ≠ 0 → torusDist y 0 ≤ R := by
    intro y hy
    by_contra hc
    exact hy (by simp [hh, hc])
  have hT := combesThomas_transp_op (Rc := R) (by omega) (by omega) x (0 : Site N)
    (fun y => ω y / Real.sqrt M) (fun _ => 0) (fun y => ω' y / Real.sqrt M) (fun _ => 0) E τ
    (fun k hk => by
      simp only [hω', Function.comp_apply, hostTransfer_site (N := N) (by omega) x hk])
    (fun _ _ => rfl) h hf
  have hopN : combesThomas_op (fun y => ω' y / Real.sqrt M) (fun _ => 0) E τ h =
      (fun y => if y = 0 then ((1 : ℝ) : ℂ) else 0) + r := by
    funext y; simp [hr]
  have hTb := combesThomas_transp_single (Rc := R) (N := l) (L := N) (by omega) (by omega) x 0
    ((1 : ℝ) : ℂ)
  -- the difference on the host
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = gl - combesThomas_transp R x 0 h := ⟨_, rfl⟩
  have hopz : combesThomas_op (fun y => ω y / Real.sqrt M) (fun _ => 0) E τ z =
      -combesThomas_transp R x 0 r := by
    rw [hz, combesThomas_op_sub, hgl, hT, hopN, combesThomas_transp_add, hTb]
    funext y
    simp
  have hzlow := combesThomas_op_lower (fun y => ω y / Real.sqrt M) (fun _ => 0)
    (fun _ => le_rfl) E τ z
  rw [hopz, combesThomas_nrm_neg] at hzlow
  have hzr := (combesThomas_nrm_transp_le (Rc := R) (by omega) (by omega) x 0 r).trans hres
  have hzb : combesThomas_nrm z ≤ 8 / τ ^ 2 * Real.exp (-(τ * R / 16)) := by
    have h2 : combesThomas_nrm z ≤ (8 / τ * Real.exp (-(τ * R / 16))) / τ := by
      rw [le_div_iff₀ hτ]; linarith
    refine h2.trans (le_of_eq ?_)
    field_simp
  -- the entry at the centre
  have hzx : z x = gl x - gN 0 := by
    have h0 : (0 : ℤ × ℤ) ∈ combesThomas_box (R + 1) := by
      rw [combesThomas_mem_box]; simp only [Prod.fst_zero, Prod.snd_zero]; omega
    have h1 := combesThomas_transp_emb (Rc := R) (by omega) x (0 : Site N) h h0
    rw [combesThomas_emb_zero, combesThomas_emb_zero] at h1
    rw [hz, Pi.sub_apply, h1, hh]
    simp [torusDist, cyclicDist]
  have hent : ‖z x‖ ≤ combesThomas_nrm z := by
    refine le_of_sq_le_sq ?_ (combesThomas_nrm_nonneg _)
    rw [combesThomas_nrm_sq]
    exact Finset.single_le_sum (f := fun y => ‖z y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)
  have him : poissonDiag M E τ ω x - poissonDiag M E τ ω' 0 = (z x).im := by
    rw [hzx, Complex.sub_im]
    rfl
  rw [him]
  exact ((Complex.abs_im_le_norm _).trans hent).trans hzb

/-- §48.1 [win:mass]: the diagonal at height `τ` on the host and on the periodic square at the
same site differ by at most `CNτ⁻²e^{-cτN}`, for every sample. -/
theorem hostTransfer_le : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (N l : ℕ) [NeZero N] [NeZero l], 4 ≤ N → N ≤ l →
    ∀ (M E τ : ℝ) (ω : Site l → ℝ) (x : Site l), 0 < τ → τ ≤ 1 →
      |poissonDiag M E τ ω x -
          poissonDiag M E τ (ω ∘ restriction_site (L := N) x) 0| ≤
        C * N / τ ^ 2 * Real.exp (-c * τ * N) := by
  refine ⟨2, 1 / 32, by norm_num, by norm_num, ?_⟩
  intro N l _ _ hN hNl M E τ ω x hτ hτ1
  have hτ2 : 0 < τ ^ 2 := by positivity
  rcases hN.eq_or_lt with rfl | hN5
  · have h1 := hostTransfer_diag_mem M E hτ ω x
    have h2 := hostTransfer_diag_mem M E hτ (ω ∘ restriction_site (L := 4) x) 0
    have h3 : |poissonDiag M E τ ω x -
        poissonDiag M E τ (ω ∘ restriction_site (L := 4) x) 0| ≤ 1 / τ := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine h3.trans ?_
    have he : 7 / 8 ≤ Real.exp (-(1 / 32) * τ * ((4 : ℕ) : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 32) * τ * ((4 : ℕ) : ℝ))
      push_cast at this ⊢
      linarith
    calc 1 / τ = τ / τ ^ 2 := by field_simp
      _ ≤ 7 / τ ^ 2 := by gcongr; linarith
      _ = 2 * ((4 : ℕ) : ℝ) / τ ^ 2 * (7 / 8) := by push_cast; ring
      _ ≤ _ := by gcongr
  · obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, 2 * R + 5 ≤ N ∧ N ≤ 2 * R + 6 :=
      ⟨(N - 5) / 2, by omega, by omega⟩
    refine (hostTransfer_window R hR1 hNl M E hτ hτ1 ω x).trans ?_
    have hR : (N : ℝ) ≤ 2 * R + 6 := by exact_mod_cast hR2
    have hN5' : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have he : Real.exp (3 / 16) ≤ 5 / 4 := by
      have h := Real.add_one_le_exp (-(3 / 16) : ℝ)
      rw [Real.exp_neg] at h
      have hp := Real.exp_pos (3 / 16)
      have h' := mul_le_mul_of_nonneg_right h hp.le
      rw [inv_mul_cancel₀ hp.ne'] at h'
      linarith
    have hexp : Real.exp (-(τ * R / 16)) ≤
        Real.exp (3 / 16) * Real.exp (-(1 / 32) * τ * N) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hR hτ.le]
    calc 8 / τ ^ 2 * Real.exp (-(τ * R / 16))
        ≤ 8 / τ ^ 2 * (5 / 4 * Real.exp (-(1 / 32) * τ * N)) := by
          gcongr
          exact hexp.trans (by gcongr)
      _ = 2 * 5 / τ ^ 2 * Real.exp (-(1 / 32) * τ * N) := by ring
      _ ≤ 2 * N / τ ^ 2 * Real.exp (-(1 / 32) * τ * N) := by gcongr

end Anderson2D
