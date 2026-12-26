module

public import AndersonEdge.Restoration.Tails
public import AndersonEdge.Response.Kernel
public import AndersonEdge.Response.Rank

/-!
# The guards of a leg and the kernel at a node

The guards of Lemma 25 [lem:rank] from the conclusions of a leg, with a constant of the logarithm
that reads the low data only, and the initial estimate (34.4) [eq:L17] at a node from the forms of
the operator.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The constant `K_V` of the masses for the output `O`, at least one. -/
def guardV (CV : ℝ) (O : LegOut) : ℝ := max 1 (CV * O.mhi)

/-- The constant `K_J` of the low moments for the output `O` of the leg from the stage `m`, at least
one, §43.1 [sub:joint-1]. -/
def guardJ (m : ℕ) (O : LegOut) : ℝ := max 1 (lowFloor m O)

/-- The number `C_V` serves the guards of Lemma 25 [lem:rank] on every leg: the conclusions of the
leg at a node give them with `C_e = C + 1`, where `C` is the constant of (34.1) [eq:L15], if the
deviation is small. The constant `C_D` of the deviations does not enter `C_e`. -/
def GuardConst (CV : ℝ) : Prop :=
  0 < CV ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (c : LegLow) (O : LegOut) (S : LegStop) (Ch CD eM ε N0 AF D : ℝ) (L : Leg l n Ωs)
    (ω : GridSpace (Site l) n Ωs) (j m : ℕ),
    L.Adm c ε N0 AF D → j ≤ L.nT → O.Holds → c.qin ≤ 1 / 16 → c.low = lowOrders (returnsLeft m) →
    0 ≤ CD → CD * √(L.p / L.uSize) ≤ 1 / 200 → RespGood c O S (1 / 8) Ch CD eM L ω j →
      RankGuard c S (guardV CV O) (guardJ m O) (O.C + 1) (60 + 2 * returnsLeft m) L ω j

/-- The guards of Lemma 25 [lem:rank] with a logarithm that reads the low data only. -/
theorem guard_const : ∃ CV : ℝ, GuardConst CV := by
  obtain ⟨CV, hCV, H⟩ := respGood_source
  refine ⟨CV, hCV, ?_⟩
  intro l _ n Ωs _ c O S Ch CD eM ε N0 AF D L ω j m hadm hj hO hq hlow hCD hsmall hG
  have h0 : 0 ∈ c.low := by rw [hlow]; simp [lowOrders]
  have hν : 60 + 2 * returnsLeft m ∈ c.low := by rw [hlow]; simp [lowOrders]
  obtain ⟨h1, h2⟩ := H l n Ωs c O S (1 / 8) Ch CD eM ε N0 AF D L ω j hadm hj hG _ hν h0
  have hJ : max (O.K 0) (O.K (60 + 2 * returnsLeft m)) ≤ guardJ m O :=
    (max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))).trans (le_max_right _ _)
  refine ⟨hG.node, fun a R hR => (h1 a R hR).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)),
    ⟨h2.1.trans hJ, h2.2.trans hJ⟩, (hG.gap hq rfl).1, fun x z => (hG.entry x z).trans ?_⟩
  have hu : 0 < L.uSize := one_div_pos.2 hadm.grid.1
  have hv0 : 0 ≤ L.el j := sub_nonneg.2
    (L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.le_add_right _ j))))
  have hvp : L.el j ≤ L.p := by
    refine le_trans (sub_le_sub_right ?_ _) hadm.len
    exact L.g.strictMono.monotone
      (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left hj _)))
  have hp := hadm.one_le_p
  have hb := hadm.bi_small.1
  have hC : 0 < O.C := hO.entry
  obtain ⟨E, hE⟩ : ∃ E, E = √(1 + L.el j) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (1 + L.el j) / √L.uSize := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ Real.sqrt_nonneg _
  have hF0 : 0 ≤ F := hF ▸ div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hs := Real.sqrt_nonneg (L.p / L.uSize)
  have h3 : √((1 + L.el j) * L.p / L.uSize) = E * √(L.p / L.uSize) := by
    rw [hE, mul_div_assoc, Real.sqrt_mul (by linarith)]
  have h4 : F ≤ E * (2 * √(L.p / L.uSize)) := by
    have h5 : E / √L.uSize ≤ 2 * √(L.p / L.uSize) := by
      have h6 : √(1 + L.el j) ≤ 2 * √L.p :=
        Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith⟩
      rw [hE, Real.sqrt_div (by linarith), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h6 (Real.sqrt_nonneg _)
    have h7 : F = E * (E / √L.uSize) := by
      rw [hF, hE, ← mul_div_assoc, Real.mul_self_sqrt (by linarith)]
    rw [h7]
    exact mul_le_mul_of_nonneg_left h5 hE0
  have h8 : CD * (√((1 + L.el j) * L.p / L.uSize) + F) ≤ E := by
    rw [h3]
    calc CD * (E * √(L.p / L.uSize) + F)
        ≤ CD * (E * √(L.p / L.uSize) + E * (2 * √(L.p / L.uSize))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) hCD
      _ = 3 * E * (CD * √(L.p / L.uSize)) := by ring
      _ ≤ 3 * E * (1 / 200) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ E := by linarith
  rw [← hF, ← hE]
  have h9 : 0 ≤ O.C * E := by positivity
  have h10 : 0 ≤ (O.C + 1) * F := by positivity
  linarith

/-- The guards at all nodes give a stop of the sources with the low constants, which is not reached
on the leg. -/
theorem good_stop {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF Dt : ℝ} {ν : ℕ} {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) (hS : S.Ok c.low) (hgp : L.gp = S.gp) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, SrcStop S KV KJ ν L τ ∧
      ∀ ω, (∀ i ≤ L.nT, RankGuard c S KV KJ Ce ν L ω i) →
        τ ω = L.nT ∧ ∀ j ≤ L.nT, (L.st ω j).1 = true := by
  refine ⟨L.srcTau c S KV KJ ν, L.srcTau_stop hS hL hgp _ _ _,
    fun ω h => ⟨le_antisymm (firstBad_le _ _ ω) ?_, fun j hj => (h j hj).node.alive⟩⟩
  by_contra h1
  rcases (firstBad_le_iff _ _ ω _).1 (le_refl (L.srcTau c S KV KJ ν ω)) with
    h2 | ⟨i, -, h2, h3⟩
  · exact h1 h2
  · have hi := h i h2
    exact h3 ⟨hi.node, hi.mass, hi.moments.1, hi.moments.2⟩

/-- The number `C_G` serves (34.4) [eq:L17] for every operator that is the hopping with two
polynomial changes, `FormChange` with the size `u^p`, at a positive root with the entries at most
`e^{18(1+r)}`. The two changes are kept apart: each of them may use a quarter of the form of
`4 − A`. -/
def KernelConst (p CG : ℝ) : Prop :=
  1 ≤ CG ∧ ∀ (l : ℕ) [NeZero l] (u h E r : ℝ) (H₀ Δ₁ Δ₂ : Matrix (Site l) (Site l) ℂ)
    (Z : Site l → ℝ), 2 ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r →
    respHam' H₀ Z = Anderson2D.hopping l + Δ₁ + Δ₂ →
    FormChange Δ₁ (u ^ p) (-(2 * Real.log h)) → FormChange Δ₂ (u ^ p) (-(2 * Real.log h)) →
    (Z, r - 2 * Real.log h) ∈ rootDomain' H₀ E (1 / u) →
    let d := stateData' H₀ E (1 / u) (Z, r - 2 * Real.log h)
    (∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (18 * (1 + r))) →
      KernelStart d CG r (-(2 * Real.log h))

/-- The form bound (22.3) [eq:G29] of a potential holds with a larger constant. -/
private lemma guard_potForm_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} {Z : Site l → ℝ} (h : κ ≤ κ')
    (hZ : PotForm κ Z) : PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- The norm of the sum of the signed parts of two changes, (42.2) [eq:L36]. -/
private lemma guard_opNorm_add {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (hA : OpNormLe A t) (hB : OpNormLe B t) (ht : 0 ≤ t) (h : 2 * t ≤ t') :
    OpNormLe (A + B) t' := by
  intro v
  have h1 : ∑ a, ‖((A + B) *ᵥ v) a‖ ^ 2 ≤
      2 * (∑ a, ‖(A *ᵥ v) a‖ ^ 2) + 2 * (∑ a, ‖(B *ᵥ v) a‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [add_mulVec, Pi.add_apply]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((A *ᵥ v) a) ((B *ᵥ v) a)) 2
    nlinarith [sq_nonneg (‖(A *ᵥ v) a‖ - ‖(B *ᵥ v) a‖)]
  have h3 : (2 * t) ^ 2 ≤ t' ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have h4 := mul_le_mul_of_nonneg_right h3
    (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖v a‖)
  linarith [hA v, hB v]

/-- A real diagonal is real symmetric. -/
private lemma guard_realSym_diag {l : ℕ} [NeZero l] (Z : Site l → ℝ) :
    RealSym (diagonal fun x => ((Z x : ℝ) : ℂ)) := by
  refine ⟨isHermitian_diagonal_of_self_adjoint _ ?_, fun x z => ?_⟩
  · exact funext fun x => Complex.conj_ofReal _
  · rw [diagonal_apply]
    split_ifs <;> simp

/-- Sums of real symmetric matrices are real symmetric. -/
private lemma guard_realSym_add {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

/-- Differences of real symmetric matrices are real symmetric. -/
private lemma guard_realSym_sub {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A - B) :=
  ⟨hA.1.sub hB.1, fun x z => by rw [Matrix.sub_apply, Complex.sub_im, hA.2, hB.2, sub_zero]⟩

/-- The bound of (34.4) [eq:L17] increases with its constant. -/
private lemma guard_bound_mono {A A' T s D : ℝ} (hA : A ≤ A') (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hD : 0 ≤ D) :
    Real.exp (A * T) * Real.exp (-(Real.exp (-(A * T)) * s * D)) ≤
      Real.exp (A' * T) * Real.exp (-(Real.exp (-(A' * T)) * s * D)) := by
  have h1 : A * T ≤ A' * T := mul_le_mul_of_nonneg_right hA hT
  refine mul_le_mul (Real.exp_le_exp.2 h1) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h1)) hs) hD

/-- (34.4) [eq:L17] at a node from the forms of the operator: the constant reads the power `p` only,
and every larger constant serves too. -/
theorem kernel_const (p : ℝ) (hp : 0 ≤ p) :
    ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG → KernelConst p CG := by
  obtain ⟨C, hC1, H⟩ := respKernel_pencil (p + 1) 18 (by linarith) (by norm_num)
  refine ⟨max C 18, fun CG hCG => ⟨hC1.trans ((le_max_left _ _).trans hCG), ?_⟩⟩
  have hCG1 : C ≤ CG := (le_max_left _ _).trans hCG
  have hCG2 : 18 ≤ CG := (le_max_right _ _).trans hCG
  intro l _ u h E r H₀ Δ₁ Δ₂ Z hu hR hr hH hf1 hf2 hmem d hcap
  have hd : d = stateData' H₀ E (1 / u) (Z, r - 2 * Real.log h) := rfl
  have hh0 := hR.mesh.1
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hr0 : 0 ≤ r := by
    have := Real.log_nonneg hu1
    linarith
  have hT : 0 ≤ 1 + r := by linarith
  have hsq : Real.exp (-(-(2 * Real.log h))) = h ^ 2 := by
    have h1 : -(-(2 * Real.log h)) = ((2 : ℕ) : ℝ) * Real.log h := by push_cast; ring
    rw [h1, Real.exp_natCast_mul, Real.exp_log hh0]
  have hinv : Real.exp (-(2 * Real.log h) / 2) = 1 / h := by
    have h1 : -(2 * Real.log h) / 2 = -Real.log h := by ring
    rw [h1, Real.exp_neg, Real.exp_log hh0, one_div]
  obtain ⟨Z₁, B₁, rfl, hZ₁, hB₁⟩ := hf1
  obtain ⟨Z₂, B₂, rfl, hZ₂, hB₂⟩ := hf2
  have hn₁ := hB₁.norm_le
  have hn₂ := hB₂.norm_le
  rw [hsq] at hZ₁ hZ₂ hn₁ hn₂
  -- the two changes in one pencil, with the power `p + 1`
  have hup : u ^ (p + 1) = u ^ p * u := Real.rpow_add_one hu0.ne' p
  have hup0 : 0 ≤ u ^ p := Real.rpow_nonneg hu0.le p
  have hle : u ^ p ≤ u ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hsc : u ^ p * h ^ 2 ≤ u ^ (p + 1) * h ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have h2sc : 2 * (u ^ p * h ^ 2) ≤ u ^ (p + 1) * h ^ 2 := by
    rw [hup, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_comm (u ^ p)]
    exact mul_le_mul_of_nonneg_right hu hup0
  have hnorm : OpNormLe (B₁ + B₂) (u ^ (p + 1) * h ^ 2) :=
    guard_opNorm_add hn₁ hn₂ (mul_nonneg hup0 (sq_nonneg _)) h2sc
  have hBs : RealSym (B₁ + B₂) := guard_realSym_add hB₁.real hB₂.real
  have hrange : ∀ x y, u ^ (p + 1) < h * Anderson2D.torusDist x y → (B₁ + B₂) x y = 0 := by
    intro x y hxy
    have h1 : u ^ p * Real.exp (-(2 * Real.log h) / 2) <
        (Anderson2D.torusDist x y : ℝ) := by
      rw [hinv, mul_one_div, div_lt_iff₀ hh0, mul_comm (Anderson2D.torusDist x y : ℝ)]
      exact hle.trans_lt hxy
    rw [Matrix.add_apply, hB₁.range_le x y h1, hB₂.range_le x y h1, add_zero]
  have hham : respHam' H₀ Z = respHam (fun a => Z₁ a + Z₂ a) + (B₁ + B₂) := by
    have h1 : (diagonal fun x => ((Z₁ x + Z₂ x : ℝ) : ℂ)) =
        (diagonal fun x => ((Z₁ x : ℝ) : ℂ)) + diagonal fun x => ((Z₂ x : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, diagonal_add]
    rw [hH]
    unfold respHam
    rw [h1]
    abel
  have hH0 : RealSym H₀ := by
    have h1 : RealSym (respHam' H₀ Z) := by
      rw [hham]
      exact guard_realSym_add
        (guard_realSym_add Anderson2D.Probe.realSym_hopping (guard_realSym_diag _)) hBs
    have h2 := guard_realSym_sub h1 (guard_realSym_diag Z)
    have h3 : (respHam' H₀ Z - diagonal fun x => ((Z x : ℝ) : ℂ)) = H₀ := by
      unfold respHam'
      exact add_sub_cancel_right _ _
    rwa [h3] at h2
  have hβ : remVar (1 / u) (r - 2 * Real.log h) = h ^ 2 * Real.exp (-r) / u := by
    have h1 : Real.exp (-(r - 2 * Real.log h)) = Real.exp (-r) * h ^ 2 := by
      have h2 : -(r - 2 * Real.log h) = -r + ((2 : ℕ) : ℝ) * Real.log h := by push_cast; ring
      rw [h2, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hh0]
    unfold remVar
    rw [h1]; ring
  have hroot : IsPositiveRoot (respHam' H₀ Z) E (remVar (1 / u) (r - 2 * Real.log h)) d.ν := by
    obtain ⟨ν, q, hν⟩ := hmem
    have h1 := (rootField_eq' (p := (Z, r - 2 * Real.log h)) hH0 hν (one_div_pos.2 hu0)).2
    have h2 : d.ν = ν := by
      rw [hd]
      exact h1
    rw [h2]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam (fun a => Z₁ a + Z₂ a) + (B₁ + B₂)) E
      (h ^ 2 * Real.exp (-r) / u) d.ν)⁻¹ := by
    rw [hd]
    simp only [stateData', stateG', hham, hβ]
  have hy : ∀ x, 0 < d.y x := fun x => hroot.2.2 x
  have hν : ∀ x, ‖d.ν x‖ ≤ Real.exp (18 * (1 + r)) := fun x => by
    linarith [hcap x, (one_div_pos.2 (hy x)).le]
  have hre : ∀ x, |(d.ν x).re| ≤ Real.exp (18 * (1 + r)) := fun x =>
    (Complex.abs_re_le_norm _).trans (hν x)
  have him : ∀ x, Real.exp (-(18 * (1 + r))) ≤ (d.ν x).im := fun x => by
    have h1 : 1 / d.y x ≤ Real.exp (18 * (1 + r)) := by
      linarith [hcap x, norm_nonneg (d.ν x)]
    have h2 := (div_le_iff₀ (hy x)).1 h1
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact h2
  have hker := H l u h E r _ Z₁ Z₂ _ d.ν hu hR hr rfl (guard_potForm_mono hsc hZ₁)
    (guard_potForm_mono hsc hZ₂) hBs hnorm hrange hre him
  rw [← hG] at hker
  have hexpX : Real.exp (-(-(2 * Real.log h)) / 2) = h := by
    have h1 : -(-(2 * Real.log h)) / 2 = Real.log h := by ring
    rw [h1, Real.exp_log hh0]
  refine ⟨fun x z => ?_, fun x => ⟨hy x, ?_⟩⟩
  · rw [hexpX]
    exact (hker x z).trans (guard_bound_mono hCG1 hT hh0.le (Nat.cast_nonneg _))
  · exact (Complex.im_le_norm _).trans ((hν x).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCG2 hT)))

end AndersonEdge
