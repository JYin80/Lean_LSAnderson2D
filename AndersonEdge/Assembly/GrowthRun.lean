module

public import AndersonEdge.Assembly.GrowthFam
public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Jump.Kernel
public import AndersonEdge.Lower.DiagonalForm
public import AndersonEdge.Native.Event

/-!
# The realizations of the path for Lemma 26

§§38.1 to 38.3 [sub:growth-1] on the path of §43 [sec:joint]: (34.4) [eq:L17] at every node of a
leg,
the changes at `i` and at the returns, and the realizations of Lemma 26 [lem:volume] for a tested
component.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.TwoGauss AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- At a positive root the field is the diagonal of the kernel, and its imaginary part is
positive. -/
theorem state_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H0 E γ) :
    (∀ x, (stateData' H0 E γ p).ν x = (stateData' H0 E γ p).G x x) ∧
      ∀ x, 0 < (stateData' H0 E γ p).y x := by
  classical
  obtain ⟨q, hq⟩ := (show ∃ ν q, IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν from
    h).choose_spec
  have e : rootField' H0 E γ p =
      (show ∃ ν q, IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν from h).choose := by
    unfold rootField'; rw [dite_eq_left h]
  rw [← e] at hq
  exact ⟨fun x => hq.1.2.1 x, fun x => hq.1.2.2 x⟩

section Node

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The operator of a stage: hopping, the signed layers, and the diagonal of the outstanding tiles
before or after the change at `i`. -/
theorem op_layers {κ : ℝ} (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (hR : Q.Resid H κ) (m : ℕ) (ω : GridSpace (Site l) n Ωs) : ∃ (nl : ℕ) (cg : Fin nl → CellGrid l)
      (Bl : Fin nl → Matrix (Site l) (Site l) ℂ), SignedLayers H.h (H.u ^ κ) cg Bl ∧
      Q.op K H m ω = Anderson2D.hopping l - ((∑ j, Bl j) + diagonal fun x =>
        ((∑ a ∈ Q.left K H ω m, if min m 1 = 0 then Q.e ω a x else Q.Pe ω a x : ℝ) : ℂ)) := by
  obtain ⟨nl, cg, Bl, h1, h2⟩ := hR.layers ω (Q.left K H ω m)
  refine ⟨nl, cg, Bl, h1, ?_⟩
  unfold AsmPath.op tileOp
  rw [← h2]
  refine congrArg _ ?_
  unfold AsmPath.R
  rw [Finset.sum_add_distrib]
  refine congrArg _ ?_
  ext x z
  rw [Matrix.sum_apply]
  by_cases hxz : x = z
  · subst hxz
    by_cases hm : m = 0 <;> simp [hm]
  · simp [Matrix.diagonal_apply_ne _ hxz]

/-- **(34.4) [eq:L17] at every node of the path**: on the native event a state with a root and with
entries at most `e^{C₁(1+s)}` satisfies the initial estimate of the sources, at every time
`s ≥ 60 log u`. The constant depends on the powers of the path and on `C₁` only. -/
theorem path_kernel (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ κ' CG u₀ : ℝ, 3 ≤ κ' ∧ 1 ≤ CG ∧
    ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs), u₀ ≤ H.u → Q.Resid H κ →
      RestartScale l H.u H.h (4 - H.d) →
      ∀ ω ∈ (natEvent Q.g (1 / H.u) H.h κ' H.u Q.n₀ : Set (GridSpace (Site l) n Ωs)),
      ∀ (m j : ℕ), Q.n₀ ≤ j → j ≤ n → 60 * Real.log H.u ≤ physTime Q.g H.h j →
      nodePt Q.g H.u Q.n₀ j ω ∈ rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) →
      let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) j ω
      (∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (C₁ * (1 + physTime Q.g H.h j))) →
        KernelStart d CG (physTime Q.g H.h j) (-(2 * Real.log H.h)) := by
  obtain ⟨κ₁, u₁, hκ₁, hrule⟩ := rule_potForm κ hκ
  obtain ⟨C, hC0, hform⟩ := localSq_formSmall
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = max (κ + 1) (max κ₁ 3) := ⟨_, rfl⟩
  have h1 : κ + 1 ≤ κ' := hκ' ▸ le_max_left _ _
  have h2 : κ₁ ≤ κ' := hκ' ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 3 ≤ κ' := hκ' ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨CG, hCG, hobs⟩ := obs_kernel κ' C₁ (by linarith) hC
  refine ⟨κ', CG, max (max u₁ 2) (36 * C), h3, hCG, fun H K l kt n _ _ Ωs _ Q hu hR hs ω hω m j hj
    hjn
    hlate hroot => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨g₁, g₂⟩, g₃⟩ := hu
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hh := hs.mesh
  have hpow : ∀ a ≤ κ', H.u ^ a * H.h ^ 2 ≤ H.u ^ κ' * H.h ^ 2 := fun a ha =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu1 ha) (sq_nonneg _)
  have hmono : ∀ {a b : ℝ} {Z : Site l → ℝ}, a ≤ b → PotForm a Z → PotForm b Z := fun hab hZ =>
    (potForm_rules hab (ε := 0) (by norm_num)).1 _ hZ
  obtain ⟨nl, cg, Bl, hlay, hop⟩ := op_layers Q K H hR m ω
  -- the diagonal of the tiles
  have hdiag : PotForm (H.u ^ κ' * H.h ^ 2) fun x =>
      -(∑ a ∈ Q.left K H ω m, if min m 1 = 0 then Q.e ω a x else Q.Pe ω a x) := by
    by_cases hm : min m 1 = 0
    · simp only [hm, ite_true]
      have hsq := localSq_of_diag hh hs.side (Real.rpow_nonneg hu0.le κ)
        (hR.localSq ω (Q.left K H ω m))
      obtain ⟨p, hp⟩ : ∃ p, p = H.u ^ κ := ⟨_, rfl⟩
      have hp1 : 1 ≤ p := by rw [hp]; exact Real.one_le_rpow hu1 hκ
      rw [← hp] at hsq
      have h4 := hform l H.h (3 * √p) (1 / 4) hh.1 hh.2 (by linarith [hs.side])
        (by nlinarith [Real.one_le_sqrt.2 hp1]) (by norm_num) (by norm_num) _ hsq
      have h5 := (formSmall_rules h4 h4).2.1 (fun x => -(∑ a ∈ Q.left K H ω m, Q.e ω a x))
        fun x => (abs_neg _).le
      refine hmono ?_ ((formSmall_rules h5 h5).2.2 le_rfl)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hpow (κ + 1) h1)
      rw [Real.rpow_add hu0, Real.rpow_one, ← hp, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left g₃ (by linarith : (0 : ℝ) ≤ p)]
    · simp only [hm, ite_false]
      exact hmono (hpow _ h2) (hrule H.u g₁ l H.h (4 - H.d) _ _ hs
        (hR.localSq ω (Q.left K H ω m)) (hR.jump ω (Q.left K H ω m)))
  have hlay' : SignedLayers H.h (H.u ^ κ') cg Bl := by
    have hle : H.u ^ κ ≤ H.u ^ κ' := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    exact ⟨hlay.one_le.trans hle, hlay.layers.trans hle, hlay.real, hlay.block,
      fun j => opNormLe_mono (hlay.norm j) (mul_nonneg (by linarith [hlay.one_le]) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),
      fun j I => (hlay.rank j I).trans hle, fun j x y h => (hlay.range j x y h).trans hle,
      fun j x m h1 h2 h3 => (hlay.meet j x m h1 h2 h3).trans hle⟩
  have hclock : gridTime Q.g j = physTime Q.g H.h j + -(2 * Real.log H.h) := by
    unfold physTime; ring
  have hfin := hobs l H.u H.h (4 - H.d) (physTime Q.g H.h j) (nodePt Q.g H.u Q.n₀ j ω).1
    (fun x => ∑ a ∈ Q.left K H ω m, if min m 1 = 0 then Q.e ω a x else Q.Pe ω a x) nl cg Bl
    (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) j ω) g₂ hs hlate (hω j hj hjn).full hdiag hlay'
  dsimp only at hfin
  rw [← hop, ← hclock] at hfin
  exact hfin hroot rfl

end Node

/-- The weight of (35.7) [eq:I8] is at most one. -/
theorem jumpW_le_one {l : ℕ} [NeZero l] {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (m : ℕ) (x y : Site l) :
    jumpW ℓ m x y ≤ 1 := by
  unfold jumpW
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by
    have : 0 ≤ (AndersonEdge.torusDist x y : ℝ) / ℓ := by positivity
    linarith))

/-- The two sites of a pair of states with (35.5) [eq:I5]: `log y` and the entry change by at most
one. -/
theorem pair_sites (C : ℝ) (hC : 0 ≤ C) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l : ℕ) [NeZero l] (m : ℕ) (u : ℝ)
    (d d' : RespData l), u₀ ≤ u → JumpPair m (jumpLog C u) (Real.exp (-(listCost u / 32))) d d' →
    (∀ a, 0 < d'.y a) → ∀ x z, |Real.log (d'.y x) - Real.log (d.y x)| ≤ 1 ∧
      ‖d'.G x z - d.G x z‖ ≤ 1 := by
  -- `C(1 + √i + log u) + 1 ≤ L/32`
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → jumpLog C u + 1 ≤ listCost u / 32 := by
    have hL : Filter.Tendsto (fun u : ℝ => listCost u) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by unfold fineExp; norm_num)
    have h1 := (isLittleO_log_rpow_atTop (r := 2 * fineExp) (by unfold fineExp; norm_num)).bound
      (c := 1 / (128 * (C + 1))) (by positivity)
    have h2 := (tendsto_rpow_atTop (y := fineExp / 2)
      (by unfold fineExp; norm_num)).eventually_ge_atTop (128 * (C + 1))
    have h3 := hL.eventually_ge_atTop (128 * (C + 1))
    refine Filter.eventually_atTop.1 ?_
    filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 1] with u h1 h2 h3 h4
    have h0 : 0 < u := by linarith
    have e : √(insertTime u) = u ^ (3 * fineExp / 2) := by
      unfold insertTime
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le]
      ring_nf
    have hL0 : 0 ≤ listCost u := Real.rpow_nonneg h0.le _
    rw [Real.norm_of_nonneg (Real.log_nonneg h4), Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
      at h1
    change _ ≤ 1 / (128 * (C + 1)) * listCost u at h1
    have h2 : √(insertTime u) ≤ 1 / (128 * (C + 1)) * listCost u := by
      have e' : listCost u = u ^ (fineExp / 2) * √(insertTime u) := by
        rw [e, ← Real.rpow_add h0]
        unfold listCost
        ring_nf
      rw [e', ← mul_assoc]
      refine le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      exact h2
    have h5 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / (128 * (C + 1)) * listCost u → C * t ≤ listCost u / 128 := by
      intro t ht h
      have h6 : (C + 1) * t ≤ listCost u / 128 := by
        calc (C + 1) * t ≤ (C + 1) * (1 / (128 * (C + 1)) * listCost u) := by gcongr
          _ = _ := by field_simp
      nlinarith
    have h6 := h5 _ (Real.log_nonneg h4) h1
    have h7 := h5 _ (Real.sqrt_nonneg _) h2
    unfold jumpLog
    nlinarith
  refine ⟨max u₀ 1, le_max_right _ _, fun l _ m u d d' hu h hy x z => ?_⟩
  have h1 := hu₀ u ((le_max_left _ _).trans hu)
  have hℓ : 0 ≤ ellOf d := by linarith [h.var.2]
  have hnear : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ Real.exp (-(listCost u / 32)) := fun a b => by
    have h2 := h.near a b
    rw [Matrix.sub_apply] at h2
    exact h2.trans (mul_le_of_le_one_right (Real.exp_pos _).le (jumpW_le_one hℓ _ _ _))
  refine site_jump hy ?_ (by linarith [h.range.1]) (Real.exp_pos _).le (h.low x) ?_ (hnear x z)
  · rw [← Real.exp_add]
    calc Real.exp (jumpLog C u + -(listCost u / 32)) ≤ Real.exp (-1) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  · rw [(h.diag x).1, (h.diag x).2]
    exact hnear x x

end AndersonEdge
