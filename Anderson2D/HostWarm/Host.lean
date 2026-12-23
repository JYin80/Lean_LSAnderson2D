module

public import Anderson2D.Assign.Frame
public import Anderson2D.Host.Entrance
public import Anderson2D.Free.Central
public import Anderson2D.HostWarm.HostPoint

/-!
# The reference host

The host and its primary matrices meet the premises of Lemma 13 [as:entrance], §27.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-! ### The matrix after the last join -/

section RefMat

variable {l : ℕ} [NeZero l]

/-- The matrix after the last join is real symmetric. -/
private lemma host_ref_realSym (Yo : ℝ) (F : Fr n) (c : StageCorr' l Ω κ) (ω : Ω)
    (G : Fin n → Site l → ℝ) : RealSym (refMat Yo F c ω G) := by
  have h : RealSym (respHam' (stageBase' F.m.im c ω (F.N + 1))
      (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G))) :=
    passDiagCaps_realSym (TwRowNode_realSym _ _ (stageCorrE'_isSymm c) ω _) _
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · have h1 := h.1.apply x z
    simp only [refMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      star_mul', star_sub, h1, eq_comm (a := z) (b := x)]
    split_ifs <;> simp
  · have h1 := h.2 x z
    simp only [refMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      Complex.im_ofReal_mul, Complex.sub_im, h1]
    split_ifs <;> simp

end RefMat

/-! ### Functions of matrices that agree on a block -/

section Block

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- An intertwining relation of two real symmetric matrices passes to every function of them. -/
private lemma host_cfc_intertwine {A : Matrix ι ι ℝ} {A' : Matrix ι' ι' ℝ} {J : Matrix ι' ι ℝ}
    (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A') (h : A' * J = J * A) (f : ℝ → ℝ) :
    cfc f A' * J = J * cfc f A := by
  classical
  have hfin : (spectrum ℝ A ∪ spectrum ℝ A').Finite :=
    (Matrix.finite_real_spectrum (A := A)).union (Matrix.finite_real_spectrum (A := A'))
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t ∈ spectrum ℝ A ∪ spectrum ℝ A', p.eval t = f t :=
    ⟨Lagrange.interpolate hfin.toFinset id f, fun t ht =>
      Lagrange.eval_interpolate_at_node (s := hfin.toFinset) (v := id) f
        (Set.injOn_id _) (hfin.mem_toFinset.2 ht)⟩
  have e : cfc f A = Polynomial.aeval A p := by
    rw [← cfc_polynomial p A hA]
    exact cfc_congr fun t ht => (hp t (Or.inl ht)).symm
  have e' : cfc f A' = Polynomial.aeval A' p := by
    rw [← cfc_polynomial p A' hA']
    exact cfc_congr fun t ht => (hp t (Or.inr ht)).symm
  have hpow : ∀ m : ℕ, A' ^ m * J = J * A ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  rw [e, e', Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow]

/-- A function of a real matrix is symmetric. -/
private lemma host_cfc_symm (f : ℝ → ℝ) (A : Matrix ι ι ℝ) (x z : ι) :
    cfc f A x z = cfc f A z x := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  have h1 := congrFun (congrFun h.star_eq z) x
  rwa [star_apply, star_trivial] at h1

/-- A function with `f(0) = 0` of a matrix with support in `s × s` has support in `s × s`. -/
private lemma host_cfc_supp {A : Matrix ι ι ℝ} {s : ι → Prop} (hs : ∀ x z, ¬ s z → A x z = 0)
    {f : ℝ → ℝ} (hf : f 0 = 0) (x z : ι) (hz : ¬ s z) : cfc f A x z = 0 := by
  classical
  by_cases hA : IsSelfAdjoint A
  · have h0 : A * diagonal (fun u => if s u then (0 : ℝ) else 1) =
        diagonal (fun u => if s u then (0 : ℝ) else 1) * (0 : Matrix ι ι ℝ) := by
      ext a b
      rw [mul_diagonal, Matrix.mul_zero, Matrix.zero_apply]
      split_ifs with h
      · rw [mul_zero]
      · rw [hs a b h, zero_mul]
    have h1 := congrFun (congrFun (host_cfc_intertwine (.zero _) hA h0 f) x) z
    rw [cfc_apply_zero, hf, map_zero, Matrix.mul_zero, mul_diagonal, ite_eq_right hz, mul_one,
      Matrix.zero_apply] at h1
    exact h1
  · rw [cfc_apply_of_not_predicate A hA, Matrix.zero_apply]

/-- The installation in a metric with support in `s × s` has support in `s × s`. -/
private lemma host_install_supp {A Φ : Matrix ι ι ℝ} {s : ι → Prop}
    (hs : ∀ x z, ¬ s z → A x z = 0) (x z : ι) (h : ¬ (s x ∧ s z)) : install A Φ x z = 0 := by
  have hf : (fun t : ℝ => (Real.sqrt t)⁻¹) 0 = 0 := by simp
  unfold install
  by_cases hz : s z
  · have hx : ¬ s x := fun hx => h ⟨hx, hz⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [host_cfc_symm, host_cfc_supp hs hf u x hx, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [host_cfc_supp hs hf u z hz, mul_zero]

/-- Installations agree on a block: `e` carries `s` injectively onto the support of the metric
`A'`, and the metrics and the blocks agree on `s` through `e`. -/
private lemma host_install_eq {A Φ : Matrix ι ι ℝ} {A' Φ' : Matrix ι' ι' ℝ} {s : ι → Prop}
    {e : ι → ι'} (hinj : ∀ x z, s x → s z → e x = e z → x = z)
    (hs : ∀ x z, ¬ (s x ∧ s z) → A x z = 0)
    (hs' : ∀ y y', (¬ ((∃ x, s x ∧ e x = y) ∧ ∃ x, s x ∧ e x = y')) → A' y y' = 0)
    (hA : ∀ x z, s x → s z → A' (e x) (e z) = A x z)
    (hΦ : ∀ x z, s x → s z → Φ' (e x) (e z) = Φ x z) (x z : ι) (hx : s x) (hz : s z) :
    install A' Φ' (e x) (e z) = install A Φ x z := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Matrix ι' ι ℝ, J = of fun y x => if s x ∧ y = e x then 1 else 0 :=
    ⟨_, rfl⟩
  have hMJ : ∀ (M : Matrix ι' ι' ℝ) y u, (M * J) y u = if s u then M y (e u) else 0 := by
    intro M y u
    rw [hJ, Matrix.mul_apply]
    by_cases hu : s u
    · simp [hu]
    · simp [hu]
  have hJM : ∀ (M : Matrix ι' ι ℝ) u y, (Jᵀ * M) u y = if s u then M (e u) y else 0 := by
    intro M u y
    rw [hJ, Matrix.mul_apply]
    by_cases hu : s u
    · simp [hu]
    · simp [hu]
  have hsym : IsSelfAdjoint A ↔ IsSelfAdjoint A' := by
    have hiff : ∀ {ι₀ : Type _} (M : Matrix ι₀ ι₀ ℝ), IsSelfAdjoint M ↔ ∀ a b, M a b = M b a := by
      intro ι₀ M
      rw [isSelfAdjoint_iff, ← Matrix.ext_iff]
      simp only [star_apply, star_trivial]
      exact ⟨fun h a b => (h a b).symm, fun h a b => h b a⟩
    have hiff' : ∀ (M : Matrix ι' ι' ℝ), IsSelfAdjoint M ↔ ∀ a b, M a b = M b a := by
      intro M
      rw [isSelfAdjoint_iff, ← Matrix.ext_iff]
      simp only [star_apply, star_trivial]
      exact ⟨fun h a b => (h a b).symm, fun h a b => h b a⟩
    rw [hiff, hiff']
    constructor
    · intro h y y'
      by_cases hy : (∃ x, s x ∧ e x = y) ∧ ∃ x, s x ∧ e x = y'
      · obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩ := hy
        rw [hA u v hu hv, hA v u hv hu, h]
      · rw [hs' y y' hy, hs' y' y fun h' => hy ⟨h'.2, h'.1⟩]
    · intro h u v
      by_cases hu : s u ∧ s v
      · rw [← hA u v hu.1 hu.2, ← hA v u hu.2 hu.1, h]
      · rw [hs u v hu, hs v u fun h' => hu ⟨h'.2, h'.1⟩]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => (Real.sqrt t)⁻¹ := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by simp [hf]
  by_cases hsa : IsSelfAdjoint A
  · have hAJ : A' * J = J * A := by
      ext y u
      rw [hMJ, hJ, Matrix.mul_apply]
      by_cases hu : s u
      · rw [ite_eq_left hu]
        by_cases hy : ∃ v, s v ∧ e v = y
        · obtain ⟨v, hv, rfl⟩ := hy
          rw [hA v u hv hu, Finset.sum_eq_single v]
          · simp [hv]
          · intro b _ hb
            have : ¬ (s b ∧ e v = e b) := fun h => hb (hinj v b hv h.1 h.2).symm
            simp [this]
          · simp
        · rw [hs' y (e u) fun h => hy h.1]
          refine (Finset.sum_eq_zero fun v _ => ?_).symm
          have : ¬ (s v ∧ y = e v) := fun h => hy ⟨v, h.1, h.2.symm⟩
          simp [this]
      · rw [ite_eq_right hu]
        exact (Finset.sum_eq_zero fun v _ => by rw [hs v u fun h => hu h.2, mul_zero]).symm
    have h1 := host_cfc_intertwine hsa (hsym.1 hsa) hAJ f
    have h2 : Jᵀ * cfc f A' = cfc f A * Jᵀ := by
      have h3 := congrArg Matrix.transpose h1
      have t1 : (cfc f A')ᵀ = cfc f A' := by ext a b; exact host_cfc_symm f A' b a
      have t2 : (cfc f A)ᵀ = cfc f A := by ext a b; exact host_cfc_symm f A b a
      rwa [transpose_mul, transpose_mul, t1, t2] at h3
    have h4 : Jᵀ * (install A' Φ' * J) = cfc f A * (Jᵀ * (Φ' * J)) * cfc f A := by
      unfold install
      rw [← hf]
      calc Jᵀ * (cfc f A' * Φ' * cfc f A' * J) = (Jᵀ * cfc f A') * Φ' * (cfc f A' * J) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h2, h1]
            simp only [Matrix.mul_assoc]
    have h5 := congrFun (congrFun h4 x) z
    rw [hJM, ite_eq_left hx, hMJ, ite_eq_left hz] at h5
    rw [h5]
    unfold install
    rw [← hf]
    simp only [Matrix.mul_apply (M := cfc f A * _), Matrix.mul_apply (M := cfc f A)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : s b
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : s a
      · rw [hJM, ite_eq_left ha, hMJ, ite_eq_left hb, hΦ a b ha hb]
      · rw [host_cfc_supp (fun u v hv => hs u v fun h => hv h.2) hf0 x a ha, zero_mul, zero_mul]
    · rw [host_cfc_symm, host_cfc_supp (fun u v hv => hs u v fun h => hv h.2) hf0 z b hb,
        mul_zero, mul_zero]
  · unfold install
    rw [← hf, cfc_apply_of_not_predicate A hsa,
      cfc_apply_of_not_predicate A' fun h => hsa (hsym.2 h)]
    simp

end Block

/-! ### The windows -/

section Window

open Anderson2D.Host

/-- The tile starts increase with the tile index. -/
private lemma host_start_mono {L k : ℕ} (hk : 0 < k) {i j : ℤ} (h : i ≤ j) :
    tileStart L k i ≤ tileStart L k j :=
  Int.ediv_le_ediv (by exact_mod_cast hk) (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))

/-- The tile starts are periodic up to the shift `L`. -/
private lemma host_start_period {L k : ℕ} (hk : 0 < k) (j m : ℤ) :
    tileStart L k (j + m * k) = tileStart L k j + m * L := by
  unfold tileStart
  rw [add_mul, mul_right_comm, Int.add_mul_ediv_right _ _ (by omega : (k : ℤ) ≠ 0)]

/-- A window of an axis is a union of tiles. -/
private lemma host_axis_tile {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (hkL : k ≤ L) (i : ℕ)
    {t t' : ZMod L} (h : tileOf L k t = tileOf L k t')
    (ht : (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i) :
    (t' - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i := by
  have hk0 : 0 < k := by omega
  have hT : 1 ≤ tileLen L k := Nat.div_pos hkL hk0
  obtain ⟨-, a1, a2⟩ := tileOf_spec (L := L) (by omega : 1 ≤ k) t
  obtain ⟨-, b1, b2⟩ := tileOf_spec (L := L) (by omega : 1 ≤ k) t'
  rw [← h] at b1 b2
  obtain ⟨-, -, w3⟩ := winLen_bounds (L := L) hk i
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = tileStart L k ((i : ℤ) - 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (tileOf L k t : ℤ) := ⟨_, rfl⟩
  rw [← hb] at a1 a2 b1 b2
  rw [← hS] at ht ⊢
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (t - (S : ZMod L)).val := ⟨_, rfl⟩
  rw [← hv] at ht
  have hdvd : (L : ℤ) ∣ S + v - t.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  obtain ⟨m, hm⟩ := hdvd
  have hm' : S + v = t.val + m * L := by linarith [mul_comm (L : ℤ) m]
  have p1 := host_start_period (L := L) hk0 b m
  have p2 := host_start_period (L := L) hk0 (b + 1) m
  have hwin : (winLen L k i : ℤ) = tileStart L k ((i : ℤ) + 2) - S := by
    have h1 := host_start_mono (L := L) hk0 (show (i : ℤ) - 1 ≤ i + 2 by omega)
    unfold winLen
    omega
  have hlo : (i : ℤ) - 1 ≤ b + m * k := by
    by_contra hc
    have h1 := host_start_mono (L := L) hk0 (show b + 1 + m * k ≤ (i : ℤ) - 1 by omega)
    omega
  have hhi : b + 1 + m * k ≤ (i : ℤ) + 2 := by
    by_contra hc
    have h1 := host_start_mono (L := L) hk0 (show (i : ℤ) + 2 ≤ b + m * k by omega)
    omega
  have h1 := host_start_mono (L := L) hk0 hlo
  have h2 := host_start_mono (L := L) hk0 hhi
  have e : t' - (S : ZMod L) = ((t'.val + m * L - S : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
    ring
  have h3 : ((t' - (S : ZMod L)).val : ℤ) = t'.val + m * L - S := by
    rw [e, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- A window is a union of tiles. -/
private lemma host_win_tile {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (hkL : k ≤ L) (a : ℕ × ℕ)
    {x z : Site L} (h1 : tileOf L k x.1 = tileOf L k z.1) (h2 : tileOf L k x.2 = tileOf L k z.2)
    (hx : inWindow L k a x) : inWindow L k a z :=
  ⟨host_axis_tile hk hkL _ h1 hx.1, host_axis_tile hk hkL _ h2 hx.2⟩

/-- On a window the axis map keeps equality and the unit step, when the tiles have at least two
sites. -/
private lemma host_axis_step {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k)
    (hT : 2 ≤ tileLen L k) (hnp : np = 6 * tileLen L k) (i : ℕ) {s t : ZMod L}
    (hs : (s - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i)
    (ht : (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i) :
    (axisEmb L k np i t = axisEmb L k np i s ↔ t = s) ∧
      (axisEmb L k np i t = axisEmb L k np i s + 1 ↔ t = s + 1) := by
  obtain ⟨w1, w2, w3⟩ := winLen_bounds (L := L) hk i
  obtain ⟨S, hS⟩ : ∃ S : ZMod L, S = (tileStart L k ((i : ℤ) - 1) : ZMod L) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (np - winLen L k i) / 2 := ⟨_, rfl⟩
  unfold axisEmb
  rw [← hS] at hs ht ⊢
  rw [← hp]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (s - S).val := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (t - S).val := ⟨_, rfl⟩
  have es : s = S + (u : ZMod L) := by rw [hu, ZMod.natCast_zmod_val]; ring
  have et : t = S + (v : ZMod L) := by rw [hv, ZMod.natCast_zmod_val]; ring
  rw [← hu] at hs
  rw [← hv] at ht
  rw [← hu, ← hv]
  have hcast : ∀ {N : ℕ} {a b : ℕ}, a < N → b < N → ((a : ZMod N) = (b : ZMod N) ↔ a = b) := by
    intro N a b ha hb
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  constructor
  · rw [hcast (by omega) (by omega), es, et, add_right_inj, hcast (by omega) (by omega)]
    omega
  · have e1 : (((u + p : ℕ) : ZMod np)) + 1 = ((u + p + 1 : ℕ) : ZMod np) := by push_cast; ring
    have e2 : S + (u : ZMod L) + 1 = S + ((u + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [e1, hcast (by omega) (by omega), es, et, e2, add_right_inj,
      hcast (by omega) (by omega)]
    omega

/-- The hopping matrices of the host and of a primary square agree on the window. -/
private lemma host_hopping_window {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k)
    (hT : 2 ≤ tileLen L k) (hnp : np = 6 * tileLen L k) (a : ℕ × ℕ) {x z : Site L}
    (hx : inWindow L k a x) (hz : inWindow L k a z) :
    hopping np (primEmb L k np a x) (primEmb L k np a z) = hopping L x z := by
  rw [host_hopping_apply, host_hopping_apply]
  simp only [primEmb, (host_axis_step hk hT hnp a.1 hx.1 hz.1).1,
    (host_axis_step hk hT hnp a.1 hx.1 hz.1).2, (host_axis_step hk hT hnp a.1 hz.1 hx.1).2,
    (host_axis_step hk hT hnp a.2 hx.2 hz.2).1, (host_axis_step hk hT hnp a.2 hx.2 hz.2).2,
    (host_axis_step hk hT hnp a.2 hz.2 hx.2).2]

end Window

/-! ### The host against its primary matrices -/

/-- The installed correction by entries: `0` between two cells, the installation of the cell on
one cell. -/
private lemma host_corr_apply {l : ℕ} [NeZero l] (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω)
    (x z : Site l) :
    (c.cell j x ≠ c.cell j z → stageCorrE' c j ω x z = 0) ∧
    (c.cell j x = c.cell j z → stageCorrE' c j ω x z =
      install (cellBlock (c.cell j) (c.cell j x) (c.V j ω (c.cell j x)))
        ((1 / 2 : ℝ) • (c.Φ j ω (c.cell j x) + (c.Φ j ω (c.cell j x))ᵀ)) x z) := by
  classical
  have h0 : ∀ q, ¬ (c.cell j x = q ∧ c.cell j z = q) →
      install (cellBlock (c.cell j) q (c.V j ω q))
        ((1 / 2 : ℝ) • (c.Φ j ω q + (c.Φ j ω q)ᵀ)) x z = 0 := fun q hq => by
    refine host_install_supp (s := fun u => c.cell j u = q) (fun u v hv => ?_) x z hq
    simp only [cellBlock, of_apply]
    exact ite_eq_right fun h => hv h.2
  constructor
  · intro h
    rw [stageCorrE', Matrix.sum_apply]
    exact Finset.sum_eq_zero fun q _ => h0 q fun hq => h (hq.1.trans hq.2.symm)
  · intro h
    rw [stageCorrE', Matrix.sum_apply]
    exact Finset.sum_eq_single_of_mem (c.cell j x)
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => h0 q fun h' => hq h'.1.symm

/-- The installed corrections of the host and of a primary square agree on the window. -/
private lemma host_corr_window (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k} {nat : Ω → Fin n → Site L → ℝ}
    {A : Asg L k np n Ω κ I} (hA : IsAsg F Hact mk la nat A) (ω : Ω) (j : ℕ) (a : Tl k)
    {x z : Site L} (hx : Host.inWindow L k (ix a) x) (hz : Host.inWindow L k (ix a) z) :
    stageCorrE' (A.cp a) j ω (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) =
      stageCorrE' A.c j ω x z := by
  obtain ⟨hc1, hc2', hc3'⟩ := hA.cells j
  have hc2 : ∀ u, Host.inWindow L k (ix a) u →
      (A.cp a).cell j (Host.primEmb L k np (ix a) u) = A.c.cell j u := hc2' a
  have hc3 : ∀ y, (∀ u, Host.inWindow L k (ix a) u → Host.primEmb L k np (ix a) u ≠ y) →
      ∀ u, (A.cp a).cell j y ≠ A.c.cell j u := hc3' a
  have ex := hc2 x hx
  have ez := hc2 z hz
  by_cases h : A.c.cell j x = A.c.cell j z
  · rw [(host_corr_apply A.c j ω x z).2 h, (host_corr_apply (A.cp a) j ω _ _).2
      (by rw [ex, ez, h]), ex]
    obtain ⟨q, hq⟩ : ∃ q, q = A.c.cell j x := ⟨_, rfl⟩
    have hwin : ∀ u, A.c.cell j u = q → Host.inWindow L k (ix a) u := by
      intro u hu
      have h1 := hc1 x u (by rw [hu, hq])
        (⟨Host.tileOf L k x.1, (Host.tileOf_spec (by omega : 1 ≤ k) x.1).1⟩,
          ⟨Host.tileOf L k x.2, (Host.tileOf_spec (by omega : 1 ≤ k) x.2).1⟩) ⟨rfl, rfl⟩
      exact host_win_tile hk hkL (ix a) h1.1.symm h1.2.symm hx
    rw [← hq]
    refine host_install_eq (s := fun u => A.c.cell j u = q) (fun u v hu hv huv => ?_)
      (fun u v huv => ?_) (fun y y' hy => ?_) (fun u v hu hv => ?_) (fun u v hu hv => ?_) x z
      hq.symm (by rw [← h, hq])
    · exact Host.primEmb_injOn hk hkL hnp (ix a) (hwin u hu) (hwin v hv) huv
    · simp only [cellBlock, of_apply]
      exact ite_eq_right huv
    · simp only [cellBlock, of_apply]
      refine ite_eq_right fun hyy => hy ?_
      have key : ∀ y, (A.cp a).cell j y = q →
          ∃ u, A.c.cell j u = q ∧ Host.primEmb L k np (ix a) u = y := by
        intro y hy
        by_contra hcon
        have h1 : ∀ u, Host.inWindow L k (ix a) u → Host.primEmb L k np (ix a) u ≠ y := by
          intro u hu huy
          exact hcon ⟨u, by rw [← hc2 u hu, huy, hy], huy⟩
        exact hc3 y h1 x (by rw [hy, hq])
      exact ⟨key y hyy.1, key y' hyy.2⟩
    · have h1 := hA.metp ω j a u v (hwin u hu) (by rw [hu, hv])
      rw [hu] at h1
      simp only [cellBlock, of_apply]
      rw [ite_eq_left ⟨by rw [hc2 u (hwin u hu), hu], by rw [hc2 v (hwin v hv), hv]⟩,
        ite_eq_left ⟨hu, hv⟩, h1]
    · have h1 := hA.phip ω j a u u v (hwin u hu) rfl (by rw [hu, hv])
      have h2 := hA.phip ω j a u v u (hwin u hu) (by rw [hu, hv]) rfl
      rw [hu] at h1 h2
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, h1, h2]
  · rw [(host_corr_apply A.c j ω x z).1 h, (host_corr_apply (A.cp a) j ω _ _).1
      (by rw [ex, ez]; exact h)]

/-- The host and a primary matrix agree on the window. -/
private lemma host_window (hk : 4 ≤ k) (hkL : k ≤ L) (hT : 2 ≤ Host.tileLen L k)
    (hnp : np = 6 * Host.tileLen L k) {F : Fr n} {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k}
    {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω κ I} (hA : IsAsg F Hact mk la nat A)
    (ω : Ω) (Yo : ℝ) (a : Tl k) {x z : Site L} (hx : Host.inWindow L k (ix a) x)
    (hz : Host.inWindow L k (ix a) z) :
    A.prim Yo F ω a (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) =
      A.host Yo F ω x z := by
  have hxz : Host.primEmb L k np (ix a) x = Host.primEmb L k np (ix a) z ↔ x = z :=
    ⟨fun h => Host.primEmb_injOn hk hkL hnp (ix a) hx hz h, fun h => by rw [h]⟩
  have hX : gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.Gp ω a)) (Host.primEmb L k np (ix a) x) =
      gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.G ω)) x := by
    unfold gridX ptOf
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA.draws ω a i x hx]
  rw [Asg.prim, Asg.host, host_ref_apply, host_ref_apply, hX,
    host_hopping_window hk hT hnp (ix a) hx hz,
    Finset.sum_congr rfl fun j _ => host_corr_window hk hkL hnp hA ω j a hx hz]
  simp only [hxz]

/-- Agreement on the windows and the rows of the host, for every completed assignment, with no
premise on the costs. -/
theorem hostWarm_of_prim (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) (F : Fr n)
    {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k} {nat : Ω → Fin n → Site L → ℝ}
    {A : Asg L k np n Ω κ I} (hA : IsAsg F Hact mk la nat A) (ω : Ω) {Z K β δ CP Yo : ℝ} {w : ℂ}
    {Mo : ℕ} {Cb Cv : ℕ → ℝ} {am ap : ℝ} (hZ : 1 ≤ Z) (hZt : Z < Host.tileLen L k)
    (h : ∀ a, PrimOut Z K β w δ CP Mo Cb Cv am ap (A.prim Yo F ω a)) :
    HostWarm L k np Z K β w δ CP Mo Cb Cv am ap (A.host Yo F ω) (A.prim Yo F ω) := by
  have hT : 2 ≤ Host.tileLen L k := by
    have : (1 : ℝ) < Host.tileLen L k := hZ.trans_lt hZt
    exact_mod_cast this
  have hw : ∀ (a : Tl k) (x z : Site L), Host.inWindow L k (ix a) x →
      Host.inWindow L k (ix a) z → A.prim Yo F ω a (Host.primEmb L k np (ix a) x)
        (Host.primEmb L k np (ix a) z) = A.host Yo F ω x z :=
    fun a x z hx hz => host_window hk hkL hT hnp hA ω Yo a hx hz
  -- the tile of a site and the part of its row outside the window
  have htile : ∀ x : Site L, ∃ a : Tl k, InTile L k a x := fun x =>
    ⟨(⟨Host.tileOf L k x.1, (Host.tileOf_spec (by omega : 1 ≤ k) x.1).1⟩,
      ⟨Host.tileOf L k x.2, (Host.tileOf_spec (by omega : 1 ≤ k) x.2).1⟩), rfl, rfl⟩
  have hself : ∀ x : Site L, torusDist x x = 0 := fun x => by simp [torusDist, cyclicDist]
  have hball : ∀ (a : Tl k) (x : Site L), InTile L k a x → ∀ (ρ : ℕ), ρ ≤ Host.tileLen L k →
      ∀ z, torusDist x z ≤ ρ → Host.inWindow L k (ix a) z := fun a x hx ρ hρ z hz =>
    Host.window_depth hk ⟨x, hx.1, hx.2, (hself x).le⟩ (by omega : 0 + ρ ≤ _) z hz
  have hout : ∀ (a : Tl k) (x z : Site L), InTile L k a x → ¬ Host.inWindow L k (ix a) z →
      A.host Yo F ω x z = 0 := by
    intro a x z hx hz
    have hxz : x ≠ z := fun h => hz (h ▸ hball a x hx 0 (Nat.zero_le _) x (hself x).le)
    have hh : hopping L x z = 0 := by
      by_contra hne
      exact hz (hball a x hx 1 (by omega) z (host_hopping_range hne))
    have hc : ∀ j, stageCorrE' A.c j ω x z = 0 := by
      intro j
      refine (host_corr_apply A.c j ω x z).1 fun hcell => ?_
      have h1 := (hA.cells j).1 x z hcell a hx
      exact hz (hball a z h1 0 (Nat.zero_le _) z (hself z).le)
    rw [Asg.host, host_ref_apply, hh, Finset.sum_eq_zero fun j _ => hc j]
    simp [hxz]
  refine ⟨host_ref_realSym _ _ _ _ _, fun x z hxz => ?_, fun x => ?_, h, hw⟩
  · obtain ⟨a, ha⟩ := htile x
    by_cases hz : Host.inWindow L k (ix a) z
    · have hx := hball a x ha 0 (Nat.zero_le _) x (hself x).le
      rw [← hw a x z hx hz]
      refine (h a).2.1 _ _ ?_
      by_contra hcon
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = torusDist (Host.primEmb L k np (ix a) x)
        (Host.primEmb L k np (ix a) z) := ⟨_, rfl⟩
      rw [← hρ, not_lt] at hcon
      have hρT : ρ ≤ Host.tileLen L k := by exact_mod_cast (hcon.trans hZt.le)
      obtain ⟨z', hz', he⟩ := (Host.primEmb_ball (n := np) hk hkL hnp (ix a) x ρ
        fun y hy => hball a x ha ρ hρT y hy).2 (Host.primEmb L k np (ix a) z) hρ.ge
      have hzz : z' = z :=
        Host.primEmb_injOn hk hkL hnp (ix a) (hball a x ha ρ hρT z' hz') hz he
      rw [hzz] at hz'
      have : (torusDist x z : ℝ) ≤ ρ := by exact_mod_cast hz'
      linarith
    · exact hout a x z ha hz
  · classical
    obtain ⟨a, ha⟩ := htile x
    have hx := hball a x ha 0 (Nat.zero_le _) x (hself x).le
    have h1 : ∑ z, ‖A.host Yo F ω x z‖ =
        ∑ z ∈ Finset.univ.filter (fun z => Host.inWindow L k (ix a) z), ‖A.prim Yo F ω a
          (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z)‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · rw [hw a x z hx hz]
      · rw [hout a x z ha hz, norm_zero]
    have h2 : Set.InjOn (Host.primEmb L k np (ix a))
        (Finset.univ.filter fun z => Host.inWindow L k (ix a) z : Finset (Site L)) :=
      fun u hu v hv huv => Host.primEmb_injOn hk hkL hnp (ix a)
        (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
        huv
    rw [h1, ← Finset.sum_image (f := fun y => ‖A.prim Yo F ω a (Host.primEmb L k np (ix a) x) y‖)
      h2]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans ((h a).2.2.1 _)

/-! ### The root -/

section Root

/-- A measurable selection of the root: where a measurable Hermitian matrix has a positive root
within `1/2` of `w`, `Im w = 1`, the root is a measurable function. The set of matrices whose root
lies in a closed set is closed, as the projection of a closed set along a compact factor. -/
private lemma host_select {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]
    {H : α → Matrix (Site l) (Site l) ℂ} (hH : Measurable H) (hs : ∀ ω, (H ω).IsHermitian)
    {A : Set α} (hA : MeasurableSet A) {β : ℝ} (hβ : 0 < β) {w : ℂ} (hw : w.im = 1)
    (hr : ∀ ω ∈ A, ∃ ν : Site l → ℂ, IsPositiveRoot (H ω) 0 β ν ∧ ∀ x, ‖ν x - w‖ ≤ 1 / 2) :
    ∃ ν : α → Site l → ℂ, Measurable ν ∧
      ∀ ω ∈ A, IsPositiveRoot (H ω) 0 β (ν ω) ∧ ∀ x, ‖ν ω x - w‖ ≤ 1 / 2 := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Set (Site l → ℂ), K = Set.univ.pi fun _ => Metric.closedBall w (1 / 2) :=
    ⟨_, rfl⟩
  have hKm : ∀ ν, ν ∈ K ↔ ∀ x, ‖ν x - w‖ ≤ 1 / 2 := fun ν => by
    simp [hK, Set.mem_pi, dist_eq_norm]
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 <| by
    rw [hK]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have him : ∀ ν ∈ K, ∀ x, 0 < (ν x).im := fun ν hν x => by
    have h1 := (Complex.abs_im_le_norm (ν x - w)).trans ((hKm ν).1 hν x)
    rw [Complex.sub_im, hw] at h1
    linarith [(abs_le.1 h1).1]
  -- the field equation without the inverse
  obtain ⟨T, hT⟩ : ∃ T : Set (Matrix (Site l) (Site l) ℂ × K), T = {p | ∀ x,
      (fieldPencil p.1 0 β p.2).det * (p.2 : Site l → ℂ) x =
        (fieldPencil p.1 0 β p.2).adjugate x x} := ⟨_, rfl⟩
  have hsnd : Continuous fun p : Matrix (Site l) (Site l) ℂ × K => (p.2 : Site l → ℂ) :=
    continuous_subtypeVal.comp continuous_snd
  have hP : Continuous fun p : Matrix (Site l) (Site l) ℂ × K =>
      fieldPencil p.1 0 β (p.2 : Site l → ℂ) := by
    have h1 : Continuous fun p : Matrix (Site l) (Site l) ℂ × K =>
        (β : ℂ) • diagonal (p.2 : Site l → ℂ) := hsnd.matrix_diagonal.const_smul (β : ℂ)
    exact (continuous_fst.sub continuous_const).sub h1
  have hTc : IsClosed T := by
    rw [hT, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (hP.matrix_det.mul ((continuous_apply x).comp hsnd)) (hP.matrix_adjugate.matrix_elem x x)
  have hTr : ∀ (X : Matrix (Site l) (Site l) ℂ) (ν : K), X.IsHermitian →
      ((X, ν) ∈ T ↔ IsPositiveRoot X 0 β ν) := by
    intro X ν hX
    have hd := root_det_ne_zero hX (E := 0) hβ (him ν ν.property)
    have hi : ∀ x, (fieldPencil X 0 β ν)⁻¹ x x =
        (fieldPencil X 0 β ν).det⁻¹ * (fieldPencil X 0 β ν).adjugate x x := fun x => by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hT]
    constructor
    · intro h
      refine ⟨isUnit_iff_ne_zero.2 hd, fun x => ?_, him ν ν.property⟩
      rw [hi, ← h x, inv_mul_cancel_left₀ hd]
    · intro h x
      rw [h.2.1 x, hi, mul_inv_cancel_left₀ hd]
  obtain ⟨ν, hν⟩ : ∃ ν : α → Site l → ℂ, ν = fun ω =>
      if h : ω ∈ A then (hr ω h).choose else fun _ => w := ⟨_, rfl⟩
  have hνA : ∀ ω ∈ A, IsPositiveRoot (H ω) 0 β (ν ω) ∧ ∀ x, ‖ν ω x - w‖ ≤ 1 / 2 := by
    intro ω h
    rw [hν]
    simp only [h, dite_true]
    exact (hr ω h).choose_spec
  refine ⟨ν, measurable_of_isClosed fun C hC => ?_, hνA⟩
  have hB : BorelSpace (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (BorelSpace (Site l → Site l → ℂ))
  have hproj : IsClosed (Prod.fst '' (T ∩ {p | (p.2 : Site l → ℂ) ∈ C})) :=
    isClosedMap_fst_of_compactSpace _
      (hTc.inter (hC.preimage hsnd))
  have hset : ν ⁻¹' C = (A ∩ H ⁻¹' (Prod.fst '' (T ∩ {p | (p.2 : Site l → ℂ) ∈ C}))) ∪
      (Aᶜ ∩ {_ω | (fun _ => w) ∈ C}) := by
    ext ω
    by_cases h : ω ∈ A
    · obtain ⟨h1, h2⟩ := hνA ω h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, h, true_and,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      constructor
      · intro hc
        exact ⟨(H ω, ⟨ν ω, (hKm _).2 h2⟩), ⟨(hTr _ _ (hs ω)).2 h1, hc⟩, rfl⟩
      · rintro ⟨⟨X, ν'⟩, ⟨h3, h4⟩, rfl⟩
        have h5 := prop_asm_root_unique (hs ω) hβ ((hTr _ _ (hs ω)).1 h3) h1
        rw [h5]
        exact h4
    · have h1 : ν ω = fun _ => w := by
        rw [hν]
        simp only [h, dite_false]
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, h, false_and, h1,
        Set.mem_compl_iff, not_false_eq_true, true_and, false_or, Set.mem_ofPred_eq]
  rw [hset]
  exact (hA.inter (hH hproj.measurableSet)).union (hA.compl.inter (MeasurableSet.const _))

/-- The matrix after the last join is measurable for the past of that join when the blocks at the
joins `j ≤ N` and the draws before the join `N` are adapted. -/
private lemma host_ref_measurable {l : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (F : Fr n) (hk : StrictMono F.k) (Yo : ℝ)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    {G : GridSpace (Site l) n Ωs → Fin n → Site l → ℝ}
    (hΦ : ∀ j ≤ F.N, ∀ i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j ≤ F.N, ∀ i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i)
    (hG : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => G ω i) :
    Measurable[gridPast (F.k F.N)] fun ω => refMat Yo F c ω (G ω) := by
  classical
  obtain ⟨c', hc'⟩ : ∃ c' : StageCorr' l (GridSpace (Site l) n Ωs) κ, c' =
      ⟨c.cell, fun j ω i => if j ≤ F.N then c.V j ω i else 0,
        fun j ω i => if j ≤ F.N then c.Φ j ω i else 0⟩ := ⟨_, rfl⟩
  have hE : ∀ j ≤ F.N, Measurable[gridPast (F.k F.N)] fun ω => stageCorrE' c j ω := by
    intro j hj
    have h1 : Measurable[gridPast (F.k j)] (stageCorrE' c' j) := by
      refine stageCorrE'_measurable F.k c' (fun j i => ?_) (fun j i => ?_) j
      · by_cases h : j ≤ F.N
        · simp only [hc', h, ite_true]
          exact hΦ j h i
        · simp only [hc', h, ite_false]
          exact @measurable_const _ _ _ (gridPast (F.k j)) _
      · by_cases h : j ≤ F.N
        · simp only [hc', h, ite_true]
          exact hV j h i
        · simp only [hc', h, ite_false]
          exact @measurable_const _ _ _ (gridPast (F.k j)) _
    have h2 : stageCorrE' c' j = stageCorrE' c j := by
      funext ω
      simp only [stageCorrE', hc', hj, ite_true]
    rw [h2] at h1
    exact h1.mono (gridPast_mono (hk.monotone hj)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (F.k F.N)
  have hX : ∀ x, Measurable fun ω => gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (G ω)) x := by
    intro x
    unfold gridX
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : (i : ℕ) < F.k F.N
    · simp only [h, ite_true]
      exact ((measurable_pi_apply x).comp (hG i h)).const_mul _
    · simp only [h, ite_false]
      exact measurable_const
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [host_ref_apply]
  refine ((((Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j hj => ?_)).const_mul
    _).const_add _).add ?_ |>.sub_const _).const_mul _
  · exact (hE j (by have := Finset.mem_range.1 hj; omega)).eval_matrix
  · split_ifs
    · exact Complex.measurable_ofReal.comp (hX x)
    · exact measurable_const

end Root

/-- A measurable root of the reference host. -/
theorem host_root [NeZero k] [Fintype κ] [Fintype I] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n)
    {Hact Hrej : ℝ} {la : I → Tl k} {lev : I → ℕ} {W : HistProp np n} {Wx : I → HistProp np n}
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    (Yo β : ℝ) (hβ : 0 < β) (w : ℂ) (hw : w.im = 1) (mk : Finset (Tl k))
    (hr : ∀ ω ∈ Aw, ∃ ν : Site L → ℂ, IsPositiveRoot ((As mk).host Yo F ω) 0 β ν ∧
      ∀ x, ‖ν x - w‖ ≤ 1 / 2) :
    ∃ ν : GridSpace (Site L) n Ωs → Site L → ℂ, Measurable[gridPast (F.k F.N)] ν ∧
      ∀ ω ∈ Aw, IsPositiveRoot ((As mk).host Yo F ω) 0 β (ν ω) ∧ ∀ x, ‖ν ω x - w‖ ≤ 1 / 2 := by
  have hm := host_ref_measurable F hk Yo (As mk).c (fun j hj => (h.meas mk j hj).1)
    (fun j hj => (h.meas mk j hj).2.1)
    (fun i hi => ((h.meas mk F.N le_rfl).2.2.2.2.2.2 i hi).1)
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
  exact host_select hm (fun ω => (host_ref_realSym _ _ _ _ _).1) h.aw.1 hβ hw hr

end Anderson2D.Assign
