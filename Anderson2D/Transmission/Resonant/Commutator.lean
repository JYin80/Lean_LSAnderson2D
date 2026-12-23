module

public import Anderson2D.Transmission.Resonant.Cell
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The inverse commutator, §37.5.2

A path of bounded length with large inverse entries between adjacent vertices, in an abstract
form and in the setting of the free shell.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-- The inverse commutator of §37.5.2, abstract form: if `τ ‖b_i‖₁ ‖b_j‖₁ < |𝒜_{ij}|`
then `i` and `j` are joined in the graph on `T_i ∪ T_j` with edges `|Γ_{pq}| ≥ τ` by a simple path
of at most `2|T_j|` edges. -/
theorem commutator_path {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hsym : Aᵀ = A) (hA : IsUnit A.det) (i j : ι) (τ : ℝ) (hτ : 0 < τ)
    (hsmall : τ * (∑ x, ‖A x i‖) * (∑ x, ‖A x j‖) < ‖A i j‖) :
    ∃ s : ℕ, s ≤ 2 * (Finset.univ.filter fun x => A x j ≠ 0).card ∧
      IsGammaPath A⁻¹ τ (fun p => A p i ≠ 0 ∨ A p j ≠ 0) i j s := by
  classical
  set Γ : Matrix ι ι ℂ := A⁻¹ with hΓ
  have hΓA : Γ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hΓsym : ∀ p q, Γ p q = Γ q p := by
    intro p q
    have : Γᵀ = Γ := by rw [hΓ, Matrix.transpose_nonsing_inv, hsym]
    have h := congrFun (congrFun this q) p
    simpa [Matrix.transpose_apply] using h
  have hAsym : ∀ p q, A p q = A q p := by
    intro p q
    have h := congrFun (congrFun hsym q) p
    simpa [Matrix.transpose_apply] using h
  have hΓAe : ∀ p q, ∑ x, Γ p x * A x q = if p = q then 1 else 0 := by
    intro p q
    have := congrFun (congrFun hΓA p) q
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  -- the graph
  let G : SimpleGraph ι :=
    { Adj := fun p q => p ≠ q ∧
        ((A p i ≠ 0 ∧ A q j ≠ 0) ∨ (A p j ≠ 0 ∧ A q i ≠ 0)) ∧ τ ≤ ‖Γ p q‖
      symm := ⟨by
        intro p q ⟨hne, hc, hn⟩
        refine ⟨hne.symm, ?_, by rwa [hΓsym]⟩
        rcases hc with hc | hc
        · exact Or.inr ⟨hc.2, hc.1⟩
        · exact Or.inl ⟨hc.2, hc.1⟩⟩
      loopless := ⟨fun p h => h.1 rfl⟩ }
  have hAij : A i j ≠ 0 := by
    intro h
    rw [h, norm_zero] at hsmall
    have : 0 ≤ τ * (∑ x, ‖A x i‖) * (∑ x, ‖A x j‖) := by positivity
    linarith
  have hAji : A j i ≠ 0 := by rwa [hAsym]
  have hadjS : ∀ p q, G.Adj p q → (A p i ≠ 0 ∨ A p j ≠ 0) ∧ (A q i ≠ 0 ∨ A q j ≠ 0) := by
    intro p q ⟨_, hc, _⟩
    rcases hc with hc | hc
    · exact ⟨Or.inl hc.1, Or.inr hc.2⟩
    · exact ⟨Or.inr hc.1, Or.inl hc.2⟩
  -- reachability
  have hreach : G.Reachable i j := by
    by_contra hnr
    set r : ι → ℂ := fun p => if G.Reachable i p then 1 else 0 with hr
    have hri : r i = 1 := by simp [hr]
    have hrj : r j = 0 := by simp [hr, hnr]
    have hradj : ∀ p q, G.Adj p q → r p = r q := by
      intro p q h
      simp only [hr]
      have : G.Reachable i p ↔ G.Reachable i q :=
        ⟨fun hp => hp.trans h.reachable, fun hq => hq.trans h.symm.reachable⟩
      simp [this]
    have hid : ∑ p, ∑ q, A p i * (r p - r q) * Γ p q * A q j = -A i j := by
      have e1 : ∑ p, ∑ q, A p i * r p * Γ p q * A q j = 0 := by
        have : ∀ p, ∑ q, A p i * r p * Γ p q * A q j = A p i * r p * (if p = j then 1 else 0) := by
          intro p
          rw [← hΓAe p j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        simp_rw [this]
        simp [hrj]
      have e2 : ∑ p, ∑ q, A p i * r q * Γ p q * A q j = A i j := by
        rw [Finset.sum_comm]
        have : ∀ q, ∑ p, A p i * r q * Γ p q * A q j = r q * A q j * (if q = i then 1 else 0) := by
          intro q
          rw [← hΓAe q i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by rw [hΓsym p q]; ring
        simp_rw [this]
        simp [hri]
      calc ∑ p, ∑ q, A p i * (r p - r q) * Γ p q * A q j
          = (∑ p, ∑ q, A p i * r p * Γ p q * A q j) -
              ∑ p, ∑ q, A p i * r q * Γ p q * A q j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun q _ => by ring
        _ = -A i j := by rw [e1, e2]; ring
    have hterm : ∀ p q, ‖A p i * (r p - r q) * Γ p q * A q j‖ ≤ τ * (‖A p i‖ * ‖A q j‖) := by
      intro p q
      have hrn : ‖r p - r q‖ ≤ 1 := by
        simp only [hr]
        split_ifs <;> simp
      by_cases hc : A p i = 0 ∨ A q j = 0
      · rcases hc with hc | hc <;> simp [hc]
      push Not at hc
      by_cases hτΓ : τ ≤ ‖Γ p q‖
      · have : r p = r q := by
          by_cases hpq : p = q
          · rw [hpq]
          · exact hradj p q ⟨hpq, Or.inl hc, hτΓ⟩
        simp only [this, sub_self, norm_zero, mul_zero, zero_mul]
        positivity
      · push Not at hτΓ
        calc ‖A p i * (r p - r q) * Γ p q * A q j‖
            = ‖A p i‖ * ‖r p - r q‖ * ‖Γ p q‖ * ‖A q j‖ := by simp
          _ ≤ ‖A p i‖ * 1 * τ * ‖A q j‖ := by gcongr
          _ = τ * (‖A p i‖ * ‖A q j‖) := by ring
    have hle : ‖A i j‖ ≤ τ * (∑ x, ‖A x i‖) * (∑ x, ‖A x j‖) := by
      have h1 : ‖A i j‖ = ‖∑ p, ∑ q, A p i * (r p - r q) * Γ p q * A q j‖ := by
        rw [hid, norm_neg]
      rw [h1]
      calc ‖∑ p, ∑ q, A p i * (r p - r q) * Γ p q * A q j‖
          ≤ ∑ p, ‖∑ q, A p i * (r p - r q) * Γ p q * A q j‖ := norm_sum_le _ _
        _ ≤ ∑ p, ∑ q, ‖A p i * (r p - r q) * Γ p q * A q j‖ :=
            Finset.sum_le_sum fun p _ => norm_sum_le _ _
        _ ≤ ∑ p, ∑ q, τ * (‖A p i‖ * ‖A q j‖) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
        _ = τ * (∑ x, ‖A x i‖) * (∑ x, ‖A x j‖) := by
            rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    linarith
  -- the path
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  set s := w.length with hs
  set p : Fin (s + 1) → ι := fun k => w.getVert k.val with hp
  have hpadj : ∀ k : Fin s, G.Adj (p k.castSucc) (p k.succ) := by
    intro k
    exact w.adj_getVert_succ k.isLt
  have hSi : ∀ k : Fin (s + 1), A (p k) i ≠ 0 ∨ A (p k) j ≠ 0 := by
    intro k
    by_cases hk : k.val < s
    · exact (hadjS _ _ (w.adj_getVert_succ hk)).1
    · have hks : k.val = s := by omega
      by_cases hs0 : s = 0
      · have : p k = i := by
          simp only [hp]
          rw [show k.val = 0 by omega, SimpleGraph.Walk.getVert_zero]
        rw [this]; exact Or.inr hAij
      · have := (hadjS _ _ (w.adj_getVert_succ (i := s - 1) (by omega))).2
        have e : p k = w.getVert (s - 1 + 1) := by
          simp only [hp]; congr 1; omega
        rw [e]; exact this
  refine ⟨s, ?_, p, ?_, ?_, ?_, hSi, ?_⟩
  · -- edge count
    let f : Fin s → ι × Bool := fun k =>
      if A (p k.castSucc) j ≠ 0 then (p k.castSucc, false) else (p k.succ, true)
    have hfk : ∀ k : Fin s, A (p k.castSucc) j ≠ 0 ∨ A (p k.succ) j ≠ 0 := by
      intro k
      rcases (hpadj k).2.1 with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    have hinj : ∀ a b : Fin (s + 1), p a = p b → a = b := fun a b hab =>
      Fin.ext (hw.getVert_injOn (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hab)
    have hcard : (Finset.univ : Finset (Fin s)).card ≤
        ((Finset.univ.filter fun x => A x j ≠ 0) ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro k _
        simp only [f, Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, and_true]
        split_ifs with h
        · exact h
        · exact (hfk k).resolve_left h
      · intro a _ b _ hab
        simp only [f] at hab
        split_ifs at hab with h1 h2 h2
        · exact Fin.castSucc_injective _ (hinj _ _ (Prod.ext_iff.1 hab).1)
        · simp at hab
        · simp at hab
        · exact Fin.succ_injective _ (hinj _ _ (Prod.ext_iff.1 hab).1)
    simpa [Finset.card_product, mul_comm] using hcard
  · intro a b hab
    exact Fin.ext (hw.getVert_injOn (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hab)
  · simp [hp]
  · change w.getVert (Fin.last s).val = j
    rw [Fin.val_last]
    exact w.getVert_length
  · intro k
    exact hpadj k |>.2.2

private lemma commutator_planeAdj_ne {x y : Plane} (h : planeAdj x y) : x ≠ y := by
  rintro rfl
  unfold planeAdj at h
  simp at h

private lemma commutator_planeDist_le {x y : Plane} (h : planeAdj x y) :
    planeDist x 0 ≤ planeDist y 0 + 1 := by
  unfold planeAdj at h
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
  omega

private lemma commutator_mem_coreSet {L : ℕ} {x : Plane} : x ∈ coreSet L ↔ planeDist x 0 ≤ L := by
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero]
  omega

private lemma commutator_not_core {L : ℕ} {k x : Plane} (hk : L + 2 ≤ planeDist k 0)
    (h : x = k ∨ planeAdj k x) : x ∉ coreSet L := by
  rw [commutator_mem_coreSet]
  rcases h with rfl | h
  · omega
  · have := commutator_planeDist_le h
    omega

private lemma commutator_adj_card (S : Finset Plane) (k : Plane) :
    (Finset.univ.filter fun j : S => planeAdj k (j : Plane)).card ≤ 4 := by
  calc _ ≤ (({k + (1, 0), k + (-1, 0), k + (0, 1), k + (0, -1)} : Finset Plane)).card := by
        apply Finset.card_le_card_of_injOn (fun j : S => (j : Plane))
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
          unfold planeAdj at hj
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
          omega
        · intro a _ b _ h
          exact Subtype.ext h
    _ ≤ 4 := Finset.card_le_four

private lemma commutator_card_punct (L : ℕ) : ((punctSet L).card : ℝ) ≤ (20 * L + 1) ^ 2 := by
  have h1 : (punctSet L).card ≤ (20 * L + 1) ^ 2 := by
    calc (punctSet L).card ≤ (cellSet L).card := Finset.card_erase_le
      _ ≤ (Finset.Icc (-(10 * L : ℤ)) (10 * L) ×ˢ Finset.Icc (-(10 * L : ℤ)) (10 * L)).card :=
          Finset.card_filter_le _ _
      _ = (20 * L + 1) ^ 2 := by
          rw [Finset.card_product, Int.card_Icc]
          rw [show ((10 * L : ℤ) + 1 - -(10 * L : ℤ)).toNat = 20 * L + 1 by omega]
          ring
  exact_mod_cast h1

/-- Support of a column of an `IsShellMatrix` at a point of `Σ ∖ Z`. -/
private lemma commutator_support {L : ℕ} {C₀ κ' Kd e : ℝ} {A : Matrix (punctSet L) (punctSet L) ℂ}
    (h : IsShellMatrix L C₀ κ' Kd e A) {k : punctSet L} (hkc : (k : Plane) ∉ coreSet L)
    (hkr : (k : Plane) ∉ rimSet L) {x : punctSet L} (hx : A x k ≠ 0) :
    x = k ∨ planeAdj (k : Plane) x := by
  obtain ⟨d, hd, hrow⟩ := h.row_shell k hkc hkr
  have hsw : A k x = A x k := by
    have := congrFun (congrFun h.symm x) k
    simpa [Matrix.transpose_apply] using this
  rw [← hsw, hrow x] at hx
  by_contra hc
  push Not at hc
  apply hx
  simp [cellAdj, hc.2, Ne.symm hc.1]

private lemma commutator_support_core {L : ℕ} {C₀ κ' Kd e : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (h : IsShellMatrix L C₀ κ' Kd e A) (hL : 1 ≤ L)
    {k : punctSet L} (hk : (k : Plane) ∈ farShell L) {x : punctSet L} (hx : A x k ≠ 0) :
    (x : Plane) ∉ coreSet L := by
  have hk' : ((k : Plane) ∈ cellSet L ∧ (k : Plane) ∉ coreSet L) ∧
      L + 2 ≤ planeDist (k : Plane) 0 := by
    simpa [farShell, shellSet] using hk
  obtain ⟨⟨_, hkc⟩, hkd⟩ := hk'
  by_cases hkr : (k : Plane) ∈ rimSet L
  · by_cases hxr : (x : Plane) ∈ rimSet L
    · have : planeDist (x : Plane) 0 = 10 * L := by
        simpa [rimSet] using (Finset.mem_filter.1 hxr).2
      rw [commutator_mem_coreSet]
      omega
    · have hsw : A k x = A x k := by
        have := congrFun (congrFun h.symm x) k
        simpa [Matrix.transpose_apply] using this
      have hadj : planeAdj (k : Plane) x := by
        by_contra hc
        apply hx
        rw [← hsw, h.row_rim k x hkr hxr]
        simp [cellAdj, hc]
      exact commutator_not_core hkd (Or.inr hadj)
  · rcases commutator_support h hkc hkr hx with rfl | hadj
    · exact commutator_not_core hkd (Or.inl rfl)
    · exact commutator_not_core hkd (Or.inr hadj)

/-- `ℓ¹` norm of a column of an `IsShellMatrix`. -/
private lemma commutator_col_l1 {L : ℕ} {C₀ κ' Kd e : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (h : IsShellMatrix L C₀ κ' Kd e A) (hL : 1 ≤ L)
    (i : punctSet L) :
    ∑ x, ‖A x i‖ ≤ 21 * ((L : ℝ) * (L : ℝ) ^ C₀) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hc : 0 ≤ (L : ℝ) ^ C₀ := by positivity
  have hcol : ∑ x, ‖A x i‖ ^ 2 ≤ ((L : ℝ) ^ C₀) ^ 2 := by
    have := h.norm_le (Pi.single i 1)
    have e1 : ∀ x, (A *ᵥ Pi.single i (1 : ℂ)) x = A x i := by
      intro x
      simp
    simp only [e1] at this
    have e2 : ∑ x : punctSet L, ‖(Pi.single i (1 : ℂ) : punctSet L → ℂ) x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rwa [e2, mul_one] at this
  have hcs : (∑ x, ‖A x i‖) ^ 2 ≤
      ((Finset.univ : Finset (punctSet L)).card : ℝ) * ∑ x, ‖A x i‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (punctSet L))
      (fun _ => (1 : ℝ)) (fun x => ‖A x i‖)
    simpa using this
  have hN : ((Finset.univ : Finset (punctSet L)).card : ℝ) ≤ (20 * L + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact commutator_card_punct L
  have hsq : (∑ x, ‖A x i‖) ^ 2 ≤ ((20 * L + 1) * (L : ℝ) ^ C₀) ^ 2 := by
    calc (∑ x, ‖A x i‖) ^ 2 ≤ _ := hcs
      _ ≤ (20 * L + 1) ^ 2 * ((L : ℝ) ^ C₀) ^ 2 := by
          calc _ ≤ ((20 * L + 1) ^ 2 : ℝ) * ∑ x, ‖A x i‖ ^ 2 := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by ring
  have := le_of_sq_le_sq hsq (by positivity)
  calc ∑ x, ‖A x i‖ ≤ (20 * L + 1) * (L : ℝ) ^ C₀ := this
    _ ≤ 21 * ((L : ℝ) * (L : ℝ) ^ C₀) := by nlinarith

/-- §37.5.2 in the setting of §37.5.1: adjacent `i, j ∈ Σ'` with `j ∉ Z`
are joined by at most ten edges in `Σ` with `|Γ| ≥ L^{-(2 + 2C₀)}`. -/
theorem shell_adjacent_path (C₀ κ' Kd : ℝ) (hC₀ : 0 ≤ C₀) (hκ' : 0 < κ') (hKd : 0 ≤ Kd) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (e : ℝ) (A : Matrix (punctSet L) (punctSet L) ℂ),
      IsShellMatrix L C₀ κ' Kd e A → ∀ i j : punctSet L, (i : Plane) ∈ farShell L →
      (j : Plane) ∈ farShell L → (j : Plane) ∉ rimSet L → planeAdj i j →
      ∃ s : ℕ, s ≤ 10 ∧
        IsGammaPath A⁻¹ ((L : ℝ) ^ (-(2 + 2 * C₀))) (fun p => (p : Plane) ∉ coreSet L) i j s := by
  refine ⟨⌈21 * (4 + Kd)⌉₊ + 1, fun L hL e A h i j hi hj hjr hadj => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLK : 21 * (4 + Kd) < (L : ℝ) := by
    have h1 : 21 * (4 + Kd) ≤ (⌈21 * (4 + Kd)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈21 * (4 + Kd)⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2
    linarith
  have hj' : ((j : Plane) ∈ cellSet L ∧ (j : Plane) ∉ coreSet L) ∧
      L + 2 ≤ planeDist (j : Plane) 0 := by
    simpa [farShell, shellSet] using hj
  obtain ⟨⟨_, hjc⟩, hjd⟩ := hj'
  have hAsym : ∀ p q, A p q = A q p := by
    intro p q
    have := congrFun (congrFun h.symm q) p
    simpa [Matrix.transpose_apply] using this
  obtain ⟨d, hd, hrow⟩ := h.row_shell j hjc hjr
  have hji : j ≠ i := fun he => commutator_planeAdj_ne hadj (by rw [he])
  have hadj' : planeAdj (j : Plane) i := by
    unfold planeAdj at hadj ⊢
    omega
  have hAij : ‖A i j‖ = 1 := by
    rw [hAsym i j, hrow i]
    simp [cellAdj, hadj', hji]
  -- the column of `j`
  have hpt : ∀ x, ‖A x j‖ ≤
      (if planeAdj (j : Plane) x then (1 : ℝ) else 0) + (if j = x then Kd else 0) := by
    intro x
    rw [hAsym x j, hrow x]
    by_cases h1 : planeAdj (j : Plane) x
    · have hne : j ≠ x := fun he => commutator_planeAdj_ne h1 (by rw [he])
      simp [cellAdj, h1, hne]
    · by_cases h2 : j = x
      · subst h2
        simp only [cellAdj, Matrix.of_apply, h1, ite_false, ite_true, Complex.ofReal_zero, zero_add]
        simpa using hd
      · simp [cellAdj, h1, h2]
  have hBj : ∑ x, ‖A x j‖ ≤ 4 + Kd := by
    calc ∑ x, ‖A x j‖
        ≤ ∑ x : punctSet L,
            ((if planeAdj (j : Plane) x then (1 : ℝ) else 0) + (if j = x then Kd else 0)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ((Finset.univ.filter fun x : punctSet L => planeAdj (j : Plane) x).card : ℝ) + Kd := by
          rw [Finset.sum_add_distrib, Finset.sum_boole]
          simp
      _ ≤ 4 + Kd := by
          have := commutator_adj_card (punctSet L) (j : Plane)
          have : ((Finset.univ.filter fun x : punctSet L =>
              planeAdj (j : Plane) x).card : ℝ) ≤ 4 := by
            exact_mod_cast this
          linarith
  have hBi := commutator_col_l1 h hL1 i
  -- smallness
  set c : ℝ := (L : ℝ) ^ C₀ with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow hLr hC₀
  have hLpos : (0 : ℝ) < L := by linarith
  have hτ : ((L : ℝ) ^ (-(2 + 2 * C₀))) = ((L : ℝ) * c * ((L : ℝ) * c))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (2 + 2 * C₀) = 1 + 1 + (C₀ + C₀) by ring,
      Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one, ← hc]
    congr 1
    ring
  have hP : 0 < (L : ℝ) * c := by positivity
  have hτpos : 0 < (L : ℝ) ^ (-(2 + 2 * C₀)) := by positivity
  have hsmall : (L : ℝ) ^ (-(2 + 2 * C₀)) * (∑ x, ‖A x i‖) * (∑ x, ‖A x j‖) < ‖A i j‖ := by
    rw [hAij]
    have hK : 0 ≤ 4 + Kd := by linarith
    calc (L : ℝ) ^ (-(2 + 2 * C₀)) * (∑ x, ‖A x i‖) * (∑ x, ‖A x j‖)
        ≤ (L : ℝ) ^ (-(2 + 2 * C₀)) * (21 * ((L : ℝ) * c)) * (4 + Kd) := by
          gcongr
      _ = 21 * (4 + Kd) / ((L : ℝ) * c) := by
          rw [hτ]
          field_simp
      _ < 1 := by
          rw [div_lt_one hP]
          nlinarith
  obtain ⟨s, hs, hpath⟩ := commutator_path A h.symm h.unit i j _ hτpos hsmall
  have hcardT : (Finset.univ.filter fun x => A x j ≠ 0).card ≤ 5 := by
    calc _ ≤ (insert j (Finset.univ.filter fun x : punctSet L => planeAdj (j : Plane) x)).card := by
          apply Finset.card_le_card
          intro x hx
          have hx' : A x j ≠ 0 := (Finset.mem_filter.1 hx).2
          rcases commutator_support h hjc hjr hx' with rfl | hxa
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa⟩)
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ 5 := by
          have := commutator_adj_card (punctSet L) (j : Plane)
          omega
  refine ⟨s, by omega, ?_⟩
  obtain ⟨p, hinj, h0, hlast, hS, hΓ⟩ := hpath
  refine ⟨p, hinj, h0, hlast, fun k => ?_, hΓ⟩
  rcases hS k with hk | hk
  · exact commutator_support_core h hL1 hi hk
  · exact commutator_support_core h hL1 hj hk

end Anderson2D.Transmission.Resonant
